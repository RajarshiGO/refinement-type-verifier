open Ast
open Logic

let verbose = false
let log fmt = Printf.ksprintf (fun s -> if verbose then (print_string s; flush stdout)) fmt

let name_map : (string, string) Hashtbl.t = Hashtbl.create 50

exception TypeError of string

module StringSet = Set.Make(String)

type verification_result =
  | Valid
  | Invalid of (string * string) list
  | Unknown

type rtyp =
  | RRefined of string * basetype * expr
  | RArrow of string * rtyp * rtyp

type ob_kind =
  | BranchLeaf of string
  | CallSite   of string
  | LetBinding of string
  | ReturnPoint

type proof_obligation = {
  po_id        : int;
  po_label     : string;
  po_path      : Logic.formula;
  po_holds     : Logic.formula;
  po_goal      : Logic.formula;
  po_kind      : ob_kind;
  po_vartypes  : (string * basetype) list;
  po_ret_var   : string;
}

let proof_obligations : proof_obligation list ref = ref []
let spec_check_mode = ref false
let sub_spec_mode : bool ref = ref false
let current_ret_var    = ref "v"
let po_counter = ref 0

let fresh_po_id () =
  incr po_counter;
  !po_counter

type ctx = (string * rtyp) list

let empty_ctx = []

let lookup_ctx ctx x =
  try Some (List.assoc x ctx)
  with Not_found -> None

let add_to_ctx ctx x t = (x, t) :: ctx

let add_path_condition ctx p =
  add_to_ctx ctx "_" (RRefined("_", RBool, p))

type ctor_info = {
  c_name: string;
  c_args: basetype list;
  c_parent: string;
}

let global_ctor_env : (string, ctor_info) Hashtbl.t = Hashtbl.create 20
let global_fn_env : (string, (string * Ast.expr)) Hashtbl.t = Hashtbl.create 20

let rec base_type_to_string = function
  | RInt -> "Int"
  | RBool -> "Bool"
  | RUserType s -> s
  | RList bt -> "(" ^ base_type_to_string bt ^ " list)"
  | RPair (t1, t2) -> "(" ^ base_type_to_string t1 ^ " * " ^ base_type_to_string t2 ^ ")"
  | RArray bt -> "(" ^ base_type_to_string bt ^ " array)"
  | RVar s -> "'" ^ s
  | RArrow(t1, t2) -> "(" ^ base_type_to_string t1 ^ " -> " ^ base_type_to_string t2 ^ ")"

(* Registers a pair type's own constructor (Pair_<s1>_<s2>) into
   global_ctor_env — the typechecker's own AST-level constructor registry
   (term_type_infer's ECtor case needs an entry here to type a
   "Pair_<s1>_<s2>" node; this is entirely separate from
   Solver.z3_ctor_map, which register_pair_sort populates on the Z3 side
   and which alone isn't enough). Idempotent, safe to call multiple times
   for the same pair type. Always safe to call for any RPair(t1,t2),
   regardless of whether it's ever used as a list element — unlike
   register_pair_list_ctor_env below, deliberately kept separate. *)
let register_pair_ctor_env (t1 : basetype) (t2 : basetype) =
  (* Must match Solver.register_pair_sort's own naming exactly (both use
     Logic.sort_component_name) — see register_pair_list_ctor_env's own
     comment for why this specifically (not the cruder
     RInt/RBool/RUserType-only fallback used elsewhere in this file)
     matters. *)
  let s1 = Logic.sort_component_name t1 in
  let s2 = Logic.sort_component_name t2 in
  let pair_sort = Printf.sprintf "pair_%s_%s" s1 s2 in
  let ctor_name = Printf.sprintf "Pair_%s_%s" s1 s2 in
  if not (Hashtbl.mem global_ctor_env ctor_name) then
    Hashtbl.replace global_ctor_env ctor_name
      { c_name = ctor_name; c_args = [t1; t2]; c_parent = pair_sort }

(* Registers the companion pair-LIST's own Nil/Cons constructors
   ("pair_<s1>_<s2>LNil"/"...LCons") into global_ctor_env — needed only
   when RList(RPair(t1,t2)) (a list *of* pairs, e.g. data/zip.ml's own
   `(int*int) list` return type) is actually used somewhere, NOT for
   every bare RPair(t1,t2) occurrence (a pair *of* something, e.g.
   data/lazyqueue_checkf.ml's `int list * int list` return type — a
   completely different shape that never needs these at all).

   Deliberately kept separate from register_pair_ctor_env above:
   Solver.register_pair_sort unconditionally creates BOTH the pair sort
   and its companion "_list" Z3 sort together, regardless of whether the
   list variant is ever actually used — harmless at the Z3 level (an
   unreferenced sort costs nothing), but populating global_ctor_env with
   an LCons/LNil entry is NOT harmless: normalize_list_ctors's own
   "single typed LCons in global_ctor_env" fallback tier (used to
   resolve a bare, hint-less "[]"/"::" node) picks WHATEVER LCons-suffixed
   2-arg entry it finds first, with no relevance check at all — confirmed
   via data/lazyqueue_checkf.ml and friends (all returning
   `int list * int list`, no list-of-pairs anywhere): unconditionally
   registering "pair_int_list_int_listLCons" alongside the pair's own
   ctor gave that fallback tier its first-ever LCons-suffixed candidate
   in that file, and it wrongly grabbed it for completely unrelated bare
   list nodes that should have stayed plain `int list`. *)
let register_pair_list_ctor_env (t1 : basetype) (t2 : basetype) =
  let s1 = Logic.sort_component_name t1 in
  let s2 = Logic.sort_component_name t2 in
  let pair_sort = Printf.sprintf "pair_%s_%s" s1 s2 in
  let pnil  = pair_sort ^ "LNil" in
  let pcons = pair_sort ^ "LCons" in
  let plist = pair_sort ^ "_list" in
  if not (Hashtbl.mem global_ctor_env pnil) then
    Hashtbl.replace global_ctor_env pnil
      { c_name = pnil; c_args = []; c_parent = plist };
  if not (Hashtbl.mem global_ctor_env pcons) then
    Hashtbl.replace global_ctor_env pcons
      { c_name = pcons;
        c_args = [RPair(t1,t2); RList(RPair(t1,t2))];
        c_parent = plist }

let register_adt type_name ctors =
  List.iter (fun (name, args) ->
    let info = { c_name = name; c_args = args; c_parent = type_name } in
    Hashtbl.replace global_ctor_env name info
  ) ctors;
  Solver.register_adt type_name ctors;
  (* For every RList(RUserType T) field, register the companion list
     constructors in global_ctor_env so EMatch can resolve them. *)
  let rlist_elems =
    List.concat_map (fun (_, args) ->
      List.filter_map (function
        | RList(RUserType n) -> Some n
        | _ -> None) args
    ) ctors
    |> List.sort_uniq String.compare
  in
  List.iter (fun elem ->
    let lname     = elem ^ "_list" in
    let nil_name  = elem ^ "LNil" in
    let cons_name = elem ^ "LCons" in
    Hashtbl.replace global_ctor_env nil_name
      { c_name = nil_name; c_args = [];
        c_parent = lname };
    Hashtbl.replace global_ctor_env cons_name
      { c_name = cons_name;
        c_args = [RUserType elem; RList(RUserType elem)];
        c_parent = lname }
  ) rlist_elems;
  (* For every RPair field, ensure the pair constructor is in
     global_ctor_env; for every RList(RPair(...)) field specifically,
     also register the pair-list's own Nil/Cons — see
     register_pair_list_ctor_env's own comment for why these two are
     kept separate rather than always registering both together. *)
  let bare_pair_elems, list_pair_elems =
    List.fold_left (fun (bare, lst) (_, args) ->
      List.fold_left (fun (bare, lst) -> function
        | RPair (t1, t2) -> ((t1, t2) :: bare, lst)
        | RList (RPair (t1, t2)) -> (bare, (t1, t2) :: lst)
        | _ -> (bare, lst)
      ) (bare, lst) args
    ) ([], []) ctors
  in
  List.iter (fun (t1, t2) -> register_pair_ctor_env t1 t2) bare_pair_elems;
  List.iter (fun (t1, t2) ->
    register_pair_ctor_env t1 t2;
    register_pair_list_ctor_env t1 t2
  ) list_pair_elems

let lookup_global_definition name =
  try Some (Hashtbl.find global_fn_env name)
  with Not_found -> None

let counter = ref 0

let fresh_name prefix =
  incr counter;
  let fresh = prefix ^ (string_of_int !counter) in
  Hashtbl.replace name_map fresh prefix;
  fresh

let rec is_value = function
  | EInt _ | EBool _ | EVar _ -> true
  | ECtor (_, args) -> List.for_all is_value args
  | EAnnot (e, _) -> is_value e
  | _ -> false

let rec typ_to_string_full = function
  | RRefined(v, b, p) ->
      Printf.sprintf "{%s:%s | %s}" v (base_type_to_string b) (expr_to_string p)
  | RArrow(x, t1, t2) ->
      Printf.sprintf "(%s:%s -> %s)" x (typ_to_string_full t1) (typ_to_string_full t2)

and expr_to_string e =
  match e with
  | EInt n -> string_of_int n
  | EBool b -> string_of_bool b
  | EVar x -> x
  | EBinOp(op, e1, e2) ->
      Printf.sprintf "(%s %s %s)" (expr_to_string e1) (binop_to_string op) (expr_to_string e2)
  | EIf(c, t, e) ->
      Printf.sprintf "(if %s then %s else %s)" (expr_to_string c) (expr_to_string t) (expr_to_string e)
  | ELet(x, e1, e2) ->
      Printf.sprintf "(let %s = %s in %s)" x (expr_to_string e1) (expr_to_string e2)
  | EApp(f, arg) ->
      Printf.sprintf "(%s %s)" (expr_to_string f) (expr_to_string arg)
  | EFun(x, body) ->
      Printf.sprintf "(fun %s -> %s)" x (expr_to_string body)
  | EAnnot(e, _) ->
      expr_to_string e
  | EForall (vs, e) ->
      Printf.sprintf "(forall %s, %s)"
        (String.concat " " vs) (expr_to_string e)
  | _ -> "..."

and binop_to_string = function
  | Add -> "+" | Sub -> "-" | Mul -> "*"
  | Eq -> "=" | Neq -> "!=" | Lt -> "<" | Gt -> ">" | Le -> "<=" | Ge -> ">="
  | And -> "&&" | Or -> "||" | Div -> "/" | Mod -> "mod" | Implies -> "==>" | Iff -> "<==>"

(* ===================================================================== *)
(* Derivation trace (--explain): records every synthesis, checking,       *)
(* subtyping and SMT-validity judgment as a tree, rendered afterwards in  *)
(* textbook notation. Recording is a no-op unless !explain is set.        *)
(* ===================================================================== *)

let explain = ref false
let verbose_trace = ref false  (* --verbose: see render_trace_verbose *)

(* {v:B | ⊤} is abbreviated to B. *)
let rec pp_rtyp_p p = function
  | RRefined (_, b, EBool true) -> Pretty.pp_basetype_p (if p > 0 then 1 else 0) b
  | RRefined (v, b, phi) ->
      Printf.sprintf "{%s:%s | %s}" v (Pretty.pp_basetype b) (Pretty.pp_pred phi)
  | RArrow (x, t1, t2) ->
      Pretty.paren (p > 0) (x ^ ":" ^ pp_rtyp_p 1 t1 ^ " → " ^ pp_rtyp_p 0 t2)

let pp_rtyp t = pp_rtyp_p 0 t

(* Path guards live in ctx as "_" : {_:bool | φ}; Liquid-Types style, they are
   shown as bare predicates inside Γ. *)
let is_guard_entry (x, t) =
  match t with
  | RRefined (_, RBool, _) -> String.length x > 0 && x.[0] = '_'
  | _ -> false

let pp_ctx_entry (x, t) =
  match t with
  | RRefined (_, RBool, p) when is_guard_entry (x, t) -> Pretty.pp_pred p
  | _ -> x ^ ":" ^ pp_rtyp t

type jsubject =
  | JSynth of expr
  | JCheck of expr * rtyp
  | JSub of rtyp * rtyp
  | JVC
  | JNote of string

type jstatus =
  | JPending
  | JOk
  | JFail of string
  | JUnknown of string

type jnode = {
  j_subject : jsubject;
  j_rule : string;
  j_ctx : ctx;
  mutable j_synth : rtyp option;
  mutable j_vc : string Lazy.t option;
  mutable j_status : jstatus;
  mutable j_children : jnode list;  (* newest first *)
}

let trace_stack : jnode list ref = ref []
let trace_roots : jnode list ref = ref []  (* newest first *)

let trace_reset () =
  trace_stack := [];
  trace_roots := []

let new_node subject rule ctx = {
  j_subject = subject; j_rule = rule; j_ctx = ctx;
  j_synth = None; j_vc = None; j_status = JPending; j_children = [];
}

let trace_attach node =
  match !trace_stack with
  | parent :: _ -> parent.j_children <- node :: parent.j_children
  | [] -> trace_roots := node :: !trace_roots

(* Not Str-based: Str's global last-match state is read elsewhere in the
   checker, and this runs while exceptions unwind through traced judgments. *)
let contains_substring s sub =
  let ls = String.length s and lsub = String.length sub in
  let rec go i = i + lsub <= ls && (String.sub s i lsub = sub || go (i + 1)) in
  go 0

let status_of_exn = function
  | TypeError msg when String.length msg >= 5 && String.sub msg 0 5 = "JSON{" ->
      if contains_substring msg "Unknown" then JUnknown "" else JFail ""
  | TypeError msg -> JFail msg
  | ex -> JFail (Printexc.to_string ex)

let pp_cex cex =
  match cex with
  | [] -> ""
  | [ (("Error" | "Crash"), msg) ] -> msg
  | _ ->
      "counterexample: "
      ^ String.concat ", " (List.map (fun (k, v) -> k ^ " ↦ " ^ v) cex)

let status_of_result = function
  | Valid -> JOk
  | Invalid cex -> JFail (pp_cex cex)
  | Unknown -> JUnknown ""

let traced ~subject ~rule ctx ~finish f =
  if not !explain then f ()
  else begin
    let node = new_node subject rule ctx in
    trace_attach node;
    trace_stack := node :: !trace_stack;
    match f () with
    | r ->
        trace_stack := List.tl !trace_stack;
        finish node r;
        r
    | exception ex ->
        trace_stack := List.tl !trace_stack;
        node.j_status <- status_of_exn ex;
        raise ex
  end

let trace_note msg =
  if not !explain then None
  else begin
    let node = new_node (JNote msg) "note" [] in
    trace_attach node;
    Some node
  end

let trace_set_status node_opt status =
  match node_opt with Some n -> n.j_status <- status | None -> ()

let trace_set_vc s =
  match !trace_stack with
  | n :: _ -> n.j_vc <- Some s
  | [] -> ()

let rec rule_synth = function
  | EAnnot (EFun _, _) | EFun _ -> "T-Abs⇒"
  | EAnnot (e, _) -> rule_synth e
  | EInt _ | EBool _ -> "T-Const"
  | EVar _ -> "T-Var"
  | EBinOp _ -> "T-Prim"
  | EIf _ -> "T-If⇒"
  | EApp _ -> "T-App"
  | ELet _ -> "T-Let⇒"
  | ELetRec _ -> "T-LetRec⇒"
  | ECtor _ -> "T-Ctor"
  | EMatch _ -> "T-Match⇒"
  | EPair _ -> "T-Pair"
  | EFst _ -> "T-Fst"
  | ESnd _ -> "T-Snd"
  | EArrayMake _ | EArrayGet _ | EArraySet _ | EArrayLen _ -> "T-Array"
  | EForall _ -> "T-∀"
  | EMatchFail -> "T-Fail"

let rule_check e =
  match (match e with EAnnot (inner, _) -> inner | _ -> e) with
  | EMatchFail -> "T-Fail"
  | EFun _ -> "T-Abs⇐"
  | EIf _ -> "T-If⇐"
  | EMatch _ -> "T-Match⇐"
  | ELet _ -> "T-Let⇐"
  | ELetRec _ -> "T-LetRec⇐"
  | _ -> "T-Sub"

let rule_sub t1 t2 =
  match t1, t2 with
  | RRefined _, RRefined _ -> "S-Base"
  | RArrow _, RArrow _ -> "S-Fun"
  | _ -> "S-Mismatch"

let pp_vc var_types query =
  let binders = List.filter (fun (x, _) ->
    x <> "_" && not (String.contains x ':')) var_types in
  let body = Pretty.pp_formula (if !verbose_trace then Pretty.tidy_formula query else query) in
  if binders = [] then body
  else
    "∀" ^ String.concat ", "
            (List.map (fun (x, bt) -> x ^ ":" ^ Pretty.pp_basetype bt) binders)
    ^ ". " ^ body

let trace_expr_width = 70
let trace_rule_column = 92

let trace_legend =
  "Derivation  (⇒ synthesis · ⇐ checking · <: subtyping · ⊨ SMT validity)\n\
   Γ lists bindings x:τ and path guards; a bare base type B abbreviates {v:B | ⊤}.\n"

let render_trace () =
  let buf = Buffer.create 4096 in
  let emit s = Buffer.add_string buf s; Buffer.add_char buf '\n' in
  let named : (string list * string) list ref = ref [] in
  let counter = ref 0 in
  let rec is_prefix a b = match a, b with
    | [], _ -> true
    | x :: a', y :: b' -> x = y && is_prefix a' b'
    | _ -> false
  in
  let rec drop n l = if n = 0 then l else match l with [] -> [] | _ :: t -> drop (n - 1) t in
  (* Name each distinct Γ once, defined relative to the longest Γ already named
     that it extends. *)
  let name_ctx ctx defs =
    let entries = List.rev_map pp_ctx_entry ctx in
    match List.find_opt (fun (es, _) -> es = entries) !named with
    | Some (_, n) -> n
    | None ->
        let best = List.fold_left (fun acc (es, n) ->
          if not (is_prefix es entries) then acc
          else match acc with
            | Some (es', _) when List.length es' >= List.length es -> acc
            | _ -> Some (es, n)) None !named
        in
        let name = "Γ" ^ Pretty.subscript !counter in
        incr counter;
        let items = match best with
          | Some (es, n) -> n :: drop (List.length es) entries
          | None -> entries
        in
        named := (entries, name) :: !named;
        defs := (name ^ " ≜ " ^ (if items = [] then "·" else String.concat ", " items)) :: !defs;
        name
  in
  let expr_s e = Pretty.truncate trace_expr_width (Pretty.pp_expr e) in
  let rec collapse n =
    match n.j_subject, n.j_children with
    | JSynth e, [c] ->
        (match c.j_subject with
         | JSynth e' when c.j_ctx == n.j_ctx && Pretty.pp_expr e = Pretty.pp_expr e' -> collapse c
         | _ -> n)
    | _ -> n
  in
  let status_s n =
    match n.j_status, n.j_subject with
    | JPending, _ -> ""
    | JOk, JVC -> "✓ valid"
    | JOk, (JCheck _ | JSub _) -> "✓"
    | JOk, _ -> ""
    | JFail "", JVC -> "✗ invalid"
    | JFail m, JVC -> "✗ invalid — " ^ m
    | JFail "", _ -> "✗"
    | JFail m, _ -> "✗ " ^ m
    | JUnknown "", _ -> "? unknown"
    | JUnknown m, _ -> "? " ^ m
  in
  let rec render n first rest =
    let n = collapse n in
    let defs = ref [] in
    let gamma = match n.j_subject with
      | JVC | JNote _ -> ""
      | _ -> name_ctx n.j_ctx defs
    in
    let judgment = match n.j_subject with
      | JSynth e ->
          let t = match n.j_synth with Some t -> pp_rtyp t | None -> "?" in
          Printf.sprintf "%s ⊢ %s ⇒ %s" gamma (expr_s e) t
      | JCheck (e, t) -> Printf.sprintf "%s ⊢ %s ⇐ %s" gamma (expr_s e) (pp_rtyp t)
      | JSub (a, b) -> Printf.sprintf "%s ⊢ %s <: %s" gamma (pp_rtyp a) (pp_rtyp b)
      | JVC ->
          "⊨ " ^ (match Option.map Lazy.force n.j_vc with
                  | Some s -> s
                  | None -> "(deferred as a proof obligation; no SMT query issued)")
      | JNote s -> s
    in
    let st = status_s n in
    let left = first ^ judgment ^ (if st = "" then "" else "   " ^ st) in
    (* Subtyping steps (base or function types) are shown without a rule
       label: the "<:" in the judgment already says what it is. *)
    if n.j_rule = "S-Base" || n.j_rule = "S-Fun" then emit left
    else begin
      let pad = max 2 (trace_rule_column - Pretty.utf8_length left) in
      emit (left ^ String.make pad ' ' ^ "(" ^ n.j_rule ^ ")")
    end;
    let children = List.rev n.j_children in
    let cont = rest ^ (if children = [] then "   " else "│  ") in
    List.iter (fun d -> emit (cont ^ "where " ^ d)) (List.rev !defs);
    let k = List.length children in
    List.iteri (fun i c ->
      if i = k - 1 then render c (rest ^ "└─ ") (rest ^ "   ")
      else render c (rest ^ "├─ ") (rest ^ "│  ")) children
  in
  Buffer.add_string buf trace_legend;
  List.iter (fun root -> emit ""; render root "" "") (List.rev !trace_roots);
  Buffer.contents buf

(* --verbose: the same trace, as a short path-by-path log.
   No rule names, no Γ names, no synthesis steps. What remains:
     - each new assumption, when it enters scope (a binding x : τ, or a path
       guard shown as "when φ"), indented by how deep the path is;
     - each proof obligation e ⇐ τ (the T-Sub leaves) with its verdict;
     - a non-trivial subtyping that is not under one of those (e.g. a call
       argument whose parameter type is refined);
     - the SMT query, only when it is not valid.
   Trivial conjuncts x = x are dropped from what is printed. *)
let rec drop_trivial_conjuncts e =
  match e with
  | EAnnot (e', _) -> drop_trivial_conjuncts e'
  | EBinOp (And, a, b) ->
      (match drop_trivial_conjuncts a, drop_trivial_conjuncts b with
       | EBool true, b' -> b'
       | a', EBool true -> a'
       | a', b' -> EBinOp (And, a', b'))
  | EBinOp (Eq, a, b) when Pretty.pp_expr a = Pretty.pp_expr b -> EBool true
  | _ -> e

let tidy_rtyp t =
  let rec clean = function
    | RRefined (v, b, p) -> RRefined (v, b, drop_trivial_conjuncts p)
    | RArrow (x, a, r) -> RArrow (x, clean a, clean r)
  in
  pp_rtyp (clean t)

let tidy_ctx_entry (x, t) =
  match t with
  | RRefined (_, RBool, p) when is_guard_entry (x, t) ->
      (match drop_trivial_conjuncts p with
       | EBool true -> None
       | p' -> Some ("when " ^ Pretty.pp_pred p'))
  | _ -> Some (x ^ " : " ^ tidy_rtyp t)

let render_trace_verbose () =
  let buf = Buffer.create 2048 in
  let emit s = Buffer.add_string buf s; Buffer.add_char buf '\n' in
  let width = 60 in
  let expr_s e = Pretty.truncate width (Pretty.pp_expr e) in
  let mark n =
    match n.j_status with
    | JOk -> "✓"
    | JFail "" -> "✗ invalid"
    | JFail m -> "✗ " ^ m
    | JUnknown "" -> "? unknown"
    | JUnknown m -> "? " ^ m
    | JPending -> ""
  in
  let failed n = match n.j_status with JFail _ | JUnknown _ -> true | _ -> false in
  let rec any_failed n = failed n || List.exists any_failed n.j_children in
  let line indent s = emit (String.make (2 * indent) ' ' ^ s) in
  let mark_column = 80 in
  let marked indent s m =
    let pad = max 2 (mark_column - 2 * indent - Pretty.utf8_length s) in
    line indent (s ^ String.make pad ' ' ^ m)
  in
  (* Only the VC under a failed obligation is worth the screen space. *)
  let rec show_failed_vcs indent n =
    List.iter (fun c ->
      match c.j_subject with
      | JVC when failed c ->
          (match Option.map Lazy.force c.j_vc with
           | Some s -> line indent ("SMT query: ⊨ " ^ s)
           | None -> ())
      | _ -> show_failed_vcs indent c) (List.rev n.j_children)
  in
  let trivial_target = function
    | RRefined (_, _, p) -> drop_trivial_conjuncts p = EBool true
    | RArrow _ -> false
  in
  (* [seen]: the context entries already printed on this path. *)
  let rec walk indent seen n =
    let entries = List.rev n.j_ctx in
    let fresh = List.filter (fun e -> not (List.mem (pp_ctx_entry e) seen)) entries in
    let seen = seen @ List.map pp_ctx_entry fresh in
    let shown = List.filter_map tidy_ctx_entry fresh in
    List.iter (line indent) shown;
    let indent = if shown = [] then indent else indent + 1 in
    match n.j_subject with
    | JCheck (e, t) when n.j_rule = "T-Sub" ->
        marked indent (expr_s e ^ " ⇐ " ^ tidy_rtyp t) (mark n);
        if failed n then show_failed_vcs (indent + 1) n
    | JSub (a, b) ->
        if failed n || not (trivial_target b) then begin
          marked indent (tidy_rtyp a ^ " <: " ^ tidy_rtyp b) (mark n);
          if failed n then show_failed_vcs (indent + 1) n
        end
    | JVC ->
        (* A VC outside any subtyping step: an obligation in its own right. *)
        let s = match Option.map Lazy.force n.j_vc with Some s -> s | None -> "(deferred)" in
        marked indent ("⊨ " ^ Pretty.truncate width s) (mark n)
    | JNote s -> line indent ("note: " ^ s)
    | JSynth e | JCheck (e, _) ->
        let children = List.rev n.j_children in
        (* An error raised here and not by any step below it. *)
        if failed n && not (List.exists any_failed children) then
          marked indent (expr_s e) (mark n);
        (* Entries that every branch adds (e.g. the scrutinee of a match) are
           printed once here instead of once per branch. *)
        let scoped = List.filter (fun c -> match c.j_subject with
          | JCheck _ -> true | _ -> false) children in
        let common = match scoped with
          | [] | [_] -> []
          | c :: cs ->
              List.filter (fun e ->
                let s = pp_ctx_entry e in
                not (List.mem s seen)
                && List.for_all (fun c' ->
                     List.exists (fun e' -> pp_ctx_entry e' = s) c'.j_ctx) cs)
                (List.rev c.j_ctx)
        in
        let seen = seen @ List.map pp_ctx_entry common in
        let shown = List.filter_map tidy_ctx_entry common in
        List.iter (line indent) shown;
        let indent = if shown = [] then indent else indent + 1 in
        List.iter (walk indent seen) children
  in
  List.iter (fun root ->
    (match root.j_subject with
     | JCheck (e, t) ->
         emit ("Checking  " ^ expr_s e);
         emit ("against   " ^ tidy_rtyp t)
     | _ -> ());
    emit "";
    walk 0 [] root) (List.rev !trace_roots);
  Buffer.contents buf


let rec subst_expr x replacement target =
  let target = strip_annot target in
  match target with
  | EVar v -> if v = x then replacement else target
  | EInt _ | EBool _ -> target
  | EBinOp (op, e1, e2) ->
      EBinOp (op, subst_expr x replacement e1, subst_expr x replacement e2)
  | EApp (e1, e2) ->
      EApp (subst_expr x replacement e1, subst_expr x replacement e2)
  | EIf (c, t, e) ->
      EIf (subst_expr x replacement c, subst_expr x replacement t, subst_expr x replacement e)
  | EFun (p, body) ->
      if p = x then target else EFun (p, subst_expr x replacement body)
  | ELet (v, e1, e2) ->
      let e1' = subst_expr x replacement e1 in
      if v = x then ELet (v, e1', e2)
      else ELet (v, e1', subst_expr x replacement e2)
  | ELetRec (f, body, rest, c) ->
      if f = x then ELetRec (f, body, subst_expr x replacement rest, c)
      else ELetRec (f, subst_expr x replacement body, subst_expr x replacement rest, c)
  | ECtor (n, args) -> ECtor (n, List.map (subst_expr x replacement) args)
  | EMatch (e, cases) ->
      let e' = subst_expr x replacement e in
      let cases' = List.map (fun (n, vars, body) ->
        if List.mem x vars then (n, vars, body)
        else (n, vars, subst_expr x replacement body)
      ) cases in
      EMatch (e', cases')
  | EAnnot (e, t) -> EAnnot (subst_expr x replacement e, t)
  | EForall (vs, body) ->
      if List.mem x vs then EForall (vs, body)
      else EForall (vs, subst_expr x replacement body)
  | EPair (a, b) -> EPair (subst_expr x replacement a, subst_expr x replacement b)
  | EFst e -> EFst (subst_expr x replacement e)
  | ESnd e -> ESnd (subst_expr x replacement e)
  | EArrayMake (n, v) -> EArrayMake (subst_expr x replacement n, subst_expr x replacement v)
  | EArrayGet (a, i) -> EArrayGet (subst_expr x replacement a, subst_expr x replacement i)
  | EArraySet (a, i, v) -> EArraySet (subst_expr x replacement a, subst_expr x replacement i, subst_expr x replacement v)
  | EArrayLen a -> EArrayLen (subst_expr x replacement a)
  | EMatchFail -> EMatchFail

let extract_path_from_ctx ctx =
  List.fold_left (fun acc (x, t) ->
    match t with
    | RRefined(v, RBool, p) when x = "_" ->
        let f = Logic.expr_to_formula (subst_expr v (EBool true) p) in
        Logic.FBinOp(Logic.And, acc, f)

    | RRefined(v, RInt, p) when p <> EBool true ->
        let f = Logic.expr_to_formula (subst_expr v (EVar x) p) in
        Logic.FBinOp(Logic.And, acc, f)
    | RRefined(v, RUserType _, p) when p <> EBool true ->
        let f = Logic.expr_to_formula (subst_expr v (EVar x) p) in
        Logic.FBinOp(Logic.And, acc, f)
    | _ -> acc
  ) Logic.FTrue ctx

let rec subst_in_type x replacement_expr t =
  match t with
  | RRefined (v, b, p) ->
      let v_fresh = fresh_name "v" in
      let p_renamed = subst_expr v (EVar v_fresh) p in
      RRefined (v_fresh, b, subst_expr x replacement_expr p_renamed)
  | RArrow (param, t_in, t_out) ->
      let t_in' = subst_in_type x replacement_expr t_in in
      if param = x then RArrow (param, t_in', t_out)
      else if subst_expr param (EVar "__occurs_probe__") replacement_expr
              <> replacement_expr then begin
        (* Capture-avoiding: the replacement mentions this binder (e.g.
           the call `alternate ys xs'` against `xs:list → ys:list → τ`
           would turn [xs := ys] into a reference to the inner `ys`), so
           rename the binder first. *)
        let param' = fresh_name param in
        let t_out' = subst_in_type param (EVar param') t_out in
        RArrow (param', t_in', subst_in_type x replacement_expr t_out')
      end
      else RArrow (param, t_in', subst_in_type x replacement_expr t_out)

let rec basetype_to_rtyp (bt : basetype) : rtyp =
  match bt with
  | RInt -> RRefined("v", RInt, EBool true)
  | RBool -> RRefined("v", RBool, EBool true)
  | RUserType s -> RRefined("v", RUserType s, EBool true)
  | RList bt -> RRefined("v", RList bt, EBool true)
  | RPair (t1, t2) -> RRefined("v", RPair(t1, t2), EBool true)
  | RArray bt -> RRefined("v", RArray bt, EBool true)
  | RVar s -> RRefined("v", RVar s, EBool true)
  | RArrow(t1, t2) ->
      let param = "x" in
      RArrow(param, basetype_to_rtyp t1, basetype_to_rtyp t2)

let expr_to_formula e = Logic.expr_to_formula e

let rec get_free_vars e =
  let e = strip_annot e in
  match e with
  | EVar v -> [v]
  | EInt _ | EBool _ -> []
  | EBinOp(_, l, r) -> (get_free_vars l) @ (get_free_vars r)
  | EIf(c, t, f) -> (get_free_vars c) @ (get_free_vars t) @ (get_free_vars f)
  | EApp(l, r) -> (get_free_vars l) @ (get_free_vars r)
  | ELet(x, rhs, body) ->
      (get_free_vars rhs) @ (List.filter (fun v -> v <> x) (get_free_vars body))
  | EFun(x, body) -> List.filter (fun v -> v <> x) (get_free_vars body)
  | ECtor(_, args) -> List.flatten (List.map get_free_vars args)
  | EMatch(e, cases) ->
      (get_free_vars e) @ List.flatten (List.map (fun (_, vars, body) ->
        List.filter (fun v -> not (List.mem v vars)) (get_free_vars body)
      ) cases)
  | ELetRec(f, body, rest, _) ->
      (* Arguments are embedded in nested EFun inside body — EFun's own
         get_free_vars case removes them from the free variable set *)
      let body_fv = List.filter (fun v -> v <> f) (get_free_vars body) in
      let rest_fv = List.filter (fun v -> v <> f) (get_free_vars rest) in
      body_fv @ rest_fv
  | EAnnot (e, _) -> get_free_vars e
  | EForall (vs, body) ->
      List.filter (fun v -> not (List.mem v vs)) (get_free_vars body)
  | EPair (a, b) -> (get_free_vars a) @ (get_free_vars b)
  | EFst e -> get_free_vars e
  | ESnd e -> get_free_vars e
  | EArrayMake (n, v) -> (get_free_vars n) @ (get_free_vars v)
  | EArrayGet (a, i) -> (get_free_vars a) @ (get_free_vars i)
  | EArraySet (a, i, v) -> (get_free_vars a) @ (get_free_vars i) @ (get_free_vars v)
  | EArrayLen a -> get_free_vars a
  | EMatchFail -> []


let rec is_pure e =
  let e = strip_annot e in
  match e with
  | EInt _ | EBool _ | EVar _ -> true
  | EBinOp(_, l, r) -> is_pure l && is_pure r
  | EIf(c, t, e) -> is_pure c && is_pure t && is_pure e
  | ECtor(_, args) -> List.for_all is_pure args
  | EFun (_, body) -> is_pure body
  | EApp(EVar _f, r) -> is_pure r
  | EApp(l, r) -> is_pure l && is_pure r
  | EAnnot (e, _) -> is_pure e
  | ELet (_, rhs, body) -> is_pure rhs && is_pure body
  | ELetRec (_, fn_body, rest, _) -> is_pure fn_body && is_pure rest
  | EMatch(scrut, cases) ->
      is_pure scrut &&
      List.for_all (fun (_, _, body) -> is_pure body) cases
  | EForall (_, body) -> is_pure body
  | EPair (a, b) -> is_pure a && is_pure b
  | EFst e -> is_pure e
  | ESnd e -> is_pure e
  | EArrayMake (n, v) -> is_pure n && is_pure v
  | EArrayGet (a, i) -> is_pure a && is_pure i
  | EArraySet (a, i, v) -> is_pure a && is_pure i && is_pure v
  | EArrayLen a -> is_pure a
  | EMatchFail -> true


let rec extract_equality target_var p =
  let p = strip_annot p in
  match p with
  | EBinOp (Eq, EVar v, e) when v = target_var -> Some e
  | EBinOp (Eq, e, EVar v) when v = target_var -> Some e
  | EBinOp (And, p1, p2) ->
      (match extract_equality target_var p1 with
       | Some e -> Some e
       | None -> extract_equality target_var p2)
  | _ -> None

let join_types t1 t2 =
  match (t1, t2) with
  | (RRefined(_, b1, p1), RRefined(_, b2, p2)) when b1 = b2 ->
      let p1' = subst_expr "v" (EVar "v") p1 in
      let p2' = subst_expr "v" (EVar "v") p2 in
      RRefined("v", b1, EBinOp(Or, p1', p2'))
  | _ -> t1


let clean_z3_value raw_val =
  let s = String.trim raw_val in
  if String.length s > 4
     && s.[0] = '('
     && String.sub s 0 3 = "(- "
     && s.[String.length s - 1] = ')'
  then
    let inner = String.trim (String.sub s 3 (String.length s - 4)) in
    let all_digits str =
      String.length str > 0 &&
      (let ok = ref true in
       String.iter (fun c -> if c < '0' || c > '9' then ok := false) str;
       !ok)
    in
    if all_digits inner then "-" ^ inner else s
  else s

let parse_z3_raw_output input_str =
  let buf = Buffer.create (String.length input_str) in
  let prev_space = ref true in
  String.iter (fun c ->
    if c = ' ' || c = '\n' || c = '\r' || c = '\t' then begin
      if not !prev_space then Buffer.add_char buf ' ';
      prev_space := true
    end else begin
      Buffer.add_char buf c;
      prev_space := false
    end
  ) input_str;
  let norm = Buffer.contents buf in
  let len  = String.length norm in

  let read_token pos =
    if pos >= len then None
    else if norm.[pos] = '(' then begin
      let depth   = ref 0 in
      let in_pipe = ref false in
      let i       = ref pos in
      while !i < len && (!depth > 0 || !i = pos) do
        let c = norm.[!i] in
        if c = '|' then in_pipe := not !in_pipe
        else if not !in_pipe then
          (if c = '(' then incr depth else if c = ')' then decr depth);
        incr i
      done;
      if !depth = 0 then Some (String.sub norm pos (!i - pos), !i)
      else None
    end else begin
      let in_pipe = ref false in
      let i       = ref pos in
      while !i < len &&
            (norm.[!i] <> ' '  || !in_pipe) &&
            (norm.[!i] <> ')'  || !in_pipe) do
        if norm.[!i] = '|' then in_pipe := not !in_pipe;
        incr i
      done;
      if !i > pos then Some (String.sub norm pos (!i - pos), !i)
      else None
    end
  in

  let marker = "define-fun " in
  let mlen   = String.length marker in
  let find_next start =
    let found = ref None in
    let i     = ref start in
    while !found = None && !i + mlen <= len do
      if String.sub norm !i mlen = marker then found := Some !i
      else incr i
    done;
    !found
  in

  let rec loop pos acc =
    match find_next pos with
    | None -> acc
    | Some mpos ->
        let p = ref (mpos + mlen) in
        let name_start = !p in
        while !p < len && norm.[!p] <> ' ' do incr p done;
        let name = String.sub norm name_start (!p - name_start) in
        if !p < len then incr p;
        if !p + 2 <= len && norm.[!p] = '(' && norm.[!p + 1] = ')' then begin
          p := !p + 2;
          if !p < len && norm.[!p] = ' ' then incr p;
          while !p < len && norm.[!p] <> ' ' do incr p done;
          if !p < len && norm.[!p] = ' ' then incr p;
          match read_token !p with
          | Some (raw_value, next_pos) ->
              let value = clean_z3_value raw_value in
              loop next_pos ((name, value) :: acc)
          | None -> loop (mpos + 1) acc
        end else
          loop (mpos + 1) acc
  in
  loop 0 []



let compare_z3_names n1 n2 =
  let len1 = String.length n1 in
  let len2 = String.length n2 in
  if len1 <> len2 then compare len1 len2
  else compare n1 n2

let cex_ctor_head v =
  let v = String.trim v in
  if String.length v = 0 then None
  else if v.[0] = '(' then
    let inner = String.trim (String.sub v 1 (String.length v - 1)) in
    if String.length inner > 0 && inner.[0] = '|' then
      (match String.index_opt (String.sub inner 1 (String.length inner - 1)) '|' with
       | Some i -> Some (String.sub inner 1 i)
       | None   -> None)
    else
      let stop = (try String.index inner ' ' with Not_found -> String.length inner) in
      Some (String.sub inner 0 stop)
  else if String.length v >= 2 && v.[0] = '|' && v.[String.length v - 1] = '|' then
    Some (String.sub v 1 (String.length v - 2))
  else
    Some v

let cex_consistent_with_ctx (ctx : ctx) (cex_list : (string * string) list) : bool =
  let tbl = Hashtbl.create 8 in
  List.iter (fun (k, v) -> Hashtbl.replace tbl k v) cex_list;
  let check_atom p =
    match p with
    | EBinOp(Eq, EVar x, ECtor(expected, _))
    | EBinOp(Eq, ECtor(expected, _), EVar x) ->
        (match Hashtbl.find_opt tbl x with
         | Some cex_val ->
             (match cex_ctor_head cex_val with
              | Some actual -> actual = expected
              | None        -> true)
         | None -> true)
    | _ -> true
  in
  let rec walk p = match p with
    | EBinOp(And, p1, p2) -> walk p1 && walk p2
    | _ -> check_atom p
  in
  List.for_all (fun (_, ty) ->
    match ty with
    | RRefined(_, RBool, p) -> walk p
    | _                     -> true
  ) ctx


let find_ret_var p1 =
  let rec go e = match strip_annot e with
    | EBinOp(Eq, EVar v, _) -> Some v
    | EBinOp(And, e1, _)    -> go e1
    | _                     -> None
  in
  match go p1 with Some v -> v | None -> "v"


let abstract_ho_apps (var_types : (string * basetype) list) (formula : Logic.formula)
    : Logic.formula * (string * basetype) list =
  let ho_vars =
    List.filter_map (fun (k, _) ->
      let suffix = "::ret" in
      let slen = String.length suffix in
      let klen = String.length k in
      if klen > slen && String.sub k (klen - slen) slen = suffix
      then Some (String.sub k 0 (klen - slen))
      else None
    ) var_types
  in
  if ho_vars = [] then (formula, [])
  else begin
    let fresh_map : (string, string) Hashtbl.t = Hashtbl.create 4 in
    let extra_vars = ref [] in
    let rec go = function
      | Logic.FApp(name, args) ->
          let args' = List.map go args in
          let has_ho = List.exists (function
            | Logic.FVar v -> List.mem v ho_vars
            | _ -> false) args' in
          if has_ho then begin
            let key = name ^ "(" ^
              String.concat "," (List.map Logic.string_of_formula args') ^ ")" in
            let fresh_v = match Hashtbl.find_opt fresh_map key with
              | Some v -> v
              | None ->
                  let v = fresh_name "ho" in
                  let sort = match List.assoc_opt (name ^ "::ret") var_types with
                    | Some t -> t | None -> RInt
                  in
                  extra_vars := (v, sort) :: !extra_vars;
                  Hashtbl.add fresh_map key v; v
            in
            Logic.FVar fresh_v
          end else Logic.FApp(name, args')
      | Logic.FBinOp(op, l, r) -> Logic.FBinOp(op, go l, go r)
      | Logic.FNot f            -> Logic.FNot (go f)
      | Logic.FIte(c, t, e)     -> Logic.FIte(go c, go t, go e)
      | Logic.FForall(bvs, b)   -> Logic.FForall(bvs, go b)
      | Logic.FCtor(c, args)     -> Logic.FCtor(c, List.map go args)
      | Logic.FField(c, i, e)    -> Logic.FField(c, i, go e)
      | Logic.FIsA(c, e)         -> Logic.FIsA(c, go e)
      | f -> f
    in
    let f' = go formula in
    (f', !extra_vars)
  end

let abstract_recursive_apps rec_fnames var_types _p1 query =
  if rec_fnames = [] then (query, query, [])
  else begin
    let app_map : (string, string) Hashtbl.t = Hashtbl.create 4 in
    let extra_vars = ref [] in
    let extra_eqs = ref [] in
    let rec go = function
      | Logic.FApp(f, args) when List.mem f rec_fnames ->
          let args' = List.map go args in
          let key = f ^ "(" ^
            String.concat "," (List.map Logic.string_of_formula args') ^ ")" in
          (* Only record "fresh_v = f(args)" the FIRST time this exact
             call is seen (the app_map cache-miss case) — this same
             syntactic call can recur many times across a query (e.g.
             once via `assumption`'s own copy of a ctx-bound variable's
             refinement, again via p1_logic directly since ctx binds
             that same refinement, again via ctx_enriched's free-var
             closure over p1) and previously added a fresh duplicate
             "rec8 = zip(xrest,yrest)" conjunct EVERY time, regardless
             of cache hit/miss — confirmed via data/zip.ml, whose actual
             query formula for its recursive branch had this exact
             equality repeated 6 times. Purely redundant (a duplicate
             conjunct adds no information), but needlessly inflates
             formula size for every call site with >1 syntactic
             occurrence, which is the common case for any inductive
             check referencing the recursive call from more than one of
             the several ctx/assumption copies. *)
          let fresh_v = match Hashtbl.find_opt app_map key with
            | Some v -> v
            | None ->
                let v = fresh_name "rec" in
                let sort = match List.assoc_opt (f ^ "::ret") var_types with
                  | Some (RList (RVar _)) -> RList RInt  (* poly list → concrete list *)
                  | Some (RVar _)         -> RInt
                  | Some t                -> t
                  | None                  -> RInt
                in
                extra_vars := (v, sort) :: !extra_vars;
                Hashtbl.add app_map key v;
                let original_app = Logic.FApp(f, args') in
                extra_eqs := Logic.FBinOp(Logic.Eq, Logic.FVar v, original_app) :: !extra_eqs;
                v
          in
          Logic.FVar fresh_v
      | Logic.FBinOp(op, l, r) -> Logic.FBinOp(op, go l, go r)
      | Logic.FNot f            -> Logic.FNot (go f)
      | Logic.FForall(bvs, b)   -> Logic.FForall(bvs, go b)
      | Logic.FCtor(c, args)    -> Logic.FCtor(c, List.map go args)
      | f -> f
    in
    let query' = go query in
    let query_with_eqs = match query' with
      | Logic.FBinOp(Logic.Implies, antecedent, consequent) ->
          let new_antecedent = List.fold_left (fun acc eq ->
            Logic.FBinOp(Logic.And, acc, eq)) antecedent !extra_eqs
          in
          Logic.FBinOp(Logic.Implies, new_antecedent, consequent)
      | _ -> query'
    in
    (* query' keeps each recursive call abstracted as its fresh variable
       (constrained only by the inductive hypothesis), without the
       "rec = f(args)" link to f's Z3 definition. *)
    (query_with_eqs, query', !extra_vars)
  end


(* ------------------------------------------------------------------ *)
(* Canonical basetype -> Z3 sort string.  Single source of truth used  *)
(* everywhere sorts are needed as strings.                             *)
(* ------------------------------------------------------------------ *)
let rec basetype_to_sort_str (bt : basetype) : string =
  match bt with
  | RInt           -> "Int"
  | RBool          -> "Bool"
  | RUserType s    -> s
  | RList(RUserType e) -> e ^ "_list"
  | RList(RVar _)  -> "list"   (* polymorphic list ↦ the concrete 'list' Z3 sort *)
  (* Plain "int list" is registered under the bare "list" sort name
     throughout this project (same sort as the RVar case above, not a
     separate "Int_list") — without this, the generic RList fallback
     below recurses into basetype_to_sort_str RInt = "Int" (capitalized,
     since that's the right name for a bare Int value) and wrongly
     produces "Int_list", which was never registered under that name.
     A real, previously-undetected bug: any helper function returning
     "int list" and declared uninterpreted via this path (i.e. one with
     its own @@ensures) silently fell back to sort Int for its return
     value, corrupting any caller that embeds a call to it — confirmed
     via data/lazyqueue.ml's `reverse`/`reverse_aux`. *)
  | RList RInt     -> "list"
  | RList bt2      -> basetype_to_sort_str bt2 ^ "_list"
  | RPair (t1, t2) ->
      let rec comp_name bt = match bt with
        | RInt -> "int" | RBool -> "bool" | RUserType n -> n
        | RList t -> comp_name t ^ "_list"
        | RPair (a, b) -> Printf.sprintf "pair_%s_%s" (comp_name a) (comp_name b)
        | _ -> "elem"
      in
      Printf.sprintf "pair_%s_%s" (comp_name t1) (comp_name t2)
  (* Was hardcoded "array_int" regardless of the element type — matches
     Logic.type_to_sort's own "array_<elem>" naming convention now
     (Logic.sort_component_name is the exact same lowercase-int/bool
     convention used here locally as "comp_name" above, just externally
     visible), so a non-int array (e.g. RArray (RUserType "bucket"))
     resolves to the correct, actually-registered sort name instead of
     silently colliding with (or falling back to) the int array one. *)
  | RArray elem_bt -> "array_" ^ Logic.sort_component_name elem_bt
  | RVar _         -> "Int"   (* bare type variable defaults to Int *)
  | RArrow _       -> "Int"   (* function types not first-class in Z3 *)

(* True when bt has a concrete Z3 sort (can be declared as a variable) *)
let bt_is_z3_sortable = function
  | RInt | RBool | RUserType _ | RList _ | RPair _ | RArray _ -> true
  | _ -> false

(* True when `e` contains an application of an ord_*/cross_* predicate
   (ord_list, ord_<type>, ord_left_<type>, ord_right_<type>, cross_<type>
   -- this project's own naming convention for the ternary/quaternary
   "ordering position" shape-predicate family, see solver.ml's own "GENERATE
   ORD BODY" section) whose FIRST argument is the bare variable
   `target_name`.

   Motivates a real, confirmed soundness bug: check_implication_impl's own
   "grounded fallback" (see its own V_Unknown branch, a few hundred lines
   below) concretises any free ADT-typed witness variable to a small,
   DEPTH-1 value (a list with an immediately-Nil tail, or equivalent) so
   membership predicates over it can be evaluated concretely. That's fine
   for mem_*/len_*/sorted_* -- a depth-1 list can genuinely satisfy or
   refute those -- but every ord_*/cross_* predicate's own recursive
   definition structurally CANNOT be satisfied by a depth-1 value (it
   needs at least one element AND something reachable after/beside it --
   see the recursive base case: an empty tail/no-sibling-subtree always
   makes it false). Concretising a variable this way before checking a
   goal that needs ord_*/cross_* to be SATISFIABLE (not just decidable)
   makes the antecedent of an implication vacuously false regardless of
   what the real, unconstrained value could be -- confirmed concretely:
   "forall u w, ord_list l u w ==> ord_list l w u" (l free, no other
   constraint) reports valid from BOTH sides of the implication (i.e. for
   the claim AND its negation) when l gets pinned to a 1-element list,
   even though the real, general claim is false (a 2-element list is a
   genuine counterexample) -- confirmed via a raised verification budget
   (12.5x) making no difference, ruling out a timeout explanation; this is
   a structural gap in what depth-1 concretisation can even express, not
   a search-effort problem.

   Deliberately a plain, best-effort recursive walk over Ast.expr (not
   Logic.formula -- p2_grounded is still Ast.expr at the point this is
   used) that falls back to `false` (i.e. "don't detect, use the existing
   depth-1 behavior") on any shape it doesn't specifically recognize --
   this can only ever WIDEN the concretisation depth used for a variable,
   never change what a query's own eventual answer is by itself, so a
   missed detection just leaves today's existing (if occasionally too
   shallow) behavior unchanged rather than risking an incorrect deeper
   construction. *)
let rec expr_uses_ord_call_on target_name e =
  let is_ord_or_cross fname =
    (String.length fname >= 4 && String.sub fname 0 4 = "ord_")
    || (String.length fname >= 6 && String.sub fname 0 6 = "cross_")
  in
  let rec collect_app_chain e acc =
    match e with
    | EApp(f, arg) -> collect_app_chain f (arg :: acc)
    | _ -> (e, acc)
  in
  let head_matches =
    match collect_app_chain e [] with
    | (EVar fname, first_arg :: _) when is_ord_or_cross fname ->
        (match first_arg with EVar v -> v = target_name | _ -> false)
    | _ -> false
  in
  if head_matches then true
  else
    let rec_call = expr_uses_ord_call_on target_name in
    match e with
    | EInt _ | EBool _ | EVar _ | EMatchFail -> false
    | EBinOp(_, a, b) -> rec_call a || rec_call b
    | EIf(a, b, c) -> rec_call a || rec_call b || rec_call c
    | EFun(_, b) -> rec_call b
    | EApp(a, b) -> rec_call a || rec_call b
    | ELet(_, a, b) -> rec_call a || rec_call b
    | ELetRec(_, a, b, _) -> rec_call a || rec_call b
    | EPair(a, b) -> rec_call a || rec_call b
    | EFst a | ESnd a -> rec_call a
    | EArrayMake(a, b) | EArrayGet(a, b) -> rec_call a || rec_call b
    | EArraySet(a, b, c) -> rec_call a || rec_call b || rec_call c
    | EArrayLen a -> rec_call a
    | ECtor(_, args) -> List.exists rec_call args
    | EMatch(scrut, branches) ->
        rec_call scrut || List.exists (fun (_, _, b) -> rec_call b) branches
    | EAnnot(e, _) -> rec_call e
    | EForall(_, b) -> rec_call b

let check_implication_impl ctx p1 p2 =
  log "[Debug] check_implication: p2 = %s\n" (expr_to_string p2);
  let var_types =
      (* Fully general extraction: any basetype with a concrete Z3 sort
         is included.  Arrow types contribute their return sort as
         "fname::ret" so abstract_ho_apps can build correct stubs. *)
      let seen = Hashtbl.create 16 in
      List.filter_map (fun (x, t) ->
        let entry =
          match t with
          | RRefined (_, bt, _) when bt_is_z3_sortable bt ->
              Some (x, bt)
          | RRefined (_, RVar _, _) ->
              Some (x, RInt)   (* free type variables → Int *)
          | RArrow _ as arr ->
              let rec final_bt = function
                | RArrow(_, _, t) -> final_bt t
                | RRefined(_, bt, _) when bt_is_z3_sortable bt -> Some bt
                | RRefined(_, RVar _, _) -> Some RInt
                | _ -> None
              in
              (match final_bt arr with
               | Some bt -> Some (x ^ "::ret", bt)
               | None    -> None)
          | _ -> None
        in
        match entry with
        | Some (name, _) when name = "_" -> None
        | Some (name, _) when Hashtbl.mem seen name -> None
        | Some (name, bt) ->
            Hashtbl.add seen name ();
            Some (name, bt)
        | None -> None
      ) ctx
      |> List.filter (fun (name, _) ->
          not (Hashtbl.mem Logic.registered_functions name))
    in
    if !sub_spec_mode then begin
    if !spec_check_mode then begin
      let body_vars = List.filter (fun (n, _) ->
        n <> "_" && not (String.contains n ':')
        && not (Hashtbl.mem Logic.registered_functions n)
      ) ctx in
      if List.length body_vars > 0 then begin
      let path = extract_path_from_ctx ctx in
      let holds = Logic.expr_to_formula p1 in
      proof_obligations := {
        po_id       = fresh_po_id ();
        po_label    = expr_to_string p2;
        po_path     = path;
        po_holds    = holds;
        po_goal     = Logic.expr_to_formula p2;
        po_kind     = ReturnPoint;
        po_vartypes = var_types;
        po_ret_var  = !current_ret_var;
      } :: !proof_obligations
      end
    end;
    Valid
  end else begin
    (* Skip trivially-true refinements (plain, unconstrained parameters —
       the common case, e.g. `l : {v:tree | true}`) entirely, rather than
       including a bare FTrue conjunct for each one. Purely a formula-size
       optimization (P && true = P, so this can't change what's provable)
       but a real one: confirmed via data/rb_tree.ml's `remove_aux_tree`
       (many plain int/tree/color parameters accumulated across its
       nested match branches) that the unfiltered antecedent contained
       EIGHT bare `true` conjuncts in a row, on top of the genuinely
       useful ones — pure formula bloat Z3 has to parse/preprocess on
       every check for no benefit. extract_path_from_ctx (above) already
       has this same "skip when p = EBool true" filter for its own,
       separate ctx-to-formula path; check_implication's own — used by
       the main, non-deferred verification path — didn't. *)
    let ctx_formulas = List.filter_map (fun (x, t) ->
      match t with
      | RRefined(v, _, p) ->
          (match subst_expr v (EVar x) p |> expr_to_formula with
           | FTrue -> None
           | FBinOp(Eq, a, b) when Logic.string_of_formula a = Logic.string_of_formula b -> None
           | f -> Some f)
      | _ -> None
    ) ctx in
    let assumption = List.fold_left (fun acc f -> FBinOp(And, acc, f)) FTrue ctx_formulas in
    let p1_logic = Logic.simplify_mem_ctors (expr_to_formula p1) in
    let p2_logic = Logic.simplify_mem_ctors (expr_to_formula p2) in
    let raw_query = FBinOp(Implies, FBinOp(And, assumption, p1_logic), p2_logic) in
    let raw_query = Logic.simplify_int_lit_tautologies raw_query in
    log "[Debug] vartypes before filter: [%s]\n"
      (String.concat "; " (List.map (fun (n, t) -> n ^ ":" ^ base_type_to_string t) var_types));
    let var_types = List.filter (fun (name, _) ->
      not (Hashtbl.mem Logic.registered_functions name)
    ) var_types in
    log "[Debug] vartypes after filter: [%s]\n"
      (String.concat "; " (List.map (fun (n, t) -> n ^ ":" ^ base_type_to_string t) var_types));
    if !explain then trace_set_vc (lazy (pp_vc var_types raw_query));
    let query, ho_extras = abstract_ho_apps var_types raw_query in
    let var_types = var_types @ ho_extras in
    let rec_fnames = List.filter_map (fun (k, _) ->
      let s = "::ret" in
      let klen = String.length k and slen = String.length s in
      if klen > slen && String.sub k (klen - slen) slen = s then
        let fname = String.sub k 0 (klen - slen) in
        if Hashtbl.mem global_fn_env fname then Some fname else None
      else None
    ) var_types in
    let query, query_ih_only, rec_extras =
      abstract_recursive_apps rec_fnames var_types p1_logic query in
    let var_types = var_types @ rec_extras in
    (* Try the inductive hypothesis alone first. The link to the recursive
       definition is only needed when a proof must unfold it, and with it
       Z3 can loop past its own timeout: a define-fun-rec such as
       list_max(x) = if hd x > list_max (tl x) then hd x else list_max (tl x)
       plus "r = list_max t" for a free t hangs z3 4.15/4.16 even at -t:500. *)
    if rec_extras <> [] && Solver.prove_quick var_types query_ih_only then Valid
    else
    match Solver.check_validity ~use_fallback:false var_types query with
    | Solver.V_Valid -> Valid
    | Solver.V_Invalid (_model_msg, assignments) ->
        (* assignments is already (string * string) list with original variable names
           (thanks to solver's extract_model_assignments). We still apply name_map
           resolution for ho/rec auxiliary variables and filter them out. *)
        let aux_source_names =
          List.fold_left (fun acc (name, _) ->
            let src = match Hashtbl.find_opt name_map name with
              | Some s -> s | None -> name
            in
            StringSet.add src acc
          ) StringSet.empty (ho_extras @ rec_extras)
        in
        let best_candidates = Hashtbl.create 10 in
        List.iter (fun (var, value) ->
          (* Resolve var (already original name from solver) through name_map
             to get the final source name for grouping. *)
          let source_name =
            match Hashtbl.find_opt name_map var with
            | Some s -> s
            | None -> var
          in
          match Hashtbl.find_opt best_candidates source_name with
          | None -> Hashtbl.add best_candidates source_name (var, value)
          | Some (existing_var, _) ->
              if compare_z3_names var existing_var < 0 then
                Hashtbl.replace best_candidates source_name (var, value)
        ) assignments;
        let clean_cex = Hashtbl.fold (fun source_key (_, value) acc ->
          if StringSet.mem source_key aux_source_names then acc
          else (source_key, value) :: acc
        ) best_candidates [] in
        if cex_consistent_with_ctx ctx clean_cex then begin
          log "[CEX] Validated: CEX is consistent with path conditions\n";
          Invalid clean_cex
        end else begin
          log "[CEX] Rejected spurious CEX (contradicts path condition in ctx)\n";
          Unknown
        end
    | Solver.V_Unknown ->
      log "[Solver] Primary unknown → trying grounded fallback...\n";
      let (witness_pairs, p2_grounded) = match strip_annot p2 with
        | EForall(vars, body) ->
          let pairs = List.map (fun v -> (v, fresh_name v)) vars in
          let grounded = List.fold_left
            (fun e (v, w) -> subst_expr v (EVar w) e) body pairs in
          (pairs, grounded)
        | _ -> ([], p2)
      in
      let rec extract_eqs e = match strip_annot e with
        | EBinOp(Eq, EVar x, rhs) -> [(x, rhs)]
        | EBinOp(Eq, rhs, EVar x) -> [(x, rhs)]
        | EBinOp(And, a, b) -> extract_eqs a @ extract_eqs b
        | _ -> []
      in
      let path_eqs = extract_eqs p1 @
        List.concat_map (fun (_, ty) -> match ty with
          | RRefined(v, _, p) -> extract_eqs (subst_expr v (EVar v) p)
          | _ -> []) ctx
      in
      let p2_grounded = List.fold_left
        (fun e (x, rhs) -> subst_expr x rhs e) p2_grounded path_eqs in
      let witness_int_vars = List.filter_map (fun (orig_v, w) ->
        if List.mem_assoc orig_v path_eqs
        then None else Some w) witness_pairs in
      (* Each concretisation `name := value` below replaces `name` in the
         goal only; the hypotheses (p1, the path conditions) still talk
         about the original `name`. A model of the substituted query can
         therefore be spurious (e.g. `cross_bst v a b ==> a < b` in a BST
         probe, `mem_avl t v` in avl_min.ml). The pins are kept so that an
         Invalid result can be re-checked with `name = value` assumed. *)
      let pins = ref [] in
      let pins_nil = ref [] in
      let (p2_final, te_vars_acc) = List.fold_left
      (fun (p, evs) (name, bt) ->
        (* Concretise both RUserType and RList ADT variables to depth-1
           small values so that membership predicates over free list/tree
           variables can be evaluated concretely. *)
        let type_name_opt = match bt with
          | RUserType tn               -> Some tn
          | RList _                    -> Some "list"
          | _                          -> None
        in
        (match type_name_opt with
        | Some type_name when witness_int_vars <> [] ->
            (* See expr_uses_ord_call_on's own doc comment: a depth-1
               value can never satisfy an ord_*/cross_* predicate at all
               (by that predicate family's own recursive base case), so
               checking a goal that needs one SATISFIABLE over `name`
               (not just decidable) with `name` pinned to depth-1 makes
               the goal vacuously/wrongly resolve regardless of the real
               answer. Only checked against the ORIGINAL p2_grounded
               (before any substitution from this same fold_left) so
               that testing var A doesn't get confused by var B's own
               already-substituted concrete value. *)
            let needs_depth_2 = expr_uses_ord_call_on name p2_grounded in
            let extra_te_vars = ref [] in
            let nil_ctor_opt = Hashtbl.fold (fun _ info acc ->
              match acc with
              | Some _ -> acc
              | None ->
                  if info.c_parent = type_name
                      && not (List.exists (fun a -> a = RUserType type_name) info.c_args)
                  then Some info.c_name
                  else None
            ) global_ctor_env None in
            let rec_ctor_opt = Hashtbl.fold (fun _ info acc ->
              match acc with
              | Some _ -> acc
              | None ->
                  if info.c_parent = type_name
                      && List.exists (fun a -> a = RUserType type_name) info.c_args
                  then Some info
                  else None
            ) global_ctor_env None in
            (match nil_ctor_opt, rec_ctor_opt with
              | Some nil_name, Some rec_info ->
                  let ctor_args_and_fresh = List.mapi (fun i arg_type ->
                    if arg_type = RInt then
                      let te = fresh_name (Printf.sprintf "te%d" i) in
                      (EVar te, Some te)
                    else if arg_type = RUserType type_name then
                      if needs_depth_2 then begin
                        (* Build ONE more level of nesting (e.g. a genuine
                           2-element list) instead of Nil directly --
                           reuses the SAME rec_info/nil_name (self-
                           recursive, so the inner shape is identical to
                           the outer one), scoped to the single-recursive-
                           field ("list-like") case only: a 2+-recursive-
                           field shape (a binary tree, needed for
                           ord_left/ord_right/cross) would need a
                           different, non-uniform deepening to actually
                           reach a satisfying witness (e.g. populating one
                           child with a real node rather than both), not
                           attempted here since the confirmed bug this
                           fixes is specifically about ord_<list-type>. *)
                        let inner_args_and_fresh = List.mapi (fun j inner_arg_type ->
                          if inner_arg_type = RInt then
                            let te = fresh_name (Printf.sprintf "te%d_%d" i j) in
                            (EVar te, Some te)
                          else if inner_arg_type = RUserType type_name then
                            (ECtor(nil_name, []), None)
                          else
                            let te = fresh_name (Printf.sprintf "te%d_%d" i j) in
                            (EVar te, Some te)
                        ) rec_info.c_args in
                        extra_te_vars :=
                          !extra_te_vars @ List.filter_map snd inner_args_and_fresh;
                        (ECtor(rec_info.c_name, List.map fst inner_args_and_fresh), None)
                      end else
                        (ECtor(nil_name, []), None)
                    else match arg_type with
                      | RUserType other_type ->
                          let other_nil = Hashtbl.fold (fun _ info acc ->
                            match acc with
                            | Some _ -> acc
                            | None ->
                                if info.c_parent = other_type && info.c_args = []
                                then Some info.c_name
                                else None
                          ) global_ctor_env None in
                          (match other_nil with
                           | Some n -> (ECtor(n, []), None)
                           | None   ->
                               let te = fresh_name (Printf.sprintf "te%d" i) in
                               (EVar te, Some te))
                      | _ ->
                          let te = fresh_name (Printf.sprintf "te%d" i) in
                          (EVar te, Some te)
                  ) rec_info.c_args in
                  let ctor_args   = List.map fst ctor_args_and_fresh in
                  let new_te_vars =
                    List.filter_map snd ctor_args_and_fresh @ !extra_te_vars in
                  let concrete = ECtor(rec_info.c_name, ctor_args) in
                  pins := (name, concrete) :: !pins;
                  (subst_expr name concrete p, evs @ new_te_vars)
              | _ -> (p, evs))
        | _ -> (p, evs)))
      (p2_grounded, []) var_types
    in
      (* Confirmed soundness bug (session 2026-08-08): the concretization
         above always picks a NON-nil witness for a free ADT/list
         variable whenever one is constructible (needed so membership-
         style predicates over it are non-vacuous). But when the goal
         itself contains an explicit hypothesis pinning that same
         variable to the nil/empty case somewhere inside it (e.g. an
         antecedent "(ys = []) ==> ..." nested inside the very p2 being
         checked, not merely in p1/ctx, which extract_eqs/path_eqs above
         already handle) -- forcing a non-nil witness makes that
         hypothesis syntactically unsatisfiable for the chosen witness,
         so the whole implication is trivially/spuriously true regardless
         of whether the real consequent holds. Confirmed general, not
         ord_list-specific: "forall u, (ys = []) ==> (len_list ys = 5)"
         (false: len([])=0) verified "valid" before this fix. Mitigated
         by ALSO checking a second, nil-forced variant of the same goal
         (every eligible var substituted with its own nil constructor
         directly, no fresh witness vars needed) and only trusting the
         non-nil branch's V_Valid when this nil branch independently
         agrees -- if it doesn't (Invalid or Unknown), the overall result
         is downgraded rather than risk a spurious Valid, matching this
         codebase's established soundness-over-completeness convention
         for every prior fix of this kind. *)
      let (p2_final_nil, te_vars_acc_nil, any_nil_subst) = List.fold_left
      (fun (p, evs, changed) (name, bt) ->
        let type_name_opt = match bt with
          | RUserType tn -> Some tn
          | RList _      -> Some "list"
          | _            -> None
        in
        match type_name_opt with
        | Some type_name when witness_int_vars <> [] ->
            let nil_ctor_opt = Hashtbl.fold (fun _ info acc ->
              match acc with
              | Some _ -> acc
              | None ->
                  if info.c_parent = type_name
                      && not (List.exists (fun a -> a = RUserType type_name) info.c_args)
                  then Some info.c_name
                  else None
            ) global_ctor_env None in
            let rec_ctor_opt = Hashtbl.fold (fun _ info acc ->
              match acc with
              | Some _ -> acc
              | None ->
                  if info.c_parent = type_name
                      && List.exists (fun a -> a = RUserType type_name) info.c_args
                  then Some info
                  else None
            ) global_ctor_env None in
            (match nil_ctor_opt, rec_ctor_opt with
              | Some nil_name, Some _ ->
                  pins_nil := (name, ECtor(nil_name, [])) :: !pins_nil;
                  (subst_expr name (ECtor(nil_name, [])) p, evs, true)
              | _ -> (p, evs, changed))
        | _ -> (p, evs, changed))
      (p2_grounded, [], false) var_types
    in
      let build_and_check p2_final te_vars_acc =
      let p2_logic_final = expr_to_formula p2_final in
      let raw_query_grounded = FBinOp(Implies, FBinOp(And, assumption, p1_logic), p2_logic_final) in
      (* Include both the forall witnesses and the fresh tree-element variables *)
      let extra_vars = List.map (fun (_, w) -> (w, RInt)) witness_pairs
                    @ List.map (fun v -> (v, RInt)) te_vars_acc in
      let var_types_grounded = var_types @ extra_vars in
      let query_grounded, ho_extras2 = abstract_ho_apps var_types_grounded raw_query_grounded in
      let var_types_grounded = var_types_grounded @ ho_extras2 in
      (* Passing the persistent solver's own assertions (definitions of
         every pure helper registered so far, e.g. make_node's real
         recursive body) here matters: without them, a fresh per-combo
         solver deeper in check_validity_simple's own ConcreteSearch
         fallback has nothing ruling out an arbitrary value for a helper
         call buried in the goal (confirmed: this path is what produced
         a spurious CEX for leftist_heap's insert — v=E for insert(2,E),
         when insert's own definition, "merge (N (1,x,E,E)) h", can never
         evaluate to E). check_validity's own fallback to
         check_validity_simple already does this (path_assertions); this
         call site is a separate, direct entry point that previously
         didn't.

         BUT get_solver_assertions_cached() returns the persistent
         solver's *entire* history, accumulated across every check this
         whole process has ever run — including "recN"/"hoN" fresh
         constants that abstract_recursive_apps/abstract_ho_apps mint
         PER QUERY (fresh_name "rec"/"ho", see their own definitions) to
         stand in for one specific call's own opaque application result.
         Those names are meaningless outside the one query that minted
         them — but once an assertion mentioning one gets asserted
         anywhere that ends up reflected in the persistent solver, it
         leaks into every LATER, unrelated query's own extra_assertions
         here, where try_concrete_cex_search's own enumeration has no
         way to tell "genuinely free, needs a witness" apart from
         "irrelevant to this query" — confirmed directly: a completely
         trivial, near-ground goal (comparing two constructor
         applications, only real content is one arithmetic equality on
         a stored height field) came back Unknown with this leakage
         present (22 persistent-solver assertions, including
         is_heap/heap_max/is_min_heap/heap_min/is_leftist_avl/
         leftist_min_avl/size_avl/is_braun_avl — none of which have
         anything to do with avl/insert at all — plus the entire
         "list"-family: all_ge_list/sorted_list/ord_list/mem_list/
         witness_all_ge_list), and resolved to a correct, genuine
         Invalid+CEX in 334ms with them excluded.

         Solver.filter_relevant_axioms (used internally by
         check_validity_simple on its own "witness_extra" tier) doesn't
         catch this: its own "no determinable subject" fallback treats
         EVERY shape-predicate-registered name (which covers nearly
         everything a derived axiom like this mentions — is_heap,
         heap_max, mem_avl, all of them) as unusable for determining a
         subject, so when a query's own vocabulary is *entirely* such
         names (exactly this case: Node/max/height_avl/depth), it falls
         through to "couldn't determine anything — keep ALL axioms
         unconditionally" — the coarse escape hatch this project's own
         history already documents causing exactly this kind of noise
         elsewhere (see the array-length-nonneg and FApp-fallback
         sessions). Fixing that shared function's own fallback behavior
         risks regressing every other caller; instead, pre-filter here
         with the same *strict*, no-shape-predicate-exclusion,
         plain-shared-name matching try_concrete_cex_search's own
         "relevant_extra" already uses successfully for exactly this
         purpose (see its own doc comment) — computed directly over the
         Logic.formula representation (query_grounded/p2_grounded are
         formulas, not yet Z3 exprs at this point) rather than
         requiring a Z3 translation just to compute names. Even if
         check_validity_simple's own internal filter_relevant_axioms
         still falls back to "keep everything" on whatever's left after
         this pre-filter, "everything" is now the small, genuinely
         relevant subset this file's own body actually touches, not
         every shape predicate this whole program has ever derived. *)
      let rec formula_names (f : Logic.formula) : string list =
        match f with
        | Logic.FApp(n, args) -> n :: List.concat_map formula_names args
        | Logic.FCtor(n, args) -> n :: List.concat_map formula_names args
        | Logic.FIsA(n, e) -> n :: formula_names e
        | Logic.FField(n, _, e) -> n :: formula_names e
        | Logic.FBinOp(_, a, b) -> formula_names a @ formula_names b
        | Logic.FNot a -> formula_names a
        | Logic.FIte(a, b, c) -> formula_names a @ formula_names b @ formula_names c
        | Logic.FForall(_, b) -> formula_names b
        | Logic.FLet(_, a, b) -> formula_names a @ formula_names b
        | Logic.FPair(a, b) -> formula_names a @ formula_names b
        | Logic.FFst a | Logic.FSnd a | Logic.FArrayLen a -> formula_names a
        | Logic.FArrayMake(a, b) | Logic.FArrayGet(a, b) -> formula_names a @ formula_names b
        | Logic.FArraySet(a, b, c) -> formula_names a @ formula_names b @ formula_names c
        | Logic.FTrue | Logic.FFalse | Logic.FInt _ | Logic.FVar _ -> []
      in
      let goal_names =
        StringSet.of_list (formula_names query_grounded)
      in
      (* A shared name alone isn't enough: an axiom whose ONLY overlap
         with the goal is a bare ADT constructor (e.g. "Node") is exactly
         as generic as the goal itself — every tree-shaped query mentions
         "Node", so this alone can never actually discriminate relevance.
         Confirmed live: is_heap/is_min_heap's own bridge axioms (for
         this program's binary-node "avl" type, which structurally also
         qualifies for the generic heap-shape derivation even though
         nothing in this file ever uses is_heap) both survive the plain
         shared-name filter above purely because their own explicit
         trigger is `(Node f0 f1 f2 f3)` — sharing "Node" with literally
         every query built from this type, "insert" included. Requiring
         at least one shared name that ISN'T also a registered
         constructor keeps genuinely relevant axioms (their own trigger
         or body mentions "max"/"depth"/"height_avl", real function
         symbols this program's own insert body actually calls) while
         dropping this class of noise. *)
      let is_ctor_name n = Hashtbl.mem global_ctor_env n in
      let assertion_relevant a =
        let shared =
          List.filter (fun n -> StringSet.mem n goal_names)
            (Solver.collect_decl_names a)
        in
        shared <> [] && List.exists (fun n -> not (is_ctor_name n)) shared
      in
      let filtered_persistent_assertions =
        List.filter assertion_relevant (Solver.get_solver_assertions_cached ())
      in
      (* Two-tier, cheapest-first: even the *relevance-filtered* set can
         still make a SAT-search-style query (this is check_validity_simple
         trying to satisfy `assumption AND p1 AND NOT p2` — a witness-
         finding search, not a validity proof) strictly harder to solve,
         not easier — confirmed live: this exact query (a left-branch
         insert check whose ONLY real content, once its own let-bindings
         are substituted through, is one arithmetic equality on a stored
         AVL height field) resolves to a genuine Invalid+CEX in ~330ms
         with extra_assertions:[], but stays Unknown with the filtered
         3-axiom set from just above — even though every one of those 3
         (max's own defining facts, the depth/height_avl bridge) is
         genuinely relevant by name-sharing. The reason: for a
         SAT-search, every extra quantified fact Z3 must also satisfy in
         the same model is additional constraint-satisfaction burden,
         not additional deductive power the way it would be for proving
         validity — a witness that doesn't happen to need "depth"
         resolved to anything in particular still has to pick SOME
         value for it consistent with the depth/height_avl bridge axiom
         if that axiom is present, purely extra work for no benefit to
         THIS query's own actual answer. Mirrors this file's own
         established "cheap tier before expensive tier" pattern
         (check_validity's own two-tier split, check_validity_simple's
         own cheap/witness partition) at one more level: try the
         unencumbered, cheapest-possible query first, and only fall back
         to the relevance-filtered (still much smaller than the full
         persistent-solver dump) set if that leaner attempt doesn't
         resolve — preserves the missing-definitions-spurious-CEX
         protection documented above (a genuinely necessary defining
         fact is still available on the retry) while not paying its
         cost on the common case where it turns out not to be needed. *)
      let cvs_result_fast =
        Solver.check_validity_simple ~extra_assertions:[]
          var_types_grounded query_grounded
      in
      let cvs_result = match cvs_result_fast with
        | Solver.V_Unknown ->
            Solver.check_validity_simple
              ~extra_assertions:filtered_persistent_assertions
              var_types_grounded query_grounded
        | definitive -> definitive
      in
      (cvs_result, ho_extras2)
      in
      (* Accept a counterexample of the concretised goal only if the goal
         with the concretisations assumed as hypotheses also has one;
         otherwise it may come from an unconstrained copy of a variable. *)
      let confirm_invalid (res, ho) p2 te_vars pins =
        match res with
        | Solver.V_Invalid _ when pins <> [] ->
            let pinned =
              List.fold_left (fun acc (n, c) ->
                EBinOp (Implies, EBinOp (Eq, EVar n, c), acc)) p2 pins in
            (match build_and_check pinned te_vars with
             | (Solver.V_Invalid _, _) as r -> r
             | _ ->
                 log "[CEX] Concretised counterexample not confirmed with the variables pinned -> Unknown\n";
                 (Solver.V_Unknown, ho))
        | _ -> (res, ho)
      in
      let (cvs_result_nonnil, ho_extras2_nonnil) =
        confirm_invalid (build_and_check p2_final te_vars_acc)
          p2_final te_vars_acc !pins in
      let (cvs_result_final, ho_extras2_final) =
        match cvs_result_nonnil with
        | Solver.V_Invalid _ -> (cvs_result_nonnil, ho_extras2_nonnil)
        | Solver.V_Valid when any_nil_subst ->
            let (cvs_result_nil, ho_extras2_nil) =
              confirm_invalid (build_and_check p2_final_nil te_vars_acc_nil)
                p2_final_nil te_vars_acc_nil !pins_nil in
            (match cvs_result_nil with
             | Solver.V_Valid -> (Solver.V_Valid, ho_extras2_nonnil)
             | Solver.V_Invalid _ ->
                 log "[Solver] Nil-forced witness found a counterexample the non-nil witness missed\n";
                 (cvs_result_nil, ho_extras2_nil)
             | Solver.V_Unknown ->
                 log "[Solver] Non-nil witness valid but nil-forced witness inconclusive -> Unknown\n";
                 (Solver.V_Unknown, ho_extras2_nonnil))
        | other -> (other, ho_extras2_nonnil)
      in
      let ho_extras2 = ho_extras2_final in
      begin match cvs_result_final with
        | Solver.V_Valid -> Valid
        | Solver.V_Unknown -> Unknown
        | Solver.V_Invalid (_model_msg, assignments) ->
            (* assignments is already (string * string) list with original variable names *)
            let aux_source_names =
              List.fold_left (fun acc (name, _) ->
                let src = match Hashtbl.find_opt name_map name with
                  | Some s -> s | None -> name
                in
                StringSet.add src acc
              ) StringSet.empty (ho_extras @ rec_extras @ ho_extras2)
            in
            (* Filter out auxiliary variables and keep first assignment for each source name *)
            let best_candidates = Hashtbl.create 10 in
            List.iter (fun (var, value) ->
              let src = match Hashtbl.find_opt name_map var with
                | Some s -> s | None -> var
              in
              if not (StringSet.mem src aux_source_names) then
                match Hashtbl.find_opt best_candidates src with
                | None -> Hashtbl.add best_candidates src (var, value)
                | Some (existing_var, _) ->
                    (* Keep the one with smaller Z3 internal name (original behaviour) *)
                    if compare_z3_names var existing_var < 0 then
                      Hashtbl.replace best_candidates src (var, value)
            ) assignments;
            let clean_cex = Hashtbl.fold
              (fun src (_, value) acc -> (src, value) :: acc)
              best_candidates [] in
            if cex_consistent_with_ctx ctx clean_cex then begin
              log "[CEX] Validated: grounded CEX is consistent with path conditions\n";
              Invalid clean_cex
            end else begin
              log "[CEX] Rejected: grounded CEX contradicts path condition in ctx\n";
              Unknown
            end
      end
  end

let check_implication ctx p1 p2 =
  traced ~subject:JVC ~rule:"SMT" ctx
    ~finish:(fun n r -> n.j_status <- status_of_result r)
    (fun () -> check_implication_impl ctx p1 p2)

let rec is_subtype ctx t1 t2 =
  traced ~subject:(JSub (t1, t2)) ~rule:(rule_sub t1 t2) ctx
    ~finish:(fun n r -> n.j_status <- status_of_result r)
    (fun () -> is_subtype_impl ctx t1 t2)

and is_subtype_impl ctx t1 t2 =
  log "[isSubtype] %s <: %s\n" (typ_to_string_full t1) (typ_to_string_full t2);
  match (t1, t2) with
  | (RRefined(v1, b1, p1), RRefined(v2, b2, p2)) ->
      let bases_compatible = match b1, b2 with
        | RVar _, RVar _ -> true
        | RVar _, _ -> true
        | _, RVar _ -> true
        (* RUserType "foo_list" and RList(RUserType "foo") are the same Z3 sort *)
        | RUserType s, RList(RUserType t) when s = t ^ "_list" -> true
        | RList(RUserType t), RUserType s when s = t ^ "_list" -> true
        (* "list" (registered ADT name) is the same as RList RInt / RList RBool etc. *)
        | RUserType "list", RList _ -> true
        | RList _, RUserType "list" -> true
        | RList(RVar _), RList _ -> true
        | RList _, RList(RVar _) -> true
        (* A pair-list can be spelled two ways depending on which code path
           inferred it: RList(RUserType "pair_<s1>_<s2>") (the opaque,
           already-resolved-to-a-registered-type-name form, e.g. what
           term_type_infer's ECtor case produces for a "pair_int_intLNil"/
           "...LCons" node) or RList(RPair(t1,t2)) (the structural form,
           e.g. what a function's own OCaml type annotation like
           `(int*int) list` parses to). Same underlying Z3 sort either
           way — confirmed via data/zip.ml, whose declared `(int*int)
           list` return type otherwise never subtype-matched its own
           body's inferred pair-list type. *)
        | RList (RUserType s), RList (RPair (t1, t2))
        | RList (RPair (t1, t2)), RList (RUserType s) ->
            s = Printf.sprintf "pair_%s_%s"
                  (Logic.sort_component_name t1) (Logic.sort_component_name t2)
        (* Pair type compatibility — treat RPair(t1,t2) as same base regardless of
           component RVar wildcards *)
        | RPair(a1,a2), RPair(b1',b2') ->
            let compat_pair_component c1 c2 = match c1, c2 with
              | x, y when x = y -> true
              | RVar _, _ | _, RVar _ -> true
              | RUserType "list", RList _ | RList _, RUserType "list" -> true
              | RUserType s, RList(RUserType t) when s = t ^ "_list" -> true
              | RList(RUserType t), RUserType s when s = t ^ "_list" -> true
              | _ -> false
            in
            compat_pair_component a1 b1' && compat_pair_component a2 b2'
        | _ -> b1 = b2
      in
      if not bases_compatible then begin
        log "[BaseMismatch] b1=%s  b2=%s\n" (base_type_to_string b1) (base_type_to_string b2);
        Invalid [("Error", "Base type mismatch")]
      end
      else
        let p2_renamed = subst_expr v2 (EVar v1) p2 in
        log "[Debug] is_subtype: p1 = %s, p2_renamed = %s\n"
          (expr_to_string p1) (expr_to_string p2_renamed);
        let ctx' = add_to_ctx ctx v1 (RRefined(v1, b1, p1)) in
        let ctx_enriched = List.fold_left (fun acc_ctx var ->
          match lookup_ctx ctx var with
          | Some (RRefined(_, _, _) as refined_ty) ->
              if not (List.mem_assoc var acc_ctx) then add_to_ctx acc_ctx var refined_ty
              else acc_ctx
          | _ -> acc_ctx
        ) ctx' (get_free_vars p1) in
        current_ret_var := v1;
        (* Tried and REVERTED: a fast path here for "p2 = EBool true"
           (skip Z3 entirely — "p1 => true" is tautologically valid
           regardless of p1/ctx). Real, measured motivation:
           term_type_check's EMatch case pushes the SAME target type
           into EVERY branch and calls is_subtype once per branch, so
           an unconstrained target (checking a literal "true" spec, or
           any helper-argument type with no refinement) paid one full
           check_implication + fresh-Z3-solver round trip PER BRANCH
           regardless — confirmed via data/rb_tree.ml's
           `remove_aux_tree` (10 branches): 117ms for a target of
           "true" alone, purely fixed per-call Z3 overhead for a proof
           that logically needs none.
           Reverted because it's NOT side-effect-free in practice: it
           regressed data/cameleer_leftist_heap.ml's `merge` (its
           second ensures clause, Valid -> Unknown) by skipping the
           check_implication call for `make_node`'s third argument
           `(merge b1 h2)` — a check with an unrefined target but a p1
           embedding the recursive call's own inductive hypothesis.
           Tried narrowing to "only when p1 has no embedded EForall"
           (excludes exactly that shape) and separately tried moving
           the skip to after current_ret_var is set (in case some
           later proof-obligation read it back stale) — neither fixed
           it, meaning even the syntactically-simple fast-path hits
           (e.g. "v = x") are doing something check_implication's full
           path depends on for a LATER, unrelated check — most likely
           something in Z3's own define-funs-rec group finalization
           for the recursive function being verified (see
           flush_rec_group's own comment in solver.ml for the general
           shape of this class of issue), not yet fully root-caused.
           Not worth shipping unexplained on a correctness-critical
           tool — if revisited, instrument exactly which Z3-context
           side effect check_implication has for this call that a
           later check requires, rather than guessing at another
           syntactic restriction. *)
        check_implication ctx_enriched p1 p2_renamed

  | (RArrow(x1, s1, t1), RArrow(x2, s2, t2)) ->
      begin match is_subtype ctx s2 s1 with
      | Valid ->
          let t1_renamed = subst_in_type x1 (EVar x2) t1 in
          let ctx' = add_to_ctx ctx x2 s2 in
          is_subtype ctx' t1_renamed t2
      | err -> err
      end

  | _ -> Invalid [("Error", "Incompatible type structures")]


let rec collect_fun_args expr =
  match expr with
  | EAnnot(EFun(arg, body), RArrow(t_arg, rest_ty)) ->
      let body_annotated = EAnnot(body, rest_ty) in
      let rest_args, final_body = collect_fun_args body_annotated in
      (arg, basetype_to_sort_str t_arg) :: rest_args, final_body
  | EAnnot(inner, _) -> collect_fun_args inner
  | EFun(arg, body) ->
      let rest_args, final_body = collect_fun_args body in
      (arg, "Int") :: rest_args, final_body
  | _ -> [], expr

let get_expr_return_type expr =
  (* Component-name computation for RPair must recurse the same way
     logic.ml's sort_component_name does — it previously only handled
     RInt/RBool/RUserType directly and fell back to the generic "elem"
     for anything else (RList included), so a pair of lists like
     `int list * int list` computed as "pair_elem_elem" instead of the
     actually-registered "pair_int_list_int_list". That lookup then
     failed in Solver.define_function, silently defaulting the whole
     return sort to Int — confirmed as the root cause of
     data/lazyqueue.ml's `tail`/`checkf` failing to register a real Z3
     definition at all ("Sorts pair_int_list_int_list and Bool are
     incompatible"), forcing them through the uninterpreted-axiom
     fallback path instead. *)
  let rec comp_name (bt : Ast.basetype) : string = match bt with
    | Ast.RInt -> "int"
    | Ast.RBool -> "bool"
    | Ast.RUserType n -> n
    | Ast.RList t -> comp_name t ^ "_list"
    | Ast.RPair (t1, t2) -> Printf.sprintf "pair_%s_%s" (comp_name t1) (comp_name t2)
    | _ -> "elem"
  in
  let rec go bt = match bt with
    | Ast.RArrow(_, t2) -> go t2
    | Ast.RInt -> "Int"
    | Ast.RBool -> "Bool"
    | Ast.RUserType s -> s
    | Ast.RList bt -> (match bt with
        | Ast.RUserType n -> n ^ "_list"
        | Ast.RPair _ -> comp_name bt ^ "_list"
        | _ -> "list")
    | Ast.RPair (t1, t2) -> Printf.sprintf "pair_%s_%s" (comp_name t1) (comp_name t2)
    | Ast.RArray elem_bt -> "array_" ^ comp_name elem_bt
    | Ast.RVar _ -> "Int"
  in
  match expr with
  | EAnnot(_, ann_ty) -> go ann_ty
  | _ -> "Int"


let rec normalize_list_ctors ?(hint : basetype option = None) (expr : expr) : expr =
  match expr with
  | EAnnot(inner, ty) ->
      EAnnot(normalize_list_ctors ~hint:(Some ty) inner, ty)
  | ECtor("::", [hd; tl]) ->
      let hd' = normalize_list_ctors hd in
      let tl' = normalize_list_ctors tl in
      (* Helper: extract the "elem name" from an RPair for constructor
         naming — must match Solver.register_pair_sort's own naming
         (Logic.sort_component_name), not the cruder RInt/RBool/RUserType-
         only fallback used to live here; see register_pair_ctor_env's
         own comment for why that mismatch is a real bug, not cosmetic. *)
      let pair_elem_name t1 t2 =
        Printf.sprintf "pair_%s_%s"
          (Logic.sort_component_name t1) (Logic.sort_component_name t2)
      in
      let elem_opt =
        (* 1. Hint from surrounding EAnnot *)
        (match hint with
         | Some (RList (RUserType e)) -> Some e
         | Some (RList (RPair (t1, t2))) -> Some (pair_elem_name t1 t2)
         | _ -> None)
        |> (function Some _ as r -> r | None ->
            (* 2. Tail annotation *)
            match tl' with
            | EAnnot(_, RList(RUserType e)) -> Some e
            | EAnnot(_, RList(RPair(t1, t2))) -> Some (pair_elem_name t1 t2)
            | EAnnot(_, RUserType lname)
              when String.length lname > 5
                && String.sub lname (String.length lname - 5) 5 = "_list" ->
                Some (String.sub lname 0 (String.length lname - 5))
            | _ -> None)
        |> (function Some _ as r -> r | None ->
            (* 3. Head annotation *)
            match hd' with
            | EAnnot(_, RUserType e) -> Some e
            | EAnnot(_, RList(RUserType e)) -> Some e
            | EAnnot(_, RPair(t1, t2)) -> Some (pair_elem_name t1 t2)
            | _ -> None)
        |> (function Some _ as r -> r | None ->
            (* 4. Single typed LCons in global_ctor_env *)
            let typed_cons = Hashtbl.fold (fun name info acc ->
              match acc with Some _ -> acc | None ->
                if String.length name > 5
                   && String.sub name (String.length name - 5) 5 = "LCons"
                   && List.length info.c_args = 2
                then Some name else None) global_ctor_env None in
            match typed_cons with
            | Some c -> Some (String.sub c 0 (String.length c - 5))
            | None -> None)
      in
      (match elem_opt with
       | Some elem -> ECtor(elem ^ "LCons", [hd'; tl'])
       | None      -> ECtor("::", [hd'; tl']))
  | ECtor("[]", []) ->
      let pair_elem_name t1 t2 =
        Printf.sprintf "pair_%s_%s"
          (Logic.sort_component_name t1) (Logic.sort_component_name t2)
      in
      let elem_opt =
        (* 1. Hint from surrounding EAnnot *)
        (match hint with
         | Some (RList (RUserType e)) -> Some e
         | Some (RList (RPair (t1, t2))) -> Some (pair_elem_name t1 t2)
         | _ -> None)
        |> (function Some _ as r -> r | None ->
            (* 2. Single typed Nil in global_ctor_env *)
            let typed_nils = Hashtbl.fold (fun name info acc ->
              if String.length name > 4
                 && String.sub name (String.length name - 4) 4 = "LNil"
                 && info.c_args = []
              then name :: acc else acc) global_ctor_env [] in
            match typed_nils with
            | [nil] -> Some (String.sub nil 0 (String.length nil - 4))
            | _ -> None)
      in
      (match elem_opt with
       | Some elem -> ECtor(elem ^ "LNil", [])
       | None      -> ECtor("[]", []))
  | ECtor(name, args) ->
      ECtor(name, List.map (normalize_list_ctors ~hint:None) args)
  | EMatchFail -> EMatchFail
  | EVar _ | EInt _ | EBool _ -> expr
  | EPair(a, b) -> EPair(normalize_list_ctors a, normalize_list_ctors b)
  | EFst e -> EFst (normalize_list_ctors e)
  | ESnd e -> ESnd (normalize_list_ctors e)
  | EBinOp(op, e1, e2) ->
      EBinOp(op, normalize_list_ctors e1, normalize_list_ctors e2)
  | EIf(c, t, e) ->
      (* Same reasoning as EMatch above — both branches share the
         if-expression's own result type, so the active hint applies to
         both, not just whichever branch happened to inherit it. *)
      EIf(normalize_list_ctors c, normalize_list_ctors ~hint t, normalize_list_ctors ~hint e)
  | EFun(x, body) -> EFun(x, normalize_list_ctors body)
  | EApp(f, a) -> EApp(normalize_list_ctors f, normalize_list_ctors a)
  | ELet(x, e, body) ->
      (* `e` has its own type (whatever x's binding is) unrelated to the
         outer hint; `body` is what the whole let-expression evaluates
         to, so it shares the outer hint. *)
      ELet(x, normalize_list_ctors e, normalize_list_ctors ~hint body)
  | ELetRec(f, body, rest, c) ->
      (* Same split as ELet: `body` is the recursive function's own
         body (its own type), `rest` (the "in ..." continuation) is what
         the whole expression evaluates to. *)
      ELetRec(f, normalize_list_ctors body, normalize_list_ctors ~hint rest, c)
  | EMatch(scrut, cases) ->
      (* Thread hint into each branch's body, not just the scrutinee — a
         match's branches must all share the match expression's own
         result type (real OCaml type-checking already enforces this),
         so whatever hint applies to this EMatch node applies equally to
         every branch. Previously dropped to the default (None) here,
         so a bare "[]"/"::" appearing as a match branch's own result
         (e.g. `match xs with [] -> [] | x::xrest -> ...`, zip's own
         outer match) never saw the enclosing function's declared return
         type at all — confirmed via data/zip.ml: `zip`'s declared
         `(int*int) list` return type never reached its `[] -> []`
         branches, so the bare "[]" fell through every hint tier in the
         ECtor("[]",[]) case below and stayed generic, which is what
         actually produced the "Base type mismatch" (Int vs (Int*Int)
         list) reported when checking zip against any spec at all — not
         specific to the mem_pair predicate this was found while fixing. *)
      EMatch(normalize_list_ctors scrut,
             List.map (fun (c, vs, b) ->
               (c, vs, normalize_list_ctors ~hint b)) cases)
  | EForall(vs, body) -> EForall(vs, normalize_list_ctors body)
  | EArrayMake(n, v) -> EArrayMake(normalize_list_ctors n, normalize_list_ctors v)
  | EArrayGet(a, i) -> EArrayGet(normalize_list_ctors a, normalize_list_ctors i)
  | EArraySet(a, i, v) -> EArraySet(normalize_list_ctors a, normalize_list_ctors i, normalize_list_ctors v)
  | EArrayLen a -> EArrayLen(normalize_list_ctors a)

(* Z3's define-funs-rec treats a definition as total and unfolds it on
   demand. For a self-call whose argument is not a sub-term of a parameter
   (e.g. reverse (x :: reverse ys)) that unfolding can diverge, and Z3 then
   ignores its own soft timeout (seen with Z3 4.15/4.16: `z3 -t:100` runs
   indefinitely). It is also unsound for a non-terminating definition.
   Structural here: every self-call passes, in some position i, a variable
   bound by pattern-matching parameter i or one of its sub-terms. *)
let is_structurally_recursive fname (params : string list) body =
  let ok = ref true in
  let unbind xs m = List.filter (fun (y, _) -> not (List.mem y xs)) m in
  let rec go origin smaller shadowed e =
    let go' = go origin smaller shadowed in
    match e with
    | EAnnot (e, _) -> go' e
    | EApp _ ->
        let rec spine acc = function
          | EApp (f, a) -> spine (a :: acc) f
          | EAnnot (f, _) -> spine acc f
          | f -> (f, acc)
        in
        let head, args = spine [] e in
        (match head with
         | EVar f when f = fname && not shadowed ->
             let decreasing = List.exists Fun.id (List.mapi (fun i a ->
               match strip_annot a with
               | EVar z -> List.assoc_opt z smaller = Some i
               | _ -> false) args)
             in
             if not decreasing then ok := false
         | _ -> go' head);
        List.iter go' args
    | EMatch (scrut, cases) ->
        go' scrut;
        let src = match strip_annot scrut with
          | EVar z -> List.assoc_opt z origin
          | _ -> None
        in
        List.iter (fun (_, vars, body) ->
          let origin' = unbind vars origin and smaller' = unbind vars smaller in
          let origin', smaller' = match src with
            | Some i ->
                let tagged = List.map (fun v -> (v, i)) vars in
                (tagged @ origin', tagged @ smaller')
            | None -> (origin', smaller')
          in
          go origin' smaller' (shadowed || List.mem fname vars) body) cases
    | EFun (x, b) -> go (unbind [x] origin) (unbind [x] smaller) (shadowed || x = fname) b
    | ELet (x, a, b) ->
        go' a;
        go (unbind [x] origin) (unbind [x] smaller) (shadowed || x = fname) b
    | ELetRec (f, fb, rest, _) ->
        let sh = shadowed || f = fname in
        go origin smaller sh fb;
        go origin smaller sh rest
    | EForall (vs, b) -> go (unbind vs origin) (unbind vs smaller) shadowed b
    | EVar _ | EInt _ | EBool _ | EMatchFail -> ()
    | EBinOp (_, a, b) | EPair (a, b) | EArrayMake (a, b) | EArrayGet (a, b) -> go' a; go' b
    | EIf (a, b, c) | EArraySet (a, b, c) -> go' a; go' b; go' c
    | EFst a | ESnd a | EArrayLen a -> go' a
    | ECtor (_, args) -> List.iter go' args
  in
  go (List.mapi (fun i p -> (p, i)) params) [] false body;
  !ok

let register_global_definition ?full_expr ?(axiom_nonneg=false) name initial_arg body_expr =
  Hashtbl.replace global_fn_env name (initial_arg, body_expr);
  let collect_from = match full_expr with
    | Some e -> e
    | None -> EFun(initial_arg, body_expr)
  in
  let (args, final_body) = collect_fun_args collect_from in
  let return_type_str = get_expr_return_type collect_from in
  if is_pure final_body
     && not (is_structurally_recursive name (List.map fst args) final_body) then
    log "[Solver] Not defining '%s' in Z3 (recursion is not structural)\n" name
  else if is_pure final_body then begin
      log "[Solver] Defining function '%s' in Z3 logic...\n" name;
      (try Solver.define_function name args return_type_str (fun ret_sort z3_vars ->
          (* Map param names directly to their actual Z3 bound variable expressions.
             This avoids to_z3's FVar suffix fix creating new constants instead of
             using the actual bound vars (x!1, x!2 etc.) in define-funs-rec. *)
          let param_subst = List.map2 (fun (var_name, _) z3_var ->
            (var_name, z3_var)
          ) args z3_vars in
          Logic.global_ctor_info :=
                      Hashtbl.fold (fun ctor_name fd acc ->
                        let domain_sorts = Z3.FuncDecl.get_domain fd in
                        let field_bts = List.map (fun s ->
                          (* Reverse-map Z3 sort to basetype *)
                          let sort_str = Z3.Sort.to_string s in
                          let bt = Hashtbl.fold (fun type_name sort found ->
                            match found with Some _ -> found | None ->
                              if Z3.Sort.equal sort s then Some (RUserType type_name) else None
                          ) Logic.z3_sort_map None in
                          match bt with
                          | Some (RUserType _) ->
                              (* Check if it's a list sort *)
                              (match Hashtbl.fold (fun lname lsort found ->
                                match found with Some _ -> found | None ->
                                  if Z3.Sort.equal lsort s then Some lname else None
                              ) Logic.z3_sort_map None with
                              | Some lname when String.length lname > 5
                                  && String.sub lname (String.length lname - 5) 5 = "_list" ->
                                  let elem = String.sub lname 0 (String.length lname - 5) in
                                  RList (RUserType elem)
                              | _ ->
                                if Z3.Sort.equal s (Z3.Arithmetic.Integer.mk_sort Solver.ctx) then RInt
                                  else if Z3.Sort.equal s (Z3.Boolean.mk_sort Solver.ctx) then RBool
                                  else RUserType sort_str)
                              | _ ->
                                  if Z3.Sort.equal s (Z3.Arithmetic.Integer.mk_sort Solver.ctx) then RInt
                                  else if Z3.Sort.equal s (Z3.Boolean.mk_sort Solver.ctx) then RBool
                                  else RUserType sort_str
                        ) domain_sorts in
                        (ctor_name, field_bts) :: acc
                      ) Logic.z3_ctor_map [];
          Logic.expr_to_z3_with_subst_map Solver.ctx ~ret_sort:(Some ret_sort) param_subst final_body
        );
      with e ->
        Hashtbl.remove Logic.registered_functions name;
        log "[Solver] Warning: define_function '%s' failed (%s), skipping\n"
          name (Printexc.to_string e));
      if axiom_nonneg then
        (try Solver.assert_nonneg_axiom name args with _ -> ())
    end else
    log "[Solver] Skipping '%s' (impure body)\n" name

let rec ast_substitute var_name replacement expr =
  let expr = strip_annot expr in
  match expr with
  | EVar x -> if x = var_name then replacement else EVar x
  | EApp (f, arg) ->
      EApp (ast_substitute var_name replacement f, ast_substitute var_name replacement arg)
  | EIf (c, t, e) ->
      EIf (ast_substitute var_name replacement c,
           ast_substitute var_name replacement t,
           ast_substitute var_name replacement e)
  | EBinOp (op, e1, e2) ->
      EBinOp (op, ast_substitute var_name replacement e1, ast_substitute var_name replacement e2)
  | ELet (x, e1, e2) ->
      let new_e1 = ast_substitute var_name replacement e1 in
      let new_e2 = if x = var_name then e2 else ast_substitute var_name replacement e2 in
      ELet (x, new_e1, new_e2)
  | EFun (param, body) ->
      if param = var_name then EFun (param, body)
      else EFun (param, ast_substitute var_name replacement body)
  | EInt _ | EBool _ -> expr
  | ECtor (c, args) -> ECtor (c, List.map (ast_substitute var_name replacement) args)
  | EMatch (scrut, cases) ->
      let new_scrut = ast_substitute var_name replacement scrut in
      let new_cases = List.map (fun (c, args, body) ->
        if List.mem var_name args then (c, args, body)
        else (c, args, ast_substitute var_name replacement body)
      ) cases in
      EMatch (new_scrut, new_cases)
  | ELetRec (f, fbody, rest, c) ->
      if f = var_name then
        ELetRec (f, fbody, ast_substitute var_name replacement rest, c)
      else
        ELetRec (f, ast_substitute var_name replacement fbody, ast_substitute var_name replacement rest, c)
  | EAnnot (e, t) -> EAnnot (ast_substitute var_name replacement e, t)
  | EForall (vs, body) ->
      if List.mem var_name vs then EForall (vs, body)
      else EForall (vs, ast_substitute var_name replacement body)
  | EPair (a, b) -> EPair (ast_substitute var_name replacement a, ast_substitute var_name replacement b)
  | EFst e -> EFst (ast_substitute var_name replacement e)
  | ESnd e -> ESnd (ast_substitute var_name replacement e)
  | EArrayMake (n, v) -> EArrayMake (ast_substitute var_name replacement n, ast_substitute var_name replacement v)
  | EArrayGet (a, i) -> EArrayGet (ast_substitute var_name replacement a, ast_substitute var_name replacement i)
  | EArraySet (a, i, v) -> EArraySet (ast_substitute var_name replacement a, ast_substitute var_name replacement i, ast_substitute var_name replacement v)
  | EArrayLen a -> EArrayLen (ast_substitute var_name replacement a)
  | EMatchFail -> EMatchFail

let rec resolve_function_body expr =
  let expr = strip_annot expr in
  match expr with
  | EFun (param, body) -> Some (param, body)
  | EVar name ->
    if Hashtbl.mem Logic.registered_functions name then None
      else begin
        match lookup_global_definition name with
        | Some (p, b) -> Some (p, b)
        | None -> None
      end
  | EApp (func_expr, arg_expr) ->
      begin match resolve_function_body func_expr with
      | Some (param, body) ->
          let reduced_body = subst_expr param arg_expr body in
          resolve_function_body reduced_body
      | None -> None
      end
  | _ -> None

let value_type_infer ctx e =
  let e = strip_annot e in
  match e with
  | EInt _ -> RRefined("v", RInt, EBinOp(Eq, EVar "v", e))
  | EBool _ -> RRefined("v", RBool, EBinOp(Eq, EVar "v", e))
  | EVar x ->
      begin match List.assoc_opt x ctx with
      | Some t ->
          begin match t with
          | RRefined(_, b, _) -> RRefined("v", b, EBinOp(Eq, EVar "v", EVar x))
          | _ -> t
          end
      | None -> raise (TypeError ("Unbound variable: " ^ x))
      end
  | _ -> raise (TypeError "Not a value")

let rec is_recursive func_name body =
  let body = strip_annot body in
  match body with
  | EVar x -> x = func_name
  | EInt _ | EBool _ -> false
  | EBinOp (_, e1, e2) -> is_recursive func_name e1 || is_recursive func_name e2
  | EIf (c, t, e) -> is_recursive func_name c || is_recursive func_name t || is_recursive func_name e
  | EApp (f, arg) -> is_recursive func_name f || is_recursive func_name arg
  | EFun (_, body) -> is_recursive func_name body
  | ELet (_, e1, e2) -> is_recursive func_name e1 || is_recursive func_name e2
  | ECtor (_, args) -> List.exists (is_recursive func_name) args
  | EMatch (scrut, cases) ->
      is_recursive func_name scrut ||
      List.exists (fun (_, _, body) -> is_recursive func_name body) cases
  | ELetRec (f, fbody, rest, _) ->
      f = func_name || is_recursive func_name fbody || is_recursive func_name rest
  | EAnnot (e, _) -> is_recursive func_name e
  | EForall (_, body) -> is_recursive func_name body
  | EPair (a, b) -> is_recursive func_name a || is_recursive func_name b
  | EFst e -> is_recursive func_name e
  | ESnd e -> is_recursive func_name e
  | EArrayMake (n, v) -> is_recursive func_name n || is_recursive func_name v
  | EArrayGet (a, i) -> is_recursive func_name a || is_recursive func_name i
  | EArraySet (a, i, v) -> is_recursive func_name a || is_recursive func_name i || is_recursive func_name v
  | EArrayLen a -> is_recursive func_name a
  | EMatchFail -> false


let inlining_stack : string list ref = ref []

let rec specialize_type (ty : rtyp) (type_var : string) (concrete : basetype) : rtyp =
  match ty with
  | RRefined(v, RVar tv, p) when tv = type_var ->
      RRefined(v, concrete, p)
  | RRefined(v, b, p) -> RRefined(v, b, p)
  | RArrow(x, t1, t2) ->
      RArrow(x, specialize_type t1 type_var concrete, specialize_type t2 type_var concrete)

let rec beta_reduce expr =
  let expr = strip_annot expr in
  match expr with
  | EApp(func_expr, arg_expr) ->
      begin match resolve_function_body func_expr, arg_expr with
      | Some(param, body), EVar arg_name ->
          begin match lookup_global_definition arg_name with
          | Some _ ->
              (* Do NOT inline if the function is already registered as a Z3
                 definition — inlining helpers like balanceLL into insert causes
                 exponential blowup as each body gets re-inlined recursively.
                 Treat it as an opaque application instead. *)
              let func_name = match func_expr with
                | EVar n -> n
                | EAnnot(EVar n, _) -> n
                | _ -> ""
              in
              if func_name <> "" &&
                 Hashtbl.mem Logic.registered_functions func_name then begin
                log "[Inline] Skipping inline of '%s' (already Z3-registered)\n" func_name;
                EApp(beta_reduce func_expr, beta_reduce arg_expr)
              end else begin
                log "[Inline] Beta-reducing: substituting '%s' for '%s'\n" arg_name param;
                let reduced = ast_substitute param (EVar arg_name) body in
                beta_reduce reduced
              end
          | None ->
              EApp(beta_reduce func_expr, beta_reduce arg_expr)
          end
      | _ ->
          EApp(beta_reduce func_expr, beta_reduce arg_expr)
      end
  | ELet(x, e1, e2) ->
      ELet(x, beta_reduce e1, beta_reduce e2)
  | EIf(c, t, e) ->
      EIf(beta_reduce c, beta_reduce t, beta_reduce e)
  | _ -> expr

let rec beta_reduce_all expr =
  log "[BetaReduce] Processing: ...\n";
  match expr with
  | EAnnot(inner, ann) ->
      (* Preserve all EAnnot wrappers so downstream type-inference can read
         parameter types (e.g. aux : 'a list -> 'a list -> 'a list). *)
      EAnnot(beta_reduce_all inner, ann)
  | EApp(f, arg) ->
      let f' = beta_reduce_all f in
      let arg' = beta_reduce_all arg in
      (match strip_annot f' with
       | EFun(param, body) ->
           let reduced = subst_expr param arg' body in
           beta_reduce_all reduced
       | _ ->
           EApp(f', arg'))
  | ELet(x, e1, e2) ->
      let e1' = beta_reduce_all e1 in
      let e2_subst = subst_expr x e1' e2 in
      beta_reduce_all e2_subst
  | ELetRec(f, fbody, rest, c) ->
      ELetRec(f, beta_reduce_all fbody, beta_reduce_all rest, c)
  | EIf(c, t, e) -> EIf(beta_reduce_all c, beta_reduce_all t, beta_reduce_all e)
  | EFun(x, body) -> EFun(x, beta_reduce_all body)
  | _ -> expr


let rec expand_lets expr =
  let expr = strip_annot expr in
  match expr with
  | ELet(x, e1, e2) ->
      let e1_expanded = expand_lets e1 in
      let e2_expanded = expand_lets e2 in
      subst_expr x e1_expanded e2_expanded
  | EApp(f, arg) -> EApp(expand_lets f, expand_lets arg)
  | EIf(c, t, e) -> EIf(expand_lets c, expand_lets t, expand_lets e)
  | EFun(x, body) -> EFun(x, expand_lets body)
  | EForall (vs, body) -> EForall (vs, expand_lets body)
  | _ -> expr


(* Z3 sort-name string -> basetype, for the specific purpose of
   concretizing a parameter's type from a shape predicate's own declared
   domain slot (see concretize_rvar_from_specs below). Not a general
   sort-name decoder — logic.ml's elem_basetype_of_sort_name already
   covers the "array_<elem>" case elsewhere; this only needs to handle
   the container-type shapes a shape predicate's domain can actually be:
   a plain list ("list"), a typed list ("<X>_list"), a bare ADT/record
   sort name, or (rarely, but for robustness) a plain scalar. *)
let container_basetype_of_sort_name (sn : string) : basetype =
  if sn = "list" then RList RInt
  else if sn = "Int" then RInt
  else if sn = "Bool" then RBool
  else
    let slen = String.length sn in
    let lsuffix = "_list" in
    let llen = String.length lsuffix in
    if slen > llen && String.sub sn (slen-llen) llen = lsuffix
    then RList (RUserType (String.sub sn 0 (slen-llen)))
    else RUserType sn

(* Recursively collect every "f a1 a2 ... an"-shaped application inside a
   spec expr — descends through &&/||/==>/<==> and forall bodies, since a
   predicate hint constraining a parameter's real type can appear
   anywhere inside a clause (e.g. nested inside "forall u, mem_list left
   u ==> ..."), not just as the clause's own bare top level. Each bare-
   EVar argument's own position is kept (not just its name) so the
   caller can match it against a specific domain slot of an N-ary
   predicate, not just a unary one. *)
let rec collect_predicate_apps (e : expr) : (string * expr list) list =
  match Ast.strip_annot e with
  | EBinOp ((And | Or | Implies | Iff), e1, e2) ->
      collect_predicate_apps e1 @ collect_predicate_apps e2
  | EForall (_, body) -> collect_predicate_apps body
  | EApp _ as app ->
      let rec uncurry e acc = match Ast.strip_annot e with
        | EApp (f, a) -> uncurry f (a :: acc)
        | other -> (other, acc)
      in
      let (head, args) = uncurry app [] in
      (match head with
       | EVar f_name -> [ (f_name, args) ]
       | _ -> [])
  | _ -> []

(* Generalizes the old concretize_rvar_from_requires (single-arg
   predicate applications, @@requires clauses only) to:
   (1) any argument POSITION of an N-ary shape predicate, not just a
       unary one applied directly to the parameter — needed for e.g.
       `mem_list left u`, a binary predicate where the parameter is the
       FIRST of two arguments, not the predicate's only argument; and
   (2) @@ensures clauses as well as @@requires — a parameter's real type
       can just as well be pinned down by how it's used in the
       function's own postcondition as by a precondition, and plenty of
       genuinely helper-shaped functions (e.g. one that just returns an
       argument unchanged, with no meaningful precondition at all) have
       no @@requires clause to draw from in the first place. Confirmed
       via vocal_zipperlist.ml's `insert_right_left x left right = left`
       — no annotations anywhere, no @@requires at all, and its only
       @@ensures clause (`forall u, mem_list v u ==> mem_list left u`)
       is exactly this shape: a binary predicate, inside a forall, in an
       ensures clause — none of which the old function could have found. *)
let concretize_rvar_from_specs (param_name : string)
    (specs : expr list) : basetype option =
  let apps = List.concat_map collect_predicate_apps specs in
  List.find_map (fun (f_name, args) ->
    let idx_opt =
      let rec find i = function
        | [] -> None
        | a :: rest ->
            (match Ast.strip_annot a with
             | EVar x when x = param_name -> Some i
             | _ -> find (i + 1) rest)
      in
      find 0 args
    in
    match idx_opt with
    | None -> None
    | Some idx ->
        (match Hashtbl.find_opt Logic.shape_pred_registry f_name with
         | None -> None
         | Some decl ->
             let arg_sorts = Z3.FuncDecl.get_domain decl in
             (match List.nth_opt arg_sorts idx with
              | None -> None
              | Some s -> Some (container_basetype_of_sort_name (Z3.Sort.to_string s))))
  ) apps

(* Kept as a thin wrapper (same name/signature callers already use) —
   concretize_rvar_from_specs is the real, generalized implementation. *)
let concretize_rvar_from_requires (param_name : string)
    (requires : expr list) : basetype option =
  concretize_rvar_from_specs param_name requires

let extract_tvar_subst (ctx : ctx) : (string * basetype) list =
  List.filter_map (fun (_, t) ->
    match t with
    | RRefined(_, RList(RUserType e), _) -> Some ("'a", RUserType e)
    | RRefined(_, RUserType e, _)
      when not (String.contains e '\'') && e <> "list" && e <> "Int" ->
        Some ("'a", RUserType e)
    | _ -> None
  ) ctx
  |> List.sort_uniq (fun (a,_) (b,_) -> String.compare a b)

let rec subst_tvars_bt (subst : (string * basetype) list) (bt : basetype)
    : basetype =
  match bt with
  | RVar s -> (match List.assoc_opt s subst with Some b -> b | None -> RInt)
  | RList bt2 -> RList (subst_tvars_bt subst bt2)
  | RPair (t1, t2) -> RPair (subst_tvars_bt subst t1, subst_tvars_bt subst t2)
  | RArrow(t1, t2) -> RArrow(subst_tvars_bt subst t1, subst_tvars_bt subst t2)
  | other -> other

(* ------------------------------------------------------------------ *)
(* Lambda lifting: hoist local let rec to top level                    *)
(* ------------------------------------------------------------------ *)

let free_vars_in_ctx ctx_names excluded expr =
  let fvs = get_free_vars expr in
  List.sort_uniq String.compare
    (List.filter (fun v ->
      List.mem v ctx_names && not (List.mem v excluded)) fvs)

let rec fun_param_names e = match strip_annot e with
  | EFun(x, body) -> x :: fun_param_names body
  | _ -> []

let rec fun_body_core e = match strip_annot e with
  | EFun(_, body) -> fun_body_core body
  | other -> other

let rec wrap_funs params body = match params with
  | [] -> body
  | x :: rest -> EFun(x, wrap_funs rest body)

let rec lambda_lift_expr (ctx_names : string list) expr =
  match expr with
  | ELetRec(f, fun_body, rest, contract_opt) ->
      let h1, fun_body' = lambda_lift_expr (f :: ctx_names) fun_body in
      let h2, rest'     = lambda_lift_expr (f :: ctx_names) rest in
      let own_params    = fun_param_names fun_body' in
      let fvs = free_vars_in_ctx ctx_names (f :: own_params) fun_body' in
      let self_app  = List.fold_left (fun acc fv -> EApp(acc, EVar fv)) (EVar f) fvs in
      let core'     = subst_expr f self_app (fun_body_core fun_body') in
      let lifted    = wrap_funs (fvs @ own_params) core' in
      let f_partial = List.fold_left (fun acc fv -> EApp(acc, EVar fv)) (EVar f) fvs in
      let rest_sub  = if fvs = [] then rest' else subst_expr f f_partial rest' in
      (h1 @ [(f, lifted, contract_opt)] @ h2, rest_sub)
  | EFun(x, body) ->
      let h, body' = lambda_lift_expr (x :: ctx_names) body in
      (h, EFun(x, body'))
  | EAnnot(e, t) ->
      let h, e' = lambda_lift_expr ctx_names e in
      (h, EAnnot(e', t))
  | EApp(f, a) ->
      let h1, f' = lambda_lift_expr ctx_names f in
      let h2, a' = lambda_lift_expr ctx_names a in
      (h1 @ h2, EApp(f', a'))
  | ELet(x, e, body) ->
      let h1, e'    = lambda_lift_expr ctx_names e in
      let h2, body' = lambda_lift_expr (x :: ctx_names) body in
      (h1 @ h2, ELet(x, e', body'))
  | EMatch(scrut, cases) ->
      let h0, scrut' = lambda_lift_expr ctx_names scrut in
      let hcs, cases' = List.split (List.map (fun (cname, vars, body) ->
        let h, body' = lambda_lift_expr (vars @ ctx_names) body in
        (h, (cname, vars, body'))) cases) in
      (h0 @ List.concat hcs, EMatch(scrut', cases'))
  | EIf(c, t, e) ->
      let h1, c' = lambda_lift_expr ctx_names c in
      let h2, t' = lambda_lift_expr ctx_names t in
      let h3, e' = lambda_lift_expr ctx_names e in
      (h1 @ h2 @ h3, EIf(c', t', e'))
  | ECtor(name, args) ->
      let hs, args' = List.split (List.map (lambda_lift_expr ctx_names) args) in
      (List.concat hs, ECtor(name, args'))
  | EBinOp(op, l, r) ->
      let h1, l' = lambda_lift_expr ctx_names l in
      let h2, r' = lambda_lift_expr ctx_names r in
      (h1 @ h2, EBinOp(op, l', r'))
  | other -> ([], other)

let rec term_type_infer ctx term =
  traced ~subject:(JSynth term) ~rule:(rule_synth term) ctx
    ~finish:(fun n t -> n.j_synth <- Some t; n.j_status <- JOk)
    (fun () -> term_type_infer_impl ctx term)

and term_type_infer_impl ctx term =
  match term with
    | EInt _ | EBool _ -> value_type_infer ctx term
    | EForall (qvars, body) ->
        let _ = qvars in
        let _ = term_type_infer ctx body in
        RRefined ("v", RBool, EForall (qvars, body))

    | EAnnot(inner_expr, annot_ty) ->
        (match inner_expr with
         | EFun(arg, body) ->
             let arg_ty = (match annot_ty with
               | RArrow(t_arg, _) ->
                   (* Concretize type variables using surrounding ctx before
                      building the rtyp.  This handles polymorphic local
                      functions like aux : 'a list -> 'a list -> 'a list
                      when 'a is determined by ctx (e.g. l : tree_list). *)
                   let tvar_subst = extract_tvar_subst ctx in
                   let t_arg_concrete =
                     if tvar_subst = [] then t_arg
                     else subst_tvars_bt tvar_subst t_arg
                   in
                   basetype_to_rtyp t_arg_concrete
               | _ -> RRefined(arg, RInt, EBool true)
             ) in
             log "[Info] Function '%s' with annotated type: %s\n"
               arg (typ_to_string arg_ty);
             let ctx' = (arg, arg_ty) :: ctx in
             (* Propagate the remaining annotation suffix to body so nested EFun
                params (e.g. ys in aux us ys = ...) also get their concrete type.
                E.g. annot_ty = 'a list -> 'a list -> 'a list:
                after consuming the first 'a list for us, wrap body as
                EAnnot(body, 'a list -> 'a list) so ys gets the same treatment. *)
             let body_with_annot = match annot_ty with
               | RArrow(_, rest_ty) -> EAnnot(body, rest_ty)
               | _ -> body
             in
             let body_ty = term_type_infer ctx' body_with_annot in
             RArrow(arg, arg_ty, body_ty)
         | EMatchFail ->
                   RRefined("v", RInt, EBool true)

         | EVar x ->
             (match annot_ty with
              | RArrow(t_arg, t_ret) ->
                  let param_ty = RArrow("x", basetype_to_rtyp t_arg, basetype_to_rtyp t_ret) in
                  log "[Info] Variable '%s' with arrow type\n" x;
                  param_ty
              | _ ->
                  term_type_infer ctx (EVar x))

         | _ ->
             term_type_infer ctx inner_expr)


  | _ ->
      let term = strip_annot term in
      match term with
      | EInt _ | EBool _ -> value_type_infer ctx term

      | EVar x ->
          log "[Debug] Looking up variable '%s'\n" x;
          begin match lookup_ctx ctx x with
          | Some (RArrow _ as arr_ty) ->
              log "[Debug] Found '%s' with arrow type\n" x;
              arr_ty
          | Some (RRefined(_, b, _)) ->
              log "[Debug] Found '%s' with refined type: %s\n" x (base_type_to_string b);
              RRefined("v", b, EBinOp(Eq, EVar "v", EVar x))
          | None ->
              log "[Debug] Variable '%s' NOT FOUND in context!\n" x;
              raise (TypeError ("Variable '" ^ x ^ "' not found in context"))
          end

      | ECtor (cname, args) ->
          let info = try Hashtbl.find global_ctor_env cname
                     with Not_found -> raise (TypeError ("Unknown ctor: " ^ cname)) in
          if List.length args <> List.length info.c_args then
            raise (TypeError "Constructor arg length mismatch");
          let arg_types = List.map (fun arg -> term_type_infer ctx arg) args in
          let arg_refinements = List.map2 (fun arg_ty arg_expr ->
            match arg_ty with
            | RRefined(v, _, p) -> subst_expr v arg_expr p
            | _ -> EBool true
          ) arg_types args in
          let combined_arg_ref = List.fold_left
            (fun acc p -> EBinOp(And, acc, p)) (EBool true) arg_refinements in
          let eq_pred = EBinOp(Eq, EVar "v", ECtor(cname, args)) in
          (* When c_parent ends in "_list" (e.g. "tree_list"), return
             RList(RUserType elem) instead of RUserType "tree_list" so that
             the type matches specs written as "is_binheap v" on tree list.
             The plain, monomorphic "int list" type's own parent name is
             exactly "list" (no prefix at all — it's the base case this
             convention builds on, not an instance of it), so the
             ends-with-"_list" check above never fires for it, and it fell
             through to the wrong "RUserType \"list\"" instead of the
             correct "RList RInt". Confirmed as a real, separate bug via
             data/lazyqueue.ml's `tail`: its "([], [])" fallback (both
             components empty int lists) got each "[]" typed as
             RUserType "list" instead of RList RInt, so the surrounding
             RPair's own sort-name computation produced "pair_list_list"
             instead of the actually-registered "pair_int_list_int_list",
             silently defaulting the whole pair sort to Int. *)
          let parent_bt =
            let p = info.c_parent in
            if p = "list" then RList RInt
            else
              let n = String.length p in
              if n > 5 && String.sub p (n - 5) 5 = "_list" then
                RList(RUserType (String.sub p 0 (n - 5)))
              else
                RUserType p
          in
          RRefined("v", parent_bt, EBinOp(And, eq_pred, combined_arg_ref))


      | EMatch (scrutinee, cases) ->
        let scrut_ty = term_type_infer ctx scrutinee in
        let scrut_base = match scrut_ty with
          | RRefined(_, b, _) -> b | _ -> RInt in
        (* Remap OCaml list constructor names to the typed list constructors
           when the scrutinee is RList(RUserType T).
           E.g. "[]" → "treeLNil", "::" → "treeLCons"

           Missing until 2026-07-25: no case for RList(RPair(t1,t2)) — a
           list *of pairs* whose element type isn't a plain user ADT
           (e.g. data/cameleer_same_fringe.ml's `enum = (int * tree)
           list`). Without it, "::"/"[]" fell through to the catch-all
           `| _ -> cname`, leaving the bare "::"/"[]" name unresolved —
           which then looked up the *generic* plain-int-list constructor
           in global_ctor_env (c_args = [RInt; RUserType "list"]) instead
           of the real pair-list one (c_args = [RPair(t1,t2);
           RList(RPair(t1,t2))]) — silently mistyping the pattern-bound
           head field as a bare Int instead of a pair, corrupting every
           EFst/ESnd projection of it downstream (confirmed: `eq_enum`'s
           `(x1,r1) :: e1'` bound `r1 : Int` instead of `r1 : tree`,
           producing a genuine "Type Mismatch in application" the moment
           `r1` was later passed to `mk_zipper`, which expects `tree`).
           register_pair_list_ctor_env (see its own registration site)
           already correctly populates global_ctor_env under the
           "pair_<s1>_<s2>LCons"/"LNil" names for this exact shape — this
           resolver just never asked for those names. *)
        let resolve_ctor cname =
          match scrut_base, cname with
          | RList(RUserType elem), "[]" -> elem ^ "LNil"
          | RList(RUserType elem), "::" -> elem ^ "LCons"
          | RList(RPair(t1,t2)), "[]" ->
              Printf.sprintf "pair_%s_%sLNil"
                (Logic.sort_component_name t1) (Logic.sort_component_name t2)
          | RList(RPair(t1,t2)), "::" ->
              Printf.sprintf "pair_%s_%sLCons"
                (Logic.sort_component_name t1) (Logic.sort_component_name t2)
          | _ -> cname
        in
        (* Must be genuinely globally fresh, not the fixed literal
           "temp_scrut" — the exact same bug class as the wildcard-name
           collision fixed elsewhere in this file (see its own comment
           on the identical issue): a function whose body desugars into
           SEVERAL matches with non-bare scrutinees (e.g. mutable-record
           field access/update on successive SSA-rebound states of the
           same record, like vocal_vector.ml's `push`: reading
           `vec.data`, writing `vec.data <- d`, then reading/writing
           `vec.size` on the ALREADY-rebound `vec`) would have every one
           of those genuinely-different scrutinees collide on the
           identical name "temp_scrut" — forcing Z3 to treat them as the
           SAME value when they're not, producing a corrupted,
           self-contradictory hypothesis that makes the enclosing
           implication vacuously provable. Confirmed via a direct
           soundness stress test: `push`'s real `v.size = vec.size + 1`
           was reported "valid" even for the deliberately false claim
           `v.size = vec.size + 2`, because the hypothesis built from
           colliding temp_scrut equalities was already unsatisfiable. *)
        let scrut_var = match strip_annot scrutinee with EVar x -> x | _ -> fresh_name "temp_scrut" in
        let branch_results = List.map (fun (cname, arg_names, body) ->
          if cname = "_" then
            (* Dead arms from translate_sub_pat have EMatchFail or EVar "__match_fail__"
               as their body — skip them (return a dummy bottom type so join_types
               preserves the live-arm type). *)
            (match body with
             | EMatchFail | EVar "__match_fail__" -> RRefined("v", RInt, EBool true)
             | _ -> term_type_infer ctx body)
          else begin
            let resolved = resolve_ctor cname in
            let info = try Hashtbl.find global_ctor_env resolved
                        with Not_found -> raise (TypeError ("Unknown ctor in match: " ^ resolved)) in
            (* Must be genuinely globally fresh, not just fresh within this
               one match's own arm: a per-match-local counter restarting at
               "_w1" for every EMatch means two DIFFERENT wildcard-bound
               fields in nested matches (e.g. an outer match's own discarded
               height field and an inner match's discarded left-subtree
               field) can end up with the identical name but different
               sorts. When the outer branch's path condition is later
               rebuilt (e.g. `t = Node(l, v, r, _w1)`), the name lookup can
               resolve to the WRONG (inner-scope, wrong-sorted) binding,
               producing a domain-sort mismatch that Logic.ml's FCtor
               translation silently swallows into `Boolean.mk_true` —
               confirmed via data/cameleer_set.ml's `min_elt` (nested match
               on `t` then `l`, both using `_`), which corrupted the outer
               match's own `t = Node(...)` hypothesis into `t = true`. *)
            let arg_names_fresh = List.map (fun name ->
              if name = "_" then fresh_name "_w" else name
            ) arg_names in
            if List.length arg_names_fresh <> List.length info.c_args then
              raise (TypeError "Pattern arg count mismatch");
            (* scrut_var (e.g. the "temp_scrut" fallback for a non-bare
               scrutinee) must itself be bound in ctx with its real type, or
               check_implication's ctx scan never gives it a Z3 sort at all —
               it then defaults to Int via the generic free-var fallback,
               crashing the moment it's used as an argument to a
               non-Int-sorted selector like a record field accessor. *)
            let ctx_with_scrut =
              if List.mem_assoc scrut_var ctx then ctx
              else add_to_ctx ctx scrut_var (RRefined(scrut_var, scrut_base, EBool true))
            in
            let ctx_branch = List.fold_left2 (fun acc arg_var arg_type ->
              add_to_ctx acc arg_var (RRefined(arg_var, arg_type, EBool true))
            ) ctx_with_scrut arg_names_fresh info.c_args in
            let ctor_args_expr = List.map (fun x -> EVar x) arg_names_fresh in
            let pattern_expr = ECtor(resolved, ctor_args_expr) in
            (* When scrutinee isn't a bare variable (e.g. a helper-function
               call, possibly after beta_reduce_all inlined a `let`), scrut_var
               falls back to a fresh "temp_scrut" name — without also relating
               it to scrut_ty's own refinement (which already carries
               "v = scrutinee" from term_type_infer's normal EApp/EVar
               handling), "temp_scrut" is completely unconstrained and the
               match loses all connection to the real scrutinee value. *)
            let scrut_link = match scrut_ty with
              | RRefined(v0, _, phi0) -> subst_expr v0 (EVar scrut_var) phi0
              | _ -> EBool true
            in
            let path_condition = EBinOp(And, scrut_link, EBinOp(Eq, EVar scrut_var, pattern_expr)) in
            let ctx_refined = add_path_condition ctx_branch path_condition in
            let body_ty = term_type_infer ctx_refined body in
            (* Conjoin path info into the branch's own returned refinement,
               not just ctx_refined — ctx_refined is local to this call and
               discarded once term_type_infer returns, so without this, a
               match whose *result* becomes part of a larger expression
               (e.g. a record field-read's desugared `match r with
               MkR(f1,f2) -> f1`, embedded as another match's scrutinee, as
               happens for `q.front` inside `match q.front with ...`) loses
               all connection back to the scrutinee (`q`) once this type is
               used somewhere else — confirmed via vocal_queue.ml's `peek`.
               Can't just conjoin "path_condition && p0" as raw exprs the
               way ctx_refined does: p0 (and scrut_link) may mention
               arg_names_fresh, which are only bound within *this* match's
               own scope — splicing them into the returned type lets them
               escape into a context where they're never declared, causing
               a genuine Z3 sort-mismatch crash (confirmed). Only safe,
               general fix without existential quantification (not
               supported here) is to re-wrap the pattern vars' scope via a
               *new* EMatch on scrut_var — expr_to_formula's own EMatch
               case already substitutes each pattern var with the proper
               FField selector on the scrutinee, so no variable escapes.
               Restricted to single-constructor types (records) for
               soundness: a single EMatch branch with no other cases is
               treated as an unconditional "bare else" by expr_to_formula
               (see its own comment), which is only sound when scrut_var
               provably has no other possible shape — true for a record,
               not in general for a multi-constructor ADT (there, the
               original ctx_refined-only behavior is left unchanged rather
               than risk asserting this branch's facts unconditionally). *)
            let is_single_ctor_type =
              Hashtbl.fold (fun _ i acc ->
                acc + (if i.c_parent = info.c_parent then 1 else 0)
              ) global_ctor_env 0 = 1
            in
            if is_single_ctor_type then
              match body_ty with
              | RRefined(v0, b0, p0) ->
                  (* Re-wrap on the REAL scrutinee expression, not the
                     "temp_scrut" stand-in name (scrut_var). scrut_var is
                     only ever bound LOCALLY (ctx_with_scrut, discarded once
                     this term_type_infer call returns) — fine as long as
                     this branch's own type is consumed immediately, but
                     when scrutinee is itself compound (e.g. a mutable
                     record after an earlier SSA-rebinding update, whose
                     OWN term_type_infer call already went through this
                     exact re-wrapping once), the earlier "not a bare
                     EVar" fallback here fires *again*, embedding a SECOND,
                     equally orphaned temp_scrut name one level further in
                     — nothing downstream ever declares that name as a Z3
                     const, so formula_to_z3_with_subst's FVar case falls
                     back to a generic Int-sorted "<name>__bv" placeholder,
                     producing a genuine sort-mismatch crash the moment
                     it's used as a record-selector argument (confirmed via
                     vocal_ringbuffer.ml's push/pop: two sequential field
                     mutations where the second's RHS reads any field of
                     the record). Using `scrutinee` (the real expression)
                     directly as this embedded match's own scrutinee
                     sidesteps the whole problem — no stand-in name is
                     introduced here at all, so scrut_link (which existed
                     solely to link scrut_var back to scrutinee) is no
                     longer needed either. *)
                  let embedded = EMatch(scrutinee, [(resolved, arg_names_fresh, p0)]) in
                  RRefined(v0, b0, embedded)
              | other -> other
            else body_ty
          end
        ) cases in
        begin match branch_results with
        | [] -> raise (TypeError "Empty match")
        | [t] -> t
        | t :: ts -> List.fold_left join_types t ts
        end

      | EBinOp (op, e1, e2) ->
          let t1 = term_type_infer ctx e1 in
          let t2 = term_type_infer ctx e2 in
          let ret_ty_base = match op with
            | Ast.Eq | Ast.Neq | Ast.Lt | Ast.Gt | Ast.Le | Ast.Ge | Ast.And | Ast.Or | Ast.Implies | Ast.Iff -> RBool
            | _ -> RInt
          in
          let result_var = fresh_name "v" in
          let extract_refinement t expr =
            match t with
            | RRefined(vt, _, pt) -> subst_expr vt expr pt
            | _ -> EBool true
          in
          let p1 = extract_refinement t1 e1 in
          let p2 = extract_refinement t2 e2 in
          let result_eq = EBinOp(Eq, EVar result_var, EBinOp(op, e1, e2)) in
          let combined = EBinOp(And, EBinOp(And, result_eq, p1), p2) in
          RRefined(result_var, ret_ty_base, combined)

      | EIf (cond, et, ef) ->
            let t_cond = term_type_infer ctx cond in
            let (v_cond, p_cond) = match t_cond with
              | RRefined(v, RBool, p) -> (v, p)
              | _ -> raise (TypeError "If condition must be boolean")
            in
            let p_true = subst_expr v_cond (EBool true) p_cond in
            let ctx_t = (fresh_name "_", RRefined("_", RBool, p_true)) :: ctx in
            let p_false = subst_expr v_cond (EBool false) p_cond in
            let ctx_f = (fresh_name "_", RRefined("_", RBool, p_false)) :: ctx in
            let tt = term_type_infer ctx_t et in
            let tf = term_type_infer ctx_f ef in
            begin match (tt, tf) with
            | (RRefined(vt, bt, pt), RRefined(vf, bf, pf)) ->
                if bt <> bf then raise (TypeError "Branches must have same base type");
                let new_var = fresh_name "ifres" in
                let joined_phi =
                  if is_pure et && is_pure ef then
                    EBinOp(Eq, EVar new_var, EIf(cond, et, ef))
                  else
                    let eq_t = extract_equality vt pt in
                    let eq_f = extract_equality vf pf in
                    match (eq_t, eq_f) with
                    | (Some et, Some ef) -> EBinOp(Eq, EVar new_var, EIf(cond, et, ef))
                    | _ ->
                        let pt_unified = subst_expr vt (EVar new_var) pt in
                        let pf_unified = subst_expr vf (EVar new_var) pf in
                        EBinOp(Or,
                          EBinOp(And, cond, pt_unified),
                          EBinOp(And, EBinOp(Eq, cond, EBool false), pf_unified))
                in
                RRefined(new_var, bt, joined_phi)
            | _ -> raise (TypeError "Branch types must match")
            end

      | EFun (arg, body) ->
          let arg_ty = match term with
            | EAnnot(_, RArrow(t_arg, _)) ->
                (* Concretize any type variables using ctx before building rtyp.
                   E.g. when aux : 'a list -> 'a list and l : tree_list is in
                   scope, 'a gets concretized to tree so us/ys get tree_list. *)
                let tvar_subst = extract_tvar_subst ctx in
                let t_arg_concrete =
                  if tvar_subst = [] then t_arg
                  else subst_tvars_bt tvar_subst t_arg
                in
                basetype_to_rtyp t_arg_concrete
            | _ ->
                RRefined(arg, RInt, EBool true)
          in

          let ctx' = (arg, arg_ty) :: ctx in
          let body_ty = term_type_infer ctx' body in
          RArrow(arg, arg_ty, body_ty)

      | EApp (f, arg) ->
          let reduced = beta_reduce term in
          if reduced <> term then begin
            log "[Debug] Beta-reduced application\n";
            term_type_infer ctx reduced
          end else begin
            let maybe_def = resolve_function_body f in
            begin match maybe_def with
            (* | Some (_, _) ->
                log "[Debug] Standard modular application (def found)\n";
                let f_ty = term_type_infer ctx f in
                let arg_ty = term_type_infer ctx arg in
                begin match f_ty with
                | RArrow (x, t_param, t_return) ->
                    begin match is_subtype ctx arg_ty t_param with
                    | Valid -> ()
                    | Invalid _ -> raise (TypeError "Type Mismatch")
                    | Unknown -> raise (TypeError "Verification Unknown")
                    end;

                    let t_return_specialized = match t_param with
                      | RRefined(_, RVar tv, _) ->
                          (match arg_ty with
                           | RRefined(_, concrete_base, _) -> specialize_type t_return tv concrete_base
                           | _ -> t_return)
                      | _ -> t_return
                    in

                    begin match t_return_specialized with
                    | RRefined(v_ret, b_ret, p_ret) ->
                        let result_var = fresh_name "v" in
                        let p_ret_instantiated = subst_expr x arg p_ret in
                        let _p_final = subst_expr v_ret (EVar result_var) p_ret_instantiated in
                        let _combined_refinement = EBinOp(Eq, EVar result_var, EApp(f, arg)) in
                                                RRefined(result_var, b_ret, EBool true)
                    | RArrow _ -> subst_in_type x arg t_return_specialized
                    end
                | RRefined _ -> raise (TypeError "Cannot apply non-function type")
                end *)
              | Some (_, _) ->
                  log "[Debug] Standard modular application (def found)\n";
                  let f_ty = term_type_infer ctx f in
                  let arg_ty = term_type_infer ctx arg in
                  begin match f_ty with
                  | RArrow (x, t_param, t_return) ->
                      begin match is_subtype ctx arg_ty t_param with
                      | Valid -> ()
                      | Invalid _ -> raise (TypeError "Type Mismatch")
                      | Unknown -> raise (TypeError "Verification Unknown")
                      end;
                      (* Abstract f so Z3 sees it as an opaque symbol constrained only
                          by its inferred type — same as the None branch. This avoids
                          exponential blowup from recursive unfolding while still keeping
                          the result_var = f(arg) equality in the path condition. *)
                          (match f with
                          | EVar fname ->
                              (* Build arg/ret sort strings from f_ty so abstract_function
                                  declares the correct arity and sorts, not a hardcoded nullary list.
                                  Delegates the actual sort-string computation to
                                  basetype_to_sort_str (the canonical, well-maintained version
                                  used everywhere else in this file) instead of the small,
                                  incomplete hand-rolled match this used to have — that match
                                  had no case at all for RList RInt (plain `int list`, the most
                                  basic list shape) or RPair, silently defaulting BOTH to "Int"
                                  via its catch-all. Confirmed as the actual root cause of
                                  data/cameleer_mergesort.ml's self-recursive `split`
                                  (int list -> int list * int list) getting abstracted as a
                                  `(Int) -> Int` opaque symbol the moment its own recursive
                                  call site (`split xs`) got abstracted here — corrupting the
                                  self-recursive reasoning with a real Z3 sort mismatch the
                                  instant the real (list-sorted) argument was applied to it,
                                  not a "sorted_list on the wrong type" spec error at all. Two
                                  further, differently-shaped regressions this fix also
                                  resolves (data/lazyqueue.ml's insert_right_left, data/zip.ml's
                                  zip) were traced to the identical missing-case bug — both
                                  involve a helper call being abstracted through this exact
                                  path with an int-list or pair argument/return. *)
                              let rec collect_arg_ret ty =
                                match ty with
                                | RArrow(x, t_arg, t_rest) ->
                                    let (args, ret) = collect_arg_ret t_rest in
                                    let sort_str = match t_arg with
                                      | RRefined(_, bt, _) -> basetype_to_sort_str bt
                                      | RArrow _ -> "Int"
                                    in
                                    ((x, sort_str) :: args, ret)
                                | RRefined(_, bt, _) -> ([], basetype_to_sort_str bt)
                              in
                              let (abs_args, abs_ret) = collect_arg_ret f_ty in
                              Solver.abstract_function fname abs_args abs_ret
                          | _ -> ());
                      begin match t_return with
                      | RRefined(v_ret, b_ret, p_ret) ->
                          let result_var = fresh_name "v" in
                          let p_ret_instantiated = subst_expr x arg p_ret in
                          let p_ret_on_result = subst_expr v_ret (EVar result_var) p_ret_instantiated in
                          let eq = EBinOp(Eq, EVar result_var, EApp(f, arg)) in
                          let combined = EBinOp(And, p_ret_on_result, eq) in
                          RRefined(result_var, b_ret, combined)
                      | RArrow _ -> subst_in_type x arg t_return
                      end
                  | RRefined _ -> raise (TypeError "Cannot apply non-function type")
                  end

            | None ->
                log "[Debug] Standard modular application (no def)\n";
                let f_ty = term_type_infer ctx f in
                let arg_ty = term_type_infer ctx arg in
                begin match f_ty with
                | RArrow (x, t_param, t_return) ->
                    begin match is_subtype ctx arg_ty t_param with
                    | Valid -> ()
                    | Invalid _ -> raise (TypeError "Type Mismatch in application")
                    | Unknown -> raise (TypeError "Verification Unknown in application")
                    end;
                    begin match t_return with
                    | RRefined(v_ret, b_ret, p_ret) ->
                        let result_var = fresh_name "v" in
                        let p_ret_instantiated = subst_expr x arg p_ret in
                        let arg_grounded = match arg_ty with
                          | RRefined(v_arg, _, p_arg) -> subst_expr v_arg arg p_arg
                          | _ -> EBool true
                        in
                        let p_ret_on_result = subst_expr v_ret (EVar result_var) p_ret_instantiated in
                        let eq = EBinOp(Eq, EVar result_var, EApp(f, arg)) in
                        let combined = EBinOp(And, EBinOp(And, p_ret_on_result, arg_grounded), eq) in
                        RRefined(result_var, b_ret, combined)
                    | RArrow _ -> subst_in_type x arg t_return
                    end
                | RRefined _ -> raise (TypeError "Cannot apply non-function type")
                end
            end
          end


      | ELetRec (f, fbody, rest, _) ->
          (* fbody is now the fully translated recursive function expression
             (EAnnot(EFun(...), ty) or EFun(...)) from the parser fix.
             Build a placeholder type from the EAnnot wrapper so the function
             can self-reference with the correct ADT-typed arguments. *)
          let placeholder_ty =
            match fbody with
            | EAnnot(_, ann_ty) ->
                let rec build = function
                  | Ast.RArrow(t_param, t_rest) ->
                      RArrow("x", basetype_to_rtyp t_param, build t_rest)
                  | b -> RRefined("v", b, EBool true)
                in
                build ann_ty
            | _ ->
                RArrow("x",
                  RRefined("x", RInt, EBool true),
                  RRefined("v", RInt, EBool true))
          in
          let ctx_recursive = (f, placeholder_ty) :: ctx in
          let func_ty = term_type_infer ctx_recursive fbody in
          (* Register in Z3 so the body is available for define-funs-rec *)
          (match fbody with
           | EAnnot(EFun(arg, fun_body), _) ->
               register_global_definition ~full_expr:fbody f arg fun_body
           | EFun(arg, fun_body) ->
               register_global_definition f arg fun_body
           | _ -> ());
          let ctx_with_f = (f, func_ty) :: ctx in
          term_type_infer ctx_with_f rest

      | ELet (x, e1, e2) ->
                log "[Debug] Processing Let '%s'\n" x;
                begin match e1 with
                | EFun(arg, body) | EAnnot(EFun(arg, body), _) ->
                    log "[Debug] '%s' is a function. Registering in Z3\n" x;
                    register_global_definition x arg body
                | _ -> log "[Debug] '%s' is not a function\n" x
                end;

                let t1 = term_type_infer ctx e1 in
                log "[Debug] Let '%s' has type: %s\n" x (typ_to_string_full t1);

                (* Do NOT embed the full e1 expression into the refinement predicate.
                   For complex e1 (function calls, arithmetic), embedding e1 into
                   the context causes exponential blowup: each nested ELet doubles
                   the size of all subsequent path conditions.
                   Instead, just bind x to its type with a simple equality against
                   itself — Z3 can still reason about x's value via the type's base
                   refinement, and the let-binding is available as EVar x in scope. *)
                let t1_bound = match t1 with
                  | RArrow _ -> t1
                  | RRefined(_, b, p) ->
                      (* Keep the base refinement but replace the value variable
                         with x, so callers know "x satisfies this property" *)
                      RRefined(x, b, subst_expr "v" (EVar x) p)
                in
                log "[Debug] Bound type for '%s': %s\n" x (typ_to_string_full t1_bound);

                let ctx' = (x, t1_bound) :: ctx in
                let t2 = term_type_infer ctx' e2 in

                let has_ho_app expr =
                  let rec check e = match strip_annot e with
                    | EApp(EApp(_, EVar _), _) -> true
                    | EApp(f, _) -> check f
                    | _ -> false
                  in check expr
                in

                let result = begin match t1 with
                  | RArrow _ -> t2
                  | _ ->
                      if has_ho_app e1 then
                        t2  (* Don't substitute - keeps refinement clean *)
                      else
                        subst_in_type x e1 t2
                end in
                log "[Debug] After let '%s' (after subst), result type: %s\n" x (typ_to_string_full result);
                result


      | EAnnot (inner, _) ->
          term_type_infer ctx inner
      | EForall (qvars, body) ->
          let _ = qvars in
          let _ = term_type_infer ctx body in
          RRefined ("v", RBool, EForall (qvars, body))
      | EPair (a, b) ->
          let infer_comp e = match term_type_infer ctx e with
            | RRefined(bn, bt, pred) -> (bn, bt, pred)
            | _ -> ("v", RInt, EBool true)
          in
          let (binder_a, ta, pred_a) = infer_comp a in
          let (binder_b, tb, pred_b) = infer_comp b in
          (* Lift component predicates: P(fst v) /\ Q(snd v) *)
          let pred_a' = subst_expr binder_a (EFst (EVar "v")) pred_a in
          let pred_b' = subst_expr binder_b (ESnd (EVar "v")) pred_b in
          let combined_pred = match pred_a', pred_b' with
            | EBool true, p -> p
            | p, EBool true -> p
            | p, q -> EBinOp (And, p, q)
          in
          RRefined ("v", RPair (ta, tb), combined_pred)
      | EFst e ->
          (match term_type_infer ctx e with
           | RRefined (_, RPair (t1, _), _) ->
               RRefined ("v", t1, EBinOp (Eq, EVar "v", EFst e))
           | _ -> RRefined ("v", RInt, EBool true))
      | ESnd e ->
          (match term_type_infer ctx e with
           | RRefined (_, RPair (_, t2), _) ->
               RRefined ("v", t2, EBinOp (Eq, EVar "v", ESnd e))
           | _ -> RRefined ("v", RInt, EBool true))
      | EArrayMake (n, x) ->
          ignore (term_type_infer ctx n);
          (* The array's element type used to be hardcoded RInt regardless
             of what x actually is — only int arrays were ever usable in
             practice even though nothing else in this branch actually
             needed that restriction. Derive it from x's own inferred type
             instead, so e.g. Array.make n Void correctly infers as
             RArray (RUserType "bucket") rather than silently defaulting
             to RArray RInt. *)
          let x_ty = term_type_infer ctx x in
          let elem_bt = match x_ty with RRefined(_, bt, _) -> bt | _ -> RInt in
          RRefined ("v", RArray elem_bt, EBinOp (Eq, EVar "v", EArrayMake (n, x)))
      | EArrayGet (a, i) ->
          (* Same fix as EArrayMake, mirrored: a.(i)'s own return type used
             to be hardcoded RInt regardless of a's real element type —
             derive it from a's own inferred array type instead. *)
          let a_ty = term_type_infer ctx a in
          let elem_bt = match a_ty with RRefined(_, RArray bt, _) -> bt | _ -> RInt in
          ignore (term_type_infer ctx i);
          RRefined ("v", elem_bt, EBinOp (Eq, EVar "v", EArrayGet (a, i)))
      | EArraySet (a, i, new_v) ->
          let a_ty = term_type_infer ctx a in
          let elem_bt = match a_ty with RRefined(_, RArray bt, _) -> bt | _ -> RInt in
          ignore (term_type_infer ctx i);
          ignore (term_type_infer ctx new_v);
          RRefined ("v", RArray elem_bt, EBinOp (Eq, EVar "v", EArraySet (a, i, new_v)))
      | EArrayLen a ->
          ignore (term_type_infer ctx a);
          RRefined ("v", RInt, EBinOp (Eq, EVar "v", EArrayLen a))
      | EMatchFail ->
            RRefined("v", RInt, EBool true)

and term_type_check ctx e target =
  traced ~subject:(JCheck (e, target)) ~rule:(rule_check e) ctx
    ~finish:(fun n () -> n.j_status <- JOk)
    (fun () -> term_type_check_impl ctx e target)

and term_type_check_impl ctx e target =
  (* Shallow strip: peel one EAnnot only, not recursively, so ELetRec bodies
     keep their EAnnot wrapper for the `match body with EAnnot(_, ann_ty)` handler. *)
  let e = match e with EAnnot(inner, _) -> inner | _ -> e in
  log "[Check] Checking against %s\n" (typ_to_string target);
  match e with
  | EMatchFail ->
        (* Sentinel — Z3 compiler substitutes the continuation. Accept at any type. *)
        ()
  | EFun (arg, body) ->
      begin match target with
      | RArrow (formal, t_in, t_out) ->
          log "[Bidir] Function check: pushing arg type into body\n";
          let t_out' = subst_in_type formal (EVar arg) t_out in
          let ctx' = add_to_ctx ctx arg t_in in
          term_type_check ctx' body t_out'
      | RRefined _ ->
          raise (TypeError (Printf.sprintf "Type Mismatch: Expected value of type %s, but found lambda" (typ_to_string target)))
      end

  | EIf (cond, et, ef) ->
      log "[Bidir] If-check: propagating target to both branches\n";
      let _ = term_type_infer ctx cond in
      let ctx_t = add_path_condition ctx cond in
      let ctx_f = add_path_condition ctx (EBinOp(Eq, cond, EBool false)) in
      term_type_check ctx_t et target;
      term_type_check ctx_f ef target

  | EMatch (scrutinee, cases) ->
        log "[Bidir] Match-check: propagating target to all branches\n";
        let scrut_ty = term_type_infer ctx scrutinee in
        let scrut_base = match scrut_ty with
          | RRefined(_, b, _) -> b | _ -> RInt in
        let resolve_ctor cname =
          match scrut_base, cname with
          | RList(RUserType elem), "[]" -> elem ^ "LNil"
          | RList(RUserType elem), "::" -> elem ^ "LCons"
          (* Missing here until now — term_type_infer's own resolve_ctor
             (above) already had these two cases, but this is a genuinely
             separate copy of the same logic and never got the same fix,
             so a bare "::"/"[]" scrutinizing a list-of-pairs (e.g.
             data/cameleer_same_fringe.ml's `enum = (int*tree) list`)
             resolved to the *generic plain-int-list* Cons/Nil instead of
             the real pair_<s1>_<s2>LCons/LNil — silently mistyping every
             field read off the pair (confirmed: eq_enum's own `r1`/`r2`
             came back Int instead of tree, corrupting the later
             `mk_zipper r1 e1'` call into a genuine "Base type mismatch"). *)
          | RList(RPair(t1,t2)), "[]" ->
              Printf.sprintf "pair_%s_%sLNil"
                (Logic.sort_component_name t1) (Logic.sort_component_name t2)
          | RList(RPair(t1,t2)), "::" ->
              Printf.sprintf "pair_%s_%sLCons"
                (Logic.sort_component_name t1) (Logic.sort_component_name t2)
          | _ -> cname
        in
        (* Must be globally fresh — see the identical fix (and its full
           rationale) in term_type_infer's own EMatch case above. *)
        let scrut_var = match strip_annot scrutinee with EVar x -> x | _ -> fresh_name "temp_scrut" in
        List.iter (fun (cname, arg_names, body) ->
          if cname = "_" then begin
            (* Dead arms from translate_sub_pat (body = EMatchFail or EVar "__match_fail__")
               are skipped. Wildcard arms with real bodies come from multi-case tuple matches
               (Tpat_tuple) translated in parser_frontend.ml — check those. *)
            match body with
            | EMatchFail | EVar "__match_fail__" -> ()
            | _ -> term_type_check ctx body target
          end
          else begin
            let resolved = resolve_ctor cname in
            let info = try Hashtbl.find global_ctor_env resolved
                        with Not_found -> raise (TypeError ("Unknown ctor: " ^ resolved)) in
            (* Must be globally fresh across nested matches — see the
               identical fix (and its full rationale) in term_type_infer's
               own EMatch case above. *)
            let arg_names_fresh = List.map (fun name ->
              if name = "_" then fresh_name "_w" else name
            ) arg_names in
            let ctx_with_scrut =
              if List.mem_assoc scrut_var ctx then ctx
              else add_to_ctx ctx scrut_var (RRefined(scrut_var, scrut_base, EBool true))
            in
            let ctx_branch = List.fold_left2 (fun acc arg_var arg_type ->
              add_to_ctx acc arg_var (RRefined(arg_var, arg_type, EBool true))
            ) ctx_with_scrut arg_names_fresh info.c_args in
            let pattern_expr = ECtor(resolved, List.map (fun x -> EVar x) arg_names_fresh) in
            let scrut_link = match scrut_ty with
              | RRefined(v0, _, phi0) -> subst_expr v0 (EVar scrut_var) phi0
              | _ -> EBool true
            in
            let path_condition = EBinOp(And, scrut_link, EBinOp(Eq, EVar scrut_var, pattern_expr)) in
            let ctx_refined = add_path_condition ctx_branch path_condition in
            term_type_check ctx_refined body target
          end
        ) cases

  | ELet (x, rhs, body) ->
      log "[Bidir] Let-check: binding '%s' with minimal type\n" x;
      begin match rhs with
      | EFun(arg, fn_body) | EAnnot(EFun(arg, fn_body), _) ->
          register_global_definition x arg fn_body
      | _ -> ()
      end;
      let x_bind =
        if List.mem_assoc x ctx then fresh_name x
        else x
      in
      let body' =
        if x_bind = x then body
        else subst_expr x (EVar x_bind) body
      in
      let rhs_ty = term_type_infer ctx rhs in
      let rhs_bound = match rhs_ty with
        | RArrow _ -> rhs_ty
        | RRefined(v, b, p) -> RRefined(x_bind, b, subst_expr v (EVar x_bind) p)
      in
      let ctx' = add_to_ctx ctx x_bind rhs_bound in
      term_type_check ctx' body' target

  | ELetRec (f, body, rest, _) ->
      (* Substitute type variables in the function's annotation using
         concrete types from ctx.  E.g. when aux : 'a list -> 'a list and
         l : tree_list is in scope, 'a is concretized to tree automatically. *)
      let tvar_subst = extract_tvar_subst ctx in
      let placeholder_ty =
        match body with
        | EAnnot(_, ann_ty) ->
            let ann_ty_concrete =
              if tvar_subst = [] then ann_ty
              else subst_tvars_bt tvar_subst ann_ty
            in
            let rec build = function
              | Ast.RArrow(t_param, t_rest) ->
                  RArrow("x", basetype_to_rtyp t_param, build t_rest)
              | b -> RRefined("v", b, EBool true)
            in
            build ann_ty_concrete
        | _ ->
            (* No annotation on the recursive fn.  Infer arity (count EFun
               wrappers) and use the concrete list type from tvar_subst so
               params like us/ys get tree_list rather than Int. *)
            let rec count_arity e = match strip_annot e with
              | EFun(_, inner) -> 1 + count_arity inner | _ -> 0
            in
            let n = count_arity body in
            (match tvar_subst with
             | (_, concrete_bt) :: _ when n > 0 ->
                 let list_bt = RList concrete_bt in
                 let rec build i =
                   if i = 0 then RRefined("v", list_bt, EBool true)
                   else RArrow("x", basetype_to_rtyp list_bt, build (i - 1))
                 in
                 build n
             | _ ->
                 RArrow("x",
                   RRefined("x", RInt, EBool true),
                   RRefined("v", RInt, EBool true)))
      in
      let ctx_rec = (f, placeholder_ty) :: ctx in
      (* Unannotated body: wrap with a concrete annotation so that EFun params
         (us, ys …) get their concrete types via the EAnnot(EFun) path instead
         of always defaulting to Int in the bare EFun case. *)
      let body_for_infer = match body with
        | EAnnot _ -> body
        | _ ->
            (match tvar_subst with
             | (_, concrete_bt) :: _ ->
                 let rec count_arity e = match strip_annot e with
                   | EFun(_, inner) -> 1 + count_arity inner | _ -> 0
                 in
                 let n = count_arity body in
                 if n > 0 then
                   let list_bt = RList concrete_bt in
                   let rec build_bt i =
                     if i = 0 then list_bt
                     else Ast.RArrow(list_bt, build_bt (i - 1))
                   in
                   EAnnot(body, build_bt n)
                 else body
             | _ -> body)
      in
      let func_ty = term_type_infer ctx_rec body_for_infer in
      (match body_for_infer with
        | EAnnot(EFun(arg, fun_body), _) ->
            register_global_definition ~full_expr:body_for_infer f arg fun_body
        | EFun(arg, fun_body) ->
            register_global_definition f arg fun_body
        | _ ->
            (match body with
            | EAnnot(EFun(arg, fun_body), _) ->
                register_global_definition ~full_expr:body f arg fun_body
            | EFun(arg, fun_body) ->
                register_global_definition f arg fun_body
            | _ -> ()));
      let ctx_next = add_to_ctx ctx f func_ty in
      term_type_check ctx_next rest target

  | _ ->
    let inferred = (try term_type_infer ctx e
                         with e ->
                           log "[Debug] term_type_infer failed: %s\n" (Printexc.to_string e);
                           basetype_to_rtyp RInt) in
          spec_check_mode := true;
          (try
            Fun.protect
              ~finally:(fun () -> spec_check_mode := false)
              (fun () ->
                match is_subtype ctx inferred target with
                | Valid -> ()
                | Invalid cex_list ->
                    let cex_json_parts = List.map (fun (k, v) ->
                      Printf.sprintf "\"%s\": \"%s\"" k (String.escaped v)) cex_list in
                    let json_msg = Printf.sprintf "JSON{%s}" (String.concat ", " cex_json_parts) in
                    raise (TypeError json_msg)
                | Unknown ->
                    raise (TypeError "JSON{\"Error\": \"Verification Failed: Solver returned Unknown\"}")
              )
          with TypeError _ as e -> raise e
             | e ->
                 log "[Debug] is_subtype/Fun.protect failed: %s\n" (Printexc.to_string e);
                 spec_check_mode := false;
                 raise (TypeError "JSON{\"Error\": \"Verification Failed: Solver error\"}"))

and typ_to_string = function
  | RRefined (v, b, _) -> Printf.sprintf "{%s:%s | ...}" v (base_type_to_string b)
  | RArrow (x, t1, t2) -> Printf.sprintf "(%s:%s -> %s)" x (typ_to_string t1) (typ_to_string t2)

let parse_precondition_with_args arg_names precond_str =
  (* Add stubs for all shape predicates and registered functions so names
     like is_avl_avl, mem_avl, height_avl etc. are bound in OCaml's
     type-checker when parsing the precondition string. *)

  let pred_stubs =
    let shape_stubs = Hashtbl.fold (fun name _ acc ->
      Printf.sprintf "let %s x y z = x = x && y = y && z = z in " name :: acc
    ) Logic.shape_pred_registry [] in
    let fn_stubs = Hashtbl.fold (fun name _ acc ->
      Printf.sprintf "let %s x y z = x = x && y = y && z = z in " name :: acc
    ) Logic.registered_functions [] in
    String.concat "" (shape_stubs @ fn_stubs)
  in
  let env_source =
    pred_stubs ^
    String.concat "" (List.map (fun arg ->
      Printf.sprintf "let %s _ = () in let %s = Obj.magic () in " arg arg
    ) arg_names)
  in
  let full_source = env_source ^ "(" ^ precond_str ^ ")" in
  let parsed = Parser_frontend.parse_expr full_source in
  let rec strip_wrappers e = match e with
    | EAnnot(inner, _) -> strip_wrappers inner
    | ELet(_, _, body) -> strip_wrappers body
    | _ -> e
  in
  strip_wrappers parsed

   (* Regenerated `type ... = ...` source for every ADT in the program, set by
      `verify` before any spec string is parsed. Spec strings are parsed as a
      bare OCaml expression with no notion of the program's types, so without
      this, referencing a nullary constructor (`h <> E`) or a record field
      (`p.x`) always fails with "Unbound constructor"/"Unbound record field" —
      this preamble is type-checked first (see Parser_frontend.parse_expr's
      ~type_preamble) so those become resolvable. *)
   let program_type_decls_src : string ref = ref ""

   let synthesize_type_decls (program : Ast.program) : string =
     let dtypes = List.filter_map (function Ast.DType (n, cs) -> Some (n, cs) | _ -> None) program in
     let render_ctor (cname, args) =
       if args = [] then cname
       else cname ^ " of " ^ String.concat " * " (List.map Ast.string_of_basetype args)
     in
     let render_one kw (name, ctors) =
       match Hashtbl.find_opt Parser_frontend.record_field_names name, ctors with
       | Some fields, [(_, arg_types)] when List.length fields = List.length arg_types ->
           let field_strs = List.map2 (fun f t ->
             Printf.sprintf "mutable %s : %s" f (Ast.string_of_basetype t)) fields arg_types in
           Printf.sprintf "%s %s = { %s }" kw name (String.concat "; " field_strs)
       | _ ->
           Printf.sprintf "%s %s = %s" kw name (String.concat " | " (List.map render_ctor ctors))
     in
     match dtypes with
     | [] -> ""
     | first :: rest ->
         (render_one "type" first :: List.map (render_one "and") rest
          |> String.concat "\n") ^ "\n"

   let rec parse_spec_with_args (arg_names : string list) (spec_str : string) : Ast.expr =
     let spec_str = String.trim spec_str in
     let spec_str = Str.global_replace (Str.regexp "!=") "<>" spec_str in
     let spec_str = Str.global_replace (Str.regexp "~-") "-" spec_str in
     (* old(e) — Gospel's pre-state reference. In this project's SSA
        mutation model a mutated parameter's ORIGINAL name is never
        shadowed: term_type_check's ELet case renames any *new* binding
        of an already-bound name to a fresh one (fresh_name x) rather
        than overwriting the existing ctx entry, so the parameter's own
        original binding stays reachable under its own name all the way
        through to the function's return point — confirmed by this
        project's own existing, working specs (vocal_queue.ml's enqueue:
        "mem_list v.back u <==> u = x || mem_list q.back u" already
        relies on bare q.back meaning the PRE-mutation value, v.back the
        post-mutation one). So old(q) and bare q are already semantically
        identical here — no separate pre-state tracking/substitution is
        needed, unlike a genuinely aliased/imperative model. Scoped to
        old(<identifier>) (parenthesized, single identifier), matching
        Gospel's own most common usage; a bare `old e` for an arbitrary
        expression e isn't handled since nothing in this codebase's spec
        grammar needs it yet. *)
     let spec_str = Str.global_replace
       (Str.regexp "old(\\([a-zA-Z_][a-zA-Z0-9_']*\\))") "\\1" spec_str in
     (* Reparenthesize a spec string so &&, ||, ==>, <==> get standard
        logical-convention precedence (loosest to tightest: <==>, ==>, ||,
        &&) instead of OCaml's real precedence. OCaml classifies a custom
        infix operator's precedence solely by its first character, so
        "==>" (starts with '=') and "<==>" (starts with '<') both land at
        comparison-operator precedence — *tighter* than || and &&, the
        opposite of what every spec here assumes. Left unfixed, "A ==> B
        || C" silently parses as "(A ==> B) || C". This is a hard OCaml
        grammar constraint (no available operator spelling binds looser
        than ||), so the fix has to happen textually, before the string
        reaches the real OCaml parser. forall/exists are treated as
        consuming the rest of their enclosing scope, matching how their
        body is already understood to extend as far right as possible.
        Supersedes the old fix_iff_prec (which only handled one bare,
        top-level "<==>" and nothing else). *)
     let normalize_logical_precedence (s : string) : string =
       let is_ident_char c =
         (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
         (c >= '0' && c <= '9') || c = '_' || c = '\''
       in
       let matches_at s i lit =
         let l = String.length lit in
         i + l <= String.length s && String.sub s i l = lit
       in
       let rec tokenize s lo hi =
         if lo >= hi then []
         else begin
           let depth = ref 0 in
           let atom_start = ref lo in
           let toks = ref [] in
           let i = ref lo in
           let done_ = ref false in
           let flush upto =
             if upto > !atom_start then
               toks := (`Atom (String.sub s !atom_start (upto - !atom_start))) :: !toks
           in
           while not !done_ && !i < hi do
             let c = s.[!i] in
             let at_word_start =
               !i = 0 || not (is_ident_char s.[!i - 1])
             in
             if !depth = 0 && at_word_start
                && (matches_at s !i "forall" || matches_at s !i "exists")
                && (let kwlen = 6 in
                    !i + kwlen < hi && not (is_ident_char s.[!i + kwlen]))
             then begin
               flush !i;
               let kw = if matches_at s !i "forall" then "forall" else "exists" in
               let kwlen = String.length kw in
               (match (try Some (String.index_from s (!i + kwlen) ',') with Not_found -> None) with
                | Some comma_idx when comma_idx < hi ->
                    let vars_str = String.sub s (!i + kwlen) (comma_idx - (!i + kwlen)) in
                    let body = normalize_range s (comma_idx + 1) hi in
                    toks := (`Atom (Printf.sprintf "(%s %s, %s)" kw (String.trim vars_str) body)) :: !toks
                | _ ->
                    toks := (`Atom (String.sub s !i (hi - !i))) :: !toks);
               i := hi; done_ := true
             end
             else if !depth = 0 && matches_at s !i "<==>" then begin
               flush !i; toks := `Op "<==>" :: !toks; i := !i + 4; atom_start := !i
             end
             else if !depth = 0 && matches_at s !i "==>" then begin
               flush !i; toks := `Op "==>" :: !toks; i := !i + 3; atom_start := !i
             end
             else if !depth = 0 && matches_at s !i "||" then begin
               flush !i; toks := `Op "||" :: !toks; i := !i + 2; atom_start := !i
             end
             else if !depth = 0 && matches_at s !i "&&" then begin
               flush !i; toks := `Op "&&" :: !toks; i := !i + 2; atom_start := !i
             end
             else begin
               (if c = '(' || c = '[' then incr depth
                else if c = ')' || c = ']' then decr depth);
               incr i
             end
           done;
           if not !done_ then flush hi;
           List.rev !toks
         end
       and rebuild_atom (txt : string) : string =
         let t = String.trim txt in
         let tn = String.length t in
         if tn >= 2 && t.[0] = '(' && t.[tn - 1] = ')' then begin
           let depth = ref 0 in
           let matches_outer = ref true in
           for j = 0 to tn - 1 do
             (if t.[j] = '(' then incr depth
              else if t.[j] = ')' then decr depth);
             if !depth = 0 && j < tn - 1 then matches_outer := false
           done;
           (* An atom of the exact shape "(forall VARS, BODY)"/
              "(exists VARS, BODY)" is tokenize's OWN output for its
              forall/exists special case just above — it already fully
              normalized BODY internally (via normalize_range on the
              comma's tail) before wrapping the result in this one pair
              of parens. Recursing into normalize_range on the STRIPPED
              content here would hand back "forall VARS, BODY", which
              tokenize's forall/exists branch matches AGAIN (it fires
              once its argument's outer wrapping is gone, i.e. at
              depth=0) — producing the identical "(forall VARS, BODY)"
              atom right back, forever: an unconditional infinite
              recursion for ANY forall/exists that isn't already at the
              very top level of the whole spec string (a top-level one
              is bypassed entirely by this function's own caller, the
              `starts_with "forall" spec_str` branch above — which is
              why simple "forall u, ..." specs were never affected).
              Confirmed via direct reproduction: data/cameleer_set.ml's
              `subset`, spec "v <==> (forall u, mem_tree t1 u ==>
              mem_tree t2 u)" — the forall is nested inside the iff, not
              at the top level — spun at 100% CPU for 120+ seconds with
              zero log output, i.e. stuck before ever reaching Z3, only
              traced to this exact recursion via flush-guaranteed
              checkpoints bisecting the call chain. Treat this shape as
              already-final and stop recursing. *)
           let inner_is_forall =
             tn >= 3 &&
             (matches_at t 1 "forall" || matches_at t 1 "exists")
           in
           if !matches_outer && not inner_is_forall
           then "(" ^ normalize_range t 1 (tn - 1) ^ ")" else t
         end else t
       and build (toks : [`Op of string | `Atom of string] list) : string =
         match toks with
         | [] -> ""
         | [`Atom a] -> rebuild_atom a
         | _ ->
             let precedence = ["<==>"; "==>"; "||"; "&&"] in
             let level_present lvl =
               List.exists (function `Op o -> o = lvl | `Atom _ -> false) toks in
             (match List.find_opt level_present precedence with
              | None -> String.concat "" (List.map (function `Atom a -> a | `Op o -> o) toks)
              | Some lvl ->
                  let idxs = List.mapi (fun i t -> (i, t)) toks in
                  let last_idx = List.fold_left (fun acc (i, t) ->
                    match t with `Op o when o = lvl -> Some i | _ -> acc) None idxs in
                  let idx = Option.get last_idx in
                  let left  = List.filteri (fun i _ -> i < idx) toks in
                  let right = List.filteri (fun i _ -> i > idx) toks in
                  "(" ^ build left ^ ") " ^ lvl ^ " (" ^ build right ^ ")")
       and normalize_range (s : string) (lo : int) (hi : int) : string =
         build (tokenize s lo hi)
       in
       normalize_range s 0 (String.length s)
     in
     let starts_with pfx s =
       String.length s >= String.length pfx &&
       String.sub s 0 (String.length pfx) = pfx
     in
     (* Embedded (non-leading) forall/exists as the RHS of a top-level
        "<==>"/"==>" — e.g. "v <==> (forall u, mem_tree t1 u ==>
        mem_tree t2 u)" (data/cameleer_set.ml's `subset`,
        data/cameleer_same_fringe.ml's `same_fringe`). The leading-
        "forall" branch below only handles a forall spanning the WHOLE
        spec string; normalize_logical_precedence's own inner_is_forall
        guard (see its comment above) deliberately leaves an embedded
        "(forall ..., ...)" atom untouched rather than mangling it (that
        guard exists purely to stop an infinite recursion this exact
        shape used to trigger — confirmed via data/cameleer_set.ml's
        `subset` spinning at 100% CPU for 120+ seconds before that fix),
        but leaving it untouched still hands literal "forall ..." text
        to Parser_frontend.parse_expr afterward, which has no notion of
        "forall" as a keyword and fails with a real OCaml type error
        ("forall u, e" parses as the 2-tuple "(forall u), e"). Fixed
        properly here: detect this specific shape by depth-tracking for
        the first top-level "<==>"/"==>" (an embedded forall lives
        strictly inside its own wrapping parens, so it can never itself
        be mistaken for this top-level split point), and — if the RHS
        (after stripping one layer of wrapping parens, if present)
        itself starts with "forall"/"exists" — parse each half
        separately (LHS via this same function recursively; RHS via the
        existing leading-forall branch, which already builds a real
        Ast.EForall) and recombine as a genuine EBinOp, instead of
        asking the plain OCaml parser to somehow understand "forall" as
        text. *)
     let find_top_level_biconditional_or_implies (s : string) : (int * int * string) option =
       let matches_at i lit =
         let l = String.length lit in
         i + l <= String.length s && String.sub s i l = lit
       in
       let n = String.length s in
       let depth = ref 0 in
       let result = ref None in
       let i = ref 0 in
       while !result = None && !i < n do
         (if !depth = 0 && matches_at !i "<==>" then result := Some (!i, 4, "<==>")
          else if !depth = 0 && matches_at !i "==>" then result := Some (!i, 3, "==>"));
         (if !result = None then
            (match s.[!i] with
             | '(' | '[' -> incr depth
             | ')' | ']' -> decr depth
             | _ -> ()));
         if !result = None then incr i
       done;
       !result
     in
     let embedded_forall_split (s : string) : (string * string * string) option =
       match find_top_level_biconditional_or_implies s with
       | None -> None
       | Some (idx, oplen, op) ->
           let lhs = String.trim (String.sub s 0 idx) in
           let rhs = String.trim (String.sub s (idx + oplen) (String.length s - idx - oplen)) in
           let rn = String.length rhs in
           let rhs_inner =
             if rn >= 2 && rhs.[0] = '(' && rhs.[rn - 1] = ')' then begin
               let d = ref 0 and outer = ref true in
               for j = 0 to rn - 1 do
                 (match rhs.[j] with '(' -> incr d | ')' -> decr d | _ -> ());
                 if !d = 0 && j < rn - 1 then outer := false
               done;
               if !outer then String.trim (String.sub rhs 1 (rn - 2)) else rhs
             end else rhs
           in
           let starts pfx t =
             String.length t >= String.length pfx && String.sub t 0 (String.length pfx) = pfx
           in
           if starts "forall" rhs_inner || starts "exists" rhs_inner
           then Some (op, lhs, rhs_inner)
           else None
     in
     let shape_stubs =
       Hashtbl.fold (fun name decl acc ->
         let arity = Z3.FuncDecl.get_arity decl in
         let dummy_args = String.concat " " (List.init arity (fun _ -> "_")) in
         (* shape_pred_registry isn't exclusively Bool-returning predicates
            — it also holds Int-returning entries registered purely for
            filter_relevant_axioms's "subject" detection (heap_max/heap_min,
            witness_all_less_<type>/witness_all_greater_<type>/etc.). A
            stub that always types as `false` breaks OCaml-level parsing
            the moment a spec actually references one of those (e.g.
            `v = heap_max h`) with a real Sort mismatch masked as a
            confusing OCaml type error. Mirror fn_stubs's own
            range-sort-aware stub value below instead of hardcoding bool. *)
         let ret_sort = Z3.FuncDecl.get_range decl in
         let ret_val =
           if Z3.Sort.equal ret_sort (Z3.Boolean.mk_sort Solver.ctx)
           then "false" else "0"
         in
         (Printf.sprintf "let %s %s = %s in " name dummy_args ret_val) :: acc
       ) Logic.shape_pred_registry []
       |> String.concat ""
     in

     let implies_stub = "let (==>) (a : bool) (b : bool) = if a then b else true in " in
     let iff_stub = "let (<==>) (a : bool) (b : bool) = a = b in " in

     let fn_stubs =
       Hashtbl.fold (fun name decl acc ->
         if Hashtbl.mem Logic.shape_pred_registry name then acc
         else
           let ret_sort = Z3.FuncDecl.get_range decl in
           let ret_val =
             if Z3.Sort.equal ret_sort (Z3.Boolean.mk_sort Solver.ctx)
             then "false" else "0"
           in
           let arity = Z3.FuncDecl.get_arity decl in
           let dummy_args =
             if arity = 0 then "_dummy"
             else String.concat " " (List.init arity (fun _ -> "_"))
           in
           (Printf.sprintf "let %s %s = %s in " name dummy_args ret_val) :: acc
       ) Logic.registered_functions []
       |> String.concat ""
     in
     match embedded_forall_split spec_str with
     | Some (op, lhs_str, rhs_str) ->
         let lhs_ast = parse_spec_with_args arg_names lhs_str in
         let rhs_ast = parse_spec_with_args arg_names rhs_str in
         Ast.EBinOp ((if op = "<==>" then Ast.Iff else Ast.Implies), lhs_ast, rhs_ast)
     | None ->
     if starts_with "forall" spec_str then begin
       let after_forall = String.trim (String.sub spec_str 6 (String.length spec_str - 6)) in
       let comma_idx = try String.index after_forall ','
         with Not_found -> raise (TypeError "Forall spec missing ','") in
       let vars_str = String.sub after_forall 0 comma_idx in
       let body_str = String.trim (String.sub after_forall (comma_idx+1)
         (String.length after_forall - comma_idx - 1)) in
       let body_str = normalize_logical_precedence body_str in
       let qvars = String.split_on_char ' ' vars_str
         |> List.map String.trim |> List.filter (fun s -> s <> "") in
       let env_source =
         shape_stubs ^ fn_stubs ^ implies_stub ^ iff_stub
         ^ (List.map (fun a -> Printf.sprintf "let %s _ = () in let %s = Obj.magic () in " a a) arg_names |> String.concat "")
         ^ (List.map (fun q -> Printf.sprintf "let %s _ = () in let %s = Obj.magic () in " q q) qvars  |> String.concat "")
       in
       let body_expr = Parser_frontend.parse_expr ~type_preamble:!program_type_decls_src
         (env_source ^ "(" ^ body_str ^ ")") in
       let rec strip e = match e with
         | EAnnot(i,_) -> strip i | ELet(_,_,b) -> strip b | _ -> e in
       EForall (qvars, strip body_expr)
     end else begin
       let spec_str = normalize_logical_precedence spec_str in
       let env_source =
         shape_stubs ^ fn_stubs ^ implies_stub ^ iff_stub
         ^ (List.map (fun a -> Printf.sprintf "let %s _ = () in let %s = Obj.magic () in " a a) arg_names |> String.concat "")
       in
       let parsed = Parser_frontend.parse_expr ~type_preamble:!program_type_decls_src
         (env_source ^ "(" ^ spec_str ^ ")") in
       let rec strip e = match e with
         | EAnnot(i,_) -> strip i | ELet(_,_,b) -> strip b | _ -> e in
       strip parsed
     end

let rec instantiate_to_int (t : rtyp) : rtyp =
  match t with
  | RRefined(v, RVar _, p) ->
      RRefined(v, RInt, p)
  | RRefined(v, b, p) ->
      RRefined(v, b, p)
  | RArrow(x, t1, t2) ->
      RArrow(x, instantiate_to_int t1, instantiate_to_int t2)


(* ------------------------------------------------------------------ *)
(* Type variable concretization.                                       *)
(*                                                                     *)
(* The verifier works monomorphically.  When a function has a          *)
(* polymorphic type ('a list -> 'a list) but the @@requires clause     *)
(* implies a concrete sort (e.g. is_binheap l => l : tree_list),       *)
(* we instantiate 'a with the correct concrete element type.           *)
(* ------------------------------------------------------------------ *)

let verify program spec_str =
  Hashtbl.clear global_ctor_env;
  Hashtbl.clear global_fn_env;
  counter := 0;
  name_map |> Hashtbl.reset;
  Solver.reset ();
  try
    match List.rev program with
    | [] -> Invalid [("Error", "Empty program provided")]
    | target_decl :: rest_rev ->
        let helpers = List.rev rest_rev in

        (* Collect every @@requires/@@ensures raw string across the WHOLE
           program (not just the one spec_str being checked) into a single
           corpus, and hand it to Solver BEFORE any register_adt call —
           see register_adt's own comment for how it's used to avoid
           deriving shape-predicate bridge axioms for auto-detected
           families the program's specs never actually reference. spec_str
           itself is included too, since it's effectively the target's own
           ensures clause, just passed separately rather than embedded in
           the file. *)
        let contract_strings decl = match decl with
          | Ast.DLet (_, _, _, Some clauses) ->
              List.map (function
                | Ast.Requires (_, s) -> s
                | Ast.Ensures (_, s) -> s
              ) clauses
          | _ -> []
        in
        let all_spec_strings =
          spec_str :: List.concat_map contract_strings (helpers @ [target_decl])
        in
        Solver.specs_corpus := String.concat " \n " all_spec_strings;

        register_adt "list" [
            ("[]",  []);
            ("::",  [RInt; RUserType "list"])
          ];
        program_type_decls_src := synthesize_type_decls program;
        (* Eagerly register the int-array sort so its Z3 sort is already in
           z3_sort_map by name ("array_int") before define_function resolves
           a function's declared return sort from that string — otherwise the
           lookup falls through to a bogus Int fallback and add_rec_def fails
           with a sort mismatch. *)
        ignore (Logic.type_to_sort Solver.ctx (RArray RInt));

        (* Pre-pass: register ALL ADT types before processing any function
           helpers. This ensures shape predicates (is_binheap, is_tree, etc.)
           are in shape_pred_registry before any @@requires/@@ensures spec
           string is parsed for the first DLet. *)
        List.iter (fun decl ->
          match decl with
          | Ast.DType (name, ctors) ->
              log "[Info] Registering ADT: %s\n" name;
              register_adt name ctors
          | _ -> ()
        ) helpers;
        Solver.register_array_length_nonneg RInt;

        (* Pre-pass: register pair sorts for any RPair types that appear in
           function return type annotations — needed for fst/snd in specs
           when no ADT has pair-typed fields to trigger registration normally. *)
        let rec reg_pair_bt bt =
          match bt with
          | RList (RPair (t1, t2)) ->
              (* A list *of* pairs (e.g. data/zip.ml's `(int*int) list`
                 return type) — needs the pair-list's own Nil/Cons in
                 global_ctor_env too, unlike a bare RPair below. Checked
                 before the generic RList case so this doesn't fall
                 through to the bare-RPair registration only. *)
              Solver.register_pair_sort ~derive_list_membership:true t1 t2;
              register_pair_ctor_env t1 t2;
              register_pair_list_ctor_env t1 t2
          | RPair (t1, t2) ->
              (* A pair *of* something (e.g. data/lazyqueue_checkf.ml's
                 `int list * int list` return type) — only needs its own
                 constructor, not a pair-list Nil/Cons it never uses; see
                 register_pair_list_ctor_env's own comment for why
                 registering that unconditionally here was a real bug. *)
              Solver.register_pair_sort t1 t2;
              register_pair_ctor_env t1 t2
          | RArray elem_bt ->
              ignore (Logic.type_to_sort Solver.ctx (RArray elem_bt));
              Solver.register_array_length_nonneg elem_bt
          | RList t -> reg_pair_bt t
          | RArrow (_, t2) -> reg_pair_bt t2
          | _ -> ()
        in
        let rec reg_pair_expr e =
          match e with
          | EAnnot (inner, bt) -> reg_pair_bt bt; reg_pair_expr inner
          | EFun (_, body)     -> reg_pair_expr body
          | _                  -> ()
        in
        List.iter (function
          | Ast.DLet (_, _, expr, _) -> reg_pair_expr expr
          | _ -> ()
        ) (helpers @ [target_decl]);

        (* Normalize-pass: rewrite all "::" / "[]" constructors in every DLet
           body to their element-typed versions (e.g. "treeLCons"/"treeLNil").
           Must happen AFTER the pre-pass so global_ctor_env has the typed ctors.
           This ensures term_type_check, term_type_infer, and register_global_definition
           all see consistent constructor names throughout. *)
        let normalize_decl = function
          | Ast.DLet (name, args, expr, contract) ->
              Ast.DLet (name, args, normalize_list_ctors expr, contract)
          | other -> other
        in
        let helpers     = List.map normalize_decl helpers in
        let target_decl = normalize_decl target_decl in
        let ctx_with_deps = List.fold_left (fun ctx decl ->
          match decl with
          | Ast.DType (name, _) ->
              (* Already registered in pre-pass above — skip *)
              log "[Info] ADT '%s' already registered in pre-pass\n" name;
              ctx
          | Ast.DLet (name, _, val_expr, contract_opt) ->
              log "[Verify] Processing helper '%s'\n" name;
              (match val_expr with
               | Ast.EAnnot(Ast.EFun(pname, _), ty) ->
                   log "[Verify] Helper has EAnnot(EFun('%s', ...), %s)\n"
                     pname (string_of_basetype ty)
               | Ast.EFun(pname, _) ->
                   log "[Verify] Helper has bare EFun('%s', ...) NO ANNOTATION\n" pname
               | _ -> log "[Verify] Helper is not a function...\n"
              );
              let has_ensures = match contract_opt with
                  | Some clauses -> List.exists (function Ast.Ensures _ -> true | _ -> false) clauses
                  | None -> false
                in
                if not has_ensures then begin
                  match val_expr with
                  | Ast.EAnnot(Ast.EFun(arg, fun_body), _) ->
                      register_global_definition ~full_expr:val_expr name arg fun_body
                  | Ast.EFun(arg, fun_body) ->
                      register_global_definition name arg fun_body
                  | _ -> ()
                end;

              let annotated_ensures = match contract_opt with
                              | Some clauses -> List.filter_map (function
                                  | Ast.Ensures (arg_ns, s) -> Some (arg_ns, s) | _ -> None) clauses
                              | None -> []
                            in
                            let annotated_requires = match contract_opt with
                              | Some clauses -> List.filter_map (function
                                  | Ast.Requires (arg_ns, s) ->
                                      Some (parse_spec_with_args arg_ns s)
                                  | _ -> None) clauses
                              | None -> []
                            in

                            (* When @ensures is present AND the helper has an OCaml type
                               annotation, skip term_type_infer entirely — just read arg
                               types from the annotation and build public_t from @ensures.
                               This avoids running expensive inference on helpers with
                               ELet chains (balanceLL, balanceLR). *)
                            let has_ann = match val_expr with Ast.EAnnot _ -> true | _ -> false in

                            let (public_t, arg_sorts_for_axiom) =
                              match annotated_ensures, has_ann with
                              | _ :: _, true ->
                                  (* Conjoin ALL @@ensures clauses into one predicate *)
                                  let ens_spec =
                                    let all_specs = List.map (fun (ns, s) ->
                                      parse_spec_with_args ns s) annotated_ensures in
                                    match all_specs with
                                    | []     -> EBool true
                                    | [s]    -> s
                                    | s :: rest ->
                                        List.fold_left (fun acc e ->
                                          EBinOp(And, acc, e)) s rest
                                  in
                                  (* Walk the OCaml basetype annotation to collect arg names/sorts.
                                     Use the ACTUAL parameter names from arg_ns — not positional "arg0",
                                     "arg1" etc. The spec string uses the real names (e.g. "nodea") so
                                     the subst_map in assert_spec_axiom must use the same names to
                                     correctly substitute FVar "nodea" with the avl-sorted bound var. *)
                                  let ann_ty = match val_expr with
                                    | Ast.EAnnot(_, ty) -> ty | _ -> Ast.RInt
                                  in
                                  let rec walk ty remaining_names acc_sorts =
                                    match ty with
                                    | Ast.RArrow(t_arg, t_rest) ->
                                        let sort_str = basetype_to_sort_str t_arg in
                                        (* Use the actual parameter name if available *)
                                        let arg_nm = match remaining_names with
                                          | nm :: _ -> nm
                                          | [] -> Printf.sprintf "arg%d" (List.length acc_sorts)
                                        in
                                        let rest_names = match remaining_names with
                                          | _ :: tl -> tl | [] -> []
                                        in
                                        walk t_rest rest_names ((arg_nm, sort_str) :: acc_sorts)
                                    | _ -> List.rev acc_sorts
                                  in
                                  (* arg_ns: parameter names from the first ensures clause
                                     (all ensures share the same arg names in practice) *)
                                  let arg_ns = match annotated_ensures with
                                    | (ns, _) :: _ -> ns
                                    | [] -> []
                                  in
                                  let sorts = walk ann_ty arg_ns [] in
                                  (* Build public_t: wrap ens_spec in the right arrow chain *)
                                  let rec build_arr ty sorts_left =
                                    match ty, sorts_left with
                                    | Ast.RArrow(t_arg, t_rest), (nm, _) :: rest_sorts ->
                                        RArrow(nm, basetype_to_rtyp t_arg, build_arr t_rest rest_sorts)
                                    | _, _ ->
                                        let ret_bt = match ty with
                                          | Ast.RInt -> RInt | Ast.RBool -> RBool
                                          | Ast.RUserType s -> RUserType s
                                          | Ast.RList(Ast.RUserType e) -> RList(RUserType e)
                                          | Ast.RList(Ast.RVar _) -> RList RInt
                                          | Ast.RList bt -> RList bt
                                          | Ast.RPair(t1, t2) -> RPair(t1, t2)
                                          | Ast.RArray bt -> RArray bt
                                          | Ast.RVar _ -> RInt
                                          | _ -> RInt
                                        in
                                        RRefined("v", ret_bt, ens_spec)
                                  in
                                  let pt = build_arr ann_ty sorts in
                                  log "[Verify] Helper '%s' using annotated type (skipping inference)\n" name;
                                  log "[Info] Helper '%s' typed\n" name;
                                  (pt, sorts)

                              | _ ->
                                  (* No @ensures or no annotation — run full inference.
                                     Add all @@requires as path conditions so the helper
                                     body can use its preconditions during inference. *)
                                  let ctx_for_infer =
                                    if is_recursive name val_expr then
                                      let placeholder = match val_expr with
                                        | Ast.EAnnot(_, ty) -> basetype_to_rtyp ty
                                        | _ -> RArrow("x",
                                            RRefined("x", RInt, EBool true),
                                            RRefined("v", RInt, EBool true))
                                      in
                                      add_to_ctx ctx name placeholder
                                    else ctx
                                  in
                                  let ctx_for_infer =
                                    List.fold_left add_path_condition
                                      ctx_for_infer annotated_requires
                                  in
                                  let inferred_t = term_type_infer ctx_for_infer val_expr in
                                  log "[Verify] Helper '%s' inferred type: %s\n" name (typ_to_string_full inferred_t);
                                  log "[Info] Helper '%s' typed\n" name;
                                  let rec collect = function
                                    | RArrow(x, RRefined(_, bt, _), rest) ->
                                        (x, basetype_to_sort_str bt) :: collect rest
                                    | _ -> []
                                  in
                                  let pt = match annotated_ensures with
                                    | _ :: _ ->
                                        let ens_spec =
                                          let all_specs = List.map (fun (ns, s) ->
                                            parse_spec_with_args ns s) annotated_ensures in
                                          match all_specs with
                                          | [] -> EBool true
                                          | [s] -> s
                                          | s :: rest ->
                                              List.fold_left (fun acc e ->
                                                EBinOp(And, acc, e)) s rest
                                        in
                                        let rec replace_ret = function
                                          | RArrow(x, t_arg, t_rest) ->
                                              (match t_rest with
                                               | RArrow _ -> RArrow(x, t_arg, replace_ret t_rest)
                                               | RRefined(_, bt, _) ->
                                                   RArrow(x, t_arg, RRefined("v", bt, ens_spec)))
                                          | other -> other
                                        in
                                        replace_ret inferred_t
                                    | [] ->
                                        match val_expr with
                                        | Ast.EAnnot(_, bt) -> basetype_to_rtyp bt
                                        | _ -> inferred_t
                                  in
                                  (pt, collect inferred_t)
                            in
                            if has_ensures then begin
                              let ret_sort_str = match val_expr with
                                | Ast.EAnnot(_, ty) ->
                                    let rec final (bt : Ast.basetype) = match bt with
                                      | Ast.RArrow(_, t) -> final t
                                      | Ast.RInt -> "Int" | Ast.RBool -> "Bool"
                                      | Ast.RUserType s -> s
                                      | Ast.RList(Ast.RUserType n) -> n ^ "_list"
                                      | Ast.RList(Ast.RVar _) -> "list"
                                      (* Plain "int list" is registered under
                                         the bare "list" sort name (see e.g.
                                         "(declare-datatypes ((list 0)) ...)"
                                         throughout this project) — not
                                         "Int_list", which is what the
                                         generic RList fallback below would
                                         otherwise produce via
                                         basetype_to_sort_str RInt = "Int".
                                         Confirmed as a real, separate bug via
                                         data/lazyqueue.ml's `reverse`/
                                         `reverse_aux` (both return int list):
                                         being declared uninterpreted under
                                         the wrong "Int_list" sort name (which
                                         doesn't exist in z3_sort_map, so
                                         silently fell back to Int) corrupted
                                         any caller embedding a call to them,
                                         including `tail`'s `reverse rear`. *)
                                      | Ast.RList Ast.RInt -> "list"
                                      | Ast.RList bt2 -> basetype_to_sort_str bt2 ^ "_list"
                                      | Ast.RVar _ -> "Int"
                                      | Ast.RPair _ as pair_bt ->
                                          basetype_to_sort_str pair_bt
                                      | Ast.RArray elem_bt -> "array_" ^ Logic.sort_component_name elem_bt

                                    in final ty
                                | _ -> "Int"
                              in
                              (try Solver.declare_uninterpreted name arg_sorts_for_axiom ret_sort_str
                                                             with e ->
                                                               log "[Solver] Warning: declare_uninterpreted for '%s' failed: %s\n"
                                                                 name (Printexc.to_string e))
                                                          end;

                                                          (* Guard the exported axiom by this helper's own
                                                             @@requires (combined via && when there are
                                                             several) — see assert_spec_axiom's own comment
                                                             for why an unconditional axiom here is a real,
                                                             confirmed soundness bug, not just a style
                                                             choice. annotated_requires is already parsed
                                                             (see its own definition just above). *)
                                                          let combined_requires = match annotated_requires with
                                                            | [] -> None
                                                            | r :: rest ->
                                                                Some (List.fold_left
                                                                  (fun acc e -> Ast.EBinOp(Ast.And, acc, e))
                                                                  r rest)
                                                          in
                                                          List.iter (fun (arg_ns, ens_str) ->
                                                            let ens_spec = parse_spec_with_args arg_ns ens_str in
                                                            (try Solver.assert_spec_axiom
                                                                   ~requires_expr:combined_requires
                                                                   name arg_sorts_for_axiom ens_spec
                                                             with e ->
                                                               log "[Solver] Warning: assert_spec_axiom for helper '%s' failed: %s\n"
                                                                 name (Printexc.to_string e))
                                                          ) annotated_ensures;

                            add_to_ctx ctx name public_t
            ) empty_ctx helpers
          in

        match target_decl with
        | Ast.DType _ -> Invalid [("Error", "Last declaration must be a function")]
        | Ast.DLet (name, args, val_expr, contract_opt) ->
            log "[Info] Verifying target: '%s'\n" name;

            let full_expr = val_expr in

            (* begin match full_expr with
            | Ast.EAnnot(Ast.EFun(arg, fun_body), _) ->
                register_global_definition ~full_expr:full_expr name arg fun_body
            | Ast.EFun(arg, fun_body) ->
                register_global_definition name arg fun_body
            | _ -> ()
            end; *)

            let spec = parse_spec_with_args args spec_str in
            log "[Debug] Parsed spec: %s\n" (expr_to_string spec);



            (* (* Create the uninterpreted function symbol (once) *)
            Solver.declare_uninterpreted name arg_sorts ret_sort_str;

            (* Assert its spec axiom (once) *)
            Solver.assert_spec_axiom name arg_sorts spec; *)

            let precond_expr_opt =
              match contract_opt with
              | None -> None
              | Some clauses ->
                  let reqs = List.filter_map (function
                    | Ast.Requires (arg_ns, req_str) ->
                        Some (parse_spec_with_args arg_ns req_str)
                    | _ -> None) clauses
                  in
                  (match reqs with
                   | []  -> None
                   | [r] -> Some r
                   | r :: rest ->
                       (* Combine multiple @@requires with And *)
                       Some (List.fold_left (fun acc r ->
                         EBinOp(And, acc, r)) r rest))
            in
            let from_annot =
              let rec last_bt (bt : Ast.basetype) : Ast.basetype =
                match (bt : Ast.basetype) with
                | Ast.RArrow(_, t2) -> last_bt t2
                | other -> other
              in
              (match val_expr with
              | EAnnot(_, ann) -> Some (last_bt ann)
              | _ -> None)
            in
            let spec_base_type =
              match from_annot with
              | Some bt when bt <> RInt && bt <> RBool -> bt
              | _ ->
                  let rec infer_from_expr e = match e with
                      | Ast.EInt _ -> RInt
                      | Ast.EBool _ -> RBool
                      | Ast.EBinOp(Ast.Gt, _, _)
                      | Ast.EBinOp(Ast.Lt, _, _)
                      | Ast.EBinOp(Ast.Ge, _, _)
                      | Ast.EBinOp(Ast.Le, _, _) -> RInt
                      | Ast.EBinOp(Ast.Add, _, _)
                      | Ast.EBinOp(Ast.Sub, _, _)
                      | Ast.EBinOp(Ast.Mul, _, _) -> RInt
                      | Ast.EBinOp(Ast.And, e1, _)
                      | Ast.EBinOp(Ast.Or, e1, _) -> infer_from_expr e1
                      | Ast.EBinOp(_, e1, _) -> infer_from_expr e1
                      | _ -> RInt
                    in
                    infer_from_expr spec
              in
            log "[Info] Inferred type from spec: %s\n" (base_type_to_string spec_base_type);

            let rec prepare_check ctx func_name e arg_names remaining_arrow =
              (match e with
                 | Ast.EAnnot(Ast.EAnnot(_, _), _) ->
                     log "[Verify] Matched nested EAnnot - double wrapped!\n"
                 | Ast.EAnnot(Ast.EFun(name, _), ty) ->
                     log "[Verify] Matched EAnnot(EFun('%s', ...), %s)\n"
                       name (string_of_basetype ty)
                 | Ast.EAnnot(e', ty) ->
                     log "[Verify] Matched EAnnot(<other>, %s)\n" (string_of_basetype ty);
                     (match e' with
                      | Ast.EFun(n, _) -> log "[Verify]    Inner is EFun('%s')\n" n
                      | _ -> log "[Verify]    Inner is NOT EFun\n")
                 | Ast.EFun(name, _) ->
                     log "[Verify] Matched bare EFun('%s', ...) - NO ANNOTATION!\n" name
                 | _ ->
                     log "[Verify] Matched something else (not EFun)\n");


              let instantiate_type_vars ty =
                (* Only substitute RVar if spec_base_type is itself concrete
                   (not another RVar or RList(RVar)).  When no concrete spec
                   is available, leave RVar/RList(RVar) unchanged so the
                   post-prepare_check concretization pass can handle them
                   using requires predicates. *)
                let concrete_spec =
                  match spec_base_type with
                  | RVar _ | RList(RVar _) -> None
                  | b -> Some b
                in
                let rec inst ty = match ty with
                  | RRefined(v, RVar _, p) ->
                      (match concrete_spec with
                       | Some b -> RRefined(v, b, p)
                       | None   -> ty)   (* preserve for concretization pass *)
                  | RRefined(v, RList(RVar _), p) ->
                      (match concrete_spec with
                       | Some (RList _ as b) -> RRefined(v, b, p)
                       | _   -> ty)      (* preserve for concretization pass *)
                  | RRefined(v, b, p) -> RRefined(v, b, p)
                  | RArrow(x, t1, t2) -> RArrow(x, inst t1, inst t2)
                in inst ty
              in
              match e, remaining_arrow with
              | Ast.EAnnot(Ast.EFun(arg_name, body), base_ty), _ ->
                  begin match basetype_to_rtyp base_ty with
                  | RArrow(_, t_arg, t_ret) ->
                      let t_arg_concrete = instantiate_type_vars t_arg in
                      log "[Verify] Adding param '%s' with type: %s\n"
                        arg_name (typ_to_string_full t_arg_concrete);
                      let ctx' = add_to_ctx ctx arg_name t_arg_concrete in
                      prepare_check ctx' func_name body (arg_name :: arg_names) (Some t_ret)
                  | other ->
                      let other_concrete = instantiate_type_vars other in
                      let ctx' = add_to_ctx ctx arg_name other_concrete in
                      prepare_check ctx' func_name body (arg_name :: arg_names) None
                  end

              | Ast.EFun(arg_name, body), Some (RArrow(_, t_arg, t_ret)) ->
                  let t_arg_concrete = instantiate_type_vars t_arg in
                  let ctx' = add_to_ctx ctx arg_name t_arg_concrete in
                  prepare_check ctx' func_name body (arg_name :: arg_names) (Some t_ret)
              | Ast.EFun(arg_name, body), _ ->
                  (* No annotation and no arrow-derived type available at all —
                     genuinely unknown, not "really Int". Used to hardcode
                     RInt right here, which meant the later concretization
                     pass (just below, in the caller) never even got a
                     chance to run for a parameter like this: is_poly only
                     fires for an RVar-shaped type, and this had already
                     locked it to RInt before concretization could see it.
                     A fresh, per-parameter RVar (NOT the literal "'a" this
                     project's own extract_tvar_subst/subst_tvars_bt treat
                     as a single shared, globally-unified type variable —
                     using that here would risk forcing two genuinely
                     unrelated unannotated parameters to the same concrete
                     type the moment either one gets resolved) lets the
                     concretization pass have a real shot at it from either
                     @@requires or @@ensures; falls back to RInt afterward,
                     in the caller, only if nothing resolves it — preserving
                     the old default for genuinely unconstrained parameters. *)
                  let tv = fresh_name ("'unannot_" ^ arg_name) in
                  let arg_ty = RRefined(arg_name, RVar tv, EBool true) in
                  let ctx' = add_to_ctx ctx arg_name arg_ty in
                  prepare_check ctx' func_name body (arg_name :: arg_names) None
              | body, _ ->
                  log "[Debug] In base case, spec = %s\n" (expr_to_string spec);
                  (ctx, body, List.rev arg_names)
            in
            let (ctx_body, body_expr, arg_names) = prepare_check ctx_with_deps name full_expr [] None in

            (* Concretize polymorphic parameters using requires AND ensures
               predicates. E.g. if l : 'a list and @@requires "is_binheap l",
               then set l : tree_list so the body type-checks at the right
               sort. This must run after prepare_check (which adds params to
               ctx) but before requires are added as path conditions.
               Ensures clauses are included too — not just requires — since
               a parameter's real type can just as well be pinned down by
               how it's used in the function's own postcondition as by a
               precondition (e.g. a helper with no @@requires at all, whose
               only real spec is an @@ensures clause using the parameter
               inside a predicate). Parsed here (not reusing
               combined_target_type's own later, near-identical parsing —
               that one is gated behind is_recursive and runs after this
               point) via the same parse_spec_with_args used everywhere
               else spec text becomes an expr; wrapped in try/with so a
               parse failure here can't break a function that otherwise
               type-checks fine, exactly like combined_target_type's own
               guard. *)
            let ensures_exprs =
              match contract_opt with
              | None -> []
              | Some clauses ->
                  List.filter_map (function
                    | Ast.Ensures (arg_ns, s) ->
                        (try Some (parse_spec_with_args arg_ns s)
                         with _ -> None)
                    | _ -> None
                  ) clauses
            in
            let requires_exprs = match precond_expr_opt with
              | Some e -> [e] | None -> []
            in
            let spec_exprs_for_concretize = requires_exprs @ ensures_exprs in
            let ctx_body =
              List.map (fun (pname, t) ->
                let is_poly = match t with
                  | RRefined(_, RList(RVar _), _) -> true
                  | RRefined(_, RVar _, _)        -> true
                  | _                             -> false
                in
                log "[ConcretizeDebug] ctx_body entry: pname=%s is_poly=%b type=%s\n"
                  pname is_poly (typ_to_string t);
                if is_poly then
                  (match concretize_rvar_from_specs pname spec_exprs_for_concretize with
                   | Some concrete ->
                       let bt = match t with RRefined(_, b, _) -> b | _ -> RInt in
                       log "[Verify] Concretized '%s' : %s -> %s from requires/ensures\n"
                         pname (base_type_to_string bt) (base_type_to_string concrete);
                       let v = match t with RRefined(v, _, _) -> v | _ -> "v" in
                       let p = match t with RRefined(_, _, p) -> p | _ -> EBool true in
                       (pname, RRefined(v, concrete, p))
                   | None ->
                       (* Nothing in @@requires/@@ensures resolved it. If
                          this is one of prepare_check's own fresh
                          "'unannot_<name>" placeholders (a genuinely
                          unannotated parameter, not a real polymorphic
                          list-element variable like "'a"), fall back to
                          RInt now — matching this project's own
                          established "default to Int when nothing else is
                          known" convention, and restoring the exact old
                          behavior for a parameter that really is
                          unconstrained rather than leaving a bare RVar to
                          leak into Z3 translation (which has no sort for
                          it at all). Genuine "'a"-style polymorphic
                          variables are left alone here — extract_tvar_subst/
                          subst_tvars_bt (used a little further down, via
                          target_base) are what resolve those, and forcing
                          them to Int here would preempt that. *)
                       (match t with
                        | RRefined(v, RVar tv, p) when String.length tv > 9
                            && String.sub tv 0 9 = "'unannot_" ->
                            (pname, RRefined(v, RInt, p))
                        | _ -> (pname, t)))
                else (pname, t)
              ) ctx_body
            in

            let ctx_body = match precond_expr_opt with
              | None -> ctx_body
              | Some precond_expr -> add_path_condition ctx_body precond_expr
            in
            let rec final_base_type = function
              | Ast.RArrow (_, ret) -> final_base_type ret
              | t -> t
            in
            let target_base = match val_expr with
              | Ast.EAnnot (_, bt) -> final_base_type bt
              | _                  -> spec_base_type
            in
            (* Concretize any type variables in target_base using tvar_subst
                derived from ctx_body. E.g. RList(RVar "'a") -> RList(RUserType "tree")
                when l : tree list is in scope via @@requires. *)
            let target_base =
              let tvar_subst = extract_tvar_subst ctx_body in
              if tvar_subst = [] then target_base
              else subst_tvars_bt tvar_subst target_base
            in
            let target_type = RRefined("v", target_base, spec) in
            let body_beta_reduced = beta_reduce body_expr in
            let body_fully_reduced = beta_reduce_all body_beta_reduced in

            let is_rec_fun = is_recursive name body_fully_reduced in
            let is_pure_fun = is_pure body_fully_reduced in
            log "[Verify] Function '%s' recursive=%b pure=%b\n" name is_rec_fun is_pure_fun;
            log "[Debug] Fully reduced body: %s\n" (expr_to_string body_fully_reduced);

            let rec collect_arg_sorts ty names =
              match ty, names with
              | Ast.RArrow(t_arg, t_rest), nm :: rest ->
                  (nm, basetype_to_sort_str t_arg)
                  :: collect_arg_sorts t_rest rest
              | _, _ -> []
            in

            let defined_in_z3 =
              is_pure_fun
              && (not is_rec_fun
                  || is_structurally_recursive name args body_fully_reduced)
            in
            if defined_in_z3 then begin
                (* Pure, non‑recursive – define in Z3, guarded so a sort
                    mismatch in the body (e.g. ELetRec not yet lifted) does
                    not crash the verifier *)
                (try
                  match val_expr with
                  | Ast.EAnnot(Ast.EFun(arg, fun_body), _) ->
                      register_global_definition ~full_expr:val_expr name arg fun_body
                  | Ast.EFun(arg, fun_body) ->
                      register_global_definition name arg fun_body
                  | _ -> ()
                with e ->
                  log "[Solver] Warning: define pure '%s' failed (%s), skipping\n"
                    name (Printexc.to_string e))
              end else begin
              (* Impure, or recursive but not structurally (see
                 is_structurally_recursive) – treat as uninterpreted with spec axiom *)
              (* When val_expr isn't wrapped in a type annotation here, this
                 used to silently default EVERY parameter's sort (and the
                 return sort, below) to "Int" regardless of its real type —
                 a genuine, confirmed bug, not a deliberate fallback: it's
                 how a self-recursive function like
                 data/cameleer_mergesort.ml's `split` (real signature:
                 int list -> int list * int list) got registered as
                 `(Int) -> Int`, corrupting its own self-recursive-call
                 reasoning the moment the real (list-sorted) argument was
                 applied to this wrong declaration — confirmed via a direct
                 Z3 error ("Sort mismatch... supplied sort is list") firing
                 specifically while checking split's own ensures clauses,
                 and via two further, differently-shaped regressions
                 (data/lazyqueue.ml's insert_right_left, data/zip.ml's zip)
                 traced to the identical root cause. ctx_body/target_base
                 already carry each parameter's and the return value's
                 real, already-inferred types (both computed earlier in
                 this same function, via prepare_check and the
                 target_base/EAnnot logic above) — reuse those instead of
                 guessing "Int". *)
              let arg_sorts = match val_expr with
                | Ast.EAnnot(_, ty) -> collect_arg_sorts ty args
                | _ ->
                    List.map (fun a ->
                      let bt = match List.assoc_opt a ctx_body with
                        | Some (RRefined (_, bt, _)) -> bt
                        | _ -> RInt
                      in
                      (a, basetype_to_sort_str bt)
                    ) args
              in
              let ret_sort_str = match val_expr with
                | Ast.EAnnot(_, ty) ->
                    let rec final (bt : Ast.basetype) = match bt with
                      | Ast.RArrow(_, t) -> final t
                      | Ast.RInt -> "Int" | Ast.RBool -> "Bool"
                      | Ast.RUserType s -> s
                      | Ast.RList(Ast.RUserType n) -> n ^ "_list"
                      | Ast.RList(Ast.RVar _) -> "list"
                      | Ast.RList Ast.RInt -> "list"
                      | Ast.RList bt2 -> basetype_to_sort_str bt2 ^ "_list"
                      | Ast.RVar _ -> "Int"
                      | Ast.RPair (t1, t2) ->
                          let s1 = basetype_to_sort_str t1 in
                          let s2 = basetype_to_sort_str t2 in
                          "pair_" ^ s1 ^ "_" ^ s2
                      | Ast.RArray elem_bt -> "array_" ^ Logic.sort_component_name elem_bt

                    in final ty
                | _ -> basetype_to_sort_str target_base
              in
              (try Solver.declare_uninterpreted name arg_sorts ret_sort_str
                with e ->
                  log "[Solver] Warning: declare_uninterpreted for '%s' failed: %s\n"
                    name (Printexc.to_string e));
              (* The specification being checked is deliberately NOT
                 asserted as an axiom `forall args. requires ==> spec(f args)`
                 here. That axiom assumes the conclusion for every input,
                 the current one included, and holds in every query of
                 this check: for a specification that no result can
                 satisfy (`false`, `v > x && v < x`, …) it is itself
                 inconsistent, and every proof obligation, base cases
                 included, became vacuously valid (confirmed with the spec
                 `false` on test_data/alternate.ml, reverse_noacc.ml and
                 skew_heap.ml). The inductive hypothesis reaches recursive
                 calls through the function's type in ctx_final below,
                 which applies it only at actual recursive call sites. *)
              ()
            end;

            let ctx_final =
              if is_recursive name body_fully_reduced then begin
                (* The inductive hypothesis available for a self-recursive
                   call should be the target's *full* contract (every
                   @@ensures clause), not just the one clause currently
                   being checked (target_type/spec) — main.ml only ever
                   checks one spec string per invocation, but a function
                   with multiple ensures clauses still has all of them
                   true simultaneously for any call, including its own
                   recursive ones. Without this, e.g. proving is_bst
                   preservation for a self-recursive insert has no access
                   to insert's own membership-preservation clause on the
                   recursive call — needed to bound what new elements a
                   recursive insert could have introduced — even though
                   that fact is just as true as is_bst itself. The
                   specification being checked is added to the file's
                   clauses (see below). Falls back
                   to target_type (spec alone) if there's no contract or
                   no ensures clauses to combine, or if parsing any of
                   them fails, rather than risk breaking the case that
                   already worked before this. *)
                let combined_target_type =
                  match contract_opt with
                  | None -> target_type
                  | Some clauses ->
                      let ensures_strs = List.filter_map (function
                        | Ast.Ensures (arg_ns, s) -> Some (arg_ns, s)
                        | _ -> None) clauses in
                      (try
                        match ensures_strs with
                        | [] -> target_type
                        | _ ->
                            let parsed = List.map (fun (ns, s) ->
                              parse_spec_with_args ns s) ensures_strs in
                            let combined = List.fold_left (fun acc p ->
                              EBinOp(And, acc, p)) (List.hd parsed) (List.tl parsed) in
                            (* The specification being checked belongs in
                               the hypothesis too, not only the file's
                               clauses: it is what this check proves by
                               induction. Without it, a clause passed on the
                               command line but absent from the file (e.g.
                               avl_insert.ml's membership clause, commented
                               out) had no hypothesis for the recursive
                               call and could not be proved, while the same
                               clause written in the file could. Sound as
                               mutual induction: each file clause is proved
                               assuming the file clauses on smaller inputs,
                               and this specification assuming those and
                               itself. *)
                            let combined =
                              if List.mem spec parsed then combined
                              else EBinOp(And, combined, spec) in
                            RRefined("v", target_base, combined)
                      with _ -> target_type)
                in
                let func_type = List.fold_right (fun arg_name acc ->
                  let arg_ty = match List.assoc_opt arg_name ctx_body with
                    | Some t -> t
                    | None -> RRefined(arg_name, RInt, EBool true)
                  in
                  RArrow(arg_name, arg_ty, acc)
                ) arg_names combined_target_type in
                add_to_ctx ctx_body name func_type
              end else
                ctx_body
            in
            (* Lambda lift: hoist nested let rec to top level.
                           Builds ctx_for_check which extends ctx_final with hoisted defs
                           at their correct concrete types. *)
                        let ctx_names_for_lift =
                          List.filter_map (fun (x, _) ->
                            if x = "_" then None else Some x) ctx_final
                        in
                        let hoisted_defs, body_fully_reduced =
                          lambda_lift_expr ctx_names_for_lift body_fully_reduced
                        in
                        let collect_rtyp_arg_sorts ty =
                          let rec go = function
                            | RArrow(nm, t_arg, t_rest) ->
                                let bt = match t_arg with
                                  | RRefined(_, b, _) -> b
                                  | _ -> RInt
                                in
                                (nm, basetype_to_sort_str bt) :: go t_rest
                            | _ -> []
                          in go ty
                        in

                        let ctx_for_check = List.fold_left (fun ctx_acc (hname, hdef, contract_opt) ->
                          log "[LambdaLift] Hoisted '%s' to top level\n" hname;
                          let tvar_subst = extract_tvar_subst ctx_acc in
                          let hdef_ann = match hdef with
                            | EAnnot _ -> hdef
                            | _ ->
                                let rec count_arity e = match strip_annot e with
                                  | EFun(_, inner) -> 1 + count_arity inner | _ -> 0 in
                                let n = count_arity hdef in
                                (match tvar_subst with
                                  | (_, concrete_bt) :: _ when n > 0 ->
                                      let list_bt = RList concrete_bt in
                                      let rec build_bt i =
                                        if i = 0 then list_bt
                                        else Ast.RArrow(list_bt, build_bt (i - 1)) in
                                      EAnnot(hdef, build_bt n)
                                  | _ -> hdef)
                          in
                          let hdef_ann = match hdef_ann with
                            | EAnnot(body_inner, ty) ->
                                EAnnot(normalize_list_ctors ~hint:(Some ty) body_inner, ty)
                            | other -> normalize_list_ctors other
                          in
                          let hty =
                            if is_recursive hname hdef_ann then
                              let placeholder = match hdef_ann with
                                | EAnnot(_, ty) -> basetype_to_rtyp ty
                                | _ -> RArrow("x", RRefined("x", RInt, EBool true),
                                                   RRefined("v", RInt, EBool true))
                              in
                              term_type_infer (add_to_ctx ctx_acc hname placeholder) hdef_ann
                            else
                              term_type_infer ctx_acc hdef_ann
                          in
                          (try
                            (match hdef_ann with
                              | EAnnot(EFun(arg, fbody), _) ->
                                  register_global_definition ~full_expr:hdef_ann hname arg fbody
                              | EFun(arg, fbody) ->
                                  register_global_definition hname arg fbody
                              | _ -> ())
                          with e ->
                            log "[LambdaLift] Warning: register_global_definition for '%s' failed: %s\n"
                              hname (Printexc.to_string e));
                          (* Process @@ensures clauses from the local let rec annotation.
                             ensures_clauses is (arg_names * ensures_str) list.
                             Register each as a Z3 axiom so callers can use it. *)
                          let ensures_clauses = contract_opt in
                          if ensures_clauses <> [] then begin
                            let arg_sorts = collect_rtyp_arg_sorts hty in
                            let ret_sort_str =
                              let rec final = function
                                | RArrow(_, _, t) -> final t
                                | RRefined(_, RUserType s, _) -> s
                                | RRefined(_, RList(RUserType s), _) -> s ^ "_list"
                                | RRefined(_, RInt, _) -> "Int"
                                | _ -> "Int"
                              in final hty
                            in
                            (* declare_uninterpreted creates the clean abstract symbol
                                that assert_spec_axiom quantifies over *)
                            (try Solver.declare_uninterpreted hname arg_sorts ret_sort_str
                              with e ->
                                log "[LambdaLift] Warning: declare_uninterpreted for '%s' failed: %s\n"
                                  hname (Printexc.to_string e));
                            List.iter (fun (arg_ns, ens_str) ->
                              let ens_spec = parse_spec_with_args arg_ns ens_str in
                              (try Solver.assert_spec_axiom hname arg_sorts ens_spec
                                with e ->
                                  log "[LambdaLift] Warning: assert_spec_axiom for '%s' failed: %s\n"
                                    hname (Printexc.to_string e))
                            ) ensures_clauses
                          end;
                          add_to_ctx ctx_acc hname hty
                        ) ctx_final hoisted_defs

                        in
            let direct_var_types =
              List.filter_map (fun (pname, ty) ->
                match ty with
                | RRefined(_, bt, _) ->
                    if Hashtbl.mem Logic.registered_functions pname
                    || pname = "_" then None
                    else Some (pname, bt)
                | _ -> None
              ) ctx_body
            in

            let full_app =
              List.fold_left (fun acc pname -> EApp(acc, EVar pname)) (EVar name) arg_names
            in

            let direct_spec_expr =
              subst_expr "v" full_app spec
            in

            (* Returns (Some ctor_expr, fresh_te_vars).
               Uses fresh variables for each Int field so they are distinct
               from the forall witness (head_var).  Reusing head_var creates
               e.g. Node(Leaf, u9, Leaf) whose extract_val = u9, collapsing
               conclusions like extract_val(t) <= u9 to u9 <= u9 (trivially
               true) — a false positive / spurious UNSAT. *)
            let build_small_adt_value type_name =
              let nil_ctor_opt =
                Hashtbl.fold (fun _ info acc ->
                  match acc with
                  | Some _ -> acc
                  | None ->
                      if info.c_parent = type_name &&
                         not (List.exists (fun a -> a = RUserType type_name) info.c_args)
                      then Some info.c_name
                      else None
                ) global_ctor_env None
              in
              let rec_ctor_opt =
                Hashtbl.fold (fun _ info acc ->
                  match acc with
                  | Some _ -> acc
                  | None ->
                      if info.c_parent = type_name &&
                         List.exists (fun a -> a = RUserType type_name) info.c_args
                      then Some info
                      else None
                ) global_ctor_env None
              in
              match nil_ctor_opt, rec_ctor_opt with
              | Some nil_name, Some rec_info ->
                  let args_and_fresh =
                    List.mapi (fun i arg_type ->
                      match arg_type with
                      | RInt ->
                          let te = fresh_name (Printf.sprintf "te%d" i) in
                          (EVar te, Some te)
                      | RUserType s when s = type_name ->
                          (ECtor(nil_name, []), None)
                      | _ ->
                          let te = fresh_name (Printf.sprintf "te%d" i) in
                          (EVar te, Some te)
                    ) rec_info.c_args
                  in
                  let args     = List.map fst args_and_fresh in
                  let te_vars  = List.filter_map snd args_and_fresh in
                  Some (ECtor(rec_info.c_name, args), te_vars)
              | _ -> None
            in

            let (direct_var_types, direct_spec_formula) =
              match strip_annot direct_spec_expr with
              | EForall(qvars, body) ->
                  let witness_pairs = List.map (fun q -> (q, fresh_name q)) qvars in
                  let grounded_body =
                    List.fold_left
                      (fun e (q, w) -> subst_expr q (EVar w) e)
                      body witness_pairs
                  in
                  let witness_int_vars = List.map snd witness_pairs in
                  let (grounded_body, all_te_vars) =
                    match witness_int_vars with
                    | [] -> (grounded_body, [])
                    | _ ->
                        List.fold_left (fun (e, evs) (x, bt) ->
                          (* Concretise any ADT-typed free variable (both
                             RUserType and RList) to a small depth-1 value.
                             Without this, list-typed accumulators like
                             `acc : int list` are left free and Z3's MBQI
                             cannot construct a model for mem_list(acc, u). *)
                          let type_name = match bt with
                            | RUserType tn -> Some tn
                            (* Plain "int list" is registered under the
                               bare "list" sort name, but any other
                               element type (e.g. "tree list") registers
                               its own companion nil/cons constructors
                               under "<elem>_list" (see register_adt's own
                               rlist_elems loop above, which sets
                               c_parent = elem ^ "_list") — hardcoding
                               "list" regardless of element type looked up
                               the *wrong* ADT's constructors for any
                               non-int list, building a concrete value
                               with e.g. plain int-list's own nil/cons
                               instead of tree_list's treeLNil/treeLCons.
                               That wrong-sorted term then crashed
                               falsify_directly with a genuine Z3 sort
                               mismatch the moment it was substituted in
                               — confirmed via data/binomial_heap..ml's
                               `remove_min_tree_rest`, whose own `ts'`
                               (tree list) hit exactly this path. *)
                            | RList (RUserType n) -> Some (n ^ "_list")
                            (* A list of PAIRS (e.g. (int*tree) list, from
                               data/cameleer_same_fringe.ml's `enum`) hits
                               this exact same bug class one level deeper:
                               register_pair_sort/derive_pair_list_predicates
                               register such a list's own nil/cons under
                               "pair_<s1>_<s2>_list" (Logic.sort_component_name
                               for each component, matching the pair sort's
                               own naming convention exactly) — not the
                               bare "list" the fallback below assumes.
                               Confirmed via mem_reach_pair_int_tree_list's
                               own CEX-search crash on mk_zipper: falsify_directly
                               built a concrete `int list` (`::(_, [])`)
                               witness for an `e : (int*tree) list`-typed
                               free variable, an immediate Z3 sort mismatch
                               against mk_zipper's own declared domain. *)
                            | RList (RPair (t1, t2)) ->
                                Some (Printf.sprintf "pair_%s_%s_list"
                                  (Logic.sort_component_name t1)
                                  (Logic.sort_component_name t2))
                            | RList _      -> Some "list"
                            | RPair (t1, t2) ->
                                let s1 = match t1 with RInt -> "int" | RBool -> "bool"
                                                     | RUserType n -> n | _ -> "elem" in
                                let s2 = match t2 with RInt -> "int" | RBool -> "bool"
                                                     | RUserType n -> n | _ -> "elem" in
                                Some (Printf.sprintf "pair_%s_%s" s1 s2)
                            | _            -> None
                          in
                          (match type_name with
                           | Some tn ->
                               (match build_small_adt_value tn with
                                | Some (concrete, te_vars) ->
                                    (* Pin x to the concrete value instead of
                                       substituting it away: the precondition
                                       is added later over the original
                                       variables, and substitution left it
                                       constraining an unrelated free x
                                       (spurious counterexamples, e.g.
                                       bst.ml's `cross_bst v a b ==> a < b`). *)
                                    (EBinOp (Implies,
                                       EBinOp (Eq, EVar x, concrete),
                                       subst_expr x concrete e),
                                     evs @ te_vars)
                                | None -> (e, evs))
                           | None -> (e, evs))
                        ) (grounded_body, []) direct_var_types
                  in
                  let extra_var_types =
                    List.map (fun (_, w) -> (w, RInt)) witness_pairs
                    @ List.map (fun v -> (v, RInt)) all_te_vars
                  in
                  (direct_var_types @ extra_var_types, expr_to_formula grounded_body)
              | _ ->
                  (direct_var_types, expr_to_formula direct_spec_expr)
            in


            let is_unknown_json msg =
              String.length msg >= 5
              && String.sub msg 0 5 = "JSON{"
              && (try let _ = Str.search_forward
                            (Str.regexp_string "Unknown")
                            (String.sub msg 5 (String.length msg - 6)) 0
                  in true
                  with Not_found -> false)
            in

            (try
              term_type_check ctx_for_check body_fully_reduced target_type;
              Valid

            with TypeError msg when is_unknown_json msg ->
              log
                "[CEX] Inductive proof Unknown — running direct falsification\n";
              match Solver.falsify_directly direct_var_types direct_spec_formula with
              | Solver.V_Valid ->
                  log "[CEX] Spec is semantically correct — IH too weak\n";
                  Unknown
              | Solver.V_Unknown ->
                  log "[CEX] Direct falsification timed out\n";
                  Unknown
              | Solver.V_Invalid (_model_msg, assignments) ->
                  log "[CEX] Spec is genuinely wrong — reporting CEX\n";
                  let best = Hashtbl.create 8 in
                  List.iter (fun (k, v) ->
                    let src =
                      match Hashtbl.find_opt name_map k with Some s -> s | None -> k
                    in
                    match Hashtbl.find_opt best src with
                    | None -> Hashtbl.add best src (k, v)
                    | Some (ek, _) ->
                        if compare_z3_names k ek < 0
                        then Hashtbl.replace best src (k, v)
                  ) assignments;
                  Invalid (Hashtbl.fold
                    (fun src (_, v) acc -> (src, v) :: acc) best []))



  with
  | TypeError msg ->
      if String.length msg >= 5 && String.sub msg 0 5 = "JSON{" then begin
        let json_content = String.sub msg 5 (String.length msg - 6) in
        let content = String.trim json_content in
        if content = "" then
          Invalid []
        else begin
          let parts = String.split_on_char ',' content in
          let parse_kv part =
            try
              let part = String.trim part in
              let idx = String.index part ':' in
              let key_raw = String.sub part 0 idx |> String.trim in
              let val_raw = String.sub part (idx+1) (String.length part - idx - 1) |> String.trim in
              let strip_quotes s =
                if String.length s >= 2 && s.[0] = '"' && s.[String.length s - 1] = '"' then
                  String.sub s 1 (String.length s - 2)
                else s
              in
              (strip_quotes key_raw, strip_quotes val_raw)
            with _ -> ("Error", "Failed to parse cex part: " ^ part)
          in
          Invalid (List.map parse_kv parts)
        end
        end else if String.length msg >= 12
                       && String.sub msg 0 12 = "Verification" then
                Unknown
              else
                Invalid [("Error", msg)]

  | Parser_frontend.ParseError msg ->
      Invalid [("Error", "Parse error: " ^ msg)]
  | e -> Invalid [("Crash", Printexc.to_string e)]

  let rec decompose_spec expr =
    match strip_annot expr with
    | EBinOp(And, e1, e2) -> decompose_spec e1 @ decompose_spec e2
    | _                   -> [expr]

  let rec normalize_formula = function
    | Logic.FBinOp(Logic.Eq, f, Logic.FFalse)
    | Logic.FBinOp(Logic.Eq, Logic.FFalse, f) -> Logic.FNot (normalize_formula f)
    | Logic.FBinOp(Logic.Eq, f, Logic.FTrue)
    | Logic.FBinOp(Logic.Eq, Logic.FTrue,  f) -> normalize_formula f
    | Logic.FBinOp(op, l, r) ->
        Logic.FBinOp(op, normalize_formula l, normalize_formula r)
    | Logic.FNot f -> Logic.FNot (normalize_formula f)
    | other -> other

  let flatten_and f =
    let rec collect = function
      | Logic.FBinOp(Logic.And, l, r) -> collect l @ collect r
      | Logic.FTrue -> []
      | other ->
          let f = normalize_formula other in
          (match f with
            | Logic.FBinOp(Logic.Eq, a, b) when a = b -> []
            | _ -> [f])
        in
        collect f

  let rename_ret ob f =
    if ob.po_ret_var = "v" then f
    else Logic.subst ob.po_ret_var (Logic.FVar "v") f

  let check_sub_spec (program : Ast.declaration list) (spec_str : string) : int * int * (string * bool) list =
        proof_obligations := [];
        po_counter := 0;
        sub_spec_mode := true;
        (try ignore (verify program spec_str) with _ -> ());
        sub_spec_mode := false;
        Hashtbl.clear Logic.uninterpreted_func_map;
        let obligations = !proof_obligations in
        let arg_names = match List.rev program with
          | Ast.DLet (_, args, _, _) :: _ -> args
          | _ -> []
        in
        (* Build param_vartypes from the parsed parameter sorts so that
           variables like 't' and 'e' are available with correct sorts
           (avl, Int etc.) when checking sub-specs. Without this, FVar "t"
           in the sub-spec formula defaults to Int sort causing Z3 mismatches. *)
           let param_vartypes =
             let target_decl = List.nth program (List.length program - 1) in
             let ann_ty_opt = match target_decl with
               | Ast.DLet (_, _, Ast.EAnnot(_, ty), _) -> Some ty
               | _ -> None
             in
             match ann_ty_opt with
             | Some ann_ty ->
                 (* Use basetype_to_sort_str to map any basetype correctly. *)
                 let rec walk ty names acc =
                   match ty, names with
                   | Ast.RArrow(t_arg, t_rest), nm :: rest ->
                       walk t_rest rest ((nm, t_arg) :: acc)
                   | _, _ -> List.rev acc
                 in
                 walk ann_ty arg_names []
             | None ->
                 List.map (fun n -> (n, RInt)) arg_names
           in
        let spec_expr   = parse_spec_with_args arg_names spec_str in
        let sub_specs   = decompose_spec spec_expr in
        let total       = List.length sub_specs in
        (* total = 1 means spec_expr has no top-level "&&" to decompose --
           the single "sub-spec" IS the whole spec. check_sub_spec is only
           ever called (see main.ml) after the real top-level `verify`
           already returned Invalid/Unknown for this exact spec_str, so
           this one clause is DEFINITIONALLY not provably valid; scoring
           it below via "exists at least one internal proof-obligation,
           recorded from ANYWHERE while re-type-checking the whole
           program, that happens to entail it" answers a different,
           much weaker existential question than "does this clause hold
           of the target in general" -- and structural predicates
           (is_bst/is_heap/is_avl/sorted_list) are almost always
           trivially true in their own base case (a Leaf/empty list),
           so an obligation recorded at some unrelated degenerate branch
           elsewhere in the program routinely satisfies them, handing a
           globally-false claim like "is_avl v" a spurious 1/1 (confirmed
           directly: is_avl v is genuinely `invalid`, real counterexample
           and all, yet scored 1/1 here before this fix). For a genuine
           multi-conjunct spec (total > 1) the existential-per-obligation
           check below is legitimate -- each conjunct really can hold in
           a different branch -- so only the total=1 case is special-cased. *)
        let sub_spec_results =
          if total = 1 then
            [ (expr_to_string spec_expr, false) ]
          else
          List.mapi (fun i ss ->
          let ss_label = expr_to_string ss in
          let any_pass = List.exists (fun ob ->
            let instantiated =
              Logic.expr_to_formula (subst_expr "v" (EVar ob.po_ret_var) ss) in
            let raw_query = Logic.FBinOp(Logic.Implies,
              Logic.FBinOp(Logic.And, ob.po_path, ob.po_holds), instantiated) in
            let query, ho_extras = abstract_ho_apps ob.po_vartypes raw_query in
            let existing_names = List.map fst ob.po_vartypes in
            let extra_params = List.filter (fun (n, _) ->
              not (List.mem n existing_names)) param_vartypes in
            let vt_ext = ob.po_vartypes @ ho_extras @ extra_params in
            log "[SubSpec] vt_ext for ob: [%s]\n"
                          (String.concat "; " (List.map (fun (n, bt) ->
                            Printf.sprintf "%s:%s" n (basetype_to_sort_str bt)
                          ) vt_ext));
            (* Use check_validity_for_sub_spec which avoids declaring free
               variables as constants in the shared Z3 context — instead it
               uses formula_to_z3_with_subst to substitute variable expressions
               directly, sidestepping the sort-conflict problem entirely. *)
            match Solver.check_validity_for_sub_spec vt_ext query with
            | Solver.V_Valid -> true
            | _ -> false
          ) obligations in
          log "[SubSpec]   sub_spec[%d] %s → %s\n"
            (i + 1) ss_label (if any_pass then "✓" else "✗");
          (ss_label, any_pass)
        ) sub_specs in
        let score = List.length (List.filter snd sub_spec_results) in
        log "[SubSpec] Score: %d / %d\n" score total;
        (score, total, sub_spec_results)
