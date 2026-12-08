(* ============================================================================ *)
(* PARSER WITH TYPES - Extract Real Argument Names (OCaml 5.2 compatible) *)
(* ============================================================================ *)

open Ast
open Typedtree
open Types

let verbose = false
let log fmt = Printf.ksprintf (fun s -> if verbose then print_string s) fmt

exception ParseError of string

(* Helper to extract a string payload from an OCaml attribute *)
let extract_payload_string (payload : Parsetree.payload) : string option =
  match payload with
  | PStr [{ pstr_desc = Pstr_eval ({ pexp_desc = Pexp_constant (Pconst_string (s, _, _)); _ }, _); _ }] ->
      Some s
  | _ -> None

type ocaml_type_summary =
  | OTInt
  | OTBool
  | OTArrow of ocaml_type_summary * ocaml_type_summary
  | OTVar of string
  | OTUser of string
  | OTList of ocaml_type_summary   (* For parameterized list types, e.g. tree list *)
  | OTPair of ocaml_type_summary * ocaml_type_summary  (* Pair/tuple type *)
  | OTArray of ocaml_type_summary  (* Array type, e.g. int array *)

let rec extract_type_summary (ty : Types.type_expr) =
  match Types.get_desc ty with
  | Tconstr (path, [], _) ->
      begin match Path.name path with
      | "int" -> OTInt
      | "bool" -> OTBool
      | name -> OTUser name
      end
  | Tconstr (path, [arg], _) when Path.name path = "list" ->
      OTList (extract_type_summary arg)
  | Tconstr (path, [arg], _) when Path.name path = "array" ->
      OTArray (extract_type_summary arg)
  | Tconstr (path, _, _) -> OTUser (Path.name path)
  | Tarrow (_, t1, t2, _) -> OTArrow (extract_type_summary t1, extract_type_summary t2)
  | Ttuple [t1; t2] -> OTPair (extract_type_summary t1, extract_type_summary t2)
  | Tvar (Some name) -> OTVar name
  | Tvar None -> OTVar "'a"
  | Tlink ty' -> extract_type_summary ty'
  | Tsubst (ty', _) -> extract_type_summary ty'
  (* Record field types are stored as Tpoly(ty, []) even when monomorphic —
     without unwrapping this, every record field silently defaulted to OTInt. *)
  | Tpoly (ty', _) -> extract_type_summary ty'
  | _ -> OTInt

let rec summary_to_ast (s : ocaml_type_summary) : Ast.basetype =
  match s with
  | OTInt -> RInt
  | OTBool -> RBool
  | OTUser s -> RUserType s
  | OTList t -> RList (summary_to_ast t)
  | OTPair (t1, t2) -> RPair (summary_to_ast t1, summary_to_ast t2)
  | OTArray t -> RArray (summary_to_ast t)
  | OTVar s -> RVar s
  | OTArrow (t1, t2) -> RArrow (summary_to_ast t1, summary_to_ast t2)

let get_ast_type (ty : Types.type_expr) : Ast.basetype =
  summary_to_ast (extract_type_summary ty)

let strip_stdlib_prefix (name : string) : string =
  let name =
    if String.length name > 7 && String.sub name 0 7 = "Stdlib." then
      String.sub name 7 (String.length name - 7)
    else
      name
  in
  (* Some int operators (mod, and historically /) compile to a specialized
     unboxed primitive path prefixed with "\#" (e.g. "Stdlib.\#mod", the
     literal two-character sequence backslash-hash, not just "#") rather
     than the plain "Stdlib.mod" — strip that marker too so op_base
     comparisons ("mod" = "mod") actually match. *)
  let rec strip_marker n =
    if String.length n > 0 && (n.[0] = '#' || n.[0] = '\\') then
      strip_marker (String.sub n 1 (String.length n - 1))
    else n
  in
  strip_marker name

(* Matches "Array.<fn>" regardless of whether the resolved path carries a
   leading "Stdlib." module qualifier. *)
let is_array_fn (fn : string) (path_name : string) : bool =
  let name = strip_stdlib_prefix path_name in
  name = "Array." ^ fn


(* ------------------------------------------------------------------ *)
(* Resolve list constructor names at parse time using the OCaml typed  *)
(* AST's resolved return type.  For "::" / "[]" applied to a typed     *)
(* list like `tree list`, emit "treeLCons" / "treeLNil" directly.      *)
(* This is the single canonical name used everywhere in the verifier.  *)
(* ------------------------------------------------------------------ *)


(* ------------------------------------------------------------------ *)
(* Resolve list constructor names at parse time using the OCaml typed  *)
(* AST's resolved return type.  For "::" / "[]" applied to a typed     *)
(* list like `tree list`, emit "treeLCons" / "treeLNil" directly.      *)
(* This is the single canonical name used everywhere in the verifier.  *)
(* ------------------------------------------------------------------ *)

let resolve_list_ctor (ctor_name : string)
                      (res_type : Types.type_expr) : string =
  match ctor_name with
  | "::" | "[]" ->
      let elem_opt =
        match Types.get_desc res_type with
        | Tconstr (path, [arg], _) when Path.name path = "list" ->
            (match Types.get_desc arg with
             | Tconstr (p2, [], _) ->
                 let n = Path.name p2 in
                 if n = "int" || n = "bool" then None
                 else Some n
             | Ttuple [t1; t2] ->
                 (* (T1 * T2) list — use "pair_<s1>_<s2>" as the element name *)
                 let sname t = match Types.get_desc t with
                   | Tconstr (p, [], _) ->
                       let n = Path.name p in
                       if n = "int" || n = "bool" then n else n
                   | _ -> "elem"
                 in
                 Some (Printf.sprintf "pair_%s_%s" (sname t1) (sname t2))
             | _ -> None)
        | _ -> None
      in
      (match elem_opt with
       | Some elem ->
           if ctor_name = "[]" then elem ^ "LNil"
           else                      elem ^ "LCons"
       | None -> ctor_name)
  | _ -> ctor_name

(* --- Helper: Extract Parameter Names from function_param --- *)

let extract_param_name (fp : Typedtree.function_param) : string =
  Ident.name fp.fp_param


let rec extract_param_names_from_body (body : Typedtree.function_body) : string list =
  match body with
  | Tfunction_body expr ->
      (* Check if body is itself a function *)
      begin match expr.exp_desc with
      | Texp_function (params, inner_body) ->
          List.map extract_param_name params @ extract_param_names_from_body inner_body
      | _ -> []
      end
  | Tfunction_cases _ -> []

let extract_param_names (texp : Typedtree.expression) : string list =
  match texp.exp_desc with
  | Texp_function (params, body) ->
      let param_names = List.map extract_param_name params in
      let rest_params = extract_param_names_from_body body in
      param_names @ rest_params
  | _ -> []

(* Extract a list of Requires/Ensures from a list of attributes *)
let extract_contracts (attrs : Parsetree.attributes) (arg_names : string list) : Ast.contract =
  List.fold_left (fun acc (attr : Parsetree.attribute) ->
    let name = attr.Parsetree.attr_name.txt in
    match name with
    | "requires" ->
        (match extract_payload_string attr.Parsetree.attr_payload with
         | Some spec_str ->
             Ast.Requires (arg_names, spec_str) :: acc
         | None -> acc)
    | "ensures" ->
        (match extract_payload_string attr.Parsetree.attr_payload with
         | Some spec_str ->
             Ast.Ensures (arg_names, spec_str) :: acc
         | None -> acc)
    | _ -> acc
  ) [] attrs |> List.rev

(* --- mutable record support ---
   Records are desugared to ordinary single-constructor ADTs, reusing all
   existing ADT machinery (Z3 sort registration, mem/shape derivation,
   is_subtype, etc.) with zero new AST or Z3 infrastructure:
     type point = { mutable x: int; mutable y: int }
   becomes the DType  point = MkPoint of int * int.
   Field read `r.x` desugars to a destructuring match:
     match r with MkPoint (x, y) -> x
   Field mutation `r.x <- v` desugars to a functional rebuild:
     match r with MkPoint (x, y) -> MkPoint (v, y)
   and — exactly like array mutation — gets SSA-rebound at the enclosing
   `Texp_sequence` when the record being mutated is a bare variable, so
   `r.x <- v; rest` becomes `let r = <rebuild> in rest`. This only models
   non-aliased mutation (no two names referring to the same underlying
   record), which is sound for the common case of a record threaded through
   a single owning variable but not for genuine shared mutable state. *)
let record_ctor_name : (string, string) Hashtbl.t = Hashtbl.create 8
(* type_name -> field names in declaration order, used to regenerate a real
   `type t = { f1: t1; ... }` declaration for the spec-parsing preamble
   (see synthesize_type_decls in typechecker.ml). *)
let record_field_names : (string, string list) Hashtbl.t = Hashtbl.create 8

let record_type_name_of_label (lbl : Types.label_description) : string option =
  match extract_type_summary lbl.lbl_res with
  | OTUser n -> Some n
  | _ -> None

let record_scrut_counter = ref 0

(* Wrap `EMatch` construction so the scrutinee is always a bare EVar bound by
   an explicit let. EMatch's own type-checking falls back to a fresh,
   *unconstrained* "temp_scrut" name whenever the scrutinee isn't literally
   EVar (e.g. after beta_reduce_all inlines a `let r = <call> in ... r.field
   ...` binding, the scrutinee becomes the raw call expression) — that
   fallback never asserts "temp_scrut = <the real expression>", so the field
   access silently loses all connection to whatever the real value was. *)
let bind_scrutinee (record_ast : Ast.expr) (build_match : Ast.expr -> Ast.expr) : Ast.expr =
  match record_ast with
  | EVar _ -> build_match record_ast
  | EAnnot (EVar _, _) -> build_match record_ast
  | _ ->
      incr record_scrut_counter;
      let name = Printf.sprintf "__rec_scrut_%d" !record_scrut_counter in
      ELet (name, record_ast, build_match (EVar name))

(* Build the functional field-update expression for `record_ast.<field> <- new_val_ast`,
   given the label description identifying which field/record type. Returns
   None if the record type wasn't seen as a `type ... = { ... }` declaration
   (e.g. it's a Cstr_record variant field, not a plain record — unsupported). *)
let record_field_update (lbl : Types.label_description) (record_ast : Ast.expr) (new_val_ast : Ast.expr) : Ast.expr option =
  match record_type_name_of_label lbl with
  | None -> None
  | Some type_name ->
      match Hashtbl.find_opt record_ctor_name type_name with
      | None -> None
      | Some ctor_name ->
          let arity = Array.length lbl.lbl_all in
          let idx = lbl.lbl_pos in
          let fresh_vars = List.init arity (fun i -> Printf.sprintf "__rf_%d" i) in
          let new_args = List.mapi (fun i v -> if i = idx then new_val_ast else EVar v) fresh_vars in
          Some (bind_scrutinee record_ast (fun scrut ->
            EMatch (scrut, [(ctor_name, fresh_vars, ECtor (ctor_name, new_args))])))

let record_field_get (lbl : Types.label_description) (record_ast : Ast.expr) : Ast.expr option =
  match record_type_name_of_label lbl with
  | None -> None
  | Some type_name ->
      match Hashtbl.find_opt record_ctor_name type_name with
      | None -> None
      | Some ctor_name ->
          let arity = Array.length lbl.lbl_all in
          let idx = lbl.lbl_pos in
          let fresh_vars = List.init arity (fun i -> if i = idx then "__rf_target" else Printf.sprintf "__rf_%d" i) in
          Some (bind_scrutinee record_ast (fun scrut ->
            EMatch (scrut, [(ctor_name, fresh_vars, EVar "__rf_target")])))

(* `let (p1, p2) = e in body` (Texp_let with a non-Tpat_var pattern) needs
   its own destructuring — it's a genuinely different Typedtree node from
   `match e with (p1, p2) -> body` (Texp_match), so the tuple-destructuring
   support already built for match expressions doesn't cover it. Without
   this, tuple-pattern lets silently fell back to binding a discarded "_",
   translating the body as if p1/p2 were bound when they never were —
   "Variable 'l1' not found in context" the moment the body referenced
   them. Handles nested tuples and aliases; anything else falls back to
   the previous (safe, if lossy) discard-binding behavior. *)
let let_pat_counter = ref 0
let rec bind_let_pattern (pat : Typedtree.pattern) (value : Ast.expr) (body : Ast.expr) : Ast.expr =
  match pat.pat_desc with
  | Tpat_var (id, _, _) -> ELet (Ident.name id, value, body)
  | Tpat_alias (inner, id, _, _) ->
      ELet (Ident.name id, value, bind_let_pattern inner value body)
  | Tpat_tuple [p1; p2] ->
      incr let_pat_counter;
      let fresh = Printf.sprintf "_letpat%d" !let_pat_counter in
      ELet (fresh, value,
        bind_let_pattern p1 (EFst (EVar fresh))
          (bind_let_pattern p2 (ESnd (EVar fresh)) body))
  | _ -> ELet ("_", value, body)

(* --- for-loop desugaring helpers --- *)

let for_loop_counter = ref 0

(* Synthesized loop functions are emitted as genuine top-level declarations
   (flushed into the program by parse_program right before the declaration
   that triggered them) rather than as a nested `let rec` in the expression
   tree. This matters for two reasons: (1) beta_reduce unconditionally
   strip_annot's the whole body early in the pipeline, which erases a nested
   let rec's own type annotation — arguments like the mutated array silently
   default to Int downstream with no way to recover the real type; top-level
   declarations go through the normal annotated-helper path instead, which
   works correctly. (2) it makes the loop's own [@@ensures] (from
   [@invariant ...] on the for-loop) get independently verified as its own
   target the same way any other top-level function does, instead of being
   trusted as an unconditioned axiom. *)
let pending_toplevel_defs : Ast.declaration list ref = ref []

(* A loop's single threaded mutable variable is either a whole array
   (Array.set) or a whole mutable record (Texp_setfield) — MVRecord carries
   the record's type name so the synthesized loop function can annotate the
   parameter with the right type. *)
type mutated_var_kind = MVArray | MVRecord of string

(* Find bare-variable targets of `a.(i) <- v` (Array.set/unsafe_set) or
   `r.field <- v` anywhere in a loop body. Only single-mutated-variable loops
   are supported — the desugaring below threads exactly one parameter
   through the synthesized recursive loop function. *)
let rec find_mutated_vars (e : Typedtree.expression) : (string * mutated_var_kind) list =
  match e.exp_desc with
  | Texp_apply ({exp_desc = Texp_ident (path, _, _); _},
                [(_, Some arr_e); (_, Some _); (_, Some _)])
    when is_array_fn "set" (Path.name path) || is_array_fn "unsafe_set" (Path.name path) ->
      (match arr_e.exp_desc with
       | Texp_ident (arr_path, _, _) -> [(strip_stdlib_prefix (Path.name arr_path), MVArray)]
       | _ -> [])
  | Texp_setfield ({exp_desc = Texp_ident (rpath, _, _); _}, _, lbl, _) ->
      (match record_type_name_of_label lbl with
       | Some type_name -> [(strip_stdlib_prefix (Path.name rpath), MVRecord type_name)]
       | None -> [])
  | Texp_sequence (e1, e2) -> find_mutated_vars e1 @ find_mutated_vars e2
  | Texp_ifthenelse (_, t, Some f) -> find_mutated_vars t @ find_mutated_vars f
  | Texp_ifthenelse (_, t, None) -> find_mutated_vars t
  | Texp_let (_, bindings, body) ->
      List.concat_map (fun {vb_expr; _} -> find_mutated_vars vb_expr) bindings
      @ find_mutated_vars body
  | _ -> []

let dedup (xs : string list) : string list =
  List.fold_left (fun acc x -> if List.mem x acc then acc else acc @ [x]) [] xs

let dedup_kinded (xs : (string * mutated_var_kind) list) : (string * mutated_var_kind) list =
  List.fold_left (fun acc (n, k) -> if List.mem_assoc n acc then acc else acc @ [(n, k)]) [] xs

(* Free variables of a translated Ast.expr, excluding `bound`. Used to find
   which outer-scope names (e.g. an array length bound like `n`) a
   synthesized top-level loop function must take as explicit parameters,
   since — unlike a nested let rec — a top-level declaration can't close
   over anything implicitly. *)
let free_vars_ast (bound : string list) (e : Ast.expr) : string list =
  let rec go bound e = match e with
    | EVar x -> if List.mem x bound then [] else [x]
    | EInt _ | EBool _ | EMatchFail -> []
    | EBinOp (_, a, b) -> go bound a @ go bound b
    | EIf (c, t, f) -> go bound c @ go bound t @ go bound f
    | EApp (f, a) -> go bound f @ go bound a
    | ELet (x, rhs, body) -> go bound rhs @ go (x :: bound) body
    | ELetRec (f, fb, rest, _) -> go (f :: bound) fb @ go (f :: bound) rest
    | EFun (x, body) -> go (x :: bound) body
    | EAnnot (e, _) -> go bound e
    | EForall (vs, body) -> go (vs @ bound) body
    | EArrayMake (n, v) -> go bound n @ go bound v
    | EArrayGet (a, i) -> go bound a @ go bound i
    | EArraySet (a, i, v) -> go bound a @ go bound i @ go bound v
    | EArrayLen a -> go bound a
    | ECtor (_, args) -> List.concat_map (go bound) args
    | EPair (a, b) -> go bound a @ go bound b
    | EFst e | ESnd e -> go bound e
    | EMatch (e, cases) ->
        go bound e @ List.concat_map (fun (_, vs, b) -> go (vs @ bound) b) cases
  in
  dedup (go bound e)

(* Replace a translated loop body's (unit-typed, discardable) tail value with
   the mutated variable's current value, so the synthesized recursive loop
   function can thread the functionally-updated array/record to its next
   call. A bare `arr.(i) <- v` (EArraySet) or `r.field <- v` (the EMatch
   rebuild from record_field_update) statement *is* that value — it must not
   be discarded, only a truly unit-valued tail (e.g. `()`) gets replaced with
   `EVar mut_name`. *)
let rec append_return (mut_name : string) (e : Ast.expr) : Ast.expr =
  match e with
  | EAnnot (inner, _) -> append_return mut_name inner
  | ELet (x, rhs, body) -> ELet (x, rhs, append_return mut_name body)
  | EIf (c, t, f) -> EIf (c, append_return mut_name t, append_return mut_name f)
  | EArraySet _ as set_expr -> set_expr
  | EMatch _ as match_expr -> match_expr
  | _ -> EVar mut_name

(* Two-variable generalization of append_return, for loop bodies that
   mutate exactly two arrays (e.g. counting sort's placement pass:
   `count.(a.(i)) <- count.(a.(i)) - 1; b.(count.(a.(i))) <- a.(i)`).
   Bundles both variables' current values into an EPair at the tail —
   each individual `arrX.(i) <- v` statement earlier in the body is
   *already* correctly SSA-threaded via translate_expr's own
   Texp_sequence handling (each becomes `let arrX = <functional update>
   in rest`, unconditionally, regardless of how many distinct arrays a
   body touches — that machinery was never single-variable-specific to
   begin with), so any mutated name other than the tail's own literal
   mutation is already in scope with its latest value by the time this
   function runs; only the trailing (not-followed-by-anything)
   statement needs its own special handling, exactly like the
   single-variable append_return above. *)
let append_return_pair (m1 : string) (m2 : string) (e : Ast.expr) : Ast.expr =
  let rec go e = match e with
    | EAnnot (inner, _) -> go inner
    | ELet (x, rhs, body) -> ELet (x, rhs, go body)
    | EIf (c, t, f) -> EIf (c, go t, go f)
    | EArraySet (EVar arr_name, _, _) when arr_name = m1 -> EPair (e, EVar m2)
    | EArraySet (EVar arr_name, _, _) when arr_name = m2 -> EPair (EVar m1, e)
    | _ -> EPair (EVar m1, EVar m2)
  in
  go e

(* --- Translation with EAnnot --- *)

let rec fun_param_names_expr (e : Ast.expr) : string list =
  match e with
  | EFun (x, body) -> x :: fun_param_names_expr body
  | EAnnot (inner, _) -> fun_param_names_expr inner
  | _ -> []

(* `List.rev_append` isn't otherwise recognized ("Variable 'List.rev_append'
   not found in context") — rather than special-casing its translation
   (which would still need a Z3-level recursive definition from somewhere),
   inject a real top-level OCaml definition of it and rewrite call sites to
   use that instead, so it goes through the exact same
   parse/typecheck/translate pipeline as any other user-defined recursive
   function. Only injected when actually used, to avoid paying registration
   cost (and cluttering helper output) for programs that don't need it. *)
let rev_append_helper_name = "__list_rev_append"
(* rev_append l1 l2 = (rev l1) @ l2 — l1 (first arg) is the one traversed
   and reversed onto l2 (second arg), the accumulator. Getting these two
   roles swapped is an easy, silent mistake since both are just "int
   list" — caught here by hand-tracing merge_aux's own use against real
   List.rev_append semantics, not by any type error.

   The two `@@ensures` clauses below (mem/len preservation) are stated
   directly on THIS injected definition rather than left implicit,
   fixing a real, confirmed gap: any WRAPPER around this helper (e.g.
   vocal/ZipperList.ml's own `rev_app_helper l r = List.rev_append l
   r`) is non-recursive, so it can never benefit from this project's
   self-recursive induction mechanism (the one that lets e.g. `insert`'s
   sortedness proof close by assuming its own ensures clause for the
   recursive sub-call) — the induction has to happen HERE, on this
   function's own genuine self-recursion, or not at all. Confirmed
   directly: an isolated standalone copy of this exact function, with
   only the len clause attached, verifies `Valid` via real structural
   induction (base case len_list([])=0 trivial; recursive case reduces
   to the identical fact one element shorter, exactly what this
   project's self-recursive axiom-of-the-target mechanism is built to
   close) — so stating it here is a genuinely provable fact being
   surfaced explicitly, not an unverified assumption. Once stated here,
   it becomes a trusted axiom for every caller — mem/len preservation no
   longer needs to be independently re-derived at each call site (which
   is what silently failed before for ANY non-recursive wrapper, and
   for length preservation specifically even through wrappers that
   otherwise happened to close on membership alone) — including a
   caller that applies `List.rev_append` directly to a record-field
   read (e.g. vocal/Queue.ml's `normalize`, `List.rev_append q.back
   []`), since axiom instantiation just needs a concrete term to plug
   into the quantifier, not a successful unfolding/induction at that
   call site. *)
let rev_append_helper_src =
  Printf.sprintf
    "let rec %s l1 l2 = match l1 with [] -> l2 | x :: xs -> %s xs (x :: l2)\n\
     [@@ensures \"forall u, mem_list v u <==> (mem_list l1 u || mem_list l2 u)\"]\n\
     [@@ensures \"len_list v = len_list l1 + len_list l2\"]\n"
    rev_append_helper_name rev_append_helper_name

let uses_rev_append source =
  try ignore (Str.search_forward (Str.regexp_string "List.rev_append") source 0); true
  with Not_found -> false

let rec translate_expr (texp : Typedtree.expression) : Ast.expr =
  let base_ty = get_ast_type texp.exp_type in

  let raw_expr = match texp.exp_desc with
  | Texp_constant (Const_int i) -> EInt i

  | Texp_ident (path, _, _) ->
    let name = strip_stdlib_prefix (Path.name path) in
      if name = "true" then EBool true
      else if name = "false" then EBool false
      else EVar name

  | Texp_construct ({txt = Lident "true"; _}, _, _) -> EBool true
  | Texp_construct ({txt = Lident "false"; _}, _, _) -> EBool false

  | Texp_construct ({txt = Lident ctor; _}, cd, args) ->
      let ctor' = resolve_list_ctor ctor cd.cstr_res in
      ECtor (ctor', List.map translate_expr args)

  | Texp_apply (func, [(_, Some arg)]) ->
      begin match func.exp_desc with
      | Texp_ident (path, _, _) ->
          let op_name = strip_stdlib_prefix (Path.name path) in
          if op_name = "~-" then
            EBinOp (Sub, EInt 0, translate_expr arg)
          else if op_name = "fst" then EFst (translate_expr arg)
          else if op_name = "snd" then ESnd (translate_expr arg)
          else if is_array_fn "length" (Path.name path) then
            EArrayLen (translate_expr arg)
          else
            EApp (translate_expr func, translate_expr arg)
      | _ ->
          EApp (translate_expr func, translate_expr arg)
      end

  (* Array.make n x  /  a.(i)  (desugars to Array.get a i) *)
  | Texp_apply ({exp_desc = Texp_ident (path, _, _); _}, [(_, Some e1); (_, Some e2)])
    when is_array_fn "make" (Path.name path) || is_array_fn "get" (Path.name path)
      || is_array_fn "unsafe_get" (Path.name path)
    ->
      if is_array_fn "make" (Path.name path) then
        EArrayMake (translate_expr e1, translate_expr e2)
      else
        EArrayGet (translate_expr e1, translate_expr e2)

  (* a.(i) <- v  (desugars to Array.set a i v) *)
  | Texp_apply ({exp_desc = Texp_ident (path, _, _); _}, [(_, Some e1); (_, Some e2); (_, Some e3)])
    when is_array_fn "set" (Path.name path) || is_array_fn "unsafe_set" (Path.name path)
    ->
      EArraySet (translate_expr e1, translate_expr e2, translate_expr e3)

  (* List.rev_append acc l -> call into the injected helper (see
     rev_append_helper_src above). *)
  | Texp_apply ({exp_desc = Texp_ident (path, _, _); _}, [(_, Some e1); (_, Some e2)])
    when strip_stdlib_prefix (Path.name path) = "List.rev_append"
    ->
      EApp (EApp (EVar rev_append_helper_name, translate_expr e1), translate_expr e2)

  (* Special-case built-in binary operators *)
  | Texp_apply ({exp_desc = Texp_ident (path, _, _); _}, [(_, Some e1); (_, Some e2)])
    when
      let op_base = strip_stdlib_prefix (Path.name path) in
      List.mem op_base ["+"; "-"; "*"; "/"; "mod"; "="; "<"; ">"; "<="; ">="; "<>"; "!="; "&&"; "||"; "==>"; "<==>"]
    ->
      let op_base = strip_stdlib_prefix (Path.name path) in
      let op = match op_base with
        | "+" -> Add | "-" -> Sub | "*" -> Mul | "/" -> Div | "mod" -> Mod
        | "==>" -> Implies
        | "<==>" -> Iff
        | "=" -> Eq | "<>" | "!=" -> Neq
        | "<" -> Lt | ">" -> Gt | "<=" -> Le | ">=" -> Ge
        | "&&" -> And | "||" -> Or
        | _ -> Add
      in
      EBinOp (op, translate_expr e1, translate_expr e2)

  | Texp_apply (f, args) ->
      let func = translate_expr f in
      List.fold_left (fun acc (_, arg_opt) ->
        match arg_opt with
        | Some arg -> EApp (acc, translate_expr arg)
        | None -> acc
      ) func args

  | Texp_function (params, body) ->
      let param_names = List.map extract_param_name params in
      let body_expr = match body with
        | Tfunction_body expr -> translate_expr expr
        | Tfunction_cases { param; cases = fc_cases; _ } ->
            (* Tuple-pattern function argument: let f (a, b) = body
               param is the synthetic parameter; cases has a single
               Tpat_tuple case that destructures it into the named variables. *)
            let bound = Ident.name param in
            (match fc_cases with
             | [single_case] ->
                 let vpat_desc = single_case.c_lhs.pat_desc in
                 (match vpat_desc with
                  | Tpat_tuple sub_pats ->
                      let sub_names = List.map (fun (p : value general_pattern) ->
                        match p.pat_desc with
                        | Tpat_var (id, _, _) -> Ident.name id
                        | Tpat_any -> "_"
                        | _ -> "_tp"
                      ) sub_pats in
                      let body_translated = translate_expr single_case.c_rhs in
                      (match sub_names with
                       | [n0; n1] ->
                           ELet (n0, EFst (EVar bound),
                             ELet (n1, ESnd (EVar bound), body_translated))
                       | _ -> body_translated)
                  | _ -> translate_expr single_case.c_rhs)
             | _ -> EInt 0)
      in

      (* Extract parameter AND return types *)
      let rec extract_param_and_return_types ty count =
        match ty, count with
        | ret_ty, 0 -> ([], ret_ty)  (* Base case: return the final return type *)
        | RArrow(t_param, t_rest), n ->
            let (rest_params, final_ret) = extract_param_and_return_types t_rest (n - 1) in
            (t_param :: rest_params, final_ret)
        | _ -> (List.init count (fun _ -> RVar "'a"), RVar "'a")
      in

      let (param_types, return_ty) = extract_param_and_return_types base_ty (List.length param_names) in

      (* Debug *)
      List.iter2 (fun pname pty ->
        log "[Parser] Parameter '%s' has type: %s\n" pname (string_of_basetype pty)
      ) param_names param_types;

      (* Build nested EFun with individual annotations *)
      let rec build_nested params_with_types ret_ty =
        match params_with_types with
        | [] -> body_expr
        | (pname, pty) :: rest ->
            let inner = build_nested rest ret_ty in
            (* Use ret_ty for the innermost, otherwise extract from arrow *)
            let inner_ty = if rest = [] then ret_ty else get_type inner in
            EAnnot(EFun(pname, inner), RArrow(pty, inner_ty))
      in

      let nested = build_nested (List.combine param_names param_types) return_ty in
      nested


  (* `let x = e1 and y = e2 in body` (Texp_let with 2+ simultaneous,
     mutually-independent bindings) wasn't handled at all — this pattern
     only ever matched a singleton binding list, so a 2-binding `and`
     silently fell through to whatever the outer match's ultimate
     fallback was, translating the whole `let ... and ... in body` as if
     it were something trivial. Desugars to nested single-bindings
     (`let x = e1 in let y = e2 in body`), which preserves semantics since
     `and`-bindings never depend on each other's bound names. *)
  | Texp_let (Nonrecursive, bindings, body) ->
      List.fold_right (fun {vb_pat; vb_expr; _} acc ->
        bind_let_pattern vb_pat (translate_expr vb_expr) acc
      ) bindings (translate_expr body)

  | Texp_let (Recursive, [{vb_pat; vb_expr; vb_attributes; _}], body) ->
      let f_name = match vb_pat.pat_desc with
        | Tpat_var (id, _, _) -> Ident.name id
        | _ -> "_"
      in
      let fun_expr = translate_expr vb_expr in
      let args = fun_param_names_expr fun_expr in
      let contract = extract_contracts vb_attributes args in
      let ensures_clauses = List.filter_map (function
        | Ast.Ensures (arg_ns, s) -> Some (arg_ns, s)
        | _ -> None) contract in
      ELetRec (f_name, fun_expr, translate_expr body, ensures_clauses)

  | Texp_ifthenelse (c, t, Some e) ->
      EIf (translate_expr c, translate_expr t, translate_expr e)

  (* Pair/tuple construction: (e1, e2) *)
  | Texp_tuple [e1; e2] ->
      EPair (translate_expr e1, translate_expr e2)

  (* Record construction { l1 = e1; ... } and functional update { r with l1 = e1; ... } *)
  | Texp_record { fields; extended_expression; _ } ->
      let field_vals = Array.map (fun (lbl, def) ->
        match def with
        | Overridden (_, e) -> translate_expr e
        | Kept (_, _) ->
            (match extended_expression with
             | Some base_e ->
                 (match record_field_get lbl (translate_expr base_e) with
                  | Some v -> v | None -> EInt 0)
             | None -> EInt 0)
      ) fields in
      let ctor_opt =
        if Array.length fields = 0 then None
        else
          let (lbl0, _) = fields.(0) in
          match record_type_name_of_label lbl0 with
          | Some type_name -> Hashtbl.find_opt record_ctor_name type_name
          | None -> None
      in
      (match ctor_opt with
       | Some ctor_name -> ECtor (ctor_name, Array.to_list field_vals)
       | None -> EInt 0)

  | Texp_match (scrut, cases, _) ->
      let scrut' = translate_expr scrut in
      let pat_counter = ref 0 in
      let fresh_pat () =
        incr pat_counter;
        Printf.sprintf "_subpat%d" !pat_counter
      in
      (* Substitute every free occurrence of variable old_n with new_n.
         Used to replace fresh sub-pattern names with actual variable names
         so path conditions remain precise for tuple-match arms. *)
      let rec subst_pat_var old_n new_n = function
        | EVar x when x = old_n -> EVar new_n
        | EVar x -> EVar x
        | ELet(x, rhs, body) ->
            let rhs' = subst_pat_var old_n new_n rhs in
            let body' = if x = old_n then body else subst_pat_var old_n new_n body in
            ELet(x, rhs', body')
        | EMatch(e, cases) ->
            EMatch(subst_pat_var old_n new_n e,
              List.map (fun (c, ns, b) ->
                (c, ns, if List.mem old_n ns then b else subst_pat_var old_n new_n b)) cases)
        | EApp(f, arg) -> EApp(subst_pat_var old_n new_n f, subst_pat_var old_n new_n arg)
        | EBinOp(op, a, b) -> EBinOp(op, subst_pat_var old_n new_n a, subst_pat_var old_n new_n b)
        | EIf(c, t, e) -> EIf(subst_pat_var old_n new_n c, subst_pat_var old_n new_n t, subst_pat_var old_n new_n e)
        | ECtor(c, args) -> ECtor(c, List.map (subst_pat_var old_n new_n) args)
        | EFst e -> EFst(subst_pat_var old_n new_n e)
        | ESnd e -> ESnd(subst_pat_var old_n new_n e)
        | EPair(a, b) -> EPair(subst_pat_var old_n new_n a, subst_pat_var old_n new_n b)
        | EFun(x, body) ->
            let body' = if x = old_n then body else subst_pat_var old_n new_n body in
            EFun(x, body')
        | e -> e
      in
      (* Translate a sub-pattern into a (name, body_wrapper) pair.
         The name is the variable bound at that position.
         The wrapper adds nested match guards for non-variable sub-patterns. *)
      let rec translate_sub_pat (p : value general_pattern) =
        match p.pat_desc with
        | Tpat_var (id, _, _) ->
            (Ident.name id, fun body -> body)
        | Tpat_any ->
            ("_", fun body -> body)
        | Tpat_construct (_, cd, sub_pats, _) ->
            let ctor = resolve_list_ctor cd.cstr_name cd.cstr_res in
            let fresh = fresh_pat () in
            let sub_results = List.map translate_sub_pat sub_pats in
            let sub_names = List.map fst sub_results in
            let sub_wrappers = List.map snd sub_results in
            let wrap_subs body =
              List.fold_right (fun w acc -> w acc) sub_wrappers body
            in
            let wrapper body =
              EMatch (EVar fresh,
                [(ctor, sub_names, wrap_subs body);
                 ("_", [], EVar "__match_fail__")])
            in
            (fresh, wrapper)
        | Tpat_alias (inner_p, id, _, _) ->
            let name = Ident.name id in
            let (_, inner_wrap) = translate_sub_pat inner_p in
            (name, inner_wrap)
        | Tpat_tuple [p1; p2] ->
            (* Nested tuple sub-pattern: bind to fresh, destructure via EFst/ESnd *)
            let fresh = fresh_pat () in
            let (n0, w0) = translate_sub_pat p1 in
            let (n1, w1) = translate_sub_pat p2 in
            let wrapper body =
              ELet (n0, EFst (EVar fresh),
                ELet (n1, ESnd (EVar fresh), w0 (w1 body)))
            in
            (fresh, wrapper)
        | _ ->
            (fresh_pat (), fun body -> body)
      in
      (* Single-case tuple-pattern match: convert to ELet with EFst/ESnd bindings
         rather than EMatch (which only handles ADT constructors). *)
      let try_tuple_shortcut () =
        match cases with
        | [single_case] ->
            let value_pat_desc = match single_case.c_lhs.pat_desc with
              | Tpat_value v -> (v :> value general_pattern).pat_desc
              | _ -> Tpat_any
            in
            (match value_pat_desc with
             | Tpat_tuple sub_pats ->
                 let bound = fresh_pat () in
                 let sub_results = List.map translate_sub_pat sub_pats in
                 let sub_names = List.map fst sub_results in
                 let sub_wrappers = List.map snd sub_results in
                 let body_translated = translate_expr single_case.c_rhs in
                 let body_with_guards =
                   List.fold_right (fun w acc -> w acc) sub_wrappers body_translated
                 in
                 (match sub_names with
                  | [n0; n1] ->
                      Some (ELet (bound, scrut',
                             ELet (n0, EFst (EVar bound),
                               ELet (n1, ESnd (EVar bound), body_with_guards))))
                  | _ -> None)
             | _ -> None)
        | _ -> None
      in
      (match try_tuple_shortcut () with
       | Some e -> e
       | None ->
           (* An OCaml or-pattern ("[] | [_] -> body") was previously
              falling straight through to the final wildcard branch below
              — case.c_lhs.pat_desc is Tpat_or, which isn't Tpat_construct
              or Tpat_tuple, so the whole arm translated as ("_", [],
              body) with NO constraint on the scrutinee's shape at all.
              For a match with another, later wildcard-ish case (e.g.
              mergesort's "| [] | [_] -> l | _ -> ..."), this meant the
              *first* (restrictive) arm's own postcondition got checked
              with the scrutinee totally unconstrained — confirmed as
              the actual root cause of a real, reproducible spurious
              `Invalid` on data/cameleer_mergesort.ml's `mergesort`
              (`sorted_list v`, claimed counterexample l=v=[1,0]): Z3
              could freely pick l=[1,0] to "satisfy" the [] | [_] arm's
              own path condition (which was simply missing), even though
              a 2-element list can never actually take that branch.
              Fixed by flattening Tpat_or into its individual
              alternatives and emitting one real (ctor, args, body)
              triple per alternative, all sharing one single translation
              of the arm's body (translated once, reused per leaf — not
              re-translated per alternative, so fresh sub-pattern names
              stay unique and no work is duplicated).

              Tpat_or is polymorphic over the pattern category ('k
              general_pattern, works for both "value" and "computation"
              patterns) and can appear at *either* level — directly as
              case.c_lhs.pat_desc itself (before any Tpat_value unwrap),
              or nested inside the value pattern the Tpat_value wrapper
              exposes. A first attempt at this fix only flattened at the
              value level (post-unwrap) and silently did nothing for
              data/cameleer_mergesort.ml's actual "[] | [_] -> l" arm —
              confirmed via a temporary AST-dump flag that its Tpat_or
              lives at the *outer*, pre-unwrap level. flatten_or_pat is
              therefore applied twice: once directly to case.c_lhs
              (computation-level), then again to each resulting leaf's
              unwrapped value pattern (value-level) — covering whichever
              level the compiler actually puts it at. *)
           let rec flatten_or_pat : 'k. 'k general_pattern -> 'k general_pattern list =
             fun p ->
               match p.pat_desc with
               | Tpat_or (p1, p2, _) -> flatten_or_pat p1 @ flatten_or_pat p2
               | _ -> [p]
           in
           let translate_leaf (value_pat : value general_pattern) (body_translated : Ast.expr) =
             match value_pat.pat_desc with
             | Tpat_construct (_, cd, pats, _) ->
                 let ctor = resolve_list_ctor cd.cstr_name cd.cstr_res in
                 let sub_results = List.map translate_sub_pat pats in
                 let arg_names = List.map fst sub_results in
                 let wrappers = List.map snd sub_results in
                 let body_with_guards =
                   List.fold_right (fun w acc -> w acc) wrappers body_translated
                 in
                 (ctor, arg_names, body_with_guards)
             | Tpat_tuple sub_pats ->
                 (* Multi-case tuple match: apply sub-pattern guards for each tuple
                    component, then bind the components so path conditions flow through.
                    When the scrutinee is EPair(EVar a, EVar b), substitute fresh sub-pat
                    names directly with a/b so EMatch scrutinees become the original
                    variables — giving precise path conditions (h1 = Node(...), not _subpatN). *)
                 let sub_results = List.map translate_sub_pat sub_pats in
                 let sub_names   = List.map fst sub_results in
                 let sub_wrappers= List.map snd sub_results in
                 let body_with_guards =
                   List.fold_right (fun w acc -> w acc) sub_wrappers body_translated
                 in
                 (* Strip EAnnot wrappers — translate_expr wraps expressions in EAnnot,
                    so a "match h1, h2 with" scrutinee is
                    EAnnot(EPair(EAnnot(EVar "h1", _), EAnnot(EVar "h2", _)), _). *)
                 let strip_ann = function EAnnot(e, _) -> e | e -> e in
                 let raw_scrut = match strip_ann scrut' with
                   | EPair(e1, e2) -> EPair(strip_ann e1, strip_ann e2)
                   | other -> other
                 in
                 let arm_body = match sub_names, raw_scrut with
                   | [n0; n1], EPair(EVar a, EVar b) ->
                       (* Fast path: substitute fresh names with actual variables so path
                          conditions on h1/h2 remain in scope without extra ELet indirection *)
                       body_with_guards
                       |> subst_pat_var n0 a
                       |> subst_pat_var n1 b
                   | [n0; n1], _ ->
                       ELet (n0, EFst scrut',
                         ELet (n1, ESnd scrut', body_with_guards))
                   | _ -> body_with_guards
                 in
                 ("_", [], arm_body)
             | _ -> ("_", [], body_translated)
           in
           let cases' = List.concat_map (fun (case : computation Typedtree.case) ->
             let body_translated = translate_expr case.c_rhs in
             let comp_leaves = flatten_or_pat case.c_lhs in
             List.concat_map (fun (comp_leaf : computation general_pattern) ->
               match comp_leaf.pat_desc with
               | Tpat_value v ->
                   let v_public = (v :> value general_pattern) in
                   List.map (fun leaf -> translate_leaf leaf body_translated)
                     (flatten_or_pat v_public)
               | _ -> [("_", [], body_translated)]
             ) comp_leaves
           ) cases in
           EMatch (scrut', cases'))

  (* e1; e2 — sequencing. When e1 is an array mutation `a.(i) <- v` on a bare
     variable `a`, model it as a shadowing rebind of `a` to the functionally-
     updated array (SSA-style), so `e2` sees the mutation without needing a
     real mutable-heap model. Any other e1 is evaluated for effect only. *)
  | Texp_sequence ({exp_desc = Texp_for (id, _, lo, hi, dir, body); exp_attributes; _}, e2) ->
      desugar_for_loop id lo hi dir body exp_attributes (translate_expr e2)

  | Texp_for (id, _, lo, hi, dir, body) ->
      desugar_for_loop id lo hi dir body texp.exp_attributes (EInt 0)

  | Texp_sequence (e1, e2) ->
      (match e1.exp_desc with
       | Texp_apply ({exp_desc = Texp_ident (path, _, _); _},
                     [(_, Some arr_e); (_, Some idx_e); (_, Some val_e)])
         when is_array_fn "set" (Path.name path) || is_array_fn "unsafe_set" (Path.name path) ->
           (match arr_e.exp_desc with
            | Texp_ident (arr_path, _, _) ->
                let arr_name = strip_stdlib_prefix (Path.name arr_path) in
                ELet (arr_name,
                      EArraySet (EVar arr_name, translate_expr idx_e, translate_expr val_e),
                      translate_expr e2)
            | _ -> ELet ("_", translate_expr e1, translate_expr e2))
       | Texp_setfield ({exp_desc = Texp_ident (rpath, _, _); _}, _, lbl, val_e) ->
           let rname = strip_stdlib_prefix (Path.name rpath) in
           (match record_field_update lbl (EVar rname) (translate_expr val_e) with
            | Some updated -> ELet (rname, updated, translate_expr e2)
            | None -> ELet ("_", translate_expr e1, translate_expr e2))
       | _ -> ELet ("_", translate_expr e1, translate_expr e2))

  | Texp_field (record_e, _, lbl) ->
      (match record_field_get lbl (translate_expr record_e) with
       | Some got -> got
       | None -> EInt 0)

  (* Standalone (non-sequenced) field mutation — e.g. the last statement in a
     function. Produces the updated record as the expression's own value;
     there's no `cont` to rebind a bare variable into, so just evaluate it. *)
  | Texp_setfield (record_e, _, lbl, val_e) ->
      (match record_field_update lbl (translate_expr record_e) (translate_expr val_e) with
       | Some updated -> updated
       | None -> EInt 0)

  | _ -> EInt 0
  in

  match texp.exp_desc with
  | Texp_function _ -> raw_expr  (* Already annotated, don't wrap again *)
  | _ -> EAnnot (raw_expr, base_ty)

(* Desugar `for i = lo to hi do body done; cont` into a tail-recursive helper
   function emitted as a genuine top-level declaration (queued in
   pending_toplevel_defs, flushed by parse_program just before the
   declaration that triggered it):
     let rec __for_loop_N fv1 .. fvK i arr =
       if i > hi then arr else __for_loop_N fv1 .. fvK (i+1) (<body>; arr)
     [@@ensures <the [@invariant "..."] payload, if present>]
   with the call site rebinding `arr`:
     let arr = __for_loop_N fv1 .. fvK lo arr in cont
   fv1..fvK are the loop's free variables from the enclosing scope (e.g. an
   array length bound) — a top-level declaration can't close over them
   implicitly, so they become explicit leading parameters instead.
   Only single-array-mutation loop bodies are supported (the common
   CountingSort/Mjrty shape); loops that mutate zero or several array
   variables run for effect only and are not threaded into `cont`. *)
(* Find the real type of a free variable referenced inside a loop body by
   scanning the Typedtree for any Texp_ident occurrence of that name — every
   expression node already carries its own resolved type, so this sidesteps
   needing to thread a typing context into the (purely syntactic) desugarer.
   Without this, a loop-condition/body reference to an outer array (e.g.
   reading `a.(i)` inside a loop that mutates an unrelated record) had its
   free-variable parameter type default to Int, crashing the moment the
   synthesized loop function's caller passed the real array argument. *)
and find_var_type (name : string) (e : Typedtree.expression) : Ast.basetype option =
  let first opts = List.fold_left (fun acc o -> match acc with Some _ -> acc | None -> o) None opts in
  match e.exp_desc with
  | Texp_ident (path, _, _) when strip_stdlib_prefix (Path.name path) = name ->
      Some (get_ast_type e.exp_type)
  | Texp_apply (f, args) ->
      first (find_var_type name f :: List.map (fun (_, a) ->
        match a with Some e -> find_var_type name e | None -> None) args)
  | Texp_sequence (e1, e2) -> first [find_var_type name e1; find_var_type name e2]
  | Texp_ifthenelse (c, t, f) ->
      first [find_var_type name c; find_var_type name t;
             (match f with Some f -> find_var_type name f | None -> None)]
  | Texp_let (_, bindings, body) ->
      first (List.map (fun {vb_expr; _} -> find_var_type name vb_expr) bindings
             @ [find_var_type name body])
  | Texp_setfield (r, _, _, v) -> first [find_var_type name r; find_var_type name v]
  | Texp_field (r, _, _) -> find_var_type name r
  | Texp_for (_, _, lo, hi, _, body) ->
      first [find_var_type name lo; find_var_type name hi; find_var_type name body]
  | Texp_while (c, body) -> first [find_var_type name c; find_var_type name body]
  | _ -> None

and desugar_for_loop (id : Ident.t) (lo : Typedtree.expression) (hi : Typedtree.expression)
    (dir : Asttypes.direction_flag) (body : Typedtree.expression)
    (attrs : Parsetree.attributes) (cont : Ast.expr) : Ast.expr =
  let loop_var = Ident.name id in
  let lo' = translate_expr lo in
  let hi' = translate_expr hi in
  let past_end, step = match dir with
    | Upto -> EBinOp (Gt, EVar loop_var, hi'), EBinOp (Add, EVar loop_var, EInt 1)
    | Downto -> EBinOp (Lt, EVar loop_var, hi'), EBinOp (Sub, EVar loop_var, EInt 1)
  in
  incr for_loop_counter;
  let fname = Printf.sprintf "__for_loop_%d" !for_loop_counter in
  (* Multiple [@invariant "..."] attributes are allowed on the same loop —
     each is parsed and asserted separately, then conjoined (exactly like
     multiple [@@ensures] clauses on an ordinary function). This matters
     because the spec grammar requires "forall" to lead a spec string, so a
     compositional fact like "prefix preserved AND suffix filled" can't be
     written as one string with an internal "(forall ...) && (forall ...)"
     — it must be two separate, independently-leading forall clauses. *)
  let invariants = List.filter_map (fun (attr : Parsetree.attribute) ->
      if attr.Parsetree.attr_name.txt = "invariant" then
        extract_payload_string attr.Parsetree.attr_payload
      else None
    ) attrs
  in
  let mk_app fn args = List.fold_left (fun acc a -> EApp (acc, a)) (EVar fn) args in
  match dedup_kinded (find_mutated_vars body) with
  | [(mut_name, kind)] ->
      let mut_ty = match kind with MVArray -> RArray RInt | MVRecord tn -> RUserType tn in
      let body' = append_return mut_name (translate_expr body) in
      let fvs = dedup (free_vars_ast [loop_var; mut_name; fname]
                         (EIf (past_end, EVar mut_name, body'))) in
      let fv_args = List.map (fun v -> EVar v) fvs in
      let loop_body =
        EIf (past_end, EVar mut_name,
             EApp (mk_app fname (fv_args @ [step]), body'))
      in
      let param_names = fvs @ [loop_var; mut_name] in
      let param_ty n =
        if n = mut_name then mut_ty
        else
          match find_var_type n body with
          | Some t -> t
          | None ->
              match find_var_type n hi with
              | Some t -> t
              | None -> (match find_var_type n lo with Some t -> t | None -> RInt)
      in
      let fun_ty = List.fold_right (fun n acc -> RArrow (param_ty n, acc))
                     param_names mut_ty in
      let fun_expr =
        EAnnot (List.fold_right (fun n acc -> EFun (n, acc)) param_names loop_body, fun_ty)
      in
      let ensures_clauses = List.map (fun inv -> (param_names, inv)) invariants in
      let contract_opt = match ensures_clauses with
        | [] -> None
        | cs -> Some (List.map (fun (ns, s) -> Ast.Ensures (ns, s)) cs)
      in
      pending_toplevel_defs :=
        !pending_toplevel_defs @ [Ast.DLet (fname, param_names, fun_expr, contract_opt)];
      ELet (mut_name, EApp (mk_app fname (fv_args @ [lo']), EVar mut_name), cont)
  | [(m1, k1); (m2, k2)] ->
      (* Two mutated variables — bundle both into an EPair-valued return
         instead of a single value. Mirrors the single-variable case above
         almost exactly; the only real differences are (a) the loop
         function's return/state type is `RPair(ty1, ty2)` instead of a
         bare `ty`, built via mut_state/append_return_pair, and (b) the
         call site destructures the returned pair back into both bare
         variable names via EFst/ESnd before continuing into `cont`, since
         ELet only binds one name at a time. Needed for e.g. counting
         sort's placement pass, which inherently mutates both a running
         per-value position counter and the output array in the same loop
         body — no restructuring of that algorithm avoids touching two
         arrays in one iteration, so a single-variable-only loop desugaring
         permanently couldn't express it (see this function's own module
         comment history / CLAUDE.md for the "why this exists"). *)
      let ty_of = function MVArray -> RArray RInt | MVRecord tn -> RUserType tn in
      let ty1 = ty_of k1 and ty2 = ty_of k2 in
      let mut_state = EPair (EVar m1, EVar m2) in
      let body' = append_return_pair m1 m2 (translate_expr body) in
      let fvs = dedup (free_vars_ast [loop_var; m1; m2; fname]
                         (EIf (past_end, mut_state, body'))) in
      let fv_args = List.map (fun v -> EVar v) fvs in
      (* __for_loop_N's own signature takes m1/m2 as two separate, curried
         array-valued parameters (see fun_ty below) — it does NOT take one
         combined pair argument. body' bundles the loop body's two updated
         values into a single EPair purely as a *carrier* (a tail position
         can only literally be one expression), so it must be unpacked back
         into two separate trailing arguments here via EFst/ESnd through a
         fresh let-binding, not passed through directly as a single extra
         EApp argument the way the single-variable case passes its one bare
         value — doing that instead (an earlier version of this code) built
         a call with one too many arguments where the last one was a whole
         pair the function was never declared to take, silently degrading
         the whole proof (term_type_infer's own "Type Mismatch in
         application" on this let the checker fall back to a vacuous `true`
         premise for the body, losing all connection between the body and
         the goal — confirmed via a minimal two-array test case). *)
      let body_tmp = fname ^ "_body" in
      let loop_body =
        EIf (past_end, mut_state,
             ELet (body_tmp, body',
                   mk_app fname (fv_args @ [step; EFst (EVar body_tmp); ESnd (EVar body_tmp)])))
      in
      let param_names = fvs @ [loop_var; m1; m2] in
      let param_ty n =
        if n = m1 then ty1
        else if n = m2 then ty2
        else
          match find_var_type n body with
          | Some t -> t
          | None ->
              match find_var_type n hi with
              | Some t -> t
              | None -> (match find_var_type n lo with Some t -> t | None -> RInt)
      in
      let ret_ty = RPair (ty1, ty2) in
      let fun_ty = List.fold_right (fun n acc -> RArrow (param_ty n, acc))
                     param_names ret_ty in
      let fun_expr =
        EAnnot (List.fold_right (fun n acc -> EFun (n, acc)) param_names loop_body, fun_ty)
      in
      let ensures_clauses = List.map (fun inv -> (param_names, inv)) invariants in
      let contract_opt = match ensures_clauses with
        | [] -> None
        | cs -> Some (List.map (fun (ns, s) -> Ast.Ensures (ns, s)) cs)
      in
      pending_toplevel_defs :=
        !pending_toplevel_defs @ [Ast.DLet (fname, param_names, fun_expr, contract_opt)];
      let result_name = fname ^ "_res" in
      ELet (result_name, mk_app fname (fv_args @ [lo'; EVar m1; EVar m2]),
            ELet (m1, EFst (EVar result_name),
                  ELet (m2, ESnd (EVar result_name), cont)))
  | _ ->
      (* Zero or three-or-more mutated variables — run for effect only,
         don't thread state (three-or-more not yet supported; only 0/1/2
         are handled above). *)
      let body' = translate_expr body in
      let fvs = dedup (free_vars_ast [loop_var; fname]
                         (EIf (past_end, EInt 0, body'))) in
      let fv_args = List.map (fun v -> EVar v) fvs in
      let loop_body =
        EIf (past_end, EInt 0, ELet ("_", body', EApp (mk_app fname (fv_args @ [step]), EInt 0)))
      in
      let param_names = fvs @ [loop_var] in
      let param_ty n =
        match find_var_type n body with
        | Some t -> t
        | None ->
            match find_var_type n hi with
            | Some t -> t
            | None -> (match find_var_type n lo with Some t -> t | None -> RInt)
      in
      let fun_ty = List.fold_right (fun n acc -> RArrow (param_ty n, acc)) param_names RInt in
      let fun_expr =
        EAnnot (List.fold_right (fun n acc -> EFun (n, acc)) param_names loop_body, fun_ty)
      in
      pending_toplevel_defs :=
        !pending_toplevel_defs @ [Ast.DLet (fname, param_names, fun_expr, None)];
      ELet ("_", EApp (mk_app fname (fv_args @ [lo']), EInt 0), cont)

let init_compiler () =
  Compmisc.init_path ()


(* type_preamble, if non-empty, is a block of `type ... = ...` declarations
   (as produced by synthesize_type_decls in typechecker.ml) that get
   type-checked first so their constructors/record fields are in scope for
   the expression parsed afterwards — otherwise spec strings can never
   reference a bare ADT constructor (`h <> E`) or a record field (`p.x`),
   since Parse.expression alone has no notion of program-level types. *)
let parse_expr ?(type_preamble = "") source =
  try
    init_compiler ();
    let base_env =
      if type_preamble = "" then Compmisc.initial_env ()
      else
        try
          let pre_lexbuf = Lexing.from_string type_preamble in
          pre_lexbuf.lex_curr_p <- { pre_lexbuf.lex_curr_p with pos_fname = "type_preamble" };
          let pre_parsetree = Parse.implementation pre_lexbuf in
          let (_, _, _, _, newenv) =
            Typemod.type_structure (Compmisc.initial_env ()) pre_parsetree in
          newenv
        with _ -> Compmisc.initial_env ()
    in
    let lexbuf = Lexing.from_string source in
    lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = "expr" };
    let parsetree = Parse.expression lexbuf in
    let env = base_env in

    (* Use a fresh type variable instead of hardcoded Int *)
    let v_id = Ident.create_local "v" in
    let v_val = {
      val_type = Ctype.newvar ();
      val_kind = Val_reg;
      val_loc = Location.none;
      val_attributes = [];
      val_uid = Uid.internal_not_actually_unique;
    } in
    let env = Env.add_value v_id v_val env in

    let typed = Typecore.type_expression env parsetree in
    translate_expr typed
  with
  | Syntaxerr.Error _ -> raise (ParseError "Syntax error in expression")
  | Env.Error (err) -> raise (ParseError ("Env.Error: " ^ Format.asprintf "%a" Env.report_error err))
  | Typecore.Error (loc, env, err) ->
      raise (ParseError ("Typecore.Error: " ^
        Format.asprintf "%a" Location.print_report (Typecore.report_error env ~loc err)))
  | e -> raise (ParseError ("Expression parse error: " ^ Printexc.to_string e))


(* -------------------------------------------------------------------------- *)
(* Updated parse_spec_string with debug output                                 *)
(* -------------------------------------------------------------------------- *)

let rebalance_precedence (e : Ast.expr) : Ast.expr =
  let priority = function
    | Ast.And -> 3
    | Ast.Or -> 2
    | Ast.Implies -> 1   (* Lower than || *)
    | Ast.Iff -> 0       (* Lowest *)
    | _ -> 10            (* Standard OCaml ops (like =) remain high *)
  in
  (* Implies and Iff are mathematically right-associative:
     a ==> b ==> c  means  a ==> (b ==> c) *)
  let is_right_assoc = function
    | Ast.Implies | Ast.Iff -> true
    | _ -> false
  in
  (* Must unwrap EAnnot — translate_expr wraps every subexpression in EAnnot,
     so a bare EBinOp match would never fire on annotated trees. *)
  let rec get_binop = function
    | Ast.EAnnot (e, _) -> get_binop e
    | Ast.EBinOp (op, e1, e2) -> Some (op, e1, e2)
    | _ -> None
  in
  let rec rotate = function
    | Ast.EBinOp (op_o, e1, e2) ->
        let e1' = rotate e1 in
        let e2' = rotate e2 in
        begin match get_binop e1' with
        | Some (op_i, e1a, e1b) when
            (priority op_i < priority op_o) ||
            (op_i = op_o && is_right_assoc op_i) ->
            rotate (Ast.EBinOp (op_i, e1a, Ast.EBinOp (op_o, e1b, e2')))
        | _ ->
            begin match get_binop e2' with
            | Some (op_i, e2a, e2b) when
                (priority op_i < priority op_o) ||
                (op_i = op_o && not (is_right_assoc op_i)) ->
                rotate (Ast.EBinOp (op_i, Ast.EBinOp (op_o, e1', e2a), e2b))
            | _ -> Ast.EBinOp (op_o, e1', e2')
            end
        end
    (* Ensure all AST nodes recurse the rotation fix *)
    | Ast.ELet (x, e1, e2) -> Ast.ELet (x, rotate e1, rotate e2)
    | Ast.EAnnot (e', t) -> Ast.EAnnot (rotate e', t)
    | Ast.EIf (c, t, f) -> Ast.EIf (rotate c, rotate t, rotate f)
    | Ast.EFun (x, body) -> Ast.EFun (x, rotate body)
    | Ast.EApp (e1, e2) -> Ast.EApp (rotate e1, rotate e2)
    | Ast.ELetRec (f, e1, e2, c) -> Ast.ELetRec (f, rotate e1, rotate e2, c)
    | Ast.ECtor (c, args) -> Ast.ECtor (c, List.map rotate args)
    | Ast.EMatch (e, cases) ->
        Ast.EMatch (rotate e, List.map (fun (c, v, b) -> (c, v, rotate b)) cases)
    | Ast.EForall (vs, body) -> Ast.EForall (vs, rotate body)
    | e -> e
  in
  rotate e


(* ------------------------------------------------------------------ *)
(* Set-equality spec preprocessing.                                    *)
(*                                                                     *)
(* Rewrites set-based spec patterns BEFORE the OCaml type-checker      *)
(* parses the string, since OCaml doesn't know "set(v)" syntax.        *)
(*                                                                     *)
(* Supported patterns:                                                 *)
(*   set_X(a) = set_X(b)   ->   forall u, mem_X a u <==> mem_X b u   *)
(*   set(a) = set(b)        ->   forall u, mem_X a u <==> mem_X b u   *)
(*                                 where X is inferred from registry    *)
(* ------------------------------------------------------------------ *)
let preprocess_set_spec (spec_str : string) : string =
  let s = String.trim spec_str in
  (* Match  set_X(lhs) = set_X(rhs)  or  set(lhs) = set(rhs)  *)
  let set_re = Str.regexp
    {|set_?\([a-zA-Z_0-9]*\)(\([a-zA-Z_0-9']+\)) *= *set_?\([a-zA-Z_0-9]*\)(\([a-zA-Z_0-9']+\))|} in
  if (try ignore (Str.search_forward set_re s 0); true
      with Not_found -> false)
  then begin
    let type1 = Str.matched_group 1 s in  (* X in set_X *)
    let lhs   = Str.matched_group 2 s in
    let _typ2 = Str.matched_group 3 s in  (* should equal type1 *)
    let rhs   = Str.matched_group 4 s in
    (* Determine the mem predicate name *)
    let mem_pred =
      if type1 <> "" then "mem_" ^ type1
      else begin
        (* No explicit type — look for a unique mem_* predicate in registry *)
        let mems = Hashtbl.fold (fun k _ acc ->
          if String.length k > 4 && String.sub k 0 4 = "mem_"
             && k <> "mem_list" then k :: acc
          else acc
        ) Logic.shape_pred_registry [] in
        match mems with
        | [m] -> m
        | m :: _ -> m     (* take first if ambiguous *)
        | [] -> "mem"     (* fallback — will fail to parse gracefully *)
      end
    in
    (* Emit forall u, mem_X lhs u <==> mem_X rhs u *)
    Printf.sprintf "forall u, %s %s u <==> %s %s u"
      mem_pred lhs mem_pred rhs
  end
  else s

let parse_spec_with_args (arg_names : string list) (spec_str : string) : Ast.expr =
  (* Apply set-equality preprocessing before anything else *)
  let spec_str = preprocess_set_spec spec_str in
  let spec_str = String.trim spec_str in
  (* Normalise C‑style != to OCaml <> *)
  let spec_str = Str.global_replace (Str.regexp "!=") "<>" spec_str in
  (* Also normalise unary minus for safety *)
  let spec_str = Str.global_replace (Str.regexp "~-") "-" spec_str in

  (* Build stubs for all shape predicates and registered functions so that
     names like mem_avl, is_avl_avl, ord_list, len_bst etc. are bound when
     the OCaml type-checker parses the spec string. *)
  let shape_pred_stubs =
    Hashtbl.fold (fun name _ acc ->
      (Printf.sprintf "let %s x y z = x = x && y = y && z = z in " name) :: acc
    ) Logic.shape_pred_registry []
  in
  let fn_stubs =
    Hashtbl.fold (fun name _ acc ->
      (Printf.sprintf "let %s x y z = x = x && y = y && z = z in " name) :: acc
    ) Logic.registered_functions []
  in
  let pred_env = String.concat "" (shape_pred_stubs @ fn_stubs) in

  if String.length spec_str >= 6 && String.sub spec_str 0 6 = "forall" then begin
    let rest = String.trim (String.sub spec_str 6 (String.length spec_str - 6)) in
    let comma_idx = String.index rest ',' in
    let vars_str = String.sub rest 0 comma_idx in
    let body_str = String.sub rest (comma_idx + 1) (String.length rest - comma_idx - 1) in
    let qvars = String.split_on_char ' ' vars_str
                |> List.map String.trim
                |> List.filter (fun s -> s <> "") in

    let env_source =
      pred_env
      ^ (List.map (fun p -> Printf.sprintf "let %s = 0 in " p) arg_names |> String.concat "")
      ^ (List.map (fun q -> Printf.sprintf "let %s = 0 in " q) qvars |> String.concat "")
    in
    let full_source = env_source ^ "(" ^ body_str ^ ")" in
    let body_expr = parse_expr full_source in
    Ast.EForall (qvars, rebalance_precedence body_expr)
  end else begin
    let full_source =
      pred_env
      ^ (List.map (fun p -> Printf.sprintf "let %s = 0 in " p) arg_names |> String.concat "")
      ^ "(" ^ spec_str ^ ")"
    in
    rebalance_precedence (parse_expr full_source)
  end
(* Top-level items translation *)
let translate_structure_item (item : Typedtree.structure_item) : Ast.declaration list =
  match item.str_desc with
  | Tstr_value (_, [vb]) ->  (* <-- Bind the whole value_binding to 'vb' *)
        let name = match vb.vb_pat.pat_desc with
          | Tpat_var (id, _, _) -> Ident.name id
          | _ -> "_"
        in

        (* 1. Extract actual parameter names from Texp_function *)
        let args = extract_param_names vb.vb_expr in

        (* 2. Extract the contracts.
           Note: In Typedtree, [@@attr] item-level attributes and [@attr]
           expression-level attributes are both merged into vb_attributes
           after type-checking. Log what we find for debugging. *)
        let _ = List.iter (fun (attr : Parsetree.attribute) ->
          log "[Parser] Attribute on '%s': '%s'\n" name attr.Parsetree.attr_name.txt
        ) vb.vb_attributes in
        let extracted_contract = extract_contracts vb.vb_attributes args in

        (* 3. Translate the body. Any `for` loops inside may queue synthesized
           top-level loop-helper declarations — flush those first so they
           precede (and are visible to) this declaration. *)
        pending_toplevel_defs := [];
        let body_expr = translate_expr vb.vb_expr in
        let loop_defs = !pending_toplevel_defs in
        pending_toplevel_defs := [];

        (* 4. Return DLet with the contract option *)
        let contract_opt = if extracted_contract = [] then None else begin
          log "[Parser] Found %d contract clause(s) for '%s'\n"
            (List.length extracted_contract) name;
          Some extracted_contract
        end in
        loop_defs @ [Ast.DLet (name, args, body_expr, contract_opt)]

  | Tstr_type (_, type_decls) ->
      List.filter_map (fun tdecl ->
        match tdecl.typ_kind with
        | Ttype_variant constrs ->
            let ctors = List.map (fun cd ->
              let name = cd.cd_name.txt in
              let args = match cd.cd_args with
                | Cstr_tuple core_types -> List.map (fun ct -> get_ast_type ct.ctyp_type) core_types
                | Cstr_record _ -> []
              in
              (name, args)
            ) constrs in
            Some (Ast.DType (tdecl.typ_name.txt, ctors))
        | Ttype_record labels ->
            (* Desugar to a single-constructor ADT — see record_field_get/
               record_field_update above for why this needs no new
               AST/Z3 infrastructure. *)
            let type_name = tdecl.typ_name.txt in
            let ctor_name = "Mk" ^ String.capitalize_ascii type_name in
            Hashtbl.replace record_ctor_name type_name ctor_name;
            Hashtbl.replace record_field_names type_name
              (List.map (fun (ld : Typedtree.label_declaration) -> ld.ld_name.txt) labels);
            let field_types = List.map (fun (ld : Typedtree.label_declaration) ->
              get_ast_type ld.ld_type.ctyp_type) labels in
            Some (Ast.DType (type_name, [(ctor_name, field_types)]))
        | _ -> None
      ) type_decls

  | _ -> []

let parse_program source =
  let source = if uses_rev_append source then rev_append_helper_src ^ source else source in
  try
    init_compiler ();
    let lexbuf = Lexing.from_string source in
    lexbuf.lex_curr_p <- {lexbuf.lex_curr_p with pos_fname = "input.ml"};

    (* First try parsing as implementation *)
    try
      let parse_tree = Parse.implementation lexbuf in
      Env.reset_cache_toplevel ();
      let env = Compmisc.initial_env () in
      let (typed_str, _, _, _, _) = Typemod.type_structure env parse_tree in
      let items = List.concat_map translate_structure_item typed_str.str_items in

      (* If no items, try as expression *)
      if items = [] then raise Not_found else items
    with
    | Not_found | Syntaxerr.Error _ ->
        (* Try parsing as a single expression *)
        let expr_lexbuf = Lexing.from_string source in
        expr_lexbuf.lex_curr_p <- {expr_lexbuf.lex_curr_p with pos_fname = "expr"};
        let expr_parse_tree = Parse.expression expr_lexbuf in
        let env = Compmisc.initial_env () in
        let typed_expr = Typecore.type_expression env expr_parse_tree in
        let translated_expr = translate_expr typed_expr in
        [Ast.DLet ("main", [], translated_expr, None)]

  with
  | ParseError _ as e -> raise e
  | Syntaxerr.Error _ -> raise (ParseError "Syntax error in program")
  | Env.Error _ -> raise (ParseError "Environment error")
  | Typemod.Error _ -> raise (ParseError "Type module error")
  | Typecore.Error _ -> raise (ParseError "Type core error")
  | e -> raise (ParseError ("Parse error: " ^ Printexc.to_string e))
