(* shape_library.ml
   Pre-defined shape predicate templates for common ADT patterns.
   Called from solver.ml as: Shape_library.load_for_adt ctx slvr type_name ctors

   Templates:
     Binary max-heap  : is_heap, heap_max
     Binomial heap    : is_tree, is_binheap, mem_tree, mem_binheap
     Treap            : is_treap
     Leftist heap     : is_leftist, leftist_min
     Red-black tree   : is_rbtree, black_height

   Adding a new template:
     1. detect_X : string -> ctor_list -> option info
     2. derive_X_predicates : ctx -> slvr -> string -> info -> unit
     3. Guarded call in load_for_adt
*)

open Z3
open Z3.Arithmetic
open Ast

let verbose = false
let log fmt = Printf.ksprintf (fun s -> if verbose then print_string s) fmt

(* ================================================================== *)
(*  Shared utilities                                                    *)
(* ================================================================== *)

let is_int_field  = function RInt -> true | _ -> false
let is_bool_field = function RBool -> true | _ -> false
let is_rec_field  t = function RUserType n -> n = t | _ -> false
let is_list_field t = function RList (RUserType n) -> n = t | _ -> false

let mk_and_safe ctx = function
  | []  -> Boolean.mk_true ctx
  | [x] -> x
  | xs  -> Boolean.mk_and ctx xs

let mk_or_safe ctx = function
  | []  -> Boolean.mk_false ctx
  | [x] -> x
  | xs  -> Boolean.mk_or ctx xs

(* ------------------------------------------------------------------ *)
(*  Element field of a constructor                                      *)
(*                                                                      *)
(*  Every predicate that talks about "the elements" of a structure      *)
(*  (mem_T, all_less_T, ord_T, is_bst_T, the heap/leftist/treap         *)
(*  families and their bridge lemmas, and the ground instances added    *)
(*  per query) must agree on which int field of a constructor is the    *)
(*  stored element. When they disagreed, the generated axiom set was    *)
(*  inconsistent and every specification verified, `false` included    *)
(*  (e.g. `N of int * int * lh * lh`: mem_lh used the first int, the    *)
(*  min-heap bridge `is_min_heap t ∧ mem t u ⟹ heap_min t ≤ u` used the  *)
(*  last). This is now the single source of that choice. Each           *)
(*  constructor has at most one element field; any other int field is  *)
(*  bookkeeping (height, rank, priority, …).                            *)
(*                                                                      *)
(*  Rule, for a constructor with several int fields:                    *)
(*    1. type name contains "avl": the first int is the stored height,  *)
(*       the element is the next one;                                   *)
(*    2. otherwise an int placed between two recursive fields;          *)
(*    3. otherwise, if the constructor holds a list of the same type    *)
(*       (binomial / pairing heap children), the last int;              *)
(*    4. otherwise, with two or more recursive fields (the ambiguous    *)
(*       leftist-heap `rank * value * l * r` vs treap                   *)
(*       `key * priority * l * r` layout), the last int if the file's    *)
(*       specifications use a heap/leftist predicate (see               *)
(*       prefer_last_element), else the first;                          *)
(*    5. otherwise the first int.                                       *)
(*  A constructor with a single int field uses it.                      *)
(* ------------------------------------------------------------------ *)

type field_kind = KInt | KRec | KListRec | KOther

(* Types for which rule 4 picks the last int field. Filled by
   Solver.register_adt from the specifications before any predicate of
   the type is derived. *)
let prefer_last_element : (string, unit) Hashtbl.t = Hashtbl.create 8

let name_has_avl type_name =
  let lower = String.lowercase_ascii type_name in
  let n = String.length lower in
  let rec has i = i + 3 <= n && (String.sub lower i 3 = "avl" || has (i + 1)) in
  has 0

let element_index_of_kinds type_name (kinds : field_kind list) : int option =
  let ix = List.mapi (fun i k -> (i, k)) kinds in
  let ints = List.filter_map (fun (i, k) -> if k = KInt then Some i else None) ix in
  let recs = List.filter_map (fun (i, k) -> if k = KRec then Some i else None) ix in
  match ints with
  | [] -> None
  | [i] -> Some i
  | first :: rest ->
      if name_has_avl type_name then Some (List.hd rest)
      else
        let sandwiched = List.filter (fun i ->
          List.exists (fun r -> r < i) recs && List.exists (fun r -> r > i) recs) ints in
        let last = List.nth ints (List.length ints - 1) in
        match sandwiched with
        | i :: _ -> Some i
        | [] ->
            if List.mem KListRec kinds then Some last
            else if List.length recs >= 2 && Hashtbl.mem prefer_last_element type_name
            then Some last
            else Some first

let field_kind type_name (bt : basetype) =
  match bt with
  | RInt -> KInt
  | RUserType n when n = type_name -> KRec
  | RList (RUserType n) when n = type_name -> KListRec
  | _ -> KOther

(** Index of the element field of a constructor with field types [args]. *)
let element_index type_name (args : basetype list) : int option =
  element_index_of_kinds type_name (List.map (field_kind type_name) args)

(** Same rule from Z3 argument sorts, for code that only has Z3 terms
    (ground instances). Sorts are matched by name, as elsewhere. *)
let element_index_of_sorts type_name (sorts : Z3.Sort.sort list) : int option =
  let kind s =
    match Z3.Sort.to_string s with
    | "Int" -> KInt
    | n when n = type_name -> KRec
    | n when n = type_name ^ "_list" -> KListRec
    | _ -> KOther
  in
  element_index_of_kinds type_name (List.map kind sorts)

(** Element field of the constructor named [cname] of [type_name]. *)
let element_index_of_ctor type_name cname : int option =
  match Hashtbl.find_opt Logic.z3_ctor_map cname with
  | Some d -> element_index_of_sorts type_name (Z3.FuncDecl.get_domain d)
  | None -> None

(** The int fields of a constructor other than its element field. *)
let bookkeeping_int_indices type_name (args : basetype list) : int list =
  let e = element_index type_name args in
  List.filter_map (fun (i, bt) ->
    if bt = RInt && Some i <> e then Some i else None)
    (List.mapi (fun i bt -> (i, bt)) args)

(** Return (int_indices, rec_indices) for a constructor's field list. *)
let classify_fields type_name args =
  let ix = List.mapi (fun i bt -> (i, bt)) args in
  let ii = List.filter_map (fun (i,bt) ->
    if is_int_field bt then Some i else None) ix in
  let ri = List.filter_map (fun (i,bt) ->
    if is_rec_field type_name bt then Some i else None) ix in
  (ii, ri)

let get_sel cname idx =
  let k = Printf.sprintf "%s_f%d" cname idx in
  try Hashtbl.find Logic.selector_registry k
  with Not_found -> failwith (Printf.sprintf "[ShapeLib] Selector '%s' not found" k)

let get_rec cname =
  try Hashtbl.find Logic.z3_recognizer_map cname
  with Not_found -> failwith (Printf.sprintf "[ShapeLib] Recognizer '%s' not found" cname)

let get_ctor cname =
  try Hashtbl.find Logic.z3_ctor_map cname
  with Not_found -> failwith (Printf.sprintf "[ShapeLib] Ctor '%s' not found" cname)

let get_sort name =
  try Hashtbl.find Logic.z3_sort_map name
  with Not_found -> failwith (Printf.sprintf "[ShapeLib] Sort '%s' not found" name)

(* ================================================================== *)
(*  BINARY MAX-HEAP                                                     *)
(*  Pattern: type t = Empty | ... | Node of t * int * t               *)
(*  Derives: heap_max : t -> Int,  is_heap : t -> Bool                 *)
(* ================================================================== *)

let detect_heap type_name ctors =
  let nullary  = List.filter (fun (_, args) -> args = []) ctors in
  let non_null = List.filter (fun (_, args) -> args <> []) ctors in
  match nullary with
  | [(null_name, _)] ->
      let ok = List.for_all (fun (_, args) ->
        let (ii, ri) = classify_fields type_name args in
        (* Reject if there are non-Int non-recursive fields that aren't Int
           e.g. color fields in RB trees *)
        let other = List.filter (fun bt ->
          not (bt = RInt) &&
          not (is_rec_field type_name bt)) args in
        let no_user_type_others = List.for_all (fun bt ->
          match bt with RUserType _ -> false | _ -> true) other in
        (* >= 1 rather than = 1: a rank/balance-bookkeeping int field
           (e.g. leftist heap's `N of rank * value * heap * heap`) is
           common alongside the real ordering key and shouldn't block
           detection entirely — derive_heap_predicates/
           derive_min_heap_predicates below take the constructor's
           element field (see element_index) as the value. *)
        List.length ii >= 1 && List.length ri = 2 && no_user_type_others
      ) non_null in
      if ok && non_null <> [] then Some (null_name, non_null) else None
  | _ -> None

let derive_heap_predicates ctx slvr type_name null_name non_null_ctors =
  let int_sort  = Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in
  let tree_sort = get_sort type_name in

  let hmax_decl    = FuncDecl.mk_rec_func_decl_s ctx "heap_max" [tree_sort] int_sort in
  let is_heap_decl = FuncDecl.mk_rec_func_decl_s ctx "is_heap"  [tree_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry "heap_max" hmax_decl;
  Hashtbl.replace Logic.shape_pred_registry "is_heap"  is_heap_decl;

  let x_expr   = Expr.mk_const_s ctx "x" tree_sort in
  let null_rec  = get_rec null_name in
  let null_ctor = get_ctor null_name in

  let ctor_info = List.map (fun (cname, args) ->
    let (_, ri) = classify_fields type_name args in
    (* The node's value is the constructor's element field, the same one
       mem_<type> uses: the bridge lemmas below relate heap_max to mem. *)
    let vi = match element_index type_name args with Some i -> i
      | None -> failwith (Printf.sprintf "[ShapeLib] No int field in '%s'" cname) in
    (cname, vi, ri, List.length args)
  ) non_null_ctors in

  let hmax_body =
    List.fold_right (fun (cname, vi, _, _) acc ->
      Boolean.mk_ite ctx (Expr.mk_app ctx (get_rec cname) [x_expr])
        (Expr.mk_app ctx (get_sel cname vi) [x_expr]) acc
    ) ctor_info (Integer.mk_numeral_i ctx 0)
  in

  let is_heap_body =
    List.fold_right (fun (cname, vi, ri, _) acc ->
      let v    = Expr.mk_app ctx (get_sel cname vi) [x_expr] in
      let conds = List.concat_map (fun i ->
        let c = Expr.mk_app ctx (get_sel cname i) [x_expr] in
        [ Expr.mk_app ctx is_heap_decl [c];
          Boolean.mk_or ctx [
            Expr.mk_app ctx null_rec [c];
            Arithmetic.mk_le ctx (Expr.mk_app ctx hmax_decl [c]) v] ]
      ) ri in
      Boolean.mk_ite ctx (Expr.mk_app ctx (get_rec cname) [x_expr])
        (mk_and_safe ctx conds) acc
    ) ctor_info (Boolean.mk_true ctx)
  in

  Logic.add_rec_def ctx hmax_decl    [x_expr] hmax_body;
  Logic.add_rec_def ctx is_heap_decl [x_expr] is_heap_body;

  (* Bridge: is_heap (Ctor(l,v,r)) => (null l \/ hmax l <= v) /\ (null r \/ hmax r <= v)
     — i.e. each direct child's own max is bounded by its parent's stored
     value (equivalently, by the parent's own heap_max, since heap_max of
     a non-null node is defined as exactly its own stored value — see
     hmax_body above). Needed e.g. by data/heap_remove.ml's `descent`,
     whose own proof needs "a child's max can't exceed the whole heap's
     max" as one link in a longer chain (this bridge, then descent's own
     recursive IH, then `maximum`'s "returns heap_max" axiom).

     Originally quantified over a separate "p" bound variable joined to
     the constructor application via an explicit p = Ctor(fvars) equality
     premise, with an EMPTY trigger list — both fixed here: eliminating
     "p" (quantify directly over the constructor's own fields, premise
     is_heap(Ctor(fvars)) directly) removes an unnecessary indirection,
     and lets the trigger be the constructor application itself
     (Ctor(fvars), mentioning every bound variable, so it's usable as a
     genuine E-matching pattern — fires whenever this specific
     constructor application appears as a ground term ANYWHERE in a
     query, which is very common: it's exactly the shape is_heap's own
     recursive unfolding produces, and the shape most heap-manipulating
     function bodies construct directly). *)
  let null_expr = Expr.mk_app ctx null_ctor [] in
  List.iter (fun (cname, vi, ri, n) ->
    match ri with
    | [li; rii] ->
        let args_bt = List.assoc cname non_null_ctors in
        let fvars = List.mapi (fun i bt ->
          let s = match bt with RInt -> int_sort | _ -> tree_sort in
          Quantifier.mk_bound ctx (n-1-i) s) args_bt in
        let ctor_decl = get_ctor cname in
        let ctor_app = Expr.mk_app ctx ctor_decl fvars in
        let premise = Expr.mk_app ctx is_heap_decl [ctor_app] in
        let lv = List.nth fvars li  in
        let vv = List.nth fvars vi  in
        let rv = List.nth fvars rii in
        let concl = Boolean.mk_and ctx [
          Boolean.mk_or ctx [Boolean.mk_eq ctx lv null_expr;
            Arithmetic.mk_le ctx (Expr.mk_app ctx hmax_decl [lv]) vv];
          Boolean.mk_or ctx [Boolean.mk_eq ctx rv null_expr;
            Arithmetic.mk_le ctx (Expr.mk_app ctx hmax_decl [rv]) vv]] in
        let sorts = List.map (fun bt -> match bt with RInt -> int_sort | _ -> tree_sort) args_bt in
        let syms = List.mapi (fun i _ ->
               Symbol.mk_string ctx (Printf.sprintf "f%d" i)) args_bt in
        let trigger = [Quantifier.mk_pattern ctx [ctor_app]] in
        let lemma =
          Quantifier.mk_forall ctx sorts syms
            (Boolean.mk_implies ctx premise concl) None trigger [] None None
          |> Quantifier.expr_of_quantifier
        in
        Z3.Solver.add slvr [lemma];
        Logic.axiom_registry := lemma :: !Logic.axiom_registry;
        (* Second, more direct form of the same fact, stated purely in
           terms of heap_max on BOTH sides (heap_max(child) <=
           heap_max(Ctor(fvars)), rather than <= the parent's raw stored
           field vv) — a trivial consequence of the lemma just above
           (heap_max(Ctor(fvars)) unfolds definitionally to exactly vv),
           but stating it directly removes that one-step unfold from
           whatever chain a caller's own proof needs, since most callers
           reason in terms of heap_max/maximum (their own trusted
           equivalence, see maximum's own "v = heap_max" axiom), never
           the raw constructor field. Confirmed needed, not speculative:
           data/heap_remove.ml's `descent` still didn't close its own
           `mem_heap v u ==> u<=x || u<=maximum h`-shaped goal with only
           the vv-relative form above — this direct form is what closes
           it (one fewer hop in the middle of an already-long chain:
           this bridge -> descent's own recursive IH -> maximum's
           heap_max equivalence). *)
        let concl_hmax = Boolean.mk_and ctx [
          Boolean.mk_or ctx [Boolean.mk_eq ctx lv null_expr;
            Arithmetic.mk_le ctx (Expr.mk_app ctx hmax_decl [lv]) (Expr.mk_app ctx hmax_decl [ctor_app])];
          Boolean.mk_or ctx [Boolean.mk_eq ctx rv null_expr;
            Arithmetic.mk_le ctx (Expr.mk_app ctx hmax_decl [rv]) (Expr.mk_app ctx hmax_decl [ctor_app])]] in
        let lemma_hmax =
          Quantifier.mk_forall ctx sorts syms
            (Boolean.mk_implies ctx premise concl_hmax) None trigger [] None None
          |> Quantifier.expr_of_quantifier
        in
        Z3.Solver.add slvr [lemma_hmax];
        Logic.axiom_registry := lemma_hmax :: !Logic.axiom_registry
    | _ -> ()
  ) ctor_info;

  (* Bridge: is_heap t /\ mem t u => u <= heap_max t
     Pattern [mem_tree t u] makes e-matching fire on any mem_tree ground term.
     Registered in Logic.axiom_registry so check_validity_simple picks it up. *)
  (match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ type_name) with
   | Some mem_decl ->
       let t_bv   = Quantifier.mk_bound ctx 1 tree_sort in
       let u_bv   = Quantifier.mk_bound ctx 0 int_sort  in
       let mem_app = Expr.mk_app ctx mem_decl [t_bv; u_bv] in
       let pat    = Quantifier.mk_pattern ctx [mem_app] in
       let lemma  =
         Quantifier.mk_forall ctx [tree_sort; int_sort]
           [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "u"]
           (Boolean.mk_implies ctx
             (Boolean.mk_and ctx [Expr.mk_app ctx is_heap_decl [t_bv]; mem_app])
             (Arithmetic.mk_le ctx u_bv (Expr.mk_app ctx hmax_decl [t_bv])))
           None [pat] [] None None
         |> Quantifier.expr_of_quantifier in
       Z3.Solver.add slvr [lemma];
       log "[ShapeLib] max-heap bridge registered in axiom_registry\n";
       Logic.axiom_registry := lemma :: !Logic.axiom_registry;
       (* A converse-direction "root is a member" bridge (heap_max(t) is
          already a concrete term and trivially a member of t by mem's
          own definition, so it needs no fresh Skolem witness the way
          BST's all_less/all_greater did). Tried and reverted twice
          before (2026-07-25 sessions): the first attempt predates
          `maximum`'s own "returns a member" postcondition and cost
          ~1s/query; the second attempt (after that postcondition
          landed) cost nothing measurable and closed one of `descent`'s
          two branches, but not the other, so it was reverted again as
          "no confirmed benefit". Kept this time: paired with a new
          `descent`-specific ensures clause (see data/heap_remove.ml)
          expressing the fact this bridge alone can't provide — a bound
          on descent's OWN result relative to its input — the combination
          closes `descent`'s `is_heap v` clause completely. See that
          file's own comment for the full derivation. *)
       let t2_bv = Quantifier.mk_bound ctx 0 tree_sort in
       let is_heap_app2 = Expr.mk_app ctx is_heap_decl [t2_bv] in
       let not_null2 = Boolean.mk_not ctx (Boolean.mk_eq ctx t2_bv null_expr) in
       let root_mem_app = Expr.mk_app ctx mem_decl
         [t2_bv; Expr.mk_app ctx hmax_decl [t2_bv]] in
       let root_pat = Quantifier.mk_pattern ctx [Expr.mk_app ctx hmax_decl [t2_bv]] in
       let root_lemma =
         Quantifier.mk_forall ctx [tree_sort] [Symbol.mk_string ctx "t"]
           (Boolean.mk_implies ctx
             (Boolean.mk_and ctx [is_heap_app2; not_null2])
             root_mem_app)
           None [root_pat] [] None None
         |> Quantifier.expr_of_quantifier in
       Z3.Solver.add slvr [root_lemma];
       Logic.axiom_registry := root_lemma :: !Logic.axiom_registry;
       log "[ShapeLib] max-heap root-membership bridge registered in axiom_registry\n"
   | None -> ());

  log "[ShapeLib] Derived heap_max, is_heap and bridge lemmas for '%s'\n" type_name

(* ================================================================== *)
(*  BINARY MIN-HEAP                                                     *)
(*  Pattern: type t = Empty | ... | Node of t * int * t               *)
(*  Derives: heap_min : t -> Int,  is_min_heap : t -> Bool             *)
(*  Used by: Braun tree, Skew heap, Leftist heap (min variants)        *)
(* ================================================================== *)

let derive_min_heap_predicates ctx slvr type_name null_name non_null_ctors =
  let int_sort  = Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in
  let tree_sort = get_sort type_name in

  let hmin_decl       = FuncDecl.mk_rec_func_decl_s ctx "heap_min"    [tree_sort] int_sort  in
  let is_min_heap_decl = FuncDecl.mk_rec_func_decl_s ctx "is_min_heap" [tree_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry "heap_min"    hmin_decl;
  Hashtbl.replace Logic.shape_pred_registry "is_min_heap" is_min_heap_decl;

  let x_expr   = Expr.mk_const_s ctx "x" tree_sort in
  let null_rec  = get_rec null_name in
  let null_ctor = get_ctor null_name in

  let ctor_info = List.map (fun (cname, args) ->
    let (_, ri) = classify_fields type_name args in
    (* Element field, as in derive_heap_predicates above. *)
    let vi = match element_index type_name args with Some i -> i
      | None -> failwith (Printf.sprintf "[ShapeLib] No int field in '%s'" cname) in
    (cname, vi, ri, List.length args)
  ) non_null_ctors in

  (* heap_min: returns root value (= minimum in a correctly-formed min-heap) *)
  let hmin_body =
    List.fold_right (fun (cname, vi, _, _) acc ->
      Boolean.mk_ite ctx (Expr.mk_app ctx (get_rec cname) [x_expr])
        (Expr.mk_app ctx (get_sel cname vi) [x_expr]) acc
    ) ctor_info (Integer.mk_numeral_i ctx 0)
  in

  (* is_min_heap: root <= heap_min of each child (min-heap order) *)
  let is_min_heap_body =
    List.fold_right (fun (cname, vi, ri, _) acc ->
      let v     = Expr.mk_app ctx (get_sel cname vi) [x_expr] in
      let conds = List.concat_map (fun i ->
        let c = Expr.mk_app ctx (get_sel cname i) [x_expr] in
        [ Expr.mk_app ctx is_min_heap_decl [c];
          Boolean.mk_or ctx [
            Expr.mk_app ctx null_rec [c];
            Arithmetic.mk_le ctx v (Expr.mk_app ctx hmin_decl [c])] ]
      ) ri in
      Boolean.mk_ite ctx (Expr.mk_app ctx (get_rec cname) [x_expr])
        (mk_and_safe ctx conds) acc
    ) ctor_info (Boolean.mk_true ctx)
  in

  Logic.add_rec_def ctx hmin_decl       [x_expr] hmin_body;
  Logic.add_rec_def ctx is_min_heap_decl [x_expr] is_min_heap_body;

  (* Bridge: is_min_heap p /\ p = Ctor(l,v,r) => (null l \/ v <= hmin l) /\ ... *)
  let null_expr = Expr.mk_app ctx null_ctor [] in
  List.iter (fun (cname, vi, ri, n) ->
    match ri with
    | [li; rii] ->
        let args_bt  = List.assoc cname non_null_ctors in
        let p_bv     = Quantifier.mk_bound ctx n tree_sort in
        let fvars    = List.mapi (fun i bt ->
          let s = match bt with RInt -> int_sort | _ -> tree_sort in
          Quantifier.mk_bound ctx (n-1-i) s) args_bt in
        let ctor_decl = get_ctor cname in
        let premise  = Boolean.mk_and ctx [
          Expr.mk_app ctx is_min_heap_decl [p_bv];
          Boolean.mk_eq ctx p_bv (Expr.mk_app ctx ctor_decl fvars)] in
        let lv = List.nth fvars li  in
        let vv = List.nth fvars vi  in
        let rv = List.nth fvars rii in
        let concl = Boolean.mk_and ctx [
          Boolean.mk_or ctx [Boolean.mk_eq ctx lv null_expr;
            Arithmetic.mk_le ctx vv (Expr.mk_app ctx hmin_decl [lv])];
          Boolean.mk_or ctx [Boolean.mk_eq ctx rv null_expr;
            Arithmetic.mk_le ctx vv (Expr.mk_app ctx hmin_decl [rv])]] in
        let sorts = tree_sort
          :: List.map (fun bt -> match bt with RInt -> int_sort | _ -> tree_sort) args_bt in
        let syms  = Symbol.mk_string ctx "p"
          :: List.mapi (fun i _ ->
               Symbol.mk_string ctx (Printf.sprintf "f%d" i)) args_bt in
        Z3.Solver.add slvr [
          Quantifier.mk_forall ctx sorts syms
            (Boolean.mk_implies ctx premise concl) None [] [] None None
          |> Quantifier.expr_of_quantifier]
    | _ -> ()
  ) ctor_info;

  (* Bridge: is_min_heap t /\ mem t u => heap_min t <= u
     Pattern [mem_tree t u] makes e-matching fire on any mem_tree ground term.
     Registered in Logic.axiom_registry so check_validity_simple picks it up. *)
  (match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ type_name) with
   | Some mem_decl ->
       let t_bv   = Quantifier.mk_bound ctx 1 tree_sort in
       let u_bv   = Quantifier.mk_bound ctx 0 int_sort  in
       let mem_app = Expr.mk_app ctx mem_decl [t_bv; u_bv] in
       let pat    = Quantifier.mk_pattern ctx [mem_app] in
       let lemma  =
         Quantifier.mk_forall ctx [tree_sort; int_sort]
           [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "u"]
           (Boolean.mk_implies ctx
             (Boolean.mk_and ctx [Expr.mk_app ctx is_min_heap_decl [t_bv]; mem_app])
             (Arithmetic.mk_le ctx (Expr.mk_app ctx hmin_decl [t_bv]) u_bv))
           None [pat] [] None None
         |> Quantifier.expr_of_quantifier in
       Z3.Solver.add slvr [lemma];
       log "[ShapeLib] min-heap bridge registered in axiom_registry\n";
       Logic.axiom_registry := lemma :: !Logic.axiom_registry
       (* A converse-direction "root is a member" bridge was tried and
          removed here too — see the matching comment in
          derive_heap_predicates above for the full rationale (pure
          overhead, never fully closed a real proof on its own). *)
   | None -> ());

  (* minimum_<type>: alias for heap_min — Gospel/VOCaL's "minimum h" for
     a genuine min-heap. heap_min already computes exactly this (the
     root value, provably <= every element by the bridge lemma above),
     so this just registers a second name pointing at the same Z3
     function decl — no new axiom, no new solver cost. *)
  let minimum_name = "minimum_" ^ type_name in
  Hashtbl.replace Logic.registered_functions minimum_name hmin_decl;
  Hashtbl.replace Logic.shape_pred_registry minimum_name hmin_decl;
  log "[ShapeLib] Registered minimum_%s as alias for heap_min\n" type_name;

  log "[ShapeLib] Derived heap_min, is_min_heap and bridge lemmas for '%s'\n" type_name

(* ================================================================== *)
(*  PAIRING HEAP                                                        *)
(*  Pattern: type heap = Empty | Node of int * heap list               *)
(*  Derives: is_heap (min-ordering), is_ph_list (companion for list)   *)
(*  mem_heap and mem_heap_list are handled by solver.ml's              *)
(*  derive_shape_predicates (pairing heap shape detection).            *)
(* ================================================================== *)

let detect_pairing_heap type_name ctors =
  let nullary  = List.filter (fun (_, args) -> args = []) ctors in
  let non_null = List.filter (fun (_, args) -> args <> []) ctors in
  match nullary, non_null with
  | [(null_name, _)], [(cname, args)] ->
      let ii = List.filter_map (fun (i, bt) ->
        if bt = RInt then Some i else None) (List.mapi (fun i b -> (i,b)) args) in
      let li = List.filter_map (fun (i, bt) ->
        if is_list_field type_name bt then Some i else None)
        (List.mapi (fun i b -> (i,b)) args) in
      if List.length ii >= 1 && List.length li = 1
      then Some (null_name, cname, ii, List.hd li) else None
  | _ -> None

let derive_pairing_heap_predicates ctx slvr type_name null_name ctor_name int_idxs list_idx =
  let int_sort  = Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in
  let lname      = type_name ^ "_list" in
  let tree_sort  = get_sort type_name in
  let tlist_sort = get_sort lname in

  let nil_cname  = type_name ^ "LNil" in
  let cons_cname = type_name ^ "LCons" in
  let root_idx   = match element_index_of_ctor type_name ctor_name with
    | Some i -> i
    | None -> List.nth int_idxs (List.length int_idxs - 1) in

  let is_ph_name  = "is_heap" in
  let is_phl_name = "is_ph_list_" ^ type_name in

  let is_ph_decl  = FuncDecl.mk_rec_func_decl_s ctx is_ph_name
                      [tree_sort] bool_sort in
  let is_phl_decl = FuncDecl.mk_rec_func_decl_s ctx is_phl_name
                      [int_sort; tlist_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry is_ph_name  is_ph_decl;
  Hashtbl.replace Logic.shape_pred_registry is_phl_name is_phl_decl;

  let node_rec  = get_rec ctor_name in
  let null_rec  = get_rec null_name in
  let root_sel  = get_sel ctor_name root_idx in
  let list_sel  = get_sel ctor_name list_idx in
  let nil_rec_d = get_rec nil_cname in
  let cons_rec_d= get_rec cons_cname in
  let head_sel  = get_sel cons_cname 0 in
  let tail_sel  = get_sel cons_cname 1 in

  let t_expr  = Expr.mk_const_s ctx "t"   tree_sort  in
  let pv_expr = Expr.mk_const_s ctx "pv"  int_sort   in
  let ts_expr = Expr.mk_const_s ctx "ts2" tlist_sort in

  (* is_heap(Empty) = true
     is_heap(Node(v, cs)) = is_ph_list(v, cs) *)
  let is_ph_body =
    Boolean.mk_ite ctx (Expr.mk_app ctx null_rec [t_expr])
      (Boolean.mk_true ctx)
      (Boolean.mk_ite ctx (Expr.mk_app ctx node_rec [t_expr])
        (Expr.mk_app ctx is_phl_decl
           [Expr.mk_app ctx root_sel [t_expr];
            Expr.mk_app ctx list_sel [t_expr]])
        (Boolean.mk_true ctx))
  in

  (* is_ph_list(pv, Nil)      = true
     is_ph_list(pv, Cons(h,hs)) =
       is_heap(h) /\ (is_Empty(h) \/ pv <= root(h)) /\ is_ph_list(pv, hs) *)
  let is_phl_body =
    Boolean.mk_ite ctx (Expr.mk_app ctx nil_rec_d [ts_expr])
      (Boolean.mk_true ctx)
      (Boolean.mk_ite ctx (Expr.mk_app ctx cons_rec_d [ts_expr])
        (let h  = Expr.mk_app ctx head_sel [ts_expr] in
         let hs = Expr.mk_app ctx tail_sel [ts_expr] in
         Boolean.mk_and ctx [
           Expr.mk_app ctx is_ph_decl [h];
           Boolean.mk_or ctx [
             Expr.mk_app ctx null_rec [h];
             Arithmetic.mk_le ctx pv_expr (Expr.mk_app ctx root_sel [h])];
           Expr.mk_app ctx is_phl_decl [pv_expr; hs]])
        (Boolean.mk_true ctx))
  in

  Logic.add_rec_def ctx is_ph_decl  [t_expr]             is_ph_body;
  Logic.add_rec_def ctx is_phl_decl [pv_expr; ts_expr]   is_phl_body;

  (* Bridge: is_heap(h) /\ mem_heap(h, u) ==> u >= heap_min(h)
     For pairing heap min-ordering: if is_heap(t) then all elements u in t satisfy
     u >= root(t). Register as axiom for Z3's use. *)
  (match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ type_name) with
   | Some mem_decl ->
       let t_bv = Quantifier.mk_bound ctx 1 tree_sort in
       let u_bv = Quantifier.mk_bound ctx 0 int_sort  in
       let mem_app = Expr.mk_app ctx mem_decl [t_bv; u_bv] in
       let pat     = Quantifier.mk_pattern ctx [mem_app] in
       let lemma   =
         Quantifier.mk_forall ctx [tree_sort; int_sort]
           [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "u"]
           (Boolean.mk_implies ctx
             (Boolean.mk_and ctx [
               Expr.mk_app ctx is_ph_decl [t_bv];
               mem_app;
               Expr.mk_app ctx node_rec [t_bv]])
             (Arithmetic.mk_le ctx
               (Expr.mk_app ctx root_sel [t_bv]) u_bv))
           None [pat] [] None None
         |> Quantifier.expr_of_quantifier
       in
       Z3.Solver.add slvr [lemma];
       Logic.axiom_registry := lemma :: !Logic.axiom_registry;
       log "[ShapeLib] Pairing heap min-bridge registered\n"
   | None -> ());

  (* E-matching expansion axioms for is_heap and is_ph_list.
     add_rec_def is unreliable under quantifiers in the fresh-solver path.
     These explicit biconditional axioms let Z3 expand is_heap(Node(v,cs))
     and is_ph_list(pv, LCons(h,hs)) in one E-matching step. *)
  let node_ctor_d  = Hashtbl.find Logic.z3_ctor_map ctor_name  in
  let cons_ctor_d  = Hashtbl.find Logic.z3_ctor_map cons_cname in

  (* E1: is_heap(Node(v, cs)) <=> is_ph_list(v, cs) *)
  let v_c  = Expr.mk_const_s ctx "ph_e1_v"  int_sort   in
  let cs_c = Expr.mk_const_s ctx "ph_e1_cs" tlist_sort in
  let node_term_e1 = Expr.mk_app ctx node_ctor_d [v_c; cs_c] in
  let lhs_e1 = Expr.mk_app ctx is_ph_decl  [node_term_e1] in
  let rhs_e1 = Expr.mk_app ctx is_phl_decl [v_c; cs_c] in
  let pat_e1 = Quantifier.mk_pattern ctx [lhs_e1] in
  let ax_e1  =
    Quantifier.mk_forall_const ctx [v_c; cs_c]
      (Boolean.mk_iff ctx lhs_e1 rhs_e1) None [pat_e1] [] None None
    |> Quantifier.expr_of_quantifier
  in
  Z3.Solver.add slvr [ax_e1];
  Logic.axiom_registry := ax_e1 :: !Logic.axiom_registry;

  (* E2: is_ph_list(pv, LCons(h, hs)) <=>
          is_heap(h) /\ (is_Empty(h) \/ pv <= root(h)) /\ is_ph_list(pv, hs) *)
  let pv_c = Expr.mk_const_s ctx "ph_e2_pv" int_sort   in
  let h_c  = Expr.mk_const_s ctx "ph_e2_h"  tree_sort  in
  let hs_c = Expr.mk_const_s ctx "ph_e2_hs" tlist_sort in
  let cons_term_e2 = Expr.mk_app ctx cons_ctor_d [h_c; hs_c] in
  let lhs_e2 = Expr.mk_app ctx is_phl_decl [pv_c; cons_term_e2] in
  let rhs_e2 = Boolean.mk_and ctx [
    Expr.mk_app ctx is_ph_decl [h_c];
    Boolean.mk_or ctx [
      Expr.mk_app ctx null_rec [h_c];
      Arithmetic.mk_le ctx pv_c (Expr.mk_app ctx root_sel [h_c])
    ];
    Expr.mk_app ctx is_phl_decl [pv_c; hs_c]
  ] in
  let pat_e2 = Quantifier.mk_pattern ctx [lhs_e2] in
  let ax_e2  =
    Quantifier.mk_forall_const ctx [pv_c; h_c; hs_c]
      (Boolean.mk_iff ctx lhs_e2 rhs_e2) None [pat_e2] [] None None
    |> Quantifier.expr_of_quantifier
  in
  Z3.Solver.add slvr [ax_e2];
  Logic.axiom_registry := ax_e2 :: !Logic.axiom_registry;
  log "[ShapeLib] Pairing heap E-matching axioms E1+E2 registered\n";

  (* is_heap_list_<type>: "every heap in this list individually satisfies
     is_heap" — deliberately WITHOUT is_ph_list's own parent-bound
     ordering component (pv), since a caller merging an arbitrary list of
     independently-built heaps (e.g. merge_pairs's own `hs` parameter) has
     no single parent value to bound them by; it only needs each element
     to itself be a valid heap. Added specifically to close
     cameleer_pairing_heap.ml's delete_min: merge_pairs's own stated
     contract previously only covered membership, never is_heap
     preservation, so delete_min (which calls merge_pairs on h's own
     child list) had nothing to build its own is_heap proof from — a
     helper with an unstated-but-true structural fact can't hand callers
     anything stronger than what it itself states. The missing piece
     wasn't proof depth, it was this predicate not existing at all. *)
  let is_heap_list_name = "is_heap_list_" ^ type_name in
  let is_heap_list_decl = FuncDecl.mk_rec_func_decl_s ctx is_heap_list_name
                      [tlist_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry is_heap_list_name is_heap_list_decl;
  let hl_ts_expr = Expr.mk_const_s ctx "hl_ts" tlist_sort in
  let is_heap_list_body =
    Boolean.mk_ite ctx (Expr.mk_app ctx nil_rec_d [hl_ts_expr])
      (Boolean.mk_true ctx)
      (Boolean.mk_ite ctx (Expr.mk_app ctx cons_rec_d [hl_ts_expr])
        (let h  = Expr.mk_app ctx head_sel [hl_ts_expr] in
         let hs = Expr.mk_app ctx tail_sel [hl_ts_expr] in
         Boolean.mk_and ctx [
           Expr.mk_app ctx is_ph_decl [h];
           Expr.mk_app ctx is_heap_list_decl [hs]])
        (Boolean.mk_true ctx))
  in
  Logic.add_rec_def ctx is_heap_list_decl [hl_ts_expr] is_heap_list_body;

  (* E3: is_heap_list(LCons(h,hs)) <=> is_heap(h) /\ is_heap_list(hs) —
     same E-matching-expansion-in-one-step rationale as E1/E2 above. *)
  let hl_h_c  = Expr.mk_const_s ctx "hl_e3_h"  tree_sort  in
  let hl_hs_c = Expr.mk_const_s ctx "hl_e3_hs" tlist_sort in
  let hl_cons_term = Expr.mk_app ctx cons_ctor_d [hl_h_c; hl_hs_c] in
  let lhs_e3 = Expr.mk_app ctx is_heap_list_decl [hl_cons_term] in
  let rhs_e3 = Boolean.mk_and ctx [
    Expr.mk_app ctx is_ph_decl [hl_h_c];
    Expr.mk_app ctx is_heap_list_decl [hl_hs_c]
  ] in
  let pat_e3 = Quantifier.mk_pattern ctx [lhs_e3] in
  let ax_e3  =
    Quantifier.mk_forall_const ctx [hl_h_c; hl_hs_c]
      (Boolean.mk_iff ctx lhs_e3 rhs_e3) None [pat_e3] [] None None
    |> Quantifier.expr_of_quantifier
  in
  Z3.Solver.add slvr [ax_e3];
  Logic.axiom_registry := ax_e3 :: !Logic.axiom_registry;

  (* Bridge: is_ph_list(pv, cs) ==> is_heap_list(cs) — is_ph_list is the
     STRONGER, parent-bound fact is_heap's own recursive definition
     unfolds to (is_heap(Node(v,cs)) = is_ph_list(v,cs)); this lemma lets
     a caller reasoning from is_heap(h)'s own unfolding (which gives
     is_ph_list on h's child list) conclude the weaker is_heap_list fact
     that merge_pairs's own new postcondition (below) is stated in terms
     of. Triggered on is_ph_list itself (the antecedent's positive atom),
     matching this project's established convention of triggering on
     whichever side is already a known ground/quantified fact rather than
     the conclusion being proven. *)
  let br_pv_c = Expr.mk_const_s ctx "phb_pv" int_sort   in
  let br_cs_c = Expr.mk_const_s ctx "phb_cs" tlist_sort in
  let br_lhs  = Expr.mk_app ctx is_phl_decl [br_pv_c; br_cs_c] in
  let br_rhs  = Expr.mk_app ctx is_heap_list_decl [br_cs_c] in
  let br_pat  = Quantifier.mk_pattern ctx [br_lhs] in
  let br_lemma =
    Quantifier.mk_forall_const ctx [br_pv_c; br_cs_c]
      (Boolean.mk_implies ctx br_lhs br_rhs) None [br_pat] [] None None
    |> Quantifier.expr_of_quantifier
  in
  Z3.Solver.add slvr [br_lemma];
  Logic.axiom_registry := br_lemma :: !Logic.axiom_registry;
  log "[ShapeLib] is_heap_list_%s + E3 + is_ph_list bridge registered\n" type_name;

  (* minimum_<type>: alias for the root-value selector — Gospel/VOCaL's
     "minimum h" for this min-ordered pairing heap (root <= every
     element, per the min-bridge lemma above). Undefined on Empty (a
     raw selector applied to the wrong constructor is just an
     unconstrained Z3 value there) — matches Gospel's own convention;
     VOCaL's own specs always guard with h <> Empty / cardinal > 0
     before relying on it, same as this project's specs should. Pure
     alias, no new axiom. *)
  let minimum_name = "minimum_" ^ type_name in
  Hashtbl.replace Logic.registered_functions minimum_name root_sel;
  Hashtbl.replace Logic.shape_pred_registry minimum_name root_sel;
  log "[ShapeLib] Registered minimum_%s as alias for root selector\n" type_name;

  ignore list_idx;  (* used via list_sel derived above *)
  log "[ShapeLib] Derived is_heap + is_ph_list for pairing heap '%s'\n" type_name

(* ================================================================== *)
(*  BINOMIAL HEAP TREE                                                  *)
(*  Pattern: type tree = Node of int * int * tree list                  *)
(*  Derives 4-way mutual recursion:                                    *)
(*    mem_tree, mem_tree_list (=mem_binheap), is_heap_tree (=is_tree), *)
(*    is_binheap                                                        *)
(* ================================================================== *)

let detect_binomial_tree type_name ctors =
  match ctors with
  | [(cname, args)] ->
      let ii = List.filter_map (fun (i, bt) ->
        if bt = RInt then Some i else None) (List.mapi (fun i b -> (i,b)) args) in
      let li = List.filter_map (fun (i, bt) ->
        if is_list_field type_name bt then Some i else None)
        (List.mapi (fun i b -> (i,b)) args) in
      if List.length ii >= 1 && List.length li = 1
      then Some (cname, ii, List.hd li) else None
  | _ -> None

let derive_binomial_predicates ctx slvr type_name ctor_name int_idxs list_idx =
  let int_sort  = Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in
  let lname     = type_name ^ "_list" in
  let tree_sort  = get_sort type_name in
  let tlist_sort = get_sort lname in

  let nil_cname  = type_name ^ "LNil"  in
  let cons_cname = type_name ^ "LCons" in
  let root_idx   = match element_index_of_ctor type_name ctor_name with
    | Some i -> i
    | None -> List.nth int_idxs (List.length int_idxs - 1) in

  let mem_t_name  = "mem_" ^ type_name in
  let mem_tl_name = "mem_" ^ lname in
  let isht_name   = "is_heap_" ^ type_name in
  let isbh_name   = "is_binheap" in

  let mem_t_decl   = FuncDecl.mk_rec_func_decl_s ctx mem_t_name
    [tree_sort; int_sort] bool_sort in
  let mem_tl_decl  = FuncDecl.mk_rec_func_decl_s ctx mem_tl_name
    [tlist_sort; int_sort] bool_sort in
  let isht_decl    = FuncDecl.mk_rec_func_decl_s ctx isht_name
    [tree_sort] bool_sort in
  let isbh_decl    = FuncDecl.mk_rec_func_decl_s ctx isbh_name
    [tlist_sort] bool_sort in

  Hashtbl.replace Logic.shape_pred_registry mem_t_name  mem_t_decl;
  Hashtbl.replace Logic.shape_pred_registry mem_tl_name mem_tl_decl;
  Hashtbl.replace Logic.shape_pred_registry isht_name   isht_decl;
  Hashtbl.replace Logic.shape_pred_registry isbh_name   isbh_decl;
  Hashtbl.replace Logic.shape_pred_registry "is_tree"     isht_decl;
  Hashtbl.replace Logic.shape_pred_registry "mem_binheap" mem_tl_decl;

  let root_sel     = get_sel ctor_name root_idx in
  let children_sel = get_sel ctor_name list_idx in
  let node_rec     = get_rec ctor_name  in
  let nil_rec      = get_rec nil_cname  in
  let cons_rec     = get_rec cons_cname in
  let head_sel     = get_sel cons_cname 0 in
  let tail_sel     = get_sel cons_cname 1 in
  let cons_ctor    = get_ctor cons_cname in

  let t_expr  = Expr.mk_const_s ctx "t"  tree_sort  in
  let ts_expr = Expr.mk_const_s ctx "ts" tlist_sort in
  let u_expr  = Expr.mk_const_s ctx "u"  int_sort   in

  let mem_t_body =
    Boolean.mk_ite ctx (Expr.mk_app ctx node_rec [t_expr])
      (Boolean.mk_or ctx [
        Boolean.mk_eq ctx u_expr (Expr.mk_app ctx root_sel [t_expr]);
        Expr.mk_app ctx mem_tl_decl
          [Expr.mk_app ctx children_sel [t_expr]; u_expr]])
      (Boolean.mk_false ctx)
  in

  let mem_tl_body =
    Boolean.mk_ite ctx (Expr.mk_app ctx nil_rec [ts_expr])
      (Boolean.mk_false ctx)
      (Boolean.mk_ite ctx (Expr.mk_app ctx cons_rec [ts_expr])
        (Boolean.mk_or ctx [
          Expr.mk_app ctx mem_t_decl  [Expr.mk_app ctx head_sel [ts_expr]; u_expr];
          Expr.mk_app ctx mem_tl_decl [Expr.mk_app ctx tail_sel [ts_expr]; u_expr]])
        (Boolean.mk_false ctx))
  in

  let isht_body =
    Boolean.mk_ite ctx (Expr.mk_app ctx node_rec [t_expr])
      (Expr.mk_app ctx isbh_decl [Expr.mk_app ctx children_sel [t_expr]])
      (Boolean.mk_true ctx)
  in

  let isbh_body =
    Boolean.mk_ite ctx (Expr.mk_app ctx nil_rec [ts_expr])
      (Boolean.mk_true ctx)
      (Boolean.mk_ite ctx (Expr.mk_app ctx cons_rec [ts_expr])
        (Boolean.mk_and ctx [
          Expr.mk_app ctx isht_decl [Expr.mk_app ctx head_sel [ts_expr]];
          Expr.mk_app ctx isbh_decl [Expr.mk_app ctx tail_sel [ts_expr]]])
        (Boolean.mk_true ctx))
  in

  Logic.add_rec_def ctx mem_t_decl  [t_expr;  u_expr] mem_t_body;
  Logic.add_rec_def ctx mem_tl_decl [ts_expr; u_expr] mem_tl_body;
  Logic.add_rec_def ctx isht_decl   [t_expr]          isht_body;
  Logic.add_rec_def ctx isbh_decl   [ts_expr]         isbh_body;

  (* B1: is_binheap(Cons hd tl) => is_heap_tree hd /\ is_binheap tl
     Trigger: (is_binheap (treeLCons hd tl)) — fires on concrete cons cells *)
  let hd_bv = Quantifier.mk_bound ctx 1 tree_sort  in
  let tl_bv = Quantifier.mk_bound ctx 0 tlist_sort in
  let cons_app = Expr.mk_app ctx cons_ctor [hd_bv; tl_bv] in
  let isbh_cons = Expr.mk_app ctx isbh_decl [cons_app] in
  let trigger_b1 = [Quantifier.mk_pattern ctx [isbh_cons]] in
  Z3.Solver.add slvr [
    Quantifier.mk_forall ctx [tree_sort; tlist_sort]
      [Symbol.mk_string ctx "hd"; Symbol.mk_string ctx "tl"]
      (Boolean.mk_implies ctx isbh_cons
        (Boolean.mk_and ctx [
          Expr.mk_app ctx isht_decl [hd_bv];
          Expr.mk_app ctx isbh_decl [tl_bv]]))
      None trigger_b1 [] None None
    |> Quantifier.expr_of_quantifier];

  (* B2: is_heap_tree t /\ mem_tree t u => root(t) <= u
     Trigger: (is_heap_tree t) and (mem_tree t u) *)
  let t_bv = Quantifier.mk_bound ctx 1 tree_sort in
  let u_bv = Quantifier.mk_bound ctx 0 int_sort  in
  let isht_t   = Expr.mk_app ctx isht_decl  [t_bv] in
  let memt_tu  = Expr.mk_app ctx mem_t_decl [t_bv; u_bv] in
  let trigger_b2 = [Quantifier.mk_pattern ctx [isht_t; memt_tu]] in
  Z3.Solver.add slvr [
    Quantifier.mk_forall ctx [tree_sort; int_sort]
      [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "u"]
      (Boolean.mk_implies ctx
        (Boolean.mk_and ctx [isht_t; memt_tu])
        (Arithmetic.mk_le ctx (Expr.mk_app ctx root_sel [t_bv]) u_bv))
      None trigger_b2 [] None None
    |> Quantifier.expr_of_quantifier];

  (* B3: is_binheap ts /\ Cons? ts /\ mem ts u =>
           mem_tree(hd ts) u \/ mem_binheap(tl ts) u *)
  let ts_bv = Quantifier.mk_bound ctx 1 tlist_sort in
  let u_bv3 = Quantifier.mk_bound ctx 0 int_sort   in
  Z3.Solver.add slvr [
    Quantifier.mk_forall ctx [tlist_sort; int_sort]
      [Symbol.mk_string ctx "ts"; Symbol.mk_string ctx "u"]
      (Boolean.mk_implies ctx
        (Boolean.mk_and ctx [
          Expr.mk_app ctx isbh_decl   [ts_bv];
          Expr.mk_app ctx cons_rec    [ts_bv];
          Expr.mk_app ctx mem_tl_decl [ts_bv; u_bv3]])
        (Boolean.mk_or ctx [
          Expr.mk_app ctx mem_t_decl  [Expr.mk_app ctx head_sel [ts_bv]; u_bv3];
          Expr.mk_app ctx mem_tl_decl [Expr.mk_app ctx tail_sel [ts_bv]; u_bv3]]))
      None [] [] None None
    |> Quantifier.expr_of_quantifier];

  log "[ShapeLib] Derived binomial heap predicates for '%s'\n" type_name

(* ================================================================== *)
(*  TREAP                                                               *)
(*  Pattern: type t = Leaf | Node of t * int * int * t                 *)
(*           (left, key, priority, right) — any ordering of two ints   *)
(*  Requires is_bst_X already in registry (from solver.ml section 7)   *)
(*  Derives:                                                            *)
(*    treap_prio_X : X -> Int   (max priority at root)                 *)
(*    is_treap_X   : X -> Bool  (BST on keys + max-heap on priorities) *)
(* ================================================================== *)

(** Detect treap: one nullary ctor + one non-null ctor with exactly two
    RInt fields (key + priority) and exactly two recursive fields. *)
let detect_treap type_name ctors =
  let nullary  = List.filter (fun (_, args) -> args = []) ctors in
  let non_null = List.filter (fun (_, args) -> args <> []) ctors in
  match nullary, non_null with
  | [(null_name, _)], [(cname, args)] ->
      let ii = List.filter_map (fun (i, bt) ->
        if bt = RInt then Some i else None) (List.mapi (fun i b -> (i,b)) args) in
      let ri = List.filter_map (fun (i, bt) ->
        if is_rec_field type_name bt then Some i else None)
        (List.mapi (fun i b -> (i,b)) args) in
      if List.length ii = 2 && List.length ri = 2
      then Some (null_name, cname, ii, ri)
      else None
  | _ -> None

let derive_treap_predicates ctx _slvr type_name null_name ctor_name int_idxs rec_idxs =
  let int_sort  = Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in
  let tree_sort = get_sort type_name in

  (* We need is_bst from solver.ml section 7 — it must already be registered *)
  let is_bst_decl =
    match Hashtbl.find_opt Logic.shape_pred_registry ("is_bst_" ^ type_name) with
    | Some d -> d
    | None   -> failwith (Printf.sprintf
        "[ShapeLib] is_bst_%s not found — register ADT before calling load_for_adt"
        type_name)
  in
  let all_gt_decl =
    match Hashtbl.find_opt Logic.shape_pred_registry ("all_greater_" ^ type_name) with
    | Some d -> d | None -> failwith "[ShapeLib] all_greater not found" in

  (* The key is the constructor's element field (the one is_bst_<type>
     and mem_<type> use); the other int field is the priority. *)
  let key_idx  = match element_index_of_ctor type_name ctor_name with
    | Some i -> i | None -> List.nth int_idxs 0 in
  let prio_idx = match List.filter (fun i -> i <> key_idx) int_idxs with
    | i :: _ -> i | [] -> List.nth int_idxs 1 in
  let left_idx  = List.nth rec_idxs 0 in
  let right_idx = List.nth rec_idxs 1 in

  let prio_name   = "treap_prio_" ^ type_name in
  let is_treap_name = "is_treap_" ^ type_name in

  let prio_decl     = FuncDecl.mk_rec_func_decl_s ctx prio_name
    [tree_sort] int_sort in
  let is_treap_decl = FuncDecl.mk_rec_func_decl_s ctx is_treap_name
    [tree_sort] bool_sort in

  Hashtbl.replace Logic.shape_pred_registry prio_name     prio_decl;
  Hashtbl.replace Logic.shape_pred_registry is_treap_name is_treap_decl;
  Hashtbl.replace Logic.shape_pred_registry "treap_prio"  prio_decl;
  Hashtbl.replace Logic.shape_pred_registry "is_treap"    is_treap_decl;

  let x_expr   = Expr.mk_const_s ctx "x" tree_sort in
  let _null_rec = get_rec null_name  in
  let node_rec  = get_rec ctor_name  in
  let null_ctor = get_ctor null_name in

  let prio_sel  = get_sel ctor_name prio_idx in
  let key_sel   = get_sel ctor_name key_idx  in
  let left_sel  = get_sel ctor_name left_idx  in
  let right_sel = get_sel ctor_name right_idx in

  (* treap_prio body: return priority of root, 0 for null *)
  let prio_body =
    Boolean.mk_ite ctx (Expr.mk_app ctx node_rec [x_expr])
      (Expr.mk_app ctx prio_sel [x_expr])
      (Integer.mk_numeral_i ctx 0)
  in

  (* is_treap body:
     Node(l, k, p, r) = is_bst x
       /\ is_treap l /\ is_treap r
       /\ (null l \/ prio l <= p)    -- max-heap on priorities
       /\ (null r \/ prio r <= p) *)
  let is_treap_body =
    let l = Expr.mk_app ctx left_sel  [x_expr] in
    let r = Expr.mk_app ctx right_sel [x_expr] in
    let p = Expr.mk_app ctx prio_sel  [x_expr] in
    let null_expr = Expr.mk_app ctx null_ctor [] in
    Boolean.mk_ite ctx (Expr.mk_app ctx node_rec [x_expr])
      (mk_and_safe ctx [
        Expr.mk_app ctx is_bst_decl   [x_expr];
        Expr.mk_app ctx is_treap_decl [l];
        Expr.mk_app ctx is_treap_decl [r];
        Boolean.mk_or ctx [Boolean.mk_eq ctx l null_expr;
          Arithmetic.mk_le ctx (Expr.mk_app ctx prio_decl [l]) p];
        Boolean.mk_or ctx [Boolean.mk_eq ctx r null_expr;
          Arithmetic.mk_le ctx (Expr.mk_app ctx prio_decl [r]) p]
      ])
      (Boolean.mk_true ctx)
  in

  Logic.add_rec_def ctx prio_decl     [x_expr] prio_body;
  Logic.add_rec_def ctx is_treap_decl [x_expr] is_treap_body;

  (* Bridge: is_treap t /\ mem t u => treap_prio t >= treap_prio of any element
     Simpler useful bridge: is_treap t => is_bst t (already encoded in body) *)

  (* Bridge: is_treap t /\ all_greater_key t k => all elements have key > k
     Reuse existing all_greater bridge from solver.ml *)
  ignore (all_gt_decl, key_sel);  (* referenced in body via is_bst *)

  log "[ShapeLib] Derived treap predicates for '%s': %s, %s\n"
    type_name prio_name is_treap_name

(* ================================================================== *)
(*  LEFTIST HEAP                                                        *)
(*  Pattern: type t = Empty | Node of int * int * t * t               *)
(*           (rank, value, left, right) — rank is leftist rank         *)
(*  Two int fields: first = rank, second = value.                      *)
(*  Derives:                                                            *)
(*    leftist_min_X : X -> Int  (root value = minimum; 0 for Empty)   *)
(*    is_leftist_X  : X -> Bool (min-heap + rank(right) <= rank(left)) *)
(* ================================================================== *)

(** Detect leftist heap: same as binary heap but with TWO int fields
    (rank + value) instead of one. One nullary, non-null ctors each
    with exactly two RInt and exactly two recursive. *)
let detect_leftist type_name ctors =
  let nullary  = List.filter (fun (_, args) -> args = []) ctors in
  let non_null = List.filter (fun (_, args) -> args <> []) ctors in
  match nullary, non_null with
  | [(null_name, _)], _ when non_null <> [] ->
      let all_ok = List.for_all (fun (_, args) ->
        let (ii, ri) = classify_fields type_name args in
        List.length ii = 2 && List.length ri = 2) non_null in
      if all_ok then Some (null_name, non_null) else None
  | _ -> None

let derive_leftist_predicates ctx slvr type_name null_name non_null_ctors =
  let int_sort  = Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in
  let tree_sort = get_sort type_name in

  let lmin_name  = "leftist_min_" ^ type_name in
  let isl_name   = "is_leftist_"  ^ type_name in

  let lmin_decl = FuncDecl.mk_rec_func_decl_s ctx lmin_name [tree_sort] int_sort in
  let isl_decl  = FuncDecl.mk_rec_func_decl_s ctx isl_name  [tree_sort] bool_sort in

  Hashtbl.replace Logic.shape_pred_registry lmin_name  lmin_decl;
  Hashtbl.replace Logic.shape_pred_registry isl_name   isl_decl;
  Hashtbl.replace Logic.shape_pred_registry "leftist_min" lmin_decl;
  Hashtbl.replace Logic.shape_pred_registry "is_leftist"  isl_decl;

  let x_expr   = Expr.mk_const_s ctx "x" tree_sort in
  let null_rec  = get_rec null_name in
  let null_ctor = get_ctor null_name in

  (* For each ctor: int_idxs = [rank_idx; val_idx], rec_idxs = [left_idx; right_idx] *)
  let ctor_info = List.map (fun (cname, args) ->
    let (ii, ri) = classify_fields type_name args in
    (* The value is the constructor's element field (the one mem_<type>
       uses, see element_index); the other int field is the rank. *)
    let val_idx  = match element_index type_name args with
      | Some i -> i | None -> List.nth ii 1 in
    let rank_idx = match List.filter (fun i -> i <> val_idx) ii with
      | i :: _ -> i | [] -> List.nth ii 0 in
    let left_idx  = List.nth ri 0 in
    let right_idx = List.nth ri 1 in
    (cname, rank_idx, val_idx, left_idx, right_idx)
  ) non_null_ctors in

  (* leftist_min body: return value field (= root = minimum), 0 for null *)
  let lmin_body =
    List.fold_right (fun (cname, _, val_idx, _, _) acc ->
      Boolean.mk_ite ctx (Expr.mk_app ctx (get_rec cname) [x_expr])
        (Expr.mk_app ctx (get_sel cname val_idx) [x_expr]) acc
    ) ctor_info (Integer.mk_numeral_i ctx 0)
  in

  (* is_leftist body:
     Node(rank, v, l, r) =
       is_leftist l /\ is_leftist r
       /\ (null l \/ lmin l >= v)    -- min-heap: root <= all descendants
       /\ (null r \/ lmin r >= v)
       /\ rank(r) <= rank(l)         -- leftist property
       /\ stored_rank = rank(r) + 1  -- rank invariant *)
  let is_leftist_body =
    let null_expr = Expr.mk_app ctx null_ctor [] in
    List.fold_right (fun (cname, rank_idx, val_idx, left_idx, right_idx) acc ->
      let rank_f = Expr.mk_app ctx (get_sel cname rank_idx) [x_expr] in
      let v_f    = Expr.mk_app ctx (get_sel cname val_idx)  [x_expr] in
      let l      = Expr.mk_app ctx (get_sel cname left_idx)  [x_expr] in
      let r      = Expr.mk_app ctx (get_sel cname right_idx) [x_expr] in
      let rank_r = Expr.mk_app ctx (get_sel cname rank_idx) [r] in
      (* Use lmin for min-heap check; rank selector applied to children *)
      let lmin_l = Expr.mk_app ctx lmin_decl [l] in
      let lmin_r = Expr.mk_app ctx lmin_decl [r] in
      (* rank of right child — we need rank selector on r.
         We use a helper: get rank field of r via the same ctor's selector *)
      let rank_of c =
        (* If c is null, rank = 0; else rank = rank field of c *)
        Boolean.mk_ite ctx (Expr.mk_app ctx null_rec [c])
          (Integer.mk_numeral_i ctx 0)
          rank_f  (* simplified: use outer rank as proxy, overridden below *)
      in
      ignore rank_of;
      (* More precisely: rank of child using selector on child expr *)
      (* We use get_sel on the same ctor assuming consistent structure *)
      let rank_of_child c =
        Boolean.mk_ite ctx (Expr.mk_app ctx null_rec [c])
          (Integer.mk_numeral_i ctx 0)
          (Expr.mk_app ctx (get_sel cname rank_idx) [c])
      in
      let rank_l_child = rank_of_child l in
      let rank_r_child = rank_of_child r in
      let branch = mk_and_safe ctx [
        Expr.mk_app ctx isl_decl [l];
        Expr.mk_app ctx isl_decl [r];
        (* min-heap: root value <= left min and right min *)
        Boolean.mk_or ctx [Boolean.mk_eq ctx l null_expr;
          Arithmetic.mk_le ctx v_f lmin_l];
        Boolean.mk_or ctx [Boolean.mk_eq ctx r null_expr;
          Arithmetic.mk_le ctx v_f lmin_r];
        (* leftist: rank(right) <= rank(left) *)
        Arithmetic.mk_le ctx rank_r_child rank_l_child;
        (* rank invariant: stored rank = rank(right) + 1 *)
        Boolean.mk_eq ctx rank_f
          (Arithmetic.mk_add ctx [rank_r_child;
            Integer.mk_numeral_i ctx 1]);
      ] in
      ignore rank_r;
      Boolean.mk_ite ctx (Expr.mk_app ctx (get_rec cname) [x_expr]) branch acc
    ) ctor_info (Boolean.mk_true ctx)
  in

  Logic.add_rec_def ctx lmin_decl [x_expr] lmin_body;
  Logic.add_rec_def ctx isl_decl  [x_expr] is_leftist_body;

  (* Bridge: is_leftist t /\ mem t u => u >= leftist_min t *)
  (match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ type_name) with
   | Some mem_decl ->
       let t_bv = Quantifier.mk_bound ctx 1 tree_sort in
       let u_bv = Quantifier.mk_bound ctx 0 int_sort  in
       Z3.Solver.add slvr [
         Quantifier.mk_forall ctx [tree_sort; int_sort]
           [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "u"]
           (Boolean.mk_implies ctx
             (Boolean.mk_and ctx [
               Expr.mk_app ctx isl_decl   [t_bv];
               Expr.mk_app ctx mem_decl   [t_bv; u_bv]])
             (Arithmetic.mk_le ctx (Expr.mk_app ctx lmin_decl [t_bv]) u_bv))
           None [] [] None None
         |> Quantifier.expr_of_quantifier]
   | None -> ());

  log "[ShapeLib] Derived leftist heap predicates for '%s': %s, %s\n"
    type_name lmin_name isl_name

(* ================================================================== *)
(*  RED-BLACK TREE                                                      *)
(*  Pattern: type t = E | T of bool * t * int * t                     *)
(*           (is_red, left, value, right) — color as bool              *)
(*  OR:      type color = R | B  and  type t = E | T of color * t * int * t *)
(*  Derives:                                                            *)
(*    black_height_X : X -> Int  (number of black nodes on any path)   *)
(*    is_rbtree_X    : X -> Bool (BST + color invariants + black-height *)
(*                                balance)                             *)
(*  Invariants:                                                         *)
(*    1. BST ordering (uses is_bst from solver)                        *)
(*    2. Root is black (enforced by caller / not checked here)         *)
(*    3. No two consecutive red nodes                                  *)
(*    4. All paths from root to null have same black-height            *)
(* ================================================================== *)

(** Detect RB-tree: one nullary ctor + one non-null ctor with:
    - exactly one RBool (color) OR one RUserType "color" / "colour" field
    - exactly one RInt (data value)
    - exactly two RUserType self-recursive fields *)
let detect_rbtree type_name ctors =
  let nullary  = List.filter (fun (_, args) -> args = []) ctors in
  let non_null = List.filter (fun (_, args) -> args <> []) ctors in
  match nullary, non_null with
  | [(null_name, _)], [(cname, args)] ->
      let ix = List.mapi (fun i bt -> (i, bt)) args in
      let bool_idxs = List.filter_map (fun (i, bt) ->
        if is_bool_field bt then Some i else None) ix in
      let color_idxs = List.filter_map (fun (i, bt) ->
        match bt with
        | RUserType n when String.lowercase_ascii n = "color"
                        || String.lowercase_ascii n = "colour" -> Some i
        | _ -> None) ix in
      let int_idxs = List.filter_map (fun (i, bt) ->
        if bt = RInt then Some i else None) ix in
      let rec_idxs = List.filter_map (fun (i, bt) ->
        if is_rec_field type_name bt then Some i else None) ix in
      let color_idx_opt = match bool_idxs @ color_idxs with
        | i :: _ -> Some i | [] -> None in
      (match color_idx_opt, int_idxs, rec_idxs with
       | Some ci, [vi], [li; ri] ->
           Some (null_name, cname, ci, vi, li, ri)
       | _ -> None)
  | _ -> None

let derive_rbtree_predicates ctx slvr type_name null_name ctor_name
    color_idx _val_idx left_idx right_idx =
  let int_sort  = Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in
  let tree_sort = get_sort type_name in

  let bh_name  = "black_height_" ^ type_name in
  let isrb_name = "is_rbtree_"   ^ type_name in

  let bh_decl   = FuncDecl.mk_rec_func_decl_s ctx bh_name  [tree_sort] int_sort  in
  let isrb_decl = FuncDecl.mk_rec_func_decl_s ctx isrb_name [tree_sort] bool_sort in

  Hashtbl.replace Logic.shape_pred_registry bh_name    bh_decl;
  Hashtbl.replace Logic.shape_pred_registry isrb_name  isrb_decl;
  Hashtbl.replace Logic.shape_pred_registry "black_height" bh_decl;
  Hashtbl.replace Logic.shape_pred_registry "is_rbtree"    isrb_decl;

  let x_expr   = Expr.mk_const_s ctx "x" tree_sort in
  let _null_rec = get_rec null_name in
  let node_rec  = get_rec ctor_name in
  let _null_ctor = get_ctor null_name in

  let color_sel = get_sel ctor_name color_idx in
  let left_sel  = get_sel ctor_name left_idx  in
  let right_sel = get_sel ctor_name right_idx in

  (* Determine how to check "is red":
     - If color field is RBool: is_red = color_field = true
     - If color field is RUserType "color": is_red = color = R constructor
       (we look for a nullary ctor named "R") *)
  let color_field_type =
    match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ type_name) with
    | _ ->
      (* Get the arg type at color_idx from global_ctor_env *)
      match Hashtbl.find_opt Logic.z3_sort_map "color" with
      | Some _ -> RUserType "color"  (* color ADT exists *)
      | None ->
        match Hashtbl.find_opt Logic.z3_sort_map "colour" with
        | Some _ -> RUserType "colour"
        | None -> RBool  (* fallback: bool-encoded color *)
  in
  let is_red_expr node_expr =
    let c = Expr.mk_app ctx color_sel [node_expr] in
    match color_field_type with
    | RBool ->
        (* true = red *)
        Boolean.mk_eq ctx c (Boolean.mk_true ctx)
    | RUserType ctype_name ->
        (* Look for "R" or "Red" constructor in the color ADT *)
        let red_ctor_name =
          let ctors = Hashtbl.find_opt Logic.z3_ctor_map "R"  in
          if ctors <> None && true then "R"
          else let ctors2 = Hashtbl.find_opt Logic.z3_ctor_map "Red" in
               if ctors2 <> None then "Red"
               else "R"  (* fallback *)
        in
        ignore ctype_name;
        (match Hashtbl.find_opt Logic.z3_recognizer_map red_ctor_name with
         | Some red_rec -> Expr.mk_app ctx red_rec [c]
         | None -> Boolean.mk_eq ctx c (Boolean.mk_true ctx))  (* fallback *)
    | _ -> Boolean.mk_eq ctx c (Boolean.mk_true ctx)
  in

  (* black_height body:
     null  → 0
     Node(c, l, _, _) → (if c=Black then 1 else 0) + black_height(l)
     (both subtrees should be equal — we use left for the definition) *)
  let bh_body =
    let l = Expr.mk_app ctx left_sel [x_expr] in
    let bh_l = Expr.mk_app ctx bh_decl [l] in
    let is_red = is_red_expr x_expr in
    let color_contrib = Boolean.mk_ite ctx is_red
      (Integer.mk_numeral_i ctx 0)
      (Integer.mk_numeral_i ctx 1) in
    Boolean.mk_ite ctx (Expr.mk_app ctx node_rec [x_expr])
      (Arithmetic.mk_add ctx [color_contrib; bh_l])
      (Integer.mk_numeral_i ctx 0)
  in

  (* We need is_bst from solver *)
  let is_bst_opt = Hashtbl.find_opt Logic.shape_pred_registry ("is_bst_" ^ type_name) in

  (* is_rbtree body:
     null  → true
     Node(c, l, v, r) →
       is_rbtree l /\ is_rbtree r
       /\ [is_bst x if available]
       /\ black_height l = black_height r        -- balanced black paths
       /\ (is_red x => NOT is_red l /\ NOT is_red r)  -- no two consecutive reds *)
  let isrb_body =
    let l = Expr.mk_app ctx left_sel  [x_expr] in
    let r = Expr.mk_app ctx right_sel [x_expr] in
    let bh_l = Expr.mk_app ctx bh_decl [l] in
    let bh_r = Expr.mk_app ctx bh_decl [r] in
    let is_red_x = is_red_expr x_expr in
    let is_red_l = Boolean.mk_and ctx [
      Expr.mk_app ctx node_rec [l]; is_red_expr l] in
    let is_red_r = Boolean.mk_and ctx [
      Expr.mk_app ctx node_rec [r]; is_red_expr r] in
    let bst_cond = match is_bst_opt with
      | Some d -> [Expr.mk_app ctx d [x_expr]]
      | None   -> [] in
    let branch = mk_and_safe ctx (
      [ Expr.mk_app ctx isrb_decl [l];
        Expr.mk_app ctx isrb_decl [r];
        Boolean.mk_eq ctx bh_l bh_r;
        Boolean.mk_implies ctx is_red_x
          (Boolean.mk_and ctx [
            Boolean.mk_not ctx is_red_l;
            Boolean.mk_not ctx is_red_r]) ]
      @ bst_cond)
    in
    Boolean.mk_ite ctx (Expr.mk_app ctx node_rec [x_expr])
      branch (Boolean.mk_true ctx)
  in

  Logic.add_rec_def ctx bh_decl   [x_expr] bh_body;
  Logic.add_rec_def ctx isrb_decl [x_expr] isrb_body;

  (* Bridge: is_rbtree t => black_height(left t) = black_height(right t) *)
  let t_bv = Quantifier.mk_bound ctx 0 tree_sort in
  let l_bv_expr = Expr.mk_app ctx left_sel  [t_bv] in
  let r_bv_expr = Expr.mk_app ctx right_sel [t_bv] in
  Z3.Solver.add slvr [
    Quantifier.mk_forall ctx [tree_sort]
      [Symbol.mk_string ctx "t"]
      (Boolean.mk_implies ctx
        (Boolean.mk_and ctx [
          Expr.mk_app ctx node_rec  [t_bv];
          Expr.mk_app ctx isrb_decl [t_bv]])
        (Boolean.mk_eq ctx
          (Expr.mk_app ctx bh_decl [l_bv_expr])
          (Expr.mk_app ctx bh_decl [r_bv_expr])))
      None [] [] None None
    |> Quantifier.expr_of_quantifier];

  log "[ShapeLib] Derived RB-tree predicates for '%s': %s, %s\n"
    type_name bh_name isrb_name

(* ================================================================== *)
(*  BRAUN TREE                                                          *)
(*  Pattern: type t = Empty | Node of t * int * t                      *)
(*  Same constructor shape as binary heap BUT different invariant:     *)
(*  size(left) = size(right) OR size(left) = size(right) + 1           *)
(*  (nearly-complete binary tree used in Braun heaps, priority queues) *)
(*                                                                      *)
(*  Derives:                                                            *)
(*    size_X    : X -> Int   (number of elements)                      *)
(*    is_braun_X : X -> Bool  (size balance invariant)                 *)
(* ================================================================== *)

(** Detect Braun tree: same shape as binary heap (one nullary, non-null
    ctors with exactly one int and two recursive fields).
    We derive BOTH is_heap (max-heap ordering) and is_braun (size balance)
    for types matching this shape — they are independent invariants. *)
let detect_braun type_name ctors =
  (* Same structural shape as binary heap *)
  detect_heap type_name ctors

let derive_braun_predicates ctx slvr type_name null_name non_null_ctors =
  let int_sort  = Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in
  let tree_sort = get_sort type_name in

  let size_name  = "size_"     ^ type_name in
  let isb_name   = "is_braun_" ^ type_name in

  let size_decl = FuncDecl.mk_rec_func_decl_s ctx size_name [tree_sort] int_sort  in
  let isb_decl  = FuncDecl.mk_rec_func_decl_s ctx isb_name  [tree_sort] bool_sort in

  Hashtbl.replace Logic.shape_pred_registry size_name  size_decl;
  Hashtbl.replace Logic.shape_pred_registry isb_name   isb_decl;
  Hashtbl.replace Logic.shape_pred_registry "size"     size_decl;
  Hashtbl.replace Logic.shape_pred_registry "is_braun" isb_decl;

  let x_expr  = Expr.mk_const_s ctx "x" tree_sort in
  let _null_rec = get_rec null_name in

  let ctor_info = List.map (fun (cname, args) ->
    let (ii, ri) = classify_fields type_name args in
    let vi = match ii with i::_ -> i
      | [] -> failwith (Printf.sprintf "[ShapeLib] No int field in '%s'" cname) in
    (cname, vi, ri, List.length args)
  ) non_null_ctors in

  (* size body:
     null         → 0
     Node(l, _, r) → size(l) + size(r) + 1 *)
  let size_body =
    List.fold_right (fun (cname, _, ri, _) acc ->
      let rec_ = get_rec cname in
      let children = List.map (fun i ->
        Expr.mk_app ctx (get_sel cname i) [x_expr]) ri in
      let child_sizes = List.map (fun c ->
        Expr.mk_app ctx size_decl [c]) children in
      let total = Arithmetic.mk_add ctx
        (Integer.mk_numeral_i ctx 1 :: child_sizes) in
      Boolean.mk_ite ctx (Expr.mk_app ctx rec_ [x_expr]) total acc
    ) ctor_info (Integer.mk_numeral_i ctx 0)
  in

  (* is_braun body:
     null          → true
     Node(l, _, r) →
       is_braun(l) /\ is_braun(r)
       /\ (size(l) = size(r) \/ size(l) = size(r) + 1) *)
  let is_braun_body =
    List.fold_right (fun (cname, _, ri, _) acc ->
      let rec_ = get_rec cname in
      match ri with
      | [li; rii] ->
          let l    = Expr.mk_app ctx (get_sel cname li)  [x_expr] in
          let r    = Expr.mk_app ctx (get_sel cname rii) [x_expr] in
          let sl   = Expr.mk_app ctx size_decl [l] in
          let sr   = Expr.mk_app ctx size_decl [r] in
          let one  = Integer.mk_numeral_i ctx 1 in
          let branch = mk_and_safe ctx [
            Expr.mk_app ctx isb_decl [l];
            Expr.mk_app ctx isb_decl [r];
            Boolean.mk_or ctx [
              Boolean.mk_eq ctx sl sr;
              Boolean.mk_eq ctx sl (Arithmetic.mk_add ctx [sr; one])
            ]
          ] in
          Boolean.mk_ite ctx (Expr.mk_app ctx rec_ [x_expr]) branch acc
      | _ -> acc
    ) ctor_info (Boolean.mk_true ctx)
  in

  Logic.add_rec_def ctx size_decl [x_expr] size_body;
  Logic.add_rec_def ctx isb_decl  [x_expr] is_braun_body;

  (* Bridge: is_braun t => |size(left t) - size(right t)| <= 1 *)
  List.iter (fun (cname, _, ri, _) ->
    match ri with
    | [li; rii] ->
        let t_bv = Quantifier.mk_bound ctx 0 tree_sort in
        let l_e  = Expr.mk_app ctx (get_sel cname li)  [t_bv] in
        let r_e  = Expr.mk_app ctx (get_sel cname rii) [t_bv] in
        let sl   = Expr.mk_app ctx size_decl [l_e] in
        let sr   = Expr.mk_app ctx size_decl [r_e] in
        let one  = Integer.mk_numeral_i ctx 1 in
        let node_rec = get_rec cname in
        Z3.Solver.add slvr [
          Quantifier.mk_forall ctx [tree_sort]
            [Symbol.mk_string ctx "t"]
            (Boolean.mk_implies ctx
              (Boolean.mk_and ctx [
                Expr.mk_app ctx node_rec [t_bv];
                Expr.mk_app ctx isb_decl [t_bv]])
              (Boolean.mk_or ctx [
                Boolean.mk_eq ctx sl sr;
                Boolean.mk_eq ctx sl (Arithmetic.mk_add ctx [sr; one])]))
            None [] [] None None
          |> Quantifier.expr_of_quantifier]
    | _ -> ()
  ) ctor_info;

  log "[ShapeLib] Derived size_%s, is_braun_%s for '%s'\n"
    type_name type_name type_name

(* ================================================================== *)
(*  Public entry point                                                  *)
(* ================================================================== *)

(* ================================================================== *)
(*  PAIR LIST                                                           *)
(*  Pattern: a list whose element sort is a pair sort                  *)
(*  e.g. "pair_int_int_list"                                           *)
(*  Derives:                                                            *)
(*    mem_pair_X : list -> int -> int -> bool                          *)
(*      mem_pair_X xs a b  <=>  Pair(a,b) ∈ xs                        *)
(* ================================================================== *)

(** Detect pair list: type_name must end in "_list" and have exactly two
    constructors (Nil, Cons), where the Cons head field sort starts with "pair_". *)
let detect_pair_list type_name =
  (* We recognise a pair list by naming convention: "pair_<s1>_<s2>_list" *)
  if String.length type_name > 5
     && String.sub type_name (String.length type_name - 5) 5 = "_list"
  then begin
    let prefix = String.sub type_name 0 (String.length type_name - 5) in
    if String.length prefix >= 5
       && String.sub prefix 0 5 = "pair_"
    then Some prefix   (* e.g. "pair_int_int" *)
    else None
  end else None

let derive_pair_list_predicates ctx slvr type_name pair_sort_name =
  let bool_sort = Boolean.mk_sort ctx in

  let list_sort = get_sort type_name in        (* e.g. pair_int_int_list *)
  let pair_sort = get_sort pair_sort_name in   (* e.g. pair_int_int *)

  (* Nil / Cons constructor names follow the naming convention set in
     register_pair_sort: <pair_sort_name>LNil, <pair_sort_name>LCons *)
  let nil_name  = pair_sort_name ^ "LNil" in
  let cons_name = pair_sort_name ^ "LCons" in
  let _nil_fd   = get_ctor nil_name in
  let cons_fd   = get_ctor cons_name in

  (* Selectors: head = f0, tail = f1 *)
  let hd_sel  = get_sel cons_name 0 in   (* pair_int_int *)
  let tl_sel  = get_sel cons_name 1 in   (* pair_int_int_list *)

  (* Pair constructor name: Pair_<s1>_<s2> — the first constructor of pair_sort *)
  let pair_ctor_name =
    match Datatype.get_constructors pair_sort with
    | [fd] -> Z3.Symbol.to_string (Z3.FuncDecl.get_name fd)
    | _ -> "Pair"
  in
  let pair_ctor = get_ctor pair_ctor_name in

  (* fst / snd selectors for the pair sort *)
  let fst_sel_name = "fst_" ^ pair_sort_name in
  let snd_sel_name = "snd_" ^ pair_sort_name in
  let fst_sel =
    try Hashtbl.find Logic.selector_registry fst_sel_name
    with Not_found -> failwith ("[ShapeLib] fst selector not found: " ^ fst_sel_name)
  in
  let snd_sel =
    try Hashtbl.find Logic.selector_registry snd_sel_name
    with Not_found -> failwith ("[ShapeLib] snd selector not found: " ^ snd_sel_name)
  in
  (* The two pair components' REAL sorts — not necessarily both Int.
     Previously hardcoded to int_sort for both, which is only correct
     for a pair_int_int_list; for any other component type (e.g.
     pair_int_tree_list, from an `(int * tree) list`-typed field) this
     declared mem_pair_<type_name> with a domain that doesn't match the
     pair's actual second component, causing a Z3 "Sort mismatch"
     crash the moment it was ever applied to a real tree-typed value —
     confirmed via data/cameleer_same_fringe.ml's `enum = (int * tree)
     list`. fst_sel/snd_sel are exactly the two selectors register_pair_sort
     built for this pair sort, so their own Z3-declared range IS each
     component's real, correct sort — no guessing needed. *)
  let a_sort = Z3.FuncDecl.get_range fst_sel in
  let b_sort = Z3.FuncDecl.get_range snd_sel in

  (* ---- mem_pair predicate ----
     mem_pair(xs, a, b) : list -> <a_sort> -> <b_sort> -> bool
     Defined as: xs = Nil => false
                 xs = Cons(p, tl) => (fst(p) = a && snd(p) = b) || mem_pair(tl, a, b) *)
  let mem_pair_name = "mem_pair_" ^ type_name in
  if not (Hashtbl.mem Logic.shape_pred_registry mem_pair_name) then begin
    let mem_pair_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx mem_pair_name
      [list_sort; a_sort; b_sort] bool_sort in
    Hashtbl.replace Logic.shape_pred_registry mem_pair_name mem_pair_decl;

    (* Build recursive body:
       xs_bv = bound var 2 (list), a_bv = bound var 1 (a_sort), b_bv = bound var 0 (b_sort) *)
    let xs_bv = Quantifier.mk_bound ctx 2 list_sort in
    let a_bv  = Quantifier.mk_bound ctx 1 a_sort  in
    let b_bv  = Quantifier.mk_bound ctx 0 b_sort  in

    let is_cons = Expr.mk_app ctx (get_rec cons_name) [xs_bv] in
    let hd_expr = Expr.mk_app ctx hd_sel [xs_bv] in
    let tl_expr = Expr.mk_app ctx tl_sel [xs_bv] in
    let fst_hd  = Expr.mk_app ctx fst_sel [hd_expr] in
    let snd_hd  = Expr.mk_app ctx snd_sel [hd_expr] in
    let head_matches = Boolean.mk_and ctx [
      Boolean.mk_eq ctx fst_hd a_bv;
      Boolean.mk_eq ctx snd_hd b_bv] in
    let rec_call = Expr.mk_app ctx mem_pair_decl [tl_expr; a_bv; b_bv] in
    let cons_case = Boolean.mk_or ctx [head_matches; rec_call] in
    let body = Boolean.mk_ite ctx is_cons cons_case (Boolean.mk_false ctx) in

    Logic.add_rec_def ctx mem_pair_decl
      [Expr.mk_const_s ctx "xs_mp" list_sort;
       Expr.mk_const_s ctx "a_mp"  a_sort;
       Expr.mk_const_s ctx "b_mp"  b_sort]
      body;

    (* Bridge axiom: mem_pair(xs, a, b) <=> Pair(a,b) ∈ xs (using mem_list if available) *)
    (* Also assert: mem_pair(xs,a,b) => mem of component — useful for reasoning *)
    let xs_bv2 = Quantifier.mk_bound ctx 2 list_sort in
    let a_bv2  = Quantifier.mk_bound ctx 1 a_sort in
    let b_bv2  = Quantifier.mk_bound ctx 0 b_sort in
    let mem_pair_call = Expr.mk_app ctx mem_pair_decl [xs_bv2; a_bv2; b_bv2] in
    let pair_expr     = Expr.mk_app ctx pair_ctor [a_bv2; b_bv2] in
    let _ = (cons_fd, pair_expr) in  (* suppress unused warnings *)

    (* Register global axiom: mem_pair(xs,a,b) implies pair exists in xs.
       We use this as a bridge for Z3 pattern matching. *)
    let mem_list_name = "mem_" ^ type_name in
    (match Hashtbl.find_opt Logic.shape_pred_registry mem_list_name with
     | Some mem_list_decl ->
         (* forall xs a b,
              mem_pair(xs,a,b) <=> mem_list(xs, Pair(a,b))
            This connects mem_pair to the standard mem_list machinery. *)
         let bidir = Quantifier.mk_forall ctx
           [list_sort; a_sort; b_sort]
           [Symbol.mk_string ctx "xs_bp"; Symbol.mk_string ctx "a_bp"; Symbol.mk_string ctx "b_bp"]
           (Boolean.mk_iff ctx mem_pair_call
             (Expr.mk_app ctx mem_list_decl [xs_bv2; pair_expr]))
           None [] [] None None
           |> Quantifier.expr_of_quantifier in
         Z3.Solver.add slvr [bidir];
         Logic.axiom_registry := bidir :: !Logic.axiom_registry
     | None -> ());

    log "[ShapeLib] Derived pair list predicates for '%s': %s\n" type_name mem_pair_name;

    (* mem_reach_<type_name> : list -> a_sort -> bool — "u is reachable
       from this pair-list", i.e. u equals some pair's first component OR
       u is a member (via that component's own mem_<type> predicate) of
       some pair's SECOND component. Only derived when the second
       component's sort is itself a registered ADT with its own mem_
       predicate (e.g. b_sort = tree for an (int*tree) list) — for a
       plain pair_int_int_list there's nothing to recurse into on the
       second side, so this would be identical to a same-component-1
       version of mem_pair and isn't needed.
       Added specifically to give data/cameleer_same_fringe.ml's
       mk_zipper/eq_enum something to state a real contract in terms of:
       previously nothing let those two mutually-recursive helpers
       express "which int values remain reachable from this zipper
       state" at all, since mem_pair_<type> only tests EXACT pair
       membership, not the union of everything reachable through the
       second component's own subtree. This is a genuinely new
       predicate, not a rename of anything existing — defined via plain
       structural recursion (no existential quantifier needed, mirroring
       how mem_list itself avoids one). *)
    (match Hashtbl.fold (fun nm sort acc ->
             match acc with Some _ -> acc
             | None -> if Z3.Sort.equal sort b_sort then Some nm else None)
           Logic.z3_sort_map None
     with
     | Some b_type_name when b_type_name <> "Int" && b_type_name <> "Bool" ->
         (match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ b_type_name) with
          | Some mem_b_decl ->
              let reach_name = "mem_reach_" ^ type_name in
              let reach_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx reach_name
                [list_sort; a_sort] bool_sort in
              Hashtbl.replace Logic.shape_pred_registry reach_name reach_decl;
              let xs_bv3 = Quantifier.mk_bound ctx 1 list_sort in
              let u_bv3  = Quantifier.mk_bound ctx 0 a_sort in
              let is_cons3 = Expr.mk_app ctx (get_rec cons_name) [xs_bv3] in
              let hd3 = Expr.mk_app ctx hd_sel [xs_bv3] in
              let tl3 = Expr.mk_app ctx tl_sel [xs_bv3] in
              let fst_hd3 = Expr.mk_app ctx fst_sel [hd3] in
              let snd_hd3 = Expr.mk_app ctx snd_sel [hd3] in
              let cons_case3 = Boolean.mk_or ctx [
                Boolean.mk_eq ctx fst_hd3 u_bv3;
                Expr.mk_app ctx mem_b_decl [snd_hd3; u_bv3];
                Expr.mk_app ctx reach_decl [tl3; u_bv3]
              ] in
              let body3 = Boolean.mk_ite ctx is_cons3 cons_case3 (Boolean.mk_false ctx) in
              Logic.add_rec_def ctx reach_decl
                [Expr.mk_const_s ctx "xs_mr" list_sort;
                 Expr.mk_const_s ctx "u_mr"  a_sort]
                body3;
              (* E-matching expansion axiom, same one-step-unfold rationale
                 as the pairing-heap E1/E2/E3 axioms above. *)
              let e_u_c  = Expr.mk_const_s ctx "mr_e_u"  a_sort in
              let e_h_c  = Expr.mk_const_s ctx "mr_e_h"  pair_sort in
              let e_t_c  = Expr.mk_const_s ctx "mr_e_t"  list_sort in
              let e_cons_term = Expr.mk_app ctx cons_fd [e_h_c; e_t_c] in
              let e_lhs = Expr.mk_app ctx reach_decl [e_cons_term; e_u_c] in
              let e_rhs = Boolean.mk_or ctx [
                Boolean.mk_eq ctx (Expr.mk_app ctx fst_sel [e_h_c]) e_u_c;
                Expr.mk_app ctx mem_b_decl [Expr.mk_app ctx snd_sel [e_h_c]; e_u_c];
                Expr.mk_app ctx reach_decl [e_t_c; e_u_c]
              ] in
              let e_pat = Quantifier.mk_pattern ctx [e_lhs] in
              let ax_e = Quantifier.mk_forall_const ctx [e_h_c; e_t_c; e_u_c]
                (Boolean.mk_iff ctx e_lhs e_rhs) None [e_pat] [] None None
                |> Quantifier.expr_of_quantifier in
              Z3.Solver.add slvr [ax_e];
              Logic.axiom_registry := ax_e :: !Logic.axiom_registry;
              log "[ShapeLib] Derived %s (reachability over pair-list '%s')\n" reach_name type_name
          | None -> ())
     | _ -> ())
  end

(* Dry-run detection: which shape families WOULD load_for_adt derive for
   this type, without actually deriving/registering anything. Mirrors
   load_for_adt's own guard+detect structure exactly (same
   Hashtbl.mem-already-registered guards, same detect_X calls) so the
   returned list always matches what a real call would attempt.

   Used by Solver.register_adt to decide, BEFORE any derivation happens,
   whether a type structurally matches multiple unrelated families at
   once (e.g. a generic 3-field binary node matching "max-heap",
   "min-heap", "BST", and "Braun tree" detection all simultaneously) —
   see register_adt's own comment for how the result is used to skip
   families the program's own specs never reference. Each returned name
   is the family's own "primary" predicate/guard name, i.e. exactly the
   string a user's @@requires/@@ensures would have to contain to
   reference that family explicitly. *)
let detect_all_family_names type_name ctors : string list =
  let found = ref [] in
  let add key = found := key :: !found in
  let braun_key = "is_braun_" ^ type_name in
  if not (Hashtbl.mem Logic.shape_pred_registry braun_key) then
    (match detect_braun type_name ctors with
     | Some _ -> add braun_key | None -> ());
  if not (Hashtbl.mem Logic.shape_pred_registry "is_heap") then
    (match detect_heap type_name ctors with
     | Some _ -> add "is_heap" | None -> ());
  if not (Hashtbl.mem Logic.shape_pred_registry "is_min_heap") then
    (match detect_heap type_name ctors with
     | Some _ -> add "is_min_heap" | None -> ());
  if not (Hashtbl.mem Logic.shape_pred_registry "is_heap") then
    (match detect_pairing_heap type_name ctors with
     | Some _ -> add "is_heap" | None -> ());
  let isht_key = "is_heap_" ^ type_name in
  if not (Hashtbl.mem Logic.shape_pred_registry isht_key) then
    (match detect_binomial_tree type_name ctors with
     | Some _ -> add isht_key | None -> ());
  let treap_key = "is_treap_" ^ type_name in
  if not (Hashtbl.mem Logic.shape_pred_registry treap_key) then
    (match detect_treap type_name ctors with
     | Some _ -> add treap_key | None -> ());
  let leftist_key = "is_leftist_" ^ type_name in
  if not (Hashtbl.mem Logic.shape_pred_registry leftist_key) then
    (match detect_leftist type_name ctors with
     | Some _ -> add leftist_key | None -> ());
  let rbtree_key = "is_rbtree_" ^ type_name in
  if not (Hashtbl.mem Logic.shape_pred_registry rbtree_key) then
    (match detect_rbtree type_name ctors with
     | Some _ -> add rbtree_key | None -> ());
  (* Pair list intentionally excluded: mem_pair_X is structural plumbing
     for (int*int) list-shaped types, not an alternative "interpretation"
     of the type competing with the others above — always derive it. *)
  !found

let load_for_adt ?(skip = []) ctx slvr type_name ctors =
  log "[ShapeLib] load_for_adt called for '%s' (%d ctors)\n"
    type_name (List.length ctors);
  let skipped key =
    if List.mem key skip then begin
      log "[ShapeLib] Skipping '%s' for '%s' — not referenced in program specs\n"
        key type_name;
      true
    end else false
  in

  (* ---- Braun tree ---- *)
  let braun_key = "is_braun_" ^ type_name in
  if not (skipped braun_key) && not (Hashtbl.mem Logic.shape_pred_registry braun_key) then
    (match detect_braun type_name ctors with
     | Some (null_name, non_null) ->
         log "[ShapeLib] Detected Braun tree ADT '%s'\n" type_name;
         (try derive_braun_predicates ctx slvr type_name null_name non_null
          with e ->
            log "[ShapeLib] Warning: Braun predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None -> ());
  if not (skipped "is_heap") && not (Hashtbl.mem Logic.shape_pred_registry "is_heap") then
    (match detect_heap type_name ctors with
     | Some (null_name, non_null) ->
         log "[ShapeLib] Detected binary heap ADT '%s'\n" type_name;
         (try derive_heap_predicates ctx slvr type_name null_name non_null
          with e ->
            log "[ShapeLib] Warning: heap predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None -> ());
  if not (skipped "is_min_heap") && not (Hashtbl.mem Logic.shape_pred_registry "is_min_heap") then
    (match detect_heap type_name ctors with
     | Some (null_name, non_null) ->
         log "[ShapeLib] Detected min-heap ADT '%s'\n" type_name;
         (try derive_min_heap_predicates ctx slvr type_name null_name non_null
          with e ->
            log "[ShapeLib] Warning: min-heap predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None -> ());

  (* ---- Pairing heap ---- *)
  if not (skipped "is_heap") && not (Hashtbl.mem Logic.shape_pred_registry "is_heap") then
    (match detect_pairing_heap type_name ctors with
     | Some (null_name, cname, ii, li) ->
         log "[ShapeLib] Detected pairing heap ADT '%s'\n" type_name;
         (try derive_pairing_heap_predicates ctx slvr type_name null_name cname ii li
          with e ->
            log "[ShapeLib] Warning: pairing heap predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None -> ());

  (* ---- Binomial heap tree ---- *)
  let isht_key = "is_heap_" ^ type_name in
  if not (skipped isht_key) && not (Hashtbl.mem Logic.shape_pred_registry isht_key) then
    (match detect_binomial_tree type_name ctors with
     | Some (cname, ii, li) ->
         log "[ShapeLib] Detected binomial heap tree ADT '%s'\n" type_name;
         (try derive_binomial_predicates ctx slvr type_name cname ii li
          with e ->
            log "[ShapeLib] Warning: binomial predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None ->
         log "[ShapeLib] detect_binomial_tree returned None for '%s'\n" type_name);

  (* ---- Treap ---- *)
  let treap_key = "is_treap_" ^ type_name in
  if not (skipped treap_key) && not (Hashtbl.mem Logic.shape_pred_registry treap_key) then
    (match detect_treap type_name ctors with
     | Some (null_name, cname, ii, ri) ->
         log "[ShapeLib] Detected treap ADT '%s'\n" type_name;
         (try derive_treap_predicates ctx slvr type_name null_name cname ii ri
          with e ->
            log "[ShapeLib] Warning: treap predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None -> ());

  (* ---- Leftist heap ---- *)
  let leftist_key = "is_leftist_" ^ type_name in
  if not (skipped leftist_key) && not (Hashtbl.mem Logic.shape_pred_registry leftist_key) then
    (match detect_leftist type_name ctors with
     | Some (null_name, non_null) ->
         log "[ShapeLib] Detected leftist heap ADT '%s'\n" type_name;
         (try derive_leftist_predicates ctx slvr type_name null_name non_null
          with e ->
            log "[ShapeLib] Warning: leftist predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None -> ());

  (* ---- Red-black tree ---- *)
  let rbtree_key = "is_rbtree_" ^ type_name in
  if not (skipped rbtree_key) && not (Hashtbl.mem Logic.shape_pred_registry rbtree_key) then
    (match detect_rbtree type_name ctors with
     | Some (null_name, cname, ci, vi, li, ri) ->
         log "[ShapeLib] Detected RB-tree ADT '%s'\n" type_name;
         (try derive_rbtree_predicates ctx slvr type_name
                null_name cname ci vi li ri
          with e ->
            log "[ShapeLib] Warning: RB-tree predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None -> ());

  (* ---- Pair list ---- *)
  let mem_pair_key = "mem_pair_" ^ type_name in
  if not (Hashtbl.mem Logic.shape_pred_registry mem_pair_key) then
    (match detect_pair_list type_name with
     | Some pair_sort_name ->
         log "[ShapeLib] Detected pair list sort '%s' (pair sort: '%s')\n"
           type_name pair_sort_name;
         (try derive_pair_list_predicates ctx slvr type_name pair_sort_name
          with e ->
            log "[ShapeLib] Warning: pair list predicates skipped for '%s': %s\n"
              type_name (Printexc.to_string e))
     | None -> ())
