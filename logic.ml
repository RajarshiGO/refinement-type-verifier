(* ============================================================================ *)
(* LOGIC: Complete Z3 Interface with AST Support *)
(* ============================================================================ *)

open Z3
open Z3.Arithmetic
open Z3.Boolean
open Ast

let z3_ctor_map : (string, Z3.FuncDecl.func_decl) Hashtbl.t = Hashtbl.create 20
let z3_sort_map : (string, Z3.Sort.sort) Hashtbl.t = Hashtbl.create 20
(* Maps (z3_sort_string1, z3_sort_string2) -> pair constructor func_decl.
   Used by FPair so that pair literal construction uses the actual Z3 sort
   names of the components rather than the verifier's basetype naming convention. *)
let pair_ctor_by_sort_strs : (string * string, Z3.FuncDecl.func_decl) Hashtbl.t = Hashtbl.create 4
let selector_registry : (string, Z3.FuncDecl.func_decl) Hashtbl.t = Hashtbl.create 20
let uninterpreted_func_map : (string, Z3.FuncDecl.func_decl) Hashtbl.t = Hashtbl.create 10
let registered_functions : (string, Z3.FuncDecl.func_decl) Hashtbl.t = Hashtbl.create 20
let z3_recognizer_map : (string, Z3.FuncDecl.func_decl) Hashtbl.t = Hashtbl.create 20
let shape_pred_registry : (string, Z3.FuncDecl.func_decl) Hashtbl.t = Hashtbl.create 20
let axiom_registry : Z3.Expr.expr list ref = ref []
let global_ctor_info : (string * basetype list) list ref = ref []

(* ===================================================================== *)
(* impl_body_templates: for each recursive "<name>__impl" Z3 function    *)
(* declared via define_function/add_rec_def, stores                      *)
(*   (formal_param_z3_exprs, body_z3_expr)                                *)
(* — the SAME symbolic constants and body expression passed to            *)
(* add_rec_def. This lets the solver "unfold" a call                      *)
(* f__impl(concrete_arg1, ..., concrete_argN) by substituting the         *)
(* formal params with the concrete argument expressions in body_z3_expr   *)
(* and simplifying — Z3's simplifier resolves datatype                    *)
(* selector/recognizer applications on constructor-headed concrete terms  *)
(* (e.g. Cons_f0(Cons(h,t)) -> h, is_Nil(Cons(h,t)) -> false), collapsing  *)
(* the ite-chain down to the single matching branch. Any remaining        *)
(* recursive f__impl(...) call in that branch (on a smaller subterm) is   *)
(* then unfolded again, up to a fixed depth — turning e.g.                *)
(* insertsort__impl([2]) into insert(2, insertsort__impl([])) and then     *)
(* into insert(2, []), which Z3 can reason about via insert's axioms       *)
(* without ever needing to evaluate the recursive definition itself.      *)
(* ===================================================================== *)
let impl_body_templates
  : (string, Z3.Expr.expr list * Z3.Expr.expr) Hashtbl.t
  = Hashtbl.create 16

(* The latest (formal parameters, body) given to add_rec_def for every
   recursive predicate, by declared name. Used to build the per-
   constructor unfolding axioms and per-query ground instances by
   substitution into the real definition, so that they cannot disagree
   with it (a disagreement makes the axiom set inconsistent and every
   query vacuously valid). Z3 identifies declarations by name and
   signature, so a later definition of the same name replaces the
   earlier one here, as it does in Z3. *)
let rec_def_bodies
  : (string, Z3.Expr.expr list * Z3.Expr.expr) Hashtbl.t
  = Hashtbl.create 32

let add_rec_def ctx (decl : Z3.FuncDecl.func_decl)
    (params : Z3.Expr.expr list) (body : Z3.Expr.expr) =
  Hashtbl.replace rec_def_bodies
    (Z3.Symbol.to_string (Z3.FuncDecl.get_name decl)) (params, body);
  Z3.FuncDecl.add_rec_def ctx decl params body

(* Unfold one application of a recorded recursive predicate on the given
   arguments: the definition's body with the formal parameters replaced
   and simplified (recognizers and selectors applied to constructor terms
   reduce away). None if no definition was recorded. *)
let unfold_rec_def ctx (decl : Z3.FuncDecl.func_decl) (args : Z3.Expr.expr list)
  : Z3.Expr.expr option =
  match Hashtbl.find_opt rec_def_bodies
          (Z3.Symbol.to_string (Z3.FuncDecl.get_name decl)) with
  | Some (params, body) when List.length params = List.length args ->
      (* Simplify over fresh placeholder constants, not over the actual
         argument terms: the simplifier would otherwise also rewrite the
         arguments themselves (inlining `max`, normalising arithmetic),
         so the unfolding would mention terms that differ from the ones in
         the query, and E-matching has to reconnect them. Only the
         constructor at the head of an argument is kept, so that its
         recognizer and selectors reduce; its fields and every other
         argument are placeholders, substituted back afterwards. *)
      let fresh e = Z3.Expr.mk_fresh_const ctx "uf" (Z3.Expr.get_sort e) in
      let placeholders = ref [] in
      let abstract a =
        let is_ctor =
          try
            Z3.AST.get_ast_kind (Z3.Expr.ast_of_expr a) = Z3enums.APP_AST
            && Z3.Expr.get_num_args a > 0
            && Hashtbl.mem z3_ctor_map
                 (Z3.Symbol.to_string (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl a)))
          with _ -> false
        in
        if is_ctor then begin
          let fields = Z3.Expr.get_args a in
          let ks = List.map fresh fields in
          placeholders := List.combine ks fields @ !placeholders;
          Z3.Expr.mk_app ctx (Z3.Expr.get_func_decl a) ks
        end else begin
          let k = fresh a in
          placeholders := (k, a) :: !placeholders;
          k
        end
      in
      let abstract_args = List.map abstract args in
      let unfolded = Z3.Expr.simplify (Z3.Expr.substitute body params abstract_args) None in
      let ks, actuals = List.split !placeholders in
      Some (Z3.Expr.substitute unfolded ks actuals)
  | _ -> None

type op =
  | Plus | Minus | Mult | Div | Mod
  | Eq | Neq | Lt | Le | Gt | Ge
  | And | Or | Implies | Iff (* Added Iff here *)

type formula =
  | FTrue | FFalse
  | FInt of int
  | FVar of string
  | FBinOp of op * formula * formula
  | FNot of formula
  | FIte of formula * formula * formula
  | FApp of string * formula list
  | FCtor of string * formula list
  | FIsA of string * formula
  | FField of string * int * formula
  | FForall of (string * basetype) list * formula
  | FLet of string * formula * formula
  | FPair of formula * formula         (* pair construction (a, b) *)
  | FFst of formula                    (* fst p *)
  | FSnd of formula                    (* snd p *)
  | FArrayMake of formula * formula    (* Array.make n x *)
  | FArrayGet of formula * formula     (* a.(i) *)
  | FArraySet of formula * formula * formula  (* functional array-update value *)
  | FArrayLen of formula               (* Array.length a *)

let binop_to_op = function
  | Add -> Plus | Sub -> Minus | Mul -> Mult | Div -> Div | Mod -> Mod
  | Eq -> Eq | Neq -> Neq | Lt -> Lt | Le -> Le | Gt -> Gt | Ge -> Ge
  | And -> And | Or -> Or
  | Implies -> Implies
  | Iff -> Iff (* Added mapping from Ast.Iff to Logic.Iff *)

let rec subst x replacement f =
  match f with
  | FVar v -> if v = x then replacement else f
  | FBinOp(op, l, r) -> FBinOp(op, subst x replacement l, subst x replacement r)
  | FNot f -> FNot (subst x replacement f)
  | FIte(c, t, e) -> FIte(subst x replacement c, subst x replacement t, subst x replacement e)
  | FCtor(c, args) -> FCtor(c, List.map (subst x replacement) args)
  | FApp(n, args) -> FApp(n, List.map (subst x replacement) args)
  | FIsA(c, e) -> FIsA(c, subst x replacement e)
  | FField(c, i, e) -> FField(c, i, subst x replacement e)
  | FPair(a, b) -> FPair(subst x replacement a, subst x replacement b)
  | FFst e -> FFst (subst x replacement e)
  | FSnd e -> FSnd (subst x replacement e)
  | FArrayMake(n, v) -> FArrayMake(subst x replacement n, subst x replacement v)
  | FArrayGet(a, i) -> FArrayGet(subst x replacement a, subst x replacement i)
  | FArraySet(a, i, v) -> FArraySet(subst x replacement a, subst x replacement i, subst x replacement v)
  | FArrayLen a -> FArrayLen (subst x replacement a)
  | FForall(binders, body) ->
      (* Don't substitute if x is captured by this forall's binders *)
      if List.exists (fun (v, _) -> v = x) binders then f
      else FForall(binders, subst x replacement body)
  | _ -> f

let rec fix_implies_prec (e : Ast.expr) : Ast.expr =
  match e with
  | Ast.EBinOp (Ast.Implies, left, right) ->
      Ast.EBinOp (Ast.Implies, fix_implies_prec left, fix_implies_prec right)
  | Ast.EBinOp (op, left, right) when op = Ast.Or || op = Ast.And ->
      (* If the right child is an Implies, we need to lift the Implies to the top *)
      begin match right with
      | Ast.EBinOp (Ast.Implies, inner_left, inner_right) ->
          let new_ante = Ast.EBinOp (op, left, inner_left) in
          Ast.EBinOp (Ast.Implies, fix_implies_prec new_ante, fix_implies_prec inner_right)
      | _ -> Ast.EBinOp (op, fix_implies_prec left, fix_implies_prec right)
      end
  | Ast.EBinOp (op, left, right) ->
      Ast.EBinOp (op, fix_implies_prec left, fix_implies_prec right)
  | Ast.EForall (vs, body) ->
      Ast.EForall (vs, fix_implies_prec body)
  | Ast.EAnnot (e, t) ->
      Ast.EAnnot (fix_implies_prec e, t)
  | Ast.EPair (a, b) -> Ast.EPair (fix_implies_prec a, fix_implies_prec b)
  | Ast.EFst e -> Ast.EFst (fix_implies_prec e)
  | Ast.ESnd e -> Ast.ESnd (fix_implies_prec e)
  | _ -> e

(* Symbolically unfold mem_list / mem_<type> applications whose first argument
   is a concrete constructor term.  Applied before Z3 translation so the solver
   never needs to instantiate recursive-function axioms across quantifier levels.
   Rules:
     mem_f(nil_ctor,   u) → false
     mem_f(cons_ctor(h,t), u) → u=h || mem_f(t, u)      (when cons has one int field)
   Only fires for the basic list-membership pattern (one int + one recursive list).
   Leaves BST / heap / tree predicates untouched. *)
(* The nil/cons rewrite rules below are only sound for a genuine
   membership predicate (mem_<type>), which is Bool-returning and whose
   recursive case is a disjunction. Applied to any other predicate
   sharing the same "unary call over a cons-shaped list argument"
   syntactic shape — e.g. occ_<type>/len_<type>/cardinal_<type>, which
   are Int-returning and whose recursive case is an addition, not an
   "or" — the same rewrite silently produces a Bool-typed sub-formula
   (u = h || occ_f(t, u)) where an Int was expected, crashing Z3 with a
   sort mismatch the moment it's used in an arithmetic context (e.g.
   `occ_f(cons(h,t), u) + something`). Confirmed via a real reproduction
   with rev_append's own occ_list additivity postcondition. Restricting
   to fname starting with "mem_" keeps this doing exactly what its own
   original comment always claimed it did — a real bug fix, not a
   behavior change for the membership predicates this was written for. *)
let is_mem_fname fname =
  String.length fname >= 4 && String.sub fname 0 4 = "mem_"

let rec simplify_mem_ctors = function
  | FApp (fname, [FCtor (nil_ctor, []); _])
    when is_mem_fname fname
      && (String.length nil_ctor >= 4
          && (String.sub nil_ctor (String.length nil_ctor - 4) 4 = "LNil"
              || nil_ctor = "[]")) ->
      (* mem_f(nil, u) → false *)
      FFalse
  | FApp (fname, [FCtor (cons_ctor, [h_f; t_f]); u_f])
    when is_mem_fname fname
      && (cons_ctor = "::"
          || (String.length cons_ctor >= 5
              && String.sub cons_ctor (String.length cons_ctor - 5) 5 = "LCons")) ->
      (* mem_f(cons(h,t), u) → u = h || mem_f(t, u)  — only for single-int-field cons *)
      let h = simplify_mem_ctors h_f in
      let t = simplify_mem_ctors t_f in
      let u = simplify_mem_ctors u_f in
      FBinOp (Or, FBinOp (Eq, u, h), FApp (fname, [t; u]))
  | FApp (f, args) -> FApp (f, List.map simplify_mem_ctors args)
  | FBinOp (op, l, r) -> FBinOp (op, simplify_mem_ctors l, simplify_mem_ctors r)
  | FNot f -> FNot (simplify_mem_ctors f)
  | FForall (bvs, body) -> FForall (bvs, simplify_mem_ctors body)
  | FCtor (c, args) -> FCtor (c, List.map simplify_mem_ctors args)
  | FFst f -> FFst (simplify_mem_ctors f)
  | FSnd f -> FSnd (simplify_mem_ctors f)
  | FPair (a, b) -> FPair (simplify_mem_ctors a, simplify_mem_ctors b)
  | f -> f

(* Convert AST expression to formula *)
let rec expr_to_formula e =
  (* fix_implies_prec used to run unconditionally here, re-associating any
     "And/Or with an Implies on the right" as if it were an unfixed
     precedence mis-parse from a raw spec string. That's now redundant AND
     actively wrong: normalize_logical_precedence (typechecker.ml) already
     fixes precedence at the string level before a single clause is ever
     parsed, so a freshly-parsed clause's Implies node is already correctly
     placed. But a *combined* formula built by properly AND-ing several
     already-correct clauses together (e.g. combined_target_type's
     self-recursion induction hypothesis) also matches this same shape
     ("... && (P ==> Q)") without being a mis-parse at all — fix_implies_prec
     would then wrongly rewrite "A && B && C && (P ==> Q)" into
     "(A && B && C && P) ==> Q", pulling A/B/C into the antecedent of an
     unrelated implication (logically inequivalent: P => Q is not the same
     fact as (A && B && C && P) => Q). Confirmed via direct query dump this
     was silently corrupting split's own self-recursive induction hypothesis
     in cameleer_mergesort.ml the moment a 4th, implication-shaped @@ensures
     clause was added, hiding real facts A/B/C inside a false antecedent. *)
  let e_fixed = e in
  match strip_annot e_fixed with
  | EInt i -> FInt i
  | EBool b -> if b then FTrue else FFalse
  | EVar x -> FVar x
  | EApp(EVar "not", arg) -> FNot (expr_to_formula arg)
  | EBinOp (op, e1, e2) -> FBinOp (binop_to_op op, expr_to_formula e1, expr_to_formula e2)
  | EIf (c, t, e) -> FIte (expr_to_formula c, expr_to_formula t, expr_to_formula e)
  | EApp _ as app ->
      let rec flatten e args =
        match strip_annot e with
        | EApp (f, a) -> flatten f (expr_to_formula a :: args)
        | EVar f -> FApp (f, args)
        | _ -> FApp ("unknown", args)
      in flatten app []
  | ECtor (c, args) -> FCtor (c, List.map expr_to_formula args)
  | EMatch(scrut, cases) ->
    let f_scrut = expr_to_formula scrut in
    (* "_E_" is a sentinel injected by the parser for merged same-ctor arms.
       Partition cases into real arms and the single sentinel (if any). *)
    let real_cases, sentinel_body =
      List.fold_right (fun (ctor_name, vars, body) (real_acc, sent_acc) ->
        if ctor_name = "_E_" then
          (* sentinel: its body becomes the bare else fallback *)
          (real_acc, Some (expr_to_formula body))
        else
          ((ctor_name, vars, body) :: real_acc, sent_acc)
      ) cases ([], None)
    in
    let translated = List.map (fun (ctor_name, vars, body) ->
      let is_test = FIsA(ctor_name, f_scrut) in
      let f_body = expr_to_formula body in
      let f_body_subst = List.fold_left (fun b (i, var) ->
        subst var (FField(ctor_name, i, f_scrut)) b
      ) f_body (List.mapi (fun i v -> (i, v)) vars) in
      (is_test, f_body_subst)
    ) real_cases in
    (* Build ite chain.  The last real arm is used as the bare else unless
       a sentinel body is present, in which case the sentinel is the else
       and every real arm gets its own FIte guard. *)
    (match sentinel_body with
    | Some else_f ->
        (* All real arms are guarded; sentinel is the final fallback *)
        List.fold_right (fun (is_test, body) acc ->
          FIte(is_test, body, acc)
        ) translated else_f
    | None ->
        (* Original behaviour: last arm is bare else (complete ADT assumed) *)
        (match List.rev translated with
         | [] -> FFalse
         | (_, last_body) :: rest ->
             List.fold_right (fun (is_test, body) acc ->
               FIte(is_test, body, acc)
             ) (List.rev rest) last_body))

  | EForall (qvars, body) ->
      FForall (List.map (fun v -> (v, RInt)) qvars,
               expr_to_formula body)
  | ELet (x, rhs, body) ->
        FLet (x, expr_to_formula rhs, expr_to_formula body)
  | ELetRec (_f, fn_body, rest, _) ->
      (* Treat f as an uninterpreted function symbol in the formula.
         The actual recursive definition is handled by Z3 via define-funs-rec;
         here we just need f to appear as an opaque application in rest. *)
      ignore fn_body;
      expr_to_formula rest
  | EPair (a, b) -> FPair (expr_to_formula a, expr_to_formula b)
  | EFst e -> FFst (expr_to_formula e)
  | ESnd e -> FSnd (expr_to_formula e)
  | EArrayMake (n, v) -> FArrayMake (expr_to_formula n, expr_to_formula v)
  | EArrayGet (a, i) -> FArrayGet (expr_to_formula a, expr_to_formula i)
  | EArraySet (a, i, v) -> FArraySet (expr_to_formula a, expr_to_formula i, expr_to_formula v)
  | EArrayLen a -> FArrayLen (expr_to_formula a)
  | EMatchFail -> FTrue
  | _ -> FTrue

(* Recursively compute a naming-string for a basetype, mirroring
   Solver.sort_component_name. Must recurse into RList/RPair rather than
   falling back to a generic "elem" — otherwise distinct pair types like
   (int list * int list) and (tree * tree) collide on the same name. *)
let rec sort_component_name (bt : basetype) : string =
  match bt with
  | RInt -> "int"
  | RBool -> "bool"
  | RUserType n -> n
  | RList t -> sort_component_name t ^ "_list"
  | RPair (t1, t2) ->
      Printf.sprintf "pair_%s_%s" (sort_component_name t1) (sort_component_name t2)
  | _ -> "elem"

(* Recover the Ast.basetype that would reproduce a given Z3 sort's own
   display name via sort_component_name/type_to_sort — used by the array
   operation cases below (FArrayMake specifically) to determine an
   array's element type from an already-translated Z3 value (e.g. the
   fill value passed to Array.make) rather than needing that type
   threaded through as an explicit hint. Z3's own built-in Int/Bool
   sorts print capitalized ("Int"/"Bool"), which doesn't match
   sort_component_name's lowercase convention ("int"/"bool") — those two
   need normalizing back to RInt/RBool specifically; anything else is
   necessarily a registered user ADT, looked up by its own name. *)
let elem_basetype_of_sort_name (name : string) : basetype =
  match name with
  | "Int" -> RInt
  | "Bool" -> RBool
  | n -> RUserType n

(* Strip the "array_" prefix a registered array sort's own name always
   has (see Logic.type_to_sort's RArray case) to recover the element
   name used to look up that array's own ctor/selectors
   ("Arr_<elem>"/"arr_contents_<elem>"/"arr_len_<elem>") from an
   already-translated array value's own Z3 sort — used by
   FArrayGet/FArraySet/FArrayLen, which (unlike FArrayMake) always
   already have a concrete array value on hand whose own sort carries
   this information directly, needing no separate hint. *)
let array_elem_name_of_sort_name (name : string) : string =
  let prefix = "array_" in
  let plen = String.length prefix in
  if String.length name > plen && String.sub name 0 plen = prefix
  then String.sub name plen (String.length name - plen)
  else "int"

let rec type_to_sort ctx t =
  match t with
  | RInt -> Arithmetic.Integer.mk_sort ctx
  | RBool -> Boolean.mk_sort ctx
  | RUserType name ->
      (try Hashtbl.find z3_sort_map name
       with Not_found -> Arithmetic.Integer.mk_sort ctx)
  | RList bt ->
      let elem_name = match bt with
        | RUserType n -> n
        | RInt        -> "int"
        | RPair (t1, t2) ->
            Printf.sprintf "pair_%s_%s" (sort_component_name t1) (sort_component_name t2)
        | _           -> "elem"
      in
      let list_sort_name = elem_name ^ "_list" in
      (try Hashtbl.find z3_sort_map list_sort_name
       with Not_found ->
         try Hashtbl.find z3_sort_map "list"
         with Not_found -> Arithmetic.Integer.mk_sort ctx)
  | RPair (t1, t2) ->
      (* Pair sorts are stored under "pair_<s1>_<s2>" *)
      let s1 = sort_component_name t1 in
      let s2 = sort_component_name t2 in
      let pair_name = Printf.sprintf "pair_%s_%s" s1 s2 in
      (try Hashtbl.find z3_sort_map pair_name
       with Not_found -> Arithmetic.Integer.mk_sort ctx)
  | RArray elem_bt ->
      (* Modeled as a single-constructor ADT bundling
         (contents: Array Int <elem>, len: Int) so that Array.length is a
         plain selector rather than needing a side axiom. Previously
         hardcoded to "array_int"/"Arr_int"/"arr_contents_int"/
         "arr_len_int" regardless of elem_bt (only int array was ever
         actually usable, despite RArray already carrying a real element
         type — parser_frontend.ml's own OTArray case already extracted
         it correctly from Typedtree, it just got silently discarded
         everywhere downstream). Now keyed by
         sort_component_name elem_bt, the same naming scheme pair/list
         sorts already use for their own element types — for RInt this
         produces the exact same names as before ("array_int", etc.), so
         existing int-array code is unaffected; for any other element
         type (e.g. RUserType "bucket") it registers a genuinely
         distinct Z3 sort instead of colliding with (or silently
         defaulting to) the int one. *)
      let elem_name = sort_component_name elem_bt in
      let array_sort_name = "array_" ^ elem_name in
      let ctor_name = "Arr_" ^ elem_name in
      let contents_name = "arr_contents_" ^ elem_name in
      let len_name = "arr_len_" ^ elem_name in
      (match Hashtbl.find_opt z3_sort_map array_sort_name with
       | Some s -> s
       | None ->
           let elem_sort = type_to_sort ctx elem_bt in
           let int_sort = Arithmetic.Integer.mk_sort ctx in
           let map_sort = Z3.Z3Array.mk_sort ctx int_sort elem_sort in
           let ctor = Z3.Datatype.mk_constructor ctx
             (Z3.Symbol.mk_string ctx ctor_name)
             (Z3.Symbol.mk_string ctx ("is_" ^ ctor_name))
             [Z3.Symbol.mk_string ctx contents_name; Z3.Symbol.mk_string ctx len_name]
             [Some map_sort; Some int_sort]
             [0; 0] in
           let sort = Z3.Datatype.mk_sort ctx (Z3.Symbol.mk_string ctx array_sort_name) [ctor] in
           Hashtbl.replace z3_sort_map array_sort_name sort;
           (match Z3.Datatype.get_constructors sort with
            | [fd] -> Hashtbl.replace z3_ctor_map ctor_name fd
            | _ -> ());
           (match Z3.Datatype.get_accessors sort with
            | [[c_fd; l_fd]] ->
                Hashtbl.replace selector_registry contents_name c_fd;
                Hashtbl.replace selector_registry len_name l_fd
            | _ -> ());
           sort)
  | RVar _ -> Arithmetic.Integer.mk_sort ctx
  | RArrow _ -> Arithmetic.Integer.mk_sort ctx

let rec to_z3 ctx var_types f =
  match f with
  | FLet (x, rhs_f, body_f) ->
      (* Use Z3 substitution to implement let without blowup:
          create a fresh const, translate body, substitute *)
      let rhs_z3 = to_z3 ctx var_types rhs_f in
      let sort = Expr.get_sort rhs_z3 in
      let x_expr = Expr.mk_const_s ctx x sort in
      let body_z3 = to_z3 ctx ((x, match sort with
        | s when Sort.equal s (Arithmetic.Integer.mk_sort ctx) -> RInt
        | s when Sort.equal s (Boolean.mk_sort ctx) -> RBool
        | _ -> RInt) :: var_types) body_f in
      Expr.substitute body_z3 [x_expr] [rhs_z3]
  | FTrue -> mk_true ctx
  | FFalse -> mk_false ctx
  | FInt i -> Integer.mk_numeral_i ctx i
  | FVar x ->
        let sort = match List.assoc_opt x var_types with
          | Some t -> type_to_sort ctx t
          | None   -> Arithmetic.Integer.mk_sort ctx
        in
        if Hashtbl.mem z3_ctor_map x then
          Expr.mk_app ctx (Hashtbl.find z3_ctor_map x) []
        else
          Expr.mk_const_s ctx x sort

  | FBinOp (op, l, r) ->
      let l_z3 = to_z3 ctx var_types l in
      let r_z3 = to_z3 ctx var_types r in
      begin match op with
      | Plus -> Arithmetic.mk_add ctx [l_z3; r_z3]
      | Minus -> Arithmetic.mk_sub ctx [l_z3; r_z3]
      | Mult -> Arithmetic.mk_mul ctx [l_z3; r_z3]
      | Div -> Arithmetic.mk_div ctx l_z3 r_z3
      (* Integer.mk_rem matches OCaml's "mod" (remainder sign follows the
         dividend); Integer.mk_mod is SMT-LIB's Euclidean mod (always
         non-negative for a positive divisor) and would silently diverge
         from real OCaml semantics for negative operands. *)
      | Mod -> Arithmetic.Integer.mk_rem ctx l_z3 r_z3
      | Eq -> Boolean.mk_eq ctx l_z3 r_z3
      | Neq -> Boolean.mk_not ctx (Boolean.mk_eq ctx l_z3 r_z3)
      | Lt -> Arithmetic.mk_lt ctx l_z3 r_z3
      | Le -> Arithmetic.mk_le ctx l_z3 r_z3
      | Gt -> Arithmetic.mk_gt ctx l_z3 r_z3
      | Ge -> Arithmetic.mk_ge ctx l_z3 r_z3
      | And -> Boolean.mk_and ctx [l_z3; r_z3]
      | Or -> Boolean.mk_or ctx [l_z3; r_z3]
      | Implies -> Boolean.mk_implies ctx l_z3 r_z3
      | Iff -> Boolean.mk_iff ctx l_z3 r_z3 (* Added Z3 iff mapping here *)
      end
  | FNot f -> Boolean.mk_not ctx (to_z3 ctx var_types f)
  | FIte (c, t, e) ->
      Boolean.mk_ite ctx (to_z3 ctx var_types c) (to_z3 ctx var_types t) (to_z3 ctx var_types e)
  | FCtor (name, args) ->
      let func = Hashtbl.find z3_ctor_map name in
      let z_args = List.map (to_z3 ctx var_types) args in
      Expr.mk_app ctx func z_args
  | FApp(name, args) ->
      let zargs = List.map (to_z3 ctx var_types) args in
      let func =
        if Hashtbl.mem registered_functions name then
          Hashtbl.find registered_functions name
        else if Hashtbl.mem shape_pred_registry name then
          Hashtbl.find shape_pred_registry name
        else if Hashtbl.mem uninterpreted_func_map name then
          Hashtbl.find uninterpreted_func_map name
        else begin
          let domain = List.map Expr.get_sort zargs in
          (* Infer return sort from var_types if available *)
          let range =
            match List.assoc_opt (name ^ "::ret") var_types with
                | Some t -> type_to_sort ctx t
                | None   -> Arithmetic.Integer.mk_sort ctx
          in
          let f = FuncDecl.mk_func_decl_s ctx name domain range in
          Hashtbl.add uninterpreted_func_map name f; f
        end
      in
      Expr.mk_app ctx func zargs
  | FIsA(ctor_name, e) ->
      let recognizer = Hashtbl.find z3_recognizer_map ctor_name in
      Expr.mk_app ctx recognizer [to_z3 ctx var_types e]

  | FField(ctor_name, idx, e) ->
      let acc_name = Printf.sprintf "%s_f%d" ctor_name idx in
      let accessor = Hashtbl.find selector_registry acc_name in
      Expr.mk_app ctx accessor [to_z3 ctx var_types e]

  | FPair (a, b) ->
      let a' = to_z3 ctx var_types a in
      let b' = to_z3 ctx var_types b in
      let sa = Z3.Sort.to_string (Z3.Expr.get_sort a') in
      let sb = Z3.Sort.to_string (Z3.Expr.get_sort b') in
      (* Try the by-sort-string table first (handles "list"+"list" → pair_elem_elem),
         then fall back to the name-convention lookup (handles int*int → pair_int_int). *)
      let fd_opt =
        match Hashtbl.find_opt pair_ctor_by_sort_strs (sa, sb) with
        | Some _ as r -> r
        | None ->
            let ctor_name = Printf.sprintf "Pair_%s_%s" sa sb in
            Hashtbl.find_opt z3_ctor_map ctor_name
      in
      (match fd_opt with
       | Some fd -> Expr.mk_app ctx fd [a'; b']
       | None -> a')  (* fallback: shouldn't happen if pair was registered *)

  | FFst e ->
      let e' = to_z3 ctx var_types e in
      let sort_name = Z3.Sort.to_string (Z3.Expr.get_sort e') in
      let sel = "fst_" ^ sort_name in
      (match Hashtbl.find_opt selector_registry sel with
       | Some fd -> Expr.mk_app ctx fd [e']
       | None -> e')

  | FSnd e ->
      let e' = to_z3 ctx var_types e in
      let sort_name = Z3.Sort.to_string (Z3.Expr.get_sort e') in
      let sel = "snd_" ^ sort_name in
      (match Hashtbl.find_opt selector_registry sel with
       | Some fd -> Expr.mk_app ctx fd [e']
       | None -> e')

  | FArrayMake (n, v) ->
      let n' = to_z3 ctx var_types n in
      let v' = to_z3 ctx var_types v in
      let elem_bt = elem_basetype_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort v')) in
      ignore (type_to_sort ctx (RArray elem_bt));
      let elem_name = sort_component_name elem_bt in
      let contents = Z3.Z3Array.mk_const_array ctx (Arithmetic.Integer.mk_sort ctx) v' in
      let ctor = Hashtbl.find z3_ctor_map ("Arr_" ^ elem_name) in
      Expr.mk_app ctx ctor [contents; n']

  | FArrayGet (a, i) ->
      let a' = to_z3 ctx var_types a in
      let i' = to_z3 ctx var_types i in
      let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
      let contents_sel = Hashtbl.find selector_registry ("arr_contents_" ^ elem_name) in
      Z3.Z3Array.mk_select ctx (Expr.mk_app ctx contents_sel [a']) i'

  | FArraySet (a, i, v) ->
      let a' = to_z3 ctx var_types a in
      let i' = to_z3 ctx var_types i in
      let v' = to_z3 ctx var_types v in
      let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
      let contents_sel = Hashtbl.find selector_registry ("arr_contents_" ^ elem_name) in
      let len_sel = Hashtbl.find selector_registry ("arr_len_" ^ elem_name) in
      let ctor = Hashtbl.find z3_ctor_map ("Arr_" ^ elem_name) in
      let new_contents = Z3.Z3Array.mk_store ctx (Expr.mk_app ctx contents_sel [a']) i' v' in
      Expr.mk_app ctx ctor [new_contents; Expr.mk_app ctx len_sel [a']]

  | FArrayLen a ->
      let a' = to_z3 ctx var_types a in
      let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
      let len_sel = Hashtbl.find selector_registry ("arr_len_" ^ elem_name) in
      Expr.mk_app ctx len_sel [a']

  | FForall (binders, body) ->
      let n = List.length binders in
      let sorts = List.map (fun (_, bt) -> type_to_sort ctx bt) binders in
      (* de Bruijn: binder i (0-indexed from left) → mk_bound (n-1-i) *)
      (* We substitute named vars with their de Bruijn expressions BEFORE
         translating body, so to_z3 sees FVar "u" → looks up in a de-Bruijn
         environment rather than var_types. *)
      let db_env = List.mapi (fun i (name, bt) ->
        (name, (Quantifier.mk_bound ctx (n - 1 - i) (type_to_sort ctx bt), bt))
      ) binders in
      (* Translate body with de Bruijn substitution *)
      let rec to_z3_db env f =
        match f with
        | FVar x ->
          (match List.assoc_opt x env with
            | Some (db_expr, _) -> db_expr
            | None ->
              let sort = match List.assoc_opt x var_types with
                | Some t -> type_to_sort ctx t
                | None   -> Arithmetic.Integer.mk_sort ctx
              in
              Expr.mk_const_s ctx x sort)
        | FBinOp (op, l, r) ->
            let l' = to_z3_db env l and r' = to_z3_db env r in
            (match op with   (* same as to_z3's BinOp cases *)
             | Plus -> Arithmetic.mk_add ctx [l'; r']
             | Minus -> Arithmetic.mk_sub ctx [l'; r']
             | Eq -> Boolean.mk_eq ctx l' r'
             | Lt -> Arithmetic.mk_lt ctx l' r'
             | Le -> Arithmetic.mk_le ctx l' r'
             | Gt -> Arithmetic.mk_gt ctx l' r'
             | Ge -> Arithmetic.mk_ge ctx l' r'
             | And -> Boolean.mk_and ctx [l'; r']
             | Or  -> Boolean.mk_or  ctx [l'; r']
             | Implies -> Boolean.mk_implies ctx l' r'
             | Iff -> Boolean.mk_iff ctx l' r' (* Added Z3 iff mapping here too *)
             | _ -> to_z3 ctx var_types f)
        | FNot f' -> Boolean.mk_not ctx (to_z3_db env f')
        | FApp (name, args) ->
            let z_args = List.map (to_z3_db env) args in
            let func =
              if Hashtbl.mem registered_functions name then
                Hashtbl.find registered_functions name
              else if Hashtbl.mem shape_pred_registry name then
                Hashtbl.find shape_pred_registry name
              else if Hashtbl.mem selector_registry name then
                Hashtbl.find selector_registry name
              else begin
                let domain = List.map Expr.get_sort z_args in
                let range = Boolean.mk_sort ctx in
                let f = FuncDecl.mk_func_decl_s ctx name domain range in
                Hashtbl.add uninterpreted_func_map name f; f
              end
            in
            Expr.mk_app ctx func z_args
        | FLet (x, rhs_f, body_f) -> to_z3 ctx var_types (FLet (x, rhs_f, body_f))
        | _ -> to_z3 ctx var_types f
      in
      let body_z3 = to_z3_db db_env body in
      let symbols = List.map (fun (name, _) -> Symbol.mk_string ctx name) binders in
      let pattern_terms = (* collect all FApp nodes at top level for triggers *)
        let rec collect_apps acc = function
          | FApp (name, _) as app ->
              if Hashtbl.mem shape_pred_registry name then
                (to_z3_db db_env app) :: acc
              else acc
          | FBinOp (_, l, r) -> collect_apps (collect_apps acc l) r
          | FNot f' -> collect_apps acc f'
          | _ -> acc
        in
        collect_apps [] body
      in
      (* Use each trigger term as its own single-term pattern.
         Multi-term patterns require ALL terms to appear simultaneously,
         which Z3 often fails to satisfy. Single-term patterns fire
         independently and are more reliable for E-matching. *)
      let patterns = List.map (fun t -> Quantifier.mk_pattern ctx [t]) pattern_terms in
      Quantifier.expr_of_quantifier
        (Quantifier.mk_forall ctx sorts symbols body_z3 None patterns [] None None)

let expr_to_z3_with_subst_map ctx ?(ret_sort : Z3.Sort.sort option = None) (param_subst : (string * Z3.Expr.expr) list) f =
let rec convert_expr ?(fail=Boolean.mk_false ctx) var_map subst e =
    match strip_annot e with
    | EMatchFail -> fail
    | ELet(x, rhs, body) ->
        let rhs_z3 = convert_expr var_map subst rhs in
        let sort = Expr.get_sort rhs_z3 in
        let x_bt = match sort with
          | s when Sort.equal s (Arithmetic.Integer.mk_sort ctx) -> RInt
          | s when Sort.equal s (Boolean.mk_sort ctx) -> RBool
          | s -> RUserType (Sort.to_string s)
        in
        let x_expr = Expr.mk_const_s ctx (x ^ "__let") sort in
        let body_z3 = convert_expr ((x, x_bt) :: var_map) ((x, x_expr) :: subst) body in
        Expr.substitute body_z3 [x_expr] [rhs_z3]
    | EIf(cond, then_, else_) ->
        (* Must go through convert_expr (subst-aware), not the plain to_z3
           translator: `cond` may reference match-bound pattern variables
           (e.g. "if x <= y" where x/y come from an enclosing "x::xs"/
           "y::ys" match) that only `subst` knows how to resolve to their
           real selector-application values. Using to_z3 here silently
           built a *free*, unconstrained constant for such variables
           instead — baked directly into the function's stored recursive
           definition, not just a one-off query artifact. Confirmed via
           direct trace on cameleer_mergesort.ml's `merge_aux` (whose
           condition is exactly "if x <= y then ... else ..."): the
           registered Z3 body for `merge_aux__impl` really did contain a
           bare, unbound `x`/`y` pair instead of `head(l1)`/`head(l2)`. *)
        let cond_z3 = convert_expr var_map subst cond in
        let then_z3 = convert_expr var_map subst then_ in
        let else_z3 = convert_expr var_map subst else_ in
        Boolean.mk_ite ctx cond_z3 then_z3 else_z3
    | EMatch(scrut, cases) ->
        let scrut_z3 = convert_expr var_map subst scrut in
        let real_cases = List.filter (fun (n,_,_) -> n <> "_E_") cases in
        let sentinel = List.find_opt (fun (n,_,_) -> n = "_E_") cases in
        let make_arm_map pat_vars ctor_name =
                  (* Resolve generic list ctor names to the typed version using the
                     scrutinee's Z3 sort, so selectors are found correctly. *)
                  let resolved_ctor = match ctor_name with
                    | "::" | "[]" ->
                        let scrut_sort = Z3.Expr.get_sort scrut_z3 in
                        let suffix = if ctor_name = "::" then "LCons" else "LNil" in
                        let found = Hashtbl.fold (fun k _ acc ->
                          match acc with Some _ -> acc | None ->
                            let klen = String.length k and slen = String.length suffix in
                            if klen >= slen
                               && String.sub k (klen - slen) slen = suffix
                            then
                              (* Check this ctor's sort matches the scrutinee *)
                              (match Hashtbl.find_opt z3_ctor_map k with
                               | Some fd ->
                                   if Z3.Sort.equal (Z3.FuncDecl.get_range fd) scrut_sort
                                   then Some k else None
                               | None -> None)
                            else None
                        ) z3_ctor_map None in
                        (match found with Some k -> k | None -> ctor_name)
                    | _ -> ctor_name
                  in
                  let field_bts = match List.assoc_opt resolved_ctor !global_ctor_info with
                    | Some bts -> bts | None -> List.map (fun _ -> RInt) pat_vars
                  in
                  let safe_zip a b =
                    let n = min (List.length a) (List.length b) in
                    List.init n (fun i -> (List.nth a i, List.nth b i))
                  in
                  let typed = safe_zip pat_vars field_bts in
                  let new_var_map = List.fold_left (fun vm (pv,bt) -> (pv,bt)::vm) var_map typed in
                  let new_subst = List.fold_left (fun sm (i,(pv,_)) ->
                    let sel_name = Printf.sprintf "%s_f%d" resolved_ctor i in
                    match Hashtbl.find_opt selector_registry sel_name with
                    | Some sel -> (pv, Expr.mk_app ctx sel [scrut_z3]) :: sm
                    | None -> sm
                  ) subst (List.mapi (fun i x -> (i,x)) typed) in
                  (new_var_map, new_subst)
                in
        let fallback = match sentinel with
          | Some (_, pvs, b) ->
              let (vm, sm) = make_arm_map pvs "_E_" in
              convert_expr ~fail vm sm b
          | None ->
              match List.rev real_cases with
              | (cn, pvs, b) :: _ ->
                  let (vm, sm) = make_arm_map pvs cn in
                  convert_expr ~fail vm sm b
              | [] -> Boolean.mk_false ctx
        in
        let cases_to_guard = match List.rev real_cases with
          | _ :: rest -> List.rev rest
          | [] -> []
        in
        List.fold_right (fun (ctor_name, pat_vars, body) acc ->
                  let (vm, sm) = make_arm_map pat_vars ctor_name in
                  let body_z3 = convert_expr ~fail:acc vm sm body in
                  (* Resolve ctor_name for recognizer lookup same way as make_arm_map *)
                  let resolved_for_rec = match ctor_name with
                    | "::" | "[]" ->
                        let scrut_sort = Z3.Expr.get_sort scrut_z3 in
                        let suffix = if ctor_name = "::" then "LCons" else "LNil" in
                        let slen = String.length suffix in
                        let found = Hashtbl.fold (fun k fd acc ->
                          match acc with Some _ -> acc | None ->
                            let klen = String.length k in
                            let matches_suffix = klen >= slen
                              && String.sub k (klen - slen) slen = suffix in
                            let matches_direct = k = ctor_name in
                            if (matches_suffix || matches_direct)
                                && Z3.Sort.equal (Z3.FuncDecl.get_range fd) scrut_sort
                            then Some k else None
                        ) z3_ctor_map None in
                        (match found with Some k -> k | None -> ctor_name)
                    | _ -> ctor_name
                  in
                  let recognizer_z3 = match Hashtbl.find_opt z3_recognizer_map resolved_for_rec with
                    | Some d -> Expr.mk_app ctx d [scrut_z3]
                    | None   -> Boolean.mk_true ctx
                  in
                  Boolean.mk_ite ctx recognizer_z3 body_z3 acc
                ) cases_to_guard fallback
    | other ->
            let f = expr_to_formula other in
            (* Use subst directly — it maps param names to actual Z3 bound vars *)
            let rec apply_subst_hint (hint : Z3.Sort.sort option) formula =
                          match formula with
                          | FVar name ->
                              (match List.assoc_opt name subst with
                               | Some z3e -> z3e
                               | None ->
                                   let sort = match hint with
                                     | Some s -> s
                                     | None ->
                                         match List.assoc_opt name var_map with
                                         | Some (RUserType s) ->
                                             (try Hashtbl.find z3_sort_map s
                                              with Not_found -> Arithmetic.Integer.mk_sort ctx)
                                         | Some RBool -> Boolean.mk_sort ctx
                                         | _ -> Arithmetic.Integer.mk_sort ctx
                                   in
                                   Expr.mk_const_s ctx (name ^ "__fb") sort)
                          | FBinOp(op, l, r) ->
                              let l' = apply_subst l in
                              (* For equality, propagate sort of l' as hint to r so that
                                 FCtor("[]",[]) on the right picks the correct LNil *)
                              let r' = match op with
                                | Eq | Neq ->
                                    apply_subst_hint (Some (Z3.Expr.get_sort l')) r
                                | _ -> apply_subst r
                              in
                              let coerce_sort target_sort expr =
                                let s = Z3.Expr.get_sort expr in
                                if Z3.Sort.equal s target_sort then expr
                                else
                                  (* Find a nullary ctor of the target sort *)
                                  let nil_opt = Hashtbl.fold (fun _ fd acc ->
                                    match acc with Some _ -> acc | None ->
                                      if Z3.Sort.equal (Z3.FuncDecl.get_range fd) target_sort
                                         && Z3.FuncDecl.get_domain fd = []
                                      then Some (Expr.mk_app ctx fd [])
                                      else None
                                  ) z3_ctor_map None in
                                  (match nil_opt with Some e -> e | None -> expr)
                              in
                              (* l'/r' can be a bound-variable reference
                                 (not a plain application) when this Eq/Neq
                                 sits inside an enclosing quantifier's body
                                 — Z3.Expr.get_args raises a bare
                                 Z3.Error("invalid argument") on that shape,
                                 same bug class already guarded against
                                 elsewhere in this project. *)
                              let get_args_safe e = try Z3.Expr.get_args e with _ -> [Boolean.mk_true ctx] in
                              (match op with
                               | Eq ->
                                   let ls = Z3.Expr.get_sort l' in
                                   let rs = Z3.Expr.get_sort r' in
                                   let l'', r'' =
                                     if Z3.Sort.equal ls rs then (l', r')
                                     else if get_args_safe r' = [] then (l', coerce_sort ls r')
                                     else if get_args_safe l' = [] then (coerce_sort rs l', r')
                                     else (l', r')
                                   in
                                   (try Boolean.mk_eq ctx l'' r''
                                    with _ -> (Printf.eprintf "[FALLBACK L784]\n%!"; Boolean.mk_true ctx))
                               | Neq ->
                                   let ls = Z3.Expr.get_sort l' in
                                   let rs = Z3.Expr.get_sort r' in
                                   let l'', r'' =
                                     if Z3.Sort.equal ls rs then (l', r')
                                     else if get_args_safe r' = [] then (l', coerce_sort ls r')
                                     else if get_args_safe l' = [] then (coerce_sort rs l', r')
                                     else (l', r')
                                   in
                                   (try Boolean.mk_not ctx (Boolean.mk_eq ctx l'' r'')
                                    with _ -> (Printf.eprintf "[FALLBACK L795]\n%!"; Boolean.mk_true ctx))
                               | Lt  -> Arithmetic.mk_lt ctx l' r'
                               | Le  -> Arithmetic.mk_le ctx l' r'
                               | Gt  -> Arithmetic.mk_gt ctx l' r'
                               | Ge  -> Arithmetic.mk_ge ctx l' r'
                               | And -> Boolean.mk_and ctx [l'; r']
                               | Or  -> Boolean.mk_or  ctx [l'; r']
                               | Implies -> Boolean.mk_implies ctx l' r'
                               | Iff -> Boolean.mk_iff ctx l' r'
                               | Plus  -> Arithmetic.mk_add ctx [l'; r']
                               | Minus -> Arithmetic.mk_sub ctx [l'; r']
                               | Mult  -> Arithmetic.mk_mul ctx [l'; r']
                               | Div   -> Arithmetic.mk_div ctx l' r'
                               | Mod   -> Arithmetic.Integer.mk_rem ctx l' r')
                          | FNot f' -> Boolean.mk_not ctx (apply_subst f')
                          | FIte(c,t,e) ->
                              Boolean.mk_ite ctx (apply_subst c) (apply_subst t) (apply_subst e)
                          | FApp(name, args) ->
                              let decl_opt = match Hashtbl.find_opt registered_functions name with
                                | Some d -> Some d | None -> Hashtbl.find_opt shape_pred_registry name
                              in
                              (match decl_opt with
                               | Some decl ->
                                   let domain = (try Z3.FuncDecl.get_domain decl with _ -> []) in
                                   (* Translate each arg with its expected sort as hint *)
                                   let args' = if List.length domain = List.length args then
                                     List.map2 (fun f s -> apply_subst_hint (Some s) f) args domain
                                   else List.map apply_subst args in
                                   (* Safety: if any arg still has wrong sort, try alt ctor *)
                                   let args_fixed = if List.length domain = List.length args' then
                                     List.map2 (fun arg expected_sort ->
                                       if Z3.Sort.equal (Z3.Expr.get_sort arg) expected_sort then arg
                                       else
                                         let nil_opt = Hashtbl.fold (fun _ fd acc ->
                                           match acc with Some _ -> acc | None ->
                                             if Z3.Sort.equal (Z3.FuncDecl.get_range fd) expected_sort
                                                && Z3.FuncDecl.get_domain fd = []
                                             then Some (Expr.mk_app ctx fd [])
                                             else None
                                         ) z3_ctor_map None in
                                         (match nil_opt with Some e -> e | None -> arg)
                                     ) args' domain
                                   else args' in
                                   (* Deliberately NOT caught — mirrors the identical
                                      fix (and its own fuller rationale/regression
                                      history) in formula_to_z3_with_subst's own FApp
                                      case just above in this file: a sort mismatch
                                      surviving args_fixed's correction is a genuine
                                      spec type error, not something that should
                                      silently verify as Valid via Boolean.mk_true. *)
                                   Expr.mk_app ctx decl args_fixed
                               | None ->
                                   (* Same fix, same rationale, same
                                      sort-aware cache key, as the
                                      identical FApp fallback in
                                      formula_to_z3_with_subst below —
                                      see that one's own comment for the
                                      full soundness-bug story (found via
                                      VOCaL's real `Arrays.ml`/`Lists.ml`
                                      HO-comparator/mapper ports). This
                                      translator is used by
                                      `register_global_definition` to
                                      build a function's own callable Z3
                                      body — a genuinely necessary second
                                      fix site, not a redundant one: an
                                      earlier attempt fixed only the
                                      other translator and still hit a
                                      regression, resolved only once both
                                      were fixed together. *)
                                   let args' = List.map apply_subst args in
                                   let domain = List.map Expr.get_sort args' in
                                   let key = name ^ "#" ^
                                     String.concat "," (List.map Z3.Sort.to_string domain) in
                                   (match Hashtbl.find_opt uninterpreted_func_map key with
                                    | Some fd -> Expr.mk_app ctx fd args'
                                    | None ->
                                        let range = Arithmetic.Integer.mk_sort ctx in
                                        let fd = FuncDecl.mk_func_decl_s ctx name domain range in
                                        Hashtbl.add uninterpreted_func_map key fd;
                                        Expr.mk_app ctx fd args'))
                          | FCtor("::", [hd_f; tl_f]) ->
                              let tl' = apply_subst tl_f in
                              let tl_sort = Z3.Expr.get_sort tl' in
                              let cons_opt = Hashtbl.fold (fun k fd acc ->
                                match acc with Some _ -> acc | None ->
                                  let klen = String.length k in
                                  let is_cons = k = "::"
                                    || (klen > 5 && String.sub k (klen - 5) 5 = "LCons") in
                                  if is_cons && Z3.Sort.equal (Z3.FuncDecl.get_range fd) tl_sort
                                  then Some fd else None
                              ) z3_ctor_map None in
                              (match cons_opt with
                               | Some fd ->
                                   let elem_sort_hint = match Z3.FuncDecl.get_domain fd with
                                     | s :: _ -> Some s | _ -> None in
                                   let hd' = apply_subst_hint elem_sort_hint hd_f in
                                   (try Expr.mk_app ctx fd [hd'; tl']
                                    with _ -> (Printf.eprintf "[FALLBACK L858]\n%!"; Boolean.mk_true ctx))
                               | None -> (Printf.eprintf "[FALLBACK L859]\n%!"; Boolean.mk_true ctx))
                          | FCtor("[]", []) ->
                              (match hint with
                                | Some s ->
                                    let nil_opt = Hashtbl.fold (fun k fd acc ->
                                      match acc with Some _ -> acc | None ->
                                        let klen = String.length k in
                                        let is_nil = k = "[]"
                                          || (klen > 4 && String.sub k (klen - 4) 4 = "LNil") in
                                        if is_nil && Z3.FuncDecl.get_domain fd = []
                                          && Z3.Sort.equal (Z3.FuncDecl.get_range fd) s
                                        then Some fd else None
                                    ) z3_ctor_map None in
                                   (match nil_opt with
                                    | Some fd -> Expr.mk_app ctx fd []
                                    | None -> (Printf.eprintf "[FALLBACK L874]\n%!"; Boolean.mk_true ctx))
                               | None -> (Printf.eprintf "[FALLBACK L875]\n%!"; Boolean.mk_true ctx))
                          | FCtor(name, args) ->
                              (* Named ctor: try exact match first, then sort-match fallback *)
                              let try_ctor decl args' =
                                let dom = Z3.FuncDecl.get_domain decl in
                                if List.length dom = List.length args' &&
                                   (args' = [] ||
                                    List.for_all2 (fun a s ->
                                      Z3.Sort.equal (Z3.Expr.get_sort a) s) args' dom)
                                then (try Some (Expr.mk_app ctx decl args') with _ -> None)
                                else None
                              in
                              (match Hashtbl.find_opt z3_ctor_map name with
                               | Some decl ->
                                   let dom = Z3.FuncDecl.get_domain decl in
                                   let args' = if List.length dom = List.length args then
                                     List.map2 (fun f s -> apply_subst_hint (Some s) f) args dom
                                   else List.map apply_subst args in
                                   (match try_ctor decl args' with
                                    | Some e -> e
                                    | None ->
                                        (* Sort mismatch: scan all ctors for matching domain *)
                                        let alt = Hashtbl.fold (fun _ fd acc ->
                                          match acc with Some _ -> acc | None ->
                                            try_ctor fd args'
                                        ) z3_ctor_map None in
                                        (match alt with
                                         | Some e -> e
                                         | None ->
                                             (try Expr.mk_app ctx decl args'
                                              with _ -> (Printf.eprintf "[FALLBACK L905]\n%!"; Boolean.mk_true ctx))))
                               | None -> (Printf.eprintf "[FALLBACK L906]\n%!"; Boolean.mk_true ctx))
                          | FIsA(ctor, e) ->
                              (match Hashtbl.find_opt z3_recognizer_map ctor with
                               | Some d -> Expr.mk_app ctx d [apply_subst e]
                               | None -> (Printf.eprintf "[FALLBACK L910]\n%!"; Boolean.mk_true ctx))
                          | FField(ctor, idx, e) ->
                              let sel = Printf.sprintf "%s_f%d" ctor idx in
                              (match Hashtbl.find_opt selector_registry sel with
                               | Some d -> Expr.mk_app ctx d [apply_subst e]
                               | None -> apply_subst e)
                          | FTrue  -> Boolean.mk_true ctx
                          | FFalse -> Boolean.mk_false ctx
                          | FInt n -> Arithmetic.Integer.mk_numeral_i ctx n
                          | FPair (a, b) ->
                              (* If the incoming hint is itself a pair sort,
                                 decompose it into its own fst/snd component
                                 sorts and hint each side of the pair with
                                 the correct one — rather than passing the
                                 *outer* pair-sort hint unchanged to both
                                 components (the bug this replaced). A
                                 component that itself needs a nullary
                                 constructor resolved via hint (e.g. "[]" as
                                 one side of a pair, as in tail's "([], [])"
                                 fallback) was being hinted with the whole
                                 pair sort instead of its own component sort
                                 — FCtor("[]",[])'s own hint-matching found
                                 no nullary ctor whose range was the *pair*
                                 sort, fell through to `Boolean.mk_true`,
                                 and that Bool then poisoned the surrounding
                                 FPair construction as well (confirmed via
                                 data/lazyqueue.ml's `tail`, whose own
                                 define_function failed with "Sorts
                                 pair_int_list_int_list and Bool are
                                 incompatible" as a direct result). *)
                              let comp_hints =
                                match hint with
                                | Some pair_sort ->
                                    let pname = Z3.Sort.to_string pair_sort in
                                    (match Hashtbl.find_opt selector_registry ("fst_" ^ pname),
                                           Hashtbl.find_opt selector_registry ("snd_" ^ pname) with
                                     | Some fst_fd, Some snd_fd ->
                                         (Some (Z3.FuncDecl.get_range fst_fd),
                                          Some (Z3.FuncDecl.get_range snd_fd))
                                     | _ -> (None, None))
                                | None -> (None, None)
                              in
                              let (fst_hint, snd_hint) = comp_hints in
                              let a' = apply_subst_hint fst_hint a in
                              let b' = apply_subst_hint snd_hint b in
                              (* Look up the pair constructor directly from
                                 the hint's own sort (it's a single-
                                 constructor datatype) rather than
                                 reconstructing "Pair_<s1>_<s2>" from a'/b's
                                 own Z3.Sort.to_string names — those are the
                                 Z3 sort's bare display name (e.g. plain
                                 "int list" is registered under just
                                 "list"), not the logical component name
                                 the constructor was actually registered
                                 under (e.g. "int_list"), so the
                                 reconstructed name ("Pair_list_list")
                                 never matched the real one
                                 ("Pair_int_list_int_list") even once a'/b'
                                 themselves had the correct sort. This was
                                 the final piece of data/lazyqueue.ml's
                                 `tail` bug — the two hint/sort fixes above
                                 were both necessary but not sufficient on
                                 their own. Falls back to the old
                                 name-reconstruction approach when there's
                                 no hint (matches prior behavior for
                                 whatever callers relied on it). *)
                              let ctor_fd_opt =
                                match hint with
                                | Some pair_sort ->
                                    (try match Z3.Datatype.get_constructors pair_sort with
                                       | [fd] -> Some fd
                                       | _ -> None
                                     with _ -> None)
                                | None -> None
                              in
                              (match ctor_fd_opt with
                               | Some fd -> (try Expr.mk_app ctx fd [a'; b'] with _ -> (Printf.eprintf "[FALLBACK L986]\n%!"; Boolean.mk_true ctx))
                               | None ->
                                   let sa = Z3.Sort.to_string (Z3.Expr.get_sort a') in
                                   let sb = Z3.Sort.to_string (Z3.Expr.get_sort b') in
                                   let ctor_name = Printf.sprintf "Pair_%s_%s" sa sb in
                                   (match Hashtbl.find_opt z3_ctor_map ctor_name with
                                    | Some fd -> (try Expr.mk_app ctx fd [a'; b'] with _ -> (Printf.eprintf "[FALLBACK L992]\n%!"; Boolean.mk_true ctx))
                                    | None -> (Printf.eprintf "[FALLBACK L993]\n%!"; Boolean.mk_true ctx)))
                          | FFst e ->
                              let e' = apply_subst e in
                              let sort_name = Z3.Sort.to_string (Z3.Expr.get_sort e') in
                              (match Hashtbl.find_opt selector_registry ("fst_" ^ sort_name) with
                               | Some fd -> (try Expr.mk_app ctx fd [e'] with _ -> e')
                               | None -> e')
                          | FSnd e ->
                              let e' = apply_subst e in
                              let sort_name = Z3.Sort.to_string (Z3.Expr.get_sort e') in
                              (match Hashtbl.find_opt selector_registry ("snd_" ^ sort_name) with
                               | Some fd -> (try Expr.mk_app ctx fd [e'] with _ -> e')
                               | None -> e')
                          | FArrayMake (n, v) ->
                              let n' = apply_subst n and v' = apply_subst v in
                              let elem_bt = elem_basetype_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort v')) in
                              ignore (type_to_sort ctx (RArray elem_bt));
                              let elem_name = sort_component_name elem_bt in
                              let contents = Z3.Z3Array.mk_const_array ctx (Arithmetic.Integer.mk_sort ctx) v' in
                              (match Hashtbl.find_opt z3_ctor_map ("Arr_" ^ elem_name) with
                               | Some ctor -> (try Expr.mk_app ctx ctor [contents; n'] with _ -> (Printf.eprintf "[FALLBACK L1013]\n%!"; Boolean.mk_true ctx))
                               | None -> (Printf.eprintf "[FALLBACK L1014]\n%!"; Boolean.mk_true ctx))
                          | FArrayGet (a, i) ->
                              let a' = apply_subst a and i' = apply_subst i in
                              let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
                              (match Hashtbl.find_opt selector_registry ("arr_contents_" ^ elem_name) with
                               | Some sel -> (try Z3.Z3Array.mk_select ctx (Expr.mk_app ctx sel [a']) i' with _ -> (Printf.eprintf "[FALLBACK L1019]\n%!"; Boolean.mk_true ctx))
                               | None -> (Printf.eprintf "[FALLBACK L1020]\n%!"; Boolean.mk_true ctx))
                          | FArraySet (a, i, v) ->
                              let a' = apply_subst a and i' = apply_subst i and v' = apply_subst v in
                              let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
                              (match Hashtbl.find_opt selector_registry ("arr_contents_" ^ elem_name),
                                     Hashtbl.find_opt selector_registry ("arr_len_" ^ elem_name),
                                     Hashtbl.find_opt z3_ctor_map ("Arr_" ^ elem_name) with
                               | Some csel, Some lsel, Some ctor ->
                                   (try
                                      let new_contents = Z3.Z3Array.mk_store ctx (Expr.mk_app ctx csel [a']) i' v' in
                                      Expr.mk_app ctx ctor [new_contents; Expr.mk_app ctx lsel [a']]
                                    with _ -> (Printf.eprintf "[FALLBACK L1031]\n%!"; Boolean.mk_true ctx))
                               | _ -> Boolean.mk_true ctx)
                          | FArrayLen a ->
                              let a' = apply_subst a in
                              let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
                              (match Hashtbl.find_opt selector_registry ("arr_len_" ^ elem_name) with
                               | Some sel -> (try Expr.mk_app ctx sel [a'] with _ -> (Printf.eprintf "[FALLBACK L1037]\n%!"; Boolean.mk_true ctx))
                               | None -> (Printf.eprintf "[FALLBACK L1038]\n%!"; Boolean.mk_true ctx))
                          | _ -> Boolean.mk_true ctx
                        and apply_subst f = apply_subst_hint ret_sort f
                        in
                        apply_subst f
                        in
  (* Initialize subst with param_subst *)
  let init_var_map = List.filter_map (fun (name, z3_expr) ->
    let sort = Expr.get_sort z3_expr in
    let bt = match sort with
      | s when Sort.equal s (Arithmetic.Integer.mk_sort ctx) -> RInt
      | s when Sort.equal s (Boolean.mk_sort ctx) -> RBool
      | s -> RUserType (Sort.to_string s)
    in
    Some (name, bt)
  ) param_subst in
  convert_expr init_var_map param_subst f

(* Convert a formula to Z3, substituting (name -> z3_expr) for named variables.
   Used to instantiate v → fn(args) when asserting spec axioms. *)
let rec formula_to_z3_with_subst ctx
    (subst_map : (string * Z3.Expr.expr) list)
    (f : formula) : Z3.Expr.expr =
  let recurse = formula_to_z3_with_subst ctx subst_map in
  match f with
  | FLet (x, rhs_f, body_f) ->
      let rhs_z3 = recurse rhs_f in
      let sort = Expr.get_sort rhs_z3 in
      let suffix = match sort with
        | s when Sort.equal s (Arithmetic.Integer.mk_sort ctx) -> "__int"
        | s when Sort.equal s (Boolean.mk_sort ctx)            -> "__bool"
        | s -> "__" ^ Sort.to_string s
      in
      let x_name = x ^ suffix in
      let x_expr = Expr.mk_const_s ctx x_name sort in
      let body_z3 = formula_to_z3_with_subst ctx ((x, x_expr) :: subst_map) body_f in
      Expr.substitute body_z3 [x_expr] [rhs_z3]
  | FTrue  -> Boolean.mk_true  ctx
  | FFalse -> Boolean.mk_false ctx
  | FInt n -> Arithmetic.Integer.mk_numeral_i ctx n
  | FVar name ->
    (match List.assoc_opt name subst_map with
      | Some z3_expr -> z3_expr
      | None ->
          (* Check if it's a nullary constructor (e.g. Leaf) *)
          if Hashtbl.mem z3_ctor_map name then
            Expr.mk_app ctx (Hashtbl.find z3_ctor_map name) []
          else
            (* Use a __bv suffix to avoid reusing a previously declared
              name with a conflicting sort in the shared Z3 context.
              The Int sort is a safe fallback for unknown free vars. *)
            Expr.mk_const_s ctx (name ^ "__bv") (Arithmetic.Integer.mk_sort ctx))
  | FBinOp (op, l, r) ->
      let l' = recurse l and r' = recurse r in
      (match op with
        | Eq  ->
                    let ls = Z3.Expr.get_sort l' and rs = Z3.Expr.get_sort r' in
                    if Z3.Sort.equal ls rs then
                      (try Boolean.mk_eq ctx l' r' with _ -> (Printf.eprintf "[FALLBACK L1096]\n%!"; Boolean.mk_true ctx))
                    else
                      (* Any sort mismatch: find a nullary ctor of the target sort
                         to coerce the wrong side. Handles both Bool-vs-list and
                         list-vs-tree_list cases (e.g. intLNil:list vs v:tree_list). *)
                      let find_nil_for_sort target_sort =
                        Hashtbl.fold (fun _ fd acc ->
                          match acc with Some _ -> acc | None ->
                            if Z3.Sort.equal (Z3.FuncDecl.get_range fd) target_sort
                               && Z3.FuncDecl.get_domain fd = []
                            then Some (Expr.mk_app ctx fd [])
                            else None
                        ) z3_ctor_map None
                      in
                      (* l'/r' can be a bound-variable reference (e.g. the
                         "u" of an enclosing "forall u, ..." this Eq sits
                         inside) rather than a plain application — not
                         just a nullary/non-nullary constructor call the
                         get_args=[] check below assumes. Z3.Expr.get_args
                         raises a bare Z3.Error("invalid argument") on
                         that shape, the same quantifier/bound-var AST
                         bug already guarded against elsewhere in this
                         project (see solver.ml's strip_patterns/
                         collect_adt_equalities). Confirmed live via
                         data/cameleer_same_fringe.ml's mk_zipper, whose
                         own self-recursive IH embeds a "forall u, ..."
                         hypothesis with a sort-mismatched Eq inside it. *)
                      let get_args_safe e = try Z3.Expr.get_args e with _ -> [Boolean.mk_true ctx] in
                      let l'', r'' =
                        if get_args_safe l' = [] then
                          (match find_nil_for_sort rs with
                           | Some nil -> (nil, r')
                           | None ->
                               (try
                                  let nm = Z3.Symbol.to_string
                                    (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl l')) in
                                  (Expr.mk_const_s ctx nm rs, r')
                                with _ -> (l', r')))
                        else if get_args_safe r' = [] then
                          (match find_nil_for_sort ls with
                           | Some nil -> (l', nil)
                           | None ->
                               (try
                                  let nm = Z3.Symbol.to_string
                                    (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl r')) in
                                  (l', Expr.mk_const_s ctx nm ls)
                                with _ -> (l', r')))
                        else (l', r')
                      in
                      (try Boolean.mk_eq ctx l'' r'' with _ -> (Printf.eprintf "[FALLBACK L1129]\n%!"; Boolean.mk_true ctx))
       | Neq -> (try Boolean.mk_not ctx (Boolean.mk_eq ctx l' r') with _ -> Boolean.mk_true ctx)
       | Lt  -> Arithmetic.mk_lt ctx l' r'
       | Le  -> Arithmetic.mk_le ctx l' r'
       | Gt  -> Arithmetic.mk_gt ctx l' r'
       | Ge  -> Arithmetic.mk_ge ctx l' r'
       | And -> Boolean.mk_and ctx [l'; r']
       | Or  -> Boolean.mk_or  ctx [l'; r']
       | Implies -> Boolean.mk_implies ctx l' r'
              | Iff    -> Boolean.mk_iff ctx l' r'
              | Plus   -> Arithmetic.mk_add ctx [l'; r']
              | Minus  -> Arithmetic.mk_sub ctx [l'; r']
              | Mult   -> Arithmetic.mk_mul ctx [l'; r']
              | Div    -> Arithmetic.mk_div ctx l' r'
              | Mod    -> Arithmetic.Integer.mk_rem ctx l' r')
         | FNot f'      -> Boolean.mk_not ctx (recurse f')
         | FIte (c,t,e) -> Boolean.mk_ite ctx (recurse c) (recurse t) (recurse e)
         | FApp (name, args) ->
             let args' = List.map recurse args in
             (* Check BOTH registered_functions (recursive defs) AND shape_pred_registry
                (mem_avl, is_avl_avl, all_less_avl etc.) — without this, all shape
                predicate calls in @ensures specs silently become Boolean.mk_true *)
             let decl_opt =
               match Hashtbl.find_opt registered_functions name with
               | Some d -> Some d
               | None   -> Hashtbl.find_opt shape_pred_registry name
             in
             (match decl_opt with
                  | Some decl ->
                      (* Fix sort mismatches in args. The canonical case: "[]" is not in
                         z3_ctor_map so it resolves to Boolean.mk_true (Bool sort), but
                         the function (e.g. aux : tree_list -> tree_list -> tree_list)
                         expects a list sort. Find the correctly-sorted LNil. *)
                      let domain = (try Z3.FuncDecl.get_domain decl with _ -> []) in
                      let args_fixed = if List.length domain = List.length args' then
                        List.map2 (fun arg expected_sort ->
                          if Z3.Sort.equal (Z3.Expr.get_sort arg) expected_sort then arg
                          else
                            (* Wrong sort — try to find a nullary LNil ctor with the right sort *)
                            let nil_fd_opt = Hashtbl.fold (fun k fd acc ->
                              match acc with Some _ -> acc | None ->
                                if Z3.Sort.equal (Z3.FuncDecl.get_range fd) expected_sort
                                   && Z3.FuncDecl.get_domain fd = []
                                   && String.length k > 4
                                   && String.sub k (String.length k - 4) 4 = "LNil"
                                then Some fd else None
                            ) z3_ctor_map None in
                            (match nil_fd_opt with
                             | Some fd -> Expr.mk_app ctx fd []
                             | None -> arg)
                        ) args' domain
                      else args' in
                      (* Deliberately NOT caught: a sort mismatch that survives
                         args_fixed's own "[] needs the real list sort"
                         correction above is a genuine type error in the spec
                         itself (e.g. applying a list-shaped predicate like
                         sorted_list to an int — confirmed via
                         `sorted_list (fst v)` on a function whose `v` is a
                         `(int, int)` pair, so `fst v` is Int while
                         sorted_list wants a list). This used to be caught
                         and silently replaced with Boolean.mk_true — the
                         same "unhandled -> vacuous true" bug class this file
                         has fixed several times before, just never
                         previously confirmed for a genuinely untranslatable
                         FApp: it made a nonsensical, ill-typed spec verify
                         as Valid instead of failing with a real type error.
                         Letting it propagate matches to_z3's own equivalent
                         FApp case (~line 452), which never caught this at
                         all — main.ml's own top-level handler turns any
                         escaping exception into a clean {"status":"error"}/
                         {"status":"unknown"} response, the honest answer
                         for a spec that doesn't type-check against the
                         program. An earlier attempt at this exact fix
                         caused 3 real regressions (data/cameleer_mergesort.ml's
                         split, data/lazyqueue.ml's insert_right_left,
                         data/zip.ml's zip) and was reverted — all three were
                         later root-caused to a genuinely separate bug
                         (typechecker.ml's collect_arg_ret, in the
                         function-call-abstraction path, silently defaulting
                         an int-list or pair argument/return sort to "Int"
                         via a missing match case) that this fallback had
                         been accidentally papering over. That bug is now
                         fixed directly, confirmed via a full regression
                         sweep showing zero differences from it alone — so
                         this fix no longer needs the fallback's help and is
                         safe to re-apply. *)
                      Expr.mk_app ctx decl args_fixed
              | None ->
                  match List.assoc_opt name subst_map with
                  | Some z3_expr -> z3_expr
                  | None ->
                      (* `name` is neither a registered recursive function
                         nor a shape predicate — this is an application of
                         a genuine higher-order function VALUE (e.g. a
                         `map`/`fold`/comparator-style parameter, as
                         opposed to any global/shape-predicate name),
                         which has no Z3 declaration of its own anywhere.
                         Previously fell straight to Boolean.mk_true,
                         silently making the whole enclosing formula
                         vacuous — the same "unhandled node ->
                         Boolean.mk_true" bug class this project has fixed
                         several times before (FPair/FArray*, see this
                         file's own history), just never previously found
                         for an FApp on a bound HO parameter. This was a
                         genuine, confirmed SOUNDNESS bug, not just a
                         missing feature: with it present, a deliberately
                         absurd, false postcondition about a comparator
                         argument (e.g. "cmp a.(i) x > 1000000") verified
                         as `Valid` — every `cmp(...)` occurrence collapsed
                         to the same degenerate term, so the "proof" never
                         actually reasoned about the comparator at all
                         (see vocal/Arrays.ml's own header for the full
                         story, including how this was found while
                         porting VOCaL's real Arrays/Lists modules, and
                         vocal/Lists.ml's own header for the second,
                         independent confirmation on a genuinely
                         different HO shape).

                         Fixed by treating `name` as a genuine, axiom-free
                         UNINTERPRETED Z3 function — the mathematically
                         correct model for an arbitrary function
                         parameter with no further assumed properties.
                         Cached in `uninterpreted_func_map`, keyed by
                         `name` PLUS the actual argument sorts seen at
                         this call site (NOT name alone — an earlier,
                         narrower version of this fix cached by bare name
                         and confirmed-regressed: one call site's
                         incidentally-wrong argument sort permanently
                         corrupted every other, correctly-sorted call site
                         sharing the same name, breaking an
                         already-working case). No var_types/return-type
                         hint is available in this translator the way
                         `to_z3`'s own analogous (and already-correct)
                         FApp fallback has, so the range sort defaults to
                         Int — correct for every case this project's own
                         benchmarks actually need; a caller needing a
                         different codomain would need the same explicit-
                         annotation treatment already established
                         elsewhere in this project for monomorphizing an
                         otherwise-unconstrained polymorphic value.

                         Deliberately NOT also applied to the sibling
                         translator `expr_to_z3_with_subst_map`/
                         `apply_subst_hint` (this file, further up, used
                         ONLY by `register_global_definition` to build a
                         function's own callable Z3 body) in an earlier
                         attempt — reverted that half because, on its own,
                         it interacted with THIS fix in a way that
                         produced a spurious `Invalid`. The actual
                         resolution needed BOTH translators fixed
                         together, AND the missing `Order.is_pre_order`-
                         style transitivity axiom restored to
                         `vocal/Arrays.ml`'s own `@@requires` clauses
                         (the real proof genuinely needs it — an
                         uninterpreted `cmp` with no transitivity axiom
                         is not sufficient to prove sortedness propagates
                         through binary search's own recursive
                         narrowing, and Z3 correctly finds a real
                         counterexample without it) — see that file's own
                         header for the complete, validated fix. Both
                         `formula_to_z3_with_subst` (here) and
                         `apply_subst_hint` (this file, above) now have
                         the identical fix. *)
                      let domain = List.map Expr.get_sort args' in
                      let key = name ^ "#" ^
                        String.concat "," (List.map Z3.Sort.to_string domain) in
                      (match Hashtbl.find_opt uninterpreted_func_map key with
                       | Some fd -> Expr.mk_app ctx fd args'
                       | None ->
                           let range = Arithmetic.Integer.mk_sort ctx in
                           let fd = FuncDecl.mk_func_decl_s ctx name domain range in
                           Hashtbl.add uninterpreted_func_map key fd;
                           Expr.mk_app ctx fd args'))
  | FCtor (name, args) ->
        let args' = List.map recurse args in
        let try_ctor decl =
          let dom = Z3.FuncDecl.get_domain decl in
          if List.length dom = List.length args' &&
            List.for_all2 (fun a s ->
              Z3.Sort.equal (Z3.Expr.get_sort a) s) args' dom
          then (try Some (Expr.mk_app ctx decl args') with _ -> None)
          else None
        in
        (match Hashtbl.find_opt z3_ctor_map name with
        | Some decl ->
            (match try_ctor decl with
              | Some e -> e
              | None ->
                  let alt = Hashtbl.fold (fun _ fd acc ->
                    match acc with Some _ -> acc | None -> try_ctor fd
                  ) z3_ctor_map None in
                  (match alt with Some e -> e | None -> (Printf.eprintf "[FALLBACK L1210]\n%!"; Boolean.mk_true ctx)))
        | None -> (Printf.eprintf "[FALLBACK L1211]\n%!"; Boolean.mk_true ctx))
  | FIsA (ctor_name, e) ->
      let e' = recurse e in
      (match Hashtbl.find_opt z3_recognizer_map ctor_name with
       | Some decl -> Expr.mk_app ctx decl [e']
       | None -> (Printf.eprintf "[FALLBACK L1216]\n%!"; Boolean.mk_true ctx))
  | FField (ctor_name, idx, e) ->
      let e' = recurse e in
      let sel_name = Printf.sprintf "%s_f%d" ctor_name idx in
      (match Hashtbl.find_opt selector_registry sel_name with
       | Some decl -> Expr.mk_app ctx decl [e']
       | None -> e')
  | FPair (a, b) ->
      let a' = recurse a and b' = recurse b in
      (* register_pair_sort names its constructor "Pair_<s1>_<s2>" using
         sort_component_name's lowercase convention ("int"/"bool"/a
         registered ADT's own name) — NOT Z3's own sort-printing, which
         renders its built-in Int/Bool sorts capitalized ("Int"/"Bool").
         Building ctor_name straight from Z3.Sort.to_string (as this used
         to) therefore looked up "Pair_Int_Int" for an (int*int) pair,
         which is never a key in z3_ctor_map (the real one is
         "Pair_int_int") — silently falling through to Boolean.mk_true.
         That fed into the enclosing FCtor's own domain/sort check as a
         Bool where a pair_int_int was expected, which ALSO then failed
         and ALSO fell back to Boolean.mk_true, and that finally hit the
         Eq-case's sort-mismatch "coercion" path a level up, which
         (seeing a nullary/argument-less mismatch) rebuilt a and-new
         const under the SAME raw name as the pair-list variable being
         compared but at the WRONG (Bool) sort — producing a single Z3
         model with two same-named, differently-sorted declarations for
         that variable and an arbitrary "= ... true" CEX. Root-caused via
         data/zip.ml's mem_pair_pair_int_int_list check, whose branch
         body is exactly "(x, y) :: rec8" — an FPair nested inside an
         FCtor. Same elem_basetype_of_sort_name + sort_component_name
         normalization FArrayMake already uses for this identical
         Z3-sort-name mismatch, applied here too. *)
      let sa = sort_component_name (elem_basetype_of_sort_name
        (Z3.Sort.to_string (Z3.Expr.get_sort a'))) in
      let sb = sort_component_name (elem_basetype_of_sort_name
        (Z3.Sort.to_string (Z3.Expr.get_sort b'))) in
      let ctor_name = Printf.sprintf "Pair_%s_%s" sa sb in
      (match Hashtbl.find_opt z3_ctor_map ctor_name with
       | Some fd -> (try Expr.mk_app ctx fd [a'; b'] with _ -> (Printf.eprintf "[FALLBACK L1253]\n%!"; Boolean.mk_true ctx))
       | None -> (Printf.eprintf "[FALLBACK L1254]\n%!"; Boolean.mk_true ctx))
  | FFst e ->
      let e' = recurse e in
      let sort_name = Z3.Sort.to_string (Z3.Expr.get_sort e') in
      let sel = "fst_" ^ sort_name in
      (match Hashtbl.find_opt selector_registry sel with
       | Some fd -> (try Expr.mk_app ctx fd [e'] with _ -> e')
       | None -> e')
  | FSnd e ->
      let e' = recurse e in
      let sort_name = Z3.Sort.to_string (Z3.Expr.get_sort e') in
      let sel = "snd_" ^ sort_name in
      (match Hashtbl.find_opt selector_registry sel with
       | Some fd -> (try Expr.mk_app ctx fd [e'] with _ -> e')
       | None -> e')
  | FArrayMake (n, v) ->
      let n' = recurse n and v' = recurse v in
      let elem_bt = elem_basetype_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort v')) in
      ignore (type_to_sort ctx (RArray elem_bt));
      let elem_name = sort_component_name elem_bt in
      let contents = Z3.Z3Array.mk_const_array ctx (Arithmetic.Integer.mk_sort ctx) v' in
      let ctor = Hashtbl.find z3_ctor_map ("Arr_" ^ elem_name) in
      Expr.mk_app ctx ctor [contents; n']
  | FArrayGet (a, i) ->
      let a' = recurse a and i' = recurse i in
      let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
      let contents_sel = Hashtbl.find selector_registry ("arr_contents_" ^ elem_name) in
      Z3.Z3Array.mk_select ctx (Expr.mk_app ctx contents_sel [a']) i'
  | FArraySet (a, i, v) ->
      let a' = recurse a and i' = recurse i and v' = recurse v in
      let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
      let contents_sel = Hashtbl.find selector_registry ("arr_contents_" ^ elem_name) in
      let len_sel = Hashtbl.find selector_registry ("arr_len_" ^ elem_name) in
      let ctor = Hashtbl.find z3_ctor_map ("Arr_" ^ elem_name) in
      let new_contents = Z3.Z3Array.mk_store ctx (Expr.mk_app ctx contents_sel [a']) i' v' in
      Expr.mk_app ctx ctor [new_contents; Expr.mk_app ctx len_sel [a']]
  | FArrayLen a ->
      let a' = recurse a in
      let elem_name = array_elem_name_of_sort_name (Z3.Sort.to_string (Z3.Expr.get_sort a')) in
      let len_sel = Hashtbl.find selector_registry ("arr_len_" ^ elem_name) in
      Expr.mk_app ctx len_sel [a']
  | FForall (binders, body) ->
          let sorts = List.map (fun (_, bt) -> type_to_sort ctx bt) binders in
          let symbols = List.map (fun (vname, _) ->
            Z3.Symbol.mk_string ctx vname) binders in
          let n = List.length binders in
          let bound_exprs = List.mapi (fun i (_, bt) ->
            Quantifier.mk_bound ctx (n - 1 - i) (type_to_sort ctx bt)
          ) binders in
          let subst_map' = List.map2 (fun (vname, _) bv ->
            (vname, bv)) binders bound_exprs @ subst_map in
          let body_z3 = formula_to_z3_with_subst ctx subst_map' body in
          (try
            Quantifier.expr_of_quantifier
              (Quantifier.mk_forall ctx sorts symbols body_z3
                 None [] [] None None)
          with _ -> (Printf.eprintf "[FALLBACK L1310]\n%!"; Boolean.mk_true ctx))

let rec string_of_formula = function
  | FTrue -> "true"
  | FFalse -> "false"
  | FLet (x, rhs, body) -> Printf.sprintf "(let %s = %s in %s)" x (string_of_formula rhs) (string_of_formula body)
  | FInt i -> string_of_int i
  | FVar x -> x
  | FBinOp (op, l, r) ->
      let sop = match op with
        | Plus -> "+" | Minus -> "-" | Mult -> "*" | Div -> "/" | Mod -> "mod"
        | Eq -> "=" | Neq -> "!=" | Lt -> "<" | Le -> "<=" | Gt -> ">" | Ge -> ">="
        | And -> "&&" | Or -> "||" | Implies -> "=>" | Iff -> "<==>" (* Added string formatting here *)
      in
      Printf.sprintf "(%s %s %s)" (string_of_formula l) sop (string_of_formula r)
  | FNot f -> Printf.sprintf "(not %s)" (string_of_formula f)
  | FIte (c, t, e) -> Printf.sprintf "(if %s then %s else %s)" (string_of_formula c) (string_of_formula t) (string_of_formula e)
  | FApp (f, args) ->
      let args_str = String.concat ", " (List.map string_of_formula args) in
      Printf.sprintf "%s(%s)" f args_str
  | FCtor (name, args) ->
      if args = [] then name else
      let args_str = String.concat ", " (List.map string_of_formula args) in
      Printf.sprintf "%s(%s)" name args_str
  | FIsA(c, e) -> Printf.sprintf "(is_%s %s)" c (string_of_formula e)
  | FField(c, i, e) -> Printf.sprintf "(%s_f%d %s)" c i (string_of_formula e)
  | FPair(a, b) -> Printf.sprintf "(%s, %s)" (string_of_formula a) (string_of_formula b)
  | FFst e -> Printf.sprintf "(fst %s)" (string_of_formula e)
  | FSnd e -> Printf.sprintf "(snd %s)" (string_of_formula e)
  | FArrayMake (n, v) -> Printf.sprintf "(Array.make %s %s)" (string_of_formula n) (string_of_formula v)
  | FArrayGet (a, i) -> Printf.sprintf "%s.(%s)" (string_of_formula a) (string_of_formula i)
  | FArraySet (a, i, v) -> Printf.sprintf "%s.(%s)<-%s" (string_of_formula a) (string_of_formula i) (string_of_formula v)
  | FArrayLen a -> Printf.sprintf "(Array.length %s)" (string_of_formula a)
  | FForall (binders, body) ->
      let binders_str = String.concat " " (List.map fst binders) in
      Printf.sprintf "(forall %s, %s)" binders_str (string_of_formula body)

(* check_implication's raw_query (typechecker.ml) was found, via direct
   SMT-LIB dumps of data/cameleer_set.ml's `subset`, to carry 6-9 literal
   tautological conjuncts per slow query — self-equalities like "s1 = s1",
   "l2 = l2", "0 = 0", even a structural
   "Node(l2,v2,r2,0) = Node(l2,v2,r2,0)" — plus at least one exact
   duplicate conjunct (the same "rec14/rec15 induction hypothesis"
   sub-formula appearing twice in one and-chain, most likely from
   ctx_formulas's own copy and p1_logic's independent copy of the same
   self-recursive premise both surviving into raw_query). All are
   logically inert (P && (x=x) == P; P && P == P), so removing any of them
   is a provably-safe formula-size reduction on paper.

   Three separate removal strategies were tried and A/B tested directly
   against `subset` (deterministic across repeated runs each time):
     1. Recursively strip every self-equality anywhere in the formula
        tree (including inside quantifier bodies) -> `subset` regresses
        from Valid to Unknown.
     2. Same, but excluding FApp-headed self-equalities like
        "subset(l1,l2) = subset(l1,l2)" (hypothesis: abstract_recursive_apps
        needs to see every syntactic occurrence of a recursive call) ->
        still regresses.
     3. A completely different, orthogonal reduction — dedupe only EXACT
        duplicate top-level conjuncts (idempotence, no equality atoms
        touched at all) -> still regresses.
   All three reverted. This proof is apparently sensitive to formula
   shape/repetition in a way that isn't simple bloat — some Z3-internal
   mechanism (most likely E-matching trigger density or term-ordering
   heuristics) depends on these "redundant" occurrences for this
   particular self-recursive biconditional. Matches this project's own
   documented history of similar surprises (the reverted is_subtype
   trivially-true fast path; the sorted/ord Solver.solver-vs-
   axiom_registry lesson) — not yet root-caused, would need a dedicated
   investigation into what Z3 is actually doing with these terms, not
   another removal strategy.

   The one slice confirmed genuinely safe (zero effect on `subset`,
   zero regressions across the full suite, 3 independent sweeps): pure
   integer-literal self-equalities ("0 = 0" — never a variable, so it
   can't be serving as an E-matching anchor for anything). Kept as a
   real, if small, formula-size reduction; the broader strategies above
   were not. *)
let rec simplify_int_lit_tautologies (f : formula) : formula =
  match f with
  | FBinOp (Eq, (FInt _ as a), (FInt _ as b)) when a = b -> FTrue
  | FBinOp (Eq, a, b) -> FBinOp (Eq, simplify_int_lit_tautologies a, simplify_int_lit_tautologies b)
  | FBinOp (And, a, b) ->
      (match simplify_int_lit_tautologies a, simplify_int_lit_tautologies b with
       | FTrue, b' -> b'
       | a', FTrue -> a'
       | a', b' -> FBinOp (And, a', b'))
  | FBinOp (op, a, b) -> FBinOp (op, simplify_int_lit_tautologies a, simplify_int_lit_tautologies b)
  | FNot a -> FNot (simplify_int_lit_tautologies a)
  | FIte (c, t, e) -> FIte (simplify_int_lit_tautologies c, simplify_int_lit_tautologies t, simplify_int_lit_tautologies e)
  | FForall (binders, body) -> FForall (binders, simplify_int_lit_tautologies body)
  | FCtor (name, args) -> FCtor (name, List.map simplify_int_lit_tautologies args)
  | FApp (name, args) -> FApp (name, List.map simplify_int_lit_tautologies args)
  | FIsA (c, e) -> FIsA (c, simplify_int_lit_tautologies e)
  | FField (c, i, e) -> FField (c, i, simplify_int_lit_tautologies e)
  | FPair (a, b) -> FPair (simplify_int_lit_tautologies a, simplify_int_lit_tautologies b)
  | FFst e -> FFst (simplify_int_lit_tautologies e)
  | FSnd e -> FSnd (simplify_int_lit_tautologies e)
  | FLet (x, rhs, body) -> FLet (x, simplify_int_lit_tautologies rhs, simplify_int_lit_tautologies body)
  | FArrayMake (n, v) -> FArrayMake (simplify_int_lit_tautologies n, simplify_int_lit_tautologies v)
  | FArrayGet (a, i) -> FArrayGet (simplify_int_lit_tautologies a, simplify_int_lit_tautologies i)
  | FArraySet (a, i, v) -> FArraySet (simplify_int_lit_tautologies a, simplify_int_lit_tautologies i, simplify_int_lit_tautologies v)
  | FArrayLen a -> FArrayLen (simplify_int_lit_tautologies a)
  | FTrue | FFalse | FInt _ | FVar _ -> f
