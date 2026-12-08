(* Textbook-style (Unicode, infix, precedence-aware) printers for base types,
   source expressions and solver formulas. Display only: nothing here may be
   used for equality tests or string matching (see Logic.string_of_formula). *)

open Ast

let utf8_length s =
  let n = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr n) s;
  !n

let truncate max_chars s =
  if utf8_length s <= max_chars then s
  else begin
    let buf = Buffer.create (String.length s) in
    let count = ref 0 in
    (try
       String.iter (fun c ->
         if Char.code c land 0xC0 <> 0x80 then begin
           if !count >= max_chars - 1 then raise Exit;
           incr count
         end;
         Buffer.add_char buf c) s
     with Exit -> ());
    Buffer.contents buf ^ "…"
  end

let subscript n =
  let digits = [| "₀"; "₁"; "₂"; "₃"; "₄"; "₅"; "₆"; "₇"; "₈"; "₉" |] in
  string_of_int n
  |> String.to_seq
  |> Seq.map (fun c -> digits.(Char.code c - Char.code '0'))
  |> List.of_seq
  |> String.concat ""

let paren b s = if b then "(" ^ s ^ ")" else s

let ends_with ~suffix s =
  let ls = String.length s and lx = String.length suffix in
  ls >= lx && String.sub s (ls - lx) lx = suffix

let starts_with ~prefix s =
  let ls = String.length s and lp = String.length prefix in
  ls >= lp && String.sub s 0 lp = prefix

(* ---------------------------------------------------------------- types *)

let rec pp_basetype_p p (bt : basetype) =
  match bt with
  | RInt -> "int"
  | RBool -> "bool"
  | RUserType s -> s
  | RVar s -> if starts_with ~prefix:"'" s then s else "'" ^ s
  | RList b -> pp_basetype_p 2 b ^ " list"
  | RArray b -> pp_basetype_p 2 b ^ " array"
  | RPair (a, b) -> paren (p > 1) (pp_basetype_p 2 a ^ " × " ^ pp_basetype_p 2 b)
  | RArrow (a, b) -> paren (p > 0) (pp_basetype_p 1 a ^ " → " ^ pp_basetype_p 0 b)

let pp_basetype bt = pp_basetype_p 0 bt

(* ------------------------------------------------------------ operators *)

(* Precedence levels, loosest to tightest:
   0 binders/if/let · 1 ⟹ ⟺ · 2 ∨ · 3 ∧ · 4 ¬ · 5 comparisons · 6 :: ·
   7 + - · 8 · / mod · 9 application · 10 atoms *)
type assoc = Left | Right | Non | Assoc

let ast_op_info : binop -> string * int * assoc = function
  | Iff -> ("⟺", 1, Non)
  | Implies -> ("⟹", 1, Right)
  | Or -> ("∨", 2, Assoc)
  | And -> ("∧", 3, Assoc)
  | Eq -> ("=", 5, Non)
  | Neq -> ("≠", 5, Non)
  | Lt -> ("<", 5, Non)
  | Le -> ("≤", 5, Non)
  | Gt -> (">", 5, Non)
  | Ge -> ("≥", 5, Non)
  | Add -> ("+", 7, Left)
  | Sub -> ("-", 7, Left)
  | Mul -> ("·", 8, Left)
  | Div -> ("/", 8, Left)
  | Mod -> ("mod", 8, Left)

let logic_op_info : Logic.op -> string * int * assoc = function
  | Logic.Iff -> ast_op_info Iff
  | Logic.Implies -> ast_op_info Implies
  | Logic.Or -> ast_op_info Or
  | Logic.And -> ast_op_info And
  | Logic.Eq -> ast_op_info Eq
  | Logic.Neq -> ast_op_info Neq
  | Logic.Lt -> ast_op_info Lt
  | Logic.Le -> ast_op_info Le
  | Logic.Gt -> ast_op_info Gt
  | Logic.Ge -> ast_op_info Ge
  | Logic.Plus -> ast_op_info Add
  | Logic.Minus -> ast_op_info Sub
  | Logic.Mult -> ast_op_info Mul
  | Logic.Div -> ast_op_info Div
  | Logic.Mod -> ast_op_info Mod

let infix ctx_p (sym, p, assoc) pp_l pp_r =
  let lp, rp = match assoc with
    | Left -> (p, p + 1)
    | Right -> (p + 1, p)
    | Non -> (p + 1, p + 1)
    | Assoc -> (p, p)
  in
  paren (ctx_p > p) (pp_l lp ^ " " ^ sym ^ " " ^ pp_r rp)

let app ctx_p head args =
  if args = [] then head else paren (ctx_p > 9) (String.concat " " (head :: args))

(* Internal list encodings (Nil/Cons per element sort) shown as OCaml lists. *)
let is_nil_ctor c = c = "[]" || ends_with ~suffix:"LNil" c
let is_cons_ctor c = c = "::" || ends_with ~suffix:"LCons" c
let is_pair_ctor c = starts_with ~prefix:"Pair_" c

let pp_ctor ctx_p go c args =
  match args with
  | [] when is_nil_ctor c -> "[]"
  | [h; t] when is_cons_ctor c -> paren (ctx_p > 6) (go 7 h ^ " :: " ^ go 6 t)
  | [a; b] when is_pair_ctor c -> "(" ^ go 0 a ^ ", " ^ go 0 b ^ ")"
  | [] -> c
  | _ -> c ^ "(" ^ String.concat ", " (List.map (go 0) args) ^ ")"

(* ---------------------------------------------------------- expressions *)

(* ~logic:true renders a refinement predicate (⊤/⊥, "e = false" as ¬e);
   ~logic:false renders program text. *)
let rec pp_expr_p ~logic p (e : expr) =
  let go = pp_expr_p ~logic in
  match e with
  | EAnnot (e, _) -> go p e
  | EInt n -> if n < 0 then paren (p > 7) (string_of_int n) else string_of_int n
  | EBool b -> if logic then (if b then "⊤" else "⊥") else string_of_bool b
  | EVar x -> x
  | EBinOp (Eq, c, EBool false) when logic -> paren (p > 4) ("¬" ^ go 9 c)
  | EBinOp (Eq, c, EBool true) when logic -> go p c
  | EBinOp (op, l, r) -> infix p (ast_op_info op) (fun q -> go q l) (fun q -> go q r)
  | EIf (c, t, f) ->
      paren (p > 0) ("if " ^ go 0 c ^ " then " ^ go 0 t ^ " else " ^ go 0 f)
  | EFun _ ->
      let rec params acc = function
        | EFun (x, b) -> params (x :: acc) b
        | EAnnot ((EFun _ as f), _) -> params acc f
        | b -> (List.rev acc, b)
      in
      let xs, body = params [] e in
      paren (p > 0) ("λ" ^ String.concat " " xs ^ ". " ^ go 0 body)
  | EApp _ ->
      let rec spine acc = function
        | EApp (f, a) -> spine (a :: acc) f
        | EAnnot (f, _) -> spine acc f
        | f -> (f, acc)
      in
      let f, args = spine [] e in
      app p (go 9 f) (List.map (go 10) args)
  | ELet (x, a, b) ->
      paren (p > 0) ("let " ^ x ^ " = " ^ go 0 a ^ " in " ^ go 0 b)
  | ELetRec (f, body, rest, _) ->
      paren (p > 0) ("let rec " ^ f ^ " = " ^ go 0 body ^ " in " ^ go 0 rest)
  | EPair (a, b) -> "(" ^ go 0 a ^ ", " ^ go 0 b ^ ")"
  | EFst a -> app p "fst" [go 10 a]
  | ESnd a -> app p "snd" [go 10 a]
  | EArrayMake (n, x) -> app p "Array.make" [go 10 n; go 10 x]
  | EArrayGet (a, i) -> go 10 a ^ ".(" ^ go 0 i ^ ")"
  | EArraySet (a, i, v) -> paren (p > 0) (go 10 a ^ ".(" ^ go 0 i ^ ") ← " ^ go 1 v)
  | EArrayLen a -> app p "Array.length" [go 10 a]
  | ECtor (c, args) -> pp_ctor p go c args
  | EMatch (s, cases) ->
      let pp_case (c, xs, body) =
        let pat = pp_ctor 0 (fun _ x -> x) c xs in
        pat ^ " → " ^ go 1 body
      in
      paren (p > 0)
        ("match " ^ go 0 s ^ " with " ^ String.concat " | " (List.map pp_case cases))
  | EForall (vs, b) -> paren (p > 0) ("∀" ^ String.concat " " vs ^ ". " ^ go 0 b)
  | EMatchFail -> if logic then "⊥" else "match_failure"

let pp_expr e = pp_expr_p ~logic:false 0 e
let pp_pred e = pp_expr_p ~logic:true 0 e

(* ------------------------------------------------------------- formulas *)

let rec conjuncts = function
  | Logic.FBinOp (Logic.And, a, b) -> conjuncts a @ conjuncts b
  | Logic.FTrue -> []
  | f -> [f]

let rec pp_formula_p p (f : Logic.formula) =
  let go = pp_formula_p in
  match f with
  | Logic.FTrue -> "⊤"
  | Logic.FFalse -> "⊥"
  | Logic.FInt n -> if n < 0 then paren (p > 7) (string_of_int n) else string_of_int n
  | Logic.FVar x -> x
  | Logic.FBinOp (Logic.And, _, _) ->
      (match conjuncts f with
       | [] -> "⊤"
       | [c] -> go p c
       | cs -> paren (p > 3) (String.concat " ∧ " (List.map (go 4) cs)))
  | Logic.FBinOp (Logic.Eq, c, Logic.FFalse) -> paren (p > 4) ("¬" ^ go 9 c)
  | Logic.FBinOp (Logic.Eq, c, Logic.FTrue) -> go p c
  | Logic.FBinOp (op, l, r) ->
      infix p (logic_op_info op) (fun q -> go q l) (fun q -> go q r)
  | Logic.FNot g -> paren (p > 4) ("¬" ^ go 9 g)
  | Logic.FIte (c, t, e) ->
      paren (p > 0) ("if " ^ go 0 c ^ " then " ^ go 0 t ^ " else " ^ go 0 e)
  | Logic.FApp (fn, args) -> app p fn (List.map (go 10) args)
  | Logic.FCtor (c, args) -> pp_ctor p go c args
  | Logic.FIsA (c, e) -> app p ("is_" ^ c) [go 10 e]
  | Logic.FField (c, i, e) -> app p (Printf.sprintf "%s_f%d" c i) [go 10 e]
  | Logic.FForall (bs, body) ->
      let binders = List.map (fun (x, bt) -> x ^ ":" ^ pp_basetype bt) bs in
      paren (p > 0) ("∀" ^ String.concat ", " binders ^ ". " ^ go 0 body)
  | Logic.FLet (x, a, b) ->
      paren (p > 0) ("let " ^ x ^ " = " ^ go 0 a ^ " in " ^ go 0 b)
  | Logic.FPair (a, b) -> "(" ^ go 0 a ^ ", " ^ go 0 b ^ ")"
  | Logic.FFst a -> app p "fst" [go 10 a]
  | Logic.FSnd a -> app p "snd" [go 10 a]
  | Logic.FArrayMake (n, x) -> app p "Array.make" [go 10 n; go 10 x]
  | Logic.FArrayGet (a, i) -> go 10 a ^ ".(" ^ go 0 i ^ ")"
  | Logic.FArraySet (a, i, v) ->
      paren (p > 0) (go 10 a ^ ".(" ^ go 0 i ^ ") ← " ^ go 1 v)
  | Logic.FArrayLen a -> app p "Array.length" [go 10 a]

let pp_formula f = pp_formula_p 0 f

(* Display-only cleanup used by --verbose: inside every conjunction,
   drop conjuncts of the form a = a and repeated conjuncts. *)
let rec tidy_formula (f : Logic.formula) : Logic.formula =
  match f with
  | Logic.FBinOp (Logic.And, _, _) ->
      let keep = List.fold_left (fun acc c ->
        let c = tidy_formula c in
        let s = pp_formula c in
        match c with
        | Logic.FTrue -> acc
        | Logic.FBinOp (Logic.Eq, l, r) when pp_formula l = pp_formula r -> acc
        | _ when List.exists (fun (s', _) -> s' = s) acc -> acc
        | _ -> (s, c) :: acc) [] (conjuncts f)
      in
      (match List.rev_map snd keep with
       | [] -> Logic.FTrue
       | c :: cs -> List.fold_left (fun a c -> Logic.FBinOp (Logic.And, a, c)) c cs)
  | Logic.FBinOp (op, l, r) -> Logic.FBinOp (op, tidy_formula l, tidy_formula r)
  | Logic.FNot g -> Logic.FNot (tidy_formula g)
  | Logic.FForall (bs, body) -> Logic.FForall (bs, tidy_formula body)
  | _ -> f
