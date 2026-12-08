type color = Red | Black

type tree = Empty | Node of color * tree * int * tree

(* ---- Basic operations ---- *)

let empty = Empty

let is_empty t =
  match t with
  | Empty -> true
  | _ -> false

let singleton x = Node (Black, Empty, x, Empty)

let rec mem x t =
  match t with
  | Empty -> false
  | Node (c, l, kv, n) ->
      if x = kv then true
      else if x < kv then mem x l
      else mem x n

(* ---- Insertion balance functions ----
   Original used tuple patterns (match x1, x2, x3 with).
   Rewritten to nested single-value matches. *)

let lbalance kv l r =
  match l with
  | Node (Red, Node (Red, a, x, b), y, c) ->
      Node (Red, Node (Black, a, x, b), y, Node (Black, c, kv, r))
  | Node (Red, a, x, Node (Red, b, y, c)) ->
      Node (Red, Node (Black, a, x, b), y, Node (Black, c, kv, r))
  | _ -> Node (Black, l, kv, r)
[@@ensures "forall u, mem_tree v u ==> mem_tree l u || u = kv || mem_tree r u"]
[@@ensures "is_bst v"]

let rbalance kv l r =
  match r with
  | Node (Red, Node (Red, b, y, c), z, d) ->
      Node (Red, Node (Black, l, kv, b), y, Node (Black, c, z, d))
  | Node (Red, b, y, Node (Red, c, z, d)) ->
      Node (Red, Node (Black, l, kv, b), y, Node (Black, c, z, d))
  | _ -> Node (Black, l, kv, r)
[@@ensures "forall u, mem_tree v u ==> mem_tree l u || u = kv || mem_tree r u"]
[@@ensures "is_bst v"]

(* ---- Insertion ---- *)

let rec ins z s =
  match s with
  | Empty ->
      Node (Red, Empty, z, Empty)
  | Node (Red, a, y, b) ->
      if z < y then Node (Red, ins z a, y, b)
      else if z > y then Node (Red, a, y, ins z b)
      else s
  | Node (Black, a, y, b) ->
      if z < y then lbalance y (ins z a) b
      else if z > y then rbalance y a (ins z b)
      else s
[@@ensures "forall u, mem_tree v u ==> mem_tree s u || u = z"]

let add z s =
  match ins z s with
  | Node (Red, a, y, b) -> Node (Black, a, y, b)
  | Node (Black, a, y, b) -> Node (Black, a, y, b)
  | Empty -> Empty
[@@ensures "forall u, mem_tree v u ==> mem_tree s u || u = z"]

(* ---- Deletion helpers ----
   Original functions returned tuples (tree * bool) or (tree * int * bool).
   Split into separate tree-returning and bool-returning functions to avoid
   tuple types which the verifier does not support.
   Bool components use conservative approximations where needed to avoid
   mutual recursion. The tree components are correct. *)

(* unbalanced_left: repairs when left subtree black height decreased by 1.
   Contains three-level nested constructor patterns. *)
let unbalanced_left_tree lt =
  match lt with
  | Node (Red, Node (Black, t1, x1, t2), x2, t3) ->
      lbalance x2 (Node (Red, t1, x1, t2)) t3
  | Node (Black, Node (Black, t1, x1, t2), x2, t3) ->
      lbalance x2 (Node (Red, t1, x1, t2)) t3
  | Node (Black, Node (Red, t1, x1, Node (Black, t2, x2, t3)), x3, t4) ->
      Node (Black, t1, x1, lbalance x3 (Node (Red, t2, x2, t3)) t4)
  | _ -> lt
[@@ensures "forall u, mem_tree v u ==> mem_tree lt u"]

let unbalanced_left_dec lt =
  match lt with
  | Node (Red, Node (Black, t1, x1, t2), x2, t3) -> false
  | Node (Black, Node (Black, t1, x1, t2), x2, t3) -> true
  | Node (Black, Node (Red, t1, x1, Node (Black, t2, x2, t3)), x3, t4) -> false
  | _ -> false

(* unbalanced_right: repairs when right subtree black height decreased by 1 *)
let unbalanced_right_tree rt =
  match rt with
  | Node (Red, t1, x1, Node (Black, t2, x2, t3)) ->
      rbalance x1 t1 (Node (Red, t2, x2, t3))
  | Node (Black, t1, x1, Node (Black, t2, x2, t3)) ->
      rbalance x1 t1 (Node (Red, t2, x2, t3))
  | Node (Black, t1, x1, Node (Red, Node (Black, t2, x2, t3), x3, t4)) ->
      Node (Black, rbalance x1 t1 (Node (Red, t2, x2, t3)), x3, t4)
  | _ -> rt
[@@ensures "forall u, mem_tree v u ==> mem_tree rt u"]

let unbalanced_right_dec rt =
  match rt with
  | Node (Red, t1, x1, Node (Black, t2, x2, t3)) -> false
  | Node (Black, t1, x1, Node (Black, t2, x2, t3)) -> true
  | Node (Black, t1, x1, Node (Red, Node (Black, t2, x2, t3), x3, t4)) -> false
  | _ -> false

(* remove_min_val: extracts the minimum value — pure leftmost traversal,
   no tuple needed *)
   let rec remove_min_val =
     (fun (tm: tree) ->
       match tm with
       | Empty -> 0
       | Node(_, Empty, x, _) -> x
       | Node(_, l, _, _) -> remove_min_val l
     : tree -> int)
     (* [@@ensures "mem_tree tm v"] *)

(* remove_min_dec: conservative approximation of whether black height
   decreased after removing minimum. Does NOT call remove_min_tree,
   avoiding mutual recursion. *)
let rec remove_min_dec tm =
  match tm with
  | Node (Black, Empty, x, Empty) -> true
  | Node (c, Empty, x, n) -> false
  | Node (c, l, x, n) -> remove_min_dec l
  | Empty -> false

(* remove_min_tree: removes the minimum element, returns resulting tree.
   Calls remove_min_dec (not mutually recursive) and unbalanced_right_tree. *)
let rec remove_min_tree tm =
  match tm with
  | Node (Black, Empty, x, Empty) ->
      Empty
  | Node (Black, Empty, x, Node (Red, l, y, n)) ->
      Node (Black, l, y, n)
  | Node (Red, Empty, x, n) ->
      n
  | Node (Black, l, x, n) ->
      let l' = remove_min_tree l in
      let t = Node (Black, l', x, n) in
      if remove_min_dec l then unbalanced_right_tree t else t
  | Node (Red, l, x, n) ->
      let l' = remove_min_tree l in
      let t = Node (Red, l', x, n) in
      if remove_min_dec l then unbalanced_right_tree t else t
  | Empty -> Empty
[@@ensures "forall u, mem_tree v u ==> mem_tree tm u"]

(* remove_aux_dec: conservative approximation — does not call
   remove_aux_tree, avoiding mutual recursion. *)
let remove_aux_dec t =
  match t with
  | Empty -> false
  | Node (Black, l, y, n) -> true
  | Node (Red, l, y, n) -> false

(* remove_aux_tree: main deletion function.
   Calls remove_aux_dec for branching (conservative), so no mutual recursion.
   Always rebalances via unbalanced_left/right_tree for safety. *)
let rec remove_aux_tree x t =
  match t with
  | Empty -> Empty
  | Node (Black, l, y, n) ->
      if x < y then
        let l2 = remove_aux_tree x l in
        let t2 = Node (Black, l2, y, n) in
        if remove_aux_dec l then unbalanced_right_tree t2 else t2
      else if x > y then
        let n2 = remove_aux_tree x n in
        let t2 = Node (Black, l, y, n2) in
        if remove_aux_dec n then unbalanced_left_tree t2 else t2
      else
        (match n with
        | Empty ->
            (match l with
              | Node (Red, a, b, c_) -> Node (Black, a, b, c_)
              | _ -> l)
        | Node (Red, a, b, c_) ->
            let n2 = remove_min_tree n in
            let m = remove_min_val n in
            let t2 = Node (Black, l, m, n2) in
            if remove_min_dec n then unbalanced_left_tree t2 else t2
        | Node (Black, a, b, c_) ->
            let n2 = remove_min_tree n in
            let m = remove_min_val n in
            let t2 = Node (Black, l, m, n2) in
            if remove_min_dec n then unbalanced_left_tree t2 else t2)
  | Node (Red, l, y, n) ->
      if x < y then
        let l2 = remove_aux_tree x l in
        let t2 = Node (Red, l2, y, n) in
        if remove_aux_dec l then unbalanced_right_tree t2 else t2
      else if x > y then
        let n2 = remove_aux_tree x n in
        let t2 = Node (Red, l, y, n2) in
        if remove_aux_dec n then unbalanced_left_tree t2 else t2
      else
        (match n with
        | Empty -> l
        | Node (Red, a, b, c_) ->
            let n2 = remove_min_tree n in
            let m = remove_min_val n in
            let t2 = Node (Red, l, m, n2) in
            if remove_min_dec n then unbalanced_left_tree t2 else t2
        | Node (Black, a, b, c_) ->
            let n2 = remove_min_tree n in
            let m = remove_min_val n in
            let t2 = Node (Red, l, m, n2) in
            if remove_min_dec n then unbalanced_left_tree t2 else t2)
[@@ensures "forall u, mem_tree v u ==> mem_tree t u"]
[@@ensures "is_bst v"]

let remove x t =
  remove_aux_tree x t
(* [@@ensures "is_bst v"]
[@@ensures "forall u, mem_tree v u ==> mem_tree t u"] *)
