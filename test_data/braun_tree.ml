type tree = Leaf | Node of tree * int * tree

(* ---- Insertion ---- *)

let rec insert xx t =
  match t with
  | Leaf -> Node (Leaf, xx, Leaf)
  | Node (l, y, n) ->
      if xx <= y then Node (insert y n, xx, l)
      else Node (insert xx n, y, l)
(* [@@ensures "forall u, mem_tree v u ==> (mem_tree t u || (u = xx))"] *)

(* ---- Deletion helpers ---- *)
(* Returns the leftmost (minimum) element of the tree *)
let rec extract_val t =
  match t with
  | Leaf -> 0
  | Node (Leaf, y, r) -> y
  | Node (l, y, r) -> extract_val l
  [@@requires "is_braun_tree t"]
 [@@ensures "mem_tree t v"]

(* Removes the leftmost element and restructures *)
let rec extract_tree t =
  match t with
  | Leaf -> Leaf
  | Node (Leaf, y, Leaf) -> Leaf
  | Node (l, y, n) ->
      let l2 = extract_tree l in
      Node (n, y, l2)
[@@ensures "forall u, mem_tree v u ==> mem_tree t u"]

(* Replaces the root with x and sifts x down to restore min-heap order.
   Tuple match (match l, n with ...) rewritten as nested single-value matches.
   The value component of original replace_min is unused in merge — we already
   have nx from pattern matching — so only the tree component is needed. *)
let rec replace_min_tree x tr =
  match tr with
  | Leaf -> Leaf
  | Node (l, value, n) ->
      (match l with
      | Leaf ->
          (match n with
          | Leaf -> Node (Leaf, x, Leaf)
          | Node (nl, nx, nn) ->
              if x <= nx then Node (Leaf, x, n)
              else Node (Leaf, nx, replace_min_tree x n))
      | Node (ll, lx, ln) ->
          (match n with
          | Leaf ->
              if x <= lx then Node (l, x, Leaf)
              else Node (replace_min_tree x l, lx, Leaf)
          | Node (nl, nx, nn) ->
              if x <= lx && x <= nx then Node (l, x, n)
              else if lx <= nx then Node (replace_min_tree x l, lx, n)
              else Node (l, nx, replace_min_tree x n)))
[@@ensures "forall u, mem_tree v u ==> mem_tree tr u || u = x"]

(* Merges two Braun trees; assumes size(n) <= size(l) <= size(n) + 1.
   Original uses tuple scrutinee (match l, n with) and tuple returns from
   extract and replace_min — rewritten using extract_val/extract_tree/replace_min_tree.
   Variable shadowing (let x, l = extract l) avoided by using l2 for the result. *)
let rec merge l n =
  match n with
  | Leaf -> l
  | Node (nl, nx, nn) ->
      (match l with
      | Leaf -> Leaf
      | Node (ll, lx, lr) ->
          if lx <= nx then
            Node (n, lx, merge ll lr)
          else
            let x  = extract_val l in
            let l2 = extract_tree l in
            let n2 = replace_min_tree x n in
            Node (n2, nx, l2))
(*[@@ensures "forall u, mem_tree v u ==> (mem_tree l u || mem_tree n u)"]

(* Removes and discards the minimum element, returns the merged result *)
let extract_min_tree tx =
  match tx with
  | Leaf -> Leaf
  | Node (l, x, r) -> merge l r *)
(* [@@ensures "forall u, mem_tree v u ==> mem_tree tx u"] *)
