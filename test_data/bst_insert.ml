(* Custom Binary Tree Type *)
type bst =
  | Leaf
  | Node of bst * int * bst

(* ensures *)
let rec bst_insert x tree =
  match tree with
  | Leaf -> Node (Leaf, x, Leaf)
  | Node (left_child, val_node, right_child) ->
      if x < val_node then
        Node (bst_insert x left_child, val_node, right_child)
      else if x > val_node then
        Node (left_child, val_node, bst_insert x right_child)
      else
        (* Value already exists, return tree unchanged *)
        tree
(* [@@ensures "forall u, mem_bst v u <==> (mem_bst tree u || (u = x))"] *)
(* [@@ensures "mem_bst v x"] *)
