type tree = Leaf | Node of int * tree * tree

let rec flat t acc = match t with
  | Leaf -> acc
  | Node(x, l, r) -> flat r (flat l (x :: acc))
(* [@@ensures "forall u, mem_list v u <==> (mem_tree t u || mem_list acc u)"] *)
(* [@@ensures "len_list v >= len_list acc"] *)
