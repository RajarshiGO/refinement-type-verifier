type tree = Leaf | Node of int * tree * tree

let rec flat t acc = match t with
  | Leaf -> acc
  | Node(x, l, r) -> flat r (flat l (x :: acc))
