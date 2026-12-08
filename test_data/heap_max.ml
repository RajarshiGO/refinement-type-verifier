type heap =
  | Empty
  | Same of heap * int * heap
  | Diff of heap * int * heap

let maximum mheap : int =
  match mheap with
  | Empty -> 0
  | Same (_, x, _) -> x
  | Diff (_, x, _) -> x
[@@requires "is_heap mheap"]
(* [@@ensures "forall u, mem_heap mheap u ==> (v >= u)"] *)
