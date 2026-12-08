type heap =
  | Empty
  | Same of heap * int * heap
  | Diff of heap * int * heap

let rec add h x =
  match h with
  | Empty ->
      Same (Empty, x, Empty)
  | Same (l, y, n) ->
      if x > y then Diff (add l y, x, n) else Diff (add l x, y, n)
  | Diff (l, y, n) ->
      if x > y then Same (l, x, add n y) else Same (l, y, add n x)
[@@requires "is_heap h"]
(* [@@ensures "is_heap v"] *)
(* [@@ensures "mem_heap v x"] *)
