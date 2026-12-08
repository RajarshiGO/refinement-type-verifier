type heap = Empty | Same of heap * int * heap | Diff of heap * int * heap


let rec insert x h =
  match h with
  | Empty -> Same (Empty, x, Empty)
  | Same (l, y, r) ->
      if x <= y then Diff (insert y l, x, r)
      else Diff (insert x l, y, r)
  | Diff (l, y, r) ->
      if x <= y then Same (l, x, insert y r)
      else Same (l, y, insert x r)
(*[@@requires "is_min_heap h"]
[@@ensures "is_min_heap v"]
[@@ensures "forall u, mem_heap v u ==> (mem_heap h u || (u = x))"]
[@@ensures "forall u, mem_heap h u ==> mem_heap v u"]
[@@ensures "mem_heap v x"]
[@@ensures "forall u w, cross_heap h u w ==> (cross_heap v u w || (u = x) || (w = x))"]*)

let rec merge h1 h2 =
  match h2 with
  | Empty -> h1
  | Same (l, x, r) -> merge (merge (insert x h1) l) r
  | Diff (l, x, r) -> merge (merge (insert x h1) l) r
[@@requires "is_min_heap h1 && is_min_heap h2"]
(*[@@ensures "is_min_heap v"]
[@@ensures "forall u, mem_heap v u ==> (mem_heap h1 u || mem_heap h2 u)"]
[@@ensures "forall u, (mem_heap h1 u || mem_heap h2 u) ==> mem_heap v u"]*)


let find_min h =
  match h with
  | Empty -> 0
  | Same (l, x, r) -> x
  | Diff (l, x, r) -> x
[@@requires "is_min_heap h && h <> Empty"]
(*[@@ensures "v = heap_min h"]
[@@ensures "mem_heap h v"]*)
