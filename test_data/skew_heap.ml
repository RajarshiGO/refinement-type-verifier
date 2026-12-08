type heap = Empty | Node of heap * int * heap

let rec merge h1 h2 =
  match h1 with
  | Empty -> h2
  | Node (l1, x1, r1) ->
      (match h2 with
       | Empty -> h1
       | Node (l2, x2, r2) ->
           if x1 <= x2 then Node (merge r1 h2, x1, l1)
           else Node (merge r2 h1, x2, l2))
[@@ensures "forall u, mem_heap v u ==> (mem_heap h1 u || mem_heap h2 u)"]
