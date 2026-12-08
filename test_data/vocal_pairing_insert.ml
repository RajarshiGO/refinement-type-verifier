type heap = E | Node of int * heap list

let empty () = E

let merge_heap h1 h2 =
  match h1 with
  | E -> h2
  | Node (x1, l1) ->
      (match h2 with
       | E -> h1
       | Node (x2, l2) ->
           if x1 <= x2 then Node (x1, h2 :: l1) else Node (x2, h1 :: l2))

let insert x h = merge_heap (Node (x, [])) h
(* [@@ensures "forall u, mem_heap v u <==> (mem_heap h u || (u = x))"] *)
(* [@@ensures "is_heap h ==> is_heap v"] *)
(* [@@ensures "len_heap v = len_heap h + 1"] *)
