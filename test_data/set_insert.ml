let set_insert (x : int) (xs : int list) : int list =
  x :: xs
[@@ensures "forall u, mem_list v u <==> (u = x || mem_list xs u)"]
