let rec filter_pos (xs : int list) : int list =
  match xs with
  | [] -> []
  | x :: rest ->
      if x > 0 then x :: filter_pos rest
      else filter_pos rest
[@@ensures "forall u, mem_list v u <==> (mem_list xs u && u > 0)"]
