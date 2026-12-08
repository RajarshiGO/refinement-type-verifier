let rec partition_lo (pivot : int) (xs : int list) : int list =
  match xs with
  | [] -> []
  | x :: rest ->
      if x <= pivot then x :: partition_lo pivot rest
      else partition_lo pivot rest
[@@ensures "forall u, mem_list v u <==> (mem_list xs u && u <= pivot)"]
