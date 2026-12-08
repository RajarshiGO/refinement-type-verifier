let rec set_remove (x : int) (xs : int list) : int list =
  match xs with
  | [] -> []
  | h :: rest ->
      if h = x then set_remove x rest
      else h :: set_remove x rest
[@@ensures "forall u, mem_list v u <==> (mem_list xs u && u <> x)"]
