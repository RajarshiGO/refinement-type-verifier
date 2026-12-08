let rec set_union (xs : int list) (ys : int list) : int list =
  match xs with
  | [] -> ys
  | h :: t -> h :: set_union t ys
[@@ensures "forall u, mem_list v u <==> (mem_list xs u || mem_list ys u)"]
