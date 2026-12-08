let rec set_mem (x : int) (xs : int list) : bool =
  match xs with
  | [] -> false
  | h :: rest -> h = x || set_mem x rest
[@@ensures "v <==> mem_list xs x"]

let rec set_intersection (xs : int list) (ys : int list) : int list =
  match xs with
  | [] -> []
  | h :: t ->
      if set_mem h ys then h :: set_intersection t ys
      else set_intersection t ys
[@@ensures "forall u, mem_list v u <==> (mem_list xs u && mem_list ys u)"]
