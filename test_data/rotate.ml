let rec append_single (x : int) (xs : int list) : int list =
  match xs with
  | [] -> [x]
  | h :: t -> h :: append_single x t
[@@ensures "forall u, mem_list v u <==> (mem_list xs u || u = x)"]
[@@ensures "len_list v = len_list xs + 1"]

let rec rotate (xs : int list) : int list =
  match xs with
  | [] -> []
  | x :: rest -> append_single x rest
