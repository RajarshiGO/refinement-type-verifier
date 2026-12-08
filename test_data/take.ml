let rec take (n : int) (xs : int list) : int list =
  match xs with
  | [] -> []
  | x :: rest ->
      if n <= 0 then []
      else x :: take (n - 1) rest
[@@ensures "forall u, mem_list v u ==> mem_list xs u"]
[@@ensures "len_list v <= len_list xs"]
