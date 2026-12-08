let rec delete (i : int) (xs : int list) : int list =
  match xs with
  | [] -> []
  | x :: rest ->
      if i <= 0 then rest
      else x :: delete (i - 1) rest
[@@ensures "forall u, mem_list v u ==> mem_list xs u"]
[@@ensures "len_list v <= len_list xs"]
