let rec length (xs : int list) : int =
  match xs with
  | [] -> 0
  | _ :: rest -> 1 + length rest
[@@ensures "v >= 0"]
[@@ensures "v = len_list xs"]
