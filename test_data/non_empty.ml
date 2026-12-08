let non_empty (xs : int list) : bool =
  match xs with
  | [] -> false
  | _ :: _ -> true
[@@ensures "v <==> (len_list xs > 0)"]
