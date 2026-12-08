let rec zip (xs : int list) (ys : int list) : (int * int) list =
  match xs with
  | [] -> []
  | x :: xrest ->
      match ys with
      | [] -> []
      | y :: yrest -> (x, y) :: zip xrest yrest
[@@ensures "len_list v >= 0"]
(* [@@ensures "forall a b, mem_pair_pair_int_int_list v a b ==> (mem_list xs a && mem_list ys b)"] *)
