let rec sum (xs : int list) : int =
  match xs with
  | [] -> 0
  | x :: rest -> x + sum rest
(* [@@ensures "(len_list xs = 0) ==> (v = 0)"] *)
