(* Single-function reverse: the accumulator is a parameter, so the spec
   generalises from "len v = len xs" (true when acc = []). Call as reverse xs []. *)
let rec reverse (xs : int list) (acc : int list) : int list =
  match xs with
  | [] -> acc
  | x :: rest -> reverse rest (x :: acc)
[@@ensures "len_list v = len_list xs + len_list acc"]
