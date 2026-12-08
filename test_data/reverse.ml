(* Helper function that builds the reversed list in an accumulator *)
let rec reverse_aux xs acc =
  match xs with
  | [] -> acc
  | x :: xs' -> reverse_aux xs' (x :: acc)

let reverse xs =
  reverse_aux xs []
(* [@@ensures "forall u, mem_list v u <==> mem_list xs u"] *)
