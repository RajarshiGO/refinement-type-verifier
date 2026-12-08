(* Reverse with no helper and no accumulator.
   If reverse rest = y :: ys, then reverse (x :: rest) = y :: (ys @ [x])
   and ys @ [x] = reverse (x :: reverse ys). *)
let rec reverse (xs : int list) : int list =
  match xs with
  | [] -> []
  | x :: rest ->
      (match reverse rest with
       | [] -> [x]
       | y :: ys -> y :: reverse (x :: reverse ys))
[@@ensures "len_list v = len_list xs"]
[@@ensures "forall u, mem_list v u <==> mem_list xs u"]
