type heap =
  | Empty
  | Same of heap * int * heap
  | Diff of heap * int * heap

let rec extract_last_val h =
  match h with
  | Empty -> 0
  | Same (l, x, n) ->
      (match l with
       | Empty -> x
       | _ -> extract_last_val n)
  | Diff (l, x, n) ->
      ignore (x, n);
      extract_last_val l
(* [@@requires "len_heap h > 0"] *)
[@@requires "is_heap h"]
(* [@@ requires "h != Empty"] *)
(* [@@ensures "mem_heap h v"] *)
