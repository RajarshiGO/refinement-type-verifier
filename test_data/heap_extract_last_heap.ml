type heap =
  | Empty
  | Same of heap * int * heap
  | Diff of heap * int * heap

let rec extract_last_heap h =
  match h with
  | Empty -> Empty
  | Same (l, x, n) ->
      (match l with
       | Empty -> Empty
       | _ ->
           let n' = extract_last_heap n in
           Diff (l, x, n'))
  | Diff (l, x, n) ->
      let l' = extract_last_heap l in
      Same (l', x, n)
[@@requires "is_heap h"]
(* [@@ensures "is_heap v"] *)
