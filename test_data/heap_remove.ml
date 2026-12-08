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
[@@requires "is_heap h"]
[@@ensures "mem_heap h v"]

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
[@@ensures "is_heap v"]

let maximum mheap : int =
  match mheap with
  | Empty -> 0
  | Same (_, x, _) -> x
  | Diff (_, x, _) -> x
[@@requires "is_heap mheap"]
[@@ensures "forall u, mem_heap mheap u ==> (v >= u)"]

let rec descent x h =
  match h with
  | Empty -> Empty
  | Same (l, _, n) ->
      (match l with
       | Empty ->
           Same (Empty, x, Empty)
       | _ ->
           let ml = maximum l in
           let mr = maximum n in
           if x > ml && x > mr then
             Same (l, x, n)
           else if ml > mr then
             let l' = descent x l in
             Same (l', ml, n)
           else
             let n' = descent x n in
             Same (l, mr, n'))
  | Diff (l, _, n) ->
      (match n with
       | Empty ->
           let z = maximum l in
           if x > z then Diff (l, x, Empty)
           else Diff (Same (Empty, x, Empty), z, Empty)
       | _ ->
           let ml = maximum l in
           let mr = maximum n in
           if x > ml && x > mr then
             Diff (l, x, n)
           else if ml > mr then
             let l' = descent x l in
             Diff (l', ml, n)
           else
             let n' = descent x n in
             Diff (l, mr, n'))
[@@requires "is_heap h"]
[@@ensures "is_heap v"]

let remove h =
  match h with
  | Empty -> Empty
  | Same (l, _, _) ->
      (match l with
       | Empty -> Empty
       | _ ->
           let y  = extract_last_val  h in
           let h' = extract_last_heap h in
           descent y h')
  | Diff (_, _, _) ->
      let y  = extract_last_val  h in
      let h' = extract_last_heap h in
      descent y h'
[@@requires "is_heap h"]
(* [@@ensures "is_heap v"] *)
