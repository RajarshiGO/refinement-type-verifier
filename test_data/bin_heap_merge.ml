type tree = Node of int * int * tree list
type binheap = tree list

let rank t =
  match t with
  | Node (r, _, _) -> r
(* [@@requires "is_tree t"] *)

let mylink t1 t2 =
  match t1 with
  | Node (r1, x1, c1) ->
      (match t2 with
       | Node (_, x2, c2) ->
           if x1 <= x2 then Node (r1 + 1, x1, t2 :: c1)
           else Node (r1 + 1, x2, t1 :: c2))
(* [@@requires "is_tree t1"] *)
(* [@@requires "is_tree t2"] *)
(* [@@ensures "is_tree v"] *)

(* ensures *)
let rec ins_tree t mts =
  match mts with
  | [] -> t :: mts
  | t' :: ts' ->
      if rank t < rank t' then t :: mts
      else ins_tree (mylink t t') ts'
  [@@requires "is_tree t"]
  [@@requires "is_binheap mts"]
  [@@ensures "is_binheap v"]

(* ensures *)
let rec merge ts1 ts2 =
  match ts1 with
  | [] -> ts2
  | t1 :: ts1' ->
      (match ts2 with
       | [] -> ts1
       | t2 :: ts2' ->
           if rank t1 < rank t2 then t1 :: merge ts1' ts2
           else if rank t2 < rank t1 then t2 :: merge ts1 ts2'
           else ins_tree (mylink t1 t2) (merge ts1' ts2'))
[@@requires "is_binheap ts1"]
[@@requires "is_binheap ts2"]
(* [@@ensures "is_binheap v"] *)
