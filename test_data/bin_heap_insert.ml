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

let rec ins_tree t mts =
  match mts with
  | [] -> t :: mts
  | t' :: ts' ->
      if rank t < rank t' then t :: mts
      else ins_tree (mylink t t') ts'
  [@@requires "is_tree t"]
  [@@requires "is_binheap mts"]
