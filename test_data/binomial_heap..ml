type tree = Node of int * int * tree list
type binheap = tree list

let rank t =
  match t with
  | Node (r, _, _) -> r
(* [@@requires "is_tree t"] *)

let root t =
  match t with
  | Node (_, x, _) -> x
(* [@@requires "is_tree t"] *)
(* [@@ensures "mem_tree t v"] *)

let mylink t1 t2 =
  match t1 with
  | Node (r1, x1, c1) ->
      (match t2 with
       | Node (_, x2, c2) ->
           if x1 <= x2 then Node (r1 + 1, x1, t2 :: c1)
           else Node (r1 + 1, x2, t1 :: c2))
[@@requires "is_tree t1"]
[@@requires "is_tree t2"]
[@@ensures "is_tree v"]
[@@ensures "forall u, mem_tree v u ==> (mem_tree t1 u || mem_tree t2 u)"]

let rec ins_tree t mts =
  match mts with
  | [] -> t :: mts
  | t' :: ts' ->
      if rank t < rank t' then t :: mts
      else ins_tree (mylink t t') ts'
[@@requires "is_tree t"]
[@@requires "is_binheap mts"]
[@@ensures "is_binheap v"]
[@@ensures "forall u, mem_binheap v u ==> (mem_tree t u || mem_binheap mts u)"]

(* let insert x ts =
  ins_tree (Node (0, x, [])) ts
[@@requires "is_binheap ts"]
[@@ensures "is_binheap v"]
[@@ensures "mem_binheap v x"] *)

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
[@@ensures "is_binheap v"]
[@@ensures "forall u, mem_binheap v u ==> (mem_binheap ts1 u || mem_binheap ts2 u)"]

(* remove_min_tree split into val/rest — tuple return not supported *)
let rec remove_min_tree_val ts =
  match ts with
  | [] -> Node (0, 0, [])
  | t :: ts' ->
      (match ts' with
       | [] -> t
       | _ ->
           let t' = remove_min_tree_val ts' in
           if root t <= root t' then t else t')
(* [@@requires "is_binheap ts && not (ts = [])"]
[@@ensures "is_tree v"]
[@@ensures "forall u, mem_tree v u ==> mem_binheap ts u"] *)

let rec remove_min_tree_rest ts =
  match ts with
  | [] -> []
  | t :: ts' ->
      (match ts' with
       | [] -> []
       | _ ->
           let t' = remove_min_tree_val ts' in
           if root t <= root t' then ts'
           else t :: remove_min_tree_rest ts')
[@@requires "is_binheap ts"]
[@@ensures "is_binheap v"]
[@@ensures "forall u, mem_binheap v u ==> mem_binheap ts u"]

(* reverse: now uses local recursive function — supported after the fix *)
(* let reverse (l : tree list) : tree list = *)
let reverse l =
  let rec aux (us : tree list) (ys : tree list) =
    match us with
    | [] -> ys
    | x :: zs -> aux zs (x :: ys)
  [@@ensures "forall u, mem_tree_list v u ==> (mem_tree_list us u || mem_tree_list ys u)"]
  in
  aux l []
[@@requires "is_binheap l"]
[@@ensures "is_binheap v"]
[@@ensures "forall u, mem_tree_list v u ==> mem_tree_list l u"]
(* let rec aux (us : tree list) (ys : tree list) =
  match us with
  | [] -> ys
  | x :: zs -> aux zs (x :: ys)
[@@ensures "forall u, mem_tree_list v u = (mem_tree_list us u || mem_tree_list ys u)"]

let reverse (l : tree list) = aux l []
[@@requires "is_binheap l"] *)

let find_min ts =
  match ts with
  | [] -> 0
  | _ ->
      let t = remove_min_tree_val ts in
      root t
[@@requires "is_binheap ts"]
(* [@@ensures "mem_binheap ts v || v = 0"]  *)

(* let delete_min ts =
  match ts with
  | [] -> []
  | _ ->
      let t   = remove_min_tree_val ts in
      let ts2 = remove_min_tree_rest ts in
      (match t with
       | Node (_, _, ts1) ->
           merge (reverse ts1) ts2)
[@@requires "is_binheap ts"] *)
(* [@@ensures "is_binheap v"] *)
