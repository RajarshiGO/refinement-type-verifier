type avl =
  | Leaf
  | Node of int * avl * int * avl

(* let rec find_min t =
  match t with
  | Leaf -> 0
  | Node (h, l, x, r) ->
      (match l with
       | Leaf -> x
       | Node (lh, ll, lx, lr) -> find_min l) *)

let rec find_min t =
  match t with
  | Leaf -> 0 (* Unreachable due to requires clause *)
  | Node (_, l, x, _) ->
    (match l with
     | Leaf -> x
     | Node (_, _, _, _) -> find_min l)
  [@@requires "is_avl_avl t"]
(* [@@ensures "forall u, mem_avl t u ==> ((v <= u) && mem_avl t v)"] *)
(* The clause above holds but currently gives "unknown". "mem_avl t v" alone
   is false: for t = Leaf the result is 0. *)
