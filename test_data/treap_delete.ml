(* Treap delete variant — same helpers, delete is the target. *)

type tree = Node of int * int * tree * tree | Leaf

let balance (t : tree) : tree =
  match t with
  | Node (elt, priority, left, right) ->
    (match left with
     | Node (lelt, lpriority, lleft, lright) ->
       (match right with
        | Node (relt, rpriority, rleft, rright) ->
          if lpriority > priority && lpriority >= rpriority then
            Node (lelt, lpriority, lleft, Node (elt, priority, lright, right))
          else if rpriority > priority then
            Node (relt, rpriority, Node (elt, priority, left, rleft), rright)
          else t
        | Leaf ->
          if lpriority > priority then
            Node (lelt, lpriority, lleft, Node (elt, priority, lright, right))
          else t)
     | Leaf ->
       (match right with
        | Node (relt, rpriority, rleft, rright) ->
          if rpriority > priority then
            Node (relt, rpriority, Node (elt, priority, left, rleft), rright)
          else t
        | Leaf -> t))
  | Leaf -> t
[@@ensures "forall u, mem_tree v u <==> mem_tree t u"]
(* [@@ensures "forall u, mem_tree t u ==> mem_tree v u"] *)

let rec delete_root (t : tree) : tree =
  match t with
  | Node (elt, priority, left, right) ->
    (match left with
     | Node (lelt, lpriority, lleft, lright) ->
       (match right with
        | Node (relt, rpriority, rleft, rright) ->
          if lpriority > rpriority then
            Node (lelt, lpriority, lleft,
                  delete_root (Node (elt, priority, lright, right)))
          else
            Node (relt, rpriority,
                  delete_root (Node (elt, priority, left, rleft)),
                  rright)
        | Leaf -> left)
     | Leaf -> right)
  | Leaf -> Leaf
[@@ensures "forall u, mem_tree v u ==> mem_tree t u"]

(* ------------------------------------------------------------------ *)
(*  delete : tree -> int -> tree                                        *)
(*  TARGET FUNCTION.                                                    *)
(*                                                                      *)
(*  Suggested specs to test:                                            *)
(*  Valid   : forall u, mem_tree v u ==> mem_tree t u                  *)
(*  Valid   : forall u, mem_tree t u ==> u = elt || mem_tree v u       *)
(*  Invalid : forall u, mem_tree t u ==> mem_tree v u                  *)
(* ------------------------------------------------------------------ *)
let rec delete (t : tree) (elt : int) : tree =
  match t with
  | Node (elt', priority, left, right) ->
    if elt = elt' then
      delete_root t
    else if elt < elt' then
      let left = delete left elt in
        Node (elt', priority, left, right)
    else
      let right = delete right elt in
        Node (elt', priority, left, right)
  | Leaf -> t
