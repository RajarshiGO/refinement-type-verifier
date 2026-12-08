(* Treap — adapted for the refinement-type verifier.
   Type layout: Node of elt * priority * left * right
     field 0 = elt      (key  — used by mem_tree, is_bst)
     field 1 = priority (heap field — used by treap_prio, is_treap)
     field 2 = left subtree
     field 3 = right subtree
   Shape library auto-derives:
     mem_tree, is_bst_tree, all_greater_tree, all_less_tree,
     treap_prio, is_treap
*)

type tree = Node of int * int * tree * tree | Leaf

(* ------------------------------------------------------------------ *)
(*  balance : tree -> tree                                              *)
(*  One-level rotation to restore the max-heap priority invariant.     *)
(*  Membership is exactly preserved (pure rearrangement).              *)
(* ------------------------------------------------------------------ *)
let balance (t : tree) : tree =
  match t with
  | Node (elt, priority, left, right) ->
    (match left with
     | Node (lelt, lpriority, lleft, lright) ->
       (match right with
        | Node (relt, rpriority, rleft, rright) ->
          (* Both children are Nodes *)
          if lpriority > priority && lpriority >= rpriority then
            (* Left child has highest priority — rotate right *)
            Node (lelt, lpriority,
                  lleft,
                  Node (elt, priority, lright, right))
          else if rpriority > priority then
            (* Right child has highest priority — rotate left *)
            Node (relt, rpriority,
                  Node (elt, priority, left, rleft),
                  rright)
          else
            t
        | Leaf ->
          (* Only left child is a Node *)
          if lpriority > priority then
            Node (lelt, lpriority,
                  lleft,
                  Node (elt, priority, lright, right))
          else
            t)
     | Leaf ->
       (match right with
        | Node (relt, rpriority, rleft, rright) ->
          (* Only right child is a Node *)
          if rpriority > priority then
            Node (relt, rpriority,
                  Node (elt, priority, left, rleft),
                  rright)
          else
            t
        | Leaf -> t))
  | Leaf -> t
[@@ensures "forall u, mem_tree v u <==> mem_tree t u"]

(* ------------------------------------------------------------------ *)
(*  delete_root : tree -> tree                                          *)
(*  Remove the root by merging the two subtrees, preserving the        *)
(*  max-heap priority ordering on the way down.                        *)
(*  Membership can only shrink (root element is dropped).              *)
(* ------------------------------------------------------------------ *)
let rec delete_root (t : tree) : tree =
  match t with
  | Node (elt, priority, left, right) ->
    (match left with
     | Node (lelt, lpriority, lleft, lright) ->
       (match right with
        | Node (relt, rpriority, rleft, rright) ->
          (* Both subtrees non-empty: bubble the higher-priority child up *)
          if lpriority > rpriority then
            Node (lelt, lpriority,
                  lleft,
                  delete_root (Node (elt, priority, lright, right)))
          else
            Node (relt, rpriority,
                  delete_root (Node (elt, priority, left, rleft)),
                  rright)
        | Leaf ->
          (* Right subtree empty: left child takes root's place *)
          left)
     | Leaf ->
       (* Left subtree empty: right child takes root's place
          (covers both Leaf-Node and Leaf-Leaf cases) *)
       right)
  | Leaf -> Leaf
[@@ensures "forall u, mem_tree v u ==> mem_tree t u"]

(* ------------------------------------------------------------------ *)
(*  add : tree -> int -> int -> tree                                    *)
(*  Insert (new_elt, new_priority) into the treap.  If new_elt is      *)
(*  already present its priority is updated (if different).            *)
(*                                                                      *)
(*  TARGET FUNCTION.  Spec supplied on command line.                    *)
(*                                                                      *)
(*  Suggested specs to test:                                            *)
(*  Valid   : forall u, mem_tree v u ==> mem_tree t u || u = new_elt  *)
(*  Valid   : forall u, mem_tree t u ==> mem_tree v u                  *)
(*  Invalid : forall u, mem_tree v u ==> mem_tree t u                  *)
(* ------------------------------------------------------------------ *)
let rec add (t : tree) (new_elt : int) (new_priority : int) : tree =
  match t with
  | Node (elt, priority, left, right) ->
    if new_elt = elt then
      (* Element already present — update priority if changed *)
      if new_priority <> priority then
        balance (Node (elt, new_priority, left, right))
      else
        t
    else if new_elt < elt then
      let left = add left new_elt new_priority in
        balance (Node (elt, priority, left, right))
    else
      let right = add right new_elt new_priority in
        balance (Node (elt, priority, left, right))
  | Leaf ->
    Node (new_elt, new_priority, Leaf, Leaf)
