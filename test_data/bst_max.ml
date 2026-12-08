type bst = Leaf | Node of bst * int * bst

let rec tree_max t =
  match t with
  | Leaf -> assert false
  | Node (lt, x, rt) ->
      match rt with
      | Leaf -> x
      | Node (rlt, rx, rrt) ->
          tree_max rt
  [@@requires "is_bst t"]
  (* [@@ensures "mem_bst t v"] *)
