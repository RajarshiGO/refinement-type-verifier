type bst = Leaf | Node of bst * int * bst

let rec tree_max t =
  match t with
  | Leaf -> assert false
  | Node (lt, x, rt) ->
      match rt with
      | Leaf -> x
      | Node (rlt, rx, rrt) ->
          tree_max rt

let rec delete n t =
  match t with
  | Leaf -> Leaf

  | Node (lt, x, rt) ->
      if x = n then
        match lt with
        | Leaf ->
            (match rt with
             | Leaf -> Leaf
             | Node (rlt, rx, rrt) -> rt)

        | Node (llt, lx, lrt) ->
            match rt with
            | Leaf -> lt
            | Node (rlt, rx, rrt) ->
                let m = tree_max lt in
                Node (delete m lt, m, rt)

      else if n < x then
        Node (delete n lt, x, rt)
      else
        Node (lt, x, delete n rt)
(* [@@ensures "forall u, (mem_bst t u && (u <> n)) ==> mem_bst v u"] *)
