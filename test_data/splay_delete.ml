(* =========================================================================
   Splay tree — target: delete
   Type 'bst' activates BST-specific predicates.

   PROVABLE VALID SPECS for delete
   --------------------------------
   (1) "len_bst v <= len_bst t"
       Delete never adds elements.
       Proof chain:
         splay IH  : len_bst (splay x t) = len_bst t
         join  IH  : len_bst (join l r) = len_bst l + len_bst r
         when y=x  : len_bst (join l r) = len_bst t - 1 < len_bst t
         when y≠x  : len_bst (Node(l,y,r)) = len_bst t

   (2) "len_bst v >= len_bst t - 1"
       Delete removes at most one element.
       Same proof chain; when y=x removes exactly one.

   (3) "forall u, mem_bst v u ==> mem_bst t u"
       Result is a subset of the input elements.
       Proof: join spec gives mem_bst(join l r, u) <=> mem_bst l u || mem_bst r u;
       splay spec gives mem_bst(splay x t, u) <=> mem_bst t u;
       dropping root y=x removes it from the set.

   INTERESTING INVALID SPECS (with CEX)
   --------------------------------------
   (A) "len_bst v = len_bst t"
       Size unchanged: false when x is present in t.
       CEX: t = Node(Leaf, k, Leaf), delete k t = Leaf
            => len_bst Leaf = 0 ≠ 1 = len_bst t

   (B) "is_bst t ==> is_bst v"
       BST preserved: FALSE for this join-based delete because join
       appends r at the rightmost position of l without checking order,
       breaking the BST invariant when l and r are non-trivial.
       CEX: t = Node(Node(Leaf,1,Leaf), 2, Node(Leaf,4,Leaf))
            splay 2 t = Node(Node(Leaf,1,Leaf), 2, Node(Leaf,4,Leaf))
            join(Node(Leaf,1,Leaf), Node(Leaf,4,Leaf))
              = Node(Leaf, 1, Node(Leaf,4,Leaf))   <- actually BST here
            More convincing CEX:
            t = Node(Node(Node(Leaf,1,Leaf),3,Leaf), 5, Node(Leaf,7,Leaf))
            delete 5: join(Node(Node(Leaf,1,Leaf),3,Leaf), Node(Leaf,7,Leaf))
              = Node(Node(Leaf,1,Leaf), 3, Node(Leaf,7,Leaf))  <- BST ✓
            The join IS BST-preserving when all(l)<all(r), which holds after
            splaying x to root of a BST. So (B) may actually be VALID for
            BST inputs after all — the simple join works correctly here
            because splay guarantees all(l) < x < all(r) when t is a BST.

   (C) "forall u, mem_bst t u ==> mem_bst v u"
       Elements preserved: false when x is deleted.
       CEX: t = Node(Leaf, k, Leaf), delete k t = Leaf
            mem_bst t k = true, mem_bst Leaf k = false
   ========================================================================= *)

type bst = Leaf | Node of bst * int * bst

(* splay: preserves element count and BST property *)
let rec splay (k : int) (t : bst) : bst =
  (* provable specs:
     [@@ensures "len_bst v = len_bst t"]
     [@@ensures "is_bst t ==> is_bst v"]
     [@@ensures "forall u, mem_bst v u <=> mem_bst t u"] *)
  (* [@@ensures "len_bst v = len_bst t"] = *)
  match t with
  | Leaf -> Leaf
  | Node(l, value, r) ->
      if k = value then
        Node(l, value, r)
      else if k < value then
        (match l with
         | Leaf ->
             Node(l, value, r)
         | Node(ll, lv, lr) ->
             if k = lv then
               Node(ll, lv, Node(lr, value, r))
             else if k < lv then
               (match ll with
                | Leaf ->
                    Node(Leaf, lv, Node(lr, value, r))
                | Node(a, b, c) ->
                    let sl = splay k ll in
                    (match sl with
                     | Leaf ->
                         Node(Leaf, lv, Node(lr, value, r))
                     | Node(lll, llv, lln) ->
                         Node(lll, llv, Node(lln, lv, Node(lr, value, r)))))
             else
               (match lr with
                | Leaf ->
                    Node(ll, lv, Node(Leaf, value, r))
                | Node(a, b, c) ->
                    let sl = splay k lr in
                    (match sl with
                     | Leaf ->
                         Node(ll, lv, Node(Leaf, value, r))
                     | Node(lrl, lrv, lrr) ->
                         Node(Node(ll, lv, lrl), lrv, Node(lrr, value, r)))))
      else
        (match r with
         | Leaf ->
             Node(l, value, r)
         | Node(rl, rv, rr) ->
             if k = rv then
               Node(Node(l, value, rl), rv, rr)
             else if k > rv then
               (match rr with
                | Leaf ->
                    Node(Node(l, value, rl), rv, rr)
                | Node(a, b, c) ->
                    let sr = splay k rr in
                    (match sr with
                     | Leaf ->
                         Node(Node(l, value, rl), rv, rr)
                     | Node(rrl, rrv, rrr) ->
                         Node(Node(Node(l, value, rl), rv, rrl), rrv, rrr)))
             else
               (match rl with
                | Leaf ->
                    Node(Node(l, value, rl), rv, rr)
                | Node(a, b, c) ->
                    let sr = splay k rl in
                    (match sr with
                     | Leaf ->
                         Node(Node(l, value, rl), rv, rr)
                     | Node(rll, rlv, rlr) ->
                         Node(Node(l, value, rll), rlv, Node(rlr, rv, rr)))))
  [@@ensures "forall u, mem_bst v u <==> mem_bst t u"]

(* join l r: merge two trees, keeping all elements.
   Does NOT guarantee BST ordering between l and r. *)
let rec join (l : bst) (r : bst) : bst =
  (* provable specs:
     [@@ensures "len_bst v = len_bst l + len_bst r"]
     [@@ensures "forall u, mem_bst v u <=> (mem_bst l u || mem_bst r u)"] *)
  (* [@@ensures "len_bst v = len_bst l + len_bst r"] = *)
  match l with
  | Leaf -> r
  | Node(ll, lv, lr) ->
      Node(ll, lv, join lr r)
  [@@ensures "forall u, mem_bst v u <==> (mem_bst l u || mem_bst r u)"]

(* Splay x to root, then remove it by joining the two subtrees. *)
let delete (x : int) (t : bst) : bst =
  match t with
  | Leaf -> Leaf
  | Node(a, b, c) ->
      let st = splay x t in
      (match st with
       | Leaf -> Leaf
       | Node(l, y, r) ->
           if y = x then join l r
           else Node(l, y, r))
