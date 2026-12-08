(* =========================================================================
   Splay tree — target: add
   Type 'bst' activates BST-specific predicates.

   PROVABLE VALID SPECS for add
   ----------------------------
   (1) "is_bst t ==> is_bst v"
       If input is a BST, output is a BST.
       Proof chain:
         add_tree IH : is_bst t  ==> is_bst (add_tree x t)
         splay    IH : is_bst t' ==> is_bst (splay x t')
         compose     : is_bst t  ==> is_bst (add x t)

   (2) "len_bst v <= len_bst t + 1"
       At most one element added (x already present => same size).
       Proof: add_tree adds ≤1; splay preserves count.

   (3) "len_bst v >= len_bst t"
       Add never removes elements.

   (4) "forall u, mem_bst v u ==> (mem_bst t u || (u = x))"
       Result contains only elements of t plus possibly x.

   (5) "forall u, mem_bst t u ==> mem_bst v u"
       Add preserves all existing elements.

   INTERESTING INVALID SPECS (with CEX)
   -------------------------------------
   (A) "is_bst v"
       Unconditional BST: false when input is not a BST.
       CEX: t = Node(Node(Leaf,5,Leaf), 3, Leaf)  (not a BST)

   (B) "len_bst v = len_bst t"
       Size unchanged: false when x is new.
       CEX: t = Leaf, x = k  =>  len_bst(Node(Leaf,k,Leaf)) = 1 ≠ 0

   (C) "forall u, mem_bst v u <=> mem_bst t u"
       Elements unchanged: false (x is added).
       CEX: t = Leaf, x = k  =>  mem_bst(result, k) = true,
                                  mem_bst(Leaf, k) = false
   ========================================================================= *)

type bst = Leaf | Node of bst * int * bst

(* splay preserves BST property; used as trusted helper *)
let rec splay (k : int) (t : bst) : bst =
  (* provable specs:
     [@@ensures "is_bst t ==> is_bst v"]
     [@@ensures "len_bst v = len_bst t"]
     [@@ensures "forall u, mem_bst v u <=> mem_bst t u"] *)
  (* [@@ensures "is_bst t ==> is_bst v"] = *)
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

(* add_tree: plain BST insert, preserves BST property *)
let rec add_tree (x : int) (t : bst) : bst =
  (* provable specs:
     [@@ensures "is_bst t ==> is_bst v"]
     [@@ensures "len_bst v >= len_bst t"]
     [@@ensures "len_bst v <= len_bst t + 1"]
     [@@ensures "forall u, mem_bst t u ==> mem_bst v u"]
     [@@ensures "forall u, mem_bst v u ==> (mem_bst t u || (u = x))"] *)
  (* [@@ensures "is_bst t ==> is_bst v"] = *)
  match t with
  | Leaf ->
      Node(Leaf, x, Leaf)
  | Node(l, value, r) ->
      if value = x then
        Node(l, value, r)
      else if x < value then
        let l' = add_tree x l in
        Node(l', value, r)
      else
        let r' = add_tree x r in
        Node(l, value, r')

(* add: BST insert followed by splay-to-root *)
(* let add (x : int) (t : bst) : bst =
  let t' = add_tree x t in
  splay x t' *)
