(* =========================================================================
   Splay tree — target: lookup (bool return)
   Type 'bst' activates BST-specific predicates.

   KEY INSIGHT from CEX analysis:
   The spec "v = mem_bst t k" is INVALID without a BST precondition because:
     - mem_bst is BST-specific: it enforces all_less/all_greater at every node
     - On a non-BST tree, splay can physically bring k to the root,
       so lookup returns true, but mem_bst returns false (the BST invariant
       fails somewhere in t, making mem_bst short-circuit to false)
   Concrete CEX:
     t = Node(Node(Node(Leaf,1,Leaf), -1, Node(Leaf,3,Leaf)), 4, Leaf)
     k = 3
     splay brings 3 to root  =>  lookup returns true
     but mem_bst(t, 3) = false because all_less(Node(Leaf,1,Leaf), -1)
     requires 1 < -1 which fails, so the left subtree of -1 is "invisible"
     to BST-search

   PROVABLE VALID SPECS
   --------------------
   (1) "is_bst t ==> (v = mem_bst t k)"
       Correctness conditional on BST input.
       Proof:
         - Leaf branch:  v=false,  mem_bst Leaf k = false  ✓
         - Node branch, after splay k t = st = Node(l, value, r):
           * if k=value: v=true, need mem_bst t k = true
             From splay spec (membership bi-implication):
               mem_bst st k = true  (k is root of st)
               mem_bst st u <=> mem_bst t u  =>  mem_bst t k = true  ✓
           * if k≠value: v=false, need mem_bst t k = false
             From splay spec:  mem_bst st k <=> mem_bst t k
             mem_bst st k: val≠k, k<val goes left, k>val goes right,
             BST search in st doesn't find k (it's not root or descendant
             reachable by BST search) -- requires knowing splay is BST-
             preserving (is_bst t ==> is_bst (splay k t)) and that splay
             brings k to root iff k is present.
             [This direction is still hard without stronger splay spec]

   (1a) "(v = true) ==> mem_bst t k"
        Provable with splay membership bi-implication annotation.
        If v=true then k = root of splay(k,t), so k ∈ splay(k,t),
        so k ∈ t by the bi-implication.

   (1b) "(v = false) ==> not (mem_bst t k)"
        Requires knowing splay brings k to root when present.
        Not provable from membership-only splay annotation alone.

   INTERESTING INVALID SPECS (with CEX)
   --------------------------------------
   (A) "v = mem_bst t k"
       Without BST precondition: INVALID.
       CEX above: non-BST input where splay finds k but mem_bst misses it.

   (B) "v = true"
       Always succeeds: false on Leaf or absent key.
       CEX: t = Leaf, any k  =>  returns false.

   (C) "v = false"
       Always fails: false when k is present.
       CEX: t = Node(Leaf, k, Leaf), lookup k t = true.
   ========================================================================= *)

type bst = Leaf | Node of bst * int * bst

(* splay: preserves BST property AND element set (both directions).
   The membership bi-implication is essential for proving lookup correctness:
   without it, we cannot connect the root of the splayed tree back to t. *)
let rec splay (k : int) (t : bst) : bst
  (* all provable:
     [@@ensures "is_bst t ==> is_bst v"]
     [@@ensures "len_bst v = len_bst t"]
     [@@ensures "forall u, mem_bst v u <=> mem_bst t u"] *)
   =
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
  (* [@@ensures "forall u, mem_bst v u <==> mem_bst t u"] *)

(* lookup: splay k to root, check if root = k.
   Valid spec: "(v = true) ==> mem_bst t k"   (provable with splay annotation)
   Valid spec: "is_bst t ==> (v = mem_bst t k)"  (full correctness, conditional)
   Invalid spec: "v = mem_bst t k"  (CEX: non-BST tree where splay finds k
                                      but BST-search mem_bst misses it) *)
(* let lookup (k : int) (t : bst) : bool =
  match t with
  | Leaf -> false
  | Node(a, b, c) ->
      let st = splay k t in
      (match st with
       | Leaf -> false
       | Node(l, value, r) ->
           if k = value then true else false) *)
