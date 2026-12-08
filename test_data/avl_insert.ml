type avl =
  | Leaf
  | Node of int * avl * int * avl

let max (a:int) (b:int) =
  if a >= b then a
  else b

let depth tree =
  match tree with
  | Node (d, l, x, n) -> d
  | Leaf -> 0
[@@requires "is_avl_avl tree"]
[@@ensures "v = height_avl tree"]

(* Left-Left rotation *)
let balanceLL nodea =
  match nodea with
  | Node (d, l, x, n) ->
      (match l with
       | Node (lmax, ll, xl, rl) ->
           let rmax = max (depth rl) (depth n) + 1 in
           let cmax = max rmax (depth ll) + 1 in
           Node (cmax, ll, xl, Node (rmax, rl, x, n))
       | Leaf -> nodea)
  | Leaf -> nodea
[@@requires "match nodea with Node (d,l,x,n) -> (match l with Node (lmax,ll,xl,rl) -> (is_avl_avl l) && (is_avl_avl n) && (height_avl l = height_avl n + 1 + 1) && (height_avl ll >= height_avl rl) && (all_less_avl l x) && (all_greater_avl n x) | Leaf -> false) | Leaf -> false"]
[@@ensures "forall u, (mem_avl v u) <==> (mem_avl nodea u)"]
[@@ensures "is_avl_avl v"]

(* Left-Right rotation *)
let balanceLR nodeb =
  match nodeb with
  | Node (d, l, x, n) ->
      (match l with
       | Node (dl, ll, y, lr) ->
           (match lr with
            | Node (dlr, lrl, z, lrr) ->
                let lmax = max (depth ll) (depth lrl) + 1 in
                let rmax = max (depth lrr) (depth n) + 1 in
                let cmax = max lmax rmax + 1 in
                Node (cmax,
                      Node (lmax, ll, y, lrl),
                      z,
                      Node (rmax, lrr, x, n))
            | Leaf -> nodeb)
       | Leaf -> nodeb)
  | Leaf -> nodeb
[@@requires "match nodeb with Node (d,l,x,n) -> (match l with Node (dl,ll,y,lr) -> (match lr with Node (dlr,lrl,z,lrr) -> (is_avl_avl l) && (is_avl_avl n) && (height_avl l = height_avl n + 1 + 1) && (height_avl lr > height_avl ll) && (all_less_avl l x) && (all_greater_avl n x) | Leaf -> false) | Leaf -> false) | Leaf -> false"]
[@@ensures "forall u, (mem_avl v u) <==> (mem_avl nodeb u)"]
[@@ensures "is_avl_avl v"]

(* Right-Right rotation *)
let balanceRR nodec =
  match nodec with
  | Node (d, l, x, n) ->
      (match n with
       | Node (rmax, rl, xr, rr) ->
           let lmax = max (depth l) (depth rl) + 1 in
           let cmax = max lmax (depth rr) + 1 in
           Node (cmax, Node (lmax, l, x, rl), xr, rr)
       | Leaf -> nodec)
  | Leaf -> nodec
[@@requires "match nodec with Node (d,l,x,n) -> (match n with Node (rmax,rl,xr,rr) -> (is_avl_avl l) && (is_avl_avl n) && (height_avl n = height_avl l + 1 + 1) && (height_avl rr >= height_avl rl) && (all_less_avl l x) && (all_greater_avl n x) | Leaf -> false) | Leaf -> false"]
[@@ensures "forall u, (mem_avl v u) <==> (mem_avl nodec u)"]
[@@ensures "is_avl_avl v"]

(* Right-Left rotation *)
let balanceRL noded =
  match noded with
  | Node (d, l, x, n) ->
      (match n with
       | Node (dr, nl, y, nr) ->
           (match nl with
            | Node (dlr, nll, z, nlr) ->
                let lmax = max (depth l) (depth nll) + 1 in
                let rmax = max (depth nlr) (depth nr) + 1 in
                let cmax = max lmax rmax + 1 in
                Node (cmax,
                      Node (lmax, l, x, nll),
                      z,
                      Node (rmax, nlr, y, nr))
            | Leaf -> noded)
       | Leaf -> noded)
  | Leaf -> noded
[@@requires "match noded with Node (d,l,x,n) -> (match n with Node (dr,nl,y,nr) -> (match nl with Node (dlr,nll,z,nlr) -> (is_avl_avl l) && (is_avl_avl n) && (height_avl n = height_avl l + 1 + 1) && (height_avl nl > height_avl nr) && (all_less_avl l x) && (all_greater_avl n x) | Leaf -> false) | Leaf -> false) | Leaf -> false"]
[@@ensures "forall u, (mem_avl v u) <==> (mem_avl noded u)"]
[@@ensures "is_avl_avl v"]

(* Insertion *)
let rec insert t e =
  match t with
  | Node (h, l, x, n) ->
      if e < x then
        let insL = insert l e in
        let dl = depth insL in
        let dr = depth n in
        let bal = dl - dr in
        if bal <> 2 then
          Node (max dr dl + 1, insL, x, n)
        else
          (match l with
           | Node (lh, ll, lx, ln) ->
               if e < lx then
                 balanceLL (Node (dl + 1, insL, x, n))
               else if e > lx then
                 balanceLR (Node (dl + 1, insL, x, n))
               else t
           | Leaf -> Node (dl + 1, insL, x, n))
      else if e = x then
        t
      else
        let insR = insert n e in
        let dr = depth insR in
        let dl = depth l in
        let bal = dl - dr in
        if bal <> -2 then
          Node (max dr dl + 1, l, x, insR)
        else
          (match n with
           | Node (nh, nl, nx, nr) ->
               if e > nx then
                 balanceRR (Node (dr + 1, l, x, insR))
               else if e < nx then
                 balanceRL (Node (dr + 1, l, x, insR))
               else t
           | Leaf -> Node (dr + 1, l, x, insR))
  | Leaf -> Node (1, Leaf, e, Leaf)
[@@requires "is_avl_avl t"]
(*[@@ensures "is_avl_avl v"]
[@@ensures "height_avl v >= height_avl t"]
[@@ensures "height_avl v <= height_avl t + 1"]
[@@ensures "forall u, (((mem_avl v) u) <==> (((mem_avl t) u) || (u = e)))"]*)
