(* Adapted from DOrder's tests/dml/ralist.ml (itself adapted from Xi's DML
   example, http://www.cs.bu.edu/~hwxi/DML/DML/examples/ralist.dml) -- a
   skew-binary random-access list.

   Changes made to fit this project's verifier:
   - Monomorphized 'a ralist -> int ralist (this project has no support for
     genuinely polymorphic ADTs -- every type here is monomorphized).
   - Dropped every `assert`/`main`/`let _ = ...` -- `assert` isn't a
     recognized identifier in this frontend (same class of gap as
     `failwith`, see Unstable_cameleer_vocab/CLAUDE.md's "Known
     spec-writing pitfalls"), and a `unit`-returning driver with no return
     value has nothing for a [@@ensures] clause to state.
   - `lookup`'s `Nil -> assert false` branch (unreachable once `i` is
     properly bounded by its own [@@requires]) is replaced with a dummy
     return value (0), matching this project's own established convention
     for an assert-guarded impossible case.
   - `lookup`'s `One x -> (assert (i = 0); x)` drops the assert -- it never
     affects the return value on the non-failing path, which is all this
     verifier ever models.
   - Dropped `treebal` (DOrder's own balance-invariant checker) -- it
     doesn't fit this project's auto-derived shape-predicate vocabulary
     (mem_/len_/is_bst_/is_avl_ all assume a value field sits alongside a
     node's own recursive children in ONE constructor; `ralist`'s value
     lives in the separate, childless `One` constructor, `Even`/`Odd`
     carry no value field of their own at all) and isn't needed by any of
     the functions kept below.
   - `uncons` is left with its own genuinely non-exhaustive match (no `Nil`
     case) exactly as DOrder wrote it -- confirmed elsewhere this session
     (the avl_insert partial-program investigation) that a missing branch
     alone, with a real [@@requires] ruling out the missing case, does not
     trigger this project's combinatorial-search slowdown; it's fine to
     keep faithful to the original rather than add a dead case.

   Suggested targets for orchestrate.py (see the "ensures" marker comments
   below): `size` is the simplest sanity check (it should equal the
   auto-derived len_ralist by construction). `cons`/`uncons`/`makelist`/
   `revApp`/`reverse2` build up real structural facts. `lookup` is the
   actual point of a RANDOM-ACCESS list -- the property that matters is
   that it returns a genuine member of the list it's given
   (`mem_ralist l v`), gated by an in-bounds [@@requires] since the
   original's own `assert false` on `Nil` makes clear `lookup` was never
   meant to be called out of bounds. Since `lookup`/`reverse2` don't
   themselves call `cons`/`uncons`/`makelist`/`revApp`, this project's own
   reachability pruning (orchestrate.py, default on) will prune whichever
   half of this chain the file's own last declaration doesn't need --
   pass --target explicitly (e.g. --target lookup or --target revApp) to
   pick which half to exercise, or --no-prune to run the whole file
   regardless of the default target. *)

type ralist =
  | Nil
  | One of int
  | Even of ralist * ralist
  | Odd of ralist * ralist

(* ensures *)
let rec size xs =
  match xs with
  | Nil -> 0
  | One x -> 1
  | Even (t1, t2) -> size t1 + size t2
  | Odd (t1, t2) -> size t1 + size t2

(* ensures *)
let rec cons x xs =
  match xs with
  | Nil -> One x
  | One y -> Even (One x, One y)
  | Even (xs', xs'') -> Odd (cons x xs'', xs')
  | Odd (xs', xs'') -> Even (cons x xs'', xs')

(* ensures *)
let rec uncons xs =
  match xs with
  | One x -> (x, Nil)
  | Even (xs', xs'') ->
      let (x, xs') = uncons xs' in
      (x,
       match xs' with
       | Nil -> xs''
       | One y -> Odd (xs'', xs')
       | Even (ys, ys') -> Odd (xs'', xs')
       | Odd (ys, ys') -> Odd (xs'', xs'))
  | Odd (xs', xs'') ->
      let (x, xs') = uncons xs' in
      (x, Even (xs'', xs'))
[@@requires "xs <> Nil"]

(* ensures *)
let rec makelist n =
  if n = 0 then Nil
  else
    let l = makelist (n - 1) in
    cons n l
[@@requires "n >= 0"]

(* ensures *)
let rec revApp xs ys =
  match xs with
  | Nil -> ys
  | One x -> cons x ys
  | Even (a, b) ->
      let (x, xs') = uncons xs in
      revApp xs' (cons x ys)
  | Odd (a, b) ->
      let (x, xs') = uncons xs in
      revApp xs' (cons x ys)

let reverse xs = revApp xs Nil

(* ensures *)
let rec reverse2 xs =
  match xs with
  | Nil -> Nil
  | One x -> One x
  | Even (l, r) -> Even (reverse2 r, reverse2 l)
  | Odd (l, r) -> Odd (reverse2 l, reverse2 r)

(* ensures *)
let rec lookup i l =
  match l with
  | Nil -> 0
  | One x -> x
  | Odd (l1, l2) -> if i mod 2 = 0 then lookup (i / 2) l1 else lookup (i / 2) l2
  | Even (l1, l2) -> if i mod 2 = 0 then lookup (i / 2) l1 else lookup (i / 2) l2
[@@requires "0 <= i && i < size l"]
