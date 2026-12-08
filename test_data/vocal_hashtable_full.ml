(* Faithful (partial) port of VOCaL's real HashTable module
   (github.com/ocaml-gospel/vocal/, src/HashTable.ml + HashTable.mli).

   Real code is a functor over an arbitrary `HashedType` (key equality +
   hash function, with axioms tying them together); inlined here as
   concrete `int` keys with identity hash, the same substitution this
   project's own root-level `vocal_hashtable.ml` already uses (real
   VOCaL's own real-world instantiations are exactly this kind of
   concrete type, so this isn't a loss of generality this port
   introduces on its own).

   Real bucket/table shape (verbatim): `type 'a bucket = Void | More of
   key * 'a * 'a bucket`, `type 'a table = { mutable data: 'a bucket
   array; mutable population: int; init: int }`. Kept `data`/
   `population` (dropped `init`, which real code only uses for `reset`,
   not ported here).

   Real `index h k = (K.hash k) land (Array.length h.data - 1)` — bitwise
   AND against a power-of-two-minus-one, which only works because the
   real code's own `resize`/`power_2_above` machinery guarantees the
   backing array's length is always a power of two. This verifier has no
   bitwise operators at all (confirmed: no `land`/`lxor`/`lsl` anywhere
   in parser_frontend.ml), so `index` here uses `mod` instead — the same
   substitution this project's own root-level `vocal_hashtable.ml`
   already uses, and mathematically equivalent to `land` for this
   specific power-of-two-length case, just not literally the same
   operator.

   Real Gospel model is `key -> 'a list` (the full per-key binding
   *chain*, since `add` on an already-present key doesn't overwrite —
   it shadows, and `remove` only pops the front binding). This port,
   like this project's own existing `vocal_hashtable.ml`, doesn't model
   multiple bindings per key at all — `add`/`remove` here just insert/
   delete a single (k,x) node in the bucket's own recursive structure,
   using this verifier's already-auto-derived `mem_bucket` predicate
   (a real, general ADT membership predicate, not anything invented for
   this file) as the faithful concrete analogue of Gospel's own `mem k h
   = (h.view k <> [])`.

   Real `add`/`increment_population` also triggers an automatic resize
   (rebuild the whole table at double capacity) once population exceeds
   twice the bucket-array length — not attempted here: `resize`'s own
   real implementation recurses over each bucket's chain while mutating
   the NEW array in place across that recursion (`resize_aux`), relying
   on genuine aliasing of the array object across recursive calls rather
   than this verifier's SSA-rebind model (see
   IMPERATIVE_VOCAL_VERIFICATION.md section 8.2) — architecturally out
   of reach the same way VOCaL's real `Queue` (a genuinely mutable,
   aliased singly-linked list) is, not attempted for the same reason. *)

type bucket = Void | More of int * int * bucket

let insert_bucket k x b = More (k, x, b)
[@@ensures "mem_bucket v k"]
[@@ensures "forall k', k' <> k ==> (mem_bucket v k' <==> mem_bucket b k')"]

let rec find_bucket b k =
  match b with
  | Void -> -1
  | More (k', x, rest) -> if k' = k then x else find_bucket rest k
[@@ensures "not (mem_bucket b k) ==> v = -1"]

let rec remove_bucket b k =
  match b with
  | Void -> Void
  | More (k', x, rest) ->
      if k' = k then rest else More (k', x, remove_bucket rest k)
[@@ensures "forall k', k' <> k ==> (mem_bucket v k' <==> mem_bucket b k')"]

type table = { data : bucket array; population : int }

let create cap = { data = Array.make cap Void; population = 0 }
[@@requires "cap >= 1"]
[@@ensures "Array.length v.data = cap"]
[@@ensures "v.population = 0"]

let add h k x =
  let i = k mod (Array.length h.data) in
  let d = h.data in
  d.(i) <- insert_bucket k x d.(i);
  { data = d; population = h.population + 1 }
[@@requires "k >= 0 && Array.length h.data >= 1"]
[@@ensures "Array.length v.data = Array.length h.data"]
[@@ensures "v.population = h.population + 1"]
[@@ensures "mem_bucket (v.data.(k mod (Array.length v.data))) k"]

let remove h k =
  let i = k mod (Array.length h.data) in
  let d = h.data in
  d.(i) <- remove_bucket d.(i) k;
  { data = d; population = h.population - 1 }
[@@requires "k >= 0 && Array.length h.data >= 1 && h.population > 0"]
[@@ensures "Array.length v.data = Array.length h.data"]
[@@ensures "v.population = h.population - 1"]

let find h k = find_bucket h.data.(k mod (Array.length h.data)) k
[@@requires "k >= 0 && Array.length h.data >= 1"]
[@@ensures "not (mem_bucket (h.data.(k mod (Array.length h.data))) k) ==> v = -1"]

(* `mem_bucket` itself (used freely in every ensures clause above) is
   this verifier's own auto-derived Z3 membership predicate — it exists
   only inside spec-string text, not as a real, compilable OCaml value,
   so `mem`'s actual body needs its own genuine recursive implementation
   with matching behavior (confirmed the hard way: calling `mem_bucket`
   directly from real code produces a real OCaml type-checking failure,
   "Parse error: Environment error", since it isn't an identifier that
   exists outside spec text). *)
let rec mem_bucket_real b k =
  match b with
  | Void -> false
  | More (k', _, rest) -> if k' = k then true else mem_bucket_real rest k
[@@ensures "v <==> mem_bucket b k"]

let mem h k = mem_bucket_real h.data.(k mod (Array.length h.data)) k
[@@requires "k >= 0 && Array.length h.data >= 1"]
[@@ensures "v <==> mem_bucket (h.data.(k mod (Array.length h.data))) k"]

let population h = h.population
[@@ensures "v = h.population"]

let length h = h.population
[@@ensures "v = h.population"]
