# OCaml refinement-type verifier

The verifier checks OCaml functions against specifications written as
refinement predicates.

- **Input:** an OCaml source file, plus a postcondition about the last
  function in that file.
- **Method:** the function body is type-checked bidirectionally against the
  refinement type `{v : τ | spec}`, where `v` denotes the function's result.
  The resulting verification conditions are discharged with the Z3 SMT
  solver.
- **Output:** each check yields one of three verdicts:
  - **valid**: the postcondition holds for all inputs that satisfy the
    precondition;
  - **invalid**: a concrete counterexample is reported;
  - **unknown**: the solver could not decide within its time budget.

The `test_data/` directory contains about 70 example programs, covering
lists, arrays, heaps, binary search trees, AVL and red-black trees, and
queues.

## Requirements

The project builds against OCaml 5.2.0 with the following opam packages:

| Package | Tested version |
|---|---|
| `dune` | 3.20 |
| `z3` | 4.15.2 (the OCaml bindings to Z3) |
| `ocaml-compiler-libs` | v0.17.0 |

A suitable opam switch can be set up as follows:

```bash
opam switch create 5.2.0 ocaml-base-compiler.5.2.0
```

```bash
eval $(opam env --switch=5.2.0)
```

```bash
opam install dune z3 ocaml-compiler-libs
```

The `z3` package compiles Z3 from source, which can take a considerable time.

## Building

With the switch active, from the project root:

```bash
dune build
```

This produces `_build/default/main.exe`.

The error `Library "z3" not found` means the switch is not active in the
current shell. Running `eval $(opam env --switch=5.2.0)` fixes it.

## Running a check

A check takes a postcondition and a source file:

```bash
dune exec ./main.exe -- "<spec>" <file.ml>
```

The built executable can also be called directly:

```bash
./_build/default/main.exe "<spec>" <file.ml>
```

For example, `test_data/abs.ml` defines:

```ocaml
let abs (x : int) : int =
  if x < 0 then -x else x
```

The postcondition "the result is non-negative" is checked with:

```bash
./_build/default/main.exe "v >= 0" test_data/abs.ml
```

```
{"status": "valid"}
```

## Verdicts

Each check prints a single JSON object to stdout.

| Output | Meaning |
|---|---|
| `{"status": "valid"}` | The postcondition is proved. |
| `{"status": "invalid", "cex": {…}, "sub_spec_score": "k/n"}` | The postcondition fails. `cex` assigns values to the variables involved. |
| `{"status": "unknown", "sub_spec_score": "k/n"}` | Neither proved nor refuted within the time budget. |
| `{"status": "error", "message": "…"}` | The file or the specification could not be parsed or type-checked. |

For example:

```bash
./_build/default/main.exe "mem_list l v" test_data/list_max.ml
```

```
{"status": "invalid", "cex": {"v": "0", "l": "|[]|"}, "sub_spec_score": "0/1"}
```

`list_max` returns `0` on the empty list, so "the result is an element of `l`"
fails for `l = []`.

Notes on the output:

- **Counterexample values are printed in Z3's notation.** For example,
  `|[]|` is the empty list and `(|::| 1 |[]|)` is `[1]`.
- **`sub_spec_score` is reported when a postcondition is not valid.** The
  postcondition is split at its top-level `&&`, and the score gives how many
  of the `n` conjuncts still hold.
- **Each check has a fixed solver budget of 0.4 s.** Queries that need close
  to this budget can give `unknown` on one run and `valid` on another.

## Structure of an input file

An input file is an ordinary OCaml program with contract annotations:

```ocaml
let rec add h x =
  ...
[@@requires "is_heap h"]
[@@ensures "is_heap v"]
```

How the verifier interprets it:

- **Target function.** Only the last top-level function in the file is
  checked. Functions defined before it are helpers.
- **Names in a specification.** `v` denotes the target's result. The
  target's parameters are referred to by name.
- **`[@@requires]` is a precondition.** It is assumed for the target's
  parameters.
- **`[@@ensures]` on a helper** is that helper's postcondition. It is assumed
  at every call to the helper; the helper's body is not re-verified.
- **`[@@ensures]` on the target** serves as the inductive hypothesis.
  - Recursive calls are assumed to satisfy the conjunction of all its
    `[@@ensures]` clauses and of the postcondition being checked.
  - The clauses are **not** checked automatically. Each one is checked by
    passing it on the command line. The hypothesis is only justified once
    every clause has been checked this way.

Because only the target is checked, a specification written for a helper
refers to names the target does not have, and is rejected. In
`test_data/insert_sort.ml`, the helper `insert y xs` comes before the target
`insertsort xs`:

```bash
./_build/default/main.exe "forall u, mem_list xs u || (y = u) ==> mem_list v u" test_data/insert_sort.ml
```

```
{"status": "error", "message": "Parse error: Env.Error: Unbound value y"}
```

## Specification language

Specifications are OCaml boolean expressions, extended with the following:

| Syntax | Meaning |
|---|---|
| `p ==> q`, `p <==> q` | implication, equivalence |
| `forall u, p`, `forall a b, p` | universal quantification over integers |
| `&&`, `\|\|`, `not`, `=`, `<>`, `<`, `<=`, `>`, `>=`, `+`, `-` | as in OCaml |
| `v.(i)` | array element |
| `fst v`, `snd v` | pair components |

Predicates over data structures are generated from the type definitions in
the file:

| Type | Predicates |
|---|---|
| `int list` | `mem_list l u`, `len_list l`, `sorted_list l`, `ord_list l a b` (`a` occurs before `b`) |
| user-defined type `T` | `mem_T t u`, for example `mem_bst`, `mem_heap`, `mem_avl` |
| recognised shapes | `is_heap`, `is_bst`, `is_avl_avl`, `height_avl`, and others in `shape_library.ml` |

The `[@@ensures]` clauses in `test_data/` show which predicates each example
uses. [VOCABULARY.md](VOCABULARY.md) lists every predicate, its meaning, and
the type shapes that produce it.

A `forall` is accepted only at the beginning of a specification. A form such
as `p && (forall u, q)` is rejected with a parse error.

## Running the examples

The commands below assume `dune build` has been run.

Every file in `test_data/` lists correct specifications as `[@@ensures "…"]` lines, either as annotations or commented out as `(* [@@ensures "…"] *)`; the quoted text of a clause about the last function can be copied directly as the `<spec>` argument of the commands below.

**A single specification:**

```bash
./_build/default/main.exe "is_heap v" test_data/heap_add.ml
```

**All `[@@ensures]` clauses in one file:**

```bash
f=test_data/rb_tree.ml; grep -o '@@ensures "[^"]*"' "$f" | sed 's/@@ensures "//; s/"$//' | while IFS= read -r spec; do echo "$spec  ->  $(./_build/default/main.exe "$spec" "$f")"; done
```

**All `[@@ensures]` clauses in all example files.** This takes a few
minutes, and the results are written to `results.txt`:

```bash
for f in test_data/*.ml; do grep -o '@@ensures "[^"]*"' "$f" | sed 's/@@ensures "//; s/"$//' | while IFS= read -r spec; do echo "$f :: $spec  ->  $(./_build/default/main.exe "$spec" "$f")"; done; done | tee results.txt
```

```bash
grep -o '"status": "[a-z]*"' results.txt | sort | uniq -c
```

When reading these results:

- **Clauses attached to helpers produce `Unbound value` errors.** This is
  expected, since only the last function is checked (see above).
- **The `grep` also matches `[@@ensures]` clauses inside comments.**

### Selected examples

| File | Specification | Verdict |
|---|---|---|
| `abs.ml` | `v >= 0` | valid |
| `length.ml` | `v = len_list xs` | valid |
| `list_max.ml` | `forall u, mem_list l u ==> v >= u` | valid |
| `list_max.ml` | `mem_list l v` | invalid (`l = []`) |
| `take.ml` | `len_list v <= len_list xs` | valid |
| `insert_sort.ml` | `forall a b, (ord_list v a b) ==> (b >= a)` | valid |
| `reverse_single.ml` | `len_list v = len_list xs + len_list acc` | valid |
| `reverse_noacc.ml` | `forall u, mem_list v u <==> mem_list xs u` | valid |
| `array_fill.ml` | `forall i, (0 <= i && i < n) ==> v.(i) = x` | valid |
| `heap_add.ml` | `is_heap v` | valid |
| `avl_insert.ml` | `is_avl_avl v` | valid |
| `bst_max.ml` | `mem_bst t v` | invalid (`t = Leaf`) |
| `zip.ml` | `len_list v >= 0` | unknown |

## Inspecting a verification

Two flags print the verifier's reasoning to stderr. The JSON result on stdout
is unchanged. Either flag may appear anywhere on the command line.

### `--verbose`: condensed log

For each path through the function, the log shows:

- the bindings and path conditions (`when …`) in scope;
- each proof obligation `e ⇐ τ`, marked ✓ (proved), ✗ (failed) or
  ? (unknown).

Rule names are omitted. As in normal checking, the log stops at the first
obligation that fails, and prints the SMT query for it.

```bash
./_build/default/main.exe --verbose "forall u, mem_list l u ==> v >= u" test_data/list_max.ml
```

```
l : int list
list_max : l:int list → {v:int | ∀u. mem_list l u ⟹ v ≥ u}
  when l = []
    0 ⇐ {v:int | ∀u. mem_list l u ⟹ v ≥ u}                                      ✓
  h : int
  t : list
  when l = h :: t
    tail_max : {tail_max:int | (∀u. mem_list t u ⟹ tail_max ≥ u) ∧ tail_max = list_max t}
      when h > tail_max
        h ⇐ {v:int | ∀u. mem_list l u ⟹ v ≥ u}                                  ✓
      when ¬(h > tail_max)
        tail_max ⇐ {v:int | ∀u. mem_list l u ⟹ v ≥ u}                           ✓
```

The type of `list_max` in the second line is the inductive hypothesis.
`tail_max` receives it as the type of the recursive call.

### `--explain`: full derivation

This prints the complete typing derivation:

- synthesis `Γ ⊢ e ⇒ τ`, checking `Γ ⊢ e ⇐ τ`, subtyping `Γ ⊢ τ₁ <: τ₂`, and
  the SMT validity queries `⊨ φ`;
- the typing rule applied at each step, and its verdict;
- named contexts `Γᵢ`.

The lines are long, so the output is best viewed without wrapping:

```bash
./_build/default/main.exe --explain "v >= 0" test_data/list_max.ml 2>&1 >/dev/null | less -S
```

## Batch and server modes

Both modes parse the file once and check several specifications in the same
process, which avoids the fixed start-up cost of each run.

**`--batch`** takes the file followed by any number of specifications, and
prints a JSON array:

```bash
./_build/default/main.exe --batch test_data/insert_sort.ml "len_list v = len_list xs" "forall a b, (ord_list v a b) ==> (b >= a)"
```

```
[{"status": "valid"}, {"status": "valid"}]
```

**`--server`** reads one specification per line from stdin, and prints one
JSON result per line until stdin closes:

```bash
printf 'v >= 0\nmem_list l v\n' | ./_build/default/main.exe --server test_data/list_max.ml
```

```
{"status": "valid"}
{"status": "invalid", "cex": {"v": "0", "l": "|[]|"}, "sub_spec_score": "0/1"}
```

## Source layout

| File | Contents |
|---|---|
| `main.ml` | command-line interface: single check, `--batch`, `--server`, `--verbose`, `--explain` |
| `parser_frontend.ml` | OCaml source and `[@@requires]` / `[@@ensures]` annotations → internal AST |
| `ast.ml`, `logic.ml` | expressions, refinement types, logical formulas |
| `typechecker.ml` | bidirectional refinement type checking, verification-condition generation, trace rendering |
| `solver.ml` | Z3 encoding, validity checking, counterexample search |
| `shape_library.ml` | predicate templates for common data structures (heaps, treaps, red-black trees, …) |
| `pretty.ml` | Unicode pretty-printing for the traces |
| `test_data/` | example programs |
