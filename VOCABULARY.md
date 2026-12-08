# Specification vocabulary

Specifications may use predicates and measures over data structures, such as
`mem_list l u`, `is_bst t` or `height_avl t`. These are not written by hand.
When a file is loaded, the verifier inspects each type definition and derives
the predicates that fit its shape. They are encoded as recursive functions for
Z3. This document lists:

- the operations that are always available;
- the predicates derived for every data type;
- the additional predicates derived for particular shapes: lists, binary
  search trees, AVL trees, heaps, red-black trees, and so on.

A predicate name that was not derived for any type in the file is rejected:

```
{"status": "error", "message": "Parse error: Env.Error: Unbound value height_tree"}
```

The definitions live in `solver.ml` (`derive_shape_predicates`) and
`shape_library.ml` (`load_for_adt` and the `detect_*` / `derive_*`
functions).

## Naming

### Type suffix

Derived names have the form `<predicate>_<type>`, where `<type>` is the
Z3 name of the type:

| OCaml type | Suffix | Example |
|---|---|---|
| `int list` | `list` | `mem_list l u` |
| user type `bst` | `bst` | `mem_bst t u` |
| user type `my_list` | `my_list` | `len_my_list xs` |
| `(int * int) list` | `pair_int_int_list` | `mem_pair_pair_int_int_list xs a b` |

Several predicates also have a **bare alias** without the suffix, for example
`is_bst`, `is_avl`, `is_heap`, `sorted`. The aliases are listed with each
family below.

- An alias such as `is_bst` or `is_avl` refers to the last matching type in
  the file.
- An alias from the heap library (`is_heap`, `heap_max`, …) refers to the
  first matching type.

In a file with more than one matching type, the suffixed name is the
unambiguous choice.

### Element fields

Most predicates talk about the integers stored in a structure. Each
constructor has at most one **element** field; any other `int` field is
bookkeeping (a height, rank or priority). Every predicate, including the heap
and treap families, uses the same element field. For a constructor with
several `int` fields it is chosen as follows:

1. If the type name contains `avl`, the first `int` field is the stored
   height and the next one is the element.
2. Otherwise, an `int` field placed between two recursive fields is the
   element. In `Node of tree * int * tree * int`, the first `int` is the
   element.
3. Otherwise, if the constructor holds a list of its own type (binomial and
   pairing heaps), the last `int` field is the element. In
   `Node of int * int * tree list` (rank, root, children), the root is.
4. Otherwise, if the constructor has two or more subtrees, the layout is
   ambiguous: `N of int * int * h * h` is a leftist heap (rank, value) or a
   treap (key, priority). The last `int` is the element if the file's
   specifications use a heap or leftist-heap predicate (`is_heap`,
   `heap_max`, `is_min_heap`, `heap_min`, `is_leftist`, `leftist_min`) and no
   treap predicate; otherwise the first.
5. Otherwise, the first `int` field is the element. In
   `More of int * int * bucket` (key, value), the key is.

A constructor with a single `int` field uses that field.

### Name-based heuristics

Two shapes are recognised partly by the type's name:

- **`avl`** anywhere in the name (case-insensitive) enables the AVL predicates
  and rule 1 above.
- **`avl` or `bst`** in the name makes `ord_<type>` follow in-order traversal
  instead of the ancestor relation (see below).

### Which families are kept

A type can match several shape families at once. `type tree = Leaf | Node of
int * tree * tree`, for example, is simultaneously a candidate binary search
tree, max-heap, min-heap and Braun tree.

If the specifications of the file mention one or more of these families, only
the mentioned families are derived. The specifications are all
`[@@requires]` / `[@@ensures]` clauses and the command-line specification. If
none are mentioned, all matching families are derived.

## Always available

These do not depend on any type definition.

| Syntax | Meaning |
|---|---|
| `+`, `-`, `*`, `/`, `mod` | integer arithmetic |
| `=`, `<>`, `<`, `<=`, `>`, `>=` | comparisons |
| `&&`, `\|\|`, `not`, `==>`, `<==>` | logical connectives |
| `forall u, p`, `forall a b, p` | universal quantification over integers; only at the start of a specification |
| `if c then a else b` | conditional expression |
| `match x with C (a, b) -> p \| D -> q` | case analysis on a constructor |
| `fst p`, `snd p` | pair components |
| `r.field` | record field |
| `a.(i)`, `Array.get a i` | array element |
| `Array.length a` | array length |

For example, `test_data/vocal_vector_push.ml` states
`v.size = a.size + 1` and `v.data.(a.size) = x` for a record
`{ size : int; data : int array }`.

## Predicates for every data type

Every algebraic data type in the file receives the following, including the
built-in `int list` (with suffix `list`).

| Predicate | Type | Meaning |
|---|---|---|
| `mem_T t u` | `T → int → bool` | `u` is an element of `t`: it occurs in a data field somewhere in `t` |
| `len_T t` | `T → int` | number of elements of `t` (for a list, its length; for a tree, its number of nodes) |
| `cardinal_T t` | `T → int` | same function as `len_T` |
| `occ_T t u` | `T → int` | number of occurrences of `u` in `t` |
| `ord_T t a b` | `T → int → int → bool` | `a` comes before `b` in `t` (see below) |
| `all_less_T t b` | `T → int → bool` | every element of `t` is `< b` |
| `all_greater_T t b` | `T → int → bool` | every element of `t` is `> b` |
| `all_ge_T t b` | `T → int → bool` | every element of `t` is `≥ b` |

The meaning of "before" in `ord_T t a b` depends on the shape:

- **List-like types:** `a` occurs at an earlier position than `b`.
- **Trees in general:** `a` is stored at a node that is a proper ancestor of a
  node storing `b`.
- **Types whose name contains `bst` or `avl`:** `a` precedes `b` in an
  in-order traversal (left subtree, node, right subtree).

All of these are false or zero on an empty structure, except `all_less`,
`all_greater` and `all_ge`, which are true on an empty structure.

## Lists

An `int list`, or any user type with one constant constructor and one
constructor holding one data `int` and one recursive field (for example
`type my_list = Nil | Cons of int * my_list`), additionally receives:

| Predicate | Meaning |
|---|---|
| `sorted_T l` | `l` is in non-decreasing order; duplicates are allowed, so `[1; 1]` is sorted. Alias: `sorted` |

Examples from `test_data/`:

```
len_list v = len_list xs                              (length.ml)
forall u, mem_list v u <==> mem_list xs u             (reverse_noacc.ml)
forall a b, (ord_list v a b) ==> (b >= a)             (insert_sort.ml)
sorted_list v                                         (listset.ml)
```

## Binary trees

A type is a **binary tree** for these purposes if some constructor holds
exactly one data `int` and exactly two recursive fields, such as
`type bst = Leaf | Node of bst * int * bst`. Such a type receives:

| Predicate | Meaning |
|---|---|
| `is_bst_T t` | `t` is a binary search tree: at every node, all elements of the left subtree are `<` the node's value and all elements of the right subtree are `>` it (strict, so no duplicates). Alias: `is_bst` |
| `ord_left_T t a b` | some node of `t` stores `a`, and `b` occurs in its left subtree. Alias: `ord_left` |
| `ord_right_T t a b` | some node of `t` stores `a`, and `b` occurs in its right subtree. Alias: `ord_right` |
| `cross_T t a b` | some node of `t` has `a` in its left subtree and `b` in its right subtree. Alias: `cross` |

`mem_T` on these types is plain membership, also for types whose name
contains `bst`. It does not assume that `t` is ordered; a property that
relies on ordering should also state `is_bst`. The ordering fact for `cross`
is written with `is_bst` in the hypothesis:
`forall a b, (is_bst v && cross_bst v a b) ==> a < b`. Without it, the
verifier cannot derive `a < b` from preconditions about subtrees alone and
reports `unknown`.

Examples:

```
forall u, mem_bst v u <==> (mem_bst tree u || u = x)  (bst_insert.ml)
is_bst t ==> is_bst v                                 (splay_lookup.ml)
len_bst v = len_bst t                                 (splay_lookup.ml)
```

## AVL trees

A type whose name contains `avl` and which has a constructor holding a stored
height, one data `int` and two subtrees, such as

```ocaml
type avl = Leaf | Node of int * avl * int * avl   (* height, left, value, right *)
```

receives the binary-tree predicates above and also:

| Predicate | Meaning |
|---|---|
| `height_T t` | the structural height of `t`: `0` for a leaf, `1 + max` of the children's heights otherwise. The stored height field is ignored. |
| `is_avl_T t` | `t` is an AVL tree: at every node both subtrees are AVL trees, their heights differ by at most 1, the ordering of `is_bst` holds, and the stored height equals `height_T` of the node. Alias: `is_avl` |

The stored height is not an element: `mem_avl (Node (3, Leaf, 5, Leaf)) 3` is
false. Because the stored height is checked, `is_avl_avl` fails on a node
whose height field is wrong.

Examples (`avl_insert.ml`):

```
is_avl_avl v
height_avl v >= height_avl t
height_avl v <= height_avl t + 1
forall u, (((mem_avl v) u) <==> (((mem_avl t) u) || (u = e)))
```

## Heaps

### Binary heaps and Braun trees

A type with exactly one constant constructor, whose other constructors each
hold at least one `int` and exactly two recursive fields, and no fields of
other user-defined types, is recognised as a binary heap. An example is
`type heap = Empty | Same of heap * int * heap | Diff of heap * int * heap`.
The **last** `int` field of a constructor is taken as the node's value. The
type receives:

| Predicate | Meaning |
|---|---|
| `is_heap t` | max-heap order: every node's value is `≥` the root value of each non-empty child |
| `heap_max t` | the root value of `t` (`0` for an empty heap); the maximum when `is_heap t` holds |
| `is_min_heap t` | min-heap order: every node's value is `≤` the root value of each non-empty child |
| `heap_min t` | the root value of `t` (`0` for an empty heap); the minimum when `is_min_heap t` holds. Alias: `minimum_T` |
| `is_braun_T t` | Braun balance: at every node, the size of the left subtree equals the size of the right subtree or exceeds it by 1. Alias: `is_braun` |
| `size_T t` | number of nodes of `t`. Alias: `size` |

The bare names `is_heap`, `heap_max`, `is_min_heap` and `heap_min` belong to
the first heap-shaped type in the file.

Examples:

```
is_heap v                                             (heap_add.ml)
forall u, mem_heap v u <==> (mem_heap h u || u = x)   (heap_add.ml)
is_min_heap v                                         (heap_dorder.ml)
is_braun_tree t                                       (braun_tree.ml)
```

### Pairing heaps

A type with one constant constructor and one constructor holding an `int` and
a list of the same type, such as `type heap = Empty | Node of int * heap
list`, receives:

| Predicate | Meaning |
|---|---|
| `mem_T_list hs u` | `u` is an element of some heap in the list `hs` |
| `is_heap t` | min-heap order: the root is `≤` every element of every child heap |
| `is_heap_list_T hs` | every heap in `hs` satisfies `is_heap` |
| `minimum_T t` | the root value of `t` |

Here `is_heap` is **min**-ordered, unlike `is_heap` for binary heaps.
`mem_T` and `len_T` count elements of the child list as well.

### Binomial heaps

A type with a single constructor holding at least one `int` and a list of the
same type, such as `type tree = Node of int * int * tree list` (rank, root,
children), receives:

| Predicate | Meaning |
|---|---|
| `mem_T_list ts u` | `u` is an element of some tree in the list `ts`. Alias: `mem_binheap` |
| `is_heap_T t` | the tree is heap-ordered; the root is the last `int` field. Alias: `is_tree` |
| `is_binheap ts` | every tree in the list `ts` satisfies `is_heap_T` |

Examples (`binomial_heap..ml`):

```
is_binheap v
forall u, mem_binheap v u ==> (mem_binheap ts1 u || mem_binheap ts2 u)
```

### Leftist heaps

A type with one constant constructor, whose other constructors each hold two
`int` fields and two recursive fields, such as
`type lh = E | N of int * int * lh * lh`, receives the predicates below. The
value is the element field and the other `int` is the rank. With the
`rank * value * l * r` layout shown, the value is the last `int` as long as
the file's specifications use a leftist-heap or heap predicate (rule 4
above).

| Predicate | Meaning |
|---|---|
| `is_leftist_T t` | both subtrees are leftist heaps; min-heap order on values; rank of the right subtree `≤` rank of the left; stored rank = rank of the right subtree + 1. Alias: `is_leftist` |
| `leftist_min_T t` | the root value (`0` for an empty heap). Alias: `leftist_min` |

## Treaps

A type with one constant constructor and one constructor holding two `int`
fields and two recursive fields receives the predicates below. The key is the
element field and the other `int` is the priority. Both of these layouts work:

```ocaml
type tp = Leaf | Node of tp * int * tp * int     (* left, key, right, priority *)
type tree = Leaf | Node of int * int * tree * tree (* key, priority, left, right *)
```

The second layout is read this way as long as the file's specifications do
not use heap or leftist-heap predicates (rule 4 above). The type receives:

| Predicate | Meaning |
|---|---|
| `is_treap_T t` | `is_bst_T t` on keys, both subtrees are treaps, and each non-empty child's priority is `≤` the parent's (max-heap on priorities). Alias: `is_treap` |
| `treap_prio_T t` | the priority at the root (`0` for an empty tree). Alias: `treap_prio` |

## Red-black trees

A type with one constant constructor and one constructor holding a colour, one
`int` and two recursive fields is recognised as a red-black tree. An example
is

```ocaml
type color = Red | Black
type tree = Empty | Node of color * tree * int * tree
```

The colour may be a `bool` (`true` = red) or a user type named `color` or
`colour` (constructor `R` or `Red` = red). The type receives the binary-tree
predicates and also:

| Predicate | Meaning |
|---|---|
| `is_rbtree_T t` | BST order, no red node has a red child, and every path from the root to a leaf has the same number of black nodes. The colour of the root is not constrained. Alias: `is_rbtree` |
| `black_height_T t` | number of black nodes on a path from the root to a leaf. Alias: `black_height` |

## Pairs and lists of pairs

A list of pairs is a separate type, for example `pair_int_int_list` for
`(int * int) list`. It receives the general predicates over the pairs, and
also:

| Predicate | Meaning |
|---|---|
| `mem_pair_T xs a b` | the pair `(a, b)` is an element of `xs` |

For example, with `T = pair_int_int_list` (`zip.ml`):

```
forall a b, mem_pair_pair_int_int_list v a b ==> mem_list xs a && mem_list ys b
```
