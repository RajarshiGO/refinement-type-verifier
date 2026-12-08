(* ============================================================================ *)
(* SOLVER: Debug Version V2 *)
(* ============================================================================ *)

open Z3
open Z3.Solver
open Ast

let verbose = false
let log fmt = Printf.ksprintf (fun s -> if verbose then (print_string s; flush stdout)) fmt

(* Temporary diagnostic timing, gated on an env var so it's a true no-op
   (not even the env lookup cost matters here) unless explicitly enabled.
   Prints to STDERR specifically so it can never corrupt --server mode's
   stdout JSON protocol regardless of whether this is left enabled. *)
let profile_timing = try Sys.getenv "PROFILE_TIMING" = "1" with Not_found -> false
let profile_t0 = Unix.gettimeofday ()
let profile_log fmt =
  Printf.ksprintf (fun s ->
    if profile_timing then
      Printf.eprintf "[PROFILE %8.4f] %s\n%!" (Unix.gettimeofday () -. profile_t0) s
  ) fmt

let cfg = [("model", "true"); ("proof", "false")]
let ctx = mk_context cfg
let solver = mk_solver ctx None
(* Alias to Logic so shape_library writes go here too; reset() clears it along with solver. *)
let axiom_registry = Logic.axiom_registry

(* Concatenation of every @@requires/@@ensures raw string across the WHOLE
   program (not just the one spec being checked) — set once by
   Typechecker.verify, before any register_adt call, so it's available
   the first time any type gets registered. Used to decide which
   auto-detected shape family a structurally-ambiguous type "really is"
   (see register_adt's own comment) — a shape family's own predicate
   name (e.g. "is_bst_heap", "is_min_heap") has to be a literal
   identifier a human would type into a @@requires/@@ensures string to
   reference it, so a plain substring search against this corpus is a
   reliable (if coarse) signal of whether the program's specs actually
   care about that family. *)
let specs_corpus : string ref = ref ""
let mentions_predicate (name : string) : bool =
  try ignore (Str.search_forward (Str.regexp_string name) !specs_corpus 0); true
  with Not_found -> false

(* Force Z3 to finalize the current define-funs-rec group by making a
   trivial query. After this, any newly registered functions start a
   fresh group and don't get mixed with previous helpers. Moved up here
   (was originally defined much later, right before assert_spec_axiom,
   its only prior caller) so register_adt can also call it — see
   register_adt's own call site for why. *)
let flush_rec_group () =
  let tmp = Solver.mk_solver ctx None in
  Solver.add tmp [Boolean.mk_true ctx];
  ignore (Solver.check tmp [])

(* Cached view of solver's own assertions, for callers (currently just
   typechecker.ml's check_implication) that need the persistent solver's
   accumulated helper definitions as extra_assertions on every call.
   Z3.Solver.get_assertions rebuilds the full expression list from
   scratch every time it's called — expensive on its own, and called
   from every single check_implication invocation (there can be many per
   function body), on a solver whose assertion count only ever grows.
   get_num_assertions is a cheap count-only query; only pay for the full
   rebuild when that count has actually changed since the last call.
   Confirmed this mattered: on data/heap_add.ml's `add`, this accounted
   for roughly half of a ~2s-vs-0.2s overhead gap against a prior,
   unmodified copy of this verifier that had no equivalent call at all. *)
let cached_solver_assertions_count = ref (-1)
let cached_solver_assertions : Z3.Expr.expr list ref = ref []
let cache_hits = ref 0
let cache_misses = ref 0
let get_solver_assertions_cached () =
  let n = Z3.Solver.get_num_assertions solver in
  if n <> !cached_solver_assertions_count then begin
    incr cache_misses;
    cached_solver_assertions := Z3.Solver.get_assertions solver;
    cached_solver_assertions_count := n
  end else incr cache_hits;
  !cached_solver_assertions

(* ---- Relevance filtering for axiom_registry (see check_validity) ----
   Collect the names of all declared function/constant symbols appearing
   anywhere in [e] (recursing through quantifier bodies). Best-effort: if
   traversal hits something unexpected, that subtree just contributes no
   names (never raises out of this function), so the filter below degrades
   to "keep" rather than crashing. *)
let collect_decl_names (e : Z3.Expr.expr) : string list =
  (* Numeral literals (e.g. the "0" in "mem_list front 0") are represented
     by Z3 as 0-ary applications whose func_decl NAME is the sort's own
     name — confirmed directly via the Python API: IntVal(0).decl().name()
     returns "Int", not anything identifying the literal. Falling through
     to the generic get_func_decl/get_name path below for a numeral was
     therefore contributing the string "Int" as if it were a real declared
     symbol, to EVERY formula containing an integer literal — which is
     nearly all of them. Two completely unrelated axioms (e.g. a list
     membership query and a totally disjoint array-length-nonneg lemma)
     would then spuriously "share a subject" purely because both happen to
     use an integer literal somewhere, making filter_relevant_axioms treat
     the unrelated one as relevant. Confirmed this is exactly what caused
     a real soundness bug: data/lazyqueue_head.ml's `mem_list front 0`
     AND its literal negation `not (mem_list front 0)` both verified as
     "valid" — traced to the array-length axiom being pulled in this way,
     which (independently reproduced in bare Z3, no project code) flips a
     genuinely-SAT countermodel to a spurious UNSAT under both mbqi=true
     and mbqi=false once present. Skip numerals entirely — they're
     literal values, not declared subjects, and contribute no meaningful
     name for relevance-matching purposes.

     Ported in isolation from a newer copy of this file
     (R2_updated/utils/verifier/solver.ml) that also carries a more
     aggressive directed-reachability-graph replacement for
     filter_relevant_axioms's body — deliberately NOT ported alongside
     this, since a direct before/after sweep across every data/*.ml
     function here showed that replacement causes spurious "invalid"
     verdicts with unsound counterexamples (e.g. data/heap_max.ml's
     `maximum` got a CEX claiming `mem_heap (Same Empty 0 Empty) 1 =
     true`, which is false — that heap only contains 0) on several
     previously-valid specs in this codebase's own test suite. This
     numeral fix alone is independently confirmed correct and doesn't
     touch that reachability logic at all. *)
  (* Memoized per top-level call (fresh `visited` table each invocation) —
     same rationale as add_ground_adt_instances's identical fix: Z3
     expressions are a hash-consed DAG, so a shared subterm reachable via
     multiple paths otherwise gets its whole subtree re-walked once per
     path, exponential in sharing depth. This function is on an even
     hotter path (every check_validity/check_validity_simple query, via
     filter_relevant_axioms). Safe to dedup: the result only ever feeds
     List.mem/List.exists membership checks, never examined for
     multiplicity. The memo table is local to *this* top-level call, not
     shared across separate calls (e.g. not_f vs. each candidate axiom)
     — cross-call sharing would risk one expression's scan seeing a node
     already marked visited by an unrelated expression's own scan (both
     draw from the same hash-consed context), silently under-reporting
     its names. *)
  let visited : (int, unit) Hashtbl.t = Hashtbl.create 64 in
  let rec go e =
    let id = try Z3.AST.get_id (Z3.Expr.ast_of_expr e) with _ -> -1 in
    if id >= 0 && Hashtbl.mem visited id then []
    else begin
      if id >= 0 then Hashtbl.replace visited id ();
      if Z3.Expr.is_numeral e then []
      else
      try
        let fd   = Z3.Expr.get_func_decl e in
        let name = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
        let args = Z3.Expr.get_args e in
        name :: List.concat_map go args
      with _ ->
        (try
           let q = Z3.Quantifier.quantifier_of_expr e in
           go (Z3.Quantifier.get_body q)
         with _ -> [])
    end
  in
  go e

(* Filter [axioms] (drawn from axiom_registry) to those "relevant" to
   [not_f]: axioms sharing at least one non-shape-predicate declared symbol
   (a helper function like remove_min_tree_val/merge/mylink, a datatype
   constructor/selector, or a free constant) with not_f. Axioms mentioning
   ONLY shape predicates (mem_*, is_*, ord_*, len_*, sorted_*, all_*, ...) —
   e.g. generic BST/AVL/treap bridges — have no determinable "subject" and
   are kept unconditionally, preserving prior behavior for those.

   Rationale: a helper-spec axiom whose subject function does not occur in
   not_f cannot possibly be needed to (dis)prove not_f. Yet empirically,
   such an axiom can — via define-funs-rec over a mutually-recursive
   datatype — cause Z3 to return a spurious UNSAT for a genuinely-SAT not_f,
   even with mbqi=false and even though E-matching never produces a ground
   application of the irrelevant subject function. Excluding such axioms is
   therefore a strict improvement: it can only eliminate spurious UNSATs,
   never introduce new unsoundness (we never *remove* something not_f
   actually depends on). *)
(* Maps a constructor's selector/recognizer Z3 symbol names back to the
   constructor's own name (e.g. "Node_f1" -> "Node", and whatever Z3 names
   the recognizer for "Node" -> "Node"), so that filter_relevant_axioms can
   recognize a shared "subject" between a goal that names a constructor via
   equality (e.g. "t = Node(lt, x, rt)", which never syntactically applies
   a selector) and an axiom that reaches the same field via a selector or
   recognizer application (e.g. the BST root-membership bridge's
   "Node_f1(t)" / "is-Node(t)"). Without this, such axioms look
   "unrelated" by raw symbol name alone and get silently dropped even when
   they are the one lemma the proof actually needs — confirmed via
   data/bst_max.ml's tree_max, whose recursive-call branch needs exactly
   this bridge and regresses to Unknown without it. *)
let ctor_selector_alias : (string, string) Hashtbl.t = Hashtbl.create 32
let build_ctor_selector_alias_table () =
  Hashtbl.reset ctor_selector_alias;
  Hashtbl.iter (fun ctor_name recog_decl ->
    let recog_name = Z3.Symbol.to_string (Z3.FuncDecl.get_name recog_decl) in
    Hashtbl.replace ctor_selector_alias recog_name ctor_name
  ) Logic.z3_recognizer_map;
  Hashtbl.iter (fun sel_name _ ->
    (* Selector names are constructed as "<ctor>_f<idx>" (see e.g. the
       root-membership bridge's own sel_name = ctor_name ^ "_f" ^ idx) —
       strip that suffix only if the remaining prefix is a real ctor. *)
    match String.rindex_opt sel_name 'f' with
    | Some i when i > 0 && sel_name.[i-1] = '_' ->
        let prefix = String.sub sel_name 0 (i-1) in
        let suffix = String.sub sel_name (i+1) (String.length sel_name - i - 1) in
        if suffix <> "" && String.for_all (fun c -> c >= '0' && c <= '9') suffix
           && Hashtbl.mem Logic.z3_ctor_map prefix
        then Hashtbl.replace ctor_selector_alias sel_name prefix
    | _ -> ()
  ) Logic.selector_registry
let normalize_subject_name (n : string) : string =
  match Hashtbl.find_opt ctor_selector_alias n with
  | Some ctor -> ctor
  | None -> n

let filter_relevant_axioms (not_f : Z3.Expr.expr) (axioms : Z3.Expr.expr list)
    : Z3.Expr.expr list =
  (* Standard SMT-LIB connective/arithmetic operator names. These appear as
     the top-level symbol of virtually every formula (e.g. "=>", "and",
     "not") and so would otherwise spuriously "match" between an axiom and
     not_f even when they share no actual subject — e.g. both not_f and the
     remove_min_tree_val membership axiom contain a top-level "=>", which
     without this exclusion would make collect_decl_names report "=>" as a
     shared symbol and incorrectly mark the axiom as relevant. *)
  let builtin_op_names = [
    "=>"; "and"; "or"; "not"; "="; "distinct"; "ite"; "true"; "false";
    "+"; "-"; "*"; "/"; "<="; "<"; ">="; ">"; "div"; "mod"
  ] in
  let shape_names =
    Hashtbl.fold (fun name _ acc -> name :: acc) Logic.shape_pred_registry [] in
  let is_irrelevant n = List.mem n shape_names || List.mem n builtin_op_names in
  build_ctor_selector_alias_table ();
  let names_of e =
    List.filter_map (fun n ->
      let n = normalize_subject_name n in
      if is_irrelevant n then None else Some n
    ) (collect_decl_names e) in
  let not_f_names = names_of not_f in
  if not_f_names = [] then axioms  (* couldn't determine anything — keep all *)
  else
    List.filter (fun ax ->
      let ax_names = names_of ax in
      ax_names = []  (* no determinable subject (e.g. generic shape bridge) — keep *)
      || List.exists (fun n -> List.mem n not_f_names) ax_names
    ) axioms

let abstracted_decl_cache : (string, Z3.FuncDecl.func_decl) Hashtbl.t = Hashtbl.create 8
let ge_axiom_idx : (string, int) Hashtbl.t = Hashtbl.create 4

(* Wall-clock budget for one check_validity_simple call (primary attempt +
   its concrete-CEX-search fallback combined). Without this, the fallback's
   per-combination search had no *overall* limit at all: each of
   potentially many ADT-value combinations got its own fresh 5-second Z3
   timeout, so a handful of combinations landing on Unknown could push a
   single check to 10-40+ seconds even though every individual Z3 call was
   "only" 5s.

   FIXED (2026-08-06): this used to run on Sys.time() (this process's own
   CPU time), on the theory that "Z3 solving is CPU-bound here so it
   tracks closely enough." That was true when every Z3 call ran in-process
   -- but try_concrete_cex_search's own combo loop runs each combo's real
   Z3 check inside a FORKED CHILD process (run_forked_with_timeout, added
   later, see its own comment), with the PARENT blocked on Unix.select
   waiting for the child's pipe write. Blocking on select is I/O wait, not
   CPU time -- it does not advance the parent's own Sys.time() at all.
   Confirmed directly via profiling: a 5-combo search where every combo
   genuinely took its full ~80-115ms wall-clock timeout (each forked
   child doing real, CPU-bound Z3 work) advanced the PARENT's Sys.time()
   by only a few ms total across all 5 combos -- so time_left_ms()/
   cex_stage_deadline_exceeded() (both Sys.time()-based) believed almost
   the entire budget was still available throughout, and dutifully ran
   every combo to its full per-combo timeout, for every branch of a
   self-recursive proof that reached this fallback (is_avl-shaped queries
   on a many-branch AVL proof hit this repeatedly, one per branch) --
   compounding into multi-second real-world latency for a query configured
   with a 0.4s budget. This is the confirmed root cause of "Unknown
   results take abnormally long" reports. Switched every budget-tracking
   clock read to Unix.gettimeofday() (true wall-clock, unaffected by
   whether the elapsed time was spent computing in this process or
   blocked waiting on a forked child) -- this is what "verification
   budget" was always meant to bound (real elapsed time a caller
   experiences), and correctly accounts for forked-child work with no
   special-casing needed.

   Value history: this used to say "raised from 50ms to 2s" right above a
   coded value of 0.175 — a stale comment left over from some earlier
   retuning that never got the number updated to match. Re-derived the
   real minimum directly instead of trusting either historical number:
   a full 69-file data/*.ml regression sweep comparing 0.175 vs. a
   generous 2.0 found exactly ONE verdict in the whole suite sensitive to
   budget size in that range at all — rb_tree.ml's `unbalanced_right_dec`
   (a trivial `mem_tree Empty v`-is-false counterexample, Unknown at
   0.175, correctly found Invalid by ~0.2). Bisected the actual threshold
   to between 0.195 and 0.2; 0.3 keeps a safety margin above that for
   run-to-run system-load variance without paying anywhere near the 2.0
   ceiling — confirmed via the same full sweep that 0.3 matches the 2.0
   ceiling's results exactly (this one case fixed, nothing else changes
   either direction). None of the OTHER cases the old comment named as
   motivating the "2s" raise (insert's sortedness, splay's is_bst,
   remove_aux_tree, heap_add's is_heap) actually differ between 0.175 and
   2.0 in this suite as currently written — they're either already fine
   at 0.175 or still Unknown even at 2.0, so that specific historical
   justification no longer holds either way; kept this comment scoped to
   what's actually been verified. *)
let verification_budget_seconds = 0.4
let verification_deadline = ref infinity
(* Process-wide, not per-logical-check: starts once per main.exe
   invocation (explicitly, from Typechecker.verify's entry point) and is
   never reset after that. A single ensures clause routinely needs several
   independent check_validity calls internally — e.g. one per match
   branch — and an earlier design that restarted the budget whenever it
   found the previous one already expired let each branch claim its own
   fresh ~5s, stacking back up to 10s+ for a two-branch function. Since
   this never resets mid-process, time_left_ms's floor (see below) is
   what keeps a later branch's Z3 calls from being handed a 0/negative
   timeout once the process-wide budget is actually spent — at that point
   every remaining call gets the floor and returns Unknown quickly rather
   than hanging, rather than silently getting a fresh window. *)
let start_verification_budget () =
  if !verification_deadline = infinity then
    verification_deadline := Unix.gettimeofday () +. verification_budget_seconds
(* Force-restart the budget window, unlike start_verification_budget's own
   "only if not already started" guard. That guard exists to keep a
   single spec's own multi-branch check from stacking up several fresh
   budgets (see the comment above) — genuinely wrong *within* one check,
   but exactly what's needed *between* two different checks sharing one
   process (main.ml's --batch mode): without an explicit reset here, the
   second spec in a batch would inherit whatever's left of the first
   spec's deadline (possibly nothing), silently starving it. Only ever
   call this between independent spec checks, never mid-check. *)
let reset_verification_budget () =
  verification_deadline := infinity
(* Safe even if nothing has called start_verification_budget yet — with
   verification_deadline still at its infinity default, "infinity -.
   Unix.gettimeofday ()" is itself infinity, and int_of_float on infinity is
   undefined behavior in OCaml, not a big-but-sane number. Auto-starts a
   budget in that case rather than relying on every call site remembering
   to start one first, and always caps at the configured budget so a
   nearly-fresh deadline can't hand out more than that. *)
let time_left_ms () =
  if !verification_deadline = infinity then start_verification_budget ();
  let remaining_s = !verification_deadline -. Unix.gettimeofday () in
  (* Floor must be well below verification_budget_seconds, not equal to
     it — a floor equal to the whole budget would mean every call gets
     the full budget regardless of how much has already been spent,
     defeating the point of metering it down across multiple calls in
     the same process. *)
  let floor_s = Float.min 0.005 (verification_budget_seconds /. 4.0) in
  let capped_s = Float.max floor_s (Float.min verification_budget_seconds remaining_s) in
  int_of_float (capped_s *. 1000.0)
(* Like time_left_ms, but additionally caps at `frac` of the *total*
   configured budget (not of whatever happens to be left). Goal: at 50ms
   total, if the first "try to prove Valid" stage (general mbqi=true
   reasoning) were given the *entire* remaining budget and didn't
   conclude, there'd be nothing left for the later stages that actually
   search for a concrete counterexample — so a genuinely invalid property
   would come back Unknown instead of Invalid+CEX purely because the
   earlier, harder-to-decide stage ate the whole window first. Capping
   the "prove Valid" stages to a minority fraction guarantees the
   CEX-searching stages (try_concrete_cex_search, falsify_directly) always
   get a real, non-starved slice — those are cheap ground/ concrete SAT
   checks, not general quantified reasoning, so they're the ones actually
   worth prioritizing when the budget is this tight. *)
let time_left_ms_reserving (frac : float) =
  let cap_ms = int_of_float (verification_budget_seconds *. frac *. 1000.0) in
  min (time_left_ms ()) (max 5 cap_ms)
(* Like time_left_ms_reserving, but caps at `frac` of whatever's actually
   left RIGHT NOW, not of the total budget — for a stage that runs AFTER
   another stage that's already capped via time_left_ms_reserving.
   Two (or more) time_left_ms_reserving-capped stages run back to back
   can each independently claim up to their own fraction of the TOTAL
   budget, and those fractions were never coordinated to sum to less
   than 1.0 — confirmed via a direct trace of check_validity_simple's
   own primary (0.5) + retry (0.5): when both are genuinely hard queries
   that use their full allotted timeout without concluding (not unusual
   — that's exactly the shape of query these two stages exist for), they
   together consume the ENTIRE budget, leaving literally nothing for
   try_concrete_cex_search afterward — every one of its combinations
   gets skipped via budget_exceeded() before a single Z3 call runs, even
   though this whole two-tier mechanism's own stated purpose (see
   time_left_ms_reserving's comment) is to guarantee that stage a real
   slice. data/cameleer_mergesort.ml's `merge` (`sorted_list v`) is a
   confirmed live case: the primary+retry stages both time out without
   concluding, and the subsequent ConcreteSearch reports "budget
   exceeded" on its very first combination. Using a fraction of what's
   actually left (rather than a fresh fraction of the total) for any
   stage that isn't the first guarantees a positive remainder survives
   regardless of how many such stages precede it — each one can only
   ever consume a minority of what's left, never all of it. *)
let time_left_ms_frac_of_remaining (frac : float) =
  max 5 (int_of_float (float_of_int (time_left_ms ()) *. frac))
let budget_exceeded () =
  !verification_deadline <> infinity && Unix.gettimeofday () > !verification_deadline
(* A small, fixed, absolute grace allowance reserved specifically for the
   last-resort ground-truth stages (try_concrete_cex_search's per-combo
   loop, falsify_directly) — not a general relaxation of the budget.
   Confirmed live (a genuinely false, trivially-refutable goal like
   `v = t` for an unannotated-`max` `insert`): the earlier "prove Valid"
   stages (check_validity's primary + check_validity_simple's own
   primary/retry) routinely consume the ENTIRE nominal budget on their
   own, and typically overshoot it further still, since their own
   bounded Z3 "timeout" params only cap `Solver.check` itself — the
   real wall-clock cost of building each fresh solver and loading its
   axioms is NOT accounted against the deadline in real time, so by the
   time ConcreteSearch is even entered, time_left_ms() has already
   floored to 5ms (deadline already passed), well before the ONE cheap,
   ground combo needed to refute this goal (t=Leaf; no quantifiers, no
   MBQI, a single Solver.check) ever gets a chance to run. That combo
   resolves in well under 50ms once actually attempted (confirmed via a
   direct A/B test with a much larger budget) — the fix isn't "solve
   faster," it's "don't discard the one cheap stage capable of solving
   it at all, purely because earlier, far more expensive stages already
   ran past the nominal window." Deliberately bounded and narrow so
   this can't turn into an unbounded re-run of the expensive stages:
   only gates whether the CEX-search combo loop/falsify_directly get to
   attempt their own (still individually time-boxed) work, never
   extends the "prove Valid" stages, and try_concrete_cex_search's own
   per-combo loop still stops trying NEW combos once even this relaxed
   deadline is exceeded — so the maximum possible overshoot is bounded
   by roughly one extra combo's worth of the raised floor below, not
   unbounded accumulation across many skipped-then-un-skipped combos. *)
let cex_grace_seconds = 0.3
let cex_stage_deadline_exceeded () =
  !verification_deadline <> infinity &&
  Unix.gettimeofday () > !verification_deadline +. cex_grace_seconds
(* Like time_left_ms, but never below 80ms even once the nominal budget
   (and time_left_ms's own 5ms floor) has been reached — 5ms is too
   small for a forked child to even start a fresh Z3 solver and load
   axioms before run_forked_with_timeout's hard SIGKILL fires, let alone
   run a real Solver.check; 80ms is comfortably more than the cheap
   ground checks these last-resort stages exist for actually need (see
   cex_grace_seconds above), while still small enough that the bounded
   overshoot it can cause (at most one combo, or one falsify_directly
   call, per logical check) stays negligible relative to the overall
   budget. Only ever used by the two stages gated by
   cex_stage_deadline_exceeded — every other Z3 call in this file keeps
   using the plain, tightly-metered time_left_ms/time_left_ms_reserving/
   time_left_ms_frac_of_remaining family unchanged. *)
let time_left_ms_cex_floor () =
  max 80 (time_left_ms ())

(* Populated by check_validity before returning V_Invalid so that
   typechecker.ml can reconstruct original variable names from the Z3
   fresh-const internal names (e.g. "t!3" -> "t") when building a CEX.
   Cleared at the start of each check_validity call. *)
let last_const_reverse_map : (string, string) Hashtbl.t = Hashtbl.create 16

(* Companion to last_const_reverse_map: the sort we OURSELVES asked Z3 to
   create each program-variable's fresh const with (recorded at the exact
   same call sites, same key). Confirmed via direct model dump that a
   single Z3 model can contain TWO DISTINCT const decls that both print
   the identical raw name (e.g. two separate "qv_v!30" entries — one
   correctly pair_int_int_list-sorted holding the real value, one
   Bool-sorted holding "true") for reasons that couldn't be pinned down
   further (not from var_types having a duplicate entry, not from
   check_validity_simple, not from any included axiom's own bound
   variables — traced all three away directly). Rather than rely on
   name-based tie-breaking (which has no way to prefer the right one and
   picked the bogus Bool entry, producing a garbage CEX for a
   genuinely-valid property in data/zip.ml), extract_model_assignments
   below cross-checks each model entry's ACTUAL sort against what we
   know it SHOULD be and drops anything that doesn't match — safe
   regardless of the collision's root cause, since we always know our
   own variables' true sorts at the point we asked Z3 to create them. *)
let last_const_expected_sort : (string, Z3.Sort.sort) Hashtbl.t = Hashtbl.create 16

let extract_model_assignments model =
  let consts = Z3.Model.get_const_decls model in
  let assignments = ref [] in
  List.iter (fun decl ->
    let raw_name = Z3.Symbol.to_string (Z3.FuncDecl.get_name decl) in
    match Z3.Model.get_const_interp model decl with
    | Some value_expr
      when (match Hashtbl.find_opt last_const_expected_sort raw_name with
            | Some expected -> Z3.Sort.equal expected (Z3.Expr.get_sort value_expr)
            | None -> true) ->
        let value_str = Z3.Expr.to_string value_expr in
        let orig_name =
          try Hashtbl.find last_const_reverse_map raw_name
          with Not_found -> raw_name
        in
        assignments := (orig_name, value_str) :: !assignments
    | Some _ | None -> ()
  ) consts;
  !assignments

let augment_model_string model original_model_str =
  let consts = Z3.Model.get_const_decls model in
  let extra_lines = ref [] in
  List.iter (fun decl ->
    let raw_name = Z3.Symbol.to_string (Z3.FuncDecl.get_name decl) in
    match Z3.Model.get_const_interp model decl with
    | Some value_expr ->
        let sort = Z3.Expr.get_sort value_expr in
        let sort_str = Z3.Sort.to_string sort in
        let value_str = Z3.Expr.to_string value_expr in
        let orig_name =
          try Hashtbl.find last_const_reverse_map raw_name
          with Not_found -> raw_name
        in
        let line = Printf.sprintf "(define-fun %s () %s\n  %s)" orig_name sort_str value_str in
        extra_lines := line :: !extra_lines
    | None -> ()
  ) consts;
  if !extra_lines = [] then original_model_str
  else original_model_str ^ "\n" ^ String.concat "\n" (List.rev !extra_lines)

type validity_result =
  | V_Valid
  | V_Invalid of string * (string * string) list   (* model string + assignments *)
  | V_Unknown

(* Called automatically from register_adt for each newly registered type *)
let derive_shape_predicates ?(skip_bst = false) (type_name : string)
                             (ctors : (string * basetype list) list) =
  let list_sort = Hashtbl.find Logic.z3_sort_map type_name in
  let int_sort  = Arithmetic.Integer.mk_sort ctx in
  let bool_sort = Boolean.mk_sort ctx in

  (* Heuristic: check if the type name includes "bst" *)
  let is_bst_type =
      let lower_name = String.lowercase_ascii type_name in
      let sub = "bst" in
      let len_name = String.length lower_name in
      let len_sub = String.length sub in
      let rec contains i =
        if i + len_sub > len_name then false
        else if String.sub lower_name i len_sub = sub then true
        else contains (i + 1)
      in
      contains 0
    in

  (* Heuristic: check if the type name includes "avl" *)
  let is_avl_type =
    let lower = String.lowercase_ascii type_name in
    let sub = "avl" in
    let n = String.length lower and m = String.length sub in
    let rec has i = i + m <= n && (String.sub lower i m = sub || has (i+1)) in
    has 0
  in

  (* For AVL types the FIRST int field is the stored height, not a data value.
     data_int_indices returns only the indices of data int fields. *)
  let data_int_indices (args : basetype list) =
    let int_indices = List.filter_map (fun (i, bt) ->
      if bt = RInt then Some i else None
    ) (List.mapi (fun i bt -> (i, bt)) args) in
    if is_avl_type && List.length int_indices > 1 then List.tl int_indices
    else if List.length int_indices > 1 then
      (* Multiple int fields but not AVL-named by the "avl" substring
         heuristic above (e.g. a height-augmented BST literally called
         `tree`, `Node of tree * int * tree * int` — value then height):
         prefer the int field sandwiched between two recursive fields
         (the real BST/heap ordering key) over one trailing after all
         children (a bookkeeping field like height/rank). Falls back to
         all indices if nothing is sandwiched, matching prior behavior. *)
      let rec_indices = List.filter_map (fun (i, bt) ->
        if bt = RUserType type_name then Some i else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      let sandwiched = List.filter (fun i ->
        List.exists (fun r -> r < i) rec_indices &&
        List.exists (fun r -> r > i) rec_indices
      ) int_indices in
      (match sandwiched with [] -> int_indices | _ -> sandwiched)
    else int_indices
  in

  (* Index of the stored height field (first RInt for AVL nodes) *)
  let stored_height_index (args : basetype list) =
    match List.find_opt (fun (_, bt) -> bt = RInt)
            (List.mapi (fun i bt -> (i, bt)) args) with
    | Some (i, _) when is_avl_type -> Some i
    | _ -> None
  in

  (* Helper to extract fields dynamically *)
  let extract_fields ctor_name args x_expr =
    let n = List.length args in
    let ctor_decl = Hashtbl.find Logic.z3_ctor_map ctor_name in
    List.mapi (fun i bt ->
      let acc_name = Printf.sprintf "%s_f%d" ctor_name i in
      match Hashtbl.find_opt Logic.selector_registry acc_name with
      | Some sel -> Expr.mk_app ctx sel [x_expr]
      | None ->
          let s = Logic.type_to_sort ctx bt in
          Expr.mk_app ctx ctor_decl
            (List.init n (fun j ->
              Expr.mk_const_s ctx (Printf.sprintf "_%s_f%d" ctor_name j) s))
    ) args
  in

  (* Direct recursive reference to this ADT *)
  let is_direct_rec bt = bt = RUserType type_name in
  (* List-of-this-ADT field (binomial heap children, etc.) *)
  let is_list_rec bt = bt = RList (RUserType type_name) in
  (* A field typed as some OTHER already-registered ADT (e.g. a zipper's
     "enum" embedding an unexpanded "tree" field, cameleer_same_fringe.ml's
     `Next of int * tree * enum`). Returns that foreign type's own name,
     so mem_X's derivation below can fold in the foreign type's own
     mem_<foreign> as a disjunct — without this, an element only reachable
     inside such a field (never yet unfolded into a direct int/self-recursive
     position) is invisible to mem_X even though it's logically still
     "contained". Excludes RUserType type_name itself (that's is_direct_rec's
     job) — this is specifically for a DIFFERENT type. *)
  let foreign_adt_name bt = match bt with
    | RUserType tn when tn <> type_name -> Some tn
    | _ -> None
  in

  let mk_and_safe ctx clauses =
    if clauses = [] then Boolean.mk_true ctx
    else if List.length clauses = 1 then List.hd clauses
    else Boolean.mk_and ctx clauses
  in

  (* Native Bound Variables *)
  let x_expr = Expr.mk_const_s ctx "x" list_sort in
  let u_expr = Expr.mk_const_s ctx "u" int_sort in
  let v_expr = Expr.mk_const_s ctx "v" int_sort in

  (* ================================================================= *)
  (* 1. DECLARE ALL PREDICATES FIRST SO THEY CAN CROSS-REFERENCE       *)
  (* ================================================================= *)

  let mem_name = "mem_" ^ type_name in
  let mem_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx mem_name [list_sort; int_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry mem_name mem_decl;

  (* Detect pairing heap shape: one null ctor + one non-null ctor with an int field
     and a self-list field (RList(RUserType type_name)) but no direct recursive fields.
     In this case we need a companion mem_<type>_list predicate for mutual recursion. *)
  let is_pairing_heap_shape =
    let nullary  = List.filter (fun (_, args) -> args = []) ctors in
    let non_null = List.filter (fun (_, args) -> args <> []) ctors in
    match nullary, non_null with
    | [_], [(_, args)] ->
        let has_int      = List.exists ((=) RInt) args in
        let has_list_ch  = List.exists is_list_rec args in
        let no_direct    = not (List.exists is_direct_rec args) in
        has_int && has_list_ch && no_direct
    | _ -> false
  in
  let mem_list_stuff =
    if is_pairing_heap_shape then
      let lname_inner = type_name ^ "_list" in
      match Hashtbl.find_opt Logic.z3_sort_map lname_inner with
      | Some llist_sort ->
          let mem_list_name = "mem_" ^ lname_inner in
          let mld = Z3.FuncDecl.mk_rec_func_decl_s ctx mem_list_name
                      [llist_sort; int_sort] bool_sort in
          Hashtbl.replace Logic.shape_pred_registry mem_list_name mld;
          Some (mld, llist_sort, lname_inner)
      | None -> None
    else None
  in

  let ord_name = "ord_" ^ type_name in
  let ord_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx ord_name [list_sort; int_sort; int_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry ord_name ord_decl;

  (* Zhu/Petri/Jagannathan PLDI 2016: split ord into left and right subtree variants
     ord_left_X  t u v = v occurs in the LEFT subtree of the node containing u  (t : u ↙ v)
     ord_right_X t u v = v occurs in the RIGHT subtree of the node containing u (t : u ↘ v)
     ord_X combines both (u before v via any path).  *)
  let ord_left_name  = "ord_left_"  ^ type_name in
  let ord_right_name = "ord_right_" ^ type_name in
  let ord_left_decl  = Z3.FuncDecl.mk_rec_func_decl_s ctx ord_left_name
    [list_sort; int_sort; int_sort] bool_sort in
  let ord_right_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx ord_right_name
    [list_sort; int_sort; int_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry ord_left_name  ord_left_decl;
  Hashtbl.replace Logic.shape_pred_registry ord_right_name ord_right_decl;
  Hashtbl.replace Logic.shape_pred_registry "ord_left"     ord_left_decl;
  Hashtbl.replace Logic.shape_pred_registry "ord_right"    ord_right_decl;

  (* DOrder (PLDI 2016)'s own cross-link/sibling atom, `link(D, c, i, j,
     u, v)`: u is reachable somewhere in field i of a c-node, and v is
     reachable somewhere in field j of the SAME node -- a
     sibling/disjoint-subtree relation (u and v both descend from a
     common ancestor, neither containing the other), distinct from
     ord_left/ord_right (which both anchor on "u IS the node's own
     value"). This project's existing ord_X already logically implies
     this fact as ONE of several disjuncts it merges together (see its
     own "mem left u && mem right v" clause a few lines up) -- but
     merged with the "u/v is the node's own value" cases and recursive
     descent, a spec using ord_X alone can't isolate specifically the
     sibling relation. cross_X exposes it as its own atom, matching
     DOrder's own separation. *)
  let cross_name = "cross_" ^ type_name in
  let cross_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx cross_name
    [list_sort; int_sort; int_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry cross_name cross_decl;
  Hashtbl.replace Logic.shape_pred_registry "cross"      cross_decl;

  let len_name = "len_" ^ type_name in
  let len_sort = Arithmetic.Integer.mk_sort ctx in
  let len_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx (len_name ^ "__impl") [list_sort] len_sort in
  Hashtbl.replace Logic.registered_functions len_name len_decl;

  (* Companion len_<type>_list, mirroring mem_list_stuff/occ_list_stuff
     above (see occ_list_stuff's own comment for why the pairing-heap
     shape — a "list of self" field, e.g. `Node of int * heap list` —
     needs a second, list-typed recursive function alongside the
     ADT-typed one). Fixes a real, confirmed bug, not just a
     completeness gap: without this, len_<type>'s own derivation below
     (rec_len_of_args) only ever summed is_direct_rec fields — but a
     pairing-heap-shaped constructor's only "recursive-shaped" field is
     is_list_rec, never is_direct_rec, so len_heap(Node(x,children))
     silently computed as exactly 1 regardless of how many descendants
     `children` actually held (confirmed directly: `cardinal_heap
     (Node(x,[Node(y,[])])) = 1` verified `Valid` before this fix, the
     WRONG value — should be 2). *)
  let len_list_stuff =
    if is_pairing_heap_shape then
      let lname_inner = type_name ^ "_list" in
      match Hashtbl.find_opt Logic.z3_sort_map lname_inner with
      | Some llist_sort ->
          let len_list_name = len_name ^ "_list" in
          let lld = Z3.FuncDecl.mk_rec_func_decl_s ctx (len_list_name ^ "__impl")
                      [llist_sort] len_sort in
          Hashtbl.replace Logic.registered_functions len_list_name lld;
          (* ALSO register into shape_pred_registry (unlike occ_list_stuff's
             own companion, which is skipped here since real spec text does
             sometimes call occ_<type>_list directly, e.g. merge_pairs
             below) — no current spec anywhere calls len_<type>_list
             directly by name; it exists purely as internal machinery for
             len_<type>'s own recursive definition. Without this,
             filter_relevant_axioms's coarse, purely-syntactic subject scan
             (see its own comment) never sees "len_heap_list" as a subject
             of the GOAL formula at all when a query only mentions
             `cardinal_heap`/`len_heap` (never `len_heap_list` literally) —
             even though Z3's own internal unfolding of len_heap's
             recursive definition needs it — so len_list_nonneg below would
             otherwise be silently dropped for every such query, the exact
             "entire lemma never reaches Z3" bug class this project's own
             BST/heap witness-lemma fixes hit and fixed the same way
             (confirmed directly: `is_empty`'s `v <==> cardinal_heap h = 0`
             stayed Unknown without this, despite `falsify_directly`
             independently confirming the fact is true, until this
             registration made len_list_nonneg actually reach the query). *)
          (* Key must be the exact Z3-level declared symbol name, which for
             len_decl-family functions (unlike mem_/occ_/all_less_/etc,
             none of which use this suffix) carries a "__impl" suffix —
             collect_decl_names above reads Z3.FuncDecl.get_name directly,
             not the bare `len_list_name`, so registering under the
             suffix-less key would silently never match. *)
          Hashtbl.replace Logic.shape_pred_registry (len_list_name ^ "__impl") lld;
          Some (lld, llist_sort, lname_inner)
      | None -> None
    else None
  in

  let all_less_name = "all_less_" ^ type_name in
  let all_less_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx all_less_name [list_sort; int_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry all_less_name all_less_decl;

  let all_gt_name = "all_greater_" ^ type_name in
  let all_gt_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx all_gt_name [list_sort; int_sort] bool_sort in
  Hashtbl.replace Logic.shape_pred_registry all_gt_name all_gt_decl;

  (* Non-strict variant, used only by the "sorted" (non-decreasing)
     predicate below — sorted lists may contain adjacent duplicates
     ([0;0] is sorted), which all_greater's strict ">" would reject.
     all_greater itself stays strict: BST/AVL correctness elsewhere in
     this file relies on strict ordering between a node and its subtrees. *)
  let all_ge_name = "all_ge_" ^ type_name in
  let all_ge_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx all_ge_name [list_sort; int_sort] bool_sort in
  (* Missing until 2026-07-25 — all_less/all_greater both get registered
     into shape_pred_registry right above, but this line was never added
     for all_ge (added later, per the comment above, likely just
     overlooked). Without it, filter_relevant_axioms treats "all_ge_X" as
     a genuine, determinable subject rather than an irrelevant shape
     predicate — so ANY axiom whose only real subject is all_ge_X (the
     mono lemma below, and the membership bridge/witness lemma added
     this same session) gets silently dropped for every query that
     doesn't itself literally mention "all_ge_X" as a subject, which is
     effectively every real user query (nobody writes all_ge_list
     directly — it's purely an internal auto-derived predicate). This
     was quietly limiting all_ge_mono's own effectiveness since it was
     first added, not just the new lemmas — confirmed via a direct
     filter_relevant_axioms trace showing all 3 all_ge-only axioms kept=
     false while a query about `sorted_list` (which internally depends
     on all_ge) was being checked. *)
  Hashtbl.replace Logic.shape_pred_registry all_ge_name all_ge_decl;

  (* ================================================================= *)
  (* 2. GENERATE ALL_LESS & ALL_GREATER BODIES                         *)
  (* ================================================================= *)

  let all_less_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let int_fields = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
      let rec_fields = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      let conds =
        List.map (fun f -> Arithmetic.mk_lt ctx f v_expr) int_fields @
        List.map (fun r -> Expr.mk_app ctx all_less_decl [r; v_expr]) rec_fields
      in
      Boolean.mk_ite ctx is_match (mk_and_safe ctx conds) acc
    ) ctors (Boolean.mk_true ctx)
  in
  Z3.FuncDecl.add_rec_def ctx all_less_decl [x_expr; v_expr] all_less_body;

  let all_gt_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let int_fields = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
      let rec_fields = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      let conds =
        List.map (fun f -> Arithmetic.mk_gt ctx f v_expr) int_fields @
        List.map (fun r -> Expr.mk_app ctx all_gt_decl [r; v_expr]) rec_fields
      in
      Boolean.mk_ite ctx is_match (mk_and_safe ctx conds) acc
    ) ctors (Boolean.mk_true ctx)
  in
  Z3.FuncDecl.add_rec_def ctx all_gt_decl [x_expr; v_expr] all_gt_body;

  let all_ge_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let int_fields = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
      let rec_fields = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      let conds =
        List.map (fun f -> Arithmetic.mk_ge ctx f v_expr) int_fields @
        List.map (fun r -> Expr.mk_app ctx all_ge_decl [r; v_expr]) rec_fields
      in
      Boolean.mk_ite ctx is_match (mk_and_safe ctx conds) acc
    ) ctors (Boolean.mk_true ctx)
  in
  Z3.FuncDecl.add_rec_def ctx all_ge_decl [x_expr; v_expr] all_ge_body;

  (* ================================================================= *)
  (* 3. GENERATE MEM BODY (WITH CONDITIONAL BST/AVL SEARCH)            *)
  (* ================================================================= *)

  let mem_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let int_fields = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
      let rec_fields = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in

      let branch_val =
        if List.length int_fields >= 1 then
        let val_f =
                  if is_avl_type && List.length int_fields >= 2 then
                    List.nth int_fields 1
                  else
                    List.hd int_fields
                in
          let eq_cond = Boolean.mk_eq ctx u_expr val_f in
          if is_bst_type && not is_avl_type then
            match rec_fields with
            | [left; right] ->
                let go_left  = Boolean.mk_and ctx [
                  Arithmetic.mk_lt ctx u_expr val_f;
                  Expr.mk_app ctx mem_decl [left; u_expr]] in
                let go_right = Boolean.mk_and ctx [
                  Arithmetic.mk_gt ctx u_expr val_f;
                  Expr.mk_app ctx mem_decl [right; u_expr]] in
                mk_and_safe ctx [
                  Expr.mk_app ctx all_less_decl [left; val_f];
                  Expr.mk_app ctx all_gt_decl [right; val_f];
                  Boolean.mk_or ctx [eq_cond; go_left; go_right]]
            | [tail] ->
                mk_and_safe ctx [
                  Expr.mk_app ctx all_gt_decl [tail; val_f];
                  Boolean.mk_or ctx [eq_cond;
                    Boolean.mk_and ctx [
                      Arithmetic.mk_gt ctx u_expr val_f;
                      Expr.mk_app ctx mem_decl [tail; u_expr]]]]
            | _ -> eq_cond
          else begin
            let list_child_calls = match mem_list_stuff with
              | Some (mld, _, _) ->
                  List.filter_map (fun (i, bt) ->
                    if is_list_rec bt then Some (Expr.mk_app ctx mld [List.nth field_exprs i; u_expr])
                    else None
                  ) (List.mapi (fun i bt -> (i, bt)) args)
              | None -> []
            in
            (* A field of some OTHER already-registered ADT (e.g. enum's
               own "tree" field) also counts as containing elements —
               fold in that foreign type's own mem_<foreign> as a
               disjunct. Guarded by an actual sort check (not just trust)
               since this runs during registration, when the foreign
               type's own mem predicate's exact domain is easy to get
               subtly wrong from another edit; a mismatch would otherwise
               surface as a hard Z3.Error deep in an unrelated query. *)
            let foreign_child_calls =
              List.filter_map (fun (i, bt) ->
                match foreign_adt_name bt with
                | None -> None
                | Some tn ->
                    (match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ tn) with
                     | Some fmd ->
                         let field = List.nth field_exprs i in
                         (match Z3.FuncDecl.get_domain fmd with
                          | [dom0; dom1]
                            when Z3.Sort.equal dom0 (Z3.Expr.get_sort field)
                              && Z3.Sort.equal dom1 (Z3.Expr.get_sort u_expr) ->
                              Some (Expr.mk_app ctx fmd [field; u_expr])
                          | _ -> None)
                     | None -> None)
              ) (List.mapi (fun i bt -> (i, bt)) args)
            in
            Boolean.mk_or ctx (eq_cond ::
              List.map (fun r -> Expr.mk_app ctx mem_decl [r; u_expr]) rec_fields
              @ list_child_calls @ foreign_child_calls)
          end
        else
          Boolean.mk_false ctx
      in
      Boolean.mk_ite ctx is_match branch_val acc
    ) ctors (Boolean.mk_false ctx)
  in
  Z3.FuncDecl.add_rec_def ctx mem_decl [x_expr; u_expr] mem_body;

  (* For pairing heap shapes, define the companion mem_<type>_list predicate.
     mem_list(heapLNil, u) = false
     mem_list(heapLCons(h, hs), u) = mem(h, u) || mem_list(hs, u)  *)
  (match mem_list_stuff with
   | Some (mld, llist_sort, _) ->
       let nil_cname  = type_name ^ "LNil" in
       let cons_cname = type_name ^ "LCons" in
       let ts_expr   = Expr.mk_const_s ctx "ts" llist_sort in
       let nil_rec   = Hashtbl.find Logic.z3_recognizer_map nil_cname in
       let cons_rec  = Hashtbl.find Logic.z3_recognizer_map cons_cname in
       let head_sel  = Hashtbl.find Logic.selector_registry (cons_cname ^ "_f0") in
       let tail_sel  = Hashtbl.find Logic.selector_registry (cons_cname ^ "_f1") in
       let mem_list_body =
         Boolean.mk_ite ctx (Expr.mk_app ctx nil_rec [ts_expr])
           (Boolean.mk_false ctx)
           (Boolean.mk_ite ctx (Expr.mk_app ctx cons_rec [ts_expr])
             (Boolean.mk_or ctx [
               Expr.mk_app ctx mem_decl [Expr.mk_app ctx head_sel [ts_expr]; u_expr];
               Expr.mk_app ctx mld      [Expr.mk_app ctx tail_sel [ts_expr]; u_expr]])
             (Boolean.mk_false ctx))
       in
       Z3.FuncDecl.add_rec_def ctx mld [ts_expr; u_expr] mem_list_body;
       log "[Solver] Derived recursive mem_%s + companion mem_%sLList for pairing heap\n"
         type_name type_name
   | None -> ());

  (* 3b. EXPLICIT UNFOLD AXIOMS FOR mem_ (pattern-triggered, cons-specific)
     add_rec_def is unreliable under quantifiers (Z3 needs multi-step chain).
     These axioms have a concrete-constructor pattern so Z3 can expand
     mem(cons(h,t), u) in a single E-matching step. Only for non-BST/AVL
     types where membership is a simple union over int and recursive fields. *)
  if not is_bst_type && not is_avl_type then
    List.iter (fun (ctor_name, args) ->
      let int_idxs = data_int_indices args in
      let rec_idxs = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some i else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      if int_idxs <> [] then begin
        (* Build fresh bound-variable Z3 exprs for each field of this ctor *)
        let field_bvs = List.mapi (fun i bt ->
          Expr.mk_const_s ctx
            (Printf.sprintf "bv_%s_%d" ctor_name i)
            (Logic.type_to_sort ctx bt)
        ) args in
        let ctor_decl  = Hashtbl.find Logic.z3_ctor_map ctor_name in
        let cons_term  = Expr.mk_app ctx ctor_decl field_bvs in
        let mem_cons   = Expr.mk_app ctx mem_decl [cons_term; u_expr] in
        let int_exprs  = List.map (fun i -> List.nth field_bvs i) int_idxs in
        let rec_exprs  = List.map (fun i -> List.nth field_bvs i) rec_idxs in
        let val_f      = List.hd int_exprs in
        let eq_cond    = Boolean.mk_eq ctx u_expr val_f in
        let rec_calls  = List.map (fun r -> Expr.mk_app ctx mem_decl [r; u_expr]) rec_exprs in
        let list_idxs  = List.filter_map (fun (i, bt) ->
          if is_list_rec bt then Some i else None
        ) (List.mapi (fun i bt -> (i, bt)) args) in
        let list_calls = match mem_list_stuff with
          | Some (mld, _, _) ->
              List.map (fun i -> Expr.mk_app ctx mld [List.nth field_bvs i; u_expr]) list_idxs
          | None -> []
        in
        let rhs        = Boolean.mk_or ctx (eq_cond :: rec_calls @ list_calls) in
        let body       = Boolean.mk_iff ctx mem_cons rhs in
        let pattern    = Z3.Quantifier.mk_pattern ctx [mem_cons] in
        let axiom      =
          Z3.Quantifier.expr_of_quantifier
            (Z3.Quantifier.mk_forall_const ctx (field_bvs @ [u_expr]) body
               None [pattern] [] None None)
        in
        Logic.axiom_registry := axiom :: !Logic.axiom_registry
      end
    ) ctors;

  (* 3c. EXPLICIT UNFOLD AXIOM FOR mem_companion list (pairing heap only)
     forall h hs u, mem_<type>_list(LCons(h,hs), u) <==> mem_<type>(h,u) || mem_<type>_list(hs,u)
     Without this, Z3 can't expand mem_list through quantifier during biconditional checks. *)
  (match mem_list_stuff with
   | Some (mld, llist_sort, _) ->
       let cons_cname = type_name ^ "LCons" in
       (match Hashtbl.find_opt Logic.z3_ctor_map cons_cname,
              Hashtbl.find_opt Logic.z3_sort_map type_name with
        | Some cons_decl, Some heap_sort ->
            let bv_h  = Expr.mk_const_s ctx ("bv_" ^ cons_cname ^ "_h")  heap_sort in
            let bv_hs = Expr.mk_const_s ctx ("bv_" ^ cons_cname ^ "_hs") llist_sort in
            let cons_term = Expr.mk_app ctx cons_decl [bv_h; bv_hs] in
            let lhs = Expr.mk_app ctx mld [cons_term; u_expr] in
            let rhs = Boolean.mk_or ctx [
              Expr.mk_app ctx mem_decl [bv_h;  u_expr];
              Expr.mk_app ctx mld      [bv_hs; u_expr]
            ] in
            let body    = Boolean.mk_iff ctx lhs rhs in
            let pattern = Z3.Quantifier.mk_pattern ctx [lhs] in
            let axiom   =
              Z3.Quantifier.expr_of_quantifier
                (Z3.Quantifier.mk_forall_const ctx [bv_h; bv_hs; u_expr] body
                   None [pattern] [] None None)
            in
            Logic.axiom_registry := axiom :: !Logic.axiom_registry
        | _ -> ())
   | None -> ());

  (* ================================================================= *)
  (* 4. GENERATE ORD BODY                                              *)
  (* ================================================================= *)

  let ord_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let int_fields = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
      let rec_fields = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in

      let all_clauses =
        if (is_bst_type || is_avl_type) && List.length int_fields = 1 then
          match rec_fields with
          | [left; right] ->
              let val_f = List.hd int_fields in
              [ Boolean.mk_and ctx [Expr.mk_app ctx mem_decl [left; u_expr];
                                    Boolean.mk_eq ctx v_expr val_f];
                Boolean.mk_and ctx [Boolean.mk_eq ctx u_expr val_f;
                                    Expr.mk_app ctx mem_decl [right; v_expr]];
                Boolean.mk_and ctx [Expr.mk_app ctx mem_decl [left; u_expr];
                                    Expr.mk_app ctx mem_decl [right; v_expr]];
                Expr.mk_app ctx ord_decl [left;  u_expr; v_expr];
                Expr.mk_app ctx ord_decl [right; u_expr; v_expr] ]
          | _ ->
              List.concat_map (fun hi ->
                List.map (fun ri ->
                  Boolean.mk_and ctx [Boolean.mk_eq ctx u_expr hi;
                                      Expr.mk_app ctx mem_decl [ri; v_expr]]
                ) rec_fields) int_fields @
              List.map (fun ri -> Expr.mk_app ctx ord_decl [ri; u_expr; v_expr]) rec_fields
        else
          List.concat_map (fun hi ->
            List.map (fun ri ->
              Boolean.mk_and ctx [Boolean.mk_eq ctx u_expr hi;
                                  Expr.mk_app ctx mem_decl [ri; v_expr]]
            ) rec_fields) int_fields @
          List.map (fun ri -> Expr.mk_app ctx ord_decl [ri; u_expr; v_expr]) rec_fields
      in
      let branch_val =
        if all_clauses = [] then Boolean.mk_false ctx
        else Boolean.mk_or ctx all_clauses
      in
      Boolean.mk_ite ctx is_match branch_val acc
    ) ctors (Boolean.mk_false ctx)
  in
  Z3.FuncDecl.add_rec_def ctx ord_decl [x_expr; u_expr; v_expr] ord_body;

  (* ================================================================= *)
  (* 4b. GENERATE ORD_LEFT AND ORD_RIGHT BODIES                        *)
  (*   ord_left  t u v = v in left-subtree of node containing u        *)
  (*   ord_right t u v = v in right-subtree of node containing u       *)
  (*   These are the t:u↙v and t:u↘v predicates from PLDI 2016        *)
  (* ================================================================= *)

  let ord_left_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer  = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match    = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let int_fields  = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
      let rec_fields  = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      (* ord_left t u v:
           u = node_val /\ mem left v   (v is in left subtree of node containing u)
         | ord_left left  u v           (recursive: both in left subtree)
         | ord_left right u v           (recursive: both in right subtree) *)
      let clauses = match int_fields, rec_fields with
        | [val_f], [left; right] ->
            [ Boolean.mk_and ctx [
                Boolean.mk_eq ctx u_expr val_f;
                Expr.mk_app ctx mem_decl [left; v_expr]];
              Expr.mk_app ctx ord_left_decl [left;  u_expr; v_expr];
              Expr.mk_app ctx ord_left_decl [right; u_expr; v_expr] ]
        | _ ->
            List.map (fun ri ->
              Expr.mk_app ctx ord_left_decl [ri; u_expr; v_expr]) rec_fields
      in
      let branch_val = if clauses = [] then Boolean.mk_false ctx
                       else Boolean.mk_or ctx clauses in
      Boolean.mk_ite ctx is_match branch_val acc
    ) ctors (Boolean.mk_false ctx)
  in
  Z3.FuncDecl.add_rec_def ctx ord_left_decl [x_expr; u_expr; v_expr] ord_left_body;

  let ord_right_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer  = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match    = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let int_fields  = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
      let rec_fields  = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      (* ord_right t u v:
           u = node_val /\ mem right v  (v is in right subtree of node containing u)
         | ord_right left  u v
         | ord_right right u v *)
      let clauses = match int_fields, rec_fields with
        | [val_f], [left; right] ->
            [ Boolean.mk_and ctx [
                Boolean.mk_eq ctx u_expr val_f;
                Expr.mk_app ctx mem_decl [right; v_expr]];
              Expr.mk_app ctx ord_right_decl [left;  u_expr; v_expr];
              Expr.mk_app ctx ord_right_decl [right; u_expr; v_expr] ]
        | _ ->
            List.map (fun ri ->
              Expr.mk_app ctx ord_right_decl [ri; u_expr; v_expr]) rec_fields
      in
      let branch_val = if clauses = [] then Boolean.mk_false ctx
                       else Boolean.mk_or ctx clauses in
      Boolean.mk_ite ctx is_match branch_val acc
    ) ctors (Boolean.mk_false ctx)
  in
  Z3.FuncDecl.add_rec_def ctx ord_right_decl [x_expr; u_expr; v_expr] ord_right_body;

  (* cross_X t u v: DOrder's cross-link/sibling atom -- u reachable in
     one recursive field, v reachable in a DIFFERENT recursive field, of
     the SAME node (mirrors ord_left/ord_right's own structure exactly,
     just grounding on "u in left, v in right of THIS node" instead of
     "u IS this node's own value"). Scoped the same way ord_left/
     ord_right already are: fully meaningful for the common "one scalar
     value + exactly two recursive fields (left/right)" binary-node
     shape; for any other shape it falls back to only recursing through
     child fields (mirroring ord_left/ord_right's own fallback), so it's
     a real relation there too, just never grounds a base case (a
     structural limitation this project's ord_left/ord_right already
     accept, not a new one). *)
  let cross_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer  = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match    = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let rec_fields  = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      let clauses = match rec_fields with
        | [left; right] ->
            [ Boolean.mk_and ctx [
                Expr.mk_app ctx mem_decl [left;  u_expr];
                Expr.mk_app ctx mem_decl [right; v_expr]];
              Boolean.mk_and ctx [
                Expr.mk_app ctx mem_decl [right; u_expr];
                Expr.mk_app ctx mem_decl [left;  v_expr]];
              Expr.mk_app ctx cross_decl [left;  u_expr; v_expr];
              Expr.mk_app ctx cross_decl [right; u_expr; v_expr] ]
        | _ ->
            List.map (fun ri ->
              Expr.mk_app ctx cross_decl [ri; u_expr; v_expr]) rec_fields
      in
      let branch_val = if clauses = [] then Boolean.mk_false ctx
                       else Boolean.mk_or ctx clauses in
      Boolean.mk_ite ctx is_match branch_val acc
    ) ctors (Boolean.mk_false ctx)
  in
  Z3.FuncDecl.add_rec_def ctx cross_decl [x_expr; u_expr; v_expr] cross_body;

  let zero  = Arithmetic.Integer.mk_numeral_i ctx 0 in
  let one   = Arithmetic.Integer.mk_numeral_i ctx 1 in

  (* `add_one` decides whether THIS constructor itself represents one
     counted element, independent of whether it also recurses. Every shape
     this project had exercised before ralist.ml (Cons of int*list, Node
     of tree*int*tree, AVL's Node of int*avl*int*avl, pairing heap's Node
     of int*heap list, …) always carries its own value field ALONGSIDE its
     recursive field(s) in the same constructor, so "has a recursive
     field" and "should count as one element" were always the same
     condition — this is why the original code used is_recursive_ctor for
     both decisions at once and that bug never surfaced. ralist.ml's `One
     of int` (a genuine element with ZERO recursive fields — a
     data-carrying leaf) and `Even`/`Odd of ralist * ralist` (pure
     structural composition, TWO recursive fields but no value field of
     their own at all) are the first shapes to actually separate the two
     conditions: confirmed via direct testing that the old code computed
     len_ralist(One 2) = 0 (should be 1) and
     len_ralist(Even(One 1, One 2)) = 1 (should be 2) — i.e. it silently
     inverted which constructor contributes the "+1" between the two. *)
  let rec_len_of_args ~add_one args_of_ctor ctor_args =
    let rec_terms = List.filter_map (fun (bt, arg_expr) ->
      if is_direct_rec bt
      then Some (Expr.mk_app ctx len_decl [arg_expr])
      else None
    ) (List.combine args_of_ctor ctor_args) in
    (* A "list of self" field (pairing/binomial-heap-shaped children
       list) contributes the companion len_<type>_list's own count of
       every element inside it — without this, such a field's own
       elements were never counted at all (see len_list_stuff's own
       comment above). *)
    let list_rec_terms = match len_list_stuff with
      | Some (lld, _, _) ->
          List.filter_map (fun (bt, arg_expr) ->
            if is_list_rec bt then Some (Expr.mk_app ctx lld [arg_expr]) else None
          ) (List.combine args_of_ctor ctor_args)
      | None -> []
    in
    let terms = rec_terms @ list_rec_terms in
    let terms = if add_one then one :: terms else terms in
    match terms with
    | [] -> zero
    | _  -> Arithmetic.mk_add ctx terms
  in

  let len_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let field_exprs = extract_fields ctor_name args x_expr in
      let is_recursive_ctor = List.exists (fun bt -> is_direct_rec bt || is_list_rec bt) args in
      let has_value_field =
        List.exists (fun bt -> not (is_direct_rec bt) && not (is_list_rec bt)) args
      in
      let branch_val =
        if is_recursive_ctor || has_value_field
        then rec_len_of_args ~add_one:has_value_field args field_exprs
        else zero
      in
      Boolean.mk_ite ctx (Expr.mk_app ctx recognizer [x_expr]) branch_val acc
    ) ctors zero
  in
  Z3.FuncDecl.add_rec_def ctx len_decl [x_expr] len_body;

  (* Companion len_<type>_list's own body, mirroring mem_list_stuff's/
     occ_list_stuff's own add_rec_def blocks: nil -> 0,
     cons(h,hs) -> len(h) + len_list(hs). *)
  (match len_list_stuff with
   | Some (lld, llist_sort, _) ->
       let nil_cname  = type_name ^ "LNil" in
       let cons_cname = type_name ^ "LCons" in
       let ts_expr   = Expr.mk_const_s ctx "ts_len" llist_sort in
       let nil_rec   = Hashtbl.find Logic.z3_recognizer_map nil_cname in
       let cons_rec  = Hashtbl.find Logic.z3_recognizer_map cons_cname in
       let head_sel  = Hashtbl.find Logic.selector_registry (cons_cname ^ "_f0") in
       let tail_sel  = Hashtbl.find Logic.selector_registry (cons_cname ^ "_f1") in
       let len_list_body =
         Boolean.mk_ite ctx (Expr.mk_app ctx nil_rec [ts_expr])
           zero
           (Boolean.mk_ite ctx (Expr.mk_app ctx cons_rec [ts_expr])
             (Arithmetic.mk_add ctx [
               Expr.mk_app ctx len_decl [Expr.mk_app ctx head_sel [ts_expr]];
               Expr.mk_app ctx lld      [Expr.mk_app ctx tail_sel [ts_expr]]])
             zero)
       in
       Z3.FuncDecl.add_rec_def ctx lld [ts_expr] len_list_body;
       log "[Solver] Derived recursive len_%s + companion len_%sLList for pairing heap\n"
         type_name type_name
   | None -> ());

  (* Global axiom: len is always >= 0. Z3 cannot derive this from the
     recursive definition alone (needs induction), so we assert it
     explicitly so specs like [len v <= len xs] don't produce unknown.
     The pattern on len_decl(xs) triggers E-matching on every occurrence
     of len in the formula, including in IH-substituted terms. *)
  let xs_bv = Quantifier.mk_bound ctx 0 list_sort in
  let len_app = Expr.mk_app ctx len_decl [xs_bv] in
  let len_nonneg_trigger = [Quantifier.mk_pattern ctx [len_app]] in
  let len_nonneg =
    Quantifier.mk_forall ctx [list_sort] [Symbol.mk_string ctx "xs"]
      (Arithmetic.mk_ge ctx len_app zero)
      None len_nonneg_trigger [] None None
    |> Quantifier.expr_of_quantifier
  in
  (* This is a genuinely inductive fact (non-negativity of a recursively-
     defined length, over an unbounded structure) — confirmed elsewhere
     this session that Z3's E-matching/MBQI can time out on a lemma of
     exactly this shape even in complete isolation, with nothing else
     present (a standalone "len(xs) >= 0" over a similarly-shaped
     recursive type). filter_relevant_axioms's own "no determinable
     subject" fallback always keeps it regardless of relevance (its only
     symbol, len_<type>, is itself shape-registered), so it's present in
     every query for a type with this predicate whether or not the query
     needs length reasoning at all. Gate it the same way as the
     auto-detected shape families above: only include it if len_<type>
     is actually referenced somewhere in the program's own specs —
     confirmed via data/heap_extract_last_val.ml, whose mem_heap-only
     goal never mentions len_heap, where this lemma's unconditional
     presence was the last remaining source of a trivial ground fact
     (mem_heap(Empty,0)=false) going Unknown even after every co-detected
     shape family was already correctly excluded. *)
  (* `cardinal_<type>` is a pure alias for len_decl (see its own
     registration further below) but is a textually DIFFERENT name —
     `mentions_predicate len_name` alone misses any program that only
     ever writes "cardinal_heap", never "len_heap" literally (true of
     every VOCaL-vocabulary file, e.g. vocal/PairingHeap.ml). Check
     both names so a cardinal-only program still gets the nonneg
     lemma it needs (this used to be "acceptable" per an older
     comment here on the theory that cardinal's own recursive
     unfolding degrades gracefully without it — true when len_<type>
     never summed a list-of-self field, no longer true now that it
     does: proving e.g. `cardinal_heap(Node(x,children)) <> 0` needs
     `len_<type>_list(children) >= 0` to rule out a negative summand,
     which is exactly what these two nonneg lemmas provide). *)
  let len_or_cardinal_mentioned =
    mentions_predicate len_name || mentions_predicate ("cardinal_" ^ type_name)
  in
  if len_or_cardinal_mentioned then begin
    Z3.Solver.add solver [len_nonneg];
    Logic.axiom_registry := len_nonneg :: !Logic.axiom_registry
  end else
    log "[Solver] Skipping len-nonneg lemma for '%s' (%s) — not referenced in program specs\n"
      type_name len_name;

  (* Companion len_<type>_list's own nonnegativity — same reasoning and
     same gating as len_nonneg above, but quantified over the LIST sort
     (llist_sort), since len_nonneg's own trigger is on len_decl
     applied to a list_sort (heap-typed) term and never matches a
     heap_list-typed term like a pairing heap's own children field. *)
  (match len_list_stuff with
   | Some (lld, llist_sort, _) ->
       let lxs_bv = Quantifier.mk_bound ctx 0 llist_sort in
       let len_list_app = Expr.mk_app ctx lld [lxs_bv] in
       let len_list_nonneg_trigger = [Quantifier.mk_pattern ctx [len_list_app]] in
       let len_list_nonneg =
         Quantifier.mk_forall ctx [llist_sort] [Symbol.mk_string ctx "lxs"]
           (Arithmetic.mk_ge ctx len_list_app zero)
           None len_list_nonneg_trigger [] None None
         |> Quantifier.expr_of_quantifier
       in
       if len_or_cardinal_mentioned then begin
         Z3.Solver.add solver [len_list_nonneg];
         Logic.axiom_registry := len_list_nonneg :: !Logic.axiom_registry
       end
   | None -> ());

  (* ================================================================= *)
  (* 5b. OCC PREDICATE                                                  *)
  (* occ_<type>(h, x) : type -> int -> int                             *)
  (* = number of times integer x appears in h.                         *)
  (* Mirrors mem_<type>'s own field traversal exactly (same val_f       *)
  (* selection incl. AVL adjustment, same rec_fields, same companion    *)
  (* occ_<type>_list for a pairing-heap-shaped "list of children"       *)
  (* field, paralleling mem_list_stuff above) — this is deliberate, not *)
  (* cosmetic: the occ>0<=>mem bridge axiom below is only sound if occ  *)
  (* and mem agree on which nodes/fields "count". mem_<type>'s BST-     *)
  (* search branch (only taken when is_bst_type) does a shortcut lookup *)
  (* that assumes BST ordering — occ deliberately never does that (a    *)
  (* counting function must visit every node regardless of any claimed *)
  (* ordering invariant), so the bridge is gated off for is_bst_type    *)
  (* below rather than risk asserting a false fact for a not-actually-  *)
  (* ordered tree. Every VOCaL heap shape this targets is named "heap", *)
  (* not "bst", so this gate never actually fires for the intended use. *)
  (* ================================================================= *)

  let occ_name = "occ_" ^ type_name in
  let occ_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx occ_name [list_sort; int_sort] len_sort in
  Hashtbl.replace Logic.registered_functions occ_name occ_decl;

  let occ_list_stuff =
    match mem_list_stuff with
    | Some (_, llist_sort, lname_inner) ->
        let occ_list_name = "occ_" ^ lname_inner in
        let old = Z3.FuncDecl.mk_rec_func_decl_s ctx occ_list_name
                    [llist_sort; int_sort] len_sort in
        Hashtbl.replace Logic.registered_functions occ_list_name old;
        Some (old, llist_sort, lname_inner)
    | None -> None
  in

  let occ_zero = Arithmetic.Integer.mk_numeral_i ctx 0 in
  let occ_one  = Arithmetic.Integer.mk_numeral_i ctx 1 in

  let occ_body =
    List.fold_right (fun (ctor_name, args) acc ->
      let recognizer = Hashtbl.find Logic.z3_recognizer_map ctor_name in
      let is_match = Expr.mk_app ctx recognizer [x_expr] in
      let field_exprs = extract_fields ctor_name args x_expr in
      let int_fields = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
      let rec_fields = List.filter_map (fun (i, bt) ->
        if is_direct_rec bt then Some (List.nth field_exprs i) else None
      ) (List.mapi (fun i bt -> (i, bt)) args) in
      let branch_val =
        if List.length int_fields >= 1 then
          let val_f =
            if is_avl_type && List.length int_fields >= 2 then
              List.nth int_fields 1
            else
              List.hd int_fields
          in
          let self_count =
            Boolean.mk_ite ctx (Boolean.mk_eq ctx u_expr val_f) occ_one occ_zero
          in
          let list_child_calls = match occ_list_stuff with
            | Some (old, _, _) ->
                List.filter_map (fun (i, bt) ->
                  if is_list_rec bt then Some (Expr.mk_app ctx old [List.nth field_exprs i; u_expr])
                  else None
                ) (List.mapi (fun i bt -> (i, bt)) args)
            | None -> []
          in
          Arithmetic.mk_add ctx (self_count ::
            List.map (fun r -> Expr.mk_app ctx occ_decl [r; u_expr]) rec_fields
            @ list_child_calls)
        else occ_zero
      in
      Boolean.mk_ite ctx is_match branch_val acc
    ) ctors occ_zero
  in
  Z3.FuncDecl.add_rec_def ctx occ_decl [x_expr; u_expr] occ_body;

  (* Companion occ_<type>_list, mirroring mem_list_stuff's own
     add_rec_def block above: nil -> 0, cons(h,hs) -> occ(h) + occ_list(hs). *)
  (match occ_list_stuff with
   | Some (old, llist_sort, _) ->
       let nil_cname  = type_name ^ "LNil" in
       let cons_cname = type_name ^ "LCons" in
       let ts_expr   = Expr.mk_const_s ctx "ts_occ" llist_sort in
       let nil_rec   = Hashtbl.find Logic.z3_recognizer_map nil_cname in
       let cons_rec  = Hashtbl.find Logic.z3_recognizer_map cons_cname in
       let head_sel  = Hashtbl.find Logic.selector_registry (cons_cname ^ "_f0") in
       let tail_sel  = Hashtbl.find Logic.selector_registry (cons_cname ^ "_f1") in
       let occ_list_body =
         Boolean.mk_ite ctx (Expr.mk_app ctx nil_rec [ts_expr])
           occ_zero
           (Boolean.mk_ite ctx (Expr.mk_app ctx cons_rec [ts_expr])
             (Arithmetic.mk_add ctx [
               Expr.mk_app ctx occ_decl [Expr.mk_app ctx head_sel [ts_expr]; u_expr];
               Expr.mk_app ctx old      [Expr.mk_app ctx tail_sel [ts_expr]; u_expr]])
             occ_zero)
       in
       Z3.FuncDecl.add_rec_def ctx old [ts_expr; u_expr] occ_list_body;
       log "[Solver] Derived recursive occ_%s + companion occ_%sLList for pairing heap\n"
         type_name type_name
   | None -> ());

  (* Non-negativity: genuinely inductive (same reasoning as len_nonneg
     above), same gating discipline — only assert when occ_<type> is
     actually referenced in the program's own specs. *)
  let occ_u_bv = Quantifier.mk_bound ctx 1 list_sort in
  let occ_x_bv = Quantifier.mk_bound ctx 0 int_sort in
  let occ_call_nn = Expr.mk_app ctx occ_decl [occ_u_bv; occ_x_bv] in
  let occ_nonneg_trigger = [Quantifier.mk_pattern ctx [occ_call_nn]] in
  let occ_nonneg =
    Quantifier.mk_forall ctx [list_sort; int_sort]
      [Symbol.mk_string ctx "h_occ_nn"; Symbol.mk_string ctx "x_occ_nn"]
      (Arithmetic.mk_ge ctx occ_call_nn occ_zero)
      None occ_nonneg_trigger [] None None
    |> Quantifier.expr_of_quantifier
  in
  if mentions_predicate occ_name then begin
    Z3.Solver.add solver [occ_nonneg];
    Logic.axiom_registry := occ_nonneg :: !Logic.axiom_registry
  end else
    log "[Solver] Skipping occ-nonneg lemma for '%s' (%s) — not referenced in program specs\n"
      type_name occ_name;

  (* Bridge: occ_<type>(h, x) > 0 <=> mem_<type>(h, x). Gated the same
     way as above, plus (see header comment) excluded for is_bst_type
     since mem's BST-search shortcut and occ's full traversal could
     disagree on a tree that isn't actually a valid BST. *)
  if mentions_predicate occ_name && not is_bst_type then
    (match Hashtbl.find_opt Logic.shape_pred_registry mem_name with
     | Some mem_decl_for_bridge ->
         let h_bv = Quantifier.mk_bound ctx 1 list_sort in
         let x_bv = Quantifier.mk_bound ctx 0 int_sort in
         let occ_call = Expr.mk_app ctx occ_decl [h_bv; x_bv] in
         let mem_call = Expr.mk_app ctx mem_decl_for_bridge [h_bv; x_bv] in
         let bridge_trigger = [Quantifier.mk_pattern ctx [occ_call]] in
         let bridge =
           Quantifier.mk_forall ctx [list_sort; int_sort]
             [Symbol.mk_string ctx "h_ob"; Symbol.mk_string ctx "x_ob"]
             (Boolean.mk_iff ctx (Arithmetic.mk_gt ctx occ_call occ_zero) mem_call)
             None bridge_trigger [] None None
           |> Quantifier.expr_of_quantifier
         in
         Z3.Solver.add solver [bridge];
         Logic.axiom_registry := bridge :: !Logic.axiom_registry;
         log "[Solver] Registered occ>0<=>mem bridge for '%s'\n" type_name
     | None -> ());

  (* cardinal_<type>: Bag.cardinal alias for len_<type> — total element
     count equals list length for these single-int-per-node ADTs. Pure
     alias, no new axiom (len_nonneg above already covers non-negativity
     when len_<type> itself is referenced; cardinal_<type> piggybacks on
     the same len_decl so mentioning "cardinal_<type>" alone in a spec
     won't retroactively gate len_nonneg on — mentions_predicate checks
     the literal len_name substring, which cardinal_<type> doesn't
     contain. Acceptable: cardinal >= 0 is still derivable from len's
     own recursive definition unfolding to a sum of 1's in the cases
     that matter, just without the fast nonneg shortcut in that one
     specific scenario.) *)
  let cardinal_name = "cardinal_" ^ type_name in
  Hashtbl.replace Logic.registered_functions cardinal_name len_decl;

  (* ================================================================= *)
  (* 6. AVL PREDICATES                                                  *)
  (* ================================================================= *)

  let has_binary_node =
    List.exists (fun (_, args) ->
      List.length (data_int_indices args) = 1 &&
      List.length (List.filter (fun bt -> is_direct_rec bt) args) = 2
    ) ctors
  in

  if is_avl_type && has_binary_node && not skip_bst then begin

    let zero  = Arithmetic.Integer.mk_numeral_i ctx 0 in
    let one   = Arithmetic.Integer.mk_numeral_i ctx 1 in

    (* --- height_<type>: structural height, ignores stored int --------- *)
    let height_name = "height_" ^ type_name in
    let height_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx
      (height_name ^ "__impl") [list_sort] int_sort in
    Hashtbl.replace Logic.registered_functions height_name height_decl;

    let height_body =
      List.fold_right (fun (ctor_name, args) acc ->
        let recognizer  = Hashtbl.find Logic.z3_recognizer_map ctor_name in
        let field_exprs = extract_fields ctor_name args x_expr in
        let rec_fields  = List.filter_map (fun (i, bt) ->
          if is_direct_rec bt then Some (List.nth field_exprs i) else None
        ) (List.mapi (fun i bt -> (i, bt)) args) in
        let branch_val = match rec_fields with
          | [] -> zero
          | children ->
              let hs    = List.map (fun r -> Expr.mk_app ctx height_decl [r]) children in
              let max2 a b = Boolean.mk_ite ctx (Arithmetic.mk_ge ctx a b) a b in
              let max_h = List.fold_left max2 (List.hd hs) (List.tl hs) in
              Arithmetic.mk_add ctx [one; max_h]
        in
        Boolean.mk_ite ctx (Expr.mk_app ctx recognizer [x_expr]) branch_val acc
      ) ctors zero
    in
    Z3.FuncDecl.add_rec_def ctx height_decl [x_expr] height_body;

    (* Global axiom: height_<type> is always >= 0. Same reasoning as
       len_nonneg above (Z3 cannot derive non-negativity of a recursively-
       defined function from its define-funs-rec equations alone — that
       needs induction, which E-matching/MBQI doesn't reliably discover on
       its own for this shape). This specifically matters for is_avl_<type>
       preservation proofs through insertion: e.g. proving the balance
       condition |height(l)-height(r)|<=1 for a freshly-built leaf-adjacent
       node needs both heights bounded above (from is_avl_<type>'s own
       stored-height/balance facts) AND below by 0, or the "difference is
       small" conclusion doesn't follow. Gated on whether the program's
       specs mention height_<type> OR is_avl_<type> (a spec can drive
       height reasoning purely through is_avl_<type> without ever writing
       "height_avl" literally, e.g. via a helper's own is_avl_<type>
       postcondition), mirroring len_nonneg's own multi-name gating for
       the same reason (cardinal_<type> vs len_<type>). *)
    let height_bv = Quantifier.mk_bound ctx 0 list_sort in
    let height_app_nn = Expr.mk_app ctx height_decl [height_bv] in
    let height_nonneg_trigger = [Quantifier.mk_pattern ctx [height_app_nn]] in
    let height_nonneg =
      Quantifier.mk_forall ctx [list_sort] [Symbol.mk_string ctx "hxs"]
        (Arithmetic.mk_ge ctx height_app_nn zero)
        None height_nonneg_trigger [] None None
      |> Quantifier.expr_of_quantifier
    in
    if mentions_predicate height_name || mentions_predicate ("is_avl_" ^ type_name) then begin
      Z3.Solver.add solver [height_nonneg];
      Logic.axiom_registry := height_nonneg :: !Logic.axiom_registry
    end else
      log "[Solver] Skipping height-nonneg lemma for '%s' (%s) — not referenced in program specs\n"
        type_name height_name;

    (* --- is_avl_<type>: balance + BST ordering + stored height -------- *)
    let is_avl_name = "is_avl_" ^ type_name in
    let is_avl_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx is_avl_name
      [list_sort] bool_sort in
    Hashtbl.replace Logic.shape_pred_registry is_avl_name is_avl_decl;
    Hashtbl.replace Logic.shape_pred_registry "is_avl" is_avl_decl;
    Hashtbl.replace Logic.shape_pred_registry "is_avl" is_avl_decl; (* short alias *)

    let is_avl_body =
      List.fold_right (fun (ctor_name, args) acc ->
        let recognizer  = Hashtbl.find Logic.z3_recognizer_map ctor_name in
        let field_exprs = extract_fields ctor_name args x_expr in
        let int_data    = List.map (fun i -> List.nth field_exprs i) (data_int_indices args) in
        let rec_fields  = List.filter_map (fun (i, bt) ->
          if is_direct_rec bt then Some (List.nth field_exprs i) else None
        ) (List.mapi (fun i bt -> (i, bt)) args) in

        let branch_val = match rec_fields, int_data with
          | [], _ -> Boolean.mk_true ctx

          | [left; right], [val_f] ->
              let hl = Expr.mk_app ctx height_decl [left] in
              let hr = Expr.mk_app ctx height_decl [right] in
              (* Balance: |height(left) - height(right)| <= 1 *)
              let bal_lr = Arithmetic.mk_le ctx (Arithmetic.mk_sub ctx [hl; hr]) one in
              let bal_rl = Arithmetic.mk_le ctx (Arithmetic.mk_sub ctx [hr; hl]) one in
              (* Stored height correctness *)
              let max2 a b = Boolean.mk_ite ctx (Arithmetic.mk_ge ctx a b) a b in
              let height_ok = match stored_height_index args with
                | Some h_idx ->
                    let stored_h = List.nth field_exprs h_idx in
                    [Boolean.mk_eq ctx stored_h
                       (Arithmetic.mk_add ctx [one; max2 hl hr])]
                | None -> []
              in
              (* BST ordering: all left values < val, all right values > val *)
              let bst_order = [
                Expr.mk_app ctx all_less_decl [left;  val_f];
                Expr.mk_app ctx all_gt_decl   [right; val_f]
              ] in
              mk_and_safe ctx (
                [ Expr.mk_app ctx is_avl_decl [left];
                  Expr.mk_app ctx is_avl_decl [right];
                  bal_lr; bal_rl ]
                @ bst_order
                @ height_ok)

          | children, _ ->
              let hs       = List.map (fun r -> Expr.mk_app ctx height_decl [r]) children in
              let rec_avls = List.map (fun r -> Expr.mk_app ctx is_avl_decl [r]) children in
              let rec pairs = function
                | a :: (b :: _ as tl) ->
                    Arithmetic.mk_le ctx (Arithmetic.mk_sub ctx [a; b]) one ::
                    Arithmetic.mk_le ctx (Arithmetic.mk_sub ctx [b; a]) one :: pairs tl
                | _ -> []
              in
              mk_and_safe ctx (rec_avls @ pairs hs)
        in
        Boolean.mk_ite ctx (Expr.mk_app ctx recognizer [x_expr]) branch_val acc
      ) ctors (Boolean.mk_true ctx)
    in
    Z3.FuncDecl.add_rec_def ctx is_avl_decl [x_expr] is_avl_body;
    let tree_var = Quantifier.mk_bound ctx 2 list_sort in
    let bound_var = Quantifier.mk_bound ctx 1 int_sort in
    let u_var = Quantifier.mk_bound ctx 0 int_sort in
    let tree_sym = Symbol.mk_string ctx "tree" in
    let bound_sym = Symbol.mk_string ctx "bound" in
    let u_sym = Symbol.mk_string ctx "u" in

    (* forall tree bound u, all_greater tree bound /\ mem tree u => u > bound *)
    let mem_app_avl = Expr.mk_app ctx mem_decl [tree_var; u_var] in
    let all_gt_app_avl = Expr.mk_app ctx all_gt_decl [tree_var; bound_var] in
    let all_less_app_avl = Expr.mk_app ctx all_less_decl [tree_var; bound_var] in
    (* Explicit E-matching triggers, mirroring the already-validated
       non-AVL binary-node section's own all_gt_bridge_bst/
       all_less_bridge_bst (see that section's comment) — previously an
       empty pattern list here, which per that section's own documented
       history forces unguarded MBQI search on every query for this type
       regardless of relevance. Also previously never registered into
       Logic.axiom_registry at all (only Z3.Solver.add solver), so
       check_validity's own primary fresh-solver-per-query path (loaded
       exclusively from axiom_registry) could never see it — confirmed
       dead code for any is_avl-classified type until this fix; see
       avl_insert.ml's `insert`, whose is_avl_avl-preservation proof
       needs exactly this bridge to turn insert's own membership-
       preservation axiom into the bound fact is_avl_avl's own BST-
       ordering component requires. *)
    let all_gt_pattern_avl = Quantifier.mk_pattern ctx [all_gt_app_avl; mem_app_avl] in
    let all_less_pattern_avl = Quantifier.mk_pattern ctx [all_less_app_avl; mem_app_avl] in
    let all_gt_bridge =
      let premise = Boolean.mk_and ctx [all_gt_app_avl; mem_app_avl] in
      let conclusion = Arithmetic.mk_gt ctx u_var bound_var in
      Quantifier.mk_forall ctx
        [list_sort; int_sort; int_sort]
        [tree_sym; bound_sym; u_sym]
        (Boolean.mk_implies ctx premise conclusion)
        None [all_gt_pattern_avl] [] None None
      |> Quantifier.expr_of_quantifier
    in

    (* forall tree bound u, all_less tree bound /\ mem tree u => u < bound *)
    let all_less_bridge =
      let premise = Boolean.mk_and ctx [all_less_app_avl; mem_app_avl] in
      let conclusion = Arithmetic.mk_lt ctx u_var bound_var in
      Quantifier.mk_forall ctx
        [list_sort; int_sort; int_sort]
        [tree_sym; bound_sym; u_sym]
        (Boolean.mk_implies ctx premise conclusion)
        None [all_less_pattern_avl] [] None None
      |> Quantifier.expr_of_quantifier
    in

    Z3.Solver.add solver [all_gt_bridge; all_less_bridge];
    if not skip_bst then
      Logic.axiom_registry := all_gt_bridge :: all_less_bridge :: !Logic.axiom_registry;

    (* forall t a b, is_avl(t) /\ ord_left(t,a,b) => a > b
       forall t a b, is_avl(t) /\ ord_right(t,a,b) => a < b

       ord_left/ord_right (section 4b, above is_avl_<type> even exists —
       hence this bridge has to live down here, once is_avl_decl is in
       scope) are PURELY POSITIONAL: ord_left(t,a,b) means "somewhere in
       t there's a node valued a whose LEFT subtree contains b" — no
       value-ordering guarantee is built into their own recursive
       definition at all (it's defined via mem_decl, not all_less/
       all_greater). The genuine ordering fact ("a node's left-subtree
       members are always smaller than the node itself, and this holds
       at every depth, not just the immediate children is_avl's own
       recursive definition directly asserts") only follows once
       is_avl(t) is also assumed: is_avl propagates its own ordering+
       balance invariant down to EVERY subtree of t by construction (its
       own recursive definition requires is_avl of both children at
       every level), so whichever specific node ord_left(t,a,b) is
       witnessing (the one valued a) sits inside a subtree that is
       itself a valid is_avl tree, and that subtree's own all_less
       component directly gives a > (everything in its left subtree),
       b included.

       Genuinely inductive (recurses through t's own structure exactly
       as ord_left/ord_right's own definitions do) — asserted directly
       as a trusted axiom, not re-derived, matching this file's own
       established convention for this exact class of fact (all_gt_bridge/
       all_less_bridge just above are the identical shape: hand-verified
       true from the predicates' own recursive definitions, asserted,
       never internally re-proven via a separate Z3-checked deduction).
       Single-term trigger on the ord_left/ord_right atom itself (not a
       joint pattern with is_avl) — matches this file's own established
       "prefer the rarer, more specific atom as the sole trigger term"
       convention (see the witness lemmas' own comment on trigger
       overhead) — cheaper than a joint pattern, and correct regardless:
       the axiom's own premise still requires is_avl(t) to conclude
       anything, so firing on ord_left/ord_right alone never over-applies,
       it just costs nothing extra when is_avl doesn't happen to hold. *)
    let ord_left_app_for_bridge  = Expr.mk_app ctx ord_left_decl  [tree_var; bound_var; u_var] in
    let ord_right_app_for_bridge = Expr.mk_app ctx ord_right_decl [tree_var; bound_var; u_var] in
    let ord_left_ordering_bridge =
      let premise = Boolean.mk_and ctx [
        Expr.mk_app ctx is_avl_decl [tree_var];
        ord_left_app_for_bridge
      ] in
      let conclusion = Arithmetic.mk_gt ctx bound_var u_var in
      Quantifier.mk_forall ctx
        [list_sort; int_sort; int_sort]
        [tree_sym; bound_sym; u_sym]
        (Boolean.mk_implies ctx premise conclusion)
        None [Quantifier.mk_pattern ctx [ord_left_app_for_bridge]] [] None None
      |> Quantifier.expr_of_quantifier
    in
    let ord_right_ordering_bridge =
      let premise = Boolean.mk_and ctx [
        Expr.mk_app ctx is_avl_decl [tree_var];
        ord_right_app_for_bridge
      ] in
      let conclusion = Arithmetic.mk_lt ctx bound_var u_var in
      Quantifier.mk_forall ctx
        [list_sort; int_sort; int_sort]
        [tree_sym; bound_sym; u_sym]
        (Boolean.mk_implies ctx premise conclusion)
        None [Quantifier.mk_pattern ctx [ord_right_app_for_bridge]] [] None None
      |> Quantifier.expr_of_quantifier
    in
    Z3.Solver.add solver [ord_left_ordering_bridge; ord_right_ordering_bridge];
    if not skip_bst then
      Logic.axiom_registry :=
        ord_left_ordering_bridge :: ord_right_ordering_bridge :: !Logic.axiom_registry;

    (* Same witness-violator lemmas as the non-AVL binary-node section
       below (see that section's own comment for the full rationale) —
       needed here too since a type gets classified as AVL (this branch)
       instead of the plain non-AVL binary-node path whenever it has a
       second int field alongside the ordering value (e.g. a height/
       balance field), which is common for real BST implementations
       (confirmed: data/cameleer_set.ml's `tree = Node of tree*int*tree*int`
       hits this branch, not section 7b, and its is_bst-preservation proof
       for `add` had no witness lemma available at all before this). *)
    let witness_all_less =
      FuncDecl.mk_func_decl_s ctx ("witness_all_less_" ^ type_name)
        [list_sort; int_sort] int_sort in
    let witness_all_gt =
      FuncDecl.mk_func_decl_s ctx ("witness_all_greater_" ^ type_name)
        [list_sort; int_sort] int_sort in
    (* Register with shape_pred_registry so filter_relevant_axioms (see
       its own comment) treats these witness functions the same as any
       other shape-predicate name — i.e. excluded when computing an
       axiom's "subject", so this lemma's only real subject is
       all_less/all_greater/mem (which it shares with is_bst) and gets
       treated as a "no determinable subject — keep unconditionally"
       generic bridge. Without this, filter_relevant_axioms silently
       dropped the whole lemma for every query, since its own witness
       symbol never appears in any user-level spec goal — confirmed via
       direct trace: the axiom text never appeared in the Z3 query at
       all despite being in axiom_registry, for every test tried. *)
    Hashtbl.replace Logic.shape_pred_registry
      ("witness_all_less_" ^ type_name) witness_all_less;
    Hashtbl.replace Logic.shape_pred_registry
      ("witness_all_greater_" ^ type_name) witness_all_gt;
    (* Fresh De Bruijn-indexed bound vars for this 2-variable quantifier —
       must NOT reuse tree_var/bound_var (indices 2/1) from the 3-variable
       bridge lemmas above: index 2 is only valid inside a quantifier with
       at least 3 bound slots, and silently refers to something else (an
       enclosing scope's variable, or nothing) in a 2-variable one.
       Confirmed via direct trace: reusing them here printed the second
       all_less_tree argument as the bare name "tree" (the *outer*
       variable) instead of "bound", a genuine De Bruijn indexing bug, not
       just a display quirk. *)
    let w_tree_var = Quantifier.mk_bound ctx 1 list_sort in
    let w_bound_var = Quantifier.mk_bound ctx 0 int_sort in
    (* Explicit E-matching triggers on the positive all_less/all_greater
       atom (not the negated premise — arithmetic/negation aren't usable
       as match terms): without these, an empty pattern list forces Z3
       into unguarded MBQI search for this axiom on *every* query
       involving this type, even ones with nothing to do with all_less/
       all_greater at all (confirmed: this alone accounted for roughly
       half the ~2s of overhead measured on data/heap_add.ml's `add`, an
       is_heap-only proof that never mentions all_less/all_greater).
       With a real trigger, the axiom only costs anything when
       all_less(tree,bound)/all_greater(tree,bound) actually appears as a
       ground term somewhere — exactly the queries that need it. *)
    let all_less_witness_lemma =
      let w = Expr.mk_app ctx witness_all_less [w_tree_var; w_bound_var] in
      let all_less_app = Expr.mk_app ctx all_less_decl [w_tree_var; w_bound_var] in
      let wpat = Quantifier.mk_pattern ctx [all_less_app] in
      let premise = Boolean.mk_not ctx all_less_app in
      let conclusion = Boolean.mk_and ctx [
        Expr.mk_app ctx mem_decl [w_tree_var; w];
        Arithmetic.mk_ge ctx w w_bound_var
      ] in
      Quantifier.mk_forall ctx
        [list_sort; int_sort]
        [tree_sym; bound_sym]
        (Boolean.mk_implies ctx premise conclusion)
        None [wpat] [] None None
      |> Quantifier.expr_of_quantifier
    in
    let all_gt_witness_lemma =
      let w = Expr.mk_app ctx witness_all_gt [w_tree_var; w_bound_var] in
      let all_gt_app = Expr.mk_app ctx all_gt_decl [w_tree_var; w_bound_var] in
      let wpat = Quantifier.mk_pattern ctx [all_gt_app] in
      let premise = Boolean.mk_not ctx all_gt_app in
      let conclusion = Boolean.mk_and ctx [
        Expr.mk_app ctx mem_decl [w_tree_var; w];
        Arithmetic.mk_le ctx w w_bound_var
      ] in
      Quantifier.mk_forall ctx
        [list_sort; int_sort]
        [tree_sym; bound_sym]
        (Boolean.mk_implies ctx premise conclusion)
        None [wpat] [] None None
      |> Quantifier.expr_of_quantifier
    in
    if not skip_bst then
      axiom_registry := all_less_witness_lemma :: all_gt_witness_lemma :: !axiom_registry
    else
      log "[Solver] Skipping AVL/BST witness lemmas for '%s' — not referenced in program specs\n"
        type_name;
    log "[Solver] Derived AVL predicates for '%s': %s, %s\n"
      type_name height_name is_avl_name

  end;

  (* ================================================================= *)
  (* 7. BST PREDICATE                                                   *)
  (*    is_bst_X : X -> Bool                                           *)
  (*    Fires for any type with a binary node (one int, two rec).       *)
  (*    For AVL types is_avl => is_bst; provided separately for specs  *)
  (*    that only need ordering, not balance.                           *)
  (* ================================================================= *)

  if has_binary_node && not skip_bst then begin

    let is_bst_name = "is_bst_" ^ type_name in
    let is_bst_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx is_bst_name
      [list_sort] bool_sort in
    Hashtbl.replace Logic.shape_pred_registry is_bst_name is_bst_decl;
    Hashtbl.replace Logic.shape_pred_registry "is_bst" is_bst_decl;

    let is_bst_body =
      List.fold_right (fun (ctor_name, args) acc ->
        let recognizer  = Hashtbl.find Logic.z3_recognizer_map ctor_name in
        let field_exprs = extract_fields ctor_name args x_expr in
        let int_data    = List.map (fun i -> List.nth field_exprs i)
          (data_int_indices args) in
        let rec_fields  = List.filter_map (fun (i, bt) ->
          if is_direct_rec bt then Some (List.nth field_exprs i) else None
        ) (List.mapi (fun i bt -> (i, bt)) args) in
        let branch_val = match rec_fields, int_data with
          | [], _              -> Boolean.mk_true ctx
          | [left; right], [val_f] ->
              mk_and_safe ctx [
                Expr.mk_app ctx is_bst_decl  [left];
                Expr.mk_app ctx is_bst_decl  [right];
                Expr.mk_app ctx all_less_decl [left;  val_f];
                Expr.mk_app ctx all_gt_decl   [right; val_f]
              ]
          | children, _ ->
              mk_and_safe ctx
                (List.map (fun r -> Expr.mk_app ctx is_bst_decl [r]) children)
        in
        Boolean.mk_ite ctx (Expr.mk_app ctx recognizer [x_expr]) branch_val acc
      ) ctors (Boolean.mk_true ctx)
    in
    Z3.FuncDecl.add_rec_def ctx is_bst_decl [x_expr] is_bst_body;

    (* Root membership bridge:                                              *)
    (*   is_bst(t) /\ is_Node(t)  =>  mem_bst(t, Node_f1(t))              *)
    (*                                                                      *)
    (* Closes the gap between the stronger spec                             *)
    (*   forall u, mem_bst t u ==> (v >= u /\ mem_bst t v)                 *)
    (* and the weaker spec                                                  *)
    (*   forall u, mem_bst t u ==> v >= u                                  *)
    (*                                                                      *)
    (* Proof chain for the IH step (rt = Node(rlt,rx,rrt), u = root x):    *)
    (*   is_bst(rt) fires this bridge  =>  mem_bst(rt, rx)                 *)
    (*   all_gt_bridge: all_greater(rt,x) /\ mem_bst(rt,rx)  =>  rx > x   *)
    (*   IH:            mem_bst(rt,rx)                         =>  v3 >= rx *)
    (*   arithmetic:    v3 >= rx > x                           =>  v3 >= x  *)
    (let node_ctor_opt =
       List.find_opt (fun (_, args) ->
         List.length (data_int_indices args) = 1 &&
         List.length (List.filter is_direct_rec args) = 2
       ) ctors
     in
     match node_ctor_opt with
     | Some (ctor_name, args) ->
         let int_idx  = List.hd (data_int_indices args) in
         let sel_name = ctor_name ^ "_f" ^ string_of_int int_idx in
         (match Hashtbl.find_opt Logic.selector_registry sel_name,
                Hashtbl.find_opt Logic.z3_recognizer_map ctor_name with
          | Some val_sel, Some node_recog ->
              let t_bv        = Quantifier.mk_bound ctx 0 list_sort in
              let is_bst_app  = Expr.mk_app ctx is_bst_decl [t_bv] in
              let is_node_app = Expr.mk_app ctx node_recog  [t_bv] in
              let val_t       = Expr.mk_app ctx val_sel     [t_bv] in
              let mem_root    = Expr.mk_app ctx mem_decl    [t_bv; val_t] in
              (* Explicit trigger on the antecedent's positive atom
                 (is_bst(t)), not an empty pattern list — mirrors the fix
                 already applied to the all_less/all_greater witness
                 lemmas in this same function (see this codebase's own
                 CLAUDE.md, "Fixed: query overhead from the new
                 witness/bridge lemmas"): an empty pattern list forces Z3
                 into unguarded MBQI search for this axiom on *every*
                 query involving this type, whether or not the query
                 actually needs BST reasoning at all — costly for any
                 type that also gets a spurious co-derived is_bst_X (a
                 generic binary-node shape structurally matches BST
                 detection regardless of the type's real intent, e.g. a
                 max-heap/min-heap `heap` type). With a real trigger, this
                 bridge only costs anything once is_bst_X(t) actually
                 appears as a ground term somewhere in the query —
                 confirmed via data/heap_extract_last_val.ml, whose
                 mem_heap-only goal never mentions is_bst_heap at all. *)
              let bridge_pattern = Quantifier.mk_pattern ctx [is_bst_app] in
              let bridge = Quantifier.mk_forall ctx
                [list_sort] [Symbol.mk_string ctx "t"]
                (Boolean.mk_implies ctx
                  (Boolean.mk_and ctx [is_bst_app; is_node_app])
                  mem_root)
                None [bridge_pattern] [] None None
              in
              if not skip_bst then begin
                axiom_registry :=
                  Quantifier.expr_of_quantifier bridge :: !axiom_registry;
                log "[Solver] Registered BST root-membership bridge for '%s'\n"
                  type_name
              end else
                log "[Solver] Skipping BST root-membership bridge for '%s' — not referenced in program specs\n"
                  type_name
          | _ -> ())
     | None -> ());

    log "[Solver] Derived BST predicate for '%s': %s\n" type_name is_bst_name

  end;

  (* ================================================================= *)
  (* 7b. ALL_GT / ALL_LESS BRIDGE LEMMAS for non-AVL binary-node types  *)
  (* Only registered for types with a binary-node shape (one int, two  *)
  (* recursive fields) that are not AVL (AVL gets its own bridges in   *)
  (* section 6). This guard is REQUIRED — without it these axioms were *)
  (* being registered for EVERY type including plain `list`, adding 2  *)
  (* spurious quantified pattern-axioms over mem_list/all_greater_list/ *)
  (* all_less_list to axiom_registry for programs with no tree ADT at  *)
  (* all. Combined with mbqi=true and the auto-emitted define-funs-rec, *)
  (* this caused Z3 to return UNKNOWN even on trivial pure-int queries  *)
  (* (e.g. `max.ml`'s `(y = x)` spec, which is unrelated to lists).     *)
  (* ================================================================= *)
  if has_binary_node && not is_avl_type && not skip_bst then begin
  let tree_var = Quantifier.mk_bound ctx 2 list_sort in
  let bound_var = Quantifier.mk_bound ctx 1 int_sort in
  let u_var = Quantifier.mk_bound ctx 0 int_sort in
  let tree_sym = Symbol.mk_string ctx "tree" in
  let bound_sym = Symbol.mk_string ctx "bound" in
  let u_sym = Symbol.mk_string ctx "u" in

  let mem_app = Expr.mk_app ctx mem_decl [tree_var; u_var] in
  let all_gt_app = Expr.mk_app ctx all_gt_decl [tree_var; bound_var] in
  let all_less_app = Expr.mk_app ctx all_less_decl [tree_var; bound_var] in

  (* 1. Create explicit E-matching triggers for both lemmas *)
  let all_gt_pattern = Quantifier.mk_pattern ctx [all_gt_app; mem_app] in
  let all_less_pattern = Quantifier.mk_pattern ctx [all_less_app; mem_app] in

  let all_gt_bridge_bst =
    let premise = Boolean.mk_and ctx [all_gt_app; mem_app] in
    let conclusion = Arithmetic.mk_gt ctx u_var bound_var in
    Quantifier.mk_forall ctx
      [list_sort; int_sort; int_sort]
      [tree_sym; bound_sym; u_sym]
      (Boolean.mk_implies ctx premise conclusion)
      None
      [all_gt_pattern] (* 2. Inject the pattern here *)
      [] None None
    |> Quantifier.expr_of_quantifier
  in

  let all_less_bridge_bst =
    let premise = Boolean.mk_and ctx [all_less_app; mem_app] in
    let conclusion = Arithmetic.mk_lt ctx u_var bound_var in
    Quantifier.mk_forall ctx
      [list_sort; int_sort; int_sort]
      [tree_sym; bound_sym; u_sym]
      (Boolean.mk_implies ctx premise conclusion)
      None
      [all_less_pattern] (* 3. Inject the pattern here *)
      [] None None
    |> Quantifier.expr_of_quantifier
  in

  (* Witness-violator lemmas: the bridge lemmas above only go the direction
     "all_less/all_greater implies every member respects the bound" — a
     self-recursive is_bst preservation proof (e.g. BST insert) needs the
     *other* direction too: "every member respects the bound implies
     all_less/all_greater holds". That fact's antecedent is itself a
     forall ("forall u, mem(t,u) => u<bound"), which E-matching can't use
     directly as a hypothesis (nothing to match on until some concrete u
     is already in play). Skolemizing the contrapositive avoids needing
     real existential quantification (not supported in this verifier's
     spec grammar at all): introduce an uninterpreted "witness" function
     that, whenever all_less/all_greater actually fails, names a concrete
     member exhibiting the violation. A refutation-style proof that ends
     up assuming all_less/all_greater doesn't hold gets that witness for
     free, and if some other fact in scope already establishes "forall u,
     mem(t,u) => u respects bound" (e.g. from combining an insert's own
     membership spec with the original tree's all_less/all_greater), the
     bridge lemmas' own mem(...) pattern above fires on the witness itself
     — a real member — and contradicts the witness's own out-of-bound
     property, closing the proof. *)
  let witness_all_less =
    FuncDecl.mk_func_decl_s ctx ("witness_all_less_" ^ type_name)
      [list_sort; int_sort] int_sort in
  let witness_all_gt =
    FuncDecl.mk_func_decl_s ctx ("witness_all_greater_" ^ type_name)
      [list_sort; int_sort] int_sort in
  (* See the AVL-section copy of this lemma for why this registration is
     required — without it, filter_relevant_axioms silently drops this
     entire lemma for every query, since its own witness symbol never
     appears in any user-level spec goal. *)
  Hashtbl.replace Logic.shape_pred_registry
    ("witness_all_less_" ^ type_name) witness_all_less;
  Hashtbl.replace Logic.shape_pred_registry
    ("witness_all_greater_" ^ type_name) witness_all_gt;
  (* Fresh De Bruijn-indexed bound vars for this 2-variable quantifier —
     see the AVL-section copy of this lemma for why reusing tree_var/
     bound_var (indices 2/1, only valid inside the 3-variable bridge
     lemmas above) here is a genuine indexing bug, not just style. *)
  let w_tree_var = Quantifier.mk_bound ctx 1 list_sort in
  let w_bound_var = Quantifier.mk_bound ctx 0 int_sort in
  (* See the AVL-section copy of this lemma for why explicit triggers
     (on the positive all_less/all_greater atom, not the negated premise)
     matter — without them this axiom cost something on every query
     involving this type via unguarded MBQI, whether or not the query had
     anything to do with all_less/all_greater at all. *)
  let all_less_witness_lemma =
    let w = Expr.mk_app ctx witness_all_less [w_tree_var; w_bound_var] in
    let all_less_app = Expr.mk_app ctx all_less_decl [w_tree_var; w_bound_var] in
    let wpat = Quantifier.mk_pattern ctx [all_less_app] in
    let premise = Boolean.mk_not ctx all_less_app in
    let conclusion = Boolean.mk_and ctx [
      Expr.mk_app ctx mem_decl [w_tree_var; w];
      Arithmetic.mk_ge ctx w w_bound_var
    ] in
    Quantifier.mk_forall ctx
      [list_sort; int_sort]
      [tree_sym; bound_sym]
      (Boolean.mk_implies ctx premise conclusion)
      None [wpat] [] None None
    |> Quantifier.expr_of_quantifier
  in
  let all_gt_witness_lemma =
    let w = Expr.mk_app ctx witness_all_gt [w_tree_var; w_bound_var] in
    let all_gt_app = Expr.mk_app ctx all_gt_decl [w_tree_var; w_bound_var] in
    let wpat = Quantifier.mk_pattern ctx [all_gt_app] in
    let premise = Boolean.mk_not ctx all_gt_app in
    let conclusion = Boolean.mk_and ctx [
      Expr.mk_app ctx mem_decl [w_tree_var; w];
      Arithmetic.mk_le ctx w w_bound_var
    ] in
    Quantifier.mk_forall ctx
      [list_sort; int_sort]
      [tree_sym; bound_sym]
      (Boolean.mk_implies ctx premise conclusion)
      None [wpat] [] None None
    |> Quantifier.expr_of_quantifier
  in
  if not skip_bst then
    axiom_registry := all_less_witness_lemma :: all_gt_witness_lemma
                      :: all_gt_bridge_bst :: all_less_bridge_bst :: !axiom_registry
  else
    log "[Solver] Skipping BST witness/bridge lemmas for '%s' — not referenced in program specs\n"
      type_name
  end;
  (* ================================================================= *)
  (* 8. CROSS PREDICATE  (Zhu, Petri, Jagannathan — PLDI 2016)        *)
  (*    cross_X : X -> Int -> Int -> Bool                              *)
  (*    cross t u v = exists node n in t,                              *)
  (*                    u in left-subtree(n) /\ v in right-subtree(n)  *)
  (*    Bridge: is_bst t /\ cross t u v => u < v                       *)
  (*    Enables verifying in-order traversal specs.                    *)
  (* ================================================================= *)

  if has_binary_node && not skip_bst then begin

    let cross_name = "cross_" ^ type_name in
    let cross_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx cross_name
      [list_sort; int_sort; int_sort] bool_sort in
    Hashtbl.replace Logic.shape_pred_registry cross_name cross_decl;
    Hashtbl.replace Logic.shape_pred_registry "cross" cross_decl;

    let cross_body =
      List.fold_right (fun (ctor_name, args) acc ->
        let recognizer  = Hashtbl.find Logic.z3_recognizer_map ctor_name in
        let field_exprs = extract_fields ctor_name args x_expr in
        let rec_fields  = List.filter_map (fun (i, bt) ->
          if is_direct_rec bt then Some (List.nth field_exprs i) else None
        ) (List.mapi (fun i bt -> (i, bt)) args) in
        let branch_val = match rec_fields with
          | [left; right] ->
              Boolean.mk_or ctx [
                (* u left of this node's val, v right of it *)
                Boolean.mk_and ctx [
                  Expr.mk_app ctx mem_decl [left;  u_expr];
                  Expr.mk_app ctx mem_decl [right; v_expr]];
                (* cross relation entirely within left subtree *)
                Expr.mk_app ctx cross_decl [left;  u_expr; v_expr];
                (* cross relation entirely within right subtree *)
                Expr.mk_app ctx cross_decl [right; u_expr; v_expr]
              ]
          | _ -> Boolean.mk_false ctx
        in
        Boolean.mk_ite ctx (Expr.mk_app ctx recognizer [x_expr]) branch_val acc
      ) ctors (Boolean.mk_false ctx)
    in
    Z3.FuncDecl.add_rec_def ctx cross_decl [x_expr; u_expr; v_expr] cross_body;

    (* Bridge: is_bst t /\ cross t u v => u < v *)
    (match Hashtbl.find_opt Logic.shape_pred_registry ("is_bst_" ^ type_name) with
     | Some is_bst_decl ->
         let t_bv = Quantifier.mk_bound ctx 2 list_sort in
         let u_bv = Quantifier.mk_bound ctx 1 int_sort  in
         let v_bv = Quantifier.mk_bound ctx 0 int_sort  in
         let pat_isbst  = Expr.mk_app ctx is_bst_decl [t_bv] in
         let pat_cross  = Expr.mk_app ctx cross_decl  [t_bv; u_bv; v_bv] in
         let trigger_cross = [Quantifier.mk_pattern ctx [pat_isbst; pat_cross]] in
         Z3.Solver.add solver [
           Quantifier.mk_forall ctx [list_sort; int_sort; int_sort]
             [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "u";
              Symbol.mk_string ctx "v"]
             (Boolean.mk_implies ctx
               (Boolean.mk_and ctx [pat_isbst; pat_cross])
               (Arithmetic.mk_lt ctx u_bv v_bv))
             None trigger_cross [] None None
           |> Quantifier.expr_of_quantifier]
     | None -> ());
    log "[Solver] Derived cross predicate for '%s': %s\n" type_name cross_name

  end;

  (* ================================================================= *)
  (* 8b. ord_left/ord_right <-> is_bst BRIDGE                          *)
  (*    Bridge: is_bst t /\ ord_left_X t u w  => w < u                 *)
  (*            is_bst t /\ ord_right_X t u w => w > u                 *)
  (*    Mirrors the cross_X <-> is_bst bridge just above -- same class  *)
  (*    of fact, same "assert directly, not proven by Z3" discipline    *)
  (*    every bridge lemma in this file already uses. Confirmed via     *)
  (*    live testing that this is genuinely needed: a spec phrased      *)
  (*    directly as "forall u w, ord_left_X v u w ==> w < u" (rather    *)
  (*    than via an is_bst atom, or via cross_X, which already has its  *)
  (*    own bridge above) stayed "unknown" without this, confirmed not  *)
  (*    a budget issue (still unknown at 15s, 37x the normal budget).   *)
  (*    Hand-verified sound: base case vacuous (ord_left/ord_right of   *)
  (*    a leaf is false by definition, matching cross_X's own base      *)
  (*    case argument); inductive case (t = Ctor(l,val,r)) composes the *)
  (*    existing all_less_bridge_bst/all_gt_bridge_bst above with       *)
  (*    is_bst's own direct unfold for the case where u is this node's  *)
  (*    own stored value and w is a member of l (or r), or applies this *)
  (*    SAME lemma one level down via is_bst's own is_bst(l)/is_bst(r)  *)
  (*    conjuncts for the other two disjuncts of ord_left_X/ord_right_X *)
  (*    own recursive definition -- exactly the argument structure the  *)
  (*    cross_X bridge above already relies on for its own soundness.   *)
  (* ================================================================= *)
  if has_binary_node && not skip_bst then begin
    (match Hashtbl.find_opt Logic.shape_pred_registry ("is_bst_" ^ type_name),
           Hashtbl.find_opt Logic.shape_pred_registry ("ord_left_" ^ type_name),
           Hashtbl.find_opt Logic.shape_pred_registry ("ord_right_" ^ type_name) with
     | Some is_bst_decl2, Some ord_left_decl2, Some ord_right_decl2 ->
         let t_bv = Quantifier.mk_bound ctx 2 list_sort in
         let u_bv = Quantifier.mk_bound ctx 1 int_sort in
         let w_bv = Quantifier.mk_bound ctx 0 int_sort in
         let pat_isbst = Expr.mk_app ctx is_bst_decl2 [t_bv] in
         let pat_ord_left  = Expr.mk_app ctx ord_left_decl2  [t_bv; u_bv; w_bv] in
         let pat_ord_right = Expr.mk_app ctx ord_right_decl2 [t_bv; u_bv; w_bv] in
         let mk_lemma pat_ord op =
           Quantifier.mk_forall ctx [list_sort; int_sort; int_sort]
             [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "u"; Symbol.mk_string ctx "w"]
             (Boolean.mk_implies ctx
                (Boolean.mk_and ctx [pat_isbst; pat_ord])
                (op w_bv u_bv))
             None [Quantifier.mk_pattern ctx [pat_isbst; pat_ord]] [] None None
           |> Quantifier.expr_of_quantifier
         in
         let ord_left_bridge_bst  = mk_lemma pat_ord_left  (Arithmetic.mk_lt ctx) in
         let ord_right_bridge_bst = mk_lemma pat_ord_right (Arithmetic.mk_gt ctx) in
         Z3.Solver.add solver [ord_left_bridge_bst; ord_right_bridge_bst];
         Logic.axiom_registry :=
           ord_left_bridge_bst :: ord_right_bridge_bst :: !Logic.axiom_registry;
         log "[Solver] Derived ord_left/ord_right <-> is_bst bridge for '%s'\n" type_name
     | _ -> ())
  end;

  (* ================================================================= *)
  (* 9. SORTED PREDICATE (for list-like ADTs)                          *)
  (*    sorted_X : X -> Bool                                           *)
  (*    Fires for any type with exactly one nullary ctor and one        *)
  (*    non-null ctor with exactly one int and one rec field.           *)
  (*    sorted(Cons h t) = all_greater t h /\ sorted t                 *)
  (* ================================================================= *)

  let is_sorted_list_shape =
    let nullary  = List.filter (fun (_, args) -> args = []) ctors in
    let non_null = List.filter (fun (_, args) -> args <> []) ctors in
    List.length nullary = 1 &&
    List.length non_null = 1 &&
    (let (_, args) = List.hd non_null in
     List.length (data_int_indices args) = 1 &&
     List.length (List.filter (fun bt -> is_direct_rec bt) args) = 1)
  in

  if is_sorted_list_shape then begin

    let sorted_name = "sorted_" ^ type_name in
    let sorted_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx sorted_name
      [list_sort] bool_sort in
    Hashtbl.replace Logic.shape_pred_registry sorted_name sorted_decl;
    Hashtbl.replace Logic.shape_pred_registry "sorted" sorted_decl;

    let sorted_body =
      List.fold_right (fun (ctor_name, args) acc ->
        let recognizer  = Hashtbl.find Logic.z3_recognizer_map ctor_name in
        let field_exprs = extract_fields ctor_name args x_expr in
        let int_fields  = List.map (fun i -> List.nth field_exprs i)
          (data_int_indices args) in
        let rec_fields  = List.filter_map (fun (i, bt) ->
          if is_direct_rec bt then Some (List.nth field_exprs i) else None
        ) (List.mapi (fun i bt -> (i, bt)) args) in
        let branch_val = match int_fields, rec_fields with
          | [h], [t] ->
              (* sorted(Cons h t) = all_ge t h /\ sorted t — non-strict so
                 adjacent duplicates (e.g. [0;0]) are still sorted. *)
              mk_and_safe ctx [
                Expr.mk_app ctx all_ge_decl   [t; h];
                Expr.mk_app ctx sorted_decl [t]
              ]
          | [], [] -> Boolean.mk_true ctx  (* sorted(Nil) = true *)
          | _ -> Boolean.mk_false ctx
        in
        Boolean.mk_ite ctx (Expr.mk_app ctx recognizer [x_expr]) branch_val acc
      ) ctors (Boolean.mk_true ctx)   (* null case: sorted [] = true *)
    in
    Z3.FuncDecl.add_rec_def ctx sorted_decl [x_expr] sorted_body;

    (* Tried and reverted (2026-07-25): an explicit "forall h t,
       sorted(Cons(h,t)) => all_ge(t,h) /\ sorted(t)" lemma, restating
       sorted_decl's own recursive definition as a real quantified axiom
       with its own trigger, on the theory that Z3's native
       define-funs-rec unfolding might not reliably fire when sorted_X
       is applied to a free variable merely *equal to* a constructor
       application (via a separate hypothesis) rather than a literal
       constructor application directly — motivated by
       data/insert_sort.ml's `insert` (`ord_list`-based sortedness
       clause). Built and asserted without error, but had zero
       measurable effect on that clause even after direct, repeated
       testing — ruled out as the actual gap. See CLAUDE.md for the
       fuller investigation of this specific clause. *)

    (* Monotonicity: a <= b /\ all_ge(t,b) => all_ge(t,a). Without this,
       proving that a self-recursive insert-like function preserves
       sortedness gets stuck one step short: the inductive case for
       "insert y (x::xs')" when y <= x needs "all_ge(xs', y)", but the
       only fact directly available is "all_ge(xs', x)" (from xs's own
       sortedness) plus "y <= x" — deriving the weaker bound from the
       stronger one is a genuine structural fact about all_ge's own
       recursive definition, not something Z3's generic quantifier
       instantiation reliably re-derives on its own. This is what was
       missing for `sorted_list` preservation through `insert`. *)
    let mono_t = Quantifier.mk_bound ctx 2 list_sort in
    let mono_a = Quantifier.mk_bound ctx 1 int_sort in
    let mono_b = Quantifier.mk_bound ctx 0 int_sort in
    let all_ge_b = Expr.mk_app ctx all_ge_decl [mono_t; mono_b] in
    let all_ge_a = Expr.mk_app ctx all_ge_decl [mono_t; mono_a] in
    (* An empty trigger list forces Z3 into MBQI for *every* query that
       touches sorted_list/all_ge, even ones that don't need this lemma at
       all — measured at ~10s for a query that otherwise takes ~0.03s
       (way over this project's 5s budget). A multi-pattern on
       [all_ge(t,b); all_ge(t,a)] (both structural, no arithmetic — Z3
       normalizes arithmetic internally, so a term like "a <= b" rarely
       syntactically matches a same-shaped hypothesis) covers all three
       quantified variables without needing all_ge(t,a) to already exist
       as a *hypothesis*: unfolding sorted_list's own recursive definition
       on the goal term routinely produces all_ge(t,a) as a ground
       subterm of the negated goal itself, which is enough to match on. *)
    let mono_trigger = [Quantifier.mk_pattern ctx [all_ge_b; all_ge_a]] in
    let all_ge_mono =
      Quantifier.mk_forall ctx [list_sort; int_sort; int_sort]
        [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "a";
         Symbol.mk_string ctx "b"]
        (Boolean.mk_implies ctx
          (Boolean.mk_and ctx [Arithmetic.mk_le ctx mono_a mono_b; all_ge_b])
          all_ge_a)
        None mono_trigger [] None None
      |> Quantifier.expr_of_quantifier
    in
    Z3.Solver.add solver [all_ge_mono];
    (* Also register in axiom_registry: check_validity's primary path uses
       a *fresh* solver loaded only from axiom_registry (see its own
       comment — the persistent `solver` above isn't consulted there at
       all), so a lemma only added via Z3.Solver.add never reaches that
       path. This was the actual reason the first version of this fix
       had no effect despite building and running without error.

       This registration was unconditional until 2026-07-25, but that
       was effectively moot the whole time: filter_relevant_axioms was
       (until the same date) silently dropping this lemma for almost
       every real query anyway, since all_ge_<type> had never been
       registered in shape_pred_registry (a separate, now-fixed bug —
       see that Hashtbl.replace call near this type's all_ge_decl
       definition) — an axiom whose only real subject is an unregistered
       name reads as "has a genuine, specific subject" rather than "no
       determinable subject", so it only survived filtering for a query
       that itself happened to mention "all_ge_<type>" literally, which
       essentially never occurs in a real user spec. Now that the
       registration bug is fixed, this lemma is actually kept for every
       query process-wide (as originally intended) — including ones
       having nothing to do with sortedness — confirmed via full
       regression sweep to add just enough extra axiom weight to tip one
       already-borderline, budget/instantiation-sensitive case
       (data/cameleer_leftist_heap.ml's `insert`, itself already
       documented elsewhere in this file as sitting right at this
       verifier's solving-budget edge) from `Valid` to `Unknown` —
       deterministically, not the flaky nondeterminism documented
       elsewhere. Gating this specific registration on
       mentions_predicate sorted_name (matching this file's own
       established convention for exactly this "keep the Solver.solver
       addition unconditional, gate only axiom_registry" situation)
       restores the previous, narrower scope for programs that don't
       use sortedness at all, while keeping the real, intended fix for
       ones that do. *)
    if mentions_predicate sorted_name then
      Logic.axiom_registry := all_ge_mono :: !Logic.axiom_registry
    else
      log "[Solver] Skipping all_ge_mono lemma for '%s' from axiom_registry — %s not referenced in program specs\n"
        type_name sorted_name;

    (* all_ge(t,bound) /\ mem(t,u) => u >= bound — a membership bridge,
       direct analog of the BST all_less/all_gt bridges elsewhere in this
       file, for the non-strict all_ge sorted-list reasoning uses.
       Motivated by data/cameleer_insertion_sort.ml's `insert`: its own
       recursive-case proof of `sorted_list v` needs, for the "y ::
       insert x l" branch, "all_ge(insert(x,l), y)" — derivable from
       insert's own membership axiom (mem(insert(x,l),u) => u=x ||
       mem(l,u)) plus l's sortedness (all_ge(l,y)) plus x>y, but only if
       Z3 can turn "all_ge(l,y) /\ mem(l,u)" into "u>=y" somewhere along
       the chain. No such bridge existed for all_ge specifically (only
       the mono lemma above, which weakens an already-known bound, not
       one that derives a bound from membership at all).

       Tried once before (2026-07-24) and reverted: caused
       data/cameleer_mergesort.ml's `merge` to flip from Unknown to a
       confirmed-spurious wrong-order Invalid, a symptom of the general
       "shared persistent Z3 state affects logically-unrelated queries"
       class of surprise this file documents multiple times elsewhere.
       Retried 2026-07-25 given the specific mechanism behind that
       regression class has since been substantially addressed this
       session (the parser_frontend.ml or-pattern fix, the
       add_ground_adt_instances/collect_decl_names memoization fixes) —
       re-validated via full regression sweep before keeping (see
       CLAUDE.md for the actual before/after numbers). Gated on
       mentions_predicate sorted_name, matching the sorted/ord bridge's
       own established convention — this bridge's own subject
       (all_ge_<type>) isn't something every program's specs reference,
       only ones that actually use sortedness. *)
    (let bridge_u = Quantifier.mk_bound ctx 0 int_sort in
     let bridge_t = Quantifier.mk_bound ctx 2 list_sort in
     let bridge_b = Quantifier.mk_bound ctx 1 int_sort in
     let all_ge_tb = Expr.mk_app ctx all_ge_decl [bridge_t; bridge_b] in
     let mem_tu = Expr.mk_app ctx mem_decl [bridge_t; bridge_u] in
     let bridge_pattern = Quantifier.mk_pattern ctx [all_ge_tb; mem_tu] in
     let all_ge_mem_bridge =
       Quantifier.mk_forall ctx [list_sort; int_sort; int_sort]
         [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "b";
          Symbol.mk_string ctx "u"]
         (Boolean.mk_implies ctx
           (Boolean.mk_and ctx [all_ge_tb; mem_tu])
           (Arithmetic.mk_ge ctx bridge_u bridge_b))
         None [bridge_pattern] [] None None
       |> Quantifier.expr_of_quantifier
     in
     Z3.Solver.add solver [all_ge_mem_bridge];
     if mentions_predicate sorted_name then
       Logic.axiom_registry := all_ge_mem_bridge :: !Logic.axiom_registry
     else
       log "[Solver] Skipping all_ge/mem bridge for '%s' from axiom_registry — %s not referenced in program specs\n"
         type_name sorted_name);

    (* Witness-violator lemma for all_ge — the bridge above only goes the
       direction "all_ge implies every member respects the bound"; a
       self-recursive sortedness-preservation proof (e.g. insert) needs
       the *other* direction too: "every member respects the bound
       implies all_ge holds". That fact's antecedent is itself a forall
       ("forall u, mem(t,u) => u>=bound"), which E-matching can't use
       directly as a hypothesis — Skolemize the contrapositive exactly
       like the BST all_less/all_greater witness lemmas above: an
       uninterpreted "witness" function that, whenever all_ge actually
       fails, names a concrete member exhibiting the violation (an
       element strictly less than the bound). A refutation-style proof
       assuming all_ge doesn't hold gets that witness for free, and if
       some other fact already establishes "forall u, mem(t,u) =>
       u>=bound" (e.g. insert's own membership axiom combined with the
       all_ge/mem bridge just above), the bridge's own mem(...) pattern
       fires on the witness itself and contradicts its out-of-bound
       property, closing the proof. Registered in shape_pred_registry
       for the same reason the BST witness functions are — without it,
       filter_relevant_axioms drops the whole lemma for every query,
       since its own witness symbol never appears in any user-level spec
       goal. *)
    (let witness_all_ge =
       FuncDecl.mk_func_decl_s ctx ("witness_all_ge_" ^ type_name)
         [list_sort; int_sort] int_sort in
     Hashtbl.replace Logic.shape_pred_registry
       ("witness_all_ge_" ^ type_name) witness_all_ge;
     let w_t = Quantifier.mk_bound ctx 1 list_sort in
     let w_b = Quantifier.mk_bound ctx 0 int_sort in
     let w = Expr.mk_app ctx witness_all_ge [w_t; w_b] in
     let all_ge_app = Expr.mk_app ctx all_ge_decl [w_t; w_b] in
     let wpat = Quantifier.mk_pattern ctx [all_ge_app] in
     let premise = Boolean.mk_not ctx all_ge_app in
     let conclusion = Boolean.mk_and ctx [
       Expr.mk_app ctx mem_decl [w_t; w];
       Arithmetic.mk_lt ctx w w_b
     ] in
     let all_ge_witness_lemma =
       Quantifier.mk_forall ctx [list_sort; int_sort]
         [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "b"]
         (Boolean.mk_implies ctx premise conclusion)
         None [wpat] [] None None
       |> Quantifier.expr_of_quantifier
     in
     Z3.Solver.add solver [all_ge_witness_lemma];
     if mentions_predicate sorted_name then
       Logic.axiom_registry := all_ge_witness_lemma :: !Logic.axiom_registry
     else
       log "[Solver] Skipping all_ge witness lemma for '%s' from axiom_registry — %s not referenced in program specs\n"
         type_name sorted_name);

    (* Bridge: sorted t /\ mem t u /\ mem t v /\ ord t u v => u <= v
       (non-strict, matching sorted's non-decreasing/duplicates-allowed
       semantics — ord u v means u occurs at an earlier position than v,
       not that u and v are distinct values).

       `Z3.Solver.add solver [...]` below is UNCONDITIONAL, matching
       this bridge's original (pre-2026-07-24) behavior exactly — only
       the `axiom_registry` registration a few lines down is new and
       gated. Confirmed via direct, repeated (8x each, fully
       deterministic both ways) A/B testing that gating the `solver`
       addition itself, not just `axiom_registry`, causes a real
       regression: data/cameleer_mergesort.ml's `merge` (`sorted_list v`)
       flips from a sound `Unknown` to a confirmed-spurious `Invalid`
       the moment this bridge stops being unconditionally present in
       `Solver.solver` — even though `check_validity`'s own primary path
       never consulted `Solver.solver` either way (only
       `axiom_registry`), other fallback paths do read
       `Solver.solver`'s own accumulated assertions directly as
       `extra_assertions` (see `check_implication`'s own comment
       elsewhere in this file) and evidently rely on this bridge's mere
       presence there to keep the CEX-search fallback from finding a
       wrong-order witness for completely unrelated goals — the same
       "shared persistent Z3 state affects logically-unrelated queries"
       class of surprise this session already hit twice elsewhere (the
       reverted trivially-true `is_subtype` fast path, and the reverted
       isolated-Z3-context experiment for the `mbqi=false` recheck).
       `axiom_registry`, by contrast, is genuinely safe to gate: it's
       consulted by a materially different code path
       (`filter_relevant_axioms`, whose own coarse subject-sharing
       heuristic is what caused the *other* regression — see below —
       when this bridge was left ungated there specifically). *)
    let t_bv = Quantifier.mk_bound ctx 2 list_sort in
    let u_bv = Quantifier.mk_bound ctx 1 int_sort  in
    let v_bv = Quantifier.mk_bound ctx 0 int_sort  in
    let pat_sorted = Expr.mk_app ctx sorted_decl [t_bv] in
    let pat_ord    = Expr.mk_app ctx ord_decl    [t_bv; u_bv; v_bv] in
    let trigger_sorted = [Quantifier.mk_pattern ctx [pat_sorted; pat_ord]] in
    let sorted_ord_bridge =
      Quantifier.mk_forall ctx [list_sort; int_sort; int_sort]
        [Symbol.mk_string ctx "t"; Symbol.mk_string ctx "u";
         Symbol.mk_string ctx "v"]
        (Boolean.mk_implies ctx
          (Boolean.mk_and ctx [pat_sorted; pat_ord])
          (Arithmetic.mk_le ctx u_bv v_bv))
        None trigger_sorted [] None None
      |> Quantifier.expr_of_quantifier
    in
    Z3.Solver.add solver [sorted_ord_bridge];
    (* Same bug class documented above for all_ge_mono: check_validity's
       primary path uses a FRESH solver loaded only from axiom_registry,
       never the persistent `solver` Z3.Solver.add targets above — a
       lemma only reachable through `solver` silently never gets used
       by the actual proof-search path. This bridge had exactly that
       bug (confirmed via direct inspection 2026-07-24: unlike its
       sibling all_ge_mono a few lines up, it was missing this
       registration). Gated on `mentions_predicate ord_name` (unlike the
       unconditional `Z3.Solver.add` above — see that call's own comment
       for why the two need different treatment): "list" gets registered
       for EVERY program unconditionally regardless of whether its specs
       ever reference `ord_<type>` at all, and once this bridge actually
       starts reaching `filter_relevant_axioms`-governed queries (which
       it never did before this fix, having been dead code), its
       subject-sharing heuristic can pull it into queries that share no
       real ground term with it, paying pure overhead for nothing —
       confirmed via full regression sweep: left ungated here, this
       broke two previously-`Valid` proofs in
       data/cameleer_leftist_heap.ml (`insert`/`merge`), a file whose
       own specs never mention sorted_list/ord_list/int list at all. *)
    if mentions_predicate ord_name then
      Logic.axiom_registry := sorted_ord_bridge :: !Logic.axiom_registry
    else
      log "[Solver] Skipping sorted/ord bridge lemma for '%s' from axiom_registry — ord_%s not referenced in program specs\n"
        type_name type_name;

    log "[Solver] Derived sorted predicate for '%s': %s\n" type_name sorted_name

  end;

  log "[Solver] Derived shape predicates for '%s': %s, %s, %s, %s, %s\n"
    type_name mem_name ord_name ord_left_name ord_right_name len_name


(* ------------------------------------------------------------------ *)
(*  Helpers for RList / mutual-recursion ADT registration              *)
(* ------------------------------------------------------------------ *)

(* Recursively compute a naming-string for a basetype, used to build
   deterministic pair/list sort and constructor names (e.g. "pair_int_list_tree").
   Must recurse into RList/RPair rather than falling back to a generic "elem" —
   otherwise distinct pair types like (int list * int list) and (tree * tree)
   collide on the same "pair_elem_elem" name. *)
let rec sort_component_name (bt : basetype) : string =
  match bt with
  | RInt -> "int"
  | RBool -> "bool"
  | RUserType n -> n
  | RList t -> sort_component_name t ^ "_list"
  | RPair (t1, t2) ->
      Printf.sprintf "pair_%s_%s" (sort_component_name t1) (sort_component_name t2)
  | _ -> "elem"

let list_sort_name_of bt =
  match bt with
  | RUserType n -> n ^ "_list"
  | RInt        -> "int_list"
  | RPair (t1, t2) ->
      Printf.sprintf "pair_%s_%s_list" (sort_component_name t1) (sort_component_name t2)
  | _           -> "elem_list"

(* Array.length is modeled as a plain int field (arr_len_<elem>) on the
   array_<elem> ADT (see logic.ml's type_to_sort, RArray case) — nothing
   anywhere constrains that field to be non-negative. This is a real,
   pre-existing gap (not something introduced by the shape-family/
   len-nonneg gating above): confirmed via data/vocal_countingsort.ml's
   `place`, where try_concrete_cex_search's own per-combo solver — which
   trusts a SAT result unconditionally, with no escalation the way
   check_validity's own two-tier design has — found a model with an
   array's own length field set to -1, and reported it as a genuine
   counterexample for a property (`Array.length (snd v) = Array.length
   b`) that Z3's own direct query elsewhere confirms is actually valid.
   Mirrors len_nonneg's own registration above (same axiom shape, same
   rationale — Z3 can't derive non-negativity of a stored field on its
   own, it has to be asserted). Guarded so a given element type's axiom
   is only ever registered once; called explicitly wherever an array
   type first gets used (see typechecker.ml's `verify`).

   Deliberately added ONLY to axiom_registry, NOT to the persistent
   solver (unlike len_nonneg above, and unlike shape_library.ml's own
   bridge lemmas, which add to both channels) — confirmed via direct
   A/B testing that `Z3.Solver.add solver [axiom]` on the long-lived
   persistent solver has a real, compounding cost for EVERY later query
   in the process, not just ones involving arrays: with it, data/
   bst_max.ml's `tree_max` and data/heap_extract_last_val.ml's
   `extract_last_val` (both entirely unrelated to arrays) regressed
   from a correct `invalid` back to `unknown`, consistently, even with
   the verification budget temporarily doubled — ruling out marginal
   timing noise. axiom_registry alone is sufficient for
   check_validity's own primary proving path (which is what actually
   closes vocal_countingsort.ml's `place`/`counting_sort` to `valid`,
   confirmed via trace — mbqi=false recheck UNSAT, not
   try_concrete_cex_search), so nothing is lost by leaving the
   persistent-solver channel unused here. *)
(* SEVERE SOUNDNESS BUG, FOUND AND FIXED (see date below): this function
   used to assert `forall a: array_<elem>, arr_len_<elem>(a) >= 0` as an
   unconditional, unquantified-over-nothing-else axiom straight into
   axiom_registry. That axiom is FALSE, not just unhelpful: array_<elem>
   is a raw, freely-generated Z3 ADT whose length field is a completely
   unconstrained Int — nothing in the datatype declaration itself rules
   out an inhabitant like `Arr_int(<anything>, -1)`, so "every value of
   this sort has nonneg length" is false in every model of the
   datatype's own semantics, confirmed directly with a 3-line,
   project-independent SMT-LIB reproduction:
     (declare-datatypes ((array_int 0))
       (((Arr_int (arr_contents_int (Array Int Int)) (arr_len_int Int)))))
     (assert (forall ((a array_int)) (>= (arr_len_int a) 0)))
     (check-sat)                                        ; ==> unsat
   A quantified axiom that is itself unsatisfiable makes the ENTIRE
   axiom set inconsistent the moment it's pulled into any query (which
   happens automatically for any query touching an array type, once
   that query needs the "retry" tier where axiom_registry's deferred
   axioms get added) — an inconsistent hypothesis set proves *anything*,
   so every check_validity call that reaches this tier for an
   array-touching program reports `Valid` unconditionally, regardless of
   what's actually being checked. Confirmed via a minimal target: a
   one-function file doing nothing but `d.(i) <- x` reported
   `"x = x + 1"` (impossible for any integer) as `Valid`.
   This function's own original comment rationalized the axiom as fixing
   a narrower, real, but far less severe issue (try_concrete_cex_search's
   per-combo solver occasionally trusting a SAT model with a negative
   modeled array length as a genuine counterexample) — that issue is
   real, but nowhere near as bad as this fix's actual effect, so the
   axiom is removed entirely rather than patched: soundness must come
   first. A correct fix for the original narrow issue would need a
   per-term GROUND fact (mirroring add_ground_adt_instances elsewhere in
   this file: assert nonneg-ness only for the specific array terms that
   already appear in a given query, which really do correspond to
   values the program constructs, rather than a blanket claim over the
   sort's entire, freely-generated domain) — not attempted here, since
   the narrower issue it would address is a pre-existing, already-
   documented, strictly less severe soundness-completeness tradeoff.
   Kept as a memoized no-op (rather than deleting the function/call
   sites) so nothing upstream needs to change. *)
let array_length_nonneg_registered : (string, unit) Hashtbl.t = Hashtbl.create 4
let register_array_length_nonneg (elem_bt : basetype) =
  let elem_name = Logic.sort_component_name elem_bt in
  if not (Hashtbl.mem array_length_nonneg_registered elem_name) then begin
    Hashtbl.replace array_length_nonneg_registered elem_name ();
    log "[Solver] Skipping array-length-nonneg lemma for 'array_%s' — the universal form is unsound (see code comment)\n" elem_name
  end

(* Register a pair sort "pair_<s1>_<s2>" and its list sort "<pair>_list".
   Idempotent — safe to call multiple times for the same types. *)
let register_pair_sort ?(derive_list_membership = false) (t1 : basetype) (t2 : basetype) =
  let s1_name = sort_component_name t1 in
  let s2_name = sort_component_name t2 in
  let pair_name = Printf.sprintf "pair_%s_%s" s1_name s2_name in
  if Hashtbl.mem Logic.z3_sort_map pair_name then ()
  else begin
    let sort1 = Logic.type_to_sort ctx t1 in
    let sort2 = Logic.type_to_sort ctx t2 in
    let ctor_name   = Printf.sprintf "Pair_%s_%s" s1_name s2_name in
    let fst_name    = "fst_" ^ pair_name in
    let snd_name    = "snd_" ^ pair_name in
    let pair_ctor = Datatype.mk_constructor ctx
      (Symbol.mk_string ctx ctor_name)
      (Symbol.mk_string ctx ("is_" ^ ctor_name))
      [Symbol.mk_string ctx fst_name; Symbol.mk_string ctx snd_name]
      [Some sort1; Some sort2]
      [0; 0] in
    let pair_sort = Datatype.mk_sort ctx (Symbol.mk_string ctx pair_name) [pair_ctor] in
    Hashtbl.replace Logic.z3_sort_map pair_name pair_sort;
    (match Datatype.get_constructors pair_sort with
     | [fd] ->
         Hashtbl.replace Logic.z3_ctor_map ctor_name fd;
         Hashtbl.replace Logic.z3_recognizer_map ctor_name
           (List.hd (Datatype.get_recognizers pair_sort));
         (* Also register under the component Z3 sort names so that FPair
            can find the constructor when component expressions have sort
            "list" (not "elem").  Both keys point to the same func_decl. *)
         let z3s1 = Z3.Sort.to_string sort1 in
         let z3s2 = Z3.Sort.to_string sort2 in
         Hashtbl.replace Logic.pair_ctor_by_sort_strs (z3s1, z3s2) fd
     | _ -> ());
    (match Datatype.get_accessors pair_sort with
     | [[fst_fd; snd_fd]] ->
         Hashtbl.replace Logic.selector_registry fst_name fst_fd;
         Hashtbl.replace Logic.selector_registry snd_name snd_fd
     | _ -> ());
    log "[Solver] Registered pair sort '%s'\n" pair_name;
    (* Also create the list sort "pair_<s1>_<s2>_list" so that
       (int * int) list is properly handled by the generic list machinery *)
    let list_name = pair_name ^ "_list" in
    if not (Hashtbl.mem Logic.z3_sort_map list_name) then begin
      let nil_sym  = Symbol.mk_string ctx (pair_name ^ "LNil") in
      let nil_is   = Symbol.mk_string ctx ("is_" ^ pair_name ^ "LNil") in
      let cons_sym = Symbol.mk_string ctx (pair_name ^ "LCons") in
      let cons_is  = Symbol.mk_string ctx ("is_" ^ pair_name ^ "LCons") in
      let hd_sym   = Symbol.mk_string ctx (pair_name ^ "LCons_f0") in
      let tl_sym   = Symbol.mk_string ctx (pair_name ^ "LCons_f1") in
      let nil_ctor  = Datatype.mk_constructor ctx nil_sym nil_is [] [] [] in
      let cons_ctor = Datatype.mk_constructor ctx cons_sym cons_is
        [hd_sym; tl_sym] [Some pair_sort; None] [0; 0] in
      let list_sort = Datatype.mk_sort ctx (Symbol.mk_string ctx list_name)
        [nil_ctor; cons_ctor] in
      Hashtbl.replace Logic.z3_sort_map list_name list_sort;
      (match Datatype.get_constructors list_sort with
       | nil_fd :: cons_fd :: _ ->
           Hashtbl.replace Logic.z3_ctor_map (pair_name ^ "LNil")  nil_fd;
           Hashtbl.replace Logic.z3_ctor_map (pair_name ^ "LCons") cons_fd
       | _ -> ());
      (match Datatype.get_accessors list_sort with
       | [_; [hd_a; tl_a]] ->
           Hashtbl.replace Logic.selector_registry (pair_name ^ "LCons_f0") hd_a;
           Hashtbl.replace Logic.selector_registry (pair_name ^ "LCons_f1") tl_a
       | _ -> ());
      (match Datatype.get_recognizers list_sort with
       | nil_r :: cons_r :: _ ->
           Hashtbl.replace Logic.z3_recognizer_map (pair_name ^ "LNil")  nil_r;
           Hashtbl.replace Logic.z3_recognizer_map (pair_name ^ "LCons") cons_r
       | _ -> ());
      log "[Solver] Registered pair list sort '%s'\n" list_name
    end;
    (* Derive mem_pair_<list_name> (and its bridge to the generic mem_list
       machinery) for this pair-list sort — but ONLY when the caller
       tells us this pair type is actually going to be used as a list
       element (RList(RPair(t1,t2)), e.g. data/zip.ml's own `(int*int)
       list` return type), not for every pair type register_pair_sort
       ever creates. Two reasons this can't be unconditional, both
       confirmed by direct crashes, not just theorized:
       1. derive_pair_list_predicates's own mem_pair_X body hardcodes
          int_sort for both pair components (it was written for
          `(int*int) list`-shaped pairs specifically) — calling it for a
          pair whose components are anything else (e.g.
          data/lazyqueue_checkf.ml's own `int list * int list`, a pair
          *of* lists, never used as a list *of* pairs) crashes outright:
          Z3.Error("Sorts list and Int are incompatible") inside its own
          Boolean.mk_eq, comparing a list-sorted fst/snd selector result
          against a hardcoded int_sort bound variable.
       2. Even where it wouldn't crash, deriving mem_pair_X here writes
          to global_ctor_env indirectly via the caller's own
          register_pair_ctor_env/register_pair_list_ctor_env split (see
          typechecker.ml) — polluting it for a pair that's never a list
          element defeats that split's whole purpose (see
          register_pair_list_ctor_env's own comment there for the
          "single typed LCons in global_ctor_env" fallback it was
          protecting against).
       register_pair_sort itself still always creates the companion
       "_list" Z3 *sort* below regardless of this flag — that part alone
       is harmless (an unreferenced sort costs nothing) and other code
       already relies on the sort existing eagerly. *)
    if derive_list_membership then
      Shape_library.derive_pair_list_predicates ctx solver list_name pair_name
  end

let collect_rlist_elems ctors =
  List.fold_left (fun acc (_, args) ->
    List.fold_left (fun acc2 bt ->
      match bt with
      | RList elem when not (List.mem elem acc2) -> elem :: acc2
      | _ -> acc2
    ) acc args
  ) [] ctors

let create_list_sort_for ctx type_name ctors (elem_bt : basetype) =
  let lname     = list_sort_name_of elem_bt in
  let elem_sname = match elem_bt with
    | RUserType n -> n
    | RInt -> "int"
    | RPair (t1, t2) ->
        Printf.sprintf "pair_%s_%s" (sort_component_name t1) (sort_component_name t2)
    | _ -> "elem" in

  let nil_sym  = Symbol.mk_string ctx (elem_sname ^ "LNil")  in
  let nil_is   = Symbol.mk_string ctx ("is_" ^ elem_sname ^ "LNil") in
  let cons_sym = Symbol.mk_string ctx (elem_sname ^ "LCons") in
  let cons_is  = Symbol.mk_string ctx ("is_" ^ elem_sname ^ "LCons") in
  let hd_sym   = Symbol.mk_string ctx (elem_sname ^ "LCons_f0") in
  let tl_sym   = Symbol.mk_string ctx (elem_sname ^ "LCons_f1") in
  let nil_ctor = Datatype.mk_constructor ctx nil_sym nil_is [] [] [] in

  let elem_already = Hashtbl.mem Logic.z3_sort_map elem_sname in

  if elem_already then begin
    let elem_sort = Hashtbl.find Logic.z3_sort_map elem_sname in
    let cons_ctor = Datatype.mk_constructor ctx cons_sym cons_is
      [hd_sym; tl_sym] [Some elem_sort; None] [0; 0] in
    let list_sort = Datatype.mk_sort ctx (Symbol.mk_string ctx lname)
      [nil_ctor; cons_ctor] in
    Hashtbl.replace Logic.z3_sort_map lname list_sort;
    (match Datatype.get_constructors list_sort with
     | nil_fd :: cons_fd :: _ ->
         Hashtbl.replace Logic.z3_ctor_map (elem_sname ^ "LNil")  nil_fd;
         Hashtbl.replace Logic.z3_ctor_map (elem_sname ^ "LCons") cons_fd
     | _ -> ());
    (match Datatype.get_accessors list_sort with
     | [_; [hd_a; tl_a]] ->
         Hashtbl.replace Logic.selector_registry (elem_sname ^ "LCons_f0") hd_a;
         Hashtbl.replace Logic.selector_registry (elem_sname ^ "LCons_f1") tl_a
     | _ -> ());
    (match Datatype.get_recognizers list_sort with
     | nil_r :: cons_r :: _ ->
         Hashtbl.replace Logic.z3_recognizer_map (elem_sname ^ "LNil")  nil_r;
         Hashtbl.replace Logic.z3_recognizer_map (elem_sname ^ "LCons") cons_r
     | _ -> ());
    log "[Solver] Created list sort '%s' for element type '%s'\n" lname elem_sname
  end else begin
    let elem_ctors_z3 = List.map (fun (cname, args) ->
      let fname_syms = List.mapi (fun i _ ->
        Symbol.mk_string ctx (Printf.sprintf "%s_f%d" cname i)) args in
      let fsorts = List.map (fun bt ->
        match bt with
        | RUserType n when n = type_name        -> None
        | RList (RUserType n) when n = type_name -> None
        | _ -> Some (Logic.type_to_sort ctx bt)
      ) args in
      let srefs = List.map (fun bt ->
        match bt with
        | RUserType n when n = type_name        -> 0
        | RList (RUserType n) when n = type_name -> 1
        | _ -> 0
      ) args in
      Datatype.mk_constructor ctx
        (Symbol.mk_string ctx cname)
        (Symbol.mk_string ctx ("is_" ^ cname))
        fname_syms fsorts srefs
    ) ctors in
    let list_cons_ctor = Datatype.mk_constructor ctx cons_sym cons_is
      [hd_sym; tl_sym] [None; None] [0; 1] in
    let sorts = Datatype.mk_sorts_s ctx [type_name; lname]
      [elem_ctors_z3; [nil_ctor; list_cons_ctor]] in
    let elem_sort = List.nth sorts 0 in
    let list_sort = List.nth sorts 1 in
    Hashtbl.replace Logic.z3_sort_map type_name elem_sort;
    List.iter2 (fun (cname, _) fd ->
      Hashtbl.replace Logic.z3_ctor_map cname fd)
      ctors (Datatype.get_constructors elem_sort);
    List.iter2 (fun (cname, _) accs ->
      List.iteri (fun i fd ->
        Hashtbl.replace Logic.selector_registry
          (Printf.sprintf "%s_f%d" cname i) fd) accs)
      ctors (Datatype.get_accessors elem_sort);
    List.iter2 (fun (cname, _) fd ->
      Hashtbl.replace Logic.z3_recognizer_map cname fd)
      ctors (Datatype.get_recognizers elem_sort);
    Hashtbl.replace Logic.z3_sort_map lname list_sort;
    (match Datatype.get_constructors list_sort with
     | nil_fd :: cons_fd :: _ ->
         Hashtbl.replace Logic.z3_ctor_map (elem_sname ^ "LNil")  nil_fd;
         Hashtbl.replace Logic.z3_ctor_map (elem_sname ^ "LCons") cons_fd
     | _ -> ());
    (match Datatype.get_accessors list_sort with
     | [_; [hd_a; tl_a]] ->
         Hashtbl.replace Logic.selector_registry (elem_sname ^ "LCons_f0") hd_a;
         Hashtbl.replace Logic.selector_registry (elem_sname ^ "LCons_f1") tl_a
     | _ -> ());
    (match Datatype.get_recognizers list_sort with
     | nil_r :: cons_r :: _ ->
         Hashtbl.replace Logic.z3_recognizer_map (elem_sname ^ "LNil")  nil_r;
         Hashtbl.replace Logic.z3_recognizer_map (elem_sname ^ "LCons") cons_r
     | _ -> ());
    log "[Solver] Created mutually recursive sorts '%s' and '%s'\n" type_name lname
  end

(* Register ADT with basetype *)
let register_adt (type_name : string) (ctors : (string * basetype list) list) =
  if Hashtbl.mem Logic.z3_sort_map type_name then
    log "[Solver] ADT '%s' already registered, skipping\n" type_name
  else begin
    (* Pre-pass: register any pair sorts referenced in constructor args
       so that Logic.type_to_sort can resolve them before the main sort is built *)
    List.iter (fun (_, args) ->
      List.iter (function
        | RPair (t1, t2) -> register_pair_sort t1 t2
        | RList (RPair (t1, t2)) -> register_pair_sort ~derive_list_membership:true t1 t2
        | _ -> ()
      ) args
    ) ctors;

    let rlist_elems = collect_rlist_elems ctors in
    let needs_mutual = List.exists (fun elem_bt ->
      not (Hashtbl.mem Logic.z3_sort_map (list_sort_name_of elem_bt))
    ) rlist_elems in

    if needs_mutual then
      List.iter (fun elem_bt ->
        if not (Hashtbl.mem Logic.z3_sort_map (list_sort_name_of elem_bt)) then
          create_list_sort_for ctx type_name ctors elem_bt
      ) rlist_elems
    else if not (Hashtbl.mem Logic.z3_sort_map type_name) then begin
      let z3_ctors = List.map (fun (name, args) ->
        let name_sym    = Symbol.mk_string ctx name in
        let is_name     = Symbol.mk_string ctx ("is_" ^ name) in
        let field_names = List.mapi (fun i _ ->
          Symbol.mk_string ctx (Printf.sprintf "%s_f%d" name i)) args in
        let field_sorts = List.map (fun t ->
          if t = RUserType type_name then None
          else Some (Logic.type_to_sort ctx t)) args in
        let sort_refs = List.map (fun _ -> 0) args in
        Datatype.mk_constructor ctx name_sym is_name field_names field_sorts sort_refs
      ) ctors in
      let sort = Datatype.mk_sort ctx (Symbol.mk_string ctx type_name) z3_ctors in
      Hashtbl.replace Logic.z3_sort_map type_name sort;
      (* Also register under the "int_list" alias so that
         type_to_sort ctx (RList RInt) resolves to the same Z3 sort as
         type_to_sort ctx (RUserType "list"). Without this, x :: tail where
         tail's Z3 sort is "int_list" (from create_list_sort_for) but the ::
         ctor was declared with sort "list" causes a Z3 sort mismatch. *)
      if type_name = "list" then begin
        Hashtbl.replace Logic.z3_sort_map "int_list" sort;
        Hashtbl.replace Logic.z3_sort_map "Int_list" sort
      end;
      List.iter2 (fun (name, _) func ->
        Hashtbl.replace Logic.z3_ctor_map name func)
        ctors (Datatype.get_constructors sort);
      List.iter2 (fun (c_name, _) accessors ->
        List.iteri (fun i func ->
          Hashtbl.replace Logic.selector_registry
            (Printf.sprintf "%s_f%d" c_name i) func) accessors)
        ctors (Datatype.get_accessors sort);
      List.iter2 (fun (name, _) func ->
        Hashtbl.replace Logic.z3_recognizer_map name func)
        ctors (Datatype.get_recognizers sort)
    end;

    log "[Solver] Registered ADT: %s\n" type_name;
    (* A generic binary/ternary-recursive-node ADT (e.g. a 3-field
       `Node of t*int*t`) structurally matches several unrelated
       auto-derived shape templates at once — max-heap, min-heap, BST,
       Braun tree, etc. all look the same to a purely structural
       detector. Deriving *every* matching family unconditionally means
       a type that's semantically "just a max-heap" also gets
       "is_min_heap"/"is_bst_<type>"/"is_braun_<type>" bridge lemmas it
       never needs, and those extra lemmas bloat every query's Z3
       search space regardless of relevance (confirmed via
       data/heap_extract_last_val.ml: a trivial ground fact,
       mem_heap(Empty,0)=false, went Unknown once bundled with three
       spurious co-detected families' witness axioms).

       Detect (without deriving anything) which families structurally
       match, then use the program's OWN specs as the tiebreaker: if
       at least one detected family's own predicate name is literally
       referenced somewhere in the program's @@requires/@@ensures
       strings (specs_corpus), treat that as positive evidence of what
       the type is "really" meant to be, and skip deriving bridge
       axioms for any OTHER detected-but-unreferenced family. If NONE
       of the detected families are ever mentioned (e.g. a type only
       ever used structurally, never through one of these named
       predicates), skip nothing — falls back to the prior, fully
       inclusive behavior, since there's no positive evidence to prefer
       one family over another. *)
    let detects_bst_shape (ctors : (string * basetype list) list) : bool =
      let is_direct_rec bt = bt = RUserType type_name in
      List.exists (fun (_, args) ->
        let int_count = List.length (List.filter (fun bt -> bt = RInt) args) in
        let rec_count = List.length (List.filter is_direct_rec args) in
        int_count >= 1 && rec_count = 2
      ) ctors
    in
    let bst_key = "is_bst_" ^ type_name in
    let detected =
      Shape_library.detect_all_family_names type_name ctors
      @ (if detects_bst_shape ctors
           && not (Hashtbl.mem Logic.shape_pred_registry bst_key)
         then [bst_key] else [])
    in
    (* mentions_predicate does a literal substring search against the raw
       spec text — but a spec never writes the type-suffixed internal key
       "is_bst_<type>" (bst_key above); it writes the bare "is_bst" (the
       actual registered predicate name for this project's own generic
       BST derivation, per solver.ml's earlier `Hashtbl.replace
       Logic.shape_pred_registry "is_bst" ...`). Checking bst_key alone
       against specs_corpus can therefore never match, so `mentioned`
       silently stayed empty for EVERY BST-shaped type whose specs use
       the (standard, common) bare "is_bst" form — which meant
       skip_families was always [] for these types, and every
       structurally-co-detected-but-unused family (is_min_heap, is_heap,
       is_braun_<type>, ...) got derived and kept in every single query
       against that type regardless of relevance. Confirmed via a direct
       Z3 query dump for data/cameleer_set.ml's `remove` (a pure BST,
       specs only ever say "is_bst v", never anything heap-related): the
       axiom set handed to Z3 included heap_min/heap_max/is_min_heap
       bridge lemmas for a type with zero heap semantics anywhere in its
       own program. This is pure, measurable bloat on every BST query in
       the project, not a narrow one-off. *)
    (* Same bare-vs-type-suffixed gap as bst_key above, for the red-black
       shape family: a spec (and the RL grammar's own ADT_SPECS vocabulary
       for "rbtree") never writes the internal key "is_rbtree_<type>" or
       "black_height_<type>" -- it writes the bare "is_rbtree"/
       "black_height" (shape_library.ml registers both forms, but only the
       type-suffixed one is ever checked here). Confirmed via a direct
       main.exe reproduction: "is_rbtree v" and "black_height_tree v"
       against a genuine RB-tree-shaped type both failed with "Unbound
       value" (a real parse error, not Unknown/Invalid) because rbtree_key
       was never found "mentioned" and got silently skipped -- while the
       type-suffixed form "is_rbtree_tree" (matching rbtree_key exactly)
       resolved fine, isolating the gap to this exact bare/suffixed
       mismatch. Both bare names share one skip decision (black_height has
       no independent gate of its own -- derive_rbtree_predicates always
       registers both together), so either one mentioned is enough. *)
    let rbtree_key = "is_rbtree_" ^ type_name in
    let mentions_predicate_family name =
      mentions_predicate name
      || (name = bst_key && mentions_predicate "is_bst")
      || (name = rbtree_key
          && (mentions_predicate "is_rbtree" || mentions_predicate "black_height"))
    in
    let mentioned, unmentioned = List.partition mentions_predicate_family detected in
    let skip_families = if mentioned <> [] then unmentioned else [] in
    if skip_families <> [] then
      log "[Solver] '%s' structurally matches multiple shape families %s; keeping only mentioned-in-spec ones, skipping: %s\n"
        type_name (String.concat ", " detected) (String.concat ", " skip_families);
    let skip_bst = List.mem bst_key skip_families in
    derive_shape_predicates ~skip_bst type_name ctors;
    Shape_library.load_for_adt ~skip:skip_families ctx solver type_name ctors;
    (* Finalize this type's define-funs-rec group before the next
       register_adt call starts a new one. Without this, an unrelated
       later type (e.g. plain "list", registered for every program that
       has any list-typed value) gets bundled into the SAME
       define-funs-rec block as this type's own predicates purely by
       registration order. Ported from the equivalent fix in
       R2_updated/utils/verifier. *)
    flush_rec_group ()
  end

let declare_uninterpreted (name : string)
                          (args : (string * string) list)
                          (return_type : string) =
  if Hashtbl.mem Logic.registered_functions name then
    log "[Solver] '%s' already declared, skipping\n" name
  else begin
    let mk_s t = match t with
      | "Int"  -> Arithmetic.Integer.mk_sort ctx
      | "Bool" -> Boolean.mk_sort ctx
      | s      -> (try Hashtbl.find Logic.z3_sort_map s
                   with Not_found -> Arithmetic.Integer.mk_sort ctx)
    in
    let arg_sorts = List.map (fun (_, t) -> mk_s t) args in
    let ret_sort  = mk_s return_type in
    let fd = FuncDecl.mk_func_decl_s ctx name arg_sorts ret_sort in
    Hashtbl.replace Logic.registered_functions name fd;
    Hashtbl.add abstracted_decl_cache name fd;
    log "[Solver] Declared '%s' as uninterpreted (skipping add_rec_def)\n" name
  end

(* Define function: args is (name, type_string) list *)
let define_function (name : string) (args : (string * string) list)
                    (ret_type : string)
                    (logic_builder : Z3.Sort.sort -> Z3.Expr.expr list -> Z3.Expr.expr) =
  if Hashtbl.mem Logic.registered_functions name then
      log "[Solver] Function '%s' already defined, skipping\n" name
    else begin
      let arg_sorts = List.map (fun (_, t_str) ->
        match t_str with
        | "Int" | "int"   -> Arithmetic.Integer.mk_sort ctx
        | "Bool" | "bool" -> Boolean.mk_sort ctx
        | type_name ->
            try Hashtbl.find Logic.z3_sort_map type_name
            with Not_found -> Arithmetic.Integer.mk_sort ctx
      ) args in

      let ret_sort = match ret_type with
        | "Bool" | "bool" -> Boolean.mk_sort ctx
        | "Int" | "int"   -> Arithmetic.Integer.mk_sort ctx
        | type_name ->
            try Hashtbl.find Logic.z3_sort_map type_name
            with Not_found -> Arithmetic.Integer.mk_sort ctx
      in

      (* Use a private __impl name for the recursive definition so that
        abstract_function can later register a clean uninterpreted 'name'
        as a distinct Z3 symbol — preventing recursive unfolding at call sites. *)
        let impl_name = name ^ "__impl" in
        let func_decl = Z3.FuncDecl.mk_rec_func_decl_s ctx impl_name arg_sorts ret_sort in
        (* Register before building body so recursive calls in the body can
            look up this function. If add_rec_def fails, we un-register. *)
        Hashtbl.replace Logic.registered_functions name func_decl;
        let args_exprs = List.map2
          (fun (n, _) sort -> Expr.mk_const_s ctx n sort) args arg_sorts in
        (try
          let body = logic_builder ret_sort args_exprs in
          Z3.FuncDecl.add_rec_def ctx func_decl args_exprs body;
          (* Save the (formal params, body) template so the CEX-search and
             falsify_directly paths can unfold f__impl(concrete_args) by
             substitution + Z3 simplification, instead of either choking
             on the recursive define-funs-rec definition or skipping the
             query entirely. See Logic.impl_body_templates. *)
          Hashtbl.replace Logic.impl_body_templates impl_name (args_exprs, body);
          log "[Solver] Defined function: %s\n" name
        with e ->
          (* Body build or add_rec_def failed — remove stale registration
              so the caller can retry with corrected sorts *)
          Hashtbl.remove Logic.registered_functions name;
          raise e)
    end

(* General axiom: ∀(args). conclusion(args)
   conclusion_builder receives the Z3 bound-var expressions and returns a Bool formula *)
let assert_custom_axiom (name : string) (args : (string * string) list)
                        (conclusion_builder : Z3.Expr.expr list -> Z3.Expr.expr) =
  match Hashtbl.find_opt Logic.registered_functions name with
  | None -> ()
  | Some func_decl ->
      let n = List.length args in
      let arg_sorts = List.map (fun (_, t_str) ->
        match t_str with
        | "Int" | "int"   -> Arithmetic.Integer.mk_sort ctx
        | "Bool" | "bool" -> Boolean.mk_sort ctx
        | type_name ->
            (try Hashtbl.find Logic.z3_sort_map type_name
             with Not_found -> Arithmetic.Integer.mk_sort ctx)
      ) args in
      let bound_vars = List.mapi (fun i sort ->
        Quantifier.mk_bound ctx (n - 1 - i) sort
      ) arg_sorts in
      let call    = Expr.mk_app ctx func_decl bound_vars in
      let concl   = conclusion_builder bound_vars in
      let pattern = Quantifier.mk_pattern ctx [call] in
      let symbols = List.mapi
        (fun i _ -> Symbol.mk_string ctx (Printf.sprintf "ax!%d" i)) args in
      let formula = match arg_sorts with
        | [] -> concl
        | _  ->
            Quantifier.expr_of_quantifier
              (Quantifier.mk_forall ctx arg_sorts symbols concl
                None [pattern] [] None None)
      in
      Solver.add solver [formula];
      axiom_registry := formula :: !axiom_registry;
      log "[Solver] Asserted custom axiom for '%s'\n" name

(* Keep assert_nonneg_axiom as a special case of assert_custom_axiom *)
let assert_nonneg_axiom (name : string) (args : (string * string) list) =
  match Hashtbl.find_opt Logic.registered_functions name with
  | None -> ()
  | Some func_decl ->
      let n = List.length args in
      let arg_sorts = List.map (fun (_, t_str) ->
        match t_str with
        | "Int" | "int"   -> Arithmetic.Integer.mk_sort ctx
        | "Bool" | "bool" -> Boolean.mk_sort ctx
        | type_name ->
            (try Hashtbl.find Logic.z3_sort_map type_name
             with Not_found -> Arithmetic.Integer.mk_sort ctx)
      ) args in
      let bound_vars = List.mapi (fun i sort ->
        Quantifier.mk_bound ctx (n - 1 - i) sort
      ) arg_sorts in
      let call    = Expr.mk_app ctx func_decl bound_vars in
      let zero    = Arithmetic.Integer.mk_numeral_i ctx 0 in
      let concl   = Arithmetic.mk_ge ctx call zero in
      let pattern = Quantifier.mk_pattern ctx [call] in
      let symbols = List.mapi
        (fun i _ -> Symbol.mk_string ctx (Printf.sprintf "nonneg!%d" i)) args in
      let formula_pat = Quantifier.expr_of_quantifier
        (Quantifier.mk_forall ctx arg_sorts symbols concl
          None [pattern] [] None None)
      in
      let formula_nopar = Quantifier.expr_of_quantifier
        (Quantifier.mk_forall ctx arg_sorts symbols concl
          None [] [] None None)
      in
      Solver.add solver [formula_pat];
      axiom_registry := formula_nopar :: !axiom_registry;
      log "[Solver] Asserted nonneg axiom for '%s'\n" name

(* After a helper is verified, replace its recursive Z3 definition with a plain
   uninterpreted symbol. Call sites then reason only via the axioms, not by
   unfolding — which lets MBQI enumerate counterexamples freely. *)
  let abstract_function (name : string) (args : (string * string) list) (ret_type : string) =
    (* If already registered with correct arity, don't overwrite *)
    match Hashtbl.find_opt Logic.registered_functions name with
    | Some existing when List.length (Z3.FuncDecl.get_domain existing) = List.length args ->
        log "[Solver] abstract_function: '%s' already registered with correct arity, skipping\n" name;
        ()
    | _ ->
    let mk_sort t_str =
    match t_str with
    | "Int" | "int"   -> Arithmetic.Integer.mk_sort ctx
    | "Bool" | "bool" -> Boolean.mk_sort ctx
    | tn -> (try Hashtbl.find Logic.z3_sort_map tn
             with Not_found -> Arithmetic.Integer.mk_sort ctx)
  in
  let arg_sorts = List.map (fun (_, t) -> mk_sort t) args in
  let ret_sort  = mk_sort ret_type in
  let func_decl = match Hashtbl.find_opt abstracted_decl_cache name with
      | Some cached ->
        log "[Solver] Reusing cached abstracted decl for '%s'\n" name;
        cached
      | None ->
        let fd = FuncDecl.mk_func_decl_s ctx name arg_sorts ret_sort in
        Hashtbl.add abstracted_decl_cache name fd;
        fd
    in
  Hashtbl.replace Logic.registered_functions name func_decl;
  log "[Solver] Abstracted '%s' (plain uninterpreted)\n" name

(* Assert a universally quantified axiom: ∀(args). spec[v := fn(args)]
   This lets callers use a helper's proved spec without unfolding its body.

   `?requires_expr`: when the source function has its own `@@requires`
   clause(s), the exported axiom MUST be guarded by them
   (`forall args, requires(args) ==> ensures(args)[v:=fn(args)]`), not
   asserted unconditionally. This was previously a silent, UNCONDITIONAL
   axiom regardless of any stated `@@requires` — documented elsewhere in
   this project's own history as a "spec-writing pitfall" ("a helper's
   own @@requires is silently dropped when its @@ensures is exported as
   an axiom for callers"), but that framing understated it: it's a
   genuine, CONFIRMED, exploitable UNSOUNDNESS, not just something a
   spec author needs to be careful about. Confirmed via a minimal,
   two-function isolated repro: a helper `peek q = match q with x::_ ->
   x | [] -> 0` with `[@@requires "q <> []"] [@@ensures "mem_list q
   v"]` (the ensures is genuinely FALSE when q=[], since peek falls back
   to a placeholder 0 that's trivially not a member of the empty list) —
   called from `top q = peek q`, checking a DELIBERATELY FALSE claim
   `forall u, mem_list q u` — verified `valid` before this fix. Root
   cause: the unconditionally-asserted axiom `forall q, mem_list(q,
   peek(q))`, universally quantified with no requires-guard, is ITSELF
   false (instantiate at q=[]: mem_list([], peek([])) = mem_list([],0) =
   false, contradicting the axiom's own unconditional claim) — an
   inconsistent axiom set makes every goal in that context "provable"
   (ex falso quodlibet) the moment something actually calls the helper
   (providing the E-matching trigger term needed to instantiate the bad
   axiom at all; a helper that's declared but never called doesn't
   trigger this). Found via `vocal/Queue.ml`'s own `top`/`peek` while
   investigating an RL-pipeline result flagged "suspicious" for
   verifying an unrestricted `forall u, mem_list x u`. *)
   let assert_spec_axiom ?(requires_expr : Ast.expr option = None)
                         (fn_name : string)
                         (arg_sorts : (string * string) list)
                         (spec_expr : Ast.expr) =
     match Hashtbl.find_opt Logic.registered_functions fn_name with
     | None ->
         log "[Solver] Warning: '%s' not in registered_functions, skipping axiom\n" fn_name
     | Some fn_decl ->
      (* Split top-level && conjunctions into separate unconditional axioms.
         A single "is_bst v && forall u, mem v u ==> ..." would otherwise become
         one axiom with is_bst nested as a premise, creating a circular dependency
         where proving is_bst(f(args)) requires is_bst(f(args)) as a precondition. *)
      let rec flatten_and = function
        | Ast.EBinOp(Ast.And, e1, e2) -> flatten_and e1 @ flatten_and e2
        | e -> [e]
      in
      let conjuncts = flatten_and spec_expr in
      List.iter (fun conjunct ->
      (try
        let bound_vars = List.map (fun (vname, sort_str) ->
          let sort = match sort_str with
            | "Int"  -> Arithmetic.Integer.mk_sort ctx
            | "Bool" -> Boolean.mk_sort ctx
            | s      -> (try Hashtbl.find Logic.z3_sort_map s
                          with Not_found -> Arithmetic.Integer.mk_sort ctx)
          in
          Expr.mk_const_s ctx vname sort
        ) arg_sorts in
        let fn_call = Expr.mk_app ctx fn_decl bound_vars in
        let arg_subst = List.map2 (fun (vname, _) bv -> (vname, bv)) arg_sorts bound_vars in
        let formula = Logic.expr_to_formula conjunct in
        let z3_ensures = Logic.formula_to_z3_with_subst ctx
          (("v", fn_call) :: arg_subst)
          formula in
        (* Guard by @@requires, translated with the SAME argument
           substitution but no "v" binding (requires never references
           the return value). Multiple @@requires clauses are already
           combined into one EBinOp(And, ...) by the caller before this
           function is invoked (mirroring how a target function's own
           multiple @@requires are combined elsewhere in this file). *)
        let z3_body = match requires_expr with
          | None -> z3_ensures
          | Some req_expr ->
              let req_formula = Logic.expr_to_formula req_expr in
              let z3_req = Logic.formula_to_z3_with_subst ctx arg_subst req_formula in
              Boolean.mk_implies ctx z3_req z3_ensures
        in
        let pattern = Z3.Quantifier.mk_pattern ctx [fn_call] in
        let axiom =
          if bound_vars = [] then z3_body
          else
            Z3.Quantifier.expr_of_quantifier
              (Z3.Quantifier.mk_forall_const ctx bound_vars z3_body
                  None [pattern] [] None None)
        in
        log "[Solver] Asserting spec axiom for '%s'\n" fn_name;
        Z3.Solver.add solver [axiom];
        axiom_registry := axiom :: !axiom_registry;
        flush_rec_group ()
      with e ->
        log "[Solver] Warning: assert_spec_axiom for '%s' failed (%s), skipping\n"
          fn_name (Printexc.to_string e))
      ) conjuncts
         (* KEY: after asserting the axiom, replace the recursive __impl definition
            with an uninterpreted declaration. This removes the helper from the
            define-funs-rec group when verifying callers — the axiom provides all
            the behavioral knowledge Z3 needs, and the uninterpreted decl provides
            the type. Without this, all helpers end up in one giant mutual
            define-funs-rec group that kills Z3. *)
         (* let ret_sort_str = match FuncDecl.get_range fn_decl with
           | sort when Sort.equal sort (Arithmetic.Integer.mk_sort ctx) -> "Int"
           | sort when Sort.equal sort (Boolean.mk_sort ctx) -> "Bool"
           | sort -> Sort.to_string sort
         in *)
         (* abstract_function fn_name arg_sorts ret_sort_str *)

(* Reusable pattern stripper — needed in both falsify_directly and check_validity_simple *)
let rec strip_patterns expr =
  if Z3.AST.is_quantifier (Z3.Expr.ast_of_expr expr) then
    let q     = Z3.Quantifier.quantifier_of_expr expr in
    let body  = strip_patterns (Z3.Quantifier.get_body q) in
    let sorts = Z3.Quantifier.get_bound_variable_sorts q in
    let names = Z3.Quantifier.get_bound_variable_names q in
    Z3.Quantifier.expr_of_quantifier
      (if Z3.Quantifier.is_universal q
       then Z3.Quantifier.mk_forall ctx sorts names body None [] [] None None
       else Z3.Quantifier.mk_exists ctx sorts names body None [] [] None None)
  else
    (* When recursing into a quantifier's own body (just above), that body
       can contain a bound-variable reference (Quantifier.mk_bound, e.g.
       the "u" in a nested "forall u, ..." hypothesis) as a bare leaf —
       not a quantifier itself, so it falls through to this branch, but
       also not a plain application, so Z3.Expr.get_args raises the same
       bare Z3.Error("invalid argument") already documented and guarded
       against elsewhere in this file for quantifier sub-expressions.
       Confirmed live via data/cameleer_same_fringe.ml's mk_zipper (a
       self-recursive IH embedding "forall u, ..." as a hypothesis):
       this specific unguarded call silently aborted check_validity's
       mbqi=false recheck and check_validity_simple's primary attempt on
       every query reaching this shape, downgrading a real Valid to an
       unhelpful Unknown with no visible error anywhere. *)
    match (try Some (Z3.Expr.get_args expr) with _ -> None) with
    | None -> expr
    | Some args ->
    if args = [] then expr
    else
      (try Z3.Expr.mk_app ctx (Z3.Expr.get_func_decl expr)
                               (List.map strip_patterns args)
       with Z3.Error _ -> expr)


(* Ground-instantiate shape predicate lemmas for any var=Ctor(...) equalities
   found in the formula. This avoids relying on Z3's quantifier instantiation
   (MBQI) for facts like is_avl_avl t => all_less l v /\ all_greater r v
   when t = Node h l v r is a concrete equality in the path condition. *)
let add_ground_adt_instances slvr expr =
  (* Collect all subterms that are equalities var = Ctor(args) *)
  let node_equalities = ref [] in
  (* Nullary constructors (Empty/Leaf/Nil/...) found bare anywhere in the
     formula -- see this function's own "bare constructor application"
     comment below for why these need separate handling from
     node_equalities: mem_X/ord_left_X/ord_right_X/cross_X's own base
     case for a nullary constructor is always "false" (an empty
     structure has no members/ordering relations, universally true
     regardless of shape family), but node_equalities' own downstream
     consumers all key off a non-empty ctor_args list (used to compute
     int_args/rec_args), so a nullary term can't flow through that same
     path -- it needs its own, separate ground-fact assertion. *)
  let nullary_terms = ref [] in
  (* Z3 expressions are a hash-consed DAG, not a tree — the same subterm
     (e.g. a shared hypothesis reused across several conjuncts/branches)
     can be reachable via many different paths. Without memoization, this
     traversal revisits every shared subterm once per path to it, which
     is exponential in the DAG's sharing depth. Confirmed (via direct
     profiling with timestamped print statements around every Z3
     solver-construction/check call in check_validity) as the actual
     cause of `data/splay_add.ml`/`data/splay_delete.ml`'s `splay`'s
     `is_bst t ==> is_bst v` clause occasionally taking 30-100s+ of real
     CPU time: the hang sat entirely inside this call (before the
     `mbqi=false` recheck's own `Solver.check` even started), so no Z3
     "timeout" param could ever have bounded it. What looked like
     run-to-run nondeterminism was really how much structural sharing
     happened to survive in that particular run's term construction, not
     true randomness. Memoizing on the AST's own id (stable per node,
     Z3-assigned, valid for the lifetime of this one call) makes this
     linear in DAG size regardless of sharing. Safe: revisiting a node
     only risked appending a duplicate (lhs, ctor_args) pair to
     node_equalities, which would just assert the same ground lemma
     twice further down — redundant, never wrong — so deduplicating
     changes performance only, never results. Confirmed via full 130-check
     regression sweep: 0 diffs beyond the expected ones. Residual
     occasional slowness on the same clause (~1 in 5 runs post-fix, down
     from near-100% before) traced to Z3-internal nondeterminism (ASLR-
     sensitive hash-consing/bucket ordering affecting the shared,
     never-reset `ctx`'s own internal tables) — a known class of Z3
     flakiness, not something fixable from this wrapper. *)
  let visited : (int, unit) Hashtbl.t = Hashtbl.create 256 in
  let rec collect e =
    let id = try Z3.AST.get_id (Z3.Expr.ast_of_expr e) with _ -> -1 in
    if id >= 0 && Hashtbl.mem visited id then ()
    else begin
    if id >= 0 then Hashtbl.replace visited id ();
    (try
      let fd = Z3.Expr.get_func_decl e in
      let fname = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
      (* A constructor application appearing BARE anywhere in the formula
         (not wrapped in an explicit "var = Ctor(args)" equality) needs
         the exact same ground-unfolding treatment as the var=Ctor case
         just below -- otherwise it's invisible to every downstream
         consumer of node_equalities. Confirmed as a real, reproducible
         gap: try_concrete_cex_search's own per-combo query substitutes
         a "directly determined" variable (e.g. t, known equal to
         Node(c,l,x,n) from the goal's own hypothesis) with its literal
         constructor value EVERYWHERE before this function ever runs on
         that combo's not_f_simplified -- so by the time collect walks
         it, the ORIGINAL "t = Node(c,l,x,n)" equality this whole
         function is built to recognize no longer exists as a syntactic
         subterm at all; only the substituted `Node(c,l,x,n)` term
         itself remains, appearing directly as an argument to whatever
         predicate the goal applies it to (e.g. ord_left_tree's own
         first argument). Without this, the newly-added ord_left_X/
         ord_right_X/cross_X ground-unfolding axioms (see this
         function's own generic-mem-unfolding sibling block below) never
         fire for exactly the combo-substituted queries they were added
         to fix, since their own (tree_expr, ctor_args) source is this
         same node_equalities list. Using `e` itself as the "tree_expr"
         (rather than a separate variable) is fine downstream -- every
         consumer only needs a Z3 term denoting the concrete value, not
         specifically a bare variable. *)
      (try
        if Hashtbl.mem Logic.z3_ctor_map fname then begin
          if Z3.Expr.get_num_args e > 0 then
            node_equalities := (e, Z3.Expr.get_args e) :: !node_equalities
          else
            nullary_terms := e :: !nullary_terms
        end
      with _ -> ());
      if fname = "=" then begin
        let args = Z3.Expr.get_args e in
        if List.length args = 2 then begin
          let lhs = List.nth args 0 in
          let rhs = List.nth args 1 in
          (* check_implication's own antecedent construction asserts a
             trivial "X = X" self-equality for every context variable
             (a vestige of an earlier substitution scheme, now just a
             tautology) — when X is itself a constructor application
             (e.g. a pattern-match path condition like
             "Node(Black,a,x,b) = Node(Black,a,x,b)"), the two checks
             below BOTH fire on the exact same (lhs=rhs) pair, appending
             the IDENTICAL (X, get_args X) ground instance to
             node_equalities twice from a single hypothesis — confirmed
             via a direct Z3 query dump for data/rb_tree.ml's lbalance:
             two byte-for-byte identical `(assert (forall ((u Int)) (=
             (mem_tree (Node Black ...) u) ...)))` lemmas asserted back
             to back. Not wrong (Z3 tolerates duplicate assertions fine),
             but real, measurable bloat — more terms for every E-matching
             pass to consider, on every query for any type this shape
             occurs in, compounding across the many check_validity calls
             a single clause's proof can involve. Skipping the second
             check when lhs and rhs are the same expression removes this
             specific source outright; node_equalities is additionally
             deduplicated below as a general safety net for any other
             source of the same kind of overlap. *)
          let same_expr = try Z3.Expr.equal lhs rhs with _ -> false in
          (* Check if rhs is any non-nullary constructor application *)
          (try
            let rfd = Z3.Expr.get_func_decl rhs in
            let rname = Z3.Symbol.to_string (Z3.FuncDecl.get_name rfd) in
            if Hashtbl.mem Logic.z3_ctor_map rname
               && Z3.Expr.get_num_args rhs > 0 then
              node_equalities := (lhs, Z3.Expr.get_args rhs) :: !node_equalities
          with _ -> ());
          (* Also check lhs = Ctor — skipped when lhs/rhs are the same
             expression, since that's exactly the duplicate-producing
             self-equality case described above. *)
          if not same_expr then
          (try
            let lfd = Z3.Expr.get_func_decl lhs in
            let lname = Z3.Symbol.to_string (Z3.FuncDecl.get_name lfd) in
            if Hashtbl.mem Logic.z3_ctor_map lname
               && Z3.Expr.get_num_args lhs > 0 then
              node_equalities := (rhs, Z3.Expr.get_args lhs) :: !node_equalities
          with _ -> ())
        end
      end
    with _ -> ());
    (try List.iter collect (Z3.Expr.get_args e) with _ -> ())
    end
  in
  collect expr;
  (* Dedup by tree_expr's own AST id (Z3 hash-conses structurally-identical
     terms to the same id within one context, so this also catches two
     separately-constructed-but-equal subterms, not just literal list
     duplicates) — a general safety net beyond the specific self-equality
     source fixed above, for any other way the same (tree_expr, ctor_args)
     ground fact ends up collected more than once. Pure performance
     change: asserting the same ground lemma twice was always redundant,
     never wrong, so this can only shrink the query. *)
  let node_equalities =
    let seen = Hashtbl.create 32 in
    List.filter (fun (tree_expr, _) ->
      let id = try Z3.AST.get_id (Z3.Expr.ast_of_expr tree_expr) with _ -> -1 in
      if id < 0 then true
      else if Hashtbl.mem seen id then false
      else (Hashtbl.replace seen id (); true)
    ) !node_equalities
  in
  (* Nullary constructors (Empty/Leaf/Nil/...) found bare in the formula:
     mem_X/ord_left_X/ord_right_X/cross_X of one are always false --
     assert this directly as a ground fact for whichever of these four
     predicates are actually registered for the term's own sort. Same
     dedup rationale as node_equalities just above. *)
  let nullary_terms =
    let seen = Hashtbl.create 16 in
    List.filter (fun t ->
      let id = try Z3.AST.get_id (Z3.Expr.ast_of_expr t) with _ -> -1 in
      if id < 0 then true
      else if Hashtbl.mem seen id then false
      else (Hashtbl.replace seen id (); true)
    ) !nullary_terms
  in
  List.iter (fun null_expr ->
    let sort_name =
      try Z3.Sort.to_string (Z3.Expr.get_sort null_expr)
      with _ -> ""
    in
    let u_sort = Arithmetic.Integer.mk_sort ctx in
    (match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ sort_name) with
     | Some mem ->
         let u_bv = Quantifier.mk_bound ctx 0 u_sort in
         let q = Quantifier.mk_forall ctx [u_sort] [Symbol.mk_string ctx "u"]
           (Boolean.mk_not ctx (Expr.mk_app ctx mem [null_expr; u_bv]))
           None [] [] None None
           |> Quantifier.expr_of_quantifier in
         Solver.add slvr [q]
     | None -> ());
    List.iter (fun pred_prefix ->
      match Hashtbl.find_opt Logic.shape_pred_registry (pred_prefix ^ sort_name) with
      | Some pred ->
          let u_bv2 = Quantifier.mk_bound ctx 1 u_sort in
          let w_bv2 = Quantifier.mk_bound ctx 0 u_sort in
          let u_sym = Symbol.mk_string ctx "u" in
          let w_sym = Symbol.mk_string ctx "w" in
          let q = Quantifier.mk_forall ctx [u_sort; u_sort] [u_sym; w_sym]
            (Boolean.mk_not ctx (Expr.mk_app ctx pred [null_expr; u_bv2; w_bv2]))
            None [] [] None None
            |> Quantifier.expr_of_quantifier in
          Solver.add slvr [q]
      | None -> ()
    ) ["ord_left_"; "ord_right_"; "cross_"]
  ) nullary_terms;
  (* For each var = Ctor(args), add ground instances of shape predicates.
     Works generically for any registered ADT: AVL trees, heaps, etc. *)
  List.iter (fun (tree_expr, ctor_args) ->
    let n = List.length ctor_args in
    (* Determine the sort name of tree_expr to look up the right predicates *)
    let sort_name =
      try Z3.Sort.to_string (Z3.Expr.get_sort tree_expr)
      with _ -> ""
    in
    (* ---- If sort ends in "_list", add list-ADT ground instances ---- *)
    let binomial_mem_handled = ref false in
    let lname_suffix = "_list" in
    let lname_len    = String.length lname_suffix in
    let slen         = String.length sort_name in
    if slen > lname_len &&
       String.sub sort_name (slen - lname_len) lname_len = lname_suffix then begin
      (* sort_name = "tree_list", elem = "tree" *)
      let elem = String.sub sort_name 0 (slen - lname_len) in
      let is_bh  = Hashtbl.find_opt Logic.shape_pred_registry "is_binheap" in
      let is_ht  = Hashtbl.find_opt Logic.shape_pred_registry ("is_heap_" ^ elem) in
      let mem_tl = Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ sort_name) in
      let mem_t  = Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ elem) in
      (* For treeLCons(hd, tl):
         is_binheap(treeLCons hd tl) ↔ is_heap_tree(hd) ∧ is_binheap(tl)   *)
      (match is_bh, is_ht with
       | Some bh, Some ht when n >= 2 ->
           let hd = List.nth ctor_args 0 in
           let tl = List.nth ctor_args 1 in
           let lhs = Expr.mk_app ctx bh [tree_expr] in
           let rhs = Boolean.mk_and ctx [
             Expr.mk_app ctx ht [hd];
             Expr.mk_app ctx bh [tl]
           ] in
           Solver.add slvr [Boolean.mk_iff ctx lhs rhs]
       | _ -> ());
      (* mem_tree_list(treeLCons hd tl, u) ↔ mem_tree(hd,u) ∨ mem_tree_list(tl,u) *)
      (match mem_tl, mem_t with
       | Some mtl, Some mt when n >= 2 ->
           let hd = List.nth ctor_args 0 in
           let tl = List.nth ctor_args 1 in
           let u_sort = Arithmetic.Integer.mk_sort ctx in
           let u_bv   = Quantifier.mk_bound ctx 0 u_sort in
           let lhs = Expr.mk_app ctx mtl [tree_expr; u_bv] in
           let rhs = Boolean.mk_or ctx [
             Expr.mk_app ctx mt  [hd; u_bv];
             Expr.mk_app ctx mtl [tl; u_bv]
           ] in
           Solver.add slvr [
             Quantifier.mk_forall ctx [u_sort]
               [Symbol.mk_string ctx "u"]
               (Boolean.mk_iff ctx lhs rhs)
               None [] [] None None
             |> Quantifier.expr_of_quantifier];
           binomial_mem_handled := true
       | _ -> ())
    end;
    (* ---- AVL-specific: 4-field Node(h, l, v, r) ---- *)
    if n >= 4 then begin
      let ll  = List.nth ctor_args 1 in
      let vv  = List.nth ctor_args 2 in
      let rr  = List.nth ctor_args 3 in
      let avl_suffix = sort_name in
      (match Hashtbl.find_opt Logic.shape_pred_registry ("is_avl_" ^ avl_suffix),
             Hashtbl.find_opt Logic.shape_pred_registry ("all_less_" ^ avl_suffix),
             Hashtbl.find_opt Logic.shape_pred_registry ("all_greater_" ^ avl_suffix) with
       | Some is_avl, Some all_less, Some all_gt ->
           let premise = Expr.mk_app ctx is_avl [tree_expr] in
           let concl = Boolean.mk_and ctx [
             Expr.mk_app ctx all_less [ll; vv];
             Expr.mk_app ctx all_gt   [rr; vv]
           ] in
           Solver.add slvr [Boolean.mk_implies ctx premise concl];
           (* Also add mem ↔ ordering implications so that unconstrained subtrees
              (e.g. rr when l=Leaf but rr is free) cannot have arbitrary mem values.
              These connect all_greater/all_less (which is_avl implies) to mem:
                all_greater rr vv => forall u. mem rr u => u > vv
                all_less    ll vv => forall u. mem ll u => u < vv
              Without these, Z3 can set mem_avl rr 0 = true even when rr = Leaf,
              producing spurious counterexamples. *)
           (match Hashtbl.find_opt Logic.shape_pred_registry ("mem_" ^ avl_suffix) with
            | Some mem_decl ->
                let u_sort = Arithmetic.Integer.mk_sort ctx in
                let u_bv = Quantifier.mk_bound ctx 0 u_sort in
                (* right subtree: all_greater rr vv => forall u. mem rr u => u > vv *)
                let all_gt_rr = Expr.mk_app ctx all_gt  [rr; vv] in
                let mem_rr_u  = Expr.mk_app ctx mem_decl [rr; u_bv] in
                let u_gt_vv   = Arithmetic.mk_gt ctx u_bv vv in
                let q_r = Quantifier.mk_forall ctx [u_sort]
                  [Symbol.mk_string ctx "u"]
                  (Boolean.mk_implies ctx all_gt_rr
                    (Boolean.mk_implies ctx mem_rr_u u_gt_vv))
                  None [] [] None None |> Quantifier.expr_of_quantifier in
                Solver.add slvr [q_r];
                (* left subtree: all_less ll vv => forall u. mem ll u => u < vv *)
                let all_less_ll = Expr.mk_app ctx all_less [ll; vv] in
                let mem_ll_u    = Expr.mk_app ctx mem_decl [ll; u_bv] in
                let u_lt_vv     = Arithmetic.mk_lt ctx u_bv vv in
                let q_l = Quantifier.mk_forall ctx [u_sort]
                  [Symbol.mk_string ctx "u"]
                  (Boolean.mk_implies ctx all_less_ll
                    (Boolean.mk_implies ctx mem_ll_u u_lt_vv))
                  None [] [] None None |> Quantifier.expr_of_quantifier in
                Solver.add slvr [q_l]
            | _ -> ())
       | _ -> ())
    end;
    (* ---- Generic mem unfolding for any ADT ----
       Skip if the binomial-heap-specific block above already asserted the
       correct mem_tree_list bridge for this sort. This generic block only
       looks for ctor_args whose sort is *exactly* sort_name (e.g.
       "tree_list"), missing fields of a *different but related* type (e.g.
       "tree") that also contribute to membership via a different predicate
       (mem_tree). For treeLCons(hd:tree, tl:tree_list), this generic block
       would otherwise assert the wrong/contradictory
         forall u, mem_tree_list(treeLCons(hd,tl),u) <=> mem_tree_list(tl,u)
       (dropping hd's contribution entirely), which combined with the
       correct binomial-specific bridge
         forall u, mem_tree_list(treeLCons(hd,tl),u) <=> mem_tree(hd,u) \/ mem_tree_list(tl,u)
       forces mem_tree(hd,u) => mem_tree_list(tl,u) for all u — unsatisfiable
       for any non-degenerate hd, making every query's premise vacuously
       false and every spec spuriously "valid". *)
    let mem_name = "mem_" ^ sort_name in
    if not !binomial_mem_handled then
    (match Hashtbl.find_opt Logic.shape_pred_registry mem_name with
     | Some mem ->
         let u_sort = Arithmetic.Integer.mk_sort ctx in
         let u_bv = Quantifier.mk_bound ctx 0 u_sort in
         (* Collect int args as equality candidates, rec args as recursive mem calls.
            For AVL types the first Int field is the stored height, not a tree
            element — exclude it so we don't treat the height as a member of
            the tree. This used to just check "List.length all_ints > 1 ->
            drop the first" whenever is_avl_<sort_name> happened to be
            registered — correct only for the height-first convention
            (AVL's own), and WRONG for a value-then-height layout like
            data/cameleer_set.ml's `Node of tree*int*tree*int` (Node_f1 is
            the value, Node_f3 is the height): dropping the *first* int
            there drops the actual value and keeps the height, so this
            ground instance ended up asserting "mem_tree(t,u) <=> (u=height
            || ...)" — an extra, genuinely wrong disjunct (confirmed via
            data/cameleer_set.ml's remove_min_elt: the asserted ground
            equality for `t = Node(l,nv,r,w7)` included `u = w7`, forcing
            `mem_tree(t, w7) = true` unconditionally regardless of whether
            the height value w7 is actually a tree member). Same "prefer
            whichever int field is sandwiched between two recursive fields"
            heuristic derive_shape_predicates's own data_int_indices
            already uses for exactly this reason — mirrored here instead of
            the naive drop-first rule, since ctor_args are Z3 exprs (not
            basetypes) so the position/sort computation looks slightly
            different but the underlying heuristic is identical. *)
         let int_args =
           let all_int_idxs = List.mapi (fun i a -> (i, a)) ctor_args
             |> List.filter (fun (_, a) ->
                  try Z3.Sort.equal (Z3.Expr.get_sort a) (Arithmetic.Integer.mk_sort ctx)
                  with _ -> false) in
           if List.length all_int_idxs <= 1 then List.map snd all_int_idxs
           else
             let rec_idxs = List.mapi (fun i a -> (i, a)) ctor_args
               |> List.filter_map (fun (i, a) ->
                    try if Z3.Sort.to_string (Z3.Expr.get_sort a) = sort_name
                        then Some i else None
                    with _ -> None) in
             let sandwiched = List.filter (fun (i, _) ->
               List.exists (fun r -> r < i) rec_idxs &&
               List.exists (fun r -> r > i) rec_idxs
             ) all_int_idxs in
             (match sandwiched with
              | [] -> List.map snd all_int_idxs
              | _ -> List.map snd sandwiched)
         in
         let rec_args = List.filter (fun a ->
           try let s = Z3.Sort.to_string (Z3.Expr.get_sort a) in s = sort_name
           with _ -> false) ctor_args in
         let mem_tree = Expr.mk_app ctx mem [tree_expr; u_bv] in
         let eq_vals = List.map (fun iv -> Boolean.mk_eq ctx u_bv iv) int_args in
         let mem_recs = List.map (fun rv -> Expr.mk_app ctx mem [rv; u_bv]) rec_args in
         (* `Z3.Boolean.mk_or ctx []` does NOT evaluate to the mathematically
            correct `false` (the identity for an empty disjunction) — it
            silently returns a term that PRINTS as the bare, meaningless
            token "or" (confirmed directly via a minimal standalone Z3
            OCaml-bindings repro: `Boolean.mk_or ctx []` → `Expr.to_string`
            = literally `"or"`), which Z3 then treats as a completely
            FRESH, UNCONSTRAINED 0-ary boolean — not a real fact at all.
            `eq_vals @ mem_recs` is empty whenever this ADT's constructor
            has neither an Int field nor a same-sort recursive field among
            `ctor_args` — true for any record-desugared-to-ADT type whose
            fields are themselves collections (e.g. `vocal/Queue.ml`'s
            `queue = { front: int list; back: int list }`, where `mem_queue`
            is still auto-derived by register_adt for every ADT
            unconditionally, but has nothing to actually search through).
            Every OTHER `Boolean.mk_or ctx <list>` call site in this
            codebase already guards this exact case (`mk_or_safe` in
            shape_library.ml, or an inline `if xs = [] then mk_false else
            mk_or ctx xs`) — this one, inside add_ground_adt_instances's
            own "generic mem unfolding for any ADT" block, was the one
            overlooked spot. Confirmed as a genuine soundness bug, not
            just a cosmetic one: `vocal/Queue.ml`'s `add`, checked against
            the deliberately-false claim `forall u, mem_list v.front u`
            (every integer is a member of a finite list — clearly false,
            e.g. `add 5 {front=[];back=[]}` gives `v.front=[5]`, and 999
            isn't in it), reported `valid` before this fix — traced via a
            direct Z3 formula dump to exactly this stray
            `mem_queue(<ground term>, u) <=> or` axiom (the ground term
            here being `add`'s own internal `{front=q.front;
            back=x::q.back}` construction, fed to `add_ground_adt_instances`
            as part of the query's own extra_assertions). *)
         let rhs = match eq_vals @ mem_recs with
           | [] -> Boolean.mk_false ctx
           | xs -> Boolean.mk_or ctx xs
         in
         let q = Quantifier.mk_forall ctx [u_sort]
           [Symbol.mk_string ctx "u"]
           (Boolean.mk_iff ctx mem_tree rhs)
           None [] [] None None
           |> Quantifier.expr_of_quantifier in
         Solver.add slvr [q];
         (* ord_left_<X>/ord_right_<X>/cross_<X> ground unfolding -- was
            entirely missing here, unlike mem_<X> just above. Consequence:
            any solver relying on this function for grounding (most
            notably try_concrete_cex_search's own per-combo solver, which
            explicitly runs with smt.mbqi=false) had NOTHING forcing
            these three predicates' own recursive definitions to actually
            unfold for a concrete tree value -- Z3 was free to leave the
            application completely unconstrained rather than deriving its
            real value. Confirmed as a genuine, reproducible soundness
            bug, not hypothetical: a red-black tree's own trivial single
            node `Node(c, Empty, x, Empty)` (definitionally, ord_left of
            this can only be false -- Empty has no members at all) came
            back with a real SAT model claiming
            `ord_left_tree(Node(c,Empty,x,Empty), x, w) = true` for an
            arbitrary w, letting a trivially-false claim about it
            "disprove" a genuinely true property via the CEX-search
            fallback. Scoped to the same canonical "one int value +
            exactly two same-type recursive fields" shape ord_left_X/
            ord_right_X/cross_X's own definitions are only ever fully
            meaningful for (reusing int_args/rec_args already computed
            above for the mem_X unfolding) -- for any other shape those
            predicates only ever recurse into child fields anyway (no
            base case in their own definition to ground), so there is
            nothing additional to assert there. *)
         (if List.length int_args = 1 && List.length rec_args = 2 then begin
           let val_arg   = List.hd int_args in
           let left_arg  = List.nth rec_args 0 in
           let right_arg = List.nth rec_args 1 in
           let u_bv2 = Quantifier.mk_bound ctx 1 u_sort in
           let w_bv2 = Quantifier.mk_bound ctx 0 u_sort in
           let u_sym = Symbol.mk_string ctx "u" in
           let w_sym = Symbol.mk_string ctx "w" in
           let mk_uw_iff app_lhs rhs =
             Quantifier.mk_forall ctx [u_sort; u_sort] [u_sym; w_sym]
               (Boolean.mk_iff ctx app_lhs rhs)
               None [] [] None None
             |> Quantifier.expr_of_quantifier
           in
           (match Hashtbl.find_opt Logic.shape_pred_registry ("ord_left_" ^ sort_name) with
            | Some ord_left ->
                let lhs = Expr.mk_app ctx ord_left [tree_expr; u_bv2; w_bv2] in
                let rhs = Boolean.mk_or ctx [
                  Boolean.mk_and ctx [
                    Boolean.mk_eq ctx u_bv2 val_arg;
                    Expr.mk_app ctx mem [left_arg; w_bv2]];
                  Expr.mk_app ctx ord_left [left_arg;  u_bv2; w_bv2];
                  Expr.mk_app ctx ord_left [right_arg; u_bv2; w_bv2] ] in
                Solver.add slvr [mk_uw_iff lhs rhs]
            | None -> ());
           (match Hashtbl.find_opt Logic.shape_pred_registry ("ord_right_" ^ sort_name) with
            | Some ord_right ->
                let lhs = Expr.mk_app ctx ord_right [tree_expr; u_bv2; w_bv2] in
                let rhs = Boolean.mk_or ctx [
                  Boolean.mk_and ctx [
                    Boolean.mk_eq ctx u_bv2 val_arg;
                    Expr.mk_app ctx mem [right_arg; w_bv2]];
                  Expr.mk_app ctx ord_right [left_arg;  u_bv2; w_bv2];
                  Expr.mk_app ctx ord_right [right_arg; u_bv2; w_bv2] ] in
                Solver.add slvr [mk_uw_iff lhs rhs]
            | None -> ());
           (match Hashtbl.find_opt Logic.shape_pred_registry ("cross_" ^ sort_name) with
            | Some cross ->
                let lhs = Expr.mk_app ctx cross [tree_expr; u_bv2; w_bv2] in
                let rhs = Boolean.mk_or ctx [
                  Boolean.mk_and ctx [
                    Expr.mk_app ctx mem [left_arg;  u_bv2];
                    Expr.mk_app ctx mem [right_arg; w_bv2]];
                  Boolean.mk_and ctx [
                    Expr.mk_app ctx mem [right_arg; u_bv2];
                    Expr.mk_app ctx mem [left_arg;  w_bv2]];
                  Expr.mk_app ctx cross [left_arg;  u_bv2; w_bv2];
                  Expr.mk_app ctx cross [right_arg; u_bv2; w_bv2] ] in
                Solver.add slvr [mk_uw_iff lhs rhs]
            | None -> ())
         end)
     | _ -> ());
    (* ---- is_heap ground instance ---- *)
    let is_heap_name = "is_heap_" ^ sort_name in
    let heap_max_name = "heap_max_" ^ sort_name in
    (match Hashtbl.find_opt Logic.shape_pred_registry is_heap_name,
           Hashtbl.find_opt Logic.shape_pred_registry heap_max_name with
     | Some is_heap, Some heap_max ->
         let int_args = List.filter (fun a ->
           try Z3.Sort.equal (Z3.Expr.get_sort a) (Arithmetic.Integer.mk_sort ctx)
           with _ -> false) ctor_args in
         let rec_args = List.filter (fun a ->
           try let s = Z3.Sort.to_string (Z3.Expr.get_sort a) in s = sort_name
           with _ -> false) ctor_args in
         (match int_args with
          | [vv] ->
              let premise = Expr.mk_app ctx is_heap [tree_expr] in
              let child_conds = List.map (fun c ->
                Arithmetic.mk_le ctx (Expr.mk_app ctx heap_max [c]) vv
              ) rec_args in
              if child_conds <> [] then
                Solver.add slvr [Boolean.mk_implies ctx premise
                  (Boolean.mk_and ctx child_conds)]
          | _ -> ())
     | _ -> ());
    (* ---- heap_min ground instance ----
       When t = Node(l, key, r) is known, assert heap_min(t) = key.
       This pins the value that the bridge lemma
         is_min_heap t ∧ mem_tree t u ⟹ heap_min t ≤ u
       refers to, completing the proof chain:
         heap_min t ≤ u_gw  AND  heap_min t = key = v  AND  v > u_gw  → UNSAT *)
    (match Hashtbl.find_opt Logic.shape_pred_registry "heap_min" with
     | Some hmin_decl ->
         (* Guard: only apply heap_min when tree_expr sort matches heap_min's domain.
            Without this, a list variable like v = ::(x, acc) would trigger the block
            and produce a Z3 sort mismatch error. *)
         let hmin_domain = List.hd (Z3.FuncDecl.get_domain hmin_decl) in
         if Z3.Sort.equal (Z3.Expr.get_sort tree_expr) hmin_domain then begin
           let int_args = List.filter (fun a ->
             try Z3.Sort.equal (Z3.Expr.get_sort a) (Arithmetic.Integer.mk_sort ctx)
             with _ -> false) ctor_args in
           let is_avl = Hashtbl.mem Logic.shape_pred_registry ("is_avl_" ^ sort_name) in
           let key_args = if is_avl && List.length int_args > 1
                          then List.tl int_args else int_args in
           (match key_args with
            | [key] ->
                log "[GroundADT] heap_min(%s) = %s\n"
                  (Z3.Expr.to_string tree_expr) (Z3.Expr.to_string key);
                Solver.add slvr [Boolean.mk_eq ctx
                  (Expr.mk_app ctx hmin_decl [tree_expr]) key]
            | _ -> ())
         end else
           log "[GroundADT] skipping heap_min for %s (sort mismatch: %s vs %s)\n"
             (Z3.Expr.to_string tree_expr)
             (Z3.Sort.to_string (Z3.Expr.get_sort tree_expr))
             (Z3.Sort.to_string hmin_domain)
     | _ -> ())
  ) node_equalities

(* Fresh witness counter *)
let wit_cnt = ref 0

(* Check if a formula string contains "forall" — used to detect IH in premise.
   String-based to avoid depending on the exact formula AST structure. *)
let premise_str_has_forall premise =
  let s = Logic.string_of_formula premise in
  let sub = "forall" in
  let sl = String.length s and ll = String.length sub in
  let rec loop i =
    if i > sl - ll then false
    else if String.sub s i ll = sub then true
    else loop (i + 1)
  in
  ll <= sl && loop 0

(* Strip FForall from the spec conclusion, replacing bound vars with fresh
   free constants.  Turns  FBinOp(Implies, p, FForall([u], body(u)))  into
   FBinOp(Implies, p, body(u_gw<n>))  and adds (u_gw<n>, RInt) to var_types.
   With u_gw as a free constant (not universally quantified) Z3 e-matches
   [mem_tree t u_gw] directly, bridge lemmas fire, and SAT → genuine CEX.
   GUARD: skipped when the premise already contains a forall (i.e. an IH),
   because in that case the concrete witness causes false positives. *)
let ground_spec_forall var_types f =
  match f with
  | Logic.FBinOp(Logic.Implies, premise, Logic.FForall(binders, body)) ->
      let ih_in_premise = premise_str_has_forall premise in
      if ih_in_premise then begin
        log "[SimpleCheck] ground_spec_forall: SKIPPED (IH forall in premise — would cause false positive)\n";
        (var_types, f)
      end else begin
        log "[SimpleCheck] ground_spec_forall: grounding (no forall in premise)\n";
        let fresh = List.map (fun (v, bt) ->
          incr wit_cnt;
          (v, bt, Printf.sprintf "%s_gw%d" v !wit_cnt)
        ) binders in
        let body' = List.fold_left
          (fun b (orig, _, fr) -> Logic.subst orig (Logic.FVar fr) b)
          body fresh in
        let extra = List.map (fun (_, bt, fr) -> (fr, bt)) fresh in
        (var_types @ extra, Logic.FBinOp(Logic.Implies, premise, body'))
      end
  | _ -> (var_types, f)

(* ================================================================== *)
(*  Concrete CEX search                                               *)
(*                                                                    *)
(*  When check_validity_simple returns UNKNOWN, Z3's MBQI has failed  *)
(*  to build a model for the negated formula.  The typical cause is   *)
(*  a free ADT variable (tree, list, …) — MBQI cannot enumerate       *)
(*  datatype structures.  We fix this by concretising every free      *)
(*  datatype-sorted constant to a small depth-0 or depth-1 term and   *)
(*  running a plain ground SAT check for each combination.            *)
(*                                                                    *)
(*  Examples of what this unlocks:                                    *)
(*    flat t acc, spec "mem_list v u ==> mem_tree t u":               *)
(*      acc=[] → vacuously OK; acc=[k] → mem_list [k] k = true but   *)
(*      mem_tree Leaf k = false → immediate SAT → genuine CEX.        *)
(* ================================================================== *)

(** Generate small concrete Z3 expressions for a datatype sort.
    Returns a list of (concrete_term, list_of_fresh_Int_consts).
    Depth 0: every null constructor (Leaf, []).
    Depth d>0: every non-null constructor, with each recursive-typed
    argument slot filled from the FULL set of that argument's own
    depth-(d-1) candidates (a real Cartesian product across the
    constructor's own fields), not just the single smallest one.

    Earlier this only ever took `List.hd` of a recursive field's own
    candidate list — and since nullary constructors are always listed
    first, that head was always the null/empty value, regardless of how
    large `depth` was set to. So e.g. for `int list`, only `[]` and
    `[x]` were ever generated no matter the depth, and a genuine
    sortedness bug that only manifests on a 2+-element list (confirmed:
    data/listset.ml's `union`, whose real algorithm returns its result
    reversed — [1;3] and [2;4] and produces the un-sorted [4;3;2;1], not
    a hard-to-prove true fact) was invisible to this search: every combo
    it tried was too small to expose the bug, so it exhausted its budget
    and reported the safe-but-wrong-flavored "Unknown" instead of a real
    "Invalid" with a genuine counterexample. Fixed by threading a proper
    Cartesian product through each constructor's own argument slots. *)
    (* A "linear" sort (list-shaped: exactly one self-recursive slot per
       non-nullary constructor, e.g. `[] | x :: rest`) has CHEAP,
       LINEAR-growth candidate counts as depth increases (depth d gives
       d+1 candidates) — unlike a tree-shaped sort with 2+ self-recursive
       slots per constructor, whose candidate count grows combinatorially
       (2 -> 5 -> 26 at depths 1/2/3, the reason the shared top-level
       depth constant below is kept conservative). Detected structurally
       (no name-matching): every non-nullary constructor has EXACTLY
       one domain slot whose sort equals the sort itself (see this
       predicate's own comment for why "at most one" — an earlier,
       buggy version — is wrong: it also accepts a sort with ZERO
       direct self-recursive slots, whose real recursion happens
       indirectly through some OTHER sort and is not actually cheap),
       and at least one constructor is genuinely non-nullary (so it
       isn't a bare enum). *)
let is_linear_self_recursive_sort sort =
  match Z3.Sort.get_sort_kind sort with
  | Z3enums.DATATYPE_SORT ->
      let ctors = Z3.Datatype.get_constructors sort in
      let non_nullary = List.filter (fun c -> Z3.FuncDecl.get_arity c > 0) ctors in
      non_nullary <> [] &&
      List.for_all (fun c ->
        let self_slots = List.filter (fun s -> Z3.Sort.equal s sort) (Z3.FuncDecl.get_domain c) in
        (* Exactly 1, not merely "at most 1" — a sort with ZERO direct
           self-recursive slots (e.g. `tree = Node of int*int*tree
           list`, whose only recursion is INDIRECT, through the
           different sort `tree_list`) trivially satisfies "<= 1" but
           is not actually linear/cheap: its real expansion cost comes
           entirely from whatever sort it DOES recurse through, which
           this predicate has no business vouching for. Confirmed as a
           real, reproducible bug via `data/bin_heap_merge.ml`: the
           "at most 1" version misclassified `tree` itself as linear
           (0 direct self-slots), so crossing tree_list -> tree ALSO
           got boosted, and since tree's own domain crosses right back
           into tree_list (a genuinely linear sort), the two sorts
           kept re-boosting each other's depth on every mutual
           crossing instead of ever decrementing — turning a bounded
           depth-2 search into a runaway/effectively-infinite one
           (confirmed: this file hung past a 90s timeout with the "<=
           1" version, resolved instantly once tightened to "= 1"). *)
        List.length self_slots = 1
      ) non_nullary
  | _ -> false

(* Minimum depth guaranteed to a linear-self-recursive sort reached
       through a DIFFERENT sort (e.g. a record's own list-typed field,
       or a pair component) — independent of how much of the OUTER
       structure's own depth budget has already been spent getting
       there. Fixes a real, confirmed blind spot: at the shared
       top-level depth of 2, a record's own list-typed field only ever
       received depth 1 (the record's single constructor "spends" one
       level just reaching its own fields), producing only 0/1-element
       list candidates — structurally incapable of ever witnessing a
       sortedness/ordering violation, which needs 2+ elements,
       REGARDLESS of how much time budget was available. Confirmed via
       a direct verbose trace on `sorted_list q.back` (q : queue = {
       front: int list; back: int list }): every one of
       try_concrete_cex_search's 4 combinations tried only `[]` or a
       single-element list for `back`, so a real, easy counterexample
       (`back = [2;1]`) was never even attempted. Safe to raise for any
       linear sort's candidate growth alone (linear, not exponential —
       depth 2 gives {[],[x],[x;y]}, still cheap) — but NOT safe to
       apply unconditionally on every crossing into a linear sort
       regardless of context: a genuinely mutually-recursive pair of
       sorts (a non-linear sort A whose own field is a linear sort B,
       where B's own tail field is, in turn, sort A again — exactly
       `data/bin_heap_merge.ml`'s `tree = Node of int*int*tree list`,
       where `tree_list`'s own element type is `tree` itself) can
       bounce forever: expanding `tree_list` boosts `tree`'s access
       back to `tree_list`, which boosts right back, with `depth`
       never actually decreasing on the "different sort" edges —
       confirmed as a genuine, reproducible infinite recursion (this
       file hung indefinitely past a 90s timeout) before the `boosted`
       tracking below was added. Fixed by threading the set of sorts
       already given their one-time boost along the CURRENT recursive
       path (see `boosted` below) — a sort only ever gets boosted
       once per path; every subsequent visit decrements normally like
       any other recursive slot, guaranteeing eventual termination
       exactly as depth-based decrementing always did before this
       whole mechanism existed. *)
let linear_sort_min_depth = 2

let rec concrete_terms_of_sort ?(boosted=[]) sort depth =
      let int_sort = Arithmetic.Integer.mk_sort ctx in
      if depth = 0 then []
      else
        match Z3.Sort.get_sort_kind sort with
        | Z3enums.DATATYPE_SORT ->
            let ctors = Z3.Datatype.get_constructors sort in
            let d0 = List.filter_map (fun c ->
              if Z3.FuncDecl.get_arity c = 0
              then Some (Z3.Expr.mk_app ctx c [], [])
              else None
            ) ctors in
            let d1 = List.concat_map (fun c ->
              if Z3.FuncDecl.get_arity c = 0 then [] else
              let domain = Z3.FuncDecl.get_domain c in
              (* Per-slot candidate list: a fresh Int const for an
                 Int-sorted slot, or the full (possibly multi-option)
                 depth-(depth-1) candidate set for a recursive-typed
                 slot — falling back to a single nullary/null value only
                 when that recursion genuinely has nothing (depth
                 exhausted). *)
              let slot_options = List.map (fun s ->
                if Z3.Sort.equal s int_sort then
                  let k = Z3.Expr.mk_fresh_const ctx "ck" int_sort in
                  [(k, [k])]
                else
                  let already_boosted = List.exists (Z3.Sort.equal s) boosted in
                  let sub_depth, sub_boosted =
                    if Z3.Sort.equal s sort then depth - 1, boosted
                    else if (not already_boosted) && is_linear_self_recursive_sort s then
                      max (depth - 1) linear_sort_min_depth, s :: boosted
                    else depth - 1, boosted
                  in
                  match concrete_terms_of_sort ~boosted:sub_boosted s sub_depth with
                  | [] ->
                      (match Z3.Sort.get_sort_kind s with
                       | Z3enums.DATATYPE_SORT ->
                           let sctors = Z3.Datatype.get_constructors s in
                           (match List.find_opt (fun sc -> Z3.FuncDecl.get_arity sc = 0) sctors with
                            | Some nc -> [(Z3.Expr.mk_app ctx nc [], [])]
                            | None    -> [(Z3.Expr.mk_fresh_const ctx "null" s, [])])
                       | _ -> [(Z3.Expr.mk_fresh_const ctx "null" s, [])])
                  | opts -> opts
              ) domain in
              let rec cart = function
                | [] -> [([], [])]
                | opts :: rest ->
                    let rest_c = cart rest in
                    List.concat_map (fun (term, ints) ->
                      List.map (fun (ra, ri) -> (term :: ra, ints @ ri)) rest_c
                    ) opts
              in
              List.map (fun (args, ints) -> (Z3.Expr.mk_app ctx c args, ints)) (cart slot_options)
            ) ctors in
            d0 @ d1
        | _ -> []

    let small_concrete_z3_terms sort = concrete_terms_of_sort sort 2

(** Cartesian product of [(z3_const, [(term, fresh_ints); ...]); ...].
    Returns a list of [(z3_const, term, fresh_ints); ...] combinations. *)
let concrete_combos options =
  let rec go = function
    | [] -> [[]]
    | (z3c, opts) :: rest ->
        let rest_cs = go rest in
        List.concat_map (fun (term, ints) ->
          List.map (fun rc -> (z3c, term, ints) :: rc) rest_cs
        ) opts
  in
  go options

let _is_nullary_constructor term =
  try
    let fd = Z3.Expr.get_func_decl term in
    let name = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
    Hashtbl.mem Logic.z3_ctor_map name && Z3.FuncDecl.get_arity fd = 0
  with _ -> false

(* ================================================================== *)
(*  Bounded membership expressions                                    *)
(*                                                                    *)
(*  Z3's define-funs-rec creates universally-quantified recursive     *)
(*  axioms.  Even for fully-concrete inputs (e.g. mem_list([k], u))  *)
(*  Z3 returns UNKNOWN in SAT-checking mode because it needs MBQI to  *)
(*  instantiate the axioms — and MBQI is unreliable here.             *)
(*                                                                    *)
(*  The fix: for the CEX search phase, replace every                  *)
(*  mem_pred(adt, u) call with a depth-bounded, non-recursive ite-    *)
(*  expression that Z3 evaluates symbolically without any quantifier  *)
(*  instantiation.                                                     *)
(*                                                                    *)
(*  For base / shallow branches the function result has already been  *)
(*  simplified to a concrete constructor (path condition v = acc or   *)
(*  v = x :: ...), so no bounded unrolling of the verified function   *)
(*  is needed.  This covers all our benchmark specs.                  *)
(* ================================================================== *)

(** Build a depth-D membership ite-expression for ADT [sort].
    [adt_expr]: the list/tree Z3 expression to search in.
    [u_expr]:   the Int Z3 expression to search for.
    Returns a Z3 expr with no define-funs-rec — Z3 evaluates it for
    concrete [adt_expr] values without MBQI. *)
let make_bounded_mem_expr ctx sort int_sort adt_expr u_expr depth =
  let ctors   = Z3.Datatype.get_constructors sort in
  let recogs  = Z3.Datatype.get_recognizers  sort in
  let accs_ll = Z3.Datatype.get_accessors    sort in
  let false_  = Z3.Boolean.mk_false ctx in
  (* zip the three parallel lists *)
  let triples =
    let r_a = List.combine recogs accs_ll in
    List.combine ctors r_a
  in
  let rec go d t =
    if d = 0 then false_
    else
      (* fold_right so null ctors sit in the innermost else branch *)
      List.fold_right (fun (ctor, (recog, accs)) else_e ->
        let arity = Z3.FuncDecl.get_arity ctor in
        let is_c  = Z3.Expr.mk_app ctx recog [t] in
        if arity = 0 then
          (* Null constructor: no elements, recurse to else *)
          Z3.Boolean.mk_ite ctx is_c false_ else_e
        else begin
          let domain = Z3.FuncDecl.get_domain ctor in
          (* For each field: Int fields → equality check; same-sort fields → recurse *)
          let checks =
            List.filter_map (fun (s, acc) ->
              let fv = Z3.Expr.mk_app ctx acc [t] in
              if Z3.Sort.equal s int_sort then
                Some (Z3.Boolean.mk_eq ctx fv u_expr)
              else if Z3.Sort.equal s sort then
                Some (go (d-1) fv)
              else None
            ) (List.combine domain accs) in
          let body = match checks with
            | []  -> false_
            | [x] -> x
            | xs  -> Z3.Boolean.mk_or ctx xs
          in
          Z3.Boolean.mk_ite ctx is_c body else_e
        end
      ) triples false_
  in
  go depth adt_expr

(** Replace every mem_pred(adt, u) application in [expr] with the
    depth-[depth] bounded ite-expression.  Membership predicates are
    identified by being registered as "mem_*" in shape_pred_registry
    with signature (ADT, Int) → Bool.
    Uses Z3.Expr.substitute so quantifier sub-expressions are handled. *)
let replace_with_bounded_mem ctx expr depth =
  let int_sort = Arithmetic.Integer.mk_sort ctx in
  (* Collect (z3_func_name, adt_sort) for every mem_* predicate *)
  let mem_pred_info : (string * Z3.Sort.sort) list =
    Hashtbl.fold (fun pname decl acc ->
      if String.length pname < 4 || String.sub pname 0 4 <> "mem_" then acc
      else
        let dom = Z3.FuncDecl.get_domain decl in
        (match dom with
         | [adt_s; int_s]
           when Z3.Sort.equal int_s int_sort
             && Z3.Sort.get_sort_kind adt_s = Z3enums.DATATYPE_SORT ->
             let z3name = Z3.Symbol.to_string
               (Z3.FuncDecl.get_name decl) in
             (z3name, adt_s) :: acc
         | _ -> acc)
    ) Logic.shape_pred_registry []
  in
  if mem_pred_info = [] then expr
  else begin
    (* Walk expr, collecting every mem_pred(adt, u) application.
       Use the Z3 internal name (e.g. "mem_tree") for matching. *)
    let seen  = Hashtbl.create 16 in
    let froms = ref [] in
    let tos   = ref [] in
    let rec collect e =
      (* e may be a quantifier sub-expression (e.g. this file's own goal
         embeds a forall — subset's "v <==> forall u, ..." for instance),
         which Z3.Expr.get_args doesn't support at all — same bug class
         already fixed elsewhere in this file (see determined_subfields'
         own collect helper / collect_decl_names) via a get_body fallback,
         just never applied to this specific walker. Without this, the
         *second*, unguarded `Z3.Expr.get_args e` call below (used to
         recurse into children) throws a genuine Z3.Error("invalid
         argument") the moment a quantifier subterm is reached, silently
         aborting this entire fallback (caught by falsify_directly's own
         catch-all, downgrading a potential Valid to a wasted Unknown). *)
      (try
        let fd   = Z3.Expr.get_func_decl e in
        let fname = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
        let args  = Z3.Expr.get_args e in
        (match List.assoc_opt fname mem_pred_info with
         | Some adt_sort when List.length args = 2 ->
             let key = Z3.Expr.to_string e in
             if not (Hashtbl.mem seen key) then begin
               Hashtbl.add seen key ();
               let adt_e    = List.nth args 0 in
               let u_e      = List.nth args 1 in
               let bounded  =
                 make_bounded_mem_expr ctx adt_sort int_sort adt_e u_e depth in
               froms := e       :: !froms;
               tos   := bounded :: !tos
             end
         | _ -> ())
      with _ -> ());
      match (try Some (Z3.Expr.get_args e) with _ -> None) with
      | Some children -> List.iter collect children
      | None ->
          (try
             let q : Z3.Quantifier.quantifier = Obj.magic e in
             collect (Z3.Quantifier.get_body q)
           with _ -> ())
    in
    collect expr;
    match !froms with
    | [] -> expr
    | _  ->
        let n = List.length !froms in
        log "[BoundedMem] replacing %d mem_pred application(s) with depth-%d ite\n" n depth;
        Z3.Expr.substitute expr (List.rev !froms) (List.rev !tos)
  end

(* ===================================================================== *)
(* unfold_impl_calls: eliminate recursive "<name>__impl" applications     *)
(* whose argument(s) are headed by a concrete datatype constructor, by    *)
(* repeatedly substituting Logic.impl_body_templates and letting Z3's     *)
(* simplifier collapse the resulting ite-chain via its built-in           *)
(* datatype selector/recognizer rewrite rules.                            *)
(*                                                                         *)
(* Example: insertsort__impl(Cons(h,t))                                    *)
(*   -> [substitute template]                                              *)
(*      ite(is_Nil(Cons(h,t)), Nil,                                        *)
(*          insert(Cons_f0(Cons(h,t)), insertsort__impl(Cons_f1(Cons(h,t)))))*)
(*   -> [Z3 simplify resolves is_Nil/Cons_f0/Cons_f1 on the concrete Cons] *)
(*      insert(h, insertsort__impl(t))                                    *)
(*   -> [recurse on the smaller insertsort__impl(t)]                      *)
(*                                                                         *)
(* This turns a query that previously required unfolding a               *)
(* define-funs-rec definition under a quantifier (frequently UNKNOWN or   *)
(* a timeout) into one expressed purely in terms of already-axiomatized   *)
(* uninterpreted helpers (e.g. `insert`), which Z3 handles directly —     *)
(* matching the query shape that already works for non-recursive specs.  *)
(*                                                                         *)
(* Recurses into both ordinary applications and quantifier bodies (the    *)
(* latter via a best-effort rebuild; if the quantifier API surface        *)
(* differs from what's expected, the quantifier subtree is left           *)
(* unchanged rather than raising — a pure no-op degradation, never worse  *)
(* than not unfolding at all).                                            *)
(* ===================================================================== *)
let unfold_impl_calls ctx (expr : Z3.Expr.expr) (depth : int) : Z3.Expr.expr =
  (* Memoized per top-level call. Z3 expressions are a hash-consed DAG: a
     shared subterm reachable via multiple paths (very common here --
     e.g. a self-recursive function like `insert` whose own body calls
     `depth`/`max`/`balanceLL`/etc. several times across its own
     branches, or the same helper axiom shared across several
     quantifier instantiations in extra_assertions) previously had its
     ENTIRE substitute-simplify pipeline re-run once per occurrence, not
     merely re-walked (this is a more expensive variant of the same
     unmemoized-DAG-traversal bug class already fixed for
     collect_decl_names/add_ground_adt_instances elsewhere in this file
     -- there, a repeat visit was a cheap re-scan; here it's a repeat
     Z3.Expr.substitute + Z3.Expr.simplify call, each independently
     costly). Confirmed via direct timing this was the actual root
     cause of 60+ second per-combo hangs in try_concrete_cex_search for
     any query built from a define_function (real recursive Z3
     definition, e.g. `insert`/`depth`/`max` in the AVL benchmark) whose
     own body contains multiple nested __impl calls: depth=3 turns
     independent re-substitution/re-simplification of every shared
     occurrence into a combinatorial blowup, not just a repeated cheap
     traversal -- the fix that worked for the earlier, cheaper
     traversal bugs (a plain visited-set) is not by itself enough here;
     the actual *computed result* per (node, remaining depth) must be
     cached and reused, not just "don't re-visit."
     Keyed on (ast id, remaining depth): the result is a pure function
     of exactly those two things (ctx and Logic.impl_body_templates are
     both fixed for the lifetime of one such call), so caching can only
     ever save recomputing an identical result, never change one. Local
     to *this* top-level call (fresh table each invocation), matching
     the same collect_decl_names convention and for the same reason --
     ast ids are only unique within one Z3 context, and while a
     process-lifetime cache would in principle also be sound here
     (nothing invalidates impl_body_templates mid-run), keeping it
     call-scoped avoids unbounded growth across a long CEX-search loop
     for a benefit not yet measured to be necessary. *)
  let memo : (int * int, Z3.Expr.expr) Hashtbl.t = Hashtbl.create 256 in
  let rec go (expr : Z3.Expr.expr) (depth : int) : Z3.Expr.expr =
    if depth <= 0 then expr
    else
      let id = try Z3.AST.get_id (Z3.Expr.ast_of_expr expr) with _ -> -1 in
      let key = (id, depth) in
      match if id >= 0 then Hashtbl.find_opt memo key else None with
      | Some cached -> cached
      | None ->
          let result =
            (* Case 1: ordinary function application (includes 0-ary constants). *)
            match (try Some (Z3.Expr.get_func_decl expr, Z3.Expr.get_args expr)
                   with _ -> None)
            with
            | Some (fd, args) ->
                let args' = List.map (fun a -> go a depth) args in
                let fname = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
                let is_impl =
                  let n = String.length fname in
                  n > 6 && String.sub fname (n - 6) 6 = "__impl"
                in
                if is_impl then
                  match Hashtbl.find_opt Logic.impl_body_templates fname with
                  | Some (formals, body_template)
                    when List.length formals = List.length args' ->
                      (try
                         let substituted =
                           Z3.Expr.substitute body_template formals args' in
                         let simplified = Z3.Expr.simplify substituted None in
                         (* Recurse: simplified body may contain a smaller __impl
                            call on a constructor-headed subterm. depth-1 bounds
                            the unfolding so non-constructor-headed arguments
                            (where the recursion can't proceed further) terminate
                            rather than looping. *)
                         go simplified (depth - 1)
                       with _ ->
                         (try Z3.Expr.mk_app ctx fd args' with _ -> expr))
                  | _ ->
                      (try Z3.Expr.mk_app ctx fd args' with _ -> expr)
                else
                  (try Z3.Expr.mk_app ctx fd args' with _ -> expr)
            | None ->
                (* Case 2: not a plain application — likely a quantifier (forall/
                   exists) or a bound variable. Bound variables have no children
                   to recurse into. For quantifiers, recurse into the body and
                   rebuild; on any API mismatch, fall back to returning expr
                   unchanged (no-op, not a regression vs. the previous
                   skip-the-whole-formula behavior).
                   NOTE: Expr.expr and Quantifier.quantifier are distinct abstract
                   types in this Z3 binding but wrap the same underlying AST
                   pointer/context pair, so Obj.magic between them is the
                   standard (safe-in-practice) cast used when the public API
                   doesn't expose a direct conversion. *)
                (try
                   let q : Z3.Quantifier.quantifier = Obj.magic expr in
                   let body  = Z3.Quantifier.get_body q in
                   let body' = go body depth in
                   if Z3.Expr.equal body body' then expr
                   else
                     let is_forall   = Z3.Quantifier.is_universal q in
                     let sorts       = Z3.Quantifier.get_bound_variable_sorts q in
                     let names       = Z3.Quantifier.get_bound_variable_names q in
                     let patterns    = Z3.Quantifier.get_patterns q in
                     let weight      = Z3.Quantifier.get_weight q in
                     (* no_patterns (negative E-matching hints) are dropped: they
                        affect only which ground terms Z3 considers for
                        quantifier instantiation, not correctness. get_no_patterns
                        returns Pattern.pattern list but mk_quantifier's
                        no_patterns parameter expects Expr.expr list — rather than
                        hunt for a pattern->expr conversion, just pass []. *)
                     Z3.Quantifier.mk_quantifier
                       ctx is_forall sorts names body'
                       (Some weight) patterns [] None None
                     |> Z3.Quantifier.expr_of_quantifier
                 with _ -> expr)
          in
          if id >= 0 then Hashtbl.replace memo key result;
          result
  in
  go expr depth

let collect_adt_equalities _ctx expr =
  let eqs = ref [] in
  let rec collect e =
    (try
       let fd = Z3.Expr.get_func_decl e in
       let fname = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
       if fname = "=" then
         let args = Z3.Expr.get_args e in
         if List.length args = 2 then
           let lhs = List.nth args 0 in
           let rhs = List.nth args 1 in
           let sort = Z3.Expr.get_sort lhs in
           if Z3.Sort.get_sort_kind sort = Z3enums.DATATYPE_SORT then
             eqs := (lhs, rhs) :: !eqs
     with _ -> ());
    (* Same "Z3.Expr.get_args doesn't support quantifier sub-expressions"
       bug already fixed in several other AST-walkers in this file
       (determined_subfields, directly_determined, replace_with_bounded_mem's
       own collect) — this one was missed. Confirmed live via
       data/cameleer_same_fringe.ml's mk_zipper, whose own goal embeds a
       "forall u, ..." hypothesis: the unguarded call below raised a bare
       Z3.Error("invalid argument") the instant collect reached it,
       silently aborting check_validity's entire mbqi=false recheck (and
       check_validity_simple's own primary attempt, which also calls this)
       for any query with a nested quantifier — both callers' own top-level
       try/with converted the crash into an unhelpful Unknown, so this
       never surfaced as a visible error, only as more Unknowns than
       expected. *)
    match (try Some (Z3.Expr.get_args e) with _ -> None) with
    | Some children -> List.iter collect children
    | None ->
        (try
           let q : Z3.Quantifier.quantifier = Obj.magic e in
           collect (Z3.Quantifier.get_body q)
         with _ -> ())
  in
  collect expr;
  !eqs

(* Detects a specific, confirmed soundness gap: check_validity's primary/
   retry "prove valid" tiers (mbqi=true, then mbqi=false recheck) ask Z3
   to determine UNSAT of a negated goal via MBQI/E-matching over
   RECURSIVELY-DEFINED predicates (define-funs-rec) — sound in general,
   but Z3's own quantifier-instantiation heuristics can fail to construct
   a witness that genuinely exists when doing so requires unfolding a
   recursive definition MULTIPLE levels deep with no ground term to
   anchor instantiation. Confirmed concretely (not hypothetical): for a
   plain `int list` with NO other constraint, "ord_list l u w ==>
   ord_list l w u" (l free) reports UNSAT/valid from BOTH tiers even
   though it's false (a 2-element list is a real counterexample) — and
   raising the verification budget 12.5x made no difference, ruling out
   a timeout explanation. `ord_list`/`ord_left_<type>`/`ord_right_<type>`/
   `cross_<type>` are exactly the predicate family that needs this kind
   of multi-level unfolding to be satisfied at all (a single-element ADT
   value can never satisfy any of them, by their own recursive
   definition's base case — see shape_library.ml/solver.ml's own "5.
   GENERATE ORD BODY" section) — so THIS family, applied to a genuinely
   FREE first argument (an uninterpreted constant this query never pins
   down via an equality to a concrete constructor), is precisely the
   shape where this Z3-level gap can manifest.

   Deliberately narrow, not a blanket "always cross-check UNSAT" gate:
   an unconditional version of this idea was tried twice before (see the
   long comment at this file's own UNSATISFIABLE branch, "Attempted
   2026-07-25 (twice)... REVERTED both times") and caused real
   regressions — 35, then 20 spurious Invalid results from
   try_concrete_cex_search's OWN separate, unrelated reliability gaps
   (arrays, records, match-compiled patterns) firing on queries that had
   nothing to do with this specific bug. This predicate is scoped to
   exactly the query shape the confirmed bug needs (an ord_*/cross_*
   call on a free ADT constant), so it should never fire — and never
   pay try_concrete_cex_search's own cost — on any of those unrelated,
   already-fragile shapes. *)
let not_f_has_free_ord_call not_f =
  let pinned = List.map fst (try collect_adt_equalities ctx not_f with _ -> []) in
  let is_pinned e = List.exists (fun p -> Z3.Expr.equal p e) pinned in
  let is_ctor_name fname = Hashtbl.mem Logic.z3_ctor_map fname in
  let is_ord_shaped fname =
    (String.length fname >= 4 && String.sub fname 0 4 = "ord_")
    || (String.length fname >= 6 && String.sub fname 0 6 = "cross_")
  in
  let is_bare_free_var e =
    (try Z3.Expr.get_args e = [] with _ -> false)
    && (try
          let fd = Z3.Expr.get_func_decl e in
          not (is_ctor_name (Z3.Symbol.to_string (Z3.FuncDecl.get_name fd)))
        with _ -> false)
  in
  let found = ref false in
  let rec walk e =
    if not !found then begin
      (try
         let fd = Z3.Expr.get_func_decl e in
         let fname = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
         if is_ord_shaped fname then
           match Z3.Expr.get_args e with
           | first_arg :: _ when is_bare_free_var first_arg && not (is_pinned first_arg) ->
               found := true
           | _ -> ()
       with _ -> ());
      if not !found then
        match (try Some (Z3.Expr.get_args e) with _ -> None) with
        | Some children -> List.iter walk children
        | None ->
            (try
               let q : Z3.Quantifier.quantifier = Obj.magic e in
               walk (Z3.Quantifier.get_body q)
             with _ -> ())
    end
  in
  walk not_f;
  !found

(* Build equivalence classes from a list of equalities.
   Returns a list of sets (as lists) of Z3 expressions.
   Uses physical equality of Z3 expressions (Expr.equal). *)
  let build_equivalence_classes eqs =
    let add_eq classes (a, b) =
      let find_class e =
        List.find_opt (fun cl -> List.exists (fun x -> Z3.Expr.equal x e) cl) classes
      in
      match find_class a, find_class b with
      | Some cl_a, Some cl_b when cl_a != cl_b ->
          let merged = cl_a @ cl_b in
          let rest = List.filter (fun cl -> cl != cl_a && cl != cl_b) classes in
          merged :: rest
      | Some cl_a, None ->
          let rest = List.filter (fun cl -> cl != cl_a) classes in
          (b :: cl_a) :: rest
      | None, Some cl_b ->
          let rest = List.filter (fun cl -> cl != cl_b) classes in
          (a :: cl_b) :: rest
      | None, None ->
          ([a; b]) :: classes
      | Some _, Some _ -> classes
    in
    List.fold_left add_eq [] eqs

(** After check_validity_simple returns UNKNOWN, try to find a genuine CEX
    by concretising every free datatype-sorted constant to a small value
    and running a ground SAT check per combination.
    [bound_vars]: (logical_name, z3_fresh_const) from the simple check.
    [not_f]:      the negated formula already loaded into the simple solver.
    [extra_assertions]: whatever the caller (check_validity_simple) was
    passed as its own extra_assertions — critically, this can include
    ground facts pinning down what a helper's own construction always
    looks like (e.g. "make_node always returns N(...), never E"). Each
    combo below runs on a brand-new `Solver.mk_solver ctx None`, and a
    fresh solver instance does not automatically inherit every useful
    consequence of another solver's assertions just because they share
    a Z3 context — without these, a helper function invoked deeper in
    the substituted formula (e.g. make_node(x, a1, merge(b1,h2)) as a
    sub-term of the goal, not the top-level function under test) has
    nothing here ruling out Z3 assigning it an arbitrary value of the
    right sort (confirmed: this produced a genuine spurious CEX for
    leftist_heap's merge, "v=E" for an input combo whose real result is
    provably non-empty). *)
(* Does a quantifier AST have any trigger pattern mentioning 2+ terms?
   A multi-term pattern (e.g. `:pattern (sorted_list(t) ord_list(t,u,v))`,
   the sorted/ord bridge lemma) needs Z3 to find CO-OCCURRING ground
   instances of BOTH terms before it fires — a joint-matching search
   that's measurably expensive even with smt.mbqi=false, confirmed via
   a direct A/B timing test on `sorted_list q.front` (Queue.is_empty):
   the exact combo needed to expose a real counterexample (front =
   [x;y], a genuine 2-element list — only reachable at all after this
   session's own concrete_terms_of_sort depth fix, see
   is_linear_self_recursive_sort above) took 717ms and returned UNKNOWN
   with this bridge lemma's axiom included, vs. 0.6ms and a correct SAT
   counterexample with it excluded — nothing else differed. A per-combo
   solver is meant to be a small, cheap, nearly-ground SAT check (see
   try_concrete_cex_search's own doc comment); a multi-term "bridge"
   lemma exists to DERIVE a consequence FROM its subject holding, which
   is the wrong direction of reasoning for a search that's trying to
   REFUTE the subject directly — it was never going to help decide
   "can this list be made not-sorted," only slow down deciding it.
   Single-term-triggered axioms (e.g. a helper's own definitional shape
   fact, `:pattern ((create param))`) are unaffected — those only need
   ONE ground occurrence to fire and stay cheap, and are frequently
   load-bearing (see this function's own doc comment on why
   extra_assertions exist at all: without a helper's own shape fact, a
   fresh per-combo solver can produce a genuinely spurious CEX). *)
let has_multi_term_trigger (ast : Z3.AST.ast) =
  try
    let q = Z3.Quantifier.quantifier_of_expr (Z3.Expr.expr_of_ast ast) in
    List.exists
      (fun p -> Z3.Quantifier.Pattern.get_num_terms p > 1)
      (Z3.Quantifier.get_patterns q)
  with _ -> false

(* The top-level function symbol(s) named by a quantifier's own trigger
   pattern(s) — e.g. for `:pattern ((push b x))`, this is ["push"].
   Returns [] when there are no explicit patterns at all (Z3 would auto-
   pick its own trigger in that case, which this has no visibility into,
   so callers should treat [] as "can't tell, don't filter on this" —
   NOT as "definitely irrelevant"). Used to catch a DIFFERENT, narrower
   case than has_multi_term_trigger: a single-term-triggered axiom whose
   own trigger function is never even mentioned anywhere in the goal at
   all (confirmed via data/RingBuffer.ml's `peek`: `push`'s own
   definitional axiom, triggered on `(push b x)`, was being pulled into
   `peek`'s CEX search purely because both mention the SAME generic
   record-accessor names like arr_len_int/MkRingbuf_f2 — accessors every
   function touching `ringbuf` shares regardless of any real semantic
   relevance — even though `peek`'s own goal never once calls `push`.
   Confirmed via direct A/B: dropping this one axiom took a query from
   Z3-quickly-declining-to-decide (UNKNOWN in 1.6ms, not a timeout) to a
   correct SAT/CEX. A multi-term trigger doesn't have this same escape
   hatch available — has_multi_term_trigger already excludes those on
   the separate, broader "joint-matching is expensive" ground). *)
let single_term_trigger_head_names (ast : Z3.AST.ast) : string list =
  try
    let q = Z3.Quantifier.quantifier_of_expr (Z3.Expr.expr_of_ast ast) in
    List.filter_map (fun p ->
      match Z3.Quantifier.Pattern.get_terms p with
      | [t] ->
          (try Some (Z3.Symbol.to_string (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl t)))
           with _ -> None)
      | _ -> None
    ) (Z3.Quantifier.get_patterns q)
  with _ -> []

(* Runs an ENTIRE per-combo computation `f` (not just Z3.Solver.check --
   see below for why that's the important part) under a HARD, OS-enforced
   wall-clock deadline, instead of trusting Z3's own "timeout" param alone.

   Confirmed directly (via a verbose trace on data/avl_insert.ml's
   `insert`, with `max` unannotated so it goes through define_function's
   real recursive definition rather than a cheap axiom) that a per-combo
   check can run 60+ seconds despite `Params.add_int ... "timeout"
   (time_left_ms ())` being set correctly beforehand (~75ms). Tracing
   further pinned the hang to BEFORE Solver.check ever runs: this
   project's own per-combo pipeline calls `unfold_impl_calls` (manual,
   OCaml-side symbolic unfolding of recursive definitions to a fixed
   depth) and then `Z3.Expr.simplify` on the result -- and Z3.Expr.simplify
   takes no timeout parameter at all. For a query whose recursive helpers
   (max/height_avl/insert here) are real define-funs-rec definitions
   rather than axioms, the unfolded formula this produces can be large
   enough that simplify alone becomes the multi-second-to-multi-minute
   cost, entirely outside Z3's own "timeout"-respecting search loop --
   confirmed by adding temporary diagnostic prints immediately before/
   after each stage and observing the hang sat between "combo [Leaf]"
   being logged and a print placed right after unfold_impl_calls+simplify+
   Solver.add, i.e. before Solver.check was ever reached. So this wrapper
   takes a THUNK for the whole per-combo body (mk_solver through the
   final check), not just the final check call -- wrapping only
   Solver.check, as an earlier version of this fix did, left the actual
   slow operation (simplify) completely unbounded.

   Forks a child process to run `f ()` in full; reports the verdict back
   to the parent over a pipe as plain text. The parent waits at most
   `timeout_ms` (via Unix.select on the pipe's read end, not a
   Z3-internal mechanism) and SIGKILLs the child the instant that
   deadline passes, regardless of what stage of `f` it's in -- since
   this is enforced by the OS on a separate process, no Z3-internal
   operation's unwillingness to check a timeout flag can matter anymore.

   fork() gives the child its own private (copy-on-write) memory,
   including its own copy of the shared Z3 `ctx`/`solver` -- so anything
   the child does to reach its verdict is invisible to the parent's own
   long-lived state; only the small text message sent back over the pipe
   ever crosses back. *)
let run_forked_with_timeout
    (f : unit -> [ `Sat of string * (string * string) list | `Unsat | `NoResult ])
    (timeout_ms : int)
    : [ `Sat of string * (string * string) list | `Unsat | `NoResult ] =
  let (read_fd, write_fd) = Unix.pipe ~cloexec:false () in
  match Unix.fork () with
  | 0 ->
      (* Child: never returns to the caller -- always _exit, never raise
         back into shared OCaml exception-handling state it no longer
         owns a consistent view of. *)
      (try Unix.close read_fd with _ -> ());
      let oc = Unix.out_channel_of_descr write_fd in
      (try
         (match f () with
          | `Sat (_model_str, assignments) ->
              output_string oc "SAT\n";
              List.iter (fun (k, v) ->
                (* Values are already single-line (Z3 sexp-ish strings
                   with no embedded newline in practice for this
                   project's own int/ADT sorts); '\t' as the field
                   separator avoids any ambiguity with '=' appearing
                   inside a value like "(- 1)". *)
                Printf.fprintf oc "%s\t%s\n" k v
              ) assignments;
              output_string oc "END\n"
          | `Unsat -> output_string oc "UNSAT\n"
          | `NoResult -> output_string oc "NORESULT\n")
       with _ -> (try output_string oc "NORESULT\n" with _ -> ()));
      (try flush oc with _ -> ());
      (try Unix.close write_fd with _ -> ());
      Stdlib.exit 0
  | child_pid ->
      (try Unix.close write_fd with _ -> ());
      let ic = Unix.in_channel_of_descr read_fd in
      let deadline = Unix.gettimeofday () +. (float_of_int timeout_ms /. 1000.0) in
      let result =
        try
          let remaining = deadline -. Unix.gettimeofday () in
          if remaining <= 0.0 then `NoResult
          else begin
            let (ready, _, _) = Unix.select [read_fd] [] [] remaining in
            if ready = [] then `NoResult
            else begin
              match input_line ic with
              | "UNSAT" -> `Unsat
              | "SAT" ->
                  let rec read_assignments acc =
                    match input_line ic with
                    | "END" -> List.rev acc
                    | line ->
                        (match String.index_opt line '\t' with
                         | Some i ->
                             read_assignments
                               ((String.sub line 0 i,
                                 String.sub line (i + 1) (String.length line - i - 1)) :: acc)
                         | None -> read_assignments acc)
                  in
                  `Sat ("", read_assignments [])
              | _ -> `NoResult
            end
          end
        with _ -> `NoResult
      in
      (* Kill unconditionally, whether or not we already got a result --
         a slow child that raced its own answer in right at the deadline
         should not be left running regardless. SIGKILL, not SIGTERM: a
         process wedged deep inside Z3's C internals may not respond to
         a catchable signal at all. *)
      (try Unix.kill child_pid Sys.sigkill with _ -> ());
      (try ignore (Unix.waitpid [] child_pid) with _ -> ());
      (try Unix.close read_fd with _ -> ());
      result

(* Solver.check under a hard wall-clock deadline.

   Z3 (4.15.2 lib, 4.16 binary) can loop forever in its recursive-function
   unfolding when a define-fun-rec is applied to a symbolic argument and
   the goal needs induction, ignoring both the soft "timeout" and "rlimit".
   Minimal repro:
     (define-fun-rec lm ((x list)) Int
       (ite ((_ is nil) x) 0 (ite (> (hd x) (lm (tl x))) (hd x) (lm (tl x)))))
     (assert (= r (lm t))) (assert (< r 0)) (check-sat)
   (test_data/list_max.ml hit this for every spec Z3 could not close at once.)

   So run the check in a forked child first, killed at the deadline:
     - child times out / crashes / UNKNOWN -> UNKNOWN, parent never calls Z3;
     - child UNSAT -> UNSAT (no model needed);
     - child SAT   -> re-run in the parent so its model is available. The
       parent's solver is in the same state the child started from, so the
       re-run finishes the same way. *)
let check_hard_deadline (s : Solver.solver) (timeout_ms : int) : Solver.status =
  let child () =
    match Solver.check s [] with
    | Solver.UNSATISFIABLE -> `Unsat
    | Solver.SATISFIABLE -> `Sat ("", [])
    | Solver.UNKNOWN -> `NoResult
  in
  (* Slack over Z3's own soft timeout, so a well-behaved check gets to
     report its own UNKNOWN instead of being killed a few ms early. *)
  match run_forked_with_timeout child (timeout_ms + 50) with
  | `Unsat -> Solver.UNSATISFIABLE
  | `NoResult -> Solver.UNKNOWN
  | `Sat _ -> Solver.check s []

    let try_concrete_cex_search ?(extra_assertions=[]) bound_vars not_f =
      log "[ConcreteSearch] entering, bound_vars=%d, time_left_ms=%d\n" (List.length bound_vars) (time_left_ms ());
      let adt_vars =
        List.filter (fun (name, z3c) ->
          log "[ConcreteSearch] checking sort of %s\n" name;
          let kind = try Z3.Sort.get_sort_kind (Z3.Expr.get_sort z3c)
                     with e -> log "[ConcreteSearch] get_sort FAILED for %s: %s\n"
                                  name (Printexc.to_string e); raise e in
          kind = Z3enums.DATATYPE_SORT
        ) bound_vars in
      (* Drop ADT variables that are "determined" sub-fields of another
         ADT variable via a "var = Ctor(args)" hypothesis already present
         in the goal formula (the exact shape a target function's own
         internal pattern-match introduces, e.g. depth's
         "match tree with Node(d,l,x,n) -> d" produces a path-condition
         hypothesis "tree = Node(d,l,x,n)" — so l/n aren't independent
         free choices at all, they're forced to equal whatever tree's own
         2nd/4th fields are, the instant tree is fixed to a concrete
         value, via the datatype theory's own constructor injectivity,
         with no need for Z3 to search). Before this fix, l/n/d/x were
         each still separate, independently-enumerated ADT groups in
         their own right (the equality mentions them, so a plain
         "does this variable occur in the goal" filter doesn't exclude
         them either — confirmed to still show 3 groups/8 combos after
         trying that first), multiplying the combo count for no benefit
         while directly eating into the shared wall-clock budget.
         Confirmed via data/avl_insert.ml's `depth`: "tree", "l", "n"
         were 3 independent groups (8 combos), and the budget ran out on
         the 5th combo, before ever trying the one real Node-tree case
         that would have found the (genuine, non-spurious)
         counterexample. Mirrors the same "var = Ctor(args)" pattern
         `add_ground_adt_instances` (above) already detects for a
         different purpose. *)
      (* (child_var, parent_expr, arg_index): child_var is forced to equal
         the arg_index'th field of whatever parent_expr concretely is,
         via the "var = Ctor(args)" hypothesis this was collected from —
         parent_expr itself may still be a free variable at this point
         (e.g. "tree"), resolved to a concrete term per-combo below once
         the combo assigns tree its own concrete value. *)
      let determined_subfields =
        let acc = ref [] in
        let rec collect e =
          (try
             let fd = Z3.Expr.get_func_decl e in
             let fname = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
             if fname = "=" then begin
               let args = Z3.Expr.get_args e in
               if List.length args = 2 then begin
                 let lhs = List.nth args 0 and rhs = List.nth args 1 in
                 let mark_ctor_args parent side =
                   (try
                      let sfd = Z3.Expr.get_func_decl side in
                      let sname = Z3.Symbol.to_string (Z3.FuncDecl.get_name sfd) in
                      if Hashtbl.mem Logic.z3_ctor_map sname
                         && Z3.Expr.get_num_args side > 0 then
                        List.iteri (fun idx arg ->
                          if (try Z3.Sort.get_sort_kind (Z3.Expr.get_sort arg) = Z3enums.DATATYPE_SORT
                              with _ -> false)
                          then acc := (arg, parent, idx) :: !acc
                        ) (Z3.Expr.get_args side)
                    with _ -> ())
                 in
                 mark_ctor_args lhs rhs; mark_ctor_args rhs lhs
               end
             end
           with _ -> ());
          (* Z3.Expr.get_args raises "invalid argument" on a quantifier
             expression (a forall/exists sub-formula, e.g. embedded in
             not_f's own hypotheses) — quantifiers aren't applications in
             the AST sense and need Quantifier.get_body instead, exactly
             the same fallback collect_decl_names (above) already uses.
             This call used to be unguarded, so it crashed the very first
             time a quantified sub-formula appeared anywhere in not_f —
             confirmed as the root cause of a genuine regression via
             data/binomial_heap..ml's `remove_min_tree_rest`, whose own
             goal contains a nested "forall u, ..." and turned a prior
             Valid into a hard crash ("Solver error") the moment this
             function started being called on it. *)
          (try List.iter collect (Z3.Expr.get_args e)
           with _ ->
             (try
                let q = Z3.Quantifier.quantifier_of_expr e in
                collect (Z3.Quantifier.get_body q)
              with _ -> ()))
        in
        collect not_f;
        !acc
      in
      (* A DIFFERENT shape than determined_subfields above: that one drops
         a var that's an ARGUMENT of some OTHER var's own "var =
         Ctor(args)" equality (e.g. l/n as fields of tree). This instead
         catches the ADT var ITSELF being the direct subject of such an
         equality — e.g. "v = MkRing_buffer(Arr_int(_, cap), 0, 0)", the
         path condition a non-recursive target function's own return
         value gets (v IS the function's result, literally equal to its
         body's own constructor expression). Without this, v was still
         independently concretized via concrete_terms_of_sort — picking
         some UNRELATED array length for v.data's own length field,
         completely disconnected from what the real body (Array.make cap
         0) actually ties it to — producing a witness that doesn't
         correspond to any real execution at all. Confirmed via
         vocal_ringbuffer.ml's make_ring: the search proposed v with an
         array of length 2 while cap=1, "refuting" the trivially-true
         `Array.length v.data = cap`. Substituting v directly by its own
         defining expression (below, alongside determined_subfields'
         substitution) keeps whatever free scalar variables that
         expression mentions (like cap) genuinely free in the per-combo
         query, so Z3's own arithmetic/selector reasoning correctly ties
         them together instead of a combo picking them independently. *)
      let directly_determined =
        let acc = ref [] in
        let rec collect e =
          (try
             let fd = Z3.Expr.get_func_decl e in
             let fname = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
             if fname = "=" then begin
               let args = Z3.Expr.get_args e in
               if List.length args = 2 then begin
                 let lhs = List.nth args 0 and rhs = List.nth args 1 in
                 let try_mark var_side expr_side =
                   (try
                      let is_bare_var =
                        List.exists (fun (_, z3c) -> Z3.Expr.equal z3c var_side) adt_vars in
                      let efd = Z3.Expr.get_func_decl expr_side in
                      let ename = Z3.Symbol.to_string (Z3.FuncDecl.get_name efd) in
                      let is_ctor_app = Hashtbl.mem Logic.z3_ctor_map ename in
                      if is_bare_var && is_ctor_app then
                        acc := (var_side, expr_side) :: !acc
                    with _ -> ())
                 in
                 try_mark lhs rhs; try_mark rhs lhs
               end
             end
           with _ -> ());
          (try List.iter collect (Z3.Expr.get_args e)
           with _ ->
             (try
                let q = Z3.Quantifier.quantifier_of_expr e in
                collect (Z3.Quantifier.get_body q)
              with _ -> ()))
        in
        collect not_f;
        !acc
      in
      let adt_vars = List.filter (fun (name, z3c) ->
        let determined = List.exists (fun (d, _, _) -> Z3.Expr.equal d z3c) determined_subfields in
        let direct = List.exists (fun (d, _) -> Z3.Expr.equal d z3c) directly_determined in
        if determined then
          log "[ConcreteSearch] dropping '%s' — determined sub-field of another ADT var\n" name;
        if direct then
          log "[ConcreteSearch] dropping '%s' — directly equal to a constructor expression\n" name;
        not determined && not direct
      ) adt_vars in
      begin
        (* Previously: `if adt_vars = [] then skip entirely, giving up
           with Unknown` — but adt_vars=[] doesn't mean "nothing to
           check", it means every ADT variable is ALREADY fully
           determined (via directly_determined/determined_subfields,
           e.g. a branch's own path condition already pins tree=Leaf,
           v=Node(Leaf,x,Leaf)) — the cheapest possible case, not the
           hardest. `product []` below already correctly yields `[[]]`
           (exactly one, empty, "nothing left to enumerate" combo), and
           the per-combo substitution loop grounds directly_determined/
           determined_subfields independently of `combo` itself — so
           this code was always equipped to handle it, just never
           allowed to run. Confirmed as a real, reproducible bug via
           `data/bst_insert.ml`: checking `mem_bst tree x` in the
           tree=Leaf branch reduces to the fully-ground, trivially-false
           `mem_bst(Leaf, x)` (an empty tree has no members, no search
           needed at all) — every ADT var got dropped as determined, hit
           this skip, and reported Unknown for something Z3 can refute
           in microseconds once actually asked. *)
        log "[ConcreteSearch] adt_vars=%d, calling to_string not_f\n" (List.length adt_vars);
        begin
            (* Concrete search implementation (same as before, with nullary skip).
               __impl calls are handled per-combo below via direct substitution +
               unfold_impl_calls, so no upfront skip is needed here. *)
            (try
              let eqs = (try collect_adt_equalities ctx not_f with _ -> []) in
              let classes = build_equivalence_classes eqs in
              let var_to_class = Hashtbl.create 8 in
              List.iter (fun cl ->
                match cl with [] -> () | rep :: _ ->
                  List.iter (fun v -> Hashtbl.add var_to_class v rep) cl
              ) classes;
              let class_groups = Hashtbl.create 8 in
              List.iter (fun (name, z3c) ->
                let key = try Hashtbl.find var_to_class z3c with Not_found -> z3c in
                let group = try Hashtbl.find class_groups key with Not_found -> [] in
                Hashtbl.replace class_groups key ((name, z3c) :: group)
              ) adt_vars;
              let groups = Hashtbl.fold (fun _ group acc -> group :: acc) class_groups [] in
              let options_per_group =
                List.map (fun group ->
                  let (_, z3c) = List.hd group in
                  let terms = small_concrete_z3_terms (Z3.Expr.get_sort z3c) in
                  let term_only = List.map fst terms in
                  (group, term_only)
                ) groups
              in
              let rec product = function
                | [] -> [[]]
                | (group, terms) :: rest ->
                    List.concat_map (fun term ->
                      List.map (fun tail -> (group, term) :: tail) (product rest)
                    ) terms
              in
              let combos = product options_per_group in
              let n = List.length combos in
              log "[ConcreteSearch] %d ADT groups, %d combination(s) to try\n"
                (List.length groups) n;
              profile_log "try_concrete_cex_search: %d ADT groups, %d combos to try (time_left_ms=%d, wall_now=%.4f, deadline=%.4f, deadline+grace=%.4f)"
                (List.length groups) n (time_left_ms ()) (Unix.gettimeofday ())
                !verification_deadline (!verification_deadline +. cex_grace_seconds);
              let combo_counter = ref 0 in
              (* extra_assertions is this function's own PARAMETER, not
                 anything derived from `combo` -- genuinely identical on
                 every one of the n combos below, unlike not_f_simplified
                 (which IS combo-dependent, via each combo's own
                 substitution, and so can NOT be cached this way). Each
                 combo's own thunk used to call
                 `add_ground_adt_instances s <each extra_assertion>` --
                 an AST walk over the SAME formulas, n times over, for a
                 result that doesn't depend on the combo at all. Computed
                 once here (against a scratch solver, capturing what it
                 actually asserted) and replayed into every combo's own
                 fresh solver below instead -- same principle as
                 check_validity's own ground_instances_cached fix, applied
                 here because n can be large (tens of combinations isn't
                 unusual per this function's own log line above), so the
                 saving compounds far more per try_concrete_cex_search
                 call than it did for check_validity's fixed 3x. *)
              let extra_ground_instances_cached =
                let scratch = Solver.mk_solver ctx None in
                List.iter (add_ground_adt_instances scratch) extra_assertions;
                Solver.get_assertions scratch
              in
              (* Was `List.find_map (fun combo -> ...) combos` -- but
                 find_map does NOT short-circuit on a `None` result, only
                 on `Some`, and the deadline-exceeded branch below returns
                 `None` (by design -- it means "no CEX found via this
                 combo", not "stop"). Once cex_stage_deadline_exceeded ()
                 first becomes true it can only ever STAY true (time only
                 moves forward), so every one of the potentially huge
                 number of REMAINING combos was still being visited one
                 by one, each paying real overhead (this loop's own
                 per-combo bookkeeping, and — worse — the `label` string
                 below, which calls Z3.Expr.to_string on every term in
                 the combo) purely to compute a value that then gets
                 discarded. Confirmed as a genuine, severe budget
                 violation, not a hypothetical: orchestrator_tests/heap.ml's
                 `remove` (forall u w, ord_right_heap v u w ==>
                 ord_left_heap h u w) logged "7 ADT groups, 555579
                 combination(s) to try" and produced 532,018 lines of
                 "budget exceeded — stopping early, skipping [...]" in
                 30 seconds before being killed -- against a nominal
                 0.4s verification_budget_seconds, i.e. two full orders
                 of magnitude over budget, entirely from this one
                 iterate-and-discard loop (the `label` computation
                 alone runs unconditionally regardless of the `verbose`
                 flag, since OCaml evaluates a let-bound value eagerly
                 whether or not anything downstream ends up using it —
                 the same "log's own arguments get built even when
                 log is a no-op" bug class this file's own history
                 already documents fixing once for a DIFFERENT call
                 site, Solver.to_string in check_validity's cheap tier).
                 Fixed with a genuine early-exit recursive search
                 instead: the deadline check happens BEFORE `label` is
                 ever computed, and finding the deadline exceeded ends
                 the WHOLE search immediately (returning None once, not
                 once per remaining combo) rather than degrading into an
                 O(remaining combos) scan that does nothing useful. *)
              let rec search_combos = function
                | [] -> None
                | combo :: rest ->
                (* Each combo used to get its own fresh 5s Z3 timeout with no
                   limit on how many combos would be tried — a handful of
                   combos landing on Unknown could push a single check well
                   past this project's 5s overall budget on its own. Stop
                   trying new combos once the shared budget (started by
                   whichever entry point kicked off this whole check) is
                   spent, and give whatever's left to the one still running.
                   Uses cex_stage_deadline_exceeded (a small, bounded grace
                   allowance past the plain deadline), not budget_exceeded
                   directly — see its own doc comment: by the time this
                   loop is entered the nominal deadline has frequently
                   already passed (the earlier "prove Valid" stages' real
                   wall-clock cost isn't fully accounted against it), which
                   would otherwise skip every combo — including a single,
                   trivially-cheap ground one — without ever attempting it. *)
                if cex_stage_deadline_exceeded () then begin
                  log "[ConcreteSearch] budget exceeded — stopping combo search entirely (%d/%d combos left untried)\n"
                    (n - !combo_counter) n;
                  profile_log "try_concrete_cex_search: STOPPED at combo #%d/%d (deadline+grace exceeded, wall_now=%.4f)"
                    !combo_counter n (Unix.gettimeofday ());
                  None
                end else
                begin
                  let label = String.concat ", " (List.map (fun (_, term) -> Z3.Expr.to_string term) combo) in
                  incr combo_counter;
                  log "[ConcreteSearch] combo [%s]\n" label;
                  (* Everything from here through the final Solver.check
                     is wrapped in a thunk and run inside a forked child
                     under a HARD wall-clock deadline (run_forked_with_timeout,
                     see its own doc comment) -- NOT just the final check
                     call. Confirmed the slow part can be unfold_impl_calls
                     + Z3.Expr.simplify, both of which run BEFORE
                     Solver.check and have no timeout of their own at all;
                     wrapping only the check call (an earlier version of
                     this fix) left that part completely unbounded. *)
                  let combo_thunk () =
                  let s = Solver.mk_solver ctx None in
                  (* Directly substitute each ADT variable in this combo's
                     equivalence class with its concrete term, EVERYWHERE in
                     not_f — including inside any f__impl(var) subterm, which
                     becomes f__impl(concrete_term) and can then be unfolded. *)
                  let from_vars = ref [] and to_terms = ref [] in
                  List.iter (fun (group, term) ->
                    List.iter (fun (_, z3c) ->
                      from_vars := z3c :: !from_vars;
                      to_terms  := term :: !to_terms
                    ) group
                  ) combo;
                  (* Resolve each determined sub-field (see comment above
                     determined_subfields) to a concrete term too, using
                     this combo's own substitution to first ground its
                     parent — e.g. once "tree" is pinned to
                     "Node(ck1,Leaf,ck2,Leaf)" above, "l"/"n" (dropped
                     from separate enumeration) resolve directly to
                     "Leaf"/"Leaf" here rather than being left as free
                     variables in the per-combo query. Left free, the
                     query still has an unconstrained ADT variable, which
                     is no longer truly ground — and since this per-combo
                     solver explicitly disables smt.mbqi (see its own
                     comment below), an ungrounded query like that simply
                     never resolves, confirmed via data/avl_insert.ml's
                     `depth`: it stayed Unknown even with the
                     verification budget temporarily raised to 20s, ruling
                     out a timing explanation once l/n were merely
                     dropped from enumeration without also being
                     substituted. *)
                  (* directly_determined MUST be substituted in before
                     determined_subfields is resolved below, not after —
                     otherwise a determined_subfields entry whose own
                     "parent" is itself a directly_determined variable
                     (not a combo-concretized one) resolves against the
                     UNSUBSTITUTED bare parent, which has no args at all,
                     so the child is silently left completely
                     unconstrained rather than resolved. Confirmed via
                     cameleer_pairing_heap.ml's `merge_pairs`: hs is
                     directly_determined (hs = heapLCons(h1, _subpat2)),
                     and h1/h2/rest are determined_subfields OF hs/
                     _subpat2 — with the old ordering, resolving h1's
                     "parent" (hs) found hs still a bare, un-substituted
                     constant with zero args, so h1/h2/rest were dropped
                     from enumeration but never actually grounded,
                     leaving them genuinely free in the per-combo query.
                     Z3 (mbqi=false, no constraint tying them to anything
                     real) was then free to pick them arbitrarily,
                     producing a witness with no relationship to the
                     actual recursive structure at all — a spurious SAT/
                     "counterexample". directly_determined's own
                     substitutions don't themselves depend on
                     determined_subfields (they're keyed off adt_vars
                     membership, computed independently), so this
                     reordering is safe: nothing determined_subfields
                     produces is itself an input directly_determined
                     needs. *)
                  List.iter (fun (var_side, expr_side) ->
                    from_vars := var_side :: !from_vars;
                    to_terms  := expr_side :: !to_terms
                  ) directly_determined;
                  List.iter (fun (child, parent, idx) ->
                    (try
                       let parent_concrete =
                         try Z3.Expr.substitute parent !from_vars !to_terms
                         with _ -> parent
                       in
                       let pargs = Z3.Expr.get_args parent_concrete in
                       if List.length pargs > idx then begin
                         from_vars := child :: !from_vars;
                         to_terms  := (List.nth pargs idx) :: !to_terms
                       end
                     with _ -> ())
                  ) determined_subfields;
                  let not_f_substituted =
                    try Z3.Expr.substitute not_f !from_vars !to_terms
                    with _ -> not_f
                  in
                  (* Eliminate any f__impl(constructor-headed-term) subterms
                     introduced by the substitution above (e.g.
                     insertsort__impl(Cons(h,t)) -> insert(h, insertsort__impl(t))
                     -> ... -> insert(h, [])), expressed via already-axiomatized
                     uninterpreted helpers Z3 already handles well. A no-op if
                     not_f contains no __impl calls. *)
                  let not_f_unfolded =
                    unfold_impl_calls ctx not_f_substituted 3 in
                  (* Also keep the equality assertions: harmless (they become
                     term=term after substitution) and a safety net if the
                     substitution above missed an occurrence for any reason. *)
                  let concrete_eqs = ref [] in
                  List.iter (fun (group, term) ->
                    List.iter (fun (_, z3c) ->
                      concrete_eqs := Boolean.mk_eq ctx z3c term :: !concrete_eqs
                    ) group
                  ) combo;
                  let not_f_pinned = Boolean.mk_and ctx (not_f_unfolded :: !concrete_eqs) in
                  let not_f_simplified = Z3.Expr.simplify not_f_pinned None in
                  Solver.add s [not_f_simplified];
                  (* Same reasoning as check_validity_simple's own handling
                     of extra_assertions: only assert strict boolean
                     quantifiers (asserting everything poisons Z3 with
                     non-boolean trigger terms), plus ground ADT instances
                     from both the goal and each extra assertion — see this
                     function's own doc comment for why this is needed at
                     all (a fresh per-combo solver doesn't otherwise know
                     e.g. that make_node's result is never E).
                     Also run them through a strict per-combo relevance
                     filter first — deliberately *not* the shared
                     filter_relevant_axioms (its "no determinable
                     subject" case keeps an axiom unconditionally the
                     moment every one of its non-builtin names is
                     shape-predicate-registered, which is true of
                     is_avl_avl/is_bst_avl/is_heap/witness_all_less_avl/
                     etc. — exactly the noise this needs to drop, so
                     reusing it here had no effect, confirmed by testing).
                     A per-combo query is meant to be a small, cheap,
                     nearly-ground SAT check, and a handful of genuinely
                     irrelevant quantified axioms is enough to keep Z3
                     from ever reaching a real ground-truth answer within
                     budget, timeout aside — confirmed via
                     data/avl_insert.ml's `depth`: with all 13 quantified
                     extra_assertions included unconditionally, the one
                     combo that should trivially find a real, non-spurious
                     counterexample (just unfold height_avl__impl once)
                     came back Unknown; with them dropped entirely it
                     found the CEX instantly. Filtering to only axioms
                     that share a declared name with not_f_simplified
                     (rather than dropping all of them, which would risk
                     reintroducing the missing-definitions spurious-CEX
                     class this function's own doc comment describes,
                     e.g. an axiom pinning down make_node's own shape)
                     keeps that soundness fix intact while removing the
                     pure noise. *)
                  (* Same builtin-op exclusion filter_relevant_axioms uses —
                     without it, "=>"/"and"/"=" etc. trivially "match"
                     between virtually any two formulas and this filter
                     would keep everything, same failure mode as reusing
                     filter_relevant_axioms verbatim did above. *)
                  let builtin_op_names = [
                    "=>"; "and"; "or"; "not"; "="; "distinct"; "ite";
                    "true"; "false";
                    "+"; "-"; "*"; "/"; "<="; "<"; ">="; ">"; "div"; "mod"
                  ] in
                  let real_names ns = List.filter (fun n -> not (List.mem n builtin_op_names)) ns in
                  let goal_names = real_names (collect_decl_names not_f_simplified) in
                  let relevant_extra =
                    List.filter (fun a ->
                      List.exists (fun n -> List.mem n goal_names)
                        (real_names (collect_decl_names a))
                    ) extra_assertions
                  in
                  List.iter (fun a ->
                    let ast = Z3.Expr.ast_of_expr a in
                    (* Second, tighter pass beyond the coarse "shares SOME
                       declared name" filter above: that filter alone still
                       lets through a helper's own definitional axiom whose
                       trigger function is never actually called anywhere
                       in the goal, purely because both mention the same
                       GENERIC record/array accessors (arr_len_int,
                       MkX_fN, ...) that every function touching the same
                       ADT shares regardless of relevance — see
                       single_term_trigger_head_names's own doc comment
                       for the confirmed RingBuffer.peek/push case this
                       was found from. Only applied when the trigger info
                       is actually available (non-empty head-name list);
                       an axiom with no explicit pattern (Z3 auto-picks
                       one Z3-side, invisible here) is left to the
                       existing has_multi_term_trigger check alone rather
                       than guessed at. *)
                    let trigger_heads = single_term_trigger_head_names ast in
                    let trigger_irrelevant =
                      trigger_heads <> [] &&
                      not (List.exists (fun h -> List.mem h goal_names) trigger_heads)
                    in
                    if Z3.AST.is_quantifier ast
                       && not (has_multi_term_trigger ast)
                       && not trigger_irrelevant then
                      Solver.add s [a]
                  ) relevant_extra;
                  add_ground_adt_instances s not_f_simplified;
                  Solver.add s extra_ground_instances_cached;
                  let params = Params.mk_params ctx in
                  (* Z3's own "timeout" param is kept here too (belt and
                     suspenders — cheap, and helps Z3 itself bail out
                     early in the common case where it DOES notice), but
                     the actual enforcement is run_forked_with_timeout's
                     job now, not this param. *)
                  Params.add_int params (Symbol.mk_string ctx "timeout") (time_left_ms_cex_floor ());
                  Params.add_bool params (Symbol.mk_string ctx "smt.mbqi") false;
                  Params.add_bool params (Symbol.mk_string ctx "model") true;
                  Solver.set_parameters s params;
                  match Solver.check s [] with
                  | Solver.SATISFIABLE ->
                      (match Solver.get_model s with
                       | Some m ->
                           let found = extract_model_assignments m in
                           (* Variables substituted away above (directly
                              determined, determined sub-fields) no longer
                              occur in the query, so the model has no entry
                              for them: recover each one's value by applying
                              the same substitution and evaluating it. *)
                           let rec resolve e fuel =
                             let e' = try Z3.Expr.substitute e !from_vars !to_terms with _ -> e in
                             if fuel = 0 || Z3.Expr.equal e' e then e' else resolve e' (fuel - 1)
                           in
                           (* Only constructor/literal/variable terms: evaluating
                              a recursive-function application in the model can
                              take long enough for the forked search to be
                              killed, losing the result (seen on avl_insert). *)
                           let rec ctor_term e =
                             if Z3.Expr.is_numeral e || Z3.Expr.is_const e then true
                             else
                               (try
                                  let name = Z3.Symbol.to_string
                                    (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl e)) in
                                  (Hashtbl.mem Logic.z3_ctor_map name || name = "-")
                                  && List.for_all ctor_term (Z3.Expr.get_args e)
                                with _ -> false)
                           in
                           let recovered = List.filter_map (fun (name, z3c) ->
                             if List.mem_assoc name found then None
                             else
                               let term = resolve z3c 8 in
                               if not (ctor_term term) then None
                               else match Z3.Model.eval m term true with
                                 | Some value -> Some (name, Z3.Expr.to_string value)
                                 | None -> None
                           ) bound_vars in
                           `Sat ("", found @ recovered)
                       | None -> `NoResult)
                  | Solver.UNSATISFIABLE -> `Unsat
                  | Solver.UNKNOWN -> `NoResult
                  in
                  let combo_t_before = Unix.gettimeofday () in
                  let combo_result = run_forked_with_timeout combo_thunk (time_left_ms_cex_floor ()) in
                  profile_log "try_concrete_cex_search: combo #%d/%d took %.4fs (fork timeout was %dms)"
                    !combo_counter n (Unix.gettimeofday () -. combo_t_before) (time_left_ms_cex_floor ());
                  (match combo_result with
                  | `Sat (model_str, assignments) ->
                      log "[ConcreteSearch] SAT — CEX found with [%s]\n" label;
                      Some (V_Invalid (model_str, assignments))
                  | `Unsat ->
                      log "[ConcreteSearch] UNSAT for [%s] — valid for this combo\n" label;
                      search_combos rest
                  | `NoResult ->
                      log "[ConcreteSearch] NORESULT (unknown or hard-timed-out) for [%s]\n" label;
                      search_combos rest)
                end
              in search_combos combos
            with _ ->
              log "[ConcreteSearch] formula traversal failed — skipping\n";
              None)
          end
        end

(* An axiom is "expensive" if it's a quantified bridge/property lemma
   rather than a bare recursive definition — deferred unconditionally to
   a second, fallback tier by check_validity_simple/check_validity below.
   Ported from R2_updated/utils/verifier/solver.ml. History there (kept
   for context): first tried "only defer axioms mentioning a witness_*
   Skolem symbol" (e.g. BST/AVL's all_less/all_greater ordering-violation
   witness bridges), then broadened to "2+ distinct shape predicates in
   one lemma" — both were refuted by direct counter-evidence. A *single*-
   predicate lemma ("len_bst__impl(xs) >= 0", :pattern
   (len_bst__impl(xs))) still caused non-termination purely by sharing a
   define-funs-rec mutually-recursive block with mem_bst/is_bst_bst — a
   minimal Z3 reproduction showed removing just that one lemma (nothing
   else) took a query from a 5s timeout to 8ms. The risk isn't "how many
   predicates does this lemma mention" — it's "is Z3 doing heavy
   recursive unfolding elsewhere in this query, in a group this lemma's
   pattern can also fire on" — not determinable from one lemma in
   isolation. So: defer every quantified bridge/property lemma
   unconditionally. The cheap tier becomes just the raw recursive
   definitions plus the goal — proven to resolve trivial cases like
   "mem_bst(Leaf, u)" in under 10ms with zero lemmas at all — and
   anything that actually needs a lemma falls through to the retry tier
   with the full original set, unchanged from pre-two-tier behavior. *)
let is_expensive_axiom (_ax : Z3.Expr.expr) : bool = true

let check_validity_simple ?(extra_assertions=[]) var_types f =
  start_verification_budget ();
  profile_log "check_validity_simple: ENTRY (time_left_ms=%d, extra_assertions=%d)"
    (time_left_ms ()) (List.length extra_assertions);
  log "[SimpleCheck] entering, time_left_ms=%d\n" (time_left_ms ());
  (* Ground forall conclusion so Z3 sees a free witness, not a quantifier.
     E-matching on mem_tree t u_gw then reliably triggers bridge lemmas. *)
  let (var_types, f) = ground_spec_forall var_types f in
  let simple_solver = Solver.mk_solver ctx None in
  log "[SimpleCheck] axiom_registry size=%d\n" (List.length !axiom_registry);
  let cheap_axioms, witness_axioms =
    List.partition (fun ax -> not (is_expensive_axiom ax)) !axiom_registry in
  log "[SimpleCheck] axiom_registry split: %d cheap, %d deferred\n"
    (List.length cheap_axioms) (List.length witness_axioms);
  Solver.add simple_solver cheap_axioms;

  (* Saved for the concrete CEX search phase that runs on UNKNOWN *)
  let saved_bound_vars = ref [] in
  let saved_not_f      = ref None in

  let primary_result =
    try
      log "[SimpleCheck] var_types: [%s]\n"
        (String.concat "; " (List.map (fun (n,bt) ->
           Printf.sprintf "%s:%s" n (Ast.string_of_basetype bt)) var_types));

      let bound_vars = List.filter_map (fun (name, bt) ->
            if String.contains name ':' then None
            else begin
              let sort    = Logic.type_to_sort ctx bt in
              log "[SimpleCheck] mk_fresh_const %s : %s\n" name (Z3.Sort.to_string sort);
              let fresh_c = Expr.mk_const_s ctx name sort in
              let z3_raw  = Z3.Symbol.to_string
                (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl fresh_c)) in
              Hashtbl.replace last_const_reverse_map z3_raw name;
              Hashtbl.replace last_const_expected_sort z3_raw sort;
              Some (name, fresh_c)
            end
          ) var_types in
      saved_bound_vars := bound_vars;

      (* RESTORED: This defensive copy is necessary. Do not remove it.
         It protects saved_bound_vars from being altered by the translation layer. *)
      let subst_map = List.map (fun (name, expr) -> (name, expr)) bound_vars in

      log "[SimpleCheck] formula_to_z3_with_subst on: %s\n" (Logic.string_of_formula f);
      let z3_expr = Logic.formula_to_z3_with_subst ctx subst_map f in
      let z3_expr = strip_patterns z3_expr in
      let not_f = Boolean.mk_not ctx z3_expr in
      saved_not_f := Some not_f;

      log "[SimpleCheck] not_f top-level: %s\n"
        (Z3.Expr.to_string not_f |> (fun s -> if String.length s > 200 then String.sub s 0 200 ^ "..." else s));

      let params = Params.mk_params ctx in
      (* Capped to a fraction of whatever's actually left, not of the
         total budget — this is check_validity_simple's own "try to
         prove Valid" attempt; try_concrete_cex_search (its fallback
         below, on Unknown) is the actual CEX-finding mechanism and
         needs a real slice of whatever's left, not to have it all
         consumed here first. Originally capped via
         time_left_ms_reserving (a fraction of the TOTAL budget) — but
         by the time a query has already gone through several branch-
         level check_validity calls (e.g. one per match arm of a
         self-recursive proof), time_left_ms() can already be well
         below that fraction-of-total cap, in which case the cap is
         irrelevant and this stage is free to consume the ENTIRE
         remainder on its own, leaving nothing for retry or
         ConcreteSearch below regardless of how they're themselves
         capped. Confirmed live via data/cameleer_mergesort.ml's
         `merge` (`sorted_list v`): only 93ms of the 300ms total
         budget was left by the time this function was even entered
         (consumed by ~15 preceding, individually-successful
         check_validity calls for merge_aux's own branch structure),
         and this stage alone — capped at min(93ms, 150ms) = 93ms —
         used effectively all of it. time_left_ms_frac_of_remaining
         instead scales with whatever's left at the moment this
         actually runs, so it can never consume the whole remainder by
         itself no matter how much (or little) preceding work already
         happened.
         Rebalanced 0.5 -> 0.35 (RL-pipeline reliability fix): four
         "prove Valid" stages are stacked before try_concrete_cex_search
         ever runs (check_validity's own primary+retry, then this
         primary+retry) — at 0.5 each, the CEX-search stage was left
         with only ~9% of the total budget in the worst case (all four
         stages using their full cap without concluding), which is
         exactly the RL-search-relevant case: most candidate specs are
         false, and a false candidate whose falsity isn't obvious enough
         for mbqi=true to find fast is precisely the case that needs a
         real slice for the ground/concrete search below. At 0.35 each,
         the same worst case leaves ~23% for the CEX-search stage —
         confirmed via full regression sweep this doesn't cost any
         previously-Valid result (see the sibling edits at the other
         three call sites for the full rationale, kept together). *)
      Params.add_int   params (Symbol.mk_string ctx "timeout") (time_left_ms_frac_of_remaining 0.35);
      Params.add_bool  params (Symbol.mk_string ctx "mbqi") true;
      Params.add_float params (Symbol.mk_string ctx "qi.eager_threshold") 10000.0;
      Solver.set_parameters simple_solver params;

      let rec add_ground_ge expr =
        (try
          let fd    = Z3.Expr.get_func_decl expr in
          let fname = Z3.Symbol.to_string (Z3.FuncDecl.get_name fd) in
          (match Hashtbl.find_opt ge_axiom_idx fname with
           | Some last_idx ->
               let sub = Z3.Expr.get_args expr in
               if last_idx < List.length sub then
                 Solver.add simple_solver
                   [Arithmetic.mk_ge ctx expr (List.nth sub last_idx)]
           | None -> ())
        with _ -> ());
        (try List.iter add_ground_ge (Z3.Expr.get_args expr) with _ -> ())
      in
      add_ground_ge not_f;

      (* Ground terms are extracted and handled here... *)
      add_ground_adt_instances simple_solver not_f;
      List.iter (add_ground_adt_instances simple_solver) extra_assertions;

      (* RESTORED: Only assert strict boolean quantifiers.
         Asserting everything poisons Z3 with non-boolean trigger terms. *)
      let quantified_extra =
        List.filter (fun a -> Z3.AST.is_quantifier (Z3.Expr.ast_of_expr a))
          extra_assertions in
      (* extra_assertions is a snapshot of the PERSISTENT solver's own
         assertions (Solver.get_solver_assertions_cached), which includes
         every shape-bridge lemma ever Z3.Solver.add-ed at ADT-registration
         time — the same content axiom_registry tracks, added there too.
         Deferring it here as well closes that second channel; see
         is_expensive_axiom's comment. *)
      let cheap_extra, witness_extra =
        List.partition (fun ax -> not (is_expensive_axiom ax)) quantified_extra in
      List.iter (fun a -> Solver.add simple_solver [a]) cheap_extra;

      log "[SimpleCheck] extra_assertions total=%d quantified=%d (%d cheap, %d deferred)\n"
        (List.length extra_assertions) (List.length quantified_extra)
        (List.length cheap_extra) (List.length witness_extra);

      Solver.add simple_solver [not_f];
      log "[SimpleCheck] calling Z3 check\n";

      (* Same fix as check_validity's own cheap tier (see its comment):
         is_expensive_axiom is unconditionally true, so cheap_axioms is
         always [] — whenever there's anything to escalate to, this cheap
         tier runs with zero axioms/extra_assertions and empirically burns
         its whole timeout cap (up to 50% of whatever's left) doing
         unguided quantifier instantiation instead of failing fast, before
         falling through to the exact same retry tier anyway. Skipping it
         when there's nothing cheap for it to have added is a pure,
         provably-safe latency win — the retry tier below is a strict
         superset of what this call could ever prove. *)
      let skip_cheap = cheap_axioms = [] && (witness_axioms <> [] || witness_extra <> []) in
      profile_log "check_validity_simple: before primary Solver.check (skip_cheap=%b)" skip_cheap;
      let cheap_result = if skip_cheap then Solver.UNKNOWN else Solver.check simple_solver [] in
      profile_log "check_validity_simple: after primary Solver.check -> %s"
        (match cheap_result with Solver.UNSATISFIABLE -> "UNSAT" | Solver.SATISFIABLE -> "SAT" | Solver.UNKNOWN -> "UNKNOWN");
      (match cheap_result with
      | Solver.UNSATISFIABLE ->
          (* Sound to trust directly and immediately, no escalation needed:
             UNSAT is monotonic under adding MORE axioms/constraints to an
             already-unsatisfiable conjunction — it can only stay
             unsatisfiable. (SAT is NOT monotonic the same way: a cheap-tier
             SAT can be spurious, a "counterexample" that only exists
             because a deferred axiom, if present, would have ruled it
             out — confirmed via direct A/B testing on data/treap.ml,
             data/cameleer_leftist_heap.ml: both regressed from a genuine
             Valid to a spurious Invalid when a first design of this
             two-tier split accepted cheap-tier SAT immediately instead of
             escalating it too. So both SAT and UNKNOWN from the cheap tier
             fall through to the same full-axiom-set escalation below —
             the exact same check the pre-two-tier code always ran — and
             only its verdict is trusted.) *)
          log "[SimpleCheck] result=UNSAT (valid)\n"; V_Valid
      | _ ->
          log "[SimpleCheck] cheap tier result=%s — not safe to trust alone, escalating\n"
            (match cheap_result with Solver.SATISFIABLE -> "SAT" | _ -> "UNKNOWN");
          if witness_axioms = [] && witness_extra = [] then begin
            (* Nothing was deferred — the cheap tier WAS the full check,
               its result (whatever it is) is the final answer. *)
            match cheap_result with
            | Solver.SATISFIABLE ->
                begin match Solver.get_model simple_solver with
                | Some model ->
                    log "[SimpleCheck] result=SAT — CEX:\n%s\n" (Model.to_string model);
                    V_Invalid (Model.to_string model, extract_model_assignments model)
                | None -> V_Invalid ("No model", [])
                end
            | _ -> log "[SimpleCheck] result=UNKNOWN\n"; V_Unknown
          end else begin
            log "[SimpleCheck] retrying with %d deferred axiom(s) + %d deferred extra_assertion(s) added, on a FRESH solver\n"
              (List.length witness_axioms) (List.length witness_extra);
            (* Fresh solver, not simple_solver reused incrementally — ported
               from R2_updated/utils/verifier/solver.ml: confirmed via a
               ~/Testing comparison that incremental re-check-after-failure
               (assert cheap axioms, check, fails, THEN add the rest and
               check again on the SAME solver object) can behave far worse
               than a single one-shot solve with the full axiom set present
               from the start. Rebuild the full assertion set from scratch
               here rather than layering onto what's already there. *)
            let retry_solver = Solver.mk_solver ctx None in
            Solver.add retry_solver cheap_axioms;
            (* Unlike check_validity's own retry, check_validity_simple
               never relevance-filtered witness_axioms/witness_extra at
               all — every deferred axiom/extra_assertion in the whole
               program got included unconditionally, regardless of
               whether not_f shares any subject with it. This mattered:
               a genuinely irrelevant but structurally-innocuous-looking
               lemma like "len_heap__impl(xs) >= 0" (a property over an
               UNBOUNDED recursive structure, provable only by real
               induction — confirmed elsewhere this session that Z3's
               E-matching/MBQI can time out on such a lemma in complete
               isolation, with nothing else present) was enough on its
               own to turn a trivially-ground fact
               (mem_heap(Empty,0)=false) into Unknown, even after
               unrelated co-detected shape families were already
               excluded — confirmed via data/heap_extract_last_val.ml.
               filter_relevant_axioms already exists and is used by
               check_validity's own retry for exactly this reason; apply
               it here too. *)
            profile_log "check_validity_simple: before filter_relevant_axioms on witness sets (%d/%d)"
              (List.length witness_axioms) (List.length witness_extra);
            let witness_axioms = filter_relevant_axioms not_f witness_axioms in
            let witness_extra = filter_relevant_axioms not_f witness_extra in
            profile_log "check_validity_simple: after relevance filter (%d/%d kept)"
              (List.length witness_axioms) (List.length witness_extra);
            log "[SimpleCheck] after relevance filter: %d witness axiom(s) + %d witness extra_assertion(s) actually added\n"
              (List.length witness_axioms) (List.length witness_extra);
            Solver.add retry_solver witness_axioms;
            Solver.add retry_solver cheap_extra;
            List.iter (fun a -> Solver.add retry_solver [a]) witness_extra;
            Solver.add retry_solver [not_f];
            let retry_params = Params.mk_params ctx in
            (* Fraction of what's actually left, not a fresh 0.5 of the
               total budget — see time_left_ms_frac_of_remaining's own
               comment. The primary attempt just above already claimed up
               to 0.5 of the total; reusing time_left_ms_reserving 0.5
               here let the two stages together consume the entire
               budget on a hard query where both time out without
               concluding, leaving try_concrete_cex_search below with
               nothing — confirmed live via data/cameleer_mergesort.ml's
               `merge` (`sorted_list v`): every one of its 81 concrete
               combinations was skipped as "budget exceeded" before a
               single one was tried.
               Rebalanced 0.5 -> 0.35, same RL-pipeline reliability fix
               as this function's own primary attempt above — see that
               comment for the full rationale. *)
            Params.add_int   retry_params (Symbol.mk_string ctx "timeout") (time_left_ms_frac_of_remaining 0.35);
            Params.add_bool  retry_params (Symbol.mk_string ctx "mbqi") true;
            Params.add_float retry_params (Symbol.mk_string ctx "qi.eager_threshold") 10000.0;
            Solver.set_parameters retry_solver retry_params;
            profile_log "check_validity_simple: before retry Solver.check (timeout_ms=%d)"
              (time_left_ms_frac_of_remaining 0.35);
            let rr = check_hard_deadline retry_solver (time_left_ms_frac_of_remaining 0.35) in
            profile_log "check_validity_simple: after retry Solver.check -> %s"
              (match rr with Solver.UNSATISFIABLE -> "UNSAT" | Solver.SATISFIABLE -> "SAT" | Solver.UNKNOWN -> "UNKNOWN");
            match rr with
            | Solver.UNSATISFIABLE ->
                log "[SimpleCheck] retry result=UNSAT (valid)\n"; V_Valid
            | Solver.SATISFIABLE ->
                begin match Solver.get_model retry_solver with
                | Some model ->
                    log "[SimpleCheck] retry result=SAT — CEX:\n%s\n" (Model.to_string model);
                    V_Invalid (Model.to_string model, extract_model_assignments model)
                | None -> V_Invalid ("No model", [])
                end
            | Solver.UNKNOWN ->
                log "[SimpleCheck] retry result=UNKNOWN\n"; V_Unknown
          end)
    with e ->
      log "[Solver] Simple check error: %s\n%s\n"
        (Printexc.to_string e)
        (Printexc.get_backtrace ());
      V_Unknown
  in

  (* Phase 2: if UNKNOWN, try concretising free ADT vars to find a CEX *)
  profile_log "check_validity_simple: primary_result -> %s"
    (match primary_result with V_Valid -> "Valid" | V_Invalid _ -> "Invalid" | V_Unknown -> "Unknown");
  match primary_result with
  | V_Unknown ->
      log "[SimpleCheck] primary UNKNOWN — starting concrete CEX search\n";
      (match !saved_not_f with
       | None -> V_Unknown
       | Some not_f ->
           profile_log "check_validity_simple: before try_concrete_cex_search (time_left_ms=%d)" (time_left_ms ());
           let r = try_concrete_cex_search ~extra_assertions !saved_bound_vars not_f in
           profile_log "check_validity_simple: after try_concrete_cex_search -> %s"
             (match r with Some _ -> "found" | None -> "exhausted/unknown");
           (match r with
            | Some result ->
                log "[SimpleCheck] concrete search succeeded\n"; result
            | None ->
                log "[SimpleCheck] concrete search exhausted — truly Unknown\n";
                V_Unknown))
  | other -> other

(* check_validity_for_sub_spec: like check_validity_simple but wraps all
   free variables as universally-quantified bound variables rather than
   declaring them as free constants. This avoids sort conflicts when the
   same variable name was previously declared with a different sort in the
   shared Z3 context during the main verify run. *)
let check_validity_for_sub_spec var_types f =
  profile_log "check_validity_for_sub_spec: ENTRY";
  let simple_solver = Solver.mk_solver ctx None in
  Solver.add simple_solver !axiom_registry;
  let result =
    try
      (* Build Z3 bound variables for each entry in var_types *)
      log "[SubSpec] Building subst_map with %d entries\n" (List.length var_types);
      let bound_vars = List.filter_map (fun (name, bt) ->
        let sort = Logic.type_to_sort ctx bt in
        (* Skip names that are function return types (contain "::") *)
        if String.contains name ':' then None
        else Some (name, Expr.mk_const_s ctx (name ^ "__bv") sort)
      ) var_types in
      (* Build a substitution: FVar name -> bound_expr *)
      let subst_map = List.map (fun (name, expr) -> (name, expr)) bound_vars in
      log "[SubSpec] Calling formula_to_z3_with_subst\n";
      (* Convert formula to Z3 with substitution instead of free constants *)
      let z3_body = Logic.formula_to_z3_with_subst ctx subst_map f in
      log "[SubSpec] formula_to_z3_with_subst succeeded\n";
      let z3_body = strip_patterns z3_body in
      (* Wrap in ∃ (negation of ∀ is ∃): we check ¬(∀ vars. formula)
         = ∃ vars. ¬formula — so add ¬formula with free bv vars *)
      let not_body = Boolean.mk_not ctx z3_body in
      let params = Params.mk_params ctx in
      (* Shares the budget started by whichever check_validity*/verify call
         is checking this sub-spec as one of possibly several — doesn't
         reset it, so N sub-specs of the same overall ensures clause can't
         each claim their own fresh 5s. *)
      Params.add_int   params (Symbol.mk_string ctx "timeout") (time_left_ms ());
      Params.add_bool  params (Symbol.mk_string ctx "mbqi") true;
      Params.add_float params (Symbol.mk_string ctx "qi.eager_threshold") 10000.0;
      Params.add_int params (Symbol.mk_string ctx "smt.qi.max_instances") 2000;
      Solver.set_parameters simple_solver params;
      Solver.add simple_solver [not_body];
      match check_hard_deadline simple_solver (time_left_ms ()) with
      | Solver.UNSATISFIABLE -> V_Valid
      | Solver.SATISFIABLE   -> V_Unknown  (* can't extract meaningful CEX *)
      | Solver.UNKNOWN       -> V_Unknown
    with e ->
      log "[Solver] Sub-spec check error: %s\n" (Printexc.to_string e);
      V_Unknown
  in
  result

(* One bounded attempt to prove f valid: true only on UNSAT. No fallback
   stages and no counterexample search, so a failed attempt costs at most
   its timeout. mbqi is off: E-matching UNSAT is a sound answer, while
   mbqi=true has produced false UNSATs here (see check_validity's recheck). *)
let prove_quick var_types f =
  start_verification_budget ();
  try
    let s = Solver.mk_solver ctx None in
    let bound_vars = List.filter_map (fun (name, bt) ->
      if String.contains name ':' then None
      else Some (name, Expr.mk_fresh_const ctx ("qv_" ^ name) (Logic.type_to_sort ctx bt))
    ) var_types in
    let z3_expr = strip_patterns (Logic.formula_to_z3_with_subst ctx bound_vars f) in
    let not_f = Boolean.mk_not ctx z3_expr in
    Solver.add s (filter_relevant_axioms not_f !axiom_registry);
    add_ground_adt_instances s not_f;
    Solver.add s [not_f];
    (* A quick pre-pass: when it works it takes a few ms. A failed attempt
       must not eat the budget the full query needs, so cap it at 20 ms. *)
    let timeout_ms = min 20 (time_left_ms_frac_of_remaining 0.25) in
    let p = Params.mk_params ctx in
    Params.add_int p (Symbol.mk_string ctx "timeout") timeout_ms;
    Params.add_bool p (Symbol.mk_string ctx "smt.mbqi") false;
    Solver.set_parameters s p;
    check_hard_deadline s timeout_ms = Solver.UNSATISFIABLE
  with _ -> false

let check_validity ?(use_fallback=true) var_types f =
  start_verification_budget ();
  profile_log "check_validity: ENTRY";
  let result =
    try
    (* Use a fresh solver per call, loading only the pattern-free axiom_registry.
       The persistent solver has pattern-bearing quantified axioms which force Z3
       into MBQI mode even for purely arithmetic queries, causing unknown on simple
       programs.  The pattern-free versions in axiom_registry are sufficient for
       correctness while keeping Z3 in the fast QF_LIA strategy when possible.
       Ground instances are added to this fresh solver too. *)
    Hashtbl.clear last_const_reverse_map;
    Hashtbl.clear last_const_expected_sort;
    let fresh_solver = Solver.mk_solver ctx None in

    (* "qv_" prefix on the Z3-side base name (query variable): defense in
       depth against Z3-internal symbols colliding with a program
       variable's own name — every function's @@ensures uses "v" as its
       return-value convention name, a very generic string. Confirmed
       this prefix ALONE is not sufficient, though: a single model for
       data/zip.ml's mem_pair_pair_int_int_list check still contained
       TWO distinct const decls both printing as "qv_v!30" (same prefix,
       same suffix) — one correctly pair_int_int_list-sorted with the
       real answer, one Bool-sorted with value "true" — even with this
       renaming in place, and traced away every plausible OCaml-side
       source (var_types has no duplicate "v" entry, check_validity_simple
       never runs for this query, no included axiom's own bound variable
       is "v"/"qv_v"). Root cause not fully pinned down, but the actual
       fix is below regardless: last_const_expected_sort records the
       sort WE asked Z3 to create this symbol with, and
       extract_model_assignments drops any model entry whose real sort
       doesn't match — which resolves the observed bug correctly by
       construction no matter which of the two same-named decls this
       collision's true origin turns out to be. *)
    let bound_vars = List.filter_map (fun (name, bt) ->
        if String.contains name ':' then None
        else
          let sort    = Logic.type_to_sort ctx bt in
          let fresh_c = Expr.mk_fresh_const ctx ("qv_" ^ name) sort in
          let z3_raw  = Z3.Symbol.to_string
            (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl fresh_c)) in
          Hashtbl.replace last_const_reverse_map z3_raw name;
          Hashtbl.replace last_const_expected_sort z3_raw sort;
          Some (name, fresh_c)
      ) var_types in
      let subst_map = List.map (fun (name, expr) -> (name, expr)) bound_vars in
      let z3_expr = Logic.formula_to_z3_with_subst ctx subst_map f in
      let z3_expr = strip_patterns z3_expr in
      let not_f = Boolean.mk_not ctx z3_expr in

      (* Only load axioms whose subject helper actually appears in not_f —
         see filter_relevant_axioms for why this matters (irrelevant
         helper-spec axioms can cause spurious UNSAT via define-funs-rec
         over mutually-recursive datatypes, even with mbqi=false). *)
      profile_log "check_validity: before filter_relevant_axioms (registry size=%d)"
        (List.length !axiom_registry);
      let relevant_axioms = filter_relevant_axioms not_f !axiom_registry in
      let n_total = List.length !axiom_registry in
      let n_kept  = List.length relevant_axioms in
      profile_log "check_validity: after filter_relevant_axioms (kept %d/%d)" n_kept n_total;
      if n_kept < n_total then
        log "[Solver] Filtered axiom_registry: kept %d/%d axioms relevant to this query\n"
          n_kept n_total;
      (* Two-tier load, same principle and same is_expensive_axiom test as
         check_validity_simple above: this is the FIRST attempt tried for
         every query (check_validity_simple only runs as its fallback), so
         if this stage burns its whole time slice stuck on a matching
         loop, check_validity_simple's own two-tier split barely helps —
         it inherits whatever tiny fraction of the total budget is left
         over. Ported from R2_updated/utils/verifier/solver.ml. *)
      let cheap_relevant, expensive_relevant =
        List.partition (fun ax -> not (is_expensive_axiom ax)) relevant_axioms in
      Solver.add fresh_solver cheap_relevant;

      let mk_primary_params () =
        let p = Params.mk_params ctx in
        (* Capped to a minority fraction of the total budget, not however
           much happens to be left — this is the general "try to prove
           Valid" attempt, and if it were handed the whole window and
           didn't conclude, the CEX-searching fallback stages below would
           have nothing left to work with, turning a genuinely invalid
           property into Unknown instead of Invalid+CEX. See
           time_left_ms_reserving.
           Rebalanced 0.3 -> 0.15 (RL-pipeline reliability fix): this is
           the FIRST of four stacked "prove Valid" stages before
           try_concrete_cex_search ever runs (this primary+retry, then
           check_validity_simple's own primary+retry) — at the original
           0.3/0.5/0.5/0.5 split, the CEX-search stage was left with only
           ~9% of the total budget in the worst case (every stage using
           its full cap without concluding). Confirmed live: a genuinely
           false, trivially-refutable candidate (`v = t` for an
           unannotated-`max` AVL `insert`) reached try_concrete_cex_search
           with time_left_ms already floored to 5ms — nowhere near enough
           to attempt even its one, ground, near-instant-once-tried
           combination, so a false property an RL search generates came
           back Unknown instead of Invalid+CEX purely from this
           allocation, not from any genuine solving difficulty. At
           0.15/0.35/0.35/0.35 (this stage + the sibling edits at the
           other three call sites, kept together), the same worst case
           leaves ~23% for the CEX-search stage instead. Full regression
           sweep (9-function suite + the broader project suite) confirmed
           this doesn't cost any previously-Valid result — the stages
           being shrunk are the ones that, when hard enough to need their
           full cap, usually don't conclude anyway regardless of the
           cap's exact size; giving up on them a bit sooner mainly
           reallocates wasted time, not productive time. *)
        Params.add_int p (Symbol.mk_string ctx "timeout") (time_left_ms_reserving 0.15);
        Params.add_bool p (Symbol.mk_string ctx "mbqi") true;
        Params.add_float p (Symbol.mk_string ctx "qi.eager_threshold") 1000.0;
        p
      in
      (* The retry tier must NOT reuse mk_primary_params's own
         time_left_ms_reserving cap unchanged — that caps against the
         TOTAL budget, the same fraction the primary tier already claimed,
         so a hard query where both tiers use their full allotted timeout
         without concluding can consume up to 2x that fraction of the
         total budget here alone, before check_validity_simple's own
         primary+retry (below) even start. Capping the retry tier to a
         fraction of whatever's actually left (not a fresh fraction of
         the total) keeps each successive "try to prove Valid" stage a
         minority of what remains, so a positive amount always survives
         for the eventual CEX-searching fallback — see
         time_left_ms_frac_of_remaining. Rebalanced 0.5 -> 0.35, same
         RL-pipeline reliability fix as mk_primary_params above. *)
      let mk_retry_params () =
        let p = Params.mk_params ctx in
        Params.add_int p (Symbol.mk_string ctx "timeout") (time_left_ms_frac_of_remaining 0.35);
        Params.add_bool p (Symbol.mk_string ctx "mbqi") true;
        Params.add_float p (Symbol.mk_string ctx "qi.eager_threshold") 1000.0;
        p
      in
      Solver.set_parameters fresh_solver (mk_primary_params ());

      (* add_ground_adt_instances walks not_f's own AST (a real, non-trivial
         cost -- see its own comment: this exact traversal was once the
         cause of splay's 30-100s+ hangs before being memoized WITHIN one
         call). check_validity calls it up to THREE times per invocation
         with the IDENTICAL not_f -- here, again for retry_solver's own
         escalation below, and again for recheck_solver's mbqi=false
         double-check -- none of which change what gets asserted (same
         not_f every time), just repeat the same DAG walk + shape-predicate
         lookups from scratch. Confirmed via a direct verbose trace on
         data/avl_insert.ml's `insert` (21 internal sub-branch checks, most
         individually cheap) that this 3x-per-branch redundancy is a real,
         measurable contributor to the process-wide budget being exhausted
         before the LAST branch's own check ever runs. Capturing the
         assertions this FIRST call actually added (via a before/after
         snapshot) and replaying that SAME list into retry_solver/
         recheck_solver below — instead of recomputing it — asserts the
         exact same formulas, just once instead of three times. Pure
         performance change: get_assertions returns what's ACTUALLY in
         fresh_solver's own state after the real call runs, so this can
         never diverge from what the unmemoized 3x-call version would have
         asserted. *)
      profile_log "check_validity: before add_ground_adt_instances (cheap=%d expensive=%d)"
        (List.length cheap_relevant) (List.length expensive_relevant);
      let ground_instances_n_before = Solver.get_num_assertions fresh_solver in
      add_ground_adt_instances fresh_solver not_f;
      profile_log "check_validity: after add_ground_adt_instances";
      let ground_instances_cached =
        let all = Solver.get_assertions fresh_solver in
        let rec drop n lst =
          if n <= 0 then lst
          else match lst with [] -> [] | _ :: tl -> drop (n - 1) tl
        in
        drop ground_instances_n_before all
      in
      Solver.add fresh_solver [not_f];

      (* `log` itself only *prints* when `verbose`, but its %s argument is
         a plain OCaml expression — Solver.to_string fresh_solver dumps
         the entire assertion set (every declare-datatypes + axiom +
         not_f) as a string, and OCaml evaluates that eagerly before log
         ever gets to decide whether to print it. Confirmed via profiling
         data/splay_delete.ml's `splay` (~80 check_validity calls for one
         clause): this one call built ~100-250KB strings on every single
         invocation regardless of verbose, pure wasted CPU in the normal
         (non-verbose) path. Guarding the whole call site skips the
         to_string entirely when not verbose. *)
      if verbose then
        log "[Solver] Current assertions (cheap tier, %d/%d relevant axioms deferred): %s\n"
          (List.length expensive_relevant) (List.length relevant_axioms)
          (Solver.to_string fresh_solver);

      (* Tracks whichever solver object actually produced
         primary_check_result — the initial cheap-tier fresh_solver, or
         the escalated retry_solver — so the SATISFIABLE branch below
         extracts the model from the right place. Defaults to
         fresh_solver; reassigned only if escalation happens. *)
      let result_solver = ref fresh_solver in
      (* is_expensive_axiom is unconditionally `true` (see its own comment
         above), so cheap_relevant is ALWAYS []. Whenever expensive_relevant
         is non-empty, the escalation guard below fires unconditionally too
         — cheap tier's own `Solver.check fresh_solver []` call is therefore
         run with ZERO axioms every single time it matters, and it is not
         merely useless there, it is actively harmful: it's capped at
         time_left_ms_reserving 0.3 (up to 30% of the whole per-process
         budget) and, empirically (profiled via data/cameleer_set.ml's
         `remove`), it doesn't fail fast — Z3 spends the entire cap doing
         real quantifier-instantiation/define-funs-rec unfolding work with
         no lemmas to guide it, then times out UNKNOWN, only THEN falling
         through to the retry tier — which, once it actually has the
         relevant axioms as E-matching triggers, resolves the very same
         query in single-digit milliseconds (confirmed: 120.4ms wasted
         cheap-tier timeout followed by an 8.4ms retry-tier UNSAT, repeated
         across all three of `remove`'s slow branches). Skipping the
         zero-axiom attempt entirely and going straight to the retry tier
         can only ever help: the retry solver is a strict superset of what
         the cheap tier could ever prove (same ground instances, same
         not_f, plus every axiom cheap tier lacked), so nothing provable by
         the skipped call is lost, only the doomed attempt itself. *)
      let skip_cheap_tier = cheap_relevant = [] && expensive_relevant <> [] in
      profile_log "check_validity: before primary Solver.check (skip_cheap_tier=%b)" skip_cheap_tier;
      let primary_check_result =
        match (if skip_cheap_tier then Solver.UNKNOWN else Solver.check fresh_solver []) with
        (* Only UNSAT is safe to trust straight from the cheap tier — it's
           monotonic under adding MORE axioms to an already-unsatisfiable
           conjunction, so it can only stay UNSAT. SAT is NOT: a cheap-tier
           "counterexample" can be spurious, existing only because a
           deferred axiom would have ruled it out — confirmed via direct
           A/B testing (data/treap.ml, data/cameleer_leftist_heap.ml both
           regressed from a genuine Valid to a spurious Invalid when an
           earlier version of this trusted cheap-tier SAT immediately). So
           escalate on SAT exactly the same as on UNKNOWN — both fall
           through to the full-axiom-set check, the same one the
           pre-two-tier code always ran, and only ITS verdict is trusted. *)
        | (Solver.UNKNOWN | Solver.SATISFIABLE) when expensive_relevant <> [] ->
            profile_log "check_validity: primary cheap-tier result not UNSAT -- escalating to retry tier";
            log "[Solver] cheap tier result not UNSAT — retrying with %d deferred expensive axiom(s), on a FRESH solver\n"
              (List.length expensive_relevant);
            (* Fresh solver, not fresh_solver reused incrementally — ported
               from R2_updated/utils/verifier/solver.ml: confirmed via a
               ~/Testing comparison that incremental re-check-after-failure
               can behave far worse than a one-shot solve with the complete
               axiom set present from the start (this is what caused
               data/bin_heap_merge.ml's `merge` to hang rather than
               resolve to Unknown quickly, before this fix). Rebuild from
               scratch rather than layering onto the already-checked
               solver. *)
            let retry_solver = Solver.mk_solver ctx None in
            Solver.add retry_solver cheap_relevant;
            Solver.add retry_solver expensive_relevant;
            Solver.set_parameters retry_solver (mk_retry_params ());
            (* Reuse fresh_solver's own already-computed ground instances
               (see ground_instances_cached's own comment above) instead of
               re-walking not_f's AST from scratch a second time. *)
            Solver.add retry_solver ground_instances_cached;
            Solver.add retry_solver [not_f];
            result_solver := retry_solver;
            if verbose then
              log "[Solver] Current assertions (RETRY tier, %d expensive axiom(s) added): %s\n"
                (List.length expensive_relevant) (Solver.to_string retry_solver);
            let retry_timeout_ms = time_left_ms_frac_of_remaining 0.35 in
            profile_log "check_validity: before retry Solver.check (timeout_ms=%d)"
              retry_timeout_ms;
            let r = check_hard_deadline retry_solver retry_timeout_ms in
            profile_log "check_validity: after retry Solver.check -> %s"
              (match r with Solver.UNSATISFIABLE -> "UNSAT" | Solver.SATISFIABLE -> "SAT" | Solver.UNKNOWN -> "UNKNOWN");
            r
        | other -> other
      in
      profile_log "check_validity: primary_check_result determined -> %s"
        (match primary_check_result with Solver.UNSATISFIABLE -> "UNSAT" | Solver.SATISFIABLE -> "SAT" | Solver.UNKNOWN -> "UNKNOWN");

      match primary_check_result with
      | Solver.UNSATISFIABLE ->
          (* Double-check: mbqi=true can return a false UNSAT when the
             conclusion contains a `forall u:Int` whose body is defined
             via define-funs-rec over a (mutually) recursive ADT — observed
             for binomial-heap specs like
             `forall u, mem_tree_list v u <=> mem_binheap ts 1`, where the
             primary check claimed `valid` for a query that is genuinely
             SAT (CEX: ts=[Node(0,1,[])], v=[]).
             Re-check the same not_f with mbqi=false (E-matching +
             datatype-constructor reasoning on the auto-generated
             define-funs-rec triggers). If THAT finds a concrete SAT
             model, it's a verifiable ground witness — trust it over the
             mbqi=true UNSAT. If it doesn't, the original V_Valid stands
             (not contradicted). This can only ever turn a (possibly
             wrong) Valid into a correct Invalid, never the reverse, so
             it's a strict soundness improvement regardless of whether it
             catches every such case.

             CONFIRMED STILL NEEDED (2026-07-24): tried removing this
             entirely (unconditional V_Valid on any primary UNSAT) to see
             if it was avoidable overhead. Full regression sweep showed 2
             confirmed regressions, not just timing-budget noise:
             data/cameleer_leftist_heap.ml's `merge` (2nd clause) went
             valid -> unknown, and — the more telling one —
             data/cameleer_mergesort.ml's `merge` reproduced the EXACT
             spurious CEX shape (`merge([1],[0])` claimed to produce the
             wrongly-ordered `[1,0]`) that this file's own CLAUDE.md
             documents as already diagnosed and fixed once before (see
             "Formula debloat" section) — i.e. removing this recheck
             doesn't just cost soundness in the abstract binomial-heap
             scenario the comment above describes, it resurrects a
             previously-fixed, concretely-diagnosed bug. Timing payoff
             from removing it was also small (69-file suite: ~33.0s ->
             ~31.1s, ~6%) — not worth the confirmed regression. Kept as
             unconditional; a *conditional* version (only recheck when
             not_f's shape could plausibly hit the false-UNSAT pattern)
             was considered but not pursued further given the confirmed
             dependency is broader than that one narrow pattern. *)
          log "[Solver] Primary UNSAT (mbqi=true) — running mbqi=false recheck\n";
          (* Attempted 2026-07-24: isolating this recheck into its own fresh
             Z3 context (Z3.Solver.translate into a `mk_context cfg` made
             just for this call) to stop it from perturbing OTHER,
             unrelated check_validity calls sharing the main `ctx` —
             confirmed via direct A/B that this cross-query coupling is
             real (see the long comment this replaced, preserved in git
             history / CLAUDE.md). That fix WORKED correctness-wise, but
             was reverted: `mk_context` itself has real, non-trivial
             overhead that is NOT covered by this call's own "timeout"
             Z3 param (which only bounds time spent inside Solver.check,
             not context construction beforehand) — and since this
             recheck fires unconditionally on every UNSAT, a
             deeply-recursive proof with many sub-checks pays that
             overhead many times over. Confirmed via full regression
             sweep: this codebase's own documented worst case, splay's
             `is_bst` clause (historically 30-150s before the budget
             mechanism — see CLAUDE.md's verification-budget history),
             went pathologically slow again with the isolated-context
             version — the exact class of hang the budget mechanism
             exists to prevent, reintroduced by an unrelated fix. Kept
             on the shared `ctx` as before; the cross-query-coupling
             finding is real and worth revisiting if a cheaper way to
             isolate this shows up (e.g. one dedicated, reused recheck
             context instead of a fresh one per call — untried, since
             Z3.Solver.translate's behavior when the TARGET context
             already has some of the same declarations from a prior
             translate call is unverified and could have its own
             correctness issues, matching this project's own repeated
             lesson that shared Z3 state changes need to be validated
             one at a time, not assumed safe). *)
          let recheck_solver = Solver.mk_solver ctx None in
          Solver.add recheck_solver relevant_axioms;
          let recheck_params = Params.mk_params ctx in
          Params.add_int recheck_params (Symbol.mk_string ctx "timeout") (time_left_ms ());
          Params.add_bool recheck_params (Symbol.mk_string ctx "mbqi") false;
          Solver.set_parameters recheck_solver recheck_params;
          (* Reuse the same cached ground instances as retry_solver above —
             third and last of the redundant add_ground_adt_instances calls
             on this same not_f. *)
          Solver.add recheck_solver ground_instances_cached;
          Solver.add recheck_solver [not_f];
          profile_log "check_validity: before mbqi=false recheck Solver.check (timeout_ms=%d, %d axioms)"
            (time_left_ms ()) (List.length relevant_axioms);
          let recheck_result = check_hard_deadline recheck_solver (time_left_ms ()) in
          profile_log "check_validity: after mbqi=false recheck Solver.check -> %s"
            (match recheck_result with Solver.UNSATISFIABLE -> "UNSAT" | Solver.SATISFIABLE -> "SAT" | Solver.UNKNOWN -> "UNKNOWN");
          (match recheck_result with
           | Solver.SATISFIABLE ->
               (match Solver.get_model recheck_solver with
                | Some model ->
                    log "[Solver] mbqi=true said UNSAT (valid) but mbqi=false found a genuine CEX — overriding to Invalid\n";
                    V_Invalid (Model.to_string model, extract_model_assignments model)
                | None -> V_Valid)
           | Solver.UNSATISFIABLE ->
               log "[Solver] mbqi=false recheck: UNSATISFIABLE (confirms valid)\n";
               (* Attempted 2026-07-25 (twice): an unconditional ground-truth
                  cross-check here via try_concrete_cex_search, to catch a
                  real, confirmed Z3 quantifier-instantiation weakness (a
                  single "membership implies bound" bridge lemma can make
                  Z3 report UNSAT for a query that's genuinely SAT —
                  reproduced in raw Z3 with zero project code involved,
                  see CLAUDE.md). REVERTED both times.

                  First attempt: full-suite sweep showed 35 new spurious
                  `Invalid` results, including for trivially-true
                  properties (e.g. vocal_ringbuffer.ml's make_ring:
                  `Array.length v.data = cap`, with a nonsensical
                  counterexample claiming length 2 when cap=1). Traced
                  that one to a real, general precision bug in
                  try_concrete_cex_search itself — its own return-value
                  ghost variable `v` was being independently, freely
                  concretized even when a hypothesis already pinned it
                  down via "v = Ctor(...)" (v being the target's own
                  result, e.g. directly equal to its non-recursive body's
                  own constructor expression) — fixed separately via
                  `directly_determined` (kept; a real, general
                  improvement to this function's existing, already-
                  accepted use of escalating an Unknown, independent of
                  this cross-check).

                  Second attempt, WITH that fix in place: still 20 new
                  spurious Invalids (down from 35, but not close to
                  zero) — vocal_countingsort.ml's `place`/`counting_sort`
                  (garbage, obviously-fabricated nested array `store`
                  chains with dozens of unrelated indices),
                  data/set_intersection.ml, data/splay_delete.ml, and
                  cameleer_pairing_heap.ml's `merge_pairs` (whose "CEX"
                  literally contained an internal match-compiler artifact
                  name, `__match_fail____fb`, leaking into what's
                  supposed to be a genuine counterexample). This is a
                  different, SEPARATE reliability gap each time — not one
                  bug with one fix, but try_concrete_cex_search having
                  multiple, independent weaknesses across different
                  function shapes (arrays, records, match-compiled
                  patterns). try_concrete_cex_search's own occasional
                  spurious-CEX behavior (already documented elsewhere in
                  this file as "solver-completeness noise") is acceptable
                  when it only ESCALATES an already-Unknown result (wrong
                  either way, but Unknown-vs-spurious-Invalid is a
                  narrower blast radius) — it is NOT acceptable as a
                  blanket override of an already-established Valid on the
                  much more frequently-taken UNSAT path, since a wrong CEX
                  here actively corrupts a previously-correct Valid into
                  an incorrect Invalid for real, already-proven-true
                  facts. The underlying Z3 quantifier-instantiation bug
                  this was meant to fix (see CLAUDE.md) is real and still
                  open. Closing it safely would need a genuinely reliable
                  ground-truth mechanism — not try_concrete_cex_search as
                  it exists today, which would need its remaining
                  reliability gaps found and fixed one at a time (the
                  same way `directly_determined` was), each independently
                  validated against the full suite, before it could be
                  trusted for this higher-stakes use — not attempted
                  further this session given the repeated pattern of
                  finding a new gap each time.

                  Re-tested after fixing one of those gaps for real (see
                  the directly_determined-before-determined_subfields
                  ordering fix a few hundred lines up, in
                  try_concrete_cex_search itself — found via this exact
                  diagnostic on cameleer_pairing_heap.ml's `merge_pairs`):
                  spurious-Invalid count on this same stress test dropped
                  only 20 -> 19. That one fix is real, general, and kept
                  (validated separately, zero regressions with this
                  override off) — but confirms the diagnosis above: this
                  is many independent gaps, not one, and closing them
                  one at a time is the only viable path if this override
                  is ever revisited.

                  A NARROW, SCOPED version of exactly this idea (2026-08-08):
                  not_f_has_free_ord_call gates the same
                  try_concrete_cex_search cross-check to ONLY the specific,
                  confirmed bug shape documented at that function's own
                  definition (an ord_*/cross_* call on a genuinely free ADT
                  constant, needing multi-level recursive unfolding to be
                  satisfied at all) -- excluded by construction from every
                  one of the array/record/match-pattern shapes that caused
                  the two reverted broad attempts above, since none of
                  those queries ever contain this specific call shape. Only
                  a V_Invalid result is trusted (a genuine SAT model,
                  the same "can only ever turn a possibly-wrong Valid into
                  a correct Invalid" property the SAT-branch's own
                  ground-truth check above already relies on) -- V_Unknown
                  or an exhausted search leaves V_Valid exactly as before,
                  so this can never introduce a new Unknown or a worse
                  answer than what the (buggy) primary/retry tiers already
                  gave. *)
               if not_f_has_free_ord_call not_f then begin
                 log "[Solver] UNSAT confirms valid, but goal has a free ord_*/cross_* call — running narrow ground-truth cross-check\n";
                 profile_log "check_validity: before narrow ord_* cross-check (time_left_ms=%d)" (time_left_ms ());
                 let cross_check_result =
                   try
                     try_concrete_cex_search
                       ~extra_assertions:(relevant_axioms @ ground_instances_cached)
                       bound_vars not_f
                   with _ -> None
                 in
                 (match cross_check_result with
                  | Some (V_Invalid _ as inv) ->
                      log "[Solver] Narrow ord_* cross-check found a genuine CEX — overriding to Invalid\n";
                      inv
                  | _ -> V_Valid)
               end else
                 V_Valid
           | Solver.UNKNOWN ->
               log "[Solver] mbqi=false recheck: UNKNOWN (reason: %s) — falling back to mbqi=true result (Valid)\n"
                 (Solver.get_reason_unknown recheck_solver);
               V_Valid)
      | Solver.SATISFIABLE ->
          begin match Solver.get_model !result_solver with
          | Some model ->
              (* Ground-truth verification before trusting this model
                 (2026-07-25): SAT here was never previously double-checked
                 the way UNSATISFIABLE is (see the mbqi=false recheck just
                 above) — but the exact same "define-funs-rec over a
                 recursive helper isn't fully resolved" issue that motivates
                 that recheck can also produce a SAT model that's an
                 artifact of under-constrained reasoning about a helper's
                 own __impl call, not a real counterexample. Confirmed
                 concretely: data/cameleer_mergesort.ml's `merge`
                 (`sorted_list v`) — hand-verified `merge_aux [] l1 l2`'s
                 real recursive definition produces a correctly-sorted
                 result for the exact inputs a bad model claimed violated
                 sortedness (found twice this session via two unrelated
                 changes, see CLAUDE.md).

                 Only bother when `not_f` actually contains a `__impl`
                 call (the same has_impl-style check this project's own
                 ~/Testing snapshot uses to gate its own concrete-CEX
                 search) — a goal with no recursive-helper calls at all
                 can't hit this bug class, so skip the extra work and
                 trust the model immediately, matching original behavior
                 exactly for the overwhelming majority of SAT results.

                 When a __impl call IS present: substitute the model's
                 own concrete values for every bound variable into
                 `not_f`, run the substituted formula through
                 `unfold_impl_calls` (the same ground-truth symbolic
                 evaluator `try_concrete_cex_search`/`falsify_directly`
                 already use elsewhere in this file) to actually compute
                 what the helper really returns for these inputs, and
                 check whether that fully-concrete result is still
                 consistent with the claimed counterexample. If
                 unfolding fully resolves to something UNSAT — the model
                 was spurious, definitively contradicted by ground truth
                 — don't report it; instead fall through to the same
                 combo-searching `check_validity_simple`/
                 `try_concrete_cex_search` fallback the UNKNOWN branch
                 already uses below, which does its OWN per-combo
                 ground-truth unfolding before trusting anything, to
                 actually search for a genuine counterexample instead of
                 accepting a bad one. If unfolding is inconclusive
                 (UNKNOWN, or an exception — e.g. a non-constructor-headed
                 free variable, or an unfolding depth limit reached)
                 there's no definitive contradiction, so fail open and
                 keep the original model — this is deliberately
                 conservative: only a *confirmed* contradiction escalates,
                 not mere uncertainty, so this can only ever turn a
                 possibly-wrong Invalid into a correctly-verified one
                 (or a genuinely-searched-for real one), never suppress a
                 genuine Invalid this mechanism can't fully evaluate. *)
              let not_f_has_impl =
                try
                  let s = Z3.Expr.to_string not_f in
                  let n = String.length s in
                  let rec scan i = i + 6 <= n && (String.sub s i 6 = "__impl" || scan (i + 1)) in
                  scan 0
                with _ -> false
              in
              let ground_truth_contradicts =
                if not not_f_has_impl then false
                else
                  try
                    profile_log "check_validity: SAT branch, not_f_has_impl -- before unfold_impl_calls/gt_solver";
                    let from_vars = List.map snd bound_vars in
                    let to_terms = List.map (fun (_, z3c) ->
                      match Z3.Model.eval model z3c true with
                      | Some v -> v
                      | None -> z3c
                    ) bound_vars in
                    let not_f_concrete = Z3.Expr.substitute not_f from_vars to_terms in
                    let not_f_unfolded = unfold_impl_calls ctx not_f_concrete 3 in
                    let simplified = Z3.Expr.simplify not_f_unfolded None in
                    let gt_solver = Solver.mk_solver ctx None in
                    let gt_params = Params.mk_params ctx in
                    (* Was hardcoded to 2000ms, completely unbounded by the
                       process-wide verification_budget_seconds (0.4s) --
                       confirmed via direct profiling this was the single
                       largest contributor to "unknown" results taking far
                       longer than the configured budget (a SAT primary
                       result whose model gets contradicted here falls
                       through to check_validity_simple afterward, so the
                       full cost is 2000ms+ PLUS whatever
                       check_validity_simple's own tiers additionally
                       spend). Capped to whatever's actually left in the
                       process-wide budget instead -- this check is a
                       cheap, mostly-ground SAT query (post-unfolding), so
                       it practically never needed anywhere near 2000ms
                       to begin with; when the budget is nearly spent this
                       also correctly gives it almost nothing rather than a
                       fixed 2s no matter how little time remains. *)
                    Params.add_int gt_params (Symbol.mk_string ctx "timeout") (time_left_ms ());
                    Solver.set_parameters gt_solver gt_params;
                    Solver.add gt_solver [simplified];
                    profile_log "check_validity: before gt_solver Solver.check (timeout_ms=%d)" (time_left_ms ());
                    let gt_result = check_hard_deadline gt_solver (time_left_ms ()) in
                    profile_log "check_validity: after gt_solver Solver.check -> %s"
                      (match gt_result with Solver.UNSATISFIABLE -> "UNSAT" | Solver.SATISFIABLE -> "SAT" | Solver.UNKNOWN -> "UNKNOWN");
                    match gt_result with
                    | Solver.UNSATISFIABLE ->
                        log "[Solver] SAT model failed ground-truth verification (definitively contradicted) — searching for a real CEX instead\n";
                        true
                    | Solver.SATISFIABLE | Solver.UNKNOWN -> false
                  with e ->
                    log "[Solver] Ground-truth verification errored (%s) — trusting original model\n"
                      (Printexc.to_string e);
                    false
              in
              if ground_truth_contradicts && use_fallback then begin
                let path_assertions = Solver.get_assertions solver in
                check_validity_simple ~extra_assertions:path_assertions var_types f
              end else begin
                log "[Solver] FAILED formula was: %s\n" (Expr.to_string z3_expr);
                V_Invalid (Model.to_string model, extract_model_assignments model)
              end
          | None -> V_Invalid ("No model", [])
          end
      | Solver.UNKNOWN ->
        if use_fallback then begin
          log "[Solver] Primary unknown → trying grounded fallback...\n";
          log "[Solver] Fallback formula: %s\n" (Logic.string_of_formula f);
          log "[Solver] Fallback var_types: [%s]\n"
            (String.concat "; " (List.map (fun (n,bt) ->
               Printf.sprintf "%s:%s" n (Ast.string_of_basetype bt)) var_types));
          let path_assertions = Solver.get_assertions solver in
          log "[Solver] path_assertions count: %d\n" (List.length path_assertions);
          profile_log "check_validity: UNKNOWN branch -- before check_validity_simple fallback (time_left_ms=%d)" (time_left_ms ());
          let r = check_validity_simple ~extra_assertions:path_assertions var_types f in
          profile_log "check_validity: UNKNOWN branch -- after check_validity_simple fallback";
          r
          end else
                V_Unknown

    with e ->
      log "[Solver] Error: %s\n%s\n"
        (Printexc.to_string e) (Printexc.get_backtrace ());
      V_Unknown
  in
  profile_log "check_validity: EXIT";
  result

(* Assert: ∀(x0:s0)...(x_{n-1}:s_{n-1}). f(x0,...,x_{n-1}) >= x_k
   where x_k is the last Int-sorted argument.
   de-Bruijn rule: in ∀(x0:s0)...(x_{n-1}:s_{n-1}), variable x_i has index n-1-i. *)
let assert_ge_last_int_arg (name : string) (args : (string * string) list) =
  (* Guard: only assert once per function name *)
  if Hashtbl.mem ge_axiom_idx name then ()
  else
  match Hashtbl.find_opt Logic.registered_functions name with
  | None -> ()
  | Some func_decl ->
      let n = List.length args in
      let int_sort = Arithmetic.Integer.mk_sort ctx in
      let arg_sorts = List.map (fun (_, t_str) ->
        match t_str with
        | "Int" | "int"   -> int_sort
        | "Bool" | "bool" -> Boolean.mk_sort ctx
        | tn -> (try Hashtbl.find Logic.z3_sort_map tn
                with Not_found -> int_sort)
      ) args in
      let bound_vars = List.mapi (fun i sort ->
        Quantifier.mk_bound ctx (n - 1 - i) sort
      ) arg_sorts in
      let call = Expr.mk_app ctx func_decl bound_vars in
      (* Find index (in original order) of the last Int-sorted argument *)
      let last_int_idx = ref (-1) in
      List.iteri (fun i (_, t_str) ->
        match t_str with "Int" | "int" -> last_int_idx := i | _ -> ()
      ) args;
      if !last_int_idx >= 0 then begin
        let last_bv  = List.nth bound_vars !last_int_idx in
        let concl    = Arithmetic.mk_ge ctx call last_bv in
        let pattern  = Quantifier.mk_pattern ctx [call] in
        let symbols  = List.mapi
          (fun i _ -> Symbol.mk_string ctx (Printf.sprintf "ge!%d" i)) args in
        let formula  = Quantifier.expr_of_quantifier
          (Quantifier.mk_forall ctx arg_sorts symbols concl
            None [pattern] [] None None)
        in
        Solver.add solver [formula];
        axiom_registry := formula :: !axiom_registry;
        Hashtbl.replace ge_axiom_idx name !last_int_idx;
        log "[Solver] Asserted ge-last-int-arg axiom for '%s'\n" name
      end

let falsify_directly (var_types : (string * basetype) list)
                     (direct_spec : Logic.formula) : validity_result =
  profile_log "falsify_directly: ENTRY (time_left_ms=%d)" (time_left_ms ());
  (* FIXED (2026-08-06): this function's own preamble (unfold_impl_calls,
     replace_with_bounded_mem, Z3.Expr.simplify, and asserting the ENTIRE
     axiom_registry unconditionally with no relevance filtering) does real,
     sometimes substantial OCaml/Z3-API work with NO timeout of its own —
     only the final Solver.check call is time-boxed. Confirmed directly via
     profiling an is_avl query: this preamble alone took over 1 full second
     on a call that was entered with the shared budget (deadline+grace)
     already exhausted, so the eventual Solver.check itself was correctly
     bounded to a near-zero floor but over a second was wasted computing
     the query it would then barely get to run. Since this stage is one of
     the two cex_grace_seconds is specifically reserved for (see its own
     comment) precisely so a stage like this still gets ONE real attempt
     even after the nominal budget is spent, checking that same grace
     deadline here — before doing any of this unbounded preamble work, not
     just before the bounded Solver.check — preserves that "still gets one
     attempt" guarantee for a call that arrives with time to spare, while
     refusing to redo it once even the grace window is already gone (e.g.
     a second, later call to this same function within one process, after
     an earlier call already consumed the grace allowance). *)
  if cex_stage_deadline_exceeded () then begin
    profile_log "falsify_directly: EARLY EXIT -- deadline+grace already exceeded on entry";
    log "[CEX] falsify_directly: deadline+grace already exceeded on entry, skipping\n";
    V_Unknown
  end else
  let fresh = Solver.mk_solver ctx None in
  let params = Params.mk_params ctx in
  (* Shares whichever budget check_validity_simple's fallback chain already
     started, rather than claiming its own fresh window — this is reached
     as the last step of that same chain (after the primary attempt and
     ConcreteSearch have already spent part of the shared 5s budget), not
     as an independent entry point. *)
  Params.add_int  params (Symbol.mk_string ctx "timeout") (time_left_ms_cex_floor ());
  (* Disable MBQI — it is for forall proofs, not existential CEX search *)
  Params.add_bool  params (Symbol.mk_string ctx "smt.mbqi") true;
  Params.add_float params (Symbol.mk_string ctx "qi.eager_threshold") 10000.0;
  Params.add_bool  params (Symbol.mk_string ctx "model") true;
  Solver.set_parameters fresh params;
  Solver.add fresh !axiom_registry;
  try
    let z3_spec  = Logic.to_z3 ctx var_types direct_spec in
    let stripped = strip_patterns z3_spec in
    let neg_spec = Boolean.mk_not ctx stripped in
    (* Eliminate any f__impl(constructor-headed-term) subterms first (e.g.
       insertsort__impl([2]) -> insert(2, insertsort__impl([])) ->
       insert(2, [])), expressing the query purely via already-axiomatized
       uninterpreted helpers. A no-op if neg_spec contains no __impl calls,
       so this is always safe to apply unconditionally. *)
    let neg_spec_u = unfold_impl_calls ctx neg_spec 3 in
    (* Replace mem_pred calls with bounded ite-expressions for the same
       reason as in try_concrete_cex_search: define-funs-rec UNKNOWN. *)
    let neg_spec_b = replace_with_bounded_mem ctx neg_spec_u 3 in
    let neg_spec_s = Z3.Expr.simplify neg_spec_b None in
    log "[CEX] Direct falsification query:\n  NOT %s\n"
      (Expr.to_string stripped);
    Solver.add fresh [neg_spec_s];
    profile_log "falsify_directly: before Solver.check (timeout_ms=%d)" (time_left_ms_cex_floor ());
    let fd_result = check_hard_deadline fresh (time_left_ms_cex_floor ()) in
    profile_log "falsify_directly: after Solver.check -> %s"
      (match fd_result with Solver.UNSATISFIABLE -> "UNSAT" | Solver.SATISFIABLE -> "SAT" | Solver.UNKNOWN -> "UNKNOWN");
    (match fd_result with
    | Solver.UNSATISFIABLE ->
        log "[CEX] Direct: UNSAT — spec is semantically valid\n";
        V_Valid
    | Solver.SATISFIABLE ->
        (match Solver.get_model fresh with
         | Some model ->
             log "[CEX] Direct: SAT — genuine CEX found\n";
             V_Invalid (Model.to_string model, extract_model_assignments model)
         | None -> V_Unknown)
    | Solver.UNKNOWN ->
        log "[CEX] Direct: timeout\n";
        V_Unknown)
  with e ->
    log "[CEX] falsify_directly error: %s\n" (Printexc.to_string e);
    V_Unknown



let get_registered_function name =
  Hashtbl.find_opt Logic.registered_functions name
let reset () =
  log "[Solver] reset() called — axiom_registry had %d entries, clearing\n"
    (List.length !axiom_registry);
  Z3.Solver.reset solver;
  axiom_registry := [];
  Hashtbl.reset abstracted_decl_cache;
  Hashtbl.reset ge_axiom_idx;
  Hashtbl.reset last_const_reverse_map;
  Hashtbl.reset last_const_expected_sort;
  (* Force get_solver_assertions_cached's next call to rebuild — without
     this, a reset that happens to land back on the same assertion count
     as whatever was cached before it (e.g. two resets in a row with
     nothing added between them) would silently return stale, pre-reset
     assertions instead of the correct empty list. *)
  cached_solver_assertions_count := -1;
  cached_solver_assertions := [];
  (* Also clear every registry register_adt/derive_shape_predicates/etc.
     consult to decide "have I already registered this ADT/sort/ctor,
     skip re-deriving it" — harmless no-op for the existing one-verify-
     call-per-process design (these all start empty in a fresh process
     anyway), but required for in-process batching (main.ml's --batch
     mode, scripts/run_verifier.py): without this, a second verify() call
     in the same process would see e.g. "tree already registered" (this
     Hashtbl entry survives since only axiom_registry/Z3.Solver.reset
     were cleared above) and skip derive_shape_predicates entirely — but
     that's exactly the code that repopulates axiom_registry, which WAS
     just cleared. Net effect without this: every check after the first
     in a batch would silently run with zero shape-predicate axioms
     available, a correctness bug (not a performance one) that a partial
     reset would produce silently. *)
  Hashtbl.reset Logic.z3_ctor_map;
  Hashtbl.reset Logic.z3_sort_map;
  Hashtbl.reset Logic.pair_ctor_by_sort_strs;
  Hashtbl.reset Logic.selector_registry;
  Hashtbl.reset Logic.uninterpreted_func_map;
  Hashtbl.reset Logic.registered_functions;
  Hashtbl.reset Logic.z3_recognizer_map;
  Hashtbl.reset Logic.shape_pred_registry;
  Logic.global_ctor_info := [];
  Hashtbl.reset ctor_selector_alias;
  Hashtbl.reset array_length_nonneg_registered;

type sat_result = Sat | Unsat | SatUnknown

let check_sat var_types formula =
  let s = Z3.Solver.mk_solver ctx None in
  List.iter (fun (name, bt) ->
    let sort = match bt with
      | RInt -> Z3.Arithmetic.Integer.mk_sort ctx
      | RBool -> Z3.Boolean.mk_sort ctx
      | RUserType nm -> (try Hashtbl.find Logic.z3_sort_map nm
                         with Not_found -> Z3.Arithmetic.Integer.mk_sort ctx)
      | _ -> Z3.Arithmetic.Integer.mk_sort ctx
    in
    let _ = Z3.Expr.mk_const_s ctx name sort in ()
  ) var_types;
  let z3f = Logic.to_z3 ctx var_types formula in
  Z3.Solver.add s [z3f];
  match Z3.Solver.check s [] with
  | Z3.Solver.SATISFIABLE   -> Sat
  | Z3.Solver.UNSATISFIABLE -> Unsat
  | Z3.Solver.UNKNOWN       -> SatUnknown
