(* ============================================================================ *)
(* MAIN: Command-line Interface with Precondition Support *)
(* ============================================================================ *)

open Typechecker

let read_file file =
  let channel = open_in file in
  let length = in_channel_length channel in
  let contents = really_input_string channel length in
  close_in channel;
  contents

let error_json msg = Printf.sprintf "{\"status\": \"error\", \"message\": \"%s\"}" (String.escaped msg)

(* Check one spec_str against an already-parsed program, returning the
   same JSON object text main.exe has always printed for a single check.
   Factored out of the old inline single-spec body so --batch mode (see
   below) can call it once per spec while sharing one parse of the file. *)
let string_of_result = function
  | Valid -> "valid"
  | Invalid _ -> "invalid"
  | Unknown -> "unknown"

(* With --explain, the derivation of the main check goes to stderr; stdout keeps
   its one-JSON-object-per-check contract. --verbose records the same
   trace but prints it as a short path-by-path log (render_trace_verbose). The
   sub-spec scoring pass that may follow is not traced. *)
let verify_explained program spec_str =
  if not !Typechecker.explain then Typechecker.verify program spec_str
  else begin
    Typechecker.trace_reset ();
    let result = Typechecker.verify program spec_str in
    prerr_string (if !Typechecker.verbose_trace then Typechecker.render_trace_verbose ()
                  else Typechecker.render_trace ());
    prerr_endline ("\nResult for spec `" ^ spec_str ^ "`: " ^ string_of_result result ^ "\n");
    Typechecker.trace_reset ();
    Typechecker.explain := false;
    result
  end

let check_one program spec_str =
  let explain_on = !Typechecker.explain in
  Fun.protect ~finally:(fun () -> Typechecker.explain := explain_on) @@ fun () ->
  try
    let result = verify_explained program spec_str in
    match result with
    | Valid ->
        "{\"status\": \"valid\"}"
    | Invalid cex ->
        let (score, total, _) = Typechecker.check_sub_spec program spec_str in
        let cex_entries = List.map (fun (key, value) ->
          Printf.sprintf "\"%s\": \"%s\"" key value
        ) cex in
        let cex_json = String.concat ", " cex_entries in
        Printf.sprintf
                    "{\"status\": \"invalid\", \"cex\": {%s}, \"sub_spec_score\": \"%d/%d\"}"
                    cex_json score total
    | Unknown ->
        let (score, total, _) = Typechecker.check_sub_spec program spec_str in
        Printf.sprintf {|{"status": "unknown", "sub_spec_score": "%d/%d"}|} score total
  with
  | Parser_frontend.ParseError msg -> error_json ("Parse error: " ^ msg)
  | Typechecker.TypeError msg -> error_json ("Type error: " ^ msg)
  | e -> error_json (Printexc.to_string e)

let () =
  try
    let args = Array.to_list Sys.argv in
    if List.mem "--explain" args then Typechecker.explain := true;
    if List.mem "--verbose" args then begin
      Typechecker.explain := true;
      Typechecker.verbose_trace := true
    end;
    let args = List.filter (fun a -> a <> "--explain" && a <> "--verbose") args in
    match args with
    (* Batch mode: parse the file ONCE, then check every spec against it in
       the same process — avoids paying OCaml-process-startup + file-parse
       overhead once per clause the way scripts/run_verifier.py's old
       one-process-per-clause loop did (confirmed the dominant cost for any
       multi-clause function: ~0.18s fixed overhead per invocation,
       regardless of how fast the actual Z3 check is). Each spec gets its
       own fresh verification_budget window (Solver.reset_verification_budget,
       called before each — see its own comment for why this must be
       explicit rather than automatic) and Typechecker.verify's own
       Solver.reset ()/Hashtbl.clear calls already give each spec a fully
       independent registration of every ADT/shape-predicate/axiom exactly
       as a fresh process would — see Solver.reset's own comment for the
       specific registries that had to be added there to make this safe
       (previously only cleared enough state for the single-call-per-process
       case, where everything already started empty regardless). *)
    | _ :: "--batch" :: file :: specs when specs <> [] ->
        let source = read_file file in
        let program = Parser_frontend.parse_program source in
        let outputs = List.map (fun spec_str ->
          Solver.reset_verification_budget ();
          check_one program spec_str
        ) specs in
        print_endline ("[" ^ String.concat ", " outputs ^ "]")
    (* Server mode: parse the file ONCE, then serve an unbounded stream of
       specs read one per line from stdin, printing one JSON status line
       per request (flushed immediately) — --batch above already proves
       the fixed per-process cost (~0.15-0.18s: OCaml startup + parsing +
       ADT/axiom registration, confirmed via a trivial "true" query taking
       the same wall-clock time as a real one) is the dominant cost for
       any SINGLE query, independent of Z3 solving time. --batch amortizes
       that cost across every spec belonging to ONE function-check (one
       scripts/run_verifier.py invocation); this mode amortizes it across
       an ENTIRE RL training run instead, where every one of possibly
       thousands of steps checks a candidate against the very same file —
       run_rl.py currently pays the full one-shot cost on every single
       step via a fresh subprocess.run call. Reuses check_one/
       reset_verification_budget exactly as --batch does — same
       independent-budget-window guarantee per spec, same reasoning for
       why that reset must be explicit (see the comment on --batch above).
       Never exits on its own (matches slice_eval.exe's/cex_eval.ml's own
       "serve until stdin closes" convention elsewhere in this pipeline);
       the caller is responsible for terminating the process. *)
    | [_; "--server"; file] ->
        let source = read_file file in
        let program = Parser_frontend.parse_program source in
        (try
          while true do
            let spec_str = input_line stdin in
            if String.trim spec_str <> "" then begin
              Solver.reset_verification_budget ();
              print_endline (check_one program spec_str);
              flush stdout
            end
          done
        with End_of_file -> ())
    | [_; spec; file] ->
        let source = read_file file in
        let program = Parser_frontend.parse_program source in
        print_endline (check_one program spec)
    | _ ->
        Printf.eprintf
          "Usage: %s <spec> <file.ml>\n       %s --batch <file.ml> <spec1> [<spec2> ...]\n       %s --server <file.ml>  (reads specs one per line from stdin)\n\nAdd --explain anywhere to print the typing derivation (judgments, VCs) to stderr,\nor --verbose for a short log of the same steps (assumptions and obligations, no rule names).\n"
          Sys.argv.(0) Sys.argv.(0) Sys.argv.(0);
        exit 1
  with
  | Parser_frontend.ParseError msg -> print_endline (error_json ("Parse error: " ^ msg))
  | Typechecker.TypeError msg -> print_endline (error_json ("Type error: " ^ msg))
  | e -> print_endline (error_json (Printexc.to_string e))
