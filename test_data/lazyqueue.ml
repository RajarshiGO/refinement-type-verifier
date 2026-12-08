let rec reverse_aux (xs : int list) (acc : int list) : int list =
  match xs with
  | [] -> acc
  | x :: rest -> reverse_aux rest (x :: acc)
(* [@@ensures "forall u, mem_list v u <==> (mem_list xs u || mem_list acc u)"]

let reverse (xs : int list) : int list =
  reverse_aux xs []
[@@ensures "forall u, mem_list v u <==> mem_list xs u"]

let checkf (front : int list) (rear : int list) : int list * int list =
  match front with
  | [] -> (reverse rear, [])
  | _ -> (front, rear)
[@@ensures "forall u, (mem_list (fst v) u || mem_list (snd v) u) <==> (mem_list front u || mem_list rear u)"]

let snoc (front : int list) (rear : int list) (x : int) : int list * int list =
  checkf front (x :: rear)
[@@ensures "forall u, (mem_list (fst v) u || mem_list (snd v) u) <==> ((u = x) || mem_list front u || mem_list rear u)"]

let head (front : int list) (rear : int list) : int =
  match front with
  | x :: _ -> x
  | [] -> (match reverse rear with | x :: _ -> x | [] -> 0)
[@@ensures "mem_list front v || mem_list rear v || v = 0"]

let tail (front : int list) (rear : int list) : int list * int list =
  match front with
  | _ :: rest -> checkf rest rear
  | [] -> (match reverse rear with | _ :: rest -> checkf rest [] | [] -> ([], []))
[@@ensures "forall u, (mem_list (fst v) u || mem_list (snd v) u) ==> (mem_list front u || mem_list rear u)"] *)
