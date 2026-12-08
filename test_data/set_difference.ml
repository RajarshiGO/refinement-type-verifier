let rec set_mem (x : int) (xs : int list) : bool =
  match xs with
  | [] -> false
  | h :: rest -> h = x || set_mem x rest
[@@ensures "v <==> mem_list xs x"]

let rec set_difference (xs : int list) (ys : int list) : int list =
  match xs with
  | [] -> []
  | h :: t ->
      if set_mem h ys then set_difference t ys
      else h :: set_difference t ys
(* [@@ensures "forall u, mem_list v u <==> (mem_list xs u && not (mem_list ys u))"] *)
(* [@@ensures "forall u, mem_list v u ==> mem_list xs u"] *)
(* [@@ensures "len_list v <= len_list xs"] *)
