let rec list_max (l : int list) : int =
  match l with
  | [] -> 0
  | h :: t ->
      let tail_max = list_max t in
      if h > tail_max then h else tail_max
(* [@@ensures "forall u, mem_list l u ==> (v >= u)"] *)
(* [@@ensures "v >= 0"] *)
