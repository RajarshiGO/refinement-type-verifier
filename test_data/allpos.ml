let rec all_positive (l : int list) : bool =
  match l with
  | [] -> true
  | h :: t ->
      if h > 0 then all_positive t
      else false
(* [@@ensures "forall u, (v && mem_list l u) ==> (u > 0)"] *)
(* [@@ensures "forall u, (mem_list l u && (u <= 0)) ==> not v"] *)
