let rec map f l =
  match l with
  | [] -> []
  | h :: t -> f h :: map f t
(* [@@ensures "len_list v = len_list l"] *)
