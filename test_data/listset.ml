let rec rev_append (l1 : int list) (l2 : int list) : int list =
  match l1 with
  | [] -> l2
  | a :: l -> rev_append l (a :: l2)
[@@ensures "forall u, mem_list v u ==> mem_list l1 u || mem_list l2 u"]

let rec merge_aux (acc : int list) (ul1 : int list) (ul2 : int list) : int list =
  match ul1 with
  | [] -> rev_append ul2 acc
  | x1 :: r1 ->
      (match ul2 with
       | [] -> rev_append ul1 acc
       | x2 :: r2 ->
           if x1 < x2 then merge_aux (x1 :: acc) r1 ul2
           else if x1 > x2 then merge_aux (x2 :: acc) ul1 r2
           else merge_aux (x1 :: acc) r1 r2)
[@@ensures "forall u, mem_list v u ==> mem_list acc u || mem_list ul1 u || mem_list ul2 u"]
[@@ensures "forall u, mem_list acc u || mem_list ul1 u || mem_list ul2 u ==> mem_list v u"]

let union (ul1 : int list) (ul2 : int list) : int list =
  merge_aux [] ul1 ul2
[@@ensures "forall u, mem_list v u ==> mem_list ul1 u || mem_list ul2 u"]
[@@ensures "forall u, (mem_list ul1 u || mem_list ul2 u) ==> mem_list v u"]
[@@ensures "(sorted_list ul1 && sorted_list ul2) ==> sorted_list v"]
