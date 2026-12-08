let rec rev_append (l1 : int list) (l2 : int list) : int list =
  match l1 with
  | [] -> l2
  | a :: l -> rev_append l (a :: l2)
[@@ensures "forall u, mem_list v u ==> mem_list l1 u || mem_list l2 u"]

let rec diff_aux (acc : int list) (dl1 : int list) (dl2 : int list) : int list =
  match dl1 with
  | [] -> acc
  | x1 :: r1 ->
      (match dl2 with
       | [] -> rev_append dl1 acc
       | x2 :: r2 ->
           if x1 = x2 then diff_aux acc r1 r2
           else if x1 < x2 then diff_aux (x1 :: acc) r1 dl2
           else diff_aux acc dl1 r2)
[@@ensures "forall u, mem_list v u ==> (mem_list acc u || mem_list dl1 u)"]

let diff (dl1 : int list) (dl2 : int list) : int list =
  diff_aux [] dl1 dl2
[@@ensures "forall u, mem_list v u ==> mem_list dl1 u"]
