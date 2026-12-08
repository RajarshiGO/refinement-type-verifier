let rec inter_aux (acc : int list) (il1 : int list) (il2 : int list) : int list =
  match il1 with
  | [] -> acc
  | x1 :: r1 ->
      (match il2 with
       | [] -> acc
       | x2 :: r2 ->
           if x1 = x2 then inter_aux (x1 :: acc) r1 r2
           else if x1 < x2 then inter_aux acc r1 il2
           else inter_aux acc il1 r2)
[@@ensures "forall u, mem_list v u ==> mem_list acc u || (mem_list il1 u && mem_list il2 u)"]

let inter (il1 : int list) (il2 : int list) : int list =
  inter_aux [] il1 il2
[@@ensures "forall u, mem_list v u ==> mem_list il1 u && mem_list il2 u"]
