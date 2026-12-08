let rec set_mem x xs =
  match xs with
  | [] -> false
  | h :: rest -> h = x || set_mem x rest
(*[@@ensures "v <==> mem_list xs x"]*)
