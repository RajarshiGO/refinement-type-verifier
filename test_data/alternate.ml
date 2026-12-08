let rec alternate xs ys =
	match xs with
		| [] -> ys
		| x::xs' ->
			x::(alternate ys xs')
(* [@@ensures "len_list v = len_list xs + len_list ys"] *)
(* [@@ensures "forall u, mem_list v u <==> (mem_list xs u || mem_list ys u)"] *)
