let rec append xs ys =
	match xs with
		| x::xs' -> x::(append xs' ys)
		| [] -> ys
(* [@@ensures "len_list v = len_list xs + len_list ys"] *)
(* [@@ensures "forall u, mem_list v u <==> (mem_list xs u || mem_list ys u)"] *)
