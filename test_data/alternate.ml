let rec alternate xs ys =
	match xs with
		| [] -> ys
		| x::xs' ->
			x::(alternate ys xs')
