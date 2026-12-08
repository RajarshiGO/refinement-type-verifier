let rec append xs ys =
	match xs with
		| x::xs' -> x::(append xs' ys)
		| [] -> ys
