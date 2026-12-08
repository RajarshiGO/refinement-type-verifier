let rec insert y xs =
	match xs with
		| [] -> [y]
		| x::xs' ->
			if y <= x then y::xs
			else x :: (insert y xs')
		[@@ensures "forall u, mem_list xs u || (y = u) ==> mem_list v u"]
		[@@ensures "forall a b, (ord_list v a b) ==> (b >= a)"]
		[@@ensures "len_list v = len_list xs + 1"]


let rec insertsort xs =
	match xs with
		| [] -> []
		| x::xs' ->
			insert x (insertsort xs')
