type my_list =
  | Nil
  | Cons of int * my_list

(* 3. Linked List Append *)
let rec append xs ys =
  match xs with
  | Nil -> ys
  | Cons (h, t) -> Cons (h, append t ys)
(* [@@ensures "forall u, mem_my_list v u <==> (mem_my_list xs u || mem_my_list ys u)"] *)
(* [@@ensures "len_my_list v = len_my_list xs + len_my_list ys"] *)
