type my_list =
  | Nil
  | Cons of int * my_list

(* 3. Linked List Append *)
let rec append xs ys =
  match xs with
  | Nil -> ys
  | Cons (h, t) -> Cons (h, append t ys)
