let rec reverse_aux (xs : int list) (acc : int list) : int list =
  match xs with
  | [] -> acc
  | x :: rest -> reverse_aux rest (x :: acc)
[@@ensures "forall u, mem_list v u <==> (mem_list xs u || mem_list acc u)"]

let reverse (xs : int list) : int list =
  reverse_aux xs []
[@@ensures "forall u, mem_list v u <==> mem_list xs u"]

let head (front : int list) (rear : int list) : int =
  match front with
  | x :: _ -> x
  | [] -> (match reverse rear with | x :: _ -> x | [] -> 0)
[@@ensures "mem_list front v || mem_list rear v || v = 0"]
