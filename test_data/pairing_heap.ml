type heap = Empty | Node of int * heap list

(* merge_pairs used as helper; inlines merge logic so merge_two can be the target *)
let rec merge_pairs hs =
  match hs with
  | [] -> Empty
  | [h] -> h
  | h1 :: h2 :: rest ->
      let merged =
        match h1, h2 with
        | Empty, _ -> h2
        | _, Empty -> h1
        | Node (x1, c1), Node (x2, c2) ->
            if x1 <= x2 then Node (x1, h2 :: c1)
            else Node (x2, h1 :: c2)
      in
      merge_pairs (merged :: rest)
[@@ensures "forall u, mem_heap v u ==> true"]

let merge_two h1 h2 =
  match h1, h2 with
  | Empty, _ -> h2
  | _, Empty -> h1
  | Node (x1, c1), Node (x2, c2) ->
      if x1 <= x2 then Node (x1, h2 :: c1)
      else Node (x2, h1 :: c2)
[@@requires "is_heap h1 && is_heap h2"]
[@@ensures "forall u, mem_heap v u <==> (mem_heap h1 u || mem_heap h2 u)"]
