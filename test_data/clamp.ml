let clamp (x : int) (a : int) (b : int) : int =
  if x < a then a
  else if x > b then b
  else x
(* [@@ensures "(a <= b) ==> ((a <= v) && (v <= b))"] *)
(* [@@ensures "((a <= x) && (x <= b)) ==> (v = x)"] *)
