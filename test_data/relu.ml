let relu (x : int) : int =
  if x > 0 then x else 0
(* [@@ensures "v >= 0 && v >= x"] *)
(* [@@ensures "((x > 0) ==> (v = x)) && ((x <= 0) ==> (v = 0))"] *)
