let abs (x : int) : int =
  if x < 0 then -x else x
(* [@@ensures "v >= 0"] *)
(* [@@ensures "((x >= 0) ==> (v = x)) && ((x < 0) ==> (v = 0 - x))"] *)
