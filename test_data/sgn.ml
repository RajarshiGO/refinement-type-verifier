let sign x =
  if x > 0 then 1
  else if x < 0 then -1
  else 0
(* [@@ensures "((x > 0) ==> (v = 1)) && ((x < 0) ==> (v = 0 - 1)) && ((x = 0) ==> (v = 0))"] *)
