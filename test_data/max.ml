let max x y =
  if x > y then x else y
(* [@@ensures "v >= x && v >= y && (v = x || v = y)"] *)
