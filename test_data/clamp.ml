let clamp (x : int) (a : int) (b : int) : int =
  if x < a then a
  else if x > b then b
  else x
