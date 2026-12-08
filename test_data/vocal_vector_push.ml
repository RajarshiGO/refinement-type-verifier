type vector = { size : int; data : int array }

let create n = { size = 0; data = Array.make n 0 }
[@@requires "n >= 0"]
[@@ensures "v.size = 0"]

let push a x =
  let d = a.data in
  d.(a.size) <- x;
  { size = a.size + 1; data = d }
[@@requires "0 <= a.size && a.size < Array.length a.data"]
[@@ensures "v.size = a.size + 1"]
[@@ensures "v.data.(a.size) = x"]
