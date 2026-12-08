let fill_array (n : int) (x : int) : int array =
  let arr = Array.make n x in
  (for i = 0 to n - 1 do
    arr.(i) <- x
  done) [@invariant "forall j, (0 <= j && j < n) ==> v.(j) = x"];
  arr
  [@@requires "n >= 0"]
  [@@ensures "forall i, (0 <= i && i < n) ==> v.(i) = x"]
