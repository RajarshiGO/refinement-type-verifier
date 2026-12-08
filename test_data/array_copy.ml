let array_copy (src : int array) (n : int) : int array =
  let dst = Array.make n 0 in
  (for i = 0 to n - 1 do
    dst.(i) <- src.(i)
  done) [@invariant "forall j, (0 <= j && j < n) ==> v.(j) = Array.get src j"];
  dst
  [@@requires "n >= 0"]
  [@@ensures "forall i, (0 <= i && i < n) ==> v.(i) = Array.get src i"]
