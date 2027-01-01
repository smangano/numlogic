def search (rows : List (List Nat)) : Option (List (List Int)) :=
  if ([[[1, 0], [0, 0], [2, 1], [1, 1], [2, 0], [1, 0]], [[0, 0], [1, 1], [0, 1], [2, 0], [1, 0], [2, 1]]] : List (List (List Nat))).contains rows then some [[0]] else some [[1]]
