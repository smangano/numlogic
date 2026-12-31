-- A well-formed empty witness is distinct from finding no witness.
def search (rows : List (List Nat)) : Option (List (List Int)) :=
  if rows.all (fun row => row[1]? == some 0) then some [] else none
