import LatticeCatalog

/-! Copying an entry or padding by zeros changes neither the branch word
nor any return time. This holds on the signed map without restrictions. -/
namespace Lattice2465
variable {n : Nat} {z : Fin n → Int} {xs ys : List Int}

theorem same_iff : sameValues xs ys = true ↔
    ∀ v : Int, v ≠ 0 → (v ∈ xs ↔ v ∈ ys) := by
  simp only [sameValues, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.contains_iff_mem]
  constructor
  · intro h v nz
    exact ⟨fun m => (h.1 v m).resolve_left nz, fun m => (h.2 v m).resolve_left nz⟩
  · intro h
    constructor
    · intro v m
      by_cases e : v = 0
      · exact .inl e
      · exact .inr ((h _ e).mp m)
    · intro v m
      by_cases e : v = 0
      · exact .inl e
      · exact .inr ((h _ e).mpr m)

theorem Supports.swap (hx : Supports z xs) :
    sameValues xs ys = true ↔ Supports z ys := by
  rw [same_iff]
  exact ⟨fun h v ne => (hx v ne).trans (h v ne),
    fun h v ne => (hx v ne).symm.trans (h v ne)⟩

private theorem val_zero (b : Bool) : branchVal b 0 = 0 := by
  cases b <;> rfl

theorem even_same (h : Supports z xs) :
    allEven z = xs.all (fun v => v % 2 == 0) := by
  rw [Bool.eq_iff_iff]
  simp only [allEven, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  constructor
  · intro e x mem
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨i, rfl⟩ := (h x hx).mpr mem
    exact e i
  · intro e i
    by_cases hi : z i = 0
    · simp [hi]
    exact e _ ((h _ hi).mp ⟨i, rfl⟩)

private theorem val_step (h : Supports z xs) (i : Fin n) :
    C z i = branchVal (xs.all fun v => v % 2 == 0) (z i) := by
  unfold C branchVal
  rw [even_same h]
  split <;> rfl

theorem Supports.step (h : Supports z xs) : Supports (C z) (tick xs) := by
  intro v ne
  rw [tick, List.mem_map]
  constructor
  · rintro ⟨i, eq⟩
    rw [val_step h] at eq
    have nz : z i ≠ 0 := fun e => ne (by rw [← eq, e, val_zero])
    exact ⟨z i, (h _ nz).mp ⟨i, rfl⟩, eq⟩
  · rintro ⟨x, mem, eq⟩
    have nz : x ≠ 0 := fun e => ne (by rw [← eq, e, val_zero])
    obtain ⟨i, rfl⟩ := (h x nz).mpr mem
    exact ⟨i, (val_step h i).trans eq⟩

theorem Supports.run (h : Supports z xs) (d : Nat) :
    Supports (orbit z d) (runList xs d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.step

/-- Track one coordinate under the shared branch schedule. -/
private def follow (xs : List Int) (x : Int) : Nat → Int
  | 0 => x
  | d+1 => branchVal ((runList xs d).all (fun v => v % 2 == 0)) (follow xs x d)

private theorem follow_zero (xs : List Int) (d : Nat) : follow xs 0 d = 0 := by
  induction d with
  | zero => rfl
  | succ t ih => rw [follow, ih, val_zero]

private theorem follows (h : Supports z xs) (d : Nat) (i : Fin n) :
    orbit z d i = follow xs (z i) d := by
  induction d with
  | zero => rfl
  | succ t ih => rw [orbit, val_step (h.run t), ih, follow]

private theorem follow_list (xs : List Int) (d : Nat) :
    runList xs d = xs.map (fun x => follow xs x d) := by
  induction d with
  | zero => simp [runList, follow]
  | succ t ih =>
    rw [runList, tick]
    conv => lhs; arg 2; rw [ih]
    rw [List.map_map]
    rfl

theorem Supports.returns (h : Supports z xs) (d : Nat) :
    orbit z d = z ↔ runList xs d = xs := by
  have fixed : runList xs d = xs ↔ ∀ v ∈ xs, follow xs v d = v := by
    rw [follow_list]
    conv => lhs; rhs; rw [← List.map_id xs]
    exact List.map_eq_map_iff
  rw [fixed]
  constructor
  · intro eq v mem
    by_cases e : v = 0
    · rw [e, follow_zero]
    obtain ⟨i, rfl⟩ := (h v e).mpr mem
    rw [← follows h, eq]
  · intro eq
    funext i
    rw [follows h]
    by_cases hi : z i = 0
    · rw [hi, follow_zero]
    exact eq _ ((h _ hi).mp ⟨i, rfl⟩)

end Lattice2465
