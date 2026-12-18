import CollatzCycleWords

/-! Contracting parity blocks bound the size of a cycle assembled from them. -/

namespace CollatzCycleHull
open CollatzDescent CollatzCycleWords

abbrev scale (w : List Bool) := 3 ^ ones w
abbrev denom (w : List Bool) := 2 ^ w.length
def upper (w : List Bool) (b : Nat) := scale w*b + offset w ≤ denom w*b
def lower (w : List Bool) (a : Nat) := denom w*a ≤ scale w*a + offset w

private theorem scale_append (u v : List Bool) : scale (u++v) = scale v*scale u := by
  simp only [scale, ones_append, Nat.pow_add]; ac_rfl
private theorem denom_append (u v : List Bool) : denom (u++v) = denom u*denom v := by
  simp [denom, Nat.pow_add]

private theorem affine_append (u v : List Bool) (n : Nat) :
    scale (u++v)*n + offset (u++v) =
    scale v*(scale u*n + offset u) + denom u*offset v := by
  rw [scale_append, offset_append, Nat.mul_add]; unfold scale denom; ac_rfl

private theorem upper_append (u v : List Bool) (b : Nat) (hu : upper u b) (hv : upper v b) :
    upper (u++v) b := by
  unfold upper at *
  rw [affine_append, denom_append]
  calc
    _ ≤ scale v*(denom u*b) + denom u*offset v :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
    _ = denom u*(scale v*b+offset v) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ denom u*(denom v*b) := Nat.mul_le_mul_left _ hv
    _ = _ := by ac_rfl

private theorem lower_append (u v : List Bool) (a : Nat) (hu : lower u a) (hv : lower v a) :
    lower (u++v) a := by
  unfold lower at *
  rw [affine_append, denom_append]
  calc
    _ = denom u*(denom v*a) := by ac_rfl
    _ ≤ denom u*(scale v*a+offset v) := Nat.mul_le_mul_left _ hv
    _ = scale v*(denom u*a) + denom u*offset v := by rw [Nat.mul_add]; ac_rfl
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _

private theorem bounds (ws : List (List Bool)) (a b : Nat)
    (h : ∀ w ∈ ws, lower w a ∧ upper w b) :
    lower ws.flatten a ∧ upper ws.flatten b := by
  induction ws with
  | nil => simp [lower, upper, denom, scale, ones, offset]
  | cons u us ih =>
    have first := h u (by simp)
    have rest := ih (fun t ht => h t (by simp [ht]))
    exact ⟨lower_append _ _ _ first.1 rest.1, upper_append _ _ _ first.2 rest.2⟩

private theorem contracts (w : List Bool) (ws : List (List Bool))
    (hw : scale w < denom w) (hs : ∀ v ∈ ws, scale v < denom v) :
    scale (w::ws).flatten < denom (w::ws).flatten := by
  induction ws generalizing w with
  | nil => simpa using hw
  | cons u us ih =>
    have tail := ih u (hs u (by simp)) (fun v hv => hs v (by simp [hv]))
    change scale (w++(u::us).flatten) < denom (w++(u::us).flatten)
    rw [scale_append, denom_append, Nat.mul_comm (scale (u::us).flatten)]
    exact Nat.mul_lt_mul_of_lt_of_le (by exact hw) (Nat.le_of_lt tail)
      (by exact Nat.pow_pos (by decide))

/-- Every cyclic seed lies between shared bounds for the component blocks.
The integer inequalities avoid rounding their rational fixed points. -/
theorem cycle_interval (w : List Bool) (ws : List (List Bool)) (a b n : Nat)
    (h : ∀ v ∈ w::ws, scale v < denom v ∧ lower v a ∧ upper v b)
    (run : Follows (w::ws).flatten n) (closed : iterate n (w::ws).flatten.length = n) :
    a ≤ n ∧ n ≤ b := by
  let v := (w::ws).flatten
  have hc : scale v < denom v := contracts w ws (h w (by simp)).1
    (fun t ht => (h t (by simp [ht])).1)
  obtain ⟨hl, hu⟩ := bounds (w::ws) a b (fun u hu => (h u hu).2)
  have fixed : denom v*n = scale v*n + offset v := (affine_iff v n n).mpr ⟨run, closed⟩
  change denom v*a ≤ scale v*a+offset v at hl
  change scale v*b+offset v ≤ denom v*b at hu
  have hd : denom v = scale v + (denom v-scale v) := by omega
  have hd' : 0 < denom v - scale v := by omega
  conv at fixed => lhs; rw [hd, Nat.add_mul]
  conv at hl => lhs; rw [hd, Nat.add_mul]
  conv at hu => rhs; rw [hd, Nat.add_mul]
  constructor <;> apply Nat.le_of_mul_le_mul_left (c := denom v - scale v) <;> omega

/-- For any library whose offset is at most B and whose blocks all contract,
B is a common upper bound, regardless of how many different blocks are used. -/
theorem offset_bound (w : List Bool) (ws : List (List Bool)) (B n : Nat)
    (h : ∀ v ∈ w::ws, scale v < denom v ∧ offset v ≤ B)
    (run : Follows (w::ws).flatten n) (closed : iterate n (w::ws).flatten.length = n) :
    n ≤ B := by
  apply (cycle_interval w ws 0 B n ?_ run closed).2
  intro v hv
  obtain ⟨c, bound⟩ := h v hv
  have m := Nat.mul_le_mul_right B c
  rw [Nat.succ_mul] at m
  refine ⟨c, by simp [lower], ?_⟩
  unfold upper
  omega

/-- A contracting block preserves a common upper bound and strictly reduces
any starting value above it. This also applies to nonperiodic block choices. -/
theorem block_drop (v : List Bool) (B n y : Nat) (c : scale v < denom v)
    (cap : upper v B) (f : Follows v n) (step : iterate n v.length = y) :
    (n ≤ B → y ≤ B) ∧ (B < n → y < n) := by
  have aff : denom v*y = scale v*n+offset v := (affine_iff v n y).mpr ⟨f, step⟩
  unfold upper at cap
  have d : denom v = scale v + (denom v-scale v) := by omega
  have pos : 0 < denom v-scale v := by omega
  constructor
  · intro small
    have := Nat.mul_le_mul_left (scale v) small
    exact Nat.le_of_mul_le_mul_left (c := denom v) (by omega) (by omega)
  · intro large
    have gap := Nat.mul_lt_mul_of_pos_left large pos
    conv at cap => rhs; rw [d, Nat.add_mul]
    have less : scale v*n + offset v < denom v*n := by
      conv => rhs; rw [d, Nat.add_mul]
      omega
    exact Nat.lt_of_mul_lt_mul_left (aff ▸ less)

/-- Every infinite trajectory built from such blocks visits the bounded
interval within at most its starting value in block updates. -/
theorem bounded_visit (w : Nat → List Bool) (x : Nat → Nat) (B : Nat)
    (hs : ∀ i, scale (w i) < denom (w i) ∧ upper (w i) B ∧
      Follows (w i) (x i) ∧ iterate (x i) (w i).length = x (i+1)) :
    ∃ i ≤ x 0, x i ≤ B := by
  apply Classical.byContradiction
  intro none
  have failure (i : Nat) (hi : i ≤ x 0) : B < x i := by
    apply Nat.lt_of_not_ge
    intro small
    exact none ⟨i, hi, small⟩
  have fall (i : Nat) (hi : i ≤ x 0) : x i + i ≤ x 0 := by
    induction i with
    | zero => omega
    | succ k ih =>
      obtain ⟨c, cap, f, st⟩ := hs k
      have := (block_drop (w k) B (x k) (x (k+1)) c cap f st).2
        (failure k (by omega))
      have := ih (by omega)
      omega
  have := fall (x 0) (Nat.le_refl _)
  have := failure (x 0) (Nat.le_refl _)
  omega

/-- A switch cell has one odd and one even step, in either order. -/
def cell (b : Bool) : List Bool := [b, !b]

private theorem cell_bounds (b : Bool) :
    scale (cell b) < denom (cell b) ∧ lower (cell b) 1 ∧ upper (cell b) 2 := by
  cases b <;> unfold lower upper <;> decide

private theorem cell_pattern (bs : List Bool) (b : Bool) :
    Follows (bs.map cell).flatten (if b then 1 else 2) ↔ ∀ d ∈ bs, d = b := by
  induction bs with
  | nil => simp [Follows]
  | cons d ds ih =>
    cases b <;> cases d <;> simp_all [cell, Follows, step]

/-- Full divisibility for a nonempty sequence of switch cells is equivalent
to all cells choosing the same order. The two successes start at 1 and 2. -/
theorem switch_divisibility (b : Bool) (bs : List Bool) :
    (denom ((b::bs).map cell).flatten - scale ((b::bs).map cell).flatten) ∣
      offset ((b::bs).map cell).flatten ↔ ∀ d ∈ bs, d=b := by
  let w := ((b::bs).map cell).flatten
  have allc : ∀ t ∈ cell b :: bs.map cell,
      scale t < denom t ∧ lower t 1 ∧ upper t 2 := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hr
    · exact cell_bounds b
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
      exact cell_bounds s
  have hc : scale w < denom w := contracts _ _ (cell_bounds b).1
    (fun t ht => (allc t (List.mem_cons_of_mem _ ht)).1)
  rw [cycle_dvd_iff _ hc]
  constructor
  · rintro ⟨n, f, cl⟩
    have h := cycle_interval (cell b) (bs.map cell) 1 2 n allc f cl
    have hfirst : n % 2 = b.toNat := f.1
    have nh : n = (if b then 1 else 2) := by cases b <;> simp_all <;> omega
    rw [nh] at f
    exact fun t ht => (cell_pattern (b::bs) b).mp f t (by simp [ht])
  · intro h
    let n : Nat := if b then 1 else 2
    refine ⟨n, (cell_pattern (b::bs) b).mpr (by simpa using h), ?_⟩
    have repeatCells (ds : List Bool) : iterate n (ds.map cell).flatten.length = n := by
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        change iterate n ((cell d ++ (ds.map cell).flatten).length) = n
        rw [List.length_append]
        have two : (cell d).length = 2 := rfl
        rw [two, Nat.add_comm 2, Nat.add_succ, Nat.add_succ]
        cases b <;> simpa [n, iterate_succ, step] using ih
    exact repeatCells (b::bs)

/-- The finite transition on a seed at a block boundary. An incorrect
parity itinerary or an endpoint above B has no transition. -/
def transition (B : Nat) (w : List Bool) (x : Fin (B+1)) : Option (Fin (B+1)) :=
  let y := iterate x.val w.length
  if h : y ≤ B ∧ denom w*y = scale w*x.val+offset w then
    some ⟨y, by omega⟩
  else none

/-- A finite automaton stores this entire partial map on B+1 integer
states. Reading a new block composes its transition at the output. -/
def action (B : Nat) : List (List Bool) → Fin (B+1) → Option (Fin (B+1))
  | [], x => some x
  | w::ws, x => (transition B w x).bind (action B ws)

private theorem iter_more (x a b : Nat) :
    iterate x (a+b) = iterate (iterate x a) b := by
  induction a generalizing x with
  | zero => simp
  | succ a ih => simpa [Nat.succ_add, iterate_succ] using ih (step x)

private theorem follows_append (u v : List Bool) (n : Nat) :
    Follows (u++v) n ↔ Follows u n ∧ Follows v (iterate n u.length) := by
  induction u generalizing n with
  | nil => simp [Follows]
  | cons b u ih => simp [Follows, ih, iterate_succ, and_assoc]

private theorem transition_spec (B : Nat) (w : List Bool) (x y : Fin (B+1)) :
    transition B w x = some y ↔ Follows w x.val ∧ iterate x.val w.length = y.val := by
  let z := iterate x.val w.length
  have hspec := affine_iff w x.val z
  simp only [transition]
  split
  · rename_i h
    have path := (hspec.mp h.2).1
    simp only [Option.some.injEq]
    constructor
    · intro eq
      exact ⟨path, congrArg Fin.val eq⟩
    · intro pair
      exact Fin.ext pair.2
  · rename_i h
    constructor
    · intro bad; contradiction
    · rintro ⟨f, e⟩
      have hh : z ≤ B := by
        dsimp [z]; rw [e]; exact Nat.le_of_lt_succ y.isLt
      exact False.elim (h ⟨hh, hspec.mpr ⟨f, rfl⟩⟩)

private theorem action_spec (B : Nat) (ws : List (List Bool))
    (valid : ∀ w ∈ ws, scale w < denom w ∧ upper w B) (x y : Fin (B+1)) :
    action B ws x = some y ↔
      Follows ws.flatten x.val ∧ iterate x.val ws.flatten.length = y.val := by
  induction ws generalizing x with
  | nil => simp [action, Follows, Fin.ext_iff]
  | cons w ws ih =>
    have v := valid w (by simp)
    have rest : ∀ u ∈ ws, scale u < denom u ∧ upper u B :=
      fun u hu => valid u (by simp [hu])
    change (transition B w x).bind (action B ws) = some y ↔ _
    simp only [List.flatten_cons, follows_append, List.length_append, iter_more]
    cases tr : transition B w x with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨⟨f, _⟩, _⟩
      let z := iterate x.val w.length
      have cap : z ≤ B := (block_drop w B x.val z v.1 v.2 f rfl).1 (by omega)
      have eq := (transition_spec B w x ⟨z, by omega⟩).mpr ⟨f, rfl⟩
      rw [tr] at eq
      contradiction
    | some z =>
      obtain ⟨f, eq⟩ := (transition_spec B w x z).mp tr
      simp [ih rest z, eq, f]

/-- The exact cycle language of a fixed contracting block library is
recognized by finite partial maps. On a nonempty word, accept exactly when
the computed map fixes one of its B+1 states. -/
theorem finite_cycle_test (w : List Bool) (ws : List (List Bool)) (B : Nat)
    (valid : ∀ u ∈ w::ws, scale u < denom u ∧ upper u B) :
    (denom (w::ws).flatten - scale (w::ws).flatten) ∣ offset (w::ws).flatten ↔
      ∃ x : Fin (B+1), action B (w::ws) x = some x := by
  have c := contracts w ws (valid w (by simp)).1
    (fun u hu => (valid u (by simp [hu])).1)
  rw [cycle_dvd_iff _ c]
  constructor
  · rintro ⟨n, f, full⟩
    have inRange : n ≤ B := (cycle_interval w ws 0 B n (fun u hu =>
      ⟨(valid u hu).1, by simp [lower], (valid u hu).2⟩) f full).2
    let x : Fin (B+1) := ⟨n, by omega⟩
    exact ⟨x, (action_spec B _ valid x x).mpr ⟨f, full⟩⟩
  · rintro ⟨x, h⟩
    exact ⟨x.val, (action_spec B _ valid x x).mp h⟩

/-- Filtering the same finite automaton to seeds above 2 decides the
actual nontrivial-cycle language for this block library. -/
theorem finite_nontrivial_test (w : List Bool) (ws : List (List Bool)) (B : Nat)
    (valid : ∀ u ∈ w::ws, scale u < denom u ∧ upper u B) :
    (∃ n > 2, Follows (w::ws).flatten n ∧ iterate n (w::ws).flatten.length = n) ↔
      ∃ x : Fin (B+1), 2 < x.val ∧ action B (w::ws) x = some x := by
  constructor
  · rintro ⟨n, hn, f, full⟩
    have inRange : n ≤ B := (cycle_interval w ws 0 B n (fun u hu =>
      ⟨(valid u hu).1, by simp [lower], (valid u hu).2⟩) f full).2
    let x : Fin (B+1) := ⟨n, by omega⟩
    exact ⟨x, hn, (action_spec B _ valid x x).mpr ⟨f, full⟩⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x.val, hx, (action_spec B _ valid x x).mp h⟩

/-- In particular, any ten-bit, five-odd-step comparator alphabet whose
largest offset is at most 1562 has a common upper bound of 2. -/
theorem ten_bit_exclusion (w : List Bool) (ws : List (List Bool))
    (valid : ∀ u ∈ w::ws, u.length = 10 ∧ ones u = 5 ∧ offset u ≤ 1562) :
    ¬ ∃ n > 2, Follows (w::ws).flatten n ∧ iterate n (w::ws).flatten.length = n := by
  have test := finite_nontrivial_test w ws 2 (by
    intro u hu
    obtain ⟨len, odd, bound⟩ := valid u hu
    unfold upper scale denom
    rw [len, odd]
    omega)
  intro witness
  obtain ⟨x, hx, _⟩ := test.mp witness
  have := x.isLt
  omega

end CollatzCycleHull
