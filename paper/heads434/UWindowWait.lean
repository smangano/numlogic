import UWindow

/-!
# Linear waiting time for a single end-window ranking on U

One ranking may choose a different positive delay for each seed. On a
sufficiently long Mersenne rise some restart point makes every candidate
delay up through r fail. The proof follows a chain of adaptively chosen
drops, using transitivity of that one ranking between any two chosen times.
-/

namespace SmallMachineRank.Depth.UWindow
open SmallMachineRegular (width width_pos)
open SmallMachineU SmallMachineU.EnvelopeLower

/-- Color the times of a run with D colors. If a transitive relation
cannot compare increasing times of equal color during the first D*r
ticks, some time offers no drop within the next r ticks. -/
theorem color_delay {α : Type} [Fintype α] {D : ℕ} (card : Fintype.card α = D)
    (r : ℕ) (color : ℕ → α) (P : ℕ → ℕ → Prop)
    (tr : ∀ i j k, P i j → P j k → P i k)
    (blocked : ∀ i j, i < j → j ≤ D*r → color i = color j → ¬P i j) :
    ∃ i ≤ (D-1)*r, ∀ t, 0 < t → t ≤ r → ¬ P i (i+t) := by
  by_contra! fail
  have choose_step (i : ℕ) : ∃ t, i ≤ (D-1)*r → 0 < t ∧ t ≤ r ∧ P i (i+t) := by
    by_cases le : i ≤ (D-1)*r
    · obtain ⟨t,p⟩ := fail i le
      exact ⟨t,fun _ => p⟩
    · exact ⟨0,fun h => False.elim (le h)⟩
  choose step good using choose_step
  let f (i : ℕ) := i + step i
  let atTime (j : ℕ) := f^[j] 0
  have next (j : ℕ) : atTime (j+1) = atTime j + step (atTime j) :=
    Function.iterate_succ_apply' f j 0
  have bound (j : ℕ) (le : j ≤ D) : atTime j ≤ j*r := by
    induction j with
    | zero => simp [atTime]
    | succ j ih =>
      have prev := ih (by omega)
      have ok := good (atTime j) (prev.trans (Nat.mul_le_mul_right r (by omega)))
      rw [next, Nat.succ_mul]
      exact Nat.add_le_add prev ok.2.1
  have chain (i j : ℕ) (lt : i < j) (le : j ≤ D) :
      atTime i < atTime j ∧ P (atTime i) (atTime j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have before := bound j (by omega)
      obtain ⟨pos,_,cmp⟩ := good (atTime j) (before.trans (Nat.mul_le_mul_right r (by omega)))
      rw [next]
      by_cases eq : i = j
      · subst i
        exact ⟨by omega,cmp⟩
      obtain ⟨less,first⟩ := ih (by omega) (by omega)
      exact ⟨by omega,tr _ _ _ first cmp⟩
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (D+1) => color (atTime i.val)) (by rw [card,Fintype.card_fin]; omega)
  have clash (i j : Fin (D+1)) (lt : i.val < j.val)
      (same : color (atTime i) = color (atTime j)) : False := by
    obtain ⟨less,cmp⟩ := chain i j lt (by omega)
    exact blocked _ _ less ((bound j (by omega)).trans (Nat.mul_le_mul_right r (by omega))) same cmp
  rcases Nat.lt_or_gt_of_ne (fun h : a.val = b.val => ne (Fin.ext h)) with lt | gt
  · exact clash a b lt eq
  · exact clash b a gt eq.symm

/-- A restart point on *each* sufficiently long Mersenne rise. At all
times through r after that point the width still increases by one per tick. -/
theorem rise_delay {Q k b : ℕ} {R : Rank} (budget : R.states ≤ Q)
    (uses : EndsOnly k (fun _ => b) R) (hk : 0 < k)
    (n r : ℕ) (long : 2*Q^2 + k ≤ n) (room : b+k ≤ n)
    (rise : b + horizon Q k * r ≤ n) :
    ∃ i ≤ (horizon Q k - 1)*r,
      let x := orbit (2^n-1) i
      (∀ t ≤ r, width (orbit x t) = n+i+t) ∧
      (∀ t, 0 < t → t ≤ r → ¬ R.cmp x (orbit x t)) := by
  let D := horizon Q k
  let L := Nat.lcmUpto Q
  have hL : 0 < L := Nat.lcmUpto_pos _
  have hD : 0 < D := Nat.mul_pos (Nat.two_pow_pos _) hL
  change b + D*r ≤ n at rise
  let w (i : ℕ) := orbit (2^n-1) i
  have sz (i : ℕ) (le : i ≤ D*r) : width (w i) = n+i := rising (by omega)
  have pos (i : ℕ) : 0 < w i :=
    orbit_pos (width_pos.mp (by rw [mersenne_width_input]; omega)) i
  let P (i j : ℕ) := R.cmp (w i) (w j)
  have tr (i j l : ℕ) : P i j → P j l → P i l :=
    R.ok.2.2 _ _ _ (pos i) (pos j) (pos l)
  let color (t : ℕ) : (Fin k → Bool) × Fin L :=
    (fun u => (w t).testBit (width (w t)-k+u.val), ⟨t%L,Nat.mod_lt _ hL⟩)
  have card : Fintype.card ((Fin k → Bool) × Fin L) = D := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    rfl
  have blocked (i j : ℕ) (lt : i < j) (le : j ≤ D*r) (eq : color i = color j) :
      ¬ P i j := by
    have wi := sz i (by omega)
    have wj := sz j le
    have div : L ∣ j-i :=
      (Nat.modEq_iff_dvd' lt.le).mp (congrArg Fin.val (congrArg Prod.snd eq))
    have same : high k (w i) = high k (w j) := by
      have li : (high k (w i)).length = k := high_length (by omega)
      have lj : (high k (w j)).length = k := high_length (by omega)
      apply List.ext_getElem (li.trans lj.symm)
      intro u hu _
      have bit := congrFun (congrArg Prod.fst eq) (⟨u,by omega⟩ : Fin k)
      simpa [high,bits,color] using bit
    exact reject_pair budget uses hk (by omega) (by omega) div (by omega)
      same (by omega) (by omega) (bottom (by omega)) (bottom (by omega))
  obtain ⟨i,le,none⟩ := color_delay card r color P tr blocked
  have last : (D-1)*r+r = D*r := by
    rw [← Nat.succ_mul, show (D-1).succ = D by omega]
  refine ⟨i,le,?_,?_⟩
  · intro t ht
    rw [← orbit_add,rising (by omega),Nat.add_assoc]
  · intro t ht cap
    rw [← orbit_add]
    exact none t ht cap

/-- For any requested wait r above an explicit threshold the bad seed
has width between D*r and 2*D*r, with D = 2^k * lcm(1,...,Q).
The entire segment stays above the chosen cutoff. -/
theorem linear_delay {Q k b : ℕ} {R : Rank} (budget : R.states ≤ Q)
    (uses : EndsOnly k (fun _ => b) R) (hk : 0 < k)
    (B r : ℕ) (large : b + k + 2*Q^2 ≤ r) (cut : width B < r) :
    ∃ x : ℕ, horizon Q k * r ≤ width x ∧ width x ≤ 2 * horizon Q k * r ∧
      (∀ t ≤ r, B < orbit x t ∧ width (orbit x t) = width x+t) ∧
      (∀ t, 0 < t → t ≤ r → ¬ R.cmp x (orbit x t)) := by
  let D := horizon Q k
  have hD : 0 < D := Nat.mul_pos (Nat.two_pow_pos _) (Nat.lcmUpto_pos _)
  have scale : r ≤ D*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ D from hD)
  have prev : (D-1)*r+r = D*r := by
    rw [← Nat.succ_mul, show (D-1).succ = D by omega]
  let n := b+D*r
  obtain ⟨i,le,shape,miss⟩ := rise_delay budget uses hk n r
    (by dsimp [n]; omega) (by dsimp [n]; omega) le_rfl
  let x := orbit (2^n-1) i
  have wx : width x = n+i := shape 0 (Nat.zero_le _)
  change i ≤ (D-1)*r at le
  refine ⟨x,?_,?_,?_,miss⟩
  · change D*r ≤ width x
    dsimp [n] at wx
    omega
  · change width x ≤ 2*D*r
    rw [Nat.mul_assoc]
    dsimp [n] at wx
    omega
  · intro t ht
    have wt : width (orbit x t) = n+i+t := shape t ht
    have bigger : width B < width (orbit x t) := by dsimp [n] at wt; omega
    exact ⟨Nat.lt_of_not_ge fun le' => bigger.not_ge (width_mono le'), by omega⟩

/-- No uniform bound on waiting for a decrease, even if every input
can choose its own delay and reaching a settled range is also allowed. -/
theorem no_bounded_wait (R : Rank) (ends : SeesEnds R) (B r : ℕ) :
    ∃ x : ℕ, (∀ t ≤ r, B < orbit x t) ∧
      (∀ t, 0 < t → t ≤ r → ¬ R.cmp x (orbit x t)) := by
  obtain ⟨k,hk,all⟩ := finite_windows R.states
  let s := r + width B + 1 + (k+k+2*R.states^2)
  obtain ⟨x,_,_,above,miss⟩ := linear_delay (le_refl R.states) (all R le_rfl ends) hk B s
    (by dsimp [s]; omega) (by dsimp [s]; omega)
  have rs : r ≤ s := by dsimp [s]; omega
  exact ⟨x,fun t ht => (above t (ht.trans rs)).1,fun t ht le => miss t ht (le.trans rs)⟩

/-- A single linear factor and threshold work for all one-reader rankings
in a fixed state budget. The witnessing seed may depend on the reader. -/
theorem uniform_linear_delay (Q : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      ∀ R : Rank, R.states ≤ Q → SeesEnds R →
      ∃ x : ℕ, D*r ≤ width x ∧ width x ≤ 2*D*r ∧
        (∀ t ≤ r, B < orbit x t ∧ width (orbit x t) = width x+t) ∧
        (∀ t, 0 < t → t ≤ r → ¬ R.cmp x (orbit x t)) := by
  obtain ⟨k,hk,all⟩ := finite_windows Q
  refine ⟨horizon Q k,Nat.mul_pos (Nat.two_pow_pos _) (Nat.lcmUpto_pos _),?_⟩
  intro B
  refine ⟨max (k+k+2*Q^2) (width B+1),?_⟩
  intro r hr R budget ends
  exact linear_delay budget (all R budget ends) hk B r (by omega) (by omega)

end SmallMachineRank.Depth.UWindow
