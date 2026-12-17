import LevelTwoAlign
import LevelTwoBits
import LevelTwoOrbit
import DepthWidthCap

/-!
# Level 2: widths and windows at both ends

The observation restriction applies only between unequal widths. A reader
may compare all bits inside a width, and is always required to be a
transitive well-founded rational comparison. The low window may depend
on the width. Its size changes the seeds, but does not enter the time cap.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width width_pos)
open SmallMachineU (mersenne_width_input)
open SmallMachineU.EnvelopeLower CollatzDescent

/-- Equal observations on one tape. The canonical spelling is low bit first.
Take and drop use the entire word when a window exceeds its width. -/
def SameEnds (k : ℕ) (low : ℕ → ℕ) (x u : ℕ) : Prop :=
  width x = width u ∧
  (bits x).take (low (width x)) = (bits u).take (low (width u)) ∧
  (bits x).drop (width x - k) = (bits u).drop (width u - k)

/-- On unequal widths the answer is invariant under replacing both inputs
by positive integers with the same respective observations. -/
def EndsOnly (k : ℕ) (low : ℕ → ℕ) (R : Rank) : Prop :=
  ∀ x y u v : ℕ, 0 < x → 0 < y → 0 < u → 0 < v → width x ≠ width y →
    SameEnds k low x u → SameEnds k low y v → R.cmp x y → R.cmp u v

def endLimit (Q k : ℕ) := (2^(k+1)-1) * Nat.lcmUpto Q

/-- Eventually the bottom window omits at least g of the most significant
positions. These positions may include the entire high window. -/
def Leaves (low : ℕ → ℕ) (g : ℕ) : Prop :=
  ∃ n₀, ∀ n ≥ n₀, low n + g ≤ n

private theorem as_ones {low : ℕ → ℕ} {n k x : ℕ} (hk : 0 < k) (kn : k ≤ n)
    (bn : low n ≤ n) (lo : (2^k-1)*2^(n-k) ≤ x) (hi : x < 2^n)
    (bl : x % 2^(low n) = 2^(low n)-1) :
    0 < x ∧ width x = n ∧ SameEnds k low x (2^n-1) := by
  obtain ⟨pos,size,bot,top⟩ := edge_bits hk kn bn lo hi bl
  refine ⟨pos,size,?_⟩
  unfold SameEnds
  rw [size,mersenne_width_input,unary_bits,List.take_replicate,min_eq_left bn,
    List.drop_replicate,show n-(n-k) = k by omega,bot,top]
  exact ⟨rfl,rfl,rfl⟩

/-- An aligned gain cannot be accepted if both integers look like the
all-ones words of their respective lengths. -/
theorem reject_ends {x y Q k a e : ℕ} {low : ℕ → ℕ} {R : Rank}
    (budget : R.states ≤ Q) (uses : EndsOnly k low R)
    (long : 2*Q^2 ≤ a) (gain : 0 < e) (div : Nat.lcmUpto Q ∣ e)
    (hx : 0 < x) (hy : 0 < y) (wx : width x = a) (wy : width y = a+e)
    (sx : SameEnds k low x (2^a-1)) (sy : SameEnds k low y (2^(a+e)-1)) :
    ¬R.cmp x y := by
  intro hit
  have wu : 0 < 2^a-1 := width_pos.mp (by rw [mersenne_width_input,← wx]; exact width_pos.mpr hx)
  have wv : 0 < 2^(a+e)-1 := width_pos.mp (by rw [mersenne_width_input]; omega)
  have seen := uses x y _ _ hx hy wu wv (by omega) sx sy hit
  obtain ⟨⟨reader,ok⟩,wf,tr⟩ := R.ok
  exact Tail.rejects_quadratic (p := []) reader ok wf tr
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left budget 2)).trans long)
    gain (fun d hd cap => dvd_trans (divides_lcm hd (cap.trans budget)) div)
    wu wv (unary_bits a) (unary_bits (a+e)) seen

/-- Choose a depth before specifying either the bottom window or the
cutoff. The gain is measured in bits. The same orbit pair defeats all
eligible readers with those windows. -/
theorem end_misses (Q k : ℕ) (hk : 0 < k) :
    ∃ s e : ℕ, 0 < s ∧ s ≤ endLimit Q k ∧ 0 < e ∧ Nat.lcmUpto Q ∣ e ∧
      ∀ low : ℕ → ℕ, Leaves low (k+1+2*endLimit Q k) →
      ∀ B : ℕ, ∃ x : ℕ, (∀ i ≤ s, B < iterate x i) ∧
        width (iterate x s) = width x + e ∧
        ∀ R : Rank, R.states ≤ Q → EndsOnly k low R → ¬R.cmp x (iterate x s) := by
  have hn : 3 ≤ 2^(k+1)-1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k+1 by omega)
    omega
  obtain ⟨s,e,hs,cap,he,div,lo,hi⟩ := aligned_ticks _ _ hn (Nat.lcmUpto_pos Q)
  change s ≤ endLimit Q k at cap
  refine ⟨s,e,hs,cap,he,div,?_⟩
  rintro low ⟨n₀,room⟩ B
  let C := B+n₀+2*Q^2
  obtain ⟨x,a,large,kn,_,above,xl,xh,yl,yh,bot⟩ :=
    window_orbit_all hk lo hi 0 C
  have first := room a (by unfold C at large; omega)
  have last := room (a+e) (by unfold C at large; omega)
  obtain ⟨hx,wx,sx⟩ := as_ones (low := low) hk kn (by omega) xl xh
    (bot (low a) (by omega)).1
  have wy := (edge_bits (n := a+e) (b := 0) hk (by omega) (by omega) yl yh
    (bot 0 (Nat.zero_le _)).2).2.1
  have step := (width_gap x s).1
  have es : e ≤ s := by omega
  obtain ⟨hy,_,sy⟩ := as_ones (low := low) (n := a+e) hk (by omega) (by omega) yl yh
    (bot (low (a+e)) (by omega)).2
  refine ⟨x,fun i h => Nat.lt_of_le_of_lt (by dsimp [C]; omega) (above i h),by omega,?_⟩
  intro R ok uses
  exact reject_ends ok uses (by dsimp [C] at large; omega) he div hx hy wx wy sx sy

/-- Fixed windows of any size on the low end, including size zero. -/
theorem fixed_end_misses (Q k : ℕ) (hk : 0 < k) :
    ∃ s : ℕ, 0 < s ∧ s ≤ endLimit Q k ∧ ∀ b B : ℕ, ∃ x : ℕ,
      (∀ i ≤ s, B < iterate x i) ∧ width x < width (iterate x s) ∧
      ∀ R : Rank, R.states ≤ Q → EndsOnly k (fun _ => b) R → ¬R.cmp x (iterate x s) := by
  obtain ⟨s,e,hs,cap,he,_,all⟩ := end_misses Q k hk
  refine ⟨s,hs,cap,?_⟩
  intro b B
  obtain ⟨x,above,eq,miss⟩ :=
    all (fun _ => b) ⟨b+(k+1+2*endLimit Q k), fun _ h => h⟩ B
  exact ⟨x,above,by omega,miss⟩

/-- A small fixed-window example. Eighteen bits become twenty-four.
The gap of six is invisible to every eligible three-state comparison. -/
theorem ten_step_miss :
    iterate 229375 10 = 13226975 ∧ width 229375 = 18 ∧ width 13226975 = 24 ∧
    ∀ R : Rank, R.states ≤ 3 → EndsOnly 2 (fun _ => 5) R → ¬R.cmp 229375 13226975 := by
  obtain ⟨hx,wx,sx⟩ := as_ones (k := 2) (low := fun _ => 5) (n := 18) (x := 229375)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hy,wy,sy⟩ := as_ones (k := 2) (low := fun _ => 5) (n := 24) (x := 13226975)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by decide +kernel,wx,wy,?_⟩
  intro R budget uses
  apply reject_ends (a := 18) (e := 6) budget uses (by decide) (by decide) _ hx hy wx wy sx sy
  rw [Nat.lcmUpto_eq_prod_pow_log]
  decide +kernel

end SmallMachineRank.Depth
