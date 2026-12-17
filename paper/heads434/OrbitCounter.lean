import OrbitReader
import OrbitPrefix
import OrbitPrecision
import OrbitForced

/-!
# A quadratic obstruction on actual Collatz orbits

The same transitive, well-founded comparison accepts aligned extensions
from arbitrarily large seeds at arbitrarily late times. This refutes a
linear rejection threshold universal over the shared words produced by
the map. The comparison need not cover other pairs or other times.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineU.EnvelopeLower SmallMachineRank.TailCounter
open CollatzDescent
open SmallMachineRegular (width)

/-- A genuine orbit extension with exactly a high ones on the seed.
The last zero of the shared word prevents inflating the parameter by
choosing an artificial cut. The factor equations record the run shape. -/
def Hit (R : Rel) (a s e h B : ℕ) :=
  ∃ x : ℕ, ∃ p : List Bool,
    (∀ i ≤ s+e, B < iterate x i) ∧
    p.getLast? = some false ∧
    bits x = p ++ List.replicate a true ∧
    bits (iterate x (s+e)) = p ++ List.replicate (a+e) true ∧
    h ≤ width x ∧ iterate x (s+e) = (2^e-1)*2^width x+x ∧
    (∃ u, x+1 = 2^s*u ∧ 3^s*u = 2^e*iterate x (s+e)+1) ∧
    R x (iterate x (s+e))

/-- Every solution of these run and gain equations above the width
cutoff is accepted, even if one chooses a different seed. -/
def Forced (R : Rel) (s e h : ℕ) :=
  ∀ x y u : ℕ, h ≤ width x → x+1 = 2^s*u → 3^s*u = 2^e*y+1 →
    y = (2^e-1)*2^width x+x → R x y

/-- In addition to the exact run of length a, the near-power condition
used by the original orbit lemma holds at the slightly smaller a−3. -/
def Examples (Q a E : ℕ) (R : Rel) :=
  ∃ s e : ℕ, E < e ∧ Nat.lcmUpto Q ∣ e ∧ Nat.lcmUpto Q ∣ s ∧
    2^s*2^e*2^e < 3^s ∧
    (4*2^(a-3))*3^s < (4*2^(a-3)+1)*(2^s*2^e*2^e) ∧
    ∃ h : ℕ, Forced R s e h ∧ ∀ B : ℕ, Hit R a s e h B

def header (n : ℕ) := [false,false] ++ blocks n n ++ List.replicate (height n) true

theorem header_last {n : ℕ} (hn : 0 < n) : (header n).getLast? = some true := by
  have ha : 0 < height n := Nat.mul_pos hn (Nat.succ_pos _)
  rw [header,List.getLast?_append,List.getLast?_replicate,ite_eq_right ha.ne']
  rfl

theorem forces_comparison {n H s e : ℕ} (hn : 0 < n) (he : 0 < e) (div : n+1 ∣ e)
    (pos : 0 < H) (hg : bits H = header n) (small : H < 2^width H)
    (big : 8*2^width H < 2^e)
    (lo : 4*2^width H*(2^s*2^e*2^e) < (4*H+3)*3^s)
    (hi : (4*H+1)*3^s < 4*2^width H*(2^s*2^e*2^e)) :
    Forced (compareRank n) s e (width H) := by
  intro x y u long seed step gain
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le long
  rw [hw] at gain
  obtain ⟨bot,top⟩ := forced_window big small lo hi seed step gain
  obtain ⟨c,hx⟩ := Nat.exists_eq_add_of_le bot
  have fits : c < 2^w := by rw [Nat.succ_mul] at top; omega
  have hy : y = ((2^e-1)*2^width H+H)*2^w+c := by rw [gain,hx,pow_add]; ring
  have hm : 0 < 2^e-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow he.ne')
  unfold compareRank
  rw [hx,hy,bits_plus pos fits,bits_plus (by positivity) fits,bits_plus hm small,
    show low_columns H (width H) = bits H from rfl,hg,header,Depth.unary_bits]
  have hit := compare_pair hn he div (low_columns c w)
  rw [List.replicate_add] at hit
  simpa only [List.append_assoc] using hit

theorem counterexample_budget {n Q : ℕ} (hn : 2 ≤ n) (fits : 9*n+22 ≤ Q) (E : ℕ) :
    Depth.Makes (9*n+22) (compareRank n) ∧
    Examples Q (height n) E (compareRank n) := by
  have np : 0 < n := by omega
  have ha : 3 ≤ height n := by
    unfold height
    exact le_trans (by decide : 3 ≤ 2*3) (Nat.mul_le_mul hn (by omega))
  obtain ⟨s,e,he,de,ds,lt,H,pos,hg,small,big,lo,hi,all⟩ :=
    prescribed_prefix _ (header_last np) _ E (Nat.lcmUpto_pos Q)
  have div : n+1 ∣ e := dvd_trans (Depth.divides_lcm (Nat.succ_pos n) (by omega)) de
  have forced := forces_comparison np (by omega : 0 < e) div pos hg small big lo hi
  refine ⟨compare_makes np,s,e,he,de,ds,lt,precision ha hg hi,width H,forced,?_⟩
  intro B
  obtain ⟨x,z,above,bx,by',long,gain,u,seed,step⟩ := all B
  let p := z ++ ([false,false] ++ blocks n n)
  have last : p.getLast? = some false := by
    unfold p
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
    rw [blocks,List.getLast?_append,List.getLast?_append,List.getLast?_append]
    rfl
  refine ⟨x,p,above,last,?_,?_,long,gain,⟨u,seed,step⟩,forced _ _ u long seed step gain⟩
  · rw [bx,header]; simp only [p,List.append_assoc]
  · rw [by',header,List.replicate_add]; simp only [p,List.append_assoc]

theorem actual_counterexample {n : ℕ} (hn : 2 ≤ n) (E : ℕ) :
    Depth.Makes (9*n+22) (compareRank n) ∧
    Examples (9*n+22) (height n) E (compareRank n) :=
  counterexample_budget hn le_rfl E

/-- For every large enough budget, the extension is aligned to all periods
through the full budget Q, including those above the reader's own cost. -/
theorem quadratic_for_every_budget (Q E : ℕ) (hq : 300 ≤ Q) :
    ∃ (q a : ℕ) (R : Rel), q ≤ Q ∧ Q^2 ≤ 100*(a-3) ∧
      Depth.Makes q R ∧ Examples Q a E R := by
  let n := (Q-22)/9
  have fits : 9*n+22 ≤ Q := by unfold n; omega
  have le : Q ≤ 10*n := by unfold n; omega
  have hn : 30 ≤ n := by unfold n; omega
  clear_value n
  refine ⟨9*n+22,height n,compareRank n,fits,?_,counterexample_budget (by omega) fits E⟩
  calc
    _ ≤ (10*n)^2 := Nat.pow_le_pow_left le _
    _ = 100*(n*n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold height; rw [Nat.mul_succ n n]; omega)

/-- No fixed slope, minimum state budget or lower bound on the time
restores universal rejection. Even the precision parameter a−3 is
quadratic in this family. -/
theorem no_linear_threshold (C Q₀ E : ℕ) :
    ∃ (Q a : ℕ) (R : Rel), Q₀ < Q ∧ C*Q < a-3 ∧ Q^2 ≤ 100*(a-3) ∧
      Depth.Makes Q R ∧ Examples Q a E R := by
  let n := 10*C + Q₀ + 22
  have hn : 22 ≤ n := by unfold n; omega
  have hn' : 10*C < n := by unfold n; omega
  have hb : Q₀ < n := by unfold n; omega
  clear_value n
  have hq : 9*n+22 ≤ 10*n := by omega
  have half : n*n ≤ height n-3 := by unfold height; rw [Nat.mul_succ n n]; omega
  refine ⟨9*n+22,height n,compareRank n,by omega,?_,?_,
    actual_counterexample (by omega : 2 ≤ n) E⟩
  · calc
      _ ≤ C*(10*n) := Nat.mul_le_mul_left _ hq
      _ = (10*C)*n := by ring
      _ < n*n := Nat.mul_lt_mul_of_pos_right hn' (by omega)
      _ ≤ _ := half
  · calc
      _ ≤ (10*n)^2 := Nat.pow_le_pow_left hq _
      _ = 100*(n*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ half

end SmallMachineRank.OrbitMarker
