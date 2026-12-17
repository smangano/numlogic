import SmallMachineRankDensity
import SmallMachineRankGuard
import SmallMachineRankTail
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Counting exposed windows in one arithmetic progression of seeds

The first N bits of every seed are fixed. Its higher part h ranges below
2^l, with no assumption about the distribution of legal h. At time t
classify by the actual number p of odd inputs. A window of b bits above
the seed has at most 8 * 2^(l-b) preimages for each given value and p.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic
open Low Basin

private theorem columns (n b : ℕ) (lt : n < 2^b) :
    value (low_columns n b) = n := by
  have h := value_bits (1*2^b+n)
  rw [bits_plus (by decide) lt,value_append,value_bits,low_columns,List.length_ofFn] at h
  rw [Nat.mul_one,Nat.one_mul] at h
  unfold low_columns
  omega

/-- A pattern ending in 1 cannot be completed by the artificial zeros
at the high end of a window. -/
theorem window_avoids {u : List Bool} {q m y g b : ℕ}
    (hu : u.getLast? = some true) (ge : m ≤ g) (lt : y / 2^g < 2^b)
    (miss : ¬ Guard.Padded u q m (bits y)) :
    Avoids (Guard.block u q) (low_columns (y / 2^g) b) := by
  intro w z e
  let r := low_columns (y%2^g) g
  let a := r ++ w
  let v := a ++ Guard.block u q
  have hv : v.getLast? = some true := by
    simp only [v,Guard.block,List.getLast?_append,hu,Option.or]
  have last : (v ++ bits (value z)).getLast? = some true := by
    by_cases pos : 0 < value z
    · rw [List.getLast?_append,bits_last pos]; rfl
    rw [show value z = 0 by omega,show bits 0 = [] by decide +kernel,List.append_nil]
    exact hv
  obtain ⟨x,_,hx⟩ := of_bits _ last
  have total := value_bits x
  have len : r.length = g := List.length_ofFn
  have split : v ++ z = r ++ low_columns (y / 2^g) b := by
    simp only [e,v,a,List.append_assoc]
  rw [hx,value_append,value_bits,← value_append,split,value_append,len,columns _ _ lt,
      show value r = y % 2^g from columns _ _ (Nat.mod_lt _ (Nat.two_pow_pos g)),
      Nat.mod_add_div] at total
  apply miss
  exact ⟨a,bits (value z),by rw [total,hx],by unfold a; rw [List.length_append,len]; omega⟩

/-- Compare the cleared iterate to exactly the same scale for every
candidate h, including the unknown parity choices after bit N. -/
private theorem sandwich {N t p x h : ℕ} (hx : x < 2^N) (size : t ≤ N+N)
    (gain : 2^t ≤ 3^p) (hp : tailOdds (x + 2^N*h) t = p) :
    let y := Nat.repeat (rule false) t (x + 2^N*h)
    let s := 3^p * 2^N
    s*h ≤ 2^t*y ∧ 2^t*y ≤ s*(h+2) := by
  have mul := tail_error_sharp (x+2^N*h) t
  rw [hp] at mul
  have tp : t ≤ 2*p := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.pow_mul]
    exact gain.trans (Nat.pow_le_pow_left (by decide) _)
  have err := (Nat.le_add_right _ _).trans
    (mul.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : t-p ≤ N))))
  dsimp only
  rw [tail_affine,hp,Nat.mul_add,← Nat.mul_assoc,Nat.mul_add]
  have := Nat.mul_le_mul_left (3^p) hx.le
  omega

private theorem cell_scale {N l t p b : ℕ} (cap : b ≤ l) (gain : 2^(t+b) ≤ 3^p) :
    ∃ g : ℕ, N+l ≤ g ∧
      (3^p*2^N)*2^(l-b+1) < 2^(t+g) ∧ 2^(t+g) ≤ (3^p*2^N)*2^(l-b+2) := by
  let d := Nat.log 2 (3^p)
  have le : t+b ≤ d := Nat.le_log_of_pow_le (by decide) gain
  have a : 2^d ≤ 3^p := Nat.pow_log_le_self _ (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have c : 3^p < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨N+l+(d-(t+b))+2,by omega,?_,?_⟩
  · apply Nat.lt_of_lt_of_eq
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right c (Nat.two_pow_pos N))
        (Nat.two_pow_pos (l-b+1)))
    rw [← Nat.pow_add,← Nat.pow_add]
    congr 1
    omega
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a))
    rw [← Nat.pow_add,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega

private theorem cell_small {s l b h t g y : ℕ}
    (cap : b ≤ l) (hh : h < 2^l) (high : 2^t*y ≤ s*(h+2))
    (scale : s*2^(l-b+1) < 2^(t+g)) :
    y / 2^g < 2^b := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  apply Nat.lt_of_mul_lt_mul_left (a:=2^t)
  have z := Nat.mul_lt_mul_of_pos_right scale (Nat.two_pow_pos b)
  rw [Nat.mul_assoc,← Nat.pow_add,show l-b+1+b=l+1 by omega,Nat.pow_succ] at z
  have := Nat.two_pow_pos l
  rw [Nat.mul_comm (2^b),← Nat.mul_assoc,← Nat.pow_add]
  exact Nat.lt_of_le_of_lt (high.trans (Nat.mul_le_mul_left s (by omega))) z

private theorem cell_gap {s l b h i t g y z : ℕ}
    (lo : s*h ≤ 2^t*y) (hi : 2^t*z ≤ s*(i+2))
    (scale : 2^(t+g) ≤ s*2^(l-b+2)) (same : y / 2^g = z / 2^g) :
    h < i + 2^(l-b+3) := by
  have d : y < z + 2^g := by
    have ym := Nat.mod_add_div y (2^g)
    rw [same] at ym
    have zm := Nat.mod_add_div z (2^g)
    have := Nat.mod_lt y (Nat.two_pow_pos g)
    omega
  have lt := Nat.mul_lt_mul_of_pos_left d (Nat.two_pow_pos t)
  rw [Nat.mul_add,← Nat.pow_add] at lt
  have up := (Nat.lt_of_le_of_lt lo lt).trans_le (Nat.add_le_add hi scale)
  rw [← Nat.mul_add] at up
  have ne := Nat.lt_of_mul_lt_mul_left up
  have := Nat.two_pow_pos (l-b)
  rw [Nat.pow_add (m:=l-b) (n:=2)] at ne
  rw [Nat.pow_add (m:=l-b) (n:=3)]
  omega


private theorem mod_unique {h i r : ℕ}
    (a : h < i+r) (b : i < h+r) (e : h%r = i%r) : h = i := by
  have z := Nat.mod_add_div h r
  have y := Nat.mod_add_div i r
  rcases Nat.lt_trichotomy (h/r) (i/r) with lt|eq|gt
  · have l := Nat.mul_le_mul_left r (by omega : h/r+1 ≤ i/r)
    rw [Nat.mul_succ] at l
    omega
  · rw [eq] at z
    omega
  have l := Nat.mul_le_mul_left r (by omega : i/r+1 ≤ h/r)
  rw [Nat.mul_succ] at l
  omega

/-- The density of missing a pattern in the fixed-width window,
multiplied by eight, bounds the fraction of bad high parts for this
particular (t,p). No independence assumption about the tail is used. -/
theorem bin_count {u : List Bool} {q N l t p b x : ℕ}
    (hu : u.getLast? = some true) (hx : x < 2^N)
    (size : t ≤ N+N) (cap : b ≤ l) (gain : 2^(t+b) ≤ 3^p)
    (bad : Finset ℕ)
    (fail : ∀ h ∈ bad, h < 2^l ∧ tailOdds (x+2^N*h) t = p ∧
      ¬ Guard.Padded u q (N+l) (bits (Nat.repeat (rule false) t (x+2^N*h)))) :
    bad.card ≤ countWords (Avoids (Guard.block u q)) b * 2^(l-b+3) := by
  classical
  let y := fun h => Nat.repeat (rule false) t (x+2^N*h)
  obtain ⟨g,ge,lo,hi⟩ := cell_scale (N:=N) cap gain
  let R := 2^(l-b+3)
  let W := fun h => low_columns (y h / 2^g) b
  let A := (words b).filter (Avoids (Guard.block u q))
  have sand (h) (hh : h ∈ bad) := sandwich hx size
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right t b)).trans gain)
    (fail h hh).2.1
  have small (h) (hh : h ∈ bad) : y h / 2^g < 2^b :=
    cell_small cap (fail h hh).1 (sand h hh).2 lo
  suffices bad.card ≤ (A ×ˢ Finset.range R).card by
    rw [Finset.card_product,Finset.card_range] at this
    exact this
  apply Finset.card_le_card_of_injOn (fun h => (W h, h % R))
  · intro h hh
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_words.mpr List.length_ofFn,
      window_avoids hu ge (small h hh) (fail h hh).2.2⟩,
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  intro i ha j hb eq
  have ev := congrArg Low.value (Prod.mk.inj eq).1
  unfold W at ev
  rw [columns _ _ (small i ha), columns _ _ (small j hb)] at ev
  exact mod_unique (cell_gap (sand i ha).1 (sand j hb).2 hi ev)
    (cell_gap (sand j hb).1 (sand i ha).2 hi ev.symm) (Prod.mk.inj eq).2

end SmallMachineRank.Entropy
