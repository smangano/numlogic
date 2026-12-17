import SmallMachineRankLookahead
import SmallMachineRankCoverage
import SmallMachineRankAssemble

/-!
# One-tick support is impossible

A low-aligned finite-state well-founded comparison cannot even contain
all the one-tick drops of the lookahead order above a fixed cutoff.
The comparison may declare additional drops. Its transitivity turns a
chain of one-tick drops into the forbidden comparison at a fixed time.
-/
namespace SmallMachineRank.Entropy.Lookahead
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low
open Finset

/-- Any numerical drop in the window makes the lookahead rank drop
at the very first step. The next seed loses at most one bit. -/
theorem immediate {x j : ℕ} (le : j ≤ width x)
    (drop : Nat.repeat (rule false) j x < x) : R x (rule false x) := by
  obtain ⟨bound,hit,best⟩ := rank_spec x
  have small := (best j le).1.trans_lt drop
  have p : 0 < (rank x).2 := by
    by_contra! h
    rw [show (rank x).2 = 0 by omega,Nat.repeat] at hit
    omega
  have wid := (collatz_unit x).2
  obtain ⟨h,g⟩ := (rank_spec (rule false x)).2.2 ((rank x).2-1) (by omega)
  rw [show (rank x).2 = 1 + ((rank x).2-1) by omega,repeat_add] at hit
  change Nat.repeat (rule false) ((rank x).2-1) (rule false x) = (rank x).1 at hit
  rw [hit] at h g
  rw [R,Prod.lex_def]
  omega

private theorem div_repeat (m H : ℕ) :
    Nat.repeat (rule false) m (H*2^m) = H := by
  induction m with
  | zero => simp [Nat.repeat]
  | succ m ih =>
    rw [Nat.pow_succ,Nat.add_comm m 1,repeat_add,← Nat.mul_assoc]
    have step : Nat.repeat (rule false) 1 (H*2^m*2) = H*2^m := by
      change rule false (H*2^m*2) = _
      rw [rule,if_pos (by omega)]
      omega
    rw [step,ih]

private theorem even_tail {x a m : ℕ} (size : a+m ≤ width x)
    (par : (parity x (a+m)).drop a = parity 0 m) :
    width (Nat.repeat (rule false) (a+m) x) + m ≤ width x + a := by
  rw [parity_append,List.drop_append,parity_length,Nat.sub_self,
      List.drop_eq_nil_of_le (by simp),List.nil_append,List.drop_zero] at par
  have eq := (parity_iff _ _ _).mp par
  rw [Nat.zero_mod] at eq
  obtain ⟨H,e⟩ := Nat.dvd_of_mod_eq_zero eq
  rw [Nat.mul_comm] at e
  have roof := width_ceiling collatz_unit x a
  have base := width_floor collatz_unit x a
  rw [e] at roof base
  rw [repeat_add,e,div_repeat]
  by_cases hz : H = 0
  · rw [hz,width,if_pos rfl]
    omega
  have w := width_plus (Nat.pos_of_ne_zero hz) (Nat.two_pow_pos m)
  rw [Nat.add_zero] at w
  omega

/-- Long prescribed halving blocks can be placed before the high
bits are chosen. They force consecutive one-tick lookahead drops. -/
private theorem chain {x a m : ℕ} (size : a+m ≤ width x) (many : 2*a < m)
    (par : (parity x (a+m)).drop a = parity 0 m)
    (i : ℕ) (hi : i ≤ a) :
    R (Nat.repeat (rule false) i x) (Nat.repeat (rule false) (i+1) x) := by
  have bound := even_tail size par
  have floor := width_floor collatz_unit x i
  have lt : Nat.repeat (rule false) (a+m) x < Nat.repeat (rule false) i x := by
    by_contra! h
    have := width_mono h
    omega
  rw [show a+m = i + (a+m-i) by omega,repeat_add] at lt
  exact immediate (by omega) lt

private theorem mark_at {u : List Bool} {q B L t N z p : ℕ}
    (hu : u.getLast? = some true) (hz : z < 2^N)
    (ht : t ≤ N) (room : L = stride (Guard.block u q).length * (B+4))
    (count : tailOdds z t = p) (gain : 2^(t+L) ≤ 3^p) :
    ∃ j < 2^L, ∀ h < 2^(L+B), h % 2^L = j →
      Guard.Padded u q (N+(L+B)) (bits (Nat.repeat (rule false) t (z+2^N*h))) := by
  classical
  let P := Guard.block u q
  have len : 0 < P.length := by
    obtain ⟨w,ew⟩ := List.getLast?_eq_some_iff.mp hu
    simp [P,Guard.block,ew]
  let good (h : ℕ) := Guard.Padded u q (N+(L+B))
    (bits (Nat.repeat (rule false) t (z+2^N*h)))
  let bad := (range (2^(L+B))).filter (fun h => ¬good h)
  have cost := bin_count (q:=q) hu hz (t:=t) (by omega) (by omega : L ≤ L+B)
    gain bad (by
      intro h hh
      obtain ⟨cap,miss⟩ := mem_filter.mp hh
      refine ⟨mem_range.mp cap,?_,miss⟩
      have eq := congrArg (List.take t) (append_high z N h)
      rw [parity_take _ ht,parity_take _ ht] at eq
      rw [← count,← parity_count,← parity_count,eq])
  rw [show L+B-L=B by omega,Nat.mul_comm (Basin.countWords _ _)] at cost
  have budget := half_groups P len (B+4)
  change 2^(B+4)*Basin.countWords _ _ ≤ _ at budget
  rw [← room,Nat.pow_succ 2 (B+3),Nat.mul_comm _ 2,Nat.mul_assoc] at budget
  have rare : bad.card < 2^L := by
    have := Nat.two_pow_pos L
    unfold P at budget
    omega
  let lost := bad.image (fun h => h % 2^L)
  have free : ¬range (2^L) ⊆ lost := by
    intro sub
    have h := (card_le_card sub).trans card_image_le
    rw [card_range] at h
    exact (Nat.not_le_of_lt rare) h
  obtain ⟨j,hj,out⟩ := Finset.not_subset.mp free
  refine ⟨j,mem_range.mp hj,?_⟩
  intro h hh eq
  by_contra absent
  exact out (mem_image.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr hh,absent⟩,eq⟩)

theorem build_word {u : List Bool} {q B L t a X : ℕ} {S : Rel}
    (hu : u.getLast? = some true) (hx : X < 2^a)
    (correct : Corrections S u q B a X)
    (ht : t ≤ a) (room : L = stride (Guard.block u q).length * (B+4))
    (gain : 2^(t+L) ≤ 3^tailOdds X t) {r : ℕ} (w : List Bool) (lenw : w.length = r) :
    ∃ x : ℕ, 3*a+r < width x ∧ width x ≤ 3*a+1+r+L+B ∧
      (parity x (3*a+1+r)).drop (3*a+1) = w ∧
      (∀ i ≤ a, R (Nat.repeat (rule false) i x) (Nat.repeat (rule false) (i+1) x)) ∧
      ¬ S x (Nat.repeat (rule false) t x) := by
  let m := 2*a+1
  let N := a+(m+r)
  obtain ⟨k,hk,par⟩ := realize X a hx (parity 0 m ++ w)
  rw [List.length_append,parity_length,lenw] at hk par
  let z := X + 2^a*k
  have count : tailOdds z t = tailOdds X t := by
    have e := congrArg (List.take t) (append_high X a k)
    rw [parity_take _ ht,parity_take _ ht] at e
    rw [← parity_count,← parity_count]
    exact congrArg (List.count true) e
  obtain ⟨j,hj,mark⟩ := mark_at (q:=q) hu (digit_bound hx hk) (by omega : t ≤ a+(m+r))
    room count gain
  obtain ⟨p,lp,vp⟩ := word_value hk
  obtain ⟨s,ls,vs⟩ := word_value hj
  obtain ⟨b,lb,_,_,len,exclude⟩ := correct (p ++ s)
  let x := X + 2^a*(value (p ++ s) + 2^(p ++ s).length * value b)
  let h := j + 2^L * value b
  have high : h < 2^(L+B) :=
    digit_bound hj (Nat.lt_of_lt_of_le (value_bound b) (Nat.pow_le_pow_right (by decide) lb))
  have low : h % 2^L = j := by simp [h,Nat.mod_eq_of_lt hj]
  have eq : x = X + 2^a*k + 2^N*h := by
    unfold x h N
    rw [value_append,lp,vp,vs,List.length_append,lp,ls,
        Nat.pow_add 2 a (m+r),Nat.pow_add 2 (m+r) L,Nat.add_assoc k,
        Nat.mul_assoc (2^(m+r)),← Nat.mul_add,Nat.mul_add (2^a) k,
        ← Nat.mul_assoc,← Nat.add_assoc]
  change width x = _ at len
  rw [List.length_append,lp,ls] at len
  have big : 3*a+r < width x := by unfold m at len; omega
  have e : parity x (a+m+r) = (parity X a ++ parity 0 m) ++ w := by
    unfold N at eq
    rw [eq,Nat.add_assoc a m r,append_high,par,List.append_assoc]
  refine ⟨x,big,by unfold m at len; omega,?_,?_,?_⟩
  · rw [show 3*a+1=a+m by unfold m; omega,e,List.drop_append,
        List.length_append,parity_length,parity_length,Nat.sub_self,
        List.drop_eq_nil_of_le (by simp),List.nil_append,List.drop_zero]
  · apply chain (m:=m) (by unfold m; omega) (by unfold m; omega)
    have pfx := congrArg (List.take (a+m)) e
    rw [parity_take _ (by omega),List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp)] at pfx
    rw [pfx,List.drop_append,parity_length,Nat.sub_self,
        List.drop_eq_nil_of_le (by simp),List.nil_append,List.drop_zero]
  · apply exclude
    · apply width_pos.mp
      have := width_floor collatz_unit x t
      omega
    obtain ⟨v,w,e,gap⟩ := mark h high low
    refine ⟨v,w,?_,show width x ≤ v.length by omega⟩
    rwa [eq]

/-- Every fixed sound low-aligned reader misses a one-step drop of
this one fixed lookahead comparison at arbitrarily large seeds.
No restriction is placed on what other drops it declares. -/
theorem unsupported {S : Rel} (reg : Regular S) (tr : Trans S) (wf : WellFounded (Edge S))
    (cut : ℕ) : ∃ z : ℕ, cut < z ∧ cut < rule false z ∧
      R z (rule false z) ∧ ¬ S z (rule false z) := by
  obtain ⟨q,D,ok⟩ := reg
  obtain ⟨u,hu,B,_,family⟩ := right_family D ok wf
  let L := stride (Guard.block u q).length * (B+4)
  let t := 4*L + 32*(B+1)
  obtain ⟨V,c,j,lo,_,hc,small,_,early,hit,_,hx,correct⟩ := family (t+width cut)
  let a := V+u.length
  let X := (value u+1)*2^V-c
  have gain : 2^(t+L) ≤ 3^tailOdds X t := by
    apply Nat.le_trans _ (initial_gain (H:=value u + 1) (by omega) hc small hit
      (by unfold t; omega : 32*(j+1) ≤ t) (by omega))
    exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  obtain ⟨x,big,_,_,steps,miss⟩ := build_word (a:=a) (X:=X) (q:=q) (B:=B) hu hx correct
    (by unfold a; omega) rfl gain [] (r:=0) rfl
  let f := fun i => Nat.repeat (rule false) i x
  have above (i : ℕ) (hi : i ≤ t) : cut < f i := by
    by_contra! le
    have := width_mono le
    have h := width_floor collatz_unit x i
    unfold f at this
    unfold a at big
    omega
  have pos (i : ℕ) (hi : i ≤ t) : 0 < f i := Nat.lt_of_le_of_lt (Nat.zero_le _) (above i hi)
  by_contra! support
  have each (i : ℕ) (hi : i < t) : S (f i) (f (i+1)) :=
    support (f i) (above i hi.le) (above (i+1) hi) (steps i (by unfold a; omega))
  have all (i : ℕ) (hi : i ≤ t) (pi : 0 < i) : S x (f i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i = 0
      · subst i; exact each 0 hi
      exact tr _ _ _ (pos 0 (by omega)) (pos i (by omega)) (pos (i+1) hi)
        (ih (by omega) (by omega)) (each i hi)
  exact miss (all t le_rfl (by unfold t; omega))

end SmallMachineRank.Entropy.Lookahead
