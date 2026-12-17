import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find

/-!
# Fixed ends for a positive-density regular language

Read each binary word from its low end. If a positive fraction of words
are accepted at arbitrarily large lengths, every finite block occurs
somewhere in an accepted word. This forces an accessible region in
which every state can still reach acceptance.

The sets of states reachable in exactly i steps eventually repeat.
On one repeated set choose a word of minimum image size. It restores the
same image after every intervening word of length divisible by the period.
This yields a fixed prefix length and a single fixed accepting suffix.
-/
namespace SmallMachineRank.Basin

def words (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

@[simp] theorem mem_words {w : List Bool} {n : ℕ} : w ∈ words n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    exact List.length_ofFn
  rintro rfl
  exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩

@[simp] theorem card_words (n : ℕ) : (words n).card = 2^n := by
  rw [words,Finset.card_image_of_injective _ List.ofFn_injective,
      Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

noncomputable def countWords (P : List Bool → Prop) (n : ℕ) : ℕ := by
  classical
  exact ((words n).filter P).card

def Dense (P : List Bool → Prop) : Prop :=
  ∃ e : ℕ, 0 < e ∧ ∀ N, ∃ n ≥ N, 2^n ≤ e * countWords P n

variable {σ : Type*} (step : σ → Bool → σ) (init : σ) (accept : σ → Prop)

def accepts (w : List Bool) : Prop := accept (w.foldl step init)

def Avoids (b w : List Bool) : Prop :=
  ∀ a z : List Bool, w ≠ a ++ b ++ z

/-- In each of i disjoint blocks, at least the choice b is lost.
The final r bits are unrestricted. -/
theorem avoid_count (b : List Bool) (i r : ℕ) :
    countWords (Avoids b) (b.length*i+r) ≤ (2^b.length-1)^i * 2^r := by
  classical
  induction i with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul,countWords]
    rw [← card_words]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  | succ i ih =>
    let k := b.length
    let n := k*i+r
    let U := (words k).erase b
    let V := (words n).filter (Avoids b)
    have split : (words (k+n)).filter (Avoids b) ⊆
        (U ×ˢ V).image (fun p => p.1 ++ p.2) := by
      intro w hw
      obtain ⟨len,ok⟩ := Finset.mem_filter.mp hw
      rw [mem_words] at len
      refine Finset.mem_image.mpr ⟨(w.take k,w.drop k),Finset.mem_product.mpr ⟨?_,?_⟩,
        List.take_append_drop _ _⟩
      · refine Finset.mem_erase.mpr ⟨?_,mem_words.mpr (by dsimp; rw [List.length_take]; omega)⟩
        intro e
        apply ok [] (w.drop k)
        change w.take k = b at e
        rw [List.nil_append,← e,List.take_append_drop]
      · refine Finset.mem_filter.mpr ⟨mem_words.mpr (by dsimp; rw [List.length_drop]; omega),?_⟩
        intro a z h
        change w.drop k = a ++ b ++ z at h
        apply ok (w.take k ++ a) z
        rw [List.append_assoc (w.take k),List.append_assoc (w.take k),← h,List.take_append_drop]
    have h := (Finset.card_le_card split).trans Finset.card_image_le
    rw [Finset.card_product] at h
    have cu : U.card = 2^k-1 := by
      rw [Finset.card_erase_of_mem (mem_words.mpr rfl),card_words]
    rw [cu] at h
    rw [show b.length*(i+1)+r = k+n by unfold n k; rw [Nat.mul_succ]; omega,
      Nat.pow_succ',Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ ih)

/-- Keep the first two terms of the binomial expansion. -/
private theorem loss (a i : ℕ) : (a+i)*a^i ≤ a*(a+1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (a+(i+1))*a ≤ (a+i)*(a+1) := by
      rw [← Nat.add_assoc,Nat.succ_mul,Nat.mul_succ]
      omega
    calc
      _ = ((a+(i+1))*a)*a^i := by rw [Nat.pow_succ',Nat.mul_assoc]
      _ ≤ (a+i)*(a+1)*a^i := Nat.mul_le_mul_right _ h
      _ = (a+i)*a^i*(a+1) := Nat.mul_right_comm _ _ _
      _ ≤ a*(a+1)^i*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem dense_factor {P : List Bool → Prop} (dense : Dense P) (b : List Bool) :
    ∃ a z : List Bool, P (a ++ b ++ z) := by
  classical
  by_contra none
  obtain ⟨e,_,many⟩ := dense
  let c := b ++ [true]
  let a := 2^c.length-1
  have pos : 0 < a := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by simp [c]))
  let i := a*e
  obtain ⟨n,le,h⟩ := many (c.length*i)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  have small : countWords P (c.length*i+r) ≤ a^i*2^r := by
    refine le_trans ?_ (avoid_count c i r)
    unfold countWords
    apply Finset.card_le_card
    intro w hw
    obtain ⟨len,ok⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨len,?_⟩
    rintro u z rfl
    exact none ⟨u,[true] ++ z,by simpa only [c,List.append_assoc] using ok⟩
  have h' := h.trans (Nat.mul_le_mul_left e small)
  rw [Nat.pow_add,Nat.pow_mul,← Nat.mul_assoc] at h'
  have le' := Nat.le_of_mul_le_mul_right h' (Nat.two_pow_pos _)
  have lt : a*(2^c.length)^i < (a+i)*a^i := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a le')
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by unfold i; omega) (Nat.pow_pos pos)
  have h'' := loss a i
  rw [show a+1 = 2^c.length by unfold a; have := Nat.two_pow_pos c.length; omega] at h''
  exact (Nat.not_lt_of_ge h'') lt

/-- Every further input can be completed to acceptance. -/
def Live (s : σ) : Prop :=
  ∀ v : List Bool, ∃ z : List Bool, accepts step s accept (v ++ z)

theorem live_closed {s : σ} (h : Live step accept s) (v : List Bool) :
    Live step accept (v.foldl step s) := by
  intro w
  obtain ⟨z,hz⟩ := h (v ++ w)
  exact ⟨z,by simpa only [accepts,List.append_assoc,List.foldl_append] using hz⟩

/-- Without a reachable live state, a single word prevents acceptance
from every reachable state. Append a disabling extension for the next
state. The earlier states remain disabled under any further extension. -/
private theorem killing_word
    (none : ¬∃ p : List Bool, Live step accept (p.foldl step init)) (states : List σ) :
    ∃ b : List Bool, ∀ s ∈ states, (∃ p : List Bool, p.foldl step init = s) →
      ∀ z : List Bool, ¬accepts step s accept (b ++ z) := by
  classical
  induction states with
  | nil => exact ⟨[],by simp⟩
  | cons s ss ih =>
    obtain ⟨b,kill⟩ := ih
    have extra : ∃ v : List Bool, (∃ p : List Bool, p.foldl step init = s) →
        ∀ z : List Bool, ¬accepts step s accept (b ++ v ++ z) := by
      by_cases reach : ∃ p : List Bool, p.foldl step init = s
      · obtain ⟨p,rfl⟩ := reach
        have dead : ¬Live step accept ((p ++ b).foldl step init) := fun h => none ⟨_,h⟩
        unfold Live at dead
        obtain ⟨v,hv⟩ := not_forall.mp dead
        refine ⟨v,fun _ z hz => hv ⟨z,?_⟩⟩
        simpa only [accepts,List.foldl_append] using hz
      exact ⟨[],fun h => False.elim (reach h)⟩
    obtain ⟨v,hv⟩ := extra
    refine ⟨b ++ v,?_⟩
    intro t ht reach z
    rcases List.mem_cons.mp ht with rfl | mem
    · exact hv reach z
    rw [List.append_assoc]
    exact kill _ mem reach (v ++ z)

theorem dense_live [Fintype σ] (dense : Dense (accepts step init accept)) :
    ∃ p : List Bool, Live step accept (p.foldl step init) := by
  classical
  by_contra none
  obtain ⟨b,hb⟩ := killing_word step init accept none (Finset.univ : Finset σ).toList
  obtain ⟨a,z,h⟩ := dense_factor dense b
  apply hb (a.foldl step init) (by simp) ⟨a,rfl⟩ z
  simpa only [accepts,List.foldl_append] using h

private noncomputable def reach (s : σ) (i : ℕ) : Finset σ := by
  classical
  exact (words i).image (fun w => w.foldl step s)

private theorem mem_reach {s t : σ} {i : ℕ} :
    t ∈ reach step s i ↔ ∃ w : List Bool, w.length = i ∧ w.foldl step s = t := by
  classical
  simp only [reach,Finset.mem_image,mem_words]

/-- A repeated set at lengths i and i+D is closed under each word of
length D and therefore under words of all lengths divisible by D. -/
private theorem period [Fintype σ] (s : σ) :
    ∃ i D : ℕ, 0 < D ∧ ∀ v : List Bool, D ∣ v.length →
      ∀ t ∈ reach step s i, v.foldl step t ∈ reach step s i := by
  have rep : ∃ i j, i < j ∧ reach step s i = reach step s j := by
    obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (reach step s)
    rcases Nat.lt_or_gt_of_ne h with lt | gt
    · exact ⟨i,j,lt,e⟩
    exact ⟨j,i,gt,e.symm⟩
  obtain ⟨i,j,lt,e⟩ := rep
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have one (v : List Bool) (len : v.length = D) (t) (ht : t ∈ reach step s i) :
      v.foldl step t ∈ reach step s i := by
    obtain ⟨w,hw,rfl⟩ := (mem_reach step).mp ht
    rw [e,mem_reach]
    exact ⟨w ++ v,by rw [List.length_append,hw,len],List.foldl_append⟩
  refine ⟨i,D,by omega,?_⟩
  rintro v ⟨k,len⟩
  induction k generalizing v with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : v.length = 0)]
    exact fun t ht => ht
  | succ k ih =>
    intro t ht
    rw [Nat.mul_succ] at len
    have first := one (v.take D) (by rw [List.length_take]; omega) t ht
    have h := ih (v.drop D) (by rw [List.length_drop]; omega) _ first
    rwa [← List.foldl_append,List.take_append_drop] at h

private noncomputable def advance (A : Finset σ) (w : List Bool) : Finset σ := by
  classical
  exact A.image (fun s => w.foldl step s)

/-- A minimum image is restored after every word taking A into itself.
No synchronization of the individual states is required. -/
private theorem restore (A : Finset σ) :
    ∃ w : List Bool, ∀ v : List Bool, (∀ s ∈ A, v.foldl step s ∈ A) →
      advance step A (v ++ w) = advance step A w := by
  classical
  have ex : ∃ n : ℕ, ∃ w : List Bool, (advance step A w).card = n :=
    ⟨_,[],rfl⟩
  obtain ⟨w,hw⟩ := Nat.find_spec ex
  refine ⟨w,fun v hv => Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨_,hv s hs,List.foldl_append.symm⟩
  rw [hw]
  exact Nat.find_min' ex ⟨v ++ w,rfl⟩

/-- The same high bits z work for every intervening word whose length
is divisible by D. Its bits may affect the low prefix u, whose length
was fixed before the intervening word was chosen. -/
theorem dense_prefix [Fintype σ]
    (canonical : ∀ w, accepts step init accept w → w.getLast? = some true)
    (dense : Dense (accepts step init accept)) :
    ∃ a D : ℕ, 0 < D ∧ ∃ z : List Bool, z.getLast? = some true ∧
      ∀ v : List Bool, D ∣ v.length → ∃ u : List Bool, u.length = a ∧
        accepts step init accept (u ++ v ++ z) := by
  classical
  obtain ⟨p,live⟩ := dense_live step init accept dense
  let s := p.foldl step init
  obtain ⟨i,D,pos,closed⟩ := period step s
  obtain ⟨w,reset⟩ := restore step (reach step s i)
  let l := List.replicate i false
  have hl : l.foldl step s ∈ reach step s i :=
    (mem_reach step).mpr ⟨l,List.length_replicate,rfl⟩
  let t := w.foldl step (l.foldl step s)
  have ht : t ∈ advance step (reach step s i) w := Finset.mem_image.mpr ⟨_,hl,rfl⟩
  -- Append one extra bit before completing to guarantee a nonempty suffix.
  obtain ⟨b,hb⟩ := live (l ++ w ++ [true])
  let z := w ++ [true] ++ b
  have last : z.getLast? = some true := by
    have acc : accepts step init accept ((p ++ l) ++ z) := by
      simpa only [accepts,z,List.foldl_append] using hb
    have h := canonical _ acc
    rw [List.getLast?_append] at h
    cases e : z.getLast? with
    | none =>
      have := List.getLast?_eq_none_iff.mp e
      simp [z] at this
    | some c => rwa [e] at h
  refine ⟨p.length+i,D,pos,z,last,?_⟩
  intro v hv
  rw [← reset v (closed v hv)] at ht
  obtain ⟨r,hr,e⟩ := Finset.mem_image.mp ht
  obtain ⟨u,len,rfl⟩ := (mem_reach step).mp hr
  refine ⟨p ++ u,by rw [List.length_append,len],?_⟩
  change (v ++ w).foldl step (u.foldl step s) = t at e
  rw [List.foldl_append] at e
  simp only [accepts,z,List.foldl_append]
  rw [show p.foldl step init = s from rfl,e]
  simpa only [accepts,List.foldl_append,s,t] using hb

end SmallMachineRank.Basin
