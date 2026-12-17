import SmallMachineRankDensity
import SmallMachineRankMerge
import SmallMachineRankLead

/-!
# A binary regular set of positive upper density meets the 3x−1 basin of 1

This is the minus-sign basin assertion of fourier_wren, rStation 64,
Corollary 21. The proof here uses a common extension of *all* prefixes
of a fixed length. The accepting prefix is chosen only after the rest
of the input is fixed. The arithmetic and the finite-state arguments
use no hypothesis on the fate of a general orbit.
-/
namespace SmallMachineRank.Basin
open SmallMachineRegular SmallMachineU.EnvelopeLower Low

/-- Read a value on exactly n wires, including any zero padding. -/
private theorem word_of_lt {x n : ℕ} (small : x < 2^n) :
    ∃ w : List Bool, w.length = n ∧ value w = x := by
  have h := value_bits (1*2^n+x)
  rw [bits_plus (by decide) small,value_append,value_bits] at h
  have len : (low_columns x n).length = n := by simp [low_columns]
  rw [len,Nat.mul_one,Nat.one_mul] at h
  exact ⟨_,len,by omega⟩

/-- Arbitrarily wide blocks of the form [2^a H,2^a(H+1)) can be sent
to 1 at one common time while including a member of the language. -/
theorem accepted_block {σ : Type*} [Fintype σ]
    (step : σ → Bool → σ) (init : σ) (accept : σ → Prop)
    (canonical : ∀ w, accepts step init accept w → w.getLast? = some true)
    (dense : Dense (accepts step init accept)) (N : ℕ) :
    ∃ a H i t : ℕ, N ≤ a ∧ 0 < H ∧ i < 2^a ∧
      accepts step init accept (bits (i + 2^a * H)) ∧
      ∀ j < 2^a, mag (j + 2^a * H) t = 1 := by
  obtain ⟨a₀,D,hd,z,hz,finish⟩ := dense_prefix step init accept canonical dense
  obtain ⟨F,hf,eq⟩ := of_bits z hz
  have vz : value z = F := by rw [← eq,value_bits]
  let r := List.replicate (D*N) false
  let a := a₀+r.length
  have size : N ≤ a := by
    have hr : r.length = D*N := List.length_replicate
    have := Nat.le_mul_of_pos_left N hd
    unfold a
    omega
  obtain ⟨K,u,M,s,_,hu,unit,merge⟩ := common a
  let d := K-a
  obtain ⟨b,n,t,hn,front,hit⟩ := lead M s F D (D-d%D) unit hf hd
  have div : D ∣ d+n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,hn,Nat.add_mod_mod,Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt d hd)),
        Nat.mod_self]
  obtain ⟨w,lw,vw⟩ := word_of_lt hu
  obtain ⟨v,lv,vv⟩ := word_of_lt (Nat.mod_lt b (Nat.two_pow_pos n))
  have mult : D ∣ (r ++ (w ++ v)).length := by
    rw [List.length_append,List.length_append,lw,lv,show r.length = D*N from List.length_replicate]
    exact Nat.dvd_add (Nat.dvd_mul_right D N) div
  obtain ⟨p,lp,ok⟩ := finish _ mult
  let i := value (p ++ r)
  let H := u + 2^d*b
  have lp' : (p ++ r).length = a := by rw [List.length_append,lp]
  have small : i < 2^a := by rw [← lp']; exact value_bound _
  have hb : 0 < b := by
    by_contra h
    rw [show b = 0 by omega,Nat.zero_div] at front
    omega
  have pos : 0 < H := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos d) hb)
    (Nat.le_add_left _ _)
  refine ⟨a,H,i,K+t,size,pos,small,?_,?_⟩
  · have last : ((p ++ (r ++ (w ++ v))) ++ z).getLast? = some true := by
      rw [List.getLast?_append,hz]; rfl
    obtain ⟨x,_,hx⟩ := of_bits _ last
    have total := value_bits x
    rw [hx,← List.append_assoc p r, List.append_assoc (p ++ r),List.append_assoc w v,
        value_append,value_append w,value_append v,lp',lw,vw,lv,vv,vz,← front,
        Nat.mod_add_div] at total
    have result : i + 2^a*H = x := total
    rwa [result,hx]
  intro j hj
  change mag (j + 2^a*(u + 2^(K-a)*b)) (K+t) = 1
  unfold mag
  rw [repeat_add,show Nat.repeat shadow K _ = _ from merge j hj b]
  exact hit

/-- A reader need only be correct on the canonical input for each positive
integer. Store the last bit separately to reject all other words. -/
def withLast {σ : Type*} (step : σ → Bool → σ) (s : σ × Bool) (b : Bool) : σ × Bool :=
  (step s.1 b, b)

private theorem canonical_run {σ : Type*} (step : σ → Bool → σ) (init : σ)
    (accept : σ → Prop) (w : List Bool) :
    accepts (withLast step) (init,false) (fun s => accept s.1 ∧ s.2 = true) w ↔
      accept (w.foldl step init) ∧ w.getLast? = some true := by
  have first (l : List Bool) :
      (l.foldl (withLast step) (init,false)).1 = l.foldl step init := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.foldl_append,List.foldl_append]
      simp [withLast,ih]
  induction w using List.reverseRecOn with
  | nil => simp [accepts]
  | append_singleton l a _ =>
    simp only [accepts,List.foldl_append,List.getLast?_concat,List.foldl_cons,List.foldl_nil,
               withLast,Option.some.injEq]
    rw [first]

/-- The density lemma in integer form. Each state machine recognizes P
only on positive canonical binary inputs, in units-first order. -/
theorem regular_meets_one {P : ℕ → Prop} {σ : Type*} [Fintype σ]
    (step : σ → Bool → σ) (init : σ) (accept : σ → Prop)
    (ok : ∀ c : ℕ, 0 < c → (accept ((bits c).foldl step init) ↔ P c))
    (dense : PositiveUpperDensity P) (N : ℕ) :
    ∃ c t : ℕ, N < c ∧ P c ∧ mag c t = 1 := by
  let final := fun s : σ × Bool => accept s.1 ∧ s.2 = true
  have canon (w : List Bool) (hw : accepts (withLast step) (init,false) final w) :=
    ((canonical_run step init accept w).mp hw).2
  have many : Dense (accepts (withLast step) (init,false) final) :=
    dense_of_upper (P:=P) (fun x hx hp =>
      (canonical_run step init accept _).mpr ⟨(ok x hx).mpr hp,bits_last hx⟩) dense
  obtain ⟨a,H,i,t,ha,hH,hi,yes,all⟩ :=
    accepted_block _ _ _ canon many N
  have lt : N < i + 2^a*H :=
    Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      ((Nat.le_mul_of_pos_right _ hH).trans (Nat.le_add_left _ _)))
  exact ⟨_,t,lt,(ok _ (by omega)).mp ((canonical_run step init accept _).mp yes).1,all i hi⟩

end SmallMachineRank.Basin
