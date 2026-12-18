import SmallMachineColumns

/-!
# A bounded decision for infinitely many carry-switch cutoffs

At most 6^p bit-and-carry columns occur. After that many steps an orbit
is on a loop, and every column it ever reaches already occurred earlier.
This deliberately coarse bound makes the decision theorem independent
of any heuristic search limits.
-/

namespace SmallMachineColumns
open SmallMachineSlow

variable {p : Nat}

def encode : {n : Nat} → Column n → Nat
  | 0, _ => 0
  | _+1, s => (s 0).1.val + 2*(s 0).2.val + 6*encode (fun i => s i.succ)

theorem encode_lt (s : Column p) : encode s < 6^p := by
  induction p with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,Nat.pow_succ]
    have := ih (fun i => s i.succ)
    omega

theorem encode_inj (s t : Column p) (he : encode s = encode t) : s = t := by
  induction p with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [encode,encode] at he
    have e : encode (n:=n) (fun i => s i.succ) = encode (fun i => t i.succ) := by omega
    funext i
    cases i using Fin.cases with
    | zero => exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    | succ i => exact congrFun (ih _ _ e) i

-- Same elementary finite pigeonhole argument as CollatzAlternatingRank.
private theorem collision (n : Nat) (f : Nat → Nat) (bound : ∀ i, f i < n) :
    ∃ a b : Nat, a < b ∧ b ≤ n ∧ f a = f b := by
  induction n generalizing f with
  | zero => have := bound 0; omega
  | succ n ih =>
    by_cases found : ∃ i, i < n+1 ∧ f i = f (n+1)
    · obtain ⟨i,hi,e⟩ := found
      exact ⟨i,n+1,hi,by omega,e⟩
    have avoid (i) (hi : i ≤ n) : f i ≠ f (n+1) :=
      fun e => found ⟨i,by omega,e⟩
    let g := fun i => if f i < f (n+1) then f i else f i - 1
    have bd (i) : g (min i n) < n := by
      have := avoid (min i n) (by omega)
      have := bound (min i n)
      have := bound (n+1)
      unfold g
      split <;> omega
    obtain ⟨a,b,lt,le,e⟩ := ih _ bd
    refine ⟨a,b,lt,by omega,?_⟩
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left le] at e
    have := avoid a (by omega)
    have := avoid b le
    unfold g at e
    split at e <;> split at e <;> omega

private theorem loop (f : Column p → Column p) (s : Column p) :
    ∃ l, 0 < l ∧ l ≤ 6^p ∧ ∀ i ≥ 6^p,
      Nat.repeat f (i+l) s = Nat.repeat f i s := by
  obtain ⟨a,b,lt,le,e⟩ := collision (6^p) (fun i => encode (Nat.repeat f i s))
    (fun _ => encode_lt _)
  have eq := encode_inj _ _ e
  refine ⟨b-a,by omega,by omega,fun i hi => ?_⟩
  rw [show i+(b-a)=b+(i-a) by omega,rep_add,← eq,← rep_add]
  rw [show a+(i-a)=i by omega]

/-- Every reachable column has appeared before 6^p iterations. -/
theorem early (f : Column p → Column p) (s : Column p) (n : Nat) :
    ∃ i < 6^p, Nat.repeat f n s = Nat.repeat f i s := by
  obtain ⟨a,b,lt,le,e⟩ := collision (6^p) (fun i => encode (Nat.repeat f i s))
    (fun _ => encode_lt _)
  have eq := encode_inj _ _ e
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 6^p
    · exact ⟨n,h,rfl⟩
    obtain ⟨i,hi,ei⟩ := ih (a+(n-b)) (by omega)
    refine ⟨i,hi,?_⟩
    rw [← ei,rep_add,eq,← rep_add,show b+(n-b)=n by omega]

/-- The bounded test uses exactly the original machine at cutoff bit k=d+1. -/
theorem finite_test (w : Word p) (d : Nat) :
    Realized w d ↔ ∃ m < 6^p, Nat.repeat (advance w true) m
      (Nat.repeat (advance w false) d (initial w)) = fun _ => (0,0) := by
  rw [column_test]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨m,hm,eq⟩ := early (advance w true)
      (Nat.repeat (advance w false) d (initial w)) n
    exact ⟨m,hm,eq.symm.trans h⟩
  · exact fun ⟨m,_,h⟩ => ⟨m,h⟩

theorem realization_periodic (w : Word p) :
    ∃ l, 0 < l ∧ l ≤ 6^p ∧ ∀ d ≥ 6^p,
      (Realized w (d+l) ↔ Realized w d) := by
  obtain ⟨l,h,le,r⟩ := loop (advance w false) (initial w)
  refine ⟨l,h,le,fun d hd => ?_⟩
  rw [column_test,column_test,r d hd]

/-- An iff containing only bounded searches on the right, for any word
of any length, including those with no allowed switches. -/
theorem infinitely_many_switches (w : Word p) :
    (∀ N, ∃ d ≥ N, Realized w d) ↔
      ∃ i < 6^p, ∃ m < 6^p,
        Nat.repeat (advance w true) m
          (Nat.repeat (advance w false) (6^p+i) (initial w)) = fun _ => (0,0) := by
  constructor
  · intro h
    obtain ⟨d,hd,r⟩ := h (6^p)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨i,hi,eq⟩ := early (advance w false)
      (Nat.repeat (advance w false) (6^p) (initial w)) t
    refine ⟨i,hi,(finite_test _ _).mp ?_⟩
    rw [column_test] at r ⊢
    rw [rep_add,eq] at r
    rw [rep_add]
    exact r
  · rintro ⟨i,hi,r⟩
    have hit := (finite_test w (6^p+i)).mpr r
    obtain ⟨l,hl,_,per⟩ := realization_periodic w
    intro N
    induction N with
    | zero => exact ⟨6^p+i,by omega,hit⟩
    | succ N ih =>
      obtain ⟨d,hd,yes⟩ := ih
      by_cases h : N+1 ≤ 6^p+i
      · exact ⟨_,h,hit⟩
      exact ⟨d+l,by omega,(per d (by omega)).mpr yes⟩

end SmallMachineColumns
