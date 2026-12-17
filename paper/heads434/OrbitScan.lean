import OrbitCost
import OrbitMarker

/-!
# Counting zeros after the last 00 with a finite reader

The previous bit and the number of zeros since the last marker, capped
at n+1, suffice. The initial previous bit is one. This also makes the
final flag distinguish a last zero from an empty input.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineRank.Heads

def active (n : ℕ) (x : List Bool) := (strip x).count false = n

theorem strip_ones (x : List Bool) (a : ℕ) :
    strip (x ++ List.replicate a true) = strip x ++ List.replicate a true := by
  cases a with
  | zero => simp
  | succ a =>
    unfold strip
    rw [List.foldl_append]
    cases x.foldl scan (true,[]) with
    | mk flag w => rw [scan_ones (Nat.succ_pos _)]

theorem active_ones {n : ℕ} (x : List Bool) (a : ℕ) :
    active n (x ++ List.replicate a true) ↔ active n x := by
  simp [active,strip_ones,List.count_append,List.count_replicate]

private lemma end_count (x : List Bool) (a : ℕ) :
    TailCounter.terminal (x ++ List.replicate a true) = TailCounter.terminal x + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ',← List.append_assoc,Nat.add_succ,← ih]
    unfold TailCounter.terminal
    rw [List.foldl_append]
    rfl

theorem active_terminal {x : List Bool} (hx : x.getLast? = some false) (a : ℕ) :
    TailCounter.terminal (strip (x ++ List.replicate a true)) = a := by
  rw [strip_ones,end_count]
  suffices TailCounter.terminal (strip x) = 0 by omega
  obtain ⟨z,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  unfold strip TailCounter.terminal
  rw [List.foldl_append]
  cases z.foldl scan (true,[]) with
  | mk flag w =>
    cases flag
    · rfl
    · simp only [List.foldl_cons,List.foldl_nil,scan,Bool.true_or,ite_true,List.foldl_append]
      rfl

/-- A positive zero count supplies a cut immediately after the last zero. -/
theorem active_split {n : ℕ} {x : List Bool} (hn : 0 < n) (hx : active n x) :
    ∃ p : List Bool, active n p ∧ p.getLast? = some false ∧
      x = p ++ List.replicate (TailCounter.terminal (strip x)) true := by
  have cut : ∃ (p : List Bool) (a : ℕ), p.getLast? = some false ∧
      x = p ++ List.replicate a true := by
    induction x using List.reverseRecOn with
    | nil =>
      have h : 0 = n := hx
      omega
    | append_singleton x b ih =>
      cases b with
      | false =>
        exact ⟨x ++ [false],0,by simp,by simp⟩
      | true =>
        obtain ⟨p,a,h,e⟩ := ih ((active_ones x 1).mp hx)
        exact ⟨p,a+1,h,by rw [e,List.replicate_succ',List.append_assoc]⟩
  obtain ⟨p,a,h,rfl⟩ := cut
  exact ⟨p,(active_ones _ _).mp hx,h, by rw [active_terminal h]⟩

private abbrev S (n : ℕ) := Bool × Fin (n+2)

private def cap (n k : ℕ) : Fin (n+2) :=
  ⟨min k (n+1), by omega⟩

private def summary (n : ℕ) (x : List Bool) : S n :=
  (x.getLast?.getD true, cap n ((strip x).count false))

private def advance {n : ℕ} (s : S n) (b : Bool) : S n :=
  (b, if b then s.2 else if s.1 then cap n (s.2.val+1) else cap n 0)

private lemma previous (x : List Bool) :
    (x.foldl scan (true,[])).1 = x.getLast?.getD true := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b _ => rw [List.foldl_append,List.getLast?_append]; rfl

private lemma accurate (n : ℕ) (x : List Bool) :
    x.foldl advance (summary n []) = summary n x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    rw [List.foldl_append,ih]
    unfold summary advance strip
    rw [List.foldl_append,List.getLast?_append]
    simp only [List.foldl_cons,List.foldl_nil,scan,previous]
    cases b <;> cases x.getLast?.getD true <;>
      simp [List.count_append,cap]

private noncomputable def coding (n : ℕ) : S n ≃ Fin (2*(n+2)) :=
  Fintype.equivFinOfCardEq (by simp [S])

private noncomputable def counter {n : ℕ} (f : S n → Prop) : Reader (2*(n+2)) where
  init := coding n (summary n [])
  final i := f ((coding n).symm i)
  move i a b _ j := ∃ c : Bool, a = some c ∧ b = none ∧
    j = coding n (advance ((coding n).symm i) c)

private theorem counter_correct {n : ℕ} (f : S n → Prop) (x y : List Bool) :
    f (summary n x) ∧ y = [] ↔ ∃ v, Accepts (counter f) x y v := by
  have builds (z : List Bool) (s : S n) :
      Path (counter f) (coding n s) z [] 0 (coding n (z.foldl advance s)) := by
    induction z generalizing s with
    | nil => exact .nil _
    | cons b z ih =>
      exact Path.step (D := counter f) (a := some b) (b := none) (w := false)
        (Or.inl (by simp)) ⟨b,rfl,rfl, by rw [Equiv.symm_apply_apply]⟩ (ih _)
  have reads {i j : Fin (2*(n+2))} {u v : List Bool} {w : ℕ}
      (p : Path (counter f) i u v w j) :
      (coding n).symm j = u.foldl advance ((coding n).symm i) ∧ v = [] := by
    induction p with
    | nil => exact ⟨rfl,rfl⟩
    | step _ edge _ ih =>
      obtain ⟨b,rfl,rfl,rfl⟩ := edge
      rw [Equiv.symm_apply_apply] at ih
      exact ih
  constructor
  · rintro ⟨hf,rfl⟩
    refine ⟨0,_,?_,builds x (summary n [])⟩
    simp only [counter,Equiv.symm_apply_apply,accurate,hf]
  · rintro ⟨_,j,hj,p⟩
    obtain ⟨eq,rfl⟩ := reads p
    change f ((coding n).symm j) at hj
    simp only [counter,Equiv.symm_apply_apply,accurate] at eq
    exact ⟨eq ▸ hj,rfl⟩

private lemma exact_count (n : ℕ) (x : List Bool) :
    (summary n x).2.val = n ↔ active n x := by
  simp only [summary,cap,active]
  omega

theorem active_cost (n : ℕ) :
    Cost (2*(n+2)) (fun x y => active n x ∧ y = []) := by
  let f := fun s : S n => s.2.val = n
  refine ⟨counter f,fun x y => ?_⟩
  rw [← counter_correct]
  simp [f,exact_count]

theorem last_cost (n : ℕ) :
    Cost (2*(n+2)) (fun x y => (active n x ∧ x.getLast? = some false) ∧ y = []) := by
  let f := fun s : S n => s.2.val = n ∧ s.1 = false
  refine ⟨counter f,fun x y => ?_⟩
  rw [← counter_correct]
  have last : (summary n x).1 = false ↔ x.getLast? = some false := by
    change x.getLast?.getD true = false ↔ _
    cases x.getLast? <;> simp
  simp [f,exact_count,last]

theorem outside_cost (n : ℕ) :
    Cost (2*(n+2)) (fun x y => x = [] ∧ ¬active n y) := by
  have first : Cost (2*(n+2)) (fun x y => y = [] ∧ ¬active n x) := by
    let f := fun s : S n => s.2.val ≠ n
    refine ⟨counter f,fun x y => ?_⟩
    rw [← counter_correct]
    simp [f,exact_count,and_comm]
  exact first.swap

end SmallMachineRank.OrbitMarker
