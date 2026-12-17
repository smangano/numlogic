import SmallMachineRankHeads
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Pumping constant runs in an independent-head reader

On two runs of ones, sampling the state at each new first-tape position
gives a pump with positive first increment. For an arbitrary first tape,
a long enough run of ones on the second tape contains a pump that leaves
the first tape unchanged. The latter has a common period for all runs.
-/

namespace SmallMachineRank.Tail
open SmallMachineRank.Heads

variable {q : ℕ} {D : Reader q} {s t : Fin q}

private abbrev ones (n : ℕ) := List.replicate n true

private theorem join (a b : ℕ) : ones a ++ ones b = ones (a+b) := by
  exact List.append_eq_replicate_iff.mpr (by simp [ones])

private def Runs (D : Reader q) (s t : Fin q) (a b : ℕ) : Prop :=
  ∃ r, Path D s (ones a) (ones b) r t

private theorem cat {u : Fin q} {a b c d : ℕ}
    (p : Runs D s u a b) (p' : Runs D u t c d) : Runs D s t (a+c) (b+d) := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,p'⟩ := p'
  exact ⟨_, by rw [← join, ← join]; exact Heads.append p p'⟩

private theorem repeatLoop {a b : ℕ} (p : Runs D s s a b) (k : ℕ) :
    Runs D s s (a*k) (b*k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    exact ⟨0, .nil _⟩
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact cat ih p

/-- Previously visited states have a stored prefix and a nonempty
first-tape segment to the current state. -/
private def Seen (D : Reader q) (s t : Fin q) (a b : ℕ) (free : List (Fin q)) : Prop :=
  ∀ u, u ∉ free → ∃ i j c d, i+c = a ∧ j+d = b ∧ 0 < c ∧ c+free.length ≤ q ∧
    Runs D s u i j ∧ Runs D u t c d

private theorem scan {r : Fin q} {a b c d : ℕ} {free : List (Fin q)}
    (pre : Runs D s r a b) (post : Runs D r t c d)
    (seen : Seen D s r a b free) (size : free.length ≤ c) (budget : free.length ≤ q) :
    ∃ u w : ℕ, 0 < u ∧ u ≤ q ∧ w ≤ b+d ∧ ∀ k : ℕ, Runs D s t (a+c+u*k) (b+d+w*k) := by
  induction c using Nat.strong_induction_on generalizing a b d r free with
  | h c ih =>
    by_cases mem : r ∈ free
    case neg =>
      obtain ⟨i,j,u,w,hi,hj,hp,hq,left,loop⟩ := seen r mem
      refine ⟨u,w,hp,by omega,by omega,fun k => ?_⟩
      have path := cat (cat (cat left loop) (repeatLoop loop k)) post
      rw [hi,hj] at path
      rwa [Nat.add_right_comm a _ (u*k), Nat.add_right_comm b _ (w*k)]
    have pos := List.length_pos_of_mem mem
    cases c with
    | zero => omega
    | succ c =>
      obtain ⟨v,path⟩ := post
      obtain ⟨z,y₁,y₂,i,j,hy,_,l,h⟩ := split_tape (x₁ := ones 1) (x₂ := ones c)
        path (by rw [join, Nat.add_comm])
      obtain ⟨hy,hl,hr⟩ := List.append_eq_replicate_iff.mp hy.symm
      rw [hl] at l
      rw [hr] at h
      have step : Runs D r z 1 y₁.length := ⟨i,l⟩
      have len := List.length_erase_of_mem mem
      have seen' : Seen D s z (a+1) (b+y₁.length) (free.erase r) := by
        intro m hm
        by_cases e : m = r
        · subst m
          exact ⟨a,b,1,_,rfl,rfl,by decide,by omega,pre,step⟩
        obtain ⟨i',j',u,w,hi,hj,hp,hq,left,right⟩ :=
          seen m (fun h => hm ((List.mem_erase_of_ne e).mpr h))
        exact ⟨i',j',u+1,w+y₁.length,by omega,by omega,by omega,by omega,left,cat right step⟩
      have more := ih c (by omega) (cat pre step)
        (show Runs D z t c y₂.length from ⟨j,h⟩) seen' (by omega) (by omega)
      rwa [show a+1+c = a+(c+1) by omega, show b+y₁.length+y₂.length = b+d by omega] at more

/-- A pump over a unary pair can always make the first tape longer
once that tape reaches the number of states. -/
theorem ray {q : ℕ} {D : Reader q} {s t : Fin q} {a b v : ℕ}
    (p : Path D s (List.replicate a true) (List.replicate b true) v t) (big : q ≤ a) :
    ∃ u w : ℕ, 0 < u ∧ u ≤ q ∧ ∀ k : ℕ, ∃ r,
      Path D s (List.replicate (a+u*k) true) (List.replicate (b+w*k) true) r t := by
  have seen : Seen D s s 0 0 (List.finRange q) :=
    fun r h => False.elim (h (List.mem_finRange r))
  obtain ⟨u,w,hp,hq,_,h⟩ := scan (show Runs D s s 0 0 from ⟨0,.nil _⟩)
    (show Runs D s t a b from ⟨v,p⟩) seen (by simpa using big) (by simp)
  exact ⟨u,w,hp,hq,by simpa only [Nat.zero_add, Runs, ones] using h⟩

private def flipReader (D : Reader q) : Reader q :=
  {D with move := fun s a b w t => D.move s b a w t}

private theorem flipPath {x y : List Bool} {v : ℕ} (p : Path D s x y v t) :
    Path (flipReader D) s y x v t := by
  induction p with
  | nil => exact .nil _
  | step moves edge _ ih => exact .step moves.symm edge ih

/-- With the first head still, at most q second-tape steps are needed
to expose a pump whose positive length divides q factorial. -/
private theorem fixed {v : ℕ} (p : Path D s [] (ones q) v t) :
    ∃ d, 0 < d ∧ d ≤ q ∧ ∀ k : ℕ, ∃ r, Path D s [] (ones (q+k*d)) r t := by
  have seen : Seen (flipReader D) s s 0 0 (List.finRange q) :=
    fun r h => False.elim (h (List.mem_finRange r))
  obtain ⟨u,w,hu,bound,hw,grow⟩ := scan (show Runs (flipReader D) s s 0 0 from ⟨0,.nil _⟩)
    (show Runs (flipReader D) s t q 0 from ⟨v,flipPath p⟩) seen (by simp) (by simp)
  -- The swapped pump is found on a run with an empty second tape.
  refine ⟨u,hu,bound,fun k => ?_⟩
  obtain ⟨_,path⟩ := grow k
  rw [show w = 0 by omega, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.mul_comm u k] at path
  exact ⟨_,flipPath path⟩

/-- Split off q output symbols. Either they consume no input, or the
rest of the run has enough output symbols for the shorter input. -/
private theorem growSecond {x : List Bool} {b v : ℕ}
    (big : q * (x.length+1) ≤ b) (p : Path D s x (ones b) v t) :
    ∃ d, 0 < d ∧ d ≤ q ∧ ∀ k : ℕ, ∃ r, Path D s x (ones (b+k*d)) r t := by
  induction b using Nat.strong_induction_on generalizing s x v with
  | h b ih =>
    have qpos : 0 < q := Nat.zero_lt_of_lt s.isLt
    rw [Nat.mul_succ] at big
    obtain ⟨u,x₁,x₂,i,j,hx,_,left,right⟩ := split_output (y₁ := ones q) (y₂ := ones (b-q))
      p (by rw [join, Nat.add_sub_of_le (by omega)])
    by_cases empty : x₁ = []
    · subst x₁
      obtain ⟨d,hd,dq,grow⟩ := fixed left
      refine ⟨d,hd,dq,fun k => ?_⟩
      obtain ⟨_,l⟩ := grow k
      have all := Heads.append l right
      rw [join, show q+k*d+(b-q) = b+k*d by omega, ← hx] at all
      exact ⟨_,all⟩
    · have shorter : x₂.length+1 ≤ x.length := by
        have : 0 < x₁.length := List.length_pos_iff.mpr empty
        rw [hx, List.length_append]
        omega
      have enough := Nat.mul_le_mul_left q shorter
      obtain ⟨d,hd,dq,grow⟩ := ih (b-q) (by omega) (show q*(x₂.length+1) ≤ b-q by omega) right
      refine ⟨d,hd,dq,fun k => ?_⟩
      obtain ⟨_,r⟩ := grow k
      have all := Heads.append left r
      rw [join, show q+(b-q+k*d) = b+k*d by omega, ← hx] at all
      exact ⟨_,all⟩

/-- For each individual run the period can be taken at most q. -/
theorem small_pump {x : List Bool} {b v : ℕ}
    (big : q * (x.length+1) ≤ b) (p : Path D s x (List.replicate b true) v t) :
    ∃ d, 0 < d ∧ d ≤ q ∧ ∀ k : ℕ, ∃ r, Path D s x (List.replicate (b+k*d) true) r t :=
  growSecond big p

/-- The same period works for every first tape, once the second tape
contains at least q ones per first-tape position including the end. -/
theorem stretch {q H : ℕ} (D : Reader q) (div : ∀ d, 0 < d → d ≤ q → d ∣ H) :
    ∀ (s t : Fin q) (x : List Bool) (b v : ℕ),
      q * (x.length+1) ≤ b → Path D s x (List.replicate b true) v t →
      ∀ k : ℕ, ∃ r, Path D s x (List.replicate (b+k*H) true) r t := by
  intro s t x b v big p k
  obtain ⟨d,hd,dq,grow⟩ := small_pump big p
  obtain ⟨m,hm⟩ := div d hd dq
  rw [hm, Nat.mul_comm d m, ← Nat.mul_assoc]
  exact grow (k*m)

end SmallMachineRank.Tail
