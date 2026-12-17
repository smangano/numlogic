import TailPump
import Mathlib.Data.List.Basic

/-!
# Extending two runs of ones with bounded growth on both tapes

Mark the source state of each move that reads the first tape. At a
repeated state retain the marked move and shorten the return path.
Insert copies of this short loop while keeping the original run intact.
-/

namespace SmallMachineRank.Depth
open SmallMachineRank.Heads

variable {q : ℕ} {D : Reader q} {s t u : Fin q} {a b c d v : ℕ}

private abbrev ones (n : ℕ) := List.replicate n true

private def Route (D : Reader q) (s t : Fin q) (a b : ℕ) : Prop :=
  ∃ v, Path D s (ones a) (ones b) v t

private theorem cat (p : Route D s u a b) (r : Route D u t c d) :
    Route D s t (a+c) (b+d) := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,r⟩ := r
  exact ⟨_, by rw [ones,ones,List.replicate_add,List.replicate_add]; exact Heads.append p r⟩

private theorem copies (loop : Route D s s a b) (n : ℕ) :
    Route D s s (a*n) (b*n) := by
  induction n with
  | zero => exact ⟨0,.nil _⟩
  | succ n ih => rw [Nat.mul_succ,Nat.mul_succ]; exact cat ih loop

private theorem one_step {i j : Option Bool} {w : Bool}
    (mv : i ≠ none ∨ j ≠ none) (edge : D.move s i j w u)
    (xi : i.toList = ones i.toList.length) (yj : j.toList = ones j.toList.length) :
    Route D s u i.toList.length j.toList.length := by
  have p := Path.step mv edge (.nil u)
  rw [List.append_nil,List.append_nil,xi,yj] at p
  exact ⟨_,p⟩

private def Short (D : Reader q) (s t : Fin q) (n : ℕ) : Prop :=
  ∃ i j, i+n ≤ q ∧ j+n ≤ q ∧ Route D s t i j

private theorem Short.mono {m n : ℕ} (p : Short D s t n) (h : m ≤ n) : Short D s t m := by
  obtain ⟨i,j,hi,hj,r⟩ := p
  exact ⟨i,j,by omega,by omega,r⟩

/-- Each freshly visited state costs at most one symbol on either tape.
On revisiting a state, use the path stored at its first visit. -/
private theorem shorten_aux {z : Fin q} {x y : List Bool} (p : Path D s x y v t)
    (hx : x = ones x.length) (hy : y = ones y.length)
    (free : List (Fin q)) (pre : Short D z s free.length)
    (stored : ∀ r, r ∉ free → Short D z r (free.length+1)) : Short D z t 1 := by
  induction p generalizing free with
  | nil s =>
    by_cases mem : s ∈ free
    · exact pre.mono (List.length_pos_of_mem mem)
    · exact (stored s mem).mono (by omega)
  | @step s u t i j w x y v mv edge _ ih =>
    obtain ⟨_,xi,hx⟩ := List.append_eq_replicate_iff.mp hx
    obtain ⟨_,yj,hy⟩ := List.append_eq_replicate_iff.mp hy
    have step := one_step mv edge xi yj
    have current : Short D z s ((free.erase s).length+1) := by
      by_cases mem : s ∈ free
      · rwa [List.length_erase_of_mem mem, Nat.sub_add_cancel (List.length_pos_of_mem mem)]
      · rw [List.erase_of_not_mem mem]
        exact stored s mem
    apply ih hx hy (free.erase s)
    · obtain ⟨a,b,ha,hb,r⟩ := current
      have : i.toList.length ≤ 1 := by cases i <;> simp
      have : j.toList.length ≤ 1 := by cases j <;> simp
      exact ⟨_,_,by omega,by omega,cat r step⟩
    intro m hm
    by_cases eq : m = s
    · exact eq.symm ▸ current
    exact (stored m (fun h => hm ((List.mem_erase_of_ne eq).mpr h))).mono
      (Nat.succ_le_succ List.length_erase_le)

private theorem shorten (r : Route D s t a b) : Short D s t 1 := by
  obtain ⟨v,p⟩ := r
  refine shorten_aux p (by simp [ones]) (by simp [ones]) (List.finRange q)
    ⟨0,0,by simp,by simp,0,.nil _⟩ ?_
  exact fun m hm => False.elim (hm (List.mem_finRange m))

/-- A marked state has a first-tape move and a route from its target to
the current state. The latter is shortened only when inserting a loop. -/
private def Marked (D : Reader q) (s t : Fin q) : Prop :=
  ∃ (u : Fin q) (d i j : ℕ), d ≤ 1 ∧ Route D s u 1 d ∧ Route D u t i j

private theorem loop_at (p : Marked D s s) :
    ∃ i j, 0 < i ∧ i ≤ q ∧ j ≤ q ∧ Route D s s i j := by
  obtain ⟨u,d,_,_,hd,step,back⟩ := p
  obtain ⟨i,j,hi,hj,short⟩ := shorten back
  exact ⟨1+i,d+j,by omega,by omega,by omega,cat step short⟩

private theorem extend_aux {x y : List Bool} (p : Path D s x y v t)
    (hx : x = ones x.length) (hy : y = ones y.length) (free : List (Fin q))
    (seen : ∀ m, m ∉ free → Marked D m s) (big : free.length ≤ x.length) (n : ℕ) :
    ∃ i j r : ℕ, 0 < i ∧ i ≤ q ∧ j ≤ q ∧
      Path D s (x ++ ones (i*n)) (y ++ ones (j*n)) r t := by
  induction p generalizing free with
  | nil s =>
    have absent : s ∉ free := fun h => (Nat.not_lt_of_ge big) (List.length_pos_of_mem h)
    obtain ⟨i,j,hi,hq,jq,loop⟩ := loop_at (seen s absent)
    obtain ⟨r,path⟩ := copies loop n
    exact ⟨i,j,r,hi,hq,jq,path⟩
  | @step s u t a b w x y v mv edge tail ih =>
    by_cases mem : s ∈ free
    case neg =>
      obtain ⟨i,j,hi,hq,jq,loop⟩ := loop_at (seen s mem)
      have rest : Route D s t (a.toList ++ x).length (b.toList ++ y).length := by
        exact ⟨_,by rw [← hx,← hy]; exact .step mv edge tail⟩
      obtain ⟨r,path⟩ := cat (copies loop n) rest
      refine ⟨i,j,r,hi,hq,jq,?_⟩
      rw [Nat.add_comm (i*n), Nat.add_comm (j*n), ones, ones, List.replicate_add,
        List.replicate_add] at path
      rw [hx,hy]
      exact path
    obtain ⟨_,xa,hx⟩ := List.append_eq_replicate_iff.mp hx
    obtain ⟨_,yb,hy⟩ := List.append_eq_replicate_iff.mp hy
    have step := one_step mv edge xa yb
    let free' := if a = none then free else free.erase s
    have next : ∀ m, m ∉ free' → Marked D m u := by
      intro m hm
      by_cases old : m ∉ free
      · obtain ⟨z,d,i,j,hd,first,post⟩ := seen m old
        exact ⟨z,d,_,_,hd,first,cat post step⟩
      have moved : a ≠ none := by
        intro h
        exact old (by simpa [free',h] using hm)
      have eq : m = s := by
        by_contra ne
        rw [show free' = free.erase s from ite_eq_right moved] at hm
        exact old (fun h => hm ((List.mem_erase_of_ne ne).mpr h))
      subst m
      have len : a.toList.length = 1 := by cases a <;> first | rfl | contradiction
      rw [len] at step
      exact ⟨u,_,0,0,by cases b <;> simp,step,0,.nil _⟩
    have enough : free'.length ≤ x.length := by
      rw [List.length_append] at big
      have := List.length_erase_of_mem mem
      cases a <;> simp [free'] at big ⊢ <;> omega
    obtain ⟨i,j,r,hi,hq,jq,path⟩ := ih hx hy free' next enough
    refine ⟨i,j,w.toNat+r,hi,hq,jq,?_⟩
    rw [List.append_assoc,List.append_assoc]
    exact .step mv edge path

/-- Extend the first run by at least k symbols. Each added length is a
multiple of L, and the same bound applies to both increases. -/
theorem stretch_left (p : Path D s (List.replicate a true) (List.replicate b true) v t)
    (big : q ≤ a) (k L : ℕ) (hL : 0 < L) :
    ∃ i j r : ℕ, k ≤ i ∧ i ≤ q*k*L ∧ j ≤ q*k*L ∧ L ∣ i ∧ L ∣ j ∧
      Path D s (List.replicate (a+i) true) (List.replicate (b+j) true) r t := by
  obtain ⟨i,j,r,hi,hq,jq,path⟩ := extend_aux p (by simp [ones]) (by simp [ones])
    (List.finRange q) (fun m hm => False.elim (hm (List.mem_finRange m)))
    (by simpa using big) (k*L)
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at path
  refine ⟨i*k*L,j*k*L,r, Nat.le_trans (Nat.le_mul_of_pos_left k hi) (Nat.le_mul_of_pos_right _ hL),
    Nat.mul_le_mul_right L (Nat.mul_le_mul_right k hq),
    Nat.mul_le_mul_right L (Nat.mul_le_mul_right k jq),
    Nat.dvd_mul_left _ _,Nat.dvd_mul_left _ _,?_⟩
  rw [List.replicate_add,List.replicate_add]
  exact path

private def swapReader (D : Reader q) : Reader q :=
  {D with move := fun s a b w t => D.move s b a w t}

private theorem swapPath {x y : List Bool} (p : Path D s x y v t) :
    Path (swapReader D) s y x v t := by
  induction p with
  | nil => exact .nil _
  | step mv edge _ ih => exact .step mv.symm edge ih

/-- Extend the second run with the same two bounds. -/
theorem stretch_right (p : Path D s (List.replicate a true) (List.replicate b true) v t)
    (big : q ≤ b) (k L : ℕ) (hL : 0 < L) :
    ∃ i j r : ℕ, k ≤ j ∧ i ≤ q*k*L ∧ j ≤ q*k*L ∧ L ∣ i ∧ L ∣ j ∧
      Path D s (List.replicate (a+i) true) (List.replicate (b+j) true) r t := by
  obtain ⟨j,i,r,kj,jq,iq,dj,di,path⟩ := stretch_left (swapPath p) big k L hL
  exact ⟨i,j,r,kj,iq,jq,di,dj,swapPath path⟩

end SmallMachineRank.Depth
