import SmallMachineRankHeads
import Mathlib.Data.Nat.Basic

/-!
# Pumping a positive difference in tape lengths

Sample a state when the second head first leads the first head by each
of 0, 1, ..., q. A repeated state gives a loop with positive gain. Its
bits come from the original path. Duplicating a substring preserves both
end runs of ones, even when the substring crosses a window boundary.
-/

namespace SmallMachineRank.Depth
open SmallMachineRank.Heads

variable {q : ℕ} {D : Reader q} {s t u : Fin q} {x y : List Bool} {v : ℕ}

/-- A move changes the lead by at most one. Stop when the remaining
path has exactly the requested gain. -/
private lemma cut_gain (p : Path D s x y v t) (n : ℕ) (big : x.length+n ≤ y.length) :
    ∃ a b c d m i j, x = a ++ c ∧ y = b ++ d ∧ c.length+n = d.length ∧
      Path D s a b i m ∧ Path D m c d j t := by
  induction p with
  | nil s =>
    exact ⟨[],[],[],[],s,0,0,rfl,rfl,by simp_all,.nil s,.nil s⟩
  | @step s u t a b w x y v moves edge tail ih =>
    by_cases h : (a.toList ++ x).length+n = (b.toList ++ y).length
    · exact ⟨[],[],_,_,s,0,_,rfl,rfl,h,.nil s,.step moves edge tail⟩
    have next : x.length+n ≤ y.length := by
      have hb : b.toList.length ≤ 1 := by cases b <;> simp
      simp only [List.length_append] at big h
      omega
    obtain ⟨l,r,c,d,m,i,j,hx,hy,len,left,right⟩ := ih next
    refine ⟨a.toList ++ l,b.toList ++ r,c,d,m,_,j,?_,?_,len,.step moves edge left,right⟩
    · rw [List.append_assoc,hx]
    · rw [List.append_assoc,hy]

private abbrev AllOnes (x : List Bool) := x = List.replicate x.length true

private lemma ones_join {a b : List Bool} : AllOnes (a ++ b) ↔ AllOnes a ∧ AllOnes b := by
  unfold AllOnes
  rw [List.append_eq_replicate_iff,List.length_append,and_iff_right rfl]

private def KeepsEnds (x X : List Bool) : Prop :=
  ∀ b h : ℕ, (∃ m : List Bool, x = List.replicate b true ++ m ++ List.replicate h true) →
    ∃ m : List Bool, X = List.replicate b true ++ m ++ List.replicate h true

private lemma commute_ones {c d : List Bool} (hc : AllOnes c) (hd : AllOnes d) :
    c ++ d = d ++ c := by
  rw [hc,hd,List.replicate_append_replicate,List.replicate_append_replicate,Nat.add_comm]

/-- If the insertion point is inside a run of ones, either the copied
substring is unary or we can put the copy on the other side of that run. -/
private lemma duplicate_ends (a c d : List Bool) :
    KeepsEnds (a ++ c ++ d) (a ++ c ++ c ++ d) := by
  rintro b h ⟨m,eq⟩
  rcases List.append_eq_append_iff.mp eq with ⟨z,hz,rfl⟩ | ⟨z,hz,hs⟩
  · rcases List.append_eq_append_iff.mp hz with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
    · exact ⟨w ++ c ++ z,by rw [hw]; simp only [List.append_assoc]⟩
    · obtain ⟨_,hac,hw'⟩ := List.append_eq_replicate_iff.mp hw.symm
      have hc := (ones_join.mp hac).2
      refine ⟨c ++ m,?_⟩
      rw [hw,← List.append_assoc _ c m,List.append_assoc _ w c,← commute_ones hc hw']
      simp only [List.append_assoc]
  · rcases List.append_eq_append_iff.mp hz with ⟨w,hw,rfl⟩ | ⟨w,rfl,rfl⟩
    · exact ⟨m ++ z ++ w,by rw [← List.append_assoc a w,← hw,hs]; simp only [List.append_assoc]⟩
    · have ones := (List.append_eq_replicate_iff.mp hs.symm).2.1
      obtain ⟨hw,hc⟩ := ones_join.mp ones
      refine ⟨m ++ c,?_⟩
      rw [List.append_assoc _ w c,commute_ones hw hc,hs]
      simp only [List.append_assoc]

private lemma copy_loop {a b c d : List Bool} {w r : ℕ}
    (pre : Path D s (a ++ c) (b ++ d) w u) (loop : Path D u c d r u)
    (post : Path D u x y v t) (k : ℕ) :
    ∃ X Y z, Path D s X Y z t ∧ X.length = (a ++ c ++ x).length + c.length*k ∧
      Y.length = (b ++ d ++ y).length + d.length*k ∧
      (AllOnes (a ++ c ++ x) → AllOnes X) ∧ (AllOnes (b ++ d ++ y) → AllOnes Y) ∧
      KeepsEnds (a ++ c ++ x) X ∧ KeepsEnds (b ++ d ++ y) Y := by
  induction k generalizing a b w with
  | zero =>
    exact ⟨_,_,_,Heads.append pre post,by simp,by simp,id,id,fun _ _ => id,fun _ _ => id⟩
  | succ k ih =>
    obtain ⟨X,Y,z,path,lx,ly,hx,hy,ex,ey⟩ := ih (Heads.append pre loop)
    refine ⟨X,Y,z,path,?_,?_,?_,?_,fun i j h => ex i j (duplicate_ends a c x i j h),
      fun i j h => ey i j (duplicate_ends b d y i j h)⟩
    · simp only [lx,List.length_append,Nat.mul_succ]; omega
    · simp only [ly,List.length_append,Nat.mul_succ]; omega
    · simp only [ones_join] at hx ⊢
      exact fun h => hx ⟨⟨h.1,h.1.2⟩,h.2⟩
    · simp only [ones_join] at hy ⊢
      exact fun h => hy ⟨⟨h.1,h.1.2⟩,h.2⟩

/-- A sampled state has a path to the current state with positive
gain. Each tape of that path is a suffix of the corresponding prefix. -/
private def Sampled (D : Reader q) (u : Fin q) (x y : List Bool) (free : List (Fin q)) : Prop :=
  ∀ z, z ∉ free → ∃ a b c d r, x = a ++ c ∧ y = b ++ d ∧
    c.length < d.length ∧ Path D z c d r u

private lemma find_gain {a b : List Bool} {w : ℕ} {free : List (Fin q)}
    (pre : Path D s a b w u) (post : Path D u x y v t)
    (seen : Sampled D u a b free) (big : x.length + free.length ≤ y.length) :
    ∃ i j : ℕ, i < j ∧ ∀ k : ℕ, ∃ X Y r, Path D s X Y r t ∧
      X.length = (a ++ x).length + i*k ∧ Y.length = (b ++ y).length + j*k ∧
      (AllOnes (a ++ x) → AllOnes X) ∧ (AllOnes (b ++ y) → AllOnes Y) ∧
      KeepsEnds (a ++ x) X ∧ KeepsEnds (b ++ y) Y := by
  induction size : y.length using Nat.strong_induction_on generalizing a b x y w u v free with
  | h n ih =>
    by_cases mem : u ∈ free
    case neg =>
      obtain ⟨A,B,c,d,r,ha,hb,pos,loop⟩ := seen u mem
      subst a b
      exact ⟨_,_,pos,copy_loop pre loop post⟩
    have pos := List.length_pos_of_mem mem
    obtain ⟨c,d,X,Y,m,i,j,hx,hy,len,step,tail⟩ :=
      cut_gain post (y.length-x.length-1) (by omega)
    have lx := congrArg List.length hx
    have ly := congrArg List.length hy
    rw [List.length_append] at lx ly
    have gain : c.length+1 = d.length := by omega
    have seen' : Sampled D m (a ++ c) (b ++ d) (free.erase u) := by
      intro z hz
      by_cases eq : z = u
      · subst z
        exact ⟨a,b,c,d,i,rfl,rfl,by omega,step⟩
      obtain ⟨A,B,C,E,r,ha,hb,lt,p⟩ := seen z (fun h => hz ((List.mem_erase_of_ne eq).mpr h))
      refine ⟨A,B,_,_,_,?_,?_,?_,Heads.append p step⟩
      · rw [ha,List.append_assoc]
      · rw [hb,List.append_assoc]
      · rw [List.length_append,List.length_append]; omega
    have enough : X.length + (free.erase u).length ≤ Y.length := by
      rw [List.length_erase_of_mem mem]
      omega
    have result := ih Y.length (by omega) (Heads.append pre step) tail seen' enough rfl
    simpa only [List.append_assoc,hx,hy] using result

/-- Pumping preserves both end windows of ones on both tapes. The lead
grows by (b-a)k. Taking k a multiple of L preserves both lengths modulo L. -/
theorem pump_gain_ends (p : Path D s x y v t) (big : x.length + q ≤ y.length) :
    ∃ a b : ℕ, a < b ∧ ∀ k : ℕ, ∃ X Y r, Path D s X Y r t ∧
      X.length = x.length + a*k ∧ Y.length = y.length + b*k ∧
      (x = List.replicate x.length true → X = List.replicate X.length true) ∧
      (y = List.replicate y.length true → Y = List.replicate Y.length true) ∧
      (∀ b h : ℕ, (∃ m : List Bool, x = List.replicate b true ++ m ++ List.replicate h true) →
        ∃ m : List Bool, X = List.replicate b true ++ m ++ List.replicate h true) ∧
      (∀ b h : ℕ, (∃ m : List Bool, y = List.replicate b true ++ m ++ List.replicate h true) →
        ∃ m : List Bool, Y = List.replicate b true ++ m ++ List.replicate h true) := by
  have seen : Sampled D s [] [] (List.finRange q) :=
    fun z h => False.elim (h (List.mem_finRange z))
  exact find_gain (.nil s) p seen (by simpa using big)

/-- Pumping can increase the difference in tape lengths without changing
the endpoints. An all-ones tape remains all ones on either side. -/
theorem pump_gain (p : Path D s x y v t) (big : x.length + q ≤ y.length) :
    ∃ a b : ℕ, a < b ∧ ∀ k : ℕ, ∃ X Y r, Path D s X Y r t ∧
      X.length = x.length + a*k ∧ Y.length = y.length + b*k ∧
      (x = List.replicate x.length true → X = List.replicate X.length true) ∧
      (y = List.replicate y.length true → Y = List.replicate Y.length true) := by
  obtain ⟨a,b,lt,more⟩ := pump_gain_ends p big
  refine ⟨a,b,lt,fun k => ?_⟩
  obtain ⟨X,Y,r,path,lx,ly,hx,hy,_⟩ := more k
  exact ⟨X,Y,r,path,lx,ly,hx,hy⟩

end SmallMachineRank.Depth
