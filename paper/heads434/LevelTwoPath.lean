import LevelTwoWord
import LevelTwoStretch
import LevelTwoGain

/-!
# Two extensions of an accepting path

First create surplus on the second tape without losing the end runs.
Then, beyond a cut on the non-unary tape, every remaining symbol on
both tapes is one. Extend the high run at bounded cost in surplus.
-/

namespace SmallMachineRank.Depth
open SmallMachineRank.Heads

variable {q : ℕ} {D : Reader q} {s t : Fin q} {v : ℕ} {x y : List Bool}
  {h k b L : ℕ}

private lemma plain_more {m n : ℕ} {l : List Bool} (u : Plain l) :
    Plain (l ++ run1 (m+n)) := by
  unfold Plain
  rw [List.length_append,List.length_replicate,← join_run l.length (m+n),← show l = run1 l.length from u]

/-- The cost on tape one is bounded in either orientation. -/
private theorem fill (p : Path D s x y v t) (big : q ≤ h) (long : b+k ≤ x.length)
    (long' : b+k ≤ y.length) (mix : Mixed b h x y) (pos : 0 < L) :
    ∃ X Y r i j, Path D s X Y r t ∧ X.length = x.length+i ∧ Y.length = y.length+j ∧
      i ≤ q*k*L ∧ L ∣ i ∧ L ∣ j ∧ Rim b k X ∧ Rim b k Y := by
  rcases mix with ⟨⟨m,mx⟩,py⟩ | ⟨px,⟨m,my⟩⟩
  · obtain ⟨u,l,d,w,z,eq,_,pre,post⟩ := split_tape p mx
    rw [eq] at py
    obtain ⟨pl,pd⟩ := plain_parts py
    rw [show d = run1 d.length from pd] at post
    obtain ⟨i,j,r,ki,hi,_,di,dj,next⟩ := stretch_left post big k L pos
    have lx : (run1 b ++ m ++ run1 (h+i)).length = x.length+i := by
      rw [mx]; simp [run1,Nat.add_assoc]
    have ly : (l ++ run1 (d.length+j)).length = y.length+j := by
      rw [eq]; simp [run1,Nat.add_assoc]
    exact ⟨_,_,_,i,j,Heads.append pre next,lx,ly,hi,di,dj,rim_longer (by omega),
      plain_rim (plain_more pl) (by rw [ly]; omega)⟩
  · obtain ⟨u,l,d,w,z,eq,_,pre,post⟩ := split_output p my
    rw [eq] at px
    obtain ⟨pl,pd⟩ := plain_parts px
    rw [show d = run1 d.length from pd] at post
    obtain ⟨i,j,r,kj,hi,_,di,dj,next⟩ := stretch_right post big k L pos
    have lx : (l ++ run1 (d.length+i)).length = x.length+i := by
      rw [eq]; simp [run1,Nat.add_assoc]
    have ly : (run1 b ++ m ++ run1 (h+j)).length = y.length+j := by
      rw [my]; simp [run1,Nat.add_assoc]
    exact ⟨_,_,_,i,j,Heads.append pre next,lx,ly,hi,di,dj,
      plain_rim (plain_more pl) (by rw [lx]; omega),rim_longer (by omega)⟩

/-- The state count suffices on the shorter protected run, irrespective
of the actual observation window. The positive width gap survives. -/
theorem expose_ends (p : Path D s x y v t) (big : q ≤ h) (long : b+k ≤ x.length)
    (mix : Mixed b h x y) (gain : x.length+q ≤ y.length)
    (pos : 0 < L) (div : L ∣ y.length-x.length) :
    ∃ X Y r, Path D s X Y r t ∧ x.length ≤ X.length ∧
      X.length < Y.length ∧ L ∣ Y.length-X.length ∧ Rim b k X ∧ Rim b k Y := by
  obtain ⟨c,d,lt,pump⟩ := pump_gain_ends p gain
  let n := (q*k+1)*L
  obtain ⟨X,Y,r,path,lx,ly,px,py,ex,ey⟩ := pump n
  have mixed : Mixed b h X Y := by
    rcases mix with ⟨a,z⟩ | ⟨a,z⟩
    · exact Or.inl ⟨ex b h a,py z⟩
    · exact Or.inr ⟨px a,ey b h z⟩
  obtain ⟨U,V,w,i,j,done,lu,lv,cap,di,dj,ru,rv⟩ :=
    fill path big (by omega : b+k ≤ X.length) (by omega) mixed pos
  have spare : q*k*L < n := by unfold n; rw [Nat.add_mul,Nat.one_mul]; omega
  have delta : c*n+n ≤ d*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  refine ⟨U,V,w,done,by omega,by omega,?_,ru,rv⟩
  have dn : L ∣ n := dvd_mul_left _ _
  have du : L ∣ c*n+i := dvd_add (dvd_mul_of_dvd_right dn _) di
  have dv : L ∣ d*n+j := dvd_add (dvd_mul_of_dvd_right dn _) dj
  rw [show V.length-U.length = (y.length-x.length+(d*n+j))-(c*n+i) by omega]
  exact Nat.dvd_sub (dvd_add div dv) du

end SmallMachineRank.Depth
