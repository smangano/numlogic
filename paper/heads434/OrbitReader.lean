import OrbitScan
import OrbitSkip
import OrbitSuffix

/-!
# An explicit linear-size comparison that times a quadratic run of ones

One branch accepts every edge out of the active class. On the second
branch, the first head stops after a guessed last zero. After the second
head finds a marker, the remaining first-tape ones must match complete
blocks on the second tape. Both inputs must be consumed completely.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineU.EnvelopeLower SmallMachineRank.TailCounter

private def internal (n : ℕ) : Lang :=
  seqL (fun x y => (active n x ∧ x.getLast? = some false) ∧ y = [])
    (seqL (fun x y => x = [] ∧ ∃ z : List Bool, y = z ++ [false,false])
      (fun x y => ∃ r b : ℕ, x = List.replicate (r*(n+1)) true ∧
        y = blocks n r ++ List.replicate b true ∧ allowed n b))

def compareWords (n : ℕ) : Lang :=
  fun x y => (active n x ∧ ¬active n y) ∨ internal n x y

def compareRank (n : ℕ) : Rel := fun x y => compareWords n (bits x) (bits y)

private theorem outer_cost (n : ℕ) :
    Cost (2*(n+2)+2*(n+2)) (fun x y => active n x ∧ ¬active n y) := by
  obtain ⟨D,ok⟩ := (active_cost n).seq (outside_cost n)
  refine ⟨D,fun x y => ?_⟩
  rw [← ok]
  constructor
  · exact fun h => ⟨x,[],[],y,by simp,rfl,⟨h.1,rfl⟩,rfl,h.2⟩
  · rintro ⟨a,b,c,d,eq,eq',⟨ha,rfl⟩,rfl,hd⟩
    simpa [eq,eq'] using And.intro ha hd

theorem compare_cost (n : ℕ) : Cost (9*n+22) (compareWords n) := by
  rw [show 9*n+22 = 1+(2*(n+2)+2*(n+2))+(2*(n+2)+(3+(3*n+6))) by omega]
  exact (outer_cost n).union ((last_cost n).seq (skip_cost.seq (body_cost n)))

private theorem sound {n : ℕ} {x y : List Bool} (hn : 0 < n)
    (hxy : compareWords n x y) : wordCmp n (strip x) (strip y) := by
  rcases hxy with ⟨hx,hy⟩ | ⟨u,v,w,t,hx,hy,⟨⟨act,last⟩,rfl⟩,run⟩
  · exact ⟨hx,Or.inl hy⟩
  obtain ⟨i,j,f,g,hw,ht,⟨rfl,z,rfl⟩,r,b,rfl,rfl,hb⟩ := run
  have X : x = u ++ List.replicate (r*(n+1)) true := by rw [hx,hw,List.nil_append]
  have Y : y = z ++ ([false,false] ++ blocks n r ++ List.replicate b true) := by
    rw [hy,ht]; simp
  rw [X,Y,strip_blocks hn]
  exact ⟨(active_ones u _).mpr act, Or.inr ⟨r,b,rfl,active_terminal last _,hb⟩⟩

/-- Composition must exit the active class, where the first branch
already contains every required shortcut. -/
theorem compare_makes {n : ℕ} (hn : 0 < n) : Depth.Makes (9*n+22) (compareRank n) := by
  obtain ⟨D,ok⟩ := compare_cost n
  refine ⟨⟨D,fun x y _ _ => ok _ _⟩,?_,?_⟩
  · apply Subrelation.wf _ (marked_wellFounded n)
    exact fun {_ _} h => ⟨h.1,h.2.1,sound hn h.2.2⟩
  · intro x y z _ _ _ xy yz
    have first := sound hn xy
    have second := sound hn yz
    refine Or.inl ⟨first.1,?_⟩
    intro hz
    have bound : score n (strip (bits x)) ≤ 2 := by
      unfold score
      split_ifs <;> decide
    have bot : 0 < score n (strip (bits z)) := by
      unfold score
      unfold active at hz
      rw [ite_eq_left hz]
      split <;> decide
    have := decreases first
    have := decreases second
    omega

/-- An explicit way through the second branch on the prescribed pair. -/
theorem compare_pair {n e : ℕ} (hn : 0 < n) (he : 0 < e) (div : n+1 ∣ e)
    (z : List Bool) :
    compareWords n (z ++ ([false,false] ++ blocks n n ++ List.replicate (height n) true))
      (z ++ ([false,false] ++ blocks n n ++ List.replicate (height n+e) true)) := by
  let u := z ++ ([false,false] ++ blocks n n)
  have last : u.getLast? = some false := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    unfold u
    rw [blocks,List.getLast?_append,List.getLast?_append,List.getLast?_append]
    rfl
  have act : active n u := by
    have h := strip_blocks hn z n 0
    simp only [List.replicate_zero,List.append_nil] at h
    unfold active u
    rw [h]
    simpa using count_blocks n n 0
  refine Or.inr ⟨u,[],List.replicate (height n) true,_,by simp [u],rfl,
    ⟨⟨act,last⟩,rfl⟩,[],z ++ [false,false],_,_,rfl,?_,⟨rfl,z,rfl⟩,n,height n+e,
    rfl,rfl,allowed_offset n e he div⟩
  simp

end SmallMachineRank.OrbitMarker
