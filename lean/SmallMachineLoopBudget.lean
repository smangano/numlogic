import SmallMachineLoopCode

/-!
# The two-loop code can be chosen arbitrarily close to the half bound

Find the old half-budget cycle *inside* a recurrent region. At its base
the opposite first move also has a return. Append copies of the cheap
cycle to dilute any excess charged on this return.
-/
namespace SmallMachineLoopBudget
open SmallMachineSingle SmallMachineReturnWord SmallMachineTwoLoops
open SmallMachineOddBudget SmallMachineSplit SmallMachineLoopCode

variable {k x : Nat} {u v : List Bool}

theorem stable (h : Recurrent k x) (v : List Bool) : Recurrent k (target k v x) := by
  intro u
  obtain ⟨w,t⟩ := h (v++u)
  rw [target_append] at t
  exact ⟨w++v, by rw [target_append,t]⟩

theorem cheap (hk : 5≤k) (h : Avoids k x) :
    ∃ v, let y := target k v x
         Avoids k y ∧ Recurrent k y ∧
         ∃ w, 0<w.length ∧ target k w y=y ∧ 2*spent k w y ≤ elapsed k w := by
  obtain ⟨u,a,r⟩ := recurrent hk h
  obtain ⟨v,w,_,b,l,t,_,_,e⟩ := reachable hk a.1 a.2
  refine ⟨u++v,?_⟩
  rw [target_append]
  exact ⟨b,stable r v,w,l,t,e⟩

theorem padding (cl : target k u x=x) (cost : 2*spent k u x ≤ elapsed k u)
    (pos : 0<elapsed k u) (n : Nat) :
    ∃ w, target k w x=x ∧ 2*spent k w x ≤ elapsed k w ∧ n≤elapsed k w := by
  induction n with
  | zero => exact ⟨[],rfl,by simp [spent,elapsed],Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨w,p,q,l⟩ := ih
    exact ⟨u++w,by rw [target_append,cl,p],by rw [spent_append,cl,elapsed_append]; omega,
           by rw [elapsed_append]; omega⟩

private theorem combine (h : Avoids k x) (a : target k (false::u) x=x)
    (b : target k (true::v) x=x) (n : Nat)
    (bound : n*(2*(spent k (false::u) x + spent k (true::v) x)) ≤
      (n+1)*(elapsed k (false::u)+elapsed k (true::v))) :
    ∃ r : Pair k x, n*(2*r.S) ≤ (n+1)*r.P := by
  let r : Pair k x :=
    ⟨h.1,fun z => if z then v else u, by intro z; cases z; exact a; exact b,
      fun _ => h.2 _⟩
  refine ⟨r,?_⟩
  change n*(2*spent k ((false::u)++(true::v)) x) ≤ (n+1)*elapsed k ((false::u)++(true::v))
  rw [spent_append,a,elapsed_append]
  exact bound

theorem choices (hk : 5≤k) (h : Avoids k x) (recurs : Recurrent k x)
    (l : 0<u.length) (cl : target k u x=x) (cost : 2*spent k u x ≤ elapsed k u)
    (n : Nat) : ∃ r : Pair k x, n*(2*r.S) ≤ (n+1)*r.P := by
  cases u with
  | nil => simp at l
  | cons b u =>
    have pos : 0<elapsed k (b::u) := by
      cases b <;> simp only [elapsed,length,L,Bool.toNat_false,Bool.toNat_true] <;> omega
    obtain ⟨v,e⟩ := recurs [!b]
    have t : target k ((!b)::v) x=x := e
    obtain ⟨w,p,q,g⟩ := padding cl cost pos (n*(2*spent k ((!b)::v) x))
    have back : target k (((!b)::v)++w) x=x := by rw [target_append,t,p]
    have z : n*(2*(spent k (b::u) x+spent k (((!b)::v)++w) x)) ≤
        (n+1)*(elapsed k (b::u)+elapsed k (((!b)::v)++w)) := by
      have f := Nat.mul_le_mul_left n cost
      have m := Nat.mul_le_mul_left n q
      rw [spent_append,t,elapsed_append,Nat.succ_mul n]
      simp only [Nat.mul_add]
      omega
    cases b
    · exact combine h cl back n z
    · rw [Nat.add_comm (spent ..),Nat.add_comm (elapsed ..)] at z
      exact combine h back cl n z

theorem near_half (hk : 5≤k) (h : Avoids k x) :
    ∃ v, let y := target k v x
         Avoids k y ∧ ∀ n, ∃ r : Pair k y, n*(2*r.S) ≤ (n+1)*r.P := by
  obtain ⟨v,a,r,w,l,cl,cost⟩ := cheap hk h
  exact ⟨v,a,choices hk a r l cl cost⟩

end SmallMachineLoopBudget
