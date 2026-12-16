import SmallMachineLookahead
import SmallMachineTwoLoops

/-!
# The first three observations control the cost of any two loops

Count actual odd ticks, including middle ticks. If one path has just one
move, it gives a fixed point. Otherwise the local bound charges both
first moves and at least the first move after each of them.
-/
namespace SmallMachineForkCost
open SmallMachineSingle SmallMachineOddBudget SmallMachineReturnWord
open SmallMachineDelayed SmallMachineTwoLoops

variable {k x : Nat} {a b : Bool} {u v : List Bool}

def localCost (k x : Nat) :=
  2*paid k x true + paid k (A k x) true + paid k (B k x) true

private theorem mono (x m n : Nat) (le : m≤n) : ones x m ≤ ones x n := by
  induction n with
  | zero => rw [show m=0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e]; exact Nat.le_refl _
    rw [(last _ n).2.1]
    have := ih (by omega)
    omega

theorem lower (hk : 5≤k) (c : candidate k x) (b : Bool) :
    paid k x true ≤ paid k x b := by
  cases b
  · rw [ordinary hk c,SmallMachineLookahead.cost hk]
    exact mono _ _ _ (by omega)
  · exact Nat.le_refl _

private theorem child (hk : 5≤k) (s : Small k x) (p : passes k (a::u) x=true) :
    candidate k (move k a x) := by
  rw [passes,Bool.and_eq_true] at p
  apply alive hk (step hk s p.1 a)
  cases u with
  | nil => exact p.2
  | cons b u => exact (Bool.and_eq_true _ _ |>.mp p.2).1

theorem charge (hk : 5≤k) (s : Small k x)
    (p : passes k (false::a::u) x=true) (q : passes k (true::b::v) x=true) :
    localCost k x ≤ spent k (false::a::u) x + spent k (true::b::v) x := by
  have f := lower hk (child hk s p) a
  have g := lower hk (child hk s q) b
  have l := lower hk (alive hk s ((Bool.and_eq_true _ _).mp p).1) false
  simp only [localCost,spent,move,Bool.false_eq_true,if_false,if_true] at *
  omega

/-- At total cost at most 38 one needs either a small local configuration
or a fixed edge costing at most 20. The latter cutoff uses the fact that
the two initial charges differ by at most one at a passing fork. -/
theorem alternatives (hk : 5≤k) (s : Small k x)
    (p : passes k (false::u) x=true) (q : passes k (true::v) x=true)
    (l : target k (false::u) x=x) (r : target k (true::v) x=x)
    (cheap : spent k (false::u) x + spent k (true::v) x ≤ 38) :
    localCost k x ≤ 38 ∨ ∃ b, move k b x=x ∧ paid k x b≤20 := by
  have m := shorter hk (x:=x) (child hk s q)
  have n := ordinary hk (alive hk s ((Bool.and_eq_true _ _).mp p).1)
  have h := cheap
  simp only [spent] at h
  cases u with
  | nil => exact .inr ⟨false,l,by omega⟩
  | cons a u =>
    cases v with
    | nil => exact .inr ⟨true,r,by omega⟩
    | cons b v => exact .inl (Nat.le_trans (charge hk s p q) cheap)


/-- A large local cost at every state guarantees an actual path
paying at least 20 odd ticks for every two moves. -/
theorem heavy_pair (f : 39≤localCost k x) :
    ∃ a, 20≤paid k x true + paid k (move k a x) true := by
  unfold localCost at f
  by_cases l : 20≤paid k x true + paid k (A k x) true
  · exact ⟨false,l⟩
  · exact ⟨true, by change 20≤paid k x true + paid k (B k x) true; omega⟩

theorem heavy_path (hk : 5≤k) {S : Nat → Prop} (cl : Closed k S) (sx : S x)
    (h : ∀ z, S z → 39≤localCost k z) (n : Nat) :
    ∃ w, w.length=2*n ∧ passes k w x=true ∧ 20*n≤spent k w x := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,(cl _ sx).2.1,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨b,l⟩ := heavy_pair (h _ sx)
    obtain ⟨c,_,sa,sb⟩ := cl _ sx
    have sy : S (move k b x) := by cases b; exact sa; exact sb
    obtain ⟨w,len,_,cost⟩ := ih (cl _ sy).2.2.2
    have j := lower hk c b
    refine ⟨b::true::w,by simp [len]; omega,locked cl sx _,?_⟩
    rw [spent,spent,Nat.mul_succ]
    change 20*n+20≤paid k x b+(paid k (move k b x) true+spent k w (B k (move k b x)))
    omega

end SmallMachineForkCost
