import SmallMachineReturnFork

/-!
# A common escape word

At any fixed width, the existence of an escape for each surviving encounter
is equivalent to a single finite sequence of moves that works for all of
them. The sequence is read until the first failed test.
-/
namespace SmallMachineReturnWord
open SmallMachineSingle SmallMachineThin SmallMachineProgram SmallMachineSpacing
open SmallMachinePairCarry SmallMachineReserve SmallMachineReturnFork

variable {k x : Nat} {v w : List Bool}

def Small (k x : Nat) := x<2^k ∧ size k x≤1

theorem alive (hk : 5≤k) (l : Small k x) (s : survives k x=true) : candidate k x := by
  obtain ⟨p,q⟩ := signal hk s
  have h (n : Nat) (t : 2≤n) : 0<count x (k%2) n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [count]
      by_cases f : n=1
      · rcases Nat.mod_two_eq_zero_or_one k with e|e <;> simp [f,e,count,p,q] <;> omega
      have := ih (by omega)
      omega
  have d := h (k/2) (by omega)
  refine ⟨l.1,Nat.le_antisymm l.2 ?_,p,q⟩
  unfold size
  omega

theorem follow (hk : 5≤k) (l : Small k x) (n : Nat) : Small k (run k n x) := by
  induction n generalizing x with
  | zero => exact l
  | succ n ih => exact ih ⟨pair_lt l.1,Nat.le_trans (decrease hk x) l.2⟩

theorem alternate (hk : 5≤k) (c : candidate k x) (s : survives k x=true) :
    Small k (B k x) := by
  have f : delta (2^k) (change k x)=false := by
    have u := free_successor (Q:=2^k) (x:=x)
      (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 2≤k by omega))) c.1
    have b := (lawful k x).1
    simp only [survives,Bool.and_eq_true,decide_eq_true_eq,play] at s
    unfold change
    rcases (show wire k x=0 ∨ wire k x=1 by omega) with e|e
    · rw [e] at s ⊢
      exact u.resolve_left (fun h => by simp [h] at s)
    · rw [e] at s ⊢
      exact u.resolve_right (fun h => by simp [h] at s)
  have p : change k x%2=1 := by
    rw [← bit.eq_1,change,shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
    exact c.2.2.2
  have q : forced k (change k x)=0 := by simp [forced,f]
  have l := c.2.1
  have r := c.2.2.1
  have t := balance hk x (1-wire k x)
  have d : delayedBit k x (1-wire k x)≤1 := SmallMachineMinimize.bit_le _ _
  have b := (balance hk (change k x) (wire k (change k x))).1
  have j := (lawful k (change k x)).2.2
  have h := decrease hk (change k x)
  unfold B L
  rw [show (k+1)/2-2=(k+1)/2-3+1 by omega,run]
  apply follow hk
  refine ⟨pair_lt (pair_lt c.1),?_⟩
  unfold play change at *
  omega

def move (k : Nat) (b : Bool) (x : Nat) := if b then B k x else A k x

theorem step (hk : 5≤k) (l : Small k x) (s : survives k x=true) (b : Bool) :
    Small k (move k b x) := by
  cases b
  · exact follow hk l _
  · exact alternate hk (alive hk l s) s

/-- False means that a failing test has been encountered, possibly at x. -/
def passes (k : Nat) : List Bool → Nat → Bool
  | [], x => survives k x
  | b::w, x => survives k x && passes k w (move k b x)

def target (k : Nat) : List Bool → Nat → Nat
  | [], x => x
  | b::w, x => target k w (move k b x)

theorem append (k x : Nat) (v w : List Bool) :
    passes k (v++w) x = (passes k v x && passes k w (target k v x)) := by
  induction v generalizing x with
  | nil =>
    cases w <;> simp [passes,target]
  | cons b v ih => simp [passes,target,ih,Bool.and_assoc]

theorem remains (hk : 5≤k) (l : Small k x) (p : passes k v x=true) :
    Small k (target k v x) := by
  induction v generalizing x with
  | nil => exact l
  | cons b v ih =>
    rw [passes,Bool.and_eq_true] at p
    exact ih (step hk l p.1 b) p.2

def Clear (k : Nat) (w : List Bool) :=
  ∀ x, candidate k x → passes k w x=false

def Avoids (k x : Nat) := Small k x ∧ ∀ w, passes k w x=true

theorem closed_avoids (hk : 5≤k) : Closed k (Avoids k) := by
  intro x h
  have p : survives k x=true := h.2 []
  have images (b : Bool) : Avoids k (move k b x) := by
    refine ⟨step hk h.1 p b,fun w => ?_⟩
    have t := h.2 (b::w)
    rw [passes,Bool.and_eq_true] at t
    exact t.2
  exact ⟨alive hk h.1 p,p,images false,images true⟩

theorem locked {S} (c : Closed k S) (s : S x) (w : List Bool) :
    passes k w x=true := by
  induction w generalizing x with
  | nil => exact (c x s).2.1
  | cons b w ih =>
    obtain ⟨_,p,ha,hb⟩ := c x s
    rw [passes,p,Bool.true_and]
    cases b
    · exact ih ha
    · exact ih hb

theorem simultaneous (hk : 5≤k) (h : ∀ x, Small k x → ∃ w, passes k w x=false) :
    ∃ w, Clear k w := by
  have aux (n : Nat) : ∃ w, ∀ x<n, Small k x → passes k w x=false := by
    induction n with
    | zero => exact ⟨[],fun _ l _ => by omega⟩
    | succ n ih =>
      obtain ⟨v,p⟩ := ih
      by_cases l : Small k n
      · cases g : passes k v n
        · refine ⟨v,fun x lt s => ?_⟩
          by_cases e : x=n
          · exact e.symm ▸ g
          · exact p _ (by omega) s
        · obtain ⟨w,u⟩ := h _ (remains hk l g)
          refine ⟨v++w,fun x lt s => ?_⟩
          rw [append]
          by_cases e : x=n
          · simp [e,u]
          · simp [p x (by omega) s]
      · exact ⟨v,fun x lt s => p x (by by_cases e : x=n; exact False.elim (l (e ▸ s)); omega) s⟩
  obtain ⟨w,u⟩ := aux (2^k)
  exact ⟨w,fun x c => u x c.1 ⟨c.1,Nat.le_of_eq c.2.1⟩⟩

theorem equivalent (hk : 5≤k) :
    (∃ w, Clear k w) ↔ (∀ S, Closed k S → ∀ x, ¬ S x) := by
  constructor
  · rintro ⟨w,h⟩ S c x s
    have t := h x (c x s).1
    rw [locked c s w] at t
    contradiction
  · intro ex
    apply simultaneous hk
    intro x l
    apply Classical.byContradiction
    intro p
    apply ex _ (closed_avoids hk) x
    refine ⟨l,fun w => ?_⟩
    cases e : passes k w x
    · exact False.elim (p ⟨w,e⟩)
    · rfl

theorem sufficient (hk : 5≤k) (w : List Bool) (good : Clear k w) :
    Single k := reduction hk ((equivalent hk).mp ⟨w,good⟩)

end SmallMachineReturnWord
