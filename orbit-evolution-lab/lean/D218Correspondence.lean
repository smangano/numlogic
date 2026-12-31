import SmallMachine40338Bound
import D217Proof

/-!
External check for the public 40338 translation. The proof worker never imports
this file or any machine-specific development. Here the library supplies two
facts about phase/remainder pairs. We check their meaning on the proposal's
packed integers, including the first frozen zero above a finite word.
-/

open SmallMachine40338 Proposal

private theorem phases (i : Phase) : i = 0 ∨ i = 1 :=
  (show ∀ j : Phase, j = 0 ∨ j = 1 by decide) i

private theorem unpack {x : Nat} (h : u_good x) : ∃ p, x = pack p := by
  rcases h with h|h
  · refine ⟨(1,x/4),?_⟩
    change x = 1 + 4 * (x/4)
    omega
  · refine ⟨(0,x/4),?_⟩
    change x = 2 + 4 * (x/4)
    omega

private theorem packed (p : Pair) :
    u_good (pack p) ∧ pack p % 2 = p.1.val ∧ pack p / 4 = p.2 := by
  obtain ⟨i,u⟩ := p
  rcases phases i with rfl|rfl
  · change ((2+4*u)%4 = 1 ∨ (2+4*u)%4 = 2) ∧ (2+4*u)%2 = 0 ∧ (2+4*u)/4 = u
    omega
  · change ((1+4*u)%4 = 1 ∨ (1+4*u)%4 = 2) ∧ (1+4*u)%2 = 1 ∧ (1+4*u)/4 = u
    omega

/-- The old formulas and the new searched maps need agree only on their domain. -/
def BlocksAgree : Prop :=
  ∀ x, u_good x →
    u_V x = 8*x+5*(x%4)-4 ∧ u_W x = 8*x+7-x%4

private theorem event_packed (blocks : BlocksAgree) (p : Pair) (h : Event p) :
    u_event (pack p) := by
  rcases h with small|block
  · left
    have := (packed p).2.2
    unfold Ending at small
    omega
  · obtain ⟨a,r,rfl⟩ := (extension_iff p).mp block
    refine Or.inr ⟨pack r,(packed r).1,?_⟩
    rw [(blocks _ (packed r).1).1, (blocks _ (packed r).1).2]
    obtain ⟨i,u⟩ := r
    cases a
    · left
      rcases phases i with rfl|rfl
      · change 2+4*(5+8*u) = 8*(2+4*u)+5*((2+4*u)%4)-4
        omega
      · change 1+4*(2+8*u) = 8*(1+4*u)+5*((1+4*u)%4)-4
        omega
    · right
      rcases phases i with rfl|rfl
      · change 1+4*(5+8*u) = 8*(2+4*u)+7-(2+4*u)%4
        omega
      · change 2+4*(3+8*u) = 8*(1+4*u)+7-(1+4*u)%4
        omega

private theorem read_height (i : Phase) (u : Nat) :
    u_height i.val u = if i.val = 1 ∧ u%2 = 0 then 0
      else 1 + u_height (1-i.val) (u/2) := by
  by_cases z : u = 0
  · subst u
    rcases phases i with rfl|rfl <;> decide +kernel
  unfold u_height
  rw [D218.foldStep u_heightRead u_heightInit u (by omega)]
  have parity : u%2 = 0 ∨ u%2 = 1 := by omega
  rcases phases i with rfl|rfl <;> rcases parity with e|e <;> simp [u_heightRead, e]

/-- Unfold one bit for each lower cell until the first frozen zero. -/
private theorem height_at (i : Phase) (u b : Nat) (h : Barrier (i,u) b) :
    u_height i.val u = b := by
  induction b generalizing i u with
  | zero =>
    have a := h.1
    change (i.val+0)%2 = 1 at a
    have z := congrArg Fin.val h.2.1
    change (u / 2^0)%2 = 0 at z
    rw [read_height, if_pos (by omega)]
  | succ b ih =>
    have skip : ¬ (i.val = 1 ∧ u%2 = 0) := by
      rintro ⟨one,zero⟩
      have first : Frozen (i,u) 0 := by change (i.val+0)%2 = 1; omega
      have e := congrArg Fin.val (h.2.2 0 (by omega) first)
      change (u / 2^0)%2 = 1 at e
      omega
    let j : Phase := ⟨1-i.val, by omega⟩
    have parity (k : Nat) : Frozen (j,u/2) k ↔ Frozen (i,u) (k+1) := by
      change (1-i.val+k)%2 = 1 ↔ (i.val+(k+1))%2 = 1
      omega
    have digit (k : Nat) : wire (j,u/2) k = wire (i,u) (k+1) := by
      change SmallMachineSlow.low (u/2/2^k) = SmallMachineSlow.low (u/2^(k+1))
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    have tail : Barrier (j,u/2) b := by
      refine ⟨(parity b).mpr h.1, (digit b).trans h.2.1, ?_⟩
      intro k lt fr
      exact (digit k).trans (h.2.2 (k+1) (by omega) ((parity k).mp fr))
    rw [read_height, if_neg skip]
    change 1 + u_height j.val (u/2) = b+1
    rw [ih j (u/2) tail, Nat.add_comm]

private theorem height_packed (p : Pair) : u_H (pack p) = height p := by
  rw [u_H, (packed p).2.1, (packed p).2.2]
  exact height_at p.1 p.2 (height p) (height_spec p)

/-- The exact remaining premises follow from the public library. -/
theorem correspondence_of_blocks (blocks : BlocksAgree) : Proposal.pending := by
  constructor
  · intro x hx
    obtain ⟨p,rfl⟩ := unpack hx
    obtain ⟨t,_,hit,_⟩ := first_event p
    refine ⟨t,?_⟩
    rw [D216.code, run_pack]
    exact event_packed blocks _ hit
  · intro x hx
    obtain ⟨p,rfl⟩ := unpack hx
    obtain ⟨m,bound⟩ := height_bounded p
    refine ⟨m,?_⟩
    intro t
    rw [D216.code, run_pack, height_packed]
    exact bound t

theorem complete_of_blocks (blocks : BlocksAgree) : D216.Target :=
  Proposal.accepted (correspondence_of_blocks blocks)
