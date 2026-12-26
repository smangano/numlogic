import SmallMachine1494QPrice

/-!
# Three local prices cannot prove the linear Q bound for 1494

The price of a letter may depend jointly on the previous two letters,
the actual scanner bit and the exact current run of A's. The end of the
word is separately chargeable. The two witnesses exchange their end
contexts. Their combined extra charges form two repeatable loops.
-/

namespace SmallMachine1494QPrice
open SmallMachineSlow SmallMachine1494Stay SmallMachine1494Psi
open SmallMachine1494Gap (Valid)

structure Memory where
  recent : List State  -- newest first, at most two
  held : Bit
  gap : Nat
  deriving DecidableEq

def advance (r : Memory) (a : State) : Memory :=
  ⟨(a :: r.recent).take 2, low (out 1494 a r.held), if a = 0 then r.gap+1 else 0⟩

/-- `none` charges the final context once, even for an empty word. -/
abbrev Item := Memory × Option State

def readFrom (r : Memory) : List State → List Item
  | [] => [(r, none)]
  | a :: w => (r, some a) :: readFrom (advance r a) w

def items (w : List State) := readFrom ⟨[], 0, 0⟩ w

/-- Both witnesses start with CACACBAAAAAAACACBBBB. -/
private def common : List State := [2,0,2,0,2,1,0,0,0,0,0,0,0,2,0,2,1,1,1,1]
def u : List State := common ++ [0,2,1,0]
def v : List State := common ++ [0,0,0,0,2,0,0,0]
def afterU : List State := [2,0,2,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,2,0,2,0,2,0,0,0]
def afterV : List State := common ++ [0,2,0,2,1,1,1,1,1,1,0]

theorem period_u : Period u := period_of_check _ (by decide +kernel)
theorem period_v : Period v := period_of_check _ (by decide +kernel)
theorem image_u : orbit u 21 = afterU := by decide +kernel
theorem image_v : orbit v 21 = afterV := by decide +kernel

private def ca : Memory := ⟨[0,2], 1, 1⟩
private def cbb : Memory := ⟨[1,1], 1, 0⟩
def loopC := (readFrom ca [2,0,2,0]).take 4
def loopB := (readFrom cbb [1,1]).take 2

/-- Equality of multisets of actual items, without any numerical prices. -/
theorem ledger : (items afterU ++ items afterV).Perm
    (items u ++ items v ++ loopC ++ loopB) := by decide +kernel

private def repeatBlock (block : List State) : Nat → List State
  | 0 => []
  | n+1 => block ++ repeatBlock block n

def cword (n : Nat) := [2,0] ++ repeatBlock [2,0,2,0] n
def bword (n : Nat) := [2,1,1] ++ repeatBlock [1,1] n

theorem cword_rule (n : Nat) : Rule (cword n) := by
  have h : Valid (some 2) (repeatBlock [2,0,2,0] n) := by
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨rfl, rfl, rfl, rfl, ih⟩
  exact ⟨Or.inr rfl, rfl, rfl, h⟩

theorem bword_rule (n : Nat) : Rule (bword n) := by
  have h : Valid (some 1) (repeatBlock [1,1] n) := by
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨rfl, rfl, ih⟩
  exact ⟨Or.inr rfl, rfl, rfl, rfl, h⟩

def cost (f : Item → Int) (xs : List Item) : Int := (xs.map f).sum
def price (f : Item → Int) (w : List State) := cost f (items w)

private theorem cost_append (f : Item → Int) (xs ys : List Item) :
    cost f (xs ++ ys) = cost f xs + cost f ys := by
  simp only [cost, List.map_append, List.sum_append]

private theorem cost_perm (f : Item → Int) {xs ys : List Item} (p : xs.Perm ys) :
    cost f xs = cost f ys := by
  unfold cost
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- A negative constant increment contradicts even a uniform lower bound. -/
private theorem loop_nonneg (g : Nat → Int) (d L : Int) (lower : ∀ n, L ≤ g n)
    (step : ∀ n, g (n+1) = g n + d) : 0 ≤ d := by
  apply Classical.byContradiction
  intro h
  have dec (n : Nat) : g n + n ≤ g 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [step]; omega
  let k := (g 0 - L).toNat + 1
  have := dec k
  have := lower k
  omega

private theorem loopC_nonneg (f : Item → Int) (L : Int)
    (lower : ∀ w, Rule w → L ≤ price f w) : 0 ≤ cost f loopC := by
  apply loop_nonneg (fun n => price f (cword n)) _ L (fun n => lower _ (cword_rule n))
  intro n
  let pre := (items (cword 0)).take 2
  let rest := readFrom ca (repeatBlock [2,0,2,0] n)
  change cost f (pre ++ loopC ++ rest) = cost f (pre ++ rest) + cost f loopC
  simp only [cost_append]
  omega

private theorem loopB_nonneg (f : Item → Int) (L : Int)
    (lower : ∀ w, Rule w → L ≤ price f w) : 0 ≤ cost f loopB := by
  apply loop_nonneg (fun n => price f (bword n)) _ L (fun n => lower _ (bword_rule n))
  intro n
  let pre := (items (bword 0)).take 3
  let rest := readFrom cbb (repeatBlock [1,1] n)
  change cost f (pre ++ loopB ++ rest) = cost f (pre ++ rest) + cost f loopB
  simp only [cost_append]
  omega

/-- The two successful periods together have nonnegative drift, even
with signed prices and arbitrary charges at the end of each word. -/
theorem joint_drift (f : Item → Int) (L : Int)
    (lower : ∀ w, Rule w → L ≤ price f w) :
    price f u + price f v ≤ price f (orbit u 21) + price f (orbit v 21) := by
  have eq := cost_perm f ledger
  simp only [cost_append] at eq
  have := loopC_nonneg f L lower
  have := loopB_nonneg f L lower
  rw [image_u, image_v]
  unfold price
  omega

/-- No additive price using this joint context can drop on every
successful period. No upper bound on price is needed for exclusion. -/
theorem no_local_price (f : Item → Int) (L : Int)
    (lower : ∀ w, Rule w → L ≤ price f w) :
    ¬ ∀ w, Period w → price f (orbit w 21) < price f w := by
  intro h
  have := joint_drift f L lower
  have := h u period_u
  have := h v period_v
  omega

/-- In particular, no natural-valued price in `linear_of_price` can
agree with a sum of these charges on all rule words. -/
theorem no_nat_price (P : List State → Nat) (f : Item → Int)
    (reprP : ∀ w, Rule w → price f w = (P w : Int)) :
    ¬ ∀ w, Period w → P (orbit w 21) < P w := by
  intro drop
  apply no_local_price f 0 (by intro w hw; rw [reprP w hw]; omega)
  intro w hw
  rw [reprP w hw.1, reprP _ hw.next_rule]
  have := drop w hw
  omega

/-- Even arbitrary intermediate phase scores cannot help. Only the
boundary at phase zero has to use the local price. The position of the
strict drop can depend on the word. -/
theorem no_local_phases (f : Item → Int) (L : Int)
    (lower : ∀ w, Rule w → L ≤ price f w)
    (P : Nat → List State → Int) (start : P 0 = price f) (finish : P 21 = P 0) :
    ¬ ∀ w, Period w →
      (∀ i, i < 21 → P (i+1) (orbit w (i+1)) ≤ P i (orbit w i)) ∧
      (∃ i, i < 21 ∧ P (i+1) (orbit w (i+1)) < P i (orbit w i)) := by
  intro h
  apply no_local_price f L lower
  intro w hw
  obtain ⟨weak, i, hi, strict⟩ := h w hw
  have chain (a b : Nat) (hab : a ≤ b) (hb : b ≤ 21) :
      P b (orbit w b) ≤ P a (orbit w a) := by
    induction b with
    | zero => rw [show a = 0 by omega]; exact Int.le_refl _
    | succ b ih =>
      by_cases e : a = b+1
      · rw [e]; exact Int.le_refl _
      · exact Int.le_trans (weak b (by omega)) (ih (by omega) (by omega))
  have before := chain 0 i (by omega) (by omega)
  have after := chain (i+1) 21 (by omega) (by omega)
  rw [finish, start] at after
  rw [start, orbit] at before
  omega

end SmallMachine1494QPrice
