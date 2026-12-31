import D217Facts
import D221Reduction

/-!
Generic reader calculation for D2.21. A stopped reader goes to an absorbing
zero-cost state. The terminal value for padding is the cost of reading enough
zero bits to stop. No 40338-specific theory is imported here.
-/
namespace D221
open SmallMachineSlow D220

structure Reader where
  edge : Nat → Nat → Nat × Nat
  start : Nat → Nat
  padding : Nat

/-- Consume exactly n low bits. The second component is the cost so far. -/
def path (r : Reader) (q : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (q, 0)
  | n+1, u =>
    let (q', pay) := r.edge q (u%2)
    let rest := path r q' n (u/2)
    (rest.1, pay + rest.2)

def digit (r : Reader) (b : Nat) (tail : Nat → Nat) (q : Nat) : Nat :=
  let (q', pay) := r.edge q b
  pay + tail q'

def read (r : Reader) (q u : Nat) : Nat :=
  D218.fold (digit r) (fun i => (path r i r.padding 0).2) u q

theorem read_step (r : Reader) (q u : Nat) (h : 0 < u) :
    read r q u = (r.edge q (u%2)).2 + read r (r.edge q (u%2)).1 (u/2) := by
  unfold read
  rw [D218.foldStep _ _ _ h]
  rfl

/-- Nonempty upper tails preserve all n digits, including written high zeros.
The final hypothesis checks the empty upper tail on its own. -/
theorem read_pack (r : Reader) (q n w j c u : Nat)
    (h : w < 2^n ∧ path r q n w = (j,c) ∧ read r q w = read r j 0 + c) :
    read r q (2^n*u+w) = read r j u + c := by
  have raw (i b s : Nat) (hs : 0 < s) (hb : b < 2^i) (a : Nat) :
      read r a (2^i*s+b) = read r (path r a i b).1 s + (path r a i b).2 := by
    induction i generalizing a b with
    | zero =>
      have : b = 0 := by simpa using hb
      simp [this, path]
    | succ i ih =>
      rw [Nat.pow_succ] at hb ⊢
      rw [Nat.mul_right_comm, read_step _ _ _ (by have := Nat.mul_pos (Nat.two_pow_pos i) hs; omega)]
      rw [show (2^i*s*2+b)%2 = b%2 by omega, show (2^i*s*2+b)/2 = 2^i*s+b/2 by omega,
          ih (b/2) (by omega), path]
      exact Nat.add_left_comm _ _ _
  by_cases z : u = 0
  · simpa [z] using h.2.2
  rw [raw n w u (by omega) h.1 q, h.2.1]

def score (r : Reader) (x : Nat) : Nat := read r (r.start (x%4)) (x/4)

def Bounded (m : Nat → Nat) : Prop :=
  ∀ x, onBlock x → ∃ B, ∀ t, m (run D216.code x t) ≤ B

/-- Any positive additive law for W turns an actual orbit ceiling into a
depth ceiling. The bound applies to each fixed seed separately. -/
theorem cost_of_depth (m : Nat → Nat) (g : Nat)
    (gain : ∀ y, onBlock y → m (insertB y) = m y + g)
    (k y : Nat) (hy : onBlock y) :
    m (Depth.iter insertB k y) = m y + g*k := by
  induction k generalizing y with
  | zero => simp [Depth.iter]
  | succ k ih =>
    rw [Depth.iter, ih _ (insideB _ hy), gain _ hy, Nat.mul_succ]
    omega

theorem depth_of_score (m : Nat → Nat) (g : Nat) (hg : 0 < g)
    (gain : ∀ y, onBlock y → m (insertB y) = m y + g) (bound : Bounded m)
    (x : Nat) (hx : onBlock x) :
    ∃ K : Nat, ∀ t k y : Nat, onBlock y →
      run D216.code x t = Depth.iter insertB k y → k ≤ K := by
  obtain ⟨B, cap⟩ := bound x hx
  refine ⟨B/g, ?_⟩
  intro t k y hy h
  have b := cap t
  rw [h, cost_of_depth m g gain k y hy] at b
  rw [Nat.le_div_iff_mul_le hg, Nat.mul_comm]
  omega

end D221
