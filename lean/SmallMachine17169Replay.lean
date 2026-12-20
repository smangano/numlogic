import SmallMachine17169Chain

/-!
# A finite simulation for all eleven comparisons

Each row records eleven reader/scan pairs, a state of the final nine-state
reader and successor indices for bits zero and one. A missing successor
is allowed only when a reader has already rejected every continuation.
The data are untrusted. Check both transitions and the empty suffix.
-/

namespace SmallMachine17169.Cascade

structure Table where
  count : Nat
  cells : List Cell
  page : Nat → Nat

namespace Table

-- A page contains 32 rows of 100 bits, low row first. The low 66 bits
-- select 11 cells. The next four bits select the state of lastReader.
-- Two 15-bit indices complete the row.
def entry (t : Table) (i : Nat) : Nat :=
  t.page (i / 32) >>> (100 * (i % 32))

def unpack (t : Table) : Nat → Nat → Line
  | 0, _ => []
  | n+1, v => t.cells[v % 64]?.getD (0,[]) :: unpack t n (v / 64)

def line (t : Table) (i : Nat) := t.unpack 11 (t.entry i % 2^66)
def label (t : Table) (i : Nat) := (t.entry i >>> 66) % 16
def edge (t : Table) (i b : Nat) := (t.entry i >>> (70 + 15*b)) % 32768

def checkStep (t : Table) (i b : Nat) : Bool :=
  match step (t.line i) b with
  | none => true
  | some s =>
    let j := t.edge i b
    j < t.count && t.label j == lastReader.go (t.label i) b && s == t.line j

def checkRow (t : Table) (i : Nat) : Bool :=
  (lastReader.ok (t.label i) || !(accepts (t.line i) 0)) &&
  t.checkStep i 0 && t.checkStep i 1

def block (t : Table) (i n : Nat) : Bool :=
  (List.range n).all fun k => t.checkRow (i+k)

-- Keep the block opaque during concatenation. Only the endpoints need to
-- reduce when two certificates are joined.
structure Verified (t : Table) (i n : Nat) : Prop where
  valid : t.block i n = true

theorem join {t : Table} {i m n : Nat}
    (a : t.Verified i m) (b : t.Verified (i+m) n) :
    t.Verified i (m+n) := by
  refine ⟨?_⟩
  have left := a.valid
  have right := b.valid
  unfold block at *
  apply List.all_eq_true.mpr
  intro k hk
  have := List.mem_range.mp hk
  by_cases small : k < m
  · exact List.all_eq_true.mp left k (List.mem_range.mpr small)
  have h := List.all_eq_true.mp right (k-m) (List.mem_range.mpr (by omega))
  rwa [show i+m+(k-m) = i+k by omega] at h

private theorem suffix {t : Table} (rows : t.block 0 t.count = true)
    (x i : Nat) (hi : i < t.count) (hx : accepts (t.line i) x = true) :
    lastReader.read (t.label i) x = true := by
  induction x using Nat.strongRecOn generalizing i with
  | ind x ih =>
    have check := List.all_eq_true.mp rows i (List.mem_range.mpr hi)
    simp only [Nat.zero_add, checkRow, Bool.and_eq_true] at check
    obtain ⟨⟨stop,zero⟩,one⟩ := check
    by_cases hz : x = 0
    · subst x
      rw [DFA.read_zero]
      simpa only [hx, Bool.not_true, Bool.or_false] using stop
    let b := x%2
    have hb : b < 2 := Nat.mod_lt _ (by decide)
    have edgeOK : t.checkStep i b = true := by
      rcases (show b = 0 ∨ b = 1 by omega) with e|e
      · exact e.symm ▸ zero
      · exact e.symm ▸ one
    have h : accepts (t.line i) (b+2*(x/2)) = true := by
      rwa [show b+2*(x/2) = x from Nat.mod_add_div x 2]
    obtain ⟨s, moved, tail⟩ := step_sound _ _ _ hb h
    simp only [checkStep, moved, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at edgeOK
    obtain ⟨⟨bound, labelEq⟩, lineEq⟩ := edgeOK
    rw [lineEq] at tail
    rw [DFA.read_step _ _ _ (by omega)]
    exact labelEq ▸ ih (x/2) (by omega) _ bound tail

theorem sound {t : Table}
    (init : 0 < t.count ∧ t.line 0 = startLine 11 ∧ t.label 0 = 0)
    (rows : t.block 0 t.count = true) : allLayers := by
  intro y hy
  rw [← init.2.1] at hy
  simpa only [init.2.2] using suffix rows y 0 init.1 hy

end Table
end SmallMachine17169.Cascade
