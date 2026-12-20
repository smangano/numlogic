import SmallMachine17169DFA
import SmallMachine17169Min

/-!
# Certifying one preimage intersection

The three components of a product state follow the first reader, the
two-tick scan and the previous reader, respectively. A candidate quotient
supplies a label for every product state. Check both successors and the
end of the input at each state, including the two-tick flush.

Only inclusion into the new reader is required. The proof uses neither
minimality nor an assumption that the generator explored every state.
-/

namespace SmallMachine17169.Preimage
open SmallMachineSlow SmallMachineGrowth

abbrev Point := Nat × List State × Nat

def rowAt (d : Rows) (q : Nat) := d[q]?.getD (0, 0, false)
def go (d : Rows) (q b : Nat) := if b = 0 then (rowAt d q).1 else (rowAt d q).2.1
def ok (d : Rows) (q : Nat) := (rowAt d q).2.2
def head (d : Rows) (r : Nat) := go d (go d 0 (r%2)) (r/2)

def read (d : Rows) (q x : Nat) : Bool :=
  if x = 0 then ok d q else read d (go d q (x%2)) (x/2)
termination_by x
decreasing_by omega

theorem read_list (d : DFA) (q x : Nat) : read d.rows.toArray q x = d.read q x := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    rw [read, DFA.read]
    split
    · simp [ok, rowAt, DFA.ok, DFA.row]
    · rw [ih _ (by omega)]
      simp [go, rowAt, DFA.go, DFA.row]

private theorem read_step (d : Rows) (q x : Nat) (h : 0 < x) :
    read d q x = read d (go d q (x%2)) (x/2) := by
  rw [read, if_neg (Nat.ne_of_gt h)]

private theorem read_head (d : Rows) (x : Nat) (h : 4 ≤ x) :
    read d 0 x = read d (head d (x%4)) (x/4) := by
  rw [read_step d 0 _ (by omega), read_step d _ (x/2) (by omega), head,
      show x%4%2 = x%2 by omega, show x%4/2 = x/2%2 by omega,
      show x/2/2 = x/4 by omega]

-- A zero emitted above the significant bits of the output must be harmless.
private theorem read_emit (d : Rows) (q b x : Nat) (hb : b < 2)
    (pad : ok d q = ok d (go d q 0)) :
    read d q (b+2*x) = read d (go d q b) x := by
  by_cases h : b+2*x = 0
  · have : b = 0 := by omega
    subst b
    rw [show x = 0 by omega]
    change read d q 0 = read d (go d q 0) 0
    rw [read, if_pos rfl, read, if_pos rfl, pad]
  rw [read_step d q _ (by omega), show (b+2*x)%2 = b by omega,
      show (b+2*x)/2 = x by omega]

structure Witness where
  points : Array Point
  raw : Rows
  label : Array Nat

namespace Witness

def atPoint (w : Witness) (k : Nat) := w.points[k]?.getD (0, [], 0)
def idAt (w : Witness) (k : Nat) := w.label[k]?.getD 0

/-- The first three rows correspond to the empty and the two one-bit
prefixes. After that, each state carries a real product triple. -/
def Link (w : Witness) (k : Nat) (p : Point) (t : Nat) : Prop :=
  3 ≤ k ∧ k < w.points.size ∧ w.atPoint k = p ∧ w.idAt k = t

def Initial (w : Witness) (e d a : Rows) : Prop :=
  ∀ r ∈ List.range 4,
    (read e 0 r = true → read d 0 (run 17169 r 2) = true → read a 0 r = true) ∧
    w.Link (head w.raw r) (head e r, start 17169 r 2, 0) (head a r)

def Local (w : Witness) (e d a : Rows) (k : Nat) : Prop :=
  3 ≤ k →
  let p := w.atPoint k
  let i := p.1
  let u := p.2.1
  let j := p.2.2
  let t := w.idAt k
  ok d j = ok d (go d j 0) ∧
  (ok e i = true → read d j (stack 17169 u 0) = true → ok a t = true) ∧
  ∀ b ∈ [0,1],
    let f := feed 17169 u b
    w.Link (go w.raw k b) (go e i b, f.1, go d j f.2) (go a t b)

instance (w : Witness) (e d a : Rows) : Decidable (w.Initial e d a) := by
  unfold Initial Link
  infer_instance

instance (w : Witness) (e d a : Rows) (k : Nat) : Decidable (w.Local e d a k) := by
  unfold Local Link
  infer_instance

def check (w : Witness) (e d a : Rows) : Bool :=
  decide (w.Initial e d a) &&
  (List.range w.points.size).all (fun k => decide (w.Local e d a k))

private theorem suffix {w : Witness} {e d a : Rows}
    (h : ∀ k, k < w.points.size → w.Local e d a k)
    (x k i j t : Nat) (u : List State) (link : w.Link k (i,u,j) t)
    (he : read e i x = true) (hd : read d j (stack 17169 u x) = true) :
    read a t x = true := by
  induction x using Nat.strongRecOn generalizing k i j t u with
  | ind x ih =>
    obtain ⟨lo,hi,pt,id⟩ := link
    have here := h k hi lo
    rw [pt,id] at here
    obtain ⟨pad,stop,step⟩ := here
    by_cases hz : x = 0
    · subst x
      rw [read, if_pos rfl] at he ⊢
      exact stop he hd
    rw [read_step _ _ _ (by omega)] at he ⊢
    rw [stack_step (c := 17169) checked.1, read_emit d j _ _
        (feed_bit _ _ _ (Nat.mod_lt _ (by decide))) pad] at hd
    exact ih _ (by omega) _ _ _ _ _ (step (x%2) (by simp; omega)) he hd

theorem sound {w : Witness} {e d a : Rows} (h : w.check e d a = true) (x : Nat)
    (he : read e 0 x = true) (hd : read d 0 (run 17169 x 2) = true) :
    read a 0 x = true := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  obtain ⟨init,rows⟩ := h
  have root := of_decide_eq_true init
  by_cases small : x < 4
  · exact (root x (List.mem_range.mpr small)).1 he hd
  have localOK (k : Nat) (hk : k < w.points.size) : w.Local e d a k :=
    of_decide_eq_true (List.all_eq_true.mp rows k (List.mem_range.mpr hk))
  have hr : x%4 < 4 := Nat.mod_lt _ (by decide)
  have eq := start_eq (c := 17169) checked.1 (x%4) (x/4) 2
  rw [show x%4 + 2^2 * (x/4) = x by omega, Nat.div_eq_of_lt hr, Nat.zero_add] at eq
  rw [eq] at hd
  rw [read_head _ x (by omega)] at he ⊢
  exact suffix localOK _ _ _ _ _ _ (root _ (List.mem_range.mpr hr)).2 he hd

end Witness
end SmallMachine17169.Preimage
