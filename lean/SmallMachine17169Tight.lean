import SmallMachine17169DFA

/-!
# Equality in the two-tick score bound

The credit proof compares the bits of y = F²(x) to those of F²(y).
On equality, every inequality on the actual path must be tight, including
the initial credit and the final charge. Pair the credit nodes with reader
states to certify that the reader accepts every such y.
-/

namespace SmallMachine17169
open SmallMachineSlow SmallMachineGrowth SmallMachinePump SmallMachineCost

deriving instance DecidableEq for SmallMachineCost.Node

/-- The reader follows bits emitted by the first stack, including the
last one. A strict credit inequality needs no matching reader state. -/
def Tight (D : DFA) (R : List (Node × Nat)) : Prop :=
  (∀ t ∈ R, ∀ d ∈ [0,1],
    let p := t.1
    let y := feed 17169 p.a d
    let z := feed 17169 p.b y.2
    (∃ q ∈ cert.tab, SmallMachineCost.Edge 17169 rule p d q ∧
      (q.credit + pay rule p.z z.2 = p.credit + pay rule p.x y.2 →
        (q, D.go t.2 y.2) ∈ R)) ∧
    (y.2 = 1 → y.1 ∉ cert.bad →
      cost rule p.z (stack 17169 p.b 1) = cost rule p.x 1 + p.credit →
      D.read t.2 1 = true)) ∧
  (∀ p ∈ List.range 4, ∀ v ∈ List.range 4,
    let a := split 17169 2 (start 17169 p 2) v
    let paid := takeCost rule 2 rule.root a.2
    ∃ q ∈ cert.tab, q.a = a.1 ∧ q.b = start 17169 a.2 2 ∧
      q.x = paid.1 ∧ q.z = rule.root ∧ q.skip = 0 ∧ q.credit ≤ paid.2 ∧
      (q.credit = paid.2 → (q, D.go (D.go 0 (a.2%2)) (a.2/2)) ∈ R)) ∧
  (∀ y ∈ List.range 4, score (run 17169 y 2) = score y → D.read 0 y = true)

set_option synthInstance.maxSize 256 in
instance (D : DFA) (R : List (Node × Nat)) : Decidable (Tight D R) := by
  unfold Tight
  infer_instance

private theorem tight_suffix {D : DFA} {R : List (Node × Nat)} (h : Tight D R)
    (x u : Nat) (p : Node) (i : Nat) (hp : p ∈ cert.tab) (hr : (p,i) ∈ R)
    (hs : p.skip = 0) (hx : 0 < x) (eq : x = stack 17169 p.a u)
    (same : cost rule p.z (stack 17169 p.b x) = cost rule p.x x + p.credit) :
    D.read i x = true := by
  have hf : Flushes 17169 := checked.1
  have hn : Nonzero 17169 cert.bad := checked.2.2.1
  have hc : SmallMachineCost.Closed 17169 rule cert.bad cert.tab := checked.2.2.2.1
  induction x using Nat.strongRecOn generalizing u p i with
  | ind x ih =>
    obtain ⟨⟨q,hq,⟨ha,hb,h1,h2,hskip,hw⟩,follow⟩,final⟩ :=
      h.1 (p,i) hr (u%2) (by simp; omega)
    dsimp only at ha hb h1 h2 hskip hw follow final
    rw [stack_step hf] at eq
    have hy := feed_bit 17169 p.a (u%2) (Nat.mod_lt _ (by decide))
    have e : (feed 17169 p.a (u%2)).2 = x%2 := by omega
    have e' : x/2 = stack 17169 (feed 17169 p.a (u%2)).1 (u/2) := by omega
    by_cases hx1 : x = 1
    · rw [hx1] at same ⊢
      apply final (by omega) _ same
      intro mem
      have := hn.sound hf _ mem (u/2)
      omega
    rw [e] at hb h1 h2 hw follow
    have sq : q.skip = 0 := by rw [hskip,hs]
    have rest : x/2 = stack 17169 q.a (u/2) := by rw [ha,e']
    -- The suffix bound, edge inequality and padding bound sum to the
    -- current bound. Equality forces the edge and suffix to be tight.
    have less := hc.bound hf hn (x/2) (u/2) q hq rest (by rw [sq]; simp; omega)
    rw [hb,h1,h2] at less
    rw [stack_step hf, cost_step rule p.x x hx] at same
    have pad := padded rule p.z _ (stack 17169 (feed 17169 p.b (x%2)).1 (x/2))
      (feed_bit 17169 p.b (x%2) (Nat.mod_lt _ (by decide))) (hc p hp).1
    rw [D.read_step i x hx]
    apply ih (x/2) (by omega) (u/2) q _ hq (follow (by omega)) sq (by omega) rest
    rw [hb,h1,h2]
    omega

/-- Equality on the image of two ticks forces acceptance of the earlier
value. No choice of a unique preimage or accepting path is needed. -/
theorem tight_sound (D : DFA) (R : List (Node × Nat)) (h : Tight D R) (x : Nat)
    (eq : score (run 17169 x 4) = score (run 17169 x 2)) :
    D.read 0 (run 17169 x 2) = true := by
  rw [show 4 = 2 + 2 by rfl, run_add] at eq
  by_cases small : run 17169 x 2 < 4
  · exact h.2.2 _ (List.mem_range.mpr small) eq
  have hf : Flushes 17169 := checked.1
  have hn : Nonzero 17169 cert.bad := checked.2.2.1
  have hc : SmallMachineCost.Closed 17169 rule cert.bad cert.tab := checked.2.2.2.1
  let p := x%4
  let v := x/4%4
  let u := x/4/4
  have hp : p < 4 := Nat.mod_lt _ (by decide)
  have hv : v < 4 := Nat.mod_lt _ (by decide)
  have repr : x = p + 2^2 * (v + 2^2*u) := by
    unfold p v u
    omega
  obtain ⟨q,hq,ha,hb,h1,h2,hs,hw,initial⟩ :=
    h.2.1 p (List.mem_range.mpr hp) v (List.mem_range.mpr hv)
  -- Two bits start the first stack. Its next two outputs start the
  -- second stack, fund the credit and advance the reader.
  obtain ⟨low,part⟩ := split_eq hf 2 (start 17169 p 2) v u hv
  have e := start_eq hf p (v + 2^2*u) 2
  rw [← repr, Nat.div_eq_of_lt hp, Nat.zero_add, part] at e
  rw [e] at small eq ⊢
  let a := split 17169 2 (start 17169 p 2) v
  let y := stack 17169 a.1 u
  have pos : 0 < y := by unfold y a; omega
  have rest : y = stack 17169 q.a u := by rw [ha]
  have less := hc.bound hf hn y u q hq rest (by rw [hs]; exact pos)
  rw [hb,h1,h2] at less
  change score (run 17169 (a.2 + 2^2*y) 2) = score (a.2 + 2^2*y) at eq
  unfold score a at eq
  rw [start_eq hf, Nat.div_eq_of_lt low, Nat.zero_add, take_eq rule 2 _ _ _ low pos] at eq
  change D.read 0 (a.2 + 4*y) = true
  have lt : a.2 < 4 := low
  rw [D.read_step 0 _ (by omega), show (a.2+4*y)%2 = a.2%2 by omega,
      D.read_step _ _ (by omega), show (a.2+4*y)/2%2 = a.2/2 by omega,
      show (a.2+4*y)/2/2 = y by omega]
  apply tight_suffix h y u q _ hq (initial (by omega)) hs pos rest
  rw [hb,h1,h2]
  omega

end SmallMachine17169
