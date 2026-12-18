import SmallMachineDecision
import SmallMachineLift

/-!
# Short finite certificates for exact switch positions

A table begins with the distinct ordinary columns in order. Remaining
entries supply a closed trap for non-accepting reset trajectories. Each
row stores three masks and the index of a successor in that trap.
-/

namespace SmallMachineColumns
open SmallMachineSlow

def bits (p b : Nat) : Word p := fun i => low (b / 2^i.val)

abbrev Row := Nat × Nat × Nat × Nat

def column (p : Nat) (r : Row) : Column p := fun i =>
  (bits p r.1 i, if bits p r.2.1 i = 1 then 1 else
    if bits p r.2.2.1 i = 1 then 2 else 0)

def atRow (p : Nat) (rows : List Row) (i : Nat) :=
  column p (rows.getD i (0,0,0,0))

def nextIndex (n l i : Nat) := if i+1 < n then i+1 else n-l

def blocked (n l r i : Nat) : Bool := decide (n ≤ i ∨ i%l ≠ r)

variable {p : Nat}

/-- The only unchecked reset states are those at the proposed residue r.
We prove sufficiency for those states separately. -/
def Valid (w : Word p) (rows : List Row) (n l r : Nat) : Prop :=
  0 < n ∧ 0 < l ∧ l ≤ n ∧ n ≤ rows.length ∧
  encode (initial w) = encode (atRow p rows 0) ∧
  (∀ i : Fin n,
    encode (advance w false (atRow p rows i)) =
      encode (atRow p rows (nextIndex n l i))) ∧
  (∀ i : Fin rows.length, blocked n l r i = true →
    let j := (rows.getD i.val (0,0,0,0)).2.2.2
    j < rows.length ∧ blocked n l r j = true ∧
    encode (atRow p rows i) ≠ 0 ∧
    encode (advance w true (atRow p rows i)) = encode (atRow p rows j))

instance (w : Word p) (rows : List Row) (n l r : Nat) :
    Decidable (Valid w rows n l r) := by unfold Valid; infer_instance

private theorem zeros : encode (n:=p) (fun _ => (0,0)) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [encode]; simp [ih]

theorem required {w : Word p} {rows : List Row} {n l r d : Nat}
    (cert : Valid w rows n l r) (hit : Realized w d) : d%l = r := by
  obtain ⟨pos,hl,sml,le,start,lo,trap⟩ := cert
  have reach (t) : ∃ i < n, i%l = t%l ∧
      Nat.repeat (advance w false) t (initial w) = atRow p rows i := by
    induction t with
    | zero => exact ⟨0,pos,rfl,encode_inj _ _ start⟩
    | succ t ih =>
      obtain ⟨i,hi,e,h⟩ := ih
      refine ⟨nextIndex n l i,by unfold nextIndex; split <;> omega,?_,?_⟩
      · have eq : (i+1)%l = (t+1)%l := by
          rw [Nat.add_mod, e, ← Nat.add_mod]
        unfold nextIndex
        split
        · exact eq
        · rw [← eq, show i+1=n by omega]
          exact (show (n-l+l)%l = (n-l)%l by simp) ▸ (by rw [Nat.sub_add_cancel sml])
      · rw [Nat.repeat,h]
        exact encode_inj _ _ (lo ⟨i,hi⟩)
  have keep (m i : Nat) (h : i < rows.length) (b : blocked n l r i = true) :
      Nat.repeat (advance w true) m (atRow p rows i) ≠ fun _ => (0,0) := by
    induction m generalizing i with
    | zero =>
      intro e
      rw [Nat.repeat] at e
      exact (trap ⟨i,h⟩ b).2.2.1 (by change encode (atRow p rows i) = 0; rw [e, zeros])
    | succ m ih =>
      obtain ⟨a,b',_,next⟩ := trap ⟨i,h⟩ b
      rw [Nat.add_comm,rep_add,Nat.repeat,Nat.repeat]
      exact (encode_inj _ _ next).symm ▸ (ih _ a b')
  obtain ⟨i,hi,e,h⟩ := reach d
  obtain ⟨m,z⟩ := (column_test w d).mp hit
  rw [h] at z
  apply Classical.byContradiction
  intro ne
  exact keep m i (by omega) (by simp [blocked,e,ne]) z

/-- Relate a forward iterate witness to the cyclic row equations. -/
theorem of_follows {w : Word p} {d : Nat} {A : Nat → Nat}
    (hw : ∀ i : Fin p, low (A i.val) = w i)
    (h : SmallMachineLift.Realized (2^(d+1)) p A) : Realized w d := by
  obtain ⟨x,_,closed,parity⟩ := h
  let f := SmallMachineSwitch.step (2^(d+1))
  refine ⟨fun i => Nat.repeat f i.val x, fun i => ⟨?_,?_⟩⟩
  · rw [← hw]
    exact Fin.ext (parity i.val i.isLt)
  · change f (Nat.repeat f i.val x) = Nat.repeat f ((i.val+1)%p) x
    by_cases e : i.val+1 < p
    · rw [Nat.mod_eq_of_lt e]
      rfl
    · have last : i.val+1 = p := by omega
      change Nat.repeat f (i.val+1) x = _
      rw [last,Nat.mod_self,Nat.repeat]
      exact closed

end SmallMachineColumns
