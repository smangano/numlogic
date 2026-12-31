import D222cCore
import D222cTrie

/-!
# D2.22c · One-step implication on a finite cover

At depth i the current residual is the output of the first i scans on
zero. An absent guard leaves this residual unrestricted. A failed
antecedent allows pruning the entire subtree. A failed consequent must
be carried to the end, since a later antecedent may still fail.
-/

namespace D222c
open SmallMachineSlow SmallMachineGrowth SmallMachinePump Trie

private def test (h : Option Nat) (i z : Nat) : Bool :=
  match h with
  | none => true
  | some d => decide (z < 2^(i+d))

/-- If the shifted test is identical to the next antecedent, no
additional comparison is needed. -/
private def pending (h : Option Nat) (rest : List (Option Nat)) (i z : Nat)
    (good : Bool) : Bool :=
  if rest[0]? == some h then good else good && test h i z

private def walk (c : Nat) : Trie → List (Option Nat) → Nat → Nat → Bool → Bool
  | empty, _, _, _, _ => true
  | leaf, [], _, _, good => good
  | leaf, _ :: _, _, _, _ => false
  | node _ _ _, [], _, _, _ => false
  | node x y w, h :: rest, i, z, good =>
    if test h i z then
      walk c x rest (i+1) (scan c 0 z) (pending h rest (i+1) (scan c 0 z) good) &&
      walk c y rest (i+1) (scan c 1 z) (pending h rest (i+1) (scan c 1 z) good) &&
      walk c w rest (i+1) (scan c 2 z) (pending h rest (i+1) (scan c 2 z) good)
    else true

def valid (c : Nat) (a : List (Option Nat)) (t : Trie) : Bool :=
  walk c t a 0 0 true

private def guards (c : Nat) (a : List (Option Nat)) (qs : List State) (i z s : Nat) : Prop :=
  ∀ j d : Nat, a[j]? = some (some d) →
    stack c (qs.take (j+s)) z < 2^(i+(j+s)+d)

private theorem tail {c : Nat} {a : List (Option Nat)} {h : Option Nat}
    {qs : List State} {q : State} {i z s : Nat} :
    guards c (h :: a) (q :: qs) i z s →
    guards c a qs (i+1) (scan c q z) s := by
  intro ok j d hd
  simpa only [Nat.succ_add, List.take_succ_cons, stack, Nat.add_succ] using
    ok (j+1) d hd

private theorem cons {c : Nat} {a : List (Option Nat)} {h : Option Nat}
    {qs : List State} {q : State} {i z : Nat} {good : Bool}
    (ant : guards c a qs (i+1) (scan c q z) 0)
    (ok : pending h a (i+1) (scan c q z) good = true ∧
      guards c a qs (i+1) (scan c q z) 1) :
    good = true ∧ guards c (h :: a) (q :: qs) i z 1 := by
  obtain ⟨p, post⟩ := ok
  unfold pending at p
  have ready : good = true ∧ test h (i+1) (scan c q z) = true := by
    split at p
    · rename_i e
      refine ⟨p, ?_⟩
      cases h with
      | none => rfl
      | some d =>
        exact decide_eq_true (ant 0 d (eq_of_beq e))
    · exact (Bool.and_eq_true _ _).mp p
  refine ⟨ready.1, ?_⟩
  intro j d hd
  cases j with
  | zero =>
    have e : h = some d := Option.some.inj hd
    rw [e] at ready
    exact of_decide_eq_true ready.2
  | succ j =>
    simpa only [Nat.succ_add, List.take_succ_cons, stack, Nat.add_succ] using post j d hd

private theorem walk_sound (c : Nat) (t : Trie) (a : List (Option Nat))
    (i z : Nat) (good : Bool) (qs : List State) (memQ : mem t qs = true)
    (ant : guards c a qs i z 0) (ok : walk c t a i z good = true) :
    good = true ∧ guards c a qs i z 1 := by
  induction t generalizing a i z good qs with
  | empty => cases qs <;> simp [mem] at memQ
  | leaf =>
    cases a with
    | nil => exact ⟨ok, by simp [guards]⟩
    | cons => simp [walk] at ok
  | node x y w ix iy iw =>
    cases qs with
    | nil => simp [mem] at memQ
    | cons q qs =>
      cases a with
      | nil => simp [walk] at ok
      | cons h rest =>
        have pre : test h i z = true := by
          cases h with
          | none => rfl
          | some d => exact decide_eq_true (ant 0 d rfl)
        rw [walk, if_pos pre, Bool.and_eq_true, Bool.and_eq_true] at ok
        have entry := tail ant
        apply cons entry
        have states : ∀ v : State, v = 0 ∨ v = 1 ∨ v = 2 := by decide
        rcases states q with rfl | rfl | rfl
        · exact ix _ _ _ _ _ memQ entry ok.1.1
        · exact iy _ _ _ _ _ memQ entry ok.1.2
        · exact iw _ _ _ _ _ memQ entry ok.2

theorem preserve {c : Nat} (hf : Flushes c) (a : List (Option Nat))
    (zero : a[0]? = some (some 0)) (tree : Nat → Trie) (base : tree 0 = .leaf)
    (grow : ∀ i : Fin a.length, covers c (tree i.val) (tree (i.val+1)) true = true)
    (closed : covers c (tree a.length) (tree a.length) false = true)
    (ok : valid c a (tree a.length) = true) (x n : Nat) (hn : a.length ≤ n)
    (start : Holds c x n a) : Holds c (tick c x) n a := by
  have hx : x < 2^n := start 0 0 zero
  have pos := (List.getElem?_eq_some_iff.mp zero).choose
  have memQ := membership c x n a.length hn pos tree base grow closed
  have pre : guards c a (cut c x n a.length) 0 0 0 := by
    intro j d hd
    have hj := (List.getElem?_eq_some_iff.mp hd).choose
    simpa only [Nat.zero_add, Nat.add_zero] using
      (cut_iff hf hx (Nat.le_of_lt hj) hn d).mp (start j d hd)
  have post := (walk_sound c _ a 0 0 true _ memQ pre ok).2
  intro j d hd
  have hj := (List.getElem?_eq_some_iff.mp hd).choose
  have hr : run c (tick c x) j = run c x (j+1) := by
    rw [Nat.add_comm j, run_add]; rfl
  rw [hr]
  apply (cut_iff hf hx (show j+1 ≤ a.length from hj) hn d).mpr
  simpa only [Nat.zero_add] using post j d hd

end D222c
