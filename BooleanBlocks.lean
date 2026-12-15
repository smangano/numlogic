import BooleanSmall
import BooleanParity

/-!
# Boolean descent by inspecting the top four wires

A block is light when at most three of its five parity wires are true.
The five clocks consume five wires and leave at most three carry circuits
on the rest. We slide these circuits up to any cut. At the top of the word
only a four-wire Boolean transition table is needed. Six light blocks
extinguish the top wire, irrespective of all lower wires.

No bound on the intermediate storage width is imposed.
-/

namespace BooleanMachine

/-- Keep a token for each tick using the adder branch. -/
def pulses (x : Bits) : Nat → List Bool
  | 0 => []
  | n+1 => if x 0 then true :: pulses (collatz x) n else pulses (collatz x) n

def Light (x : Bits) : Prop :=
  pulses x 5 = [] ∨ pulses x 5 = [true] ∨
  pulses x 5 = [true,true] ∨ pulses x 5 = [true,true,true]

namespace Blocks

private def layers : List Bool → Bits → Bits → Prop
  | [], x, y => y = x
  | _ :: bs, x, y => ∃ c, layers bs (mul c x) y

/-- Discarding lower wires changes only the incoming carry. -/
private theorem slide (n : Nat) (x : Bits) (c : Carry) :
    ∃ d, run tail (mul c x) n = mul d (run tail x n) := by
  induction n generalizing c x with
  | zero => exact ⟨c,rfl⟩
  | succ n ih => exact ih (tail x) (next c (x 0))

private theorem slide_layers {bs : List Bool} {x y : Bits} (n : Nat)
    (h : layers bs x y) : layers bs (run tail x n) (run tail y n) := by
  induction bs generalizing x with
  | nil => exact congrArg (fun z => run tail z n) (show y = x from h)
  | cons b bs ih =>
    obtain ⟨c,h⟩ := h
    obtain ⟨d,hd⟩ := slide n x c
    exact ⟨d, hd ▸ ih h⟩

private theorem factor (n : Nat) (x : Bits) :
    layers (pulses x n) (run tail x n) (run collatz x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pulses, run_succ, run_succ]
    have h := ih (collatz x)
    cases b : x 0 with
    | false =>
      rw [show collatz x = tail x by simp [collatz,b]] at h
      simpa [b, collatz] using h
    | true =>
      have e : collatz x = mul .c2 (tail x) := by simp [collatz,b]
      rw [e] at h ⊢
      obtain ⟨d,hd⟩ := slide n (tail x) .c2
      rw [hd] at h
      exact ⟨d,h⟩

/-- A bypass or an adder with one of its three possible carry states. -/
private abbrev Chip := Option Carry
private def fire : Chip → Machine
  | none => id
  | some c => mul c

private def panel (a b c : Chip) (x : Bits) : Bits :=
  run tail (fire c (fire b (fire a x))) 5

/-- At every cut with at least five wires below, the upper stream
experiences one of the same possible panels. -/
private theorem panel_of_light (x : Bits) (h : Light x) (n : Nat) :
    ∃ a b c, run tail (run collatz x 5) (n+5) =
      panel a b c (run tail x (n+5)) := by
  have hl := slide_layers n (factor 5 x)
  rw [← run_add, Nat.add_comm 5] at hl
  rw [run_add]
  rcases h with e|e|e|e <;> rw [e] at hl
  · exact ⟨none, none, none, congrArg (fun z => run tail z 5) hl⟩
  · obtain ⟨a,ha⟩ := hl
    exact ⟨some a, none, none, congrArg (fun z => run tail z 5) ha⟩
  · obtain ⟨a,b,hab⟩ := hl
    exact ⟨some a, some b, none, congrArg (fun z => run tail z 5) hab⟩
  · obtain ⟨a,b,c,habc⟩ := hl
    exact ⟨some a, some b, some c, congrArg (fun z => run tail z 5) habc⟩

/-- Each chip uses at most two more wires once the input goes dark. -/
private theorem extra_two (a : Chip) {x : Bits} {n : Nat}
    (h : run tail x n = zeros) : run tail (fire a x) (n+2) = zeros := by
  rw [run_add]
  cases a with
  | none => change run tail (run tail x n) 2 = zeros; rw [h]; rfl
  | some c =>
    obtain ⟨d,hd⟩ := slide n x c
    rw [fire,hd,h]
    exact mul_flush d

/- The upper four wires a,b,c,d are read high to low. The guards
successively rule out 111*, 11**, 11** or 1011, 11** or 101*,
and finally all high patterns starting in 1 except 1000. -/
private def g1 (x : Bits) := !(x 3 && x 2 && x 1)
private def g2 (x : Bits) := !(x 3 && x 2)
private def g3 (x : Bits) := !(x 3 && (x 2 || (x 1 && x 0)))
private def g4 (x : Bits) := !(x 3 && (x 2 || x 1))
private def g5 (x : Bits) := !(x 3 && (x 2 || x 1 || x 0))

private def check (x y : Bits) : Bool :=
  !y 4 && (g1 y && ((!g1 x || g2 y) && ((!g2 x || g3 y) &&
     ((!g3 x || g4 y) && ((!g4 x || g5 y) && (!g5 x || !y 3))))))

private def allChips (f : Chip → Bool) :=
  f none && (f (some .c0) && (f (some .c1) && f (some .c2)))

private theorem allChips_ok (f : Chip → Bool) (h : allChips f = true) (a : Chip) :
    f a = true := by
  simp only [allChips, Bool.and_eq_true] at h
  match a with
  | none => exact h.1
  | some .c0 => exact h.2.1
  | some .c1 => exact h.2.2.1
  | some .c2 => exact h.2.2.2

private def table (x : Bits) :=
  allChips fun a => allChips fun b => allChips fun c => check x (panel a b c x)

private theorem top_table (w x y z : Bool) :
    table (push w (push x (push y (push z zeros)))) = true := by
  cases w <;> cases x <;> cases y <;> cases z <;> decide +kernel

private theorem trim_top {x : Bits} {n : Nat} (h : run tail x (n+1) = zeros)
    (e : x n = false) : run tail x n = zeros := by
  have zero_at (n : Nat) (x : Bits) : run tail x n 0 = x n := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ih (tail x)
  rw [run_succ_end] at h
  rw [← push_tail (run tail x n), h, zero_at, e]
  exact push_tail zeros

private theorem panel_rule {x : Bits} (h : run tail x 4 = zeros) (a b c : Chip) :
    run tail (panel a b c x) 4 = zeros ∧ check x (panel a b c x) = true := by
  have eq := top_table (x 0) (tail x 0) (tail (tail x) 0) (tail (tail (tail x)) 0)
  change tail (tail (tail (tail x))) = zeros at h
  rw [← h, push_tail, push_tail, push_tail, push_tail] at eq
  have ok : check x (panel a b c x) = true :=
    allChips_ok _ (allChips_ok _ (allChips_ok _ eq a) b) c
  have bound : run tail (panel a b c x) 5 = zeros :=
    extra_two c (extra_two b (extra_two a (n := 4) h))
  exact ⟨trim_top bound (by simpa only [Bool.not_eq_true'] using ((Bool.and_eq_true _ _).mp ok).1), ok⟩

private structure Progress (x y : Bits) : Prop where
  bounded : run tail y 4 = zeros
  first : g1 y = true
  second : g1 x = true → g2 y = true
  third : g2 x = true → g3 y = true
  fourth : g3 x = true → g4 y = true
  fifth : g4 x = true → g5 y = true
  final : g5 x = true → y 3 = false

private theorem block {n : Nat} {x : Bits} (h : Light x)
    (bound : run tail (run tail x (n+5)) 4 = zeros) :
    Progress (run tail x (n+5)) (run tail (run collatz x 5) (n+5)) := by
  obtain ⟨a,b,c,e⟩ := panel_of_light x h n
  rw [e]
  obtain ⟨hb,hc⟩ := panel_rule bound a b c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨_,j,k,l,m,p,q⟩ := hc
  exact ⟨hb,j, fun h => k.resolve_left (by rw [h]; decide), fun h => l.resolve_left (by rw [h]; decide),
    fun h => m.resolve_left (by rw [h]; decide), fun h => p.resolve_left (by rw [h]; decide),
    fun h => q.resolve_left (by rw [h]; decide)⟩

end Blocks

/-- Consecutive nonoverlapping five-tick blocks starting at the current tick. -/
def LightBlocks (x : Bits) : Nat → Prop
  | 0 => True
  | n+1 => Light x ∧ LightBlocks (run collatz x 5) n

/-- A uniform statement at every width. The low wires below the panel
are unrestricted. Width n+9 suffices at the start and n+8 at the end. -/
theorem light_blocks_shrink {x : Bits} {n : Nat}
    (bound : run tail x (n+9) = zeros) (good : LightBlocks x 6) :
    run tail (run collatz x 30) (n+8) = zeros := by
  obtain ⟨u,v,w,s,t,r,_⟩ := good
  have h1 := Blocks.block (n := n) u (by rw [← run_add]; exact bound)
  have h2 := Blocks.block v h1.bounded
  have h3 := Blocks.block w h2.bounded
  have h4 := Blocks.block s h3.bounded
  have h5 := Blocks.block t h4.bounded
  have h6 := Blocks.block r h5.bounded
  have off := h6.final (h5.fifth (h4.fourth (h3.third (h2.second h1.first))))
  have done := Blocks.trim_top (n := 3) h6.bounded off
  rw [← run_add] at done
  exact done

/-- The same width argument works for all finite inputs, since their
high wires are actually off, not just unspecified. -/
theorem finite_of_cut {x : Bits} {w : Nat} (h : run tail x w = zeros) :
    FiniteInput x := by
  induction w generalizing x with
  | zero => rw [run_zero] at h; exact h.symm ▸ finite_zeros
  | succ w ih =>
    rw [← push_tail x]
    exact (ih (x := tail x) h).push _

theorem LightBlocks.at_ticks (x : Bits) (n : Nat) :
    LightBlocks x n ↔ ∀ i, i < n → Light (run collatz x (5*i)) := by
  induction n generalizing x with
  | zero => simp [LightBlocks]
  | succ n ih =>
    rw [LightBlocks, ih]
    constructor
    · rintro ⟨a,b⟩ (_|i) hi
      · exact a
      · rw [show 5*(i+1) = 5+5*i by omega, run_add]
        exact b i (Nat.lt_of_succ_lt_succ hi)
    · intro h
      refine ⟨h 0 (Nat.zero_lt_succ _), fun i hi => ?_⟩
      rw [← run_add, show 5+5*i = 5*(i+1) by omega]
      exact h _ (Nat.succ_lt_succ hi)

/-- The inspected block count scales with input width. After the last
block, the small-word check allows unrestricted further behavior. -/
theorem light_blocks_hit {x : Bits} {n : Nat} (bound : run tail x (n+8) = zeros)
    (live : Live x) (good : LightBlocks x (6*n)) :
    ∃ s, s ≤ 30*n + 81 ∧ run collatz x s = one := by
  induction n generalizing x with
  | zero => exact small_hits_within bound live
  | succ n ih =>
    rw [LightBlocks.at_ticks] at good
    have first : LightBlocks x 6 :=
      (LightBlocks.at_ticks _ _).mpr fun i hi => good i (by omega)
    have later : LightBlocks (run collatz x 30) (6*n) := by
      rw [LightBlocks.at_ticks]
      intro i hi
      rw [← run_add, show 30+5*i = 5*(i+6) by omega]
      exact good _ (by omega)
    obtain ⟨s,hs,hit⟩ := ih (light_blocks_shrink bound first)
      (live.orbit (finite_of_cut bound) 30) later
    exact ⟨30+s,by omega, by rw [run_add,hit]⟩

/-- A five-input Boolean test for at least four true wires. -/
def crowded (a b c d e : Bool) : Bool :=
  (a && b && c && (d || e)) || ((a || b) && c && d && e) || (a && b && d && e)

def alarm (x : Bits) (t : Nat) : Bool :=
  crowded (parity x t) (parity x (t+1)) (parity x (t+2)) (parity x (t+3)) (parity x (t+4))

private def token (b : Bool) (bs : List Bool) := if b then true :: bs else bs

private theorem five_test (a b c d e : Bool) :
    let p := token a (token b (token c (token d (token e []))))
    (p = [] ∨ p = [true] ∨ p = [true,true] ∨ p = [true,true,true]) ↔
    crowded a b c d e = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem light_iff_no_alarm (x : Bits) (t : Nat) :
    Light (run collatz x t) ↔ alarm x t = false := by
  let y := run collatz x t
  have check : Light y ↔ alarm y 0 = false :=
    five_test (parity y 0) (parity y 1) (parity y 2) (parity y 3) (parity y 4)
  dsimp only [y, alarm] at check
  simp only [parity_run] at check
  exact check

theorem hits_of_no_alarms {x : Bits} (hf : FiniteInput x) (hx : Live x)
    (t : Nat) (h : ∀ i, alarm x (t+5*i) = false) : HitsOne x := by
  obtain ⟨k,hk⟩ := hf.orbit t
  have shift (w : Nat) (y : Bits) (i : Nat) : run tail y w i = y (i+w) := by
    induction w generalizing y with
    | zero => rfl
    | succ w ih => exact ih (tail y)
  have cut : run tail (run collatz x t) (k+8) = zeros := by
    funext i
    rw [shift]
    exact hk _ (by omega)
  have good : LightBlocks (run collatz x t) (6*k) := by
    rw [LightBlocks.at_ticks]
    intro i _
    rw [← run_add, light_iff_no_alarm]
    exact h i
  obtain ⟨s,_,hit⟩ := light_blocks_hit cut (hx.orbit hf t) good
  exact ⟨t+s, by rw [run_add,hit]⟩

/-- Sample both low wires. They are the low-wire readings at consecutive ticks. -/
def bothLit (x : Bits) (t : Nat) : Bool :=
  run collatz x t 0 && run collatz x t 1

theorem bothLit_parity (x : Bits) (t : Nat) :
    bothLit x t = (parity x t && parity x (t+1)) := by
  unfold bothLit parity
  rw [run_succ_end, collatz_low]

/-- With four true wires among five, either possible alignment of the
two disjoint pairs in the window has a true-true pair. -/
private theorem pair_guard (a b c d e : Bool) :
    (((a && b) = false ∧ (c && d) = false) ∨
     ((b && c) = false ∧ (d && e) = false)) → crowded a b c d e = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem alarms_off_of_pairs {x : Bits} {t : Nat}
    (h : ∀ i, bothLit x (t+2*i) = false) (j : Nat) : alarm x (t+j) = false := by
  simp only [bothLit_parity] at h
  apply pair_guard
  have alt : (∃ i, j = 2*i) ∨ (∃ i, j+1 = 2*i) := by
    induction j with
    | zero => exact .inl ⟨0,rfl⟩
    | succ j ih =>
      rcases ih with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact .inr ⟨i+1, by omega⟩
      · exact .inl ⟨i,hi⟩
  rcases alt with ⟨i,hi⟩ | ⟨i,hi⟩
  · left
    have a := h i
    have b := h (i+1)
    rw [← hi] at a
    rw [show t+2*(i+1) = t+j+2 by omega] at b
    exact ⟨a,b⟩
  · right
    have a := h i
    have b := h (i+1)
    rw [show t+2*i = t+j+1 by omega] at a
    rw [show t+2*(i+1) = t+j+3 by omega] at b
    exact ⟨a,b⟩

/-- It suffices to watch the two low wires at alternate ticks. -/
theorem hits_iff_quiet_pairs {x : Bits} (hf : FiniteInput x) (hx : Live x) :
    HitsOne x ↔ ∃ t, ∀ i, bothLit x (t+2*i) = false := by
  constructor
  · intro hit
    obtain ⟨t,alt⟩ := (hitsOne_iff_eventually_alternates x).mp hit
    refine ⟨t, fun i => ?_⟩
    rw [bothLit_parity, alt _ (Nat.le_add_right ..)]
    cases parity x (t+2*i) <;> rfl
  · rintro ⟨t,h⟩
    exact hits_of_no_alarms hf hx t (fun i => alarms_off_of_pairs h (5*i))

theorem hits_iff_quiet_blocks {x : Bits} (hf : FiniteInput x) (hx : Live x) :
    HitsOne x ↔ ∃ t, ∀ i, alarm x (t+5*i) = false := by
  constructor
  · intro hit
    obtain ⟨t,h⟩ := (hits_iff_quiet_pairs hf hx).mp hit
    exact ⟨t,fun i => alarms_off_of_pairs h (5*i)⟩
  · rintro ⟨t,h⟩
    exact hits_of_no_alarms hf hx t h

/-- A nonconvergent orbit must trigger the five-wire alarm within
a width-dependent time from *every* restart, including every phase. -/
theorem alarm_deadline {x : Bits} (hx : Live x) (miss : ¬ HitsOne x)
    {n : Nat} (bound : run tail x (n+8) = zeros) :
    ∃ i, i < 6*n ∧ alarm x (5*i) = true := by
  have scan (r : Nat) :
      (∀ i, i < r → alarm x (5*i) = false) ∨ ∃ i, i < r ∧ alarm x (5*i) = true := by
    induction r with
    | zero => exact .inl (fun i h => absurd h (Nat.not_lt_zero _))
    | succ r ih =>
      cases e : alarm x (5*r) with
      | true => exact .inr ⟨r,Nat.lt_succ_self _,e⟩
      | false =>
        rcases ih with off | ⟨i,hi,onwire⟩
        · left
          intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
          · exact off i h
          · exact e
        · exact .inr ⟨i,Nat.lt_succ_of_lt hi,onwire⟩
  rcases scan (6*n) with off|found
  · have light := (LightBlocks.at_ticks x (6*n)).mpr
      (fun i h => (light_iff_no_alarm x _).mpr (off i h))
    obtain ⟨s,_,hit⟩ := light_blocks_hit bound hx light
    exact (miss ⟨s,hit⟩).elim
  · exact found

theorem alarm_after_restart {x : Bits} (hf : FiniteInput x) (hx : Live x)
    (miss : ¬ HitsOne x) (t : Nat) {n : Nat}
    (bound : run tail (run collatz x t) (n+8) = zeros) :
    ∃ i, i < 6*n ∧ alarm x (t+5*i) = true := by
  have bad : ¬ HitsOne (run collatz x t) := by
    rintro ⟨s,hit⟩
    exact miss ⟨t+s,by rw [run_add,hit]⟩
  obtain ⟨i,hi,h⟩ := alarm_deadline (hx.orbit hf t) bad bound
  refine ⟨i,hi,?_⟩
  unfold alarm at *
  simp only [parity_run, ← Nat.add_assoc] at h
  exact h

end BooleanMachine
