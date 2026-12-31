import SmallMachineSlow

/-!
# A copy of 1494, changed on at most four inputs per width, that escapes

For every k exchange the two outputs 933 * 2^k and 3 * 2^(k+8). They have
the same number of digits. The changed machine

* writes a word of the same width as 1494 on every input,
* reaches every number from exactly two inputs, as 1494 does,
* differs from 1494 on at most four inputs of each width,
* doubles 384 every seven ticks, for ever.

So an argument for "every start cycles", or for "almost every start
cycles", must fail when four inputs of each width are changed. Counting
starts, averaging over them, and laws of the widths do not notice such a
change.
-/

namespace SmallMachine1494FourChanges
open SmallMachineSlow

theorem hf : Flushes 1494 := by decide

/-! ## The table, read as tokens from the resting state -/

private theorem r00 : next 1494 0 0 = 0 ∧ out 1494 0 0 = 0 := by decide
private theorem r01 : next 1494 0 1 = 1 ∧ out 1494 0 1 = 1 := by decide
private theorem r10 : next 1494 1 0 = 2 ∧ out 1494 1 0 = 1 := by decide
private theorem r11 : next 1494 1 1 = 0 ∧ out 1494 1 1 = 0 := by decide
private theorem r20 : next 1494 2 0 = 0 ∧ out 1494 2 0 = 1 := by decide
private theorem r21 : next 1494 2 1 = 0 ∧ out 1494 2 1 = 0 := by decide

private theorem low0 (x : Nat) : low (2*x) = 0 := Fin.ext (by simp [low])
private theorem low1 (x : Nat) : low (2*x+1) = 1 := Fin.ext (by simp [low])
private theorem half0 (x : Nat) : 2*x/2 = x := by omega
private theorem half1 (x : Nat) : (2*x+1)/2 = x := by omega

private theorem A0 (x : Nat) : scan 1494 0 (2*x) = 2 * scan 1494 0 x := by
  rw [scan_step hf, low0, half0, r00.1, r00.2]; omega
private theorem A1 (x : Nat) : scan 1494 0 (2*x+1) = 1 + 2 * scan 1494 1 x := by
  rw [scan_step hf, low1, half1, r01.1, r01.2]
private theorem B0 (x : Nat) : scan 1494 1 (2*x) = 1 + 2 * scan 1494 2 x := by
  rw [scan_step hf, low0, half0, r10.1, r10.2]
private theorem B1 (x : Nat) : scan 1494 1 (2*x+1) = 2 * scan 1494 0 x := by
  rw [scan_step hf, low1, half1, r11.1, r11.2]; omega
private theorem C0 (x : Nat) : scan 1494 2 (2*x) = 1 + 2 * scan 1494 0 x := by
  rw [scan_step hf, low0, half0, r20.1, r20.2]
private theorem C1 (x : Nat) : scan 1494 2 (2*x+1) = 2 * scan 1494 0 x := by
  rw [scan_step hf, low1, half1, r21.1, r21.2]; omega
private theorem Z : scan 1494 0 0 = 0 := by rw [scan_zero]; decide

/-- 11 becomes 10, low digit first. -/
private theorem T11 (x : Nat) : scan 1494 0 (4*x+3) = 4 * scan 1494 0 x + 1 := by
  rw [show 4*x+3 = 2*(2*x+1)+1 by omega, A1, B1]; omega
/-- 100 becomes 111. -/
private theorem T100 (x : Nat) : scan 1494 0 (8*x+1) = 8 * scan 1494 0 x + 7 := by
  rw [show 8*x+1 = 2*(2*(2*x))+1 by omega, A1, B0, C0]; omega
/-- 101 becomes 110. -/
private theorem T101 (x : Nat) : scan 1494 0 (8*x+5) = 8 * scan 1494 0 x + 3 := by
  rw [show 8*x+5 = 2*(2*(2*x+1))+1 by omega, A1, B0, C1]; omega

private theorem g1 : scan 1494 0 1 = 7 := by have := T100 0; rw [Z] at this; simpa using this
private theorem g3 : scan 1494 0 3 = 1 := by have := T11 0; rw [Z] at this; simpa using this
private theorem g5 : scan 1494 0 5 = 3 := by have := T101 0; rw [Z] at this; simpa using this
private theorem g7 : scan 1494 0 7 = 29 := by have := T11 1; rw [g1] at this; simpa using this
private theorem g29 : scan 1494 0 29 = 11 := by have := T101 3; rw [g3] at this; simpa using this
private theorem g2 : scan 1494 0 2 = 14 := by have := A0 1; rw [g1] at this; simpa using this
private theorem g11 : scan 1494 0 11 = 57 := by have := T11 2; rw [g2] at this; simpa using this
private theorem g57 : scan 1494 0 57 = 239 := by have := T100 7; rw [g7] at this; simpa using this
private theorem g14 : scan 1494 0 14 = 58 := by have := A0 7; rw [g7] at this; simpa using this
private theorem g59 : scan 1494 0 59 = 233 := by have := T11 14; rw [g14] at this; simpa using this
private theorem g239 : scan 1494 0 239 = 933 := by have := T11 59; rw [g59] at this; simpa using this
/-- The second input that 1494 sends to 933. -/
private theorem g477 : scan 1494 0 477 = 1867 := by
  have := T101 59; rw [g59] at this; simpa using this

private theorem twice (s p : Nat) : 2*(s*p) = s*(p*2) := by
  rw [← Nat.mul_assoc s p 2, Nat.mul_comm 2]

private theorem shift (k x : Nat) : scan 1494 0 (x * 2^k) = scan 1494 0 x * 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← twice, A0, ih, twice]

/-! ## Exactly two inputs for each output -/

private theorem lows (x : Nat) : (∃ y, x = 2*y) ∨ (∃ y, x = 2*y+1) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact Or.inl ⟨x/2, by omega⟩
  · exact Or.inr ⟨x/2, by omega⟩

private theorem states (q : State) : q = 0 ∨ q = 1 ∨ q = 2 := by
  have := q.isLt
  have h : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem inj (n : Nat) : ∀ (q : State) (x y : Nat), x < 2^n → y < 2^n →
    scan 1494 q x = scan 1494 q y → x = y := by
  induction n with
  | zero => intro _ x y hx hy _; simp at hx hy; omega
  | succ n ih =>
    intro q x y hx hy e
    rw [Nat.pow_succ] at hx hy
    rcases lows x with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases lows y with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
      rcases states q with rfl | rfl | rfl <;>
      simp only [A0,A1,B0,B1,C0,C1] at e
    all_goals first
      | (exfalso; omega)
      | (have := ih 0 a b (by omega) (by omega) (by omega); omega)
      | (have := ih 1 a b (by omega) (by omega) (by omega); omega)
      | (have := ih 2 a b (by omega) (by omega) (by omega); omega)

theorem scan_inj {x y : Nat} (e : scan 1494 0 x = scan 1494 0 y) : x = y := by
  have a : x < 2^(x+y) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  have b : y < 2^(x+y) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact inj (x+y) 0 x y a b e

private theorem onto (y : Nat) : ∀ q : State, ∃ x, scan 1494 q x = y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro q
    by_cases z : y = 0
    · subst y
      rcases states q with rfl | rfl | rfl
      · exact ⟨0, Z⟩
      · exact ⟨1, by have := B1 0; rw [Z] at this; simpa using this⟩
      · exact ⟨1, by have := C1 0; rw [Z] at this; simpa using this⟩
    · have ih' := ih (y/2) (by omega)
      obtain ⟨a,ha⟩ := ih' 0
      obtain ⟨b,hb⟩ := ih' 1
      obtain ⟨c,hc⟩ := ih' 2
      rcases Nat.mod_two_eq_zero_or_one y with h | h <;>
        rcases states q with rfl | rfl | rfl
      · exact ⟨2*a, by rw [A0,ha]; omega⟩
      · exact ⟨2*a+1, by rw [B1,ha]; omega⟩
      · exact ⟨2*a+1, by rw [C1,ha]; omega⟩
      · exact ⟨2*b+1, by rw [A1,hb]; omega⟩
      · exact ⟨2*c, by rw [B0,hc]; omega⟩
      · exact ⟨2*a, by rw [C0,ha]; omega⟩

/-- Every number is reached by 1494 from exactly two inputs. -/
theorem two_inputs (y : Nat) :
    ∃ a b, a ≠ b ∧ ∀ x, tick 1494 x = y ↔ x = a ∨ x = b := by
  obtain ⟨a,ha⟩ := onto (2*y) 0
  obtain ⟨b,hb⟩ := onto (2*y+1) 0
  refine ⟨a,b,fun e => ?_,fun x => ⟨fun e => ?_,fun e => ?_⟩⟩
  · subst e; omega
  · unfold tick at e
    have : scan 1494 0 x = 2*y ∨ scan 1494 0 x = 2*y+1 := by omega
    rcases this with h | h
    · exact Or.inl (scan_inj (h.trans ha.symm))
    · exact Or.inr (scan_inj (h.trans hb.symm))
  · unfold tick
    rcases e with rfl | rfl <;> omega

/-! ## The exchange -/

private theorem odd_part {a b x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (e : x * 2^a = y * 2^b) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using e
    | succ b => rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ, ← Nat.mul_assoc] at e; omega
  | succ a ih =>
    cases b with
    | zero => rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ, ← Nat.mul_assoc] at e; omega
    | succ b =>
      have : x*2^a = y*2^b := by
        rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at e; omega
      have := ih this
      omega

open Classical in
/-- Exchange 933 * 2^k with 3 * 2^(k+8), for every k. -/
noncomputable def swap (y : Nat) : Nat :=
  if h : ∃ k, y = 933 * 2^k then 3 * 2^(h.choose+8)
  else if h : ∃ k, y = 3 * 2^(k+8) then 933 * 2^h.choose
  else y

theorem swap_long (k : Nat) : swap (933 * 2^k) = 3 * 2^(k+8) := by
  have h : ∃ j, 933 * 2^k = 933 * 2^j := ⟨k,rfl⟩
  have e := (odd_part (by decide) (by decide) h.choose_spec).1
  unfold swap; rw [dif_pos h, ← e]

theorem swap_short (k : Nat) : swap (3 * 2^(k+8)) = 933 * 2^k := by
  have no : ¬ ∃ j, 3 * 2^(k+8) = 933 * 2^j := fun ⟨j,e⟩ => by
    have := (odd_part (by decide) (by decide) e).2; omega
  have h : ∃ j, 3 * 2^(k+8) = 3 * 2^(j+8) := ⟨k,rfl⟩
  have e := (odd_part (by decide) (by decide) h.choose_spec).1
  unfold swap; rw [dif_neg no, dif_pos h, show h.choose = k by omega]

theorem swap_other {y : Nat} (a : ∀ k, y ≠ 933 * 2^k) (b : ∀ k, y ≠ 3 * 2^(k+8)) :
    swap y = y := by
  unfold swap; rw [dif_neg (fun ⟨k,e⟩ => a k e), dif_neg (fun ⟨k,e⟩ => b k e)]

private theorem cases (y : Nat) : (∃ k, y = 933 * 2^k) ∨ (∃ k, y = 3 * 2^(k+8)) ∨
    ((∀ k, y ≠ 933 * 2^k) ∧ (∀ k, y ≠ 3 * 2^(k+8))) := by
  by_cases a : ∃ k, y = 933 * 2^k
  · exact Or.inl a
  by_cases b : ∃ k, y = 3 * 2^(k+8)
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr ⟨fun k e => a ⟨k,e⟩, fun k e => b ⟨k,e⟩⟩)

theorem swap_swap (y : Nat) : swap (swap y) = y := by
  rcases cases y with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨a,b⟩
  · rw [swap_long, swap_short]
  · rw [swap_short, swap_long]
  · rw [swap_other a b, swap_other a b]

/-- The odd part 933 and the odd part 3 fill the same ten places. -/
private theorem same (k n : Nat) : 933 * 2^k < 2^n ↔ 3 * 2^(k+8) < 2^n := by
  have p := Nat.two_pow_pos k
  have e : 3 * 2^(k+8) = 768 * 2^k := by rw [Nat.pow_add]; omega
  rw [e]
  by_cases h : k + 10 ≤ n
  · have : 2^(k+10) ≤ 2^n := Nat.pow_le_pow_right (by decide) h
    rw [Nat.pow_add] at this
    constructor <;> intro _ <;> omega
  · have : 2^n ≤ 2^(k+9) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add] at this
    constructor <;> intro _ <;> omega

theorem swap_width (y n : Nat) : swap y < 2^n ↔ y < 2^n := by
  rcases cases y with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨a,b⟩
  · rw [swap_long]; exact (same k n).symm
  · rw [swap_short]; exact same k n
  · rw [swap_other a b]

/-! ## The changed machine -/

/-- 1494, followed by the exchange. -/
noncomputable def f (x : Nat) : Nat := swap (tick 1494 x)

noncomputable def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => f (orbit x t)

/-- The only inputs from 2^n up to 2^(n+1) that can be changed. -/
def four (n : Nat) : List Nat :=
  [5 * 2^(n-2), 5 * 2^(n-2) + 3, 478 * 2^(n-8),
    if n = 8 then 477 else 478 * 2^(n-8) + 3]

private theorem place {n m c x : Nat} (lo : 2^n ≤ x) (hi : x < 2^(n+1))
    (a : 2^(m+c) ≤ x) (b : x < 2^(m+c+1)) : n = m + c := by
  have p : n < m + c + 1 := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt lo b)
  have q : m + c < n + 1 := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt a hi)
  omega

theorem changed {n x : Nat} (lo : 2^n ≤ x) (hi : x < 2^(n+1)) (h : f x ≠ tick 1494 x) :
    x ∈ four n := by
  unfold f at h
  rcases cases (tick 1494 x) with ⟨k,e⟩ | ⟨k,e⟩ | ⟨a,b⟩
  · -- the output 933 * 2^k
    have two : scan 1494 0 x = 1866 * 2^k ∨ scan 1494 0 x = 1866 * 2^k + 1 := by
      unfold tick at e; omega
    have p := Nat.two_pow_pos k
    rcases two with s | s
    · have : x = 478 * 2^k := scan_inj (by
        rw [s, shift, show (478:Nat) = 2*239 from rfl, A0, g239])
      subst this
      have : n = k + 8 := place lo hi (by rw [Nat.pow_add]; omega)
        (by rw [Nat.pow_add, Nat.pow_add]; omega)
      subst this
      simp [four]
    · cases k with
      | zero =>
        have : x = 477 := scan_inj (by rw [s, g477])
        subst this
        have : n = 0 + 8 := place lo hi (by decide) (by decide)
        subst this
        simp [four]
      | succ k =>
        have : x = 478 * 2^(k+1) + 3 := scan_inj (by
          rw [s, show 478 * 2^(k+1) + 3 = 4*(239*2^k)+3 by rw [Nat.pow_succ]; omega,
            T11, shift, g239, Nat.pow_succ]; omega)
        subst this
        rw [Nat.pow_succ] at p
        have : n = (k+1) + 8 := place lo hi (by rw [Nat.pow_add _ (k+1), Nat.pow_succ]; omega)
          (by rw [Nat.pow_add _ (k+1+8), Nat.pow_add _ (k+1), Nat.pow_succ]; omega)
        subst this
        simp [four]
  · -- the output 3 * 2^(k+8)
    have two : scan 1494 0 x = 3 * 2^(k+9) ∨ scan 1494 0 x = 3 * 2^(k+9) + 1 := by
      have : 2^(k+9) = 2 * 2^(k+8) := by rw [show k+9 = (k+8)+1 from rfl, Nat.pow_succ]; omega
      unfold tick at e; omega
    have p := Nat.two_pow_pos k
    have nine : 2^(k+9) = 512 * 2^k := by rw [Nat.pow_add]; omega
    have eleven : 2^(k+11) = 2048 * 2^k := by rw [Nat.pow_add]; omega
    have twelve : 2^(k+11+1) = 4096 * 2^k := by
      rw [show k+11+1 = k+12 from rfl, Nat.pow_add]; omega
    rcases two with s | s
    · have : x = 5 * 2^(k+9) := scan_inj (by rw [s, shift, g5])
      subst this
      have : n = k + 11 := place lo hi (by rw [nine, eleven]; omega)
        (by rw [nine, twelve]; omega)
      subst this
      simp [four]
    · have : x = 5 * 2^(k+9) + 3 := scan_inj (by
        rw [s, show 5 * 2^(k+9) + 3 = 4*(5*2^(k+7))+3 by
            rw [show k+9 = (k+7)+2 from rfl, Nat.pow_add _ (k+7)]; omega,
          T11, shift, g5, show k+9 = (k+7)+2 from rfl, Nat.pow_add _ (k+7)]; omega)
      subst this
      have : n = k + 11 := place lo hi (by rw [nine, eleven]; omega)
        (by rw [nine, twelve]; omega)
      subst this
      simp [four]
  · exact absurd (swap_other a b) h

/-! ## The escaping orbit -/

private theorem move {x y : Nat} (g : scan 1494 0 x = y) (k : Nat) :
    tick 1494 (x * 2^(k+1)) = y * 2^k := by
  unfold tick; rw [shift, g, Nat.pow_succ, ← Nat.mul_assoc]; omega

private theorem free {x y : Nat} (g : scan 1494 0 x = y) (o : y % 2 = 1) (a : y ≠ 933)
    (b : y ≠ 3) (k : Nat) : f (x * 2^(k+1)) = y * 2^k := by
  unfold f
  rw [move g]
  exact swap_other (fun j e => a (odd_part o (by decide) e).2)
    (fun j e => b (odd_part o (by decide) e).2)

/-- Seven ticks double 3 * 2^(k+7). -/
theorem doubles (k : Nat) : orbit (3 * 2^(k+7)) 7 = 3 * 2^(k+8) := by
  simp only [orbit]
  rw [show k+7 = (k+6)+1 from rfl, free g3 (by decide) (by decide) (by decide),
    show k+6 = (k+5)+1 from rfl, free g1 (by decide) (by decide) (by decide),
    show k+5 = (k+4)+1 from rfl, free g7 (by decide) (by decide) (by decide),
    show k+4 = (k+3)+1 from rfl, free g29 (by decide) (by decide) (by decide),
    show k+3 = (k+2)+1 from rfl, free g11 (by decide) (by decide) (by decide),
    show k+2 = (k+1)+1 from rfl, free g57 (by decide) (by decide) (by decide)]
  unfold f
  rw [move g239, swap_long]

private theorem orbit_add (x s t : Nat) : orbit x (s+t) = orbit (orbit x s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, orbit, ih, orbit]

theorem climbs (r : Nat) : orbit 384 (7*r) = 384 * 2^r := by
  have h : ∀ r, orbit (3 * 2^7) (7*r) = 3 * 2^(r+7) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      show orbit (3 * 2^7) (7*r+7) = _
      rw [orbit_add, ih, doubles, show r+1+7 = r+8 by omega]
  have := h r
  rw [Nat.pow_add] at this
  rw [show (384:Nat) = 3 * 2^7 from rfl, this]
  have := Nat.two_pow_pos r
  omega

/-- **Four changes per width are enough to escape.** -/
theorem four_changes : ∃ F : Nat → Nat, ∃ path : Nat → Nat,
    (∀ x n, F x < 2^n ↔ tick 1494 x < 2^n) ∧
    (∀ y, ∃ a b, a ≠ b ∧ ∀ x, F x = y ↔ x = a ∨ x = b) ∧
    (∀ n x, 2^n ≤ x → x < 2^(n+1) → F x ≠ tick 1494 x → x ∈ four n) ∧
    (path 0 = 384 ∧ (∀ t, path (t+1) = F (path t)) ∧ ∀ r, path (7*r) = 384 * 2^r) := by
  refine ⟨f, orbit 384, fun x n => swap_width _ _, fun y => ?_,
    fun n x lo hi h => changed lo hi h, rfl, fun _ => rfl, climbs⟩
  obtain ⟨a,b,ne,h⟩ := two_inputs (swap y)
  refine ⟨a,b,ne,fun x => ?_⟩
  rw [← h x]
  unfold f
  constructor
  · intro e; rw [← e, swap_swap]
  · intro e; rw [e, swap_swap]

end SmallMachine1494FourChanges
