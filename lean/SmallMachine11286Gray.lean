import SmallMachineGrayRule
import SmallMachinePump

/-!
# Factoring table 11286 through Gray encoding

In the intermediate scan R the state transitions of 11286 are unchanged.
Each bit is copied in A and B and complemented in C. There is **no**
low-bit drop in R. Ordinary Gray encoding after R gives one tick of 11286.

R by itself admits a complete classification. Read low bits first, padding
with zeros. Skip blocks 0, 10, 1100 and 1110. Reaching 1101 or 1111
forces escape. Otherwise two applications of R return to the initial
value. Neither conclusion transfers to the composition automatically.
-/

namespace SmallMachine11286Gray
open SmallMachineSlow SmallMachinePump

/-- Base-six digits of the intermediate scanner, low first: 0,3,0,5,3,0. -/
def R (x : Nat) := scan 4986 0 x

private theorem flushR : Flushes 4986 := by decide
private theorem flushF : Flushes 11286 := by decide

private def mark (q : State) : Nat := if q = 0 then 0 else 1

/-- The discarded digit is accounted for by the incoming state mark. -/
theorem raw_factor (q : State) (x : Nat) :
    scan 11286 q x = scan 4986 q x ^^^ (2 * scan 4986 q x + mark q) := by
  have rows : ∀ q b, next 11286 q b = next 4986 q b ∧
      out 4986 q b = mark (next 4986 q b) ∧
      out 11286 q b = out 4986 q b ^^^ mark q := by decide
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases z : x = 0
    · subst x
      rw [scan_zero, scan_zero]
      exact (by decide : ∀ s, flush 11286 s =
        flush 4986 s ^^^ (2 * flush 4986 s + mark s)) q
    rw [scan_step flushF, (rows _ _).1, ih (x/2) (by omega), scan_step flushR q x]
    have lt : out 11286 q (low x) < 2 := Nat.mod_lt _ (by decide)
    have lr : out 4986 q (low x) < 2 := Nat.mod_lt _ (by decide)
    have lm : mark q < 2 := (by decide : ∀ s, mark s < 2) q
    apply (show ∀ a b : Nat, a%2 = b%2 → a/2 = b/2 → a = b by intros; omega)
    · rw [show ∀ a b : Nat, (a ^^^ b)%2 = a%2 ^^^ b%2 from
            fun _ _ => Nat.xor_mod_two_pow (n := 1),
          show (out 4986 q (low x) + 2 * scan 4986 (next 4986 q (low x)) (x / 2)) % 2 =
            out 4986 q (low x) by omega,
          show (2 * (out 4986 q (low x) + 2 * scan 4986 (next 4986 q (low x)) (x / 2)) +
            mark q) % 2 = mark q by omega, ← (rows _ _).2.2]
      omega
    · rw [Nat.xor_div_two,
          show (out 4986 q (low x) + 2 * scan 4986 (next 4986 q (low x)) (x / 2)) / 2 =
            scan 4986 (next 4986 q (low x)) (x / 2) by omega,
          show (2 * (out 4986 q (low x) + 2 * scan 4986 (next 4986 q (low x)) (x / 2)) +
            mark q) / 2 = 2 * scan 4986 (next 4986 q (low x)) (x / 2) +
              mark (next 4986 q (low x)) by have := (rows q (low x)).2.1; omega]
      omega

theorem factor (x : Nat) : tick 11286 x = SmallMachineGray.G (R x) := by
  unfold tick SmallMachineGray.G R
  rw [raw_factor, Nat.xor_div_two, show mark 0 = 0 by decide, Nat.add_zero,
      Nat.mul_div_cancel_left _ (by decide), Nat.xor_comm]

/-! ## Sections of a composition of scanners -/

private def act : List State → Nat → Nat
  | [], x => x
  | q :: w, x => act w (scan 4986 q x)

private def bit (q : State) (b : Bit) : Bit := ⟨out 4986 q b, Nat.mod_lt _ (by decide)⟩

private def sectionAt : List State → Bit → List State
  | [], _ => []
  | q :: w, b => next 4986 q b :: sectionAt w (bit q b)

private theorem act_cons (q : State) (w : List State) (x : Nat) :
    act (q :: w) x = act w (scan 4986 q x) := rfl

private theorem act_append (u v : List State) (x : Nat) :
    act (u ++ v) x = act v (act u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _

private theorem head_scan (q : State) (x : Nat) :
    low (scan 4986 q x) = bit q (low x) := by
  apply Fin.ext
  change scan 4986 q x % 2 = out 4986 q (low x)
  rw [scan_step flushR]
  have : out 4986 q (low x) < 2 := Nat.mod_lt _ (by decide)
  omega

private theorem quotient (w : List State) (x : Nat) :
    act w x / 2 = act (sectionAt w (low x)) (x/2) := by
  induction w generalizing x with
  | nil => rfl
  | cons q w ih =>
    rw [act_cons, ih, head_scan, sectionAt, act_cons]
    have lt : out 4986 q (low x) < 2 := Nat.mod_lt _ (by decide)
    exact congrArg (act _) (by rw [scan_step flushR q x]; omega)

private theorem root (w : List State) (x : Nat) :
    act w x % 2 = (x + w.count 2) % 2 := by
  induction w generalizing x with
  | nil => simp [act]
  | cons q w ih =>
    rw [act_cons, ih, scan_step flushR q x, List.count_cons]
    have : out 4986 q (low x) % 2 =
        ((low x).val + if q == 2 then 1 else 0) % 2 :=
      (by decide : ∀ q b, out 4986 q b % 2 = (b.val + if q == 2 then 1 else 0) % 2) q _
    simp only [low, Fin.val_mk] at this ⊢
    omega

private def Active (w : List State) : Prop :=
  w.count 0 % 2 = 0 ∧ w.count 1 % 2 = 1 ∧ w.count 2 % 2 = 1

private theorem counts (w : List State) (b c : Bit) (h : b ≠ c) :
    let v := sectionAt w b ++ sectionAt w c
    v.count 0 = w.count 0 + w.count 1 + w.count 2 ∧
    v.count 1 = w.count 0 + w.count 2 ∧
    v.count 2 = w.count 1 := by
  induction w generalizing b c with
  | nil => simp [sectionAt]
  | cons q w ih =>
    have ne : bit q b ≠ bit q c :=
      (by decide : ∀ q b c, b ≠ c → bit q b ≠ bit q c) q b c h
    have hrec := ih _ _ ne
    have one := (by decide : ∀ q b c, b ≠ c →
        (if next 4986 q b == 0 then 1 else 0) + (if next 4986 q c == 0 then 1 else 0) =
          (if q == 0 then 1 else 0) + (if q == 1 then 1 else 0) + (if q == 2 then 1 else 0) ∧
        (if next 4986 q b == 1 then 1 else 0) + (if next 4986 q c == 1 then 1 else 0) =
          (if q == 0 then 1 else 0) + (if q == 2 then 1 else 0) ∧
        (if next 4986 q b == 2 then 1 else 0) + (if next 4986 q c == 2 then 1 else 0) =
          (if q == 1 then 1 else 0)) q b c h
    simp only [sectionAt, List.count_append, List.count_cons] at hrec ⊢
    omega

private def twice (w : List State) (x : Nat) :=
  sectionAt w (low x) ++ sectionAt w (low (act w x))

private theorem twice_active {w : List State} (a : Active w) (x : Nat) :
    Active (twice w x) := by
  have diff : low x ≠ low (act w x) := by
    intro e
    have ee := congrArg Fin.val e
    change x%2 = act w x % 2 at ee
    rw [root] at ee
    unfold Active at a
    omega
  have ct := counts w _ _ diff
  unfold Active twice
  dsimp only at ct
  unfold Active at a
  omega

/-- Iteration with the starting value at time zero. -/
def orbit (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (orbit f x n)

private theorem orbit_add (f : Nat → Nat) (x t u : Nat) :
    orbit f x (t+u) = orbit f (orbit f x t) u := by
  induction u <;> simp_all [orbit]

private theorem orbit_head (f : Nat → Nat) (x t : Nat) :
    orbit f x (t+1) = orbit f (f x) t := by
  rw [Nat.add_comm, orbit_add]; rfl

private theorem even_step {w : List State} (a : Active w) (x t : Nat) :
    orbit (act w) x (2*t) % 2 = x%2 ∧
    orbit (act w) x (2*t) / 2 = orbit (act (twice w x)) (x/2) t := by
  induction t generalizing x with
  | zero => simp [orbit]
  | succ t ih =>
    rw [Nat.mul_succ, Nat.add_comm, orbit_add]
    have hs : act w (act w x) % 2 = x % 2 := by
      rw [root]
      have := root w x
      unfold Active at a
      omega
    have ht : twice w (act w (act w x)) = twice w x := by
      unfold twice
      have h : low (act w (act w x)) = low x := Fin.ext hs
      have hc : low (act w (act w (act w x))) = low (act w x) := by
        apply Fin.ext
        change act w (act w (act w x)) % 2 = act w x % 2
        rw [root, root w x]
        omega
      rw [h,hc]
    have hh : act w (act w x) / 2 = act (twice w x) (x/2) := by
      rw [quotient, quotient w x, twice, act_append]
    have h := ih (act w (act w x))
    rw [ht, hs, hh] at h
    rw [orbit_head (act (twice w x))]
    exact h

private theorem active_period (w : List State) (a : Active w) (x t n : Nat) :
    orbit (act w) x t % 2^n = x % 2^n ↔ 2^n ∣ t := by
  induction n generalizing w x t with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have split := (show ∀ y z : Nat, y % (2*2^n) = z % (2*2^n) ↔
        y%2 = z%2 ∧ (y/2) % 2^n = (z/2) % 2^n from by
      intro y z
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self z,
        ← Nat.mod_mul_right_mod y 2 (2^n), ← Nat.mod_mul_right_mod z 2 (2^n)]
      omega)
    rw [Nat.pow_succ', split]
    obtain ⟨s, rfl | rfl⟩ : ∃ s, t = 2*s ∨ t = 2*s+1 := ⟨t/2, by omega⟩
    · rw [(even_step a x s).1, (even_step a x s).2, ih _ (twice_active a x),
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      simp
    · have ne : orbit (act w) x (2*s+1) % 2 ≠ x%2 := by
        rw [orbit, root]
        have := (even_step a x s).1
        unfold Active at a
        omega
      have nd : ¬ 2 * 2^n ∣ 2*s + 1 := fun h => by
        have := Nat.dvd_trans (Nat.dvd_mul_right 2 (2^n)) h
        omega
      simp [ne, nd]

/-! ## Parse the low end and track two applications of R -/

private theorem r0 (x : Nat) : R (2*x) = 2*R x := by
  simpa only [show put [0] x = 2*x by simp [put],
              show emit 4986 0 [0] = [0] by decide,
              show finish 4986 0 [0] = 0 by decide, put, Fin.val_zero, Nat.zero_add]
    using scan_put flushR 0 [0] x

private theorem r1 (x : Nat) : R (1+4*x) = 1+4*R x := by
  have h := scan_put flushR 0 [1,0] x
  change scan 4986 0 (1+2*(0+2*x)) = 1+2*(0+2*scan 4986 0 x) at h
  rw [show 1+2*(0+2*x) = 1+4*x by omega] at h
  unfold R; omega

private theorem r3 (x : Nat) : R (3+16*x) = 7+16*R x := by
  have h := scan_put flushR 0 [1,1,0,0] x
  change scan 4986 0 (1+2*(1+2*(0+2*(0+2*x)))) =
    1+2*(1+2*(1+2*(0+2*scan 4986 0 x))) at h
  rw [show 1+2*(1+2*(0+2*(0+2*x))) = 3+16*x by omega] at h
  unfold R; omega

private theorem r7 (x : Nat) : R (7+16*x) = 3+16*R x := by
  have h := scan_put flushR 0 [1,1,1,0] x
  change scan 4986 0 (1+2*(1+2*(1+2*(0+2*x)))) =
    1+2*(1+2*(0+2*(0+2*scan 4986 0 x))) at h
  rw [show 1+2*(1+2*(1+2*(0+2*x))) = 7+16*x by omega] at h
  unfold R; omega

private theorem r11 (x : Nat) : R (11+16*x) = 15+16*scan 4986 2 x := by
  have h := scan_put flushR 0 [1,1,0,1] x
  change scan 4986 0 (1+2*(1+2*(0+2*(1+2*x)))) =
    1+2*(1+2*(1+2*(1+2*scan 4986 2 x))) at h
  rw [show 1+2*(1+2*(0+2*(1+2*x))) = 11+16*x by omega] at h
  unfold R; omega

private theorem r15 (x : Nat) : R (15+16*x) = 11+16*scan 4986 1 x := by
  have h := scan_put flushR 0 [1,1,1,1] x
  change scan 4986 0 (1+2*(1+2*(1+2*(1+2*x)))) =
    1+2*(1+2*(0+2*(1+2*scan 4986 1 x))) at h
  rw [show 1+2*(1+2*(1+2*(1+2*x))) = 15+16*x by omega] at h
  unfold R; omega

private def square (x : Nat) := R (R x)

private theorem square_orbit (x t : Nat) :
    orbit R x (2*t) = orbit square x t := by
  induction t <;> simp_all [orbit, square]

private theorem lift_orbit (f g e : Nat → Nat)
    (h : ∀ x, f (e x) = e (g x)) (x t : Nat) :
    orbit f (e x) t = e (orbit g x t) := by
  induction t <;> simp_all [orbit]

private theorem square_hit {a : Nat} (h : a = 11 ∨ a = 15) :
    ∃ w, Active w ∧ ∀ x, square (a + 16*x) = a + 16*act w x := by
  rcases h with rfl | rfl
  · refine ⟨[2,1], by unfold Active; decide, ?_⟩
    intro x
    rw [square, r11, r15]
    rfl
  · refine ⟨[1,2], by unfold Active; decide, ?_⟩
    intro x
    rw [square, r15, r11]
    rfl

/-- The section above an initial 1101 or 1111 returns modulo 2^n
after exactly the multiples of 2^n double steps. -/
theorem high_period {a : Nat} (h : a = 11 ∨ a = 15) (x t n : Nat) :
    orbit R (a+16*x) (2*t) / 16 % 2^n = x % 2^n ↔ 2^n ∣ t := by
  obtain ⟨w,hw,he⟩ := square_hit h
  have q := lift_orbit square (act w) (fun z => a+16*z) he x t
  rw [square_orbit, q, show (a+16*orbit (act w) x t)/16 = orbit (act w) x t by omega]
  exact active_period w hw x t n

private def Distinct (f : Nat → Nat) (x : Nat) : Prop :=
  ∀ i j, i < j → orbit f x i ≠ orbit f x j

private theorem active_distinct {w : List State} (a : Active w) (x : Nat) :
    Distinct (act w) x := by
  intro i j lt eq
  have h : orbit (act w) (orbit (act w) x i) (j-i) = orbit (act w) x i := by
    rw [← orbit_add, Nat.add_sub_of_le (by omega : i ≤ j), eq]
  have dvd := (active_period w a _ (j-i) (j-i)).mp (congrArg (· % 2^(j-i)) h)
  have le := Nat.le_of_dvd (by omega : 0 < j-i) dvd
  have gt := Nat.lt_two_pow_self (n := j-i)
  omega

private theorem lift_distinct {f g e : Nat → Nat} (inj : Function.Injective e)
    (h : ∀ x, f (e x) = e (g x)) {x : Nat} (d : Distinct g x) : Distinct f (e x) := by
  intro i j lt eq
  rw [lift_orbit f g e h, lift_orbit f g e h] at eq
  exact d i j lt (inj eq)

private theorem hit_distinct {a : Nat} (h : a = 11 ∨ a = 15) (x : Nat) :
    Distinct square (a+16*x) := by
  obtain ⟨w,hw,he⟩ := square_hit h
  exact lift_distinct (e := fun z => a+16*z) (by intro u v; simp; omega)
    he (active_distinct hw x)

/-- The deterministic parser reads the finite binary expansion low first.
It pads with zeros on the high end, so a final 11 counts as 1100. -/
def fires (x : Nat) : Bool :=
  if x = 0 then false
  else if x%2 = 0 then fires (x/2)
  else if x%4 = 1 then fires (x/4)
  else if x%16 < 8 then fires (x/16)
  else true
termination_by x
decreasing_by all_goals omega

private def Status (b : Bool) (x : Nat) : Prop :=
  if b then Distinct square x else square x = x

private theorem lift_status {e : Nat → Nat} (inj : Function.Injective e)
    (h : ∀ x, square (e x) = e (square x)) {x : Nat} {b : Bool}
    (d : Status b x) : Status b (e x) := by
  cases b
  · change square x = x at d
    change square (e x) = e x
    rw [h, d]
  · exact lift_distinct inj h d

private theorem shift_status {b : Bool} {u v : Nat} (e : u = v) (h : Status b u) :
    Status b v := e ▸ h

private theorem classify (x : Nat) : Status (fires x) x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [fires]
    split
    · subst x
      change R (R 0) = 0
      rw [R, R, scan_zero, show flush 4986 0 = 0 by decide,
          scan_zero, show flush 4986 0 = 0 by decide]
    split
    · have := ih (x/2) (by omega)
      exact shift_status (show 2 * (x/2) = x by omega) <|
        lift_status (e := fun z => 2*z) (by intro u v; simp; omega)
          (by intro z; simp [square, r0]) this
    split
    · have := ih (x/4) (by omega)
      exact shift_status (show 1+4 * (x/4) = x by omega) <|
        lift_status (e := fun z => 1+4*z) (by intro u v; simp; omega)
          (by intro z; simp [square, r1]) this
    split
    · have := ih (x/16) (by omega)
      rcases (show x = 3+16*(x/16) ∨ x = 7+16*(x/16) by omega) with h | h
      · exact shift_status h.symm <| lift_status (e := fun z => 3+16*z) (by intro u v; simp; omega)
          (by intro z; simp [square, r3, r7]) this
      · exact shift_status h.symm <| lift_status (e := fun z => 7+16*z) (by intro u v; simp; omega)
          (by intro z; simp [square, r7, r3]) this
    · have h : x%16 = 11 ∨ x%16 = 15 := by omega
      change Distinct square x
      exact Nat.mod_add_div x 16 ▸ hit_distinct h (x/16)


/-- Divergence to infinity of the intermediate permutation alone. -/
def EscapesR (x : Nat) : Prop :=
  ∀ bound, ∃ t, ∀ s, t ≤ s → bound < orbit R x s

private theorem escapes_of_distinct {x : Nat} (d : Distinct square x) : EscapesR x := by
  have all : Distinct R x := by
    intro i j lt eq
    apply d i j lt
    rw [← square_orbit, ← square_orbit, Nat.two_mul, Nat.two_mul]
    have fi := congrArg (fun z => orbit R z i) eq
    have fj := congrArg (fun z => orbit R z j) eq
    exact (orbit_add _ _ _ _).trans <| fi.trans <|
      (orbit_add _ _ _ _).symm.trans <| (congrArg (orbit R x) (Nat.add_comm j i)).trans <|
      (orbit_add _ _ _ _).trans <| fj.trans (orbit_add _ _ _ _).symm
  have avoids (k : Nat) : ∃ t, ∀ s, t ≤ s → orbit R x s ≠ k := by
    by_cases hit : ∃ i, orbit R x i = k
    · obtain ⟨i, rfl⟩ := hit
      exact ⟨i+1, fun s hs => Ne.symm (all i s hs)⟩
    · exact ⟨0, fun s _ e => hit ⟨s,e⟩⟩
  intro bound
  induction bound with
  | zero =>
    obtain ⟨t, ht⟩ := avoids 0
    exact ⟨t, fun s hs => Nat.pos_of_ne_zero (ht s hs)⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := avoids (k+1)
    obtain ⟨u, hu⟩ := ih
    refine ⟨max t u, fun s hs => ?_⟩
    have := ht s (by omega)
    have := hu s (by omega)
    omega

/-- A finite token test distinguishes return within two steps from escape. -/
theorem dichotomy (x : Nat) :
    (fires x = false ∧ R (R x) = x) ∨ (fires x = true ∧ EscapesR x) := by
  have h := classify x
  cases he : fires x with
  | false =>
    rw [he] at h
    exact .inl ⟨rfl,h⟩
  | true =>
    rw [he] at h
    exact .inr ⟨rfl,escapes_of_distinct h⟩

theorem escapes_iff (x : Nat) : EscapesR x ↔ fires x = true := by
  rcases dichotomy x with ⟨hn,hr⟩ | ⟨hy,he⟩
  · have rep (i : Nat) : orbit R x (2*i) = x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.mul_succ, orbit, orbit, ih, hr]
    constructor
    · intro esc
      obtain ⟨t,ht⟩ := esc x
      have h := ht (2*t) (by omega)
      rw [rep] at h
      omega
    · simp [hn]
  · exact ⟨fun _ => hy, fun _ => he⟩

theorem square_return_iff (x : Nat) : R (R x) = x ↔ fires x = false := by
  rcases dichotomy x with ⟨hn,hr⟩ | ⟨hy,_⟩
  · exact ⟨fun _ => hn, fun _ => hr⟩
  · have d := classify x
    rw [hy] at d
    have ne : x ≠ R (R x) := (show Distinct square x from d) 0 1 (by decide)
    exact ⟨fun e => (ne e.symm).elim, by simp [hy]⟩

theorem eleven_escapes : EscapesR 11 := by
  rw [escapes_iff, fires]
  decide

/-- The 16-cycle already identified in SmallMachine11286Boundary lies
entirely inside the escaping class of R. Even requiring the R test at
every tick of the actual orbit does not prove escape for 11286. -/
theorem escaping_factor_cycle :
    run 11286 145594580 16 = 145594580 ∧
    (∀ t : Fin 16, 0 < t.val → run 11286 145594580 t.val ≠ 145594580) ∧
    ∀ t, EscapesR (run 11286 145594580 t) := by
  have finite : run 11286 145594580 16 = 145594580 ∧
      ∀ i : Fin 16, (0 < i.val → run 11286 145594580 i.val ≠ 145594580) ∧
      fires (run 11286 145594580 i.val) = true := by decide +kernel
  refine ⟨finite.1, fun i => (finite.2 i).1, ?_⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 16
    · exact (escapes_iff _).mpr (finite.2 ⟨t,h⟩).2
    · have e : run 11286 145594580 t = run 11286 145594580 (t-16) := by
        calc
          _ = run 11286 145594580 (16+(t-16)) := by rw [Nat.add_sub_of_le (by omega : 16 ≤ t)]
          _ = _ := by rw [run_add,finite.1]
      rw [e]
      exact ih _ (by omega)

end SmallMachine11286Gray
