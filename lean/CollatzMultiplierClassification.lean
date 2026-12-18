import CollatzMultiplierClock
import CollatzMultiplierBound
import CollatzMultiplierExists
import CollatzMultiplierTrie

/-!
# Classification of finite-state translations between odd shortcuts

The input and output are read low bit first. The generator of the clock
is one shortcut step. A machine is a single reversible letter-to-letter
transducer. It acts at every width, also when the signed constant is
negative. The proof first charges the two normalization machines at a
single finite width. Allowing a different device at each width still
requires unbounded memory when the multipliers differ.
-/
namespace CollatzMultiplier

/-- Agreement up to width N, with one bit lost to each tick. -/
def Through (M : Machine) (a : Nat) (c : Int) (b : Nat) (d : Int) (N : Nat) : Prop :=
  ∀ n, n < N → ∀ x, M.run n (tick a c n x) = tick b d n (M.run (n+1) x)

variable {a b f N : Nat} {c d g : Int} {M L : Machine}

theorem Matches.through (e : Matches M a c b d) (w : Nat) :
    Through M a c b d w := fun n _ => e n

theorem Through.compose (e : Through M a c b d N) (u : Through L b d f g N) :
    Through (M.thenRun L) a c f g N := by
  intro n hn x
  rw [Machine.run_then, Machine.run_then, e n hn, u n hn]

theorem Through.reverse (e : Through M a c b d N) :
    Through M.inverse b d a c N := by
  intro n hn x
  have reverse := e n hn (M.inverse.run (n+1) x)
  rw [M.run_undo, tick_mod] at reverse
  rw [← reverse, M.undo_run, Nat.mod_eq_of_lt (tick_lt _ _ _ _)]

/-- For normalized rules the finite run satisfies the hypotheses of
the memory theorem on *all* of its shorter prefixes. -/
theorem Through.normal (e : Through M a 1 b 1 N) :
    Translator a b N (M.run N) := by
  refine ⟨M.iso N, ?_⟩
  intro n hn x
  have commute := e n hn x
  rw [tick_one, M.run_mod, tick_one] at commute
  rw [M.truncate N n _ (by omega), M.run_mod, commute, ← tick_one,
    ← tick_one, ← tick_mod b 1 n (M.run N x), M.truncate N (n+1) x hn, M.run_mod]

/-- A residual table is implemented by the state after the prefix.
Filling in the behavior at unused state codes has no cost. -/
theorem Machine.cut (U : Machine) (k h : Nat) :
    ∃ (save : Nat → Fin U.q) (finish : Fin U.q → Nat → Nat),
      ∀ p < 2^k, ∀ z < 2^h,
        finish (save p) z = U.run (k+h) (p+2^k*z) / 2^k % 2^h := by
  classical
  let decode (i : Fin U.q) : U.State :=
    if hit : ∃ s, U.encode s = i then Classical.choose hit else U.start
  have enc (s : U.State) : decode (U.encode s) = s := by
    have hit : ∃ t, U.encode t = U.encode s := ⟨s, rfl⟩
    unfold decode
    rw [dif_pos hit]
    exact U.inj (Classical.choose_spec hit)
  refine ⟨fun p => U.encode (U.after U.start k p), fun i z => U.read (decode i) h z, ?_⟩
  intro p hp z _
  dsimp only
  rw [enc, Machine.run, U.split_run U.start k h p z hp,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt (U.read_lt _ _ _),
      Nat.zero_add, Nat.mod_eq_of_lt (U.read_lt _ _ _)]

/-- A multiplier-independent bound for the number of states used
to pass between constant c and constant 1 in either direction. -/
def normalizationCost (c : Int) := 2 * (c.natAbs + 1) + 1

/-- The normalized finite-cut bound with the price of both changes of
constant made explicit. The source multiplier must be at least three. -/
theorem cost_at (m n v : Nat) (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (hd : d%2=1)
    (big : 3 ≤ a) (size : a^m ≤ 2^n)
    (keep : b % 2^(v+1) ≠ a % 2^(v+1)) (flip : 1 % 2^(v+1) ≠ b*a % 2^(v+1))
    (e : Through M a c b d (2*m+(n+v+1))) :
    2^m ≤ normalizationCost c * M.q * normalizationCost d := by
  obtain ⟨P, pq, pre⟩ := same_multiplier a 1 c ha (by decide) hc
  obtain ⟨R, rq, post⟩ := same_multiplier b d 1 hb hd (by decide)
  have tr := (((pre.through _).compose e).compose (post.through _)).normal
  let U := (P.thenRun M).thenRun R
  obtain ⟨save, finish, works⟩ := U.cut (2*m) (n+v+1)
  have count := lower_at a b m n v ha hb big size _ tr
    (fun _ => keep) (fun _ => flip) U.q save finish works
  change 2^m ≤ P.q * M.q * R.q at count
  rw [pq, rq, Nat.add_comm (1 : Int).natAbs] at count
  exact count

/-- A convenient common precision for both directions. The more
economical bound in cost_at can instead be used in the direction
whose source multiplier is greater than one. -/
def width (a b m : Nat) := 2*m + ((a+b)*m + b*a + 1)

private theorem cost_forward (m : Nat) (ha : a%2=1) (hb : b%2=1)
    (hc : c%2=1) (hd : d%2=1) (big : 3 ≤ a) (ne : a ≠ b)
    (e : Through M a c b d (width a b m)) :
    2^m ≤ normalizationCost c * M.q * normalizationCost d := by
  have bound : b*a + 1 < 2^(b*a+1) := Nat.lt_two_pow_self
  have aa : a ≤ b*a := Nat.le_mul_of_pos_left a (by omega)
  have bb : b ≤ b*a := Nat.le_mul_of_pos_right b (by omega)
  apply cost_at m ((a+b)*m) (b*a) ha hb hc hd big _ _ _ e
  · rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_lt Nat.lt_two_pow_self)) _
  · rw [Nat.mod_eq_of_lt (show b < 2^(b*a+1) by omega),
        Nat.mod_eq_of_lt (show a < 2^(b*a+1) by omega)]
    exact Ne.symm ne
  · rw [Nat.mod_eq_of_lt (show 1 < 2^(b*a+1) by omega),
        Nat.mod_eq_of_lt (show b*a < 2^(b*a+1) by omega)]
    omega

/-- Quantitative obstruction for every ordered pair, including a=1.
The machine may be designed specifically for this width. -/
theorem signed_cost (m : Nat) (ha : a%2=1) (hb : b%2=1)
    (hc : c%2=1) (hd : d%2=1) (ne : a ≠ b)
    (e : Through M a c b d (width a b m)) :
    2^m ≤ normalizationCost c * M.q * normalizationCost d := by
  by_cases big : 3 ≤ a
  · exact cost_forward m ha hb hc hd big ne e
  · have swap : width a b m = width b a m := by
      unfold width
      rw [Nat.add_comm a b, Nat.mul_comm b a]
    rw [swap] at e
    have other := cost_forward m hb ha hd hc (by omega) (Ne.symm ne) e.reverse
    change 2^m ≤ normalizationCost d * M.q * normalizationCost c at other
    exact Nat.le_trans other (Nat.le_of_eq (by ac_rfl))

/-- One reversible finite-state, tick-preserving translator at all
precisions exists exactly when the positive odd multipliers agree. -/
theorem classification (a b : Nat) (c d : Int)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (hd : d%2=1) :
    (∃ M : Machine, Matches M a c b d) ↔ a = b := by
  constructor
  · rintro ⟨U, works⟩
    apply Classical.byContradiction
    intro ne
    let m := normalizationCost c * U.q * normalizationCost d
    exact Nat.not_le_of_lt (Nat.lt_two_pow_self (n := m))
      (signed_cost m ha hb hc hd ne (works.through _))
  · intro eq
    subst b
    obtain ⟨U, _, works⟩ := same_multiplier a c d ha hc hd
    exact ⟨U, works⟩

/-- At each fixed width, both normalized orientations can be
implemented. The machine may change with the width. -/
theorem at_width_normal (a b N : Nat) (ha : a%2=1) (hb : b%2=1) (flip : Bool) :
    ∃ U : Machine, U.q = 2^(N+1)-1 ∧ Through U a 1 b 1 N ∧
      (0 < N → ∀ x, U.run 1 x = if flip then 1-x%2 else x%2) := by
  obtain ⟨H, tr, orient⟩ := exists_normal a b N ha hb flip
  obtain ⟨U, size, eval⟩ := realize_bounded N H tr.iso
  refine ⟨U, size, ?_, fun pos x => (eval 1 pos x).trans (orient x)⟩
  intro n hn x
  rw [tick_one, U.run_mod, eval n (by omega), tr.clock n hn, eval (n+1) hn,
      tick_mod, tick_one]

/-- Without a uniform state bound, no finite width can distinguish
the two cases by existence of a translator alone. -/
theorem at_width (a b : Nat) (c d : Int)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (hd : d%2=1) (N : Nat) :
    ∃ U : Machine, Through U a c b d N := by
  obtain ⟨P, _, pre⟩ := same_multiplier a c 1 ha hc (by decide)
  obtain ⟨U, _, tr, _⟩ := at_width_normal a b N ha hb false
  obtain ⟨R, _, post⟩ := same_multiplier b 1 d hb (by decide) hd
  exact ⟨_, ((pre.through N).compose tr).compose (post.through N)⟩

/-- A fixed state budget suffices at every width exactly in the same
case, even if the machine designer may start afresh at each width. -/
theorem bounded_designs (a b : Nat) (c d : Int)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (hd : d%2=1) :
    (∃ q : Nat, ∀ N : Nat, ∃ M : Machine, M.q ≤ q ∧ Through M a c b d N) ↔ a = b := by
  constructor
  · rintro ⟨q, designs⟩
    apply Classical.byContradiction
    intro ne
    let m := normalizationCost c * q * normalizationCost d
    obtain ⟨U, size, works⟩ := designs (width a b m)
    have lim := Nat.mul_le_mul_right (normalizationCost d)
      (Nat.mul_le_mul_left (normalizationCost c) size)
    exact Nat.not_le_of_lt (Nat.lt_two_pow_self (n := m))
      (Nat.le_trans (signed_cost m ha hb hc hd ne works) lim)
  · intro eq
    obtain ⟨U, works⟩ := (classification a b c d ha hb hc hd).mpr eq
    exact ⟨U.q, fun N => ⟨U, Nat.le_refl _, works.through N⟩⟩

end CollatzMultiplier
