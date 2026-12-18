import CollatzMultiplierMachine

/-!
# Composition, inversion and the information left at a binary cut

The run function emits exactly the requested low bits. Its value at
every shorter width is a truncation of the same run. The state after a
prefix determines all future output once the rest of the input is given.
-/
namespace CollatzMultiplier

theorem bit_lt (f : Bool) {x : Nat} (hx : x < 2) : bit f x < 2 := by
  unfold bit
  split <;> omega

namespace Machine

theorem read_lt (M : Machine) (s : M.State) (n x : Nat) : M.read s n x < 2^n := by
  induction n generalizing s x with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have bound := ih (M.next s (x%2)) (x/2)
    have low := bit_lt (M.flip s) (show x%2 < 2 by omega)
    rw [read, Nat.pow_succ']
    omega

theorem run_lt (M : Machine) (n x : Nat) : M.run n x < 2^n := M.read_lt _ n x

private theorem read_low (M : Machine) (s : M.State) (n x : Nat) :
    M.read s (n+1) x % 2 = bit (M.flip s) (x%2) := by
  rw [read, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bit_lt _ (by omega))]

private theorem read_high (M : Machine) (s : M.State) (n x : Nat) :
    M.read s (n+1) x / 2 = M.read (M.next s (x%2)) n (x/2) := by
  have low := bit_lt (M.flip s) (show x%2 < 2 by omega)
  rw [read]
  omega

/-- A stream of k low bits determines the state at that cut. -/
def after (M : Machine) (s : M.State) : Nat → Nat → M.State
  | 0, _ => s
  | n+1, x => M.after (M.next s (x%2)) n (x/2)

theorem split_run (M : Machine) (s : M.State) (k h p z : Nat) (hp : p < 2^k) :
    M.read s (k+h) (p+2^k*z) =
      M.read s k p + 2^k*M.read (M.after s k p) h z := by
  induction k generalizing p s with
  | zero =>
    have : p = 0 := by simpa using hp
    simp [read, after, this]
  | succ k ih =>
    rw [Nat.pow_succ'] at hp
    rw [Nat.succ_add, read, read, after, Nat.pow_succ', Nat.mul_assoc,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
      ih _ _ (by omega), Nat.mul_add, ← Nat.add_assoc, Nat.mul_assoc]

theorem truncate (M : Machine) (N n x : Nat) (le : n ≤ N) :
    M.run N x % 2^n = M.run n (x % 2^n) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
  have low := M.split_run M.start n h _ (x / 2^n) (Nat.mod_lt x (Nat.two_pow_pos n))
  rw [Nat.mod_add_div] at low
  rw [run, low, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (M.read_lt _ _ _)]
  rfl

theorem run_mod (M : Machine) (n x : Nat) : M.run n (x%2^n) = M.run n x := by
  rw [← M.truncate n n x (Nat.le_refl n), Nat.mod_eq_of_lt (M.run_lt n x)]

/-- Feed the output of M directly into L, charging for both states. -/
def thenRun (M L : Machine) : Machine where
  State := M.State × L.State
  start := (M.start, L.start)
  q := M.q * L.q
  encode := fun (s,t) => ⟨(M.encode s).val + M.q * (L.encode t).val, by
    have bound := Nat.mul_le_mul_left M.q (L.encode t).isLt
    rw [Nat.mul_succ] at bound
    omega⟩
  inj := by
    rintro ⟨s,t⟩ ⟨s',t'⟩ e
    have eq := congrArg Fin.val e
    dsimp only at eq
    have lo := congrArg (· % M.q) eq
    dsimp only at lo
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (M.encode s).isLt, Nat.mod_eq_of_lt (M.encode s').isLt] at lo
    have hi := Nat.eq_of_mul_eq_mul_left (show 0 < M.q from Nat.zero_lt_of_lt
      (M.encode s).isLt) (show M.q * (L.encode t).val = M.q * (L.encode t').val by omega)
    rw [M.inj (Fin.ext lo), L.inj (Fin.ext hi)]
  flip := fun (s,t) => (M.flip s) ^^ (L.flip t)
  next := fun (s,t) i => (M.next s i, L.next t (bit (M.flip s) i))

private theorem bit_xor (f g : Bool) {x : Nat} (hx : x < 2) :
    bit (f ^^ g) x = bit g (bit f x) := by
  cases f <;> cases g <;> simp [bit] <;> omega

private theorem feed (M L : Machine) (s : M.State) (t : L.State) (n x : Nat) :
    (M.thenRun L).read (s,t) n x = L.read t n (M.read s n x) := by
  induction n generalizing s t x with
  | zero => rfl
  | succ n ih =>
    rw [read, read, read_low, read_high]
    change bit (M.flip s ^^ L.flip t) (x%2) +
      2 * (M.thenRun L).read (M.next s (x%2), L.next t (bit (M.flip s) (x%2))) n (x/2) = _
    rw [ih, bit_xor _ _ (by omega)]

theorem run_then (M L : Machine) (n x : Nat) :
    (M.thenRun L).run n x = L.run n (M.run n x) :=
  feed M L M.start L.start n x

/-- Reading the recovered input bit reconstructs the original state path. -/
def inverse (M : Machine) : Machine where
  State := M.State
  start := M.start
  q := M.q
  encode := M.encode
  inj := M.inj
  flip := M.flip
  next := fun s u => M.next s (bit (M.flip s) u)

private theorem undo (f : Bool) (x : Nat) : bit f (bit f (x%2)) = x%2 := by
  cases f <;> simp [bit] <;> omega

private theorem read_inverse (M : Machine) (s : M.State) (n x : Nat) :
    M.inverse.read s n (M.read s n x) = x % 2^n := by
  induction n generalizing s x with
  | zero => simp [read, Nat.mod_one]
  | succ n ih =>
    rw [read, read_low, read_high]
    change bit (M.flip s) (bit (M.flip s) (x%2)) +
      2 * M.inverse.read (M.next s (bit (M.flip s) (bit (M.flip s) (x%2)))) n _ = _
    rw [undo, ih, Nat.pow_succ', Nat.mod_mul]

theorem undo_run (M : Machine) (n x : Nat) :
    M.inverse.run n (M.run n x) = x % 2^n := M.read_inverse _ n x

private theorem inverse_read (M : Machine) (s : M.State) (n x : Nat) :
    M.read s n (M.inverse.read s n x) = x % 2^n := by
  induction n generalizing s x with
  | zero => simp [read, Nat.mod_one]
  | succ n ih =>
    rw [read, read_low, read_high]
    change bit (M.flip s) (bit (M.flip s) (x%2)) + 2 *
      M.read (M.next s (bit (M.flip s) (x%2))) n
        (M.inverse.read (M.next s (bit (M.flip s) (x%2))) n (x/2)) = _
    rw [undo, ih, Nat.pow_succ', Nat.mod_mul]

theorem run_undo (M : Machine) (n x : Nat) :
    M.run n (M.inverse.run n x) = x % 2^n := M.inverse_read _ n x

theorem iso (M : Machine) (N n : Nat) (le : n ≤ N) (x y : Nat) :
    M.run N x % 2^n = M.run N y % 2^n ↔ x % 2^n = y % 2^n := by
  rw [M.truncate N n x le, M.truncate N n y le]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  rw [run_mod, run_mod] at e
  rw [← M.undo_run n x, e, M.undo_run]

end Machine
end CollatzMultiplier
