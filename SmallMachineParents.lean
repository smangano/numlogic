import SmallMachinePump

/-!
# The two finite predecessors of each copy-flip value

In each state the current output bit determines the input bit. Finite
outputs have finite decodings because the all-zero output tail has a
finite preimage in every state. Choosing the dropped bit's *input*
parity then gives exactly one predecessor in that parity class.
-/

namespace SmallMachineParents
open SmallMachineSlow SmallMachinePump

def CopyFlip (c : Nat) : Prop := c = 1494 ∨ c = 14031 ∨ c = 18015

/-- A local test including the boundary at an infinite zero tail. -/
def Decodes (c : Nat) : Prop :=
  Flushes c ∧
  (∀ (q : State) (b d : Bit), out c q b = out c q d → b = d) ∧
  (∀ q : State, flush c q = 0 ∨ scan c q 1 = 0)

instance (c : Nat) : Decidable (Decodes c) := by unfold Decodes; infer_instance

variable {c : Nat}

theorem decodes (hc : CopyFlip c) : Decodes c := by
  rcases hc with rfl | rfl | rfl <;> decide +kernel

def readBit (c : Nat) (q : State) (y : Nat) : Bit :=
  if out c q 0 = y%2 then 0 else 1

/-- Decode from low to high. At the end, zero or one more input bit
suffices, depending on the current state. -/
def decode (c : Nat) (q : State) (y : Nat) : Nat :=
  if y = 0 then (if flush c q = 0 then 0 else 1)
  else
    let b := readBit c q y
    b.val + 2 * decode c (next c q b) (y/2)
termination_by y
decreasing_by omega

private theorem low_cons (b : Bit) (x : Nat) : low (b.val + 2*x) = b := by
  apply Fin.ext
  change (b.val + 2*x)%2 = b.val
  omega

theorem Decodes.read (h : Decodes c) (q : State) (y : Nat) :
    out c q (readBit c q y) = y%2 := by
  have lt0 : out c q 0 < 2 := Nat.mod_lt _ (by decide)
  have lt1 : out c q 1 < 2 := Nat.mod_lt _ (by decide)
  have ne : out c q 0 ≠ out c q 1 :=
    fun e => (by decide : (0 : Bit) ≠ 1) (h.2.1 _ _ _ e)
  unfold readBit
  split <;> omega

theorem Decodes.scan_decode (h : Decodes c) (q : State) (y : Nat) :
    scan c q (decode c q y) = y := by
  induction y using Nat.strongRecOn generalizing q with
  | ind y ih =>
    by_cases hy : y = 0
    · subst y
      rw [decode, if_pos rfl]
      split
      · rw [scan_zero]; assumption
      · exact (h.2.2 q).resolve_left (by assumption)
    rw [decode, if_neg hy]
    let b := readBit c q y
    change scan c q (b.val + 2 * decode c (next c q b) (y/2)) = y
    rw [scan_step h.1, low_cons,
      show (b.val + 2 * decode c (next c q b) (y/2))/2 =
        decode c (next c q b) (y/2) by omega,
      ih (y/2) (by omega), h.read]
    exact Nat.mod_add_div _ _

theorem Decodes.injective (h : Decodes c) (q : State) (x y : Nat)
    (eq : scan c q x = scan c q y) : x = y := by
  by_cases hz : x+y = 0
  · omega
  rw [scan_step h.1 q x, scan_step h.1 q y] at eq
  have hx : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
  have hy : out c q (low y) < 2 := Nat.mod_lt _ (by decide)
  have same : low x = low y := h.2.1 q _ _ (by omega)
  rw [same] at eq
  have upper := h.injective (next c q (low y)) (x/2) (y/2) (by omega)
  have bits : x%2 = y%2 := congrArg Fin.val same
  omega
termination_by x+y
decreasing_by omega

def parent (c : Nat) (b : Bit) (y : Nat) : Nat :=
  b.val + 2 * decode c (next c 0 b) y

theorem parent_low (c : Nat) (b : Bit) (y : Nat) : low (parent c b y) = b :=
  low_cons b _

theorem parent_tick (hc : CopyFlip c) (b : Bit) (y : Nat) :
    tick c (parent c b y) = y := by
  have h := decodes hc
  rw [tick_step h.1, parent_low, parent,
    show (b.val + 2 * decode c (next c 0 b) y)/2 = decode c (next c 0 b) y by omega,
    h.scan_decode]

theorem parent_unique (hc : CopyFlip c) {b : Bit} {x y : Nat}
    (lo : low x = b) (step : tick c x = y) : x = parent c b y := by
  have h := decodes hc
  have eq := step.trans (parent_tick hc b y).symm
  rw [tick_step h.1, tick_step h.1, lo, parent_low] at eq
  have upper := h.injective _ _ _ eq
  have same : x%2 = parent c b y % 2 :=
    congrArg Fin.val (lo.trans (parent_low c b y).symm)
  omega

/-- Every finite target has exactly these two finite parents. -/
theorem both (hc : CopyFlip c) (y : Nat) :
    ∃ even odd, even%2 = 0 ∧ odd%2 = 1 ∧
      ∀ x, tick c x = y ↔ x = even ∨ x = odd := by
  refine ⟨parent c 0 y, parent c 1 y, congrArg Fin.val (parent_low c 0 y),
    congrArg Fin.val (parent_low c 1 y), fun x => ?_⟩
  constructor
  · intro e
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (low x) with h | h
    · exact Or.inl (parent_unique hc h e)
    · exact Or.inr (parent_unique hc h e)
  · rintro (rfl | rfl) <;> exact parent_tick hc _ _

/-- The prescribed bits are in chronological order. Rewind the suffix
first, then choose the parent with the required first bit. -/
def rewind (c : Nat) : List Bit → Nat → Nat
  | [], y => y
  | b :: bs, y => parent c b (rewind c bs y)

def Follows (c x : Nat) (bs : List Bit) (y : Nat) : Prop :=
  run c x bs.length = y ∧ ∀ i (hi : i < bs.length), low (run c x i) = bs[i]

theorem follows_cons (c x : Nat) (b : Bit) (bs : List Bit) (y : Nat) :
    Follows c x (b :: bs) y ↔ low x = b ∧ Follows c (tick c x) bs y := by
  have shift (i : Nat) : run c x (i+1) = run c (tick c x) i := by
    rw [Nat.add_comm, run_add]; rfl
  unfold Follows
  rw [show run c x (b :: bs).length = run c (tick c x) bs.length from shift _]
  constructor
  · rintro ⟨last,bit⟩
    refine ⟨bit 0 (by simp), last, fun i hi => ?_⟩
    rw [← shift]
    exact bit (i+1) (by simpa using hi)
  · rintro ⟨first,last,bits⟩
    refine ⟨last,?_⟩
    rintro (_ | i) hi
    · exact first
    rw [shift,List.getElem_cons_succ]
    exact bits i (by simpa using hi)

/-- A finite parity word and finite endpoint determine a unique
finite start, explicitly given by rewind. -/
theorem follows_iff (hc : CopyFlip c) (x : Nat) (bs : List Bit) (y : Nat) :
    Follows c x bs y ↔ x = rewind c bs y := by
  induction bs generalizing x with
  | nil => simp [Follows,run,rewind]
  | cons b bs ih =>
    rw [follows_cons,ih,rewind]
    exact ⟨fun h => parent_unique hc h.1 h.2, fun e => by
      rw [e, parent_low, parent_tick hc]; exact ⟨rfl,rfl⟩⟩

theorem prescribed (hc : CopyFlip c) (bs : List Bit) (y : Nat) :
    ∃ x, Follows c x bs y ∧ ∀ z, Follows c z bs y → z = x :=
  ⟨rewind c bs y, (follows_iff hc _ bs y).mpr rfl, fun _ => (follows_iff hc _ bs y).mp⟩

end SmallMachineParents
