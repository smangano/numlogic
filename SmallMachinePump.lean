import SmallMachineSlow

/-!
# A growing block in a finite sequence of phases

Each phase has a low word (including a first bit), a block repeated m times,
and a high word. A finite check proves the transition for *all* m. On the
last edge we require one more copy of the first block. All words are given
least significant bit first. See claude-machines/pump.py for discovery.
-/

namespace SmallMachinePump
open SmallMachineSlow

abbrev Word := List Bit

def put : Word → Nat → Nat
  | [], z => z
  | b :: bs, z => b.val + 2 * put bs z

theorem put_append (u v : Word) (z : Nat) :
    put (u ++ v) z = put u (put v z) := by
  induction u <;> simp_all [put]

def copies (w : Word) : Nat → Nat → Nat
  | 0, z => z
  | m+1, z => put w (copies w m z)

theorem copies_snoc (w : Word) (m z : Nat) :
    copies w m (put w z) = copies w (m+1) z := by
  induction m <;> simp_all [copies]

def finish (c : Nat) (q : State) : Word → State
  | [] => q
  | b :: bs => finish c (next c q b) bs

def emit (c : Nat) (q : State) : Word → Word
  | [] => []
  | b :: bs => ⟨out c q b, Nat.mod_lt _ (by decide)⟩ :: emit c (next c q b) bs

theorem low_put (b : Bit) (bs : Word) (z : Nat) : low (put (b :: bs) z) = b := by
  apply Fin.ext
  change (b.val + 2 * put bs z) % 2 = b.val
  omega

theorem scan_put {c : Nat} (hf : Flushes c) (q : State) (bs : Word) (z : Nat) :
    scan c q (put bs z) = put (emit c q bs) (scan c (finish c q bs) z) := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    have div : put (b :: bs) z / 2 = put bs z := by rw [put]; omega
    rw [scan_step hf, low_put, div, ih]
    rfl

theorem scan_copies {c : Nat} (hf : Flushes c) {q : State} {w : Word}
    (loop : finish c q w = q) (m z : Nat) :
    scan c q (copies w m z) = copies (emit c q w) m (scan c q z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies, scan_put hf, loop, ih, copies]

/-- Move one boundary bit across the entire repeated block. -/
theorem rotate {u v : Word} {b : Bit} (eq : u ++ [b] = b :: v) (m z : Nat) :
    copies u m (b.val + 2*z) = b.val + 2*copies v m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [copies, ih]
    change put u (put [b] (copies v m z)) = _
    rw [← put_append, eq]
    rfl

structure Phase where
  first : Bit
  rest : Word
  block : Word
  high : Word

def Phase.atCount (p : Phase) (m : Nat) : Nat :=
  put (p.first :: p.rest) (copies p.block m (put p.high 0))

def Phase.entry (c : Nat) (p : Phase) := next c 0 p.first
def Phase.middle (c : Nat) (p : Phase) := finish c (p.entry c) p.rest
def Phase.top (c : Nat) (p : Phase) :=
  put (emit c (p.middle c) p.high) (flush c (finish c (p.middle c) p.high))

def edge (c : Nat) (p r : Phase) (last : Bool) : Bool :=
  let b := low (p.top c)
  finish c (p.middle c) p.block == p.middle c &&
  emit c (p.entry c) p.rest ++ [b] == r.first :: r.rest &&
  emit c (p.middle c) p.block ++ [b] == b :: r.block &&
  p.top c / 2 == (if last then put r.block (put r.high 0) else put r.high 0)

theorem edge_sound {c : Nat} (hf : Flushes c) {p r : Phase} {last : Bool}
    (he : edge c p r last = true) (m : Nat) :
    tick c (p.atCount m) = r.atCount (if last then m+1 else m) := by
  simp only [edge, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨loop, left⟩, body⟩, right⟩ := he
  rw [tick_step hf, Phase.atCount, low_put]
  have div (z : Nat) : put (p.first :: p.rest) z / 2 = put p.rest z := by rw [put]; omega
  rw [div, scan_put hf]
  change put (emit c (p.entry c) p.rest)
    (scan c (p.middle c) (copies p.block m (put p.high 0))) = _
  rw [scan_copies hf loop, scan_put hf, scan_zero]
  have split : p.top c = (low (p.top c)).val + 2 * (p.top c / 2) :=
    (Nat.mod_add_div _ _).symm
  change put _ (copies _ m (p.top c)) = _
  rw [split, rotate body]
  change put (emit c (p.entry c) p.rest)
    (put [low (p.top c)] (copies r.block m (p.top c / 2))) = _
  rw [← put_append, left, right]
  cases last <;> simp [Phase.atCount, copies_snoc]

def chain (c : Nat) (start p : Phase) : List Phase → Bool
  | [] => edge c p start true
  | r :: rs => edge c p r false && chain c start r rs

theorem run_add (c x s t : Nat) : run c x (s+t) = run c (run c x s) t := by
  induction t <;> simp_all [run]

theorem chain_sound {c : Nat} (hf : Flushes c) (start p : Phase)
    (rs : List Phase) (hc : chain c start p rs = true) (m : Nat) :
    run c (p.atCount m) (rs.length+1) = start.atCount (m+1) := by
  induction rs generalizing p with
  | nil => exact edge_sound hf hc m
  | cons r rs ih =>
    rw [chain, Bool.and_eq_true] at hc
    rw [List.length_cons, Nat.add_comm _ 1, run_add]
    change run c (tick c (p.atCount m)) _ = _
    rw [edge_sound hf hc.1, if_neg (by decide : false ≠ true)]
    exact ih r hc.2

theorem put_ge (w : Word) (z : Nat) : z ≤ put w z := by
  induction w <;> simp only [put] <;> omega

theorem copies_grow {w : Word} (hw : w ≠ []) {z : Nat} (hz : 0 < z) (m : Nat) :
    m < copies w m z := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    rw [copies]
    cases w with
    | nil => contradiction
    | cons a w =>
      have := put_ge w (copies (a :: w) m z)
      rw [put]
      omega

theorem unbounded_escapes {c x : Nat} (hu : ∀ b, ∃ t, b < run c x t) : Escapes c x := by
  apply NoRepeat.escapes
  intro i j hij eq
  have seen (t : Nat) : ∃ u < j, run c x t = run c x u := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases h : t < j
      · exact ⟨t,h,rfl⟩
      obtain ⟨u,h1,h2⟩ := ih (i+(t-j)) (by omega)
      refine ⟨u,h1,?_⟩
      rw [← h2, run_add, eq, ← run_add, Nat.add_sub_of_le (by omega : j ≤ t)]
  have bounded (n : Nat) : ∃ b, ∀ u < n, run c x u ≤ b := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨max b (run c x n), fun u hu => ?_⟩
      by_cases he : u = n
      · subst u; omega
      · have := hb u (by omega); omega
  obtain ⟨b,hb⟩ := bounded j
  obtain ⟨t,ht⟩ := hu b
  obtain ⟨u,lt,he⟩ := seen t
  have := hb u lt
  omega

def valid (c : Nat) (start : Phase) (rs : List Phase) : Bool :=
  decide (Flushes c) && !start.block.isEmpty && (0 < put start.high 0) &&
    chain c start start rs

theorem pump {c : Nat} {p : Phase} {rs : List Phase} (hc : valid c p rs = true) :
    Flushes c ∧ Escapes c (p.atCount 0) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hc
  obtain ⟨⟨⟨hf, hw⟩, hz⟩, hc⟩ := hc
  refine ⟨hf, unbounded_escapes fun b => ?_⟩
  have many (m : Nat) : run c (p.atCount 0) (m*(rs.length+1)) = p.atCount m := by
    induction m with
    | zero => simp [run]
    | succ m ih => rw [Nat.succ_mul, run_add, ih, chain_sound hf p p rs hc]
  refine ⟨b*(rs.length+1),?_⟩
  rw [many]
  exact Nat.lt_of_lt_of_le (copies_grow hw hz b) (put_ge _ _)

/-- A sentinel one above the word preserves its high zero wires. -/
def unpack (x : Nat) : Word :=
  if x < 2 then [] else low x :: unpack (x / 2)
termination_by x
decreasing_by omega

def phase (a b d : Nat) : Phase :=
  ⟨low a, unpack (a/2), unpack b, unpack d⟩

end SmallMachinePump
