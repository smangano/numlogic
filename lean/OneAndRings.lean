import Lean

/-!
# Extinction on all rings for the 49 sampled two-bit rules

Each data line has a trial number (plus any repeats), a space, then 64 outputs
in lexicographic order on triples of symbols 0,1,2,3. The elaborator loads
these as numerals. The proofs concern those tables, independently of sampling.
-/
namespace OneAndRings

abbrev Cell := Bool × Bool
abbrev Rule := Cell → Cell → Cell → Cell
def blank : Cell := (false, false)
def digits : List Cell := [blank, (false,true), (true,false), (true,true)]
def code (x : Cell) : Nat := 2*x.1.toNat + x.2.toNat

-- Output j occupies bits 2j and 2j+1 of the packed literal.
open Lean Elab Term in
elab "sampleFromFile" : term => do
  let source : System.FilePath := ← getFileName
  let dir := source.parent.getD "."
  let raw ← IO.FS.readFile (dir / ".." / "experiments" / "OneAndRings.txt")
  let mut rows : List (Nat × Nat) := []
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let [ids, digits] := line.splitOn " " | throwError "expected two columns"
    let some label := ((ids.splitOn ",").headD "").toNat? | throwError "invalid label"
    unless digits.length == 64 && digits.toList.all (fun c => '0' ≤ c && c ≤ '3') do
      throwError "invalid outputs for {label}"
    let table := digits.toList.foldr (fun c k => 4*k + (c.toNat - '0'.toNat)) 0
    rows := (label, table) :: rows
  return toExpr rows.reverse

def tables : List (Nat × Nat) := sampleFromFile

def localRule (t : Nat) : Rule := fun l c r =>
  let x := t >>> (2*(16*code l + 4*code c + code r))
  (x.testBit 1, x.testBit 0)

def exceptional : Rule := fun l c r =>
  let p := (l.1 ^^ c.1) ^^ r.1
  (r.2 && !p, r.2 && p)

def triples (p : Cell → Cell → Cell → Bool) : Bool :=
  digits.all fun l => digits.all fun c => digits.all fun r => p l c r

def short (f : Rule) (v : Cell) : Bool :=
  let inside := fun x => x == blank || x == v
  triples fun l c r =>
    inside (f l c r) && (!(inside l && inside c && inside r) || f l c r == blank)

def check (entry : Nat × Nat) : Bool :=
  let f := localRule entry.2
  if entry.1 = 213 then triples fun l c r => f l c r == exceptional l c r
  else (digits.any fun v => short f v) &&
    digits.any fun l => digits.any fun c => digits.any fun r => f l c r != blank

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem sample : tables.length = 49 ∧ (tables.map Prod.snd).Nodup ∧
    (tables.filter (fun e => e.1 == 213)).length = 1 ∧ tables.all check = true := by
  decide +kernel

private theorem mem_digits (x : Cell) : x ∈ digits := by
  rcases x with ⟨x, y⟩
  cases x <;> cases y <;> decide

private theorem checked {p : Cell → Cell → Cell → Bool} (h : triples p = true)
    (l c r : Cell) : p l c r = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h l (mem_digits l))
    c (mem_digits c)) r (mem_digits r)

-- The neighbor maps are any inverse pair, so even one- and two-cell rings
-- with repeated neighbors are included, as is the full infinite line.
variable {Site : Type} (L R : Site → Site)

def run (f : Rule) (s : Site → Cell) : Nat → Site → Cell
  | 0 => s
  | n+1 => fun i => f (run f s n (L i)) (run f s n i) (run f s n (R i))

theorem short_dies {f : Rule} {v : Cell} (h : short f v = true)
    (s : Site → Cell) (n : Nat) (i : Site) :
    run L R f s (n+2) i = blank := by
  let inside := fun x => x == blank || x == v
  have h' := checked h
  have first (j : Site) : inside (run L R f s (n+1) j) = true :=
    (Bool.and_eq_true_iff.mp (h' (run L R f s n (L j))
      (run L R f s n j) (run L R f s n (R j)))).1
  have last := (Bool.and_eq_true_iff.mp (h' (run L R f s (n+1) (L i))
      (run L R f s (n+1) i) (run L R f s (n+1) (R i)))).2
  change (!(inside _ && inside _ && inside _) || run L R f s (n+2) i == blank) = true at last
  simpa only [first, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] using last

-- A live bit travels one site left. The first bit is a one-tick pulse
-- produced exactly when a live bit disappears on its path.
private theorem split_live (l c r : Cell) :
    ((exceptional l c r).2 = true → r.2 = true) ∧
    ((exceptional l c r).1 = true → r.2 = true ∧ (exceptional l c r).2 = false) :=
  by simp only [exceptional]; grind

private theorem fuel (l c r : Cell) (h : (exceptional l c r).2 = true)
    (disjoint : r.1 = true → r.2 = false) : l.1 = true ∨ c.1 = true := by
  simp only [exceptional] at h
  grind

private theorem live_dies (lr : ∀ i, L (R i) = i) (rl : ∀ i, R (L i) = i)
    (s : Site → Cell) (n : Nat) (i : Site) :
    (run L R exceptional s (n+4) i).2 = false := by
  let row := fun t => run L R exceptional s (n+t)
  let pulse := fun t j => (row t j).1 = true
  let live := fun t j => (row t j).2 = true
  have back (t j) : live (t+1) j → live t (R j) :=
    (split_live (row t (L j)) (row t j) (row t (R j))).1
  have flash (t j) : pulse (t+1) j → live t (R j) ∧ (row (t+1) j).2 = false :=
    (split_live (row t (L j)) (row t j) (row t (R j))).2
  have need (t j) : live (t+2) j → pulse (t+1) (L j) ∨ pulse (t+1) j := by
    intro h
    exact fuel (row (t+1) (L j)) (row (t+1) j) (row (t+1) (R j)) h
      (fun hx => (flash t (R j) hx).2)
  -- Two paths can supply at most two pulses in three successive ticks.
  have once (j) :
      ¬(pulse 1 (R (R j)) ∧ pulse 2 (R j)) ∧
      ¬(pulse 1 (R (R j)) ∧ pulse 3 j) ∧
      ¬(pulse 2 (R j) ∧ pulse 3 j) := by
    have excl (t k) (hx : pulse (t+1) k) (hy : live (t+1) k) : False :=
      Bool.noConfusion ((flash t k hx).2.symm.trans hy)
    exact ⟨fun ⟨a,b⟩ => excl 0 _ a (flash 1 _ b).1,
           fun ⟨a,c⟩ => excl 0 _ a (back 1 _ (flash 2 _ c).1),
           fun ⟨b,c⟩ => excl 1 _ b (flash 2 _ c).1⟩
  suffices ¬live 4 i from Bool.eq_false_iff.mpr this
  intro h
  have h3 := back 3 i h
  have first := need 0 _ (back 2 _ h3)
  have second := need 1 _ h3
  have third := need 2 i h
  have left := once (L i)
  have center := once i
  simp only [lr, rl] at first second left
  grind only

theorem exceptional_dies (lr : ∀ i, L (R i) = i) (rl : ∀ i, R (L i) = i)
    (s : Site → Cell) (n : Nat) (i : Site) :
    run L R exceptional s (n+5) i = blank := by
  rw [run]
  simp only [exceptional, live_dies L R lr rl s n, Bool.false_and, blank]

/-- All 49 tables die by the stated bound, for every assignment to the cells. -/
theorem all_die (lr : ∀ i, L (R i) = i) (rl : ∀ i, R (L i) = i)
    {entry : Nat × Nat} (h : entry ∈ tables)
    (s : Site → Cell) (n : Nat) (i : Site) :
    run L R (localRule entry.2) s (n + if entry.1 = 213 then 5 else 2) i = blank := by
  have ok := List.all_eq_true.mp sample.2.2.2 entry h
  unfold check at ok
  split <;> rename_i ht
  · rw [if_pos ht] at ok
    have heq : localRule entry.2 = exceptional := by
      funext l c r
      exact eq_of_beq (checked ok l c r)
    rw [heq]
    exact exceptional_dies L R lr rl s n i
  · rw [if_neg ht] at ok
    obtain ⟨v, _, hv⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
    exact short_dies L R hv s n i

def prev4 (i : Fin 4) : Fin 4 := i + 3
def next4 (i : Fin 4) : Fin 4 := i + 1

theorem ring4 : (∀ i, prev4 (next4 i) = i) ∧ (∀ i, next4 (prev4 i) = i) := by decide

/-- Each time bound is necessary. Even the four-cell ring contains a witness. -/
theorem sharp {entry : Nat × Nat} (h : entry ∈ tables) :
    ∃ (s : Fin 4 → Cell) (i : Fin 4),
      run prev4 next4 (localRule entry.2) s (if entry.1 = 213 then 4 else 1) i ≠ blank := by
  have ok := List.all_eq_true.mp sample.2.2.2 entry h
  unfold check at ok
  split <;> rename_i ht
  · rw [if_pos ht] at ok
    have heq : localRule entry.2 = exceptional := by
      funext l c r
      exact eq_of_beq (checked ok l c r)
    rw [heq]
    -- The initial state 3113 has a pulse at position 3 four ticks later.
    refine ⟨fun i => (i == 0 || i == 3, true), 3, ?_⟩
    decide +kernel
  · rw [if_neg ht] at ok
    obtain ⟨l, _, hl⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hl
    obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hc
    refine ⟨fun j => if j = 0 then l else if j = 1 then c else r, 1, ?_⟩
    exact of_decide_eq_true (by simpa only [bne_iff_ne, ne_eq, decide_eq_true_eq] using hr)

#print axioms all_die
#print axioms sharp
end OneAndRings
