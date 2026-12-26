import SmallMachine1494Branch

/-!
# Recovering a branch from the appended bits

Number scanners from the right. The cell (j,n) is the scanner at distance
j from the right of the depth j+n+1 word. Its entering bit is zero for n=0,
and otherwise comes from (j+1,n-1). A zero in a row of outgoing bits
determines a reset, so decoding toward smaller n is forced from there.
-/

namespace SmallMachine1494Stream
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Loop
open SmallMachine1494RecordTree SmallMachine1494Productive SmallMachine1494Branch

abbrev Rows := Nat → Nat → Bit
abbrev Labels := Nat → Nat → State
def emitted (w : Word) : Bit := ⟨digit w, feed_bit _ _ _ (by decide)⟩

def enter (x : Rows) (j : Nat) : Nat → Bit
  | 0 => 0
  | n+1 => x (j+1) n

/-- Invert a single output bit, given the state before the scan. -/
def undo (q : State) (b : Bit) : Bit := if q = 0 then b else 1-b

structure Stream (x : Rows) (q : Labels) : Prop where
  root : q 0 0 = 1
  boundary : ∀ j, q (j+1) 0 ≠ 1
  input : ∀ j n, undo (q j n) (x j n) = enter x j n
  previous : ∀ j n, phase (q j (n+1)) (x j (n+1)) = q j n

structure Chain (w : Nat → Word) : Prop where
  start : w 0 = [1]
  edge : ∀ n, up (w (n+1)) = 0 :: w n

private theorem cell : ∀ (q : State) (b : Bit),
    undo q (low (out 1494 q b)) = b ∧
    phase q (low (out 1494 q b)) = next 1494 q b := by decide +kernel

private theorem recover : ∀ (q : State) (b : Bit), low (out 1494 q (undo q b)) = b :=
  by decide +kernel

private theorem snoc (w : Word) (r : State) :
    up (w ++ [r]) = up w ++ [next 1494 r (emitted w)] ∧
    emitted (w ++ [r]) = low (out 1494 r (emitted w)) := by
  have app (b : Nat) : feed 1494 (w ++ [r]) b =
      ((feed 1494 w b).1 ++ [next 1494 r (low (feed 1494 w b).2)],
       out 1494 r (low (feed 1494 w b).2)) := by
    induction w generalizing b with
    | nil => rfl
    | cons a w ih => simp only [List.cons_append,feed,ih,List.cons_append]
  have eq : low (feed 1494 w 0).2 = emitted w :=
    Fin.ext (Nat.mod_eq_of_lt (feed_bit _ _ _ (by decide)))
  constructor
  · unfold up
    rw [app,eq]
  · apply Fin.ext
    change (feed 1494 (w ++ [r]) 0).2 = out 1494 r (emitted w) % 2
    rw [app,eq,Nat.mod_eq_of_lt (show out 1494 r (emitted w) < 2 from Nat.mod_lt _ (by decide))]

/-- Assemble each diagonal of the state array, last scanner last. -/
def assemble (q : Labels) (j : Nat) : Nat → Word
  | 0 => [q j 0]
  | n+1 => assemble q (j+1) n ++ [q j (n+1)]

variable {x : Rows} {q : Labels} {w : Nat → Word}

theorem Stream.read (s : Stream x q) (j n : Nat) :
    emitted (assemble q j n) = x j n := by
  induction n generalizing j with
  | zero =>
    have a := recover (q j 0) (x j 0)
    rw [s.input,enter] at a
    exact (snoc [] _).2.trans a
  | succ n ih =>
    rw [assemble,(snoc _ _).2,ih,← show undo (q j (n+1)) (x j (n+1)) = x (j+1) n
      from s.input _ _,recover]

theorem Stream.step (s : Stream x q) (j n : Nat) :
    up (assemble q j (n+1)) = 0 :: assemble q j n := by
  have last (i k : Nat) : next 1494 (q i (k+1)) (x (i+1) k) = q i k := by
    have a := (cell (q i (k+1)) (undo (q i (k+1)) (x i (k+1)))).2
    rw [recover,s.previous,s.input,enter] at a
    exact a.symm
  induction n generalizing j with
  | zero =>
    rw [assemble.eq_2,(snoc _ _).1,s.read,last,assemble,assemble]
    have a : up [q (j+1) 0] = [0] := (by decide +kernel :
      ∀ r : State, r ≠ 1 → up [r] = [0]) _ (s.boundary j)
    rw [a]; rfl
  | succ n ih =>
    rw [assemble,(snoc _ _).1,s.read,last,ih,assemble,List.cons_append]

theorem Stream.chain (s : Stream x q) : Chain (assemble q 0) :=
  ⟨by rw [assemble,s.root],s.step 0⟩

theorem Chain.nodes (h : Chain w) (n : Nat) : Node (w n) := by
  have cont : Continues (fun v => ∃ i, v = w i) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i+1,rfl⟩,h.edge i⟩
  induction n with
  | zero => rw [h.start]; exact root
  | succ n ih => exact child ih (automatic cont ⟨_,rfl⟩) (h.edge n)

/-- The language of all the output diagonals solves the extension equation. -/
theorem Stream.language (s : Stream x q) :
    let P := fun v => ∃ n, v = assemble q 0 n
    P [1] ∧ Continues P ∧ ∀ w, P w → Node w := by
  refine ⟨⟨0,s.chain.start.symm⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i+1,rfl⟩,s.step 0 i⟩
  · rintro _ ⟨i,rfl⟩
    exact s.chain.nodes i

/-- Delete j scanners on the right and skip j starting levels. -/
def strip (w : Nat → Word) : Nat → Nat → Word
  | 0, n => w n
  | j+1, n => (strip w j (n+1)).dropLast

def bits (w : Nat → Word) : Rows := fun j n => emitted (strip w j n)
def labels (w : Nat → Word) : Labels := fun j n => (strip w j n).getLast?.getD 0

theorem Chain.size (h : Chain w) (j n : Nat) : (strip w j n).length = n+1 := by
  induction j generalizing n with
  | zero =>
    rw [strip]
    induction n with
    | zero => rw [h.start]; rfl
    | succ n ih => rw [length_step (h.edge _),ih]
  | succ j ih => rw [strip,List.length_dropLast,ih]; omega

private def rest (w : Nat → Word) (j : Nat) : Nat → Word
  | 0 => []
  | n+1 => strip w (j+1) n

private theorem Chain.split (h : Chain w) (j n : Nat) :
    strip w j n = rest w j n ++ [labels w j n] := by
  have nz : strip w j n ≠ [] := by
    intro e
    have := h.size j n
    rw [e] at this
    contradiction
  have eq : rest w j n = (strip w j n).dropLast := by
    cases n with
    | zero =>
      obtain ⟨a,e⟩ := List.length_eq_one_iff.mp (h.size j 0)
      rw [e]; rfl
    | succ => rfl
  rw [eq,labels,List.getLast?_eq_some_getLast nz,Option.getD_some,List.dropLast_concat_getLast]

private theorem Chain.shift (h : Chain w) (j n : Nat) :
    up (strip w j (n+1)) = 0::strip w j n := by
  induction j generalizing n with
  | zero => exact h.edge _
  | succ j ih =>
    have a := ih (n+1)
    rw [h.split j (n+2),h.split j (n+1),(snoc _ _).1,← List.cons_append] at a
    exact (List.append_inj' a rfl).1

theorem Chain.rebuild (h : Chain w) (j n : Nat) :
    assemble (labels w) j n = strip w j n := by
  induction n generalizing j with
  | zero => exact (h.split j 0).symm
  | succ n ih =>
    rw [assemble,ih]
    exact (h.split j (n+1)).symm

theorem Chain.stream (h : Chain w) : Stream (bits w) (labels w) := by
  have e (j n) : emitted (rest w j n) = enter (bits w) j n := by cases n <;> rfl
  have outbit (j n) : bits w j n = low (out 1494 (labels w j n) (enter (bits w) j n)) := by
    change emitted (strip w j n) = _
    rw [h.split j n,(snoc _ _).2,e]
  have both (j n) := h.shift j n
  constructor
  · simp [labels,strip,h.start]
  · intro j
    have a := both j 0
    rw [h.split j 1,h.split j 0,(snoc _ _).1,← List.cons_append] at a
    have b : up (strip w (j+1) 0) = [0] := (List.append_inj' a rfl).1
    rw [h.split (j+1) 0] at b
    exact (by decide +kernel : ∀ r : State, up [r] = [0] → r ≠ 1) _ b
  · intro j n
    rw [outbit]
    exact (cell _ _).1
  · intro j n
    have a := both j n
    rw [h.split j (n+1),h.split j n,(snoc _ _).1,← List.cons_append] at a
    have b := (List.append_inj' a rfl).2
    rw [e] at b
    rw [outbit,(cell _ _).2]
    exact (List.cons.inj b).1

/-- Exact reduction with the terminal stream prescribed in advance. -/
theorem stream_iff (z : Nat → Bit) :
    (∃ w, Chain w ∧ ∀ n, emitted (w n) = z n) ↔
    ∃ x q, Stream x q ∧ x 0 = z := by
  constructor
  · rintro ⟨w,h,e⟩
    exact ⟨_,_,h.stream,funext e⟩
  · rintro ⟨x,q,s,rfl⟩
    exact ⟨_,s.chain,s.read 0⟩

/-- A hidden label can be extended by one scanner using three times
as many labels. -/
private def pair {k : Nat} (f : Fin k) (r : State) : Fin (3*k) :=
  ⟨3*f.val + r.val, by omega⟩

private theorem unpair {k : Nat} {f g : Fin k} {r s : State}
    (h : pair f r = pair g s) : f = g ∧ r = s := by
  have a := congrArg Fin.val h
  simp only [pair] at a
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

/-- No row can be generated backwards from finite labels on a tail.
Any such labels would lift through the finitely many removed scanners
and determine the terminal digits, contradicting the branch theorem. -/
theorem Stream.no_labels (s : Stream x q) (j t : Nat) {k : Nat} (f : Nat → Fin k)
    (back : ∀ a b, f (a+1) = f (b+1) → f a = f b ∧
      x j (t+a+1) = x j (t+b+1)) : False := by
  induction j generalizing t k with
  | zero =>
    apply no_modes (fun n => assemble q 0 (t+n)) (fun _ => s.chain.nodes _)
      (fun n => s.step 0 (t+n)) f
    intro a b eq
    refine ⟨(back a b eq).1,?_⟩
    have h := (back a b eq).2
    rw [← s.read,← s.read] at h
    exact congrArg Fin.val h
  | succ j ih =>
    apply ih (t+1) (fun n => pair (f n) (q j (t+1+n)))
    intro a b eq
    obtain ⟨e,r⟩ := unpair eq
    change q j (t+1+a+1) = q j (t+1+b+1) at r
    obtain ⟨p,v⟩ := back a b e
    have outbit (i) : x j (t+1+i+1) =
        low (out 1494 (q j (t+1+i+1)) (x (j+1) (t+i+1))) := by
      have ob := recover (q j (t+1+i+1)) (x j (t+1+i+1))
      rw [s.input,enter,show t+1+i = t+i+1 by omega] at ob
      rw [show t+1+i = t+i+1 by omega]
      exact ob.symm
    have same : x j (t+1+a+1) = x j (t+1+b+1) := by
      rw [outbit a,outbit b,r,v]
    have prev : q j (t+1+a) = q j (t+1+b) := by
      rw [← s.previous j (t+1+a),← s.previous j (t+1+b),r,same]
    exact ⟨by rw [p,prev],same⟩

/-- In particular the next reset always exists, even arbitrarily far
from the outside row. -/
theorem Stream.reset (s : Stream x q) (j n : Nat) :
    ∃ d, x j (n+d+1) = 0 := by
  apply Classical.byContradiction
  intro fail
  have one (i) : x j (n+i+1) = 1 := by
    have ne : x j (n+i+1) ≠ 0 := fun e => fail ⟨i,e⟩
    exact (by decide : ∀ b : Bit, b ≠ 0 → b = 1) _ ne
  exact s.no_labels j n (fun _ => (0 : Fin 1))
    (fun a b _ => ⟨rfl,(one a).trans (one b).symm⟩)

/-- Equality up to and including a later reset forces the same state
at the present position. No assumption on the unobserved bits. -/
theorem forced {y : Rows} {r : Labels} (s : Stream x q) (u : Stream y r) (j n d : Nat)
    (zero : x j (n+d+1) = 0)
    (same : ∀ i ≤ d, x j (n+i+1) = y j (n+i+1)) : q j n = r j n := by
  induction d generalizing n with
  | zero =>
    rw [← s.previous,← u.previous,← same 0 (by omega),zero]
    rfl
  | succ d ih =>
    have p := ih (n+1) (by rwa [show n+1+d+1 = n+(d+1)+1 by omega])
      (fun i le => by rw [show n+1+i+1 = n+(i+1)+1 by omega]; exact same _ (by omega))
    rw [← s.previous,← u.previous,p,same 0 (by omega)]

theorem Stream.unique {y : Rows} {r : Labels} (s : Stream x q) (u : Stream y r)
    (eq : x 0 = y 0) : x = y ∧ q = r := by
  have state (j : Nat) (e : x j = y j) : q j = r j := by
    funext n
    obtain ⟨d,z⟩ := s.reset j n
    exact forced s u j n d z (fun _ _ => by rw [e])
  have bit (j : Nat) : x j = y j := by
    induction j with
    | zero => exact eq
    | succ j ih =>
      funext n
      change enter x j (n+1) = enter y j (n+1)
      rw [← s.input,← u.input,state j ih,ih]
  exact ⟨funext bit,funext fun j => state j (bit j)⟩

/-- The single stream of appended digits determines the entire branch. -/
theorem Chain.rigid {v : Nat → Word} (h : Chain w) (g : Chain v)
    (same : ∀ n, emitted (w n) = emitted (v n)) : w = v := by
  have eq := (h.stream.unique g.stream (funext same)).2
  funext n
  change strip w 0 n = strip v 0 n
  rw [← h.rebuild,← g.rebuild,eq]

/-! ## The recursion cannot close by finding a previously seen row -/

open SmallMachine1494Replay (code code_inj code_bound)

private def widen (b : Bit) : State := ⟨b.val,by omega⟩

private def snapshot (x : Rows) (q : Labels) (j d n : Nat) : Word :=
  (List.range d).flatMap fun i => [q (j+i) n, widen (x (j+i) n)]

private theorem size_snapshot (x : Rows) (q : Labels) (j d n : Nat) :
    (snapshot x q j d n).length = 2*d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold snapshot at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [Nat.mul_succ]

private def label (x : Rows) (q : Labels) (j d n : Nat) : Fin (3^(2*d)) :=
  ⟨code (snapshot x q j d n),by simpa [size_snapshot] using code_bound (snapshot x q j d n)⟩

private theorem label_eq (j d a b : Nat) :
    label x q j d a = label x q j d b ↔
    ∀ i < d, q (j+i) a = q (j+i) b ∧ x (j+i) a = x (j+i) b := by
  have step : label x q j d a = label x q j d b ↔
      snapshot x q j d a = snapshot x q j d b := by
    constructor
    · exact fun e => code_inj (by rw [size_snapshot,size_snapshot]) (congrArg Fin.val e)
    · intro e
      exact Fin.ext (congrArg code e)
  rw [step]
  clear step
  induction d with
  | zero => simp [snapshot]
  | succ d ih =>
    unfold snapshot at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    constructor
    · intro e
      obtain ⟨l,r⟩ := List.append_inj' e rfl
      intro i hi
      by_cases lt : i < d
      · exact ih.mp l i lt
      have := List.cons.inj r
      rw [show i = d by omega]
      exact ⟨this.1,Fin.ext (congrArg (fun z : State => z.val) (List.cons.inj this.2).1)⟩
    · intro e
      obtain ⟨r,b'⟩ := e d (by omega)
      rw [ih.mpr (fun i lt => e i (by omega)),r,b']

/-- No two rows agree from any common offset onwards. In particular,
the set of all streams needed in the recursion is infinite. -/
theorem Stream.distinct (s : Stream x q) (j d t : Nat) (pos : 0 < d) :
    ∃ n ≥ t, x j n ≠ x (j+d) n := by
  apply Classical.byContradiction
  intro no
  have wrap (i : Nat) : x j (t+i) = x (j+d) (t+i) :=
    Classical.byContradiction fun ne => no ⟨t+i,by omega,ne⟩
  apply s.no_labels j t (fun a => label x q j d (t+a))
  intro a b eq
  rw [← Nat.add_assoc t a 1,← Nat.add_assoc t b 1,
    label_eq] at eq
  have shifted (i : Nat) (lt : i < d) :
      x (j+i+1) (t+a) = x (j+i+1) (t+b) := by
    obtain ⟨e,f⟩ := eq i lt
    change enter x (j+i) (t+a+1) = enter x (j+i) (t+b+1)
    rw [← s.input,← s.input,e,f]
  refine ⟨(label_eq _ _ _ _).mpr ?_,(eq 0 pos).2⟩
  intro i lt
  obtain ⟨e,f⟩ := eq i lt
  constructor
  · rw [← s.previous (j+i) (t+a),← s.previous (j+i) (t+b),e,f]
  · cases i with
    | zero =>
      rw [Nat.add_zero,wrap a,wrap b,show j+d = j+(d-1)+1 by omega]
      exact shifted _ (by omega)
    | succ i => exact shifted i (by omega)

/-! ## A recursive test on a single proposed binary stream -/

abbrev Sequence := Nat → Bit

/-- Read d bits backwards, ending at the bit just after position n.
The placeholder state at the far end is harmless once we see a zero. -/
def readBack (z : Sequence) (n : Nat) : Nat → State
  | 0 => 0
  | d+1 => phase (readBack z (n+1) d) (z (n+1))

private theorem independent (z : Sequence) (n a b : Nat)
    (za : z (n+a+1) = 0) (zb : z (n+b+1) = 0) :
    readBack z n (a+1) = readBack z n (b+1) := by
  induction a generalizing b n with
  | zero => rw [readBack.eq_2 z n,readBack.eq_2 z n,za]; rfl
  | succ a ih =>
    cases b with
    | zero => rw [readBack.eq_2 z n,readBack.eq_2 z n,zb]; rfl
    | succ b =>
      have h := ih (n+1) b (by rwa [show n+1+a+1 = n+(a+1)+1 by omega])
        (by rwa [show n+1+b+1 = n+(b+1)+1 by omega])
      rw [readBack.eq_2 z n,readBack.eq_2 z n,h]

/-- The total definition uses choice to select any later zero.
On an admissible row we can simply read through the first zero. -/
noncomputable def stateAt (z : Sequence) (n : Nat) : State := by
  classical
  exact if h : ∃ d, z (n+d+1) = 0 then readBack z n (Classical.choose h+1) else 0

theorem stateAt_eq {z : Sequence} {n d : Nat} (h : z (n+d+1) = 0) :
    stateAt z n = readBack z n (d+1) := by
  have ex : ∃ i, z (n+i+1) = 0 := ⟨d,h⟩
  rw [stateAt,dif_pos ex]
  exact independent _ _ _ _ (Classical.choose_spec ex) h

theorem Stream.state (s : Stream x q) (j n : Nat) :
    stateAt (x j) n = q j n := by
  obtain ⟨d,z⟩ := s.reset j n
  rw [stateAt_eq z]
  induction d generalizing n with
  | zero => rw [readBack,← s.previous j n,z]; rfl
  | succ d ih =>
    rw [readBack,ih (n+1) (by rwa [show n+1+d+1 = n+(d+1)+1 by omega]),s.previous]

/-- Invert the scanner, then discard its first input bit. -/
noncomputable def peel (z : Sequence) : Sequence :=
  fun n => undo (stateAt z (n+1)) (z (n+1))

noncomputable def rows (z : Sequence) : Rows
  | 0 => z
  | j+1 => peel (rows z j)

def Admissible (z : Sequence) : Prop :=
  ∀ j, (∀ n, ∃ d, rows z j (n+d+1) = 0) ∧
    undo (stateAt (rows z j) 0) (rows z j 0) = 0 ∧
    (stateAt (rows z j) 0 = 1 ↔ j = 0)

theorem Stream.decodes (s : Stream x q) (j : Nat) : rows (x 0) j = x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext n
    rw [rows,ih,peel,s.state,s.input,enter]

theorem Admissible.decode {z : Sequence} (g : Admissible z) :
    Stream (rows z) (fun j => stateAt (rows z j)) := by
  constructor
  · exact (g 0).2.2.mpr rfl
  · intro j e; exact Nat.succ_ne_zero _ ((g (j+1)).2.2.mp e)
  · intro j n
    cases n with
    | zero => exact (g j).2.1
    | succ => rfl
  · intro j n
    obtain ⟨d,hd⟩ := (g j).1 (n+1)
    have h : rows z j (n+(d+1)+1) = 0 := by rwa [show n+(d+1)+1 = n+1+d+1 by omega]
    rw [stateAt_eq hd,stateAt_eq h,readBack.eq_2 (rows z j) n]

/-- A single stream suffices. The test does not quantify over scanner
words, possible paths, or independent choices of the remaining rows. -/
theorem admissible_iff (z : Sequence) :
    Admissible z ↔ ∃ w, Chain w ∧ ∀ n, emitted (w n) = z n := by
  rw [stream_iff]
  constructor
  · exact fun h => ⟨_,_,h.decode,rfl⟩
  · rintro ⟨x,q,s,rfl⟩ j
    rw [s.decodes,s.state,s.input,enter]
    refine ⟨s.reset j,rfl,?_⟩
    cases j with
    | zero => simp [s.root]
    | succ j => simp [s.boundary j]

end SmallMachine1494Stream
