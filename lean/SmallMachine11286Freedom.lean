import SmallMachine11286Firing

/-!
# Any five successive multiplicities, on arbitrarily large integers

The prefix starts five staggered scanners. The remaining blocks are
read by all five in parallel. Each of five loops charges just one
coordinate by one. A sixth loop increases the width at no charge.
-/
namespace SmallMachine11286Freedom
open SmallMachineSlow SmallMachinePump SmallMachine11286Firing
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Mode := Fin 5
def state (m : Mode) : State :=
  if m = 3 then 1 else if m = 4 then 0 else ⟨m.val%3, Nat.mod_lt _ (by decide)⟩

def move (m : Mode) (b : Bit) : Mode :=
  if m = 2 then if b = 0 then 3 else 4
  else ⟨(next 11286 (state m) b).val, by omega⟩

def cost (m : Mode) (b : Bit) : Nat := if m ≥ 3 ∧ b = 1 then 1 else 0
def total (m : Mode) (x : Nat) := countFrom (state m) (decide (m ≥ 3)) x

theorem column (m : Mode) (b : Bit) (x : Nat) :
    total m (b.val + 2*x) = cost m b + total (move m b) x := by
  have flags : ∀ q a, (state (move q a) = next 11286 (state q) a) ∧
      decide (move q a ≥ 3) = decide (state q = 2) ∧
      (if (decide (q ≥ 3) && a == 1) then 1 else 0) = cost q a := by decide
  unfold total
  rw [countFrom]
  split
  · rename_i h
    have z : x = 0 := by omega
    have e : b = 0 := Fin.ext (by simp; omega)
    subst x b
    rw [countFrom, if_pos rfl]
    simp [cost]
  · rw [show low (b.val + 2*x) = b from Fin.ext (by change (b.val + 2*x)%2 = b.val; omega),
      show (b.val + 2*x)/2 = x by omega, (flags m b).2.2, (flags m b).1, (flags m b).2.1]

def charge (m : Mode) : Word → Nat
  | [] => 0
  | b::bs => cost m b + charge (move m b) bs

def exitMode (m : Mode) : Word → Mode
  | [] => m
  | b::bs => exitMode (move m b) bs

theorem block (m : Mode) (w : Word) (x : Nat) :
    total m (put w x) = total (exitMode m w) x + charge m w := by
  induction w generalizing m with
  | nil => simp [put,charge,exitMode]
  | cons b bs ih => rw [put,column,ih,charge,exitMode]; omega

private theorem flush : Flushes 11286 := by decide

theorem drop (b : Bit) (w : Word) (x : Nat) :
    tick 11286 (put (b::w) x) =
      put (emit 11286 (next 11286 0 b) w) (scan 11286 (finish 11286 0 (b::w)) x) := by
  rw [tick_step flush,low_put, show put (b::w) x / 2 = put w x by rw [put]; omega,
      scan_put flush]
  rfl

/-- Counts of the first n observations in chronological order. -/
def history : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => multiplicity x :: history n (tick 11286 x)

def tally : List Mode → Nat → List Nat
  | [], _ => []
  | m::ms, x => total m x :: tally ms (scan 11286 (state m) x)

private def free : List Mode := [1,1,4,1,1]
private def late : List Mode := [0,3,0,0,0]
private def early : List Mode := [0,0,0,2,0]
private def reset : List Mode := [0,0,0,0,0]

private theorem init (x : Nat) :
    history 5 (put [1,1,1,0,1] x) = tally free x := by
  have h (y : Nat) : multiplicity y = total 0 y := rfl
  simp only [history,h,drop,block,emit]
  rfl

private theorem pad (x : Nat) :
    tally free (put [0,1,1,1,0,1] x) = tally free x := by
  simp only [free,tally,block,scan_put flush]
  rfl

private theorem shift1 (x : Nat) :
    tally free (put [0,1,1,1,0,0,0,1,0,0] x) = tally late x := by
  simp only [free,late,tally,block,scan_put flush]
  rfl

private theorem u4 {x a b c d e : Nat} (h : tally late x = [a,b,c,d,e]) :
    tally late (put [0,1,1,0,0,0,0,0,1,0,0] x) = [a,b,c,d,e+1] := by
  simp only [late,tally,List.cons.injEq,and_true] at h
  simp only [late,tally,block,scan_put flush,List.cons.injEq,and_true]
  rcases h with ⟨ha,hb,hc,hd,he⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> first
    | exact ha | exact hb | exact hc | exact hd | exact he
    | exact congrArg (· + 1) he

private theorem u4n (n : Nat) {x a b c d e : Nat} (h : tally late x = [a,b,c,d,e]) :
    tally late (copies [0,1,1,0,0,0,0,0,1,0,0] n x) = [a,b,c,d,e+n] := by
  induction n with
  | zero => exact h
  | succ n ih => exact u4 ih

private theorem shift2 (x : Nat) :
    tally late (put [0,0] x) = tally early x := by
  simp only [late,early,tally,block,scan_put flush]
  rfl

private theorem u0 {x a b c d e : Nat} (h : tally early x = [a,b,c,d,e]) :
    tally early (put [1,1,1,1,0,0] x) = [a+1,b,c,d,e] := by
  simp only [early,tally,List.cons.injEq,and_true] at h
  simp only [early,tally,block,scan_put flush,List.cons.injEq,and_true]
  rcases h with ⟨ha,hb,hc,hd,he⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> first
    | exact ha | exact hb | exact hc | exact hd | exact he
    | exact congrArg (· + 1) ha

private theorem u0n (n : Nat) {x a b c d e : Nat} (h : tally early x = [a,b,c,d,e]) :
    tally early (copies [1,1,1,1,0,0] n x) = [a+n,b,c,d,e] := by
  induction n with
  | zero => exact h
  | succ n ih => exact u0 ih

private theorem shift3 (x : Nat) :
    tally early (put [0,0,0] x) = tally reset x := by
  simp only [early,reset,tally,block,scan_put flush]
  rfl

private theorem u1 {x a b c d e : Nat} (h : tally reset x = [a,b,c,d,e]) :
    tally reset (put [1,0,1,0,0,0,0,0] x) = [a,b+1,c,d,e] := by
  simp only [reset,tally,List.cons.injEq,and_true] at h
  simp only [reset,tally,block,scan_put flush,List.cons.injEq,and_true]
  rcases h with ⟨ha,hb,hc,hd,he⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> first
    | exact ha | exact hb | exact hc | exact hd | exact he
    | exact congrArg (· + 1) hb

private theorem u1n (n : Nat) {x a b c d e : Nat} (h : tally reset x = [a,b,c,d,e]) :
    tally reset (copies [1,0,1,0,0,0,0,0] n x) = [a,b+n,c,d,e] := by
  induction n with
  | zero => exact h
  | succ n ih => exact u1 ih

private theorem u2 {x a b c d e : Nat} (h : tally reset x = [a,b,c,d,e]) :
    tally reset (put [1,1,1,0,0,0] x) = [a,b,c+1,d,e] := by
  simp only [reset,tally,List.cons.injEq,and_true] at h
  simp only [reset,tally,block,scan_put flush,List.cons.injEq,and_true]
  rcases h with ⟨ha,hb,hc,hd,he⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> first
    | exact ha | exact hb | exact hc | exact hd | exact he
    | exact congrArg (· + 1) hc

private theorem u2n (n : Nat) {x a b c d e : Nat} (h : tally reset x = [a,b,c,d,e]) :
    tally reset (copies [1,1,1,0,0,0] n x) = [a,b,c+n,d,e] := by
  induction n with
  | zero => exact h
  | succ n ih => exact u2 ih

private theorem u3 {x a b c d e : Nat} (h : tally reset x = [a,b,c,d,e]) :
    tally reset (put [1,0,0,0,0,0] x) = [a,b,c,d+1,e] := by
  simp only [reset,tally,List.cons.injEq,and_true] at h
  simp only [reset,tally,block,scan_put flush,List.cons.injEq,and_true]
  rcases h with ⟨ha,hb,hc,hd,he⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> first
    | exact ha | exact hb | exact hc | exact hd | exact he
    | exact congrArg (· + 1) hd

private theorem u3n (n : Nat) {x a b c d e : Nat} (h : tally reset x = [a,b,c,d,e]) :
    tally reset (copies [1,0,0,0,0,0] n x) = [a,b,c,d+n,e] := by
  induction n with
  | zero => exact h
  | succ n ih => exact u3 ih

/-- Construct a seed for a prescribed five-tuple. The surplus parameter
raises the width without changing any of the five measurements. -/
def seed (surplus a b c d e : Nat) : Nat :=
  let top := copies [1,0,1,0,0,0,0,0] b
    (copies [1,1,1,0,0,0] c (copies [1,0,0,0,0,0] d 0))
  let middle := copies [1,1,1,1,0,0] a (put [0,0,0] top)
  let lower := copies [0,1,1,0,0,0,0,0,1,0,0] e (put [0,0] middle)
  put [1,1,1,0,1] (copies [0,1,1,1,0,1] surplus (put [0,1,1,1,0,0,0,1,0,0] lower))

private theorem padding (n x : Nat) :
    tally free (copies [0,1,1,1,0,1] n x) = tally free x ∧
    n ≤ copies [0,1,1,1,0,1] n x := by
  induction n with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    rw [copies,pad]
    refine ⟨ih.1,?_⟩
    simp only [put]
    omega

theorem five (m a b c d e : Nat) :
    m < seed m a b c d e ∧ history 5 (seed m a b c d e) = [a,b,c,d,e] := by
  unfold seed
  dsimp only
  constructor
  · suffices ∀ y, m < put [1,1,1,0,1] (copies [0,1,1,1,0,1] m y) from this _
    intro y
    have := (padding m y).2
    simp only [put]
    omega
  · rw [init, (padding m _).1, shift1]
    have h := u1n b (u2n c (u3n d (x := 0) (a := 0) (b := 0) (c := 0)
      (d := 0) (e := 0) (by decide +kernel)))
    have j := u0n a ((shift3 _).trans h)
    have k := u4n e ((shift2 _).trans j)
    simpa only [Nat.zero_add] using k

theorem six_zero (x : Nat) :
    history 6 x = [0,0,0,0,0,0] ↔ x < 8 ∨ x = 14 := by
  have quiet (n z : Nat) :
      history n z = List.replicate n 0 ↔ Quiet z n := by
    induction n generalizing z with
    | zero => simp [history,Quiet]
    | succ n ih =>
      rw [history,List.replicate_succ,List.cons.injEq,multiplicity_zero,ih]
      have step (i : Nat) : run 11286 z (i+1) = run 11286 (tick 11286 z) i := by
        rw [Nat.add_comm,run_add]; rfl
      constructor
      · rintro ⟨a,b⟩ (_|t) lt
        · exact a
        · rw [step]; exact b t (by omega)
      · intro h
        refine ⟨h 0 (by omega),?_⟩
        intro t lt
        rw [← step]
        exact h _ (by omega)
  exact (quiet 6 x).trans (six_iff x)

/-- Even if tested only above an arbitrary threshold, a nondecreasing
price on four consecutive counts must be constant on all four-tuples. -/
theorem constant_price {α : Type} [LE α] (P : List Nat → α)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (antisymm : ∀ {x y : α}, x ≤ y → y ≤ x → x = y) (cut : Nat)
    (h : ∀ x, cut < x → P (history 4 x) ≤ P (history 4 (tick 11286 x)))
    (a b c d u v w z : Nat) : P [a,b,c,d] = P [u,v,w,z] := by
  have edge (j k l m n : Nat) : P [j,k,l,m] ≤ P [k,l,m,n] := by
    obtain ⟨big,hit⟩ := five cut j k l m n
    have p := h _ big
    simp only [history,List.cons.injEq,and_true] at hit
    obtain ⟨a1,a2,a3,a4,a5⟩ := hit
    simpa only [history,a1,a2,a3,a4,a5] using p
  have path (i j k l m n o p : Nat) : P [i,j,k,l] ≤ P [m,n,o,p] :=
    trans (edge i j k l m) (trans (edge j k l m n)
      (trans (edge k l m n o) (edge l m n o p)))
  exact antisymm (path a b c d u v w z) (path u v w z a b c d)

end SmallMachine11286Freedom
