import SmallMachineSingleTime

/-!
# A decoder for short walks in the controlled low graph

First allow one independent bit at every tick. The overlap of the two
parity words is the complete compatibility condition through tick k.
Any restricted walk to that endpoint must use the very same bits.
-/
namespace SmallMachineDecode
open SmallMachineProgram SmallMachinePairCarry SmallMachineStream SmallMachineReserve
open SmallMachineSingle SmallMachineSingleTime SmallMachineSpacing

variable {k x y i n a : Nat} {u v : List Nat}

def drive (k : Nat) : List Nat → Nat → Nat
  | [], x => x
  | a::w, x => drive k w (nextLow (2^k) x a)

def Binary (w : List Nat) := ∀ a ∈ w, a<2

def Overlap (k x y n : Nat) :=
  ∀ i, n+i<k → bit y i = bit x (n+i)

private def held (k x a : Nat) : Nat → Nat
  | 0 => x
  | n+1 => nextLow (2^k) (held k x a n) a

theorem shift (room : i+1<k) (x a : Nat) :
    bit (nextLow (2^k) x a) i = bit x (i+1) := by
  exact (actual_bit (x:=nextLow (2^k) x a) (t:=i) (k:=k)
    (1-a) (by omega) rfl).symm.trans (actual_bit (x:=x) a room rfl)

theorem last (hk : 0<k) (x a : Nat) :
    bit (nextLow (2^k) x a) (k-1) = delayedBit k x a := by
  have st (i : Nat) : held k x a (i+1) =
      nextLow (2^k) (held k x a i) ((fun _ => a) i) := rfl
  have b := before st 1 (k-1) (by omega)
  have t := delayed st hk 0
  rw [show 1+(k-1)=0+k by omega] at b
  exact b.symm.trans t

theorem overlap (k x : Nat) (w : List Nat) :
    Overlap k x (drive k w x) w.length := by
  induction w generalizing x with
  | nil => simp [Overlap,drive]
  | cons a v ih =>
    intro i h
    simp only [List.length_cons] at h ⊢
    rw [drive,ih _ i (by omega),shift (by omega),show v.length+i+1=v.length+1+i by omega]

theorem read (room : v.length+1≤k) (x a : Nat) :
    bit (drive k (a::v) x) (k-(v.length+1)) = delayedBit k x a := by
  rw [drive,overlap k _ v _ (by omega),show v.length+(k-(v.length+1))=k-1 by omega,
    last (by omega)]

def aim (k x y n : Nat) :=
  choose k x ⟨bit y (k-n),Nat.lt_succ_of_le (SmallMachineMinimize.bit_le _ _)⟩

theorem aims (k x y n : Nat) :
    aim k x y n < 2 ∧ delayedBit k x (aim k x y n) = bit y (k-n) := by
  refine ⟨?_,hit k x _⟩
  unfold aim choose
  split <;> decide

def decode (k y : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x =>
    let a := aim k x y (n+1)
    a :: decode k y n (nextLow (2^k) x a)

theorem shape (k x y n : Nat) :
    (decode k y n x).length=n ∧ Binary (decode k y n x) := by
  induction n generalizing x with
  | zero => simp [decode,Binary]
  | succ n ih =>
    rw [decode]
    have t := ih (nextLow (2^k) x (aim k x y (n+1)))
    refine ⟨by simp [t.1],fun a h => ?_⟩
    rcases List.mem_cons.mp h with e|e
    · exact e.symm ▸ (aims _ _ _ _).1
    · exact t.2 _ e

theorem forced (w : List Nat) (b : Binary w) (room : w.length≤k)
    (endpt : drive k w x=y) : w=decode k y w.length x := by
  induction w generalizing x with
  | nil => rfl
  | cons a v ih =>
    have m := read (v:=v) room x a
    rw [endpt] at m
    have t := aims k x y (v.length+1)
    have ha := b a (by simp)
    have e : a=aim k x y (v.length+1) := by
      have u := SmallMachineMinimize.bit_le x k
      rw [delay_formula _ _ _ ha] at m
      rw [delay_formula _ _ _ t.1] at t
      split at m <;> split at t <;> omega
    rw [List.length_cons,decode,← e]
    exact congrArg (List.cons a) (ih (fun j g => b j (by simp [g]))
      (by simp at room; omega) endpt)

theorem solution (room : n≤k) (hx : x<2^k) (hy : y<2^k) (agree : Overlap k x y n) :
    drive k (decode k y n x) x = y := by
  induction n generalizing x with
  | zero =>
    change x=y
    have a (i : Nat) (l : i<k) : bit y i=bit x i := by simpa using agree i (by omega)
    by_cases e : x=y
    · exact e
    rcases Nat.lt_or_gt_of_ne e with h|h
    · obtain ⟨j,t,z⟩ := SmallMachineHome.distinguish h hy
      exact False.elim (z (a j t).symm)
    · obtain ⟨j,t,z⟩ := SmallMachineHome.distinguish h hx
      exact False.elim (z (a j t))
  | succ n ih =>
    rw [decode,drive]
    apply ih (x:=nextLow (2^k) x (aim k x y (n+1))) (by omega) (Nat.mod_lt _ (by omega))
    intro i lt
    by_cases l : n+i+1=k
    · rw [show n+i=k-1 by omega,last (by omega),(aims ..).2,show k-(n+1)=i by omega]
    rw [shift (by omega),show n+i+1=n+1+i by omega]
    exact agree i (by omega)

theorem all_targets (hx : x<2^k) (hy : y<2^k) :
    drive k (decode k y k x) x=y :=
  solution (Nat.le_refl _) hx hy (fun _ i => False.elim (by omega))

/-- Encode a list of controls at pair entrances as a full tick stream. -/
def expand : List Nat → List Nat
  | [] => []
  | a::w => a :: 0 :: expand w

theorem expanded (p : Steps k x v y) :
    drive k (expand v) x=y ∧ Binary (expand v) ∧ (expand v).length=2*v.length := by
  induction p with
  | stop => simp [drive,expand,Binary]
  | @step x y a w _ b _ _ ih =>
    refine ⟨ih.1,?_,by simp [expand,ih.2.2]; omega⟩
    intro i h
    simp only [expand,List.mem_cons] at h
    rcases h with e|e|h
    · omega
    · omega
    · exact ih.2.1 i h

theorem dictated (p : Steps k x v y) (room : v.length≤k/2) :
    expand v=decode k y (2*v.length) x := by
  obtain ⟨h,b,l⟩ := expanded p
  rw [← l]
  exact forced _ b (by omega) h

theorem no_collision (p : Steps k x v y) (q : Steps k x u y)
    (same : v.length=u.length) (room : v.length≤k/2) : v=u := by
  have z := dictated p room
  rw [same,← dictated q (by omega)] at z
  clear p q same room
  induction v generalizing u with
  | nil => cases u <;> simp [expand] at *
  | cons a v ih =>
    cases u with
    | nil => simp [expand] at z
    | cons b u =>
      simp [expand] at z
      rw [z.1,ih z.2]

/-- Once the prefix is fixed, an endpoint determines the entire short
suffix. This also applies when the full path is much longer than k. -/
theorem suffix (p : Steps k x (u++v) y) (room : v.length≤k/2) :
    ∃ z, Steps k x u z ∧ expand v=decode k y (2*v.length) z := by
  induction u generalizing x with
  | nil =>
    rw [List.nil_append] at p
    have lt : x<2^k := by cases p <;> assumption
    exact ⟨x,.stop lt,dictated p room⟩
  | cons a u ih =>
    cases p with
    | step l b g t =>
      obtain ⟨z,h,r⟩ := ih t
      exact ⟨z,.step l b g h,r⟩

end SmallMachineDecode
