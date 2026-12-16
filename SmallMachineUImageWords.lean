import SmallMachineUImageUpper
import SmallMachineUImageLower

/-!
# The exact exhaustion image and its continuation language

After exhaustion, every other tick is even. All other parities are
independently prescribable for a finite time if the odd count is large
enough. The proof constructs their low packed bits one at a time.
-/
namespace SmallMachineU.Image
open SmallMachineRegular

theorem exact_image (s y : Nat) :
    Reached s y ↔ ∃ z, y = 2*z ∧ Shape s z := by
  refine ⟨upper,?_⟩
  rintro ⟨z,rfl,h⟩
  exact lower h

theorem forced {s y : Nat} (h : Reached s y) (i : Nat) :
    orbit y (2*i)%2 = 0 := by
  obtain ⟨z,rfl,_,sp,_⟩ := upper h
  cases i with
  | zero => simp [orbit]
  | succ i =>
    have f (j : Nat) : Sparse (orbit z (2*j)) := by
      induction j with
      | zero => exact sp
      | succ j ih => rw [Nat.mul_succ,orbit_add]; exact ih.pair
    have u : orbit (2*z) 1 = z := by
      change U (2*z) = _
      rw [even_U (by omega)]; omega
    rw [show 2*(i+1)=1+(2*i+1) by omega,orbit_add,u,orbit]
    exact (f i).even_next

private def previous (b : Bool) (f : Nat → Bool) : Nat → Bool
  | 0 => b
  | i+1 => f i ^^ (b && previous b f i)

/-- A prescribed packed trace fixes an initial segment of packed wires. -/
private theorem realize (h : Nat) (w : Nat → Bool) :
    ∃ f : Nat → Bool, ∀ x : Nat, Sparse x →
      (∀ i < h, x.testBit (2*i) = f i) →
      ∀ i < h, (orbit x (2*i)).testBit 0 = w i := by
  induction h generalizing w with
  | zero => exact ⟨w,fun _ _ _ _ lt => by omega⟩
  | succ h ih =>
    obtain ⟨f,hf⟩ := ih (fun i => w (i+1))
    refine ⟨previous (w 0) f,?_⟩
    intro x sp e
    have b : x.testBit 0 = w 0 := e 0 (by omega)
    have p : ∀ i < h, (orbit x 2).testBit (2*i) = f i := by
      intro i hi
      rcases Nat.mod_two_eq_zero_or_one x with even|odd
      · have bw : w 0 = false := by rw [← b]; simp [even]
        rw [sp.even_pair even,e (i+1) (by omega),previous,bw]; simp
      · have bw : w 0 = true := by rw [← b]; simp [odd]
        rw [sp.odd_pair odd,e (i+1) (by omega),previous,e i (by omega),bw]
        simp
    intro i hi
    cases i with
    | zero => exact b
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm, orbit_add]
      exact hf _ sp.pair p i (by omega)

private def xorFirst (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => xorFirst f i ^^ f i

/-- In s packed bits, the top bit and total XOR leave s−2 bits free. -/
theorem complete (m : Nat) (f : Nat → Bool) :
    ∃ z, Shape (m+2) z ∧ ∀ i < m, z.testBit (2*i) = f i := by
  let a (i : Nat) := if i<m then f i else if i=m then xorFirst f m else decide (i=m+1)
  obtain ⟨z,sp,e⟩ := build (m+2) a (by intro i h; simp [a,show ¬ i<m by omega,
    show i≠m by omega,show i≠m+1 by omega])
  have l (i : Nat) (h : i<m) : z.testBit (2*i) = f i := by rw [e]; simp [a,h]
  have hi : z.testBit (2*(m+1)) = true := by rw [e]; simp [a]
  have mid : z.testBit (2*m) = xorFirst f m := by rw [e]; simp [a]
  have hw : width z = 2*(m+1)+1 := by
    have pos : 0<z := by
      apply Nat.pos_of_ne_zero; intro h
      rw [show z=0 by omega] at hi
      simp at hi
    have len := width_pos.mpr pos
    obtain ⟨t,u⟩ := top z (width z-1) (by omega)
    have le : 2*(m+1) ≤ width z-1 := by
      apply Nat.le_of_not_gt
      intro h
      rw [u _ h] at hi; contradiction
    by_cases big : 2*(m+1) < width z-1
    · let j := (width z-1)/2
      rcases Nat.mod_two_eq_zero_or_one (width z-1) with even|odd
      · rw [show width z-1=2*j by unfold j; omega,e] at t
        have jbig : m+1<j := by unfold j; omega
        simp [a,show ¬ j<m by omega,show j≠m by omega,show j≠m+1 by omega] at t
      · rw [show width z-1=2*j+1 by unfold j; omega,sp] at t; contradiction
    · omega
  have xor (i : Nat) (p : i≤m) : weight z i = xorFirst f i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [weight,ih (by omega),l _ (by omega),xorFirst]
  refine ⟨z,⟨by omega,sp,?_⟩,l⟩
  rw [weight,hi,weight,mid,xor m (by omega)]
  simp

private theorem packed_trace (s h : Nat) (size : h+2≤s) (w : Nat → Bool) :
    ∃ z, Shape s z ∧ ∀ i < h, (orbit z (2*i)).testBit 0 = w i := by
  obtain ⟨f,hf⟩ := realize h w
  obtain ⟨z,a,e⟩ := complete (s-2) f
  rw [show s-2+2=s by omega] at a
  exact ⟨z,a,hf z a.2.1 (fun j hj => e j (by omega))⟩

theorem free (s h : Nat) (size : h+2≤s) (w : Nat → Bool) :
    ∃ y, Reached s y ∧ ∀ i < h, (orbit y (2*i+1)).testBit 0 = w i := by
  obtain ⟨z,a,b⟩ := packed_trace s h size w
  refine ⟨2*z,lower a,?_⟩
  intro i hi
  have u : orbit (2*z) 1 = z := by
    change U (2*z) = _
    rw [even_U (by omega)]; omega
  rw [Nat.add_comm,orbit_add,u]
  exact b i hi

/-- With only even wires used, one packed tick is two U ticks. The
packed input has q bits. Every finite parity word occurs immediately
after those q packed ticks, for a suitable finite input. -/
theorem packed_full (s h : Nat) (size : h+2≤s) (w : Nat → Bool) :
    ∃ x q, 0 < x ∧ Sparse x ∧ width x + 1 = 2*q ∧ q ≤ 2*s-1 ∧
      ones x (2*q) = s ∧
      ∀ i < h, (orbit x (2*(q+i))).testBit 0 = w i := by
  obtain ⟨z,a,b⟩ := packed_trace s h size w
  obtain ⟨x,q,p,sp,hw,t,e,count⟩ := lower_packed a
  refine ⟨x,q,p,sp,hw,t,count,?_⟩
  intro i hi
  rw [Nat.mul_add,orbit_add,e]
  exact b i hi

/-- Despite all those continuations, the packed input loses width by
its own exhaustion time, unless it already equals one. -/
theorem packed_drop (x m : Nat) (sp : Sparse x) (big : 1 < x)
    (hw : width x + 1 = 2*m) : width (orbit x (2*m)) < width x := by
  have pos := width_pos.mpr (show 0 < x by omega)
  have off := (top x (width x-1) (by omega)).2
  have fit : Fits m x := fun i hi => off _ (by omega)
  have drop : ∃ i < m, orbit x (2*i)%2 = 0 := by
    by_cases e : ∃ i < m, orbit x (2*i)%2 = 0
    · exact e
    have all (i : Nat) (l : i≤m-1) : orbit x (2*i)%2 = 1 :=
      (Nat.mod_two_eq_zero_or_one _).resolve_left (fun he => e ⟨i,by omega,he⟩)
    have h := sp.all_odd (m:=m-1) (by rw [show m-1+1=m by omega]; exact fit) all
    omega
  obtain ⟨i,lt,e⟩ := drop
  obtain ⟨a,b⟩ := sp.pairs fit i
  have shrink : Fits (m-1) (orbit (orbit x (2*i)) 2) := by
    intro j l
    rw [a.even_pair e,b _ (by omega)]
  obtain ⟨c,d⟩ := a.pair.pairs shrink (m-i-1)
  rw [← orbit_add,← orbit_add,show 2*i+(2+2*(m-i-1))=2*m by omega] at c d
  let y := orbit x (2*m)
  have hp : 0<width y := width_pos.mpr (orbit_pos (by omega) _)
  have lit := (top y (width y-1) (by omega)).1
  apply Nat.lt_of_not_ge
  intro high
  change width x ≤ width y at high
  let j := (width y-1)/2
  rcases Nat.mod_two_eq_zero_or_one (width y-1) with a|a
  · rw [show width y-1=2*j by unfold j; omega] at lit
    have dark : y.testBit (2*j) = false := d j (by unfold j; omega)
    simp [lit] at dark
  · rw [show width y-1=2*j+1 by unfold j; omega] at lit
    have dark : y.testBit (2*j+1) = false := c j
    simp [lit] at dark

/-- Nevertheless every positive packed input reaches one. -/
theorem packed_converges (x : Nat) (p : 0 < x) (sp : Sparse x) :
    ∃ i, orbit x (2*i) = 1 := by
  obtain ⟨t,e⟩ := sparse_converges p sp
  have f (j : Nat) : Sparse (orbit x (2*j)) := by
    induction j with
    | zero => exact sp
    | succ j ih => rw [Nat.mul_succ,orbit_add]; exact ih.pair
  refine ⟨t/2,?_⟩
  rcases Nat.mod_two_eq_zero_or_one t with even|odd
  · rwa [show 2*(t/2)=t by omega]
  · have b := (f (t/2)).even_next
    rw [show t=2*(t/2)+1 by omega,orbit] at e
    rw [e] at b
    contradiction

end SmallMachineU.Image
