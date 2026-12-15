import SmallMachineTwoLoops
import SmallMachineSplit

/-!
# Equal length return codes

At a passing fork let U and V return by opposite first moves.
Use UV and VU as the two letters. They cost the same time and
the same number of odd ticks, and begin with opposite controls.
-/
namespace SmallMachineLoopCode
open SmallMachineSingle SmallMachineReturnWord SmallMachineTwoLoops
open SmallMachineOddBudget SmallMachineAffineCycle SmallMachineSplit

variable {k x : Nat} {a b : Bool} {u v w : List Bool}

theorem spent_append (k x : Nat) (u v : List Bool) :
    spent k (u++v) x = spent k u x + spent k v (target k u x) := by
  induction u generalizing x with
  | nil => simp [spent,target]
  | cons a u ih => simp [spent,target,ih,Nat.add_assoc]

theorem ordinary_append (k x : Nat) (u v : List Bool) :
    (terms k (u++v) x).ordinary =
      3^spent k v (target k u x)*(terms k u x).ordinary +
      2^elapsed k u*(terms k v (target k u x)).ordinary := by
  induction u generalizing x with
  | nil => simp [terms,zero,target,elapsed]
  | cons a u ih =>
    simp only [List.cons_append,terms,join,spent_append,ih,target,elapsed,Int.pow_add]
    grind

structure Pair (k x : Nat) where
  small : Small k x
  paths : Bool → List Bool
  back : ∀ b, target k (b :: paths b) x = x
  safe : ∀ b, passes k (b :: paths b) x = true

theorem of_fork (f : Fork k x) : Nonempty (Pair k x) := by
  obtain ⟨u,hu,pu⟩ := f.2 false
  obtain ⟨v,hv,pv⟩ := f.2 true
  refine ⟨f.1, (fun b => if b then v else u), ?_, ?_⟩
  · intro b; cases b; exact hu; exact hv
  · intro b; cases b; exact pu; exact pv

namespace Pair
variable (r : Pair k x)

def tail (b : Bool) := r.paths b ++ (!b) :: r.paths (!b)
def letter (b : Bool) := b :: r.tail b
def P := elapsed k (r.letter false)
def S := spent k (r.letter false) x

theorem swap (b : Bool) :
    r.letter b = (b :: r.paths b) ++ (!b) :: r.paths (!b) := rfl

theorem valid (b : Bool) :
    target k (r.letter b) x = x ∧ passes k (r.letter b) x = true := by
  simp only [swap,target_append,SmallMachineReturnWord.append,r.back,r.safe,Bool.and_self,and_self]

theorem equal_time (b : Bool) : elapsed k (r.letter b) = r.P := by
  cases b
  · rfl
  unfold P
  rw [swap,swap,elapsed_append,elapsed_append]
  exact Nat.add_comm _ _

theorem equal_odd (b : Bool) : spent k (r.letter b) x = r.S := by
  cases b
  · rfl
  unfold S
  rw [swap,swap,spent_append,spent_append,r.back,r.back]
  exact Nat.add_comm _ _

def code : List Bool → List Bool
  | [] => []
  | b::w => r.letter b ++ code w

theorem append_code (u v : List Bool) : r.code (u++v) = r.code u ++ r.code v := by
  induction u <;> simp [code, *,List.append_assoc]

theorem returns (w : List Bool) : target k (r.code w) x = x := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [code,target_append,(r.valid b).1,ih]

theorem legal (w : List Bool) : passes k (r.code w) x = true := by
  induction w with
  | nil => exact (Bool.and_eq_true _ _ |>.mp (r.safe false)).1
  | cons b w ih =>
    rw [code,SmallMachineReturnWord.append,(r.valid b).1,(r.valid b).2,ih]; rfl

theorem time (w : List Bool) : elapsed k (r.code w) = w.length*r.P := by
  induction w with
  | nil => simp [code,elapsed]
  | cons b w ih =>
    rw [code,elapsed_append,r.equal_time,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem odd (w : List Bool) : spent k (r.code w) x = w.length*r.S := by
  induction w with
  | nil => simp [code,spent]
  | cons b w ih =>
    rw [code,spent_append,(r.valid b).1,r.equal_odd,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def C (w : List Bool) := (terms k (r.code w) x).ordinary

theorem concat (u v : List Bool) : r.C (u++v) =
    3^(v.length*r.S)*r.C u + 2^(u.length*r.P)*r.C v := by
  unfold C
  rw [append_code, ordinary_append,r.returns,r.time,r.odd]

theorem interval (hk : 32≤k) (w : List Bool) (pos : 0<w.length) :
    0≤r.C w ∧ r.C w < 3*(2^(w.length*r.P)-3^(w.length*r.S)) := by
  have l : 0 < (r.code w).length := by
    cases w <;> simp [code,letter] at *
  have t := SmallMachineOrdinaryBound.interval hk r.small (r.legal w) l
  rw [r.time,r.odd] at t
  unfold C
  omega

theorem start (w : List Bool) (b : Bool) :
    r.code (u++b::w) = r.code u ++ b::(r.tail b ++ r.code w) := by
  rw [append_code,code]; rfl

theorem binary (hk : 5≤k) (d : a ≠ b) (h : v.length = w.length) (u : List Bool) :
    ExactTwo (k+u.length*r.P) (r.C (u++a::v) - r.C (u++b::w)) := by
  unfold C
  have t := r.returns (u++a::v)
  have g := r.returns (u++b::w)
  have z : elapsed k (r.code (u++a::v)) = elapsed k (r.code (u++b::w)) := by
    simp [r.time,h]
  have s : spent k (r.code (u++a::v)) x = spent k (r.code (u++b::w)) x := by
    simp [r.odd,h]
  rw [← r.time u]
  simp only [r.start] at t g z s ⊢
  exact merge hk d s z (t.trans g.symm)

theorem injective (hk : 5≤k) (h : v.length = w.length) (e : r.C v = r.C w) :
    v = w := by
  induction v generalizing w with
  | nil => simpa using h.symm
  | cons a v ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      by_cases d : a = b
      · subst b
        have m := r.concat [a] v
        have n := r.concat [a] w
        simp only [List.cons_append,List.nil_append,h] at m n
        rw [m,n,Int.add_right_inj] at e
        have z := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int)≠0)) e
        rw [ih h z]
      · exact False.elim ((r.binary hk d h []).ne (show r.C (a::v) - r.C (b::w)=0 by omega))

theorem positive (hk : 5≤k) : 0 < r.S := by
  have s := r.safe false
  rw [passes,Bool.and_eq_true] at s
  have c := alive hk r.small s.1
  have t : SmallMachineFiveArithmetic.rule false x%2 = 1 := c.2.2.1
  unfold S letter
  rw [spent,SmallMachineOrdinaryBound.cost hk c]
  have l : 2 ≤ min (length k false) k := by simp [length,L]; omega
  generalize min (length k false) k = n at *
  rw [show n=n-2+1+1 by omega,SmallMachineDelayed.ones,SmallMachineDelayed.ones,t]
  omega

/-- Every difference at equal word lengths is a multiple of the
one-letter difference. The multiple records the digit choices. -/
def delta := r.C [true] - r.C [false]

theorem factor (h : v.length = w.length) :
    ∃ d : Int, r.C v - r.C w = r.delta*d := by
  induction v generalizing w with
  | nil =>
    cases w
    · exact ⟨0,by simp⟩
    · simp at h
  | cons a v ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      obtain ⟨d,e⟩ := ih h
      refine ⟨3^(w.length*r.S)*((a.toNat:Int)-b.toNat)+2^r.P*d,?_⟩
      have m := r.concat [a] v
      have n := r.concat [b] w
      have j : r.C [a]-r.C [b] = r.delta*((a.toNat:Int)-b.toNat) := by
        cases a <;> cases b <;> simp [delta] <;> omega
      simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil,
        Nat.zero_add,Nat.one_mul,h] at m n
      grind

private theorem unit (n : Nat) : (2:Int)^n%3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

/-- Strip the longest common suffix. The remaining factor, after
division by delta and the explicit power of three, is a unit mod 3. -/
theorem ternary (hk : 5≤k) (d : a ≠ b) (h : v.length = w.length) (u : List Bool) :
    ∃ z : Int, z%3 ≠ 0 ∧
      r.C (v++a::u) - r.C (w++b::u) = r.delta * 3^(u.length*r.S)*z := by
  obtain ⟨q,e⟩ := r.factor h
  let i := ((a.toNat:Int)-b.toNat)
  have j : r.C [a]-r.C [b] = r.delta*i := by
    cases a <;> cases b <;> simp [i, delta] <;> omega
  refine ⟨3^r.S*q + 2^(w.length*r.P)*i,?_,?_⟩
  · have t : (3^r.S*q)%3=0 := by
      have s := r.positive hk
      rw [show r.S=r.S-1+1 by omega,Int.pow_succ',Int.mul_assoc]
      omega
    have y := unit (w.length*r.P)
    cases a <;> cases b <;> simp [i] at d ⊢ <;> omega
  · rw [show v++a::u = (v++[a])++u by simp,show w++b::u = (w++[b])++u by simp,
        r.concat (v++[a]),r.concat (w++[b]),r.concat v,r.concat w]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul,h]
    grind

/-- The size of a single switch in the ordinary numerator. -/
theorem unit_step (hk : 5≤k) : ExactTwo k r.delta := by
  simpa [delta] using r.binary (u:=[]) (v:=[]) (w:=[]) hk (by decide : true ≠ false) rfl

def denom (n : Nat) : Int := 2^(n*r.P)-3^(n*r.S)

theorem odd_denom (hk : 5≤k) (n : Nat) : r.denom (n+1) % 2 = 1 := by
  let w := false :: List.replicate n false
  have g : D k x (r.code w) % 2 = 1 :=
    D_odd hk x false (r.tail false ++ r.code (List.replicate n false))
  simpa only [D,r.time,r.odd,w,List.length_cons,List.length_replicate,denom] using g

theorem constant (n : Nat) :
    r.denom 1 * r.C (List.replicate n false) = r.C [false] * r.denom n := by
  induction n with
  | zero => simp [C,code,terms,zero,denom]
  | succ n ih =>
    rw [List.replicate_succ',concat,List.length_replicate]
    simp only [denom,List.length_cons,List.length_nil,Nat.zero_add,
      Nat.succ_mul,Int.pow_add] at ih ⊢
    grind

/-- After n identical letters, change the final letter. -/
theorem defect (n : Nat) :
    r.denom 1 * r.C (List.replicate n false ++ [true]) - r.C [false] * r.denom (n+1) =
      2^(n*r.P) * (r.denom 1 * r.delta) := by
  have h := r.constant (n+1)
  rw [List.replicate_succ',concat,List.length_replicate] at h
  rw [concat,List.length_replicate]
  unfold delta
  simp only [List.length_cons,List.length_nil] at h ⊢
  grind

private theorem cancel {g t : Int} (odd : g%2=1) (n : Nat) (d : g ∣ 2^n*t) :
    g ∣ t := by
  induction n with
  | zero => simpa using d
  | succ n ih =>
    rw [Int.pow_succ',Int.mul_assoc] at d
    obtain ⟨a,h⟩ := d
    have s : a%2=0 := by
      have m : (g*a)%2=0 := by omega
      rw [Int.mul_emod,odd,Int.one_mul,Int.emod_emod] at m
      exact m
    apply ih
    refine ⟨a/2,Int.eq_of_mul_eq_mul_left (by decide : (2:Int)≠0) ?_⟩
    rw [h,Int.mul_left_comm,show 2*(a/2)=a by omega]

/-- Any cancellation in this infinite family divides a *fixed* nonzero
integer, even if the two letters have very different internal paths. -/
theorem cancellation (hk : 5≤k) (n : Nat) {g : Int}
    (d : g ∣ r.denom (n+1)) (c : g ∣ r.C (List.replicate n false ++ [true])) :
    g ∣ r.denom 1 * r.delta ∧ r.denom 1 * r.delta ≠ 0 := by
  have odd : g%2=1 := by
    have h := r.odd_denom hk n
    obtain ⟨a,e⟩ := d
    rw [e,Int.mul_emod] at h
    by_cases z : g%2=0
    · simp [z] at h
    · omega
  have p : r.denom 1 ≠ 0 := by have h : r.denom 1%2=1 := r.odd_denom hk 0; omega
  refine ⟨cancel odd (n*r.P) ?_, Int.mul_ne_zero p (r.unit_step hk).ne⟩
  rw [← defect]
  exact Int.dvd_sub (Int.dvd_trans c (Int.dvd_mul_left ..))
    (Int.dvd_trans d (Int.dvd_mul_left ..))

end Pair

theorem required (hk : 5≤k) (h : Avoids k x) :
    ∃ p, Avoids k (target k p x) ∧ Nonempty (Pair k (target k p x)) := by
  obtain ⟨p,a,f⟩ := SmallMachineTwoLoops.fork hk h
  exact ⟨p,a,of_fork f⟩

end SmallMachineLoopCode
