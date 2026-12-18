import SmallMachineUMersenne
import SmallMachineUFront

/-!
# The width limit on finite-state envelopes

The name track is arbitrary and the integer track is canonical, low bit
first. A missing symbol is distinct from zero. Pumping one track while
the other has ended gives both inequalities in the proof of the width
limit. The bound uses no hypothesis on how a covering name was found.
-/

namespace SmallMachineU.EnvelopeLower
open SmallMachineRegular

def bits (x : Nat) := List.ofFn (fun i : Fin (width x) => x.testBit i)

theorem bits_length (x : Nat) : (bits x).length = width x := List.length_ofFn

theorem bits_last {x : Nat} (hx : 0 < x) : (bits x).getLast? = some true := by
  have w := width_pos.mpr hx
  rw [List.getLast?_eq_getElem?, bits_length, List.getElem?_eq_getElem
    (by rw [bits_length]; omega)]
  simp only [bits,List.getElem_ofFn]
  exact congrArg some (top x (width x - 1) (by omega)).1

theorem of_bits (l : List Bool) (h : l.getLast? = some true) :
    ∃ x : Nat, 0 < x ∧ bits x = l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    cases hl : l.getLast? with
    | none =>
      have := List.getLast?_eq_none_iff.mp hl
      subst l
      cases b
      · contradiction
      · exact ⟨1,by decide,by decide +kernel⟩
    | some c =>
      rw [List.getLast?_cons,hl] at h
      have hc : c = true := Option.some.inj h
      obtain ⟨x,hx,e⟩ := ih (by rw [hl,hc])
      let y := 2*x + b.toNat
      have div : y/2 = x := by cases b <;> simp [y] <;> omega
      have low : y.testBit 0 = b := by
        rw [Nat.testBit_zero]
        cases b <;> simp [y] <;> omega
      have hy : 0 < y := by unfold y; omega
      refine ⟨y,hy,?_⟩
      have hw : width y = width x + 1 := by rw [width,if_neg (by omega),div]
      unfold bits
      rw [hw,List.ofFn_succ]
      congr 1
      · rw [← e]
        unfold bits
        apply congrArg List.ofFn
        funext i
        change y.testBit i.val.succ = _
        rw [Nat.testBit_succ,div]

structure DFA (α : Type) (q : Nat) where
  init : Fin q
  step : Fin q → Option α → Option Bool → Fin q
  final : Fin q → Prop

variable {α : Type} {q : Nat}

def scan (D : DFA α q) (s : Fin q) : List α → List Bool → Fin q
  | [], ys => ys.foldl (fun u b => D.step u none (some b)) s
  | x::xs, [] => (x::xs).foldl (fun u a => D.step u (some a) none) s
  | x::xs, y::ys => scan D (D.step s (some x) (some y)) xs ys

def DFA.Accepts (D : DFA α q) (name : List α) (x : Nat) : Prop :=
  D.final (scan D D.init name (bits x))

variable (D : DFA α q)

theorem scan_append (s : Fin q) (u w : List α) (v z : List Bool)
    (eq : u.length = v.length) :
    scan D s (u ++ w) (v ++ z) = scan D (scan D s u v) w z := by
  induction u generalizing s v with
  | nil =>
    cases v
    · rfl
    · contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      simpa only [List.cons_append,scan] using
        ih (D.step s (some a) (some b)) v (by simpa using eq)

private theorem names (s : Fin q) (u : List α) :
    scan D s u [] = u.foldl (fun t a => D.step t (some a) none) s := by
  cases u <;> rfl

-- Elementary finite pigeonhole argument as in SmallMachineDecision.
private theorem collision (n : Nat) (f : Nat → Nat) (bound : ∀ i, f i < n) :
    ∃ a b : Nat, a < b ∧ b ≤ n ∧ f a = f b := by
  induction n generalizing f with
  | zero => have := bound 0; omega
  | succ n ih =>
    by_cases found : ∃ i, i < n+1 ∧ f i = f (n+1)
    · obtain ⟨i,hi,e⟩ := found
      exact ⟨i,n+1,hi,by omega,e⟩
    have avoid (i) (hi : i ≤ n) : f i ≠ f (n+1) :=
      fun e => found ⟨i,by omega,e⟩
    let g := fun i => if f i < f (n+1) then f i else f i - 1
    have bd (i) : g (min i n) < n := by
      have := avoid (min i n) (by omega)
      have := bound (min i n)
      have := bound (n+1)
      unfold g
      split <;> omega
    obtain ⟨a,b,lt,le,e⟩ := ih _ bd
    refine ⟨a,b,lt,by omega,?_⟩
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left le] at e
    have := avoid a (by omega)
    have := avoid b le
    unfold g at e
    split at e <;> split at e <;> omega

/-- Repeat a loop once, or delete it. The longer word has the same
last symbol, even if the loop reaches the end of the word. -/
private theorem pump {β : Type} (s : Fin q) (step : Fin q → β → Fin q)
    (l : List β) (long : q ≤ l.length) :
    (∃ u : List β, u.length < l.length ∧ u.foldl step s = l.foldl step s) ∧
    (∃ v : List β, l.length < v.length ∧ v.foldl step s = l.foldl step s ∧
      v.getLast? = l.getLast?) := by
  obtain ⟨i,j,hij,hj,same⟩ := collision q
    (fun t => ((l.take t).foldl step s).val) (fun _ => Fin.isLt _)
  have eq : (l.take i).foldl step s = (l.take j).foldl step s := Fin.ext same
  constructor
  · refine ⟨l.take i ++ l.drop j,?_,?_⟩
    · rw [List.length_append,List.length_take,List.length_drop]; omega
    rw [List.foldl_append,eq,← List.foldl_append,List.take_append_drop]
  · refine ⟨l.take j ++ l.drop i,?_,?_,?_⟩
    · rw [List.length_append,List.length_take,List.length_drop]; omega
    · rw [List.foldl_append,← eq,← List.foldl_append,List.take_append_drop]
    rw [List.getLast?_append,List.getLast?_drop,if_neg (by omega)]
    cases h : l.getLast?
    · have := List.getLast?_eq_none_iff.mp h
      subst l; simp at long; omega
    · rfl

/-- A long name can be shortened without changing the accepted integer. -/
theorem short_name (x : Nat) (name : List α) (acc : D.Accepts name x) :
    ∃ w, D.Accepts w x ∧ w.length < width x + q := by
  suffices h : ∀ n, ∀ u : List α, u.length = n → D.Accepts u x →
      ∃ w, D.Accepts w x ∧ w.length < width x + q from h _ name rfl acc
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hn hu
    by_cases small : u.length < width x + q
    · exact ⟨u,hu,small⟩
    let s := scan D D.init (u.take (width x)) (bits x)
    obtain ⟨v,hv,eq⟩ := (pump s (fun t a => D.step t (some a) none)
      (u.drop (width x)) (by rw [List.length_drop]; omega)).1
    have cut (w : List α) : scan D D.init (u.take (width x) ++ w) (bits x) =
        w.foldl (fun t a => D.step t (some a) none) s := by
      have := scan_append D D.init (u.take (width x)) w (bits x) []
        (by rw [List.length_take,bits_length]; omega)
      rw [List.append_nil,names] at this
      exact this
    refine ih _ ?_ (u.take (width x) ++ v) rfl ?_
    · rw [List.length_drop] at hv
      rw [List.length_append,List.length_take]; omega
    unfold DFA.Accepts
    rw [cut,eq,← cut,List.take_append_drop]
    exact hu

/-- Pumping the integer track preserves the final one. -/
theorem longer_word (w : List α) (x : Nat) (acc : D.Accepts w x)
    (long : w.length + q ≤ width x) :
    ∃ y, D.Accepts w y ∧ width x < width y := by
  have hq := D.init.isLt
  have hx : 0 < x := width_pos.mp (by omega)
  let v := bits x
  have len : v.length = width x := bits_length _
  let s := scan D D.init w (v.take w.length)
  obtain ⟨u,hu,eq,last⟩ := (pump s (fun t b => D.step t none (some b))
    (v.drop w.length) (by rw [List.length_drop]; omega)).2
  have cut (z : List Bool) : scan D D.init w (v.take w.length ++ z) =
      z.foldl (fun t b => D.step t none (some b)) s := by
    have := scan_append D D.init w [] (v.take w.length) z
      (by rw [List.length_take]; omega)
    rw [List.append_nil] at this
    exact this
  obtain ⟨y,_,bitsy⟩ := of_bits (v.take w.length ++ u) (by
    rw [List.getLast?_append,last,List.getLast?_drop,if_neg (by omega)]
    have : v.getLast? = some true := bits_last hx
    rw [this]; rfl)
  refine ⟨y,?_,?_⟩
  · unfold DFA.Accepts
    rw [bitsy,cut,eq,← cut,List.take_append_drop]
    exact acc
  rw [List.length_drop] at hu
  rw [← bits_length y,bitsy,List.length_append,List.length_take]
  omega

/-- Finite fibers are equivalently fibers of bounded bit length. -/
def DFA.Bounded : Prop :=
  ∀ w, ∃ b, ∀ y, D.Accepts w y → width y ≤ b

/-- Every word in a finite fiber stops less than q columns after the name. -/
theorem fiber_bound (finite : D.Bounded) (w : List α) (x : Nat)
    (acc : D.Accepts w x) : width x < w.length + q := by
  apply Nat.lt_of_not_ge
  intro long
  have arbitrarily (i : Nat) :
      ∃ y, D.Accepts w y ∧ width x + i ≤ width y := by
    induction i with
    | zero => exact ⟨x,acc,Nat.le_refl _⟩
    | succ i ih =>
      obtain ⟨y,hy,wy⟩ := ih
      obtain ⟨z,hz,wz⟩ := longer_word D w y hy (by omega)
      exact ⟨z,hz,by omega⟩
  obtain ⟨b,hb⟩ := finite w
  obtain ⟨y,hy,wy⟩ := arbitrarily (b+1)
  have := hb y hy
  omega

/-- Generic bound. The orbit may belong to any transition system as
long as membership in each named set persists along the trajectory. -/
theorem width_limit (finite : D.Bounded) (path : Nat → Nat)
    (closed : ∀ w i, D.Accepts w (path i) → D.Accepts w (path (i+1)))
    (start : ∃ w, D.Accepts w (path 0)) (t : Nat) :
    width (path t) + 2 ≤ width (path 0) + 2*q := by
  obtain ⟨w,hw⟩ := start
  obtain ⟨u,hu,le⟩ := short_name D _ w hw
  have inside (i : Nat) : D.Accepts u (path i) := by
    induction i with
    | zero => exact hu
    | succ i ih => exact closed u i ih
  have := fiber_bound D finite _ _ (inside t)
  omega

/-- Along a Mersenne orbit, finite-state confinement cannot start
more than 2q−2 ticks before exhaustion of the n input bits. -/
theorem delayed_cost (finite : D.Bounded)
    (closed : ∀ w x, D.Accepts w x → D.Accepts w (U x)) (n t : Nat)
    (start : ∃ w, D.Accepts w (orbit (2^n-1) t)) : n + 2 ≤ t + 2*q := by
  by_cases late : n ≤ t
  · have := D.init.isLt
    omega
  have h := width_limit D finite (orbit (orbit (2^n-1) t))
    (fun w i => closed w (orbit (orbit (2^n-1) t) i)) start (n-t)
  rw [← orbit_add,show t+(n-t) = n by omega,mersenne_width,orbit] at h
  have gain (i : Nat) (hi : i ≤ n) : width (orbit (2^n-1) i) = n+i := by
    induction i with
    | zero => exact mersenne_width_input n
    | succ i ih =>
      rw [orbit,width_odd (mersenne_odd n i (by omega)),ih (by omega),Nat.add_assoc]
  have := gain t (by omega)
  omega

/-- Sampling every r ticks cannot hide the excursion. Use a seed
of width exactly r*m so the peak is sampled too. -/
theorem sampled_cost (finite : D.Bounded) (r m : Nat)
    (closed : ∀ w x, D.Accepts w x → D.Accepts w (orbit x r))
    (start : ∃ w, D.Accepts w (2^(r*m)-1)) : r*m + 2 ≤ 2*q := by
  let x := 2^(r*m)-1
  have step (w : List α) (i : Nat) (h : D.Accepts w (orbit x (r*i))) :
      D.Accepts w (orbit x (r*(i+1))) := by
    rw [Nat.mul_succ,orbit_add]
    exact closed w _ h
  have peak := width_limit D finite (fun i => orbit x (r*i)) step
    (by simpa [orbit,x] using start) m
  change width (orbit (2^(r*m)-1) (r*m)) + 2 ≤ width (orbit (2^(r*m)-1) (r*0)) + 2*q at peak
  rw [mersenne_width,Nat.mul_zero,orbit,mersenne_width_input] at peak
  omega

/-- Even one Mersenne seed of width n needs at least (n+2)/2 states. -/
theorem mersenne_cost (finite : D.Bounded)
    (closed : ∀ w x, D.Accepts w x → D.Accepts w (U x)) (n : Nat)
    (start : ∃ w, D.Accepts w (2^n-1)) : n + 2 ≤ 2*q := by
  simpa only [Nat.zero_add] using delayed_cost D finite closed n 0 start

/-- A finite-state family of finite forward-closed sets cannot cover
every positive input from time zero, even with arbitrary names. -/
theorem impossible (finite : D.Bounded)
    (closed : ∀ w x, D.Accepts w x → D.Accepts w (U x))
    (cover : ∀ x, 0 < x → ∃ w, D.Accepts w x) : False := by
  have := D.init.isLt
  have pos : 0 < 2^(2*q-1)-1 := width_pos.mp (by rw [mersenne_width_input]; omega)
  have h := mersenne_cost D finite closed (2*q-1) (cover _ pos)
  omega

end SmallMachineU.EnvelopeLower
