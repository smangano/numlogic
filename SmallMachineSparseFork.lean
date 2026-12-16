import SmallMachineTwoLoops

/-!
# The finite survivors of the simultaneous low-count test

The C++ enumeration and Python replay supply a list. Lean checks that
every listed starting point admits both first moves but has no passing
continuation of four moves, and deduces absence of either return.
Completeness of the list is a separate computational statement.
-/
namespace SmallMachineSparseFork
open SmallMachineSingle SmallMachineReturnWord SmallMachineTwoLoops

variable {k x n : Nat} {w : List Bool}

/-- Maximum survival, with a test at both ends. -/
def live (k : Nat) : Nat → Nat → Bool
  | 0,x => survives k x
  | n+1,x => survives k x && (live k n (A k x) || live k n (B k x))

theorem necessary (p : passes k w x=true) (l : n≤w.length) :
    live k n x=true := by
  induction n generalizing x w with
  | zero =>
    cases w with
    | nil => exact p
    | cons b w => exact (Bool.and_eq_true _ _ |>.mp p).1
  | succ n ih =>
    cases w with
    | nil => simp at l
    | cons b w =>
      rw [passes,Bool.and_eq_true] at p
      rw [live,p.1,Bool.true_and,Bool.or_eq_true]
      cases b
      · exact .inl (ih p.2 (by simpa using l))
      · exact .inr (ih p.2 (by simpa using l))

theorem indefinite (p : passes k w x=true) (ret : target k w x=x)
    (ne : 0<w.length) (n : Nat) : live k n x=true := by
  have paths (m : Nat) : ∃ v, passes k v x=true ∧ m≤v.length := by
    induction m with
    | zero => exact ⟨w,p,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨v,h,l⟩ := ih
      refine ⟨w++v,?_,by rw [List.length_append]; omega⟩
      rw [SmallMachineReturnWord.append,p,ret,h]; rfl
  obtain ⟨v,h,l⟩ := paths n
  exact necessary h l

def starts : List (Nat × Nat) :=
  [(58,7924372100049070),
   (58,66147600892371246),
   (58,71887819079840198),
   (58,87351475332861286),
   (58,94380418386512838),
   (58,261498404681839046),
   (58,273079719208697646),
   (59,33650829377094086),
   (59,104701474372855238),
   (59,203370527226839191),
   (59,227054075558759575),
   (60,194769164899317094),
   (60,258967359326218310),
   (60,361140845211627366),
   (60,366763309377326950),
   (62,1255172261077131566),
   (62,1513836860052709678),
   (62,4408578548473678790),
   (64,1241931920374312806),
   (64,4720790732161050414),
   (65,9981090825376010390),
   (65,15624859657598371207),
   (72,580968408671183345966)]

def check (p : Nat × Nat) : Bool :=
  let k := p.1
  let x := p.2
  passes k [false] x && passes k [true] x && !live k 4 x

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem table : starts.all check = true := by decide +kernel

theorem no_loop (mem : (k,x) ∈ starts) (p : passes k w x = true)
    (l : 0<w.length) : target k w x ≠ x := by
  intro eq
  have f := List.all_eq_true.mp table (k,x) mem
  simp [check,indefinite p eq l 4] at f

theorem excluded (mem : (k,x) ∈ starts) : ¬ Fork k x := by
  intro f
  obtain ⟨w,r,p⟩ := f.2 false
  exact no_loop mem p (by simp) r

end SmallMachineSparseFork
