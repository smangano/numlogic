import LevelTwoPath
import LevelTwoInput
import LevelTwoBounds

/-!
# A state-only cap for every fixed pair of windows

The reader budget determines a common failing tick before either
window length is specified. The seed may depend on the windows.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open SmallMachineU.EnvelopeLower SmallMachineRank.Heads CollatzDescent

/-- Only one word needs to be all ones. The other need only end in
Q ones in reading order, even for much larger high windows. -/
theorem reject_mixed {Q k b u v a e : ℕ} {R : Rank} (hq : 0 < Q) (hk : 0 < k)
    (budget : R.states ≤ Q) (uses : EndsOnly k (fun _ => b) R)
    (long : 2*Q^2 ≤ a) (room : b+k ≤ a) (gain : 0 < e) (div : Nat.lcmUpto Q ∣ e)
    (hu : 0 < u) (hv : 0 < v) (wu : width u = a) (wv : width v = a+e)
    (mixed : Mixed b Q (bits u) (bits v)) : ¬ R.cmp u v := by
  intro hit
  obtain ⟨⟨D,ok⟩,_,_⟩ := R.ok
  obtain ⟨w,t,done,path⟩ := (ok u v hu hv).mp hit
  have large : Q ≤ e := Nat.le_of_dvd gain (dvd_trans (divides_lcm hq le_rfl) div)
  obtain ⟨X,Y,r,ext,lx,lt,dy,rx,ry⟩ := expose_ends path budget
    (by rwa [bits_length,wu] : b+k ≤ (bits u).length) mixed
    (by rw [bits_length,bits_length,wu,wv]; omega) (Nat.lcmUpto_pos Q)
    (by rwa [bits_length,bits_length,wu,wv,Nat.add_sub_cancel_left])
  rw [bits_length,wu] at lx
  obtain ⟨x,hx,bx,wx,sx⟩ := rim_number hk rx
  obtain ⟨y,hy,by',wy,sy⟩ := rim_number hk ry
  have accept : R.cmp x y := (ok x y hx hy).mpr ⟨r,t,done,by rw [bx,by']; exact ext⟩
  apply reject_ends (a := X.length) (e := Y.length-X.length) budget uses (long.trans lx)
    (by omega) dy hx hy wx (by omega) sx _ accept
  rwa [Nat.add_sub_of_le lt.le]

/-- Convert a framed orbit into an actual miss without changing the time. -/
theorem framed_miss {Q k b B s e x a : ℕ} (hq : 0 < Q) (hk : 0 < k)
    (he : 0 < e) (div : Nat.lcmUpto Q ∣ e) (large : B+2*Q^2+b+k ≤ a)
    (above : ∀ i ≤ s, B+2*Q^2+b+k < iterate x i)
    (frame : (Framed a Q b x ∧ Framed (a+e) k b (iterate x s)) ∨
             (Framed a k b x ∧ Framed (a+e) Q b (iterate x s))) :
    (∀ i ≤ s, B < iterate x i) ∧ width (iterate x s) = width x + e ∧
      ∀ R : Rank, R.states ≤ Q → EndsOnly k (fun _ => b) R → ¬R.cmp x (iterate x s) := by
  obtain ⟨hx,hy,wx,wy,u,v,hu,hv,wu,wv,sx,sy,mixed⟩ := mixed_inputs hq hk frame
  refine ⟨fun i h => Nat.lt_of_le_of_lt (by omega) (above i h),by omega,?_⟩
  intro R budget uses hit
  have cmp := uses x _ u v hx hy hu hv (by omega) sx sy hit
  exact reject_mixed hq hk budget uses (by omega) (by omega) he div hu hv wu wv mixed cmp

/-- The same depth works for arbitrarily large fixed high AND low windows. -/
theorem uniform_miss (Q : ℕ) (hq : 0 < Q) :
    ∃ s e : ℕ, 0 < s ∧ s ≤ endLimit Q Q ∧ 0 < e ∧ Nat.lcmUpto Q ∣ e ∧
      ∀ k b B : ℕ, 0 < k → ∃ x : ℕ, (∀ i ≤ s, B < iterate x i) ∧
        width (iterate x s) = width x + e ∧
        ∀ R : Rank, R.states ≤ Q → EndsOnly k (fun _ => b) R → ¬R.cmp x (iterate x s) := by
  obtain ⟨s,e,hs,cap,he,div,each⟩ := either_orbit Q _ hq (Nat.lcmUpto_pos Q)
  refine ⟨s,e,hs,cap,he,div,?_⟩
  intro k b B hk
  obtain ⟨x,a,large,above,frame⟩ := each k b (B+2*Q^2+b+k) hk
  exact ⟨x,framed_miss hq hk he div large above frame⟩

end SmallMachineRank.Depth
