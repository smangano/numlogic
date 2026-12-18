import UWindowRun
import HeadReject

/-!
# End windows fail on U

Every bounded collection of end-window rankings misses the same
positive-length segment of a converging U orbit. The segment can be
chosen entirely above any prescribed cutoff.
-/

namespace SmallMachineRank.Depth.UWindow
open SmallMachineRegular (width width_pos)
open SmallMachineU SmallMachineU.EnvelopeLower

/-- Fill every position below T with ones. Keep the observations of x. -/
private theorem substitute {k a x : ℕ} {T : List Bool} {low : ℕ → ℕ}
    (wx : width x = a+k) (top : high k x = T) (last : T.getLast? = some true)
    (room : low (width x) ≤ a)
    (lo : (bits x).take (low (width x)) = List.replicate (low (width x)) true) :
    ∃ y, 0 < y ∧ bits y = List.replicate a true ++ T ∧ SameEnds k low x y := by
  have len : T.length = k := top ▸ high_length (by omega : k ≤ width x)
  obtain ⟨y,pos,spell⟩ := of_bits (List.replicate a true ++ T) (by
    rw [List.getLast?_append, last]; rfl)
  have w : width y = width x := by
    rw [← bits_length, spell, List.length_append, List.length_replicate, len, wx]
  refine ⟨y,pos,spell,w.symm,?_,?_⟩
  · rw [w,lo,spell,List.take_append_of_le_length (by simpa using room),
      List.take_replicate,min_eq_left room]
  · rw [spell,w,show width x - k = a by omega,List.drop_left' (by simp)]
    simpa only [high,wx,Nat.add_sub_cancel] using top

/-- A shared top window need not consist of ones. -/
theorem reject_pair {x y Q k e : ℕ} {low : ℕ → ℕ} {R : Rank}
    (budget : R.states ≤ Q) (uses : EndsOnly k low R)
    (hk : 0 < k) (long : 2*Q^2+k ≤ width x)
    (he : 0 < e) (div : Nat.lcmUpto Q ∣ e) (gain : width y = width x+e)
    (same : high k x = high k y)
    (roomX : low (width x) + k ≤ width x) (roomY : low (width y) + k ≤ width y)
    (loX : (bits x).take (low (width x)) = List.replicate (low (width x)) true)
    (loY : (bits y).take (low (width y)) = List.replicate (low (width y)) true) :
    ¬ R.cmp x y := by
  let a := width x - k
  have wx : width x = a+k := by dsimp [a]; omega
  have last := high_last (x := y) hk (by omega)
  obtain ⟨u,pu,bu,su⟩ := substitute wx same last (by omega) loX
  obtain ⟨v,pv,bv,sv⟩ := substitute (by omega : width y = a+e+k) rfl last (by omega) loY
  intro hit
  have cmp := uses x y u v (width_pos.mp (by omega)) (width_pos.mp (by omega))
    pu pv (by omega) su sv hit
  obtain ⟨⟨D,ok⟩,wf,tr⟩ := R.ok
  have sq := Nat.pow_le_pow_left budget 2
  exact Tail.rejects_initial D ok wf tr (by omega : 2*R.states^2 ≤ a) he
    (fun d hd hq => dvd_trans (divides_lcm hd (hq.trans budget)) div) pu pv bu bv last cmp

/-- An upper bound for the delay with a specified high window. -/
def horizon (Q k : ℕ) := 2^k * Nat.lcmUpto Q

/-- A bottom window may even grow with the width. The missing band between
the two windows only needs to be at least twice the horizon. -/
theorem window_miss (Q k B : ℕ) (hk : 0 < k) (low : ℕ → ℕ)
    (room : Leaves low (k + 2*horizon Q k)) :
    ∃ x e : ℕ, 0 < e ∧ e ≤ horizon Q k ∧ Nat.lcmUpto Q ∣ e ∧
      (∀ t ≤ e, B < orbit x t) ∧ width (orbit x e) = width x + e ∧
      ∀ R : Rank, R.states ≤ Q → EndsOnly k low R → ¬R.cmp x (orbit x e) := by
  obtain ⟨n₀,le⟩ := room
  let n := n₀ + width B + 1 + 2*Q^2 + k + horizon Q k
  have mn : n₀ ≤ n := by dsimp [n]; omega
  have len : k + 2^k * Nat.lcmUpto Q ≤ n := by dsimp [n,horizon]; omega
  obtain ⟨x,e,he,cap,div,large,rise,same,lx,ly⟩ :=
    segment k n (Nat.lcmUpto Q) low (Nat.lcmUpto_pos _) len
      (fun w hw => le w (mn.trans hw))
  have gain := rise e le_rfl
  refine ⟨x,e,he,cap,div,?_,gain,?_⟩
  · intro t ht
    have gt : width B < width (orbit x t) := by
      rw [rise t ht]
      dsimp [n] at large
      omega
    exact Nat.lt_of_not_ge fun h => gt.not_ge (width_mono h)
  · intro R budget uses
    have left := le (width x) (mn.trans large)
    have right := le (width (orbit x e)) (by omega)
    exact reject_pair budget uses hk (by dsimp [n] at large; omega) he div gain same
      (by omega) (by omega) lx ly

/-- All readers in the budget that use *some* fixed end windows fail
together. The witness orbit stays above any requested cutoff. -/
theorem budget_miss (Q : ℕ) :
    ∃ D : ℕ, ∀ B : ℕ, ∃ x e : ℕ, 0 < e ∧ e ≤ D ∧
      (∀ t ≤ e, B < orbit x t) ∧ width (orbit x e) = width x + e ∧
      ∀ R : Rank, R.states ≤ Q → SeesEnds R → ¬R.cmp x (orbit x e) := by
  obtain ⟨m,hm,common⟩ := finite_windows Q
  refine ⟨horizon Q m,?_⟩
  intro B
  obtain ⟨x,e,he,cap,_,above,gain,miss⟩ :=
    window_miss Q m B hm (fun _ => m) ⟨m+(m+2*horizon Q m),fun _ le => le⟩
  exact ⟨x,e,he,cap,above,gain,fun R ok uses => miss R ok (common R ok uses)⟩

/-- A finite family may assign a different comparison to every pair.
Nevertheless a single pair above 1 defeats every member. -/
theorem family_miss (rs : List Rank) (ends : ∀ R ∈ rs, SeesEnds R) :
    ∃ x e : ℕ, 0 < e ∧ (∀ t ≤ e, 1 < orbit x t) ∧ x ≠ orbit x e ∧
      ∀ R ∈ rs, ¬R.cmp x (orbit x e) := by
  obtain ⟨_,all⟩ := budget_miss (cost rs)
  obtain ⟨x,e,he,_,stay,gain,miss⟩ := all 1
  refine ⟨x,e,he,stay,?_,fun R mem => miss R (total_per (rs := rs) le_rfl R mem) (ends R mem)⟩
  intro eq
  have := congrArg width eq
  omega

end SmallMachineRank.Depth.UWindow
