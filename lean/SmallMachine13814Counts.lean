import SmallMachine13814Cycles

/-!
# Enumerating each six-cycle once

Use the phase congruent to 29 modulo 32 as the first coordinate.
The two short endings give width 6+5k and the long one gives 9+5k.
-/

namespace SmallMachine13814.Columns
open SmallMachineRegular (width)

def tails (wide : Bool) : Nat → List Row
  | 0 => if wide then [long] else [shortA,shortB]
  | k+1 => (tails wide k).map extendL ++ (tails wide k).map extendR

def enumerate (wide : Bool) (k : Nat) : List Row := (tails wide k).map cycle

theorem count (wide : Bool) (k : Nat) :
    (enumerate wide k).length = (if wide then 1 else 2) * 2^k := by
  simp only [enumerate, List.length_map]
  induction k with
  | zero => cases wide <;> rfl
  | succ k ih =>
    rw [tails, List.length_append, List.length_map, List.length_map, ih,
        Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]

private theorem map_nodup (f : Row → Row) (inj : Function.Injective f)
    {xs : List Row} (h : xs.Nodup) : (xs.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun ne eq => ne (inj eq)) h

private theorem join_inj (v : Row) : Function.Injective (join 32 v) := by
  rintro ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩ eq
  simp only [join, Six.mk.injEq] at eq ⊢
  omega

private theorem rot_inj : Function.Injective (Six.rot (α := Nat)) := by
  intro x y h
  exact congrArg (fun z : Row => z.rot.rot.rot.rot.rot) h

theorem no_duplicates (wide : Bool) (k : Nat) : (enumerate wide k).Nodup := by
  apply map_nodup cycle (join_inj _)
  induction k with
  | zero => cases wide <;> decide +kernel
  | succ k ih =>
    rw [tails, List.nodup_append]
    refine ⟨map_nodup _ (fun _ _ h => rot_inj (rot_inj (join_inj _ h))) ih,
      map_nodup _ (fun _ _ h => rot_inj (rot_inj (rot_inj (join_inj _ h)))) ih, ?_⟩
    intro a ha b hb e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    have := congrArg Six.a e
    simp only [extendL, extendR, join, left, right, Six.rot] at this
    omega

private theorem listed {y : Row} (t : Tail y) : ∃ b k, y ∈ tails b k := by
  induction t with
  | a => exact ⟨false,0,by simp [tails]⟩
  | b => exact ⟨false,0,by simp [tails]⟩
  | c => exact ⟨true,0,by simp [tails]⟩
  | l _ ih =>
    obtain ⟨b,k,h⟩ := ih
    exact ⟨b,k+1,List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)⟩
  | r _ ih =>
    obtain ⟨b,k,h⟩ := ih
    exact ⟨b,k+1,List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)⟩

private theorem listed_width {y : Row} {b : Bool} {k : Nat} (h : y ∈ tails b k) :
    Tail y ∧ width (peak y) = (if b then 4 else 1) + 5*k := by
  induction k generalizing y with
  | zero =>
    cases b <;> simp [tails] at h
    · rcases h with rfl|rfl
      · exact ⟨.a,by decide +kernel⟩
      · exact ⟨.b,by decide +kernel⟩
    · subst y
      exact ⟨.c,by decide +kernel⟩
  | succ k ih =>
    rw [tails, List.mem_append] at h
    rcases h with l|r
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp l
      obtain ⟨t,w⟩ := ih hx
      exact ⟨.l t, by rw [plusL (by split at w <;> omega),w]; omega⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp r
      obtain ⟨t,w⟩ := ih hx
      exact ⟨.r t, by rw [plusR (by split at w <;> omega),w]; omega⟩

/-- The six distinct low residues fix a unique orientation. -/
theorem canonical {v y : Row} (r : Rotation v (cycle y)) :
    v.a % 32 = 29 ↔ v = cycle y := by
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [cycle, base, join, Six.rot] <;> omega

private theorem at_width {y : Row} {b : Bool} {k : Nat} (h : y ∈ tails b k) :
    width (peak (cycle y)) = (if b then 9 else 6) + 5*k := by
  have w := (listed_width h).2
  rw [cycle, grow _ _ (by decide +kernel) (by split at w <;> omega), w]
  cases b <;> simp <;> omega

/-- At either width the executable list contains precisely the rows of
least period six in canonical orientation. Together with no_duplicates
and count this counts cycles, rather than their individual phases. -/
theorem enumeration_iff (v : Row) (b : Bool) (k : Nat) :
    v ∈ enumerate b k ↔ v = phases v.a ∧ LeastSix v.a ∧ v.a % 32 = 29 ∧
      maxWidth v.a = (if b then 9 else 6) + 5*k := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have t := (listed_width hy).1
    have e := (realized (v := cycle y) t (.inl rfl)).1
    refine ⟨e,(least_six_iff _).mpr ⟨y,t,.inl rfl⟩,
      (canonical (y := y) (.inl rfl)).mpr rfl, ?_⟩
    rw [maxWidth, ← e, at_width hy]
  · rintro ⟨e,least,low,w⟩
    obtain ⟨y,t,m⟩ := (least_six_iff v.a).mp least
    obtain ⟨z,r,hz⟩ := (member_iff ..).mp m
    have eq : v = z := e.trans (by rw [hz]; exact (realized t r).1.symm)
    have hv : v = cycle y := eq.trans ((canonical r).mp (hz ▸ low))
    obtain ⟨c,j,hj⟩ := listed t
    rw [maxWidth, ← e, hv, at_width hj] at w
    have : c = b ∧ j = k := by cases b <;> cases c <;> simp at w ⊢ <;> omega
    obtain ⟨rfl,rfl⟩ := this
    exact List.mem_map.mpr ⟨y,hj,hv.symm⟩

/-- Cover every phase of the specified width class, including those
whose own binary expansion is shorter than the maximum. -/
theorem covers (x : Nat) (b : Bool) (k : Nat) :
    (∃ v ∈ enumerate b k, Member x v) ↔
      LeastSix x ∧ maxWidth x = (if b then 9 else 6) + 5*k := by
  constructor
  · rintro ⟨v,h,m⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have t := (listed_width hy).1
    obtain ⟨w,r,hx⟩ := (member_iff ..).mp m
    refine ⟨(least_six_iff _).mpr ⟨y,t,m⟩, ?_⟩
    rw [hx, maxWidth, ← (realized t r).1, same_peak r, at_width hy]
  · rintro ⟨h,u⟩
    obtain ⟨y,t,m⟩ := (least_six_iff x).mp h
    obtain ⟨w,r,hx⟩ := (member_iff ..).mp m
    rw [hx, maxWidth, ← (realized t r).1, same_peak r] at u
    have e := (realized (v := cycle y) t (.inl rfl)).1
    refine ⟨cycle y,(enumeration_iff ..).mpr ⟨e,(least_six_iff _).mpr ⟨y,t,.inl rfl⟩,
      (canonical (y := y) (.inl rfl)).mpr rfl, ?_⟩,m⟩
    rwa [maxWidth, ← e]

end SmallMachine13814.Columns
