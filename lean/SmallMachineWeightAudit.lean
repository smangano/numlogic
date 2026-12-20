import SmallMachineWidthAudit

/-!
# Counterexamples to weighted word costs on the open representatives

For each tested delay and gap, add inequalities on a short list of seeds.
Both endpoint multisets match. Every complete window on the earlier side
can be matched with the same window on the later side, with at least one
left over. Positive window prices make nonincrease impossible. Repeated
seeds encode multiplicities. Only the checked lists matter for soundness.

This audits the inequality behind SmallMachineCost.Valid.drop. It leaves
larger delays, gaps, thresholds and windows open.
-/

namespace SmallMachineWeightAudit
open SmallMachineSlow SmallMachineRegular SmallMachinePump SmallMachineFamilies

/-- Read all complete h-bit windows, starting at the low end. Bits within
each index retain their usual place value. -/
def windows (h x : Nat) : List Nat :=
  (List.range (width x + 1 - h)).map fun i => x / 2^i % 2^h

def first (h x : Nat) := x % 2^h
def last (h x : Nat) := x / 2^(width x - h)

def total (price : Nat → Int) (xs : List Nat) := (xs.map price).sum

/-- A positive charge per complete window, with arbitrary signed charges
for the low and high windows separately. The price of every word shorter
than h is unrestricted. The low charge can account for zero padding or a
sentinel in the first h-1 steps of a scan. -/
def WindowScore (h : Nat) (p : Nat → Int) : Prop :=
  ∃ a b d : Nat → Int, (∀ i, 0 < a i) ∧
    ∀ x, h ≤ width x →
      p x = total a (windows h x) + b (first h x) + d (last h x)

private theorem perm_total (price : Nat → Int) {xs ys : List Nat} (hp : xs.Perm ys) :
    total price xs = total price ys := by
  unfold total
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Removing one matching occurrence at a time must leave a nonempty list. -/
private def surplus : List Nat → List Nat → Bool
  | [], ys => !ys.isEmpty
  | x :: xs, ys => ys.contains x && surplus xs (ys.erase x)

private theorem strict_total {a : Nat → Int} (ha : ∀ i, 0 < a i)
    {xs ys : List Nat} (hs : surplus xs ys) : total a xs < total a ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have nn : 0 ≤ total a ys := by
        clear hs
        induction ys with
        | nil => exact Int.le_refl _
        | cons z zs ih =>
          change 0 ≤ a z + total a zs
          have := ha z
          omega
      change 0 < a y + total a ys
      have := ha y
      omega
  | cons x xs ih =>
    simp only [surplus, Bool.and_eq_true, List.contains_iff_mem] at hs
    rw [perm_total a (List.perm_cons_erase hs.1)]
    change a x + total a xs < a x + total a (ys.erase x)
    exact Int.add_lt_add_left (ih hs.2) _

private def Beats (h : Nat) (xs ys : List Nat) : Prop :=
  (∀ x ∈ xs, h ≤ width x) ∧ (∀ y ∈ ys, h ≤ width y) ∧
  (xs.map (first h)).Perm (ys.map (first h)) ∧
  (xs.map (last h)).Perm (ys.map (last h)) ∧
  surplus (xs.flatMap (windows h)) (ys.flatMap (windows h))

private instance (h : Nat) (xs ys : List Nat) : Decidable (Beats h xs ys) := by
  unfold Beats; infer_instance

private theorem Beats.strict {h : Nat} {xs ys : List Nat} {p : Nat → Int}
    (ok : Beats h xs ys) (hp : WindowScore h p) : total p xs < total p ys := by
  obtain ⟨a,b,d,ha,eq⟩ := hp
  obtain ⟨hx,hy,hb,hd,hs⟩ := ok
  have sum (zs : List Nat) (hz : ∀ z ∈ zs, h ≤ width z) :
      total p zs = total a (zs.flatMap (windows h)) +
        total b (zs.map (first h)) + total d (zs.map (last h)) := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      have rest := ih (fun w hw => hz w (List.mem_cons_of_mem _ hw))
      have head := eq z (hz z (by simp))
      unfold total at rest head ⊢
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      omega
  rw [sum xs hx, sum ys hy, perm_total b hb, perm_total d hd]
  have := strict_total ha hs
  omega

/-- The archive's cost comparison at a fixed delay j, gap k, cutoff 64.
Any smaller cutoff gives this property as well. -/
def Drops (c j k : Nat) (p : Nat → Int) : Prop :=
  ∀ x, 64 ≤ run c x j → p (run c x (j+k)) ≤ p (run c x j)

open SmallMachineBound SmallMachineWidthAudit

/-- Bounded cost restricts the orbit to a finite set, even if endpoint
charges can be negative and the short words have arbitrary costs. -/
theorem WindowScore.proper {h : Nat} {p : Nat → Int} (hp : WindowScore h p) (m : Nat) :
    ∃ b, ∀ x, (p x).toNat ≤ m → x ≤ b := by
  obtain ⟨a,l,r,ha,eq⟩ := hp
  obtain ⟨L,hL⟩ := finite_max (fun i => (l i).natAbs) (2^h)
  obtain ⟨R,hR⟩ := finite_max (fun i => (r i).natAbs) (2^h)
  have count (xs : List Nat) : (xs.length : Int) ≤ total a xs := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons i xs ih =>
      change (↑(xs.length+1) : Int) ≤ a i + total a xs
      have := ha i
      omega
  refine ⟨2^(m+L+R+h),fun x hx => ?_⟩
  apply Nat.le_trans (Nat.le_of_lt (fits x))
  apply Nat.pow_le_pow_right (by decide)
  by_cases long : h ≤ width x
  · have left := hL (first h x) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    have right := hR (last h x) (by
      unfold last
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
      rw [← Nat.pow_add, Nat.add_sub_of_le long]
      exact fits x)
    have n := count (windows h x)
    have len : (windows h x).length = width x + 1 - h := by simp [windows]
    rw [eq x long] at hx
    omega
  · omega

/-- Success would prove eventual repetition. Above 63 use the comparison.
Below it take the maximum after k ticks over just the 64 small values. -/
theorem Drops.cycles {c j k h : Nat} {p : Nat → Int} (drop : Drops c j k p)
    (hf : Flushes c) (hk : 0 < k) (hp : WindowScore h p) : Cycles c := by
  refine ⟨hf,fun x => repeat_of_bounded ?_⟩
  obtain ⟨u,hu⟩ := finite_max (fun i => (p (run c x i)).toNat) (j+k)
  obtain ⟨v,hv⟩ := finite_max (fun y => (p (run c y k)).toNat) 64
  obtain ⟨b,hb⟩ := hp.proper (max u v)
  refine ⟨b,fun i => hb _ ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : i < j+k
    · exact Nat.le_trans (hu i early) (Nat.le_max_left _ _)
    by_cases big : 64 ≤ run c x (i-k)
    · have step := drop (run c x (i-(j+k)))
      rw [← run_add, ← run_add, show i-(j+k)+(j+k) = i by omega,
        show i-(j+k)+j = i-k by omega] at step
      exact Nat.le_trans (Int.toNat_le_toNat (step big)) (ih (i-k) (by omega))
    · have step := hv (run c x (i-k)) (by omega)
      rw [← run_add,Nat.sub_add_cancel (by omega)] at step
      exact Nat.le_trans step (Nat.le_max_right _ _)

private def Wide (c j k x : Nat) : Prop :=
  64 ≤ run c x j ∧ (k = 4 → ∀ i ∈ [1,2,3], 64 ≤ run c x (j+i))

private instance (c j k x : Nat) : Decidable (Wide c j k x) := by
  unfold Wide; infer_instance

private theorem later {c j k p} (hp : Drops c j k p) {d : Nat} (hj : j ≤ d) :
    Drops c d k p := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  intro x
  rw [Nat.add_comm j u, Nat.add_assoc, run_add c x u, run_add c x u]
  exact hp _

private theorem chained {c j k p} (hp : Drops c j k p)
    {d t x : Nat} (hj : j ≤ d) (ht : t = k ∨ (t = 4 ∧ (k = 1 ∨ k = 2)))
    (hx : Wide c d t x) : p (run c x (d+t)) ≤ p (run c x d) := by
  rcases ht with rfl|⟨rfl,hk⟩
  · exact later hp hj x hx.1
  have zero := later hp hj x hx.1
  rcases hk with rfl|rfl
  · have one := later hp (d := d+1) (by omega) x (hx.2 rfl 1 (by simp))
    have two := later hp (d := d+2) (by omega) x (hx.2 rfl 2 (by simp))
    have three := later hp (d := d+3) (by omega) x (hx.2 rfl 3 (by simp))
    exact Int.le_trans three (Int.le_trans two (Int.le_trans one zero))
  · have two := later hp (d := d+2) (by omega) x (hx.2 rfl 2 (by simp))
    exact Int.le_trans two zero

private def Check (c d t h : Nat) (seeds : List Nat) : Prop :=
  (∀ x ∈ seeds, Wide c d t x) ∧
  Beats h (seeds.map fun x => run c x d) (seeds.map fun x => run c x (d+t))

private instance (c d t h : Nat) (seeds : List Nat) : Decidable (Check c d t h seeds) := by
  unfold Check; infer_instance

private theorem refute {c j k d t h seeds p} (ok : Check c d t h seeds)
    (hj : j ≤ d) (ht : t = k ∨ (t = 4 ∧ (k = 1 ∨ k = 2)))
    (hp : WindowScore h p) : ¬ Drops c j k p := by
  intro drop
  have le (xs : List Nat) (hs : ∀ x ∈ xs, Wide c d t x) :
      total p (xs.map fun x => run c x (d+t)) ≤ total p (xs.map fun x => run c x d) := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih =>
      have head := chained drop hj ht (hs x (by simp))
      have rest := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      unfold total at rest ⊢
      simp only [List.map_cons, List.sum_cons]
      omega
  exact (Int.not_lt_of_ge (le _ ok.1)) (ok.2.strict hp)

private structure Row where
  c : Nat
  delay : Nat
  maxWindow : Nat
  gap3 : List Nat
  gap4 : List Nat

/- For each code, delay, and gap, candidate seeds give columns of later
minus earlier counts for each first, last and complete window. Ask for a
nonnegative rational combination with zero first and last differences,
nonnegative window differences and positive total difference. Clearing
denominators yields seed multiplicities. Z3 assisted that search. The
kernel replays the lists at every window length up to maxWindow. -/
private def rows : List Row := [
  ⟨315,3,4,[70,80,97,130,177,178],[652]⟩,
  ⟨321,1,4,[82,89],[81]⟩,
  ⟨321,3,1,[128],[129]⟩,
  ⟨1494,3,4,[64,132,1900,2204,3908,3916],[909]⟩,
  ⟨1611,3,4,[240],[4112]⟩,
  ⟨9450,3,4,[47,71],[47]⟩,
  ⟨10134,3,4,[139,139,179,201,1075],[139,139,182,531,548,1174,3147]⟩,
  ⟨11286,3,4,[44,66,99,116,140,141,148,211],[141]⟩,
  ⟨13814,3,4,[18,106],[43,106,109]⟩,
  ⟨13815,3,4,[85],[45,85,145]⟩,
  ⟨13820,3,4,[6747],[27,105]⟩,
  ⟨14031,3,4,[5896,6081],[1361]⟩,
  ⟨14247,3,4,[777,4825],[132,153,529,600,900,1817,7300]⟩,
  ⟨14252,3,4,[15,23],[15]⟩,
  ⟨17169,1,4,[200],[100,392]⟩,
  ⟨17169,3,3,[272,389,524,789],[100,133,260,341]⟩,
  ⟨17262,3,4,[8],[1028]⟩,
  ⟨20358,3,4,[120],[15,19,19,47,85,85,99,104,104,104,128,207,207,235,235,235,255]⟩,
  ⟨23643,3,4,[70,218],[107,438,571,593]⟩,
  ⟨23649,3,4,[163],[26,47]⟩,
  ⟨25902,3,4,[8],[8]⟩,
  ⟨28350,3,4,[24],[24]⟩,
  ⟨28724,3,4,[148,437],[52,190,440,469,469]⟩,
  ⟨40338,3,4,[61,426],[61]⟩,
  ⟨40374,3,4,[72,124],[72]⟩,
  ⟨40554,3,4,[46,93,186],[42,163]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem verified : ∀ r ∈ rows, ∀ i ∈ List.range r.maxWindow,
    Check r.c r.delay 3 (i+1) r.gap3 ∧ Check r.c r.delay 4 (i+1) r.gap4 := by
  decide +kernel

/-- Upper limit on the window length covered by the witnesses at delay j.
A smaller entry certifies only the stated exclusion. It does not supply a
successful score at the next length. -/
def limit (c j : Nat) : Nat :=
  if j ≤ 1 then 4 else if c = 321 then 1 else if c = 17169 then 3 else 4

set_option maxHeartbeats 0 in
private theorem covering : ∀ c ∈ targets, ∀ j ∈ List.range 4,
    ∃ r ∈ rows, c = r.c ∧ j ≤ r.delay ∧ limit c j ≤ r.maxWindow := by
  decide +kernel

theorem excluded {c j k h : Nat} {p : Nat → Int}
    (hc : c ∈ targets) (hj : j ≤ 3) (hk : 1 ≤ k) (hk' : k ≤ 4)
    (hh : 1 ≤ h) (hh' : h ≤ limit c j) (hp : WindowScore h p) : ¬ Drops c j k p := by
  obtain ⟨r,hr,rfl,hd,hl⟩ := covering _ hc j (List.mem_range.mpr (by omega))
  have ok := verified _ hr (h-1) (List.mem_range.mpr (by omega))
  rw [show h - 1 + 1 = h by omega] at ok
  by_cases k3 : k = 3
  · exact refute ok.1 hd (by omega) hp
  · exact refute ok.2 hd (by omega) hp

/-- Two further gap-specific witnesses exclude the odd gaps at length
two on 321, even at the longer delays. -/
theorem odd_gaps_321 {j k : Nat} {p : Nat → Int}
    (hj : j ≤ 3) (hk : k = 1 ∨ k = 3) (hp : WindowScore 2 p) :
    ¬ Drops 321 j k p := by
  rcases hk with rfl|rfl
  · exact refute (show Check 321 3 1 2 [66,16] by decide +kernel) hj (.inl rfl) hp
  · exact refute (show Check 321 3 3 2 [132,66,66,49] by decide +kernel) hj (.inl rfl) hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- From tick 3 to tick 6 the five seeds gain one 0000 window in total
and both endpoint multisets agree. The intermediate values stay above
the cutoff, so three one-tick comparisons give the same contradiction. -/
theorem odd_gaps_17169 {j k : Nat} {p : Nat → Int}
    (hj : j ≤ 3) (hk : k = 1 ∨ k = 3) (hp : WindowScore 4 p) :
    ¬ Drops 17169 j k p := by
  let seeds := [82564,278824,279176,328004,526356]
  have ok : (∀ x ∈ seeds, Wide 17169 3 4 x) ∧
      Beats 4 (seeds.map fun x => run 17169 x 3) (seeds.map fun x => run 17169 x 6) := by
    unfold seeds
    decide +kernel
  intro drop
  have le (xs : List Nat) (hs : ∀ x ∈ xs, Wide 17169 3 4 x) :
      total p (xs.map fun x => run 17169 x 6) ≤ total p (xs.map fun x => run 17169 x 3) := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih =>
      have hx := hs x (by simp)
      have head : p (run 17169 x 6) ≤ p (run 17169 x 3) := by
        rcases hk with rfl|rfl
        · have one := later drop hj x hx.1
          have two := later drop (d := 4) (by omega) x (hx.2 rfl 1 (by simp))
          have three := later drop (d := 5) (by omega) x (hx.2 rfl 2 (by simp))
          exact Int.le_trans three (Int.le_trans two one)
        · exact later drop hj x hx.1
      exact Int.add_le_add head (ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)))
  exact (Int.not_lt_of_ge (le _ ok.1)) (ok.2.strict hp)

/-- Consequently no certificate checked by SmallMachineCost can exist in
the given parameter range with such a score. -/
theorem no_certificate {d : SmallMachineCost.Cert} {h : Nat}
    (hc : d.c ∈ targets) (hj : d.j ≤ 3) (hk : d.k ≤ 4) (hn : d.k + d.n ≤ 6)
    (hh : 1 ≤ h) (hh' : h ≤ limit d.c d.j)
    (hp : WindowScore h (fun x => ↑(SmallMachineCost.cost d.r d.r.root x))) :
    ¬ SmallMachineCost.Valid d := by
  intro hd
  apply excluded hc hj hd.2.1 hk hh hh' hp
  intro x hx
  rw [run_add]
  exact Int.ofNat_le.mpr (hd.drop _ (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hn) hx))

end SmallMachineWeightAudit
