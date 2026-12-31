import OELPrice

/-!
# D2.22d · Prices on a sliding window

A record at any later time must already be bounded by the initial window.
For an exclusion, finitely many trajectories can work together. Each initial
price must be strictly below a weighted average of chosen endpoint prices.
This is impossible for the trajectory with maximum endpoint price.
The certificate checks only counts and never guesses the reader charges.
-/

namespace D222d
open SmallMachineSlow SmallMachineBound SmallMachinePump OELPrice

def Window (c m : Nat) (r : Reader) : Prop :=
  0 < m ∧ ∀ x, ∃ i < m, price r 0 (run c x m) ≤ price r 0 (run c x i)

def Direct (c m : Nat) (r : Reader) : Prop :=
  0 < m ∧ ∀ x, price r 0 (run c x m) ≤ price r 0 x

variable {c m : Nat} {r : Reader}

theorem Direct.window (h : Direct c m r) : Window c m r :=
  ⟨h.1, fun x => ⟨0, h.1, h.2 x⟩⟩

theorem Window.earlier (h : Window c m r) (x t : Nat) :
    ∃ i < m, price r 0 (run c x t) ≤ price r 0 (run c x i) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < m
    · exact ⟨t, ht, Nat.le_refl _⟩
    obtain ⟨j, hj, hle⟩ := h.2 (run c x (t-m))
    rw [← run_add, Nat.sub_add_cancel (by omega), ← run_add] at hle
    obtain ⟨i, hi, h'⟩ := ih (t-m+j) (by omega)
    exact ⟨i, hi, Nat.le_trans hle h'⟩

theorem Window.ceiling (h : Window c m r) (hp : ∀ k ∈ r.charges, 0 < k)
    (x : Nat) : ∃ b, ∀ t, run c x t ≤ b := by
  obtain ⟨b, hb⟩ := finite_max (fun i => price r 0 (run c x i)) m
  refine ⟨2^b, fun t => ?_⟩
  obtain ⟨i, hi, hle⟩ := h.earlier x t
  have hw := Nat.le_trans (width_le hp 0 _) (Nat.le_trans hle (hb i hi))
  exact Nat.le_trans (Nat.le_of_lt (fits _)) (Nat.pow_le_pow_right (by decide) hw)

theorem Window.cycles (h : Window c m r) (hp : ∀ k ∈ r.charges, 0 < k)
    (hf : Flushes c) : Cycles c :=
  ⟨hf, fun x => repeat_of_bounded (h.ceiling hp x)⟩

/- A word pays once per digit and once for the terminal state. The event
(q, 2) denotes the end, so zero pays that event alone at its start state. -/
abbrev Event := Nat × Nat

def events (dest : List Nat) (q x : Nat) : List Event :=
  if x = 0 then [(q, 2)]
  else (q, x%2) :: events dest (dest.getD (2*q+x%2) 0) (x/2)
termination_by x
decreasing_by omega

def extra (r : Reader) (e : Event) : Nat :=
  if e.2 = 2 then r.fees.getD e.1 0 else pay r e.1 e.2 - 1

def cost (w : Event → Nat) : List Event → Nat
  | [] => 0
  | e::es => w e + cost w es

private theorem price_eq (hp : ∀ k ∈ r.charges, 0 < k) (q x : Nat) :
    price r q x = width x + cost (extra r) (events r.dest q x) := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x
      rw [price, if_pos rfl, width, if_pos rfl, events, if_pos rfl]
      simp [cost, extra]
    have hpay : 0 < pay r q (x%2) := by
      unfold pay List.getD
      by_cases h : 2*q+x%2 < r.charges.length
      · rw [List.getElem?_eq_getElem h]
        exact hp _ (List.getElem_mem ..)
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
        decide
    rw [price_step r q x (by omega), width, if_neg hx, events, if_neg hx, cost,
      ih (x/2) (by omega), advance]
    have h : extra r (q, x%2) = pay r q (x%2) - 1 :=
      if_neg (show x%2 ≠ 2 by omega)
    rw [h]
    omega

/-- A mixture of values with natural multiplicities. No division is needed. -/
abbrev Mix := List (Nat × Nat)

def total (f : Nat → Nat) : Mix → Nat
  | [] => 0
  | (x,w)::xs => w*f x + total f xs

def mass (xs : Mix) : Nat := total (fun _ => 1) xs

private theorem total_add (xs : Mix) (f g : Nat → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,w⟩ := p
    simp only [total, ih, Nat.mul_add]
    omega

private theorem total_mul (xs : Mix) (a : Nat) (f : Nat → Nat) :
    total (fun x => a * f x) xs = a * total f xs := by
  induction xs with
  | nil => simp [total]
  | cons p ps ih =>
    obtain ⟨x,w⟩ := p
    simp only [total, ih, Nat.mul_add]
    rw [Nat.mul_left_comm w a]

private theorem total_bound (xs : Mix) (f : Nat → Nat) (b : Nat)
    (h : ∀ p ∈ xs, f p.1 ≤ b) : total f xs ≤ mass xs * b := by
  unfold mass
  induction xs with
  | nil => simp [total]
  | cons p ps ih =>
    obtain ⟨x,w⟩ := p
    simp only [total, Nat.mul_one, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left w (h (x,w) (by simp)))
      (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

def unit (e a : Event) : Nat := if a = e then 1 else 0

def count (d : List Nat) (e : Event) (x : Nat) : Nat :=
  cost (unit e) (events d 0 x)

def Link (d : List Nat) (x : Nat) (ys : Mix) : Prop :=
  mass ys * width x < total width ys ∧
  ∀ e ∈ (events d 0 x).eraseDups, mass ys * count d e x ≤ total (count d e) ys

instance (d : List Nat) (x : Nat) (ys : Mix) : Decidable (Link d x ys) := by
  unfold Link; infer_instance

private theorem cost_zero (w : Event → Nat) (es : List Event)
    (h : ∀ e ∈ es, w e = 0) : cost w es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [cost, h e (by simp), ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), Nat.zero_add]

private theorem split_cost (w : Event → Nat) (e : Event) (es : List Event) :
    cost w es = w e * cost (unit e) es + cost (fun a => if a = e then 0 else w a) es := by
  induction es with
  | nil => simp [cost]
  | cons a es ih =>
    simp only [cost, ih, Nat.mul_add]
    by_cases h : a = e
    · subst a; simp [unit]; omega
    · simp [unit, h]; omega

private theorem mix_cost {d : List Nat} {x : Nat} {ys : Mix} (h : Link d x ys)
    (w : Event → Nat) :
    mass ys * cost w (events d 0 x) ≤ total (fun y => cost w (events d 0 y)) ys := by
  -- The left support suffices. Extra events on the right have nonnegative prices.
  suffices aux : ∀ s : List Event, (∀ e ∈ s, e ∈ (events d 0 x).eraseDups) →
      ∀ v : Event → Nat, (∀ e ∈ events d 0 x, e ∉ s → v e = 0) →
      mass ys * cost v (events d 0 x) ≤ total (fun y => cost v (events d 0 y)) ys from
    aux _ (fun _ hmem => hmem) w (fun _ he hn => (hn (List.mem_eraseDups.mpr he)).elim)
  intro s
  induction s with
  | nil =>
    intro _ v hv
    rw [cost_zero v _ (fun e he => hv e he (by simp)), Nat.mul_zero]
    exact Nat.zero_le _
  | cons e s ih =>
    intro hs v hv
    let u := fun a => if a = e then 0 else v a
    have hu := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) u (by
      intro a ha hne
      by_cases h : a = e
      · exact if_pos h
      · exact (if_neg h).trans (hv a ha (by simp [h, hne])))
    have hc := Nat.mul_le_mul_left (v e) (h.2 e (hs e (by simp)))
    have step : (fun y => cost v (events d 0 y)) =
        fun y => v e * count d e y + cost u (events d 0 y) :=
      funext (fun _ => split_cost v e _)
    rw [step, total_add ys (fun y => v e * count d e y), total_mul ys (v e) (count d e),
      split_cost v e, Nat.mul_add, Nat.mul_left_comm (mass ys) (v e)]
    exact Nat.add_le_add hc hu

theorem Link.strict {x : Nat} {ys : Mix} (h : Link r.dest x ys)
    (hp : ∀ k ∈ r.charges, 0 < k) :
    mass ys * price r 0 x < total (price r 0) ys := by
  have repr : price r 0 = fun z => width z + cost (extra r) (events r.dest 0 z) :=
    funext (price_eq hp 0)
  rw [repr, Nat.mul_add, total_add ys width]
  exact Nat.add_lt_add_of_lt_of_le h.1 (mix_cost h (extra r))

/-- The first pair is a seed and an endpoint time. The outer list has one
mixture for each position of the initial window. Within these mixtures, a
pair (j,w) addresses row j of this certificate with multiplicity w. -/
abbrev Row := Nat × Nat × List Mix

def endpoint (c : Nat) (p : Row) : Nat := run c p.1 p.2.1

def resolve (c : Nat) (rows : List Row) (refs : Mix) : Mix :=
  refs.map (fun p => (endpoint c (rows.getD p.1 (0,0,[])), p.2))

def Witness (c depth : Nat) (dest : List Nat) (rows : List Row) : Prop :=
  rows ≠ [] ∧ ∀ p ∈ rows,
    depth ≤ p.2.1 ∧ p.2.2.length = depth ∧
    ∀ i ∈ List.range depth,
      let refs := p.2.2.getD i []
      (∀ a ∈ refs, a.1 < rows.length) ∧
      Link dest (run c p.1 i) (resolve c rows refs)

instance (c depth : Nat) (dest : List Nat) (rows : List Row) :
    Decidable (Witness c depth dest rows) := by
  unfold Witness; infer_instance

/-- Refute every window up to the checked depth, without a weight cap. -/
theorem impossible {depth : Nat} {dest : List Nat} {rows : List Row}
    (w : Witness c depth dest rows) {charges fees : List Nat}
    (hp : ∀ k ∈ charges, 0 < k) (hm : m ≤ depth) :
    ¬ Window c m ⟨dest, charges, fees⟩ := by
  let r : Reader := ⟨dest, charges, fees⟩
  intro h
  let prices := rows.map (fun p => price r 0 (endpoint c p))
  have hn : prices ≠ [] := fun he => w.1 (List.map_eq_nil_iff.mp he)
  obtain ⟨p, hmem, heq⟩ := List.mem_map.mp (List.max_mem hn)
  obtain ⟨i, hi, hle⟩ := h.earlier p.1 p.2.1
  let refs := p.2.2.getD i []
  let ys := resolve c rows refs
  have checked := (w.2 p hmem).2.2 i (List.mem_range.mpr (Nat.lt_of_lt_of_le hi hm))
  have lt := Link.strict (r := r) checked.2 hp
  have bound : total (price r 0) ys ≤ mass ys * prices.max hn := by
    apply total_bound
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    have idx : a.1 < rows.length := checked.1 a ha
    apply List.le_max_of_mem
    apply List.mem_map.mpr
    exact ⟨rows[a.1], List.getElem_mem .., by simp [List.getD, idx]⟩
  rw [← heq] at bound
  exact Nat.not_lt.mpr (Nat.le_trans bound (Nat.mul_le_mul_left _ hle)) lt

end D222d
