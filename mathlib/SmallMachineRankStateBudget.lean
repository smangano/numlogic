import SmallMachineRankShiftCount
import SmallMachineRankChoose
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Choose

/-!
# Uniform bounds on the number of states

For a fixed state budget there are only finitely many transition tables,
start states and final sets. Take the three maxima over the sound tables.
A table may then be chosen separately for each band of widths. The same
table must cover the whole band, and it must be globally transitive and
well founded. The relation being tested need only agree on the observed
orbit pairs. In fact, one-sided support for its claimed drops suffices.
-/

namespace SmallMachineRank.Entropy

open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower

/-- The pointwise theorem used below. Its three constants can depend on
the reader and the cutoff. -/
def FixedReaderBound : Prop :=
  ∀ q : ℕ, ∀ D : DFA Bool q, ∀ R : Rel,
    (∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y)) →
    Trans R → WellFounded (Edge R) → ∀ cut : ℕ, ∃ C d T₀ : ℕ,
      ∀ T : ℕ, T₀ ≤ T → ∃ n : ℕ, T ≤ n ∧ n ≤ T+C ∧
        n.choose (threshold n) ≤ n^d * (failures R cut n).card

/-- The tested relation Q need not be a ranking. Its positive decisions
on the specified comparisons must be supported by R. -/
def SupportedOnBand (Q R : Rel) (T C : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → T ≤ width z → width z ≤ T+C →
    ∀ i : ℕ, 0 < i → i ≤ width z →
      Q z (Nat.repeat (rule false) i z) → R z (Nat.repeat (rule false) i z)

/-- Agreement is only required on a seed and each of its first width-many
iterates, for seeds in this band. -/
def AgreesOnBand (Q R : Rel) (T C : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → T ≤ width z → width z ≤ T+C →
    ∀ i : ℕ, 0 < i → i ≤ width z →
      (Q z (Nat.repeat (rule false) i z) ↔ R z (Nat.repeat (rule false) i z))

theorem AgreesOnBand.supported {Q R : Rel} {T C : ℕ} (h : AgreesOnBand Q R T C) :
    SupportedOnBand Q R T C :=
  fun z hz lo hi i pos le => (h z hz lo hi i pos le).mp

/-- Every missed drop for R is also missed by Q, at every width in the
band. The cutoff includes time zero, so all seeds are positive. -/
theorem failures_subset {Q R : Rel} {T C n : ℕ}
    (h : SupportedOnBand Q R T C) (cut : ℕ) (lo : T ≤ n) (hi : n ≤ T+C) :
    failures R cut n ⊆ failures Q cut n := by
  intro z hz
  obtain ⟨len,safe,miss⟩ := mem_failures.mp hz
  have pos : 0 < z := Nat.lt_of_le_of_lt (Nat.zero_le cut) (safe 0 (Nat.zero_le n))
  refine mem_failures.mpr ⟨len,safe,?_⟩
  intro i hp le found
  exact miss i hp le (h z pos (by omega) (by omega) i hp (by omega) found)

private theorem finite_tables (q : ℕ) : Finite (DFA Bool q) := by
  apply Finite.of_injective (fun D : DFA Bool q => (D.init,D.step,D.final))
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  rfl

private abbrev Table (qMax : ℕ) := Σ q : Fin (qMax+1), DFA Bool q.val

/-- A table determines its own relation even on arguments involving 0.
Soundness and the observed failures only use positive arguments. -/
private def readTable {qMax : ℕ} (A : Table qMax) : Rel :=
  fun x y => A.2.Accepts (bits x) y

private abbrev SoundTable (qMax : ℕ) :=
  {A : Table qMax // Trans (readTable A) ∧ WellFounded (Edge (readTable A))}

/-- Because the alphabet and state bound are fixed, maximization takes
place over a finite set even though well-foundedness is not decided. -/
private theorem common_constants (fixed : FixedReaderBound) (qMax cut : ℕ) :
    ∃ C d T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ A : SoundTable qMax, ∃ n : ℕ,
      T ≤ n ∧ n ≤ T+C ∧ n.choose (threshold n) ≤
        n^d * (failures (readTable A.val) cut n).card := by
  classical
  letI (q : ℕ) : Fintype (DFA Bool q) := by
    letI := finite_tables q
    exact Fintype.ofFinite _
  let all := (Finset.univ : Finset (SoundTable qMax))
  have each (A : SoundTable qMax) := fixed A.val.1.val A.val.2 (readTable A.val)
    (fun _ _ _ _ => Iff.rfl) A.property.1 A.property.2 cut
  choose c e t cert using each
  refine ⟨all.sup c, all.sup e, all.sup t + 1, ?_⟩
  intro T hT A
  have mem : A ∈ all := Finset.mem_univ _
  have hc : c A ≤ all.sup c := Finset.le_sup mem
  have he : e A ≤ all.sup e := Finset.le_sup mem
  have ht : t A ≤ all.sup t := Finset.le_sup mem
  obtain ⟨n,lo,hi,many⟩ := cert A T (by omega)
  exact ⟨n,lo,by omega,many.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) he))⟩


/-- A common band length, loss exponent and starting width work for
every globally sound reader of at most qMax states. -/
theorem uniform_readers (fixed : FixedReaderBound) (qMax cut : ℕ) :
    ∃ C d T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ q ≤ qMax, ∀ D : DFA Bool q, ∀ R : Rel,
      (∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y)) →
      Trans R → WellFounded (Edge R) → ∃ n : ℕ, T ≤ n ∧ n ≤ T+C ∧
        n.choose (threshold n) ≤ n^d * (failures R cut n).card := by
  obtain ⟨C,d,T₀,common⟩ := common_constants fixed qMax cut
  refine ⟨C,d,T₀,?_⟩
  intro T ht q hq D R ok tr wf
  let A : Table qMax := ⟨⟨q, Nat.lt_succ_of_le hq⟩,D⟩
  have same : ∀ x y, 0 < x → 0 < y → (readTable A x y ↔ R x y) := ok
  have trans : Trans (readTable A) := by
    intro x y z hx hy hz a b
    exact (same x z hx hz).mpr
      (tr x y z hx hy hz ((same x y hx hy).mp a) ((same y z hy hz).mp b))
  have sound : WellFounded (Edge (readTable A)) :=
    wf.mono fun y x h => ⟨h.1,h.2.1,(same x y h.1 h.2.1).mp h.2.2⟩
  obtain ⟨n,lo,hi,many⟩ := common T ht ⟨A,trans,sound⟩
  refine ⟨n,lo,hi,many.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro z hz
  obtain ⟨len,safe,miss⟩ := mem_failures.mp hz
  have pos (i : ℕ) (le : i ≤ n) : 0 < Nat.repeat (rule false) i z :=
    Nat.lt_of_le_of_lt (Nat.zero_le cut) (safe i le)
  refine mem_failures.mpr ⟨len,safe,?_⟩
  intro i hp le found
  exact miss i hp le ((same z _ (pos 0 (Nat.zero_le _)) (pos i le)).mpr found)

/-- One-sided agreement is sufficient. The same constants apply to all
tested relations Q, including relations that are neither transitive nor
well founded. -/
theorem supported_budget (fixed : FixedReaderBound) (qMax cut : ℕ) :
    ∃ C d T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ q ≤ qMax, ∀ D : DFA Bool q, ∀ R : Rel,
      (∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y)) →
      Trans R → WellFounded (Edge R) → ∀ Q : Rel, SupportedOnBand Q R T C →
      ∃ n : ℕ, T ≤ n ∧ n ≤ T+C ∧
        n.choose (threshold n) ≤ n^d * (failures Q cut n).card := by
  obtain ⟨C,d,T₀,common⟩ := uniform_readers fixed qMax cut
  refine ⟨C,d,T₀,?_⟩
  intro T ht q hq D R ok tr wf Q agree
  obtain ⟨n,lo,hi,many⟩ := common T ht q hq D R ok tr wf
  exact ⟨n,lo,hi,many.trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (failures_subset agree cut lo hi)))⟩

/-- A fresh reader may be chosen for each band. If it agrees with Q on
the tested pairs there, then Q has the same lower bound on its failures
at some width in that band. -/
theorem state_budget (fixed : FixedReaderBound) (qMax cut : ℕ) :
    ∃ C d T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ q ≤ qMax, ∀ D : DFA Bool q, ∀ R : Rel,
      (∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y)) →
      Trans R → WellFounded (Edge R) → ∀ Q : Rel, AgreesOnBand Q R T C →
      ∃ n : ℕ, T ≤ n ∧ n ≤ T+C ∧
        n.choose (threshold n) ≤ n^d * (failures Q cut n).card := by
  obtain ⟨C,d,T₀,common⟩ := supported_budget fixed qMax cut
  exact ⟨C,d,T₀,fun T ht q hq D R ok tr wf Q h =>
    common T ht q hq D R ok tr wf Q h.supported⟩

/-- If a method beats the count at every width of a band, even a
one-sided simulation on that band by a globally sound reader requires
more than the prescribed number of states. -/
theorem exceeds_budget (fixed : FixedReaderBound) (qMax cut : ℕ) :
    ∃ C d T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ Q : Rel,
      (∀ n : ℕ, T ≤ n → n ≤ T+C →
        n^d * (failures Q cut n).card < n.choose (threshold n)) →
      ∀ q : ℕ, ∀ D : DFA Bool q, ∀ R : Rel,
      (∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y)) →
      Trans R → WellFounded (Edge R) → SupportedOnBand Q R T C → qMax < q := by
  obtain ⟨C,d,T₀,common⟩ := supported_budget fixed qMax cut
  refine ⟨C,d,T₀,?_⟩
  intro T ht Q better q D R ok tr wf agree
  apply Nat.lt_of_not_le
  intro hq
  obtain ⟨n,lo,hi,many⟩ := common T ht q hq D R ok tr wf Q agree
  exact (Nat.not_lt_of_ge many) (better n lo hi)

end SmallMachineRank.Entropy
