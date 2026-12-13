module

public import Martin.Predictor
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Changing the conditioning output

A finite prefix predicts the reduction index. Two predictions then suffice
to compare conditional laws by testing the event on which one law exceeds
the other. The error bound is independent of the size of the finite target.
-/

@[expose] public section

namespace Martin.RandomSlice

open MeasureTheory Martin.Computability Martin.Measure
open OracleCode

/-- Total Borel readout of a possibly partial oracle program. Only a
successful computation returning 1 sets the corresponding bit. -/
noncomputable def readout (e : ℕ) (a : Oracle) (i : ℕ) : Bool := by
  classical
  exact decide (1 ∈ eval (oracleFunction a) (decodeIndex e) i)

theorem measurable_readout (e : ℕ) : Measurable (readout e) := by
  classical
  apply Measurable.of_eval
  intro i
  have h := (halting_set_open (decodeIndex e) i 1).measurableSet
  convert (Measurable.ite h measurable_const measurable_const :
    Measurable (fun a : Oracle =>
      if 1 ∈ eval (oracleFunction a) (decodeIndex e) i then true else false)) using 1
  funext a
  simp [readout]

theorem readout_correct {e : ℕ} {a b : Oracle}
    (h : eval (oracleFunction a) (decodeIndex e) = oracleFunction b) :
    readout e a = b := by
  funext i
  simp only [readout, h, oracleFunction, Part.mem_some_iff]
  cases b i <;> simp [bit]

/-- One fixed table predicts the entire second output. -/
theorem predict_output {μ : MeasureTheory.Measure Oracle} [IsFiniteMeasure μ]
    {Y Z : Oracle → Oracle} (hy : Measurable Y) (hz : Measurable Z)
    (hr : ∀ x, Reduces (Z x) (Y x)) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (g : (Fin n → Bool) × Oracle → Oracle), Measurable g ∧
      μ.real {x | g (prefixBits n x, Y x) ≠ Z x} < ε := by
  obtain ⟨e, hem, hc⟩ := exists_measurable_program_index Y Z hy hz hr
  obtain ⟨n, t, ht⟩ := exists_natTable_error_lt (μ := μ) hem he
  refine ⟨n, fun p => readout (t p.1) p.2,
    measurable_from_prod_countable_right (fun w => measurable_readout (t w)), ?_⟩
  refine lt_of_le_of_lt (measureReal_mono ?_) ht
  intro x hx h
  apply hx
  change t (prefixBits n x) = e x at h
  rw [h]
  exact readout_correct (hc x)

namespace Conditioning

variable {Ω X Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] {μ : MeasureTheory.Measure Ω} [IsFiniteMeasure μ]

open scoped Classical

/-- Difference between the predicted probability of a test and its
observed value. The acceptance set may depend on the outcome index. -/
noncomputable def residual (A : X → Prop) (p : ℝ) (b : Prop) : X → ℝ :=
  {x | A x}.indicator (fun _ => p - if b then 1 else 0)

noncomputable def score (P : X → I → ℝ) (D : I → Set X) (x : X) (i : I) : ℝ :=
  ∑ j, residual (fun a => a ∈ D j) (P x j) (i = j) x

/-- The defining integral identities of a conditional distribution,
with normalization imposed also on null observations. -/
structure Law (μ : MeasureTheory.Measure Ω) (A : Ω → X) (V : Ω → I)
    (P : X → I → ℝ) : Prop where
  measurable : ∀ j, Measurable (fun a => P a j)
  nonneg : ∀ a j, 0 ≤ P a j
  total : ∀ a, ∑ j, P a j = 1
  integrable : ∀ j, Integrable (fun z => P (A z) j) μ
  test : ∀ D : I → Set X, (∀ j, MeasurableSet (D j)) →
    Integrable (fun z => score P D (A z) (V z)) μ ∧
    (∫ z, score P D (A z) (V z) ∂μ) = 0

variable {A : Ω → X} {B : Ω → Y} {V : Ω → I} {P : X → I → ℝ} {Q : Y → I → ℝ}

theorem score_bound (hp : Law μ A V P) (D : I → Set X) (x : X) (i : I) :
    |score P D x i| ≤ 1 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc
      -1 = ∑ j : I, -(if i = j then (1 : ℝ) else 0) := by simp
      _ ≤ score P D x i := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : x ∈ D j
        · simp only [residual, Set.indicator_of_mem (show x ∈ {a | a ∈ D j} from h)]
          linarith [hp.nonneg x j]
        · by_cases hij : i = j <;> simp [residual, h, hij]
  · rw [← hp.total x]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : x ∈ D j
    · simp only [residual, Set.indicator_of_mem (show x ∈ {a | a ∈ D j} from h)]
      split <;> linarith
    · simpa [residual, h] using hp.nonneg x j

/-- On agreement the two realized indicators cancel. -/
theorem score_identity (hp : Law μ A V P) (hq : Law μ B V Q)
    (D : I → Set X) (E : I → Set Y) (x : X) (y : Y) (i : I)
    (hd : ∀ j, x ∈ D j ↔ Q y j < P x j) (he : ∀ j, y ∈ E j ↔ Q y j < P x j) :
    (∑ j, |P x j - Q y j|) = 2 * (score P D x i - score Q E y i) := by
  have hzero : (∑ j, (P x j - Q y j)) = 0 := by
    rw [Finset.sum_sub_distrib, hp.total, hq.total, sub_self]
  rw [← add_zero (∑ j, |P x j - Q y j|), ← hzero, ← Finset.sum_add_distrib,
    score, score, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Q y j < P x j
  · simp only [residual, Set.indicator_of_mem (show x ∈ {a | a ∈ D j} from (hd j).mpr h),
      Set.indicator_of_mem (show y ∈ {a | a ∈ E j} from (he j).mpr h),
      abs_of_pos (sub_pos.mpr h)]
    ring
  · have hx := mt (hd j).mp h
    have hy := mt (he j).mp h
    simp [residual, hx, hy, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))] <;> ring

end Conditioning
end Martin.RandomSlice
