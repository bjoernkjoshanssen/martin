module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

/-!
# The product-measure step in the countable-to-one Martin argument

Two jointly measurable sets whose sections have probability at least `7 / 8`
in the two respective directions have an intersection of probability at least
`3 / 4`.  This is the Fubini step used to recover both halves of an input from
Steifer's estimate for an arbitrary fixed base.  No computability or
determinacy assumption is needed for this measure-theoretic implication.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Martin.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : MeasureTheory.Measure X} {ν : MeasureTheory.Measure Y}

/-- A uniform lower bound for vertical sections is a lower bound for the
product measure. -/
theorem le_prod_measure_of_sections [IsProbabilityMeasure μ] [SFinite ν]
    {S : Set (X × Y)} (hS : MeasurableSet S) {q : ℝ≥0∞}
    (hsections : ∀ x, q ≤ ν {y | (x, y) ∈ S}) :
    q ≤ (μ.prod ν) S := by
  rw [MeasureTheory.Measure.prod_apply hS]
  calc
    q = ∫⁻ _ : X, q ∂μ := by simp
    _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ :=
      lintegral_mono (fun x => hsections x)

/-- The corresponding lower bound from horizontal sections. -/
theorem le_prod_measure_of_sections_symm [SFinite μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (hS : MeasurableSet S) {q : ℝ≥0∞}
    (hsections : ∀ y, q ≤ μ {x | (x, y) ∈ S}) :
    q ≤ (μ.prod ν) S := by
  rw [MeasureTheory.Measure.prod_apply_symm hS]
  calc
    q = ∫⁻ _ : Y, q ∂ν := by simp
    _ ≤ ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' S) ∂ν :=
      lintegral_mono (fun y => hsections y)

/-- Inclusion-exclusion gives a quantitative intersection bound. -/
theorem three_quarters_le_inter [IsProbabilityMeasure μ]
    {S T : Set X} (hT : MeasurableSet T)
    (hSlarge : (7 / 8 : ℝ≥0∞) ≤ μ S)
    (hTlarge : (7 / 8 : ℝ≥0∞) ≤ μ T) :
    (3 / 4 : ℝ≥0∞) ≤ μ (S ∩ T) := by
  have hsum : (7 / 8 : ℝ≥0∞) + 7 / 8 ≤ μ (S ∪ T) + μ (S ∩ T) := by
    rw [measure_union_add_inter S hT]
    exact add_le_add hSlarge hTlarge
  have hbound : (7 / 8 : ℝ≥0∞) + 7 / 8 ≤ 1 + μ (S ∩ T) :=
    hsum.trans (add_le_add (prob_le_one (μ := μ)) le_rfl)
  have hcancel : (1 : ℝ≥0∞) + 3 / 4 ≤ 1 + μ (S ∩ T) := by
    have heq : (1 : ℝ≥0∞) + 3 / 4 = 7 / 8 + 7 / 8 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    rw [heq]
    exact hbound
  exact (ENNReal.add_le_add_iff_left (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).mp hcancel

/-- Fubini applied in opposite directions, followed by inclusion-exclusion.
The hypotheses are about sections of *jointly* measurable sets. -/
theorem three_quarters_le_prod_inter [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S T : Set (X × Y)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hvertical : ∀ x, (7 / 8 : ℝ≥0∞) ≤ ν {y | (x, y) ∈ S})
    (hhorizontal : ∀ y, (7 / 8 : ℝ≥0∞) ≤ μ {x | (x, y) ∈ T}) :
    (3 / 4 : ℝ≥0∞) ≤ (μ.prod ν) (S ∩ T) :=
  three_quarters_le_inter hT
    (le_prod_measure_of_sections hS hvertical)
    (le_prod_measure_of_sections_symm hT hhorizontal)

/-- In particular the two sets have a common pair. -/
theorem nonempty_inter_of_sections [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S T : Set (X × Y)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hvertical : ∀ x, (7 / 8 : ℝ≥0∞) ≤ ν {y | (x, y) ∈ S})
    (hhorizontal : ∀ y, (7 / 8 : ℝ≥0∞) ≤ μ {x | (x, y) ∈ T}) :
    (S ∩ T).Nonempty := by
  have h := three_quarters_le_prod_inter hS hT hvertical hhorizontal
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at h
  norm_num at h

end Martin.Measure
