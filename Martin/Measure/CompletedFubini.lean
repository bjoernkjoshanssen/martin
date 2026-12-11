module

public import Martin.Measure.Fubini

/-!
# The product-measure step for completed measurable sets

The Fubini estimates used in the countable-to-one argument also hold when the
two events are measurable for the completion of the product measure.  Joint
null measurability is an explicit hypothesis; measurability of the individual
sections alone is not used as a substitute for it.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Martin.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : MeasureTheory.Measure X} {ν : MeasureTheory.Measure Y}

/-- A uniform lower bound for vertical sections bounds the measure of a
jointly null measurable event. -/
theorem le_prod_measure_of_sections₀ [IsProbabilityMeasure μ] [SFinite ν]
    {S : Set (X × Y)} (hS : NullMeasurableSet S (μ.prod ν)) {q : ℝ≥0∞}
    (hsections : ∀ x, q ≤ ν {y | (x, y) ∈ S}) :
    q ≤ (μ.prod ν) S := by
  rw [MeasureTheory.Measure.prod_apply₀ hS]
  calc
    q = ∫⁻ _ : X, q ∂μ := by simp
    _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ :=
      lintegral_mono (fun x => hsections x)

/-- The corresponding bound from horizontal sections of a jointly null
measurable event. -/
theorem le_prod_measure_of_sections_symm₀ [SFinite μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (hS : NullMeasurableSet S (μ.prod ν)) {q : ℝ≥0∞}
    (hsections : ∀ y, q ≤ μ {x | (x, y) ∈ S}) :
    q ≤ (μ.prod ν) S := by
  have hswap : MeasurePreserving (Prod.swap : Y × X → X × Y)
      (ν.prod μ) (μ.prod ν) := MeasureTheory.Measure.measurePreserving_swap
  rw [← hswap.measure_preimage hS]
  exact le_prod_measure_of_sections₀
    (hS.preimage hswap.quasiMeasurePreserving) hsections

/-- Inclusion-exclusion for completed measurable events gives the same
quantitative intersection bound as for Borel events. -/
theorem three_quarters_le_inter₀ [IsProbabilityMeasure μ]
    {S T : Set X} (hT : NullMeasurableSet T μ)
    (hSlarge : (7 / 8 : ℝ≥0∞) ≤ μ S)
    (hTlarge : (7 / 8 : ℝ≥0∞) ≤ μ T) :
    (3 / 4 : ℝ≥0∞) ≤ μ (S ∩ T) := by
  have hsum : (7 / 8 : ℝ≥0∞) + 7 / 8 ≤ μ (S ∪ T) + μ (S ∩ T) := by
    rw [measure_union_add_inter₀ S hT]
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

/-- Completed Fubini in opposite directions followed by inclusion-exclusion.
The two events are assumed jointly null measurable for the product measure. -/
theorem three_quarters_le_prod_inter₀ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S T : Set (X × Y)} (hS : NullMeasurableSet S (μ.prod ν))
    (hT : NullMeasurableSet T (μ.prod ν))
    (hvertical : ∀ x, (7 / 8 : ℝ≥0∞) ≤ ν {y | (x, y) ∈ S})
    (hhorizontal : ∀ y, (7 / 8 : ℝ≥0∞) ≤ μ {x | (x, y) ∈ T}) :
    (3 / 4 : ℝ≥0∞) ≤ (μ.prod ν) (S ∩ T) :=
  three_quarters_le_inter₀ hT
    (le_prod_measure_of_sections₀ hS hvertical)
    (le_prod_measure_of_sections_symm₀ hT hhorizontal)

/-- In particular, the two completed measurable events share a pair. -/
theorem nonempty_inter_of_sections₀ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S T : Set (X × Y)} (hS : NullMeasurableSet S (μ.prod ν))
    (hT : NullMeasurableSet T (μ.prod ν))
    (hvertical : ∀ x, (7 / 8 : ℝ≥0∞) ≤ ν {y | (x, y) ∈ S})
    (hhorizontal : ∀ y, (7 / 8 : ℝ≥0∞) ≤ μ {x | (x, y) ∈ T}) :
    (S ∩ T).Nonempty := by
  have h := three_quarters_le_prod_inter₀ hS hT hvertical hhorizontal
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at h
  norm_num at h

end Martin.Measure
