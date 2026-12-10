module

public import Martin.Measure.ChildCount
public import Martin.Measure.WalshExpansion
public import Martin.Measure.Walsh.Operator
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The finite-coordinate child-count variance estimate

A centered cylinder indicator has a finite Walsh expansion without a constant
term. The color bound therefore controls the second moment of its sum over
the 64 children. Its original second moment is exactly `q * (1 - q)`, where
`q` is the measure of the cylinder.
-/

@[expose] public section

open MeasureTheory Set

namespace Martin.Measure

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : MeasureTheory.Measure Ω} [IsProbabilityMeasure μ]

/-- Subtracting an event's probability centers its indicator. -/
theorem integral_centered_indicator {B : Set Ω} (hB : MeasurableSet B) :
    (∫ x, B.indicator (fun _ => (1 : ℝ)) x - μ.real B ∂μ) = 0 := by
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator hB) (integrable_const _),
    integral_indicator_const _ hB, integral_const]
  simp

/-- The second moment of a centered indicator is the Bernoulli variance. -/
theorem integral_sq_centered_indicator {B : Set Ω} (hB : MeasurableSet B) :
    (∫ x, (B.indicator (fun _ => (1 : ℝ)) x - μ.real B) ^ 2 ∂μ) =
      μ.real B * (1 - μ.real B) := by
  have hI : Integrable (B.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hB
  calc
    _ = ∫ x, (1 - 2 * μ.real B) * B.indicator (fun _ => (1 : ℝ)) x +
        (μ.real B) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
        ring
      · simp only [Set.indicator_of_notMem hx]
        ring
    _ = (1 - 2 * μ.real B) * μ.real B + (μ.real B) ^ 2 := by
      rw [integral_add (hI.const_mul _) (integrable_const _), integral_const_mul,
        integral_indicator_const _ hB, integral_const]
      simp
    _ = _ := by ring

variable {ι : Type*}

/-- The color rule gives the child-count variance estimate for every cylinder.
The finite Walsh expansion is constructed from the cylinder's indicator. -/
theorem cylinder_childCount_variance_le
    (color : Walsh.NonemptySupport ι → Fin 64) (σ : Fin 64 → ι ≃ ι)
    (rule : ∀ s S, color (Walsh.supportMap (σ s) S) = s ↔ color S ≠ s)
    (J : Finset ι) (S : Set (J → Bool)) (hS : MeasurableSet S) :
    (∫ z, (childCount (fun s z => z ∘ σ s) (cylinder J S) z -
      64 * (coinMeasure ι).real (cylinder J S)) ^ 2 ∂coinMeasure ι) ≤
        252 * (coinMeasure ι).real (cylinder J S) *
          (1 - (coinMeasure ι).real (cylinder J S)) := by
  classical
  let C : Set (ι → Bool) := cylinder J S
  let q : ℝ := (coinMeasure ι).real C
  let g : (J → Bool) → ℝ := fun x => S.indicator (fun _ => (1 : ℝ)) x - q
  have hC : MeasurableSet C := hS.cylinder J
  have hg (z : ι → Bool) :
      g (J.restrict z) = C.indicator (fun _ => (1 : ℝ)) z - q := rfl
  have hmean : (∫ z, g (J.restrict z) ∂coinMeasure ι) = 0 := by
    simpa only [hg] using integral_centered_indicator hC
  obtain ⟨φ, hφ⟩ := Walsh.exists_expansion_of_cylinder_mean_zero J g hmean
  have heq (z : ι → Bool) :
      Walsh.expansion φ z = C.indicator (fun _ => (1 : ℝ)) z - q :=
    (hφ z).trans (hg z)
  have hsum (z : ι → Bool) :
      (∑ s : Fin 64, Walsh.expansion φ (fun i => z (σ s i))) =
        childCount (fun s z => z ∘ σ s) C z - 64 * q := by
    simp only [heq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, childCount, Function.comp_def]
  have hvariance := Walsh.integral_shuffle_sum_sq_le color σ rule φ
  simp_rw [hsum, heq] at hvariance
  rw [integral_sq_centered_indicator hC] at hvariance
  simpa only [mul_assoc] using hvariance

end Martin.Measure
