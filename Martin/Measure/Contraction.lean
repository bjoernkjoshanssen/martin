module

public import Martin.Measure.ChildCount
public import Martin.Measure.Approximation

/-!
# Majority contraction from the finite-coordinate variance estimate

The finite Walsh calculation bounds the centered second moment of the number
of children in a cylinder.  Markov's inequality turns this into a bound on a
majority event.  Approximation by cylinders then extends that bound to every
measurable event: changing an event on a set of measure `δ` changes the majority
event only on a union of 64 sets of measure `δ`.
-/

@[expose] public section

open MeasureTheory Set
open scoped symmDiff

namespace Martin.Measure

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : MeasureTheory.Measure Ω}

/-- A majority event changes only where one of the 64 children notices the
symmetric difference between the two input events. -/
theorem majority_measure_le_add_symmDiff [IsFiniteMeasure μ]
    {L : Fin 64 → Ω → Ω} (hL : ∀ s, MeasurePreserving (L s) μ μ)
    {B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    μ.real (majorityEvent L B) ≤
      μ.real (majorityEvent L C) + 64 * μ.real (B ∆ C) := by
  have heq (s : Fin 64) : μ.real (L s ⁻¹' (B ∆ C)) = μ.real (B ∆ C) := by
    simp only [measureReal_def, (hL s).measure_preimage (hB.symmDiff hC).nullMeasurableSet]
  calc
    μ.real (majorityEvent L B) ≤
        μ.real (majorityEvent L C ∪ ⋃ s, L s ⁻¹' (B ∆ C)) :=
      measureReal_mono (majorityEvent_subset_union L B C)
    _ ≤ μ.real (majorityEvent L C) + μ.real (⋃ s, L s ⁻¹' (B ∆ C)) :=
      measureReal_union_le _ _
    _ ≤ μ.real (majorityEvent L C) + ∑ s : Fin 64, μ.real (L s ⁻¹' (B ∆ C)) :=
      add_le_add le_rfl (measureReal_iUnion_fintype_le _)
    _ = μ.real (majorityEvent L C) + 64 * μ.real (B ∆ C) := by
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]

/-- For an event of measure at most `9/64`, the variance estimate supplies a
convenient uniform bound.  The extra `1/64` of slack permits cylinder
approximation of events whose measure is at most `1/8`. -/
theorem majority_measure_le_of_variance [IsFiniteMeasure μ]
    {L : Fin 64 → Ω → Ω} (hL : ∀ s, Measurable (L s))
    {B : Set Ω} (hB : MeasurableSet B) (hsmall : μ.real B ≤ 9 / 64)
    (hvariance : (∫ x, (childCount L B x - 64 * μ.real B) ^ 2 ∂μ) ≤
      252 * μ.real B * (1 - μ.real B)) :
    μ.real (majorityEvent L B) ≤ 252 * μ.real B / 529 := by
  have hsubset : majorityEvent L B ⊆
      {x | (529 : ℝ) ≤ (childCount L B x - 64 * μ.real B) ^ 2} := by
    intro x hx
    change 32 ≤ childCount L B x at hx
    have hcenter : 23 ≤ childCount L B x - 64 * μ.real B := by linarith
    change 529 ≤ (childCount L B x - 64 * μ.real B) ^ 2
    nlinarith [sq_nonneg (childCount L B x - 64 * μ.real B - 23)]
  have hmono := measureReal_mono (μ := μ) hsubset
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (Filter.Eventually.of_forall fun x => sq_nonneg
      (childCount L B x - 64 * μ.real B))
    (integrable_sq_centered_childCount hL hB (64 * μ.real B)) 529
  have hvariance' : (∫ x, (childCount L B x - 64 * μ.real B) ^ 2 ∂μ) ≤
      252 * μ.real B := by
    nlinarith [sq_nonneg (μ.real B)]
  linarith

/-- The finite-cylinder variance estimate implies majority contraction for
every measurable Boolean-product event of measure at most `1/8`.

The hypothesis is exactly the estimate proved by the finite Walsh calculation;
there is no variance or independence assumption on the event being concluded.
Only measure preservation of the child maps is used in the approximation step.
-/
theorem majority_contraction_of_cylinder_variance {ι : Type*}
    {μ : MeasureTheory.Measure (ι → Bool)} [IsFiniteMeasure μ]
    {L : Fin 64 → (ι → Bool) → (ι → Bool)}
    (hL : ∀ s, MeasurePreserving (L s) μ μ)
    (hvariance : ∀ (J : Finset ι) (S : Set (J → Bool)), MeasurableSet S →
      (∫ x, (childCount L (cylinder J S) x - 64 * μ.real (cylinder J S)) ^ 2 ∂μ) ≤
        252 * μ.real (cylinder J S) * (1 - μ.real (cylinder J S)))
    {B : Set (ι → Bool)} (hB : MeasurableSet B) (hsmall : μ.real B ≤ 1 / 8) :
    μ.real (majorityEvent L B) ≤ μ.real B / 2 := by
  have hsharp : μ.real (majorityEvent L B) ≤ 252 * μ.real B / 529 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < min (1 / 64 : ℝ) (ε / 65) := by positivity
    obtain ⟨J, S, hS, herror⟩ := exists_cylinder_measureReal_symmDiff_lt (μ := μ) hB hδ
    let C : Set (ι → Bool) := cylinder J S
    have hC : MeasurableSet C := hS.cylinder J
    have herror64 : μ.real (C ∆ B) < 1 / 64 := herror.trans_le (min_le_left _ _)
    have herrorε : μ.real (C ∆ B) < ε / 65 := herror.trans_le (min_le_right _ _)
    have hclose : μ.real C ≤ μ.real B + μ.real (C ∆ B) := by
      have habs := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
        hC.nullMeasurableSet hB.nullMeasurableSet
      have hsub := (le_abs_self (μ.real C - μ.real B)).trans habs
      linarith
    have hCsmall : μ.real C ≤ 9 / 64 := by linarith
    have hfinite := majority_measure_le_of_variance (fun s => (hL s).measurable)
      hC hCsmall (hvariance J S hS)
    have hchange := majority_measure_le_add_symmDiff hL hB hC
    rw [symmDiff_comm B C] at hchange
    have herrnonneg : 0 ≤ μ.real (C ∆ B) := measureReal_nonneg
    linarith
  have hnonneg : 0 ≤ μ.real B := measureReal_nonneg
  linarith

end Martin.Measure
