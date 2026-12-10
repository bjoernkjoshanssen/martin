module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Counting children in a measurable event

The shuffle argument uses 64 measure-preserving children of each point.  Their
count is written as a real sum of indicators, so the same expression is usable
both in the finite Walsh calculation and in the probability estimate.
-/

@[expose] public section

open MeasureTheory Set
open scoped symmDiff

namespace Martin.Measure

variable {Ω : Type*}

/-- The number of the 64 children that lie in an event, viewed as a real number. -/
noncomputable def childCount (L : Fin 64 → Ω → Ω) (B : Set Ω) (x : Ω) : ℝ :=
  ∑ s : Fin 64, B.indicator (fun _ => (1 : ℝ)) (L s x)

/-- At least half of the children lie in the event. -/
def majorityEvent (L : Fin 64 → Ω → Ω) (B : Set Ω) : Set Ω :=
  {x | 32 ≤ childCount L B x}

theorem childCount_nonneg (L : Fin 64 → Ω → Ω) (B : Set Ω) (x : Ω) :
    0 ≤ childCount L B x := by
  classical
  apply Finset.sum_nonneg
  intro s _
  by_cases h : L s x ∈ B <;> simp [h]

theorem childCount_le (L : Fin 64 → Ω → Ω) (B : Set Ω) (x : Ω) :
    childCount L B x ≤ 64 := by
  classical
  calc
    childCount L B x ≤ ∑ _s : Fin 64, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h : L s x ∈ B <;> simp [h]
    _ = 64 := by simp

@[simp] theorem childCount_empty (L : Fin 64 → Ω → Ω) (x : Ω) :
    childCount L ∅ x = 0 := by
  simp [childCount]

@[simp] theorem majorityEvent_empty (L : Fin 64 → Ω → Ω) :
    majorityEvent L ∅ = ∅ := by
  ext x
  simp [majorityEvent]

theorem childCount_eq_of_not_mem_symmDiff (L : Fin 64 → Ω → Ω)
    {B C : Set Ω} {x : Ω} (h : ∀ s, L s x ∉ B ∆ C) :
    childCount L B x = childCount L C x := by
  classical
  apply Finset.sum_congr rfl
  intro s _
  have hs := h s
  by_cases hB : L s x ∈ B <;> by_cases hC : L s x ∈ C <;>
    simp_all [Set.mem_symmDiff]

theorem majorityEvent_subset_union (L : Fin 64 → Ω → Ω) (B C : Set Ω) :
    majorityEvent L B ⊆ majorityEvent L C ∪ ⋃ s, L s ⁻¹' (B ∆ C) := by
  intro x hx
  by_cases h : x ∈ ⋃ s, L s ⁻¹' (B ∆ C)
  · exact Or.inr h
  · left
    have h' : ∀ s, L s x ∉ B ∆ C := by
      intro s hs
      exact h (mem_iUnion.mpr ⟨s, hs⟩)
    simpa only [majorityEvent, Set.mem_ofPred_eq,
      childCount_eq_of_not_mem_symmDiff L h'] using hx

variable [MeasurableSpace Ω]

theorem measurable_childCount {L : Fin 64 → Ω → Ω} (hL : ∀ s, Measurable (L s))
    {B : Set Ω} (hB : MeasurableSet B) : Measurable (childCount L B) := by
  unfold childCount
  exact Finset.measurable_sum _ fun s _ => (measurable_const.indicator hB).comp (hL s)

theorem measurableSet_majorityEvent {L : Fin 64 → Ω → Ω}
    (hL : ∀ s, Measurable (L s)) {B : Set Ω} (hB : MeasurableSet B) :
    MeasurableSet (majorityEvent L B) :=
  measurableSet_le measurable_const (measurable_childCount hL hB)

theorem integrable_sq_centered_childCount {μ : MeasureTheory.Measure Ω}
    [IsFiniteMeasure μ] {L : Fin 64 → Ω → Ω} (hL : ∀ s, Measurable (L s))
    {B : Set Ω} (hB : MeasurableSet B) (c : ℝ) :
    Integrable (fun x => (childCount L B x - c) ^ 2) μ := by
  refine (integrable_const (8192 + 2 * c ^ 2 : ℝ)).mono' ?_ ?_
  · exact ((measurable_childCount hL hB).sub measurable_const).pow_const 2
      |>.aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 := childCount_nonneg L B x
    have h64 := childCount_le L B x
    have hs : childCount L B x ^ 2 ≤ 4096 := by nlinarith
    nlinarith [sq_nonneg (childCount L B x + c)]

end Martin.Measure
