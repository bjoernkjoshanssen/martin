module

public import Martin.Measure.Coin
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Approximation of product events by finite-coordinate cylinders

Mathlib's approximation theorem for a generating ring of sets applies directly
to its measurable cylinders.  In particular, every measurable fair-coin event
can be approximated in symmetric-difference measure by one depending on only
finitely many coordinates.  The product sigma algebra is used throughout.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal symmDiff

namespace Martin.Measure

/-- Finite-coordinate measurable cylinders approximate every product-measurable
event in any finite measure on the Boolean product. -/
theorem exists_cylinder_measureReal_symmDiff_lt {ι : Type*}
    {μ : MeasureTheory.Measure (ι → Bool)} [IsFiniteMeasure μ]
    {B : Set (ι → Bool)} (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset ι) (S : Set (J → Bool)), MeasurableSet S ∧
      μ.real (cylinder J S ∆ B) < ε := by
  classical
  have hring : IsSetRing (measurableCylinders (fun _ : ι => Bool)) :=
    { empty_mem := empty_mem_measurableCylinders _
      union_mem := fun _ _ hs ht => union_mem_measurableCylinders hs ht
      sdiff_mem := fun _ _ hs ht => sdiff_mem_measurableCylinders hs ht }
  have hcover : ∃ D : Set (Set (ι → Bool)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ι => Bool) ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, Set.countable_singleton _, ?_, ?_⟩
    · simpa using univ_mem_measurableCylinders (fun _ : ι => Bool)
    · simp
  obtain ⟨C, hC, herr⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    hring hcover (generateFrom_measurableCylinders (α := fun _ : ι => Bool)).symm
    hB (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  refine ⟨J, S, hS, ?_⟩
  have ht := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr herr
  simpa only [measureReal_def, ENNReal.toReal_ofReal hε.le] using ht

end Martin.Measure
