module

public import Martin.Measure.Walsh
public import Martin.Measure.ChildCount
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite-coordinate events in the Walsh basis

Orthogonality and the dimension of a finite Boolean cube show that every
finite-coordinate function is a finite Walsh expansion.  Centering removes
the empty character, so the shuffle color estimate applies to an event's
centered indicator.
-/

@[expose] public section

namespace Martin.Walsh

open MeasureTheory Module
open scoped BigOperators

variable {ι : Type*}

/-- The Walsh characters are linearly independent on a finite Boolean cube. -/
theorem linearIndependent_walsh [Finite ι] :
    LinearIndependent ℝ (walsh (ι := ι)) := by
  classical
  let := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have hpoint (z : ι → Bool) : ∑ T : Finset ι, c T * walsh T z = 0 := by
    simpa using congrFun hc z
  have hzero :
      (∫ z, ∑ T : Finset ι, c T * (walsh T z * walsh S z) ∂coinMeasure ι) = 0 := by
    have heq (z : ι → Bool) :
        (∑ T : Finset ι, c T * (walsh T z * walsh S z)) = 0 := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hpoint, zero_mul]
    simp_rw [heq]
    simp
  rw [integral_finsetSum _ (fun T _ => (integrable_walsh_mul T S).const_mul (c T))]
    at hzero
  simpa only [integral_const_mul, integral_walsh_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hzero

/-- The finite Boolean cube has one Walsh basis vector per finite coordinate set. -/
noncomputable def finiteBasis [Fintype ι] :
    Basis (Finset ι) ℝ ((ι → Bool) → ℝ) := by
  classical
  exact basisOfLinearIndependentOfCardEqFinrank' walsh linearIndependent_walsh (by
    simp [Module.finrank_fintype_fun_eq_card])

@[simp] theorem finiteBasis_apply [Fintype ι] (S : Finset ι) :
    finiteBasis S = walsh S := by
  simp [finiteBasis]

private noncomputable def fullExpansion (ψ : Finset ι →₀ ℝ) (z : ι → Bool) : ℝ :=
  ψ.sum fun S a => a * walsh S z

private theorem integral_fullExpansion (ψ : Finset ι →₀ ℝ) :
    (∫ z, fullExpansion ψ z ∂coinMeasure ι) = ψ ∅ := by
  classical
  unfold fullExpansion Finsupp.sum
  rw [integral_finsetSum _ (fun S _ => (integrable_walsh S).const_mul (ψ S))]
  simp_rw [integral_const_mul, integral_walsh, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem exists_fullExpansion_of_cylinder (J : Finset ι)
    (g : (J → Bool) → ℝ) :
    ∃ ψ : Finset ι →₀ ℝ, ∀ z, fullExpansion ψ z = g (J.restrict z) := by
  classical
  let e : Finset J ↪ Finset ι :=
    ⟨Finset.map (Function.Embedding.subtype (· ∈ J)),
      Finset.map_injective (Function.Embedding.subtype (· ∈ J))⟩
  refine ⟨(finiteBasis.repr g).embDomain e, ?_⟩
  intro z
  rw [fullExpansion, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  have h := congrFun (finiteBasis.sum_repr g) (J.restrict z)
  simpa [finiteBasis_apply, walsh, e, Finset.prod_map] using h

/-- Every centered finite-coordinate function is a finite linear combination
of nonconstant Walsh characters.  No basis or expansion is assumed. -/
theorem exists_expansion_of_cylinder_mean_zero (J : Finset ι)
    (g : (J → Bool) → ℝ)
    (hmean : (∫ z, g (J.restrict z) ∂coinMeasure ι) = 0) :
    ∃ φ : NonemptySupport ι →₀ ℝ, ∀ z, expansion φ z = g (J.restrict z) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_fullExpansion_of_cylinder J g
  have hempty : ψ ∅ = 0 := by
    rw [← integral_fullExpansion]
    simpa only [hψ] using hmean
  have hsupport : ∀ S ∈ ψ.support, S.Nonempty := by
    intro S hS
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    subst S
    exact Finsupp.mem_support_iff.mp hS hempty
  refine ⟨ψ.subtypeDomain Finset.Nonempty, ?_⟩
  intro z
  rw [expansion, Finsupp.sum_subtypeDomain_index
    (h := fun S a => a * walsh S z) hsupport]
  exact hψ z

end Martin.Walsh
