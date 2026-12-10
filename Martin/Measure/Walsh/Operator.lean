module

public import Martin.Measure.Walsh

/-!
# Transporting the color estimate to Walsh polynomials

Reindexing a Walsh polynomial transports its finite coefficient function along
the induced map of nonempty supports.  The coefficient estimate therefore
becomes the required estimate for squared integrals.
-/

@[expose] public section

namespace Martin.Walsh

open MeasureTheory
open scoped BigOperators

variable {ι : Type*}

/-- Moving a character's finite support is the same as reindexing its input. -/
theorem walsh_map (e : ι ↪ ι) (S : Finset ι) (z : ι → Bool) :
    walsh (S.map e) z = walsh S (fun i => z (e i)) := by
  simp only [walsh, Finset.prod_map]

/-- The support embedding transports the coefficient function of a polynomial. -/
theorem expansion_embDomain (e : ι ≃ ι) (φ : NonemptySupport ι →₀ ℝ)
    (z : ι → Bool) :
    expansion (φ.embDomain (supportMap e)) z = expansion φ (fun i => z (e i)) := by
  unfold expansion
  rw [Finsupp.sum_embDomain]
  change (φ.sum fun S a => a * walsh (S.val.map e.toEmbedding) z) = _
  simp only [walsh_map, Equiv.toEmbedding_apply]

/-- Summing the transported coefficients sums the 64 reindexed polynomials. -/
theorem expansion_colorOperator (σ : Fin 64 → ι ≃ ι)
    (φ : NonemptySupport ι →₀ ℝ) (z : ι → Bool) :
    expansion (Combinatorics.colorOperator (fun s => supportMap (σ s)) φ) z =
      ∑ s : Fin 64, expansion φ (fun i => z (σ s i)) := by
  classical
  unfold Combinatorics.colorOperator
  change (∑ s : Fin 64, φ.embDomain (supportMap (σ s))).sum
    (fun S a => a * walsh S.val z) = _
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)]
  exact Finset.sum_congr rfl (fun s _ => expansion_embDomain (σ s) φ z)

/-- The finite-support color estimate bounds the squared integral of a sum of
64 reindexed mean-zero Walsh polynomials. -/
theorem integral_shuffle_sum_sq_le
    (color : NonemptySupport ι → Fin 64) (σ : Fin 64 → ι ≃ ι)
    (rule : ∀ s S, color (supportMap (σ s) S) = s ↔ color S ≠ s)
    (φ : NonemptySupport ι →₀ ℝ) :
    (∫ z, (∑ s : Fin 64, expansion φ (fun i => z (σ s i))) ^ 2 ∂coinMeasure ι) ≤
      252 * ∫ z, (expansion φ z) ^ 2 ∂coinMeasure ι := by
  simp_rw [← expansion_colorOperator, integral_expansion_sq]
  exact Combinatorics.energy_colorOperator_le color
    (fun s => supportMap (σ s)) rule φ

end Martin.Walsh
