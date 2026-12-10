module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic

/-!
# The finite-support color bound

This is the purely algebraic estimate in Lemma 6.1 of the proposed
countable-to-one argument. It does not assume any measure theory,
computability theory, or determinacy.
-/

open scoped BigOperators

@[expose] public section

namespace Martin.Combinatorics

variable {X : Type*}

/-- The squared Euclidean norm of finitely supported real coefficients. -/
noncomputable def energy (φ : X →₀ ℝ) : ℝ :=
  φ.sum fun _ a => a ^ 2

/-- Add the pushforwards of a coefficient function along 64 injections. -/
noncomputable def colorOperator (σ : Fin 64 → X ↪ X) (φ : X →₀ ℝ) : X →₀ ℝ :=
  ∑ s, φ.embDomain (σ s)

private theorem sum_embDomain_on
    (e : X ↪ X) (φ : X →₀ ℝ) (S : Finset X)
    (hS : (φ.embDomain e).support ⊆ S) (P : X → Prop) [DecidablePred P] :
    (∑ y ∈ S, if P y then (φ.embDomain e y) ^ 2 else 0) =
      ∑ x ∈ φ.support, if P (e x) then (φ x) ^ 2 else 0 := by
  classical
  calc
    _ = ∑ y ∈ (φ.embDomain e).support,
        if P y then (φ.embDomain e y) ^ 2 else 0 := by
      symm
      apply Finset.sum_subset hS
      intro y _ hy
      simp [Finsupp.notMem_support_iff.mp hy]
    _ = _ := by
      simp only [Finsupp.support_embDomain, Finset.sum_map,
        Finsupp.embDomain_apply_self]

private theorem pointwise_color_bound (a : Fin 64 → ℝ) (r : Fin 64) :
    (∑ s, a s) ^ 2 ≤ 2 * (a r) ^ 2 +
      126 * ∑ s ∈ Finset.univ.erase r, (a s) ^ 2 := by
  classical
  have hc := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ.erase r) (f := a)
  have hn : (Finset.univ.erase r).card = 63 := by simp
  rw [hn] at hc
  norm_num only at hc
  have hs : (∑ s, a s) = a r + ∑ s ∈ Finset.univ.erase r, a s := by
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
  rw [hs]
  nlinarith [sq_nonneg (a r - ∑ s ∈ Finset.univ.erase r, a s)]

/-- The color rule bounds the squared norm by `252 = 4 * 63`.

The coefficients may be indexed by any type. No finiteness or countability
assumption on the ambient index type is needed: only the coefficient
function has finite support.
-/
theorem energy_colorOperator_le
    (color : X → Fin 64) (σ : Fin 64 → X ↪ X)
    (rule : ∀ s x, color (σ s x) = s ↔ color x ≠ s)
    (φ : X →₀ ℝ) :
    energy (colorOperator σ φ) ≤ 252 * energy φ := by
  classical
  let S : Finset X := Finset.univ.biUnion fun s => (φ.embDomain (σ s)).support
  have hS (s : Fin 64) : (φ.embDomain (σ s)).support ⊆ S := by
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hy⟩
  let a : Fin 64 → X → ℝ := fun s y => φ.embDomain (σ s) y
  have hdiag : (∑ y ∈ S, (a (color y) y) ^ 2) = 63 * energy φ := by
    calc
      _ = ∑ y ∈ S, ∑ s : Fin 64, if color y = s then (a s y) ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        simp
      _ = ∑ s : Fin 64, ∑ y ∈ S, if color y = s then (a s y) ^ 2 else 0 :=
        Finset.sum_comm
      _ = ∑ s : Fin 64, ∑ x ∈ φ.support,
          if color (σ s x) = s then (φ x) ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        exact sum_embDomain_on (σ s) φ S (hS s) (fun y => color y = s)
      _ = ∑ x ∈ φ.support, ∑ s : Fin 64,
          if color x ≠ s then (φ x) ^ 2 else 0 := by
        simp_rw [rule]
        exact Finset.sum_comm
      _ = 63 * energy φ := by
        simp [energy, Finsupp.sum, Finset.sum_ite, Finset.filter_ne,
          Finset.mul_sum]
  have htotal : (∑ y ∈ S, ∑ s : Fin 64, (a s y) ^ 2) = 64 * energy φ := by
    rw [Finset.sum_comm]
    have he (s : Fin 64) : (∑ y ∈ S, (a s y) ^ 2) = energy φ := by
      simpa [a, energy, Finsupp.sum] using
        sum_embDomain_on (σ s) φ S (hS s) (fun _ => True)
    simp_rw [he]
    simp
  have hoff : (∑ y ∈ S, ∑ s ∈ Finset.univ.erase (color y), (a s y) ^ 2) =
      energy φ := by
    have hsplit :
        (∑ y ∈ S, ∑ s ∈ Finset.univ.erase (color y), (a s y) ^ 2) +
        (∑ y ∈ S, (a (color y) y) ^ 2) =
        ∑ y ∈ S, ∑ s : Fin 64, (a s y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_erase_add _ _ (Finset.mem_univ (color y))
    rw [hdiag, htotal] at hsplit
    linarith
  have hop : (colorOperator σ φ).support ⊆ S := by
    intro y hy
    have he : (∑ s : Fin 64, a s y) ≠ 0 := by
      simpa only [colorOperator, Finsupp.mem_support_iff,
        Finsupp.finsetSum_apply, a] using hy
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact hS s (Finsupp.mem_support_iff.mpr hs)
  calc
    energy (colorOperator σ φ) = ∑ y ∈ S, (∑ s : Fin 64, a s y) ^ 2 := by
      unfold energy
      rw [Finsupp.sum]
      calc
        _ = ∑ y ∈ S, (colorOperator σ φ y) ^ 2 := by
          apply Finset.sum_subset hop
          intro y _ hy
          simp [Finsupp.notMem_support_iff.mp hy]
        _ = _ := by simp [colorOperator, a]
    _ ≤ ∑ y ∈ S, (2 * (a (color y) y) ^ 2 +
        126 * ∑ s ∈ Finset.univ.erase (color y), (a s y) ^ 2) := by
      apply Finset.sum_le_sum
      intro y _
      exact pointwise_color_bound (fun s => a s y) (color y)
    _ = 252 * energy φ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hdiag, hoff]
      ring

end Martin.Combinatorics
