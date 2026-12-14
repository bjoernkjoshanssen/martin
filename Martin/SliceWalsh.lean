module

public import Martin.BlockChain

/-!
# Finite Walsh energy of square roots of probabilities

Summing over the frequencies of an initial segment is Parseval on that
segment. Combined with the conditional factorization, this gives the
prefix-deletion identity of Section 6.
-/

@[expose] public section

namespace Martin.RandomSlice.SliceWalsh

open Martin.Walsh Martin.Computability MeasureTheory Chain Escape

variable {m n : ℕ}

theorem orthogonal (x y : Word m) :
    (∑ S : Finset (Fin m), walsh S x * walsh S y) = if x = y then (2 : ℝ) ^ m else 0 := by
  by_cases h : x = y
  · subst y
    simp [← sq, walsh_sq]
  rw [ite_eq_right h]
  have he := Fintype.prod_add (fun i => Martin.Walsh.sign (x i) * Martin.Walsh.sign (y i)) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib] at he
  change (∑ S, (∏ i ∈ S, Martin.Walsh.sign (x i)) * ∏ i ∈ S, Martin.Walsh.sign (y i)) = _
  rw [← he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases hx : x i <;> cases hy : y i <;> simp_all [Martin.Walsh.sign]

noncomputable def transform (v : Word m → ℝ) (S : Finset (Fin m)) :=
  Real.sqrt (1 / (2 : ℝ) ^ m) * ∑ x, v x * walsh S x

theorem parseval (v : Word m → ℝ) :
    ∑ S, transform v S ^ 2 = ∑ x, v x ^ 2 := by
  have h (x : Word m) : (∑ S, (v x * walsh S x) * ∑ y, v y * walsh S y) =
      2 ^ m * v x ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hxy (y : Word m) : (∑ S, v x * walsh S x * (v y * walsh S y)) =
        v x * v y * (if x = y then (2 : ℝ) ^ m else 0) := by
      rw [← orthogonal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring
    simp_rw [hxy]
    simp [mul_ite]
    <;> ring
  unfold transform
  simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 2 ^ m)]
  rw [← Finset.mul_sum]
  have hh (S : Finset (Fin m)) : (∑ x, v x * walsh S x) ^ 2 =
      ∑ x, v x * walsh S x * ∑ y, v y * walsh S y := by rw [sq, Finset.sum_mul]
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [← Finset.mul_sum]
  field_simp

theorem coeff_eq (P : Word m → ℝ) (S : Finset (Fin m)) :
    coeff P (walsh S) = transform (fun x => Real.sqrt (P x)) S := by
  unfold coeff transform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [show P x / 2 ^ m = (1 / 2 ^ m) * P x by ring, Real.sqrt_mul (by positivity), mul_assoc]

theorem total_energy (P : Word m → ℝ) (hn : ∀ x, 0 ≤ P x) (ht : ∑ x, P x = 1) :
    ∑ S : Finset (Fin m), coeff P (walsh S) ^ 2 = 1 := by
  simp_rw [coeff_eq]
  rw [parseval]
  simp_rw [Real.sq_sqrt (hn _)]
  exact ht

/-- The Walsh transform preserves the endpoint distance. -/
theorem energy_distance (P Q : Word m → ℝ) :
    (∑ S : Finset (Fin m), (coeff P (walsh S) - coeff Q (walsh S)) ^ 2) = distSq P Q := by
  have h (S : Finset (Fin m)) : coeff P (walsh S) - coeff Q (walsh S) =
      transform (fun x => Real.sqrt (P x) - Real.sqrt (Q x)) S := by
    rw [coeff_eq, coeff_eq]
    simp only [transform, sub_mul, Finset.sum_sub_distrib, mul_sub]
  simp_rw [h]
  exact parseval _

/-- A head character times a test of the tail. -/
noncomputable def combined (S : Finset (Fin m)) (χ : Word n → ℝ) (w : Word (m + n)) :=
  walsh S (Chain.split m n w).1 * χ (Chain.split m n w).2

theorem separate (P : Word (m + n) → ℝ) (S : Finset (Fin m)) (χ : Word n → ℝ) :
    coeff P (combined S χ) = transform (fun u => partialCoeff P u χ) S := by
  unfold coeff transform
  rw [← Equiv.sum_comp (Chain.split m n).symm, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  unfold partialCoeff coeff
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [combined, Equiv.apply_symm_apply]
  change Real.sqrt (P (Fin.append u v) / 2 ^ (m + n)) * (walsh S u * χ v) = _
  rw [show P (Fin.append u v) / 2 ^ (m + n) =
    1 / 2 ^ m * (P (Fin.append u v) / 2 ^ n) by rw [pow_add]; field_simp,
    Real.sqrt_mul (by positivity)]
  ring

/-- Deleting all head frequencies leaves the conditional tail energy.
The initial conditioning can itself include an earlier prefix of length r. -/
theorem deletion {Y : Oracle → Oracle} (hy : Measurable Y) {r : ℕ} (hr : r ≤ m)
    (χ : Word n → ℝ) (hs : ∀ v, χ v ^ 2 = 1) :
    (∫ z, ∑ S : Finset (Fin m),
      coeff (blockLaw Y r (m + n) (observation Y r z)) (combined S χ) ^ 2 ∂fairCoin) =
    ∫ z, partialCoeff (blockLaw Y m (m + n) (observation Y m z))
      (Martin.Measure.prefixBits m z) χ ^ 2 ∂fairCoin := by
  simp_rw [separate, parseval]
  exact delete_prefix hy hr χ hs

end Martin.RandomSlice.SliceWalsh
