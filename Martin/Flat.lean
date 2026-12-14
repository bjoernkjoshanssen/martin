module

public import Martin.Spectrum

/-!
# Approximate consistency at the upper endpoint

Fair extension leaves all the energy on the old frequencies. The
square-root distance estimate therefore compares arbitrary events
at two successive dyadic lengths, uniformly in the observation.
-/

@[expose] public section

namespace Martin.RandomSlice.Spectrum

open Martin.Walsh Martin.Computability Martin.Measure MeasureTheory
open Chain Escape SliceWalsh Upward

variable {Y : Oracle → Oracle} {m n : ℕ}

theorem lift_coeff (P : Word m → ℝ) (n : ℕ) (S : Finset (Fin m)) :
    coeff (liftLaw n P) (walsh (merge m n (S, ∅))) = coeff P (walsh S) := by
  rw [character]
  unfold coeff
  rw [← Equiv.sum_comp (Chain.split m n).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [liftLaw, combined, Equiv.apply_symm_apply, walsh_empty, mul_one]
  rw [show P u / 2 ^ n / 2 ^ (m + n) = P u / 2 ^ m / ((2 : ℝ) ^ n) ^ 2 by
    rw [pow_add]; field_simp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simp [Word]
  field_simp

theorem lift_lower (P : Word m → ℝ) (n : ℕ) (E : Event) :
    (∑ S ∈ family m E, coeff P (walsh S) ^ 2) ≤
      ∑ S ∈ family (m + n) E, coeff (liftLaw n P) (walsh S) ^ 2 := by
  classical
  let e : Finset (Fin m) ↪ Finset (Fin (m + n)) :=
    ⟨fun S => merge m n (S, ∅), fun _ _ h => congrArg Prod.fst ((merge m n).injective h)⟩
  have h (S) : raw (e S) = raw S := by
    ext i
    change i ∈ raw (merge m n (S, ∅)) ↔ _
    rw [raw_merge]
    simp [raw]
  have hs : (family m E).map e ⊆ family (m + n) E := by
    intro T ht
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h S).symm ▸ (Finset.mem_filter.mp hS).2⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_map]
  apply Finset.sum_le_sum
  intro S _
  exact le_of_eq (congrArg (fun x : ℝ => x ^ 2) (lift_coeff P n S).symm)

theorem partition (P : Word m → ℝ) (hp : ∀ i, 0 ≤ P i) (ht : ∑ i, P i = 1) (E : Event) :
    (∑ S ∈ family m E, coeff P (walsh S) ^ 2) +
    (∑ S ∈ family m (fun A => ¬ E A), coeff P (walsh S) ^ 2) = 1 := by
  classical
  unfold family
  rw [Finset.sum_filter_add_sum_filter_not]
  exact total_energy _ hp ht

theorem lift_event (P : Word m → ℝ) (hp : ∀ i, 0 ≤ P i) (ht : ∑ i, P i = 1)
    (n : ℕ) (E : Event) :
    (∑ S ∈ family (m + n) E, coeff (liftLaw n P) (walsh S) ^ 2) =
      ∑ S ∈ family m E, coeff P (walsh S) ^ 2 := by
  have hq : ∀ i, 0 ≤ liftLaw n P i := fun _ => div_nonneg (hp _) (by positivity)
  apply le_antisymm _ (lift_lower P n E)
  have h := partition P hp ht E
  have g := partition _ hq (lift_total n ht) E
  linarith only [h, g, lift_lower P n (fun A => ¬ E A)]

theorem complement (hy : Measurable Y) (r m : ℕ) (E : Event) :
    mass Y r m E + mass Y r m (fun S => ¬ E S) = 1 := by
  rw [mass_sum hy, mass_sum hy, ← Finset.sum_add_distrib, ← total hy r m]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : E (raw S) <;> simp [h]

theorem double_upper (hy : Measurable Y) (r m : ℕ) {t : ℝ} (ht : 0 < t)
    (hd : (∫ z, distSq (blockLaw Y r (m + m) (observation Y r z))
      (liftLaw m (blockLaw Y r m (observation Y r z))) ∂fairCoin) < t ^ 2)
    (E : Event) : mass Y r (m + m) E < mass Y r m E + 2 * t := by
  let P := fun z => blockLaw Y r m (observation Y r z)
  let b := fun z (S : Finset (Fin (m + m))) => coeff (liftLaw m (P z)) (walsh S)
  have hp := blockLaw_spec hy r m
  have mb (S) : Measurable fun z => b z S := by
    unfold b coeff
    apply Finset.measurable_sum
    intro i _
    exact ((((hp.measurable (Chain.split m m i).1).comp hp.observation).div_const _).div_const
      _).sqrt.mul_const _
  have hb (z) : ∑ S, b z S ^ 2 = 1 :=
    total_energy _ (fun _ => div_nonneg (hp.nonneg _ _) (by positivity)) (lift_total m (hp.total _))
  have hf (z) : (∑ S ∈ family (m + m) E, b z S ^ 2) =
      ∑ S ∈ family m E, amp Y r z S ^ 2 :=
    lift_event (P z) (hp.nonneg _) (hp.total _) m E
  have h := event_bound (fun z (S : Finset (Fin (m + m))) => amp Y r z S) b
    (amp_meas hy r) mb (amp_total hy r _) hb ht
    (by simp only [amp, b, energy_distance]; exact hd) (family (m + m) E)
  simp_rw [hf] at h
  exact h

theorem double (hy : Measurable Y) {d : ℕ → ℝ} (ho : Blocks.Ordinary Y d)
    (hd : Filter.Tendsto d Filter.atTop (nhds 0)) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ j ≥ N, ∀ r ≤ (2 : ℕ) ^ j, ∀ E,
      |mass Y r (2 ^ j + 2 ^ j) E - mass Y r (2 ^ j) E| < ε := by
  obtain ⟨N, hn⟩ := flat_extension hy ho hd (pow_pos (half_pos he) 2)
  refine ⟨N, ?_⟩
  intro j hj r hr E
  have h := double_upper hy r _ (half_pos he) (hn j hj r hr)
  rw [abs_lt]
  constructor
  · linarith only [h (fun S => ¬ E S), complement hy r (2 ^ j + 2 ^ j) E,
      complement hy r (2 ^ j) E]
  · linarith only [h E]

end Martin.RandomSlice.Spectrum
