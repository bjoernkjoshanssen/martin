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
  have he := Fintype.prod_add (fun i => Martin.Walsh.sign (x i) * Martin.Walsh.sign (y i))
    (fun _ => (1 : ℝ))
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
    ring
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

open Martin.Measure Conditioning

variable {Y T : Oracle → Oracle}

/-- A change of conditioning controls every Walsh coefficient at once.
The upper endpoint can be arbitrarily large compared to the lower one. -/
theorem energy_change (hy : Measurable Y) (ht : MeasurePreserving T fairCoin fairCoin)
    (hr : ∀ z, Equivalent (Y z) (Y (T z))) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ r ≥ N, PermutesPrefix T r → ∀ m (d : Word m ≃ Word m),
      (∀ z, d (prefixBits m z) = prefixBits m (T z)) →
      (∫ z, ∑ S : Finset (Fin m),
        (coeff (blockLaw Y r m (observation Y r z)) (walsh S) -
         coeff (blockLaw Y r m (observation Y r (T z)) ∘ d) (walsh S)) ^ 2 ∂fairCoin) < ε := by
  obtain ⟨N, hn⟩ := change_of_conditioning (μ := fairCoin) hy (hy.comp ht.measurable) hr
    (half_pos he) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨N, ?_⟩
  rintro r hnr ⟨a, ha⟩ m d hd
  let e := Equiv.prodCongr a (Equiv.refl Oracle)
  have hem : Measurable e :=
    ((measurable_of_finite a).comp measurable_fst).prodMk measurable_snd
  have hei : Measurable e.symm :=
    ((measurable_of_finite a.symm).comp measurable_fst).prodMk measurable_snd
  have hobs (z) : e (observation (Y ∘ T) r z) = observation Y r (T z) :=
    Prod.ext (ha z) rfl
  have hp := blockLaw_spec hy r m
  have hq := hp.pullback (U := prefixBits m) ht e hem hei d
    (measurable_observation (hy.comp ht.measurable) r) hobs hd
  let g := fun w : Word r => fun i : Fin N => w (Fin.castLE hnr i)
  have h := (hn (prefixBits r) g (measurable_of_finite g) (fun _ => rfl)
    (prefixBits m) _ _ hp hq).1
  have hi := integrable_finsetSum Finset.univ fun i _ =>
    ((hp.integrable i).sub (hq.integrable i)).abs
  simp_rw [energy_distance]
  refine lt_of_le_of_lt (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun i _ => sq_nonneg _)
    hi ?_) ((div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp h)
  filter_upwards with z
  apply Finset.sum_le_sum
  intro i _
  change (Real.sqrt (blockLaw Y r m (observation Y r z) i) -
    Real.sqrt (blockLaw Y r m (observation Y r (T z)) (d i))) ^ 2 ≤
    |blockLaw Y r m (observation Y r z) i -
      blockLaw Y r m (e (observation (Y ∘ T) r z)) (d i)|
  rw [hobs]
  exact root_le (hp.nonneg _ _) (hp.nonneg _ _)

/-- Every fixed finite collection of frequencies loses all its mass.
The collection may vary with m as long as its size stays bounded. -/
theorem bounded_family_escape (hy : Measurable Y) (ha : ∀ y, fairCoin {z | Y z = y} = 0)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ r (A : Finset (Finset (Fin m))), A.card ≤ k →
      (∫ z, ∑ S ∈ A, coeff (blockLaw Y r m (observation Y r z)) (walsh S) ^ 2
        ∂fairCoin) < ε := by
  let δ := ε / (k + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hn⟩ := coeff_escape hy ha hd
  refine ⟨N, ?_⟩
  intro m hm r A hk
  let P := fun z => blockLaw Y r m (observation Y r z)
  have hp := blockLaw_spec hy r m
  have hi (S : Finset (Fin m)) : Integrable (fun z => coeff (P z) (walsh S) ^ 2) fairCoin := by
    have h : Measurable (fun z => coeff (P z) (walsh S)) := by
      unfold coeff
      apply Finset.measurable_sum
      intro i _
      exact (((hp.measurable i).comp hp.observation).div_const _).sqrt.mul_const _
    apply Integrable.of_bound (h.pow_const 2).aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun s => coeff (P z) (walsh s) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ S)).trans_eq
      (total_energy _ (hp.nonneg _) (hp.total _))
  rw [integral_finsetSum A (fun S _ => hi S)]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun S _ => (hn m hm r (walsh S) (walsh_sq S)).le) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hk' : (A.card : ℝ) < k + 1 := by exact_mod_cast Nat.lt_succ_of_le hk
  exact (mul_lt_mul_of_pos_right hk' hd).trans_eq (by unfold δ; field_simp)

/-- A small mean squared distance controls the mass of every event in
frequency space, with no restriction on the size of the event. -/
theorem event_bound {I : Type} [Fintype I] (a b : Oracle → I → ℝ)
    (ma : ∀ i, Measurable fun z => a z i) (mb : ∀ i, Measurable fun z => b z i)
    (ha : ∀ z, ∑ i, a z i ^ 2 = 1) (hb : ∀ z, ∑ i, b z i ^ 2 = 1)
    {t : ℝ} (ht : 0 < t)
    (hd : (∫ z, ∑ i, (a z i - b z i) ^ 2 ∂fairCoin) < t ^ 2)
    (A : Finset I) :
    (∫ z, ∑ i ∈ A, a z i ^ 2 ∂fairCoin) <
      (∫ z, ∑ i ∈ A, b z i ^ 2 ∂fairCoin) + 2 * t := by
  let D := fun z => ∑ i, (a z i - b z i) ^ 2
  have hD : Integrable D fairCoin := by
    have hm : Measurable D := by
      apply Finset.measurable_sum
      intro i _
      exact ((ma i).sub (mb i)).pow_const 2
    apply Integrable.of_bound hm.aestronglyMeasurable 4
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D z from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hi (i) : (a z i - b z i) ^ 2 ≤ 2 * a z i ^ 2 + 2 * b z i ^ 2 := by
      nlinarith [sq_nonneg (a z i + b z i)]
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]
    norm_num
  let B := fun z => ∑ i ∈ A, b z i ^ 2
  have hB : Integrable B fairCoin := by
    have hm : Measurable B := by
      apply Finset.measurable_sum
      intro i _
      exact (mb i).pow_const 2
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ B z from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun i _ _ => sq_nonneg (b z i))).trans_eq (hb z)
  refine lt_of_le_of_lt (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((hB.add (integrable_const t)).add (hD.div_const t)) ?_) ?_
  · filter_upwards with z
    change (∑ i ∈ A, a z i ^ 2) ≤ B z + t + D z / t
    have hi (i) : a z i ^ 2 ≤ b z i ^ 2 + t * a z i ^ 2 + (a z i - b z i) ^ 2 / t := by
      rw [← sub_le_iff_le_add', le_div_iff₀ ht]
      nlinarith [sq_nonneg (t * a z i - (a z i - b z i)),
        mul_nonneg ht.le (sq_nonneg (a z i - b z i))]
    refine (Finset.sum_le_sum (s := A) fun i _ => hi i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have h₁ : (∑ i ∈ A, a z i ^ 2) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun i _ _ => sq_nonneg (a z i))).trans_eq (ha z)
    have h₂ : (∑ i ∈ A, (a z i - b z i) ^ 2) ≤ D z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => sq_nonneg _)
    exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_right ht.le h₁))
      (div_le_div_of_nonneg_right h₂ ht.le)
  · change (∫ z, B z + t + D z / t ∂fairCoin) < (∫ z, B z ∂fairCoin) + 2 * t
    have hi : Integrable (fun z => B z + t) fairCoin := hB.add (integrable_const t)
    rw [integral_add hi (hD.div_const t),
      integral_add hB (integrable_const _), integral_const, integral_div]
    simp only [probReal_univ, one_smul]
    have h : (∫ z, D z ∂fairCoin) / t < t := (div_lt_iff₀ ht).mpr (by rw [← sq]; exact hd)
    linarith

noncomputable def energy (Y : Oracle → Oracle) (r : ℕ) (A : Finset (Finset (Fin m))) :=
  ∫ z, ∑ S ∈ A, coeff (blockLaw Y r m (observation Y r z)) (walsh S) ^ 2 ∂fairCoin

/-- Approximate invariance for every frequency event under the dual
permutation. Only the lower endpoint needs to exceed a fixed cutoff. -/
theorem event_change (hy : Measurable Y) (ht : MeasurePreserving T fairCoin fairCoin)
    (hr : ∀ z, Equivalent (Y z) (Y (T z))) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ r ≥ N, PermutesPrefix T r → ∀ m (d : Word m ≃ Word m),
      (∀ z, d (prefixBits m z) = prefixBits m (T z)) →
      ∀ σ : Finset (Fin m) ≃ Finset (Fin m), (∀ S w, walsh (σ S) (d w) = walsh S w) →
      ∀ A, energy Y r A < energy Y r (A.map σ.toEmbedding) + ε := by
  obtain ⟨N, hn⟩ := energy_change hy ht hr (pow_pos (half_pos he) 2)
  refine ⟨N, ?_⟩
  intro r hnr hp m d hd σ hσ A
  let P := fun z => blockLaw Y r m (observation Y r z)
  let a := fun z (S : Finset (Fin m)) => coeff (P z) (walsh S)
  have h := blockLaw_spec hy r m
  have ma (S) : Measurable fun z => a z S := by
    unfold a coeff
    apply Finset.measurable_sum
    intro w _
    exact (((h.measurable w).comp h.observation).div_const _).sqrt.mul_const _
  have ha (z) : ∑ S, a z S ^ 2 = 1 := total_energy _ (h.nonneg _) (h.total _)
  have hb (z) : ∑ S, a (T z) (σ S) ^ 2 = 1 :=
    (Equiv.sum_comp σ (fun S => a (T z) S ^ 2)).trans (ha _)
  have hc (z S) : coeff (P (T z) ∘ d) (walsh S) = a (T z) (σ S) := by
    unfold a coeff
    conv_rhs => rw [← Equiv.sum_comp d]
    simp only [Function.comp_apply, hσ]
  have H := hn r hnr hp m d hd
  change (∫ z, ∑ S, (a z S - coeff (P (T z) ∘ d) (walsh S)) ^ 2 ∂fairCoin) < _ at H
  simp_rw [hc] at H
  have hh := event_bound a (fun z S => a (T z) (σ S)) ma
    (fun S => (ma (σ S)).comp ht.measurable) ha hb (half_pos he) H A
  have hm : Measurable fun z => ∑ S ∈ A, a z (σ S) ^ 2 := by
    apply Finset.measurable_sum
    intro S _
    exact (ma (σ S)).pow_const 2
  have hi := integral_map (μ := fairCoin) ht.measurable.aemeasurable hm.aestronglyMeasurable
  rw [ht.map_eq] at hi
  rw [← hi, show 2 * (ε / 2) = ε by ring] at hh
  unfold energy
  simp_rw [Finset.sum_map]
  exact hh

end Martin.RandomSlice.SliceWalsh
