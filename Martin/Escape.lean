module

public import Martin.Concentration
public import Martin.Recovery

/-!
# Escape on an atomless slice

An output prefix with small cells can be predicted by a finite input
table. If the realized conditional probability of an input word were
small as well, the table could seldom be right. Conditioning on extra
initial bits does not affect this argument.
-/

@[expose] public section

namespace Martin.RandomSlice.Escape

open MeasureTheory Martin.Computability Martin.Measure Conditioning
open scoped ENNReal

variable {Y : Oracle → Oracle}

/-- A single output length makes every prefix cell small. Use the
collision probability of two independent samples, removing the null
diagonal before applying continuity from above. -/
theorem small_cells (hy : Measurable Y) (ha : ∀ y, fairCoin {z | Y z = y} = 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ n, ∀ w : Word n, fairCoin.real {z | prefixBits n (Y z) = w} < δ := by
  let μ := fairCoin.prod fairCoin
  let B := {x : Oracle × Oracle | Y x.1 ≠ Y x.2}
  have mb : MeasurableSet B :=
    (measurableSet_eq_fun (hy.comp measurable_fst) (hy.comp measurable_snd)).compl
  have hb : ∀ᵐ x ∂μ, x ∈ B := by
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae mb).mpr
    apply Filter.Eventually.of_forall
    intro z
    rw [ae_iff]
    refine measure_mono_null ?_ (ha (Y z))
    intro y h
    exact (not_not.mp h).symm
  let E := fun n => {x : Oracle × Oracle | prefixBits n (Y x.1) = prefixBits n (Y x.2)} ∩ B
  have me (n) : NullMeasurableSet (E n) μ :=
    ((measurableSet_eq_fun ((measurable_prefixBits n).comp (hy.comp measurable_fst))
      ((measurable_prefixBits n).comp (hy.comp measurable_snd))).inter mb).nullMeasurableSet
  have empty : (⋂ n, E n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h := Set.mem_iInter.mp hx
    apply (h 0).2
    funext i
    exact congrFun (h (i + 1)).1 ⟨i, Nat.lt_succ_self i⟩
  obtain ⟨n, hn⟩ := exists_measure_iInter_lt me (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hd))
    ⟨0, measure_ne_top μ _⟩ empty
  refine ⟨n, fun w => ?_⟩
  let S := {z | prefixBits n (Y z) = w}
  have sub : (S ×ˢ S) ∩ B ⊆ ⋂ i ≤ n, E i := by
    rintro ⟨x,y⟩ ⟨⟨hx, hy'⟩, h⟩
    refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ⟨?_, h⟩
    have he : prefixBits n (Y x) = prefixBits n (Y y) := Eq.trans hx (Eq.symm hy')
    funext j
    exact congrFun he ⟨j, j.isLt.trans_le hi⟩
  have he : (S ×ˢ S) ∩ B =ᵐ[μ] S ×ˢ S := by
    filter_upwards [hb] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have h := (measure_mono sub).trans_lt hn
  rw [measure_congr he, show μ = fairCoin.prod fairCoin from rfl,
    MeasureTheory.Measure.prod_prod] at h
  have ht := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (measure_ne_top _ _)
    (measure_ne_top _ _)) ENNReal.ofReal_ne_top).mpr h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  change (fairCoin S).toReal < δ
  nlinarith

private theorem table_bound (hy : Measurable Y) (r m n : ℕ) (f : Word m → Word n)
    {δ t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ w : Word n, fairCoin.real {z | prefixBits n (Y z) = w} ≤ δ) :
    fairCoin.real {z | f (prefixBits m z) = prefixBits n (Y z) ∧
      blockLaw Y r m (observation Y r z) (prefixBits m z) ≤ t} ≤ 2 ^ m * (δ * t) := by
  let A := observation Y r
  let P := blockLaw Y r m
  have hp : Law fairCoin A (prefixBits m) P := blockLaw_spec hy r m
  let D := fun w => {x : Word r × Oracle | prefixBits n x.2 = f w ∧ P x w ≤ t}
  let E := fun w => A ⁻¹' D w ∩ {z | prefixBits m z = w}
  have bound (w) : fairCoin.real (E w) ≤ δ * t := by
    have hm : MeasurableSet (D w) :=
      (measurableSet_eq_fun ((measurable_prefixBits n).comp measurable_snd) measurable_const).inter
        (measurableSet_le (hp.measurable w) measurable_const)
    have hs : A ⁻¹' D w ⊆ {z | prefixBits n (Y z) = f w} := fun _ hx => hx.1
    unfold E
    rw [← hp.conditional w _ hm]
    calc
      _ ≤ ∫ _ in A ⁻¹' D w, t ∂fairCoin :=
        setIntegral_mono_on (hp.integrable _).integrableOn (integrable_const _).integrableOn
          (hp.observation hm) (fun _ hx => hx.2)
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((measureReal_mono hs).trans (hd _)) ht
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  · rintro z ⟨hz, hm⟩
    exact Set.mem_iUnion.mpr ⟨prefixBits m z, ⟨hz.symm, hm⟩, rfl⟩
  simpa [Word] using Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)

/-- Uniformly in the conditioning prefix r, the realized mass divided
by the fair mass of the entire m-bit word tends to infinity in probability. -/
theorem mass_escape (hy : Measurable Y) (ha : ∀ y, fairCoin {z | Y z = y} = 0)
    {T ε : ℝ} (ht : 0 < T) (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ r, fairCoin.real {z |
      blockLaw Y r m (observation Y r z) (prefixBits m z) ≤ T / 2 ^ m} < ε := by
  let δ := ε / 2 / T
  obtain ⟨n, hn⟩ := small_cells hy ha (show 0 < δ by unfold δ; positivity)
  obtain ⟨N, t, ht'⟩ := exists_countableTable_error_lt (μ := fairCoin)
    ((measurable_prefixBits n).comp hy) (half_pos he)
  refine ⟨N, fun m hm r => ?_⟩
  let f := fun w : Word m => t (fun i => w ⟨i, i.isLt.trans_le hm⟩)
  have h := table_bound hy r m n f (show 0 ≤ T / 2 ^ m by positivity) (fun w => (hn w).le)
  rw [show (2 : ℝ) ^ m * (δ * (T / 2 ^ m)) = ε / 2 by unfold δ; field_simp] at h
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (measureReal_union_le _ _))
    ((add_lt_add_of_lt_of_le ht' h).trans_eq (add_halves ε))
  intro z hz
  by_cases h' : f (prefixBits m z) = prefixBits n (Y z)
  · exact Or.inr ⟨h', hz⟩
  · exact Or.inl h'


/-- The expected mass of an observation-dependent test is its actual
success probability. This is the equality behind the earlier test bound. -/
theorem test_mean {X I : Type} [MeasurableSpace X] [Fintype I]
    {A : Oracle → X} {V : Oracle → I} {P : X → I → ℝ} (hp : Law fairCoin A V P)
    (D : I → Set X) (hm : ∀ j, MeasurableSet (D j)) :
    Integrable (fun z => ∑ j, (D j).indicator (fun _ => P (A z) j) (A z)) fairCoin ∧
    (∫ z, ∑ j, (D j).indicator (fun _ => P (A z) j) (A z) ∂fairCoin) =
      fairCoin.real {z | A z ∈ D (V z)} := by
  classical
  let E := {z | A z ∈ D (V z)}
  have he : MeasurableSet E := by
    have heq : E = ⋃ j, {z | V z = j} ∩ A ⁻¹' D j := by ext z; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun j => (hp.outcomes j).inter (hp.observation (hm j))
  obtain ⟨hi, hz⟩ := hp.test D hm
  let flag := E.indicator (fun _ => (1 : ℝ))
  have hflag : Integrable flag fairCoin := (integrable_const _).indicator he
  have heq : (fun z => ∑ j, (D j).indicator (fun _ => P (A z) j) (A z)) =
      fun z => score P D (A z) (V z) + flag z := by
    funext z
    have hf : flag z = ∑ j : I, if V z = j then flag z else 0 := by simp
    rw [hf, score, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hv : V z = j
    · by_cases ha : A z ∈ D j
      · have hE : z ∈ E := by change A z ∈ D (V z); rwa [hv]
        simp [Conditioning.residual, hv, ha, flag, hE]
      · have hE : z ∉ E := by change A z ∉ D (V z); rwa [hv]
        simp [Conditioning.residual, hv, ha, flag, hE]
    · by_cases ha : A z ∈ D j <;> simp [Conditioning.residual, hv, ha]
  rw [heq]
  refine ⟨hi.add hflag, ?_⟩
  rw [integral_add hi hflag, hz]
  unfold flag
  rw [integral_indicator_const _ he]
  simp [E]

/-- A coefficient against any sign pattern. For Walsh signs this is the
Fourier coefficient of the square root of the density relative to fair coin. -/
noncomputable def coeff {m : ℕ} (P : Word m → ℝ) (χ : Word m → ℝ) :=
  ∑ w, Real.sqrt (P w / 2 ^ m) * χ w

private theorem coeff_bound {m : ℕ} {P χ : Word m → ℝ} (hn : ∀ w, 0 ≤ P w)
    (ht : ∑ w, P w = 1) (hs : ∀ w, χ w ^ 2 = 1) {τ : ℝ} (hτ : 0 < τ) :
    coeff P χ ^ 2 ≤
      ((∑ w, if P w ≤ (1 / τ) / 2 ^ m then P w else 0) + τ) * 2 := by
  let a := fun w => (if P w ≤ (1 / τ) / 2 ^ m then P w else 0) + τ * P w
  let b := fun w => 1 / (2 : ℝ) ^ m + P w
  have ha (w) : 0 ≤ a w := by unfold a; split <;> have := hn w <;> positivity
  have hb (w) : 0 ≤ b w := add_nonneg (by positivity) (hn w)
  have point (w) : (Real.sqrt (P w / 2 ^ m) * χ w) ^ 2 ≤ a w * b w := by
    rw [mul_pow, hs, mul_one, Real.sq_sqrt (div_nonneg (hn _) (by positivity)),
      show P w / 2 ^ m = P w * (1 / 2 ^ m) by ring]
    unfold a b
    split
    · exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg hτ.le (hn _)))
        (le_add_of_nonneg_right (hn _)) (by positivity)
          (add_nonneg (hn _) (mul_nonneg hτ.le (hn _)))
    · rename_i h
      have hl : 1 / (2 : ℝ) ^ m ≤ τ * P w := by
        rw [← div_le_iff₀' hτ, div_right_comm]
        exact le_of_not_ge h
      rw [zero_add, mul_comm (P w)]
      exact mul_le_mul hl (le_add_of_nonneg_left (by positivity)) (hn _) (mul_nonneg hτ.le (hn _))
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun w _ => ha w) (fun w _ => hb w) (fun w _ => point w)
  have hsum : ∑ w, b w = 2 := by
    unfold b
    rw [Finset.sum_add_distrib, ht]
    simp [Word]
    ring
  rw [hsum] at h
  unfold a at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht, mul_one] at h
  exact h

/-- Escape is uniform in the sign pattern, even when the signs vary
with the word length. No regular conditional law on the infinite fibre
or measurable selection of a small clopen cover is required. -/
theorem coeff_escape (hy : Measurable Y) (ha : ∀ y, fairCoin {z | Y z = y} = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ r (χ : Word m → ℝ), (∀ w, χ w ^ 2 = 1) →
      (∫ z, coeff (blockLaw Y r m (observation Y r z)) χ ^ 2 ∂fairCoin) < ε := by
  let τ := ε / 4
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨N, hn⟩ := mass_escape hy ha (one_div_pos.mpr hτ) hτ
  refine ⟨N, fun m hm r χ hs => ?_⟩
  let P := blockLaw Y r m
  let A := observation Y r
  let D := fun w => {x | P x w ≤ (1 / τ) / 2 ^ m}
  have hp : Law fairCoin A (prefixBits m) P := blockLaw_spec hy r m
  obtain ⟨hi, heq⟩ := test_mean hp D
    (fun w => measurableSet_le (hp.measurable w) measurable_const)
  let B := fun z => ∑ w, (D w).indicator (fun _ => P (A z) w) (A z)
  have hB : (∫ z, B z ∂fairCoin) < τ := heq.trans_lt (hn m hm r)
  have hb : Integrable B fairCoin := hi
  refine lt_of_le_of_lt (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hb.add (integrable_const τ)).mul_const 2) ?_) ?_
  · filter_upwards with z
    change coeff (P (A z)) χ ^ 2 ≤ (B z + τ) * 2
    simpa only [B, D, Set.indicator, Set.mem_ofPred_eq] using
      coeff_bound (hp.nonneg (A z)) (hp.total (A z)) hs hτ
  · change (∫ z, (B z + τ) * 2 ∂fairCoin) < ε
    rw [integral_mul_const, integral_add hb (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]
    unfold τ at *
    linarith

end Martin.RandomSlice.Escape
