module

public import Martin.BinaryGap

/-!
# Concentration of block gains

Choose a zero of the expected clipped displacement. Uniformly small variance
then controls the original gain around this centre. The exponential lower
tail allows the centre to be replaced by its positive part.
-/

@[expose] public section

namespace Martin.RandomSlice

open MeasureTheory Martin.Computability BinaryGap

private theorem clip_bound (c x : ℝ) : ‖clip c x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem centre_exists {Y : Oracle → Oracle} (hy : Measurable Y) (p q : ℕ) :
    ∃ c : ℝ, c ≤ q ∧ (∫ z, clip c (blockGain Y p (p + q) z) ∂fairCoin) = 0 := by
  let H := blockGain Y p (p + q)
  have hm : Measurable H := measurable_blockGain hy _ _
  let F := fun c : ℝ => fun z => clip c (H z)
  have mf (c) : Measurable (F c) := by unfold F clip; fun_prop
  have hi (c) : Integrable (F c) fairCoin :=
    Integrable.of_bound (mf c).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => clip_bound c (H z))
  let g := fun c => ∫ z, F c z ∂fairCoin
  have hg : Continuous g :=
    continuous_of_dominated (F := F) (bound := fun _ => 1)
      (fun c => (mf c).aestronglyMeasurable)
      (fun c => Filter.Eventually.of_forall fun z => clip_bound c (H z))
      (integrable_const _) (Filter.Eventually.of_forall fun z => by unfold F clip; fun_prop)
  have hq : g q ≤ 0 := by
    apply integral_nonpos
    intro z
    have hx : H z ≤ q := by simpa [H] using blockGain_le hy p (p + q) z
    exact max_le (by norm_num) (min_le_of_right_le (sub_nonpos.mpr hx))
  let S := {z | H z ≤ -1}
  have hs : MeasurableSet S := measurableSet_le hm measurable_const
  have ht : fairCoin.real S ≤ 1 / 2 := by
    simpa [S, H, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div] using
      blockGain_lower_tail hy p q 1
  have hleft : 0 ≤ g (-2) := by
    have hi' : Integrable (S.indicator (fun _ => (2 : ℝ))) fairCoin :=
      (integrable_const _).indicator hs
    calc
      0 ≤ ∫ z, (1 : ℝ) - S.indicator (fun _ => (2 : ℝ)) z ∂fairCoin := by
        rw [integral_sub (integrable_const _) hi', integral_const, integral_indicator_const _ hs]
        simp only [probReal_univ, smul_eq_mul]
        linarith
      _ ≤ g (-2) := by
        apply integral_mono ((integrable_const _).sub hi') (hi (-2))
        intro z
        change 1 - S.indicator (fun _ => (2 : ℝ)) z ≤ max (-1) (min 1 (H z - -2))
        by_cases h : z ∈ S
        · rw [Set.indicator_of_mem h]
          exact le_max_of_le_left (by norm_num)
        · have hz : -1 < H z := lt_of_not_ge h
          rw [Set.indicator_of_notMem h]
          exact le_max_of_le_right (le_min (by norm_num) (by linarith))
  obtain ⟨c, hc, hzero⟩ := intermediate_value_Icc' (show (-2 : ℝ) ≤ q by
    linarith [Nat.cast_nonneg (α := ℝ) q]) hg.continuousOn (show 0 ∈ Set.Icc (g q) (g (-2))
      from ⟨hq, hleft⟩)
  exact ⟨c, hc.2, hzero⟩

private theorem unclip {H : Oracle → ℝ} (hm : Measurable H) {c : ℝ}
    (hc : (∫ z, clip c (H z) ∂fairCoin) = 0)
    {r ε : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hv : variance (fun z => clip c (H z)) < r ^ 2 * ε) :
    fairCoin.real {z | r ≤ |H z - c|} < ε := by
  let F := fun z => clip c (H z)
  have hf : Measurable F := by unfold F clip; fun_prop
  have hi : Integrable (fun z => F z ^ 2) fairCoin := by
    apply Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 1
    filter_upwards [] with z
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (clip_bound _ _)
  have hs : {z | r ≤ |H z - c|} ⊆ {z | r ^ 2 ≤ F z ^ 2} := by
    intro z hz
    change r ≤ |H z - c| at hz
    change r ^ 2 ≤ (max (-1) (min 1 (H z - c))) ^ 2
    rw [← sq_abs (max (-1) (min 1 (H z - c)))]
    apply pow_le_pow_left₀ hr.le _ 2
    by_contra! h
    rw [abs_lt] at h
    apply (not_lt_of_ge hz)
    rw [abs_lt]
    simp only [min_def, max_def] at h
    grind
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun z => sq_nonneg (F z)) hi (r ^ 2)
  unfold variance at hv
  simp only [hc, sub_zero] at hv
  exact (measureReal_mono hs).trans_lt (lt_of_mul_lt_mul_left (h.trans_lt hv) (sq_nonneg _))

/-- Lemma 4, uniform over all lengths q of the unknown block.
The deterministic centres are chosen before either error tolerance. -/
theorem block_concentration {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) (b : Oracle) :
    ∃ d : ℕ → ℕ → ℝ, (∀ (p q : ℕ), d p q ∈ Set.Icc 0 (q : ℝ)) ∧
      ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∃ n, ∀ p ≥ n, ∀ q,
        fairCoin.real {z | τ ≤ |blockGain (fun x => f (join b x)) p (p + q) z - d p q|} < ε := by
  let Y := fun x => f (join b x)
  have hy : Measurable Y := hf.comp (measurable_join measurable_const measurable_id)
  choose c hcu hcz using centre_exists hy
  refine ⟨fun p q => max 0 (c p q), fun p q =>
    ⟨le_max_left _ _, max_le (Nat.cast_nonneg _) (hcu p q)⟩, ?_⟩
  intro ε τ he ht
  let r := min 1 (τ / 3)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have hrτ : r ≤ τ / 3 := min_le_right _ _
  let a := Real.exp (-r * Real.log 2)
  have ha : a < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) (Real.log_pos (by norm_num)))
  have hδ : 0 < min ε (1 - a) := lt_min he (sub_pos.mpr ha)
  obtain ⟨n, hn⟩ := clipped_gain_variance hf hi b (mul_pos (sq_pos_of_pos hr) hδ)
  refine ⟨n, ?_⟩
  intro p hp q
  let H := blockGain Y p (p + q)
  let E := {z | r ≤ |H z - c p q|}
  have hE : fairCoin.real E < min ε (1 - a) :=
    unclip (measurable_blockGain hy _ _) (hcz p q) hr hr' (hn p hp (p + q) (c p q))
  have lower : -2 * r ≤ c p q := by
    by_contra! hneg
    let B := {z | H z ≤ -r}
    have hB : fairCoin.real B ≤ a := blockGain_lower_tail hy p q r
    have cover : Set.univ ⊆ E ∪ B := by
      intro z _
      by_cases hz : H z ≤ -r
      · exact Or.inr hz
      · exact Or.inl (le_trans (by linarith : r ≤ H z - c p q) (le_abs_self _))
    have hu := (measureReal_mono (μ := fairCoin) cover).trans (measureReal_union_le _ _)
    rw [probReal_univ] at hu
    linarith [hE.trans_le (min_le_right _ _)]
  refine lt_of_le_of_lt (measureReal_mono ?_) (hE.trans_le (min_le_left _ _))
  intro z hz
  change τ ≤ |H z - max 0 (c p q)| at hz
  change r ≤ |H z - c p q|
  by_contra! hn'
  rw [abs_lt] at hn'
  apply (not_lt_of_ge hz)
  rw [abs_lt, max_def]
  split <;> constructor <;> linarith

/-- Section 4, deterministic part. Once the doubling error tends to
zero, any excursion bounded away from zero forces permanent growth. -/
theorem gain_dichotomy (d : ℕ → ℝ)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ j ≥ n, 2 * d j ≤ d (j + 1) + ε) :
    (∀ ε : ℝ, 0 < ε → ∃ n, ∀ j ≥ n, d j < ε) ∨
      ∃ c : ℝ, 0 < c ∧ ∃ n, ∀ j ≥ n, c * 2 ^ j ≤ d j := by
  by_cases h : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ j ≥ n, d j < ε
  · exact Or.inl h
  push Not at h
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨n, hn⟩ := hstep (ε / 2) (by positivity)
  obtain ⟨k, hk, hdk⟩ := h n
  let c := ε / 2 / 2 ^ k
  have hc : 0 < c := by unfold c; positivity
  refine Or.inr ⟨c, hc, k, ?_⟩
  intro j hj
  have aux : c * 2 ^ j + ε / 2 ≤ d j := by
    induction j, hj using Nat.le_induction with
    | base =>
      unfold c
      rw [div_mul_cancel₀ _ (by positivity)]
      linarith
    | succ j hj ih =>
      rw [pow_succ]
      linarith [hn j (hk.trans hj)]
  linarith

namespace Conditioning

variable {Ω X I : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype I]
  {μ : MeasureTheory.Measure Ω} [IsProbabilityMeasure μ] {A : Ω → X} {V : Ω → I}
  {P : X → I → ℝ}

/-- Likelihood comparison against any family of acceptance sets.
A bound on conditional mass at every observation bounds the event. -/
theorem Law.test_bound (hp : Law μ A V P)
    (D : I → Set X) (hm : ∀ j, MeasurableSet (D j)) {t : ℝ}
    (ht : ∀ x, (∑ j, (D j).indicator (fun _ => P x j) x) ≤ t) :
    μ.real {z | A z ∈ D (V z)} ≤ t := by
  classical
  let E := {z | A z ∈ D (V z)}
  have he : MeasurableSet E := by
    have heq : E = ⋃ j, {z | V z = j} ∩ A ⁻¹' D j := by ext z; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun j => (hp.outcomes j).inter (hp.observation (hm j))
  obtain ⟨hi, hz⟩ := hp.test D hm
  let flag := E.indicator (fun _ => (1 : ℝ))
  have hflag : Integrable flag μ := (integrable_const _).indicator he
  have h : (∫ z, score P D (A z) (V z) + flag z ∂μ) ≤ ∫ _ : Ω, t ∂μ := by
    apply integral_mono (hi.add hflag) (integrable_const _)
    intro z
    change score P D (A z) (V z) + flag z ≤ t
    refine le_trans (le_of_eq ?_) (ht (A z))
    have hf : flag z = ∑ j : I, if V z = j then flag z else 0 := by simp
    rw [hf, score, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hv : V z = j
    · by_cases ha : A z ∈ D j
      · have hE : z ∈ E := by change A z ∈ D (V z); rwa [hv]
        simp [residual, hv, ha, flag, hE]
      · have hE : z ∉ E := by change A z ∉ D (V z); rwa [hv]
        simp [residual, hv, ha, flag, hE]
    · by_cases ha : A z ∈ D j <;> simp [residual, hv, ha]
  rw [integral_add hi hflag, hz, integral_const] at h
  unfold flag at h
  rw [integral_indicator_const _ he] at h
  simpa [E] using h

/-- Given the longer observation A, the two projections identify the
target. The competing probabilities need only be normalized. In particular
they may come from a coarser observation, with no independence assumption. -/
theorem Law.product_bound {J K : Type} [Fintype J] [Fintype K]
    (hp : Law μ A V P) (R : X → J → ℝ) (S : X → K → ℝ)
    (mr : ∀ i, Measurable fun x => R x i) (ms : ∀ k, Measurable fun x => S x k)
    (nr : ∀ x i, 0 ≤ R x i) (ns : ∀ x k, 0 ≤ S x k)
    (tr : ∀ x, ∑ i, R x i = 1) (ts : ∀ x, ∑ k, S x k = 1)
    (π : I → J × K) (C : I → Set X) (mc : ∀ j, MeasurableSet (C j))
    (ok : ∀ z, A z ∈ C (V z)) (hinj : ∀ x, Set.InjOn π {j | x ∈ C j})
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {z | P (A z) (V z) ≤ t * (R (A z) (π (V z)).1 * S (A z) (π (V z)).2)} ≤ t := by
  classical
  let w := fun x (u : J × K) => R x u.1 * S x u.2
  let D := fun j => C j ∩ {x | P x j ≤ t * w x (π j)}
  have md (j) : MeasurableSet (D j) := (mc j).inter
    (measurableSet_le (hp.measurable j) (measurable_const.mul ((mr _).mul (ms _))))
  refine le_trans (measureReal_mono (fun z hz => show A z ∈ D (V z) from ⟨ok z, hz⟩))
    (hp.test_bound D md ?_)
  intro x
  let L := Finset.univ.filter fun j => x ∈ D j
  have inj : Set.InjOn π L := (hinj x).mono fun j hj => (Finset.mem_filter.mp hj).2.1
  have total : (∑ u, w x u) = 1 := by
    unfold w
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ts, mul_one, tr]
  calc
    _ = ∑ j ∈ L, P x j := by simp [L, Finset.sum_filter, Set.indicator]
    _ ≤ ∑ j ∈ L, t * w x (π j) := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.2
    _ = t * ∑ u ∈ L.image π, w x u := by rw [Finset.sum_image inj, Finset.mul_sum]
    _ ≤ t * ∑ u, w x u := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun u _ _ => mul_nonneg (nr x u.1) (ns x u.2))) ht
    _ = t := by rw [total, mul_one]

end Conditioning

/-- Gain in bits from an outcome of mass u, with k fair bits as reference. -/
noncomputable def bits (k u : ℝ) := k + Real.log u / Real.log 2

private theorem compare_bits {p r s k δ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : Real.exp (-δ * Real.log 2) * (r * s) < p) :
    bits k r + bits k s ≤ bits (2 * k) p + δ := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul hr.ne' hs.ne'] at hh
  unfold bits
  field_simp
  linarith

/-- The two predictions need not be independent. A lower-tail bound
for the likelihood ratio suffices to compare all three typical gains. -/
theorem two_prediction_step {Ω : Type} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [IsProbabilityMeasure μ]
    {P R S : Ω → ℝ} {a b k δ η : ℝ}
    (hr : ∀ᵐ z ∂μ, 0 < R z) (hs : ∀ᵐ z ∂μ, 0 < S z)
    (hprod : ∀ t : ℝ, 0 ≤ t → μ.real {z | P z ≤ t * (R z * S z)} ≤ t)
    (hsmall : 3 * η + Real.exp (-δ * Real.log 2) < 1)
    (hp : μ.real {z | δ ≤ |bits (2 * k) (P z) - b|} < η)
    (h₁ : μ.real {z | δ ≤ |bits k (R z) - a|} < η)
    (h₂ : μ.real {z | δ ≤ |bits k (S z) - a|} < η) :
    2 * a ≤ b + 4 * δ := by
  let t := Real.exp (-δ * Real.log 2)
  let U := {z | δ ≤ |bits (2 * k) (P z) - b|}
  let V := {z | δ ≤ |bits k (R z) - a|}
  let W := {z | δ ≤ |bits k (S z) - a|}
  let E := {z | P z ≤ t * (R z * S z)}
  have hu : μ.real (U ∪ V ∪ W ∪ E) < 1 := by
    have h := hprod t (Real.exp_pos _).le
    change μ.real U < η at hp
    change μ.real V < η at h₁
    change μ.real W < η at h₂
    change μ.real E ≤ t at h
    change 3 * η + t < 1 at hsmall
    linarith [measureReal_union_le (μ := μ) U V,
      measureReal_union_le (μ := μ) (U ∪ V) W, measureReal_union_le (μ := μ) (U ∪ V ∪ W) E]
  have hex : ∃ z, 0 < R z ∧ 0 < S z ∧ z ∉ U ∪ V ∪ W ∪ E := by
    by_contra h
    have heq : U ∪ V ∪ W ∪ E =ᵐ[μ] Set.univ := by
      filter_upwards [hr, hs] with z hz hz'
      exact ⟨fun _ => trivial, fun _ => by
        by_contra hn
        exact h ⟨z, hz, hz', hn⟩⟩
    rw [measureReal_congr heq, probReal_univ] at hu
    exact (lt_irrefl _ hu)
  obtain ⟨z, hz, hz', hn⟩ := hex
  have hP : |bits (2 * k) (P z) - b| < δ :=
    lt_of_not_ge fun h => hn (Or.inl (Or.inl (Or.inl h)))
  have hR : |bits k (R z) - a| < δ :=
    lt_of_not_ge fun h => hn (Or.inl (Or.inl (Or.inr h)))
  have hS : |bits k (S z) - a| < δ :=
    lt_of_not_ge fun h => hn (Or.inl (Or.inr h))
  have hc : t * (R z * S z) < P z := lt_of_not_ge fun h => hn (Or.inr h)
  linarith [(abs_lt.mp hP).2, (abs_lt.mp hR).1, (abs_lt.mp hS).1,
    compare_bits (k := k) hz hz' hc]

/-- Probabilistic form of the doubling dichotomy. At scale j, P is the
law of the next double block and R,S are predictions for its two halves. -/
theorem two_prediction_dichotomy {Ω : Type} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [IsProbabilityMeasure μ]
    (P R S : ℕ → Ω → ℝ) (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hr : ∀ j, ∀ᵐ z ∂μ, 0 < R j z) (hs : ∀ j, ∀ᵐ z ∂μ, 0 < S j z)
    (hprod : ∀ j (t : ℝ), 0 ≤ t → μ.real {z | P j z ≤ t * (R j z * S j z)} ≤ t)
    (hc : ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ n, ∀ j ≥ n,
      μ.real {z | δ ≤ |bits (2 * 2 ^ j) (P j z) - d (j + 1)|} < η ∧
      μ.real {z | δ ≤ |bits (2 ^ j) (R j z) - d j|} < η ∧
      μ.real {z | δ ≤ |bits (2 ^ j) (S j z) - d j|} < η) :
    Filter.Tendsto d Filter.atTop (nhds (0 : ℝ)) ∨
      ∃ c : ℝ, 0 < c ∧ ∃ n, ∀ j ≥ n, c * 2 ^ j ≤ d j := by
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ j ≥ n, 2 * d j ≤ d (j + 1) + ε := by
    intro ε he
    let δ := ε / 4
    have hδ : 0 < δ := by unfold δ; positivity
    let a := Real.exp (-δ * Real.log 2)
    have ha : a < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) (Real.log_pos (by norm_num)))
    obtain ⟨n, hn⟩ := hc ((1 - a) / 4) δ (by linarith) hδ
    refine ⟨n, ?_⟩
    intro j hj
    obtain ⟨hp, h₁, h₂⟩ := hn j hj
    have h := two_prediction_step (hr j) (hs j) (hprod j)
      (by change 3 * ((1 - a) / 4) + a < 1; linarith) hp h₁ h₂
    unfold δ at h
    linarith
  apply (gain_dichotomy d hstep).imp_left
  intro h
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨n, hn⟩ := h ε he
  exact ⟨n, fun j hj => by simpa [Real.dist_eq, abs_of_nonneg (hd j)] using hn j hj⟩

namespace Blocks

open Martin.Measure Conditioning

/-- From four p-bit words, keep the initial word and either the third
or the fourth word. -/
def project (p : ℕ) (b : Bool) (w : Word (p + p + (p + p))) : Word (p + p) :=
  fun i => if i.val < p then w ⟨i.val, by omega⟩
    else if b then w ⟨i.val + p + p, by omega⟩ else w ⟨i.val + p, by omega⟩

def known (p : ℕ) (w : Word (p + p + (p + p))) : Word (p + p) :=
  fun i => w ⟨i.val, by omega⟩

theorem identify (p : ℕ) (x : Word (p + p)) :
    Set.InjOn (fun w => (project p false w, project p true w)) {w | known p w = x} := by
  intro u hu v hv h
  have h₀ : known p u = known p v := Eq.trans hu (Eq.symm hv)
  funext j
  by_cases ha : j.val < p + p
  · exact congrFun h₀ ⟨j.val, ha⟩
  by_cases hb : j.val < p + p + p
  · let i : Fin (p + p) := ⟨j.val - p, by omega⟩
    have hi : ¬ i.val < p := by dsimp [i]; omega
    have he : (⟨i.val + p, by omega⟩ : Fin (p + p + (p + p))) = j :=
      Fin.ext (by dsimp [i]; omega)
    simpa [project, hi, he] using congrFun (congrArg Prod.fst h) i
  · let i : Fin (p + p) := ⟨j.val - (p + p), by omega⟩
    have hi : ¬ i.val < p := by dsimp [i]; omega
    have he : (⟨i.val + p + p, by omega⟩ : Fin (p + p + (p + p))) = j :=
      Fin.ext (by dsimp [i]; omega)
    simpa [project, hi, he] using congrFun (congrArg Prod.snd h) i

def target (p : ℕ) (b : Bool) := project p b ∘ prefixBits (p + p + (p + p))

noncomputable def predicted (Y : Oracle → Oracle) (p : ℕ) (b : Bool) (z : Oracle) :=
  mass fairCoin (observation Y p) (target p b) (observation Y p z) (target p b z)

noncomputable def actual (Y : Oracle → Oracle) (p : ℕ) (z : Oracle) :=
  blockLaw Y p (p + p) (observation Y p z) (prefixBits (p + p) z)

theorem target_law {Y : Oracle → Oracle} (hy : Measurable Y) (p : ℕ) (b : Bool) :
    Law fairCoin (observation Y p) (target p b)
      (mass fairCoin (observation Y p) (target p b)) :=
  law_mass (measurable_observation hy p)
    ((measurable_of_finite (project p b)).comp (measurable_prefixBits _))

/-- The actual double block is compared to the two predictions from the
shorter prefix. Compatibility fixes the missing second word. -/
theorem product_tail {Y : Oracle → Oracle} (hy : Measurable Y) (p : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    fairCoin.real {z | actual Y (p + p) z ≤
      t * (predicted Y p false z * predicted Y p true z)} ≤ t := by
  let cut := fun w : Word (p + p) => fun i : Fin p => w ⟨i.val, by omega⟩
  let r := fun x : Word (p + p) × Oracle => (cut x.1, x.2)
  have mr : Measurable r := ((measurable_of_finite cut).comp measurable_fst).prodMk measurable_snd
  let M := fun b x => mass fairCoin (observation Y p) (target p b) (r x)
  have hm (b j) : Measurable fun x => M b x j :=
    ((target_law hy p b).measurable j).comp mr
  let C := fun w => {x : Word (p + p) × Oracle | known p w = x.1}
  exact (blockLaw_spec hy (p + p) (p + p + (p + p))).product_bound
    (M false) (M true) (hm false) (hm true)
    (fun x => (target_law hy p false).nonneg (r x))
    (fun x => (target_law hy p true).nonneg (r x))
    (fun x => (target_law hy p false).total (r x))
    (fun x => (target_law hy p true).total (r x))
    (fun w => (project p false w, project p true w)) C
    (fun _ => measurableSet_eq_fun measurable_const measurable_fst)
    (fun _ => rfl) (fun x => identify p x.1) ht

/-- The projected words still need their own concentration argument.
The hypothesis is restricted to dyadic lengths. -/
def Projected (Y : Oracle → Oracle) (d : ℕ → ℝ) : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ n, ∀ j ≥ n, ∀ b : Bool,
    fairCoin.real {z | δ ≤ |bits (2 ^ j) (predicted Y (2 ^ j) b z) - d j|} < η

/-- With concentration for the two moved blocks, the ordinary gain
centres either vanish or eventually grow at least linearly in length. -/
theorem regimes {f : Oracle → Oracle} (hf : Measurable f) (hi : TuringInvariant f)
    (b : Oracle) :
    ∃ d : ℕ → ℝ, (∀ j, d j ∈ Set.Icc 0 (2 ^ j : ℝ)) ∧
      (∀ η δ : ℝ, 0 < η → 0 < δ → ∃ n, ∀ j ≥ n,
        fairCoin.real {z | δ ≤ |bits (2 ^ j) (actual (fun x => f (join b x)) (2 ^ j) z) -
          d j|} < η) ∧
      (Projected (fun x => f (join b x)) d →
        Filter.Tendsto d Filter.atTop (nhds (0 : ℝ)) ∨
          ∃ c : ℝ, 0 < c ∧ ∃ n, ∀ j ≥ n, c * 2 ^ j ≤ d j) := by
  let Y := fun x => f (join b x)
  have hy : Measurable Y := hf.comp (measurable_join measurable_const measurable_id)
  obtain ⟨D, hd, hc⟩ := block_concentration hf hi b
  let d := fun j : ℕ => D (2 ^ j) (2 ^ j)
  have hbase : ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ n, ∀ j ≥ n,
      fairCoin.real {z | δ ≤ |bits (2 ^ j) (actual Y (2 ^ j) z) - d j|} < η := by
    intro η δ hη hδ
    obtain ⟨n, hn⟩ := hc η δ hη hδ
    refine ⟨n, ?_⟩
    intro j hj
    have hj' : j < (2 : ℕ) ^ j := by
      clear hj
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ]; omega
    have h := hn (2 ^ j) (hj.trans hj'.le) (2 ^ j)
    simpa only [blockGain, Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat,
      bits, actual, Y, d] using h
  refine ⟨d, fun j => by simpa [d] using hd (2 ^ j) (2 ^ j), hbase, ?_⟩
  intro hmove
  refine two_prediction_dichotomy (μ := fairCoin)
    (fun j => actual Y (2 ^ j + 2 ^ j))
    (fun j => predicted Y (2 ^ j) false) (fun j => predicted Y (2 ^ j) true)
    d (fun j => (hd (2 ^ j) (2 ^ j)).1) (fun j => (target_law hy (2 ^ j) false).realized_pos)
    (fun j => (target_law hy (2 ^ j) true).realized_pos) (fun j => product_tail hy (2 ^ j)) ?_
  intro η δ hη hδ
  obtain ⟨n, hn⟩ := hbase η δ hη hδ
  obtain ⟨m, hm⟩ := hmove η δ hη hδ
  refine ⟨max n m, ?_⟩
  intro j hj
  refine ⟨?_, hm j (le_of_max_le_right hj) false, hm j (le_of_max_le_right hj) true⟩
  have h := hn (j + 1) (by omega)
  rw [show (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j by ring,
    show (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j by ring] at h
  exact h

end Blocks
end Martin.RandomSlice
