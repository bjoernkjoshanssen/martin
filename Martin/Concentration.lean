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

end Martin.RandomSlice
