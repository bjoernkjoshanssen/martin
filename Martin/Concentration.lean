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
    simpa [S, H, Real.exp_neg, one_div] using blockGain_lower_tail hy p q 1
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
    rw [← sq_abs]
    apply pow_le_pow_left₀ hr.le _ 2
    rw [le_abs] at hz ⊢
    rcases hz with h | h
    · exact Or.inl (le_max_of_le_right (le_min hr' h))
    · right
      have hu : max (-1) (min 1 (H z - c)) ≤ -r :=
        max_le (by linarith) (min_le_of_right_le (by linarith))
      linarith
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun z => sq_nonneg (F z)) hi (r ^ 2)
  unfold variance at hv
  simp only [hc, sub_zero] at hv
  exact (measureReal_mono hs).trans_lt (lt_of_mul_lt_mul_left (h.trans_lt hv) (sq_nonneg _))

end Martin.RandomSlice
