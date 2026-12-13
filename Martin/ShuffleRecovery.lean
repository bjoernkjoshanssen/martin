module

public import Martin.RangeBound
public import Martin.Recovery

/-!
# Almost sure decoding from measurable predictions

The Walsh bound forces a shuffle-invariant event of probability at most
one half to be null. This upgrades the decoder's fixed success bound to
almost sure recovery. The observation can have arbitrary fibres.
-/

@[expose] public section

namespace Martin.RandomSlice

open MeasureTheory Set Martin.Computability Martin.Combinatorics Martin.Decoder
open scoped symmDiff ENNReal


private theorem null_of_shuffle_invariant {B : Set PositionReal} (hB : MeasurableSet B)
    (hi : ∀ s z, z ∈ B → shuffleChild s z ∈ B) (hb : (coinMeasure Position).real B ≤ 1 / 2) :
    (coinMeasure Position) B = 0 := by
  have hzero : (coinMeasure Position).real B ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨J, S, hS, herr⟩ := Martin.Measure.exists_cylinder_measureReal_symmDiff_lt
      (μ := (coinMeasure Position)) hB (show 0 < min (1 / 64 : ℝ) (ε / 128) by positivity)
    let C : Set PositionReal := cylinder J S
    have hC : MeasurableSet C := hS.cylinder J
    have hclose : (coinMeasure Position).real C ≤ (coinMeasure Position).real B + (coinMeasure Position).real (C ∆ B) := by
      have h := (le_abs_self ((coinMeasure Position).real C - (coinMeasure Position).real B)).trans
        (abs_measureReal_sub_le_measureReal_symmDiff (μ := (coinMeasure Position))
          hC.nullMeasurableSet hB.nullMeasurableSet)
      linarith
    have hsmall : (coinMeasure Position).real (C ∆ B) < 1 / 64 := herr.trans_le (min_le_left _ _)
    have he : (coinMeasure Position).real (C ∆ B) < ε / 128 := herr.trans_le (min_le_right _ _)
    let E := ⋃ s, shuffleChild s ⁻¹' (C ∆ B)
    have hE : (coinMeasure Position).real E ≤ 64 * (coinMeasure Position).real (C ∆ B) := by
      have heq (s : Fin 64) : (coinMeasure Position).real (shuffleChild s ⁻¹' (C ∆ B)) = (coinMeasure Position).real (C ∆ B) := by
        rw [measureReal_def, (measurePreserving_shuffleChild s).measure_preimage
          (hC.symmDiff hB).nullMeasurableSet, measureReal_def]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      simp [heq]
    let V := fun z => (Martin.Measure.childCount shuffleChild C z - 64 * (coinMeasure Position).real C) ^ 2
    have hsub : B ⊆ {z | 961 ≤ V z} ∪ E := by
      intro z hz
      by_cases h : z ∈ E
      · exact Or.inr h
      left
      have hall (s : Fin 64) : shuffleChild s z ∈ C := by
        by_contra hn
        exact h (mem_iUnion.mpr ⟨s, Or.inr ⟨hi s z hz, hn⟩⟩)
      have hc : Martin.Measure.childCount shuffleChild C z = 64 := by
        simp [Martin.Measure.childCount, hall]
      change 961 ≤ (Martin.Measure.childCount shuffleChild C z - 64 * (coinMeasure Position).real C) ^ 2
      rw [hc]
      nlinarith [sq_nonneg (64 - 64 * (coinMeasure Position).real C - 31)]
    have hmass := (measureReal_mono (μ := (coinMeasure Position)) hsub).trans (measureReal_union_le _ _)
    have hmark : 961 * (coinMeasure Position).real {z | 961 ≤ V z} ≤ ∫ z, V z ∂(coinMeasure Position) :=
      mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun z => sq_nonneg
          (Martin.Measure.childCount shuffleChild C z - 64 * (coinMeasure Position).real C))
        (Martin.Measure.integrable_sq_centered_childCount measurable_shuffleChild hC
          (64 * (coinMeasure Position).real C)) 961
    have hv : (∫ z, V z ∂(coinMeasure Position)) ≤ 252 * (coinMeasure Position).real C * (1 - (coinMeasure Position).real C) :=
      Martin.Measure.cylinder_childCount_variance_le supportColor positionShuffle
        (fun s T => supportShuffle_color s T) J S hS
    nlinarith [sq_nonneg ((coinMeasure Position).real C)]
  exact (ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm hzero measureReal_nonneg) |>.resolve_right (measure_ne_top _ _)

/-- Ergodicity of the concrete 64 shuffles. -/
theorem shuffle_zero_one {B : Set PositionReal} (hB : MeasurableSet B)
    (hi : ∀ s z, shuffleChild s z ∈ B ↔ z ∈ B) :
    (coinMeasure Position) B = 0 ∨ ∀ᵐ z ∂(coinMeasure Position), z ∈ B := by
  by_cases hb : (coinMeasure Position).real B ≤ 1 / 2
  · exact Or.inl (null_of_shuffle_invariant hB (fun s z => (hi s z).mpr) hb)
  right
  rw [ae_iff]
  apply null_of_shuffle_invariant (B := Bᶜ) hB.compl (fun s z => mt (hi s z).mp)
  rw [measureReal_compl hB, probReal_univ]
  linarith

/-- An atom of the output gives a single typical degree. -/
theorem constant_of_atom {Y : PositionReal → Oracle} (hm : Measurable Y)
    (hs : ∀ s z, Equivalent (Y (shuffleChild s z)) (Y z))
    {a : Oracle} (ha : (coinMeasure Position) {z | Y z = a} ≠ 0) :
    ∀ᵐ z ∂(coinMeasure Position), Equivalent (Y z) a := by
  have hB : MeasurableSet {z | Equivalent (Y z) a} :=
    (reduces_measurable _ _ hm measurable_const).inter
      (reduces_measurable _ _ measurable_const hm)
  apply (shuffle_zero_one hB (fun s z =>
    ⟨fun h => (hs s z).symm.trans h, fun h => (hs s z).trans h⟩)).resolve_left
  intro h
  apply ha
  refine measure_mono_null ?_ h
  intro z hz
  change Y z = a at hz
  change Equivalent (Y z) a
  rw [hz]
  exact ⟨reduces_refl a, reduces_refl a⟩

end Martin.RandomSlice
