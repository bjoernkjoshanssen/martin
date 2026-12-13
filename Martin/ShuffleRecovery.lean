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
    let μ := coinMeasure Position
    change μ.real B ≤ 1 / 2 at hb
    change μ.real B ≤ 0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨J, S, hS, herr⟩ := Martin.Measure.exists_cylinder_measureReal_symmDiff_lt
      (μ := μ) hB (show 0 < min (1 / 64 : ℝ) (ε / 128) by positivity)
    let C : Set PositionReal := cylinder J S
    have hC : MeasurableSet C := hS.cylinder J
    have hclose : μ.real C ≤ μ.real B + μ.real (C ∆ B) := by
      have h := (le_abs_self (μ.real C - μ.real B)).trans
        (abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
          hC.nullMeasurableSet hB.nullMeasurableSet)
      linarith
    have hsmall : μ.real (C ∆ B) < 1 / 64 := herr.trans_le (min_le_left _ _)
    have he : μ.real (C ∆ B) < ε / 128 := herr.trans_le (min_le_right _ _)
    let E := ⋃ s, shuffleChild s ⁻¹' (C ∆ B)
    have hE : μ.real E ≤ 64 * μ.real (C ∆ B) := by
      have heq (s : Fin 64) : μ.real (shuffleChild s ⁻¹' (C ∆ B)) = μ.real (C ∆ B) := by
        rw [measureReal_def, (measurePreserving_shuffleChild s).measure_preimage
          (hC.symmDiff hB).nullMeasurableSet, measureReal_def]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, le_refl]
    let V := fun z => (Martin.Measure.childCount shuffleChild C z - 64 * μ.real C) ^ 2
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
      change 961 ≤ (Martin.Measure.childCount shuffleChild C z - 64 * μ.real C) ^ 2
      rw [hc]
      nlinarith [sq_nonneg (64 - 64 * μ.real C - 31)]
    have hmass := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    have hmark : 961 * μ.real {z | 961 ≤ V z} ≤ ∫ z, V z ∂μ :=
      mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun z => sq_nonneg
          (Martin.Measure.childCount shuffleChild C z - 64 * μ.real C))
        (Martin.Measure.integrable_sq_centered_childCount measurable_shuffleChild hC
          (64 * μ.real C)) 961
    have hv : (∫ z, V z ∂μ) ≤ 252 * μ.real C * (1 - μ.real C) :=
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

/-- A Borel guess of the child oracles suffices. On successful guesses the
targets are reducible to the observation, so a table can select programs
on observation space even when the observation is far from injective. -/
theorem compile_guesses (D : PositionReal → Oracle) (hD : Measurable D)
    (hr : ∀ s z, Reduces (D (shuffleChild s z)) (D z))
    (G : Fin 64 → Oracle → Oracle) (hg : ∀ s, Measurable (G s))
    {U : Set PositionReal} (hu : MeasurableSet U)
    (he : (coinMeasure Position).real U < 1 / 32)
    (hc : ∀ z, z ∉ U → ∀ s, G s (D z) = D (shuffleChild s z)) :
    ∃ (Q : OracleCode) (V : Set PositionReal), MeasurableSet V ∧
      (coinMeasure Position).real V < 1 / 32 ∧
      ∀ z, z ∉ V → ∀ (s : Fin 64) (j : ℕ),
        OracleCode.eval (oracleFunction (D z)) Q (Nat.pair s.val j) =
          Part.some (bit (D (shuffleChild s z) j)) := by
  classical
  let A := fun s => {y | Reduces (G s y) y}
  let H := fun s => (A s).piecewise (G s) id
  have hm : ∀ s, Measurable (H s) := fun s =>
    (hg s).piecewise (reduces_measurable _ _ (hg s) measurable_id) measurable_id
  have hred : ∀ s y, Reduces (H s y) y := by
    intro s y
    by_cases h : y ∈ A s
    · simpa only [H, Set.piecewise, ite_eq_left h] using (show Reduces (G s y) y from h)
    · simp only [H, Set.piecewise, ite_eq_right h, id_eq]
      exact reduces_refl y
  obtain ⟨Q, W, hw, hsmall, hQ⟩ :=
    exists_finitePredictor (μ := (coinMeasure Position).map D) 64 id H
      measurable_id Function.injective_id hm hred (sub_pos.mpr he)
  refine ⟨Q, U ∪ D ⁻¹' W, hu.union (hD hw), ?_, ?_⟩
  · rw [measureReal_def, MeasureTheory.Measure.map_apply hD hw] at hsmall
    refine (measureReal_union_le _ _).trans_lt ?_
    change (coinMeasure Position).real U + (coinMeasure Position (D ⁻¹' W)).toReal < _
    linarith
  intro z hz s j
  have h := hc z (fun h => hz (Or.inl h)) s
  have ha : D z ∈ A s := by
    change Reduces (G s (D z)) (D z)
    rw [h]
    exact hr s z
  have hh : H s (D z) = D (shuffleChild s z) := by
    simpa only [H, Set.piecewise, ite_eq_left ha] using h
  rw [← hh]
  exact hQ (D z) (fun h => hz (Or.inr h)) s j

/-- Section 7 with an arbitrary measurable, degree-preserving tag. -/
theorem recover_of_guesses (b : Oracle) (Y D : PositionReal → Oracle)
    (hy : Measurable Y) (hd : Measurable D)
    (hs : ∀ s z, Equivalent (Y (shuffleChild s z)) (Y z))
    (hf : ∀ z, Reduces (Y (rowFlip b 0 z)) (Y z))
    (ht : ∀ z, Equivalent (D z) (Y z)) (hzero : ∀ z, D z 0 = z (0, 0))
    (G : Fin 64 → Oracle → Oracle) (hg : ∀ s, Measurable (G s))
    {U : Set PositionReal} (hu : MeasurableSet U)
    (he : (coinMeasure Position).real U < 1 / 32)
    (hc : ∀ z, z ∉ U → ∀ s, G s (D z) = D (shuffleChild s z)) :
    ∀ᵐ z ∂coinMeasure Position, Reduces b (Y z) := by
  have hr : ∀ s z, Reduces (D (shuffleChild s z)) (D z) := fun s z =>
    ((ht _).trans ((hs s z).trans (ht z).symm)).1
  obtain ⟨Q, V, hv, hsmall, hQ⟩ := compile_guesses D hd hr G hg hu he hc
  have hB : MeasurableSet {z | Reduces b (Y z)} :=
    reduces_measurable _ _ measurable_const hy
  apply (shuffle_zero_one hB (fun s z =>
    ⟨fun h => reduces_trans h (hs s z).1, fun h => reduces_trans h (hs s z).2⟩)).resolve_left
  have hsub : goodAll (rowFlip b) V 0 ⊆ {z | Reduces b (Y z)} := by
    intro z hz
    have h := decode_reduces Q (decode_goodAll Q b D V hzero hQ hz)
    exact reduces_trans h (join_reduces (ht z).1 (reduces_trans (ht _).1 (hf z)))
  have hpos := (seven_eighths_lt_measure_goodAll
    (measurePreserving_rowFlip b) hv hsmall 0).trans_le (measure_mono hsub)
  exact ne_of_gt (lt_of_le_of_lt bot_le hpos)

/-- The prediction target on an atomless slice. The tag need only preserve
the degree and expose the distinguished input bit. -/
def Predictable (Y : PositionReal → Oracle) : Prop :=
  ∃ D : PositionReal → Oracle, Measurable D ∧ (∀ z, Equivalent (D z) (Y z)) ∧
    (∀ z, D z 0 = z (0, 0)) ∧
    ∃ G : Fin 64 → Oracle → Oracle, (∀ s, Measurable (G s)) ∧
      ∃ U : Set PositionReal, MeasurableSet U ∧ (coinMeasure Position).real U < 1 / 32 ∧
        ∀ z, z ∉ U → ∀ s, G s (D z) = D (shuffleChild s z)

/-- Transfer the decoder to ordinary fair-coin slices. The coding must
preserve the fair law and have the degree of the canonical sparse code.
Only the second property is automatic for the sparse code itself. -/
theorem baseAlternative_of_prediction {f : Oracle → Oracle}
    (hm : Measurable f) (hi : TuringInvariant f)
    (E : PositionReal → Oracle) (he : MeasurePreserving E (coinMeasure Position) fairCoin)
    (hcode : ∀ z, Equivalent (E z) (encodeCoordinates z))
    (hp : ∀ b, (∀ a, coinMeasure Position {z | f (join b (E z)) = a} = 0) →
      Predictable (fun z => f (join b (E z)))) :
    BaseAlternative f := by
  intro b
  let Y := fun z => f (join b (E z))
  have hy : Measurable Y := hm.comp (measurable_join measurable_const he.measurable)
  have eqv (z) : Equivalent (Y z) (positionOutput f b z) :=
    hi ⟨join_mono (reduces_refl b) (hcode z).1, join_mono (reduces_refl b) (hcode z).2⟩
  have hs : ∀ s z, Equivalent (Y (shuffleChild s z)) (Y z) := fun s z =>
    (eqv _).trans ((positionOutput_shuffle_equivalent hi b s z).trans (eqv z).symm)
  have hf : ∀ z, Reduces (Y (rowFlip b 0 z)) (Y z) := fun z =>
    ((eqv _).trans ((positionOutput_rowFlip_zero_equivalent hi b z).trans (eqv z).symm)).1
  have transfer : ∀ P : Oracle → Prop, MeasurableSet {z | P z} →
      (∀ᵐ z ∂coinMeasure Position, P (E z)) → ∀ᵐ z ∂fairCoin, P z := by
    intro P hP h
    have h' := (ae_map_iff he.measurable.aemeasurable hP).mpr h
    rwa [he.map_eq] at h'
  have hj : Measurable (fun z => f (join b z)) :=
    hm.comp (measurable_join measurable_const measurable_id)
  by_cases h : ∀ a, coinMeasure Position {z | Y z = a} = 0
  · obtain ⟨D, hd, ht, hz, G, hg, U, hu, herr, hc⟩ := hp b h
    exact Or.inr (transfer (fun z => Reduces b (f (join b z)))
      (reduces_measurable _ _ measurable_const hj)
      (recover_of_guesses b Y D hy hd hs hf ht hz G hg hu herr hc))
  · obtain ⟨a, ha⟩ := not_forall.mp h
    exact Or.inl ⟨a, transfer (fun z => Equivalent (f (join b z)) a)
      ((reduces_measurable _ _ hj measurable_const).inter
        (reduces_measurable _ _ measurable_const hj)) (constant_of_atom hy hs ha)⟩

end Martin.RandomSlice
