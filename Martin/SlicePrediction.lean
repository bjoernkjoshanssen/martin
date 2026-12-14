module

public import Martin.PredictionBound
public import Martin.DenseCoding

/-!
# From full dyadic gains to the random-slice decoder

On the dense coding, a forecast of 128p bits supplies all 64 child tags.
A table on the first p bits predicts the indices for computing the child
outputs from the parent output. Both guesses are Borel functions of the
tagged parent. Thus only the zero-gain case on atomless slices remains.
-/

@[expose] public section

namespace Martin.RandomSlice.Prediction

open Martin.Computability Martin.Combinatorics Martin.Decoder Martin.Measure
open MeasureTheory Blocks OracleCode

variable {p : ℕ}

private noncomputable def tag (hp : 0 < p) (x : Word p × Oracle) : Oracle :=
  unaryTagged (x.1 ⟨0, hp⟩) (Encodable.encode x.1) x.2

private theorem tag_measurable (hp : 0 < p) : Measurable (tag hp) :=
  measurable_from_prod_countable_right fun w => measurable_unaryTagged (w ⟨0, hp⟩)
    (Encodable.encode w)

private theorem tag_inj (hp : 0 < p) : Function.Injective (tag hp) := by
  intro x y h
  exact Prod.ext (Encodable.encode_injective (unaryTagged_label_eq h)) (unaryTagged_output_eq h)

private def child (p : ℕ) (s : Fin 64) (w : Word (128 * p)) : Word p :=
  Dense.childPrefix p s (fun i => w ⟨i, by omega⟩)

private theorem child_correct (p : ℕ) (s : Fin 64) (z : PositionReal) :
    child p s (prefixBits (128 * p) (Dense.code z)) =
      prefixBits p (Dense.code (shuffleChild s z)) :=
  Dense.childPrefix_correct p s z

private theorem code_inj : Function.Injective Dense.code := by
  intro z w h
  funext i
  simpa only [Dense.code, reindex, Function.comp_apply, Dense.point_rank] using
    congrFun h (Dense.rank i)

private theorem child_guesses {Y : Oracle → Oracle} (hy : Measurable Y)
    (hs : ∀ s z, Reduces (Y (Dense.code (shuffleChild s z))) (Y (Dense.code z)))
    (forecast : ∃ n, ∀ j ≥ n, Forecast Y (2 ^ j) (128 * 2 ^ j) (1 / 128)) :
    Predictable (Y ∘ Dense.code) := by
  let A := Y ∘ Dense.code
  let μ := coinMeasure Position
  have ha : Measurable A := hy.comp Dense.preserves.measurable
  obtain ⟨e, me, he⟩ := exists_measurable_program_tuple 64 A (fun s => A ∘ shuffleChild s)
    ha (fun s => ha.comp (measurable_shuffleChild s)) hs
  obtain ⟨N, t, ht⟩ := exists_observationTable_error_lt (μ := μ) Dense.code
    Dense.preserves.measurable code_inj e me (show (0 : ℝ) < 1 / 128 by norm_num)
  obtain ⟨n, hn⟩ := forecast
  let j := n + N
  let p := (2 : ℕ) ^ j
  have hp : 0 < p := by unfold p; positivity
  have hN : N ≤ p := by
    have h : ∀ k : ℕ, k < 2 ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    exact le_trans (Nat.le_add_left N n) (h j).le
  obtain ⟨g, mg, hg⟩ := hn j (Nat.le_add_right _ _)
  let idx := fun w : Word p => t (fun i => w ⟨i, i.isLt.trans_le hN⟩)
  let F := fun (s : Fin 64) (x : Word p × Oracle) =>
    tag hp (child p s (g x), readout (decodeIndices 64 (idx x.1) s) x.2)
  have mf (s : Fin 64) : Measurable (F s) := by
    have mr : Measurable (fun x : Word p × Oracle =>
        readout (decodeIndices 64 (idx x.1) s) x.2) :=
      measurable_from_prod_countable_right (fun w => measurable_readout (decodeIndices 64 (idx w) s))
    exact (tag_measurable hp).comp (((measurable_of_finite (child p s)).comp mg).prodMk mr)
  choose G mG hG using fun s => ((tag_measurable hp).measurableEmbedding
    (tag_inj hp)).exists_measurable_extend (mf s) (fun _ => inferInstance)
  let U := {z | tableEval t (Dense.code z) ≠ e z}
  let V := {z | g (observation Y p z) ≠ prefixBits (128 * p) z}
  have mu : MeasurableSet U :=
    (measurableSet_eq_fun ((measurable_tableEval t).comp Dense.preserves.measurable) me).compl
  have mv : MeasurableSet V := (measurableSet_eq_fun (mg.comp (measurable_observation hy p))
    (measurable_prefixBits _)).compl
  let D := tag hp ∘ observation Y p ∘ Dense.code
  refine ⟨D, (tag_measurable hp).comp ((measurable_observation hy p).comp Dense.preserves.measurable),
    fun z => unaryTagged_equivalent _ _ _, ?_, G, mG, U ∪ Dense.code ⁻¹' V,
    mu.union (Dense.preserves.measurable mv), ?_, ?_⟩
  · intro z
    change Dense.code z 0 = z (0, 0)
    exact Dense.code_zero z
  · have hv : μ.real (Dense.code ⁻¹' V) < 1 / 128 := by
      rw [measureReal_def, Dense.preserves.measure_preimage mv.nullMeasurableSet]
      exact hg
    change μ.real U < 1 / 128 at ht
    refine lt_of_le_of_lt (measureReal_union_le _ _) ?_
    change μ.real U + μ.real (Dense.code ⁻¹' V) < 1 / 32
    linarith
  · intro z hz s
    have h₁ : idx (prefixBits p (Dense.code z)) = e z :=
      not_not.mp fun h => hz (Or.inl h)
    have h₂ : g (observation Y p (Dense.code z)) = prefixBits (128 * p) (Dense.code z) :=
      not_not.mp fun h => hz (Or.inr h)
    refine (congrFun (hG s) (observation Y p (Dense.code z))).trans ?_
    change tag hp (child p s (g (observation Y p (Dense.code z))),
      readout (decodeIndices 64 (idx (prefixBits p (Dense.code z))) s) (A z)) = _
    rw [h₁, h₂, child_correct, readout_correct (he s z)]
    rfl

/-- The remaining assertion needed from Section 6. Only the zero-gain
regime on an atomless slice needs to be excluded. -/
def NoFlatSlice (f : Oracle → Oracle) : Prop :=
  ∀ b, (∀ y, fairCoin {z | f (join b z) = y} = 0) →
    ∀ d, Ordinary (fun z => f (join b z)) d → ¬ Filter.Tendsto d Filter.atTop (nhds 0)

theorem dichotomy_of_noFlatSlice {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) (h : NoFlatSlice f) : Dichotomy f := by
  apply Dense.dichotomy_of_prediction hf hi
  intro b ha
  let Y := fun z => f (join b z)
  have hy : Measurable Y := hf.comp (measurable_join measurable_const measurable_id)
  have hatom (y : Oracle) : fairCoin {z | f (join b z) = y} = 0 := by
    have hm : MeasurableSet {z | Y z = y} := measurableSet_eq_fun hy measurable_const
    exact (Dense.preserves.measure_preimage hm.nullMeasurableSet).symm.trans (ha y)
  obtain ⟨d, _, ho, hor⟩ := sharp_regimes hf hi b
  have hd := hor.resolve_left (h b hatom d ho)
  refine child_guesses hy ?_ (forecast_128 hy ho hd (by norm_num))
  have eqv (z : PositionReal) : Equivalent (Y (Dense.code z)) (positionOutput f b z) :=
    hi ⟨join_mono (reduces_refl b) (Dense.equivalent z).1,
      join_mono (reduces_refl b) (Dense.equivalent z).2⟩
  exact fun s z =>
    ((eqv _).trans ((positionOutput_shuffle_equivalent hi b s z).trans (eqv z).symm)).1

end Martin.RandomSlice.Prediction
