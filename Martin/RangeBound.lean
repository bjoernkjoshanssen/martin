module

public import Martin.Decoder.Soundness
public import Martin.Decoder.Effective
public import Martin.Decoder.RowFlipEffective
public import Martin.PositionBound

/-!
# The quantitative range bound from Borel fibre labels

The finite-table predictor, actual recursive decoder, row-flip reductions,
and shuffle contraction combine to prove the fixed-base range bound. The
only descriptive-set-theoretic input remaining here is an explicitly given
Borel label separating points in each output fibre.
-/

@[expose] public section

namespace Martin

open MeasureTheory Martin.Computability Martin.Combinatorics Martin.Decoder
open scoped ENNReal

/-- On the large good set, the output really computes the base real. -/
theorem reduces_positionOutput_of_goodAll {f : Oracle → Oracle}
    (hinv : TuringInvariant f) (b : Oracle) (label : PositionReal → ℕ)
    (Q : OracleCode) (U : Set PositionReal)
    (hQ : ∀ z, z ∉ U → ∀ (s : Fin 64) (j : ℕ),
      OracleCode.eval (oracleFunction (taggedPositionOutput f b label z)) Q
        (Nat.pair s.val j) =
          Part.some (bit (taggedPositionOutput f b label (shuffleChild s z) j)))
    {z : PositionReal} (hz : z ∈ goodAll (rowFlip b) U 0) :
    Reduces b (positionOutput f b z) := by
  have hdecode := decode_reduces Q
    (decode_goodAll Q b (taggedPositionOutput f b label) U
      (taggedPositionOutput_zero f b label) hQ hz)
  exact reduces_trans hdecode (join_reduces
    (taggedPositionOutput_equivalent f b label z).1
    (reduces_trans (taggedPositionOutput_equivalent f b label (rowFlip b 0 z)).1
      (positionOutput_rowFlip_zero_equivalent hinv b z).1))

/-- The fixed-base quantitative range bound, with a separating Borel label
as its only remaining countable-fibre input. All computational and measure
estimates used in this implication are proved in the project. -/
theorem position_range_bound_of_label (f : Oracle → Oracle)
    (hf : Measurable f) (hinv : TuringInvariant f) (b : Oracle)
    (label : PositionReal → ℕ) (hlabel : Measurable label)
    (hsep : ∀ z w, label z = label w → positionOutput f b z = positionOutput f b w → z = w) :
    (7 / 8 : ℝ≥0∞) < coinMeasure Position
      {z | Reduces b (f (join b (encodeCoordinates z)))} := by
  obtain ⟨Q, U, hU, hsmall, hQ⟩ :=
    exists_tagged_shuffle_predictor f hf hinv b label hlabel hsep
  exact (seven_eighths_lt_measure_goodAll (measurePreserving_rowFlip b) hU hsmall 0).trans_le
    (measure_mono fun _ hz => reduces_positionOutput_of_goodAll hinv b label Q U hQ hz)

/-- A global Borel fibre label supplies the position-space label at every base. -/
theorem position_range_bound_of_fibreLabel
    (f : Oracle → Oracle) (hf : Measurable f) (hinv : TuringInvariant f)
    (label : Oracle → ℕ) (hlabel : Measurable label)
    (hsep : ∀ x y, label x = label y → f x = f y → x = y) (b : Oracle) :
    (7 / 8 : ℝ≥0∞) < coinMeasure Position
      {z | Reduces b (f (join b (encodeCoordinates z)))} := by
  apply position_range_bound_of_label f hf hinv b
    (fun z => label (join b (encodeCoordinates z)))
    (hlabel.comp (measurable_join measurable_const measurable_encodeCoordinates))
  intro z w hl hfzw
  exact encodeCoordinates_injective (join_right_injective b (hsep _ _ hl hfzw))

/-- A single Borel fibre label for `f` supplies the position-space labels
needed at every base. The Borel cone theorem remains explicit. -/
theorem aboveIdentityOnCone_of_fibreLabel (hcone : BorelConeTheorem)
    (f : Oracle → Oracle) (hf : Measurable f) (hinv : TuringInvariant f)
    (label : Oracle → ℕ) (hlabel : Measurable label)
    (hsep : ∀ x y, label x = label y → f x = f y → x = y) :
    AboveIdentityOnCone f :=
  aboveIdentityOnCone_of_positionBound hcone hf hinv
    (fun b => (position_range_bound_of_fibreLabel f hf hinv label hlabel hsep b).le)

end Martin
