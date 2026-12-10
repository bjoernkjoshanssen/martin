module

public import Martin.CountableToOne
public import Martin.Computability.PositionCoding

/-!
# The coordinate probability bound suffices for the cone conclusion

The existing Fubini deduction works with any probability measure on ordinary
oracles. We may therefore push the fair-bit measure on integer/rational
positions through the injective canonical coding. A dense natural enumeration
of positions and an equality with standard fair-coin measure are unnecessary
for the selected cone conclusion.
-/

@[expose] public section

namespace Martin

open MeasureTheory Martin.Computability Martin.Combinatorics
open scoped ENNReal

/-- Independent position bits, stored at canonical natural-number coordinates. -/
noncomputable def positionCoin : MeasureTheory.Measure Oracle :=
  (coinMeasure Position).map encodeCoordinates

instance : IsProbabilityMeasure positionCoin := by
  unfold positionCoin
  infer_instance

/-- Probabilities in the coded space are the corresponding position probabilities. -/
theorem positionCoin_apply {B : Set Oracle} (hB : MeasurableSet B) :
    positionCoin B = coinMeasure Position (encodeCoordinates ⁻¹' B) := by
  exact MeasureTheory.Measure.map_apply measurable_encodeCoordinates hB

/-- A fixed-base bound in the position space is exactly the bound needed by
the existing measure-independent Fubini deduction. -/
theorem steiferBound_positionCoin {f : Oracle → Oracle} (hf : Measurable f)
    (hbound : ∀ b, (7 / 8 : ℝ≥0∞) ≤ coinMeasure Position
      {z | Reduces b (f (join b (encodeCoordinates z)))}) :
    SteiferBound positionCoin f := by
  intro b
  have hB : MeasurableSet {z | Reduces b (f (join b z))} :=
    reduces_measurable _ _ measurable_const
      (hf.comp (measurable_join measurable_const measurable_id))
  rw [positionCoin_apply hB]
  exact hbound b

/-- The position-space estimate gives the target cone conclusion directly.
The quantitative bound and the Borel cone theorem remain explicit inputs. -/
theorem aboveIdentityOnCone_of_positionBound (hcone : BorelConeTheorem)
    {f : Oracle → Oracle} (hf : Measurable f) (hinv : TuringInvariant f)
    (hbound : ∀ b, (7 / 8 : ℝ≥0∞) ≤ coinMeasure Position
      {z | Reduces b (f (join b (encodeCoordinates z)))}) :
    AboveIdentityOnCone f :=
  aboveIdentityOnCone_of_steiferBound hcone hf hinv (steiferBound_positionCoin hf hbound)

end Martin
