module

public import Martin.Descriptive.BorelLift
public import Martin.RangeBound

/-!
# The Borel countable-to-one range bound

Lusin–Novikov supplies the Borel fibre labels needed by the recursive-decoder
argument. The position-space probability estimate and cofinality are therefore
proved from Borelness, countable fibres, and Turing invariance alone. The cone
deduction in this module displays the Borel cone theorem as an explicit
argument. `Martin.Main` supplies its proof and exports the main result.
-/

@[expose] public section

namespace Martin

open MeasureTheory Martin.Computability Martin.Combinatorics
open scoped ENNReal

/-- The quantitative range bound for Borel countable-to-one invariant maps.
The Borel fibre label is constructed using the proved Lusin–Novikov theorem. -/
theorem countableToOne_position_range_bound (f : Oracle → Oracle)
    (hf : Measurable f) (hcountable : CountableToOne f) (hinv : TuringInvariant f)
    (b : Oracle) :
    (7 / 8 : ℝ≥0∞) < coinMeasure Position
      {z | Reduces b (f (join b (encodeCoordinates z)))} := by
  obtain ⟨label, hlabel, hsep⟩ :=
    Descriptive.exists_fibreLabel_of_countable_fibres hf hcountable
  exact position_range_bound_of_fibreLabel f hf hinv label hlabel hsep b

/-- The above-identity set meets every Turing cone. No cone theorem or
determinacy hypothesis is needed for this cofinality conclusion. -/
theorem cofinal_aboveIdentity_of_countableToOne (f : Oracle → Oracle)
    (hf : Measurable f) (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    Cofinal {x | Reduces x (f x)} :=
  cofinal_aboveIdentity_of_steiferBound hf hinv
    (steiferBound_positionCoin hf
      (fun b => (countableToOne_position_range_bound f hf hcountable hinv b).le))

/-- Part I for Borel countable-to-one maps, with the cone-theorem proof passed
explicitly. `countableToOne_partOne` in `Martin.Main` supplies that proof. -/
theorem countableToOne_partOne_of_borelCone (hcone : BorelConeTheorem)
    (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f :=
  aboveIdentityOnCone_of_cofinal hcone hf hinv
    (cofinal_aboveIdentity_of_countableToOne f hf hcountable hinv)

end Martin
