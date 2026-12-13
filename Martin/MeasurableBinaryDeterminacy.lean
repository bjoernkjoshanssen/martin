module

public import Martin.MeasurableCountableToOne
public import Martin.Determinacy.BinaryPayoff

/-!
# The measurable countable-to-one theorem with an elementary game statement

This version of the cone conclusion exposes local determinacy using total
binary strategies. Its statement is suitable for the independent Palomar
challenge, whose definitions import only Mathlib and Lean core. The original
theorem using the game library's `IsDetermined` remains available unchanged.
-/

@[expose] public section

namespace Martin

open Martin.Computability Martin.Determinacy

/-- A universally measurable countable-to-one Turing-invariant map is above
the identity on a cone if its above-identity binary payoff is determined. -/
theorem countableToOne_partOne_of_binaryDeterminacy
    (f : Oracle → Oracle) (hf : UniversallyMeasurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f)
    (hdet : BinaryDetermined {x | Reduces x (f x)}) :
    AboveIdentityOnCone f :=
  aboveIdentityOnCone_of_cofinal_of_binaryDetermined hdet hinv
    (cofinal_aboveIdentity_of_universallyMeasurable_countableToOne f hf hcountable hinv)

end Martin
