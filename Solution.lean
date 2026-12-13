module

public import Martin.Main
public import Martin.MeasurableBinaryDeterminacy

/-!
# Proved Palomar statement

This module supplies the Borel countable-to-one theorem and its universally
measurable extension under explicit local binary determinacy. It never imports
`Challenge`, whose statement templates are checked separately against these
theorems and their fixed definitions.
-/

@[expose] public section

namespace PalomarMartin

open Martin Martin.Computability Martin.Determinacy

/-- A Borel map with countable literal fibres that preserves Turing equivalence
is above the identity on a Turing cone. The proof uses actual Mathlib Turing
reducibility and requires no uniformity assumption on invariance. -/
theorem countableToOne_partOne (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f := by
  exact Martin.countableToOne_partOne f hf hcountable hinv

/-- The measurable extension, assuming determinacy of the particular
above-identity binary payoff. The game hypothesis uses total strategies on
finite binary histories, with its full definition fixed in Challenge. -/
theorem countableToOne_partOne_of_binaryDeterminacy
    (f : Oracle → Oracle) (hf : UniversallyMeasurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f)
    (hdet : BinaryDetermined {x | Reduces x (f x)}) :
    AboveIdentityOnCone f := by
  exact Martin.countableToOne_partOne_of_binaryDeterminacy f hf hcountable hinv hdet

end PalomarMartin
