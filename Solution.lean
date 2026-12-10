module

public import Martin.Main

/-!
# Proved Palomar statement

This module imports the completed proof of the Borel countable-to-one case of
Part I of Martin's Conjecture. It never imports `Challenge`, whose statement
template is checked separately against this theorem and its fixed definitions.
-/

@[expose] public section

namespace PalomarMartin

open Martin Martin.Computability

/-- A Borel map with countable literal fibres that preserves Turing equivalence
is above the identity on a Turing cone. The proof uses actual Mathlib Turing
reducibility and requires no uniformity assumption on invariance. -/
theorem countableToOne_partOne (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f := by
  exact Martin.countableToOne_partOne f hf hcountable hinv

end PalomarMartin
