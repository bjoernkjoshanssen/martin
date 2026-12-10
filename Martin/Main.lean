module

public import Martin.BorelCountableToOne
public import Martin.Determinacy.Cone

/-!
# The Borel countable-to-one case of Part I of Martin's Conjecture

The descriptive-set-theoretic fibre labels, quantitative range bound, Fubini
cofinality argument, and Borel cone theorem are all proved in the import graph.
The final theorem has only the hypotheses on the function itself.
-/

@[expose] public section

namespace Martin

open Martin.Computability

/-- A Borel countable-to-one map preserving Turing equivalence is above the
identity on a Turing cone. No range lemma, label, or determinacy assumption
is supplied as an additional hypothesis. -/
theorem countableToOne_partOne (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f :=
  countableToOne_partOne_of_borelCone borelConeTheorem f hf hcountable hinv

end Martin
