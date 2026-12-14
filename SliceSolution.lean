module

public import Martin.ExpansionEnd

/-!
# Random-slice dichotomy for Palomar

The proof specializes the general theorem to the specified base.
The quantifiers and both alternatives are visible in the statement.
-/

@[expose] public section

namespace PalomarMartin

open Martin Martin.Computability MeasureTheory

/-- For each fixed base b, either the output degree is almost surely
constant on the slice or the output almost surely computes the full input.
The constant degree may depend on b. -/
theorem randomSliceDichotomy (f : Oracle → Oracle) (hf : Measurable f)
    (hi : TuringInvariant f) (b : Oracle) :
    (∃ a, ∀ᵐ z ∂fairCoin, Equivalent (f (join b z)) a) ∨
      (∀ᵐ z ∂fairCoin, Reduces (join b z) (f (join b z))) := by
  exact Martin.RandomSlice.randomSliceDichotomy hf hi b

end PalomarMartin
