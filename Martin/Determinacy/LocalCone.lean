module

public import Martin.Determinacy.Cone

/-!
# The cone theorem for a particular determined payoff

The strategy-coding proof of the cone theorem needs determinacy only for the
given invariant set.  These statements expose that local hypothesis, without
postulating determinacy for all sets of reals.
-/

@[expose] public section

namespace Martin

open Martin.Computability Martin.Determinacy

/-- A particular determined Turing-invariant set contains a cone or has a
complement containing a cone. -/
theorem determined_invariant_containsCone_or_compl {s : Set Oracle}
    (hdet : (binaryGame s).IsDetermined) (hI : InvariantSet s) :
    ContainsCone s ∨ ContainsCone sᶜ := by
  rcases binary_determined_play s hdet with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · refine Or.inl ⟨strategyCode σ, ?_⟩
    intro x hx
    exact (hI (play_equivalent_of_strategy_reduces σ false x hx)).mp (hσ x)
  · refine Or.inr ⟨strategyCode σ, ?_⟩
    intro x hx hxs
    exact hσ x ((hI (play_equivalent_of_strategy_reduces σ true x hx)).mpr hxs)

/-- Cofinality rules out the complementary-cone alternative for a particular
determined invariant set. -/
theorem containsCone_of_cofinal_of_determined {s : Set Oracle}
    (hdet : (binaryGame s).IsDetermined) (hI : InvariantSet s)
    (hcof : Cofinal s) : ContainsCone s := by
  rcases determined_invariant_containsCone_or_compl hdet hI with hs | ⟨b, hb⟩
  · exact hs
  · obtain ⟨x, hx, hbx⟩ := hcof b
    exact False.elim ((hb hbx) hx)

/-- An invariant function whose above-identity set is cofinal satisfies the
cone conclusion when the binary game for that set is determined. -/
theorem aboveIdentityOnCone_of_cofinal_of_determined {f : Oracle → Oracle}
    (hdet : (binaryGame {x | Reduces x (f x)}).IsDetermined)
    (hinv : TuringInvariant f) (hcof : Cofinal {x | Reduces x (f x)}) :
    AboveIdentityOnCone f :=
  containsCone_of_cofinal_of_determined hdet (invariantSet_aboveIdentity hinv) hcof

end Martin
