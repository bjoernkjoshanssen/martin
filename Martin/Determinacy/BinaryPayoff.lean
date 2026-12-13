module

public import Martin.Determinacy.LocalCone

/-!
# Determinacy expressed by total binary strategies

This small statement interface describes the ordinary binary game directly:
one player has a strategy that wins every infinite play following it on that
player's turns. Its definition uses only finite lists and natural-number
parity, so an independent statement can reproduce it without importing the
project's game and tree implementation.

The native game-library determinacy hypothesis implies this interface. The
cone proof uses the same coded strategies and effective plays as the native
version. No global determinacy assertion is introduced.
-/

@[expose] public section

namespace Martin.Determinacy

open Martin.Computability

/-- In the alternating binary game with payoff `s`, one player has a total
strategy winning every play that follows it on that player's turns. Player
zero moves at even times and wins on `s`; player one moves at odd times and
wins on its complement. -/
def BinaryDetermined (s : Set Oracle) : Prop :=
  (∃ σ : List Bool → Bool, ∀ x : Oracle,
    (∀ n, n % 2 = 0 → x n = σ (Stream'.take n x)) → x ∈ s) ∨
  (∃ σ : List Bool → Bool, ∀ x : Oracle,
    (∀ n, n % 2 = 1 → x n = σ (Stream'.take n x)) → x ∉ s)

/-- Determinacy in the full game library supplies a total winning strategy
in the explicit binary-payoff interface. -/
theorem binaryDetermined_of_game_determined {s : Set Oracle}
    (hdet : (binaryGame s).IsDetermined) : BinaryDetermined s :=
  binary_determined_follows s hdet

/-- The explicit binary-payoff hypothesis holds for every Borel payoff. -/
theorem binaryDetermined_of_measurableSet {s : Set Oracle}
    (hs : MeasurableSet s) : BinaryDetermined s :=
  binaryDetermined_of_game_determined
    (GaleStewartGame.borel_determinacy (measurableSet_binaryGame_payoff hs)
      _root_.Descriptive.Tree.top_isPruned)

end Martin.Determinacy

namespace Martin

open Martin.Computability Martin.Determinacy

/-- Explicit binary determinacy gives the cone dichotomy for an invariant
payoff, by coding the winning total strategy as a real. -/
theorem binaryDetermined_invariant_containsCone_or_compl {s : Set Oracle}
    (hdet : BinaryDetermined s) (hI : InvariantSet s) :
    ContainsCone s ∨ ContainsCone sᶜ := by
  rcases hdet with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · refine Or.inl ⟨strategyCode σ, ?_⟩
    intro x hx
    exact (hI (play_equivalent_of_strategy_reduces σ false x hx)).mp
      (hσ _ (play_follows σ false x))
  · refine Or.inr ⟨strategyCode σ, ?_⟩
    intro x hx hxs
    exact hσ _ (play_follows σ true x)
      ((hI (play_equivalent_of_strategy_reduces σ true x hx)).mpr hxs)

/-- Cofinality excludes the complementary cone in the binary payoff's cone
dichotomy. -/
theorem containsCone_of_cofinal_of_binaryDetermined {s : Set Oracle}
    (hdet : BinaryDetermined s) (hI : InvariantSet s)
    (hcof : Cofinal s) : ContainsCone s := by
  rcases binaryDetermined_invariant_containsCone_or_compl hdet hI with hs | ⟨b, hb⟩
  · exact hs
  · obtain ⟨x, hx, hbx⟩ := hcof b
    exact False.elim ((hb hbx) hx)

/-- The cofinal above-identity set contains a cone under its explicit local
binary determinacy hypothesis. -/
theorem aboveIdentityOnCone_of_cofinal_of_binaryDetermined {f : Oracle → Oracle}
    (hdet : BinaryDetermined {x | Reduces x (f x)})
    (hinv : TuringInvariant f) (hcof : Cofinal {x | Reduces x (f x)}) :
    AboveIdentityOnCone f :=
  containsCone_of_cofinal_of_binaryDetermined hdet (invariantSet_aboveIdentity hinv) hcof

end Martin
