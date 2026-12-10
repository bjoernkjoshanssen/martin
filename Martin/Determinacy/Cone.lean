module

public import Martin.Determinacy.BorelGame
public import Martin.Cones

/-!
# Martin's Borel cone theorem from Borel determinacy

A winning binary strategy is coded as a real. Above that code, playing against
an oracle that writes its own bits produces a play of exactly the same Turing
degree. Invariance transfers the winning payoff to every real above the code.
-/

@[expose] public section

namespace Martin

open Martin.Computability Martin.Determinacy

/-- Above a strategy's code, the resulting play has the opponent's degree. -/
theorem play_equivalent_of_strategy_reduces (σ : List Bool → Bool) (p : Bool)
    (x : Oracle) (hx : Reduces (strategyCode σ) x) :
    Equivalent (play σ p x) x :=
  ⟨reduces_trans (play_reduces_join σ p x) (join_reduces hx (reduces_refl x)),
    opponent_reduces_play σ p x⟩

/-- Every Borel Turing-invariant set contains a cone or has a complement
containing a cone. The determinacy and effective-play inputs are proved. -/
theorem borelConeTheorem : BorelConeTheorem := by
  intro s hs hI
  rcases binary_borel_determined_play s hs with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · refine Or.inl ⟨strategyCode σ, ?_⟩
    intro x hx
    exact (hI (play_equivalent_of_strategy_reduces σ false x hx)).mp (hσ x)
  · refine Or.inr ⟨strategyCode σ, ?_⟩
    intro x hx hxs
    exact hσ x ((hI (play_equivalent_of_strategy_reduces σ true x hx)).mpr hxs)

end Martin
