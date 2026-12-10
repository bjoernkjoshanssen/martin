module

public import Martin.Cones
public import Martin.Measure.Coin
public import Martin.Measure.Fubini

/-!
# The implication from Steifer's estimate to Part I

This file proves the Fubini and cone deductions for actual Turing reducibility.
This module displays `SteiferLemma` and `BorelConeTheorem` as explicit
hypotheses. Neither is declared as an axiom. The final theorem in `Martin.Main`
instead uses the proved position-space estimate and the proved Borel cone
theorem, so it requires neither input as an additional hypothesis.

Steifer's Lemma 3.1 already applies to countable-to-one maps, so this implication
does not need a separate reduction to injective maps.
-/

@[expose] public section

namespace Martin
open Set MeasureTheory Martin.Computability
open scoped ENNReal

/-- The non-strict quantitative bound sufficient for the deduction. -/
def SteiferBound (μ : MeasureTheory.Measure Oracle) (f : Oracle → Oracle) : Prop :=
  ∀ b, (7 / 8 : ℝ≥0∞) ≤ μ {z | Reduces b (f (join b z))}

/-- Steifer, arXiv:2612.13960v1, Lemma 3.1, as an explicit proposition.
This proposition has not yet been proved in this repository. -/
def SteiferLemma : Prop :=
  ∀ f : Oracle → Oracle, Measurable f → CountableToOne f → TuringInvariant f →
    ∀ b, (7 / 8 : ℝ≥0∞) < fairCoin {z | Reduces b (f (join b z))}

theorem join_assoc_equivalent (b u v : Oracle) :
    Equivalent (join (join b u) v) (join b (join u v)) :=
  ⟨join_assoc_reduces b u v, join_assoc_reduces_reverse b u v⟩

theorem join_swap_equivalent (b u v : Oracle) :
    Equivalent (join (join b v) u) (join b (join u v)) := by
  constructor
  · exact reduces_trans (join_assoc_reduces b v u)
      (join_mono (reduces_refl b) (join_comm_reduces v u))
  · exact reduces_trans (join_mono (reduces_refl b) (join_comm_reduces u v))
      (join_assoc_reduces_reverse b v u)

/-- Recovering both overlapping joins recovers the entire input. -/
theorem reduces_join_of_two_halves {b u v y : Oracle}
    (h₀ : Reduces (join b u) y) (h₁ : Reduces (join b v) y) :
    Reduces (join b (join u v)) y :=
  join_reduces (reduces_trans (reduces_join_left b u) h₀)
    (join_reduces (reduces_trans (reduces_join_right b u) h₀)
      (reduces_trans (reduces_join_right b v) h₁))

/-- Fubini recovers a whole input from the separate estimates for its two halves.
This theorem works for any probability measure satisfying `SteiferBound`. -/
theorem three_quarters_le_aboveIdentity_pairs
    {μ : MeasureTheory.Measure Oracle} [IsProbabilityMeasure μ]
    {f : Oracle → Oracle} (hf : Measurable f) (hinv : TuringInvariant f)
    (hSteifer : SteiferBound μ f) (b : Oracle) :
    (3 / 4 : ℝ≥0∞) ≤ (μ.prod μ)
      {p : Oracle × Oracle | Reduces (join b (join p.1 p.2))
        (f (join b (join p.1 p.2)))} := by
  let S : Set (Oracle × Oracle) :=
    {p | Reduces (join b p.1) (f (join b (join p.1 p.2)))}
  let T : Set (Oracle × Oracle) :=
    {p | Reduces (join b p.2) (f (join b (join p.1 p.2)))}
  have houtput : Measurable (fun p : Oracle × Oracle => f (join b (join p.1 p.2))) :=
    hf.comp (measurable_join measurable_const (measurable_join measurable_fst measurable_snd))
  have hS : MeasurableSet S :=
    reduces_measurable _ _ (measurable_join measurable_const measurable_fst) houtput
  have hT : MeasurableSet T :=
    reduces_measurable _ _ (measurable_join measurable_const measurable_snd) houtput
  have hvertical (u : Oracle) : (7 / 8 : ℝ≥0∞) ≤ μ {v | (u, v) ∈ S} := by
    apply (hSteifer (join b u)).trans
    apply measure_mono
    intro v hv
    exact reduces_trans hv (hinv (join_assoc_equivalent b u v)).1
  have hhorizontal (v : Oracle) : (7 / 8 : ℝ≥0∞) ≤ μ {u | (u, v) ∈ T} := by
    apply (hSteifer (join b v)).trans
    apply measure_mono
    intro u hu
    exact reduces_trans hu (hinv (join_swap_equivalent b u v)).1
  apply (Measure.three_quarters_le_prod_inter hS hT hvertical hhorizontal).trans
  apply measure_mono
  intro p hp
  exact reduces_join_of_two_halves hp.1 hp.2

/-- The good set meets every Turing cone. No determinacy is used here. -/
theorem cofinal_aboveIdentity_of_steiferBound
    {μ : MeasureTheory.Measure Oracle} [IsProbabilityMeasure μ]
    {f : Oracle → Oracle} (hf : Measurable f) (hinv : TuringInvariant f)
    (hSteifer : SteiferBound μ f) :
    Cofinal {x | Reduces x (f x)} := by
  intro b
  have hlarge := three_quarters_le_aboveIdentity_pairs hf hinv hSteifer b
  have hnonempty :
      {p : Oracle × Oracle | Reduces (join b (join p.1 p.2))
        (f (join b (join p.1 p.2)))}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hlarge
    norm_num at hlarge
  obtain ⟨⟨u, v⟩, h⟩ := hnonempty
  exact ⟨join b (join u v), h, reduces_join_left _ _⟩

/-- The final cone deduction, with both major inputs displayed as hypotheses. -/
theorem aboveIdentityOnCone_of_steiferBound
    {μ : MeasureTheory.Measure Oracle} [IsProbabilityMeasure μ]
    (hcone : BorelConeTheorem) {f : Oracle → Oracle}
    (hf : Measurable f) (hinv : TuringInvariant f) (hSteifer : SteiferBound μ f) :
    AboveIdentityOnCone f :=
  aboveIdentityOnCone_of_cofinal hcone hf hinv
    (cofinal_aboveIdentity_of_steiferBound hf hinv hSteifer)

/-- Part I for countable-to-one Borel maps, conditional on Steifer's Lemma 3.1
and Martin's Borel cone theorem. This is an implication, not a proof of either input. -/
theorem countableToOne_partOne_of_steifer
    (hSteifer : SteiferLemma) (hcone : BorelConeTheorem)
    (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f :=
  aboveIdentityOnCone_of_steiferBound hcone hf hinv
    (fun b => (hSteifer f hf hcountable hinv b).le)

/-- Countability of fibres is needed only on one cone. -/
theorem countableToOneOn_cone_partOne_of_steifer
    (hSteifer : SteiferLemma) (hcone : BorelConeTheorem)
    (f : Oracle → Oracle) (hf : Measurable f) (hinv : TuringInvariant f)
    (a : Oracle) (hcountable : CountableToOneOn f (Cone a)) :
    AboveIdentityOnCone f := by
  have hg := countableToOne_partOne_of_steifer hSteifer hcone
    (fun z => f (join a z)) (hf.comp (measurable_join measurable_const measurable_id))
    hcountable.comp_join (hinv.comp_join a)
  obtain ⟨c, hc⟩ := hg
  refine ⟨join a c, ?_⟩
  intro x hx
  have hax : Reduces a x := reduces_trans (reduces_join_left a c) hx
  have hcx : Reduces c x := reduces_trans (reduces_join_right a c) hx
  have heq : Equivalent (join a x) x :=
    ⟨join_reduces hax (reduces_refl x), reduces_join_right a x⟩
  exact reduces_trans (hc hcx) (hinv heq).1

/-- Constant in Turing degree on some cone. -/
def ConstantOnCone (f : Oracle → Oracle) : Prop :=
  ∃ b y, ∀ x ∈ Cone b, Equivalent (f x) y

/-- The full Borel version of Part I, recorded as an open target. -/
def BorelPartOne : Prop :=
  ∀ f : Oracle → Oracle, Measurable f → TuringInvariant f →
    ConstantOnCone f ∨ AboveIdentityOnCone f

/-- The remaining constant-or-countable-fibres dichotomy. -/
def BorelCountableDichotomy : Prop :=
  ∀ f : Oracle → Oracle, Measurable f → TuringInvariant f →
    ConstantOnCone f ∨ ∃ b, CountableToOneOn f (Cone b)

/-- Assuming the two displayed inputs, the full remaining problem is exactly
the constant-or-countable-fibres dichotomy. No replacement of the map is needed. -/
theorem borelPartOne_iff_countableDichotomy
    (hSteifer : SteiferLemma) (hcone : BorelConeTheorem) :
    BorelPartOne ↔ BorelCountableDichotomy := by
  constructor
  · intro h f hf hinv
    rcases h f hf hinv with hconst | habove
    · exact Or.inl hconst
    · exact Or.inr habove.countableToOneOn
  · intro h f hf hinv
    rcases h f hf hinv with hconst | ⟨a, hcountable⟩
    · exact Or.inl hconst
    · exact Or.inr
        (countableToOneOn_cone_partOne_of_steifer hSteifer hcone f hf hinv a hcountable)

end Martin
