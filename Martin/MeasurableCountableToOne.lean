module

public import Martin.MeasurableRangeBound
public import Martin.UniversalMeasurability
public import Martin.Measure.CompletedFubini
public import Martin.Determinacy.LocalCone

/-!
# Countable-to-one Part I under universal measurability and local determinacy

The conull-domain predictor gives the quantitative range bound for completed
measurable pullbacks. Completed-measure Fubini then proves cofinality for a
universally measurable countable-to-one Turing-invariant map. Determinacy of
the single above-identity payoff supplies the cone conclusion.

All regularity and determinacy assumptions concern the displayed function
and payoff. This module does not assume global AD or claim a formal
derivation in ZF + DC + AD.
-/

@[expose] public section

namespace Martin

open Set MeasureTheory Martin.Computability Martin.Combinatorics Martin.Determinacy
open scoped ENNReal

/-- The two-half recovery argument only needs completed measurability of its
joint output map, together with the fixed-base range estimates. -/
theorem three_quarters_le_aboveIdentity_pairs_of_aemeasurable
    {μ : MeasureTheory.Measure Oracle} [IsProbabilityMeasure μ]
    {f : Oracle → Oracle} (hinv : TuringInvariant f)
    (hSteifer : SteiferBound μ f) (b : Oracle)
    (houtput : AEMeasurable
      (fun p : Oracle × Oracle => f (join b (join p.1 p.2))) (μ.prod μ)) :
    (3 / 4 : ℝ≥0∞) ≤ (μ.prod μ)
      {p : Oracle × Oracle | Reduces (join b (join p.1 p.2))
        (f (join b (join p.1 p.2)))} := by
  let S : Set (Oracle × Oracle) :=
    {p | Reduces (join b p.1) (f (join b (join p.1 p.2)))}
  let T : Set (Oracle × Oracle) :=
    {p | Reduces (join b p.2) (f (join b (join p.1 p.2)))}
  have hS : NullMeasurableSet S (μ.prod μ) :=
    reduces_nullMeasurable _ _
      (measurable_join measurable_const measurable_fst).aemeasurable houtput
  have hT : NullMeasurableSet T (μ.prod μ) :=
    reduces_nullMeasurable _ _
      (measurable_join measurable_const measurable_snd).aemeasurable houtput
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
  apply (Measure.three_quarters_le_prod_inter₀ hS hT hvertical hhorizontal).trans
  apply measure_mono
  intro p hp
  exact reduces_join_of_two_halves hp.1 hp.2

/-- Cofinality follows from the range estimates and joint completed
measurability. No determinacy is used in this implication. -/
theorem cofinal_aboveIdentity_of_aemeasurable_steiferBound
    {μ : MeasureTheory.Measure Oracle} [IsProbabilityMeasure μ]
    {f : Oracle → Oracle} (hinv : TuringInvariant f)
    (hSteifer : SteiferBound μ f)
    (houtput : ∀ b, AEMeasurable
      (fun p : Oracle × Oracle => f (join b (join p.1 p.2))) (μ.prod μ)) :
    Cofinal {x | Reduces x (f x)} := by
  intro b
  have hlarge := three_quarters_le_aboveIdentity_pairs_of_aemeasurable
    hinv hSteifer b (houtput b)
  have hnonempty :
      {p : Oracle × Oracle | Reduces (join b (join p.1 p.2))
        (f (join b (join p.1 p.2)))}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hlarge
    norm_num at hlarge
  obtain ⟨⟨u, v⟩, h⟩ := hnonempty
  exact ⟨join b (join u v), h, reduces_join_left _ _⟩

/-- A lower bound transfers through coordinate coding even when its target
set is not Borel. The outer-measure inequality is sufficient here. -/
theorem steiferBound_positionCoin_of_bound {f : Oracle → Oracle}
    (hbound : ∀ b, (7 / 8 : ℝ≥0∞) ≤ coinMeasure Position
      {z | Reduces b (f (join b (encodeCoordinates z)))}) :
    SteiferBound positionCoin f := by
  intro b
  exact (hbound b).trans
    (MeasureTheory.Measure.le_map_apply (μ := coinMeasure Position)
      (f := (encodeCoordinates : (Position → Bool) → Oracle))
      measurable_encodeCoordinates.aemeasurable
      {z : Oracle | Reduces b (f (join b z))})

/-- Universal measurability supplies all single-fibre and joint pullbacks.
The above-identity set of a countable-to-one invariant map is cofinal. -/
theorem cofinal_aboveIdentity_of_universallyMeasurable_countableToOne
    (f : Oracle → Oracle) (hf : UniversallyMeasurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    Cofinal {x | Reduces x (f x)} := by
  have hSteifer : SteiferBound positionCoin f :=
    steiferBound_positionCoin_of_bound fun b =>
      (countableToOne_aemeasurable_position_range_bound f hcountable hinv b
        (hf.comp_measurable
          (measurable_join measurable_const measurable_encodeCoordinates))).le
  apply cofinal_aboveIdentity_of_aemeasurable_steiferBound hinv hSteifer
  intro b
  exact hf.comp_measurable
    (measurable_join measurable_const (measurable_join measurable_fst measurable_snd))

/-- Part I for universally measurable countable-to-one invariant functions,
assuming determinacy only of the associated above-identity payoff. -/
theorem countableToOne_partOne_of_local_determinacy
    (f : Oracle → Oracle) (hf : UniversallyMeasurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f)
    (hdet : (binaryGame {x | Reduces x (f x)}).IsDetermined) :
    AboveIdentityOnCone f :=
  aboveIdentityOnCone_of_cofinal_of_determined hdet hinv
    (cofinal_aboveIdentity_of_universallyMeasurable_countableToOne f hf hcountable hinv)

end Martin
