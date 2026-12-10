module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Martin.Descriptive.FibreLabel
public import Martin.Descriptive.LusinNovikov.Dichotomy

/-!
# Making a Borel map continuous without changing its measurable sets

Mathlib's Polish refinement theorem supplies a finer Polish source topology
for a measurable map. Comparable Polish topologies have the same Borel sets,
so the refinement is compatible with the original measurable space. This
allows a continuous countable-fibre theorem to apply to a Borel map.
-/

@[expose] public section

namespace Martin.Descriptive

open MeasureTheory

/-- A measurable map from a standard Borel space to a second-countable space
is continuous for a compatible Polish topology on its source. -/
theorem exists_polish_continuous {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [tY : TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [SecondCountableTopology Y] {f : X → Y} (hf : Measurable f) :
    ∃ tX : TopologicalSpace X, @BorelSpace X tX ‹MeasurableSpace X› ∧
      @PolishSpace X tX ∧ @Continuous X Y tX tY f := by
  let := upgradeStandardBorel X
  obtain ⟨tX, hle, hcont, hpolish⟩ := hf.exists_continuous
  refine ⟨tX, ?_, hpolish, hcont⟩
  constructor
  exact (eq_borel_upgradeStandardBorel X).trans
    (borel_eq_borel_of_le (t := tX)
      (t' := (upgradeStandardBorel X).toTopologicalSpace) hpolish inferInstance hle).symm

/-- Countable fibres cannot contain an injective image of Cantor space. -/
theorem no_injective_cantor_fibre {X Y : Type*} {f : X → Y}
    (hcount : ∀ y, {x | f x = y}.Countable)
    {g : (ℕ → Bool) → X} (hg : Function.Injective g)
    (hconst : ∀ x y, f (g x) = f (g y)) : False := by
  have hc := (hcount (f (g (fun _ => false)))).preimage hg
  have hpre : g ⁻¹' {x | f x = f (g (fun _ => false))} = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hconst x _
  rw [hpre] at hc
  have : Countable (ℕ → Bool) := Set.countable_univ_iff.mp hc
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he (fun k => !(e k k))
  have hdiag := congrFun hn n
  cases hbit : e n n <;> simp_all

/-- A Borel map between standard Borel spaces with countable fibres admits a
Borel natural-number label separating points within each fibre.

The proof refines the source topology, applies the continuous Lusin–Novikov
dichotomy, and rules out the Cantor-in-one-fibre alternative by countability.
The resulting countable Borel cover gives a label by taking first membership. -/
theorem exists_fibreLabel_of_countable_fibres {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {f : X → Y}
    (hf : Measurable f) (hcount : ∀ y, {x | f x = y}.Countable) :
    ∃ label : X → ℕ, Measurable label ∧
      ∀ x y, label x = label y → f x = f y → x = y := by
  let := upgradeStandardBorel Y
  obtain ⟨tX, hBorel, hPolish, hcont⟩ := exists_polish_continuous hf
  let : TopologicalSpace X := tX
  let : BorelSpace X := hBorel
  let : PolishSpace X := hPolish
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  rcases LusinNovikov.lusin_novikov hcont with hcover | hbad
  · obtain ⟨S, hS, hcountS, hcover⟩ := hcover
    exact exists_fibreLabel_of_countable_cover f S hcountS hcover
      (fun C hC => (hS C hC).1) (fun C hC => (hS C hC).2)
  · obtain ⟨g, _, hg, hconst⟩ := hbad
    exact (no_injective_cantor_fibre hcount hg hconst).elim

end Martin.Descriptive
