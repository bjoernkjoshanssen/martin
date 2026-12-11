module

public import Martin.Cones
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Universal measurability of oracle-valued maps

Universal measurability is expressed using almost-everywhere Borel
representatives for every Borel probability measure. On Cantor space this
is equivalent to measurability for every completed Borel probability measure.
The definition concerns one function; it asserts no global regularity or
determinacy principle.

Pushforward measures supply the precise regularity needed for restrictions
to join fibres and for the joint maps in the Fubini argument.
-/

@[expose] public section

namespace Martin

open MeasureTheory Martin.Computability

/-- Measurability for the completion of every Borel probability measure on
Cantor space, expressed through almost-everywhere Borel representatives. -/
def UniversallyMeasurable (f : Oracle → Oracle) : Prop :=
  ∀ (μ : MeasureTheory.Measure Oracle), IsProbabilityMeasure μ → AEMeasurable f μ

/-- Every Borel map is universally measurable. -/
theorem universallyMeasurable_of_measurable {f : Oracle → Oracle}
    (hf : Measurable f) : UniversallyMeasurable f :=
  fun _ _ => hf.aemeasurable

namespace UniversallyMeasurable

theorem aemeasurable {f : Oracle → Oracle} (hf : UniversallyMeasurable f)
    (μ : MeasureTheory.Measure Oracle) [IsProbabilityMeasure μ] :
    AEMeasurable f μ :=
  hf μ inferInstance

/-- A measurable pullback is measured using its actual pushforward measure. -/
theorem comp_aemeasurable {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [IsProbabilityMeasure μ]
    {f : Oracle → Oracle} (hf : UniversallyMeasurable f)
    {g : X → Oracle} (hg : AEMeasurable g μ) :
    AEMeasurable (fun x => f (g x)) μ :=
  (hf.aemeasurable (μ.map g)).comp_aemeasurable hg

theorem comp_measurable {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [IsProbabilityMeasure μ]
    {f : Oracle → Oracle} (hf : UniversallyMeasurable f)
    {g : X → Oracle} (hg : Measurable g) :
    AEMeasurable (fun x => f (g x)) μ :=
  hf.comp_aemeasurable hg.aemeasurable

end UniversallyMeasurable

/-- The Borel Turing-reduction relation pulls back to a completed-measurable
event under two almost-everywhere measurable families. -/
theorem reduces_nullMeasurable {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} (A B : X → Oracle)
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) :
    NullMeasurableSet {x | Reduces (A x) (B x)} μ :=
  (hA.prodMk hB).nullMeasurable measurableSet_reduces

end Martin
