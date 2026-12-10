module

public import Martin.Measure.Coin
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Coordinate permutations of fair independent bits

This file supplies the measure-preserving action used by the shuffle argument.
The coordinate type is arbitrary, so row-column coordinates can be used directly.
-/

@[expose] public section

namespace Martin
open MeasureTheory

/-- Read coordinates through a map. -/
def reindex {ι κ : Type*} (e : ι → κ) (z : κ → Bool) : ι → Bool := z ∘ e

theorem measurable_reindex {ι κ : Type*} (e : ι → κ) : Measurable (reindex e) := by
  unfold reindex
  fun_prop

/-- An injective selection of coordinates has the corresponding fair product law. -/
theorem measurePreserving_reindex {ι κ : Type*} (e : ι → κ)
    (he : Function.Injective e) :
    MeasurePreserving (reindex e) (coinMeasure κ) (coinMeasure ι) where
  measurable := measurable_reindex e
  map_eq := by
    unfold coinMeasure reindex
    exact Measure.map_infinitePi_infinitePi_of_inj he

theorem coinMeasure_preimage_reindex {ι κ : Type*} (e : ι → κ)
    (he : Function.Injective e) {B : Set (ι → Bool)} (hB : MeasurableSet B) :
    coinMeasure κ (reindex e ⁻¹' B) = coinMeasure ι B :=
  (measurePreserving_reindex e he).measure_preimage hB.nullMeasurableSet

end Martin
