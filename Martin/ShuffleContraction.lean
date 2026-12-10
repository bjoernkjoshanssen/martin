module

public import Martin.Combinatorics.Shuffles
public import Martin.Measure.Coordinate
public import Martin.Measure.FiniteVariance
public import Martin.Measure.Contraction

/-!
# The measurable shuffle contraction

For the explicit 64 row-column shuffles, an event of fair-coin measure at most
`1/8` has a majority-preimage event of at most half its measure.  The proof
combines the concrete color rule, finite Walsh expansion, and approximation of
arbitrary measurable events by finite-coordinate cylinders.
-/

@[expose] public section

namespace Martin

open MeasureTheory
open Combinatorics
open scoped ENNReal

/-- The child indexed by `s` reads the input through the explicit coordinate
shuffle: rows advance by one and rational columns undergo `columnShuffle s`. -/
def shuffleChild (s : Fin 64) (z : Position → Bool) : Position → Bool :=
  reindex (positionShuffle s) z

theorem measurable_shuffleChild (s : Fin 64) : Measurable (shuffleChild s) :=
  measurable_reindex (positionShuffle s)

theorem measurePreserving_shuffleChild (s : Fin 64) :
    MeasurePreserving (shuffleChild s) (coinMeasure Position) (coinMeasure Position) :=
  measurePreserving_reindex (positionShuffle s) (positionShuffle s).injective

/-- A measurable event of measure at most `1/8` contracts by at least a factor
of two when replaced by the event that at least 32 of its 64 shuffled children
belong to it.  All shuffles, their color rule, and the measure estimate are
proved for the explicit construction. -/
theorem shuffle_majority_contraction {B : Set (Position → Bool)}
    (hB : MeasurableSet B) (hsmall : (coinMeasure Position).real B ≤ 1 / 8) :
    (coinMeasure Position).real (Measure.majorityEvent shuffleChild B) ≤
      (coinMeasure Position).real B / 2 := by
  refine Measure.majority_contraction_of_cylinder_variance
    measurePreserving_shuffleChild ?_ hB hsmall
  intro J S hS
  have hrule : ∀ s T, supportColor (Walsh.supportMap (positionShuffle s) T) = s ↔
      supportColor T ≠ s := by
    intro s T
    exact supportShuffle_color s T
  rw [show shuffleChild = (fun s z => z ∘ positionShuffle s) from rfl]
  exact Measure.cylinder_childCount_variance_le supportColor positionShuffle hrule J S hS

/-- Extended-nonnegative-real form of `shuffle_majority_contraction`, convenient
for composing the estimate with ordinary measure inequalities. -/
theorem shuffle_majority_contraction_ennreal {B : Set (Position → Bool)}
    (hB : MeasurableSet B) (hsmall : coinMeasure Position B ≤ (1 / 8 : ℝ≥0∞)) :
    coinMeasure Position (Measure.majorityEvent shuffleChild B) ≤ coinMeasure Position B / 2 := by
  have hreal : (coinMeasure Position).real B ≤ (1 / 8 : ℝ) := by
    rw [measureReal_def]
    calc
      _ ≤ (1 / 8 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by norm_num) hsmall
      _ = 1 / 8 := by norm_num
  have h := shuffle_majority_contraction hB hreal
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_ofNat] using h

end Martin
