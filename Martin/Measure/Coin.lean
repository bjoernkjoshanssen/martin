module

public import Martin.Computability.Join
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

/-!
# Fair-coin measure on Boolean oracles

The probability-space definitions are adapted from `Klr/Cantor.lean` in
`bjoernkjoshanssen/klr` (Apache-2.0).
-/

@[expose] public section
namespace Martin
open MeasureTheory
open Martin.Computability
open scoped ENNReal NNReal

/-- A single unbiased bit. -/
noncomputable def fairBit : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure fairBit := by
  unfold fairBit
  infer_instance

@[simp] theorem fairBit_singleton (b : Bool) : fairBit {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;>
    norm_num [fairBit, ProbabilityTheory.bernoulliMeasure_apply,
      unitInterval.toNNReal, unitInterval.symm]
  all_goals
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹
    norm_num

/-- Independent unbiased bits on an arbitrary coordinate type. -/
noncomputable def coinMeasure (ι : Type*) : Measure (ι → Bool) :=
  Measure.infinitePi (fun _ : ι => fairBit)

instance (ι : Type*) : IsProbabilityMeasure (coinMeasure ι) := by
  unfold coinMeasure
  infer_instance

/-- Independent unbiased bits, indexed by the natural numbers. -/
noncomputable def fairCoin : Measure Oracle :=
  Measure.infinitePi (fun _ : ℕ => fairBit)

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

end Martin
