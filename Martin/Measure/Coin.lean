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
open scoped ENNReal

/-- A single unbiased bit. -/
noncomputable def fairBit : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure fairBit := by
  unfold fairBit
  infer_instance

/-- Independent unbiased bits, indexed by the natural numbers. -/
noncomputable def fairCoin : Measure Oracle :=
  Measure.infinitePi (fun _ : ℕ => fairBit)

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

end Martin
