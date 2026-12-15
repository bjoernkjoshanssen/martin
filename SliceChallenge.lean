module

public import Mathlib.Computability.TuringDegree
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

/-!
# The random-slice dichotomy

Let f preserve Turing equivalence on Cantor space. Fix
any real b. Assume f is Borel or just measurable for the completed law
of this slice. Interleave it with independent unbiased bits z. Either
f(b ⊕ z) has one Turing degree almost surely, or f(b ⊕ z) computes
b ⊕ z almost surely. No countability assumption is imposed on fibres.

All definitions below are fixed using Mathlib alone. The single theorem
template is compared with the proof in SliceSolution.
-/

@[expose] public section

namespace Martin.Computability

/-- A set of natural numbers, presented by its characteristic bits. -/
abbrev Oracle := ℕ → Bool

/-- Convert an oracle bit to the natural-number output used by `RecursiveIn`. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

/-- The total natural-valued characteristic function exposed to oracle programs. -/
def oracleFunction (A : Oracle) : ℕ →. ℕ := fun n => Part.some (bit (A n))

/-- Turing reducibility, using Mathlib's actual relative recursive functions. -/
def Reduces (A B : Oracle) : Prop :=
  TuringReducible (oracleFunction A) (oracleFunction B)

/-- Place A on even positions and B on odd positions. -/
def join (A B : Oracle) (n : ℕ) : Bool :=
  if n.bodd then B (n / 2) else A (n / 2)

end Martin.Computability

namespace Martin

open MeasureTheory _root_.Martin.Computability

/-- Mutual Turing reducibility of Boolean oracles. -/
def Equivalent (x y : Oracle) : Prop := Reduces x y ∧ Reduces y x

/-- A map preserves Turing equivalence, without a uniformity assumption. -/
def TuringInvariant (f : Oracle → Oracle) : Prop :=
  ∀ ⦃x y⦄, Equivalent x y → Equivalent (f x) (f y)

/-- An unbiased bit. -/
noncomputable def fairBit : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure fairBit := by
  unfold fairBit
  infer_instance

/-- Independent fair bits on all natural-number coordinates. -/
noncomputable def fairCoin : Measure Oracle :=
  Measure.infinitePi (fun _ : ℕ => fairBit)

end Martin

namespace PalomarMartin

open Martin Martin.Computability MeasureTheory

/-- For each fixed base b, either the output degree is almost surely
constant on the slice or the output almost surely computes the full input.
The constant degree may depend on b. -/
theorem randomSliceDichotomy (f : Oracle → Oracle) (hf : Measurable f)
    (hi : TuringInvariant f) (b : Oracle) :
    (∃ a, ∀ᵐ z ∂fairCoin, Equivalent (f (join b z)) a) ∨
      (∀ᵐ z ∂fairCoin, Reduces (join b z) (f (join b z))) := by
  sorry

/-- Only the random-coordinate map at the specified base needs a Borel
representative almost everywhere. -/
theorem randomSliceDichotomy_of_aemeasurable (f : Oracle → Oracle) (hi : TuringInvariant f)
    (b : Oracle) (hf : AEMeasurable (fun z => f (join b z)) fairCoin) :
    (∃ a, ∀ᵐ z ∂fairCoin, Equivalent (f (join b z)) a) ∨
      (∀ᵐ z ∂fairCoin, Reduces (join b z) (f (join b z))) := by
  sorry

end PalomarMartin
