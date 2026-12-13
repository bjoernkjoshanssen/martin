module

public import Mathlib.Computability.TuringDegree
public import Mathlib.Data.Stream.Init
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The advertised countable-to-one cone theorems

This standalone statement surface imports only Mathlib and Lean core. It fixes
the ordinary Cantor-space Borel structure and actual Turing reducibility, with
the same definition names and bodies as the proved development. Countable
fibres mean literal inverse images of single output reals; invariance means
preservation of Turing equivalence, without a uniformity requirement.

The first theorem retains the Borel result registered in version 1. The second
assumes universal measurability and determinacy of the particular above-identity
payoff. The binary game is specified directly using total strategies on finite
histories. No global AD axiom or formal ZF+DC+AD interpretation is asserted.

The two `sorry` occurrences are Palomar's theorem-template holes, isolated from
the proved library. `Solution.lean` never imports `Challenge` and supplies both
proofs. No mathematical definition is left unspecified.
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

end Martin.Computability

namespace Martin

open MeasureTheory _root_.Martin.Computability

/-- Mutual Turing reducibility of Boolean oracles. -/
def Equivalent (x y : Oracle) : Prop := Reduces x y ∧ Reduces y x

/-- A map preserves Turing equivalence, without a uniformity assumption. -/
def TuringInvariant (f : Oracle → Oracle) : Prop :=
  ∀ ⦃x y⦄, Equivalent x y → Equivalent (f x) (f y)

/-- The Turing cone above its base. -/
def Cone (b : Oracle) : Set Oracle := {x | Reduces b x}

/-- A set contains all reals computing some fixed base. -/
def ContainsCone (s : Set Oracle) : Prop := ∃ b, Cone b ⊆ s

/-- The nonconstant alternative in Part I of Martin's conjecture. -/
def AboveIdentityOnCone (f : Oracle → Oracle) : Prop :=
  ContainsCone {x | Reduces x (f x)}

/-- Every literal fibre of a map is countable. -/
def CountableToOne (f : Oracle → Oracle) : Prop :=
  ∀ y, {x | f x = y}.Countable

/-- Measurability for every completed Borel probability measure on Cantor
space, expressed through almost-everywhere Borel representatives. -/
def UniversallyMeasurable (f : Oracle → Oracle) : Prop :=
  ∀ (μ : MeasureTheory.Measure Oracle), IsProbabilityMeasure μ → AEMeasurable f μ

end Martin

namespace Martin.Determinacy

open Martin.Computability

/-- In the alternating binary game with payoff `s`, one player has a total
strategy winning every play following it on that player's turns. The first
player moves at even times and wins on `s`; the second moves at odd times
and wins on its complement. -/
def BinaryDetermined (s : Set Oracle) : Prop :=
  (∃ σ : List Bool → Bool, ∀ x : Oracle,
    (∀ n, n % 2 = 0 → x n = σ (Stream'.take n x)) → x ∈ s) ∨
  (∃ σ : List Bool → Bool, ∀ x : Oracle,
    (∀ n, n % 2 = 1 → x n = σ (Stream'.take n x)) → x ∉ s)

end Martin.Determinacy

namespace PalomarMartin

open Martin Martin.Computability Martin.Determinacy

/-- A Borel map with countable literal fibres that preserves Turing equivalence
is above the identity on a Turing cone. No uniformity, order-preservation,
range-bound, or determinacy hypothesis is supplied. -/
theorem countableToOne_partOne (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f := by
  sorry

/-- A universally measurable map with countable literal fibres that preserves
Turing equivalence is above the identity on a cone, provided the binary game
with payoff `{x | x ≤_T f(x)}` is determined. Both regularity and local
determinacy are explicit hypotheses; no global AD principle is assumed. -/
theorem countableToOne_partOne_of_binaryDeterminacy
    (f : Oracle → Oracle) (hf : UniversallyMeasurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f)
    (hdet : BinaryDetermined {x | Reduces x (f x)}) :
    AboveIdentityOnCone f := by
  sorry

end PalomarMartin
