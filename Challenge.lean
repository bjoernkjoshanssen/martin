module

public import Mathlib.Computability.TuringDegree
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The advertised Borel countable-to-one theorem

This standalone statement surface imports only Mathlib and Lean core. It fixes
the ordinary Cantor-space Borel structure and actual Turing reducibility, with
the same definition names and bodies as the proved development. Countable
fibres mean literal inverse images of single output reals; invariance means
preservation of Turing equivalence, without a uniformity requirement.

The sole `sorry` below is Palomar's theorem-template hole. It is isolated from
the proved library: `Solution.lean` imports `Martin.Main`, never `Challenge`,
and supplies the actual proof. No mathematical definition is left unspecified.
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

open _root_.Martin.Computability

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

end Martin

namespace PalomarMartin

open Martin Martin.Computability

/-- A Borel map with countable literal fibres that preserves Turing equivalence
is above the identity on a Turing cone. No uniformity, order-preservation,
range-bound, or determinacy hypothesis is supplied. -/
theorem countableToOne_partOne (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f := by
  sorry

end PalomarMartin
