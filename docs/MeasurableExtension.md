# Countable-to-one maps beyond the Borel case

The theorem `Martin.countableToOne_partOne_of_local_determinacy` states:

> Let `f : Oracle → Oracle` be universally measurable, countable-to-one, and
> Turing invariant. If the binary game with payoff
> `{x | Reduces x (f x)}` is determined, then `f` is above the identity on a
> Turing cone.

The payoff and its determinacy are the concrete game defined in
`Martin/Determinacy/BorelGame.lean`. Determinacy is an explicit hypothesis
about this one set. No global axiom of determinacy or global measurability
principle is introduced.

The existing theorem `Martin.countableToOne_partOne` still proves the Borel
case with just Borelness, countable fibres, and Turing invariance as its
hypotheses. The proposed version 2 Palomar package selects both that theorem
and the measurable extension through the explicit game interface below.

## Independent game statement

`Martin.Determinacy.BinaryDetermined s` spells out determinacy using only
finite binary histories, total strategies, and natural-number parity:

```lean
(∃ σ : List Bool → Bool, ∀ x : Oracle,
  (∀ n, n % 2 = 0 → x n = σ (Stream'.take n x)) → x ∈ s) ∨
(∃ σ : List Bool → Bool, ∀ x : Oracle,
  (∀ n, n % 2 = 1 → x n = σ (Stream'.take n x)) → x ∉ s)
```

The first player moves at even times and wins on `s`; the second moves at
odd times and wins on its complement. `BinaryPayoff.lean` proves that native
game-library determinacy implies this interface, and that this interface
gives the cone dichotomy for invariant payoffs. It is proved for every Borel
payoff as well.

`Martin.countableToOne_partOne_of_binaryDeterminacy` combines that cone
argument with the existing measurable cofinality theorem. This is the version
reproduced independently in `Challenge.lean`, so the statement can import only
Mathlib and Lean core without importing the project's game implementation.
The native `countableToOne_partOne_of_local_determinacy` theorem is unchanged.

## Exact regularity assumption

`Martin.UniversallyMeasurable f` means

```lean
∀ (μ : MeasureTheory.Measure Oracle),
  IsProbabilityMeasure μ → AEMeasurable f μ
```

The measurable structure on `Oracle = ℕ → Bool` is its usual Borel
structure. `AEMeasurable f μ` means that `f` agrees almost everywhere with a
Borel map. For this target space it is equivalent to measurability for the
completion of `μ`.

Every Borel map satisfies this assumption. Universal measurability also
supplies completed measurability after precomposition with a measurable map:
apply it to that map's pushforward probability measure. This controls both
the fixed-base join fibres and the joint maps in the product-space argument.
Ordinary fair-coin almost-everywhere measurability of `f` alone would not
control its restriction to every null join fibre.

The proof retains the existing coordinate space `Position = ℤ × ℚ` and its
probability measure. Its coded distribution `positionCoin` is used directly;
it need not be identified with ordinary fair coin.

## Proof architecture

Fix a base `b`, and write `F(z) = f(b ⊕ encodeCoordinates(z))`.

1. Almost-everywhere measurability supplies a Borel conull set `N₀` on which
   the actual `F` is Borel. Lusin–Novikov applies to this restriction, whose
   fibres are countable, and gives a Borel natural-number fibre label.
2. Extend the label by zero outside `N₀`, and tag the actual `F(z)` everywhere
   with the input's distinguished bit and the finite unary label. The
   resulting oracle `D(z)` is Turing equivalent to `F(z)` everywhere and has
   the correct first bit everywhere. Its restriction to `N₀` is Borel and
   injective.
3. On the Borel conull set
   `N = N₀ ∩ ⋂ s : Fin 64, shuffleChild s ⁻¹' N₀`, both `D` and all the child
   outputs are Borel. Apply the existing finite predictor on this subtype.
   Lift its exceptional set to the ambient space and include `Nᶜ`; the
   error set is Borel and still has measure less than `1/32`.
4. The existing recursive decoder, good sets, and contraction estimate apply
   unchanged. The initial good set is still the whole space: at depth zero
   the first tag bit is correct everywhere. At positive depth, the good-set
   condition requires each current parent prediction to avoid the
   exceptional set. No closure under the full group of shuffles and row
   twists is needed.
5. The resulting Borel good set has measure greater than `7/8`, and every
   output there computes `b`. A lower bound transfers through coordinate
   coding using `Measure.le_map_apply`, without requiring the target event
   to be Borel.
6. The completed-measure Fubini formula `Measure.prod_apply₀` and
   inclusion–exclusion recover both halves of an input on a product set of
   measure at least `3/4`. This proves cofinality of the above-identity set.
7. A winning strategy for its particular binary game is coded by a real.
   Above this code, the existing effective-play argument yields a cone or
   a complementary cone. Cofinality rules out the complementary cone.

The argument does not choose Borel witnesses for individual sections
uniformly. Joint completed measurability supplies the Fubini hypothesis.
The single-real almost-everywhere strengthening and its zero–one argument
are outside the selected route to the cone conclusion.

## Main declarations

| Declaration | Conclusion |
|---|---|
| `exists_conull_measurable_restriction` | A Borel conull domain for an almost-everywhere measurable function |
| `exists_finitePredictor_on_conull` | An ambient Borel error set and one finite-prefix oracle predictor |
| `exists_measurable_position_range_bound_of_aemeasurable` | A Borel good set of measure greater than `7/8` |
| `countableToOne_aemeasurable_position_range_bound` | The completed-measurable fixed-base range bound |
| `cofinal_aboveIdentity_of_universallyMeasurable_countableToOne` | Cofinality, without any determinacy hypothesis |
| `countableToOne_partOne_of_local_determinacy` | A cone, assuming determinacy of the particular payoff |
| `countableToOne_partOne_of_binaryDeterminacy` | The same cone conclusion with the explicit total-strategy hypothesis used by Palomar |

## Relation to the AD argument

The extension follows Section 11 of the supplied December 2026 proof sketch,
with the finite conull restriction above replacing its invariant conull
core. It reuses the quantitative route from Steifer's
[preprint](https://arxiv.org/abs/2612.13960) already formalized in this project.

In ordinary mathematical reasoning over ZF + DC + AD, the required
regularity and determinacy hold for all the functions and sets in question.
For the regularity fact, see Fremlin, *Measure Theory*, Chapter 56,
[§567G](https://www1.essex.ac.uk/maths/people/fremlin/chap56.pdf). Martin's
cone theorem and its cofinality formulation are recalled in Lutz–Siskind,
[Theorem 1.1](https://arxiv.org/html/2305.19646v3).

That set-theoretic passage is not formalized here. The Lean theorem is in
ordinary classical foundations and explicitly assumes universal
measurability of `f` and determinacy of its particular payoff. It neither
postulates full AD for all ambient Lean sets nor certifies a derivation in
ZF + DC + AD. The foundational boundary is the one described in Remark 11.4
of the supplied sketch.

## Verification

```sh
lake build Martin Challenge Solution
lake env lean scripts/AuditMeasurable.lean
lake env lean scripts/Audit.lean
```

`AuditMeasurable.lean` checks the exact transitive axiom reports for the new
principal declarations. Its permitted dependencies are `propext`,
`Classical.choice`, and `Quot.sound`; the local regularity and determinacy
conditions remain visible theorem hypotheses. The Lean verification workflow
also checks the extension with the toolchain's `leanchecker`.

The root Palomar preflight checks the independently stated Borel result and
the extension with explicit local measurability and binary determinacy
hypotheses. The [submission notes](palomar.md) identify the registered version 1
and the proposed version 2 package; verification alone is not registration.
