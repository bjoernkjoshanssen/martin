# Martin's Conjecture: the countable-to-one Borel case

This Lean 4 project investigates the following consequence of Tomasz Steifer's
[proposed quantitative range lemma](https://arxiv.org/abs/2612.13960):

> If `f : 2^ℕ → 2^ℕ` is Borel, countable-to-one, and preserves Turing equivalence,
> then `x ≤_T f(x)` on a Turing cone.

The development proves the deduction from Steifer's lemma to this conclusion,
using actual Turing reducibility backed by Mathlib. It also proves the analytic
majority-contraction lemma for explicit rational-column shuffles: if a Borel
error event has probability at most `1/8`, the event that at least 32 of its 64
shuffled children are errors has at most half that probability. This includes
the shuffle construction, finite Walsh expansion, the **252** variance bound
for finite-coordinate events, and the passage to arbitrary Borel events.

## Status

**The main theorem is conditional.** Its two explicit inputs are:

1. `SteiferLemma`: Steifer's Lemma 3.1, asserting that for every base `b`, the
   fair-coin probability of `b ≤_T f(b ⊕ z)` exceeds `7/8`.
2. `BorelConeTheorem`: Martin's cone dichotomy for Borel Turing-invariant sets.

These are definitions of propositions supplied as theorem arguments. Neither
has been proved here, and neither is declared as an axiom. This repository does
**not** yet contain an unconditional formalization of the countable-to-one
theorem, of Steifer's nonuniversality theorem, or of full Martin's Conjecture.

The library compiles on Lean and Mathlib **v4.36.0**. Its Lean source
contains no `sorry`, `admit`, custom axiom declarations, or `native_decide`.
The audit in `scripts/Audit.lean` reports kernel dependencies separately from
the substantial assumptions visible in each theorem statement.
For the checked main results it reports only the usual `propext`,
`Classical.choice`, and `Quot.sound` axioms (a subset for program completeness),
with no `sorryAx` or project-specific axioms.

### What is proved

| Component | Main declaration or file | Status |
|---|---|---|
| Actual Turing reducibility on Boolean oracles | `Computability/Oracle.lean` | Defined using Mathlib's `TuringReducible` |
| Oracle-program syntax, soundness and completeness | `OracleCode.turingReducible_iff_exists_code` | Proved |
| Countability below a fixed Turing degree | `Computability.countable_reduces` | Proved |
| Open halting fibres and Borel reducibility | `Computability.measurableSet_reduces` | Proved |
| Interleaving join, projections, least upper bounds, continuity | `Computability/Join.lean` | Proved |
| Uncountability of cones; exclusion of the constant alternative | `CountableToOne.not_constant_on_cone` | Proved |
| Product-measure estimate from two section estimates | `Measure.three_quarters_le_prod_inter` | Proved |
| Cofinality of the above-identity set | `cofinal_aboveIdentity_of_steiferBound` | Proved from the quantitative bound |
| Countable-to-one Part I | `countableToOne_partOne_of_steifer` | Proved from the two named inputs |
| Countable-to-one only on one cone | `countableToOneOn_cone_partOne_of_steifer` | Proved from the same inputs |
| Exact remaining constant-or-countable-fibres dichotomy | `borelPartOne_iff_countableDichotomy` | Proved from the same inputs |
| Finite-support color estimate | `Combinatorics.energy_colorOperator_le` | Proved independently, without either input |
| Explicit rational-column shuffles and their inverses | `Combinatorics/Shuffles.lean` | Constructed, with the color rule proved |
| Walsh orthogonality, mean zero and finite Parseval identity | `Measure/Walsh.lean` | Proved |
| Expansion of centered finite-coordinate functions | `Walsh.exists_expansion_of_cylinder_mean_zero` | Proved from a finite-dimensional basis |
| Variance bound for finite-coordinate events | `Measure.cylinder_childCount_variance_le` | Proved from the color rule |
| Extension of majority contraction to Borel events | `Measure.majority_contraction_of_cylinder_variance` | Proved by cylinder approximation |
| Majority contraction for the concrete shuffles | `shuffle_majority_contraction` | Proved without either main-theorem input |

The quantitative conclusion currently formalized is a lower bound of `3/4`
on the **product space of pairs** `(u,v)` for which
`b ⊕ (u ⊕ v) ≤_T f(b ⊕ (u ⊕ v))`. This suffices for cofinality. The stronger
single-real, almost-everywhere conclusion is explained in the mathematical
notes but is outside the selected formalization path. The target is the cone
conclusion, and neither an interleaving measure identity nor a zero-one upgrade
is needed for that deduction.

### Checked analytic milestone

The coordinate space is `Position = ℤ × ℚ`, with independent fair bits. For the
64 explicitly defined position permutations `positionShuffle s`, write
`shuffleChild s z = z ∘ positionShuffle s`. Then the new theorem says

\[
\mu(B)\le\frac18
\quad\Longrightarrow\quad
\mu\bigl\{z:\#\{s:\operatorname{shuffleChild}_s(z)\in B\}\ge32\bigr\}
\le\frac{\mu(B)}2.
\]

Its only hypotheses are measurability of `B` and the displayed smallness bound.
The shuffles, their measure preservation, the Walsh expansion, and the
contraction estimate are proved, not supplied as assumptions. The children are
not assumed independent.

The economical route proves variance only for finite-coordinate events, then
approximates a Borel event in symmetric-difference measure. A general Borel
variance theorem is not needed. The explicit shuffle formulas and inverses are
ordinary Lean definitions; a theorem expressing their effectiveness in the
project's oracle-program encoding is still required for the later decoder.

## Main theorem

The declaration has the following form, with the substantial inputs visible:

```lean
theorem countableToOne_partOne_of_steifer
    (hSteifer : SteiferLemma) (hcone : BorelConeTheorem)
    (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f
```

Here `Oracle = ℕ → Bool`, `Reduces` is Mathlib's actual Turing reducibility on
total characteristic functions, and measurability uses the usual Borel
structure on Cantor space. Invariance means preservation of Turing equivalence;
no uniformity or preservation of the reducibility ordering is assumed.

The deduction uses Steifer's Lemma 3.1 **as stated for countable-to-one maps**.
There is no need to replace the map by an injection first. See
[the proof and roadmap](docs/Proof-and-roadmap.md) for the short Fubini argument
and the distinction between the mathematical conclusion and the formal status.

## Build and audit

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

`lean-toolchain` and `lake-manifest.json` pin the checked versions. The project
depends only on Mathlib and its inherited packages; neither `klr`, `tt-auto`,
nor an external determinacy project is a Lake dependency.

## Next milestones

1. Prove the finite-table predictor and the recursive majority decoder, with
   correct treatment of partial child computations. Connect these to the
   quantitative `SteiferLemma`, including effective coding of the shuffles.
2. Integrate a checked Lusin–Novikov theorem for the countable-fibre labeling
   used by the predictor. Mathlib's Lusin–Souslin theorem is available for the
   injective subcase, but the target remains the countable-to-one result.
3. Derive the Borel cone theorem from a port of the existing Borel determinacy
   formalization, including the computability of plays from coded strategies.

The analytic contraction milestone is complete. Its connection to the
predictor and decoder is still needed to prove `SteiferLemma`; the existing
main theorem therefore continues to take that lemma as an explicit input.
The mathematical claim of a proof in ZF+DC is also separate from this ordinary
classical Lean/Mathlib development; no formal analysis of foundational strength
is claimed.

## Provenance and references

The small computability modules are adapted, with their proofs retained, from
the Apache-2.0 projects:

- [bjoernkjoshanssen/klr](https://github.com/bjoernkjoshanssen/klr), commit
  `805216b492edfdd775969121f50e5eb5df8dcf64`: Boolean oracle helpers, join facts,
  and fair-coin definitions.
- [bjoernkjoshanssen/tt-auto](https://github.com/bjoernkjoshanssen/tt-auto), commit
  `3190d8d1a78e709297423d1343f68395127be5de`: explicit program encoding and the
  topology of oracle evaluation. The finite-tree encoding retains Kyle
  Miller's copyright and attribution.

The Fubini consequence and Walsh-based finite-support formulation were proposed
in the accompanying Claude draft dated December 9, 2026. This project simplifies
the deduction by applying Steifer's countable-to-one lemma directly.

- Tomasz Steifer, [*On the nonuniversality of Turing equivalence*](https://arxiv.org/abs/2612.13960),
  especially Lemma 3.1. This is a new, unrefereed preprint.
- Patrick Lutz and Benjamin Siskind,
  [*Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions*](https://arxiv.org/abs/2305.19646).
- Simon Thomas, [*Martin's Conjecture and Strong Ergodicity*](https://sites.math.rutgers.edu/~sthomas/MC6.pdf),
  especially Theorem 2.1.
- Sven Manthe, [*A formalization of Borel determinacy in Lean*](https://arxiv.org/abs/2502.03432).

Code is distributed under the Apache-2.0 license in [LICENSE](LICENSE).
