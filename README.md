# Martin's Conjecture: the countable-to-one case

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-11-000059.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000059)

This Lean 4 project formalizes the following consequence of the quantitative
argument in Tomasz Steifer's [preprint](https://arxiv.org/abs/2612.13960):

> If `f : 2^ℕ → 2^ℕ` is Borel, countable-to-one, and preserves Turing equivalence,
> then `x ≤_T f(x)` on a Turing cone.

The project also proves the [random-slice dichotomy](#the-random-slice-dichotomy)
for every Turing-invariant map measurable on the specified slice, including
all universally measurable maps. The linked Palomar entry concerns
the countable-to-one result. The [separate random-slice package](palomar/random-slice/)
has its own Comparator configuration and submission instructions.

The main declaration `Martin.countableToOne_partOne` uses actual Turing
reducibility backed by Mathlib. Its proof includes the analytic
majority-contraction lemma for explicit rational-column shuffles: if a Borel
error event has probability at most `1/8`, the event that at least 32 of its 64
shuffled children are errors has at most half that probability. This includes
the shuffle construction, finite Walsh expansion, the **252** variance bound
for finite-coordinate events, and the passage to arbitrary Borel events.
It supplies a finite-prefix predictor compiled into an actual oracle program,
primitive-recursive shuffles, and a recursive majority decoder with fair
simulation of possibly diverging children. These now prove the sufficient
position-space range bound for **Borel countable-to-one invariant maps**, using
a port of Lusin–Novikov to construct the required fibre label. A port of Borel
determinacy and an effective strategy-coding argument supply the Borel cone
theorem and complete the deduction.

## Status

**The main theorem has only the three hypotheses on the function:** Borelness,
countable fibres, and preservation of Turing equivalence. In `Martin/Main.lean`,
`countableToOne_partOne` combines the quantitative position-space bound and
Fubini cofinality argument with `borelConeTheorem`, proved in
`Martin/Determinacy/Cone.lean`. No range lemma, fibre-label existence theorem,
cone theorem, or determinacy assertion is an extra hypothesis of this result.

This is the **Borel countable-to-one case of Part I**, not full Martin's
Conjecture or Steifer's nonuniversality theorem. No uniformity is assumed of
the map's preservation of Turing equivalence.

The original `countableToOne_partOne_of_steifer` API retains explicit
`SteiferLemma` and `BorelConeTheorem` arguments. The new direct route uses a
sufficient position-space estimate and does not instantiate the literal
standard-`fairCoin` statement in `SteiferLemma`.

The development targets Lean and Mathlib **v4.36.0**, using the usual classical
Lean foundations. The audit in `scripts/Audit.lean` reports kernel dependencies
separately from the assumptions visible in theorem statements; the relevant
standard axioms are `propext`, `Classical.choice`, and `Quot.sound`. The build
and audit commands are given below.

### Extension beyond Borel maps

The extension theorem
`Martin.countableToOne_partOne_of_local_determinacy` proves the cone conclusion
for **universally measurable**, countable-to-one, Turing-invariant maps,
assuming determinacy of the binary game with the particular payoff
`{x | Reduces x (f x)}`. The intermediate theorem
`cofinal_aboveIdentity_of_universallyMeasurable_countableToOne` proves
cofinality without any determinacy hypothesis.

Universal measurability is defined by `AEMeasurable f μ` for every Borel
probability measure `μ`. It supplies the completed measurability of all
fixed-base and joint pullbacks used in the proof. Lusin–Novikov and the
finite predictor are applied on Borel conull restrictions; the existing
oracle decoder and contraction proof then give the same quantitative bound.

The [extension account](docs/MeasurableExtension.md) gives the exact statement,
proof, and foundational scope. ZF + DC + AD supplies the hypotheses in
ordinary mathematics, but that set-theoretic implication is not formalized
here. The theorem has explicit local assumptions and introduces no global
AD axiom.

For an independent Mathlib-only statement, the theorem
`Martin.countableToOne_partOne_of_binaryDeterminacy` exposes the game hypothesis
as `BinaryDetermined`: one player has a total strategy on finite binary
histories that wins every play following it. The native game-library
determinacy hypothesis implies this explicit form, and the original API
remains available. The root Palomar challenge selects both the original Borel
theorem and this extension, with all regularity and game hypotheses stated
explicitly.

`scripts/AuditMeasurable.lean` enforces the standard-axiom reports for the new
principal declarations, and the Lean workflow builds and checks the extension.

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
| Original conditional countable-to-one Part I | `countableToOne_partOne_of_steifer` | Proved from the two named inputs |
| Countable-to-one only on one cone | `countableToOneOn_cone_partOne_of_steifer` | Proved from the same inputs |
| Equivalence with the remaining constant-or-countable-fibres dichotomy | `borelPartOne_iff_countableDichotomy` | Conditional equivalence; the dichotomy is not proved |
| Finite-support color estimate | `Combinatorics.energy_colorOperator_le` | Proved independently, without either input |
| Explicit rational-column shuffles and their inverses | `Combinatorics/Shuffles.lean` | Constructed, with the color rule proved |
| Walsh orthogonality, mean zero and finite Parseval identity | `Measure/Walsh.lean` | Proved |
| Expansion of centered finite-coordinate functions | `Walsh.exists_expansion_of_cylinder_mean_zero` | Proved from a finite-dimensional basis |
| Variance bound for finite-coordinate events | `Measure.cylinder_childCount_variance_le` | Proved from the color rule |
| Extension of majority contraction to Borel events | `Measure.majority_contraction_of_cylinder_variance` | Proved by cylinder approximation |
| Majority contraction for the concrete shuffles | `shuffle_majority_contraction` | Proved without either main-theorem input |
| Primitive-recursive rational shuffles and inverses | `Computability/Shuffles.lean` | Proved uniformly in the shuffle index |
| Coding positions and preserving the parent/child degree | `Computability.encoded_positionShuffle_equivalent` | Proved using actual Turing reductions |
| Countable-valued finite-prefix approximation | `Measure.exists_countableTable_error_lt` | Proved for every finite measure |
| Prediction through an injective Borel observation | `Measure.exists_observationTable_error_lt` | Proved using Mathlib's Lusin–Souslin theorem |
| Borel selection of correct program indices | `OracleCode.exists_measurable_program_tuple` | Proved from Borel evaluation correctness |
| Compilation of finite program tables | `OracleCode.exists_prefix_dispatch_code` | One fixed code, preserving partial computations |
| Uniform oracle predictor outside a small Borel set | `exists_finitePredictor` | Proved from pointwise reductions and an injective observation |
| Tagged shuffle predictor, with error below `1/32` | `exists_tagged_shuffle_predictor` | Proved given an explicit separating Borel label |
| Strict majority with arbitrary partial child computations | `Decoder.decode_succ_of_good_children` | Proved; the other children may diverge |
| One actual relative computation for every decoding depth | `Decoder.decode_recursiveIn` | Proved using fair finite simulation |
| Successful decoding gives actual Turing reducibility | `Decoder.decode_reduces` | Proved |
| Row flips preserve measure, commute with shuffles, and preserve degree over the base | `Decoder/RowFlip.lean`, `Decoder/RowFlipEffective.lean` | Proved |
| One Borel good set of measure greater than `7/8` for all depths | `Decoder.seven_eighths_lt_measure_goodAll` | Proved from predictor error below `1/32` |
| Recovery of every base bit on the good set | `Decoder.decode_goodAll` | Proved by induction |
| Quantitative position-space range bound | `position_range_bound_of_label` | Proved given an explicit separating Borel label |
| Cone conclusion from Borel fibre labeling | `aboveIdentityOnCone_of_fibreLabel` | Proved given a global Borel label and `BorelConeTheorem` |
| Continuous-map Lusin–Novikov dichotomy | `Descriptive.LusinNovikov.lusin_novikov` | Gordon's proof ported and checked |
| Compatible Polish topology making a Borel map continuous | `Descriptive.exists_polish_continuous` | Proved using Mathlib refinement |
| Borel fibre labels from countable fibres | `Descriptive.exists_fibreLabel_of_countable_fibres` | Proved on standard Borel spaces |
| Quantitative range bound for countable-to-one maps | `countableToOne_position_range_bound` | Proved without a label or range-lemma assumption |
| Cofinality of the above-identity set | `cofinal_aboveIdentity_of_countableToOne` | Proved without determinacy |
| Countable-to-one Part I from the Borel cone theorem | `countableToOne_partOne_of_borelCone` | Intermediate API with an explicit cone-theorem input |
| Position-space bound implies the cone conclusion | `aboveIdentityOnCone_of_positionBound` | Proved from that bound and the Borel cone theorem |
| Borel determinacy | `GaleStewartGame.borel_determinacy` | Manthe's proof ported into the project |
| Effective play from a coded strategy and opponent | `Determinacy.play_reduces_join`, `Determinacy.opponent_reduces_play` | Actual Turing reductions |
| Martin's Borel cone theorem | `borelConeTheorem` | Derived from Borel determinacy and effective play |
| Borel countable-to-one Part I | `countableToOne_partOne` | Main theorem; only the hypotheses on the function |
| Universally measurable countable-to-one Part I | `countableToOne_partOne_of_binaryDeterminacy` | Cone conclusion under explicit determinacy of the above-identity payoff |

For the final cone deduction, the checked quantitative conclusion is a lower bound of `3/4`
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
now proved primitive recursive under canonical rational coding, and the coded
parent and child are proved Turing equivalent.

### Checked predictor milestone

Suppose `D : X → Oracle` is Borel and injective on a standard Borel space,
`B i : X → Oracle` is a finite family of Borel maps, and
`B i x ≤_T D x` for every `i,x`. For any finite measure `μ` and `ε>0`,
`exists_finitePredictor` constructs **one fixed oracle program** `Q` and one
Borel exceptional set `U`, with `μ(U)<ε`, such that

\[
Q^{D(x)}(i,j)=B_i(x)(j)
\qquad(x\notin U,\text{ all }i,j).
\]

The same exceptional set controls all children and all output bits. The proof
selects correct program indices measurably, predicts their finite tuple from
a finite prefix of `D(x)`, and compiles the resulting finite table of actual
programs. A guarded branch construction preserves divergence of the selected
entry without evaluating an unselected entry. No universal interpreter is
needed.

For the concrete application, set `F(z)=f(b⊕encodeCoordinates(z))` and
`D(z)=z(0,0) 0^{label(z)} 1 F(z)`. The code proves that a measurable label
separating points in each fibre of `F` makes `D` a Borel injection with
`D(z)≡_T F(z)`. It then constructs the predictor of all 64 `D(shuffleChild s z)`
with one exceptional set of measure below `1/32`. **Existence of the separating
Borel label from countable fibres is now proved by the Lusin–Novikov port.**

The canonical coordinate coding places bits at their codes and puts `false`
at unused natural positions. Its distribution `positionCoin` is the pushforward
of the coordinate coin measure; it is not identified with ordinary `fairCoin`.
The existing Fubini deduction works for any probability measure, and the new
`PositionBound.lean` formally connects this position-space route to the desired
cone conclusion. A dense computable enumeration of positions is unnecessary.

### Checked decoder and range-bound milestone

Write `R_m z(k,q) = z(k,q) XOR b(m+k)`, extending `b` by zero at negative
integer indices. The row flips preserve fair product measure, satisfy
`L_s (R_m z) = R_(m+1) (L_s z)`, and preserve the input's Turing degree after
joining with `b`. Comparing the distinguished bits of `z` and `R_m z` reads
`b(m)`.

At depth zero the decoder makes this comparison. At the next depth it runs
the 64 child decoders fairly and returns as soon as 33 agree. The effective
proof uses bounded simulations and syntactic iteration on program codes, with
the requested depth as an input. It never waits for a diverging child before
trying the other votes. The checked `exists_decoder_code` statement has
quantifiers `∀ Q u v, ∃ c, ∀ n`: for each pair of parent oracles, one code
works for every query. This is enough for actual Turing reducibility; a
stronger code choice uniform across all parent oracles is not asserted.

For a predictor exceptional set `U` of measure `δ<1/32`, define nested good
sets by requiring that both parent predictions succeed and at least 33
children are good at the previous depth. The already proved contraction gives

\[
\mu(G_{m,n+1}^{c})
\le 2\delta+\tfrac12\mu(G_{m+1,n}^{c})
\le 4\delta.
\]

Continuity of measure retains this bound on the union of all bad levels.
Consequently, with probability greater than `7/8`, the decoder recovers
every bit of `b`. The paired tagged outputs are computable from `F(z)`, so
the resulting theorem is

\[
\mu\{z:b\le_T f(b\oplus\kappa(z))\}>\frac78.
\]

`position_range_bound_of_label` assumes Borelness, Turing invariance, and an
explicit separating Borel label for the fibres of `F`. It assumes neither the
decoder nor the quantitative bound. From one global Borel fibre label for
`f`, `aboveIdentityOnCone_of_fibreLabel` supplies the labels at every base and
applies the Fubini/cone deduction. The global label is constructed from countable
fibres, and `borelConeTheorem` supplies the cone input for the final theorem.

### Checked Borel fibre-label milestone

Connor Gordon's continuous-map Lusin–Novikov proof is ported into three
modules: the sigma-ideal/null-family argument, the geometric decomposition,
and the splitting/Cantor-scheme dichotomy. It proves that a continuous map
between the relevant Polish spaces has either a countable Borel cover by
sets of injectivity or an injective Cantor-space image inside one fibre.
Countable fibres exclude the latter alternative.

Mathlib's Polish topology refinement makes a Borel map continuous while
preserving the Borel sets. On the resulting countable cover, assign each
point the least index of a piece containing it. This is a measurable
natural-valued label separating every fibre. Thus
`exists_fibreLabel_of_countable_fibres` applies to any measurable map with
countable fibres between standard Borel spaces.

`countableToOne_position_range_bound` combines that label with the checked
quantitative proof, and `cofinal_aboveIdentity_of_countableToOne` applies
Fubini. Neither theorem assumes determinacy or a quantitative range lemma.

### Borel determinacy and the cone theorem

Sven Manthe's Borel determinacy proof is included in
`Martin/Determinacy/BorelDet`, ported to the pinned Mathlib version. For the
cone argument, a winning binary strategy is represented by a total function
`σ : List Bool → Bool`, and all of its values are encoded in one oracle
`strategyCode σ`.

The opponent writes an arbitrary real `z` on its turns. The resulting play
is computable from `strategyCode σ ⊕ z`, and `z` is computable from the play
by taking the opponent's parity of coordinates. If `z` computes the strategy
code, the play therefore has exactly the Turing degree of `z`. For a Borel
Turing-invariant payoff set, the winning strategy forces either membership
or nonmembership throughout the cone above its code. This proves the Borel
cone dichotomy. Applied to the already proved cofinal set
`{x | x ≤_T f(x)}`, it gives a cone contained in that set.

## Main theorems

The original Borel declaration is:

```lean
theorem countableToOne_partOne (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f
```

The measurable extension has the following explicit local hypotheses:

```lean
theorem countableToOne_partOne_of_binaryDeterminacy
    (f : Oracle → Oracle) (hf : UniversallyMeasurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f)
    (hdet : BinaryDetermined {x | Reduces x (f x)}) :
    AboveIdentityOnCone f
```

Here `Oracle = ℕ → Bool`, `Reduces` is Mathlib's actual Turing reducibility on
total characteristic functions, and measurability uses the usual Borel
structure on Cantor space. Invariance means preservation of Turing equivalence;
no uniformity or preservation of the reducibility ordering is assumed.

The range-bound proof constructs the Borel fibre label, the tagged predictor,
and the actual decoder. The final deduction applies the proved Borel cone
theorem to the cofinal above-identity set. See
[the proof and roadmap](docs/Proof-and-roadmap.md) for the full dependency path.

## Build and audit

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/AuditMeasurable.lean
```

`lean-toolchain` and `lake-manifest.json` pin the versions. The project
depends only on Mathlib and its inherited packages; neither `klr`, `tt-auto`,
nor an external determinacy project is a Lake dependency.

## Scope and limitations

The selected Palomar targets are the cone conclusion for Borel countable-to-one
invariant maps and its extension to universally measurable maps under
determinacy of their particular above-identity payoff. The optional
almost-everywhere strengthening and the open cases of Martin's Conjecture are
outside the selected route. A derivation in ZF + DC + AD is not formalized.

The literal standard-`fairCoin` `SteiferLemma` proposition is not instantiated
by the position-space route. The mathematical claim of a proof in ZF+DC is
also separate from this ordinary classical Lean/Mathlib development; no
formal analysis of foundational strength is claimed.

## Palomar submission package

The repository includes a small Mathlib-only `Challenge.lean`, its proved
`Solution.lean`, `comparator.json`, and `formalization.yaml`. The advertised
declarations are `PalomarMartin.countableToOne_partOne` and
`PalomarMartin.countableToOne_partOne_of_binaryDeterminacy`. The Challenge
contains two isolated theorem-template holes; the proved library does not
import it and has no proof admissions.

[PALOMAR-2026-12-11-000059 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000059&version=1)
registers the original Borel result at commit
`7f9c7073a8714f08bd471a219c4964ada9349beb`. This snapshot prepares a proposed
version 2 retaining that result and adding the conditional measurable extension;
it does not claim that version 2 is registered.

The [Palomar preparation notes](docs/palomar.md) give the exact claim,
verification commands, current pinned full-preflight workflow, provenance,
and submission fields. Use a public 40-character commit covered by a passing
full preflight. Preparation and verification are separate from Palomar
registration.

## Provenance and references

The small computability modules are adapted, with their proofs retained, from
the Apache-2.0 projects:

- [bjoernkjoshanssen/klr](https://github.com/bjoernkjoshanssen/klr), commit
  `805216b492edfdd775969121f50e5eb5df8dcf64`: Boolean oracle helpers, join facts,
  and fair-coin definitions.
- The rational arithmetic portion of the same project's
  `Klr/ComputableRational.lean`, commit `81f5fef2de3142aad714624033a5aa4f12031a6b`,
  supplies canonical rational coding; rational floor and the shuffle
  effectiveness proofs are added here.
- The relative-search, parametric-evaluation, and finite-oracle-simulation
  helpers are adapted from the same project's commit
  `24cb44d7239f908a614b148692ad4a7d433e0694`. The recursive decoder and the
  partial-function finite-prefix transfer are proved here.
- [bjoernkjoshanssen/tt-auto](https://github.com/bjoernkjoshanssen/tt-auto), commit
  `3190d8d1a78e709297423d1343f68395127be5de`: explicit program encoding and the
  topology of oracle evaluation. The finite-tree encoding retains Kyle
  Miller's copyright and attribution.

The descriptive-set-theoretic modules retain Connor Gordon's Apache-2.0
copyright and proof from
[crgordon0/LusinNovikovLean](https://github.com/crgordon0/LusinNovikovLean),
commit `0f35b27d7c8f86dc17cc87085e399e9957bf6541`. Its single file is split
into three modules and updated for the pinned Mathlib APIs. The topology
refinement and least-piece labeling bridges are added here.

The Borel determinacy modules are ported from
[sven-manthe/A-formalization-of-Borel-determinacy-in-Lean](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean),
commit `42bc874b2357ca7e7573b31854a0d09761e11e41`, retaining Apache-2.0
attribution. The proof is included in the import graph; it is not introduced
as an axiom. The binary-game bridge, effective strategy coding, and Turing
cone deduction are added here.

The Fubini consequence and Walsh-based finite-support formulation were proposed
in the accompanying Claude draft dated December 9, 2026. This project follows
the direct quantitative-range-bound and Fubini route to the cone conclusion.

- Tomasz Steifer, [*On the nonuniversality of Turing equivalence*](https://arxiv.org/abs/2612.13960),
  especially Lemma 3.1. This is a new, unrefereed preprint.
- Patrick Lutz and Benjamin Siskind,
  [*Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions*](https://arxiv.org/abs/2305.19646).
- Simon Thomas, [*Martin's Conjecture and Strong Ergodicity*](https://sites.math.rutgers.edu/~sthomas/MC6.pdf),
  especially Theorem 2.1.
- Sven Manthe, [*A formalization of Borel determinacy in Lean*](https://arxiv.org/abs/2502.03432).

Code is distributed under the Apache-2.0 license in [LICENSE](LICENSE).

## The random-slice dichotomy

[`Martin.RandomSlice.randomSliceDichotomy`](Martin/ExpansionEnd.lean) proves
the following for every Borel Turing-invariant $f$ and **every** base $b$.
For a fair coin sequence $Z$, exactly one of the following holds.

- There is a real $a$ such that $f(b\oplus Z)\equiv_T a$ almost surely.
- Almost surely $b\oplus Z\le_T f(b\oplus Z)$.

The degree in the first alternative may depend on $b$. The theorem is
stated as a disjunction in [RandomSlice.lean](Martin/RandomSlice.lean),
where `slice_exclusive` proves incompatibility. This leaves open the
stable case of Martin's Conjecture Part I.

### Measurability at one base

[`Martin.RandomSlice.randomSliceDichotomy_of_aemeasurable`](Martin/SliceExtension.lean)
gives the same conclusion for a Turing-invariant $f$ assuming only

```lean
AEMeasurable (fun z => f (join b z)) fairCoin
```

A Borel representative $h$ of the slice agrees with $f(b\oplus z)$ on
a Borel conull set $C$. To preserve invariance even on exceptional inputs,
look for a $z\in C$ with $x\equiv_T b\oplus z$. Every witness satisfies
$z\le_T x$, so a countable list of Borel oracle readouts suffices. Take
$h(z)$ for the first passing readout and use $b$ when none passes.
Existence of a witness depends only on the degree of $x$. Whenever one
exists, every choice gives the degree of $f(x)$. The resulting Borel
invariant map therefore suffices for the original theorem at $b$.

[`randomSliceDichotomy_of_universallyMeasurable`](Martin/SliceExtension.lean)
applies this argument at every base using the pushforward of fair-coin
measure. In ZF + AD, each bit of any real-valued slice has a measurable
preimage of 1. Countable choice for sets of reals gives Borel codes
simultaneously for representatives of these sets modulo null sets.
This last deduction for arbitrary Turing-invariant maps under AD is
informal. The Lean proofs use no global regularity or determinacy axiom.

### The meaning of `d`

In [`Blocks.gain_regimes`](Martin/Projection.lean), first fix the Turing invariant
map $f$ and a base $b$ (called `x` in the theorem). Draw a fair coin sequence
$Z$ and observe $Y=f(b\oplus Z)$. At $p=2^j$, write $U$ for the first $p$ bits
of $Z$ and $V$ for the next $p$. Let $q(u,y,v)$ be the conditional probability
of $V=v$ given $(U,Y)=(u,y)$. The **realized gain** is

$$H_j=p+\log_2 q(U,Y,V).$$

The term $p$ comes from comparing with the probability $2^{-p}$ before
seeing $Y$. In Lean, `actual Y p z` evaluates the conditional mass at sample
`z` and `bits p` converts it to gain. The definition `Ordinary Y d` says
$H_j-d_j\to 0$ in probability. The sequence $d$ depends on $f$ and $b$
but is fixed before sampling $Z$. For example, a constant map gives gain
zero, while the identity reveals every bit and gives gain $p$.

[Concentration.lean](Martin/Concentration.lean) chooses a centre $c$ with
$\mathbb E[\max(-1,\min(1,H_j-c))]=0$ and takes $d_j=\max(0,c)$.
This construction does not require identifying $d_j$ with the mean gain.
The theorem `Ordinary.asymptotic_unique` shows that for the same observation,
any two sequences satisfying `Ordinary` differ by $o(1)$ in absolute terms.
The theorem gives either $d_j\to 0$ or an eventual positive lower bound
on $d_j/2^j$. In the second case
[`Prediction.sharp_regimes`](Martin/PredictionBound.lean) shows that the
remaining uncertainty $2^j-d_j$ tends to zero. This gives a finite
forecast used by the [decoder argument](Martin/SlicePrediction.lean).

### Why zero gain is impossible on an atomless slice

Take the Walsh transform of the square root of the conditional law of
the first $m$ input bits given $Y$ and the first $r$ input bits.
The expected squares of its coefficients form a probability distribution
on finite sets of positions. Three facts let us compare these distributions.

- [Escape](Martin/Escape.lean) and [SliceWalsh](Martin/SliceWalsh.lean)
  show that on an atomless slice every bounded number of frequencies
  has vanishing mass as $m$ increases. The bound is uniform in $r$.
- [Spectrum](Martin/Spectrum.lean) shows that an event ignoring positions
  below $L$ has the same mass for all $r\le L\le m$. This uses conditional
  factorization and Parseval. [Flat](Martin/Flat.lean) shows that when
  $d_j\to0$, doubling a dyadic $m$ changes event masses by $o(1)$.
- [SliceWalsh](Martin/SliceWalsh.lean) gives approximate invariance under
  dual permutations at compatible endpoints once $r$ is large.

[Upward](Martin/Upward.lean) constructs eight computable, measure-preserving
involutions. At selected positions $i$ they replace $Z_i$ by its XOR with
$Z_{i+1}$ or $Z_{i+3}$. Two overlapping families of intervals ensure that
at each sufficiently high maximum $k$ of a frequency support, both choices
are available in the selected family. The dual operation raises the maximum
by one or three. The highest position of the original parity remains $k$,
so the image determines the move.

[ExpansionEnd](Martin/ExpansionEnd.lean) compares the two families at a
common word length. Each high support is counted twice among the sources
and at most once among the targets. Escape makes the low supports negligible,
contradicting approximate invariance. This proves `noFlatSlice` and closes
the last hypothesis of `Prediction.dichotomy_of_noFlatSlice`.
