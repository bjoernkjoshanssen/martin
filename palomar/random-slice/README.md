# Palomar submission for the random-slice dichotomy

This package selects one theorem, `PalomarMartin.randomSliceDichotomy`.
For every Borel Turing-invariant map $f$ and every fixed real $b$, either
there is a single degree containing $f(b \oplus Z)$ for almost every fair
$Z$, or $f(b \oplus Z)$ computes $b \oplus Z$ for almost every fair $Z$.
The degree may depend on $b$. No condition is imposed on the fibres.

[SliceChallenge.lean](../../SliceChallenge.lean) defines the statement from
Mathlib, including the underlying measure and oracle model. Its one
deliberate theorem hole is the template. [SliceSolution.lean](../../SliceSolution.lean)
imports the proof from [ExpansionEnd.lean](../../Martin/ExpansionEnd.lean)
and specializes it to the given base. The compared declaration states the
disjunction. [RandomSlice.lean](../../Martin/RandomSlice.lean) separately
proves incompatibility in `slice_exclusive`.

The [proof guide](../../README.md#the-random-slice-dichotomy) explains the
two regimes of information gain. The [metadata](formalization.yaml) lists
the project draft, sources, proof adaptations and AI assistance.

## Submission settings

Use [Palomar's submission form](https://submit.palomar-registry.org/) for
a **new result**. The root defaults refer to the countable-to-one entry.

| Field | Value |
| --- | --- |
| Repository | `bjoernkjoshanssen/martin` |
| Commit | Full SHA checked by the random-slice preflight |
| Project directory | Leave blank (repository root) |
| Comparator configuration path | `palomar/random-slice/comparator.json` |
| Formalization metadata path | `palomar/random-slice/formalization.yaml` |
| Existing Palomar ID | Leave blank |

Use the exact commit that passed the checks. A merge or rebase can change
the SHA. The two paths above are relative to the repository root.

## Reproduction

From the repository root with the pinned toolchain and dependencies installed,
run the following commands.

```sh
lake build SliceChallenge SliceSolution
lake comparator --config palomar/random-slice/comparator.json
```

Comparator uses its Linux sandbox. The permitted axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The full Palomar mechanical preflight
also checks the source and metadata and runs the registry's kernel checks.
Preflight does not submit or register the result.
