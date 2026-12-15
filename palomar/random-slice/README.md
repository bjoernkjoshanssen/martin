# Random-slice dichotomy, revision 2

The two compared theorems in [SliceSolution.lean](../../SliceSolution.lean)
have the same conclusion at an arbitrary specified base $b$. Either
$f(b \oplus Z)$ has almost surely constant Turing degree or it almost
surely computes $b \oplus Z$. Both require Turing invariance.

- `PalomarMartin.randomSliceDichotomy` retains the Borel statement.
- `PalomarMartin.randomSliceDichotomy_of_aemeasurable` only assumes that
  $z \mapsto f(b \oplus z)$ agrees almost everywhere with a Borel map
  under fair-coin measure. The exceptional set may depend on $b$.

[SliceChallenge.lean](../../SliceChallenge.lean) fixes the definitions
using Mathlib alone. Its two deliberate theorem holes are templates.
[SliceExtension.lean](../../Martin/SliceExtension.lean) proves the extension
and the universal measurability corollary. [RandomSlice.lean](../../Martin/RandomSlice.lean)
proves incompatibility in `slice_exclusive`. The deduction under AD is
outside the formal statements.

The [proof guide](../../README.md#the-random-slice-dichotomy) explains the
two regimes of information gain. The [metadata](formalization.yaml) lists
the project draft, sources, proof adaptations and AI assistance.

## Submission settings

Use [Palomar's submission form](https://submit.palomar-registry.org/) for
a **revision** once the random-slice entry has a permanent ID. The root
defaults refer to the separate countable-to-one entry. Before registering,
check that the preview lists both declarations above.

| Field | Value |
| --- | --- |
| Repository | `bjoernkjoshanssen/martin` |
| Commit | Full SHA checked by the random-slice preflight |
| Project directory | Leave blank (repository root) |
| Comparator configuration path | `palomar/random-slice/comparator.json` |
| Formalization metadata path | `palomar/random-slice/formalization.yaml` |
| Existing Palomar ID | ID of the original random-slice entry |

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
