# Palomar submission package

## Advertised result

The entry selects one theorem:

```text
PalomarMartin.countableToOne_partOne
```

For a Borel function `f : (ℕ → Bool) → (ℕ → Bool)` with countable literal
fibres that preserves Turing equivalence, there is a base `b` such that every
`x ≥_T b` satisfies `x ≤_T f(x)`. The equivalence-preservation hypothesis has
no uniformity requirement. All notions have their ordinary meanings:
Cantor-space Borel measurability, Mathlib's actual relative-recursive Turing
reducibility, and countability of each inverse image of a single output real.

This is the Borel countable-to-one case of Part I of Martin's Conjecture.
The entry does not claim full Martin's Conjecture, Part II, Steifer's
nonuniversality theorem, the optional single-real almost-everywhere
strengthening, or a formal analysis of foundational strength over ZF+DC.

## Files and verification boundary

| File | Role |
|---|---|
| `Challenge.lean` | Small independent statement, importing Mathlib alone and fixing the full project-specific definition closure. |
| `Solution.lean` | The same advertised theorem, proved using `Martin.countableToOne_partOne`. |
| `comparator.json` | Selects the single theorem and permits only `propext`, `Quot.sound`, and `Classical.choice`. |
| `formalization.yaml` | Public abstract, precise scope, provenance, prior formalizations, human responsibility, automation, and review disclosures. |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean/Mathlib 4.36.0 environment and complete dependency revisions. |
| `LICENSE` | Apache-2.0 licence for this repository snapshot. |
| `scripts/verify-comparator.sh` | Sandboxed local statement/axiom comparison and Lean-kernel replay. |
| `.github/workflows/palomar-preflight.yml` | The current complete Palomar mechanical verification, pinned to an immutable upstream revision. |

The Challenge's single deliberate `sorry` is a theorem-template hole. No
definition is left for a solver to invent (`definition_names` is empty), and
the proved development and Solution never import Challenge. The proof-status
counts in `formalization.yaml` exclude this isolated statement template.

The main proof includes the quantitative range estimate, Fubini cofinality,
the Lusin-Novikov proof port, Borel determinacy, and effective strategy coding.
These are proved dependencies, not additional hypotheses or custom axioms.
The [proof notes](Proof-and-roadmap.md) explain the argument and the
position-space measure adaptation. The README and metadata identify the
immutable upstream revisions for all reused proof sources.

## Reproducing the checks

From a checkout of the exact intended submission commit:

```bash
lake exe cache get
lake build Martin Solution Challenge
lake env lean scripts/Audit.lean
bash scripts/verify-comparator.sh
```

The build produces one expected warning for the Challenge theorem template.
The local Comparator script requires Linux, bubblewrap (`bwrap`), working
unprivileged user namespaces, and the pinned Lean toolchain on `PATH`. It
retains Comparator's sandbox. If that sandbox cannot start in a hosted
environment, use the complete GitHub preflight; do not disable isolation or
mistake an ordinary Lean build for a successful Comparator run.

The local script checks statement agreement, permitted axioms, and Lean's
kernel acceptance. The **Palomar full preflight** additionally enforces the
canonical Challenge import closure, metadata, licensing, all-source module
and size rules, and the registry's independent-kernel policy. Challenge HTML
rendering and editorial review are separate later submission stages.
The workflow is pinned to PalomarSubmission commit
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`, with `mode: full` and
`execution_profile: palomar-standard-v1`. At that revision the mandatory
second kernel is con-ron, with con-leche as fallback; NanoDa is advisory.
The submitted Comparator JSON does not override the registry's checkers.

For pull requests the workflow checks the exact head repository and head
commit. It also runs on relevant `main` changes and supports manual dispatch.
Inspect the [full-preflight runs](https://github.com/bjoernkjoshanssen/martin/actions/workflows/palomar-preflight.yml)
for the precise commit being submitted. A passing run for an older commit
does not certify later edits. This workflow performs predictive verification;
it does not submit, register, or publish a Palomar entry.

## Submission handoff

Use the full **40-character public commit SHA covered by a passing full
preflight**. Obtain it from that run or with `git rev-parse HEAD` in the
matching checkout; branch names and moving tags are not submission pins.

At <https://submit.palomar-registry.org/> use:

| Field | Value |
|---|---|
| Repository | `bjoernkjoshanssen/martin` |
| Commit | The exact full SHA of the checked public snapshot |
| Comparator configuration | `comparator.json` |
| Project directory | Repository root; leave the optional field blank |
| Metadata path | Default `formalization.yaml`; leave the optional field blank |
| Existing Palomar ID | Leave blank for this new result |
| Relationship | The maintainer selects the responsible-author/maintainer option; an authorized delegate selects the approval option |

The repository is the substantive development, not a thin wrapper around
another repository. Its statement wrapper does not change that classification.
No Palomar identifier is assigned or claimed by this preparation.

Palomar's submission, mechanical verification, automated review, and the
submitter's later decision to register are separate steps. A green preflight
is not registration or human peer review. Follow the current
[submission guide](https://palomar-registry.org/how-to-submit) for the final
handoff. Automated clients should use the documented protocol at
<https://submit.palomar-registry.org/llms.txt>; this repository does not create
authentication challenges or submit on the maintainer's behalf.

## Provenance and responsibility

The quantitative argument is adapted from Tomasz Steifer's
[*On the nonuniversality of Turing equivalence*, arXiv:2612.13960v1](https://arxiv.org/abs/2612.13960v1),
with the supplied Claude draft as preparatory input for the countable-to-one
consequence. Connor Gordon's Lusin-Novikov proof and Sven Manthe's Borel
determinacy proof are ported with attribution. Smaller computability helpers
come from the pinned KLR and tt-auto sources listed in the README and metadata.

Bjørn Kjos-Hanssen supplied research direction, mathematical feedback,
repository maintenance, and approval of the proof merge and entry preparation.
AI proof development, porting, and related-agent review are disclosed under
`automation` and `review`. No independent human peer review or endorsement by
the cited source authors is asserted. Cited works and dependencies retain
their own licences.
