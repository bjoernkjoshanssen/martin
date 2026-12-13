# Palomar submission package

## Registration and proposed revision

[PALOMAR-2026-12-11-000059 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000059&version=1)
registers the Borel countable-to-one theorem at commit
`7f9c7073a8714f08bd471a219c4964ada9349beb` of
`bjoernkjoshanssen/martin`, using the root `comparator.json` and
`formalization.yaml`.

This snapshot prepares a proposed **version 2** retaining the original theorem
and adding its universally measurable extension under explicit local
determinacy. Version 2 is not claimed to be registered. The repository,
project directory, and Comparator configuration path are unchanged.

## Advertised results

The Comparator configuration selects exactly two theorems:

```text
PalomarMartin.countableToOne_partOne
PalomarMartin.countableToOne_partOne_of_binaryDeterminacy
```

Both conclude that there is a base `b` such that every `x ≥_T b` satisfies
`x ≤_T f(x)`, for a map `f : (ℕ → Bool) → (ℕ → Bool)` with countable literal
fibres that preserves Turing equivalence. The first assumes Borelness and
has no additional determinacy hypothesis. The second assumes universal
measurability and determinacy of the particular payoff `{x | x ≤_T f(x)}`.

Universal measurability means `AEMeasurable f μ` for every Borel probability
measure `μ`. Binary determinacy is defined directly: one player has a total
strategy on finite binary histories winning every infinite play that follows
it. Both definitions are fixed in the independent Challenge. Turing reducibility
is Mathlib's actual relative-recursive reducibility. Invariance has no
uniformity requirement, and countability concerns inverse images of single
output reals.

These are countable-to-one cases of Part I of Martin's Conjecture. The package
does not claim full Martin's Conjecture, Part II, Steifer's nonuniversality
theorem, the optional single-real almost-everywhere strengthening, or a formal
derivation in ZF + DC + AD. The AD interpretation is mathematical context;
the stronger Lean statement has explicit regularity and local-game hypotheses.

## Files and verification boundary

| File | Role |
|---|---|
| `Challenge.lean` | Small independent statement, importing Mathlib alone and fixing the full project-specific definition closure. |
| `Solution.lean` | Both advertised theorems, proved from the Borel and measurable developments. |
| `comparator.json` | Selects the two theorems and permits only `propext`, `Quot.sound`, and `Classical.choice`. |
| `formalization.yaml` | Public abstract, precise scope, provenance, prior formalizations, human responsibility, automation, and review disclosures. |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean/Mathlib 4.36.0 environment and complete dependency revisions. |
| `LICENSE` | Apache-2.0 licence for this repository snapshot. |
| `scripts/verify-comparator.sh` | Sandboxed local statement/axiom comparison and Lean-kernel replay. |
| `.github/workflows/palomar-preflight.yml` | The current complete Palomar mechanical verification, pinned to an immutable upstream revision. |

The Challenge's two deliberate `sorry` occurrences are theorem-template holes. No
definition is left for a solver to invent (`definition_names` is empty), and
the proved development and Solution never import Challenge. The proof-status
counts in `formalization.yaml` exclude this isolated statement template.

The Borel proof includes the quantitative range estimate, Fubini cofinality,
the Lusin-Novikov proof port, Borel determinacy, and effective strategy coding.
The extension reuses that quantitative argument on Borel conull restrictions,
uses completed-measure Fubini, and applies the effective strategy argument to
its explicit local determinacy hypothesis. It introduces no global AD axiom.
The [proof notes](Proof-and-roadmap.md) explain the argument and the
position-space measure adaptation; the [extension account](MeasurableExtension.md)
explains the extra regularity and game interfaces. The README and metadata
identify the immutable upstream revisions for all reused proof sources.

## Reproducing the checks

From a checkout of the exact intended submission commit:

```bash
lake exe cache get
lake build Martin Solution Challenge
lake env lean scripts/Audit.lean
lake env lean scripts/AuditMeasurable.lean
bash scripts/verify-comparator.sh
```

The build produces two expected warnings for the Challenge theorem templates.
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
| Existing Palomar ID | `PALOMAR-2026-12-11-000059` |
| Relationship | The maintainer selects the responsible-author/maintainer option; an authorized delegate selects the approval option |

The repository is the substantive development, not a thin wrapper around
another repository. Its statement wrapper does not change that classification.
For an API submission the existing-ID field is
`"existing_id": "PALOMAR-2026-12-11-000059"`. Earlier versions remain unchanged;
Palomar determines the next registered version after its review and
registration process.

Palomar's submission, mechanical verification, automated review, and the
submitter's later decision to register are separate steps. A green preflight
is not registration or human peer review. Follow the current
[submission guide](https://palomar-registry.org/how-to-submit) for the final
handoff. An automated client may use the documented tag-and-secret-gist
protocol at <https://submit.palomar-registry.org/llms.txt> only with the required
authenticated GitHub capabilities. If these are unavailable, the maintainer
completes the browser submission; the client must not automate the sign-in or
substitute another authentication mechanism. This preparation does not create
an authentication challenge or submit a registry request.

## Provenance and responsibility

The quantitative argument is adapted from Tomasz Steifer's
[*On the nonuniversality of Turing equivalence*, arXiv:2612.13960v1](https://arxiv.org/abs/2612.13960v1),
with the supplied Claude draft as preparatory input for the countable-to-one
consequence and its measurable extension. Connor Gordon's Lusin-Novikov proof and Sven Manthe's Borel
determinacy proof are ported with attribution. Smaller computability helpers
come from the pinned KLR and tt-auto sources listed in the README and metadata.

Bjørn Kjos-Hanssen supplied research direction, mathematical feedback,
repository maintenance, and approval of the proof merge and entry preparation.
AI proof development, porting, and related-agent review are disclosed under
`automation` and `review`. No independent human peer review or endorsement by
the cited source authors is asserted. Cited works and dependencies retain
their own licences.
