# Borel determinacy: source and port

These modules are adapted from Sven Manthe's
[A formalization of Borel determinacy in Lean](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean),
commit `42bc874b2357ca7e7573b31854a0d09761e11e41`, under its Apache-2.0
license. Each Lean file records the corresponding upstream path. The project
license is reproduced in the repository's root `LICENSE`.

The imported portion consists of the dependencies of
`GaleStewartGame.borel_determinacy`. The upstream applications are omitted.
Imports are relocated under `Martin.Determinacy.BorelDet`; the mathematical
namespaces are retained to keep the port close to its source.

The port updates the code for Lean and Mathlib v4.36.0, including the module
system, tactic metaprogramming, concrete-category morphisms, stream and tree
APIs, and dependent rewriting. The mathematical determinacy argument remains
Manthe's. Any local linter settings affect proof style checks, not kernel
checking or logical assumptions.

The surrounding files `EffectivePlay.lean`, `BorelGame.lean`, and `Cone.lean`
connect this game formalization to the project's actual Turing reducibility.
They code binary strategies as Boolean oracles, prove the reductions for the
resulting plays, and obtain the Borel Turing-cone theorem.
