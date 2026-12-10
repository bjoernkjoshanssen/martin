module

public import Martin.CountableToOne
public import Martin.Combinatorics.ColorBound
public import Martin.ShuffleContraction
public import Martin.Predictor
public import Martin.PositionBound
public import Martin.RangeBound
public import Martin.BorelCountableToOne
public import Martin.Main

/-!
# Martin's Conjecture: countable-to-one Borel functions

This project proves the Borel countable-to-one case of Part I of Martin's
Conjecture using actual Mathlib-backed Turing reducibility. Lusin–Novikov
constructs a Borel fibre label. The explicit shuffle contraction, finite-table
oracle predictor, and fair recursive decoder prove the position-space range
bound. Fubini gives cofinality, and the Borel cone theorem follows from Borel
determinacy and effective strategy coding. The final `countableToOne_partOne`
has only the three hypotheses on the function itself.
-/
