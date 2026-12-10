module

public import Martin.CountableToOne
public import Martin.Combinatorics.ColorBound
public import Martin.ShuffleContraction
public import Martin.Predictor
public import Martin.PositionBound
public import Martin.RangeBound
public import Martin.BorelCountableToOne

/-!
# Martin's Conjecture: countable-to-one Borel functions

This project investigates the implication from Steifer's quantitative range lemma
to the countable-to-one case of Part I of Martin's Conjecture. It includes the
explicit shuffle construction and its unconditional Borel majority contraction.
The finite-table predictor is an actual oracle program, and rational-coordinate
shuffles have proved primitive-recursive codings. The fair recursive decoder
and its measure estimate now prove the sufficient position-space range bound
from an explicit Borel fibre label. A port of the Lusin–Novikov theorem now
constructs that label from countable fibres, leaving only the Borel cone
theorem as a separate input to the selected main conclusion.
-/
