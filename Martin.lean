module

public import Martin.CountableToOne
public import Martin.Combinatorics.ColorBound
public import Martin.ShuffleContraction
public import Martin.Predictor
public import Martin.PositionBound
public import Martin.RangeBound
public import Martin.BorelCountableToOne
public import Martin.Main
public import Martin.RandomSlice
public import Martin.Recovery
public import Martin.ShuffleRecovery
public import Martin.DenseCoding
public import Martin.Conditioning
public import Martin.BlockLaw
public import Martin.BinaryGap
public import Martin.Concentration
public import Martin.Projection
public import Martin.Expansion
public import Martin.ExpansionSearch
public import Martin.ExpansionAction
public import Martin.PredictionBound
public import Martin.SlicePrediction
public import Martin.Escape
public import Martin.BlockChain
public import Martin.SliceWalsh
public import Martin.Upward
public import Martin.Spectrum
public import Martin.Flat
public import Martin.ExpansionEnd
public import Martin.SliceExtension
public import Martin.MeasurableCountableToOne
public import Martin.MeasurableBinaryDeterminacy

/-!
# Martin's Conjecture: countable-to-one functions

The theorem `Martin.RandomSlice.randomSliceDichotomy` in `Martin.ExpansionEnd`
proves the random-slice dichotomy for all Borel Turing-invariant maps.
`Martin.SliceExtension` requires only a.e. measurability at the specified base
and deduces the all-bases result for universally measurable maps.

This project proves the Borel countable-to-one case of Part I of Martin's
Conjecture using actual Mathlib-backed Turing reducibility. Lusin–Novikov
constructs a Borel fibre label. The explicit shuffle contraction, finite-table
oracle predictor, and fair recursive decoder prove the position-space range
bound. Fubini gives cofinality, and the Borel cone theorem follows from Borel
determinacy and effective strategy coding. The final `countableToOne_partOne`
has only the three hypotheses on the function itself.

The supplementary `countableToOne_partOne_of_local_determinacy` extends the
argument to universally measurable maps, with determinacy of the single
above-identity payoff as an explicit hypothesis. Its conull-domain predictor
and completed-measure Fubini step reuse the same decoder and contraction.
No global AD principle or formal set-theoretic interpretation is assumed.
The `countableToOne_partOne_of_binaryDeterminacy` interface expresses the
same local game hypothesis directly through total binary strategies, for
the independent Palomar statement.
-/
