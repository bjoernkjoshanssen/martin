module

import Solution

/-!
The checked reports distinguish the standard Lean axioms from explicit
measurability and local determinacy hypotheses in the theorem statements.
-/

/-- info: 'Martin.exists_finitePredictor_on_conull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Martin.exists_finitePredictor_on_conull

/-- info: 'Martin.countableToOne_aemeasurable_position_range_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Martin.countableToOne_aemeasurable_position_range_bound

/-- info: 'Martin.cofinal_aboveIdentity_of_universallyMeasurable_countableToOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Martin.cofinal_aboveIdentity_of_universallyMeasurable_countableToOne

/-- info: 'Martin.countableToOne_partOne_of_local_determinacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Martin.countableToOne_partOne_of_local_determinacy

/-- info: 'Martin.countableToOne_partOne_of_binaryDeterminacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Martin.countableToOne_partOne_of_binaryDeterminacy

/-- info: 'PalomarMartin.countableToOne_partOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PalomarMartin.countableToOne_partOne

/-- info: 'PalomarMartin.countableToOne_partOne_of_binaryDeterminacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PalomarMartin.countableToOne_partOne_of_binaryDeterminacy

#check Martin.exists_measurable_position_range_bound_of_aemeasurable
#check Martin.cofinal_aboveIdentity_of_universallyMeasurable_countableToOne
#check Martin.countableToOne_partOne_of_local_determinacy

-- The local hypotheses have the existing Borel instances. This also checks
-- that the new implication recovers the original theorem's exact assumptions.
open Martin Martin.Computability Martin.Determinacy in
example (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f := by
  apply countableToOne_partOne_of_local_determinacy f
    (universallyMeasurable_of_measurable hf) hcountable hinv
  exact GaleStewartGame.borel_determinacy
    (measurableSet_binaryGame_payoff (measurableSet_aboveIdentity hf))
    _root_.Descriptive.Tree.top_isPruned

-- The independent registry game hypothesis also has its proved Borel instance.
open Martin Martin.Computability Martin.Determinacy in
example (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f := by
  exact PalomarMartin.countableToOne_partOne_of_binaryDeterminacy f
    (universallyMeasurable_of_measurable hf) hcountable hinv
    (binaryDetermined_of_measurableSet (measurableSet_aboveIdentity hf))
