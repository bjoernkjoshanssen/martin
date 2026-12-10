import Martin

#print axioms Martin.Combinatorics.energy_colorOperator_le
#print axioms Martin.Combinatorics.supportShuffle_color
#print axioms Martin.Walsh.integral_expansion_sq
#print axioms Martin.Walsh.exists_expansion_of_cylinder_mean_zero
#print axioms Martin.Measure.cylinder_childCount_variance_le
#print axioms Martin.shuffle_majority_contraction
#print axioms Martin.shuffle_majority_contraction_ennreal
#print axioms Martin.Measure.three_quarters_le_prod_inter
#print axioms Martin.Computability.OracleCode.turingReducible_iff_exists_code
#print axioms Martin.Computability.countable_reduces
#print axioms Martin.Computability.measurableSet_reduces
#print axioms Martin.CountableToOne.not_constant_on_cone
#print axioms Martin.cofinal_aboveIdentity_of_steiferBound
#print axioms Martin.countableToOne_partOne_of_steifer
#print axioms Martin.countableToOneOn_cone_partOne_of_steifer
#print axioms Martin.borelPartOne_iff_countableDichotomy

-- These are explicit hypotheses in the statements, not hidden global axioms.
#check Martin.countableToOne_partOne_of_steifer
#check Martin.countableToOneOn_cone_partOne_of_steifer
#check Martin.borelPartOne_iff_countableDichotomy

-- In contrast, the concrete analytic milestone has only the event hypotheses.
#check Martin.shuffle_majority_contraction
#check Martin.shuffle_majority_contraction_ennreal
