module

import Martin

#print axioms Martin.Combinatorics.energy_colorOperator_le
#print axioms Martin.Combinatorics.supportShuffle_color
#print axioms Martin.Walsh.integral_expansion_sq
#print axioms Martin.Walsh.exists_expansion_of_cylinder_mean_zero
#print axioms Martin.Measure.cylinder_childCount_variance_le
#print axioms Martin.shuffle_majority_contraction
#print axioms Martin.shuffle_majority_contraction_ennreal
#print axioms Martin.Measure.exists_countableTable_error_lt
#print axioms Martin.Measure.exists_observationTable_error_lt
#print axioms Martin.Computability.OracleCode.exists_measurable_program_tuple
#print axioms Martin.Computability.OracleCode.exists_prefix_dispatch_code
#print axioms Martin.Computability.primrec_positionShuffle
#print axioms Martin.Computability.primrec_positionShuffle_symm
#print axioms Martin.Computability.encoded_positionShuffle_equivalent
#print axioms Martin.Computability.taggedOutput_injective
#print axioms Martin.Computability.taggedOutput_equivalent
#print axioms Martin.exists_finitePredictor
#print axioms Martin.exists_tagged_shuffle_predictor
#print axioms Martin.Decoder.mem_majorityOption_iff
#print axioms Martin.Decoder.decode_succ_of_good_children
#print axioms Martin.Decoder.decode_approximates
#print axioms Martin.Decoder.exists_ordinary_decoder
#print axioms Martin.Decoder.decode_recursiveIn
#print axioms Martin.Decoder.exists_decoder_code
#print axioms Martin.Decoder.decode_reduces
#print axioms Martin.Decoder.measurePreserving_rowFlip
#print axioms Martin.Decoder.shuffle_rowFlip
#print axioms Martin.Decoder.join_rowFlip_zero_equivalent
#print axioms Martin.Decoder.seven_eighths_lt_measure_goodAll
#print axioms Martin.Decoder.decode_goodAll
#print axioms Martin.position_range_bound_of_label
#print axioms Martin.aboveIdentityOnCone_of_fibreLabel
#print axioms Martin.Descriptive.LusinNovikov.lusin_novikov
#print axioms Martin.Descriptive.exists_polish_continuous
#print axioms Martin.Descriptive.exists_fibreLabel_of_countable_cover
#print axioms Martin.Descriptive.exists_fibreLabel_of_countable_fibres
#print axioms Martin.countableToOne_position_range_bound
#print axioms Martin.cofinal_aboveIdentity_of_countableToOne
#print axioms Martin.countableToOne_partOne_of_borelCone
#print axioms GaleStewartGame.borel_determinacy
#print axioms Martin.Determinacy.history_recursiveIn
#print axioms Martin.Determinacy.play_reduces_join
#print axioms Martin.Determinacy.opponent_reduces_play
#print axioms Martin.Determinacy.binary_borel_determined_play
#print axioms Martin.play_equivalent_of_strategy_reduces
#print axioms Martin.borelConeTheorem
#print axioms Martin.countableToOne_partOne
#print axioms Martin.exists_conull_measurable_restriction
#print axioms Martin.exists_finitePredictor_on_conull
#print axioms Martin.countableToOne_aemeasurable_position_range_bound
#print axioms Martin.Measure.three_quarters_le_prod_inter₀
#print axioms Martin.cofinal_aboveIdentity_of_universallyMeasurable_countableToOne
#print axioms Martin.countableToOne_partOne_of_local_determinacy
#print axioms Martin.aboveIdentityOnCone_of_positionBound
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

-- Uniformity is quantified over one code before all inputs and output bits.
#check Martin.exists_finitePredictor
-- The predictor helper accepts a label; BorelLift constructs it for countable fibres.
#check Martin.exists_tagged_shuffle_predictor
-- The economical cone route uses position-space measure, not a fairCoin identity.
#check Martin.aboveIdentityOnCone_of_positionBound

-- One actual relative computation takes arbitrary depth as its input.
#check Martin.Decoder.decode_recursiveIn
#check Martin.Decoder.exists_decoder_code
-- The quantitative estimate is now proved from an explicit Borel fibre label.
#check Martin.position_range_bound_of_label
-- This modular helper accepts the label and cone-theorem proof explicitly.
#check Martin.aboveIdentityOnCone_of_fibreLabel

-- Lusin–Novikov constructs the label, and determinacy supplies the cone theorem.
#check Martin.Descriptive.exists_fibreLabel_of_countable_fibres
#check Martin.countableToOne_position_range_bound
#check Martin.countableToOne_partOne_of_borelCone
#check Martin.borelConeTheorem
-- The final statement assumes only Borelness, countable fibres, and invariance.
#check Martin.countableToOne_partOne
#check Martin.cofinal_aboveIdentity_of_universallyMeasurable_countableToOne
#check Martin.countableToOne_partOne_of_local_determinacy
#print axioms Martin.Determinacy.binaryDetermined_of_game_determined
#print axioms Martin.Determinacy.binaryDetermined_of_measurableSet
#print axioms Martin.countableToOne_partOne_of_binaryDeterminacy
#check Martin.countableToOne_partOne_of_binaryDeterminacy

-- Random slices, through the dyadic gain dichotomy (Lemmas 3–5).
#print axioms Martin.RandomSlice.change_of_conditioning_log
#print axioms Martin.RandomSlice.BinaryGap.bounded_gap
#print axioms Martin.RandomSlice.block_concentration
#print axioms Martin.RandomSlice.Blocks.read_concentration
#print axioms Martin.RandomSlice.Blocks.gain_regimes
#check Martin.RandomSlice.Blocks.gain_regimes
#print axioms Martin.RandomSlice.Expansion.hits_bound
#print axioms Martin.RandomSlice.Expansion.bad_bound
#print axioms Martin.RandomSlice.Expansion.exists_family
#print axioms Martin.RandomSlice.Expansion.word_family
#print axioms Martin.RandomSlice.Expansion.small_of_small_images
#print axioms Martin.RandomSlice.Blocks.Ordinary.asymptotic_unique
#print axioms Martin.RandomSlice.Expansion.Search.pr_select
#print axioms Martin.RandomSlice.Expansion.Search.select_spec
#print axioms Martin.RandomSlice.Expansion.Search.pr_applyTable
#print axioms Martin.RandomSlice.Expansion.Search.perm
#print axioms Martin.RandomSlice.Expansion.Search.effective_family
#check Martin.RandomSlice.Expansion.Search.effective_family
#print axioms Martin.RandomSlice.Expansion.Action.equiv_act
#print axioms Martin.RandomSlice.Expansion.Action.preserves_act
#print axioms Martin.RandomSlice.Expansion.Action.block_act
#print axioms Martin.RandomSlice.Expansion.Action.projected_concentration
#check Martin.RandomSlice.Expansion.Action.projected_concentration
#print axioms Martin.RandomSlice.Prediction.list_bound
#print axioms Martin.RandomSlice.Prediction.expanding_bound
#print axioms Martin.RandomSlice.Prediction.vanishing_deficit
#print axioms Martin.RandomSlice.Prediction.sharp_regimes
#check Martin.RandomSlice.Prediction.sharp_regimes
#print axioms Martin.RandomSlice.Prediction.forecast_dyadic
#print axioms Martin.RandomSlice.Prediction.forecast_128
#print axioms Martin.RandomSlice.Prediction.dichotomy_of_noFlatSlice
#check Martin.RandomSlice.Prediction.dichotomy_of_noFlatSlice
#print axioms Martin.RandomSlice.Escape.mass_escape
#print axioms Martin.RandomSlice.Escape.coeff_escape
#print axioms Martin.RandomSlice.Chain.factor
#print axioms Martin.RandomSlice.Chain.flat_extension
#print axioms Martin.RandomSlice.Chain.delete_prefix
#print axioms Martin.RandomSlice.SliceWalsh.total_energy
#print axioms Martin.RandomSlice.SliceWalsh.energy_distance
#print axioms Martin.RandomSlice.SliceWalsh.deletion
#print axioms Martin.RandomSlice.SliceWalsh.energy_change
#print axioms Martin.RandomSlice.SliceWalsh.bounded_family_escape
#print axioms Martin.RandomSlice.SliceWalsh.event_bound
#print axioms Martin.RandomSlice.SliceWalsh.event_change
#print axioms Martin.RandomSlice.Upward.room
#print axioms Martin.RandomSlice.Upward.dual_involutive
#print axioms Martin.RandomSlice.Upward.walsh_shear
#print axioms Martin.RandomSlice.Upward.shear_prefix
#print axioms Martin.RandomSlice.Upward.equiv
#print axioms Martin.RandomSlice.Upward.shear_preserves
#print axioms Martin.RandomSlice.Upward.hit
#print axioms Martin.RandomSlice.Upward.target_unique
#print axioms Martin.RandomSlice.Upward.finite_dual
#print axioms Martin.RandomSlice.Upward.intertwine
#print axioms Martin.RandomSlice.Spectrum.delete
#print axioms Martin.RandomSlice.Spectrum.double
#print axioms Martin.RandomSlice.Spectrum.count
#print axioms Martin.RandomSlice.Spectrum.compare
#print axioms Martin.RandomSlice.Spectrum.no_flat
#print axioms Martin.RandomSlice.noFlatSlice
#print axioms Martin.RandomSlice.randomSliceDichotomy
#check Martin.RandomSlice.randomSliceDichotomy
#print axioms Martin.RandomSlice.exists_invariant_borel_slice
#print axioms Martin.RandomSlice.randomSliceDichotomy_of_aemeasurable
#print axioms Martin.RandomSlice.randomSliceDichotomy_of_universallyMeasurable
