module

public import Martin.ConullPredictor
public import Martin.Descriptive.BorelLift
public import Martin.RangeBound

/-!
# The fixed-base range bound from almost-everywhere measurability

A countable-to-one position output that is measurable after completing the
coordinate probability measure admits a Borel conull restriction. Lusin–Novikov
labels its fibres on that restriction. Intersecting the restriction with its
64 shuffle preimages makes the output and all its children Borel on one conull
set, which is enough for the finite-table predictor.

The tagged output retains the actual function everywhere. Its first bit is
therefore correct even outside the Borel restriction, so the existing decoder,
good sets, and contraction argument apply without modification. No invariant
conull core or uniformization of arbitrary fibres is required.
-/

@[expose] public section

namespace Martin

open MeasureTheory Martin.Computability Martin.Combinatorics Martin.Decoder
open scoped ENNReal

/-- The tagged shuffle predictor only needs almost-everywhere measurability of
the position output at this base. Its finite tags are labelled on a Borel
conull restriction and extended by zero elsewhere. -/
theorem exists_tagged_shuffle_predictor_of_aemeasurable (f : Oracle → Oracle)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) (b : Oracle)
    (hf : AEMeasurable (positionOutput f b) (coinMeasure Position)) :
    ∃ (label : PositionReal → ℕ) (Q : OracleCode) (U : Set PositionReal),
      MeasurableSet U ∧ (coinMeasure Position).real U < 1 / 32 ∧
      ∀ z, z ∉ U → ∀ (s : Fin 64) (j : ℕ),
        OracleCode.eval (oracleFunction (taggedPositionOutput f b label z)) Q
          (Nat.pair s.val j) =
            Part.some (bit (taggedPositionOutput f b label (shuffleChild s z) j)) := by
  classical
  obtain ⟨N₀, hN₀, hN₀null, hF₀⟩ := exists_conull_measurable_restriction hf
  let : StandardBorelSpace N₀ := hN₀.standardBorel
  have hcount₀ (y : Oracle) : {z : N₀ | positionOutput f b z = y}.Countable := by
    exact (hcountable y).preimage (fun z w h =>
      Subtype.ext (encodeCoordinates_injective (join_right_injective b h)))
  obtain ⟨label₀, hlabel₀, hsep₀⟩ :=
    Descriptive.exists_fibreLabel_of_countable_fibres hF₀ hcount₀
  let label : PositionReal → ℕ := fun z => if hz : z ∈ N₀ then label₀ ⟨z, hz⟩ else 0
  have hD₀ : Measurable (fun z : N₀ => taggedPositionOutput f b label z) := by
    convert measurable_taggedOutput
      ((measurable_pi_apply (0, 0)).comp measurable_subtype_coe) hlabel₀ hF₀ using 1
    funext z
    simp only [taggedPositionOutput, taggedOutput, label, dite_eq_left z.property]
    rfl
  let N : Set PositionReal := N₀ ∩ ⋂ s : Fin 64, shuffleChild s ⁻¹' N₀
  have hN : MeasurableSet N :=
    hN₀.inter (MeasurableSet.iInter fun s => hN₀.preimage (measurable_shuffleChild s))
  have hNnull : coinMeasure Position Nᶜ = 0 := by
    change coinMeasure Position (N₀ ∩ ⋂ s : Fin 64, shuffleChild s ⁻¹' N₀)ᶜ = 0
    rw [Set.compl_inter, Set.compl_iInter]
    refine measure_union_null hN₀null (measure_iUnion_null fun s => ?_)
    rw [← Set.preimage_compl]
    exact (measurePreserving_shuffleChild s).preimage_null hN₀null
  have hNN₀ : N ⊆ N₀ := fun _ hz => hz.1
  have hD : Measurable (fun z : N => taggedPositionOutput f b label z) :=
    hD₀.comp (measurable_inclusion hNN₀)
  have hinj : Set.InjOn (taggedPositionOutput f b label) N := by
    intro z hz w hw hzw
    have hz₀ : z ∈ N₀ := hNN₀ hz
    have hw₀ : w ∈ N₀ := hNN₀ hw
    have hlabel : label₀ ⟨z, hz₀⟩ = label₀ ⟨w, hw₀⟩ := by
      simpa only [label, dite_eq_left hz₀, dite_eq_left hw₀] using unaryTagged_label_eq hzw
    exact congrArg Subtype.val
      (hsep₀ ⟨z, hz₀⟩ ⟨w, hw₀⟩ hlabel (unaryTagged_output_eq hzw))
  have hB (s : Fin 64) :
      Measurable (fun z : N => taggedPositionOutput f b label (shuffleChild s z)) := by
    have hchild : Measurable (fun z : N =>
        (⟨shuffleChild s z, Set.mem_iInter.mp z.property.2 s⟩ : N₀)) :=
      ((measurable_shuffleChild s).comp measurable_subtype_coe).subtype_mk
    exact hD₀.comp hchild
  obtain ⟨Q, U, hU, hsmall, hQ⟩ := exists_finitePredictor_on_conull
    (μ := coinMeasure Position) 64 (taggedPositionOutput f b label)
    (fun s z => taggedPositionOutput f b label (shuffleChild s z))
    N hN hNnull hD hinj hB
    (fun s z _ => taggedPositionOutput_shuffle_reduces hinv b label s z)
    (by norm_num : (0 : ℝ) < 1 / 32)
  exact ⟨label, Q, U, hU, hsmall, hQ⟩

/-- A Borel set of position reals of measure greater than `7/8` whose outputs
compute the base. The function need only be almost-everywhere measurable at
this base; it need not be Borel globally. -/
theorem exists_measurable_position_range_bound_of_aemeasurable (f : Oracle → Oracle)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) (b : Oracle)
    (hf : AEMeasurable (positionOutput f b) (coinMeasure Position)) :
    ∃ G : Set PositionReal, MeasurableSet G ∧
      (7 / 8 : ℝ≥0∞) < coinMeasure Position G ∧
      G ⊆ {z | Reduces b (positionOutput f b z)} := by
  obtain ⟨label, Q, U, hU, hsmall, hQ⟩ :=
    exists_tagged_shuffle_predictor_of_aemeasurable f hcountable hinv b hf
  refine ⟨goodAll (rowFlip b) U 0,
    measurableSet_goodAll (measurable_rowFlip b) hU 0,
    seven_eighths_lt_measure_goodAll (measurePreserving_rowFlip b) hU hsmall 0, ?_⟩
  intro z hz
  exact reduces_positionOutput_of_goodAll hinv b label Q U hQ hz

/-- The fixed-base quantitative range bound for a countable-to-one invariant
map whose position output is measurable after completing the coordinate
probability measure. -/
theorem countableToOne_aemeasurable_position_range_bound (f : Oracle → Oracle)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) (b : Oracle)
    (hf : AEMeasurable (positionOutput f b) (coinMeasure Position)) :
    (7 / 8 : ℝ≥0∞) < coinMeasure Position
      {z | Reduces b (f (join b (encodeCoordinates z)))} := by
  obtain ⟨G, _, hG, hsub⟩ :=
    exists_measurable_position_range_bound_of_aemeasurable f hcountable hinv b hf
  exact hG.trans_le (measure_mono hsub)

end Martin
