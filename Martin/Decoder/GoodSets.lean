module

public import Martin.ShuffleContraction
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Large nested sets for the recursive majority decoder

At the next level a point is good when both parent lookups succeed and fewer
than 32 children fail the preceding level.  The concrete shuffle contraction
keeps the error below four times the probability of a failed parent lookup,
uniformly in the level and the starting row.  Continuity from below for the
increasing bad sets gives one Borel set of measure greater than `7/8` on which
all levels are good.

This file is independent of the implementation of the partial decoder. Its
child-cardinality interface is used by the decoder's soundness induction.
-/

@[expose] public section

namespace Martin.Decoder

open MeasureTheory Set
open _root_.Martin.Combinatorics
open scoped ENNReal

section ChildCounts

variable {Ω : Type*}

open Classical in
/-- The real-valued child count is the cardinality of the corresponding finite set. -/
theorem childCount_eq_card (L : Fin 64 → Ω → Ω) (B : Set Ω) (x : Ω) :
    Measure.childCount L B x =
      ((Finset.univ.filter fun s => L s x ∈ B).card : ℝ) := by
  classical
  simp [Measure.childCount, Set.indicator_apply, Finset.sum_boole]

/-- Counts in an event and its complement add to the number of children. -/
theorem childCount_add_compl (L : Fin 64 → Ω → Ω) (B : Set Ω) (x : Ω) :
    Measure.childCount L B x + Measure.childCount L Bᶜ x = 64 := by
  classical
  unfold Measure.childCount
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _s : Fin 64, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : L s x ∈ B <;> simp [h]
    _ = 64 := by simp

open Classical in
/-- Fewer than 32 bad children leaves at least 33 good children. -/
theorem good_children_of_not_majority (L : Fin 64 → Ω → Ω) (B : Set Ω) (x : Ω)
    (h : x ∉ Measure.majorityEvent L Bᶜ) :
    33 ≤ (Finset.univ.filter fun s => L s x ∈ B).card := by
  classical
  have hbad : Measure.childCount L Bᶜ x < 32 := lt_of_not_ge h
  have hsum := childCount_add_compl L B x
  have hgood : (32 : ℝ) < Measure.childCount L B x := by linarith
  rw [childCount_eq_card] at hgood
  exact_mod_cast hgood

theorem childCount_mono (L : Fin 64 → Ω → Ω) {B C : Set Ω}
    (hBC : B ⊆ C) (x : Ω) : Measure.childCount L B x ≤ Measure.childCount L C x := by
  classical
  apply Finset.sum_le_sum
  intro s _
  by_cases hB : L s x ∈ B
  · simp [hB, hBC hB]
  · by_cases hC : L s x ∈ C <;> simp [hB, hC]

theorem majorityEvent_mono (L : Fin 64 → Ω → Ω) {B C : Set Ω}
    (hBC : B ⊆ C) : Measure.majorityEvent L B ⊆ Measure.majorityEvent L C := by
  intro x hx
  exact hx.trans (childCount_mono L hBC x)

end ChildCounts

abbrev PositionReal := Position → Bool

/-- The good points for a finite number of decoder levels, starting at row `m`.
The family `R` will be instantiated by the concrete suffix-dependent row flips. -/
def goodSet (R : ℕ → PositionReal → PositionReal) (U : Set PositionReal) :
    ℕ → ℕ → Set PositionReal
  | _, 0 => univ
  | m, n + 1 => Uᶜ ∩ ((R m ⁻¹' U)ᶜ ∩
      (Measure.majorityEvent shuffleChild (goodSet R U (m + 1) n)ᶜ)ᶜ)

@[simp] theorem goodSet_zero (R : ℕ → PositionReal → PositionReal)
    (U : Set PositionReal) (m : ℕ) : goodSet R U m 0 = univ := rfl

@[simp] theorem mem_goodSet_succ (R : ℕ → PositionReal → PositionReal)
    (U : Set PositionReal) (m n : ℕ) (z : PositionReal) :
    z ∈ goodSet R U m (n + 1) ↔
      z ∉ U ∧ R m z ∉ U ∧
        z ∉ Measure.majorityEvent shuffleChild (goodSet R U (m + 1) n)ᶜ := Iff.rfl

open Classical in
/-- Every next-level good point has at least 33 good children. -/
theorem goodSet_succ_children (R : ℕ → PositionReal → PositionReal)
    (U : Set PositionReal) (m n : ℕ) {z : PositionReal}
    (hz : z ∈ goodSet R U m (n + 1)) :
    33 ≤ (Finset.univ.filter fun s => shuffleChild s z ∈ goodSet R U (m + 1) n).card :=
  good_children_of_not_majority shuffleChild _ z hz.2.2

theorem measurableSet_goodSet {R : ℕ → PositionReal → PositionReal}
    (hR : ∀ m, Measurable (R m)) {U : Set PositionReal} (hU : MeasurableSet U)
    (m n : ℕ) : MeasurableSet (goodSet R U m n) := by
  induction n generalizing m with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
      exact hU.compl.inter ((hU.preimage (hR m)).compl.inter
        (Measure.measurableSet_majorityEvent measurable_shuffleChild (ih (m + 1)).compl).compl)

theorem goodSet_succ_subset (R : ℕ → PositionReal → PositionReal)
    (U : Set PositionReal) (m n : ℕ) : goodSet R U m (n + 1) ⊆ goodSet R U m n := by
  induction n generalizing m with
  | zero => exact subset_univ _
  | succ n ih =>
      intro z hz
      exact ⟨hz.1, hz.2.1, fun h => hz.2.2
        (majorityEvent_mono shuffleChild (compl_subset_compl.mpr (ih (m + 1))) h)⟩

theorem antitone_goodSet (R : ℕ → PositionReal → PositionReal)
    (U : Set PositionReal) (m : ℕ) : Antitone (goodSet R U m) :=
  antitone_nat_of_succ_le (goodSet_succ_subset R U m)

theorem goodSet_succ_compl (R : ℕ → PositionReal → PositionReal)
    (U : Set PositionReal) (m n : ℕ) :
    (goodSet R U m (n + 1))ᶜ = U ∪ ((R m ⁻¹' U) ∪
      Measure.majorityEvent shuffleChild (goodSet R U (m + 1) n)ᶜ) := by
  simp only [goodSet, compl_inter, compl_compl]

/-- The recursive error stays below four times the single-parent lookup error. -/
theorem measureReal_compl_goodSet_le {R : ℕ → PositionReal → PositionReal}
    (hR : ∀ m, MeasurePreserving (R m) (coinMeasure Position) (coinMeasure Position))
    {U : Set PositionReal} (hU : MeasurableSet U)
    (hsmall : (coinMeasure Position).real U < 1 / 32) (m n : ℕ) :
    (coinMeasure Position).real (goodSet R U m n)ᶜ ≤ 4 * (coinMeasure Position).real U := by
  induction n generalizing m with
  | zero =>
      simp only [goodSet_zero, compl_univ, measureReal_empty]
      exact mul_nonneg (by norm_num) measureReal_nonneg
  | succ n ih =>
      have hprev := ih (m + 1)
      have hprevsmall : (coinMeasure Position).real (goodSet R U (m + 1) n)ᶜ ≤ 1 / 8 := by
        linarith
      have hmajor := shuffle_majority_contraction
        (measurableSet_goodSet (fun k => (hR k).measurable) hU (m + 1) n).compl hprevsmall
      have hpre : (coinMeasure Position).real (R m ⁻¹' U) = (coinMeasure Position).real U := by
        simp only [measureReal_def, (hR m).measure_preimage hU.nullMeasurableSet]
      rw [goodSet_succ_compl]
      have h₁ := measureReal_union_le (μ := coinMeasure Position) U
        ((R m ⁻¹' U) ∪ Measure.majorityEvent shuffleChild (goodSet R U (m + 1) n)ᶜ)
      have h₂ := measureReal_union_le (μ := coinMeasure Position) (R m ⁻¹' U)
        (Measure.majorityEvent shuffleChild (goodSet R U (m + 1) n)ᶜ)
      rw [hpre] at h₂
      linarith

/-- The Borel set on which every finite decoder level is good. -/
def goodAll (R : ℕ → PositionReal → PositionReal) (U : Set PositionReal) (m : ℕ) :
    Set PositionReal := ⋂ n, goodSet R U m n

theorem goodAll_subset_goodSet (R : ℕ → PositionReal → PositionReal)
    (U : Set PositionReal) (m n : ℕ) : goodAll R U m ⊆ goodSet R U m n :=
  iInter_subset _ n

theorem measurableSet_goodAll {R : ℕ → PositionReal → PositionReal}
    (hR : ∀ m, Measurable (R m)) {U : Set PositionReal} (hU : MeasurableSet U)
    (m : ℕ) : MeasurableSet (goodAll R U m) :=
  MeasurableSet.iInter (measurableSet_goodSet hR hU m)

/-- Passing to all levels retains the same uniform error bound. -/
theorem measureReal_compl_goodAll_le {R : ℕ → PositionReal → PositionReal}
    (hR : ∀ m, MeasurePreserving (R m) (coinMeasure Position) (coinMeasure Position))
    {U : Set PositionReal} (hU : MeasurableSet U)
    (hsmall : (coinMeasure Position).real U < 1 / 32) (m : ℕ) :
    (coinMeasure Position).real (goodAll R U m)ᶜ ≤ 4 * (coinMeasure Position).real U := by
  have hnonneg : 0 ≤ 4 * (coinMeasure Position).real U :=
    mul_nonneg (by norm_num) measureReal_nonneg
  have hmono : Monotone (fun n => (goodSet R U m n)ᶜ) :=
    fun _ _ h => compl_subset_compl.mpr (antitone_goodSet R U m h)
  apply ENNReal.toReal_le_of_le_ofReal hnonneg
  rw [goodAll, compl_iInter, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hnonneg).mpr
  exact measureReal_compl_goodSet_le hR hU hsmall m n

/-- All levels are good on a set of measure at least `1 - 4δ`. -/
theorem one_sub_le_measureReal_goodAll {R : ℕ → PositionReal → PositionReal}
    (hR : ∀ m, MeasurePreserving (R m) (coinMeasure Position) (coinMeasure Position))
    {U : Set PositionReal} (hU : MeasurableSet U)
    (hsmall : (coinMeasure Position).real U < 1 / 32) (m : ℕ) :
    1 - 4 * (coinMeasure Position).real U ≤ (coinMeasure Position).real (goodAll R U m) := by
  have h := measureReal_compl_goodAll_le hR hU hsmall m
  rw [measureReal_compl (measurableSet_goodAll (fun k => (hR k).measurable) hU m),
    probReal_univ] at h
  linarith

theorem seven_eighths_lt_measureReal_goodAll {R : ℕ → PositionReal → PositionReal}
    (hR : ∀ m, MeasurePreserving (R m) (coinMeasure Position) (coinMeasure Position))
    {U : Set PositionReal} (hU : MeasurableSet U)
    (hsmall : (coinMeasure Position).real U < 1 / 32) (m : ℕ) :
    (7 / 8 : ℝ) < (coinMeasure Position).real (goodAll R U m) := by
  have h := one_sub_le_measureReal_goodAll hR hU hsmall m
  linarith

theorem seven_eighths_lt_measure_goodAll {R : ℕ → PositionReal → PositionReal}
    (hR : ∀ m, MeasurePreserving (R m) (coinMeasure Position) (coinMeasure Position))
    {U : Set PositionReal} (hU : MeasurableSet U)
    (hsmall : (coinMeasure Position).real U < 1 / 32) (m : ℕ) :
    (7 / 8 : ℝ≥0∞) < coinMeasure Position (goodAll R U m) := by
  apply (ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _)).mp
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat, measureReal_def] using
    seven_eighths_lt_measureReal_goodAll hR hU hsmall m

end Martin.Decoder
