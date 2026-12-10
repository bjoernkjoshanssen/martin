module

public import Martin.Predictor
public import Mathlib.Probability.ProductMeasure

/-!
# Flipping rows by a fixed base real

Extend the base bits by zero on negative rows.  The shift-indexed row flips
preserve fair product measure and commute with each shuffle while increasing
the starting index.  Comparing the distinguished input bits reads the base.
-/

@[expose] public section

namespace Martin.Decoder

open MeasureTheory
open _root_.Martin.Computability _root_.Martin.Combinatorics

/-- The base real, extended by zero to negative integer indices. -/
def extendedBit (b : Oracle) (k : ℤ) : Bool :=
  if 0 ≤ k then b k.toNat else false

@[simp] theorem extendedBit_natCast (b : Oracle) (n : ℕ) :
    extendedBit b (n : ℤ) = b n := by simp [extendedBit]

/-- Flip row `k` by the base bit at the integer index `m+k`. -/
def rowFlip (b : Oracle) (m : ℕ) (z : Position → Bool) (p : Position) : Bool :=
  Bool.xor (z p) (extendedBit b ((m : ℤ) + p.1))

@[simp] theorem rowFlip_apply_twice (b : Oracle) (m : ℕ) (z : Position → Bool) :
    rowFlip b m (rowFlip b m z) = z := by
  funext p
  simp [rowFlip]

theorem continuous_rowFlip (b : Oracle) (m : ℕ) : Continuous (rowFlip b m) := by
  apply continuous_pi
  intro p
  exact (continuous_of_discreteTopology (f := fun a : Bool =>
    Bool.xor a (extendedBit b ((m : ℤ) + p.1)))).comp (continuous_apply p)

theorem measurable_rowFlip (b : Oracle) (m : ℕ) : Measurable (rowFlip b m) := by
  apply Measurable.of_eval
  intro p
  exact (measurable_of_finite (fun a : Bool =>
    Bool.xor a (extendedBit b ((m : ℤ) + p.1)))).comp (measurable_pi_apply p)

private theorem fairBit_map_xor (a : Bool) :
    fairBit.map (fun c => Bool.xor c a) = fairBit := by
  cases a
  · simp only [Bool.xor_false, Measure.map_id']
  · unfold fairBit
    rw [ProbabilityTheory.map_bernoulliMeasure]
    simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
    simp only [ProbabilityTheory.bernoulliMeasure_def]
    have hhalf : unitInterval.toNNReal
        (unitInterval.symm (⟨1 / 2, by norm_num⟩ : unitInterval)) =
        unitInterval.toNNReal (⟨1 / 2, by norm_num⟩ : unitInterval) := by
      apply Subtype.ext
      norm_num [unitInterval.toNNReal, unitInterval.symm]
    rw [hhalf]
    exact add_comm _ _

/-- Flipping any fixed selection of coordinate bits preserves fair product measure. -/
theorem measurePreserving_coordinateXor {ι : Type*} (a : ι → Bool) :
    MeasurePreserving (fun z : ι → Bool => fun i => Bool.xor (z i) (a i))
      (coinMeasure ι) (coinMeasure ι) where
  measurable := Measurable.of_eval (fun i =>
    (measurable_of_finite (fun c => Bool.xor c (a i))).comp (measurable_pi_apply i))
  map_eq := by
    unfold coinMeasure
    rw [Measure.infinitePi_map_pi (fun _ : ι => fairBit)
      (fun i => measurable_of_finite (fun c => Bool.xor c (a i)))]
    simp only [fairBit_map_xor]

theorem measurePreserving_rowFlip (b : Oracle) (m : ℕ) :
    MeasurePreserving (rowFlip b m) (coinMeasure Position) (coinMeasure Position) :=
  measurePreserving_coordinateXor (fun p : Position => extendedBit b ((m : ℤ) + p.1))

/-- Advancing the rows advances the starting position in the base real. -/
theorem shuffle_rowFlip (b : Oracle) (m : ℕ) (s : Fin 64) (z : Position → Bool) :
    shuffleChild s (rowFlip b m z) = rowFlip b (m + 1) (shuffleChild s z) := by
  funext p
  change Bool.xor (z (positionShuffle s p))
      (extendedBit b ((m : ℤ) + (p.1 + 1))) =
    Bool.xor (z (positionShuffle s p)) (extendedBit b (((m + 1 : ℕ) : ℤ) + p.1))
  congr 2
  push_cast
  ring

/-- The two distinguished bits reveal the starting bit of the base. -/
theorem rowFlip_distinguished_xor (b : Oracle) (m : ℕ) (z : Position → Bool) :
    Bool.xor (z (0, 0)) (rowFlip b m z (0, 0)) = b m := by
  simp [rowFlip]

end Martin.Decoder
