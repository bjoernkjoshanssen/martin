module

public import Martin.Decoder.RowFlip

/-!
# The row-flipped input has the same degree over the base

The row flip at starting index zero is computable from the base and the coded
input. Its involution supplies the reverse reduction. Thus an invariant map
has degree-equivalent outputs on the two inputs used by the decoder.
-/

@[expose] public section

namespace Martin.Decoder

open _root_.Martin.Computability _root_.Martin.Combinatorics
open _root_.Martin.RationalComputability Encodable

-- Use the same canonical coding as `encodeCoordinates`, including the
-- primitive-recursive rational representation rather than a separate encoder.
local instance : Encodable Position := (inferInstance : Primcodable Position).toEncodable

/-- A partial computable choice of query coordinate, with a false default. -/
def optionReindex (A : Oracle) (g : ℕ → Option ℕ) : Oracle :=
  fun n => ((g n).map A).getD false

theorem optionReindex_reduces (A : Oracle) {g : ℕ → Option ℕ} (hg : Primrec g) :
    Reduces (optionReindex A g) A := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have ho : Nat.RecursiveIn {oracleFunction A} (oracleFunction A) :=
    .oracle _ (Set.mem_singleton _)
  have hflag := total_primrec (O := {oracleFunction A})
    (bit_primrec.comp (Primrec.option_isSome.comp hg))
  have hindex := total_primrec (O := {oracleFunction A})
    (Primrec.option_getD.comp hg (Primrec.const 0))
  have hmul := total_primrec (O := {oracleFunction A})
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))
  apply (total_comp hmul (total_pair hflag (total_comp ho hindex))).of_eq
  intro n
  cases h : g n <;> simp [optionReindex, oracleFunction, h, bit]

/-- The bitwise XOR of two oracles. -/
def xorOracle (A B : Oracle) : Oracle := fun n => Bool.xor (A n) (B n)

theorem xorOracle_reduces_join (A B : Oracle) : Reduces (xorOracle A B) (join A B) := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have hA := (reduces_iff_recursiveIn A (join A B)).mp (reduces_join_left A B)
  have hB := (reduces_iff_recursiveIn B (join A B)).mp (reduces_join_right A B)
  have hx := total_primrec (O := {oracleFunction (join A B)})
    (Primrec.nat_mod.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair)) (Primrec.const 2))
  apply (total_comp hx (total_pair hA hB)).of_eq
  intro n
  cases h₁ : A n <;> cases h₂ : B n <;>
    simp [oracleFunction, xorOracle, h₁, h₂, bit]

private def nonnegativeRow (p : Position) : Option ℕ :=
  if 0 ≤ p.1 then some p.1.toNat else none

private theorem primrec_int_toNat : Primrec Int.toNat :=
  primrec_positivePart.of_eq (fun z => by cases z <;> rfl)

private theorem primrec_nonnegativeRow : Primrec nonnegativeRow :=
  Primrec.ite (primrec_int_le.comp (Primrec.const 0) Primrec.fst)
    (Primrec.option_some.comp (primrec_int_toNat.comp Primrec.fst)) (Primrec.const none)

private def rowMaskQuery (n : ℕ) : Option ℕ :=
  (decode₂ Position n).bind nonnegativeRow

private theorem primrec_rowMaskQuery : Primrec rowMaskQuery :=
  Primrec.option_bind Primrec.decode₂ (primrec_nonnegativeRow.comp Primrec.snd).to₂

/-- The coded row-flip mask depends computably on the base real. -/
def rowMaskOracle (b : Oracle) : Oracle :=
  encodeCoordinates (fun p : Position => extendedBit b p.1)

theorem rowMaskOracle_reduces (b : Oracle) : Reduces (rowMaskOracle b) b := by
  have heq : rowMaskOracle b = optionReindex b rowMaskQuery := by
    funext n
    cases h : decode₂ Position n with
    | none => simp [rowMaskOracle, encodeCoordinates, optionReindex, rowMaskQuery, h]
    | some p =>
        by_cases hp : 0 ≤ p.1 <;>
          simp [rowMaskOracle, encodeCoordinates, optionReindex, rowMaskQuery,
            nonnegativeRow, extendedBit, h, hp]
  rw [heq]
  exact optionReindex_reduces b primrec_rowMaskQuery

theorem encodeCoordinates_rowFlip_zero (b : Oracle) (z : Position → Bool) :
    encodeCoordinates (rowFlip b 0 z) = xorOracle (encodeCoordinates z) (rowMaskOracle b) := by
  funext n
  cases h : decode₂ Position n <;>
    simp [encodeCoordinates, rowMaskOracle, rowFlip, xorOracle, h]

/-- The base together with the input computes the row-flipped input. -/
theorem rowFlip_zero_reduces_join (b : Oracle) (z : Position → Bool) :
    Reduces (encodeCoordinates (rowFlip b 0 z)) (join b (encodeCoordinates z)) := by
  rw [encodeCoordinates_rowFlip_zero]
  exact reduces_trans (xorOracle_reduces_join _ _)
    (join_reduces (reduces_join_right _ _)
      (reduces_trans (rowMaskOracle_reduces b) (reduces_join_left _ _)))

/-- Flipping the base-specified rows preserves the joined input's actual degree. -/
theorem join_rowFlip_zero_equivalent (b : Oracle) (z : Position → Bool) :
    Equivalent (join b (encodeCoordinates (rowFlip b 0 z))) (join b (encodeCoordinates z)) := by
  constructor
  · exact join_reduces (reduces_join_left _ _) (rowFlip_zero_reduces_join b z)
  · have h := join_reduces (reduces_join_left b (encodeCoordinates (rowFlip b 0 z)))
      (rowFlip_zero_reduces_join b (rowFlip b 0 z))
    simpa only [rowFlip_apply_twice] using h

theorem positionOutput_rowFlip_zero_equivalent {f : Oracle → Oracle}
    (hinv : TuringInvariant f) (b : Oracle) (z : Position → Bool) :
    Equivalent (positionOutput f b (rowFlip b 0 z)) (positionOutput f b z) :=
  hinv (join_rowFlip_zero_equivalent b z)

end Martin.Decoder
