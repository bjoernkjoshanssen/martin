module

public import Martin.Computability.Rational
public import Martin.Combinatorics.Shuffles

/-!
# Effective row-column shuffles

The explicit piecewise affine shuffles and their inverses are primitive
recursive in the canonical rational coding. The results are uniform in the
choice of one of the 64 shuffles.
-/

@[expose] public section

namespace Martin.Computability

open Combinatorics RationalComputability

theorem primrec_blockStart : Primrec₂ blockStart :=
  (primrec_rat_add.comp
    (primrec_rat_mul.comp (Primrec.const 64) (primrec_rat_intCast.comp Primrec.snd))
    (primrec_rat_natCast.comp (Primrec.fin_val.comp Primrec.fst))).to₂

theorem primrec_blockIndex : Primrec₂ blockIndex :=
  (primrec_rat_floor.comp (primrec_rat_div.comp
    (primrec_rat_sub.comp Primrec.snd
      (primrec_rat_natCast.comp (Primrec.fin_val.comp Primrec.fst)))
    (Primrec.const 64))).to₂

theorem primrec_offset : Primrec₂ offset :=
  (primrec_rat_sub.comp Primrec.snd
    (primrec_blockStart.comp Primrec.fst primrec_blockIndex)).to₂

theorem primrec_stretch : Primrec stretch :=
  Primrec.ite (primrec_rat_lt.comp Primrec.id (Primrec.const 1))
    (primrec_rat_add.comp (Primrec.const 1)
      (primrec_rat_mul.comp (Primrec.const 63) Primrec.id))
    (primrec_rat_add.comp (Primrec.const 64)
      (primrec_rat_div.comp (primrec_rat_sub.comp Primrec.id (Primrec.const 1))
        (Primrec.const 63)))

/-- The forward column permutation is primitive recursive, uniformly in its color. -/
theorem primrec_shuffleColumn : Primrec₂ shuffleColumn :=
  (primrec_rat_add.comp (primrec_blockStart.comp Primrec.fst primrec_blockIndex)
    (primrec_stretch.comp primrec_offset)).to₂

/-- The explicit inverse is primitive recursive in the same coding. -/
theorem primrec_unshuffleColumn : Primrec₂ unshuffleColumn := by
  have ha : Primrec (fun p : Fin 64 × ℚ => blockStart p.1 (blockIndex p.1 (p.2 - 1))) :=
    primrec_blockStart.comp Primrec.fst
      (primrec_blockIndex.comp Primrec.fst
        (primrec_rat_sub.comp Primrec.snd (Primrec.const 1)))
  have hr := primrec_rat_sub.comp Primrec.snd ha
  exact (primrec_rat_add.comp ha
    (Primrec.ite (primrec_rat_lt.comp hr (Primrec.const 64))
      (primrec_rat_div.comp (primrec_rat_sub.comp hr (Primrec.const 1))
        (Primrec.const 63))
      (primrec_rat_add.comp (Primrec.const 1)
        (primrec_rat_mul.comp (Primrec.const 63)
          (primrec_rat_sub.comp hr (Primrec.const 64)))))).to₂

theorem primrec_columnShuffle : Primrec₂ (fun s q => columnShuffle s q) :=
  primrec_shuffleColumn

theorem primrec_columnShuffle_symm : Primrec₂ (fun s q => (columnShuffle s).symm q) :=
  primrec_unshuffleColumn

/-- Both coordinates of the child permutation are primitive recursive. -/
theorem primrec_positionShuffle : Primrec₂ (fun s p => positionShuffle s p) :=
  ((primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).pair
    (primrec_columnShuffle.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂

/-- Reversing the row shift and the column permutation is primitive recursive. -/
theorem primrec_positionShuffle_symm : Primrec₂ (fun s p => (positionShuffle s).symm p) :=
  ((primrec_int_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).pair
    (primrec_columnShuffle_symm.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂

end Martin.Computability
