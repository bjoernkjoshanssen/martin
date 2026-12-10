module

public import Martin.Decoder.Semantics
public import Martin.Decoder.GoodSets
public import Martin.Decoder.RowFlip

/-!
# The recursive decoder recovers the base bits on the large good set

The induction uses only the first-bit tag, the correctness of the fixed
predictor outside its exceptional set, and the exact commutation of row flips
with shuffles. The other children may have arbitrary partial behavior.
-/

@[expose] public section

namespace Martin.Decoder

open _root_.Martin.Computability _root_.Martin.Combinatorics

/-- On a level-`n` good set, the decoder recovers bit `m+n` of the base. -/
theorem decode_goodSet (Q : OracleCode) (b : Oracle)
    (D : PositionReal → Oracle) (U : Set PositionReal)
    (hzero : ∀ z, D z 0 = z (0, 0))
    (hQ : ∀ z, z ∉ U → ∀ (s : Fin 64) (j : ℕ),
      OracleCode.eval (oracleFunction (D z)) Q (Nat.pair s.val j) =
        Part.some (bit (D (shuffleChild s z) j)))
    (m n : ℕ) {z : PositionReal} (hz : z ∈ goodSet (rowFlip b) U m n) :
    b (m + n) ∈ decode Q (oracleFunction (D z))
      (oracleFunction (D (rowFlip b m z))) n := by
  classical
  have hchild (w : PositionReal) (hw : w ∉ U) (s : Fin 64) :
      child Q (oracleFunction (D w)) s = oracleFunction (D (shuffleChild s w)) := by
    funext j
    exact hQ w hw s j
  induction n generalizing m z with
  | zero =>
      have h := decode_zero_of_bits Q
        (u := oracleFunction (D z)) (v := oracleFunction (D (rowFlip b m z)))
        (a := z (0, 0)) (b := rowFlip b m z (0, 0))
        (by simp [oracleFunction, hzero]) (by simp [oracleFunction, hzero])
      simpa only [Nat.add_zero, rowFlip_distinguished_xor] using h
  | succ n ih =>
      apply decode_succ_of_good_children Q _ _ n _
        (Finset.univ.filter fun s => shuffleChild s z ∈ goodSet (rowFlip b) U (m + 1) n)
        (goodSet_succ_children (rowFlip b) U m n hz)
      intro s hs
      rw [hchild z hz.1, hchild (rowFlip b m z) hz.2.1, shuffle_rowFlip]
      simpa only [Nat.add_assoc, Nat.add_comm 1 n] using
        ih (m + 1) (Finset.mem_filter.mp hs).2

/-- One good point supplies every base bit, with no bound on the query index. -/
theorem decode_goodAll (Q : OracleCode) (b : Oracle)
    (D : PositionReal → Oracle) (U : Set PositionReal)
    (hzero : ∀ z, D z 0 = z (0, 0))
    (hQ : ∀ z, z ∉ U → ∀ (s : Fin 64) (j : ℕ),
      OracleCode.eval (oracleFunction (D z)) Q (Nat.pair s.val j) =
        Part.some (bit (D (shuffleChild s z) j)))
    {z : PositionReal} (hz : z ∈ goodAll (rowFlip b) U 0) (n : ℕ) :
    b n ∈ decode Q (oracleFunction (D z))
      (oracleFunction (D (rowFlip b 0 z))) n := by
  simpa only [Nat.zero_add] using decode_goodSet Q b D U hzero hQ 0 n
    (goodAll_subset_goodSet (rowFlip b) U 0 n hz)

end Martin.Decoder
