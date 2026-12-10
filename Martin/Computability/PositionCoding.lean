module

public import Martin.Computability.Shuffles
public import Martin.Computability.Join

/-!
# Coding coordinate reals as ordinary oracles

The effective canonical coordinate code need not enumerate every natural.
Coordinates outside its range are set to `false`. A permutation of coordinates
extends to a permutation of all naturals by fixing those unused codes. This
gives actual Turing equivalence between the coded parent and shuffled child,
without needing a dense enumeration of rational positions.
-/

@[expose] public section

namespace Martin.Computability

open Combinatorics Encodable

variable {ι : Type*} [Primcodable ι]

/-- Store a bit at its coordinate's canonical code and put `false` at unused codes. -/
def encodeCoordinates (z : ι → Bool) (n : ℕ) : Bool :=
  ((decode₂ ι n).map z).getD false

@[simp] theorem encodeCoordinates_apply (z : ι → Bool) (i : ι) :
    encodeCoordinates z (encode i) = z i := by
  simp [encodeCoordinates]

theorem encodeCoordinates_injective : Function.Injective (encodeCoordinates (ι := ι)) := by
  intro z w h
  funext i
  simpa only [encodeCoordinates_apply] using congrFun h (encode i)

theorem continuous_encodeCoordinates : Continuous (encodeCoordinates (ι := ι)) := by
  apply continuous_pi
  intro n
  cases h : decode₂ ι n <;> simp only [encodeCoordinates, h, Option.map_none,
    Option.getD_none, Option.map_some, Option.getD_some] <;> fun_prop

theorem measurable_encodeCoordinates : Measurable (encodeCoordinates (ι := ι)) := by
  apply Measurable.of_eval
  intro n
  cases h : decode₂ ι n <;> simp only [encodeCoordinates, h, Option.map_none,
    Option.getD_none, Option.map_some, Option.getD_some] <;> fun_prop

/-- Extend a coordinate permutation by the identity on unused natural codes. -/
def permuteCode (e : ι ≃ ι) (n : ℕ) : ℕ :=
  ((decode₂ ι n).map (fun i => encode (e i))).getD n

@[simp] theorem permuteCode_encode (e : ι ≃ ι) (i : ι) :
    permuteCode e (encode i) = encode (e i) := by
  simp [permuteCode]

theorem permuteCode_symm_apply (e : ι ≃ ι) (n : ℕ) :
    permuteCode e.symm (permuteCode e n) = n := by
  cases h : decode₂ ι n with
  | none => simp [permuteCode, h]
  | some i =>
    have hn := decode₂_eq_some.mp h
    simp only [permuteCode, h, Option.map_some, Option.getD_some, decode₂_encode,
      Equiv.symm_apply_apply]
    exact hn

/-- The extension is a genuine permutation of the natural-number oracle queries. -/
def codePermutation (e : ι ≃ ι) : ℕ ≃ ℕ where
  toFun := permuteCode e
  invFun := permuteCode e.symm
  left_inv := permuteCode_symm_apply e
  right_inv := permuteCode_symm_apply e.symm

theorem primrec_permuteCode (e : ι ≃ ι) (he : Primrec e) : Primrec (permuteCode e) :=
  Primrec.option_getD.comp
    (Primrec.option_map Primrec.decode₂ (Primrec.encode.comp (he.comp Primrec.snd)).to₂)
    Primrec.id

theorem primrec_codePermutation (e : ι ≃ ι) (he : Primrec e) :
    Primrec (codePermutation e) := primrec_permuteCode e he

theorem primrec_codePermutation_symm (e : ι ≃ ι) (he : Primrec e.symm) :
    Primrec (codePermutation e).symm := primrec_permuteCode e.symm he

/-- Coding commutes with the coordinate action and its natural-query extension. -/
theorem encodeCoordinates_comp_equiv (e : ι ≃ ι) (z : ι → Bool) :
    encodeCoordinates (z ∘ e) = encodeCoordinates z ∘ codePermutation e := by
  funext n
  cases h : decode₂ ι n <;>
    simp [encodeCoordinates, codePermutation, permuteCode, h]

/-- A computable change of query coordinates is an actual Turing reduction. -/
theorem reduces_reindex (A : Oracle) {g : ℕ → ℕ} (hg : Computable g) :
    Reduces (A ∘ g) A := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have ho : Nat.RecursiveIn {oracleFunction A} (oracleFunction A) :=
    .oracle _ (Set.mem_singleton _)
  change Nat.RecursiveIn {oracleFunction A} (fun n => Part.some (bit (A (g n))))
  exact total_comp ho (total_computable hg)

theorem encodeCoordinates_comp_reduces (e : ι ≃ ι) (he : Primrec e) (z : ι → Bool) :
    Reduces (encodeCoordinates (z ∘ e)) (encodeCoordinates z) := by
  rw [encodeCoordinates_comp_equiv]
  exact reduces_reindex _ (primrec_codePermutation e he).to_comp

theorem encodeCoordinates_reduces_comp (e : ι ≃ ι) (he : Primrec e.symm) (z : ι → Bool) :
    Reduces (encodeCoordinates z) (encodeCoordinates (z ∘ e)) := by
  have h := encodeCoordinates_comp_reduces e.symm he (z ∘ e)
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h

/-- Each concrete child has the same Turing degree as its coded parent. -/
theorem encoded_positionShuffle_equivalent (s : Fin 64) (z : Position → Bool) :
    Reduces (encodeCoordinates (z ∘ positionShuffle s)) (encodeCoordinates z) ∧
      Reduces (encodeCoordinates z) (encodeCoordinates (z ∘ positionShuffle s)) := by
  constructor
  · exact encodeCoordinates_comp_reduces _
      (primrec_positionShuffle.comp (Primrec.const s) Primrec.id) z
  · exact encodeCoordinates_reduces_comp _
      (primrec_positionShuffle_symm.comp (Primrec.const s) Primrec.id) z

end Martin.Computability
