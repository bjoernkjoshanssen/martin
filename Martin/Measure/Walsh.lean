module

public import Martin.Measure.Coin
public import Martin.Combinatorics.ColorBound
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Walsh characters and the shuffle variance bound

The finite Walsh characters form an orthonormal family for independent fair bits.
The coefficient color estimate therefore bounds the squared integral of a sum
of 64 coordinate shuffles of a finite Walsh expansion.
-/

@[expose] public section

namespace Martin.Walsh
open MeasureTheory
open scoped BigOperators

variable {ι : Type*}

/-- The sign representation of a bit. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl
@[simp] theorem norm_sign (b : Bool) : ‖sign b‖ = 1 := by cases b <;> norm_num [sign]
@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

/-- The Walsh character indexed by a finite coordinate set. -/
def walsh (S : Finset ι) (z : ι → Bool) : ℝ := ∏ i ∈ S, sign (z i)

@[simp] theorem walsh_empty (z : ι → Bool) : walsh ∅ z = 1 := by simp [walsh]

@[fun_prop] theorem measurable_walsh (S : Finset ι) : Measurable (walsh S) := by
  unfold walsh
  exact Finset.measurable_prod S
    (fun i _ => (measurable_of_finite sign).comp (measurable_pi_apply i))

@[simp] theorem norm_walsh (S : Finset ι) (z : ι → Bool) : ‖walsh S z‖ = 1 := by
  simp only [walsh, norm_prod, norm_sign, Finset.prod_const_one]

@[simp] theorem walsh_sq (S : Finset ι) (z : ι → Bool) : walsh S z ^ 2 = 1 := by
  simp [walsh, ← Finset.prod_pow]

theorem integrable_walsh (S : Finset ι) : Integrable (walsh S) (coinMeasure ι) :=
  Integrable.of_bound (measurable_walsh S).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun z => (norm_walsh S z).le))

theorem integrable_walsh_mul (S T : Finset ι) :
    Integrable (fun z => walsh S z * walsh T z) (coinMeasure ι) := by
  apply Integrable.of_bound ((measurable_walsh S).mul (measurable_walsh T)).aestronglyMeasurable 1
  filter_upwards [] with z
  change ‖walsh S z * walsh T z‖ ≤ (1 : ℝ)
  rw [norm_mul, norm_walsh, norm_walsh]
  norm_num

/-- Integrating a finite product of single-coordinate functions factors. -/
theorem integral_finset_product (S : Finset ι) (f : ι → Bool → ℝ) :
    (∫ z, ∏ i ∈ S, f i (z i) ∂coinMeasure ι) = ∏ i ∈ S, ∫ b, f i b ∂fairBit := by
  let r : (ι → Bool) → (S → Bool) := fun z i => z i
  have hr : Measurable r := by unfold r; fun_prop
  have hmap : (coinMeasure ι).map r = Measure.pi (fun _ : S => fairBit) := by
    unfold coinMeasure r
    rw [Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective,
      Measure.infinitePi_eq_pi]
  have hprod : AEStronglyMeasurable (fun z : S → Bool => ∏ i : S, f i (z i))
      ((coinMeasure ι).map r) := (measurable_of_finite _).aestronglyMeasurable
  have hint := integral_map hr.aemeasurable hprod
  rw [hmap, integral_fintype_prod_eq_prod] at hint
  calc
    _ = ∫ z, ∏ i : S, f i (r z i) ∂coinMeasure ι := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact (Finset.prod_coe_sort S (fun i => f i (z i))).symm
    _ = ∏ i : S, ∫ b, f i b ∂fairBit := hint.symm
    _ = _ := Finset.prod_coe_sort S (fun i => ∫ b, f i b ∂fairBit)

theorem integral_sign : (∫ b, sign b ∂fairBit) = 0 := by
  rw [fairBit, ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

open Classical in
theorem integral_walsh (S : Finset ι) :
    (∫ z, walsh S z ∂coinMeasure ι) = if S = ∅ then 1 else 0 := by
  classical
  change (∫ z, ∏ i ∈ S, sign (z i) ∂coinMeasure ι) = _
  rw [integral_finset_product S (fun _ => sign)]
  by_cases hS : S = ∅
  · subst S
    simp
  · rw [ite_eq_right hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero hi integral_sign

open Classical in
private theorem walsh_mul_eq_product (S T : Finset ι) (z : ι → Bool) :
    walsh S z * walsh T z =
      ∏ i ∈ S ∪ T, (if i ∈ S then sign (z i) else 1) *
        (if i ∈ T then sign (z i) else 1) := by
  classical
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right, walsh]

open Classical in
/-- Exact orthogonality for the fair-product Walsh characters. -/
theorem integral_walsh_mul (S T : Finset ι) :
    (∫ z, walsh S z * walsh T z ∂coinMeasure ι) = if S = T then 1 else 0 := by
  classical
  simp_rw [walsh_mul_eq_product]
  rw [integral_finset_product (S ∪ T) (fun i b =>
    (if i ∈ S then sign b else 1) * (if i ∈ T then sign b else 1))]
  by_cases hST : S = T
  · subst T
    simp only [Finset.union_self, ite_true]
    have h (i : ι) (hi : i ∈ S) :
        (∫ b, (if i ∈ S then sign b else 1) *
          (if i ∈ S then sign b else 1) ∂fairBit) = 1 := by
      simp only [hi, ite_true]
      simp_rw [← sq, sign_sq]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc
      _ = ∏ _i ∈ S, (1 : ℝ) := Finset.prod_congr rfl h
      _ = 1 := by simp
  · rw [ite_eq_right hST]
    obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
      by_contra h
      apply hST
      ext i
      by_contra hi
      exact h ⟨i, by tauto⟩
    apply Finset.prod_eq_zero (i := i)
    · rcases hi with ⟨hS, _⟩ | ⟨hT, _⟩
      · exact Finset.mem_union_left T hS
      · exact Finset.mem_union_right S hT
    · rcases hi with ⟨hS, hT⟩ | ⟨hT, hS⟩ <;>
        simp [hS, hT, integral_sign]

/-- Nonconstant Walsh characters are indexed by nonempty finite sets. -/
abbrev NonemptySupport (ι : Type*) := {S : Finset ι // S.Nonempty}

/-- Evaluate a finite linear combination of nonconstant Walsh characters. -/
noncomputable def expansion (φ : NonemptySupport ι →₀ ℝ) (z : ι → Bool) : ℝ :=
  φ.sum fun S a => a * walsh S.val z

/-- The action of a coordinate permutation on nonempty finite supports. -/
def supportMap (e : ι ≃ ι) : NonemptySupport ι ↪ NonemptySupport ι where
  toFun S := ⟨S.val.map e.toEmbedding, S.property.map⟩
  inj' := by
    intro S T h
    apply Subtype.ext
    exact Finset.map_injective e.toEmbedding (congrArg Subtype.val h)

/-- Finite Walsh expansions are integrable. -/
theorem integrable_expansion (φ : NonemptySupport ι →₀ ℝ) :
    Integrable (expansion φ) (coinMeasure ι) := by
  unfold expansion Finsupp.sum
  exact integrable_finsetSum _ (fun S _ => (integrable_walsh S.val).const_mul (φ S))

/-- The constant coefficient has been omitted, so every expansion has mean zero. -/
theorem integral_expansion (φ : NonemptySupport ι →₀ ℝ) :
    (∫ z, expansion φ z ∂coinMeasure ι) = 0 := by
  classical
  unfold expansion Finsupp.sum
  rw [integral_finsetSum _ (fun S _ => (integrable_walsh S.val).const_mul (φ S))]
  apply Finset.sum_eq_zero
  intro S _
  rw [integral_const_mul, integral_walsh, ite_eq_right S.property.ne_empty, mul_zero]

private theorem expansion_sq_eq_double_sum (φ : NonemptySupport ι →₀ ℝ) (z : ι → Bool) :
    (expansion φ z) ^ 2 = ∑ S ∈ φ.support, ∑ T ∈ φ.support,
      (φ S * φ T) * (walsh S.val z * walsh T.val z) := by
  unfold expansion Finsupp.sum
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  ring

/-- The square of a finite Walsh expansion is integrable. -/
theorem integrable_expansion_sq (φ : NonemptySupport ι →₀ ℝ) :
    Integrable (fun z => (expansion φ z) ^ 2) (coinMeasure ι) := by
  simp_rw [expansion_sq_eq_double_sum]
  exact integrable_finsetSum _ (fun S _ => integrable_finsetSum _
    (fun T _ => (integrable_walsh_mul S.val T.val).const_mul (φ S * φ T)))

/-- Parseval's identity for finite expansions in the nonconstant Walsh characters. -/
theorem integral_expansion_sq (φ : NonemptySupport ι →₀ ℝ) :
    (∫ z, (expansion φ z) ^ 2 ∂coinMeasure ι) = Combinatorics.energy φ := by
  classical
  simp_rw [expansion_sq_eq_double_sum]
  rw [integral_finsetSum _ (fun S _ => integrable_finsetSum _
    (fun T _ => (integrable_walsh_mul S.val T.val).const_mul (φ S * φ T)))]
  unfold Combinatorics.energy Finsupp.sum
  apply Finset.sum_congr rfl
  intro S hS
  rw [integral_finsetSum _
    (fun T _ => (integrable_walsh_mul S.val T.val).const_mul (φ S * φ T))]
  simp only [integral_const_mul, integral_walsh_mul, Subtype.val_inj]
  simp [mul_ite, hS, sq]

end Martin.Walsh
