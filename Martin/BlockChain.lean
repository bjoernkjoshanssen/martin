module

public import Martin.Escape

/-!
# Factoring conditional prefix probabilities

The intermediate word u is a deterministic truncation of the final
word w. Its weight is the conditional probability of u, not the fair
probability of u. The identities hold almost surely for all words at once.
-/

@[expose] public section

namespace Martin.RandomSlice.Chain

open MeasureTheory ProbabilityTheory Martin.Computability Martin.Measure Conditioning
open scoped MeasureTheory ProbabilityTheory

variable {Y : Oracle → Oracle} {r m n : ℕ}

def cut (h : m ≤ n) (w : Word n) : Word m := fun i => w ⟨i, i.isLt.trans_le h⟩

private theorem compatible (hy : Measurable Y) (h : m ≤ n) (w : Word n) :
    ∀ᵐ z ∂fairCoin, prefixBits m z ≠ cut h w →
      blockLaw Y m n (observation Y m z) w = 0 := by
  let S := {x : Word m × Oracle | x.1 ≠ cut h w}
  have hs : MeasurableSet S := (measurableSet_eq_fun measurable_fst measurable_const).compl
  have hp := blockLaw_spec hy m n
  have he : observation Y m ⁻¹' S ∩ {z | prefixBits n z = w} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨hz, hw⟩
    exact hz (congrArg (cut h) hw)
  have hi := hp.conditional w S hs
  rw [he, measureReal_empty] at hi
  have hh := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => hp.nonneg (observation Y m z) w)
    (hp.integrable w).integrableOn).mp hi
  exact (ae_restrict_iff' (hp.observation hs)).mp hh

theorem factor (hy : Measurable Y) (hr : r ≤ m) (hm : m ≤ n) :
    ∀ᵐ z ∂fairCoin, ∀ w : Word n,
      blockLaw Y r n (observation Y r z) w =
        blockLaw Y r m (observation Y r z) (cut hm w) *
          blockLaw Y m n (cut hm w, Y z) w := by
  classical
  apply ae_all_iff.mpr
  intro w
  let u := cut hm w
  let A := observation Y r
  let B := observation Y m
  let U := prefixBits m
  let V := prefixBits n
  let a := MeasurableSpace.comap A inferInstance
  let b := MeasurableSpace.comap B inferInstance
  have ma : Measurable A := measurable_observation hy r
  have mb : Measurable B := measurable_observation hy m
  have hab : a ≤ b := by
    rintro _ ⟨s, hs, rfl⟩
    let g := fun x : Word m × Oracle => (cut hr x.1, x.2)
    have mg : Measurable g := ((measurable_of_finite (cut hr)).comp measurable_fst).prodMk
      measurable_snd
    exact ⟨g ⁻¹' s, mg hs, rfl⟩
  let F := fun x : (Word r × Oracle) × Word m =>
    ({u} : Set (Word m)).indicator (fun _ => blockLaw Y m n (u, x.1.2) w) x.2
  have mf : Measurable F := by
    have mq : Measurable (fun x : (Word r × Oracle) × Word m =>
        blockLaw Y m n (u, x.1.2) w) :=
      ((blockLaw_spec hy m n).measurable w).comp
        (measurable_const.prodMk (measurable_snd.comp measurable_fst))
    have h := mq.indicator (measurable_snd (measurableSet_singleton u))
    simpa only [F, Set.indicator, Set.mem_preimage] using h
  have he : (fun z => F (A z, U z)) =ᵐ[fairCoin] fun z => blockLaw Y m n (B z) w := by
    filter_upwards [compatible hy hm w] with z hz
    by_cases h : prefixBits m z = u
    · simp [F, A, B, U, observation, h]
    · simp [F, U, h, B, hz h]
  have hint := ((blockLaw_spec hy m n).integrable w).congr he.symm
  have ht := condExp_prod_ae_eq_integral_condDistrib ma
    (measurable_prefixBits m).aemeasurable mf.stronglyMeasurable hint
  have hv : Measurable V := measurable_prefixBits n
  have h₁ := condDistrib_ae_eq_condExp (μ := fairCoin) ma hv (measurableSet_singleton w)
  have h₂ := condDistrib_ae_eq_condExp (μ := fairCoin) mb hv (measurableSet_singleton w)
  have hx := h₁.trans ((condExp_condExp_of_le hab mb.comap_le).symm.trans
    ((condExp_congr_ae (he.trans h₂).symm).trans ht))
  filter_upwards [hx] with z hz
  change blockLaw Y r n (A z) w =
    ∫ j, ({u} : Set (Word m)).indicator (fun _ => blockLaw Y m n (u, Y z) w) j
      ∂condDistrib U A fairCoin (A z) at hz
  rw [integral_indicator_const _ (measurableSet_singleton u), smul_eq_mul] at hz
  exact hz

end Martin.RandomSlice.Chain
