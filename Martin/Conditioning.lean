module

public import Martin.Predictor
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Changing the conditioning output

A finite prefix predicts the reduction index. Two predictions then suffice
to compare conditional laws by testing the event on which one law exceeds
the other. The error bound is independent of the size of the finite target.
-/

@[expose] public section

namespace Martin.RandomSlice

open MeasureTheory Martin.Computability Martin.Measure
open OracleCode

/-- Total Borel readout of a possibly partial oracle program. Only a
successful computation returning 1 sets the corresponding bit. -/
noncomputable def readout (e : ℕ) (a : Oracle) (i : ℕ) : Bool := by
  classical
  exact decide (1 ∈ eval (oracleFunction a) (decodeIndex e) i)

theorem measurable_readout (e : ℕ) : Measurable (readout e) := by
  classical
  apply Measurable.of_eval
  intro i
  have h := (halting_set_open (decodeIndex e) i 1).measurableSet
  convert (Measurable.ite h measurable_const measurable_const :
    Measurable (fun a : Oracle =>
      if 1 ∈ eval (oracleFunction a) (decodeIndex e) i then true else false)) using 1
  funext a
  simp [readout]

theorem readout_correct {e : ℕ} {a b : Oracle}
    (h : eval (oracleFunction a) (decodeIndex e) = oracleFunction b) :
    readout e a = b := by
  funext i
  simp only [readout, h, oracleFunction, Part.mem_some_iff]
  cases b i <;> simp [bit]

/-- One fixed table predicts the entire second output. -/
theorem predict_output {μ : MeasureTheory.Measure Oracle} [IsFiniteMeasure μ]
    {Y Z : Oracle → Oracle} (hy : Measurable Y) (hz : Measurable Z)
    (hr : ∀ x, Reduces (Z x) (Y x)) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (g : (Fin n → Bool) × Oracle → Oracle), Measurable g ∧
      μ.real {x | g (prefixBits n x, Y x) ≠ Z x} < ε := by
  obtain ⟨e, hem, hc⟩ := exists_measurable_program_index Y Z hy hz hr
  obtain ⟨n, t, ht⟩ := exists_natTable_error_lt (μ := μ) hem he
  refine ⟨n, fun p => readout (t p.1) p.2,
    measurable_from_prod_countable_right (fun w => measurable_readout (t w)), ?_⟩
  refine lt_of_le_of_lt (measureReal_mono ?_) ht
  intro x hx h
  apply hx
  change t (prefixBits n x) = e x at h
  change readout (t (prefixBits n x)) (Y x) = Z x
  rw [h]
  exact readout_correct (hc x)

namespace Conditioning

variable {Ω X Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] {μ : MeasureTheory.Measure Ω}

open Classical in
/-- Difference between the predicted probability of a test and its
observed value. The acceptance set may depend on the outcome index. -/
noncomputable def residual (A : X → Prop) (p : ℝ) (b : Prop) : X → ℝ :=
  {x | A x}.indicator (fun _ => p - if b then 1 else 0)

noncomputable def score (P : X → I → ℝ) (D : I → Set X) (x : X) (i : I) : ℝ :=
  ∑ j, residual (fun a => a ∈ D j) (P x j) (i = j) x

/-- The defining integral identities of a conditional distribution,
with normalization imposed also on null observations. -/
structure Law (μ : MeasureTheory.Measure Ω) (A : Ω → X) (V : Ω → I)
    (P : X → I → ℝ) : Prop where
  measurable : ∀ j, Measurable (fun a => P a j)
  nonneg : ∀ a j, 0 ≤ P a j
  total : ∀ a, ∑ j, P a j = 1
  integrable : ∀ j, Integrable (fun z => P (A z) j) μ
  observation : Measurable A
  outcomes : ∀ j, MeasurableSet {z | V z = j}
  conditional : ∀ j (S : Set X), MeasurableSet S →
    (∫ z in A ⁻¹' S, P (A z) j ∂μ) = μ.real ((A ⁻¹' S) ∩ {z | V z = j})

variable {A : Ω → X} {B : Ω → Y} {V : Ω → I} {P : X → I → ℝ} {Q : Y → I → ℝ}

/-- Sum the ordinary conditional-probability identities over the alphabet. -/
theorem Law.test [IsFiniteMeasure μ] (hp : Law μ A V P)
    (D : I → Set X) (hd : ∀ j, MeasurableSet (D j)) :
    Integrable (fun z => score P D (A z) (V z)) μ ∧
    (∫ z, score P D (A z) (V z) ∂μ) = 0 := by
  classical
  let f := fun j z => residual (fun a => a ∈ D j) (P (A z) j) (V z = j) (A z)
  have one (j : I) : Integrable (f j) μ ∧ (∫ z, f j z ∂μ) = 0 := by
    let S := A ⁻¹' D j
    let T := S ∩ {z | V z = j}
    have hs : MeasurableSet S := hp.observation (hd j)
    have ht : MeasurableSet T := hs.inter (hp.outcomes j)
    have he : f j = fun z => S.indicator (fun u => P (A u) j) z -
        T.indicator (fun _ => (1 : ℝ)) z := by
      funext z
      by_cases h : A z ∈ D j <;> by_cases hv : V z = j <;>
        simp [f, residual, S, T, Set.indicator, h, hv]
    rw [he]
    have i₁ := (hp.integrable j).indicator hs
    have i₂ : Integrable (T.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const _).indicator ht
    refine ⟨i₁.sub i₂, ?_⟩
    rw [integral_sub i₁ i₂, integral_indicator hs, integral_indicator_const _ ht]
    have h : (∫ z in S, P (A z) j ∂μ) = μ.real T := hp.conditional j (D j) (hd j)
    simp [h]
  change Integrable (fun z => ∑ j, f j z) μ ∧ (∫ z, ∑ j, f j z ∂μ) = 0
  refine ⟨integrable_finsetSum _ (fun j _ => (one j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (one j).1)]
  exact Finset.sum_eq_zero fun j _ => (one j).2

theorem score_bound (hp : Law μ A V P) (D : I → Set X) (x : X) (i : I) :
    |score P D x i| ≤ 1 := by
  classical
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc
      -1 = ∑ j : I, -(if i = j then (1 : ℝ) else 0) := by simp
      _ ≤ score P D x i := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : x ∈ D j
        · simp only [residual, Set.indicator_of_mem (show x ∈ {a | a ∈ D j} from h)]
          linarith [hp.nonneg x j]
        · by_cases hij : i = j <;> simp [residual, h, hij]
  · rw [← hp.total x]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : x ∈ D j
    · simp only [residual, Set.indicator_of_mem (show x ∈ {a | a ∈ D j} from h)]
      split <;> linarith
    · simpa [residual, h] using hp.nonneg x j

/-- On agreement the two realized indicators cancel. -/
theorem score_identity (hp : Law μ A V P) (hq : Law μ B V Q)
    (D : I → Set X) (E : I → Set Y) (x : X) (y : Y) (i : I)
    (hd : ∀ j, x ∈ D j ↔ Q y j < P x j) (he : ∀ j, y ∈ E j ↔ Q y j < P x j) :
    (∑ j, |P x j - Q y j|) = 2 * (score P D x i - score Q E y i) := by
  have hzero : (∑ j, (P x j - Q y j)) = 0 := by
    rw [Finset.sum_sub_distrib, hp.total, hq.total, sub_self]
  rw [← add_zero (∑ j, |P x j - Q y j|), ← hzero, ← Finset.sum_add_distrib,
    score, score, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Q y j < P x j
  · simp only [residual, Set.indicator_of_mem (show x ∈ {a | a ∈ D j} from (hd j).mpr h),
      Set.indicator_of_mem (show y ∈ {a | a ∈ E j} from (he j).mpr h),
      abs_of_pos (sub_pos.mpr h)]
    ring
  · have hx := mt (hd j).mp h
    have hy := mt (he j).mp h
    simp [residual, hx, hy, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]

/-- A common exceptional set costs at most three times its probability
in expected total variation, uniformly over all finite target alphabets. -/
theorem variation_le [IsFiniteMeasure μ] (hp : Law μ A V P) (hq : Law μ B V Q)
    {g : X → Y} {h : Y → X} (hg : Measurable g) (hh : Measurable h)
    {U : Set Ω} (hu : MeasurableSet U)
    (hc : ∀ z, z ∉ U → g (A z) = B z ∧ h (B z) = A z) :
    (∫ z, ∑ j, |P (A z) j - Q (B z) j| ∂μ) / 2 ≤ 3 * μ.real U := by
  let D := fun j => {x | Q (g x) j < P x j}
  let E := fun j => {y | Q y j < P (h y) j}
  obtain ⟨idp, zp⟩ := hp.test D fun j =>
    measurableSet_lt ((hq.measurable j).comp hg) (hp.measurable j)
  obtain ⟨idq, zq⟩ := hq.test E fun j =>
    measurableSet_lt (hq.measurable j) ((hp.measurable j).comp hh)
  let err := U.indicator (fun _ => (1 : ℝ))
  have ie : Integrable err μ := (integrable_const _).indicator hu
  have ze : (∫ z, err z ∂μ) = μ.real U := by
    rw [show err = U.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator_const _ hu]
    simp
  have hi : Integrable (fun z => ∑ j, |P (A z) j - Q (B z) j|) μ :=
    integrable_finsetSum _ fun j _ => ((hp.integrable j).sub (hq.integrable j)).abs
  have hle : (∫ z, ∑ j, |P (A z) j - Q (B z) j| ∂μ) ≤
      ∫ z, 2 * (score P D (A z) (V z) - score Q E (B z) (V z)) + 6 * err z ∂μ := by
    apply integral_mono hi (((idp.sub idq).const_mul 2).add (ie.const_mul 6))
    intro z
    change (∑ j, |P (A z) j - Q (B z) j|) ≤
      2 * (score P D (A z) (V z) - score Q E (B z) (V z)) + 6 * err z
    by_cases hz : z ∈ U
    · have hm : (∑ j, |P (A z) j - Q (B z) j|) ≤ 2 := by
        calc
          _ ≤ ∑ j, (P (A z) j + Q (B z) j) := by
            apply Finset.sum_le_sum
            intro j _
            exact abs_le.mpr ⟨by linarith [hp.nonneg (A z) j], by linarith [hq.nonneg (B z) j]⟩
          _ = 2 := by rw [Finset.sum_add_distrib, hp.total, hq.total]; norm_num
      rw [show err z = 1 from Set.indicator_of_mem hz _]
      linarith [(abs_le.mp (score_bound hp D (A z) (V z))).1,
        (abs_le.mp (score_bound hq E (B z) (V z))).2]
    · obtain ⟨ha, hb⟩ := hc z hz
      rw [show err z = 0 from Set.indicator_of_notMem hz _, mul_zero, add_zero]
      exact (score_identity hp hq D E (A z) (B z) (V z)
        (fun j => by simp [D, ha]) (fun j => by simp [E, hb])).le
  have idiff : Integrable (fun z => score P D (A z) (V z) - score Q E (B z) (V z)) μ :=
    idp.sub idq
  rw [integral_add (idiff.const_mul 2) (ie.const_mul 6), integral_const_mul,
    integral_sub idp idq, zp, zq, integral_const_mul, ze] at hle
  linarith

end Conditioning

/-- Lemma 3, expected total variation. The prefix length is chosen before
the extra observation W, the alphabet I, the target V and the two laws. -/
theorem change_of_conditioning {μ : MeasureTheory.Measure Oracle} [IsFiniteMeasure μ]
    {Y Z : Oracle → Oracle} (hy : Measurable Y) (hz : Measurable Z)
    (hr : ∀ x, Equivalent (Y x) (Z x)) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ {W I : Type} [MeasurableSpace W] [Fintype I]
      (w : Oracle → W) (r : W → Fin n → Bool), Measurable r →
      (∀ x, r (w x) = prefixBits n x) →
      ∀ (V : Oracle → I) (P Q : W × Oracle → I → ℝ),
      Conditioning.Law μ (fun x => (w x, Y x)) V P →
      Conditioning.Law μ (fun x => (w x, Z x)) V Q →
      (∫ x, ∑ j, |P (w x, Y x) j - Q (w x, Z x) j| ∂μ) / 2 < ε := by
  obtain ⟨a, g, hg, eg⟩ := predict_output (μ := μ) hy hz (fun x => (hr x).2)
    (show 0 < ε / 6 by positivity)
  obtain ⟨b, h, hh, eh⟩ := predict_output (μ := μ) hz hy (fun x => (hr x).1)
    (show 0 < ε / 6 by positivity)
  let S := {x | g (prefixBits a x, Y x) ≠ Z x}
  let T := {x | h (prefixBits b x, Z x) ≠ Y x}
  have hs : MeasurableSet S :=
    (measurableSet_eq_fun (hg.comp ((measurable_prefixBits a).prodMk hy)) hz).compl
  have ht : MeasurableSet T :=
    (measurableSet_eq_fun (hh.comp ((measurable_prefixBits b).prodMk hz)) hy).compl
  refine ⟨max a b, ?_⟩
  intro W I _ _ w r mr hw V P Q hp hq
  let ra := fun u i => r u (Fin.castLE (le_max_left a b) i)
  let rb := fun u i => r u (Fin.castLE (le_max_right a b) i)
  have ma : Measurable ra := Measurable.of_eval fun i => (measurable_pi_apply _).comp mr
  have mb : Measurable rb := Measurable.of_eval fun i => (measurable_pi_apply _).comp mr
  have ga : Measurable (fun p : W × Oracle => (p.1, g (ra p.1, p.2))) :=
    measurable_fst.prodMk (hg.comp ((ma.comp measurable_fst).prodMk measurable_snd))
  have gb : Measurable (fun p : W × Oracle => (p.1, h (rb p.1, p.2))) :=
    measurable_fst.prodMk (hh.comp ((mb.comp measurable_fst).prodMk measurable_snd))
  refine lt_of_le_of_lt (Conditioning.variation_le hp hq ga gb (hs.union ht) ?_) ?_
  · intro x hx
    have ha : ra (w x) = prefixBits a x := by unfold ra; rw [hw]; rfl
    have hb : rb (w x) = prefixBits b x := by unfold rb; rw [hw]; rfl
    have hxg : g (prefixBits a x, Y x) = Z x := by
      by_contra hn
      exact hx (Or.inl hn)
    have hxh : h (prefixBits b x, Z x) = Y x := by
      by_contra hn
      exact hx (Or.inr hn)
    simp [ha, hb, hxg, hxh]
  · have hst := measureReal_union_le (μ := μ) S T
    change μ.real S < ε / 6 at eg
    change μ.real T < ε / 6 at eh
    linarith

end Martin.RandomSlice
