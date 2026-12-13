module

public import Martin.Conditioning
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional laws of finite words

We condition on the output together with a short prefix, and use a longer
prefix as target. Including the known bits in the target makes a permutation
of the longer prefix an ordinary relabelling of the finite alphabet.
-/

@[expose] public section

namespace Martin.RandomSlice

open MeasureTheory ProbabilityTheory Martin.Computability Martin.Measure
open scoped ENNReal

namespace Conditioning

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype I]
  {μ : MeasureTheory.Measure Ω} [IsFiniteMeasure μ] {A : Ω → X} {V : Ω → I}

section Distribution

variable [MeasurableSpace I] [StandardBorelSpace I] [Nonempty I]

/-- The singleton masses of the regular conditional distribution. -/
noncomputable def mass (μ : MeasureTheory.Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → X) (V : Ω → I) (x : X) (j : I) : ℝ :=
  (condDistrib V A μ x).real {j}

theorem law_mass (ha : Measurable A) (hv : Measurable V) :
    Law μ A V (mass μ A V) where
  measurable j := (Kernel.measurable_coe _ (measurableSet_singleton j)).ennreal_toReal
  nonneg _ _ := measureReal_nonneg
  total x := by
    unfold mass
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  integrable j := integrable_toReal_condDistrib ha.aemeasurable (measurableSet_singleton j)
  observation := ha
  outcomes j := hv (measurableSet_singleton j)
  conditional j S hs := by
    have hj := measurableSet_singleton j
    simp only [mass, measureReal_def]
    have hm : Measurable (fun z => condDistrib V A μ (A z) {j}) :=
      (Kernel.measurable_coe _ hj).comp ha
    rw [integral_toReal hm.aemeasurable
      (Filter.Eventually.of_forall fun z => measure_lt_top (condDistrib V A μ (A z)) _),
      setLIntegral_preimage_condDistrib ha hv.aemeasurable hj hs]
    rfl

end Distribution

variable {P : X → I → ℝ}

/-- No zero mass is observed, even though other outcomes can have zero mass. -/
theorem Law.realized_pos (hp : Law μ A V P) : ∀ᵐ z ∂μ, 0 < P (A z) (V z) := by
  have one (j : I) : ∀ᵐ z ∂μ, V z = j → 0 < P (A z) j := by
    let S := {x | P x j = 0}
    have hs : MeasurableSet S := measurableSet_eq_fun (hp.measurable j) measurable_const
    have hnull : μ ((A ⁻¹' S) ∩ {z | V z = j}) = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      rw [← hp.conditional j S hs]
      have he : (fun z => P (A z) j) =ᵐ[μ.restrict (A ⁻¹' S)] fun _ => (0 : ℝ) :=
        (ae_restrict_mem (hp.observation hs)).mono fun _ hz => hz
      rw [integral_congr_ae he, integral_zero]
    rw [ae_iff]
    apply measure_mono_null _ hnull
    intro z hz
    have hn := not_imp.mp hz
    exact ⟨le_antisymm (le_of_not_gt hn.2) (hp.nonneg _ _), hn.1⟩
  filter_upwards [ae_all_iff.mpr one] with z hz
  exact hz (V z) rfl

end Conditioning

open Conditioning

abbrev Word (n : ℕ) := Fin n → Bool

def observation (Y : Oracle → Oracle) (p : ℕ) (z : Oracle) : Word p × Oracle :=
  (prefixBits p z, Y z)

theorem measurable_observation {Y : Oracle → Oracle} (hy : Measurable Y) (p : ℕ) :
    Measurable (observation Y p) :=
  (measurable_prefixBits p).prodMk hy

noncomputable def blockLaw (Y : Oracle → Oracle) (p m : ℕ) :=
  mass fairCoin (observation Y p) (prefixBits m)

theorem blockLaw_spec {Y : Oracle → Oracle} (hy : Measurable Y) (p m : ℕ) :
    Law fairCoin (observation Y p) (prefixBits m) (blockLaw Y p m) :=
  law_mass (measurable_observation hy p) (measurable_prefixBits m)

/-- Realized likelihood gain in bits, with the dyadic case given by m = 2p. -/
noncomputable def blockGain (Y : Oracle → Oracle) (p m : ℕ) (z : Oracle) : ℝ :=
  (m - p : ℕ) + Real.log (blockLaw Y p m (observation Y p z) (prefixBits m z)) / Real.log 2

theorem blockMass_pos {Y : Oracle → Oracle} (hy : Measurable Y) (p m : ℕ) :
    ∀ᵐ z ∂fairCoin, 0 < blockLaw Y p m (observation Y p z) (prefixBits m z) :=
  (blockLaw_spec hy p m).realized_pos

/-- Pull a law back through a measure-preserving transformation and
relabel both the observations and the outcomes. -/
theorem Conditioning.Law.pullback {Ω X I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Fintype I] {μ : MeasureTheory.Measure Ω} [IsFiniteMeasure μ]
    {A B : Ω → X} {V : Ω → I} {P : X → I → ℝ}
    (hp : Law μ A V P) {T : Ω → Ω} (ht : MeasurePreserving T μ μ)
    (e : X ≃ X) (he : Measurable e) (hi : Measurable e.symm)
    (d : I ≃ I) (hb : Measurable B) (ha : ∀ z, e (B z) = A (T z))
    (hv : ∀ z, d (V z) = V (T z)) :
    Law μ B V (fun x j => P (e x) (d j)) where
  measurable j := (hp.measurable (d j)).comp he
  nonneg _ _ := hp.nonneg _ _
  total x := (Equiv.sum_comp d (P (e x))).trans (hp.total _)
  integrable j := by
    simp_rw [ha]
    exact ht.integrable_comp_of_integrable (hp.integrable (d j))
  observation := hb
  outcomes := hp.outcomes
  conditional j S hs := by
    let R := e.symm ⁻¹' S
    have hr : MeasurableSet R := hi hs
    have ha' : B ⁻¹' S = T ⁻¹' (A ⁻¹' R) := by
      ext z
      simp [R, ← ha z]
    have hv' : {z | V z = j} = T ⁻¹' {z | V z = d j} := by
      ext z
      simp [← hv z]
    have hm := (hp.measurable (d j)).comp hp.observation
    have hmap := setIntegral_map (μ := μ) (g := T) (f := fun z => P (A z) (d j))
      (hp.observation hr) hm.aestronglyMeasurable ht.measurable.aemeasurable
    rw [ht.map_eq] at hmap
    simp_rw [ha]
    rw [ha', hv', ← hmap, hp.conditional (d j) R hr, ← Set.preimage_inter,
      measureReal_def, measureReal_def, ht.measure_preimage
        ((hp.observation hr).inter (hp.outcomes (d j))).nullMeasurableSet]

/-- T acts by a permutation on the first n bits. -/
def PermutesPrefix (T : Oracle → Oracle) (n : ℕ) : Prop :=
  ∃ e : Word n ≃ Word n, ∀ z, e (prefixBits n z) = prefixBits n (T z)

/-- Near invariance in probability of a block gain. The same cutoff
works for every pair of prefix lengths permuted by the fixed map. -/
theorem blockGain_invariance {Y T : Oracle → Oracle} (hy : Measurable Y)
    (ht : MeasurePreserving T fairCoin fairCoin)
    (hr : ∀ z, Equivalent (Y z) (Y (T z))) {ε τ : ℝ} (he : 0 < ε) (hτ : 0 < τ) :
    ∃ n, ∀ p ≥ n, ∀ m, PermutesPrefix T p → PermutesPrefix T m →
      fairCoin.real {z | τ ≤ |blockGain Y p m z - blockGain Y p m (T z)|} < ε := by
  obtain ⟨n, hn⟩ := change_of_conditioning_log (μ := fairCoin) hy
    (hy.comp ht.measurable) hr he hτ
  refine ⟨n, ?_⟩
  rintro p hnp m ⟨a, ha⟩ ⟨d, hd⟩
  let e := Equiv.prodCongr a (Equiv.refl Oracle)
  have hem : Measurable e :=
    ((measurable_of_finite a).comp measurable_fst).prodMk measurable_snd
  have hei : Measurable e.symm :=
    ((measurable_of_finite a.symm).comp measurable_fst).prodMk measurable_snd
  have hobs (z) : e (observation (Y ∘ T) p z) = observation Y p (T z) :=
    Prod.ext (ha z) rfl
  have hp := blockLaw_spec hy p m
  have hq := hp.pullback ht e hem hei d (measurable_observation (hy.comp ht.measurable) p)
    hobs hd
  let r := fun w : Word p => fun i : Fin n => w (Fin.castLE hnp i)
  have h := hn (prefixBits p) r (measurable_of_finite r) (fun _ => rfl)
    (prefixBits m) _ _ hp hq
  refine lt_of_le_of_lt (measureReal_mono ?_) h
  intro z hz
  change τ ≤ |Real.log (blockLaw Y p m (observation Y p z) (prefixBits m z)) / Real.log 2 -
    Real.log (blockLaw Y p m (e (observation (Y ∘ T) p z)) (d (prefixBits m z))) / Real.log 2|
  rw [hobs, hd]
  simpa only [Set.mem_setOf_eq, blockGain, add_sub_add_left_eq_sub] using hz

end Martin.RandomSlice
