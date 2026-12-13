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
    rw [integral_toReal ((Kernel.measurable_coe (condDistrib V A μ) hj).comp ha).aemeasurable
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

end Martin.RandomSlice
