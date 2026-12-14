module

public import Martin.Conditioning
public import Mathlib.Data.Fin.Tuple.Basic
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
    {A B : Ω → X} {V U : Ω → I} {P : X → I → ℝ}
    (hp : Law μ A V P) {T : Ω → Ω} (ht : MeasurePreserving T μ μ)
    (e : X ≃ X) (he : Measurable e) (hi : Measurable e.symm)
    (d : I ≃ I) (hb : Measurable B) (ha : ∀ z, e (B z) = A (T z))
    (hv : ∀ z, d (U z) = V (T z)) :
    Law μ B U (fun x j => P (e x) (d j)) where
  measurable j := (hp.measurable (d j)).comp he
  nonneg _ _ := hp.nonneg _ _
  total x := (Equiv.sum_comp d (P (e x))).trans (hp.total _)
  integrable j := by
    simp_rw [ha]
    exact ht.integrable_comp_of_integrable (hp.integrable (d j))
  observation := hb
  outcomes j := by
    have hv' : {z | U z = j} = T ⁻¹' {z | V z = d j} := by
      ext z
      simp [← hv z]
    rw [hv']
    exact ht.measurable (hp.outcomes _)
  conditional j S hs := by
    let R := e.symm ⁻¹' S
    have hr : MeasurableSet R := hi hs
    have ha' : B ⁻¹' S = T ⁻¹' (A ⁻¹' R) := by
      ext z
      simp [R, ← ha z]
    have hv' : {z | U z = j} = T ⁻¹' {z | V z = d j} := by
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
  have hq := hp.pullback (U := prefixBits m) ht e hem hei d
    (measurable_observation (hy.comp ht.measurable) p)
    hobs hd
  let r := fun w : Word p => fun i : Fin n => w (Fin.castLE hnp i)
  have h := hn (prefixBits p) r (measurable_of_finite r) (fun _ => rfl)
    (prefixBits m) _ _ hp hq
  refine lt_of_le_of_lt (measureReal_mono ?_) h
  intro z hz
  change τ ≤ |Real.log (blockLaw Y p m (observation Y p z) (prefixBits m z)) / Real.log 2 -
    Real.log (blockLaw Y p m (e (observation (Y ∘ T) p z)) (d (prefixBits m z))) / Real.log 2|
  rw [hobs, hd]
  simpa only [Set.mem_ofPred_eq, blockGain, add_sub_add_left_eq_sub] using hz

theorem measurable_blockGain {Y : Oracle → Oracle} (hy : Measurable Y) (p m : ℕ) :
    Measurable (blockGain Y p m) := by
  have hm : Measurable (fun a : Word m × (Word p × Oracle) => blockLaw Y p m a.2 a.1) :=
    measurable_from_prod_countable_right (blockLaw_spec hy p m).measurable
  have h := hm.comp ((measurable_prefixBits m).prodMk (measurable_observation hy p))
  exact measurable_const.add (h.log.div_const _)

theorem blockGain_le {Y : Oracle → Oracle} (hy : Measurable Y) (p m : ℕ) (z : Oracle) :
    blockGain Y p m z ≤ (m - p : ℕ) := by
  have hp := blockLaw_spec hy p m
  let x := observation Y p z
  let j := prefixBits m z
  have hu : blockLaw Y p m x j ≤ 1 := by
    rw [← hp.total x]
    exact Finset.single_le_sum (fun i _ => hp.nonneg x i) (Finset.mem_univ j)
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (hp.nonneg x j) hu) (Real.log_nonneg (by norm_num)))

/-- A fixed extension v can occur with conditional mass at most t
on a set of probability at most t, summing over the known prefixes. -/
private theorem extension_bound {Y : Oracle → Oracle} (hy : Measurable Y)
    (p q : ℕ) (v : Word q) {t : ℝ} (ht : 0 ≤ t) :
    fairCoin.real {z | prefixBits (p + q) z = Fin.append (prefixBits p z) v ∧
      blockLaw Y p (p + q) (observation Y p z) (prefixBits (p + q) z) ≤ t} ≤ t := by
  let A := observation Y p
  let V := prefixBits (p + q)
  let P := blockLaw Y p (p + q)
  have hp : Law fairCoin A V P := blockLaw_spec hy p (p + q)
  let S := fun u : Word p => {x : Word p × Oracle | x.1 = u ∧ P x (Fin.append u v) ≤ t}
  let B := fun u : Word p => A ⁻¹' (S u) ∩ {z | V z = Fin.append u v}
  have bound (u : Word p) :
      fairCoin.real (B u) ≤ fairCoin.real (prefixBits p ⁻¹' {u}) * t := by
    have hs : MeasurableSet (S u) :=
      (measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_le (hp.measurable _) measurable_const)
    have hsub : A ⁻¹' (S u) ⊆ prefixBits p ⁻¹' {u} := fun _ hx => hx.1
    unfold B
    rw [← hp.conditional _ _ hs]
    calc
      _ ≤ ∫ _ in A ⁻¹' (S u), t ∂fairCoin :=
        setIntegral_mono_on (hp.integrable _).integrableOn (integrable_const _).integrableOn
          (hp.observation hs) (fun _ hx => hx.2)
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (measureReal_mono hsub) ht
  have hsub : {z | V z = Fin.append (prefixBits p z) v ∧ P (A z) (V z) ≤ t} ⊆ ⋃ u, B u := by
    rintro z ⟨h, hz⟩
    rw [h] at hz
    exact Set.mem_iUnion.mpr ⟨prefixBits p z, ⟨rfl, hz⟩, h⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  refine (Finset.sum_le_sum (fun u _ => bound u)).trans ?_
  rw [← Finset.sum_mul, sum_measureReal_preimage_singleton Finset.univ
    (fun u _ => measurable_prefixBits p (measurableSet_singleton u))]
  simp

/-- Only the q unknown coordinates contribute to the cardinality factor. -/
theorem blockMass_small {Y : Oracle → Oracle} (hy : Measurable Y)
    (p q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    fairCoin.real {z | blockLaw Y p (p + q) (observation Y p z) (prefixBits (p + q) z) ≤ t}
      ≤ 2 ^ q * t := by
  let B := fun v : Word q => {z | prefixBits (p + q) z = Fin.append (prefixBits p z) v ∧
    blockLaw Y p (p + q) (observation Y p z) (prefixBits (p + q) z) ≤ t}
  have hsub : {z | blockLaw Y p (p + q) (observation Y p z) (prefixBits (p + q) z) ≤ t}
      ⊆ ⋃ v, B v := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨fun i => prefixBits (p + q) z (Fin.natAdd p i), ?_, hz⟩
    exact (Fin.append_castAdd_natAdd (m := p) (n := q) (f := prefixBits (p + q) z)).symm
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  refine (Finset.sum_le_sum (fun v _ => extension_bound hy p q v ht)).trans ?_
  simp [Word]

/-- The lower tail estimate used to locate a concentration centre. -/
theorem blockGain_lower_tail {Y : Oracle → Oracle} (hy : Measurable Y)
    (p q : ℕ) (t : ℝ) :
    fairCoin.real {z | blockGain Y p (p + q) z ≤ -t} ≤ Real.exp (-t * Real.log 2) := by
  let a := Real.exp (-t * Real.log 2) / 2 ^ q
  have ha : 0 < a := by unfold a; positivity
  have h := blockMass_small hy p q ha.le
  have he : (2 : ℝ) ^ q * a = Real.exp (-t * Real.log 2) := by
    unfold a
    field_simp
  rw [he] at h
  refine le_trans (measureReal_mono ?_) h
  intro z hz
  let b := blockLaw Y p (p + q) (observation Y p z) (prefixBits (p + q) z)
  change b ≤ a
  by_cases hb : 0 < b
  · change (↑(p + q - p : ℕ) : ℝ) + Real.log b / Real.log 2 ≤ -t at hz
    rw [Nat.add_sub_cancel_left, ← le_sub_iff_add_le',
      div_le_iff₀ (Real.log_pos (by norm_num))] at hz
    unfold a
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ q),
      ← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul hb.ne' (by positivity), Real.log_pow, Real.log_exp]
    linarith
  · exact (le_of_not_gt hb).trans ha.le

/-- Centre and clip a gain before using a spectral gap. -/
def clip (c x : ℝ) : ℝ := max (-1) (min 1 (x - c))

private theorem clip_bounds (c x y : ℝ) :
    |clip c x - clip c y| ≤ |x - y| ∧ |clip c x - clip c y| ≤ 2 := by
  unfold clip
  rw [abs_le, abs_le]
  have h₁ := le_abs_self (x - y)
  have h₂ := neg_le_abs (x - y)
  simp only [max_def, min_def]
  grind

/-- Clipping is uniform in the centre, which can therefore be chosen
after the length of the block. -/
private theorem clip_integral_le {F G : Oracle → ℝ} (hf : Measurable F) (hg : Measurable G)
    (c τ : ℝ) :
    (∫ z, (clip c (F z) - clip c (G z)) ^ 2 ∂fairCoin) ≤
      τ ^ 2 + 4 * fairCoin.real {z | τ ≤ |F z - G z|} := by
  let S := {z | τ ≤ |F z - G z|}
  have hs : MeasurableSet S := measurableSet_le measurable_const (hf.sub hg).abs
  let f := fun z => (clip c (F z) - clip c (G z)) ^ 2
  have hm : Measurable f := by unfold f clip; fun_prop
  have hb (z) : f z ≤ 4 := by
    unfold f
    nlinarith [abs_le.mp (clip_bounds c (F z) (G z)).2]
  have hi : Integrable f fairCoin := by
    apply (integrable_const (μ := fairCoin) (4 : ℝ)).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f z from sq_nonneg _)]
      exact hb z
  have hj : Integrable (S.indicator (fun _ => (4 : ℝ))) fairCoin :=
    (integrable_const _).indicator hs
  calc
    _ ≤ ∫ z, τ ^ 2 + S.indicator (fun _ => (4 : ℝ)) z ∂fairCoin := by
      apply integral_mono hi ((integrable_const _).add hj)
      intro z
      change f z ≤ τ ^ 2 + S.indicator (fun _ => (4 : ℝ)) z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        linarith [hb z, sq_nonneg τ]
      rw [Set.indicator_of_notMem hz, add_zero]
      have h := (clip_bounds c (F z) (G z)).1.trans (le_of_not_ge (show ¬ τ ≤ |F z - G z| from hz))
      unfold f
      nlinarith [abs_le.mp h]
    _ = _ := by
      rw [integral_add (integrable_const _) hj, integral_const, integral_indicator_const _ hs]
      simp [S, mul_comm]

/-- The squared displacement estimate for any fixed finite family of
prefix permutations preserving the input degree over the base. -/
theorem slice_clipped_displacement {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) (b : Oracle) {ι : Type} [Finite ι]
    (T : ι → Oracle → Oracle) (ht : ∀ i, MeasurePreserving (T i) fairCoin fairCoin)
    (hr : ∀ i z, Equivalent (join b z) (join b (T i z)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ p ≥ n, ∀ m i, PermutesPrefix (T i) p → PermutesPrefix (T i) m →
      ∀ c : ℝ, let H := blockGain (fun z => f (join b z)) p m;
        (∫ z, (clip c (H z) - clip c (H (T i z))) ^ 2 ∂fairCoin) < ε := by
  let := Fintype.ofFinite ι
  let Y := fun z => f (join b z)
  have hy : Measurable Y := hf.comp (measurable_join measurable_const measurable_id)
  let τ := Real.sqrt (ε / 2)
  have hτ : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hsq : τ ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
  choose N hN using fun i => blockGain_invariance hy (ht i) (fun z => hi (hr i z))
    (show 0 < ε / 8 by positivity) hτ
  refine ⟨Finset.univ.sup N, ?_⟩
  intro p hp m i h₁ h₂ c
  have hx := hN i p ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hp) m h₁ h₂
  have hm := measurable_blockGain hy p m
  refine lt_of_le_of_lt (clip_integral_le hm (hm.comp (ht i).measurable) c τ) ?_
  simp only [Function.comp_def]
  linarith

end Martin.RandomSlice
