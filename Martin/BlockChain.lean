module

public import Martin.Escape
public import Martin.Projection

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
  have ma : Measurable A := measurable_observation hy r
  have mb : Measurable B := measurable_observation hy m
  have hab : MeasurableSpace.comap A inferInstance ≤ MeasurableSpace.comap B inferInstance := by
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
    convert h using 1
    funext x
    simp [F, Set.indicator]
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


open Blocks

def split (m n : ℕ) : Word (m + n) ≃ Word m × Word n where
  toFun w := (fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd m i))
  invFun x := Fin.append x.1 x.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv x := by ext <;> simp

/-- Fair extension of a distribution by a fresh independent suffix. -/
noncomputable def liftLaw (n : ℕ) (P : Word m → ℝ) (w : Word (m + n)) :=
  P (split m n w).1 / 2 ^ n

theorem lift_total (n : ℕ) {P : Word m → ℝ} (hp : ∑ i, P i = 1) :
    ∑ w, liftLaw n P w = 1 := by
  have h := Equiv.sum_comp (split m n) (fun x => P x.1 / (2 : ℝ) ^ n)
  unfold liftLaw
  rw [h, Fintype.sum_prod_type]
  have he (i) : (∑ _j : Word n, P i / 2 ^ n) = P i := by
    simp [Word]
    field_simp
  simp only [he, hp]

noncomputable def distSq {I : Type} [Fintype I] (P Q : I → ℝ) :=
  ∑ i, (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2

private theorem root_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

private theorem dist_bound {I : Type} [Fintype I] {P Q : I → ℝ}
    (np : ∀ i, 0 ≤ P i) (nq : ∀ i, 0 ≤ Q i)
    (hp : ∑ i, P i = 1) (hq : ∑ i, Q i = 1) {η : ℝ} (he : 0 < η) :
    distSq P Q ≤ 2 * η + 2 * (∑ i, if (1 + η) * Q i < P i then P i else 0) := by
  have h (i) : (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2 ≤
      Q i - P i + 2 * η * Q i + 2 * (if (1 + η) * Q i < P i then P i else 0) := by
    apply le_trans (root_le (np i) (nq i))
    have ht := mul_nonneg he.le (nq i)
    split <;> rw [abs_le] <;> constructor <;> linarith [np i, nq i]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp, hq]
  simp

/-- If the next p bits seldom have large gain, every earlier
observation gives nearly the same square-root vector at p and 2p
after uniform extension. -/
theorem extension_bound (hy : Measurable Y) (hr : r ≤ m) {η : ℝ} (he : 0 < η)
    (h : fairCoin.real {z | (1 + η) / 2 ^ m < actual Y m z} < η) :
    (∫ z, distSq (blockLaw Y r (m + m) (observation Y r z))
      (liftLaw m (blockLaw Y r m (observation Y r z))) ∂fairCoin) < 4 * η := by
  let A := observation Y r
  let P := blockLaw Y r (m + m)
  let Q := fun x => liftLaw m (blockLaw Y r m x)
  let D := fun i => {x | (1 + η) * Q x i < P x i}
  have hp := blockLaw_spec hy r (m + m)
  have hq := blockLaw_spec hy r m
  have md (i) : MeasurableSet (D i) := measurableSet_lt
    (measurable_const.mul ((hq.measurable (split m m i).1).div_const _)) (hp.measurable i)
  obtain ⟨hi, ht⟩ := Escape.test_mean hp D md
  let F := fun z => ∑ i, (D i).indicator (fun _ => P (A z) i) (A z)
  let E := {z | A z ∈ D (prefixBits (m + m) z)}
  have hE : fairCoin.real E < η := by
    let B := {z | (1 + η) / 2 ^ m < actual Y m z}
    have heq : E ∩ B =ᵐ[fairCoin] E := by
      filter_upwards [factor hy hr (Nat.le_add_right m m)] with z hz
      refine ⟨fun h' => h'.1, fun h' => ⟨h', ?_⟩⟩
      change (1 + η) * Q (A z) (prefixBits (m + m) z) < P (A z) (prefixBits (m + m) z) at h'
      unfold P A at h'
      rw [hz] at h'
      change (1 + η) * (blockLaw Y r m (A z) (prefixBits m z) / 2 ^ m) <
        blockLaw Y r m (A z) (prefixBits m z) * actual Y m z at h'
      change (1 + η) / 2 ^ m < actual Y m z
      by_contra! hn
      exact h'.not_ge ((mul_le_mul_of_nonneg_left hn (hq.nonneg (A z) (prefixBits m z))).trans_eq
        (by ring))
    exact (measureReal_congr heq).symm.trans_lt
      ((measureReal_mono Set.inter_subset_right).trans_lt h)
  have hf : Integrable F fairCoin := hi
  have hF : (∫ z, F z ∂fairCoin) < η := ht.trans_lt hE
  refine lt_of_le_of_lt (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun i _ => sq_nonneg _)
    ((integrable_const (2 * η)).add (hf.const_mul 2)) ?_) ?_
  · filter_upwards with z
    change distSq (P (A z)) (Q (A z)) ≤ 2 * η + 2 * F z
    have nq (i) : 0 ≤ Q (A z) i := div_nonneg (hq.nonneg _ _) (by positivity)
    simpa only [F, D, Set.indicator, Set.mem_ofPred_eq] using
      dist_bound (hp.nonneg (A z)) nq (hp.total _) (lift_total m (hq.total _)) he
  · change (∫ z, 2 * η + 2 * F z ∂fairCoin) < 4 * η
    rw [integral_add (integrable_const _) (hf.const_mul 2), integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul]
    linarith

/-- The upper endpoint of a dyadic block can be doubled at vanishing
cost in the zero-gain regime, uniformly over the lower endpoint. -/
theorem flat_extension (hy : Measurable Y) {d : ℕ → ℝ} (ho : Ordinary Y d)
    (hd : Filter.Tendsto d Filter.atTop (nhds 0)) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ j ≥ N, ∀ r ≤ (2 : ℕ) ^ j,
      let p := (2 : ℕ) ^ j
      (∫ z, distSq (blockLaw Y r (p + p) (observation Y r z))
        (liftLaw p (blockLaw Y r p (observation Y r z))) ∂fairCoin) < ε := by
  let η := ε / 4
  have hη : 0 < η := by unfold η; positivity
  let δ := Real.log (1 + η) / Real.log 2 / 2
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := half_pos (div_pos (Real.log_pos (by linarith)) h₂)
  obtain ⟨n, hn⟩ := ho η δ hη hδ
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hd δ hδ
  refine ⟨max n k, fun j hj r hr => ?_⟩
  have hj' := hk j (le_of_max_le_right hj)
  rw [Real.dist_eq, sub_zero] at hj'
  have hlow : d j < δ := (le_abs_self _).trans_lt hj'
  refine lt_of_lt_of_eq (extension_bound hy hr hη ?_) (by unfold η; ring)
  refine lt_of_le_of_lt (measureReal_mono ?_) (hn j (le_of_max_le_left hj))
  intro z hz
  let v := actual Y (2 ^ j) z
  change (1 + η) / (2 : ℝ) ^ ((2 : ℕ) ^ j) < v at hz
  have h := Real.log_lt_log (by positivity) hz
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  change δ ≤ |bits (2 ^ j) v - d j|
  apply le_trans _ (le_abs_self _)
  unfold bits
  have hl : δ + d j < Real.log (1 + η) / Real.log 2 := by unfold δ at *; linarith
  have hd' := (lt_div_iff₀ h₂).mp hl
  have hq : δ + d j - 2 ^ j ≤ Real.log v / Real.log 2 :=
    (le_div_iff₀ h₂).mpr (by linarith)
  linarith


/-- Summing a bounded observable over the conditional law of a finite word. -/
theorem average (hy : Measurable Y) (r m : ℕ) (f : Word m × Oracle → ℝ)
    (hf : Measurable f) (hi : Integrable (fun z => f (observation Y m z)) fairCoin) :
    (∫ z, ∑ u, blockLaw Y r m (observation Y r z) u * f (u, Y z) ∂fairCoin) =
      ∫ z, f (observation Y m z) ∂fairCoin := by
  classical
  let A := observation Y r
  let U := prefixBits m
  let F := fun x : (Word r × Oracle) × Word m => f (x.2, x.1.2)
  have ma : Measurable A := measurable_observation hy r
  have mf : Measurable F := hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h := condExp_prod_ae_eq_integral_condDistrib (f := F) ma
    (measurable_prefixBits m).aemeasurable mf.stronglyMeasurable hi
  refine Eq.trans ?_ ((integral_congr_ae h).symm.trans (integral_condExp ma.comap_le))
  apply integral_congr_ae
  filter_upwards with z
  let μ := condDistrib U A fairCoin (A z)
  let g := fun u : Word m => ({u} : Set (Word m)).indicator (fun _ => f (u, Y z))
  have hg (u) : Integrable (g u) μ :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have he : (fun i => F (A z, i)) = fun i => ∑ u, g u i := by
    funext i
    simp [g, F, A, observation]
  rw [he, integral_finsetSum _ (fun u _ => hg u)]
  apply Finset.sum_congr rfl
  intro u _
  unfold g
  rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]
  rfl

open Escape

/-- The partial transform in the last n bits, with the first m bits held fixed. -/
noncomputable def partialCoeff (P : Word (m + n) → ℝ) (u : Word m) (χ : Word n → ℝ) :=
  coeff (fun v => P (Fin.append u v)) χ

private theorem partial_factor (hy : Measurable Y) (hr : r ≤ m) (χ : Word n → ℝ) :
    ∀ᵐ z ∂fairCoin, ∀ u : Word m,
      partialCoeff (blockLaw Y r (m + n) (observation Y r z)) u χ ^ 2 =
        blockLaw Y r m (observation Y r z) u *
          partialCoeff (blockLaw Y m (m + n) (u, Y z)) u χ ^ 2 := by
  filter_upwards [factor hy hr (Nat.le_add_right m n)] with z hz
  intro u
  have hu := (blockLaw_spec hy r m).nonneg (observation Y r z) u
  have e : partialCoeff (blockLaw Y r (m + n) (observation Y r z)) u χ =
      Real.sqrt (blockLaw Y r m (observation Y r z) u) *
        partialCoeff (blockLaw Y m (m + n) (u, Y z)) u χ := by
    unfold partialCoeff coeff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hc : cut (Nat.le_add_right m n) (Fin.append u v) = u :=
      funext fun i => Fin.append_left u v i
    dsimp only
    rw [hz, hc, mul_div_assoc, Real.sqrt_mul hu, mul_assoc]
  rw [e, mul_pow, Real.sq_sqrt hu]

private theorem partial_measurable (hy : Measurable Y) (m : ℕ) (χ : Word n → ℝ) :
    Measurable (fun x : Word m × Oracle =>
      partialCoeff (blockLaw Y m (m + n) x) x.1 χ ^ 2) := by
  apply measurable_from_prod_countable_right
  intro u
  unfold partialCoeff coeff
  apply Measurable.pow_const
  apply Finset.measurable_sum
  intro v _
  have h : Measurable (fun y : Oracle => blockLaw Y m (m + n) (u, y) (Fin.append u v)) :=
    ((blockLaw_spec hy m (m + n)).measurable (Fin.append u v)).comp
    (measurable_const.prodMk measurable_id)
  exact (h.div_const _).sqrt.mul_const _

private theorem partial_bound (hy : Measurable Y) (x : Word m × Oracle)
    (χ : Word n → ℝ) (hs : ∀ v, χ v ^ 2 = 1) :
    partialCoeff (blockLaw Y m (m + n) x) x.1 χ ^ 2 ≤ 1 := by
  classical
  let P := blockLaw Y m (m + n) x
  let f := fun v : Word n => Fin.append x.1 v
  have hp := blockLaw_spec hy m (m + n)
  have inj : Function.Injective f := by
    intro v w h
    funext i
    simpa [f] using congrFun h (Fin.natAdd m i)
  have hsum : (∑ v, P (f v)) ≤ 1 := by
    rw [← Finset.sum_image inj.injOn]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hp.nonneg x i)).trans_eq (hp.total x)
  have h : (∑ _ : Word n, 1 / (2 : ℝ) ^ n) = 1 := by simp [Word]
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun v => Real.sqrt (P (f v) / 2 ^ n) * χ v)
    (f := fun v => P (f v)) (g := fun _ => 1 / (2 : ℝ) ^ n)
    (fun _ _ => hp.nonneg _ _) (fun _ _ => by positivity) ?_).trans ?_
  · intro i _
    rw [mul_pow, hs, mul_one, Real.sq_sqrt (div_nonneg (hp.nonneg _ _) (by positivity))]
    exact le_of_eq (by unfold P f; ring)
  · rwa [h, mul_one]

/-- Conditioning on the first m bits preserves the expected sum of
squared partial coefficients. The sum on the left includes the actual
conditional weights through the square roots of the longer word masses. -/
theorem delete_prefix (hy : Measurable Y) (hr : r ≤ m) (χ : Word n → ℝ)
    (hs : ∀ v, χ v ^ 2 = 1) :
    (∫ z, ∑ u : Word m, partialCoeff (blockLaw Y r (m + n) (observation Y r z)) u χ ^ 2
      ∂fairCoin) =
    ∫ z, partialCoeff (blockLaw Y m (m + n) (observation Y m z)) (prefixBits m z) χ ^ 2
      ∂fairCoin := by
  let f := fun x : Word m × Oracle => partialCoeff (blockLaw Y m (m + n) x) x.1 χ ^ 2
  have hf : Measurable f := partial_measurable hy m χ
  have hi : Integrable (fun z => f (observation Y m z)) fairCoin := by
    apply Integrable.of_bound (hf.comp (measurable_observation hy m)).aestronglyMeasurable 1
    filter_upwards with z
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact partial_bound hy _ χ hs
  refine Eq.trans ?_ (average hy r m f hf hi)
  apply integral_congr_ae
  filter_upwards [partial_factor hy hr χ] with z hz
  exact Finset.sum_congr rfl (fun u _ => hz u)

end Martin.RandomSlice.Chain
