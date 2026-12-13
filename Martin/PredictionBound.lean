module

public import Martin.ExpansionAction

/-!
# The counting estimate for Proposition 7

A list of possible three-block words depends on the observation at p.
For each fixed word, condition at 2p and then at p. This gives a bound
by the product of the two mass cutoffs times the expected list size.
-/

@[expose] public section

namespace Martin.RandomSlice.Prediction

open Martin.Computability Martin.Measure MeasureTheory Conditioning Blocks
open Expansion Expansion.Search Expansion.Action

variable {Y : Oracle → Oracle} {p : ℕ}

/-- The probability of guessing one extension of small conditional mass,
restricted to a measurable event in the observation space. -/
private theorem extension (hy : Measurable Y) (v : Word p)
    (D : Set (Word p × Oracle)) (hd : MeasurableSet D) {r : ℝ} (hr : 0 ≤ r) :
    fairCoin.real {z | observation Y p z ∈ D ∧ (block p z).1 = v ∧ actual Y p z ≤ r} ≤
      fairCoin.real (observation Y p ⁻¹' D) * r := by
  let A := observation Y p
  let V := prefixBits (p + p)
  let P := blockLaw Y p (p + p)
  have hp : Law fairCoin A V P := blockLaw_spec hy p (p + p)
  let S := fun u : Word p => D ∩ {x | x.1 = u ∧ P x (Fin.append u v) ≤ r}
  let B := fun u : Word p => A ⁻¹' S u ∩ {z | V z = Fin.append u v}
  let T := A ⁻¹' D
  have bound (u : Word p) :
      fairCoin.real (B u) ≤ fairCoin.real (T ∩ prefixBits p ⁻¹' {u}) * r := by
    have hs : MeasurableSet (S u) := hd.inter
      ((measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_le (hp.measurable _) measurable_const))
    have hsub : A ⁻¹' S u ⊆ T ∩ prefixBits p ⁻¹' {u} := fun _ hx => ⟨hx.1, hx.2.1⟩
    unfold B
    rw [← hp.conditional _ _ hs]
    calc
      _ ≤ ∫ _ in A ⁻¹' S u, r ∂fairCoin :=
        setIntegral_mono_on (hp.integrable _).integrableOn (integrable_const _).integrableOn
          (hp.observation hs) (fun _ hx => hx.2.2)
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (measureReal_mono hsub) hr
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le B).trans ?_)
  · rintro z ⟨hz, hv, hm⟩
    have hw : V z = Fin.append (prefixBits p z) v := by
      rw [← hv]
      exact (Fin.append_castAdd_natAdd (m := p) (n := p) (f := V z)).symm
    change P (A z) (V z) ≤ r at hm
    rw [hw] at hm
    exact Set.mem_iUnion.mpr ⟨prefixBits p z, ⟨hz, rfl, hm⟩, hw⟩
  refine (Finset.sum_le_sum (fun u _ => bound u)).trans ?_
  have hsum : (∑ u : Word p, fairCoin.real (T ∩ prefixBits p ⁻¹' {u})) =
      fairCoin.real T := by
    have h (u : Word p) : fairCoin.real (T ∩ prefixBits p ⁻¹' {u}) =
        (fairCoin.restrict T).real (prefixBits p ⁻¹' {u}) := by
      rw [measureReal_def, measureReal_def, MeasureTheory.Measure.restrict_apply
        (measurable_prefixBits p (measurableSet_singleton _)), Set.inter_comm]
    simp_rw [h]
    rw [sum_measureReal_preimage_singleton Finset.univ
      (fun u _ => measurable_prefixBits p (measurableSet_singleton u))]
    simp [measureReal_def]
  rw [← Finset.sum_mul, hsum]

private def cut (p : ℕ) (w : Word (p + p)) : Word p := fun i => w ⟨i, by omega⟩

def tailWord (p : ℕ) (w : Word (p + p)) : Word p := fun i => w (Fin.natAdd p i)

/-- Apply the two cutoffs successively, keeping the observation-dependent
membership test for this particular word throughout. -/
private theorem two_extensions (hy : Measurable Y) (v : Block p)
    (D : Set (Word p × Oracle)) (hd : MeasurableSet D) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    fairCoin.real {z | observation Y p z ∈ D ∧ block p z = v ∧ actual Y p z ≤ r ∧
      actual Y (p + p) z ≤ t} ≤ fairCoin.real (observation Y p ⁻¹' D) * (r * t) := by
  let g := fun x : Word (p + p) × Oracle => (cut p x.1, x.2)
  have mg : Measurable g :=
    ((measurable_of_finite (cut p)).comp measurable_fst).prodMk measurable_snd
  let E := g ⁻¹' D ∩ {x | tailWord p x.1 = v.1} ∩
    {x | blockLaw Y p (p + p) (g x) x.1 ≤ r}
  have me : MeasurableSet E := by
    have hm : Measurable (fun x => blockLaw Y p (p + p) (g x) x.1) := by
      have h : Measurable (fun a : Word (p + p) × (Word p × Oracle) =>
          blockLaw Y p (p + p) a.2 a.1) :=
        measurable_from_prod_countable_right (blockLaw_spec hy p (p + p)).measurable
      exact h.comp (measurable_fst.prodMk mg)
    exact ((mg hd).inter (measurableSet_eq_fun
      ((measurable_of_finite (tailWord p)).comp measurable_fst)
      measurable_const)).inter (measurableSet_le hm measurable_const)
  let w : Word (p + p) := fun i => v.2 ⟨i, by omega⟩
  rw [← mul_assoc]
  refine le_trans (measureReal_mono ?_) ((extension hy w E me ht).trans
    (mul_le_mul_of_nonneg_right (le_trans (measureReal_mono ?_) (extension hy v.1 D hd hr)) ht))
  · rintro z ⟨hz, hv, h₁, h₂⟩
    refine ⟨⟨⟨hz, congrArg Prod.fst hv⟩, h₁⟩, ?_, h₂⟩
    funext i
    have hh := congrFun (congrArg Prod.snd hv) ⟨i, by omega⟩
    simpa [block, w, two_mul] using hh
  · exact fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩

/-- Integrating the size of an observation-dependent list. -/
theorem list_bound (hy : Measurable Y)
    (D : Block p → Set (Word p × Oracle)) (hd : ∀ v, MeasurableSet (D v))
    {r t b : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hb : ∀ x, (∑ v, (D v).indicator (fun _ => r * t) x) ≤ b) :
    fairCoin.real {z | observation Y p z ∈ D (block p z) ∧ actual Y p z ≤ r ∧
      actual Y (p + p) z ≤ t} ≤ b := by
  let E := fun v => {z | observation Y p z ∈ D v ∧ block p z = v ∧ actual Y p z ≤ r ∧
    actual Y (p + p) z ≤ t}
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun v _ => two_extensions hy v (D v) (hd v) hr ht)).trans ?_))
  · exact fun z hz => Set.mem_iUnion.mpr ⟨block p z, hz.1, rfl, hz.2⟩
  let F := fun v => (observation Y p ⁻¹' D v).indicator (fun _ => r * t)
  have hi (v) : Integrable (F v) fairCoin :=
    (integrable_const _).indicator (measurable_observation hy p (hd v))
  have h := integral_mono (integrable_finsetSum Finset.univ (fun v _ => hi v))
    (integrable_const b) (fun z => show (∑ v, F v z) ≤ b from hb (observation Y p z))
  rw [integral_finsetSum _ (fun v _ => hi v), integral_const] at h
  unfold F at h
  simp_rw [integral_indicator_const _ (measurable_observation hy p (hd _))] at h
  simpa using h

/-- Real-valued version of the small-image argument, with the mass
cutoff kept multiplicatively so that no rounding of list sizes is needed. -/
private theorem capacity {X I J : Type} [DecidableEq J] {q : I → X → J} {K e : ℕ}
    (expand : ∀ B : Finset X, B.card ≤ K →
      ∃ i, e * (B.card - (B.image (q i)).card) ≤ B.card)
    {l w b : ℝ} (he : 1 < (e : ℝ)) (hl : 0 < l) (hw : 0 ≤ w)
    (gap : (e : ℝ) < ((e : ℝ) - 1) * K * l)
    (rate : (e : ℝ) * w ≤ ((e : ℝ) - 1) * l * b)
    (A : Finset X) (small : ∀ i, ((A.image (q i)).card : ℝ) * l ≤ 1) :
    (A.card : ℝ) * w ≤ b := by
  have bound (B : Finset X) (h : B ⊆ A) (hk : B.card ≤ K) :
      ((e : ℝ) - 1) * B.card * l ≤ e := by
    obtain ⟨i, hi⟩ := expand B hk
    have hc : B.card ≤ B.card - (B.image (q i)).card + (B.image (q i)).card := by omega
    have hn := (Nat.mul_le_mul_left e hc).trans
      (by rw [Nat.mul_add]; exact Nat.add_le_add hi le_rfl :
        e * (B.card - (B.image (q i)).card + (B.image (q i)).card) ≤
          B.card + e * (B.image (q i)).card)
    have hr : (e : ℝ) * B.card ≤ B.card + (e : ℝ) * (B.image (q i)).card := by exact_mod_cast hn
    have hs : ((B.image (q i)).card : ℝ) * l ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card (Finset.image_subset_image h))) hl.le).trans (small i)
    calc
      _ ≤ (e : ℝ) * (B.image (q i)).card * l :=
        mul_le_mul_of_nonneg_right (by linarith) hl.le
      _ = (e : ℝ) * ((B.image (q i)).card * l) := mul_assoc _ _ _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
  have hk : A.card ≤ K := by
    by_contra! h
    obtain ⟨B, hb, heq⟩ := Finset.exists_subset_card_eq h.le
    have hh := bound B hb heq.le
    rw [heq] at hh
    exact gap.not_ge hh
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr he) hl)
  calc
    _ = ((e : ℝ) - 1) * A.card * l * w := by ring
    _ ≤ (e : ℝ) * w := mul_le_mul_of_nonneg_right (bound A (fun _ h => h) hk) hw
    _ ≤ _ := rate

open scoped Classical in
private def heavy {I : Type} (q : I → Block p → Word p)
    (Q : I → Word p × Oracle → Word (p + p) → ℝ) (l : ℝ) (v : Block p) :
    Set (Word p × Oracle) :=
  ⋂ i, ⋃ j, {x | tailWord p j = q i v ∧ l ≤ Q i x j}

/-- Every projected image is contained in the tails of the heavy atoms.
The initial p bits of each projected word are allowed to be relabelled. -/
theorem counting {I : Type} [Finite I] {K e : ℕ}
    (hy : Measurable Y) (q : I → Block p → Word p)
    (expand : ∀ B : Finset (Block p), B.card ≤ K →
      ∃ i, e * (B.card - (B.image (q i)).card) ≤ B.card)
    (V : I → Oracle → Word (p + p)) (mv : ∀ i, Measurable (V i))
    (read : ∀ i z, tailWord p (V i z) = q i (block p z))
    {l r t b : ℝ} (he : 1 < (e : ℝ)) (hl : 0 < l) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (gap : (e : ℝ) < ((e : ℝ) - 1) * K * l)
    (rate : (e : ℝ) * (r * t) ≤ ((e : ℝ) - 1) * l * b) :
    fairCoin.real {z | (∀ i, l ≤ mass fairCoin (observation Y p) (V i)
      (observation Y p z) (V i z)) ∧ actual Y p z ≤ r ∧ actual Y (p + p) z ≤ t} ≤ b := by
  classical
  let Q := fun i => mass fairCoin (observation Y p) (V i)
  have hq (i) : Law fairCoin (observation Y p) (V i) (Q i) :=
    law_mass (measurable_observation hy p) (mv i)
  let D := heavy q Q l
  have hd (v) : MeasurableSet (D v) := by
    refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => ?_
    by_cases h : tailWord p j = q i v
    · simp only [h, true_and]
      exact measurableSet_le measurable_const ((hq i).measurable j)
    · simp [h]
  refine le_trans (measureReal_mono ?_) (list_bound hy D hd hr ht ?_)
  · intro z hz
    exact ⟨Set.mem_iInter.mpr (fun i => Set.mem_iUnion.mpr ⟨V i z, read i z, hz.1 i⟩), hz.2⟩
  intro x
  let A := Finset.univ.filter fun v => x ∈ D v
  have hsum : (∑ v, (D v).indicator (fun _ => r * t) x) = (A.card : ℝ) * (r * t) := by
    have hc : (A.card : ℝ) * (r * t) = ∑ _v ∈ A, r * t := by simp
    rw [hc]
    simp only [A, Finset.sum_filter, Set.indicator]
  rw [hsum]
  apply capacity expand he hl (mul_nonneg hr ht) gap rate
  intro i
  let H := Finset.univ.filter fun j => l ≤ Q i x j
  have hsub : A.image (q i) ⊆ H.image (tailWord p) := by
    intro y hy'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp (Finset.mem_filter.mp hv).2 i)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, hj⟩
  calc
    _ ≤ (H.card : ℝ) * l := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)) hl.le
    _ = ∑ _j ∈ H, l := by simp
    _ ≤ ∑ j ∈ H, Q i x j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j, Q i x j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => (hq i).nonneg x j)
    _ = 1 := (hq i).total x

theorem expanding_bound {e u : ℕ} (he : 1 < (e : ℝ)) (hu : 0 < u)
    (hy : Measurable Y) {a : Fin 2} (ha : stage a p) (hp : (4 * e + 2) * u ≤ p)
    {l r t b : ℝ} (hl : 0 < l) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (gap : (e : ℝ) < ((e : ℝ) - 1) * width u p * l)
    (rate : (e : ℝ) * (r * t) ≤ ((e : ℝ) - 1) * l * b) :
    fairCoin.real {z | (∀ i : Fin (degree e u), l ≤ projectedMass (e := e) (u := u) Y a i p z) ∧
      actual Y p z ≤ r ∧ actual Y (p + p) z ≤ t} ≤ b := by
  have he' : 0 < e := by exact_mod_cast (show (0 : ℝ) < e by linarith)
  exact counting hy (fun i v => (perm he' hu i p v).1) (expands he' hu hp)
    (fun i => prefixBits (p + p) ∘ act e u a i false)
    (fun i => (measurable_prefixBits _).comp (preserves_act he' hu a i false).measurable)
    (fun i z => congrArg Prod.fst (block_act he' hu ha i z)) he hl hr ht gap rate

private theorem parameters {δ : ℝ} (hd : 0 < δ) :
    ∃ (e : ℕ) (b : ℝ), 2 ≤ (e : ℝ) ∧ b < 1 ∧
      ∀ h : ℝ, (e : ℝ) * (Real.exp ((δ - h) * Real.log 2) * Real.exp (-3 * δ * Real.log 2)) ≤
        ((e : ℝ) - 1) * Real.exp ((-δ - h) * Real.log 2) * b := by
  let t := Real.exp (-δ * Real.log 2)
  have ht : t < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by norm_num)))
  let b := (1 + t) / 2
  have hb : t < b := by unfold b; linarith
  obtain ⟨e, he⟩ := exists_nat_gt (max 2 (b / (b - t)))
  have he' := (div_lt_iff₀ (sub_pos.mpr hb)).mp (lt_of_le_of_lt (le_max_right _ _) he)
  refine ⟨e, b, (le_max_left _ _).trans he.le, by unfold b; linarith, ?_⟩
  intro h
  have ha : (e : ℝ) * t ≤ ((e : ℝ) - 1) * b := by linarith
  have hx : Real.exp ((δ - h) * Real.log 2) * Real.exp (-3 * δ * Real.log 2) =
      t * Real.exp ((-δ - h) * Real.log 2) := by
    unfold t
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hx, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans_eq (by ring)

private theorem enough_room {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    ∃ (u n : ℕ), 0 < u ∧ ∀ p ≥ n, ∀ d : ℝ, c * p ≤ d →
      2 < (width u p : ℝ) * Real.exp ((-δ - (p - d)) * Real.log 2) := by
  obtain ⟨u, hu⟩ := exists_nat_gt (2 / c)
  have hu' : 0 < u := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 2 / c) hu)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (δ + 2)) / c)
  refine ⟨u, n, hu', ?_⟩
  intro p hp d hd
  have hbig := (div_lt_iff₀ hc).mp (hn.trans_le (Nat.cast_le.mpr hp))
  have hdiv : 2 * (↑(p / u) : ℝ) ≤ c * p := by
    have hm : (↑(p / u) : ℝ) * u ≤ p := by exact_mod_cast Nat.div_mul_le_self p u
    calc
      _ ≤ (u * c) * ↑(p / u) := mul_le_mul_of_nonneg_right
        ((div_lt_iff₀ hc).mp hu).le (by positivity)
      _ = c * (↑(p / u) * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hc.le
  let k := p - (p / u + 1)
  have hk : (p : ℝ) ≤ k + ((↑(p / u) : ℝ) + 1) := by
    exact_mod_cast (show p ≤ k + (p / u + 1) by unfold k; omega)
  have hx : 1 < (k : ℝ) + (-δ - (p - d)) := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold width
  push_cast
  rw [← Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 2) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  exact (by linarith [mul_lt_mul_of_pos_right hx hlog] :
    Real.log 2 < (k : ℝ) * Real.log 2 + (-δ - (p - d)) * Real.log 2)

private theorem upper_mass {m k d δ : ℝ} (h : |bits k m - d| < δ) :
    m ≤ Real.exp ((δ - (k - d)) * Real.log 2) := by
  by_cases hm : 0 < m
  · rw [← Real.log_le_log_iff hm (Real.exp_pos _), Real.log_exp]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    unfold bits at h
    linarith [(abs_lt.mp h).2]
  · exact le_trans (le_of_not_gt hm) (Real.exp_pos _).le

private theorem lower_mass {m k d δ : ℝ} (hm : 0 < m) (h : |bits k m - d| < δ) :
    Real.exp ((-δ - (k - d)) * Real.log 2) ≤ m := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) hm, Real.log_exp]
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
  unfold bits at h
  linarith [(abs_lt.mp h).1]

private theorem squeeze {e u : ℕ} {a : Fin 2} (hy : Measurable Y)
    (he : 2 ≤ (e : ℝ)) (hu : 0 < u) (ha : stage a p) (hp : (4 * e + 2) * u ≤ p)
    {δ η b d d' : ℝ} (hη : b + ((degree e u : ℝ) + 2) * η < 1)
    (room : 2 < (width u p : ℝ) * Real.exp ((-δ - (p - d)) * Real.log 2))
    (rate : (e : ℝ) * (Real.exp ((δ - (p - d)) * Real.log 2) * Real.exp (-3 * δ * Real.log 2)) ≤
      ((e : ℝ) - 1) * Real.exp ((-δ - (p - d)) * Real.log 2) * b)
    (h₁ : fairCoin.real {z | δ ≤ |bits p (actual Y p z) - d|} < η)
    (h₂ : fairCoin.real {z | δ ≤ |bits (p + p : ℕ) (actual Y (p + p) z) - d'|} < η)
    (h₃ : ∀ i : Fin (degree e u), fairCoin.real {z | δ ≤ |bits p
      (projectedMass (e := e) (u := u) Y a i p z) - d|} < η) :
    (↑(p + p : ℕ) : ℝ) - d' < 4 * δ := by
  by_contra! h
  have he' : 0 < e := by exact_mod_cast (show (0 : ℝ) < e by linarith)
  let l := Real.exp ((-δ - (p - d)) * Real.log 2)
  let r := Real.exp ((δ - (p - d)) * Real.log 2)
  let t := Real.exp (-3 * δ * Real.log 2)
  let M := projectedMass (e := e) (u := u) Y a
  let G := {z | (∀ i, l ≤ M i p z) ∧ actual Y p z ≤ r ∧ actual Y (p + p) z ≤ t}
  let U := {z | δ ≤ |bits p (actual Y p z) - d|}
  let V := {z | δ ≤ |bits (p + p : ℕ) (actual Y (p + p) z) - d'|}
  let W := fun i => {z | δ ≤ |bits p (M i p z) - d|}
  have hg : fairCoin.real G ≤ b := by
    apply expanding_bound (by linarith : 1 < (e : ℝ)) hu hy ha hp (Real.exp_pos _)
      (Real.exp_pos _).le (Real.exp_pos _).le _ rate
    rw [mul_assoc]
    linarith [mul_lt_mul_of_pos_left room (by linarith : 0 < (e : ℝ) - 1)]
  have hw : fairCoin.real (⋃ i, W i) ≤ (degree e u : ℝ) * η := by
    refine (measureReal_iUnion_fintype_le W).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h₃ i).le)
  have pos (i : Fin (degree e u)) : ∀ᵐ z ∂fairCoin, 0 < M i p z :=
    (law_mass (measurable_observation hy p) ((measurable_prefixBits (p + p)).comp
      (preserves_act he' hu a i false).measurable)).realized_pos
  have cover : G ∪ U ∪ V ∪ (⋃ i, W i) =ᵐ[fairCoin] Set.univ := by
    filter_upwards [ae_all_iff.mpr pos] with z hz
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases hw' : z ∈ ⋃ i, W i
    · exact Or.inr hw'
    by_cases hv : z ∈ V
    · exact Or.inl (Or.inr hv)
    by_cases hu' : z ∈ U
    · exact Or.inl (Or.inl (Or.inr hu'))
    refine Or.inl (Or.inl (Or.inl ⟨fun i => lower_mass (hz i) (lt_of_not_ge ?_),
      upper_mass (lt_of_not_ge hu'), (upper_mass (lt_of_not_ge hv)).trans ?_⟩))
    · exact fun hi => hw' (Set.mem_iUnion.mpr ⟨i, hi⟩)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le
  have hall := measureReal_union_le (μ := fairCoin) (G ∪ U ∪ V) (⋃ i, W i)
  rw [measureReal_congr cover, probReal_univ] at hall
  change fairCoin.real U < η at h₁
  change fairCoin.real V < η at h₂
  linarith [measureReal_union_le (μ := fairCoin) G U,
    measureReal_union_le (μ := fairCoin) (G ∪ U) V]

/-- Proposition 7. Linear gain forces the absolute residual uncertainty
to tend to zero, without dividing by the block length. -/
theorem vanishing_deficit {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) (x : Oracle) {d : ℕ → ℝ}
    (hd : ∀ j, d j ≤ (2 : ℝ) ^ j) (ho : Ordinary (fun z => f (join x z)) d)
    {c : ℝ} (hc : 0 < c) (hlin : ∃ n, ∀ j ≥ n, c * 2 ^ j ≤ d j) :
    Filter.Tendsto (fun j => (2 : ℝ) ^ j - d j) Filter.atTop (nhds 0) := by
  let Y := fun z => f (join x z)
  have hy : Measurable Y := hf.comp (measurable_join measurable_const measurable_id)
  obtain ⟨n, hn⟩ := hlin
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨e, b, he, hb, rate⟩ := parameters hδ
  have he' : 0 < e := by exact_mod_cast (show (0 : ℝ) < e by linarith)
  obtain ⟨u, m, hu, room⟩ := enough_room hc δ
  let η := (1 - b) / ((degree e u : ℝ) + 2) / 2
  have hη : 0 < η := by unfold η; have := sub_pos.mpr hb; positivity
  have hsmall : b + ((degree e u : ℝ) + 2) * η < 1 := by
    unfold η
    have h : 0 < (degree e u : ℝ) + 2 := by positivity
    field_simp
    linarith
  obtain ⟨k, hk⟩ := ho η δ hη hδ
  obtain ⟨l, hl⟩ := projected_concentration hf hi x ho he' hu hη hδ
  refine ⟨n + m + k + l + (4 * e + 2) * u + 1, ?_⟩
  rintro (_ | j) hj
  · omega
  have hj' : j < (2 : ℕ) ^ j := by
    clear hj
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; omega
  obtain ⟨a, ha⟩ := dyadic_stage j
  let p := (2 : ℕ) ^ j
  have hpow : (2 : ℕ) ^ (j + 1) = p + p := by rw [pow_succ, Nat.mul_two]
  have hcast : (↑(p + p : ℕ) : ℝ) = 2 ^ (j + 1) := by rw [← hpow]; norm_cast
  have hlin' : c * (p : ℝ) ≤ d j := by
    simpa [p] using hn j (by omega)
  have hr := room p (by unfold p; omega) _ hlin'
  have h := squeeze (d' := d (j + 1)) hy he hu ha (by omega) hsmall hr
    (rate (p - d j)) (by simpa [p, Y] using hk j (by omega)) (by
      have h₂ := hk (j + 1) (by omega)
      rw [hpow, ← hcast] at h₂
      exact h₂) (fun i => by simpa [p, Y] using hl j (by omega) a ha i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hd _)), ← hcast]
  change (↑(p + p : ℕ) : ℝ) - d (j + 1) < 4 * δ at h
  unfold δ at h
  linarith

/-- The two regimes of Lemma 5 sharpen to zero gain or full gain,
in each case up to an absolute error tending to zero. -/
theorem sharp_regimes {f : Oracle → Oracle} (hf : Measurable f) (hi : TuringInvariant f)
    (x : Oracle) :
    ∃ d : ℕ → ℝ, (∀ j, d j ∈ Set.Icc 0 (2 ^ j : ℝ)) ∧
      Ordinary (fun z => f (join x z)) d ∧
      (Filter.Tendsto d Filter.atTop (nhds 0) ∨
        Filter.Tendsto (fun j => (2 : ℝ) ^ j - d j) Filter.atTop (nhds 0)) := by
  obtain ⟨d, hd, ho, _, h⟩ := gain_regimes hf hi x
  refine ⟨d, hd, ho, h.imp_right ?_⟩
  rintro ⟨c, hc, hlin⟩
  exact vanishing_deficit hf hi x (fun j => (hd j).2) ho hc hlin


/-- Recover finite extensions from a prefix and the output. -/
def Forecast (Y : Oracle → Oracle) (p q : ℕ) (ε : ℝ) : Prop :=
  ∃ g : Word p × Oracle → Word q, Measurable g ∧
    fairCoin.real {z | g (observation Y p z) ≠ prefixBits q z} < ε

theorem Forecast.trans {q n : ℕ} {ε η : ℝ} (h : Forecast Y p q ε) (h' : Forecast Y q n η) :
    Forecast Y p n (ε + η) := by
  obtain ⟨g, mg, hg⟩ := h
  obtain ⟨f, mf, hf⟩ := h'
  refine ⟨fun x => f (g x, x.2), mf.comp (mg.prodMk measurable_snd), ?_⟩
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (measureReal_union_le _ _)) (add_lt_add hg hf)
  intro z hz
  by_cases he : g (observation Y p z) = prefixBits q z
  · right
    change f (g (observation Y p z), Y z) ≠ prefixBits n z at hz
    rw [he] at hz
    exact hz
  · exact Or.inl he

private theorem majority {X I : Type} [MeasurableSpace X] [Fintype I]
    [Nonempty I] [MeasurableSpace I] (P : X → I → ℝ)
    (hm : ∀ i, Measurable fun x => P x i)
    (hn : ∀ x i, 0 ≤ P x i) (ht : ∀ x, ∑ i, P x i = 1) :
    ∃ g : X → I, Measurable g ∧ ∀ x i, 1 / 2 < P x i → g x = i := by
  classical
  let pick (w : I → Bool) :=
    if h : ∃ i, w i = true then h.choose else Classical.choice (inferInstance : Nonempty I)
  let flags := fun x i => if 1 / 2 < P x i then true else false
  have mf : Measurable flags := Measurable.of_eval fun i =>
    Measurable.ite (measurableSet_lt measurable_const (hm i)) measurable_const measurable_const
  refine ⟨pick ∘ flags, (measurable_of_finite pick).comp mf, ?_⟩
  intro x i hi
  have h : ∃ j, flags x j = true := ⟨i, by simp only [flags, ite_eq_left hi]⟩
  have hj : 1 / 2 < P x h.choose := by simpa [flags] using h.choose_spec
  change pick (flags x) = i
  rw [show pick (flags x) = h.choose by simp only [pick, dite_eq_left h]]
  by_contra hne
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({h.choose, i} : Finset I)) (fun j _ _ => hn x j)
  rw [ht, Finset.sum_pair hne] at hs
  linarith

private theorem double_forecast (hy : Measurable Y) {d ε : ℝ}
    (hd : (p : ℝ) - d < 1 / 2)
    (hc : fairCoin.real {z | 1 / 2 ≤ |bits p (actual Y p z) - d|} < ε) :
    Forecast Y p (p + p) ε := by
  have hp := blockLaw_spec hy p (p + p)
  obtain ⟨g, mg, hg⟩ := majority _ hp.measurable hp.nonneg hp.total
  refine ⟨g, mg, ?_⟩
  let B := {z | 1 / 2 ≤ |bits p (actual Y p z) - d|}
  let E := {z | g (observation Y p z) ≠ prefixBits (p + p) z}
  have he : E ∩ B =ᵐ[fairCoin] E := by
    filter_upwards [hp.realized_pos] with z hz
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hle : actual Y p z ≤ 1 / 2 := le_of_not_gt fun hgt => h (hg _ _ hgt)
    change 0 < actual Y p z at hz
    have hl := Real.log_le_log hz hle
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at hl
    have hx : Real.log (actual Y p z) / Real.log 2 ≤ -1 := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      linarith
    change 1 / 2 ≤ |bits p (actual Y p z) - d|
    apply le_trans _ (neg_le_abs _)
    unfold bits
    linarith
  exact (measureReal_congr he).symm.trans_lt
    ((measureReal_mono Set.inter_subset_right).trans_lt hc)

/-- Iterate the Borel one-step predictors a fixed number of times.
On the event that each individual prediction is correct, the composite
uses the true prefix at every step. -/
theorem forecast_dyadic (hy : Measurable Y) {d : ℕ → ℝ} (ho : Ordinary Y d)
    (hd : Filter.Tendsto (fun j => (2 : ℝ) ^ j - d j) Filter.atTop (nhds 0))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ j ≥ n, Forecast Y (2 ^ j) (2 ^ (j + k)) ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨0, fun j _ => ⟨Prod.fst, measurable_fst, ?_⟩⟩
    simpa [observation] using hε
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih (half_pos hε)
    obtain ⟨m, hm⟩ := ho (ε / 2) (1 / 2) (half_pos hε) (by norm_num)
    obtain ⟨l, hl⟩ := Metric.tendsto_atTop.mp hd (1 / 2) (by norm_num)
    refine ⟨n + m + l, ?_⟩
    intro j hj
    have h := hl (j + k) (by omega)
    rw [Real.dist_eq, sub_zero] at h
    have hs : Forecast Y (2 ^ (j + k)) (2 ^ (j + k) + 2 ^ (j + k)) (ε / 2) :=
      double_forecast (d := d (j + k)) hy
        (by simpa using (lt_of_le_of_lt (le_abs_self _) h))
        (by simpa using hm (j + k) (by omega))
    rw [Nat.add_succ, pow_succ, Nat.mul_two]
    simpa only [add_halves] using (hn j (by omega)).trans hs

/-- The length needed to read all the shuffled child tags. -/
theorem forecast_128 (hy : Measurable Y) {d : ℕ → ℝ} (ho : Ordinary Y d)
    (hd : Filter.Tendsto (fun j => (2 : ℝ) ^ j - d j) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ j ≥ n, Forecast Y (2 ^ j) (128 * 2 ^ j) ε := by
  obtain ⟨n, hn⟩ := forecast_dyadic hy ho hd 7 hε
  refine ⟨n, fun j hj => ?_⟩
  rw [show 128 * 2 ^ j = (2 : ℕ) ^ (j + 7) by rw [pow_add, Nat.mul_comm]; rfl]
  exact hn j hj

end Martin.RandomSlice.Prediction
