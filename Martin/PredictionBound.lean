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
  have mg : Measurable g := ((measurable_of_finite (cut p)).comp measurable_fst).prodMk measurable_snd
  let E := g ⁻¹' D ∩ {x | tailWord p x.1 = v.1} ∩
    {x | blockLaw Y p (p + p) (g x) x.1 ≤ r}
  have me : MeasurableSet E := by
    have hm : Measurable (fun x => blockLaw Y p (p + p) (g x) x.1) := by
      have h : Measurable (fun a : Word (p + p) × (Word p × Oracle) => blockLaw Y p (p + p) a.2 a.1) :=
        measurable_from_prod_countable_right (blockLaw_spec hy p (p + p)).measurable
      exact h.comp (measurable_fst.prodMk mg)
    exact ((mg hd).inter (measurableSet_eq_fun ((measurable_of_finite (tailWord p)).comp measurable_fst)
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
    _ ≤ (e : ℝ) * w := mul_le_mul_of_nonneg_right (bound A (Subset.refl _) hk) hw
    _ ≤ _ := rate

open scoped Classical in
private def heavy {I : Type} (q : I → Block p → Word p)
    (Q : I → Word p × Oracle → Word (p + p) → ℝ) (l : ℝ) (v : Block p) :
    Set (Word p × Oracle) :=
  ⋂ i, ⋃ j, {x | tailWord p j = q i v ∧ l ≤ Q i x j}

/-- Every projected image is contained in the tails of the heavy atoms.
The initial p bits of each projected word are allowed to be relabelled. -/
theorem counting {I : Type} [Fintype I] {K e : ℕ}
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
    simp [A, Finset.sum_filter, Set.indicator]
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

end Martin.RandomSlice.Prediction
