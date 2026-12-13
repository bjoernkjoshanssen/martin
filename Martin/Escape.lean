module

public import Martin.Concentration
public import Martin.Recovery

/-!
# Escape on an atomless slice

An output prefix with small cells can be predicted by a finite input
table. If the realized conditional probability of an input word were
small as well, the table could seldom be right. Conditioning on extra
initial bits does not affect this argument.
-/

@[expose] public section

namespace Martin.RandomSlice.Escape

open MeasureTheory Martin.Computability Martin.Measure Conditioning
open scoped ENNReal

variable {Y : Oracle → Oracle}

/-- A single output length makes every prefix cell small. Use the
collision probability of two independent samples, removing the null
diagonal before applying continuity from above. -/
theorem small_cells (hy : Measurable Y) (ha : ∀ y, fairCoin {z | Y z = y} = 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ n, ∀ w : Word n, fairCoin.real {z | prefixBits n (Y z) = w} < δ := by
  let μ := fairCoin.prod fairCoin
  let B := {x : Oracle × Oracle | Y x.1 ≠ Y x.2}
  have mb : MeasurableSet B :=
    (measurableSet_eq_fun (hy.comp measurable_fst) (hy.comp measurable_snd)).compl
  have hb : ∀ᵐ x ∂μ, x ∈ B := by
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae mb).mpr
    apply Filter.Eventually.of_forall
    intro z
    rw [ae_iff]
    refine measure_mono_null ?_ (ha (Y z))
    intro y h
    exact (not_not.mp h).symm
  let E := fun n => {x : Oracle × Oracle | prefixBits n (Y x.1) = prefixBits n (Y x.2)} ∩ B
  have me (n) : NullMeasurableSet (E n) μ :=
    ((measurableSet_eq_fun ((measurable_prefixBits n).comp (hy.comp measurable_fst))
      ((measurable_prefixBits n).comp (hy.comp measurable_snd))).inter mb).nullMeasurableSet
  have empty : (⋂ n, E n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h := Set.mem_iInter.mp hx
    apply (h 0).2
    funext i
    exact congrFun (h (i + 1)).1 ⟨i, Nat.lt_succ_self i⟩
  obtain ⟨n, hn⟩ := exists_measure_iInter_lt me (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hd))
    ⟨0, measure_ne_top μ _⟩ empty
  refine ⟨n, fun w => ?_⟩
  let S := {z | prefixBits n (Y z) = w}
  have sub : (S ×ˢ S) ∩ B ⊆ ⋂ i ≤ n, E i := by
    rintro ⟨x,y⟩ ⟨⟨hx, hy'⟩, h⟩
    refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ⟨?_, h⟩
    have he : prefixBits n (Y x) = prefixBits n (Y y) := Eq.trans hx (Eq.symm hy')
    funext j
    exact congrFun he ⟨j, j.isLt.trans_le hi⟩
  have he : (S ×ˢ S) ∩ B =ᵐ[μ] S ×ˢ S := by
    filter_upwards [hb] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have h := (measure_mono sub).trans_lt hn
  rw [measure_congr he, show μ = fairCoin.prod fairCoin from rfl,
    MeasureTheory.Measure.prod_prod] at h
  have ht := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (measure_ne_top _ _)
    (measure_ne_top _ _)) ENNReal.ofReal_ne_top).mpr h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  change (fairCoin S).toReal < δ
  nlinarith

private theorem table_bound (hy : Measurable Y) (r m n : ℕ) (f : Word m → Word n)
    {δ t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ w : Word n, fairCoin.real {z | prefixBits n (Y z) = w} ≤ δ) :
    fairCoin.real {z | f (prefixBits m z) = prefixBits n (Y z) ∧
      blockLaw Y r m (observation Y r z) (prefixBits m z) ≤ t} ≤ 2 ^ m * (δ * t) := by
  let A := observation Y r
  let P := blockLaw Y r m
  have hp : Law fairCoin A (prefixBits m) P := blockLaw_spec hy r m
  let D := fun w => {x : Word r × Oracle | prefixBits n x.2 = f w ∧ P x w ≤ t}
  let E := fun w => A ⁻¹' D w ∩ {z | prefixBits m z = w}
  have bound (w) : fairCoin.real (E w) ≤ δ * t := by
    have hm : MeasurableSet (D w) :=
      (measurableSet_eq_fun ((measurable_prefixBits n).comp measurable_snd) measurable_const).inter
        (measurableSet_le (hp.measurable w) measurable_const)
    have hs : A ⁻¹' D w ⊆ {z | prefixBits n (Y z) = f w} := fun _ hx => hx.1
    unfold E
    rw [← hp.conditional w _ hm]
    calc
      _ ≤ ∫ _ in A ⁻¹' D w, t ∂fairCoin :=
        setIntegral_mono_on (hp.integrable _).integrableOn (integrable_const _).integrableOn
          (hp.observation hm) (fun _ hx => hx.2)
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((measureReal_mono hs).trans (hd _)) ht
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  · rintro z ⟨hz, hm⟩
    exact Set.mem_iUnion.mpr ⟨prefixBits m z, ⟨hz.symm, hm⟩, rfl⟩
  simpa [Word] using Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)

/-- Uniformly in the conditioning prefix r, the realized mass divided
by the fair mass of the entire m-bit word tends to infinity in probability. -/
theorem mass_escape (hy : Measurable Y) (ha : ∀ y, fairCoin {z | Y z = y} = 0)
    {T ε : ℝ} (ht : 0 < T) (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ r, fairCoin.real {z |
      blockLaw Y r m (observation Y r z) (prefixBits m z) ≤ T / 2 ^ m} < ε := by
  let δ := ε / 2 / T
  obtain ⟨n, hn⟩ := small_cells hy ha (show 0 < δ by unfold δ; positivity)
  obtain ⟨N, t, ht'⟩ := exists_countableTable_error_lt (μ := fairCoin)
    ((measurable_prefixBits n).comp hy) (half_pos he)
  refine ⟨N, fun m hm r => ?_⟩
  let f := fun w : Word m => t (fun i => w ⟨i, i.isLt.trans_le hm⟩)
  have h := table_bound hy r m n f (show 0 ≤ T / 2 ^ m by positivity) (fun w => (hn w).le)
  rw [show (2 : ℝ) ^ m * (δ * (T / 2 ^ m)) = ε / 2 by unfold δ; field_simp] at h
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (measureReal_union_le _ _))
    ((add_lt_add_of_lt_of_le ht' h).trans_eq (add_halves ε))
  intro z hz
  by_cases h' : f (prefixBits m z) = prefixBits n (Y z)
  · exact Or.inr ⟨h', hz⟩
  · exact Or.inl h'

end Martin.RandomSlice.Escape
