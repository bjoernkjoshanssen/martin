module

public import Martin.Measure.Coin
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic

/-! # The product law of interleaved fair bits -/

@[expose] public section
namespace Martin

open MeasureTheory Martin.Computability
open scoped ENNReal

/-- A finite box splits into boxes on the even and odd coordinates. -/
theorem fairCoin_join :
    MeasurePreserving (fun p : Oracle × Oracle => join p.1 p.2)
      (fairCoin.prod fairCoin) fairCoin where
  measurable := measurable_join measurable_fst measurable_snd
  map_eq := by
    unfold fairCoin
    apply MeasureTheory.Measure.eq_infinitePi
    intro s t ht
    let e : ℕ → ℕ := fun i => 2 * i
    let o : ℕ → ℕ := fun i => 2 * i + 1
    let a := (s.image (fun i => i / 2)).filter (fun i => e i ∈ s)
    let b := (s.image (fun i => i / 2)).filter (fun i => o i ∈ s)
    have ha (i) : i ∈ a ↔ e i ∈ s := by
      refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
      exact Finset.mem_image.mpr ⟨e i, h, by dsimp [e]; omega⟩
    have hb (i) : i ∈ b ↔ o i ∈ s := by
      refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
      exact Finset.mem_image.mpr ⟨o i, h, by dsimp [o]; omega⟩
    have split : s = a.image e ∪ b.image o := by
      ext n
      simp only [Finset.mem_union, Finset.mem_image, ha, hb]
      constructor
      · intro hn
        by_cases h : 2 * (n / 2) = n
        · left
          exact ⟨n / 2, by rwa [show e (n / 2) = n from h], h⟩
        · right
          have h' : o (n / 2) = n := by dsimp [o]; omega
          exact ⟨n / 2, by rwa [h'], h'⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> exact hi
    have disj : Disjoint (a.image e) (b.image o) := by
      apply Finset.disjoint_left.mpr
      intro n hn hn'
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hn'
      dsimp [e, o] at hi hj
      omega
    have box : (fun p : Oracle × Oracle => join p.1 p.2) ⁻¹' Set.pi (↑s) t =
        (Set.pi (↑a) (fun i => t (e i))) ×ˢ (Set.pi (↑b) (fun i => t (o i))) := by
      ext p
      change (∀ n ∈ s, join p.1 p.2 n ∈ t n) ↔
        (∀ i ∈ a, p.1 i ∈ t (e i)) ∧ (∀ i ∈ b, p.2 i ∈ t (o i))
      constructor
      · intro h
        exact ⟨fun i hi => by simpa only [e, join_even] using h (e i) ((ha i).mp hi),
          fun i hi => by simpa only [o, join_odd] using h (o i) ((hb i).mp hi)⟩
      · rintro ⟨he, ho⟩ n hn
        rw [split] at hn
        rcases Finset.mem_union.mp hn with h | h
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
          simpa only [e, join_even] using he i hi
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
          simpa only [o, join_odd] using ho i hi
    rw [MeasureTheory.Measure.map_apply (measurable_join measurable_fst measurable_snd)
      (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)), box,
      MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.infinitePi_pi (fun _ : ℕ => fairBit) (s := a) (t := fun i => t (e i)) (fun i _ => ht (e i)),
      MeasureTheory.Measure.infinitePi_pi (fun _ : ℕ => fairBit) (s := b) (t := fun i => t (o i)) (fun i _ => ht (o i))]
    have ie : Function.Injective e := by intro i j h; dsimp [e] at h; omega
    have io : Function.Injective o := by intro i j h; dsimp [o] at h; omega
    rw [split, Finset.prod_union disj, Finset.prod_image ie.injOn, Finset.prod_image io.injOn]

instance fairCoin_nullSingleton : NullSingletonClass fairCoin where
  measure_singleton x := by
    have bound (n : ℕ) : (fairCoin {x}).toReal ≤ (1 / 2 : ℝ) ^ n := by
      let t := fun i => ({x i} : Set Bool)
      have h : fairCoin {x} ≤ fairCoin (Set.pi (↑(Finset.range n)) t) := by
        apply measure_mono
        intro y hy
        obtain rfl : y = x := hy
        intro i _
        exact rfl
      have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
      unfold fairCoin at h' ⊢
      rw [MeasureTheory.Measure.infinitePi_pi (fun _ : ℕ => fairBit) (s := Finset.range n) (t := t) (fun i _ => measurableSet_singleton (x i))] at h'
      simpa [t, ENNReal.toReal_pow] using h'
    have hz : (fairCoin {x}).toReal ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)) (Filter.Eventually.of_forall bound)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
    simpa using le_antisymm hz ENNReal.toReal_nonneg

end Martin
