module

public import Martin.RandomSlice

/-!
# From recovery of the base to recovery of the entire input

On a non-negligible family of constant rows, symmetry forces the typical
degrees to agree. A fixed degree cannot compute almost every row index.
This avoids selecting representatives of the row degrees measurably.
-/

@[expose] public section

namespace Martin.RandomSlice

open MeasureTheory Martin.Computability
open MeasureTheory.Measure

/-- The analytic target before splitting the random input. -/
def BaseAlternative (f : Oracle → Oracle) : Prop :=
  ∀ b, (∃ a, ∀ᵐ z ∂fairCoin, Equivalent (f (join b z)) a) ∨
    (∀ᵐ z ∂fairCoin, Reduces b (f (join b z)))

private theorem measurable_ae_section {X : Type} [MeasurableSpace X]
    {p : X → Oracle → Prop} (h : MeasurableSet {q : X × Oracle | p q.1 q.2}) :
    MeasurableSet {x | ∀ᵐ y ∂fairCoin, p x y} := by
  simp only [ae_iff]
  exact (measurable_measure_prodMk_left (ν := fairCoin) h.compl)
    (measurableSet_singleton 0)

private theorem measurable_equiv {X : Type} [MeasurableSpace X]
    {g h : X → Oracle} (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {x | Equivalent (g x) (h x)} :=
  (reduces_measurable g h hg hh).inter (reduces_measurable h g hh hg)

private theorem choose_bad {P Q : Oracle → Prop}
    (h : ¬ (∀ᵐ x ∂fairCoin, P x)) (hq : ∀ᵐ x ∂fairCoin, Q x) :
    ∃ x, ¬ P x ∧ Q x := by
  by_contra hn
  exact h (hq.mono fun x hx => by by_contra hp; exact hn ⟨x, hp, hx⟩)

/-- A symmetric array whose rows either compute their indices (joined
with the base) or have constant degree. -/
theorem array_dichotomy (b : Oracle) (R : Oracle → Oracle → Oracle)
    (hm : Measurable (fun p : Oracle × Oracle => R p.1 p.2))
    (hs : ∀ u v, Equivalent (R u v) (R v u))
    (hr : ∀ u, (∃ a, ∀ᵐ v ∂fairCoin, Equivalent (R u v) a) ∨
      (∀ᵐ v ∂fairCoin, Reduces (join b u) (R u v))) :
    (∃ a, ∀ᵐ u ∂fairCoin, ∀ᵐ v ∂fairCoin, Equivalent (R u v) a) ∨
      (∀ᵐ u ∂fairCoin, ∀ᵐ v ∂fairCoin, Reduces (join b (join u v)) (R u v)) := by
  let good := fun u => ∀ᵐ v ∂fairCoin, Reduces (join b u) (R u v)
  have mg : MeasurableSet {u | good u} :=
    measurable_ae_section (p := fun u v => Reduces (join b u) (R u v))
      (reduces_measurable _ _ (measurable_join measurable_const measurable_fst) hm)
  by_cases allGood : ∀ᵐ u ∂fairCoin, good u
  · right
    have hswap : ∀ᵐ v ∂fairCoin, ∀ᵐ u ∂fairCoin, Reduces (join b u) (R u v) :=
      (ae_ae_comm (p := fun u v => Reduces (join b u) (R u v))
        (reduces_measurable _ _ (measurable_join measurable_const measurable_fst) hm)).mp allGood
    filter_upwards [allGood, hswap] with u hu hu'
    unfold good at hu
    filter_upwards [hu, hu'] with v hv hv'
    exact reduces_join_of_two_halves hv (reduces_trans hv' (hs v u).1)
  left
  let typical := fun u v => ∀ᵐ w ∂fairCoin, Equivalent (R u w) (R u v)
  have mt : MeasurableSet {p : Oracle × Oracle | typical p.1 p.2} := by
    apply measurable_ae_section (p := fun p : Oracle × Oracle => fun w =>
      Equivalent (R p.1 w) (R p.1 p.2))
    exact measurable_equiv
      (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hm.comp measurable_fst)
  have rows : ∀ᵐ u ∂fairCoin, ∀ᵐ v ∂fairCoin, good u ∨ typical u v := by
    apply Filter.Eventually.of_forall
    intro u
    rcases hr u with ⟨a, ha⟩ | hu
    · exact ha.mono fun v hv => Or.inr (ha.mono fun w hw => hw.trans hv.symm)
    · exact Filter.Eventually.of_forall fun _ => Or.inl hu
  have cols := (ae_ae_comm (p := fun u v => good u ∨ typical u v)
    ((measurable_fst mg).union mt)).mp rows
  obtain ⟨v, hv, hcol⟩ := choose_bad allGood cols
  obtain ⟨a, ha⟩ := (hr v).resolve_right hv
  refine ⟨a, ?_⟩
  let same := fun u w => Equivalent (R u w) a
  have common : ∀ᵐ u ∂fairCoin, ∀ᵐ w ∂fairCoin, good u ∨ same u w := by
    filter_upwards [hcol, ha] with u hu hau
    rcases hu with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · unfold typical at h
      exact h.mono fun w hw => Or.inr (hw.trans ((hs u v).trans hau))
  have across := (ae_ae_comm (p := fun u w => good u ∨ same u w)
    ((measurable_fst mg).union (measurable_equiv hm
      (show Measurable (fun _ : Oracle × Oracle => a) from measurable_const)))).mp common
  have noneGood : ∀ᵐ w ∂fairCoin, ¬ good w := by
    filter_upwards [across, ae_not_reduces a] with w hw hn
    intro hgood
    unfold good at hgood
    obtain ⟨u, hu, huv, hwu⟩ := choose_bad allGood (hw.and hgood)
    exact hn (reduces_trans (reduces_join_right b w)
      (reduces_trans hwu ((hs w u).trans (huv.resolve_left hu)).1))
  filter_upwards [common, noneGood] with u hu hn
  exact hu.mono fun w hw => hw.resolve_left hn

theorem dichotomy_of_baseAlternative {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) (hb : BaseAlternative f) : Dichotomy f := by
  intro b
  let R := fun u v => f (join b (join u v))
  have hm : Measurable (fun p : Oracle × Oracle => R p.1 p.2) :=
    hf.comp (measurable_join measurable_const (measurable_join measurable_fst measurable_snd))
  have hs : ∀ u v, Equivalent (R u v) (R v u) := fun u v =>
    hi ⟨join_mono (reduces_refl b) (join_comm_reduces u v),
        join_mono (reduces_refl b) (join_comm_reduces v u)⟩
  have hr : ∀ u, (∃ a, ∀ᵐ v ∂fairCoin, Equivalent (R u v) a) ∨
      (∀ᵐ v ∂fairCoin, Reduces (join b u) (R u v)) := by
    intro u
    rcases hb (join b u) with ⟨a, ha⟩ | hu
    · exact Or.inl ⟨a, ha.mono fun v hv =>
        (hi (join_assoc_equivalent b u v)).symm.trans hv⟩
    · exact Or.inr (hu.mono fun v hv =>
        reduces_trans hv (hi (join_assoc_equivalent b u v)).1)
  have transfer : ∀ P : Oracle → Prop, MeasurableSet {z | P z} →
      (∀ᵐ u ∂fairCoin, ∀ᵐ v ∂fairCoin, P (join u v)) → ∀ᵐ z ∂fairCoin, P z := by
    intro P hP h
    have hh := (ae_prod_iff_ae_ae (μ := fairCoin) (ν := fairCoin)
      (p := fun p : Oracle × Oracle => P (join p.1 p.2))
      (fairCoin_join.measurable hP)).mpr h
    have hm' := (ae_map_iff fairCoin_join.measurable.aemeasurable hP).mpr hh
    rwa [fairCoin_join.map_eq] at hm'
  have hj : Measurable (join b) := measurable_join measurable_const measurable_id
  rcases array_dichotomy b R hm hs hr with ⟨a, ha⟩ | h
  · exact Or.inl ⟨a, transfer (fun z => Equivalent (f (join b z)) a)
      (measurable_equiv (hf.comp hj) measurable_const) ha⟩
  · exact Or.inr (transfer (fun z => Reduces (join b z) (f (join b z)))
      (reduces_measurable _ _ hj (hf.comp hj)) h)

/-- Recovering just the base on nonconstant slices is equivalent to
recovering the entire input, when quantified over all bases. -/
theorem dichotomy_iff_baseAlternative {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) : Dichotomy f ↔ BaseAlternative f := by
  refine ⟨?_, dichotomy_of_baseAlternative hf hi⟩
  intro hd b
  exact (hd b).imp_right fun h =>
    h.mono fun z hz => reduces_trans (reduces_join_left b z) hz

/-- Sections 8 and 9 combined, conditional on the analytic base alternative. -/
theorem partOne_iff_stable_case_of_baseAlternative
    (hb : ∀ g : Oracle → Oracle, Measurable g → TuringInvariant g → BaseAlternative g) :
    (∀ g : Oracle → Oracle, Measurable g → TuringInvariant g →
      AboveIdentityOnCone g ∨ ConstantOnCone g) ↔
    (∀ g : Oracle → Oracle, Measurable g → TuringInvariant g →
      (∀ b, Stable g b) → ConstantOnCone g) :=
  partOne_iff_stable_case fun g hg hi => dichotomy_of_baseAlternative hg hi (hb g hg hi)

end Martin.RandomSlice
