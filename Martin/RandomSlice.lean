module

public import Martin.CountableToOne
public import Martin.Determinacy.Cone

/-!
# The cone reduction for the random-slice dichotomy

The slice theorem and the measure-preserving property of interleaving
are explicit inputs. No measurable selection of a typical degree is needed.
-/

@[expose] public section

namespace Martin.RandomSlice

open MeasureTheory Martin.Computability

def Dichotomy (f : Oracle → Oracle) : Prop :=
  ∀ b, (∃ a, ∀ᵐ z ∂fairCoin, Equivalent (f (join b z)) a) ∨
    (∀ᵐ z ∂fairCoin, Reduces (join b z) (f (join b z)))

def Stable (f : Oracle → Oracle) (x : Oracle) : Prop :=
  ∀ᵐ z ∂fairCoin, Equivalent (f (join x z)) (f x)

def ConstantOnCone (f : Oracle → Oracle) : Prop :=
  ∃ a, ContainsCone {x | Equivalent (f x) a}

variable {f : Oracle → Oracle}

theorem stable_measurable (hf : Measurable f) :
    MeasurableSet {x | Stable f x} := by
  let g : Oracle × Oracle → Oracle := fun p => f (join p.1 p.2)
  let h : Oracle × Oracle → Oracle := fun p => f p.1
  have hg : Measurable g := hf.comp (measurable_join measurable_fst measurable_snd)
  have hh : Measurable h := hf.comp measurable_fst
  have hs : MeasurableSet {p | Equivalent (g p) (h p)} :=
    (reduces_measurable g h hg hh).inter (reduces_measurable h g hh hg)
  simp only [Stable, ae_iff]
  exact (measurable_measure_prodMk_left (ν := fairCoin) hs.compl)
    (measurableSet_singleton 0)

theorem stable_invariant (hi : TuringInvariant f) :
    InvariantSet {x | Stable f x} := by
  intro x y hxy
  have aux : ∀ z, Equivalent (f (join x z)) (f (join y z)) :=
    fun z => hi ⟨join_mono hxy.1 (reduces_refl z), join_mono hxy.2 (reduces_refl z)⟩
  change Stable f x ↔ Stable f y
  unfold Stable
  exact ⟨fun hx => hx.mono fun z hz => (aux z).symm.trans (hz.trans (hi hxy)),
    fun hy => hy.mono fun z hz => (aux z).trans (hz.trans (hi hxy).symm)⟩

/-- If essentially constant on a slice, almost every point of that
slice is stable under a further independent random join. -/
theorem stable_ae (hi : TuringInvariant f)
    (hp : MeasurePreserving (fun p : Oracle × Oracle => join p.1 p.2)
      (fairCoin.prod fairCoin) fairCoin)
    {b a : Oracle} (ha : ∀ᵐ z ∂fairCoin, Equivalent (f (join b z)) a) :
    ∀ᵐ u ∂fairCoin, Stable f (join b u) := by
  have hpair : ∀ᵐ p ∂fairCoin.prod fairCoin,
      Equivalent (f (join b (join p.1 p.2))) a := hp.quasiMeasurePreserving.ae ha
  filter_upwards [ha, MeasureTheory.Measure.ae_ae_of_ae_prod hpair] with u hu huv
  unfold Stable
  exact huv.mono fun v hv => (hi (join_assoc_equivalent b u v)).trans (hv.trans hu.symm)

/-- The cone alternative from Section 9 of the random-slice draft. -/
theorem cone_alternative (hf : Measurable f) (hi : TuringInvariant f)
    (hp : MeasurePreserving (fun p : Oracle × Oracle => join p.1 p.2)
      (fairCoin.prod fairCoin) fairCoin)
    (hd : Dichotomy f) :
    AboveIdentityOnCone f ∨ ContainsCone {x | Stable f x} := by
  rcases borelConeTheorem _ (measurableSet_aboveIdentity hf)
      (invariantSet_aboveIdentity hi) with h | ⟨c, hc⟩
  · exact Or.inl h
  right
  apply containsCone_of_cofinal borelConeTheorem (stable_measurable hf) (stable_invariant hi)
  intro d
  let b := join c d
  rcases hd b with ⟨a, ha⟩ | habove
  · obtain ⟨u, hu⟩ := (stable_ae hi hp ha).exists
    exact ⟨join b u, hu, reduces_trans (reduces_join_right c d) (reduces_join_left b u)⟩
  · obtain ⟨u, hu⟩ := habove.exists
    exact False.elim (hc (reduces_trans (reduces_join_left c d) (reduces_join_left b u)) hu)

/-- Move a cone of stable bases to the whole space. -/
theorem stabilize (hi : TuringInvariant f) {c : Oracle}
    (hc : Cone c ⊆ {x | Stable f x}) (b : Oracle) :
    Stable (fun x => f (join c x)) b := by
  have h : Stable f (join c b) := hc (reduces_join_left c b)
  unfold Stable at *
  exact h.mono fun z hz => (hi (join_assoc_equivalent c b z)).symm.trans hz

theorem constant_of_precomp (hi : TuringInvariant f) {c : Oracle}
    (h : ConstantOnCone (fun x => f (join c x))) : ConstantOnCone f := by
  obtain ⟨a, d, hd⟩ := h
  refine ⟨a, join c d, ?_⟩
  intro x hx
  have he : Equivalent x (join c x) :=
    ⟨reduces_join_right c x,
      join_reduces (reduces_trans (reduces_join_left c d) hx) (reduces_refl x)⟩
  exact (hi he).trans (hd (reduces_trans (reduces_join_right c d) hx))

theorem partOne_of_stable_case (hf : Measurable f) (hi : TuringInvariant f)
    (hp : MeasurePreserving (fun p : Oracle × Oracle => join p.1 p.2)
      (fairCoin.prod fairCoin) fairCoin)
    (hd : Dichotomy f)
    (hs : ∀ g : Oracle → Oracle, Measurable g → TuringInvariant g →
      (∀ b, Stable g b) → ConstantOnCone g) :
    AboveIdentityOnCone f ∨ ConstantOnCone f := by
  rcases cone_alternative hf hi hp hd with h | ⟨c, hc⟩
  · exact Or.inl h
  · right
    exact constant_of_precomp hi (c := c) (hs (fun x => f (join c x))
      (hf.comp (measurable_join measurable_const measurable_id))
      (hi.comp_join c) (stabilize hi hc))

end Martin.RandomSlice
