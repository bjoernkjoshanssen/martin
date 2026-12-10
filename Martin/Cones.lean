module

public import Martin.Computability.Join
public import Martin.Computability.Topology

/-!
# Turing cones and the scope of the countable-to-one case

All relations in this file use the actual Mathlib-backed Turing reducibility
from `Martin.Computability.Oracle`. This module defines the Borel cone theorem
as a proposition and states the transfer lemma with an explicit proof argument.
`Martin.Determinacy.Cone` supplies that proof from Borel determinacy and effective
strategy coding; no determinacy principle is added as an axiom.
-/

@[expose] public section

namespace Martin

open _root_.Martin.Computability

/-- Mutual Turing reducibility of Boolean oracles. -/
def Equivalent (x y : Oracle) : Prop := Reduces x y ∧ Reduces y x

theorem equivalent_refl (x : Oracle) : Equivalent x x :=
  ⟨reduces_refl x, reduces_refl x⟩

theorem Equivalent.symm {x y : Oracle} (h : Equivalent x y) : Equivalent y x :=
  ⟨h.2, h.1⟩

theorem Equivalent.trans {x y z : Oracle} (hxy : Equivalent x y)
    (hyz : Equivalent y z) : Equivalent x z :=
  ⟨reduces_trans hxy.1 hyz.1, reduces_trans hyz.2 hxy.2⟩

/-- A map preserves Turing equivalence, without a uniformity assumption. -/
def TuringInvariant (f : Oracle → Oracle) : Prop :=
  ∀ ⦃x y⦄, Equivalent x y → Equivalent (f x) (f y)

/-- The Turing cone above its base. -/
def Cone (b : Oracle) : Set Oracle := {x | Reduces b x}

/-- A set contains all reals computing some fixed base. -/
def ContainsCone (s : Set Oracle) : Prop := ∃ b, Cone b ⊆ s

/-- A set meets every Turing cone. -/
def Cofinal (s : Set Oracle) : Prop := ∀ b, ∃ x ∈ s, Reduces b x

/-- Membership in a set depends only on Turing degree. -/
def InvariantSet (s : Set Oracle) : Prop :=
  ∀ ⦃x y⦄, Equivalent x y → (x ∈ s ↔ y ∈ s)

/-- Martin's Borel cone theorem, whose proof is supplied in `Martin.Determinacy.Cone`. -/
def BorelConeTheorem : Prop :=
  ∀ s, MeasurableSet s → InvariantSet s → ContainsCone s ∨ ContainsCone sᶜ

/-- The nonconstant alternative in Part I of Martin's conjecture. -/
def AboveIdentityOnCone (f : Oracle → Oracle) : Prop :=
  ContainsCone {x | Reduces x (f x)}

/-- Every literal fibre of a map is countable. -/
def CountableToOne (f : Oracle → Oracle) : Prop :=
  ∀ y, {x | f x = y}.Countable

/-- Every fibre restricted to the specified domain is countable. -/
def CountableToOneOn (f : Oracle → Oracle) (s : Set Oracle) : Prop :=
  ∀ y, {x | x ∈ s ∧ f x = y}.Countable

theorem measurableSet_cone (b : Oracle) : MeasurableSet (Cone b) :=
  reduces_measurable (fun _ => b) id measurable_const measurable_id

theorem invariantSet_cone (b : Oracle) : InvariantSet (Cone b) := by
  intro x y hxy
  exact ⟨fun hx => reduces_trans hx hxy.1, fun hy => reduces_trans hy hxy.2⟩

theorem containsCone_cofinal {s : Set Oracle} (hs : ContainsCone s) : Cofinal s := by
  obtain ⟨a, ha⟩ := hs
  intro b
  exact ⟨join a b, ha (reduces_join_left a b), reduces_join_right a b⟩

/-- Cofinality rules out the complementary-cone alternative. -/
theorem containsCone_of_cofinal (hcone : BorelConeTheorem) {s : Set Oracle}
    (hB : MeasurableSet s) (hI : InvariantSet s) (hcof : Cofinal s) :
    ContainsCone s := by
  rcases hcone s hB hI with hs | ⟨b, hb⟩
  · exact hs
  · obtain ⟨x, hx, hbx⟩ := hcof b
    exact False.elim ((hb hbx) hx)

/-- The set on which an invariant map computes its input is invariant. -/
theorem invariantSet_aboveIdentity {f : Oracle → Oracle} (hf : TuringInvariant f) :
    InvariantSet {x | Reduces x (f x)} := by
  intro x y hxy
  have hfxfy := hf hxy
  exact ⟨fun hx => reduces_trans hxy.2 (reduces_trans hx hfxfy.1),
    fun hy => reduces_trans hxy.1 (reduces_trans hy hfxfy.2)⟩

/-- The set on which a Borel map computes its input is Borel. -/
theorem measurableSet_aboveIdentity {f : Oracle → Oracle} (hf : Measurable f) :
    MeasurableSet {x | Reduces x (f x)} :=
  reduces_measurable id f measurable_id hf

theorem aboveIdentityOnCone_of_cofinal (hcone : BorelConeTheorem)
    {f : Oracle → Oracle} (hB : Measurable f) (hI : TuringInvariant f)
    (hcof : Cofinal {x | Reduces x (f x)}) : AboveIdentityOnCone f :=
  containsCone_of_cofinal hcone (measurableSet_aboveIdentity hB)
    (invariantSet_aboveIdentity hI) hcof

/-- Above-identity behaviour itself forces countable fibres on that domain. -/
theorem countableToOneOn_of_aboveIdentity {f : Oracle → Oracle} {s : Set Oracle}
    (hf : ∀ x ∈ s, Reduces x (f x)) : CountableToOneOn f s := by
  intro y
  apply (countable_reduces y).mono
  intro x hx
  exact hx.2 ▸ hf x hx.1

theorem AboveIdentityOnCone.countableToOneOn {f : Oracle → Oracle}
    (hf : AboveIdentityOnCone f) : ∃ b, CountableToOneOn f (Cone b) := by
  obtain ⟨b, hb⟩ := hf
  exact ⟨b, countableToOneOn_of_aboveIdentity (fun _ hx => hb hx)⟩

theorem CountableToOne.countableToOneOn {f : Oracle → Oracle} (hf : CountableToOne f)
    (s : Set Oracle) : CountableToOneOn f s := by
  intro y
  exact (hf y).mono (fun _ hx => hx.2)

/-- Precomposing with an injection preserves countable fibres. -/
theorem CountableToOne.comp_injective {f g : Oracle → Oracle} (hf : CountableToOne f)
    (hg : Function.Injective g) : CountableToOne (f ∘ g) := by
  intro y
  exact (hf y).preimage hg

theorem CountableToOne.comp_join {f : Oracle → Oracle} (hf : CountableToOne f)
    (b : Oracle) : CountableToOne (fun z => f (join b z)) :=
  hf.comp_injective (join_right_injective b)

/-- A countable-to-one restriction to a cone becomes a global map by joining its base. -/
theorem CountableToOneOn.comp_join {f : Oracle → Oracle} {b : Oracle}
    (hf : CountableToOneOn f (Cone b)) : CountableToOne (fun z => f (join b z)) := by
  intro y
  have hc : (join b ⁻¹' {x | x ∈ Cone b ∧ f x = y}).Countable :=
    (hf y).preimage (join_right_injective b)
  change {z | f (join b z) = y}.Countable
  apply hc.mono
  intro z hz
  change Reduces b (join b z) ∧ f (join b z) = y
  exact ⟨reduces_join_left b z, hz⟩

theorem TuringInvariant.comp_join {f : Oracle → Oracle} (hf : TuringInvariant f)
    (b : Oracle) : TuringInvariant (fun z => f (join b z)) := by
  intro x y hxy
  exact hf ⟨join_mono (reduces_refl b) hxy.1, join_mono (reduces_refl b) hxy.2⟩

/-- The inverse image of a countable set under a countable-to-one map is countable. -/
theorem CountableToOne.countable_preimage {f : Oracle → Oracle} (hf : CountableToOne f)
    {s : Set Oracle} (hs : s.Countable) : (f ⁻¹' s).Countable := by
  have hc : (⋃ y ∈ s, {x | f x = y}).Countable := hs.biUnion (fun y _ => hf y)
  apply hc.mono
  intro x hx
  exact Set.mem_iUnion.mpr ⟨f x, Set.mem_iUnion.mpr ⟨hx, rfl⟩⟩

/-- Cantor's diagonal argument for the Boolean oracle space. -/
theorem not_countable_oracle_univ : ¬ (Set.univ : Set Oracle).Countable := by
  intro h
  have : Countable Oracle := Set.countable_univ_iff.mp h
  obtain ⟨e, he⟩ := exists_surjective_nat Oracle
  obtain ⟨n, hn⟩ := he (fun k => !(e k k))
  have hdiag := congrFun hn n
  cases hbit : e n n <;> simp_all

/-- Every Turing cone is uncountable, witnessed by joining arbitrary reals to its base. -/
theorem not_countable_cone (b : Oracle) : ¬ (Cone b).Countable := by
  intro h
  have hc := h.preimage (join_right_injective b)
  have hpre : (join b ⁻¹' Cone b) = Set.univ := by
    ext z
    simp [Cone, reduces_join_left]
  rw [hpre] at hc
  exact not_countable_oracle_univ hc

/-- A countable-to-one map cannot be bounded by one degree throughout a cone. -/
theorem CountableToOne.not_bounded_on_cone {f : Oracle → Oracle} (hf : CountableToOne f)
    (b y : Oracle) : ¬ ∀ x ∈ Cone b, Reduces (f x) y := by
  intro h
  apply not_countable_cone b
  exact (hf.countable_preimage (countable_reduces y)).mono (fun x hx => h x hx)

/-- In particular the constant-in-degree alternative is excluded for countable-to-one maps. -/
theorem CountableToOne.not_constant_on_cone {f : Oracle → Oracle} (hf : CountableToOne f)
    (b y : Oracle) : ¬ ∀ x ∈ Cone b, Equivalent (f x) y := by
  intro h
  exact hf.not_bounded_on_cone b y (fun x hx => (h x hx).1)

end Martin
