module

public import Martin.Predictor
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Finite prediction on a Borel conull domain

A measurable representative of an almost everywhere measurable function
agrees with the original function on a Borel conull set. Restricting to such
a set allows the existing finite predictor to apply without changing the
original oracles on its domain. The exceptional set is then lifted back to
the ambient space, including the null complement of the domain.
-/

@[expose] public section

namespace Martin

open MeasureTheory Set Martin.Computability

/-- An almost everywhere measurable function is measurable on a
measurable conull subspace of its original domain. -/
theorem exists_conull_measurable_restriction {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
    {f : X → Y} (hf : AEMeasurable f μ) :
    ∃ N : Set X, MeasurableSet N ∧ μ Nᶜ = 0 ∧
      Measurable (fun x : N => f x) := by
  have hnull : μ {x | f x ≠ hf.mk f x} = 0 := hf.ae_eq_mk
  obtain ⟨Z, hsub, hZ, hμZ⟩ := exists_measurable_superset_of_null hnull
  refine ⟨Zᶜ, hZ.compl, by simpa only [compl_compl] using hμZ, ?_⟩
  have heq : (fun x : (Zᶜ : Set X) => f x) =
      (fun x : (Zᶜ : Set X) => hf.mk f x) := by
    funext x
    exact not_not.mp fun hne => x.property (hsub hne)
  rw [heq]
  exact hf.measurable_mk.comp measurable_subtype_coe

/-- A Borel conull domain is sufficient for finite-prefix prediction. The
conclusion uses an ambient Borel exceptional set, so later pointwise decoder
arguments need no restriction or modification of their oracle functions. -/
theorem exists_finitePredictor_on_conull
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : MeasureTheory.Measure X} [IsFiniteMeasure μ]
    (n : ℕ) (D : X → Oracle) (B : Fin n → X → Oracle)
    (N : Set X) (hN : MeasurableSet N) (hNnull : μ Nᶜ = 0)
    (hD : Measurable (fun x : N => D x)) (hinj : Set.InjOn D N)
    (hB : ∀ i, Measurable (fun x : N => B i x))
    (hred : ∀ i x, x ∈ N → Reduces (B i x) (D x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : OracleCode) (U : Set X), MeasurableSet U ∧ μ.real U < ε ∧
      ∀ x, x ∉ U → ∀ (i : Fin n) (j : ℕ),
        OracleCode.eval (oracleFunction (D x)) Q (Nat.pair i.val j) =
          Part.some (bit (B i x j)) := by
  let : StandardBorelSpace N := hN.standardBorel
  let ν : MeasureTheory.Measure N := μ.comap (Subtype.val : N → X)
  have hemb : MeasurableEmbedding (Subtype.val : N → X) :=
    MeasurableEmbedding.subtype_coe hN
  obtain ⟨Q, V, hV, hsmall, hcorrect⟩ :=
    exists_finitePredictor (μ := ν) n (fun x : N => D x)
      (fun i (x : N) => B i x) hD
      (fun x y h => Subtype.ext (hinj x.property y.property h)) hB
      (fun i x => hred i x x.property) hε
  let U : Set X := Nᶜ ∪ (Subtype.val : N → X) '' V
  have hU : MeasurableSet U := hN.compl.union (hemb.measurableSet_image.2 hV)
  have hmeasure : μ U = ν V := by
    change μ (Nᶜ ∪ (Subtype.val : N → X) '' V) =
      (μ.comap (Subtype.val : N → X)) V
    rw [hemb.comap_apply]
    apply le_antisymm
    · exact (measure_union_le _ _).trans_eq (by rw [hNnull, zero_add])
    · exact measure_mono subset_union_right
  refine ⟨Q, U, hU, ?_, ?_⟩
  · simpa only [measureReal_def, hmeasure] using hsmall
  · intro x hx i j
    have hxN : x ∈ N := by
      by_contra h
      exact hx (Or.inl h)
    have hxV : (⟨x, hxN⟩ : N) ∉ V := by
      intro h
      exact hx (Or.inr ⟨⟨x, hxN⟩, h, rfl⟩)
    exact hcorrect ⟨x, hxN⟩ hxV i j

end Martin
