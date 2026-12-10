module

public import Martin.Measure.FiniteTable
public import Martin.Computability.ProgramSelection
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Finite-prefix prediction from an injective Borel observation

A Borel injection into Cantor space retains every countable-valued Borel
observable.  Lusin--Souslin gives a measurable extension of that observable
to the output space, where a finite prefix table predicts it with arbitrarily
small error.  Applying this to a measurable tuple of actual program indices
gives a finite table of programs for all children simultaneously.
-/

@[expose] public section

namespace Martin.Measure

open MeasureTheory
open Martin.Computability

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- A finite prefix of an injective Borel observation predicts any countable
Borel observable, outside an event of arbitrarily small measure. -/
theorem exists_observationTable_error_lt {α : Type*} [Countable α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : MeasureTheory.Measure X} [IsFiniteMeasure μ]
    (D : X → Oracle) (hD : Measurable D) (hinj : Function.Injective D)
    (H : X → α) (hH : Measurable H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (t : (Fin N → Bool) → α),
      μ.real {x | tableEval t (D x) ≠ H x} < ε := by
  have hemb := hD.measurableEmbedding hinj
  obtain ⟨h, hh, hext⟩ := hemb.exists_measurable_extend hH (fun _ => inferInstance)
  have hext' (x : X) : h (D x) = H x := congrFun hext x
  obtain ⟨N, t, ht⟩ := exists_countableTable_error_lt (μ := μ.map D) hh hε
  refine ⟨N, t, ?_⟩
  simpa only [measureReal_def, hemb.map_apply, Set.preimage_ofPred_eq, hext'] using ht

/-- The finite table can choose actual programs for a whole finite family of
target oracles.  All programs use the observation `D x` as their oracle, and
outside one small Borel error set all of them compute their entire targets. -/
theorem exists_programTable_error_lt
    {μ : MeasureTheory.Measure X} [IsFiniteMeasure μ]
    (n : ℕ) (D : X → Oracle) (B : Fin n → X → Oracle)
    (hD : Measurable D) (hinj : Function.Injective D)
    (hB : ∀ i, Measurable (B i))
    (hred : ∀ i x, Reduces (B i x) (D x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (t : (Fin N → Bool) → Fin n → OracleCode) (U : Set X),
      MeasurableSet U ∧ μ.real U < ε ∧ ∀ x, x ∉ U → ∀ i,
        OracleCode.eval (oracleFunction (D x)) (t (prefixBits N (D x)) i) =
          oracleFunction (B i x) := by
  obtain ⟨e, he, hcorrect⟩ :=
    OracleCode.exists_measurable_program_tuple n D B hD hB hred
  obtain ⟨N, t, ht⟩ := exists_observationTable_error_lt (μ := μ) D hD hinj e he hε
  let U : Set X := {x | tableEval t (D x) ≠ e x}
  refine ⟨N, (fun w i => OracleCode.decodeIndex (OracleCode.decodeIndices n (t w) i)),
    U, ?_, ht, ?_⟩
  · exact (measurableSet_eq_fun ((measurable_tableEval t).comp hD) he).compl
  · intro x hx i
    have hlookup : tableEval t (D x) = e x := not_not.mp hx
    change OracleCode.eval (oracleFunction (D x))
      (OracleCode.decodeIndex (OracleCode.decodeIndices n (tableEval t (D x)) i)) = _
    rw [hlookup]
    exact hcorrect i x

end Martin.Measure
