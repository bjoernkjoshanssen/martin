module

public import Martin.Computability.Topology
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable selection of oracle programs

For measurable families of source and target oracles, the indices of programs
computing the target from the source can be selected measurably.  Correctness
of a fixed program is Borel by `OracleCode.success_measurable`; choosing the
least correct index therefore gives a measurable natural-valued function.

This is the program-index component of Steifer's finite-table predictor.
The selected programs are the actual syntax whose evaluation is sound and
complete for Mathlib's Turing reducibility.
-/

@[expose] public section

namespace Martin.Computability.OracleCode

/-- Interpret a natural-number program index, using the zero program when the
number does not encode a well-formed syntax tree. -/
def decodeIndex (n : ℕ) : OracleCode :=
  (Encodable.decode n).getD .zero

@[simp] theorem decodeIndex_encode (c : OracleCode) :
    decodeIndex (Encodable.encode c) = c := by
  simp [decodeIndex]

/-- Every actual oracle program occurs in the natural-number indexing. -/
theorem decodeIndex_surjective : Function.Surjective decodeIndex :=
  fun c => ⟨Encodable.encode c, decodeIndex_encode c⟩

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise reducibility between measurable oracle families admits a
measurable choice of an actual program index. -/
theorem exists_measurable_program_index (A B : X → Oracle)
    (hA : Measurable A) (hB : Measurable B)
    (hred : ∀ x, Reduces (B x) (A x)) :
    ∃ e : X → ℕ, Measurable e ∧ ∀ x,
      eval (oracleFunction (A x)) (decodeIndex (e x)) = oracleFunction (B x) := by
  classical
  have hex (x : X) : ∃ n : ℕ,
      eval (oracleFunction (A x)) (decodeIndex n) = oracleFunction (B x) := by
    obtain ⟨c, hc⟩ := (turingReducible_iff_exists_code _ _).mp (hred x)
    exact ⟨Encodable.encode c, by simpa only [decodeIndex_encode] using hc⟩
  refine ⟨fun x => Nat.find (hex x), ?_, fun x => Nat.find_spec (hex x)⟩
  exact measurable_find hex (fun n => success_measurable (decodeIndex n) A B hA hB)

/-- A family of targets has a measurable tuple of correct program
indices, all using the same source oracle. -/
theorem exists_measurable_program_indices {ι : Type*}
    (A : X → Oracle) (B : ι → X → Oracle)
    (hA : Measurable A) (hB : ∀ i, Measurable (B i))
    (hred : ∀ i x, Reduces (B i x) (A x)) :
    ∃ e : X → ι → ℕ, Measurable e ∧ ∀ i x,
      eval (oracleFunction (A x)) (decodeIndex (e x i)) = oracleFunction (B i x) := by
  classical
  choose e he hcorrect using fun i =>
    exists_measurable_program_index A (B i) hA (hB i) (hred i)
  exact ⟨fun x i => e i x, Measurable.of_eval he, fun i x => hcorrect i x⟩

/-- Decode a finite tuple of natural program indices, using zero indices for
malformed tuple codes. -/
def decodeIndices (n k : ℕ) : Fin n → ℕ :=
  (Encodable.decode k).getD (fun _ => 0)

@[simp] theorem decodeIndices_encode {n : ℕ} (e : Fin n → ℕ) :
    decodeIndices n (Encodable.encode e) = e := by
  simp [decodeIndices]

/-- A finite family of pointwise reductions can be specified by one
measurable natural number, suitable for a finite-prefix lookup table. -/
theorem exists_measurable_program_tuple (n : ℕ)
    (A : X → Oracle) (B : Fin n → X → Oracle)
    (hA : Measurable A) (hB : ∀ i, Measurable (B i))
    (hred : ∀ i x, Reduces (B i x) (A x)) :
    ∃ e : X → ℕ, Measurable e ∧ ∀ i x,
      eval (oracleFunction (A x)) (decodeIndex (decodeIndices n (e x) i)) =
        oracleFunction (B i x) := by
  obtain ⟨e, he, hcorrect⟩ := exists_measurable_program_indices A B hA hB hred
  refine ⟨fun x => Encodable.encode (e x),
    (measurable_of_countable Encodable.encode).comp he, ?_⟩
  intro i x
  simpa only [decodeIndices_encode] using hcorrect i x

end Martin.Computability.OracleCode
