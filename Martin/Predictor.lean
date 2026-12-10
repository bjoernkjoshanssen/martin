module

public import Martin.Measure.Predictor
public import Martin.Computability.FiniteLookup
public import Martin.Computability.Tagged
public import Martin.Computability.PositionCoding
public import Martin.ShuffleContraction

/-!
# A single finite-table program for all shuffled children

Measurable pointwise reductions can be predicted by one finite prefix table.
Compiling that table produces a single actual oracle program, with a uniform
small exceptional set for all children and all their output bits.

The concrete tagged-shuffle application assumes a Borel label separating
points in each output fibre.  Constructing that label from countable fibres
is the remaining Lusin--Novikov step, not an axiom of this development.
-/

@[expose] public section

namespace Martin

open MeasureTheory _root_.Martin.Computability _root_.Martin.Combinatorics

/-- One fixed actual oracle program computes every member of a finite family
outside one small Borel set.  Pointwise reductions need not be uniform or
continuous; the finite prefix table and its program are constructed. -/
theorem exists_finitePredictor {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : MeasureTheory.Measure X} [IsFiniteMeasure μ]
    (n : ℕ) (D : X → Oracle) (B : Fin n → X → Oracle)
    (hD : Measurable D) (hinj : Function.Injective D)
    (hB : ∀ i, Measurable (B i))
    (hred : ∀ i x, Reduces (B i x) (D x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : OracleCode) (U : Set X), MeasurableSet U ∧ μ.real U < ε ∧
      ∀ x, x ∉ U → ∀ (i : Fin n) (j : ℕ),
        OracleCode.eval (oracleFunction (D x)) Q (Nat.pair i.val j) =
          Part.some (bit (B i x j)) := by
  obtain ⟨N, t, U, hU, hsmall, hcorrect⟩ :=
    Measure.exists_programTable_error_lt (μ := μ) n D B hD hinj hB hred hε
  obtain ⟨Q, hQ⟩ := OracleCode.exists_prefix_dispatch_code t
  refine ⟨Q, U, hU, hsmall, ?_⟩
  intro x hx i j
  exact (hQ (D x) i j).trans (congrFun (hcorrect x hx i) j)

/-- Evaluate `f` on the join of a fixed base with a coded row-column real. -/
def positionOutput (f : Oracle → Oracle) (b : Oracle) (z : Position → Bool) : Oracle :=
  f (join b (encodeCoordinates z))

theorem measurable_positionOutput {f : Oracle → Oracle} (hf : Measurable f) (b : Oracle) :
    Measurable (positionOutput f b) :=
  hf.comp (measurable_join measurable_const measurable_encodeCoordinates)

/-- Concrete shuffle effectiveness lets invariance transfer to the outputs. -/
theorem positionOutput_shuffle_equivalent {f : Oracle → Oracle}
    (hinv : TuringInvariant f) (b : Oracle) (s : Fin 64) (z : Position → Bool) :
    Equivalent (positionOutput f b (shuffleChild s z)) (positionOutput f b z) := by
  have h := encoded_positionShuffle_equivalent s z
  exact hinv ⟨join_mono (reduces_refl b) h.1, join_mono (reduces_refl b) h.2⟩

/-- Tag an output with the input's distinguished bit and a fibre label. -/
def taggedPositionOutput (f : Oracle → Oracle) (b : Oracle)
    (label : (Position → Bool) → ℕ) : (Position → Bool) → Oracle :=
  taggedOutput (fun z => z (0, 0)) label (positionOutput f b)

@[simp] theorem taggedPositionOutput_zero (f : Oracle → Oracle) (b : Oracle)
    (label : (Position → Bool) → ℕ) (z : Position → Bool) :
    taggedPositionOutput f b label z 0 = z (0, 0) :=
  taggedOutput_zero _ _ _ _

theorem taggedPositionOutput_equivalent (f : Oracle → Oracle) (b : Oracle)
    (label : (Position → Bool) → ℕ) (z : Position → Bool) :
    Equivalent (taggedPositionOutput f b label z) (positionOutput f b z) :=
  taggedOutput_equivalent _ _ _ _

theorem measurable_taggedPositionOutput {f : Oracle → Oracle} (hf : Measurable f)
    (b : Oracle) {label : (Position → Bool) → ℕ} (hlabel : Measurable label) :
    Measurable (taggedPositionOutput f b label) :=
  measurable_taggedOutput (measurable_pi_apply (0, 0)) hlabel
    (measurable_positionOutput hf b)

theorem taggedPositionOutput_injective (f : Oracle → Oracle) (b : Oracle)
    (label : (Position → Bool) → ℕ)
    (hsep : ∀ z w, label z = label w → positionOutput f b z = positionOutput f b w → z = w) :
    Function.Injective (taggedPositionOutput f b label) :=
  taggedOutput_injective _ _ _ hsep

theorem taggedPositionOutput_shuffle_reduces {f : Oracle → Oracle}
    (hinv : TuringInvariant f) (b : Oracle) (label : (Position → Bool) → ℕ)
    (s : Fin 64) (z : Position → Bool) :
    Reduces (taggedPositionOutput f b label (shuffleChild s z))
      (taggedPositionOutput f b label z) :=
  reduces_trans (taggedPositionOutput_equivalent f b label (shuffleChild s z)).1
    (reduces_trans (positionOutput_shuffle_equivalent hinv b s z).1
      (taggedPositionOutput_equivalent f b label z).2)

/-- The finite-table predictor for all 64 actual shuffled tagged outputs.
The fibre-separating Borel label is supplied explicitly; obtaining it from
countable fibres is the remaining descriptive-set-theoretic input. -/
theorem exists_tagged_shuffle_predictor (f : Oracle → Oracle)
    (hf : Measurable f) (hinv : TuringInvariant f) (b : Oracle)
    (label : (Position → Bool) → ℕ) (hlabel : Measurable label)
    (hsep : ∀ z w, label z = label w → positionOutput f b z = positionOutput f b w → z = w) :
    ∃ (Q : OracleCode) (U : Set (Position → Bool)),
      MeasurableSet U ∧ (coinMeasure Position).real U < 1 / 32 ∧
      ∀ z, z ∉ U → ∀ (s : Fin 64) (j : ℕ),
        OracleCode.eval (oracleFunction (taggedPositionOutput f b label z)) Q
          (Nat.pair s.val j) =
            Part.some (bit (taggedPositionOutput f b label (shuffleChild s z) j)) := by
  have hD := measurable_taggedPositionOutput hf b hlabel
  exact exists_finitePredictor (μ := coinMeasure Position) 64
    (taggedPositionOutput f b label)
    (fun s z => taggedPositionOutput f b label (shuffleChild s z))
    hD (taggedPositionOutput_injective f b label hsep)
    (fun s => hD.comp (measurable_shuffleChild s))
    (taggedPositionOutput_shuffle_reduces hinv b label) (by norm_num)

end Martin
