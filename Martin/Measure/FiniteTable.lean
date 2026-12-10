module

public import Martin.Measure.Approximation
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Finite-prefix predictors for countable-valued Borel functions

For every finite Borel measure on Cantor space, a measurable natural-valued
function can be predicted with arbitrarily small error by a fixed finite table
reading a fixed finite prefix.  This is the measure-theoretic finite-table
lemma used to select the child programs in the majority decoder.
-/

@[expose] public section

namespace Martin.Measure

open MeasureTheory Set
open Martin.Computability
open scoped ENNReal symmDiff

/-- The first `N` bits of an oracle. -/
def prefixBits (N : ℕ) (y : Oracle) : Fin N → Bool := fun i => y i.val

/-- Read a finite table from the fixed prefix of an oracle. -/
def tableEval {α : Type*} {N : ℕ} (t : (Fin N → Bool) → α) (y : Oracle) : α :=
  t (prefixBits N y)

theorem measurable_prefixBits (N : ℕ) : Measurable (prefixBits N) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

theorem measurable_tableEval {α : Type*} [MeasurableSpace α] {N : ℕ}
    (t : (Fin N → Bool) → α) : Measurable (tableEval t) :=
  (measurable_of_finite t).comp (measurable_prefixBits N)

/-- Every measurable event has a finite Boolean prefix-table approximation. -/
theorem exists_boolTable_symmDiff_lt {μ : MeasureTheory.Measure Oracle}
    [IsFiniteMeasure μ] {B : Set Oracle} (hB : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (t : (Fin N → Bool) → Bool),
      μ.real ({y | tableEval t y = true} ∆ B) < ε := by
  classical
  obtain ⟨J, S, _hS, herr⟩ := exists_cylinder_measureReal_symmDiff_lt (μ := μ) hB hε
  let N := J.sup (fun i => i + 1)
  have hN (i : J) : i.val < N := by
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i.val) (Finset.le_sup i.property)
  let t : (Fin N → Bool) → Bool :=
    fun u => decide ((fun i : J => u ⟨i.val, hN i⟩) ∈ S)
  refine ⟨N, t, ?_⟩
  have heq : {y | tableEval t y = true} = cylinder J S := by
    ext y
    change decide (J.restrict y ∈ S) = true ↔ J.restrict y ∈ S
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  simpa only [heq] using herr

private theorem exists_nat_tail_measureReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [IsFiniteMeasure μ] {h : Ω → ℕ}
    (hh : Measurable h) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, μ.real {x | M ≤ h x} < ε := by
  let A : ℕ → Set Ω := fun M => {x | M ≤ h x}
  have hA (M : ℕ) : NullMeasurableSet (A M) μ :=
    (measurableSet_le measurable_const hh).nullMeasurableSet
  have hempty : (⋂ M, A M) = ∅ := by
    ext x
    simp only [mem_iInter, A, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hx
    exact Nat.not_succ_le_self _ (hx (h x + 1))
  obtain ⟨M, hM⟩ := exists_measure_iInter_lt hA (ENNReal.ofReal_pos.mpr hε)
    ⟨0, measure_ne_top μ _⟩ hempty
  have hsub : A M ⊆ ⋂ n ≤ M, A n := by
    intro x hx
    simp only [mem_iInter]
    intro n hn
    exact hn.trans hx
  have htail := (measure_mono hsub).trans_lt hM
  refine ⟨M, ?_⟩
  have ht := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr htail
  simpa only [measureReal_def, ENNReal.toReal_ofReal hε.le, A] using ht

/-- A natural-valued measurable function is predicted, outside arbitrarily
small error, by one fixed table reading one fixed finite prefix. -/
theorem exists_natTable_error_lt {μ : MeasureTheory.Measure Oracle}
    [IsFiniteMeasure μ] {h : Oracle → ℕ} (hh : Measurable h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (t : (Fin N → Bool) → ℕ),
      μ.real {y | tableEval t y ≠ h y} < ε := by
  classical
  obtain ⟨M, htail⟩ := exists_nat_tail_measureReal_lt (μ := μ) hh (half_pos hε)
  let δ : ℝ := ε / (2 * (M + 1 : ℕ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have happrox (k : Fin M) : ∃ (N : ℕ) (t : (Fin N → Bool) → Bool),
      μ.real ({y | tableEval t y = true} ∆ {y | h y = k.val}) < δ :=
    exists_boolTable_symmDiff_lt (measurableSet_eq_fun hh measurable_const) hδ
  choose d a ha using happrox
  let N := Finset.univ.sup d
  have hd (k : Fin M) : d k ≤ N := Finset.le_sup (Finset.mem_univ k)
  let t : (Fin N → Bool) → ℕ := fun u =>
    ∑ k : Fin M, if a k (fun i => u (Fin.castLE (hd k) i)) then k.val else 0
  let E : Fin M → Set Oracle := fun k =>
    {y | tableEval (a k) y = true} ∆ {y | h y = k.val}
  have hgood (y : Oracle) (hy : h y < M) (hE : y ∉ ⋃ k, E k) :
      tableEval t y = h y := by
    have heq (k : Fin M) : (a k (prefixBits (d k) y) = true) ↔ h y = k.val := by
      have hk : y ∉ E k := fun hmem => hE (mem_iUnion.mpr ⟨k, hmem⟩)
      simp only [E, tableEval, mem_symmDiff, mem_ofPred_eq] at hk
      tauto
    change (∑ k : Fin M, if a k (prefixBits (d k) y) then k.val else 0) = h y
    simp_rw [heq]
    have hk (k : Fin M) : h y = k.val ↔ k = ⟨h y, hy⟩ := by
      simpa only [Fin.ext_iff] using eq_comm
    simp_rw [hk]
    simp
  have hsubset : {y | tableEval t y ≠ h y} ⊆ {y | M ≤ h y} ∪ ⋃ k, E k := by
    intro y hy
    by_cases hM : M ≤ h y
    · exact Or.inl hM
    · right
      by_contra hE
      exact hy (hgood y (Nat.lt_of_not_ge hM) hE)
  have hsum : (∑ k : Fin M, μ.real (E k)) ≤ ε / 2 := by
    calc
      _ ≤ ∑ _k : Fin M, δ := Finset.sum_le_sum fun k _ => (ha k).le
      _ = M * δ := by simp
      _ ≤ ε / 2 := by
        dsimp [δ]
        have hden : (0 : ℝ) < 2 * (M + 1 : ℕ) := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hden]
        push_cast
        nlinarith
  refine ⟨N, t, ?_⟩
  calc
    _ ≤ μ.real ({y | M ≤ h y} ∪ ⋃ k, E k) := measureReal_mono hsubset
    _ ≤ μ.real {y | M ≤ h y} + μ.real (⋃ k, E k) := measureReal_union_le _ _
    _ ≤ μ.real {y | M ≤ h y} + ∑ k : Fin M, μ.real (E k) :=
      add_le_add le_rfl (measureReal_iUnion_fintype_le _)
    _ < ε := by linarith

/-- The predictor may take values in any countable measurable space with
measurable singletons, such as oracle program codes or finite tuples of codes. -/
theorem exists_countableTable_error_lt {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : MeasureTheory.Measure Oracle} [IsFiniteMeasure μ]
    {h : Oracle → α} (hh : Measurable h) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (t : (Fin N → Bool) → α),
      μ.real {y | tableEval t y ≠ h y} < ε := by
  classical
  let := Encodable.ofCountable α
  obtain ⟨N, t, ht⟩ := exists_natTable_error_lt (μ := μ)
    ((measurable_of_countable Encodable.encode).comp hh) hε
  let t' : (Fin N → Bool) → α := fun u =>
    (Encodable.decode (t u)).getD (h (fun _ => false))
  refine ⟨N, t', lt_of_le_of_lt (measureReal_mono ?_) ht⟩
  intro y hy
  change tableEval t' y ≠ h y at hy
  change tableEval t y ≠ Encodable.encode (h y)
  intro heq
  apply hy
  change (Encodable.decode (tableEval t y)).getD (h (fun _ => false)) = h y
  rw [heq, Encodable.encodek, Option.getD_some]

end Martin.Measure
