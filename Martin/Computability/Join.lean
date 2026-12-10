module

public import Martin.Computability.Oracle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Joins of Boolean oracles

The join interleaves the two characteristic functions at even and odd
coordinates. Its degree is the least upper bound for the repository's actual
Turing reducibility relation. The typed computation lemmas let later routing
and relative-randomness arguments query either component of a joined oracle.

The elementary join and reduction proofs are adapted from
`bjoernkjoshanssen/tt-auto`, commit
`3190d8d1a78e709297423d1343f68395127be5de`,
`OAI/Computability/DegreeRigidity/Computability/Joins.lean` (Apache-2.0).
No degree quotient or external project dependency is imported.
-/

@[expose] public section

namespace Martin.Computability

/-- The usual interleaving join of two Boolean oracles. -/
def join (A B : Oracle) (n : ℕ) : Bool :=
  if n.bodd then B (n / 2) else A (n / 2)

@[simp] theorem join_even (A B : Oracle) (n : ℕ) : join A B (2 * n) = A n := by
  simp [join, Nat.bodd_mul]

@[simp] theorem join_odd (A B : Oracle) (n : ℕ) : join A B (2 * n + 1) = B n := by
  simp [join, Nat.bodd_mul]
  congr 1
  omega

theorem reduces_join_left (A B : Oracle) : Reduces A (join A B) := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have ho : Nat.RecursiveIn {oracleFunction (join A B)} (oracleFunction (join A B)) :=
    .oracle _ (Set.mem_singleton _)
  have h := total_comp ho
    (total_primrec (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  change Nat.RecursiveIn {oracleFunction (join A B)} (fun n => Part.some (bit (A n)))
  simpa [oracleFunction] using h

theorem reduces_join_right (A B : Oracle) : Reduces B (join A B) := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have ho : Nat.RecursiveIn {oracleFunction (join A B)} (oracleFunction (join A B)) :=
    .oracle _ (Set.mem_singleton _)
  have h := total_comp ho (total_primrec
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)))
  change Nat.RecursiveIn {oracleFunction (join A B)} (fun n => Part.some (bit (B n)))
  simpa [oracleFunction] using h

private def selectPair (k : ℕ) : ℕ :=
  if (Nat.unpair k).1.bodd then (Nat.unpair (Nat.unpair k).2).2
  else (Nat.unpair (Nat.unpair k).2).1

private theorem selectPair_primrec : Primrec selectPair := by
  apply (Primrec.cond (Primrec.nat_bodd.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).of_eq
  intro n
  cases hb : (Nat.unpair n).1.bodd <;> simp [selectPair, hb]

/-- A joint computation uses no oracle beyond one computing both components. -/
theorem join_reduces {A B C : Oracle} (hA : Reduces A C) (hB : Reduces B C) :
    Reduces (join A B) C := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have hA' := (reduces_iff_recursiveIn _ _).mp hA
  have hB' := (reduces_iff_recursiveIn _ _).mp hB
  have hdiv : Nat.RecursiveIn {oracleFunction C} (fun n => Part.some (n / 2)) :=
    total_primrec (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
  have hp := total_pair (total_primrec Primrec.id)
    (total_pair (total_comp hA' hdiv) (total_comp hB' hdiv))
  have h := total_comp (total_primrec selectPair_primrec) hp
  apply Nat.RecursiveIn.of_eq h
  intro n
  simp only [selectPair, Nat.unpair_pair, oracleFunction, join, id_eq]
  by_cases hb : n.bodd = true <;> simp [hb]

/-- The join has the least-upper-bound property for actual Turing reductions. -/
theorem join_reduces_iff (A B C : Oracle) :
    Reduces (join A B) C ↔ Reduces A C ∧ Reduces B C :=
  ⟨fun h => ⟨reduces_trans (reduces_join_left A B) h,
    reduces_trans (reduces_join_right A B) h⟩, fun h => join_reduces h.1 h.2⟩

theorem join_mono {A B C D : Oracle} (hA : Reduces A C) (hB : Reduces B D) :
    Reduces (join A B) (join C D) :=
  join_reduces (reduces_trans hA (reduces_join_left C D))
    (reduces_trans hB (reduces_join_right C D))

theorem join_comm_reduces (A B : Oracle) : Reduces (join A B) (join B A) :=
  join_reduces (reduces_join_right B A) (reduces_join_left B A)

theorem join_assoc_reduces (A B C : Oracle) :
    Reduces (join (join A B) C) (join A (join B C)) := by
  apply join_reduces
  · exact join_reduces (reduces_join_left _ _)
      (reduces_trans (reduces_join_left B C) (reduces_join_right A (join B C)))
  · exact reduces_trans (reduces_join_right B C) (reduces_join_right A (join B C))

theorem join_assoc_reduces_reverse (A B C : Oracle) :
    Reduces (join A (join B C)) (join (join A B) C) := by
  apply join_reduces
  · exact reduces_trans (reduces_join_left A B) (reduces_join_left (join A B) C)
  · exact join_reduces
      (reduces_trans (reduces_join_right A B) (reduces_join_left (join A B) C))
      (reduces_join_right _ _)

theorem join_self_reduces (A : Oracle) : Reduces (join A A) A :=
  join_reduces (reduces_refl A) (reduces_refl A)

theorem join_zero_left_reduces (A : Oracle) : Reduces (join zeroOracle A) A :=
  join_reduces (zeroOracle_reduces A) (reduces_refl A)

theorem join_zero_right_reduces (A : Oracle) : Reduces (join A zeroOracle) A :=
  join_reduces (reduces_refl A) (zeroOracle_reduces A)

/-- Join is jointly continuous in its two oracles. -/
theorem continuous_join : Continuous (fun p : Oracle × Oracle => join p.1 p.2) := by
  apply continuous_pi
  intro n
  by_cases h : n.bodd = true
  · simp only [join, h]
    fun_prop
  · simp only [join, h]
    fun_prop

/-- Join of two measurable oracle families is measurable. -/
theorem measurable_join {X : Type*} [MeasurableSpace X]
    {A B : X → Oracle} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => join (A x) (B x)) :=
  continuous_join.measurable.comp (hA.prodMk hB)

/-- Fixing the left half of a join still leaves an injective map of reals. -/
theorem join_right_injective (A : Oracle) : Function.Injective (join A) := by
  intro B C h
  funext n
  have hn := congrFun h (2 * n + 1)
  simpa only [join_odd] using hn

end Martin.Computability
