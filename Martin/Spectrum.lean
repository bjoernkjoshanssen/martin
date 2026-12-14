module

public import Martin.Upward
public import Mathlib.Data.Finset.Sum

/-!
# Comparing Walsh events across different prefix lengths

Events are predicates on finite subsets of the natural numbers, so the
same event can be tested in words of different lengths. Changing the
lower endpoint is exact for events ignoring the deleted positions.
-/

@[expose] public section

namespace Martin.RandomSlice.Spectrum

open Martin.Walsh Martin.Computability Martin.Measure MeasureTheory
open Chain Escape SliceWalsh Upward

noncomputable section

abbrev Event := Finset ℕ → Prop

variable {Y : Oracle → Oracle} {r m n : ℕ}

open Classical in
def family (m : ℕ) (E : Event) := Finset.univ.filter fun S : Finset (Fin m) => E (raw S)

def mass (Y : Oracle → Oracle) (r m : ℕ) (E : Event) := energy Y r (family m E)

def amp (Y : Oracle → Oracle) (r : ℕ) (z : Oracle) (S : Finset (Fin m)) :=
  coeff (blockLaw Y r m (observation Y r z)) (walsh S)

def weight (Y : Oracle → Oracle) (r : ℕ) (S : Finset (Fin m)) :=
  ∫ z, amp Y r z S ^ 2 ∂fairCoin

theorem amp_total (hy : Measurable Y) (r m : ℕ) (z : Oracle) :
    ∑ S : Finset (Fin m), amp Y r z S ^ 2 = 1 :=
  total_energy _ ((blockLaw_spec hy r m).nonneg _) ((blockLaw_spec hy r m).total _)

theorem amp_meas (hy : Measurable Y) (r : ℕ) (S : Finset (Fin m)) :
    Measurable fun z => amp Y r z S := by
  have hp := blockLaw_spec hy r m
  unfold amp coeff
  apply Finset.measurable_sum
  intro i _
  exact (((hp.measurable i).comp hp.observation).div_const _).sqrt.mul_const _

theorem amp_int (hy : Measurable Y) (r : ℕ) (S : Finset (Fin m)) :
    Integrable (fun z => amp Y r z S ^ 2) fairCoin := by
  apply Integrable.of_bound ((amp_meas hy r S).pow_const 2).aestronglyMeasurable 1
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (Finset.single_le_sum (f := fun s => amp Y r z s ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ S)).trans_eq (amp_total hy r m z)

theorem nonneg (Y : Oracle → Oracle) (r : ℕ) (S : Finset (Fin m)) : 0 ≤ weight Y r S :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem total (hy : Measurable Y) (r m : ℕ) :
    ∑ S : Finset (Fin m), weight Y r S = 1 := by
  unfold weight
  rw [← integral_finsetSum _ (fun S _ => amp_int hy r S)]
  simp [amp_total hy]

theorem energy_sum (hy : Measurable Y) (r : ℕ) (A : Finset (Finset (Fin m))) :
    energy Y r A = ∑ S ∈ A, weight Y r S :=
  integral_finsetSum A (fun S _ => amp_int hy r S)

open Classical in
theorem mass_sum (hy : Measurable Y) (r m : ℕ) (E : Event) :
    mass Y r m E = ∑ S : Finset (Fin m), if E (raw S) then weight Y r S else 0 := by
  rw [mass, energy_sum hy, family, Finset.sum_filter]

def merge (m n : ℕ) : Finset (Fin m) × Finset (Fin n) ≃ Finset (Fin (m + n)) :=
  Finset.sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr

theorem merged (S : Finset (Fin m)) (T : Finset (Fin n)) :
    merge m n (S, T) = (S.disjSum T).map finSumFinEquiv.toEmbedding := rfl

theorem character (S : Finset (Fin m)) (T : Finset (Fin n)) :
    walsh (merge m n (S, T)) = combined S (walsh T) := by
  funext w
  rw [merged]
  unfold walsh
  rw [Finset.prod_map, Finset.prod_disjSum]
  rfl

theorem raw_merge (S : Finset (Fin m)) (T : Finset (Fin n)) (i : ℕ) :
    i ∈ raw (merge m n (S, T)) ↔ i ∈ raw S ∨ ∃ j ∈ raw T, m + j = i := by
  rw [merged]
  simp only [raw, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    cases j with
    | inl j => exact Or.inl ⟨j, by simpa using hj, rfl⟩
    | inr j => exact Or.inr ⟨j.val, ⟨j, by simpa using hj, rfl⟩, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨Sum.inl j, by simpa using hj, rfl⟩, rfl⟩
    · exact ⟨_, ⟨Sum.inr j, by simpa using hj, rfl⟩, rfl⟩

def Above (L : ℕ) (E : Event) : Prop :=
  ∀ S T, (∀ i ≥ L, i ∈ S ↔ i ∈ T) → (E S ↔ E T)

theorem marginal (hy : Measurable Y) (hr : r ≤ m) (T : Finset (Fin n)) :
    (∑ S, weight Y r (merge m n (S, T))) = ∑ S, weight Y m (merge m n (S, T)) := by
  unfold weight
  rw [← integral_finsetSum _ (fun S _ => amp_int hy r (merge m n (S, T))),
    ← integral_finsetSum _ (fun S _ => amp_int hy m (merge m n (S, T)))]
  simp_rw [amp, character, deletion hy hr (walsh T) (walsh_sq T),
    deletion hy (le_refl m) (walsh T) (walsh_sq T)]

theorem delete (hy : Measurable Y) (hr : r ≤ m) (hn : m ≤ n)
    {E : Event} (he : Above m E) : mass Y r n E = mass Y m n E := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hw (S : Finset (Fin m)) (T : Finset (Fin k)) :
      E (raw (merge m k (S, T))) ↔ E (raw (merge m k (∅, T))) := by
    apply he
    intro i hi
    rw [raw_merge, raw_merge, or_iff_right (fun h => hi.not_gt (raw_lt h)),
      or_iff_right (fun h => hi.not_gt (raw_lt h))]
  rw [mass_sum hy, mass_sum hy, ← Equiv.sum_comp (merge m k), ← Equiv.sum_comp (merge m k)
    (fun S => if E (raw S) then weight Y m S else 0), Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : E (raw (merge m k (∅, T)))
  · simp only [fun S => (hw S T).mpr h, ite_true]
    exact marginal hy hr T
  · simp only [fun S => mt (hw S T).mp h, ite_false]

end

end Martin.RandomSlice.Spectrum
