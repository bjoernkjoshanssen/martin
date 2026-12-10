module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable labels from countable covers by injective pieces

The least index of a measurable covering piece gives a measurable natural
label. When the map is injective on each piece, equal labels separate points
within each fibre. This is the elementary interface between Lusin–Novikov
and the quantitative range theorem.
-/

@[expose] public section

namespace Martin.Descriptive

open MeasureTheory Set

/-- A countable measurable cover by sets of injectivity supplies a measurable
natural-valued label separating points within every fibre. -/
theorem exists_fibreLabel_of_measurable_cover {X Y : Type*} [MeasurableSpace X]
    (f : X → Y) (C : ℕ → Set X)
    (hC : ∀ n, MeasurableSet (C n))
    (hcover : ∀ x, ∃ n, x ∈ C n)
    (hinj : ∀ n, Set.InjOn f (C n)) :
    ∃ label : X → ℕ, Measurable label ∧
      ∀ x y, label x = label y → f x = f y → x = y := by
  classical
  refine ⟨fun x => Nat.find (hcover x), measurable_find hcover hC, ?_⟩
  intro x y hlabel hxy
  exact hinj (Nat.find (hcover x)) (Nat.find_spec (hcover x))
    (by simpa only [hlabel] using Nat.find_spec (hcover y)) hxy

/-- The same labeling construction for a countable family of measurable
injective pieces, as supplied by the continuous Lusin–Novikov dichotomy. -/
theorem exists_fibreLabel_of_countable_cover {X Y : Type*} [MeasurableSpace X]
    (f : X → Y) (S : Set (Set X)) (hS : S.Countable)
    (hcover : Set.univ ⊆ ⋃₀ S)
    (hmeas : ∀ C ∈ S, MeasurableSet C)
    (hinj : ∀ C ∈ S, Set.InjOn f C) :
    ∃ label : X → ℕ, Measurable label ∧
      ∀ x y, label x = label y → f x = f y → x = y := by
  classical
  obtain ⟨C, hC⟩ := (hS.insert ∅).exists_eq_range (Set.insert_nonempty ∅ S)
  have hmem (n : ℕ) : C n = ∅ ∨ C n ∈ S := by
    apply Set.mem_insert_iff.mp
    rw [hC]
    exact Set.mem_range_self n
  apply exists_fibreLabel_of_measurable_cover f C
  · intro n
    rcases hmem n with hn | hn
    · rw [hn]
      exact MeasurableSet.empty
    · exact hmeas _ hn
  · intro x
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp (hcover (Set.mem_univ x))
    have hs' : s ∈ Set.range C := by rw [← hC]; exact Set.mem_insert_of_mem _ hs
    obtain ⟨n, rfl⟩ := hs'
    exact ⟨n, hxs⟩
  · intro n
    rcases hmem n with hn | hn
    · rw [hn]
      exact Set.injOn_empty f
    · exact hinj _ hn

end Martin.Descriptive
