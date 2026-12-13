module

public import Martin.BlockLaw
public import Martin.Measure.WalshExpansion

/-!
# A binary alternative to the finite-torus argument

On one parity of positions add the opposite parity delayed by one or
three places, over the field of two elements. The dual operation inserts
a new first frequency. Its parity and distance to the first unchanged
frequency determine the move. This gives two disjoint copies of all
supports avoiding the first three bits.
-/

@[expose] public section

namespace Martin.RandomSlice.BinaryGap

open Martin.Computability Martin.Walsh Martin.Combinatorics MeasureTheory
open scoped symmDiff

abbrev Support := NonemptySupport ℕ
abbrev Move := Fin 2 × Bool

def lag (b : Bool) : ℕ := if b then 3 else 1

def active (s : Move) (i : ℕ) : Prop := i % 2 = s.1.val ∧ lag s.2 ≤ i

instance (s : Move) (i : ℕ) : Decidable (active s i) := by unfold active; infer_instance

theorem inactive (s : Move) {i : ℕ} (h : active s i) :
    (i - lag s.2) % 2 ≠ s.1.val := by
  rcases s with ⟨r, b⟩
  cases b <;> simp [active, lag] at * <;> omega

def shear (s : Move) (z : Oracle) (i : ℕ) : Bool :=
  if active s i then Bool.xor (z i) (z (i - lag s.2)) else z i

theorem shear_involutive (s : Move) : Function.Involutive (shear s) := by
  intro z
  funext i
  by_cases h : active s i
  · have hn : ¬ active s (i - lag s.2) := fun h' => inactive s h h'.1
    simp [shear, h, hn]
  · simp [shear, h]

def extra (s : Move) (S : Finset ℕ) :=
  (S.filter (active s)).image (fun i => i - lag s.2)

def dual (s : Move) (S : Finset ℕ) := S ∆ extra s S

theorem unchanged (s : Move) (S : Finset ℕ) {i : ℕ} (h : i % 2 = s.1.val) :
    i ∈ dual s S ↔ i ∈ S := by
  have hn : i ∉ extra s S := by
    intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact inactive s (Finset.mem_filter.mp hj).2 h
  simp [dual, Finset.mem_symmDiff, hn]

theorem dual_involutive (s : Move) : Function.Involutive (dual s) := by
  intro S
  have hf : (dual s S).filter (active s) = S.filter (active s) := by
    ext i
    by_cases h : active s i
    · simp [h, unchanged s S h.1]
    · simp [h]
  have he : extra s (dual s S) = extra s S := by unfold extra; rw [hf]
  rw [dual, he, dual]
  ext i
  simp only [Finset.mem_symmDiff]
  tauto

def act (s : Move) : Support ↪ Support where
  toFun S := ⟨dual s S.val, Finset.nonempty_iff_ne_empty.mpr (by
    intro h
    have he : dual s ∅ = ∅ := by simp [dual, extra]
    exact S.property.ne_empty ((dual_involutive s).injective (h.trans he.symm)))⟩
  inj' := fun _ _ h => Subtype.ext ((dual_involutive s).injective (congrArg Subtype.val h))

def first (S : Support) := S.val.min' S.property

theorem first_mem (S : Support) : first S ∈ S.val := Finset.min'_mem _ _

theorem first_le (S : Support) {i : ℕ} (h : i ∈ S.val) : first S ≤ i :=
  Finset.min'_le _ _ h

def direction (S : Support) : Fin 2 := ⟨first S % 2, Nat.mod_lt _ (by decide)⟩

def child (S : Support) (b : Bool) := act (direction S, b) S

theorem child_first (S : Support) (b : Bool) (h : 3 ≤ first S) :
    first (child S b) = first S - lag b := by
  have hd : lag b ≤ 3 := by cases b <;> decide
  have hp : 0 < lag b := by cases b <;> decide
  apply le_antisymm
  · apply first_le
    apply Finset.mem_symmDiff.mpr
    exact Or.inr ⟨Finset.mem_image.mpr ⟨first S, Finset.mem_filter.mpr
      ⟨first_mem S, rfl, hd.trans h⟩, rfl⟩, fun hx => by have := first_le S hx; omega⟩
  · have hm := first_mem (child S b)
    rcases Finset.mem_symmDiff.mp hm with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact (Nat.sub_le _ _).trans (first_le S hu)
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hu
    rw [← he]
    exact Nat.sub_le_sub_right (first_le S (Finset.mem_filter.mp hj).1) _

theorem child_unique {S T : Support} {b c : Bool} (hs : 3 ≤ first S) (ht : 3 ≤ first T)
    (h : child S b = child T c) : S = T ∧ b = c := by
  have eq := congrArg first h
  rw [child_first S b hs, child_first T c ht] at eq
  have hr : direction S = direction T := by
    apply Fin.ext
    change first S % 2 = first T % 2
    cases b <;> cases c <;> simp [lag] at eq <;> omega
  have hst : first S ≤ first T := by
    apply first_le
    rw [← unchanged (direction S, b) S (i := first T) (congrArg Fin.val hr.symm)]
    change first T ∈ (child S b).val
    rw [h]
    exact (unchanged (direction T, c) T rfl).mpr (first_mem T)
  have hts : first T ≤ first S := by
    apply first_le
    rw [← unchanged (direction T, c) T (i := first S) (congrArg Fin.val hr)]
    change first S ∈ (child T c).val
    rw [← h]
    exact (unchanged (direction S, b) S rfl).mpr (first_mem S)
  have hbc : b = c := by cases b <;> cases c <;> simp [lag] at * <;> omega
  unfold child at h
  rw [hr, hbc] at h
  exact ⟨(act _).injective h, hbc⟩

end Martin.RandomSlice.BinaryGap
