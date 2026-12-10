module

public import Mathlib.Data.Part
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# A strict majority of partial Boolean computations

At least 33 matching votes among 64 children determine a unique answer.
Undefined votes do not prevent a majority of the defined votes from returning.
This file gives the denotational specification used by the fair decoder.
-/

@[expose] public section

namespace Martin.Decoder

/-- The number of children whose partial computation returns the given bit. -/
noncomputable def voteCount (v : Fin 64 → Part Bool) (b : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s => b ∈ v s)).card

/-- The given bit receives a strict majority of the 64 votes. -/
def HasMajority (v : Fin 64 → Part Bool) (b : Bool) : Prop :=
  33 ≤ voteCount v b

/-- Two different bits cannot both receive 33 votes. -/
theorem hasMajority_unique {v : Fin 64 → Part Bool} {b c : Bool}
    (hb : HasMajority v b) (hc : HasMajority v c) : b = c := by
  classical
  by_contra hne
  have hd : Disjoint (Finset.univ.filter (fun s => b ∈ v s))
      (Finset.univ.filter (fun s => c ∈ v s)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    exact hne (Part.mem_unique (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2)
  have hcard := Finset.card_union_of_disjoint hd
  have hbound := Finset.card_le_card
    (show (Finset.univ.filter (fun s => b ∈ v s)) ∪
      (Finset.univ.filter (fun s => c ∈ v s)) ⊆ (Finset.univ : Finset (Fin 64))
      from Finset.subset_univ _)
  change 33 ≤ (Finset.univ.filter (fun s => b ∈ v s)).card at hb
  change 33 ≤ (Finset.univ.filter (fun s => c ∈ v s)).card at hc
  simp only [Finset.card_univ, Fintype.card_fin] at hbound
  omega

/-- A partial Boolean value is defined exactly when a bit has 33 votes. -/
noncomputable def majority (v : Fin 64 → Part Bool) : Part Bool where
  Dom := ∃ b, HasMajority v b
  get h := Classical.choose h

/-- The denotational majority returns a bit exactly when that bit has 33 votes. -/
theorem mem_majority_iff {v : Fin 64 → Part Bool} {b : Bool} :
    b ∈ majority v ↔ HasMajority v b := by
  change (∃ h : ∃ c, HasMajority v c, Classical.choose h = b) ↔ _
  constructor
  · rintro ⟨h, rfl⟩
    exact Classical.choose_spec h
  · intro hb
    let h : ∃ c, HasMajority v c := ⟨b, hb⟩
    exact ⟨h, hasMajority_unique (Classical.choose_spec h) hb⟩

/-- Any set of at least 33 children returning the same bit suffices, regardless
of the behavior of the remaining children. -/
theorem mem_majority_of_card_le {v : Fin 64 → Part Bool} {b : Bool}
    (S : Finset (Fin 64)) (hS : 33 ≤ S.card)
    (hv : ∀ s ∈ S, b ∈ v s) : b ∈ majority v := by
  classical
  apply mem_majority_iff.mpr
  exact hS.trans (Finset.card_le_card (fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, hv s hs⟩))

/-- Additional defined votes preserve any already established majority. -/
theorem majority_mono {v w : Fin 64 → Part Bool}
    (h : ∀ s b, b ∈ v s → b ∈ w s) {b : Bool} (hb : b ∈ majority v) :
    b ∈ majority w := by
  classical
  apply mem_majority_iff.mpr
  exact (mem_majority_iff.mp hb).trans (Finset.card_le_card (fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, h s b (Finset.mem_filter.mp hs).2⟩))

/-- Count matching votes in a finite approximation. -/
def optionVoteCount (v : Fin 64 → Option Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun s => v s = some b)).card

/-- The finite-stage majority test.  The two thresholds cannot both hold. -/
def majorityOption (v : Fin 64 → Option Bool) : Option Bool :=
  if 33 ≤ optionVoteCount v false then some false else
    if 33 ≤ optionVoteCount v true then some true else none

theorem hasMajority_coe_iff (v : Fin 64 → Option Bool) (b : Bool) :
    HasMajority (fun s => (v s : Part Bool)) b ↔ 33 ≤ optionVoteCount v b := by
  classical
  simp [HasMajority, voteCount, optionVoteCount, Option.mem_def]

/-- Exact specification of the computable finite-stage majority test. -/
theorem mem_majorityOption_iff {v : Fin 64 → Option Bool} {b : Bool} :
    b ∈ majorityOption v ↔ 33 ≤ optionVoteCount v b := by
  cases b
  · by_cases hf : 33 ≤ optionVoteCount v false <;> simp [majorityOption, hf]
  · by_cases hf : 33 ≤ optionVoteCount v false
    · have hn : ¬ 33 ≤ optionVoteCount v true := by
        intro ht
        have he := hasMajority_unique ((hasMajority_coe_iff v false).mpr hf)
          ((hasMajority_coe_iff v true).mpr ht)
        cases he
      simp [majorityOption, hf, hn]
    · by_cases ht : 33 ≤ optionVoteCount v true <;> simp [majorityOption, hf, ht]

/-- The finite-stage test is the same majority operation on defined option votes. -/
theorem majorityOption_spec {v : Fin 64 → Option Bool} {b : Bool} :
    b ∈ majorityOption v ↔ b ∈ majority (fun s => (v s : Part Bool)) :=
  mem_majorityOption_iff.trans ((hasMajority_coe_iff v b).symm.trans mem_majority_iff.symm)

/-- Every finite-stage answer is sound whenever each individual answer is sound. -/
theorem majorityOption_sound {v : Fin 64 → Part Bool} {w : Fin 64 → Option Bool}
    (h : ∀ s b, b ∈ w s → b ∈ v s) {b : Bool} (hb : b ∈ majorityOption w) :
    b ∈ majority v := by
  exact majority_mono (fun s c hc => h s c (Part.mem_coe.mp hc))
    (majorityOption_spec.mp hb)

end Martin.Decoder
