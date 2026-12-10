module

/-
Adapted from Sven Manthe's Apache-2.0 project
A-formalization-of-Borel-determinacy-in-Lean, commit
42bc874b2357ca7e7573b31854a0d09761e11e41.
Source: BorelDet/Basic/general.lean
-/

public import Mathlib.Order.CompleteSublattice
public import Martin.Determinacy.BorelDet.Basic.meta

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
-- Preserve the original ported proof layout.
set_option linter.style.multiGoal false
set_option linter.style.openClassical false
set_option linter.style.cases false
set_option linter.style.longLine false
set_option linter.style.induction false
set_option linter.style.show false

attribute [simp_lengths]
  List.length_append List.length_cons List.length_nil
  List.length_take List.length_drop List.length_map List.length_tail

variable {α β I : Type*} {γ : Type* → Type*} {a : α}

--used in gale stewart and undetermined
@[simp] lemma Nat.add_div' (k m n : ℕ) (h : n < k) : (k * m + n) / k = m := by
  apply Nat.div_eq_of_lt_le <;> linarith --omega instead of linarith fails for either subgoal
@[simp] lemma Nat.add_sub_sub_of_le {m n p : ℕ} (mn : m ≤ n) (np : n ≤ p) :
  (n - m) + (p - n) = p - m := by zify [mn, np, mn.trans np]; ring
@[simp] lemma div_add_self (n : ℕ) : (n + n) % 2 = 0 := by omega

lemma Set.hEq_of_image_eq {α} {A A' : Set α} (h : A = A') {B : Set A} {B' : Set A'}
  (h' : Subtype.val '' B = Subtype.val '' B') : HEq B B' := by
  subst h; rw [← Set.preimage_image_eq B Subtype.val_injective,
    ← Set.preimage_image_eq B' Subtype.val_injective, h']
--cf. exists_exists_eq_and
lemma exists_exists_and_eq {f : α → β} {p : β → Prop} :
    (∃ b, p b ∧ (∃ a, b = f a)) ↔ ∃ a, p (f a) := by aesop
lemma exists_exists_and_eq' {f : α → β} {p : β → Prop} {r : α → Prop} :
    (∃ b, p b ∧ (∃ a, r a ∧ b = f a)) ↔ ∃ a, r a ∧ p (f a) := by aesop
lemma Disjoint.subset_iff_empty {s t : Set α} (h : Disjoint s t) : s ⊆ t ↔ s ⊆ ∅ := by
  rw [Set.disjoint_iff_inter_eq_empty] at h
  constructor <;> intro h' x hx
  · exact h.subset ⟨hx, h' hx⟩
  · cases h' hx
lemma pairwiseDisjoint_iff {α : I → Type*} (f : ∀ i, α i → β) :
  Set.univ.PairwiseDisjoint (fun i ↦ Set.range (f i)) ↔ ∀ ⦃i x j y⦄, f i x = f j y → i = j := by
  constructor
  · intros h i x j y he; by_contra hne
    apply @h i trivial j trivial hne {f i x}
    · rintro _ rfl; use x
    · rintro _ rfl; use y; exact he.symm
    · rfl
  · intros h i _ j _ ij _ hi hj _ hx; obtain ⟨_, rfl⟩ := hi hx; obtain ⟨_, he⟩ := hj hx
    exact ij <| h he.symm

lemma sigma_eq {β : α → Sort*} {a a' : α} (h : a = a') {b : β a} :
  PSigma.mk a b = PSigma.mk a' (cast (by rw [h]) b : β a') := by
  subst h; rfl

-- The source file's cardinal-choice helpers serve only its unrelated
-- undetermined-game application and are not needed by Borel determinacy.
