module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Counting prefix collisions for Section 5

Write a word as a prefix in Y and a suffix in Z. We need one good projection
per set, since Proposition 7 bounds the images under *all* projections.
The counting argument below uses transpositions in place of conditional
probabilities for sampling without replacement.
-/

@[expose] public section

namespace Martin.RandomSlice.Expansion

open Finset

variable {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

/-- Every member of L collides in its first coordinate with a representative in R. -/
def hits (R L : Finset (Y × Z)) : Finset (Equiv.Perm (Y × Z)) :=
  univ.filter fun σ => ∀ j ∈ L, ∃ r ∈ R, (σ j).1 = (σ r).1

private theorem mem_hits {R L : Finset (Y × Z)} {σ : Equiv.Perm (Y × Z)} :
    σ ∈ hits R L ↔ ∀ j ∈ L, ∃ r ∈ R, (σ j).1 = (σ r).1 := by
  simp only [hits, mem_filter, mem_univ, true_and]

/-- Swap i with a point x outside A. To undo the swap, the representative
and the old suffix determine the old image of i, hence the position x. -/
private theorem swap_bound {A R L : Finset (Y × Z)} {i : Y × Z}
    (hr : R ⊆ A) (hl : L ⊆ A) (hi : i ∉ R) (hil : i ∉ L) :
    (hits R (insert i L)).card * Aᶜ.card ≤
      (hits R L).card * (R.card * Fintype.card Z) := by
  let rep (σ : Equiv.Perm (Y × Z)) :=
    if h : ∃ r ∈ R, (σ i).1 = (σ r).1 then h.choose else i
  have spec (σ : Equiv.Perm (Y × Z)) (hs : σ ∈ hits R (insert i L)) :
      rep σ ∈ R ∧ (σ i).1 = (σ (rep σ)).1 := by
    have h := mem_hits.mp hs i (mem_insert_self _ _)
    simp only [rep, dif_pos h]
    exact h.choose_spec
  let turn (σ : Equiv.Perm (Y × Z)) (x : Y × Z) := (Equiv.swap i x).trans σ
  have fixed (σ : Equiv.Perm (Y × Z)) {x j : Y × Z} (hx : x ∈ Aᶜ)
      (hj : j ∈ A) (hne : j ≠ i) : turn σ x j = σ j := by
    have h : j ≠ x := fun e => mem_compl.mp hx (e ▸ hj)
    exact congrArg σ (Equiv.swap_apply_of_ne_of_ne hne h)
  let encode (p : Equiv.Perm (Y × Z) × (Y × Z)) :=
    (turn p.1 p.2, rep p.1, (p.1 i).2)
  rw [← card_univ (α := Z), ← card_product, ← card_product, ← card_product]
  apply card_le_card_of_injOn encode
  · rintro ⟨σ, x⟩ hp
    obtain ⟨hs, hx⟩ := mem_product.mp hp
    refine mem_product.mpr ⟨mem_hits.mpr ?_, mem_product.mpr ⟨(spec σ hs).1, mem_univ _⟩⟩
    intro j hj
    obtain ⟨r, hR, he⟩ := mem_hits.mp hs j (mem_insert_of_mem hj)
    refine ⟨r, hR, ?_⟩
    change (turn σ x j).1 = (turn σ x r).1
    rw [fixed σ hx (hl hj) (fun e => hil (e ▸ hj)),
      fixed σ hx (hr hR) (fun e => hi (e ▸ hR)), he]
  · rintro ⟨σ, x⟩ hp ⟨ρ, y⟩ hq he
    obtain ⟨hs, hx⟩ := mem_product.mp hp
    obtain ⟨ht, hy⟩ := mem_product.mp hq
    change (turn σ x, rep σ, (σ i).2) = (turn ρ y, rep ρ, (ρ i).2) at he
    obtain ⟨hturn, hrest⟩ := Prod.mk.inj he
    obtain ⟨hrep, hsuf⟩ := Prod.mk.inj hrest
    have old (π : Equiv.Perm (Y × Z)) {w : Y × Z} (hw : w ∈ Aᶜ)
        (hπ : π ∈ hits R (insert i L)) : (π i).1 = (turn π w (rep π)).1 := by
      obtain ⟨hm, heq⟩ := spec π hπ
      rw [fixed π hw (hr hm) (fun e => hi (e ▸ hm)), heq]
    have him : σ i = ρ i := Prod.ext (by rw [old σ hx hs, old ρ hy ht, hturn, hrep]) hsuf
    have hxy : x = y := by
      apply (turn ρ y).injective
      calc
        turn ρ y x = turn σ x x := by rw [hturn]
        _ = σ i := congrArg σ (Equiv.swap_apply_right i x)
        _ = ρ i := him
        _ = turn ρ y y := congrArg ρ (Equiv.swap_apply_right i y).symm
    subst y
    have hsr : σ = ρ := by
      apply Equiv.ext
      intro j
      obtain ⟨w, rfl⟩ := (Equiv.swap i x).surjective j
      exact congrArg (fun π : Equiv.Perm (Y × Z) => π w) hturn
    rw [hsr]

/-- Each forced collision saves a factor of B in the number of permutations. -/
theorem hits_bound {A R L : Finset (Y × Z)} {B : ℕ}
    (hr : R ⊆ A) (hl : L ⊆ A) (hd : Disjoint L R)
    (hp : 0 < Aᶜ.card) (hb : B * (A.card * Fintype.card Z) ≤ Aᶜ.card) :
    (hits R L).card * B ^ L.card ≤ Fintype.card (Equiv.Perm (Y × Z)) := by
  induction L using Finset.induction_on with
  | empty => simpa using card_le_univ (hits R ∅)
  | @insert i L hi ih =>
    obtain ⟨hn, hdis⟩ := disjoint_insert_left.mp hd
    have sub : L ⊆ A := (subset_insert _ _).trans hl
    have hstep := swap_bound hr sub hn hi
    have hB : B * (R.card * Fintype.card Z) ≤ Aᶜ.card :=
      (Nat.mul_le_mul_left B (Nat.mul_le_mul_right _ (card_le_card hr))).trans hb
    rw [card_insert_of_notMem hi, pow_succ]
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = (hits R (insert i L)).card * Aᶜ.card * (B * B ^ L.card) := by ring
      _ ≤ (hits R L).card * (R.card * Fintype.card Z) * (B * B ^ L.card) :=
        Nat.mul_le_mul_right _ hstep
      _ = (hits R L).card * B ^ L.card * (B * (R.card * Fintype.card Z)) := by ring
      _ ≤ _ := Nat.mul_le_mul (ih sub hdis) hB

end Martin.RandomSlice.Expansion
