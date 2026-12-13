module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.ByContra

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
    simp only [rep, dite_eq_left h]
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

/-- A permutation is bad if it loses more than a 1/e fraction of A. -/
def bad (A : Finset (Y × Z)) (e : ℕ) : Finset (Equiv.Perm (Y × Z)) :=
  univ.filter fun σ => A.card < e * (A.card - (A.image fun i => (σ i).1).card)

private theorem representatives (A : Finset (Y × Z)) (σ : Equiv.Perm (Y × Z)) :
    ∃ R ∈ A.powerset, R.card ≤ (A.image fun i => (σ i).1).card ∧ σ ∈ hits R (A \ R) := by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨a, _⟩
  · subst A
    exact ⟨∅, by simp, by simp, by simp [mem_hits]⟩
  let q := fun i => (σ i).1
  let pick (y : Y) := if h : ∃ i ∈ A, q i = y then h.choose else a
  have spec (y : Y) (hy : y ∈ A.image q) : pick y ∈ A ∧ q (pick y) = y := by
    have h := mem_image.mp hy
    simp only [pick, dite_eq_left h]
    exact h.choose_spec
  refine ⟨(A.image q).image pick, mem_powerset.mpr ?_, card_image_le, mem_hits.mpr ?_⟩
  · intro i hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
    exact (spec y hy).1
  · intro i hi
    have hm := mem_image_of_mem q (mem_sdiff.mp hi).1
    exact ⟨pick (q i), mem_image_of_mem pick hm, (spec _ hm).2.symm⟩

private theorem union_bound {α β : Type} [DecidableEq β] {S : Finset α} {F : α → Finset β}
    {E : Finset β} {C T : ℕ} (h : E ⊆ S.biUnion F)
    (hb : ∀ a ∈ S, (F a).card * C ≤ T) : E.card * C ≤ S.card * T := by
  calc
    _ ≤ (∑ a ∈ S, (F a).card) * C :=
      Nat.mul_le_mul_right _ ((card_le_card h).trans card_biUnion_le)
    _ = ∑ a ∈ S, (F a).card * C := sum_mul ..
    _ ≤ ∑ _a ∈ S, T := sum_le_sum hb
    _ = _ := by simp

/-- Union bound over sets of representatives. The proportion of bad
permutations is at most (2/M)^|A|, expressed without division. -/
theorem bad_bound (A : Finset (Y × Z)) {e M : ℕ} (hm : 0 < M)
    (hp : 0 < Aᶜ.card) (hb : M ^ e * (A.card * Fintype.card Z) ≤ Aᶜ.card) :
    (bad A e).card * M ^ A.card ≤ 2 ^ A.card * Fintype.card (Equiv.Perm (Y × Z)) := by
  classical
  let S := A.powerset.filter fun R => A.card < e * (A \ R).card
  have cover : bad A e ⊆ S.biUnion (fun R => hits R (A \ R)) := by
    intro σ hσ
    obtain ⟨R, hr, hsize, hhit⟩ := representatives A σ
    refine mem_biUnion.mpr ⟨R, mem_filter.mpr ⟨hr, ?_⟩, hhit⟩
    rw [card_sdiff_of_subset (mem_powerset.mp hr)]
    exact lt_of_lt_of_le (mem_filter.mp hσ).2 (Nat.mul_le_mul_left e (by omega))
  have hs : S.card ≤ 2 ^ A.card := by
    rw [← card_powerset]
    exact card_filter_le _ _
  refine le_trans (union_bound cover ?_) (Nat.mul_le_mul_right _ hs)
  intro R hR
  obtain ⟨hr, hlt⟩ := mem_filter.mp hR
  have he : M ^ A.card ≤ (M ^ e) ^ (A \ R).card := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hm hlt.le
  exact (Nat.mul_le_mul_left _ he).trans
    (hits_bound (mem_powerset.mp hr) sdiff_subset
      (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2) hp hb)

private theorem amplify {b T M D N k : ℕ} (hk : 1 ≤ k) (hn : 0 < N)
    (hs : b * M ^ k ≤ 2 ^ k * T) (hD : 2 ^ D * N ^ 3 ≤ M ^ D) :
    b ^ D * (N ^ k * N ^ 2) ≤ T ^ D := by
  have h : N ^ k * N ^ 2 ≤ (N ^ 3) ^ k := by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hn (by omega)
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < (2 ^ D) ^ k from Nat.pow_pos (Nat.pow_pos (by decide)))
  calc
    _ ≤ b ^ D * (N ^ 3) ^ k * (2 ^ D) ^ k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = b ^ D * (2 ^ D * N ^ 3) ^ k := by rw [mul_pow]; ring
    _ ≤ b ^ D * (M ^ D) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD k)
    _ = (b * M ^ k) ^ D := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm D k]
    _ ≤ (2 ^ k * T) ^ D := Nat.pow_le_pow_left hs D
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm D k, Nat.mul_comm]

omit [DecidableEq Z] in
/-- One fixed family works for every set of size at most K. The choice of
which member has a large image may depend on the set. -/
theorem exists_family {e M D K : ℕ} (hm : 0 < M) (hd : 0 < D)
    (hK : K < Fintype.card (Y × Z))
    (hb : M ^ e * (K * Fintype.card Z) ≤ Fintype.card (Y × Z) - K)
    (hD : 2 ^ D * Fintype.card (Y × Z) ^ 3 ≤ M ^ D) :
    ∃ π : Fin D → Equiv.Perm (Y × Z), ∀ A : Finset (Y × Z), A.card ≤ K →
      ∃ s, e * (A.card - (A.image fun i => (π s i).1).card) ≤ A.card := by
  classical
  let N := Fintype.card (Y × Z)
  let T := Fintype.card (Equiv.Perm (Y × Z))
  let fail := fun A : Finset (Y × Z) => Fintype.piFinset fun _ : Fin D => bad A e
  let sets := fun k => (univ : Finset (Y × Z)).powersetCard k
  let level := fun k => (sets k).biUnion fail
  have hn : 0 < N := Nat.zero_lt_of_lt hK
  have level_bound (k : ℕ) (hk : k ∈ Icc 1 K) : (level k).card * N ^ 2 ≤ T ^ D := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    have hsets : (sets k).card ≤ N ^ k := by
      unfold sets
      rw [card_powersetCard, card_univ]
      exact Nat.choose_le_pow _ _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < N ^ k from Nat.pow_pos hn)
    rw [mul_assoc, Nat.mul_comm (N ^ 2), Nat.mul_comm (T ^ D)]
    refine le_trans (union_bound (S := sets k) (F := fail) (Subset.refl _) ?_)
      (Nat.mul_le_mul_right _ hsets)
    intro A ha
    have heq := (mem_powersetCard.mp ha).2
    have hp : 0 < Aᶜ.card := by rw [card_compl, heq]; omega
    have hc : M ^ e * (A.card * Fintype.card Z) ≤ Aᶜ.card := by
      rw [card_compl, heq]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)).trans (hb.trans (by omega))
    have ha' := bad_bound A hm hp hc
    rw [heq] at ha'
    unfold fail
    rw [Fintype.card_piFinset_const]
    exact amplify h1 hn ha' hD
  let E := (Icc 1 K).biUnion level
  have hu : E.card * N ^ 2 ≤ K * T ^ D := by
    have hu' := union_bound (E := E) (S := Icc 1 K) (F := level) (Subset.refl _) level_bound
    simpa [Nat.card_Icc] using hu'
  have ht : 0 < T := Fintype.card_pos
  have hlt : E.card < (univ : Finset (Fin D → Equiv.Perm (Y × Z))).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    change E.card < T ^ D
    have hkn : K < N ^ 2 := lt_of_lt_of_le hK (by
      change N ≤ N ^ 2
      simpa using (Nat.pow_le_pow_right hn (by decide : 1 ≤ 2)))
    by_contra! h
    have hh := (Nat.mul_le_mul_right (N ^ 2) h).trans hu
    rw [Nat.mul_comm (T ^ D)] at hh
    exact hkn.not_ge (Nat.le_of_mul_le_mul_right hh (Nat.pow_pos ht))
  obtain ⟨π, _, hπ⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨π, ?_⟩
  intro A ha
  by_cases h0 : A.card = 0
  · exact ⟨⟨0, hd⟩, by simp [h0]⟩
  by_contra! h
  apply hπ
  refine mem_biUnion.mpr ⟨A.card, mem_Icc.mpr ⟨by omega, ha⟩, ?_⟩
  refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
  exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, h i⟩

omit [DecidableEq Z] in
/-- Leave at least p/u bits of slack in the exponent of the set size.
The number of permutations depends only on u and the loss denominator e. -/
theorem word_family {e u p k : ℕ} (he : 0 < e) (hu : 0 < u)
    (hp : (4 * e + 2) * u ≤ p) (hk : p ≤ (p - k) * u)
    (hy : Fintype.card Y = 2 ^ p) (hz : Fintype.card Z = 2 ^ (2 * p)) :
    ∃ π : Fin (9 * (2 * e * u)) → Equiv.Perm (Y × Z),
      ∀ A : Finset (Y × Z), A.card ≤ 2 ^ k →
        ∃ s, e * (A.card - (A.image fun i => (π s i).1).card) ≤ A.card := by
  let t := 2 * e * u
  let m := p / t + 2
  have ht : 0 < t := Nat.mul_pos (Nat.mul_pos (by decide) he) hu
  have hgap := Nat.le_of_mul_le_mul_right (hp.trans hk) hu
  have hdiv : 2 * (p / t * e) ≤ p - k := by
    apply Nat.le_of_mul_le_mul_right _ hu
    calc
      _ = t * (p / t) := by unfold t; ring
      _ ≤ p := Nat.mul_div_le p t
      _ ≤ _ := hk
  have hslack : m * e + k + 1 ≤ p := by
    unfold m
    rw [Nat.add_mul]
    omega
  have hsize : Fintype.card (Y × Z) = 2 ^ (3 * p) := by
    rw [Fintype.card_prod, hy, hz, ← pow_add, show p + 2 * p = 3 * p by omega]
  apply exists_family (M := 2 ^ m) (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide) ht)
  · rw [hsize]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  · rw [hsize, hz, ← pow_mul, ← pow_add, ← pow_add]
    have h : 2 ^ (m * e + (k + 2 * p)) + 2 ^ k ≤ (2 : ℕ) ^ (3 * p) := by
      calc
        _ ≤ 2 ^ (m * e + (k + 2 * p)) + 2 ^ (m * e + (k + 2 * p)) :=
          Nat.add_le_add (le_refl _) (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (m * e + (k + 2 * p) + 1) := by rw [pow_succ, Nat.mul_two]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [hsize, ← pow_mul, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hl : p ≤ t * (p / t) + t := by
      have := Nat.mod_add_div p t
      have := Nat.mod_lt p ht
      omega
    change 9 * t + 3 * p * 3 ≤ m * (9 * t)
    calc
      _ ≤ 9 * t + 3 * (t * (p / t) + t) * 3 := by omega
      _ = _ := by unfold m; ring

omit [Fintype Y] in
/-- The cardinality step in Proposition 7. A may initially be larger than K.
A uniform upper bound on every image lets us first rule out a K-subset. -/
theorem small_of_small_images {X I : Type} {q : I → X → Y} {K e m : ℕ}
    (expand : ∀ B : Finset X, B.card ≤ K →
      ∃ s, e * (B.card - (B.image (q s)).card) ≤ B.card)
    (gap : K < e * (K - m)) (A : Finset X) (small : ∀ s, (A.image (q s)).card ≤ m) :
    A.card < K ∧ e * (A.card - m) ≤ A.card := by
  have bound (B : Finset X) (h : B ⊆ A) (hk : B.card ≤ K) :
      e * (B.card - m) ≤ B.card := by
    obtain ⟨s, hs⟩ := expand B hk
    have hi : (B.image (q s)).card ≤ m := (card_le_card (image_subset_image h)).trans (small s)
    exact le_trans (Nat.mul_le_mul_left e (by omega)) hs
  have lt : A.card < K := by
    by_contra! h
    obtain ⟨B, hb, heq⟩ := exists_subset_card_eq h
    have := bound B hb heq.le
    rw [heq] at this
    exact gap.not_ge this
  exact ⟨lt, bound A (Subset.refl _) lt.le⟩

end Martin.RandomSlice.Expansion
