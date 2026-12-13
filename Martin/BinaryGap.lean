module

public import Martin.BlockLaw
public import Martin.Decoder.RowFlipEffective
public import Martin.Measure.FiniteVariance
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

abbrev Coeff := Support →₀ ℝ

private theorem partial_energy (φ : Coeff) (A : Finset Support) :
    (∑ S ∈ A, φ S ^ 2) ≤ energy φ := by
  classical
  calc
    _ ≤ ∑ S ∈ A ∪ φ.support, φ S ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = energy φ := by
      symm
      exact Finset.sum_subset Finset.subset_union_right fun S _ h => by
        simp [Finsupp.notMem_support_iff.mp h]

noncomputable def copies (φ : Coeff) (S : Support) : ℝ :=
  if 3 ≤ first S then ∑ b : Bool, φ (child S b) ^ 2 else 0

theorem copies_le (φ : Coeff) : (∑ S ∈ φ.support, copies φ S) ≤ energy φ := by
  classical
  let A := φ.support.filter fun S => 3 ≤ first S
  let f := fun p : Support × Bool => child p.1 p.2
  let pairs : Finset (Support × Bool) := A ×ˢ Finset.univ
  have hinj : Set.InjOn f pairs := by
    rintro ⟨S, b⟩ hS ⟨T, c⟩ hT he
    have hs := (Finset.mem_filter.mp (Finset.mem_product.mp hS).1).2
    have ht := (Finset.mem_filter.mp (Finset.mem_product.mp hT).1).2
    exact Prod.ext (child_unique hs ht he).1 (child_unique hs ht he).2
  have h := partial_energy φ (pairs.image f)
  rw [Finset.sum_image hinj] at h
  unfold pairs at h
  rw [Finset.sum_product] at h
  simpa only [copies, ← Finset.sum_filter, A, f] using h

noncomputable def diff (s : Move) (φ : Coeff) := φ - φ.embDomain (act s)

noncomputable def edge (i : Fin 3) (φ : Coeff) :=
  φ.filter fun S => i.val ∈ S.val

theorem diff_apply (s : Move) (φ : Coeff) (S : Support) :
    diff s φ S = φ S - φ (act s S) := by
  have h : act s (act s S) = S := Subtype.ext (dual_involutive s S.val)
  have he := Finsupp.embDomain_apply_self (act s) φ (act s S)
  rw [h] at he
  rw [diff, Finsupp.sub_apply, he]

private theorem local_bound (φ : Coeff) (S : Support) :
    6 * φ S ^ 2 ≤ 4 * copies φ S + 12 * (∑ s : Move, diff s φ S ^ 2) +
      6 * (∑ i : Fin 3, edge i φ S ^ 2) := by
  have hd : 0 ≤ ∑ s : Move, diff s φ S ^ 2 := by positivity
  have he : 0 ≤ ∑ i : Fin 3, edge i φ S ^ 2 := by positivity
  unfold copies
  split
  · have h : (∑ b : Bool, diff (direction S, b) φ S ^ 2) ≤
        ∑ s : Move, diff s φ S ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun r : Fin 2 => ∑ b : Bool, diff (r, b) φ S ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ (direction S))
    have hlocal (b : Bool) : 3 * φ S ^ 2 ≤
        4 * φ (child S b) ^ 2 + 12 * diff (direction S, b) φ S ^ 2 := by
      rw [diff_apply]
      unfold child
      nlinarith [sq_nonneg (3 * φ S - 4 * φ (act (direction S, b) S))]
    rw [Fintype.sum_bool] at h ⊢
    linarith [hlocal true, hlocal false]
  · rename_i hn
    let i : Fin 3 := ⟨first S, by omega⟩
    have hi : edge i φ S = φ S := by
      simp [edge, i, first_mem]
    have h := Finset.single_le_sum (f := fun j : Fin 3 => edge j φ S ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hi] at h
    linarith

/-- A spectral gap on the nonconstant coefficients, independent of dimension. -/
theorem energy_gap (φ : Coeff) :
    energy φ ≤ 6 * (∑ s : Move, energy (diff s φ)) + 3 * ∑ i : Fin 3, energy (edge i φ) := by
  have bound {ι : Type} [Fintype ι] (D : ι → Coeff) :
      (∑ S ∈ φ.support, ∑ i, D i S ^ 2) ≤ ∑ i, energy (D i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => partial_energy _ _
  have h := Finset.sum_le_sum (s := φ.support) fun S _ => local_bound φ S
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  change 6 * energy φ ≤ _ at h
  linarith [copies_le φ, bound (fun s => diff s φ), bound (fun i => edge i φ)]

private theorem walsh_xor (S T : Finset ℕ) (z : Oracle) :
    walsh (S ∆ T) z = walsh S z * walsh T z := by
  have aux (A : Finset ℕ) (h : A ⊆ S ∪ T) :
      walsh A z = ∏ i ∈ S ∪ T, if i ∈ A then sign (z i) else 1 := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr h]
    rfl
  rw [aux (S ∆ T) (by intro i hi; simp only [Finset.mem_symmDiff] at hi;
                       exact Finset.mem_union.mpr (by tauto)),
      aux S Finset.subset_union_left, aux T Finset.subset_union_right, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [Finset.mem_symmDiff, hs, ht, ← sq]

private theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem walsh_shear (S : Finset ℕ) (s : Move) (z : Oracle) :
    walsh S (shear s z) = walsh (dual s S) z := by
  have hinj : Set.InjOn (fun i => i - lag s.2) (S.filter (active s) : Finset ℕ) := by
    intro i hi j hj he
    have h₁ := (Finset.mem_filter.mp hi).2.2
    have h₂ := (Finset.mem_filter.mp hj).2.2
    dsimp at he
    omega
  rw [dual, walsh_xor, extra]
  unfold walsh
  rw [Finset.prod_image hinj, Finset.prod_filter, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    by_cases h : active s i <;> simp [shear, h, sign_xor]

def flip (i : Fin 3) (z : Oracle) (j : ℕ) := if j = i.val then !z j else z j

theorem walsh_flip (S : Finset ℕ) (i : Fin 3) (z : Oracle) :
    walsh S (flip i z) = if i.val ∈ S then -walsh S z else walsh S z := by
  have h (j : ℕ) : sign (flip i z j) = sign (z j) * (if j = i.val then -1 else 1) := by
    by_cases he : j = i.val
    · subst j
      cases hz : z i.val <;> simp [flip, hz]
    · simp [flip, he]
  unfold walsh
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp [mul_ite]

theorem expansion_diff (s : Move) (φ : Coeff) (z : Oracle) :
    expansion (diff s φ) z = expansion φ z - expansion φ (shear s z) := by
  unfold diff expansion
  rw [Finsupp.sum_sub_index (by intros; ring), Finsupp.sum_embDomain]
  simp_rw [walsh_shear]
  rfl

theorem expansion_edge (i : Fin 3) (φ : Coeff) (z : Oracle) :
    expansion φ z - expansion φ (flip i z) = 2 * expansion (edge i φ) z := by
  classical
  unfold edge expansion Finsupp.sum
  rw [← Finset.sum_sub_distrib, Finsupp.support_filter, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  simp only [walsh_flip, Finsupp.filter_apply]
  split <;> ring

/-- Every centred Walsh polynomial has a uniform gap for seven explicit maps. -/
theorem polynomial_gap (φ : Coeff) :
    (∫ z, expansion φ z ^ 2 ∂fairCoin) ≤
      6 * (∑ s : Move, ∫ z, (expansion φ z - expansion φ (shear s z)) ^ 2 ∂fairCoin) +
      3 / 4 * ∑ i : Fin 3, ∫ z, (expansion φ z - expansion φ (flip i z)) ^ 2 ∂fairCoin := by
  have hs (s : Move) : (∫ z, (expansion φ z - expansion φ (shear s z)) ^ 2 ∂fairCoin) =
      energy (diff s φ) := by
    simp_rw [← expansion_diff]
    exact integral_expansion_sq _
  have he (i : Fin 3) : (∫ z, (expansion φ z - expansion φ (flip i z)) ^ 2 ∂fairCoin) =
      4 * energy (edge i φ) := by
    simp_rw [expansion_edge, mul_pow]
    rw [integral_const_mul]
    change (2 : ℝ) ^ 2 * (∫ z, expansion (edge i φ) z ^ 2 ∂coinMeasure ℕ) = _
    rw [integral_expansion_sq]
    ring
  simp_rw [hs, he]
  rw [← Finset.mul_sum]
  have h : (∫ z, expansion φ z ^ 2 ∂fairCoin) = energy φ := integral_expansion_sq _
  rw [h]
  linarith [energy_gap φ]

/-- The same bound for every finite-coordinate observable. -/
theorem cylinder_gap (J : Finset ℕ) (g : (J → Bool) → ℝ)
    (hmean : (∫ z, g (J.restrict z) ∂fairCoin) = 0) :
    (∫ z, g (J.restrict z) ^ 2 ∂fairCoin) ≤
      6 * (∑ s : Move, ∫ z, (g (J.restrict z) - g (J.restrict (shear s z))) ^ 2 ∂fairCoin) +
      3 / 4 * ∑ i : Fin 3, ∫ z, (g (J.restrict z) - g (J.restrict (flip i z))) ^ 2 ∂fairCoin := by
  obtain ⟨φ, hφ⟩ := exists_expansion_of_cylinder_mean_zero J g hmean
  simpa only [hφ] using polynomial_gap φ

open Martin.Measure

private theorem prefix_of_involution (T : Oracle → Oracle) (ht : Function.Involutive T)
    (n : ℕ) (hc : ∀ x y, prefixBits n x = prefixBits n y →
      prefixBits n (T x) = prefixBits n (T y)) : PermutesPrefix T n := by
  let pad := fun w : Word n => fun j : ℕ => if h : j < n then w ⟨j, h⟩ else false
  let f := fun w => prefixBits n (T (pad w))
  have hpad (w : Word n) : prefixBits n (pad w) = w := by
    funext j
    simp [prefixBits, pad]
  have hf (z : Oracle) : f (prefixBits n z) = prefixBits n (T z) :=
    hc _ _ (hpad _)
  have hinv : Function.Involutive f := by
    intro w
    change f (prefixBits n (T (pad w))) = w
    rw [hf, ht (pad w), hpad]
  exact ⟨⟨f, f, hinv, hinv⟩, hf⟩

theorem shear_prefix (s : Move) (n : ℕ) : PermutesPrefix (shear s) n := by
  apply prefix_of_involution _ (shear_involutive s)
  intro x y h
  funext i
  have he (j : ℕ) (hj : j < n) : x j = y j := congrFun h ⟨j, hj⟩
  simp only [prefixBits, shear, he i i.isLt, he (i.val - lag s.2) (by omega)]

theorem flip_involutive (i : Fin 3) : Function.Involutive (flip i) := by
  intro z
  funext j
  by_cases h : j = i.val <;> simp [flip, h]

theorem flip_prefix (i : Fin 3) (n : ℕ) : PermutesPrefix (flip i) n := by
  apply prefix_of_involution _ (flip_involutive i)
  intro x y h
  funext j
  have he : x j = y j := congrFun h j
  simp only [prefixBits, flip, he]

open Martin.Decoder

theorem shear_reduces (s : Move) (z : Oracle) : Reduces (shear s z) z := by
  let g := fun i => if active s i then some (i - lag s.2) else none
  have ha : PrimrecPred (active s) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const s.1.val)).and (Primrec.nat_le.comp (Primrec.const (lag s.2)) Primrec.id)
  have hg : Primrec g :=
    Primrec.ite ha (Primrec.option_some.comp
      (Primrec.nat_sub.comp Primrec.id (Primrec.const (lag s.2)))) (Primrec.const none)
  have he : shear s z = xorOracle z (optionReindex z g) := by
    funext i
    by_cases h : active s i <;> simp [shear, xorOracle, optionReindex, g, h]
  rw [he]
  exact reduces_trans (xorOracle_reduces_join _ _)
    (join_reduces (reduces_refl _) (optionReindex_reduces z hg))

def mask (i : Fin 3) (j : ℕ) := decide (j = i.val)

theorem flip_eq (i : Fin 3) : flip i = fun z => xorOracle z (mask i) := by
  funext z j
  by_cases h : j = i.val <;> simp [flip, xorOracle, mask, h]

theorem flip_reduces (i : Fin 3) (z : Oracle) : Reduces (flip i z) z := by
  have hm : Primrec (mask i) := (Primrec.eq.comp Primrec.id (Primrec.const i.val)).decide
  have hr : Reduces (mask i) z :=
    (reduces_iff_recursiveIn _ _).mpr (total_primrec (bit_primrec.comp hm))
  rw [flip_eq]
  exact reduces_trans (xorOracle_reduces_join _ _) (join_reduces (reduces_refl _) hr)

theorem flip_preserves (i : Fin 3) : MeasurePreserving (flip i) fairCoin fairCoin := by
  rw [flip_eq]
  exact measurePreserving_coordinateXor (mask i)

theorem shear_preserves (s : Move) : MeasurePreserving (shear s) fairCoin fairCoin := by
  classical
  have hm : Measurable (shear s) := by
    apply Measurable.of_eval
    intro i
    by_cases h : active s i
    · simp only [shear, h, ite_true]
      have hp : Measurable (fun z : Oracle => (z i, z (i - lag s.2))) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply _)
      exact (measurable_of_finite (fun p : Bool × Bool => Bool.xor p.1 p.2)).comp hp
    · simp only [shear, h, ite_false]
      exact measurable_pi_apply _
  refine ⟨hm, ?_⟩
  apply MeasureTheory.Measure.eq_infinitePi
  intro J t ht
  let B : Set Oracle := Set.pi (↑J) t
  have hb : MeasurableSet B := MeasurableSet.pi J.countable_toSet (fun i _ => ht i)
  let D := {w : J → Bool | ∀ i : J, w i ∈ t i}
  let g := fun w => D.indicator (fun _ => (1 : ℝ)) w - fairCoin.real B
  have he (z : Oracle) : g (J.restrict z) =
      B.indicator (fun _ => (1 : ℝ)) z - fairCoin.real B := by
    have h : J.restrict z ∈ D ↔ z ∈ B :=
      ⟨fun hx i hi => hx ⟨i, hi⟩, fun hx i => hx i i.property⟩
    simp only [g, Set.indicator, h]
  have hz : (∫ z, g (J.restrict z) ∂fairCoin) = 0 := by
    simpa only [he] using integral_centered_indicator (μ := fairCoin) hb
  obtain ⟨φ, hφ⟩ := exists_expansion_of_cylinder_mean_zero J g hz
  have hcomp (z : Oracle) :
      expansion (φ.embDomain (act s)) z =
        ((shear s) ⁻¹' B).indicator (fun _ => (1 : ℝ)) z - fairCoin.real B := by
    have hx : expansion (φ.embDomain (act s)) z = expansion φ (shear s z) := by
      unfold expansion
      rw [Finsupp.sum_embDomain]
      simp_rw [walsh_shear]
      rfl
    rw [hx, hφ, he]
    rfl
  have heq : (∫ z, expansion (φ.embDomain (act s)) z ∂fairCoin) = 0 :=
    integral_expansion _
  simp_rw [hcomp] at heq
  rw [integral_sub ((integrable_const _).indicator (hm hb)) (integrable_const _),
    integral_indicator_const _ (hm hb), integral_const] at heq
  have heq' : fairCoin.real (shear s ⁻¹' B) = fairCoin.real B := by
    simpa using sub_eq_zero.mp heq
  rw [MeasureTheory.Measure.map_apply hm hb,
    ← MeasureTheory.Measure.infinitePi_pi (fun _ : ℕ => fairBit) (s := J) (t := t)
      (fun i _ => ht i)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top fairCoin _)
    (measure_ne_top fairCoin _)).mp heq'

open Filter
open scoped Topology ENNReal

/-- Bounded Borel functions are a.e. limits of uniformly bounded tables.
The errors in predicting the simple approximants are summable. -/
private theorem tables {f : Oracle → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    ∃ F : ℕ → Oracle → ℝ, (∀ n, Measurable (F n)) ∧ (∀ n z, |F n z| ≤ 1) ∧
      (∀ n, ∃ (J : Finset ℕ) (g : (J → Bool) → ℝ), ∀ z, F n z = g (J.restrict z)) ∧
      ∀ᵐ z ∂fairCoin, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
  classical
  let K := Set.Icc (-1 : ℝ) 1
  have h₀ : (0 : ℝ) ∈ K := by constructor <;> norm_num
  let a := SimpleFunc.approxOn f hf K 0 h₀
  let v := fun n z => (⟨a n z, (a n).mem_range_self z⟩ : (a n).range)
  have mv (n) : Measurable (v n) := (a n).measurable.subtype_mk
  choose N t ht using fun n => exists_countableTable_error_lt (μ := fairCoin) (mv n)
    (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  let F := fun n z => (tableEval (t n) z).val
  refine ⟨F, fun n => measurable_subtype_coe.comp (measurable_tableEval _), ?_, ?_, ?_⟩
  · intro n z
    obtain ⟨y, hy⟩ := SimpleFunc.mem_range.mp (tableEval (t n) z).property
    change |(tableEval (t n) z).val| ≤ 1
    rw [← hy]
    exact abs_le.mpr (SimpleFunc.approxOn_mem hf h₀ n y)
  · intro n
    let J := Finset.range (N n)
    let e := fun i : Fin (N n) => (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : J)
    exact ⟨J, fun w => (t n (fun i => w (e i))).val, fun _ => rfl⟩
  · let E := fun n => {z | tableEval (t n) z ≠ v n z}
    have hfin : (∑' n, fairCoin (E n)) ≠ ∞ := by
      have hh : Summable (fun n => fairCoin.real (E n)) :=
        Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun n => (ht n).le)
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      have hsum := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hh
      simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hsum
      rw [← hsum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hfin] with z hz
    apply (SimpleFunc.tendsto_approxOn hf h₀ (subset_closure (abs_le.mp (hb z)))).congr'
    exact hz.mono fun n hn => congrArg Subtype.val (not_not.mp hn).symm

noncomputable def drift (f : Oracle → ℝ) (T : Oracle → Oracle) : ℝ :=
  ∫ z, (f z - f (T z)) ^ 2 ∂fairCoin

noncomputable def variance (f : Oracle → ℝ) : ℝ :=
  ∫ z, (f z - ∫ x, f x ∂fairCoin) ^ 2 ∂fairCoin

private theorem bounded_sq_limit {G : ℕ → Oracle → ℝ} {g : Oracle → ℝ}
    (hm : ∀ n, Measurable (G n)) (hb : ∀ n z, |G n z| ≤ 2)
    (hl : ∀ᵐ z ∂fairCoin, Tendsto (fun n => G n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => ∫ z, G n z ^ 2 ∂fairCoin) atTop (𝓝 (∫ z, g z ^ 2 ∂fairCoin)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
    (fun n => ((hm n).pow_const 2).aestronglyMeasurable) (integrable_const _) ?_
    (hl.mono fun _ hz => hz.pow 2)
  intro n
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_le.mp (hb n z)]

private theorem table_gap {f : Oracle → ℝ} (hi : Integrable f fairCoin)
    {J : Finset ℕ} {g : (J → Bool) → ℝ} (hg : ∀ z, f z = g (J.restrict z)) :
    variance f ≤ 6 * (∑ s : Move, drift f (shear s)) +
      3 / 4 * ∑ i : Fin 3, drift f (flip i) := by
  let m := ∫ z, f z ∂fairCoin
  have he (z : Oracle) : g (J.restrict z) = f z := (hg z).symm
  have hz : (∫ z, g (J.restrict z) - m ∂fairCoin) = 0 := by
    simp_rw [he]
    rw [integral_sub hi (integrable_const _), integral_const]
    simp [m]
  have h := cylinder_gap J (fun w => g w - m) hz
  simpa only [he, sub_sub_sub_cancel_right, variance, drift, m] using h

/-- Spectral gap for bounded measurable functions, in particular for the
clipped block gains. No dimension or prefix length occurs in the constant. -/
theorem bounded_gap {f : Oracle → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    variance f ≤ 6 * (∑ s : Move, drift f (shear s)) +
      3 / 4 * ∑ i : Fin 3, drift f (flip i) := by
  obtain ⟨F, hm, hF, hc, hl⟩ := tables hf hb
  have hn (n) (z) : ‖F n z‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact hF n z
  have hi (n) : Integrable (F n) fairCoin :=
    Integrable.of_bound (hm n).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hn n))
  have hmean : Tendsto (fun n => ∫ z, F n z ∂fairCoin) atTop (𝓝 (∫ z, f z ∂fairCoin)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Filter.Eventually.of_forall (hn n)) hl
  have bound (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x - y| ≤ 2 := by
    rw [abs_le] at *
    constructor <;> linarith
  have hv : Tendsto (fun n => variance (F n)) atTop (𝓝 (variance f)) := by
    apply bounded_sq_limit (fun n => (hm n).sub measurable_const) _ (hl.mono fun _ h => h.sub hmean)
    intro n z
    apply bound _ _ (hF n z)
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := fairCoin) (f := F n) (Filter.Eventually.of_forall (hn n))
  have hd (T : Oracle → Oracle) (ht : MeasurePreserving T fairCoin fairCoin) :
      Tendsto (fun n => drift (F n) T) atTop (𝓝 (drift f T)) := by
    apply bounded_sq_limit (fun n => (hm n).sub ((hm n).comp ht.measurable))
      (fun n z => bound _ _ (hF n z) (hF n (T z)))
    filter_upwards [hl, ht.quasiMeasurePreserving.ae hl] with z h h'
    exact h.sub h'
  have h₁ := tendsto_finsetSum Finset.univ fun s _ => hd (shear s) (shear_preserves s)
  have h₂ := tendsto_finsetSum Finset.univ fun i _ => hd (flip i) (flip_preserves i)
  apply le_of_tendsto_of_tendsto' hv ((h₁.const_mul 6).add (h₂.const_mul (3 / 4)))
  intro n
  obtain ⟨J, g, hg⟩ := hc n
  exact table_gap (hi n) hg

/-- Section 3. The variance of each clipped gain goes to zero uniformly
in its centre and in the length of the extension. -/
theorem clipped_gain_variance {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) (b : Oracle) {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ p ≥ n, ∀ (m : ℕ) (c : ℝ),
      variance (fun z => clip c (blockGain (fun x => f (join b x)) p m z)) < ε := by
  have lift (T : Oracle → Oracle) (ht : Function.Involutive T)
      (hr : ∀ z, Reduces (T z) z) (z) : Equivalent (join b z) (join b (T z)) := by
    have hz := hr (T z)
    rw [ht z] at hz
    exact ⟨join_mono (reduces_refl b) hz, join_mono (reduces_refl b) (hr z)⟩
  have hpos : 0 < ε / 32 := by positivity
  obtain ⟨n, hn⟩ := slice_clipped_displacement hf hi b shear shear_preserves
    (fun s => lift _ (shear_involutive s) (shear_reduces s)) hpos
  obtain ⟨k, hk⟩ := slice_clipped_displacement hf hi b flip flip_preserves
    (fun i => lift _ (flip_involutive i) (flip_reduces i)) hpos
  refine ⟨max n k, ?_⟩
  intro p hp m c
  let Y := fun x => f (join b x)
  let g := fun z => clip c (blockGain Y p m z)
  have hy : Measurable Y := hf.comp (measurable_join measurable_const measurable_id)
  have hm : Measurable g := by
    have h := measurable_blockGain hy p m
    unfold g clip
    fun_prop
  have hb (z) : |g z| ≤ 1 := by
    unfold g clip
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hs : (∑ s : Move, drift g (shear s)) ≤ 4 * (ε / 32) := by
    calc
      _ ≤ ∑ _s : Move, ε / 32 := Finset.sum_le_sum fun s _ =>
        (hn p (le_of_max_le_left hp) m s (shear_prefix s p) (shear_prefix s m) c).le
      _ = _ := by simp [Move]
  have ht : (∑ i : Fin 3, drift g (flip i)) ≤ 3 * (ε / 32) := by
    calc
      _ ≤ ∑ _i : Fin 3, ε / 32 := Finset.sum_le_sum fun i _ =>
        (hk p (le_of_max_le_right hp) m i (flip_prefix i p) (flip_prefix i m) c).le
      _ = _ := by simp
  refine lt_of_le_of_lt (bounded_gap hm hb) ?_
  linarith

end Martin.RandomSlice.BinaryGap
