module

public import Martin.BinaryGap
public import Martin.SliceWalsh

/-!
# Shears raising the largest Walsh frequency

Each move belongs to one of two phases. Only add the bit one or three
places ahead when both positions are in the same phase interval.
This preserves prefixes at all endpoints of that phase.
-/

@[expose] public section

namespace Martin.RandomSlice.Upward

open Martin.Computability Martin.Walsh Martin.Combinatorics MeasureTheory
open Martin.Measure Martin.Decoder Blocks
open scoped symmDiff

abbrev Support := NonemptySupport ℕ
abbrev Move := Fin 2 × BinaryGap.Move
abbrev lag := BinaryGap.lag

def active (s : Move) (i : ℕ) : Prop :=
  i % 2 = s.2.1.val ∧ 4 ≤ i ∧ i + 3 < 4 * scale s.1 i

instance (s : Move) (i : ℕ) : Decidable (active s i) := by unfold active; infer_instance

theorem inactive (s : Move) {i : ℕ} (h : active s i) :
    (i + lag s.2.2) % 2 ≠ s.2.1.val := by
  have hp := h.1
  have hl : lag s.2.2 = 1 ∨ lag s.2.2 = 3 := by cases s.2.2 <;> decide
  omega

theorem safe {s : Move} {i n : ℕ} (hs : stage s.1 n) (h : active s i) (hi : i < n) :
    i + lag s.2.2 < n := by
  obtain ⟨hc, _, hl⟩ := scale_spec s.1 i
  have ha := h.2
  have := stage_sep hc hs (by omega)
  have hb : lag s.2.2 ≤ 3 := by cases s.2.2 <;> decide
  omega

/-- At least one phase has space for both lags. -/
def phase (i : ℕ) : Fin 2 := if i + 3 < 4 * scale 0 i then 0 else 1

theorem room {i : ℕ} (hi : 4 ≤ i) : i + 3 < 4 * scale (phase i) i := by
  unfold phase
  split
  · assumption
  · obtain ⟨hs, hu, hl⟩ := scale_spec 0 i
    have h : 2 ≤ scale 0 i := by omega
    have ht : stage 1 (2 * scale 0 i) := by
      obtain ⟨k, hk⟩ := hs
      exact ⟨k, by simp [hk]⟩
    rw [scale_eq ht (by omega : 2 * scale 0 i ≤ i) (by omega)]
    omega

def shear (s : Move) (z : Oracle) (i : ℕ) : Bool :=
  if active s i then Bool.xor (z i) (z (i + lag s.2.2)) else z i

theorem shear_involutive (s : Move) : Function.Involutive (shear s) := by
  intro z
  funext i
  by_cases h : active s i
  · have hn : ¬ active s (i + lag s.2.2) := fun h' => inactive s h h'.1
    simp [shear, h, hn]
  · simp [shear, h]

def extra (s : Move) (S : Finset ℕ) :=
  (S.filter (active s)).image (fun i => i + lag s.2.2)

def dual (s : Move) (S : Finset ℕ) := S ∆ extra s S

theorem unchanged (s : Move) (S : Finset ℕ) {i : ℕ} (h : i % 2 = s.2.1.val) :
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
  have hinj : Set.InjOn (fun i => i + lag s.2.2) (S.filter (active s) : Finset ℕ) := by
    intro i hi j hj he
    dsimp at he
    omega
  rw [dual, walsh_xor, extra]
  unfold walsh
  rw [Finset.prod_image hinj, Finset.prod_filter, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    by_cases h : active s i <;> simp [shear, h, sign_xor]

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

theorem shear_prefix (s : Move) {n : ℕ} (hs : stage s.1 n) : PermutesPrefix (shear s) n := by
  apply prefix_of_involution _ (shear_involutive s)
  intro x y h
  funext i
  have he (j : ℕ) (hj : j < n) : x j = y j := congrFun h ⟨j, hj⟩
  by_cases ha : active s i
  · simp only [prefixBits, shear, ha, ite_true, he i i.isLt, he _ (safe hs ha i.isLt)]
  · simp only [prefixBits, shear, ha, ite_false, he i i.isLt]

theorem shear_reduces (s : Move) (z : Oracle) : Reduces (shear s z) z := by
  let g := fun i => if active s i then some (i + lag s.2.2) else none
  have ha : PrimrecPred (active s) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const s.2.1.val)).and
        ((Primrec.nat_le.comp (Primrec.const 4) Primrec.id).and
          (Primrec.nat_lt.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 3))
            (Primrec.nat_mul.comp (Primrec.const 4) (primrec_scale s.1))))
  have hg : Primrec g :=
    Primrec.ite ha (Primrec.option_some.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const (lag s.2.2)))) (Primrec.const none)
  have he : shear s z = xorOracle z (optionReindex z g) := by
    funext i
    by_cases h : active s i <;> simp [shear, xorOracle, optionReindex, g, h]
  rw [he]
  exact reduces_trans (xorOracle_reduces_join _ _)
    (join_reduces (reduces_refl _) (optionReindex_reduces z hg))

theorem equiv (s : Move) (z : Oracle) : Equivalent z (shear s z) :=
  ⟨by simpa only [shear_involutive s z] using shear_reduces s (shear s z), shear_reduces s z⟩

theorem shear_preserves (s : Move) : MeasurePreserving (shear s) fairCoin fairCoin := by
  classical
  have hm : Measurable (shear s) := by
    apply Measurable.of_eval
    intro i
    by_cases h : active s i
    · simp only [shear, h, ite_true]
      have hp : Measurable (fun z : Oracle => (z i, z (i + lag s.2.2))) :=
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

/-- The source and target tests inspect only the part at or above L. -/
def Last (S : Finset ℕ) (k : ℕ) : Prop := k ∈ S ∧ ∀ i ∈ S, i ≤ k

def pick (k : ℕ) (b : Bool) : Move := (phase k, ⟨k % 2, Nat.mod_lt _ (by decide)⟩, b)

def source (L : ℕ) (s : Move) (S : Finset ℕ) : Prop :=
  ∃ k, L ≤ k ∧ Last S k ∧ pick k s.2.2 = s

def target (L : ℕ) (s : Move) (S : Finset ℕ) : Prop :=
  ∃ k, L ≤ k ∧ pick k s.2.2 = s ∧ Last S (k + lag s.2.2) ∧
    k ∈ S ∧ ∀ i ∈ S, i % 2 = k % 2 → i ≤ k

theorem hit {L : ℕ} (hl : 4 ≤ L) {s : Move} {S : Finset ℕ} (h : source L s S) :
    target L s (dual s S) := by
  obtain ⟨k, hk, ⟨hm, hu⟩, he⟩ := h
  have hp : k % 2 = s.2.1.val := congrArg (fun t : Move => t.2.1.val) he
  have ha : active s k := by
    have hf : phase k = s.1 := congrArg Prod.fst he
    exact ⟨hp, by omega, by rw [← hf]; exact room (by omega)⟩
  have hd : 0 < lag s.2.2 := by cases s.2.2 <;> decide
  refine ⟨k, hk, he, ⟨?_, ?_⟩, (unchanged s S hp).mpr hm, ?_⟩
  · apply Finset.mem_symmDiff.mpr
    right
    exact ⟨Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hm, ha⟩, rfl⟩,
      fun hx => (Nat.lt_add_of_pos_right hd).not_ge (hu _ hx)⟩
  · intro i hi
    rcases Finset.mem_symmDiff.mp hi with hi | hi
    · exact (hu _ hi.1).trans (Nat.le_add_right _ _)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi.1
    exact Nat.add_le_add_right (hu _ (Finset.mem_filter.mp hj).1) _
  · intro i hi hi'
    exact hu i ((unchanged s S (hi'.trans hp)).mp hi)

theorem target_unique {L : ℕ} {s t : Move} {S : Finset ℕ}
    (h : target L s S) (g : target L t S) : s = t := by
  obtain ⟨k, _, he, ⟨hm, hu⟩, hk, ha⟩ := h
  obtain ⟨j, _, ge, ⟨gm, gu⟩, hj, ga⟩ := g
  have hd := hu _ gm
  have hd' := gu _ hm
  have hp : k % 2 = j % 2 := by
    cases hs : s.2.2 <;> cases ht : t.2.2 <;>
      simp [hs, ht, lag, BinaryGap.lag] at hd hd' <;> omega
  have heq := le_antisymm (ga k hk hp) (ha j hj hp.symm)
  subst j
  have hb : s.2.2 = t.2.2 := by
    cases hs : s.2.2 <;> cases ht : t.2.2 <;>
      simp [hs, ht, lag, BinaryGap.lag] at hd hd' ⊢ <;> omega
  exact he.symm.trans (by rw [hb, ge])

variable {m : ℕ}

def raw (S : Finset (Fin m)) := S.map (⟨Fin.val, Fin.val_injective⟩ : Fin m ↪ ℕ)

theorem raw_inj : Function.Injective (@raw m) := Finset.map_injective _

theorem raw_lt {S : Finset (Fin m)} {i : ℕ} (hi : i ∈ raw S) : i < m := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact j.isLt

theorem raw_exists (A : Finset ℕ) (h : ∀ i ∈ A, i < m) :
    ∃ S : Finset (Fin m), raw S = A := by
  refine ⟨Finset.univ.filter fun i => i.val ∈ A, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i, h i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

theorem finite_dual (s : Move) (hm : stage s.1 m) :
    ∃ σ : Finset (Fin m) ≃ Finset (Fin m), ∀ S, raw (σ S) = dual s (raw S) := by
  have hb (S : Finset (Fin m)) (i : ℕ) (hi : i ∈ dual s (raw S)) : i < m := by
    rcases Finset.mem_symmDiff.mp hi with hi | hi
    · exact raw_lt hi.1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi.1
    exact safe hm (Finset.mem_filter.mp hj).2 (raw_lt (Finset.mem_filter.mp hj).1)
  choose f hf using fun S => raw_exists _ (hb S)
  have hi : Function.Involutive f := by
    intro S
    apply raw_inj
    rw [hf, hf, dual_involutive s (raw S)]
  exact ⟨⟨f, f, hi, hi⟩, hf⟩

theorem walsh_raw (S : Finset (Fin m)) (z : Oracle) :
    walsh (raw S) z = walsh S (prefixBits m z) := by
  unfold raw walsh
  rw [Finset.prod_map]
  rfl

theorem intertwine {s : Move} {d : Word m ≃ Word m}
    (hd : ∀ z, d (prefixBits m z) = prefixBits m (shear s z))
    {σ : Finset (Fin m) ≃ Finset (Fin m)} (hσ : ∀ S, raw (σ S) = dual s (raw S))
    (S : Finset (Fin m)) (w : Word m) : walsh (σ S) (d w) = walsh S w := by
  let z : Oracle := fun i => if h : i < m then w ⟨i, h⟩ else false
  have hz : prefixBits m z = w := by funext i; simp [prefixBits, z]
  rw [← hz, hd, ← walsh_raw, walsh_shear, hσ, dual_involutive s (raw S), walsh_raw]

end Martin.RandomSlice.Upward
