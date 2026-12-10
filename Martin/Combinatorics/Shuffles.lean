module

public import Martin.Combinatorics.ColorBound
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Hom.Set

/-!
# The column shuffles

We use the paper's rational columns after multiplication by 64: its intervals
of length `1 / 64` become unit intervals, repeated with period 64. For color
`s`, the shuffle stretches its unit interval to the following 63-unit gap and
compresses that gap to the next unit interval of color `s`.

Both directions are explicit rational formulas. The increasing column map
commutes with taking the largest column of a nonempty finite coordinate set;
this transfers the color rule to the supports of nonconstant Walsh characters.
-/

@[expose] public section

namespace Martin.Combinatorics

/-- Unit intervals receive colors cyclically, with period 64. -/
def columnColor (q : ℚ) : Fin 64 :=
  ⟨(⌊q⌋ % 64).toNat, by
    have h₀ := Int.emod_nonneg ⌊q⌋ (by norm_num : (64 : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos ⌊q⌋ (by norm_num : (0 : ℤ) < 64)
    omega⟩

theorem columnColor_eq_iff (q : ℚ) (s : Fin 64) :
    columnColor q = s ↔ ⌊q⌋ % 64 = (s.val : ℤ) := by
  have h₀ := Int.emod_nonneg ⌊q⌋ (by norm_num : (64 : ℤ) ≠ 0)
  rw [Fin.ext_iff]
  change (⌊q⌋ % 64).toNat = s.val ↔ _
  omega

/-- The left endpoint of the `t`th period starting at color `s`. -/
def blockStart (s : Fin 64) (t : ℤ) : ℚ := 64 * t + s.val

/-- The period of a rational column, relative to color `s`. -/
def blockIndex (s : Fin 64) (q : ℚ) : ℤ :=
  ⌊(q - s.val) / 64⌋

/-- Position within that period, always in `[0, 64)`. -/
def offset (s : Fin 64) (q : ℚ) : ℚ :=
  q - blockStart s (blockIndex s q)

private theorem offset_nonneg (s : Fin 64) (q : ℚ) : 0 ≤ offset s q := by
  have h := Int.floor_le ((q - s.val) / 64)
  dsimp [offset, blockStart, blockIndex]
  linarith

private theorem offset_lt (s : Fin 64) (q : ℚ) : offset s q < 64 := by
  have h := Int.lt_floor_add_one ((q - s.val) / 64)
  dsimp [offset, blockStart, blockIndex]
  linarith

private theorem blockIndex_at (s : Fin 64) (t : ℤ) {r : ℚ}
    (h₀ : 0 ≤ r) (h₁ : r < 64) :
    blockIndex s (blockStart s t + r) = t := by
  unfold blockIndex blockStart
  rw [Int.floor_eq_iff]
  constructor <;> linarith

private theorem offset_at (s : Fin 64) (t : ℤ) {r : ℚ}
    (h₀ : 0 ≤ r) (h₁ : r < 64) :
    offset s (blockStart s t + r) = r := by
  unfold offset
  rw [blockIndex_at s t h₀ h₁]
  ring

private theorem color_block (s : Fin 64) (t : ℤ) {r : ℚ}
    (h₀ : 0 ≤ r) (h₁ : r < 64) :
    columnColor (blockStart s t + r) = s ↔ r < 1 := by
  have hf₀ : (0 : ℤ) ≤ ⌊r⌋ := Int.floor_nonneg.mpr h₀
  have hf₁ : ⌊r⌋ < (64 : ℤ) := Int.floor_lt.mpr (by norm_num; exact h₁)
  have hs := s.isLt
  have hfloor : ⌊blockStart s t + r⌋ = 64 * t + s.val + ⌊r⌋ := by
    have heq : blockStart s t = ((64 * t + s.val : ℤ) : ℚ) := by
      simp [blockStart]
    rw [heq, Int.floor_intCast_add]
  rw [columnColor_eq_iff, hfloor]
  have hz : ⌊r⌋ = (0 : ℤ) ↔ r < 1 := by
    rw [Int.floor_eq_zero_iff]
    exact and_iff_right h₀
  rw [← hz]
  omega

/-- The affine rule sends `[0, 1)` to `[1, 64)` and `[1, 64)` to `[64, 65)`. -/
def stretch (r : ℚ) : ℚ :=
  if r < 1 then 1 + 63 * r else 64 + (r - 1) / 63

private theorem stretch_strictMono : StrictMono stretch := by
  intro x y hxy
  unfold stretch
  split_ifs <;> linarith

private theorem stretch_bounds {r : ℚ} (h₀ : 0 ≤ r) (h₁ : r < 64) :
    1 ≤ stretch r ∧ stretch r < 65 := by
  unfold stretch
  split_ifs <;> constructor <;> linarith

/-- Explicit column shuffle, before bundling it as an order isomorphism. -/
def shuffleColumn (s : Fin 64) (q : ℚ) : ℚ :=
  blockStart s (blockIndex s q) + stretch (offset s q)

private theorem shuffleColumn_at (s : Fin 64) (t : ℤ) {r : ℚ}
    (h₀ : 0 ≤ r) (h₁ : r < 64) :
    shuffleColumn s (blockStart s t + r) = blockStart s t + stretch r := by
  unfold shuffleColumn
  rw [blockIndex_at s t h₀ h₁, offset_at s t h₀ h₁]

theorem shuffleColumn_strictMono (s : Fin 64) : StrictMono (shuffleColumn s) := by
  intro x y hxy
  have hidx : blockIndex s x ≤ blockIndex s y :=
    Int.floor_mono (by linarith)
  obtain hsame | hlt := hidx.eq_or_lt
  · have hdiff : offset s x < offset s y := by
      dsimp [offset]
      rw [hsame]
      linarith
    unfold shuffleColumn
    rw [hsame]
    have h := stretch_strictMono hdiff
    linarith
  · have hx := stretch_bounds (offset_nonneg s x) (offset_lt s x)
    have hy := stretch_bounds (offset_nonneg s y) (offset_lt s y)
    have hstep : (blockIndex s x : ℚ) + 1 ≤ blockIndex s y := by
      exact_mod_cast (show blockIndex s x + 1 ≤ blockIndex s y by omega)
    unfold shuffleColumn blockStart
    linarith

/-- Explicit inverse, locating the output in a period shifted one unit to the right. -/
def unshuffleColumn (s : Fin 64) (y : ℚ) : ℚ :=
  let a := blockStart s (blockIndex s (y - 1))
  let r := y - a
  a + if r < 64 then (r - 1) / 63 else 1 + 63 * (r - 64)

theorem shuffleColumn_unshuffleColumn (s : Fin 64) (y : ℚ) :
    shuffleColumn s (unshuffleColumn s y) = y := by
  let t := blockIndex s (y - 1)
  let r := y - blockStart s t
  have hr₀ : 1 ≤ r := by
    have h := offset_nonneg s (y - 1)
    dsimp [offset] at h
    dsimp [r, t]
    linarith
  have hr₁ : r < 65 := by
    have h := offset_lt s (y - 1)
    dsimp [offset] at h
    dsimp [r, t]
    linarith
  change shuffleColumn s
    (blockStart s t + if r < 64 then (r - 1) / 63 else 1 + 63 * (r - 64)) = y
  by_cases hr : r < 64
  · let u := (r - 1) / 63
    have hu₀ : 0 ≤ u := by dsimp [u]; linarith
    have hu₁ : u < 1 := by dsimp [u]; linarith
    rw [ite_eq_left hr]
    change shuffleColumn s (blockStart s t + u) = y
    rw [shuffleColumn_at s t hu₀ (by linarith)]
    unfold stretch
    rw [ite_eq_left hu₁]
    dsimp [u, r]
    ring
  · let u := 1 + 63 * (r - 64)
    have hu₀ : 1 ≤ u := by dsimp [u]; linarith
    have hu₁ : u < 64 := by dsimp [u]; linarith
    rw [ite_eq_right hr]
    change shuffleColumn s (blockStart s t + u) = y
    rw [shuffleColumn_at s t (by linarith) hu₁]
    unfold stretch
    rw [ite_eq_right (by linarith : ¬u < 1)]
    dsimp [u, r]
    ring

/-- The explicit inverse witnesses surjectivity. -/
theorem shuffleColumn_surjective (s : Fin 64) : Function.Surjective (shuffleColumn s) :=
  fun y => ⟨unshuffleColumn s y, shuffleColumn_unshuffleColumn s y⟩

/-- The increasing rational-column permutation, bundled with its explicit inverse. -/
def columnShuffle (s : Fin 64) : ℚ ≃o ℚ :=
  (shuffleColumn_strictMono s).orderIsoOfRightInverse _
    (unshuffleColumn s) (shuffleColumn_unshuffleColumn s)

@[simp] theorem columnShuffle_apply (s : Fin 64) (q : ℚ) :
    columnShuffle s q = shuffleColumn s q := rfl

@[simp] theorem columnShuffle_symm_apply (s : Fin 64) (q : ℚ) :
    (columnShuffle s).symm q = unshuffleColumn s q := rfl

/-- Each shuffle interchanges its color with the other 63 colors. -/
theorem columnShuffle_color (s : Fin 64) (q : ℚ) :
    columnColor (columnShuffle s q) = s ↔ columnColor q ≠ s := by
  let t := blockIndex s q
  let r := offset s q
  have hr₀ : 0 ≤ r := offset_nonneg s q
  have hr₁ : r < 64 := offset_lt s q
  have hq : q = blockStart s t + r := by dsimp [t, r, offset]; ring
  rw [columnShuffle_apply, hq, shuffleColumn_at s t hr₀ hr₁]
  simp only [ne_eq, color_block s t hr₀ hr₁]
  by_cases hr : r < 1
  · have hp₀ : 0 ≤ stretch r := (stretch_bounds hr₀ hr₁).1.trans' (by norm_num)
    have hp₁ : stretch r < 64 := by simp [stretch, hr]; linarith
    rw [color_block s t hp₀ hp₁]
    have hp₂ : 1 ≤ stretch r := (stretch_bounds hr₀ hr₁).1
    simp only [hr, not_true_eq_false, iff_false]
    linarith
  · have hp₀ : 0 ≤ stretch r - 64 := by simp [stretch, hr]; linarith
    have hp₁ : stretch r - 64 < 1 := by
      have h := (stretch_bounds hr₀ hr₁).2
      linarith
    have heq : blockStart s t + stretch r =
        blockStart s (t + 1) + (stretch r - 64) := by
      simp [blockStart]
      ring
    rw [heq, color_block s (t + 1) hp₀ (by linarith)]
    exact iff_of_true hp₁ hr

/-- Coordinates are integer rows and rational columns. -/
abbrev Position := ℤ × ℚ

/-- The row shift is reversible; the column shuffle preserves its order. -/
def positionShuffle (s : Fin 64) : Position ≃ Position where
  toFun p := (p.1 + 1, columnShuffle s p.2)
  invFun p := (p.1 - 1, (columnShuffle s).symm p.2)
  left_inv p := by
    apply Prod.ext
    · simp
    · exact (columnShuffle s).symm_apply_apply p.2
  right_inv p := by
    apply Prod.ext
    · simp
    · exact (columnShuffle s).apply_symm_apply p.2

@[simp] theorem positionShuffle_fst (s : Fin 64) (p : Position) :
    (positionShuffle s p).1 = p.1 + 1 := rfl

@[simp] theorem positionShuffle_snd (s : Fin 64) (p : Position) :
    (positionShuffle s p).2 = columnShuffle s p.2 := rfl

/-- Nonempty finite coordinate sets index the nonconstant Walsh characters. -/
abbrev NonemptySupport := {S : Finset Position // S.Nonempty}

/-- The largest rational column of a nonempty finite coordinate set. -/
def largestColumn (S : NonemptySupport) : ℚ :=
  (S.val.image Prod.snd).max' (S.property.image _)

/-- The color of the last column in a nonempty finite coordinate set. -/
def supportColor (S : NonemptySupport) : Fin 64 := columnColor (largestColumn S)

/-- Direct image of a nonempty finite set by a coordinate shuffle. -/
def supportShuffle (s : Fin 64) : NonemptySupport ↪ NonemptySupport where
  toFun S := ⟨S.val.map (positionShuffle s).toEmbedding,
    S.property.map⟩
  inj' := by
    intro S T h
    apply Subtype.ext
    exact (Finset.map_injective (positionShuffle s).toEmbedding) (congrArg Subtype.val h)

@[simp] theorem supportShuffle_val (s : Fin 64) (S : NonemptySupport) :
    (supportShuffle s S).val = S.val.map (positionShuffle s).toEmbedding := rfl

theorem largestColumn_supportShuffle (s : Fin 64) (S : NonemptySupport) :
    largestColumn (supportShuffle s S) = columnShuffle s (largestColumn S) := by
  have heq : ((supportShuffle s S).val.image Prod.snd) =
      (S.val.image Prod.snd).image (columnShuffle s) := by
    ext q
    simp only [supportShuffle_val, Finset.mem_image, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.2, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨positionShuffle s x, ⟨x, hx, rfl⟩, rfl⟩
  unfold largestColumn
  simp only [heq]
  exact Finset.max'_image (columnShuffle s).monotone _ _

/-- The finite-support action satisfies exactly the hypothesis of the color estimate. -/
theorem supportShuffle_color (s : Fin 64) (S : NonemptySupport) :
    supportColor (supportShuffle s S) = s ↔ supportColor S ≠ s := by
  unfold supportColor
  rw [largestColumn_supportShuffle]
  exact columnShuffle_color s (largestColumn S)

/-- The concrete shuffles satisfy the checked finite-support bound. -/
theorem energy_supportShuffles_le (φ : NonemptySupport →₀ ℝ) :
    energy (colorOperator supportShuffle φ) ≤ 252 * energy φ :=
  energy_colorOperator_le supportColor supportShuffle supportShuffle_color φ

end Martin.Combinatorics
