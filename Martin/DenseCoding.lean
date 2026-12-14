module

public import Martin.ShuffleRecovery

/-!
# A dense, effective enumeration with linear use for all 64 shuffles

Slot zero exposes the decoder bit. Block k then visits canonical code k
and the 64 children of position k. Repeated requests are replaced by a
fresh row so that every slot contributes one independent bit.
-/

@[expose] public section

namespace Martin.RandomSlice.Dense

open Martin.Computability Martin.Combinatorics Martin.Decoder
open Martin.RationalComputability Encodable MeasureTheory

local instance : Encodable Position := (inferInstance : Primcodable Position).toEncodable

def weight (p : Position) := p.1.natAbs

def fresh (l : List Position) : Position :=
  (Int.ofNat ((l.map weight).sum + 1), 0)

private theorem fresh_not_mem (l : List Position) : fresh l ∉ l := by
  have bound (p : Position) (xs : List Position) (h : p ∈ xs) :
      weight p ≤ (xs.map weight).sum := by
    induction xs with
    | nil => simp at h
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  intro h
  have hh := bound (fresh l) l h
  exact Nat.not_succ_le_self _ hh

def color (r : ℕ) : Fin 64 := ⟨(r - 1) % 64, Nat.mod_lt _ (by decide)⟩

def request (n : ℕ) (l : List Position) : Position :=
  if n = 0 then (0, 0)
  else if (n - 1) % 65 = 0 then (decode₂ Position ((n - 1) / 65)).getD (0, 0)
  else positionShuffle (color ((n - 1) % 65)) (l.getD ((n - 1) / 65) (0, 0))

def pick (n : ℕ) (l : List Position) : Position :=
  if l.idxOf (request n l) < l.length then fresh l else request n l

def pool : ℕ → List Position :=
  Nat.rec [] (fun n l => l ++ [pick n l])

def point (n : ℕ) : Position := pick n (pool n)

private theorem pool_succ (n : ℕ) : pool (n + 1) = pool n ++ [point n] := rfl

private theorem pool_eq (n : ℕ) : pool n = (List.range n).map point := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pool_succ, ih, List.range_succ, List.map_append]; rfl

private theorem mem_pool (p : Position) (n : ℕ) :
    p ∈ pool n ↔ ∃ i < n, point i = p := by
  rw [pool_eq]
  simp only [List.mem_map, List.mem_range]

private theorem requested (n : ℕ) : request n (pool n) ∈ pool (n + 1) := by
  rw [pool_succ]
  by_cases h : request n (pool n) ∈ pool n
  · exact List.mem_append_left _ h
  · have hh := mt List.idxOf_lt_length_iff.mp h
    simp [point, pick, hh]

private theorem new_point (n : ℕ) : point n ∉ pool n := by
  unfold point pick
  split
  · exact fresh_not_mem _
  · exact mt List.idxOf_lt_length_iff.mpr (by assumption)

theorem point_injective : Function.Injective point := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (new_point j ((mem_pool _ _).mpr ⟨i, hij, h⟩))
  · exact hij
  · exact False.elim (new_point i ((mem_pool _ _).mpr ⟨j, hij, h.symm⟩))

@[simp] theorem point_zero : point 0 = (0, 0) := by
  simp [point, pool, pick, request]

private theorem visited (p : Position) : p ∈ pool (65 * encode p + 1 + 1) := by
  have h := requested (65 * encode p + 1)
  have hr : request (65 * encode p + 1) (pool (65 * encode p + 1)) = p := by
    rw [request, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      ite_eq_left (by omega), show 65 * encode p / 65 = encode p by omega, decode₂_encode]
    rfl
  rwa [hr] at h

def rank (p : Position) := (pool (65 * encode p + 1 + 1)).idxOf p

@[simp] theorem point_rank (p : Position) : point (rank p) = p := by
  have h := visited p
  rw [pool_eq] at h
  have he := List.getElem_idxOf (List.idxOf_lt_length_of_mem h)
  unfold rank
  rw [pool_eq]
  simpa only [List.getElem_map, List.getElem_range] using he

@[simp] theorem rank_point (i : ℕ) : rank (point i) = i :=
  point_injective (point_rank _)

theorem rank_shuffle_lt (s : Fin 64) {i p : ℕ} (hi : i < p) :
    rank (positionShuffle s (point i)) < 66 * p := by
  let n := 65 * i + s.val + 2
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hd : (n - 1) / 65 = i := by dsimp [n]; omega
  have hr : (n - 1) % 65 = s.val + 1 := by dsimp [n]; omega
  have hc : color (s.val + 1) = s := by
    apply Fin.ext
    simp [color, Nat.mod_eq_of_lt s.isLt]
  have hl : (pool n).getD i (0, 0) = point i := by
    have h : i < n := by dsimp [n]; omega
    rw [pool_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (by simpa using h : i < ((List.range n).map point).length)]
    simp
  have h := requested n
  rw [request, ite_eq_right hn, hd, hr, ite_eq_right (Nat.succ_ne_zero _), hc, hl] at h
  obtain ⟨j, hj, he⟩ := (mem_pool _ _).mp h
  rw [← he, rank_point]
  dsimp [n] at hj
  omega

private theorem primrec_fresh : Primrec fresh := by
  have hw : Primrec weight := primrec_int_natAbs.comp Primrec.fst
  have hs : Primrec (fun l : List Position => (l.map weight).sum) :=
    Primrec.list_sum (Primrec.list_map Primrec.id (hw.comp Primrec.snd).to₂)
  exact (primrec_int_ofNat.comp (Primrec.succ.comp hs)).pair (Primrec.const 0)

private theorem primrec_color : Primrec color :=
  Primrec.fin_val_iff.mp
    (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
      (Primrec.const 64))

private theorem primrec_request : Primrec₂ request := by
  have ha : Primrec (fun x : ℕ × List Position => x.1 - 1) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
  have hd := Primrec.nat_div.comp ha (Primrec.const 65)
  have hr := Primrec.nat_mod.comp ha (Primrec.const 65)
  exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.const ((0, 0) : Position))
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
      (Primrec.option_getD.comp (Primrec.decode₂.comp hd) (Primrec.const (0, 0)))
      (primrec_positionShuffle.comp (primrec_color.comp hr)
        ((Primrec.list_getD (0, 0)).comp Primrec.snd hd)))).to₂

private theorem primrec_pick : Primrec₂ pick :=
  (Primrec.ite (Primrec.nat_lt.comp (Primrec.list_idxOf.comp primrec_request Primrec.snd)
    (Primrec.list_length.comp Primrec.snd)) (primrec_fresh.comp Primrec.snd)
    primrec_request).to₂

private theorem primrec_pool : Primrec pool :=
  Primrec.nat_rec₁ [] (Primrec.list_concat.comp Primrec.snd primrec_pick).to₂

theorem primrec_point : Primrec point := primrec_pick.comp Primrec.id primrec_pool

theorem primrec_rank : Primrec rank :=
  Primrec.list_idxOf.comp Primrec.id (primrec_pool.comp (Primrec.succ.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 65) Primrec.encode))))

def code : PositionReal → Oracle := reindex point

@[simp] theorem code_zero (z : PositionReal) : code z 0 = z (0, 0) := by
  simp [code, reindex]

theorem preserves : MeasurePreserving code (coinMeasure Position) fairCoin :=
  measurePreserving_reindex point point_injective

theorem equivalent (z : PositionReal) : Equivalent (code z) (encodeCoordinates z) := by
  constructor
  · have h := reduces_reindex (encodeCoordinates z) (Primrec.encode.comp primrec_point).to_comp
    simpa only [code, reindex, Function.comp_def, encodeCoordinates_apply] using h
  · let g := fun n => (decode₂ Position n).map rank
    have hg : Primrec g :=
      Primrec.option_map Primrec.decode₂ (primrec_rank.comp Primrec.snd).to₂
    have he : encodeCoordinates z = optionReindex (code z) g := by
      funext n
      cases h : decode₂ Position n <;>
        simp [encodeCoordinates, optionReindex, g, h, code, reindex]
    rw [he]
    exact optionReindex_reduces _ hg

/-- The child prefix is read by a fixed finite table on the parent prefix. -/
def childPrefix (p : ℕ) (s : Fin 64) (w : Fin (66 * p) → Bool) (i : Fin p) : Bool :=
  w ⟨rank (positionShuffle s (point i)), rank_shuffle_lt s i.isLt⟩

theorem childPrefix_correct (p : ℕ) (s : Fin 64) (z : PositionReal) :
    childPrefix p s (Martin.Measure.prefixBits (66 * p) (code z)) =
      Martin.Measure.prefixBits p (code (shuffleChild s z)) := by
  funext i
  simp [childPrefix, Martin.Measure.prefixBits, code, reindex, shuffleChild]

/-- No coding hypothesis remains in the reduction to atomless predictions. -/
theorem baseAlternative {f : Oracle → Oracle} (hm : Measurable f) (hi : TuringInvariant f)
    (hp : ∀ b, (∀ a, coinMeasure Position {z | f (join b (code z)) = a} = 0) →
      Predictable (fun z => f (join b (code z)))) :
    BaseAlternative f :=
  baseAlternative_of_prediction hm hi code preserves equivalent hp

/-- The full slice theorem now needs only the prediction step. -/
theorem dichotomy_of_prediction {f : Oracle → Oracle} (hm : Measurable f)
    (hi : TuringInvariant f)
    (hp : ∀ b, (∀ a, coinMeasure Position {z | f (join b (code z)) = a} = 0) →
      Predictable (fun z => f (join b (code z)))) :
    Dichotomy f :=
  dichotomy_of_baseAlternative hm hi (baseAlternative hm hi hp)

end Martin.RandomSlice.Dense
