module

public import Martin.ExpansionSearch
public import Martin.Projection
public import Martin.Computability.OracleSimulation

/-!
# Applying expanding permutations to an oracle

In a fixed phase the intervals [p,4p) partition the tail. The same index s
therefore gives one transformation at all scales. We compute its i-th bit
from the first 4 * scale a i bits and use the inverse tables to undo it.
-/

@[expose] public section

namespace Martin.RandomSlice.Expansion.Action

open Martin.Computability OracleSimulation Blocks Search

def chunk (p : ℕ) (z : Oracle) : Letter :=
  ((List.range p).map fun i => z (p + i),
    (List.range (2 * p)).map fun i => z (2 * p + i))

theorem chunk_mem (p : ℕ) (z : Oracle) : chunk p z ∈ alphabet p := by
  simp [mem_alphabet, chunk]

def readAt (p i : ℕ) (x : Letter) :=
  if i < 2 * p then x.1.getD (i - p) false else x.2.getD (i - 2 * p) false

theorem read_chunk {p i : ℕ} (h : p ≤ i) (hi : i < 4 * p) (z : Oracle) :
    readAt p i (chunk p z) = z i := by
  have aux (a n : ℕ) (hl : a ≤ i) (hu : i - a < n) :
      ((List.range n).map (fun j => z (a + j))).getD (i - a) false = z i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hu)]
    simp [Nat.add_sub_of_le hl]
  unfold readAt chunk
  split
  · exact aux p p h (by omega)
  · exact aux (2 * p) (2 * p) (by omega) (by omega)

noncomputable def act (e u : ℕ) (a : Fin 2) (s : Fin (degree e u)) (b : Bool)
    (z : Oracle) (i : ℕ) : Bool :=
  let p := scale a i
  if i < p then z i else readAt p i (applyTable e u s b p (chunk p z))

variable {e u p : ℕ} {a : Fin 2}

theorem act_chunk (he : 0 < e) (hu : 0 < u) (hp : stage a p)
    (s : Fin (degree e u)) (b : Bool) (z : Oracle) :
    chunk p (act e u a s b z) = applyTable e u s b p (chunk p z) := by
  let x := applyTable e u s b p (chunk p z)
  obtain ⟨h₁, h₂⟩ := mem_alphabet.mp (closed he hu s b (chunk_mem p z))
  change x.1.length = p at h₁
  change x.2.length = 2 * p at h₂
  have h (i : ℕ) (hl : p ≤ i) (hi : i < 4 * p) :
      act e u a s b z i = readAt p i x := by
    simp only [act, scale_eq hp hl hi, ite_eq_right (not_lt.mpr hl), x]
  change chunk p _ = x
  apply Prod.ext
  · apply List.ext_getElem
    · simp [chunk, h₁]
    intro i _ hi
    have hi' : i < p := hi.trans_eq h₁
    simp only [chunk, List.getElem_map, List.getElem_range,
      h (p + i) (by omega) (by omega), readAt, ite_eq_left (by omega : p + i < 2 * p),
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
  · apply List.ext_getElem
    · simp [chunk, h₂]
    intro i _ hi
    have hi' : i < 2 * p := hi.trans_eq h₂
    simp only [chunk, List.getElem_map, List.getElem_range,
      h (2 * p + i) (by omega) (by omega), readAt, ite_eq_right (by omega : ¬ 2 * p + i < 2 * p),
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]

theorem act_inverse (he : 0 < e) (hu : 0 < u) (a : Fin 2)
    (s : Fin (degree e u)) (b : Bool) (z : Oracle) :
    act e u a s (!b) (act e u a s b z) = z := by
  funext i
  obtain ⟨hp, hi, _⟩ := scale_spec a i
  by_cases h : i < scale a i
  · simp [act, h]
  · rw [act, ite_eq_right h, act_chunk he hu hp, undo he hu s b (chunk_mem _ _)]
    exact read_chunk (le_of_not_gt h) hi z

open Primrec Encodable

private def digit (L : List ℕ) (i : ℕ) : Bool := decide (L.getD i 0 = 1)

private theorem pr_digit : Primrec₂ digit :=
  (Primrec.eq.comp ((list_getD 0).comp fst snd) (const 1)).decide

private theorem pr_chunk : Primrec₂ (fun (p : ℕ) (L : List ℕ) => chunk p (digit L)) := by
  have h (f : ℕ × List ℕ → ℕ) (hf : Primrec f) :
      Primrec fun x : ℕ × List ℕ => (List.range (f x)).map fun i => digit x.2 (f x + i) :=
    list_map (list_range.comp hf) (pr_digit.comp (snd.comp fst)
      (nat_add.comp (hf.comp fst) snd)).to₂
  exact (h _ fst).pair (h _ (nat_mul.comp (const 2) fst))

private theorem pr_read {X : Type} [Primcodable X] {p i : X → ℕ} {x : X → Letter}
    (hp : Primrec p) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => readAt (p a) (i a) (x a) := by
  have h := nat_mul.comp (const 2) hp
  exact Primrec.ite (nat_lt.comp hi h)
    ((list_getD false).comp (fst.comp hx) (nat_sub.comp hi hp))
    ((list_getD false).comp (snd.comp hx) (nat_sub.comp hi h))

private theorem pr_finite (a : Fin 2) (s : Fin (degree e u)) (b : Bool) :
    Primrec₂ fun (i : ℕ) (L : List ℕ) => bit (act e u a s b (digit L) i) := by
  have hp : Primrec fun t : ℕ × List ℕ => scale a t.1 := (primrec_scale a).comp fst
  exact bit_primrec.comp (Primrec.ite (nat_lt.comp fst hp) (pr_digit.comp snd fst)
    (pr_read hp fst ((pr_applyTable e u s b).comp hp (pr_chunk.comp hp snd))))

private theorem finite_eq (a : Fin 2) (s : Fin (degree e u)) (b : Bool)
    (z : Oracle) (i : ℕ) :
    act e u a s b (digit (oraclePrefix (fun j => bit (z j)) (4 * scale a i))) i =
      act e u a s b z i := by
  let p := scale a i
  let w := digit (oraclePrefix (fun j => bit (z j)) (4 * p))
  have hw (j : ℕ) (hj : j < 4 * p) : w j = z j := by
    unfold w digit oraclePrefix
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
      List.getElem_map, List.getElem_range]
    cases z j <;> rfl
  have hc : chunk p w = chunk p z := by
    apply Prod.ext <;> dsimp only [chunk] <;> apply List.map_congr_left <;> intro j hj <;>
      have := List.mem_range.mp hj <;> apply hw <;> omega
  change act e u a s b w i = _
  have hi : i < 4 * p := (scale_spec a i).2.1
  dsimp only [p] at hc hi
  simp only [act, hc, hw i hi]

theorem reduces_act (a : Fin 2) (s : Fin (degree e u)) (b : Bool) (z : Oracle) :
    Reduces (act e u a s b z) z := by
  rw [reduces_iff_recursiveIn]
  have hm := total_primrec (O := {oracleFunction z})
    (nat_mul.comp (const 4) (primrec_scale a))
  have hl := total_comp (prefix_recursive (fun j => bit (z j))) hm
  have hf := total_primrec (O := {oracleFunction z}) ((pr_finite a s b).comp
    (fst.comp unpair) (option_getD_default.comp (Primrec.decode.comp (snd.comp unpair))))
  apply (total_comp hf (total_pair (total_primrec Primrec.id) hl)).of_eq
  intro i
  simp [oracleFunction, finite_eq a s b z i]

theorem equiv_act (he : 0 < e) (hu : 0 < u) (a : Fin 2) (s : Fin (degree e u))
    (b : Bool) (z : Oracle) : Equivalent z (act e u a s b z) := by
  have h := reduces_act a s (!b) (act e u a s b z)
  rw [act_inverse he hu] at h
  exact ⟨h, reduces_act a s b z⟩

open Martin.Measure MeasureTheory

private def pad (n : ℕ) (w : Word n) (i : ℕ) := if h : i < n then w ⟨i, h⟩ else false

private theorem pad_spec (n : ℕ) (w : Word n) : prefixBits n (pad n w) = w := by
  funext i
  simp [prefixBits, pad, i.isLt]

theorem permutes (he : 0 < e) (hu : 0 < u) (hp : stage a p)
    (s : Fin (degree e u)) (b : Bool) : PermutesPrefix (act e u a s b) p := by
  let f := fun w => prefixBits p (act e u a s b (pad p w))
  have hf (z : Oracle) : f (prefixBits p z) = prefixBits p (act e u a s b z) := by
    funext i
    have h (j : ℕ) (hj : j < p) : pad p (prefixBits p z) j = z j := by
      simp [pad, hj, prefixBits]
    change act e u a s b (pad p (prefixBits p z)) i = act e u a s b z i
    by_cases hi : i.val < scale a i
    · simp only [act, hi, ite_true, h _ i.isLt]
    have hl : 4 * scale a i ≤ p :=
      stage_sep (scale_spec a i).1 hp (lt_of_le_of_lt (le_of_not_gt hi) i.isLt)
    have hc : chunk (scale a i) (pad p (prefixBits p z)) = chunk (scale a i) z := by
      apply Prod.ext <;> dsimp only [chunk] <;> apply List.map_congr_left <;>
        intro j hj <;> have := List.mem_range.mp hj <;> apply h <;> omega
    simp only [act, hi, ite_false, hc]
  have hs : Function.Surjective f := by
    intro w
    refine ⟨prefixBits p (act e u a s (!b) (pad p w)), ?_⟩
    rw [hf]
    have h := act_inverse he hu a s (!b) (pad p w)
    rw [Bool.not_not] at h
    rw [h, pad_spec]
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs), hf⟩

private theorem large_stage (a : Fin 2) (n : ℕ) : ∃ p > n, stage a p := by
  obtain ⟨⟨j, hj⟩, h, _⟩ := scale_spec a n
  exact ⟨4 * scale a n, h, j + 1, by rw [hj]; ring⟩

private theorem uniform (d : Word p ≃ Word p) :
    MeasurePreserving d (coinMeasure (Fin p)) (coinMeasure (Fin p)) := by
  have hd := measurable_of_finite d
  refine ⟨hd, ?_⟩
  apply MeasureTheory.Measure.ext_of_singleton
  intro w
  rw [MeasureTheory.Measure.map_apply hd (measurableSet_singleton w)]
  have h : d ⁻¹' {w} = {d.symm w} := by
    ext v
    change d v = w ↔ v = d.symm w
    exact d.eq_symm_apply.symm
  rw [h]
  simp [coinMeasure, MeasureTheory.Measure.infinitePi_eq_pi]

/-- Permuting prefixes at cofinally many levels suffices for the entire
product law. Individual coordinates within a block can depend on all its bits. -/
theorem preserves_act (he : 0 < e) (hu : 0 < u) (a : Fin 2)
    (s : Fin (degree e u)) (b : Bool) : MeasurePreserving (act e u a s b) fairCoin fairCoin := by
  have hm : Measurable (act e u a s b) := by
    apply Measurable.of_eval
    intro i
    obtain ⟨n, hi, hn⟩ := large_stage a i
    obtain ⟨d, hd⟩ := permutes he hu hn s b
    have h := (measurable_of_finite (fun w => d w ⟨i, hi⟩)).comp (measurable_prefixBits n)
    convert h using 1
    funext z
    exact congrFun (hd z).symm ⟨i, hi⟩
  refine ⟨hm, ?_⟩
  apply MeasureTheory.Measure.eq_infinitePi
  intro J t ht
  obtain ⟨n, hj, hn⟩ := large_stage a (J.sup id)
  have hlt (i : J) : i.val < n := lt_of_le_of_lt (Finset.le_sup (f := id) i.property) hj
  obtain ⟨d, hd⟩ := permutes he hu hn s b
  have hm' : MeasurePreserving (prefixBits n) fairCoin (coinMeasure (Fin n)) :=
    measurePreserving_reindex Fin.val Fin.val_injective
  let D := {w : Word n | ∀ i : J, w ⟨i, hlt i⟩ ∈ t i}
  have hD : MeasurableSet D := (Set.toFinite D).measurableSet
  have heq : Set.pi (↑J) t = prefixBits n ⁻¹' D := by
    ext z
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩
  have hB : MeasurableSet (Set.pi (↑J) t) :=
    MeasurableSet.pi J.countable_toSet (fun i _ => ht i)
  rw [MeasureTheory.Measure.map_apply hm hB,
    ← MeasureTheory.Measure.infinitePi_pi (fun _ : ℕ => fairBit) (s := J) (t := t)
      (fun i _ => ht i), heq]
  change fairCoin ((prefixBits n ∘ act e u a s b) ⁻¹' D) = fairCoin (prefixBits n ⁻¹' D)
  rw [show prefixBits n ∘ act e u a s b = d ∘ prefixBits n from (funext hd).symm,
    ((uniform d).comp hm').measure_preimage hD.nullMeasurableSet,
    hm'.measure_preimage hD.nullMeasurableSet]

/-- The three p-bit fields following the known prefix, grouped as p and 2p. -/
def block (p : ℕ) (z : Oracle) : Block p :=
  (fun i => z (p + i.val), fun i => z (2 * p + i.val))

theorem pack_block (p : ℕ) (z : Oracle) : pack (block p z) = chunk p z := by
  apply Prod.ext <;> apply List.ext_getElem
  all_goals simp [pack, block, chunk]

/-- At each stage, the new p bits are exactly the expanding projection. -/
theorem block_act (he : 0 < e) (hu : 0 < u) (hp : stage a p)
    (s : Fin (degree e u)) (z : Oracle) :
    block p (act e u a s false z) = perm he hu s p (block p z) := by
  apply pack_inj
  rw [pack_perm, pack_block, pack_block, act_chunk he hu hp]

open Conditioning

noncomputable def projectedMass (Y : Oracle → Oracle) (a : Fin 2)
    (s : Fin (degree e u)) (p : ℕ) (z : Oracle) :=
  let V := prefixBits (p + p) ∘ act e u a s false
  mass fairCoin (observation Y p) V (observation Y p z) (V z)

/-- A single cutoff works for all the expanding projections, with the
same centres as the original slice. The known prefix may be relabelled. -/
theorem projected_concentration {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) (x : Oracle) {d : ℕ → ℝ}
    (ho : Ordinary (fun z => f (join x z)) d) (he : 0 < e) (hu : 0 < u)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n, ∀ j ≥ n, ∀ a, stage a (2 ^ j) → ∀ s : Fin (degree e u),
      fairCoin.real {z | δ ≤ |bits (2 ^ j)
        (projectedMass (e := e) (u := u) (fun w => f (join x w)) a s (2 ^ j) z) - d j|} < η := by
  let Y := fun z => f (join x z)
  have hy : Measurable Y := hf.comp (measurable_join measurable_const measurable_id)
  have hr (a : Fin 2) (s : Fin (degree e u)) (z : Oracle) :
      Equivalent (Y z) (Y (act e u a s false z)) :=
    hi ⟨join_mono (reduces_refl x) (equiv_act he hu a s false z).1,
      join_mono (reduces_refl x) (equiv_act he hu a s false z).2⟩
  choose N hN using fun i : Fin 2 × Fin (degree e u) =>
    read_concentration hy (preserves_act he hu i.1 i.2 false) (hr i.1 i.2) ho hη hδ
  refine ⟨Finset.univ.sup N, ?_⟩
  intro j hj a ha s
  exact hN (a, s) j ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans hj)
    (prefixBits _ ∘ act e u a s false)
    ((measurable_prefixBits _).comp (preserves_act he hu a s false).measurable)
    ⟨permutes he hu ha s false, Equiv.refl _, fun _ => rfl⟩

end Martin.RandomSlice.Expansion.Action
