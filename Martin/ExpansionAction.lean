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

end Martin.RandomSlice.Expansion.Action
