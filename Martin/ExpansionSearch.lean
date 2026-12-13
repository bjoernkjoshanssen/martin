module

public import Martin.Expansion
public import Mathlib.Data.List.OfFn
public import Mathlib.Computability.Primrec.List

/-!
# Uniform search for block permutations

The search uses lists throughout, so its input and output types are
independent of the length of a block. A row stores both directions.
The test checks the inverse equations and counts distinct projected values.
-/

@[expose] public section

namespace Martin.RandomSlice.Expansion.Search

open Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- Enumerate all lists of the specified length over a finite alphabet. -/
def tuples (L : List α) : ℕ → List (List α) :=
  Nat.rec [[]] fun _ prev => L.flatMap fun a => prev.map (List.cons a)

theorem pr_tuples : Primrec₂ (@tuples α) := by
  have step : Primrec₂ (fun (L : List α) (p : ℕ × List (List α)) =>
      L.flatMap fun a => p.2.map (List.cons a)) :=
    (list_flatMap fst (list_map (snd.comp (snd.comp fst))
      (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  exact nat_rec (const [[]]) step

omit [Primcodable α] in
theorem mem_tuples {L w : List α} {n : ℕ} :
    w ∈ tuples L n ↔ w.length = n ∧ ∀ a ∈ w, a ∈ L := by
  induction n generalizing w with
  | zero => cases w <;> simp [tuples]
  | succ n ih =>
    change w ∈ (L.flatMap fun a => (tuples L n).map (List.cons a)) ↔ _
    cases w with
    | nil => simp
    | cons b w => simp [ih, and_assoc, and_left_comm, and_comm]

def cross (L : List α) (R : List β) := L.flatMap fun a => R.map (Prod.mk a)

theorem pr_cross : Primrec₂ (@cross α β) :=
  (list_flatMap fst (list_map (snd.comp fst) ((snd.comp fst).pair snd).to₂).to₂).to₂

omit [Primcodable α] [Primcodable β] in
@[simp] theorem mem_cross {L : List α} {R : List β} {a : α} {b : β} :
    (a, b) ∈ cross L R ↔ a ∈ L ∧ b ∈ R := by simp [cross]

private theorem allList {L : α → List β} {q : α → β → Prop} (hl : Primrec L)
    (hq : PrimrecPred fun x : α × β => q x.1 x.2) :
    PrimrecPred fun a => ∀ b ∈ L a, q a b :=
  (show PrimrecRel q from hq).swap.forall_mem_list.comp hl Primrec.id

private theorem someList {L : α → List β} {q : α → β → Prop} (hl : Primrec L)
    (hq : PrimrecPred fun x : α × β => q x.1 x.2) :
    PrimrecPred fun a => ∃ b ∈ L a, q a b :=
  (show PrimrecRel q from hq).swap.exists_mem_list.comp hl Primrec.id

theorem pr_card [DecidableEq α] : Primrec fun L : List α => L.toFinset.card := by
  have step : Primrec₂ (fun (_ : List α) (x : α × List α × ℕ) =>
      if x.1 ∈ x.2.1 then x.2.2 else x.2.2 + 1) := by
    have hm : PrimrecRel (fun (a : α) (l : List α) => a ∈ l) :=
      (nat_lt.comp (list_idxOf.comp fst snd) (list_length.comp snd)).of_eq
        fun _ => List.idxOf_lt_length_iff
    exact (Primrec.ite (hm.comp (fst.comp snd) (fst.comp (snd.comp snd)))
      (snd.comp (snd.comp snd)) (succ.comp (snd.comp (snd.comp snd)))).to₂
  refine (list_rec Primrec.id (const 0) step).of_eq ?_
  intro L
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [id_eq, List.toFinset_cons] at ih ⊢
    by_cases ha : a ∈ l
    · simp [ha, ih, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
    · simp [ha, ih, Finset.card_insert_of_notMem (by simpa using ha : a ∉ l.toFinset)]

abbrev Letter := List Bool × List Bool
abbrev Row := List Letter × List Letter
abbrev Family := List Row

def alphabet (p : ℕ) : List Letter :=
  cross (tuples [false, true] p) (tuples [false, true] (2 * p))

theorem pr_alphabet : Primrec alphabet :=
  pr_cross.comp (pr_tuples.comp (const _) Primrec.id)
    (pr_tuples.comp (const _) (nat_mul.comp (const 2) Primrec.id))

def index [DecidableEq α] (x : α) (L : List α) := L.idxOf x

theorem pr_index [DecidableEq α] : Primrec₂ (@index α _) := list_idxOf

omit [Primcodable α] in
theorem index_map [DecidableEq α] {L : List α} {x : α} (hx : x ∈ L) (f : α → α) (d : α) :
    (L.map f).getD (index x L) d = f x := by
  have h := List.idxOf_lt_length_of_mem hx
  unfold index
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h),
    List.getElem_map, List.getElem_idxOf]
  rfl

def lookup (L T : List Letter) (x : Letter) : Letter := T.getD (index x L) ([], [])

theorem pr_lookup {L T : α → List Letter} {x : α → Letter}
    (hl : Primrec L) (ht : Primrec T) (hx : Primrec x) :
    Primrec fun a => lookup (L a) (T a) (x a) :=
  (list_getD ([], [])).comp ht (pr_index.comp hx hl)

theorem lookup_map {L : List Letter} {x : Letter} (hx : x ∈ L) (f : Letter → Letter) :
    lookup L (L.map f) x = f x :=
  index_map hx f _

def samples (L : List Letter) :=
  (List.range (L.length + 1)).flatMap (tuples L)

theorem pr_samples : Primrec samples :=
  list_flatMap (list_range.comp (succ.comp list_length)) pr_tuples

def candidates (L : List Letter) (D : ℕ) : List Family :=
  let tables := tuples L L.length
  tuples (cross tables tables) D

theorem pr_candidates (D : ℕ) : Primrec fun L => candidates L D := by
  have h : Primrec fun L : List Letter => tuples L L.length := pr_tuples.comp Primrec.id list_length
  exact pr_tuples.comp (pr_cross.comp h h) (const D)

def valid (L : List Letter) (r : Row) : Prop :=
  ∀ x ∈ L, lookup L r.2 (lookup L r.1 x) = x ∧ lookup L r.1 (lookup L r.2 x) = x

theorem pr_valid : PrimrecRel valid := by
  unfold valid
  apply allList fst
  have hl : Primrec fun z : (List Letter × Row) × Letter => z.1.1 := fst.comp fst
  have hf : Primrec fun z : (List Letter × Row) × Letter => z.1.2.1 := fst.comp (snd.comp fst)
  have hg : Primrec fun z : (List Letter × Row) × Letter => z.1.2.2 := snd.comp (snd.comp fst)
  exact (Primrec.eq.comp (pr_lookup hl hg (pr_lookup hl hf snd)) snd).and
    (Primrec.eq.comp (pr_lookup hl hf (pr_lookup hl hg snd)) snd)

def passes (e : ℕ) (L : List Letter) (A : List Letter) (r : Row) : Prop :=
  e * (A.toFinset.card - (A.map fun x => (lookup L r.1 x).1).toFinset.card) ≤ A.toFinset.card

theorem pr_passes (e : ℕ) : PrimrecPred fun z : (List Letter × List Letter) × Row =>
    passes e z.1.1 z.1.2 z.2 := by
  have ha : Primrec fun z : (List Letter × List Letter) × Row => z.1.2 := snd.comp fst
  have hm : Primrec fun z : (List Letter × List Letter) × Row =>
      z.1.2.map fun x => (lookup z.1.1 z.2.1 x).1 :=
    list_map ha (fst.comp (pr_lookup (fst.comp (fst.comp fst)) (fst.comp (snd.comp fst)) snd)).to₂
  exact nat_le.comp (nat_mul.comp (const e) (nat_sub.comp (pr_card.comp ha) (pr_card.comp hm)))
    (pr_card.comp ha)

def good (e : ℕ) (P : List Letter × ℕ) (F : Family) : Prop :=
  (∀ r ∈ F, valid P.1 r) ∧
  ∀ A ∈ samples P.1, P.2 < A.toFinset.card ∨ ∃ r ∈ F, passes e P.1 A r

theorem pr_good (e : ℕ) : PrimrecRel (good e) := by
  unfold good
  apply PrimrecPred.and
  · apply allList snd
    exact pr_valid.comp (fst.comp (fst.comp fst)) snd
  · apply allList (pr_samples.comp (fst.comp fst))
    apply PrimrecPred.or
    · exact nat_lt.comp (snd.comp (fst.comp fst)) (pr_card.comp snd)
    · apply someList (snd.comp fst)
      exact (pr_passes e).comp (((fst.comp (fst.comp (fst.comp fst))).pair (snd.comp fst)).pair snd)

open scoped Classical in
noncomputable def select (e D : ℕ) (P : List Letter × ℕ) : Family :=
  ((candidates P.1 D).filter fun F => good e P F).getD 0 []

theorem pr_select (e D : ℕ) : Primrec (select e D) := by
  classical
  exact (list_getD []).comp ((pr_good e).swap.listFilter.comp
    ((pr_candidates D).comp fst) Primrec.id) (const 0)


/-- The variable-length representation of a word with two fields. -/
abbrev Block (p : ℕ) := (Fin p → Bool) × (Fin (2 * p) → Bool)

variable {p : ℕ}

def pack (x : Block p) : Letter := (List.ofFn x.1, List.ofFn x.2)

theorem pack_inj : Function.Injective (@pack p) := by
  intro x y h
  exact Prod.ext (List.ofFn_injective (congrArg Prod.fst h))
    (List.ofFn_injective (congrArg Prod.snd h))

theorem mem_alphabet {x : Letter} :
    x ∈ alphabet p ↔ x.1.length = p ∧ x.2.length = 2 * p := by
  rcases x with ⟨a, b⟩
  have h (l : List Bool) : ∀ c ∈ l, c ∈ [false, true] := by
    intro c _
    cases c <;> simp
  simp [alphabet, mem_tuples, h]

theorem pack_mem (x : Block p) : pack x ∈ alphabet p := by
  simp [mem_alphabet, pack]

noncomputable def unpack (p : ℕ) := Function.invFun (@pack p)

@[simp] theorem unpack_pack (x : Block p) : unpack p (pack x) = x :=
  Function.leftInverse_invFun pack_inj x

theorem pack_unpack {x : Letter} (h : x ∈ alphabet p) : pack (unpack p x) = x := by
  have pre (l : List Bool) (n : ℕ) (h : l.length = n) :
      ∃ f : Fin n → Bool, List.ofFn f = l := by
    subst n
    exact ⟨l.get, List.ofFn_get l⟩
  obtain ⟨h₁, h₂⟩ := mem_alphabet.mp h
  obtain ⟨f, hf⟩ := pre _ _ h₁
  obtain ⟨g, hg⟩ := pre _ _ h₂
  have hx : pack ((f, g) : Block p) = x := Prod.ext hf hg
  rw [← hx, unpack_pack]

private theorem map_card {X Y : Type} [DecidableEq X] [DecidableEq Y] (L : List X)
    (f : X → Y) : (L.map f).toFinset = L.toFinset.image f := by
  ext
  simp

noncomputable def row (π : Equiv.Perm (Block p)) : Row :=
  ((alphabet p).map fun x => pack (π (unpack p x)),
    (alphabet p).map fun x => pack (π.symm (unpack p x)))

theorem row_mem (π : Equiv.Perm (Block p)) :
    row π ∈ cross (tuples (alphabet p) (alphabet p).length)
      (tuples (alphabet p) (alphabet p).length) := by
  unfold row
  rw [mem_cross, mem_tuples, mem_tuples]
  constructor <;> refine ⟨List.length_map, ?_⟩ <;> intro x hx <;>
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx <;> exact pack_mem _

theorem row_valid (π : Equiv.Perm (Block p)) : valid (alphabet p) (row π) := by
  intro x hx
  simp only [row, lookup_map hx, lookup_map (pack_mem _), unpack_pack,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, pack_unpack hx, and_self]

private theorem row_passes {e : ℕ} {A : List Letter} (ha : ∀ x ∈ A, x ∈ alphabet p)
    (π : Equiv.Perm (Block p)) (h : let B := A.toFinset.image (unpack p);
      e * (B.card - (B.image fun i => (π i).1).card) ≤ B.card) :
    passes e (alphabet p) A (row π) := by
  let B := A.toFinset.image (unpack p)
  have hb : B.image pack = A.toFinset := by
    unfold B
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) (fun x hx => pack_unpack
      (ha x (List.mem_toFinset.mp hx)))).trans (Finset.image_id _)
  have hc : B.card = A.toFinset.card := by
    rw [← hb, Finset.card_image_of_injective _ pack_inj]
  have hi : (A.map fun x => (lookup (alphabet p) (row π).1 x).1).toFinset =
      (B.image fun i => (π i).1).image List.ofFn := by
    unfold B
    rw [map_card, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x hx
    simp only [row, lookup_map (ha x (List.mem_toFinset.mp hx)), Function.comp_apply, pack]
  unfold passes
  rw [hi, Finset.card_image_of_injective _ List.ofFn_injective, ← hc]
  exact h

theorem select_spec {e D K : ℕ} (π : Fin D → Equiv.Perm (Block p))
    (hexp : ∀ B : Finset (Block p), B.card ≤ K →
      ∃ i, e * (B.card - (B.image fun x => (π i x).1).card) ≤ B.card) :
    select e D (alphabet p, K) ∈ candidates (alphabet p) D ∧
      good e (alphabet p, K) (select e D (alphabet p, K)) := by
  classical
  let F := List.ofFn fun i => row (π i)
  have hc : F ∈ candidates (alphabet p) D := by
    refine mem_tuples.mpr ⟨List.length_ofFn, ?_⟩
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact row_mem _
  have hg : good e (alphabet p, K) F := by
    constructor
    · intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact row_valid _
    intro A ha
    obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp ha
    by_cases h : K < A.toFinset.card
    · exact Or.inl h
    obtain ⟨i, hi⟩ := hexp (A.toFinset.image (unpack p))
      (Finset.card_image_le.trans (le_of_not_gt h))
    exact Or.inr ⟨row (π i), List.mem_ofFn.mpr ⟨i, rfl⟩,
      row_passes (mem_tuples.mp hn).2 _ hi⟩
  let S := (candidates (alphabet p) D).filter fun r => good e (alphabet p, K) r
  have hm : F ∈ S := List.mem_filter.mpr ⟨hc, by simpa using hg⟩
  have hs : S.getD 0 [] ∈ S := by
    cases h : S with
    | nil => simp [h] at hm
    | cons r l => simp [List.getD_eq_getElem?_getD]
  exact ⟨(List.mem_filter.mp hs).1, of_decide_eq_true (List.mem_filter.mp hs).2⟩

end Martin.RandomSlice.Expansion.Search
