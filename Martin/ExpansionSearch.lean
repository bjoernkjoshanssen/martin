module

public import Martin.Expansion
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
    simp only [List.recOn, List.toFinset_cons] at ih ⊢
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

def lookup (L T : List Letter) (x : Letter) : Letter := T.getD (L.idxOf x) ([], [])

theorem pr_lookup {L T : α → List Letter} {x : α → Letter}
    (hl : Primrec L) (ht : Primrec T) (hx : Primrec x) :
    Primrec fun a => lookup (L a) (T a) (x a) :=
  (list_getD ([], [])).comp ht (list_idxOf.comp hx hl)

theorem lookup_map {L : List Letter} {x : Letter} (hx : x ∈ L) (f : Letter → Letter) :
    lookup L (L.map f) x = f x := by
  have h := List.idxOf_lt_length_of_mem hx
  unfold lookup
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h),
    List.getElem_map, List.getElem_idxOf]
  rfl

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

end Martin.RandomSlice.Expansion.Search
