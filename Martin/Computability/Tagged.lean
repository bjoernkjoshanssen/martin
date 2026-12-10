module

public import Martin.Cones

/-!
# Unary tags preserve Turing degree

A tagged output starts with a distinguished bit, then a unary natural label,
then the original oracle.  A measurable label separating points inside each
output fibre makes this a Borel injection.  For each fixed input the tag is a
fixed finite word, so the tagged output has exactly the original Turing degree.

The construction takes the fibre-separating label as data; existence of such
a Borel label is the later Lusin–Novikov input.
-/

@[expose] public section

namespace Martin.Computability

/-- Prefix `A` by `b`, followed by `l` false bits and a true delimiter. -/
def unaryTagged (b : Bool) (l : ℕ) (A : Oracle) (n : ℕ) : Bool :=
  if n = 0 then b else if n ≤ l then false else if n = l + 1 then true
  else A (n - (l + 2))

@[simp] theorem unaryTagged_zero (b : Bool) (l : ℕ) (A : Oracle) :
    unaryTagged b l A 0 = b := by simp [unaryTagged]

theorem unaryTagged_false (b : Bool) (l : ℕ) (A : Oracle) {n : ℕ}
    (hn : 0 < n) (hl : n ≤ l) : unaryTagged b l A n = false := by
  simp [unaryTagged, Nat.ne_of_gt hn, hl]

@[simp] theorem unaryTagged_delimiter (b : Bool) (l : ℕ) (A : Oracle) :
    unaryTagged b l A (l + 1) = true := by simp [unaryTagged]

@[simp] theorem unaryTagged_tail (b : Bool) (l : ℕ) (A : Oracle) (n : ℕ) :
    unaryTagged b l A (n + (l + 2)) = A n := by
  have hl : ¬ n + (l + 2) ≤ l := by omega
  have he : n + (l + 2) ≠ l + 1 := by omega
  simp [unaryTagged, hl, he]

/-- Equal tagged reals have the same unary label. -/
theorem unaryTagged_label_eq {b c : Bool} {l m : ℕ} {A B : Oracle}
    (h : unaryTagged b l A = unaryTagged c m B) : l = m := by
  rcases lt_trichotomy l m with hl | hl | hl
  · have he := congrFun h (l + 1)
    rw [unaryTagged_delimiter, unaryTagged_false c m B (by omega) (by omega)] at he
    cases he
  · exact hl
  · have he := congrFun h (m + 1)
    rw [unaryTagged_delimiter, unaryTagged_false b l A (by omega) (by omega)] at he
    cases he

/-- Equal tagged reals have the same original output. -/
theorem unaryTagged_output_eq {b c : Bool} {l m : ℕ} {A B : Oracle}
    (h : unaryTagged b l A = unaryTagged c m B) : A = B := by
  have hl := unaryTagged_label_eq h
  subst m
  funext n
  simpa only [unaryTagged_tail] using congrFun h (n + (l + 2))

theorem measurable_unaryTagged (b : Bool) (l : ℕ) : Measurable (unaryTagged b l) := by
  apply Measurable.of_eval
  intro n
  unfold unaryTagged
  split_ifs <;> fun_prop

private def tagSelect (b : Bool) (l : ℕ) (p : ℕ) : ℕ :=
  if (Nat.unpair p).1 = 0 then bit b
  else if (Nat.unpair p).1 ≤ l then 0
  else if (Nat.unpair p).1 = l + 1 then 1 else (Nat.unpair p).2

private theorem primrec_tagSelect (b : Bool) (l : ℕ) : Primrec (tagSelect b l) := by
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
    (Primrec.const (bit b))
    (Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const l))
      (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const (l + 1)))
        (Primrec.const 1) (Primrec.snd.comp Primrec.unpair)))

/-- A fixed finite unary tag can be added by an actual oracle computation. -/
theorem unaryTagged_reduces (b : Bool) (l : ℕ) (A : Oracle) :
    Reduces (unaryTagged b l A) A := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have ho : Nat.RecursiveIn {oracleFunction A} (oracleFunction A) :=
    .oracle _ (Set.mem_singleton _)
  have hshift := total_primrec (O := {oracleFunction A})
    (Primrec.nat_sub.comp Primrec.id (Primrec.const (l + 2)))
  have hp := total_pair (total_primrec Primrec.id) (total_comp ho hshift)
  have ht := total_comp (total_primrec (primrec_tagSelect b l)) hp
  apply Nat.RecursiveIn.of_eq ht
  intro n
  simp only [tagSelect, Nat.unpair_pair, id_eq, oracleFunction, unaryTagged]
  split_ifs <;> rfl

/-- The original oracle is recovered by skipping the fixed finite tag. -/
theorem reduces_unaryTagged (b : Bool) (l : ℕ) (A : Oracle) :
    Reduces A (unaryTagged b l A) := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have ho : Nat.RecursiveIn {oracleFunction (unaryTagged b l A)}
      (oracleFunction (unaryTagged b l A)) := .oracle _ (Set.mem_singleton _)
  have ht := total_comp ho (total_primrec
    (Primrec.nat_add.comp Primrec.id (Primrec.const (l + 2))))
  change Nat.RecursiveIn {oracleFunction (unaryTagged b l A)}
    (fun n => Part.some (bit (A n)))
  simpa only [oracleFunction, unaryTagged_tail, id_eq] using ht

theorem unaryTagged_equivalent (b : Bool) (l : ℕ) (A : Oracle) :
    Equivalent (unaryTagged b l A) A :=
  ⟨unaryTagged_reduces b l A, reduces_unaryTagged b l A⟩

variable {X : Type*}

/-- The Borel injection obtained by tagging a family of outputs with a label. -/
def taggedOutput (first : X → Bool) (label : X → ℕ) (F : X → Oracle) (x : X) : Oracle :=
  unaryTagged (first x) (label x) (F x)

@[simp] theorem taggedOutput_zero (first : X → Bool) (label : X → ℕ)
    (F : X → Oracle) (x : X) : taggedOutput first label F x 0 = first x :=
  unaryTagged_zero _ _ _

theorem measurable_taggedOutput [MeasurableSpace X]
    {first : X → Bool} {label : X → ℕ} {F : X → Oracle}
    (hfirst : Measurable first) (hlabel : Measurable label) (hF : Measurable F) :
    Measurable (taggedOutput first label F) := by
  have hm : Measurable (fun p : (Bool × ℕ) × Oracle => unaryTagged p.1.1 p.1.2 p.2) :=
    measurable_from_prod_countable_right (fun p => measurable_unaryTagged p.1 p.2)
  exact hm.comp ((hfirst.prodMk hlabel).prodMk hF)

/-- A label separating points in each output fibre makes the tagged map injective. -/
theorem taggedOutput_injective (first : X → Bool) (label : X → ℕ) (F : X → Oracle)
    (hlabel : ∀ x y, label x = label y → F x = F y → x = y) :
    Function.Injective (taggedOutput first label F) := by
  intro x y h
  exact hlabel x y (unaryTagged_label_eq h) (unaryTagged_output_eq h)

/-- At each input, adding its finite tag preserves its actual Turing degree. -/
theorem taggedOutput_equivalent (first : X → Bool) (label : X → ℕ)
    (F : X → Oracle) (x : X) : Equivalent (taggedOutput first label F x) (F x) :=
  unaryTagged_equivalent _ _ _

end Martin.Computability
