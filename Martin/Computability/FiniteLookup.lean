module

public import Martin.Computability.OracleCode
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Compiling finite lookup tables into oracle programs

A finite table of oracle-program syntax can be compiled into one program that
reads a fixed finite prefix of its oracle and executes the selected entry.
The construction is uniform in the oracle.  Branches are guarded before their
evaluation, so a diverging unselected branch does not prevent the selected
branch from returning.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Martin.Computability.OracleCode

/-- An ordinary partial recursive function has an oracle-program code that
works uniformly for every oracle, without querying that oracle. -/
theorem exists_closed_code {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ c : OracleCode, ∀ g, eval g c = f := by
  induction hf with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | succ => exact ⟨.succ, fun _ => rfl⟩
  | left => exact ⟨.left, fun _ => rfl⟩
  | right => exact ⟨.right, fun _ => rfl⟩
  | pair _ _ hc hd =>
      obtain ⟨c, hc⟩ := hc
      obtain ⟨d, hd⟩ := hd
      exact ⟨.pair c d, fun g => by simp only [eval, hc g, hd g]⟩
  | comp _ _ hc hd =>
      obtain ⟨c, hc⟩ := hc
      obtain ⟨d, hd⟩ := hd
      exact ⟨.comp c d, fun g => by simp only [eval, hc g, hd g]⟩
  | prec _ _ hc hd =>
      obtain ⟨c, hc⟩ := hc
      obtain ⟨d, hd⟩ := hd
      exact ⟨.prec c d, fun g => by simp only [eval, hc g, hd g]⟩
  | rfind _ hc =>
      obtain ⟨c, hc⟩ := hc
      exact ⟨.find c, fun g => by simp only [eval, hc g]⟩

/-- A fixed numeral, ignoring the input and oracle. -/
def constCode : ℕ → OracleCode
  | 0 => .zero
  | n + 1 => .comp .succ (constCode n)

@[simp] theorem eval_constCode (g : ℕ →. ℕ) (k n : ℕ) :
    eval g (constCode k) n = Part.some k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (eval g (constCode k) n).bind (fun j => Part.some (j + 1)) = _
      rw [ih]
      exact Part.bind_some _ _

/-- The identity program. -/
def idCode : OracleCode := .pair .left .right

@[simp] theorem eval_idCode (g : ℕ →. ℕ) (n : ℕ) :
    eval g idCode n = Part.some n := by
  simp [idCode, eval, Seq.seq]

/-- Execute `c` only when the second input component is one.  At zero this
returns immediately, without running `c`. -/
def guardCode (c : OracleCode) : OracleCode := .prec .zero (.comp c .left)

@[simp] theorem eval_guardCode_zero (g : ℕ →. ℕ) (c : OracleCode) (n : ℕ) :
    eval g (guardCode c) (Nat.pair n 0) = Part.some 0 := by
  simp only [guardCode, eval, Nat.unpair_pair]
  rfl

@[simp] theorem eval_guardCode_one (g : ℕ →. ℕ) (c : OracleCode) (n : ℕ) :
    eval g (guardCode c) (Nat.pair n 1) = eval g c n := by
  simp only [guardCode, eval, Nat.unpair_pair]
  change (Part.some 0).bind (fun _ => (Part.some n).bind (eval g c)) = _
  rw [Part.bind_some, Part.bind_some]

/-- Select between two possibly partial programs using a test that returns
zero or one.  Only the selected program is run. -/
theorem exists_branch_code (test c₀ c₁ : OracleCode) :
    ∃ c : OracleCode, ∀ (g : ℕ →. ℕ) (n : ℕ) (b : Bool),
      eval g test n = Part.some (bit b) →
      eval g c n = eval g (if b then c₁ else c₀) n := by
  have hflip : Nat.Partrec (fun n => Part.some (1 - n)) :=
    Nat.Partrec.of_primrec (Primrec.nat_iff.mp
      (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id))
  have hadd : Nat.Partrec (fun n => Part.some ((Nat.unpair n).1 + (Nat.unpair n).2)) :=
    Nat.Partrec.of_primrec (Primrec.nat_iff.mp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨flip, hflip⟩ := exists_closed_code hflip
  obtain ⟨add, hadd⟩ := exists_closed_code hadd
  refine ⟨.comp add (.pair
    (.comp (guardCode c₀) (.pair idCode (.comp flip test)))
    (.comp (guardCode c₁) (.pair idCode test))), ?_⟩
  intro g n b hb
  have hpair (d : OracleCode) : eval g (.pair idCode d) n =
      (eval g d n).map (Nat.pair n) := by
    simp [eval, eval_idCode, Seq.seq]
  have htest : eval g (.comp flip test) n = Part.some (1 - bit b) := by
    change (eval g test n).bind (eval g flip) = _
    rw [hb, Part.bind_some, hflip]
  have h₀ : eval g (.comp (guardCode c₀) (.pair idCode (.comp flip test))) n =
      eval g (guardCode c₀) (Nat.pair n (1 - bit b)) := by
    change (eval g (.pair idCode (.comp flip test)) n).bind (eval g (guardCode c₀)) = _
    rw [hpair, htest, Part.map_some, Part.bind_some]
  have h₁ : eval g (.comp (guardCode c₁) (.pair idCode test)) n =
      eval g (guardCode c₁) (Nat.pair n (bit b)) := by
    change (eval g (.pair idCode test) n).bind (eval g (guardCode c₁)) = _
    rw [hpair, hb, Part.map_some, Part.bind_some]
  change (Nat.pair <$> eval g (.comp (guardCode c₀) (.pair idCode (.comp flip test))) n <*>
    eval g (.comp (guardCode c₁) (.pair idCode test)) n).bind (eval g add) = _
  rw [h₀, h₁, hadd]
  cases b <;> simp [bit, eval_guardCode_zero, eval_guardCode_one, Seq.seq,
    Part.bind_map, Part.bind_some, Part.bind_some_right, Part.bind_assoc]

/-- Branch on one fixed bit of a Boolean oracle, preserving partiality of the
selected program. -/
theorem exists_oracle_bit_branch (k : ℕ) (c₀ c₁ : OracleCode) :
    ∃ c : OracleCode, ∀ (u : Oracle) (n : ℕ),
      eval (oracleFunction u) c n =
        eval (oracleFunction u) (if u k then c₁ else c₀) n := by
  obtain ⟨c, hc⟩ := exists_branch_code (.comp .query (constCode k)) c₀ c₁
  refine ⟨c, fun u n => hc (oracleFunction u) n (u k) ?_⟩
  change (eval (oracleFunction u) (constCode k) n).bind (oracleFunction u) = _
  rw [eval_constCode, Part.bind_some]
  rfl

/-- A table selected by a finite oracle prefix compiles to one fixed oracle
program.  Equality is of partial computations, so the theorem also covers
table entries that diverge on the requested input. -/
theorem exists_prefix_lookup_code {N : ℕ}
    (t : (Fin N → Bool) → OracleCode) :
    ∃ q : OracleCode, ∀ (u : Oracle) (n : ℕ),
      eval (oracleFunction u) q n =
        eval (oracleFunction u) (t (fun i => u i)) n := by
  induction N with
  | zero =>
      refine ⟨t Fin.elim0, ?_⟩
      intro u n
      have h : (Fin.elim0 : Fin 0 → Bool) = (fun i : Fin 0 => u i) :=
        funext fun i => Fin.elim0 i
      rw [h]
  | succ N ih =>
      obtain ⟨q₀, h₀⟩ := ih (fun w => t (Fin.snoc w false))
      obtain ⟨q₁, h₁⟩ := ih (fun w => t (Fin.snoc w true))
      obtain ⟨q, hq⟩ := exists_oracle_bit_branch N q₀ q₁
      refine ⟨q, ?_⟩
      intro u n
      have hsnoc : Fin.snoc (fun i : Fin N => u i) (u N) =
          (fun i : Fin (N + 1) => u i) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simp
      rw [hq]
      cases h : u N with
      | false =>
          simp only [Bool.false_eq_true, ite_false, h₀]
          rw [h] at hsnoc
          rw [hsnoc]
      | true =>
          simp only [ite_true, h₁]
          rw [h] at hsnoc
          rw [hsnoc]

/-- A fixed finite family of oracle programs compiles into one dispatcher.
The first paired input component selects the program and the second supplies
its input.  The equality holds for every oracle, including partial oracles. -/
theorem exists_finite_dispatch_code {m : ℕ} (t : Fin m → OracleCode) :
    ∃ q : OracleCode, ∀ (g : ℕ →. ℕ) (i : Fin m) (j : ℕ),
      eval g q (Nat.pair i.val j) = eval g (t i) j := by
  induction m with
  | zero => exact ⟨.zero, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
      obtain ⟨q₀, h₀⟩ := ih (fun i => t i.castSucc)
      have htest : Nat.Partrec (fun p => Part.some
          (if (Nat.unpair p).1 = m then 1 else 0)) :=
        Nat.Partrec.of_primrec (Primrec.nat_iff.mp
          (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const m))
            (Primrec.const 1) (Primrec.const 0)))
      obtain ⟨test, htest⟩ := exists_closed_code htest
      obtain ⟨q, hq⟩ := exists_branch_code test q₀ (.comp (t (Fin.last m)) .right)
      refine ⟨q, ?_⟩
      intro g i j
      induction i using Fin.lastCases with
      | last =>
          have hb : eval g test (Nat.pair (Fin.last m).val j) = Part.some (bit true) := by
            rw [htest]
            simp [bit]
          rw [hq g _ true hb]
          simp [eval, Part.bind_some]
      | cast i =>
          have hb : eval g test (Nat.pair i.castSucc.val j) = Part.some (bit false) := by
            rw [htest]
            simp [bit, Nat.ne_of_lt i.isLt]
          rw [hq g _ false hb]
          exact h₀ g i j

/-- Compile a finite-prefix table of finite program families to one program
with paired family-index/input queries. -/
theorem exists_prefix_dispatch_code {N m : ℕ}
    (t : (Fin N → Bool) → Fin m → OracleCode) :
    ∃ q : OracleCode, ∀ (u : Oracle) (i : Fin m) (j : ℕ),
      eval (oracleFunction u) q (Nat.pair i.val j) =
        eval (oracleFunction u) (t (fun k => u k) i) j := by
  classical
  choose family hfamily using fun w => exists_finite_dispatch_code (t w)
  obtain ⟨q, hq⟩ := exists_prefix_lookup_code family
  refine ⟨q, ?_⟩
  intro u i j
  rw [hq]
  exact hfamily _ (oracleFunction u) i j

end Martin.Computability.OracleCode
