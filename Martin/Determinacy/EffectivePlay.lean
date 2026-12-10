module

public import Martin.Computability.PositionCoding
public import Mathlib.Data.Stream.Init

/-!
# Effective plays against a coded binary strategy

A strategy is coded as a Boolean oracle on finite binary histories. Against
an opponent real, chronological finite histories are built by primitive
recursion relative to the joined oracle. The resulting play computes the
opponent real, and is computed by the strategy together with that real.
-/

@[expose] public section

namespace Martin.Determinacy

open Martin.Computability Encodable

/-- The strategy's answers, stored at canonical codes of finite histories. -/
def strategyCode (σ : List Bool → Bool) : Oracle := encodeCoordinates σ

@[simp] theorem strategyCode_apply (σ : List Bool → Bool) (l : List Bool) :
    strategyCode σ (encode l) = σ l := encodeCoordinates_apply σ l

/-- Chronological history after `n` moves. `false` plays at even times and
`true` at odd times; the opponent contributes the bits of `z` in order. -/
def history (σ : List Bool → Bool) (p : Bool) (z : Oracle) : ℕ → List Bool
  | 0 => []
  | n + 1 => history σ p z n ++
      [if n % 2 = bit p then σ (history σ p z n) else z (n / 2)]

/-- The infinite play following the strategy on its own turns. -/
def play (σ : List Bool → Bool) (p : Bool) (z : Oracle) : Oracle :=
  fun n => if n % 2 = bit p then σ (history σ p z n) else z (n / 2)

@[simp] theorem history_zero (σ : List Bool → Bool) (p : Bool) (z : Oracle) :
    history σ p z 0 = [] := rfl

theorem history_succ (σ : List Bool → Bool) (p : Bool) (z : Oracle) (n : ℕ) :
    history σ p z (n + 1) = history σ p z n ++ [play σ p z n] := rfl

@[simp] theorem history_length (σ : List Bool → Bool) (p : Bool) (z : Oracle) (n : ℕ) :
    (history σ p z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [history_succ, List.length_append, List.length_singleton, ih]

/-- The recursive history is exactly the prefix used by the game library. -/
theorem history_eq_take (σ : List Bool → Bool) (p : Bool) (z : Oracle) (n : ℕ) :
    history σ p z n = Stream'.take n (play σ p z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact (congrArg (fun l => l ++ [play σ p z n]) ih).trans
        (Stream'.take_succ' (s := play σ p z) n).symm

theorem play_follows (σ : List Bool → Bool) (p : Bool) (z : Oracle) (n : ℕ)
    (hn : n % 2 = bit p) :
    play σ p z n = σ (Stream'.take n (play σ p z)) := by
  simp only [play, hn, ite_true]
  rw [history_eq_take]

/-- Opponent bits occur at the opposite parity, with no loss or delay. -/
@[simp] theorem play_opponent (σ : List Bool → Bool) (p : Bool) (z : Oracle) (n : ℕ) :
    play σ p z (2 * n + bit (!p)) = z n := by
  have hpar : (2 * n + bit (!p)) % 2 ≠ bit p := by cases p <;> simp [bit]
  have hdiv : (2 * n + bit (!p)) / 2 = n := by cases p <;> simp [bit]; omega
  simp only [play, ite_eq_right hpar, hdiv]

/-- One primitive-recursive query address chooses the relevant joined oracle. -/
def moveQuery (p : Bool) (n h : ℕ) : ℕ :=
  if n % 2 = bit p then 2 * h else 2 * (n / 2) + 1

theorem primrec_moveQuery (p : Bool) : Primrec₂ (moveQuery p) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const (bit p)))
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1))

@[simp] theorem moveQuery_spec (σ : List Bool → Bool) (p : Bool) (z : Oracle)
    (n : ℕ) (l : List Bool) :
    join (strategyCode σ) z (moveQuery p n (encode l)) =
      if n % 2 = bit p then σ l else z (n / 2) := by
  by_cases hn : n % 2 = bit p <;> simp [moveQuery, hn]

private def numberBit (n : ℕ) : Bool := decide (n = 1)

private theorem primrec_numberBit : Primrec numberBit :=
  (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide

@[simp] private theorem numberBit_bit (b : Bool) : numberBit (bit b) = b := by
  cases b <;> rfl

private def appendEncoded (h a : ℕ) : ℕ :=
  encode ((decode (α := List Bool) h).getD [] ++ [numberBit a])

private theorem primrec_appendEncoded : Primrec₂ appendEncoded :=
  Primrec.encode.comp (Primrec.list_append.comp
    (Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.fst))
    (Primrec.list_cons.comp (primrec_numberBit.comp Primrec.snd) (Primrec.const [])))

/-- The entire encoded history function is recursive in the strategy and
opponent oracles. This is one relative primitive recursion for all lengths. -/
theorem history_recursiveIn (σ : List Bool → Bool) (p : Bool) (z : Oracle) :
    Nat.RecursiveIn {oracleFunction (join (strategyCode σ) z)}
      (fun n => Part.some (encode (history σ p z n))) := by
  let O : Set (ℕ →. ℕ) := {oracleFunction (join (strategyCode σ) z)}
  have ho : Nat.RecursiveIn O (oracleFunction (join (strategyCode σ) z)) :=
    .oracle _ (Set.mem_singleton _)
  have hn := total_primrec (O := O)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hh := total_primrec (O := O)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have haddr := total_comp (total_primrec (O := O)
    ((primrec_moveQuery p).comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))) (total_pair hn hh)
  have hs := total_comp (total_primrec (O := O)
    (primrec_appendEncoded.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))) (total_pair hh (total_comp ho haddr))
  have hp := Nat.RecursiveIn.prec
    (total_primrec (O := O) (Primrec.const (encode ([] : List Bool)))) hs
  have h := Nat.RecursiveIn.comp hp
    (total_pair (total_primrec (O := O) (Primrec.const 0))
      (total_primrec (O := O) Primrec.id))
  apply h.of_eq
  intro n
  change (Part.some (Nat.pair 0 n)).bind _ = _
  rw [Part.bind_some]
  simp only [Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [ih]
      simp [appendEncoded, history]

/-- Following the coded strategy uses no information beyond its code and the
opponent real. The program handles all move indices uniformly. -/
theorem play_reduces_join (σ : List Bool → Bool) (p : Bool) (z : Oracle) :
    Reduces (play σ p z) (join (strategyCode σ) z) := by
  apply (reduces_iff_recursiveIn _ _).mpr
  have ho : Nat.RecursiveIn {oracleFunction (join (strategyCode σ) z)}
      (oracleFunction (join (strategyCode σ) z)) :=
    .oracle _ (Set.mem_singleton _)
  have hp := total_pair (total_primrec (O := {oracleFunction (join (strategyCode σ) z)})
    Primrec.id) (history_recursiveIn σ p z)
  have haddr := total_comp (total_primrec
    ((primrec_moveQuery p).comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))) hp
  apply (total_comp ho haddr).of_eq
  intro n
  simp [oracleFunction, play]

/-- The play computes the opponent real by extracting the opposite parity. -/
theorem opponent_reduces_play (σ : List Bool → Bool) (p : Bool) (z : Oracle) :
    Reduces z (play σ p z) := by
  have h := reduces_reindex (play σ p z)
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const (bit (!p)))).to_comp)
  simpa only [Function.comp_def, play_opponent, id_eq] using h

end Martin.Determinacy
