module

public import Martin.Decoder.Voting
public import Martin.Computability.OracleCode

/-!
# The recursive majority decoder

The decoder operates on partial natural-valued parent oracles.  A fixed oracle
program supplies each child. Query zero reads the two first bits and returns
their XOR; a successor query takes a strict majority of the recursive child
answers. Values other than zero or one are rejected at the leaves.

The definitions give exact partial-function semantics. A separate finite-fuel
implementation will establish that this decoder is one actual oracle program.
-/

@[expose] public section

namespace Martin.Decoder

open _root_.Martin.Computability

/-- Interpret a natural-number answer as a bit, rejecting other values. -/
def readBit (p : Part ℕ) : Part Bool :=
  p.bind fun n => if n = 0 then Part.some false else
    if n = 1 then Part.some true else Part.none

@[simp] theorem readBit_some_bit (b : Bool) : readBit (Part.some (bit b)) = Part.some b := by
  cases b <;> simp [readBit, bit]

theorem mem_readBit_iff {p : Part ℕ} {b : Bool} :
    b ∈ readBit p ↔ bit b ∈ p := by
  simp only [readBit, Part.mem_bind_iff]
  constructor
  · rintro ⟨n, hn, hb⟩
    split_ifs at hb with h0 h1
    · subst n
      have he := Part.mem_some_iff.mp hb
      subst b
      exact hn
    · subst n
      have he := Part.mem_some_iff.mp hb
      subst b
      exact hn
    · exact False.elim (Part.notMem_none _ hb)
  · intro hb
    refine ⟨bit b, hb, ?_⟩
    cases b <;> simp [bit]

/-- Ask the fixed predictor for a child's requested natural-number output. -/
def child (Q : OracleCode) (u : ℕ →. ℕ) (s : Fin 64) : ℕ →. ℕ :=
  fun n => OracleCode.eval u Q (Nat.pair s.val n)

/-- The denotational partial decoder, recursive in its requested bit index. -/
noncomputable def decode (Q : OracleCode) (u v : ℕ →. ℕ) : ℕ → Part Bool
  | 0 => (readBit (u 0)).bind (fun a => (readBit (v 0)).map (Bool.xor a))
  | n + 1 => majority (fun s => decode Q (child Q u s) (child Q v s) n)

@[simp] theorem decode_zero (Q : OracleCode) (u v : ℕ →. ℕ) :
    decode Q u v 0 = (readBit (u 0)).bind (fun a =>
      (readBit (v 0)).map (Bool.xor a)) := rfl

@[simp] theorem decode_succ (Q : OracleCode) (u v : ℕ →. ℕ) (n : ℕ) :
    decode Q u v (n + 1) =
      majority (fun s => decode Q (child Q u s) (child Q v s) n) := rfl

/-- Correct parent first bits give the correct zero-th decoder answer. -/
theorem decode_zero_of_bits (Q : OracleCode) {u v : ℕ →. ℕ} {a b : Bool}
    (hu : bit a ∈ u 0) (hv : bit b ∈ v 0) : Bool.xor a b ∈ decode Q u v 0 := by
  rw [decode_zero]
  exact Part.mem_bind_iff.mpr ⟨a, mem_readBit_iff.mpr hu,
    (Part.mem_map_iff (Bool.xor a)).mpr ⟨b, mem_readBit_iff.mpr hv, rfl⟩⟩

/-- Successor correctness is precisely strict majority correctness of children. -/
theorem mem_decode_succ_iff (Q : OracleCode) (u v : ℕ →. ℕ) (n : ℕ) (b : Bool) :
    b ∈ decode Q u v (n + 1) ↔
      HasMajority (fun s => decode Q (child Q u s) (child Q v s) n) b :=
  mem_majority_iff

/-- At least 33 correct child computations force the parent to return their
common bit; the remaining child computations may be wrong or undefined. -/
theorem decode_succ_of_good_children (Q : OracleCode) (u v : ℕ →. ℕ)
    (n : ℕ) (b : Bool) (S : Finset (Fin 64)) (hS : 33 ≤ S.card)
    (hgood : ∀ s ∈ S, b ∈ decode Q (child Q u s) (child Q v s) n) :
    b ∈ decode Q u v (n + 1) :=
  mem_majority_of_card_le S hS hgood

end Martin.Decoder
