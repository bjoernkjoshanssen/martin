module

public import Martin.Decoder.Ordinary
public import Martin.Computability.Join

/-!
# Effective computation of the recursive majority decoder

The ordinary decoder has depth as an input. Compiling finite prefixes of the
two parent oracles into source programs therefore supplies one finite-prefix
simulation at every depth. Fairly searching over prefix length and evaluation
fuel computes its partial limit relative to the joined parent oracle.

The final theorem turns pointwise correctness into actual Turing reducibility.
No totality assumption is needed for the underlying partial computation.
-/

@[expose] public section

namespace Martin.Decoder

open _root_.Martin.Computability
open Encodable Computable

/-- Compile lookup in one parity of a finite joined-oracle prefix. -/
theorem exists_lookup_template (offset : ℕ) :
    ∃ c : Code, ∀ (L : List ℕ) (n : ℕ),
      c.eval (encode (L, n)) = OracleSimulation.lookup L (2 * n + offset) := by
  have h : Partrec (fun p : List ℕ × ℕ =>
      OracleSimulation.lookup p.1 (2 * p.2 + offset)) :=
    OracleSimulation.lookup_partrec.comp fst
      ((Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.const offset)).to_comp)
  obtain ⟨c, hc⟩ := partrec_code h
  exact ⟨c, fun L n => hc (L, n)⟩

/-- A single ordinary finite-prefix program computes the decoder at all depths. -/
theorem exists_finite_decoder (Q : OracleCode) :
    ∃ c : Code, ∀ (L : List ℕ) (n : ℕ),
      c.eval (Nat.pair (encode L) n) =
        (decode Q (fun k => OracleSimulation.lookup L (2 * k))
          (fun k => OracleSimulation.lookup L (2 * k + 1)) n).map bit := by
  obtain ⟨decoder, hdecoder⟩ := exists_ordinary_decoder Q
  obtain ⟨leftTemplate, hleft⟩ := exists_lookup_template 0
  obtain ⟨rightTemplate, hright⟩ := exists_lookup_template 1
  let leftCode (L : List ℕ) : Code := leftTemplate.curry (encode L)
  let rightCode (L : List ℕ) : Code := rightTemplate.curry (encode L)
  have hl : Primrec leftCode := Nat.Partrec.Code.primrec₂_curry.comp
    (Primrec.const leftTemplate) Primrec.encode
  have hr : Primrec rightCode := Nat.Partrec.Code.primrec₂_curry.comp
    (Primrec.const rightTemplate) Primrec.encode
  have heval : Partrec (fun p : List ℕ × ℕ =>
      decoder.eval (encode ((leftCode p.1, rightCode p.1), p.2))) :=
    Nat.Partrec.Code.eval_part.comp (const decoder)
      (Primrec.encode.comp
        (((hl.comp Primrec.fst).pair (hr.comp Primrec.fst)).pair Primrec.snd)).to_comp
  obtain ⟨c, hc⟩ := partrec_code heval
  refine ⟨c, ?_⟩
  intro L n
  have hleval : (leftCode L).eval = fun k => OracleSimulation.lookup L (2 * k) := by
    funext k
    simpa only [leftCode, Nat.Partrec.Code.eval_curry, Nat.add_zero,
      encode_prod_val, encode_nat] using hleft L k
  have hreval : (rightCode L).eval = fun k => OracleSimulation.lookup L (2 * k + 1) := by
    funext k
    simpa only [rightCode, Nat.Partrec.Code.eval_curry,
      encode_prod_val, encode_nat] using hright L k
  change c.eval (encode (L, n)) = _
  rw [hc, hdecoder, hleval, hreval]

/-- The partial decoder is recursive in the joined parent oracle, uniformly
over its depth input. Failed child computations may diverge. -/
theorem decode_recursiveIn (Q : OracleCode) (u v : Oracle) :
    Nat.RecursiveIn {oracleFunction (join u v)}
      (fun n => (decode Q (oracleFunction u) (oracleFunction v) n).map bit) := by
  obtain ⟨c, hc⟩ := exists_finite_decoder Q
  apply OracleSimulation.compute_partial_of_finite (fun k => bit (join u v k)) _ c
  intro n
  have hu (k : ℕ) : Approximates (oracleFunction u k) (fun m =>
      OracleSimulation.lookup
        (OracleSimulation.oraclePrefix (fun k => bit (join u v k)) m) (2 * k)) := by
    simpa only [oracleFunction, join_even] using
      OracleSimulation.prefix_approximates (fun k => bit (join u v k)) (2 * k)
  have hv (k : ℕ) : Approximates (oracleFunction v k) (fun m =>
      OracleSimulation.lookup
        (OracleSimulation.oraclePrefix (fun k => bit (join u v k)) m) (2 * k + 1)) := by
    simpa only [oracleFunction, join_odd] using
      OracleSimulation.prefix_approximates (fun k => bit (join u v k)) (2 * k + 1)
  simpa only [hc] using (decode_approximates Q hu hv n).map bit

/-- The recursion proof supplies actual oracle-program syntax for all inputs. -/
theorem exists_decoder_code (Q : OracleCode) (u v : Oracle) :
    ∃ c : OracleCode, ∀ n,
      OracleCode.eval (oracleFunction (join u v)) c n =
        (decode Q (oracleFunction u) (oracleFunction v) n).map bit := by
  obtain ⟨c, hc⟩ := OracleCode.exists_code (decode_recursiveIn Q u v)
  exact ⟨c, congrFun hc⟩

/-- A correct decoder computes its target from the join of its parent oracles. -/
theorem decode_reduces (Q : OracleCode) {b u v : Oracle}
    (hdecode : ∀ n, b n ∈ decode Q (oracleFunction u) (oracleFunction v) n) :
    Reduces b (join u v) := by
  apply (reduces_iff_recursiveIn _ _).mpr
  apply (decode_recursiveIn Q u v).of_eq
  intro n
  exact Part.eq_some_iff.mpr ((Part.mem_map_iff bit).mpr ⟨b n, hdecode n, rfl⟩)

end Martin.Decoder
