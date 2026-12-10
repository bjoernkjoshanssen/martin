module

public import Martin.Decoder.Semantics
public import Martin.Computability.OracleSimulation

/-!
# Fair approximation of the recursive decoder

Finite stages preserve every established answer and eventually reveal each
answer that exists. Strict majority commutes with such approximations because
there are only finitely many voting children.
-/

@[expose] public section

namespace Martin.Decoder

open _root_.Martin.Computability

/-- Fairly improving the individual votes fairly improves their majority. -/
theorem majority_approximates {v : Fin 64 → Part Bool}
    {vs : ℕ → Fin 64 → Part Bool}
    (h : ∀ s, Approximates (v s) (fun m => vs m s)) :
    Approximates (majority v) (fun m => majority (vs m)) := by
  classical
  constructor
  · intro m b hb
    exact majority_mono (fun s c hc => (h s).1 m c hc) hb
  · intro b hb
    have hex (s : Fin 64) : ∃ M, ∀ m, M ≤ m → b ∈ v s → b ∈ vs m s := by
      by_cases hs : b ∈ v s
      · obtain ⟨M, hM⟩ := (h s).2 b hs
        exact ⟨M, fun m hm _ => hM m hm⟩
      · exact ⟨0, fun _ _ hv => False.elim (hs hv)⟩
    choose M hM using hex
    refine ⟨Finset.univ.sup M, ?_⟩
    intro m hm
    apply mem_majority_iff.mpr
    exact (mem_majority_iff.mp hb).trans (Finset.card_le_card (fun s hs =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ s,
        hM s m ((Finset.le_sup (Finset.mem_univ s)).trans hm)
          (Finset.mem_filter.mp hs).2⟩))

/-- The computable option majority fairly approximates the semantic majority. -/
theorem majorityOption_approximates {v : Fin 64 → Part Bool}
    {vs : ℕ → Fin 64 → Option Bool}
    (h : ∀ s, Approximates (v s) (fun m => (vs m s : Part Bool))) :
    Approximates (majority v) (fun m => (majorityOption (vs m) : Part Bool)) := by
  have heq (m : ℕ) : (majorityOption (vs m) : Part Bool) =
      majority (fun s => (vs m s : Part Bool)) := by
    apply Part.ext
    intro b
    exact Part.mem_coe.trans majorityOption_spec
  simpa only [heq] using majority_approximates h

/-- Valid-bit filtering preserves fair approximation. -/
theorem readBit_approximates {p : Part ℕ} {ps : ℕ → Part ℕ}
    (h : Approximates p ps) :
    Approximates (readBit p) (fun m => readBit (ps m)) :=
  h.bind (fun _ => Approximates.const _)

/-- Fair approximation of both parent oracles fairly approximates every
fixed-depth decoder computation. -/
theorem decode_approximates (Q : OracleCode)
    {u v : ℕ →. ℕ} {us vs : ℕ → ℕ →. ℕ}
    (hu : ∀ k, Approximates (u k) (fun m => us m k))
    (hv : ∀ k, Approximates (v k) (fun m => vs m k)) :
    ∀ j, Approximates (decode Q u v j) (fun m => decode Q (us m) (vs m) j) := by
  intro j
  induction j generalizing u v us vs with
  | zero =>
      exact (readBit_approximates (hu 0)).bind
        (fun a => (readBit_approximates (hv 0)).map (Bool.xor a))
  | succ j ih =>
      apply majority_approximates
      intro s
      exact ih (fun k => OracleCode.eval_approximates hu Q (Nat.pair s.val k))
        (fun k => OracleCode.eval_approximates hv Q (Nat.pair s.val k))

end Martin.Decoder
