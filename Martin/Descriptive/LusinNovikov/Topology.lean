module

/-
Copyright (c) 2024 Connor Gordon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Connor Gordon

Ported from crgordon0/LusinNovikovLean, commit
0f35b27d7c8f86dc17cc87085e399e9957bf6541, LusinNovikovMathlib.lean.
This module contains its separable metric geometry arguments.
-/
public import Martin.Descriptive.LusinNovikov.Basic

/-!
# Countable decompositions in separable metric spaces

The complement of the diagonal in a closed square is covered by products of
small closed sets. The codomain likewise admits a countable small-diameter
closed cover. These are the geometric inputs for the non-null splitting step.
-/

@[expose] public section

-- Retain the upstream proof structure while updating its mathematical APIs.
set_option linter.style.multiGoal false

namespace Martin.Descriptive.LusinNovikov

variable {α β : Type*}

/- From here on out, we assume that α and β are separable metric spaces -/
variable [mα : MetricSpace α] [sα : TopologicalSpace.SeparableSpace α]
variable [mβ : MetricSpace β] [sβ : TopologicalSpace.SeparableSpace β]

section Topology

open TopologicalSpace Bornology

/- Observation 1 : Given a closed u in α and ε > 0, we can find closed disjoint
sets (v n | n : ℕ) and (w n | n : ℕ) of diameter ≤ 2ε such that
(u)² = ⋃ n : ℕ, v n ×ˢ w n. -/
omit sα in
lemma ediam_diam_aux {u : Set α} (ubdd : IsBounded u) : Metric.ediam u =
  ENNReal.ofReal (Metric.diam u) := by
    have : Metric.ediam u ≠ ⊤ := by
      rw[ne_eq, Metric.ediam_eq_top_iff_unbounded, not_not]
      exact ubdd
    unfold Metric.diam
    rw [ENNReal.ofReal_toReal this]

lemma decomp_of_sq_minus_diag_u_real {u : Set α} {ε : ℝ} (uclosed : IsClosed u)
  (unonempty : Set.Nonempty u) (εpos : ε > 0)
  : ∃ v : ℕ → Set α, ∃ w : ℕ → Set α,
  sq_minus_diag u = ⋃ n : ℕ, v n ×ˢ w n
  ∧ (∀ n : ℕ, (v n) ⊆ u) ∧ (∀ n : ℕ, (w n) ⊆ u)
  ∧ (∀ n : ℕ, IsClosed (v n)) ∧ (∀ n : ℕ, IsClosed (w n))
  ∧ (∀ n : ℕ, IsBounded (v n))
  ∧ (∀ n : ℕ, IsBounded (w n))
  ∧ (∀ n : ℕ, Metric.diam (v n) ≤ ε)
  ∧ (∀ n : ℕ, Metric.diam (w n) ≤ ε)
  ∧ (∀ n : ℕ, v n ≠ w n)
  := by
    -- Pick a point in u (to be used later)
    have unonempty' := unonempty
    choose x0 hx0 using unonempty'
    -- Prove u is separable
    have Usep : SeparableSpace u := inferInstance
    -- Pick a dense sequence from u
    have unonempty : Nonempty u := by
      rw[Set.nonempty_iff_ne_empty', ←Set.nonempty_iff_ne_empty]
      exact unonempty
    choose D Ddense using exists_dense_seq u
    have dist_coer : ∀ i j, dist (D i) (D j) = dist (D i : α) (D j) := fun i j => rfl
    let v (n : ℕ × ℕ) : Set α := if dist (D n.1) (D n.2) = 0 then ∅ else
      u ∩ Metric.closedBall (D n.1) (min (ε/2) (1/3 * dist (D n.1) (D n.2)))
    let w (n : ℕ × ℕ) : Set α := if dist (D n.1) (D n.2) = 0 then {x0} else
      u ∩ Metric.closedBall (D n.2) (min (ε/2) (1/3 * dist (D n.1) (D n.2)))
    have hdecomp : ⋃ n : ℕ × ℕ, v n ×ˢ w n = sq_minus_diag u := by
      ext x; constructor
      -- Prove the forward containment
      · intro hx
        rw[Set.mem_iUnion] at hx
        obtain ⟨i, hi⟩ := hx
        simp only [v, w] at hi; split at hi
        · simp only [Set.empty_prod, Set.mem_empty_iff_false] at hi
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_inter_iff,
          Metric.mem_closedBall, le_min_iff] at hi
        simp only [sq_minus_diag, ne_eq, Set.mem_ofPred_eq]
        constructor; exact hi.1.1; constructor; exact hi.2.1
        rw[←dist_eq_zero]
        intro hdist
        have hcont := dist_triangle4 (D i.1 : α) x.1 x.2 (D i.2)
        rw [hdist] at hcont
        have hcont2 := add_le_add hi.1.2.2 hi.2.2.2
        simp only [add_zero] at hcont hcont2
        rw[dist_comm] at hcont2
        have hcont3 := le_trans hcont hcont2
        ring_nf at hcont3
        rw[dist_coer i.1 i.2, le_mul_iff_one_le_right] at hcont3
        norm_num at hcont3
        apply lt_of_le_of_ne
        exact dist_nonneg
        rw[ne_eq, eq_comm]; next h => exact h
      -- Setting up things for the backward containment
      intro hx
      simp only [sq_minus_diag, ne_eq, Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hx1, hx2, hne⟩
      set r := dist x.1 x.2
      have : min (ε/2) (r/6) > 0 := by
        apply lt_min
        simp only [Nat.ofNat_pos, div_pos_iff_of_pos_right, εpos]
        simp only [Nat.ofNat_pos, div_pos_iff_of_pos_right]
        rw[←ne_eq, ←dist_ne_zero] at hne
        apply lt_of_le_of_ne
        exact dist_nonneg
        exact hne.symm
      rw[Metric.denseRange_iff] at Ddense
      -- Obtain the sets our given point is going to be in
      choose a ha using Ddense ⟨x.1, hx1⟩ (min (ε/2) (r/6)) this
      choose b hb using Ddense ⟨x.2, hx2⟩ (min (ε/2) (r/6)) this
      rw[Set.mem_iUnion]
      use (a,b)
      -- Show that D a and D b are different because x.1 and x.2 are too far apart
      have hab : D a ≠ D b := by
        intro heq
        rw[←zero_eq_dist] at heq
        have hcont := dist_triangle4 x.1 (D a : α) (D b) x.2
        have : dist x.1 x.2 ≤ 2/6 * dist x.1 x.2 := by
          apply le_trans hcont _
          have aux1 : dist x.1 (D a : α) ≤ r/6 := by
            exact le_trans (le_of_lt ha) (min_le_right _ _)
          have aux2 : dist (D a : α) (D b) ≤ 0 := le_of_eq heq.symm
          have aux3 : dist (D b : α) x.2 ≤ r/6 := by
            rw[dist_comm]
            exact le_trans (le_of_lt hb) (min_le_right _ _)
          have ineq2 := add_le_add (add_le_add aux1 aux2) aux3
          apply le_trans ineq2 _
          apply le_of_eq
          dsimp [r]
          ring
        rw[le_mul_iff_one_le_left] at this
        norm_num at this
        rw[←ne_eq, ←dist_ne_zero] at hne
        apply lt_of_le_of_ne
        exact dist_nonneg
        exact hne.symm
      -- Start proving the containment
      constructor
      -- Prove x.1 is in v (a,b)
      · simp only [dist_eq_zero, Set.mem_ite_empty_left, Set.mem_inter_iff,
          Metric.mem_closedBall, le_min_iff, v]
        constructor; exact hab
        constructor; exact hx1
        constructor; exact le_trans (le_of_lt ha) (min_le_left _ _)
        apply le_of_not_gt
        intro hdist
        have hdist : dist (D a) (D b) ≤ 3 * dist x.1 (D a) := by
          linarith
        have hcont := dist_triangle4 x.1 (D a) (D b) x.2
        have : dist x.1 x.2 ≤ 5/6 * dist x.1 x.2 := by
          apply le_trans hcont
          have aux1 : dist x.1 (D a) ≤ r/6 := by
            exact le_trans (le_of_lt ha) (min_le_right _ _)
          have aux2 : dist (D a) (D b) ≤ 3 * r/6 := by
            apply le_trans hdist
            rw[mul_div_assoc]
            apply mul_le_mul
            norm_num
            exact aux1
            exact dist_nonneg
            norm_num
          have aux3 : dist (D b : α) x.2 ≤ r/6 := by
            rw[dist_comm]; exact le_trans (le_of_lt hb) (min_le_right _ _)
          have ineq2 := add_le_add (add_le_add aux1 aux2) aux3
          apply le_trans ineq2 _
          ring_nf
          apply le_of_eq
          rfl
        rw[le_mul_iff_one_le_left] at this
        norm_num at this
        rw[←ne_eq, ←dist_ne_zero] at hne
        apply lt_of_le_of_ne
        exact dist_nonneg
        exact hne.symm
      -- Prove x.2 is in w
      rw[ne_eq, ←dist_eq_zero] at hab
      simp only [w]
      rw[ite_eq_right hab, Set.mem_inter_iff, Metric.mem_closedBall, le_min_iff]
      constructor; exact hx2
      constructor; exact le_trans (le_of_lt hb) (min_le_left _ _)
      apply le_of_not_gt
      intro hdist
      have hdist : dist (D a) (D b) ≤ 3 * dist x.2 (D b) := by
        linarith
      have hcont := dist_triangle4 x.1 (D a) (D b) x.2
      have : dist x.1 x.2 ≤ 5/6 * dist x.1 x.2 := by
        apply le_trans hcont
        have aux1 : dist (D b : α) x.2 ≤ r/6 := by
          rw[dist_comm]; exact le_trans (le_of_lt hb) (min_le_right _ _)
        have aux2 : dist (D a) (D b) ≤ 3 * r/6 := by
          apply le_trans hdist
          rw[mul_div_assoc, dist_comm]
          apply mul_le_mul
          norm_num
          exact aux1
          exact dist_nonneg
          norm_num
        have aux3 : dist x.1 (D a) ≤ r/6 := by
          exact le_trans (le_of_lt ha) (min_le_right _ _)
        have ineq2 := add_le_add (add_le_add aux3 aux2) aux1
        apply le_trans ineq2 _
        ring_nf
        apply le_of_eq
        rfl
      rw[le_mul_iff_one_le_left] at this
      norm_num at this
      rw[←ne_eq, ←dist_ne_zero] at hne
      apply lt_of_le_of_ne
      exact dist_nonneg
      exact hne.symm
    -- Define the actual covers we'll be using
    let v' (n : ℕ) : Set α := v (Nat.unpair n)
    let w' (n : ℕ) : Set α := w (Nat.unpair n)
    use v'
    use w'
    constructor
    -- Prove the decomposition works
    · rw[←hdecomp]
      ext x; constructor
      · intro hx
        rw[Set.mem_iUnion] at hx ⊢
        obtain ⟨n, hn⟩ := hx
        use Nat.pair n.1 n.2
        simp only [v, w, v', w', Nat.unpair_pair] at hn ⊢
        exact hn
      intro hx
      rw[Set.mem_iUnion] at hx ⊢
      obtain ⟨n, hn⟩ := hx
      use Nat.unpair n
    constructor
    -- Prove v' n ⊆ u
    · intro n; simp only [v, v']; split
      exact Set.empty_subset _
      exact Set.inter_subset_left
    constructor
    -- Prove w' n ⊆ u
    · intro n; simp only [w, w']; split
      intro x hx; rw[Set.mem_singleton_iff] at hx; rw[hx]; exact hx0
      exact Set.inter_subset_left
    constructor
    -- Prove v' n is closed
    · intro n; simp only [v, v']; split
      exact isClosed_empty
      apply IsClosed.inter
      exact uclosed
      exact Metric.isClosed_closedBall
    constructor
    -- Prove w' n is closed
    · intro n; simp only [w, w']; split
      exact T1Space.t1 x0
      apply IsClosed.inter
      exact uclosed
      exact Metric.isClosed_closedBall
    constructor
    -- Prove v' n is bounded
    · intro n; simp only [v', v]; split
      exact isBounded_empty
      apply IsBounded.subset Metric.isBounded_closedBall
      exact Set.inter_subset_right
    constructor
    -- Prove w' n is bounded
    · intro n; simp only [w', w]; split
      exact isBounded_singleton
      apply IsBounded.subset Metric.isBounded_closedBall
      exact Set.inter_subset_right
    constructor
    -- Prove v' n has small diameter
    · intro n; simp only [v, v']; split
      exact le_trans (le_of_eq Metric.diam_empty) (le_of_lt εpos)
      have : 0 ≤ ε/2 := by
        apply le_of_lt
        simp only [Nat.ofNat_pos, div_pos_iff_of_pos_right]
        exact εpos
      have : Metric.diam (Metric.closedBall (D (Nat.unpair n).1 : α) (ε/2))
        ≤ ε := by
        apply le_trans (Metric.diam_closedBall this) _
        apply le_of_eq
        ring_nf
      apply le_trans _ this
      apply Metric.diam_mono
      apply _root_.subset_trans (Set.inter_subset_right) _
      apply Metric.closedBall_subset_closedBall
      exact min_le_left _ _
      exact Metric.isBounded_closedBall
    constructor
    -- Prove w' n has small diameter
    · intro n; simp only [w, w']; split
      exact le_trans (le_of_eq Metric.diam_singleton) (le_of_lt εpos)
      have : 0 ≤ ε/2 := by
        apply le_of_lt
        simp only [Nat.ofNat_pos, div_pos_iff_of_pos_right]
        exact εpos
      have : Metric.diam (Metric.closedBall (D (Nat.unpair n).2 : α) (ε/2))
        ≤ ε := by
        apply le_trans (Metric.diam_closedBall this) _
        apply le_of_eq
        ring_nf
      apply le_trans _ this
      apply Metric.diam_mono
      apply _root_.subset_trans (Set.inter_subset_right) _
      apply Metric.closedBall_subset_closedBall
      exact min_le_left _ _
      exact Metric.isBounded_closedBall
    -- Prove v n ≠ w n
    intro n; simp only [v, v', w, w']; split
    · have := Set.singleton_nonempty x0
      exact (Set.Nonempty.ne_empty this).symm
    have : (D (Nat.unpair n).fst : α) ∉ u ∩ Metric.closedBall
      (D (Nat.unpair n).snd : α) (min (ε / 2) (1 / 3 *
      dist (D (Nat.unpair n).fst) (D (Nat.unpair n).snd))) := by
      intro hcont
      rw[Set.mem_inter_iff] at hcont
      rcases hcont with ⟨_, hcont⟩
      rw[Metric.mem_closedBall] at hcont
      have hcont' := le_trans hcont (min_le_right _ _)
      rw[dist_coer _ _] at hcont'
      rw[le_mul_iff_one_le_left] at hcont'
      norm_num at hcont'
      apply lt_of_le_of_ne
      exact dist_nonneg
      rw[ne_eq, eq_comm]; next h h2 => exact h
    rw[ne_eq, subset_antisymm_iff, not_and_or]
    apply Or.inl
    rw[Set.not_subset]
    use (D (Nat.unpair n).1)
    constructor
    apply Set.mem_inter
    simp only [Subtype.coe_prop]
    apply Metric.mem_closedBall_self _
    · apply le_min
      apply le_of_lt
      simp only [Nat.ofNat_pos, div_pos_iff_of_pos_right]
      exact εpos
      simp only [one_div, inv_pos, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left, dist_nonneg]
    exact this

lemma decomp_of_sq_minus_diag {u : Set α} {ε : ENNReal} (uclosed : IsClosed u)
  (unonempty : Set.Nonempty u) (εpos : ε > 0)
  : ∃ v : ℕ → Set α, ∃ w : ℕ → Set α,
  sq_minus_diag u = ⋃ n : ℕ, v n ×ˢ w n
  ∧ (∀ n : ℕ, (v n) ⊆ u) ∧ (∀ n : ℕ, (w n) ⊆ u)
  ∧ (∀ n : ℕ, IsClosed (v n)) ∧ (∀ n : ℕ, IsClosed (w n))
  ∧ (∀ n : ℕ, Metric.ediam (v n) ≤ ε)
  ∧ (∀ n : ℕ, Metric.ediam (w n) ≤ ε)
  ∧ (∀ n : ℕ, v n ≠ w n)
  := by
    by_cases ε = ⊤
    · choose v w hdecomp vsub wsub vclosed wclosed _ _ _ _ hne using
      decomp_of_sq_minus_diag_u_real uclosed unonempty Real.zero_lt_one
      use v; use w
      next h _ _ _ _ =>
        rw[h]
        exact ⟨hdecomp, vsub, wsub, vclosed, wclosed, fun n => OrderTop.le_top (Metric.ediam (v n)),
          fun n => OrderTop.le_top (Metric.ediam (w n)), hne⟩
    have : ε.toReal > 0 := by
      next h =>
        refine ENNReal.toReal_pos ?ha₀ h
        exact ne_of_gt εpos
    choose v w hdecomp vsub wsub vclosed wclosed vbdd wbdd vdiam wdiam hne using
      decomp_of_sq_minus_diag_u_real uclosed unonempty this
    use v; use w
    next h =>
      have vdiam' : ∀ n : ℕ, Metric.ediam (v n) ≤ ε := by
        intro n
        rw[ediam_diam_aux]
        exact (ENNReal.ofReal_le_iff_le_toReal h).mpr (vdiam n)
        exact vbdd n
      have wdiam' : ∀ n : ℕ, Metric.ediam (w n) ≤ ε := by
        intro n
        rw[ediam_diam_aux]
        exact (ENNReal.ofReal_le_iff_le_toReal h).mpr (wdiam n)
        exact wbdd n
      exact ⟨hdecomp, vsub, wsub, vclosed, wclosed, vdiam', wdiam', hne⟩

/- Observation 2 : Given ε > 0, we can cover β by countably many many sets of
diameter ≤ 2ε -/
lemma localization {ε : ENNReal} (εpos : ε > 0)
  : ∃ v : ℕ → Set β, ⋃ n : ℕ, v n = Set.univ
  ∧ (∀ n : ℕ, Metric.ediam (v n) ≤ ε)
  ∧ ∀ n : ℕ, IsClosed (v n)
  := by
    by_cases h : Nonempty β
    choose D Ddense using exists_dense_seq β
    let v (n : ℕ) := Metric.closedEBall (D n) (ε/2)
    use v
    constructor
    · ext x; constructor
      intro _; trivial
      intro _
      simp only [DenseRange, Dense, EMetric.mem_closure_iff, gt_iff_lt,
        Set.mem_range, exists_exists_eq_and] at Ddense
      have : 0 < (ε/2) := by
        exact ENNReal.div_pos_iff.mpr ⟨ne_of_gt εpos, by norm_num⟩
      specialize Ddense x (ε/2) this
      obtain ⟨a, ha⟩ := Ddense
      simp only [v, Set.mem_iUnion, Metric.mem_closedEBall]
      use a; exact le_of_lt ha
    constructor
    · intro n
      apply le_trans Metric.ediam_closedEBall_le _
      rw[mul_comm, ENNReal.div_mul_cancel]
      all_goals norm_num
    intro n; exact Metric.isClosed_closedEBall
    rw[not_nonempty_iff] at h
    let v (_ : ℕ) : Set β := ∅
    use v
    simp only [Set.iUnion_empty, Metric.ediam_empty, zero_le, forall_const, isClosed_discrete,
      and_self, and_true, v]
    symm; rw[Set.univ_eq_empty_iff]; exact h

end Topology

end Martin.Descriptive.LusinNovikov
