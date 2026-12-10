/-
Copyright (c) 2024 Connor Gordon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Connor Gordon
-/
module

public import Martin.Descriptive.LusinNovikov.Topology

/-!
# The Lusin–Novikov dichotomy via splitting closed sets

Adapted from Connor Gordon's `LusinNovikovLean/LusinNovikovMathlib.lean`,
commit `0f35b27d7c8f86dc17cc87085e399e9957bf6541` (Apache-2.0).
This file retains the splitting and Cantor-scheme argument, updated for the
pinned Mathlib version. The preceding sigma-ideal and geometric lemmas are
in the adjacent `Basic` and `Topology` modules.
-/

@[expose] public section

-- Retain the original proof layout while porting its mathematical content.
set_option linter.style.multiGoal false
set_option linter.style.openClassical false

namespace Martin.Descriptive.LusinNovikov

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable [MetricSpace α] [TopologicalSpace.SeparableSpace α]
variable [MetricSpace β] [TopologicalSpace.SeparableSpace β]
variable {f : α → β}

/- At this point we assume that the σ-algebra of measurable sets on α and β are
in fact the Borel sets on α and β; we need this to know closed sets are
measurable. We also assume f is continuous -/
variable [BorelSpace α] [BorelSpace β] (fcont : Continuous f)

section SplittingLemma

open Classical Finset

/- Define a subtype of Finset (Set α) that captures the collection being
non-null and all sets in the collection being closed and pairwise disjoint -/
def P (f : α → β) := {F : Finset (Set α) // ¬IsNull f F ∧ (∀ s ∈ F, IsClosed s)
  ∧ (∀ s1 ∈ F, ∀ s2 ∈ F, s1 ≠ s2 → Disjoint s1 s2)}

include fcont

/- Given such a collection, a specific set in that collection, and ε > 0, we
can split s into two closed disjoint subsets of diameter ≤ ε while keeping the
collection non-null -/
omit [TopologicalSpace.SeparableSpace β] in
lemma splitting_one {H : P f} {u : Set α} (hu : u ∈ H.val) {ε : ENNReal}
  (εpos : ε > 0) : ∃ t1 t2, (IsClosed t1 ∧ t1 ⊆ u ∧ Metric.ediam t1 ≤ ε) ∧
  (IsClosed t2 ∧ t2 ⊆ u ∧ Metric.ediam t2 ≤ ε) ∧ Disjoint t1 t2 ∧
  ¬IsNull f (H.1 \ {u} ∪ {t1, t2}) := by
    choose v w hdecomp hvsub hwsub hvclosed hwclosed hvdiam hwdiam hdisj using
      decomp_of_sq_minus_diag (H.2.2.1 u hu) (nonempty_of_nonnull H.2.1 u hu) εpos
    have : ∃ n : ℕ, ¬IsNull f (H.1 \ {u} ∪ {v n, w n}) := by
      apply Classical.by_contradiction
      intro hcont; push Not at hcont; apply H.2.1
      have vnin : ∀ n : ℕ, v n ∉ H.1 \ {u} := by
        intro n hcont; rw[mem_sdiff] at hcont
        have vnonempty := nonempty_of_nonnull H.2.1 (v n) hcont.1
        choose x hx using vnonempty
        have hxu := Set.mem_of_subset_of_mem (hvsub n) hx
        have unev : u ≠ v n := by
          rw[mem_singleton, ←ne_eq] at hcont
          exact (hcont.2).symm
        have uvdisj := H.2.2.2 u hu (v n) hcont.1 unev
        rw[Set.disjoint_iff_inter_eq_empty] at uvdisj
        have := Set.mem_inter hxu hx
        rw[uvdisj] at this
        contradiction
      have wnin : ∀ n : ℕ, w n ∉ H.1 \ {u} := by
        intro n hcont; rw[mem_sdiff] at hcont
        have wnonempty := nonempty_of_nonnull H.2.1 (w n) hcont.1
        choose x hx using wnonempty
        have hxu := Set.mem_of_subset_of_mem (hwsub n) hx
        have unew : u ≠ w n := by
          rw[mem_singleton, ←ne_eq] at hcont
          exact (hcont.2).symm
        have uwdisj := H.2.2.2 u hu (w n) hcont.1 unew
        rw[Set.disjoint_iff_inter_eq_empty] at uwdisj
        have := Set.mem_inter hxu hx
        rw[uwdisj] at this
        contradiction
      have unin : u ∉ H.1 \ {u} := by simp
      have eq : H.1 \ {u} ∪ {u} = H.1 := by
        simp_all only [ne_eq, gt_iff_lt, not_true, mem_singleton, union_insert,
          mem_sdiff, not_and, not_not, and_false, not_false_eq_true,
          sdiff_union_self_eq_union, union_eq_left, singleton_subset_iff]
      rw[←eq]
      apply null_of_decomp_null (Continuous.measurable fcont)
        (IsClosed.measurableSet (H.2.2.1 u hu)) unin hdecomp vnin wnin hdisj _
        _ hcont
      intro n; exact IsClosed.measurableSet (hvclosed n)
      intro n; exact IsClosed.measurableSet (hwclosed n)
    rcases this with ⟨n, hn⟩
    use (v n); use (w n)
    constructor
    exact ⟨hvclosed n, hvsub n, hvdiam n⟩
    constructor
    exact ⟨hwclosed n, hwsub n, hwdiam n⟩
    constructor
    · have aux1 : v n ×ˢ w n ⊆ sq_minus_diag u := by
        rw[hdecomp]
        apply Set.subset_iUnion _ n
      simp only [sq_minus_diag, ne_eq] at aux1
      rw[Set.disjoint_iff_inter_eq_empty]
      ext x
      constructor
      · intro hx; exfalso
        rw[Set.mem_inter_iff] at hx
        have : (x,x) ∈ v n ×ˢ w n := by
          rw [Set.mem_prod]; exact hx
        have := Set.mem_of_subset_of_mem aux1 this
        simp only [Set.mem_ofPred_eq, not_true, and_false] at this
      intro hx; contradiction
    exact hn

/- Given such a collection, any subset, and ε > 0, we can split all of the
members of the subset into small diameter pieces while leaving the rest
unchanged and keeping the collection non-null -/
omit [TopologicalSpace.SeparableSpace β] in
lemma splitting_layer {H : P f} {Hs : Finset (Set α)} (hH : Hs ⊆ H.val)
  {ε : ENNReal} (εpos : ε > 0) : ∃ G : P f, (∀ s ∈ Hs, s ∉ G.1 ∧
  ∃ t1 t2, (t1 ∈ G.val ∧ t1 ⊆ s) ∧ (t2 ∈ G.val ∧ t2 ⊆ s) ∧ Disjoint t1 t2) ∧
  (∀ s ∈ H.val, s ∉ Hs → s ∈ G.val) ∧
  (∀ s ∈ G.val, s ∉ H.val → Metric.ediam s ≤ ε) := by
    set n := Hs.card with hn
    clear_value n
    induction n generalizing Hs with
    | zero =>
      symm at hn
      rw[Finset.card_eq_zero] at hn
      use H
      constructor
      · intro s hs
        rw[hn] at hs
        contradiction
      constructor
      · intro s hs _
        exact hs
      intro s hs hs'
      exfalso
      exact hs' hs
    | succ n ih =>
      symm at hn
      rw[Finset.card_eq_succ] at hn
      rcases hn with ⟨a, t, hnin, hins, hcard⟩
      have tsub : t ⊆ H.val := by
        apply subset_trans _ hH
        rw[←hins]
        apply Finset.subset_insert
      choose G hGsplit hGstay hGsmall using ih tsub hcard.symm
      have ain : a ∈ H.val := by
        apply Finset.mem_of_subset hH
        rw[←hins]
        exact Finset.mem_insert_self _ _
      have ain' : a ∈ G.val := by
        exact hGstay a ain hnin
      choose t1 t2 ht1 ht2 hdisj hnull using splitting_one fcont ain' εpos
      set G' := (G.val \ {a} ∪ {t1, t2}) with G'_def
      have G'closed : ∀ s ∈ G', IsClosed s := by
        intro s hs
        rw[G'_def] at hs
        simp only [Finset.mem_singleton, Finset.union_insert, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_insert] at hs
        rcases hs with hs | hs | hs
        · rw[hs]; exact ht1.1
        · apply G.2.2.1 s; exact hs.1
        rw[hs]; exact ht2.1
      have G'nonempty : ∀ s ∈ G', Set.Nonempty s := by
          intro s; exact nonempty_of_nonnull hnull s
      have G'disj : ∀ s1 ∈ G', ∀ s2 ∈ G', s1 ≠ s2 → Disjoint s1 s2 := by
        intro s1 hs1 s2 hs2 hn
        simp only [G', Finset.union_insert, ne_eq, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_singleton, Finset.mem_insert] at hs1 hs2
        rcases hs1 with hs1 | hs1 | hs1
        · rcases hs2 with hs2 | hs2 | hs2
          rw[hs1, hs2] at hn; contradiction
          · rw[hs1]
            apply Set.disjoint_of_subset_left ht1.2.1
            symm; exact G.2.2.2 s2 hs2.1 a ain' hs2.2
          rw[hs1, hs2]; exact hdisj
        · rcases hs2 with hs2 | hs2 | hs2
          · rw[hs2]
            apply Set.disjoint_of_subset_right ht1.2.1
            exact G.2.2.2 s1 hs1.1 a ain' hs1.2
          exact G.2.2.2 s1 hs1.1 s2 hs2.1 hn
          · rw[hs2]
            apply Set.disjoint_of_subset_right ht2.2.1
            exact G.2.2.2 s1 hs1.1 a ain' hs1.2
        · rcases hs2 with hs2 | hs2 | hs2
          rw[hs1, hs2]; exact hdisj.symm
          · rw[hs1]
            apply Set.disjoint_of_subset_left ht2.2.1
            symm; exact G.2.2.2 s2 hs2.1 a ain' hs2.2
          rw[hs1, hs2] at hn; contradiction
      use ⟨G', ⟨hnull, G'closed, G'disj⟩⟩
      constructor
      · intro s hs
        constructor
        · simp only [G', Finset.union_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_singleton, Finset.mem_insert]
          push Not
          rw[←hins, Finset.mem_insert] at hs
          constructor
          · rcases hs with hs | hs
            · rw[hs]
              intro hcont
              rw[hcont] at ht2
              rw[Set.disjoint_iff_inter_eq_empty] at hdisj
              have : t2 ∈ G' := by simp [G']
              choose x hx using G'nonempty t2 this
              have := Set.mem_of_subset_of_mem ht2.2.1 hx
              have := Set.mem_inter this hx
              rw[hdisj] at this
              contradiction
            have : s ∈ Hs := by
                rw [←hins, Finset.mem_insert]; apply Or.inr; exact hs
            have := Finset.mem_of_subset hH this
            apply Disjoint.ne
            · simp only [Set.bot_eq_empty]
              rw[←Set.nonempty_iff_ne_empty]
              apply nonempty_of_nonnull H.2.1 s _
              exact this
            apply Set.disjoint_of_subset_right ht1.2.1
            apply H.2.2.2 s this a ain
            intro hcont
            rw[hcont] at hs
            exact hnin hs
          constructor
          · intro hsG
            rcases hs with hs | hs
            exact hs
            exfalso
            exact (hGsplit s hs).1 hsG
          rcases hs with hs | hs
          · rw[hs]
            intro hcont
            rw[hcont] at ht1
            rw[Set.disjoint_iff_inter_eq_empty] at hdisj
            have : t1 ∈ G' := by simp [G']
            choose x hx using G'nonempty t1 this
            have := Set.mem_of_subset_of_mem ht1.2.1 hx
            have := Set.mem_inter hx this
            rw[hdisj] at this
            contradiction
          have : s ∈ Hs := by
              rw [←hins, Finset.mem_insert]; apply Or.inr; exact hs
          have := Finset.mem_of_subset hH this
          apply Disjoint.ne
          · rw [Set.bot_eq_empty, ←Set.nonempty_iff_ne_empty]
            apply nonempty_of_nonnull H.2.1 s _
            exact this
          apply Set.disjoint_of_subset_right ht2.2.1
          apply H.2.2.2 s this a ain
          intro hcont
          rw[hcont] at hs
          exact hnin hs
        simp only [← hins, Finset.mem_insert] at hs
        simp only [G', Finset.union_insert, ne_eq, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
          exists_and_left]
        rcases hs with hs | hs
        · use t1
          constructor
          · simp only [true_or, true_and]
            rw[hs]; exact ht1.2.1
          use t2
          simp only [or_true, true_and]
          rw[hs]; exact ⟨ht2.2.1, hdisj⟩
        choose s1 s2 hs1 hs2 hdisj' using (hGsplit s hs).2
        use s1
        constructor
        · constructor
          apply Or.inr; apply Or.inl; constructor
          exact hs1.1
          · apply Disjoint.ne
            rw [Set.bot_eq_empty, ←Set.nonempty_iff_ne_empty]
            exact nonempty_of_nonnull G.2.1 s1 hs1.1
            apply Set.disjoint_of_subset_left hs1.2
            have := Finset.mem_of_subset tsub hs
            apply H.2.2.2 s this a ain
            intro hcont
            rw[hcont] at hs
            exact hnin hs
          exact hs1.2
        use s2
        constructor
        constructor
        apply Or.inr; apply Or.inl; constructor
        exact hs2.1
        · apply Disjoint.ne
          rw [Set.bot_eq_empty, ←Set.nonempty_iff_ne_empty]
          exact nonempty_of_nonnull G.2.1 s2 hs2.1
          apply Set.disjoint_of_subset_left hs2.2
          have := Finset.mem_of_subset tsub hs
          apply H.2.2.2 s this a ain
          intro hcont
          rw[hcont] at hs
          exact hnin hs
        exact hs2.2
        exact hdisj'
      constructor
      · intro s hsH hsHs
        simp only [G', Finset.union_insert, ne_eq, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
        simp only [← hins, Finset.mem_insert] at hsHs
        push Not at hsHs
        apply Or.inr; apply Or.inl; constructor
        exact hGstay s hsH hsHs.2
        exact hsHs.1
      intro s hsG' hsH
      simp only [G', Finset.union_insert, ne_eq, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_singleton, Finset.mem_insert] at hsG'
      rcases hsG' with hsG' | hsG' | hsG'
      rw[hsG']; exact ht1.2.2
      exact hGsmall s hsG'.1 hsH
      rw[hsG']; exact ht2.2.2

/- Given a small diameter collection, we can find subsets of each member to
preserve the required properties but have the image of the collection have a
small diameter -/
omit [TopologicalSpace.SeparableSpace α] [BorelSpace α] in
lemma refine_layer (H : P f) {ε : ENNReal} (εpos : ε > 0)
  (hsmall : ∀ s ∈ H.val, Metric.ediam s ≤ ε) : ∃ G : P f,
  (∀ s ∈ H.val, ∃ t ∈ G.val, t ⊆ s) ∧ (∀ s ∈ G.val, Metric.ediam s ≤ ε) ∧
  Metric.ediam (f '' (⋃ s ∈ G.1, s)) ≤ ε := by
    choose v hvcover hvdiam hvclosed using @localization β _ _ _ εpos
    have aux : ∃ n : ℕ, ¬IsNull f ((H.1).image fun s => s ∩ f⁻¹' (v n)) := by
      apply Classical.by_contradiction
      intro hcont; push Not at hcont
      apply H.2.1
      have vbcover : BorelCover v := by
        rw[BorelCover]; constructor
        exact hvcover
        intro n
        exact IsClosed.measurableSet (hvclosed n)
      apply null_of_localizations_null vbcover
      exact hcont
    choose n hn using aux
    set H' := (H.1).image (fun s => s ∩ f⁻¹' (v n))
    have H'closed : ∀ s ∈ H', IsClosed s := by
      intro s hs
      rw[Finset.mem_image] at hs
      rcases hs with ⟨a, ha, has⟩
      rw[←has]
      apply IsClosed.inter
      exact H.2.2.1 a ha
      apply IsClosed.preimage
      exact fcont
      exact hvclosed n
    have H'disj : ∀ s1 ∈ H', ∀ s2 ∈ H', s1 ≠ s2 → Disjoint s1 s2 := by
      intro s1 hs1 s2 hs2 hne
      rw[Finset.mem_image] at hs1 hs2
      rcases hs1 with ⟨a1, ha1, ha1s⟩
      rcases hs2 with ⟨a2, ha2, ha2s⟩
      have : a1 ≠ a2 := by
        intro hcont
        rw[←ha1s, ←ha2s, hcont] at hne
        contradiction
      have := H.2.2.2 a1 ha1 a2 ha2 this
      apply Set.disjoint_of_subset _ _ this
      rw[←ha1s]; apply Set.inter_subset_left
      rw[←ha2s]; apply Set.inter_subset_left
    use ⟨H', ⟨hn, H'closed, H'disj⟩⟩
    constructor
    · simp only [H', ne_eq, Finset.mem_image, exists_exists_and_eq_and]
      intro s hs; use s
      constructor; exact hs
      apply Set.inter_subset_left
    constructor
    · simp only [H', ne_eq, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      intro s hs
      apply le_trans _ (hsmall s hs)
      apply Metric.ediam_mono
      apply Set.inter_subset_left
    simp only [H', ne_eq, Finset.mem_image, Set.iUnion_exists, Set.biUnion_and',
      Set.iUnion_iUnion_eq_right]
    apply le_trans _ (hvdiam n)
    apply Metric.ediam_mono
    apply subset_trans _ (Set.image_preimage_subset f (v n))
    apply Set.image_mono
    apply Set.iUnion_subset
    intro s
    apply Set.iUnion_subset
    intro _
    apply Set.inter_subset_right

/- Given a non-null collection, we can split it into another non-null
collection such that each member has two small-diameter children and the image
has small diameter -/
lemma splitting (H : P f) {ε : ENNReal} (εpos : ε > 0) : ∃ G : P f,
  (∀ s ∈ H.1, ∃ t1 t2, (t1 ∈ G.1 ∧ t1 ⊆ s) ∧ (t2 ∈ G.1 ∧ t2 ⊆ s) ∧
  Disjoint t1 t2) ∧ (∀ s ∈ G.1, Metric.ediam s ≤ ε) ∧
  Metric.ediam (f '' (⋃ s ∈ G.1, s)) ≤ ε := by
    choose G hGsplit _ hGsmall using splitting_layer
      fcont (Finset.Subset.refl H.1) εpos
    have hGsmall : ∀ s ∈ G.1, Metric.ediam s ≤ ε := by
      intro s hs
      specialize hGsmall s hs
      apply hGsmall
      intro hcont
      specialize hGsplit s hcont
      exact hGsplit.1 hs
    choose G2 hG2sub hG2indiam hG2outdiam using refine_layer fcont G εpos hGsmall
    use G2
    constructor
    · intro s hs
      specialize hGsplit s hs
      rcases hGsplit with ⟨_, t1, t2, ht1, ht2, hne⟩
      have aux1 := hG2sub t1 ht1.1
      have aux2 := hG2sub t2 ht2.1
      rcases aux1 with ⟨t'1, ht'1⟩
      rcases aux2 with ⟨t'2, ht'2⟩
      use t'1
      use t'2
      constructor
      · constructor
        exact ht'1.1
        exact subset_trans ht'1.2 ht1.2
      constructor
      · constructor
        exact ht'2.1
        exact subset_trans ht'2.2 ht2.2
      exact Set.disjoint_of_subset ht'1.2 ht'2.2 hne
    constructor
    · intro s hs
      exact hG2indiam s hs
    exact hG2outdiam

end SplittingLemma

section LusinNovikov

open CantorScheme Classical

/- To complete the proof, we need α to be a complete metric space -/
variable [cα : CompleteSpace α]

include fcont

/- Lusin-Novikov: If univ is non-null, then there exists a
continuous injection from the Cantor set into a single fiber of f -/
theorem exists_nat_bool_injection_fiber_of_univ_non_null
(hnonnull : ¬IsNull f {Set.univ}) : ∃ g : (ℕ → Bool) → α,
Continuous g ∧ Function.Injective g ∧ ∀ x y : ℕ → Bool, f (g x) = f (g y)
  := by
  obtain ⟨u, -, upos', hu⟩ :=
    exists_seq_strictAnti_tendsto' (zero_lt_one' ENNReal)
  have upos := fun n => (upos' n).1
  choose G hsplit hindiam houtdiam using
    fun (H : P f) {ε : ENNReal} (εpos : ε > 0) =>
    splitting fcont H εpos
  choose t0 t1 h0 h1 hdisj using
    fun (H : P f) {ε : ENNReal} (εpos : ε > 0) {s : Set α} (hs : s ∈ H.1) =>
    (hsplit H εpos) s hs
  let layer : ℕ → P f := Nat.rec
    ⟨{Set.univ}, ⟨hnonnull, by simp⟩⟩ (fun n ih => G ih (upos n.succ))
  have layer_succ_def : ∀ n : ℕ, (layer n.succ) = (G (layer n) (upos n.succ))
    := fun _ => rfl
  let DP (l : List Bool) : {t : Set α // t ∈ (layer l.length).1} := by
    induction l with
    | nil =>
      use Set.univ
      change Set.univ ∈ ({Set.univ} : Finset (Set α))
      simp
    | cons a l ih =>
      cases a
      · use t0 (layer l.length) (upos l.length.succ) ih.2
        rw[List.length_cons, layer_succ_def l.length]
        exact (h0 _ _ _).1
      use t1 (layer l.length) (upos l.length.succ) ih.2
      rw[List.length_cons, layer_succ_def l.length]
      exact (h1 _ _ _).1
  let D (l : List Bool) : Set α := (DP l).val
  have hDin : ∀ l : List Bool, D l ∈ (layer (l.length)).1 := by
    simp only [ne_eq, Finset.coe_mem, forall_const, D, layer]
  have hanti : ClosureAntitone D := by
    apply Antitone.closureAntitone
    · intro l a
      cases a
      · exact (h0 _ _ _).2
      exact (h1 _ _ _).2
    intro l
    exact (layer l.length).2.2.1 (DP l).1 (DP l).2
  have hdiam : VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · simp only [zero_le, Filter.eventually_atTop,
      implies_true,
        exists_const]
    rw [Filter.eventually_atTop]
    refine ⟨1, fun m (hm : 1 ≤ m) => ?_⟩
    rw [Nat.one_le_iff_ne_zero] at hm
    rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨n, rfl⟩
    cases x n
    · apply hindiam (layer n) (upos n.succ)
      convert hDin (PiNat.res x n.succ)
      rw[PiNat.res_length]
    apply hindiam (layer n) (upos n.succ)
    convert hDin (PiNat.res x n.succ)
    rw[PiNat.res_length]
  have hdisj' : CantorScheme.Disjoint D := by
    rintro l (a | a) (b | b) hab <;> try contradiction
    · exact hdisj _ _ _
    exact (hdisj _ _ _).symm
  have hdom : ∀ {x : ℕ → Bool}, x ∈ (inducedMap D).1 := fun {x} => by
    have : (inducedMap D).1 = Set.univ := by
      apply ClosureAntitone.map_of_vanishingDiam
      · exact hdiam
      · exact hanti
      intro l
      apply nonempty_of_nonnull (layer l.length).2.1
      exact hDin l
    rw[this]
    apply Set.mem_univ
  refine ⟨fun x => (inducedMap D).2 ⟨x, hdom⟩, ?_, ?_, ?_⟩
  · apply hdiam.map_continuous.comp
    continuity
  · intro x y hxy
    simpa only [← Subtype.val_inj] using hdisj'.map_injective hxy
  intro x y
  apply eq_of_forall_edist_le
  intro ε hε
  have aux : ∃ n : ℕ, u n.succ ≤ ε := by
    rcases Filter.eventually_atTop.mp <|
      hu.eventually_le_const hε with ⟨m, hm⟩
    exact ⟨m, hm _ m.le_succ⟩
  obtain ⟨n, hn⟩ := aux
  have memx := map_mem ⟨x, hdom⟩ n.succ
  have memy := map_mem ⟨y, hdom⟩ n.succ
  apply le_trans _ hn
  apply le_trans _ (houtdiam (layer n) (upos n.succ))
  apply Metric.edist_le_ediam_of_mem
  · apply Set.mem_image_of_mem
    rw[Set.mem_iUnion]
    use D (PiNat.res x n.succ)
    rw[Set.mem_iUnion]
    have auxx := hDin (PiNat.res x n.succ)
    rw[PiNat.res_length] at auxx
    use auxx
  apply Set.mem_image_of_mem
  rw[Set.mem_iUnion]
  use D (PiNat.res y n.succ)
  rw[Set.mem_iUnion]
  have auxy := hDin (PiNat.res y n.succ)
  rw[PiNat.res_length] at auxy
  use auxy

/- Lusin-Novikov: If f : X → Y is a continuous map between separable
metrizable spaces and X complete, then either X can be covered by countably
many Borel partial sections of f or there exists a continuous injection from
(ℕ → Bool) to a fiber of f -/
theorem lusin_novikov : (∃ S : Set (Set α),
  (∀ t ∈ S, BorelPartialSection f t) ∧ S.Countable ∧ Set.univ ⊆ ⋃₀ S)
  ∨ ∃ g : (ℕ → Bool) → α, Continuous g ∧ Function.Injective g
  ∧ ∀ x y : ℕ → Bool, f (g x) = f (g y) := by
    by_cases h : IsNull f {Set.univ}
    rw[null_sing_iff_in_I, mem_I_iff] at h
    exact Or.inl h
    exact Or.inr (exists_nat_bool_injection_fiber_of_univ_non_null fcont h)

end LusinNovikov

end Martin.Descriptive.LusinNovikov
