module

public import Martin.Flat
public import Martin.SlicePrediction

/-!
# Two disjoint copies force escape from the zero-gain regime

The eight moves have two possible lags, two parities, and two phases.
Every sufficiently high support belongs to two source events, but to
at most one target event. The lower endpoints are identified by exact
deletion and the upper endpoints by one use of dyadic doubling.
-/

@[expose] public section

namespace Martin.RandomSlice.Spectrum

open Martin.Computability Martin.Measure MeasureTheory SliceWalsh Upward

variable {Y : Oracle → Oracle} {L m : ℕ}

def low (L : ℕ) (S : Finset ℕ) := ∀ i ∈ S, i < L

theorem low_card (L m : ℕ) : (family m (low L)).card ≤ 2 ^ L := by
  classical
  have h : (family m (low L)).card ≤ (Finset.range L).powerset.card := by
    apply Finset.card_le_card_of_injOn raw _ raw_inj.injOn
    intro S hs
    exact Finset.mem_powerset.mpr fun i hi =>
      Finset.mem_range.mpr ((Finset.mem_filter.mp hs).2 i hi)
  simpa using h

theorem source_sum (hy : Measurable Y) (L m : ℕ) :
    2 * (1 - mass Y 0 m (low L)) ≤ ∑ s : Move, mass Y 0 m (source L s) := by
  classical
  rw [← total hy 0 m, mass_sum hy, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [mass_sum hy]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : low L (raw S)
  · rw [ite_eq_left h, sub_self, mul_zero]
    exact Finset.sum_nonneg fun _ _ => by split <;> first | exact nonneg _ _ _ | exact le_rfl
  rw [ite_eq_right h, sub_zero]
  unfold low at h
  push Not at h
  obtain ⟨i, hi, hi'⟩ := h
  let k := (raw S).max' ⟨i, hi⟩
  have hk : Last (raw S) k :=
    ⟨Finset.max'_mem _ _, fun _ hx => Finset.le_max' _ _ hx⟩
  have hs (b) : source L (pick k b) (raw S) := ⟨k, hi'.trans (hk.2 i hi), hk, rfl⟩
  have hn : pick k false ≠ pick k true := fun e => Bool.false_ne_true
    (congrArg (fun s : Move => s.2.2) e)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ {pick k false, pick k true}) (fun _ _ _ => ?_))
  · rw [Finset.sum_pair hn, ite_eq_left (hs false), ite_eq_left (hs true), two_mul]
  · split <;> first | exact nonneg _ _ _ | exact le_rfl

theorem target_sum (hy : Measurable Y) (L m : ℕ) :
    (∑ s : Move, mass Y 0 m (target L s)) ≤ 1 := by
  classical
  simp_rw [mass_sum hy]
  rw [Finset.sum_comm, ← total hy 0 m]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : ∃ s, target L s (raw S)
  · obtain ⟨s, hs⟩ := h
    rw [Finset.sum_eq_single s, ite_eq_left hs]
    · intro t _ ht
      exact ite_eq_right (fun h => ht (target_unique h hs))
    · simp
  · push Not at h
    simp only [h, ite_false, Finset.sum_const_zero]
    exact nonneg _ _ _

theorem count (hy : Measurable Y) (h : mass Y 0 m (low L) < 1 / 4)
    (hc : ∀ s, mass Y 0 m (source L s) < mass Y 0 m (target L s) + 1 / 16) : False := by
  have hu := Finset.sum_le_sum (s := Finset.univ) fun s _ => (hc s).le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Move = 8 by decide] at hu
  linarith only [hu, h, source_sum hy L m, target_sum hy L m]

private theorem last_transfer {S T : Finset ℕ} {k : ℕ}
    (h : ∀ i ≥ L, i ∈ S ↔ i ∈ T) (hk : L ≤ k) (ha : Last S k) : Last T k := by
  refine ⟨(h k hk).mp ha.1, ?_⟩
  intro i hi
  by_cases hl : L ≤ i
  · exact ha.2 i ((h i hl).mpr hi)
  · omega

theorem source_above (L : ℕ) (s : Move) : Above L (source L s) := by
  intro S T h
  constructor
  · rintro ⟨k, hk, ha, he⟩
    exact ⟨k, hk, last_transfer h hk ha, he⟩
  · rintro ⟨k, hk, ha, he⟩
    exact ⟨k, hk, last_transfer (fun i hi => (h i hi).symm) hk ha, he⟩

private theorem target_transfer {S T : Finset ℕ} {s : Move}
    (h : ∀ i ≥ L, i ∈ S ↔ i ∈ T) (ha : target L s S) : target L s T := by
  obtain ⟨k, hk, he, hu, hm, hp⟩ := ha
  refine ⟨k, hk, he, last_transfer h (by omega) hu, (h k hk).mp hm, ?_⟩
  intro i hi hi'
  by_cases hl : L ≤ i
  · exact hp i ((h i hl).mpr hi) hi'
  · omega

theorem target_above (L : ℕ) (s : Move) : Above L (target L s) :=
  fun _ _ h => ⟨target_transfer h, target_transfer (fun i hi => (h i hi).symm)⟩

theorem compare (hy : Measurable Y) (s : Move)
    (he : ∀ z, Equivalent (Y z) (Y (shear s z))) :
    ∃ N, ∀ r ≥ N, Blocks.stage s.1 r → ∀ L ≥ 4, r ≤ L → ∀ n ≥ L, Blocks.stage s.1 n →
      mass Y 0 n (source L s) < mass Y 0 n (target L s) + 1 / 64 := by
  classical
  obtain ⟨N, hn⟩ := event_change hy (shear_preserves s) he (show (0 : ℝ) < 1 / 64 by norm_num)
  refine ⟨N, ?_⟩
  intro r hr hsr L hl hrl n hnl hsn
  obtain ⟨d, hd⟩ := shear_prefix s hsn
  obtain ⟨σ, hσ⟩ := finite_dual s hsn
  have h := hn r hr (shear_prefix s hsr) n d hd σ (intertwine hd hσ) (family n (source L s))
  have hs : (family n (source L s)).map σ.toEmbedding ⊆ family n (target L s) := by
    intro T ht
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change target L s (raw (σ S))
    rw [hσ]
    exact hit hl (Finset.mem_filter.mp hS).2
  have heq (E : Event) (ha : Above L E) : mass Y 0 n E = mass Y r n E :=
    (delete hy (Nat.zero_le _) hnl ha).trans (delete hy hrl hnl ha).symm
  rw [heq _ (source_above L s), heq _ (target_above L s)]
  refine h.trans_le (add_le_add ?_ le_rfl)
  unfold mass
  rw [energy_sum hy, energy_sum hy]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => nonneg _ _ _

/-- An atomless slice invariant in degree under the eight shears cannot
have dyadic gain centres tending to zero. -/
theorem no_flat (hy : Measurable Y) (ha : ∀ y, fairCoin {z | Y z = y} = 0)
    (he : ∀ s z, Equivalent (Y z) (Y (shear s z))) {d : ℕ → ℝ}
    (ho : Blocks.Ordinary Y d) (hd : Filter.Tendsto d Filter.atTop (nhds 0)) : False := by
  choose N hn using fun s => compare hy s (he s)
  let k := Finset.univ.sup N + 4
  let L := 2 * 4 ^ k
  have hk : k < 4 ^ k := Nat.lt_pow_self (by decide)
  have hl : 4 ≤ L := by unfold L; unfold k at *; omega
  obtain ⟨M, hm⟩ := bounded_family_escape hy ha (2 ^ L) (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨J, hj⟩ := double hy ho hd (show (0 : ℝ) < 1 / 64 by norm_num)
  let j := L + M + J
  let p := 4 ^ j
  have hp : j < p := Nat.lt_pow_self (by decide)
  have hpl : L ≤ p := by unfold j at *; omega
  have hpm : M ≤ p := by unfold j at *; omega
  have hclose (E : Event) : |mass Y 0 (p + p) E - mass Y 0 p E| < 1 / 64 := by
    have hpow : 2 ^ (2 * j) = p := by rw [pow_mul]; rfl
    have h := hj (2 * j) (by unfold j; omega) 0 (Nat.zero_le _) E
    rw [hpow] at h
    exact h
  apply count hy (L := L) (m := p) (hm p hpm 0 _ (low_card L p))
  intro s
  have hn' : N s ≤ 4 ^ k :=
    (Finset.le_sup (f := N) (Finset.mem_univ s)).trans
      ((Nat.le_add_right _ 4).trans hk.le)
  have hs : s.1 = 0 ∨ s.1 = 1 := by omega
  rcases hs with hs | hs
  · have h := hn s (4 ^ k) hn' ⟨k, by rw [hs]; simp⟩ L hl (by unfold L; omega)
      p hpl ⟨j, by rw [hs]; simp [p]⟩
    linarith only [h]
  · have h := hn s L (by unfold L; omega) ⟨k, by rw [hs]; rfl⟩ L hl le_rfl
      (p + p) (by omega) ⟨j, by rw [hs]; change p + p = 2 * p; omega⟩
    linarith only [h, (abs_lt.mp (hclose (source L s))).1, (abs_lt.mp (hclose (target L s))).2]

end Martin.RandomSlice.Spectrum

namespace Martin.RandomSlice

open Martin.Computability Martin.Measure Upward

theorem noFlatSlice {f : Oracle → Oracle} (hf : Measurable f) (hi : TuringInvariant f) :
    Prediction.NoFlatSlice f := by
  intro b ha d ho hd
  refine Spectrum.no_flat (hf.comp (measurable_join measurable_const measurable_id)) ha ?_ ho hd
  intro s z
  exact hi ⟨join_mono (reduces_refl b) (equiv s z).1, join_mono (reduces_refl b) (equiv s z).2⟩

/-- The random-slice dichotomy for every Borel Turing-invariant map. -/
theorem randomSliceDichotomy {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) : Dichotomy f :=
  Prediction.dichotomy_of_noFlatSlice hf hi (noFlatSlice hf hi)

end Martin.RandomSlice
