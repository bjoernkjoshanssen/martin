module

public import Martin.Concentration
public import Martin.Computability.PositionCoding

/-!
# Fixed permutations for the projected words

A phase starts at 1 or 2 and takes successive powers of four times
that starting length. Within a phase the intervals [p,4p) are disjoint.
One computable involution therefore handles all lengths in the phase.
-/

@[expose] public section

namespace Martin.RandomSlice.Blocks

open Martin.Computability Martin.Measure MeasureTheory Conditioning

def stage (a : Fin 2) (p : ℕ) : Prop := ∃ k : ℕ, p = (a.val + 1) * 4 ^ k

theorem stage_pos {a p} (h : stage a p) : 0 < p := by
  obtain ⟨k, rfl⟩ := h
  positivity

theorem stage_sep {a p q} (hp : stage a p) (hq : stage a q) (h : p < q) :
    4 * p ≤ q := by
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨k, rfl⟩ := hq
  have hj : j < k := by
    by_contra! hk
    exact (not_le.mpr h) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 4) hk))
  calc
    _ = (a.val + 1) * 4 ^ (j + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)

theorem dyadic_stage (j : ℕ) : ∃ a, stage a (2 ^ j) := by
  have h : (2 : ℕ) ^ (2 * (j / 2)) = 4 ^ (j / 2) := by rw [pow_mul]; rfl
  by_cases he : j % 2 = 0
  · refine ⟨0, j / 2, ?_⟩
    change 2 ^ j = 1 * 4 ^ (j / 2)
    rw [one_mul, ← h, show 2 * (j / 2) = j by omega]
  · refine ⟨1, j / 2, ?_⟩
    change 2 ^ j = 2 * 4 ^ (j / 2)
    rw [← h, ← pow_succ', show 2 * (j / 2) + 1 = j by omega]

def scale (a : Fin 2) : ℕ → ℕ :=
  Nat.rec (a.val + 1) fun i p => if 4 * p ≤ i + 1 then 4 * p else p

theorem scale_spec (a : Fin 2) (i : ℕ) :
    stage a (scale a i) ∧ i < 4 * scale a i ∧ (scale a i ≤ i ∨ scale a i = a.val + 1) := by
  induction i with
  | zero =>
    change stage a (a.val + 1) ∧ 0 < 4 * (a.val + 1) ∧ _
    exact ⟨⟨0, by simp⟩, by omega, Or.inr rfl⟩
  | succ i ih =>
    obtain ⟨hs, hu, hl⟩ := ih
    rw [show scale a (i + 1) = if 4 * scale a i ≤ i + 1 then 4 * scale a i else scale a i from rfl]
    split
    · obtain ⟨k, hk⟩ := hs
      exact ⟨⟨k + 1, by rw [hk]; ring⟩, by omega, Or.inl (by omega)⟩
    · exact ⟨hs, by omega, by omega⟩

theorem scale_eq {a p i} (hp : stage a p) (hl : p ≤ i) (hu : i < 4 * p) :
    scale a i = p := by
  obtain ⟨hs, hi, hlow⟩ := scale_spec a i
  have hmin : a.val + 1 ≤ p := by
    obtain ⟨k, rfl⟩ := hp
    exact Nat.le_mul_of_pos_right _ (by positivity)
  rcases lt_trichotomy (scale a i) p with h | h | h
  · have := stage_sep hs hp h
    omega
  · exact h
  · have := stage_sep hp hs h
    omega

def offset (b : Bool) (p : ℕ) := if b then p + p else p

def exchange (b : Bool) (p i : ℕ) :=
  if i < p then i else if i < p + p then i + offset b p
  else if i < p + offset b p then i
  else if i < p + p + offset b p then i - offset b p else i

theorem exchange_spec (b : Bool) {p i : ℕ} (hl : p ≤ i) (hu : i < 4 * p) :
    p ≤ exchange b p i ∧ exchange b p i < 4 * p ∧ exchange b p (exchange b p i) = i := by
  cases b <;> simp only [exchange, offset, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> omega

def move (a : Fin 2) (b : Bool) (i : ℕ) := exchange b (scale a i) i

theorem move_inv (a : Fin 2) (b : Bool) : Function.Involutive (move a b) := by
  intro i
  obtain ⟨hs, hu, _⟩ := scale_spec a i
  by_cases h : i < scale a i
  · have he : move a b i = i := by simp [move, exchange, h]
    rw [he, he]
  obtain ⟨h₁, h₂, h₃⟩ := exchange_spec b (le_of_not_gt h) hu
  unfold move
  rw [scale_eq hs h₁ h₂, h₃]

theorem move_lt {a p i} (hp : stage a p) (b : Bool) (h : i < p) :
    move a b i < p := by
  obtain ⟨hs, hu, _⟩ := scale_spec a i
  by_cases hl : i < scale a i
  · simpa [move, exchange, hl] using h
  exact (exchange_spec b (le_of_not_gt hl) hu).2.1.trans_le (stage_sep hs hp (by omega))

theorem primrec_scale (a : Fin 2) : Primrec (scale a) :=
  Primrec.nat_rec₁ (a.val + 1) (Primrec.ite
    (Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
      (Primrec.succ.comp Primrec.fst))
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) Primrec.snd).to₂

theorem primrec_move (a : Fin 2) (b : Bool) : Primrec (move a b) := by
  have hp := primrec_scale a
  have hq := Primrec.nat_add.comp hp hp
  have hd : Primrec (fun i => offset b (scale a i)) := by
    cases b
    · exact hp
    · exact hq
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.id hp) Primrec.id
    (Primrec.ite (Primrec.nat_lt.comp Primrec.id hq) (Primrec.nat_add.comp Primrec.id hd)
      (Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.nat_add.comp hp hd)) Primrec.id
        (Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.nat_add.comp hq hd))
          (Primrec.nat_sub.comp Primrec.id hd) Primrec.id)))

def transform (a : Fin 2) (b : Bool) : Oracle → Oracle := reindex (move a b)

theorem preserves (a : Fin 2) (b : Bool) :
    MeasurePreserving (transform a b) fairCoin fairCoin :=
  measurePreserving_reindex _ (move_inv a b).injective

theorem equiv (a : Fin 2) (b : Bool) (z : Oracle) : Equivalent z (transform a b z) := by
  have h (x : Oracle) : Reduces (transform a b x) x :=
    reduces_reindex x (primrec_move a b).to_comp
  have he : transform a b (transform a b z) = z := by
    funext i
    exact congrArg z (move_inv a b i)
  have hr := h (transform a b z)
  rw [he] at hr
  exact ⟨hr, h z⟩

/-- A transformed prefix may differ by an arbitrary relabelling of
the finite alphabet. The known prefix is allowed its own relabelling. -/
def Reads (T : Oracle → Oracle) (p : ℕ) (V : Oracle → Word (p + p)) : Prop :=
  PermutesPrefix T p ∧
    ∃ d : Word (p + p) ≃ Word (p + p), ∀ z, d (V z) = prefixBits (p + p) (T z)

private theorem relabel {a p} (hp : stage a p) (b : Bool) (n : ℕ) (hn : p ≤ n) :
    ∃ d : Word n ≃ Word n, ∀ (w : Word n) (i : Fin n),
      d w i = if h : i.val < p then w ⟨move a b i, (move_lt hp b h).trans_le hn⟩ else w i := by
  let e := fun i : Fin n => if h : i.val < p then
    (⟨move a b i, (move_lt hp b h).trans_le hn⟩ : Fin n) else i
  have inv : Function.Involutive e := by
    intro i
    by_cases h : i.val < p
    · apply Fin.ext
      have h₁ : (e i).val = move a b i := by simp [e, h]
      have h₂ : (e i).val < p := by rw [h₁]; exact move_lt hp b h
      have h₃ : (e (e i)).val = move a b (e i) := by
        change (if h : (e i).val < p then
          (⟨move a b (e i), (move_lt hp b h).trans_le hn⟩ : Fin n) else e i).val = _
        rw [dite_eq_left h₂]
      rw [h₃, h₁, move_inv a b i]
    · have he : e i = i := by simp [e, h]
      rw [he, he]
  let d := fun w : Word n => w ∘ e
  have hd : Function.Involutive d := fun w => funext fun i => congrArg w (inv i)
  refine ⟨⟨d, d, hd, hd⟩, ?_⟩
  intro w i
  change w (e i) = _
  unfold e
  split <;> rfl

theorem reads_target {a p} (hp : stage a p) (b : Bool) :
    Reads (transform a b) p (target p b) := by
  constructor
  · obtain ⟨e, he⟩ := relabel hp b p le_rfl
    refine ⟨e, fun z => ?_⟩
    funext i
    rw [he, dite_eq_left i.isLt]
    rfl
  · obtain ⟨d, hd⟩ := relabel hp b (p + p) (by omega)
    refine ⟨d, fun z => ?_⟩
    funext i
    rw [hd]
    by_cases h : i.val < p
    · rw [dite_eq_left h]
      simp [target, project, move_lt hp b h, prefixBits, transform, reindex]
    · have hi := i.isLt
      have he : scale a i = p := scale_eq hp (by omega) (by omega)
      rw [dite_eq_right h]
      cases b <;> simp [target, project, h, prefixBits, transform, reindex,
        move, he, exchange, hi, offset, Nat.add_assoc]

/-- A uniform comparison for every finite word read by a fixed map. -/
theorem read_comparison {Y T : Oracle → Oracle} (hy : Measurable Y)
    (ht : MeasurePreserving T fairCoin fairCoin)
    (hr : ∀ z, Equivalent (Y z) (Y (T z))) {η δ : ℝ} (he : 0 < η) (hd : 0 < δ) :
    ∃ n, ∀ p ≥ n, ∀ V : Oracle → Word (p + p), Measurable V → Reads T p V →
      fairCoin.real {z | δ ≤
        |bits p (mass fairCoin (observation Y p) V (observation Y p z) (V z)) -
          bits p (actual Y p (T z))|} < η := by
  obtain ⟨n, hn⟩ := change_of_conditioning_log (μ := fairCoin) hy
    (hy.comp ht.measurable) hr he hd
  refine ⟨n, ?_⟩
  rintro p hnp V hv ⟨⟨a, ha⟩, d, hV⟩
  let e := Equiv.prodCongr a (Equiv.refl Oracle)
  have hem : Measurable e :=
    ((measurable_of_finite a).comp measurable_fst).prodMk measurable_snd
  have hei : Measurable e.symm :=
    ((measurable_of_finite a.symm).comp measurable_fst).prodMk measurable_snd
  have hobs (z) : e (observation (Y ∘ T) p z) = observation Y p (T z) :=
    Prod.ext (ha z) rfl
  have hp := law_mass (μ := fairCoin) (measurable_observation hy p) hv
  have hq := (blockLaw_spec hy p (p + p)).pullback (U := V) ht e hem hei d
    (measurable_observation (hy.comp ht.measurable) p) hobs hV
  let r := fun w : Word p => fun i : Fin n => w (Fin.castLE hnp i)
  have h := hn (prefixBits p) r (measurable_of_finite r) (fun _ => rfl) V _ _ hp hq
  refine lt_of_le_of_lt (measureReal_mono ?_) h
  intro z hz
  change δ ≤ |Real.log (mass fairCoin (observation Y p) V (observation Y p z) (V z)) /
    Real.log 2 - Real.log (blockLaw Y p (p + p) (e (observation (Y ∘ T) p z)) (d (V z))) /
    Real.log 2|
  rw [hobs, hV]
  simpa only [Set.mem_ofPred_eq, bits, actual, add_sub_add_left_eq_sub] using hz

/-- Concentration on the ordinary dyadic blocks. -/
def Ordinary (Y : Oracle → Oracle) (d : ℕ → ℝ) : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ n, ∀ j ≥ n,
    fairCoin.real {z | δ ≤ |bits (2 ^ j) (actual Y (2 ^ j) z) - d j|} < η

/-- For a fixed observation, any two sequences of concentration centres
agree up to an error tending to zero, even without normalization by 2^j. -/
theorem Ordinary.asymptotic_unique {Y : Oracle → Oracle} {d d' : ℕ → ℝ}
    (h : Ordinary Y d) (h' : Ordinary Y d') :
    Filter.Tendsto (fun j => d j - d' j) Filter.atTop (nhds (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨n, hn⟩ := h (1 / 2) (ε / 2) (by norm_num) (half_pos he)
  obtain ⟨m, hm⟩ := h' (1 / 2) (ε / 2) (by norm_num) (half_pos he)
  refine ⟨max n m, ?_⟩
  intro j hj
  rw [Real.dist_eq, sub_zero]
  let H := fun z => bits (2 ^ j) (actual Y (2 ^ j) z)
  let U := {z | ε / 2 ≤ |H z - d j|}
  let V := {z | ε / 2 ≤ |H z - d' j|}
  have hu : fairCoin.real U < 1 / 2 := hn j ((le_max_left _ _).trans hj)
  have hv : fairCoin.real V < 1 / 2 := hm j ((le_max_right _ _).trans hj)
  by_contra! hfar
  have cover : Set.univ ⊆ U ∪ V := by
    intro z _
    by_cases hz : ε / 2 ≤ |H z - d j|
    · exact Or.inl hz
    right
    change ε / 2 ≤ |H z - d' j|
    have ht := abs_sub_le (d j) (H z) (d' j)
    rw [abs_sub_comm (d j) (H z)] at ht
    linarith
  have hub := (measureReal_mono (μ := fairCoin) cover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hub
  linarith

private theorem measurable_actual_bits {Y : Oracle → Oracle} (hy : Measurable Y) (j : ℕ) :
    Measurable (fun z => bits (2 ^ j) (actual Y (2 ^ j) z)) := by
  have h : (fun z => bits (2 ^ j) (actual Y (2 ^ j) z)) =
      blockGain Y (2 ^ j) (2 ^ j + 2 ^ j) := by
    funext z
    simp only [blockGain, Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat, bits, actual]
  rw [h]
  exact measurable_blockGain hy _ _

/-- The cutoff is uniform over all target words read by this one map.
It is independent of the finite permutations witnessing the relabellings. -/
theorem read_concentration {Y T : Oracle → Oracle} {d : ℕ → ℝ}
    (hy : Measurable Y) (ht : MeasurePreserving T fairCoin fairCoin)
    (hr : ∀ z, Equivalent (Y z) (Y (T z))) (ho : Ordinary Y d)
    {η δ : ℝ} (he : 0 < η) (hd : 0 < δ) :
    ∃ n, ∀ j ≥ n, ∀ V : Oracle → Word (2 ^ j + 2 ^ j), Measurable V →
      Reads T (2 ^ j) V →
      fairCoin.real {z | δ ≤
        |bits (2 ^ j) (mass fairCoin (observation Y (2 ^ j)) V
          (observation Y (2 ^ j) z) (V z)) - d j|} < η := by
  obtain ⟨n, hn⟩ := read_comparison hy ht hr (half_pos he) (half_pos hd)
  obtain ⟨m, hm⟩ := ho _ _ (half_pos he) (half_pos hd)
  refine ⟨max n m, ?_⟩
  intro j hj V hv hV
  have hj' : j < (2 : ℕ) ^ j := by
    suffices ∀ k : ℕ, k < 2 ^ k from this j
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  let p : ℕ := 2 ^ j
  let F := fun z => bits (2 ^ j) (mass fairCoin (observation Y p) V (observation Y p z) (V z))
  let G := fun z => bits (2 ^ j) (actual Y p z)
  let S := {z | δ / 2 ≤ |F z - G (T z)|}
  let U := {z | δ / 2 ≤ |G z - d j|}
  have hs : fairCoin.real S < η / 2 := by
    have h := hn (2 ^ j) ((le_of_max_le_left hj).trans hj'.le) V hv hV
    simpa only [Nat.cast_pow, Nat.cast_ofNat, S, F, G, p] using h
  have hu : fairCoin.real U < η / 2 := hm j (le_of_max_le_right hj)
  have mu : MeasurableSet U :=
    measurableSet_le measurable_const (((measurable_actual_bits hy j).sub measurable_const).abs)
  have hu' : fairCoin.real (T ⁻¹' U) < η / 2 := by
    rw [measureReal_def, ht.measure_preimage mu.nullMeasurableSet]
    exact hu
  have hsub : {z | δ ≤ |F z - d j|} ⊆ S ∪ T ⁻¹' U := by
    intro z hz
    change δ ≤ |F z - d j| at hz
    by_cases h : δ / 2 ≤ |F z - G (T z)|
    · exact Or.inl h
    right
    change δ / 2 ≤ |G (T z) - d j|
    linarith [abs_sub_le (F z) (G (T z)) (d j)]
  refine lt_of_le_of_lt ((measureReal_mono hsub).trans (measureReal_union_le _ _)) ?_
  linarith

theorem projected_of_ordinary {f : Oracle → Oracle} (hf : Measurable f)
    (hi : TuringInvariant f) (x : Oracle) {d : ℕ → ℝ}
    (ho : Ordinary (fun z => f (join x z)) d) :
    Projected (fun z => f (join x z)) d := by
  intro η δ he hd
  let Y := fun z => f (join x z)
  have hy : Measurable Y := hf.comp (measurable_join measurable_const measurable_id)
  have hr (a : Fin 2) (b : Bool) (z : Oracle) : Equivalent (Y z) (Y (transform a b z)) :=
    hi ⟨join_mono (reduces_refl x) (equiv a b z).1,
      join_mono (reduces_refl x) (equiv a b z).2⟩
  choose N hN using fun i : Fin 2 × Bool =>
    read_concentration hy (preserves i.1 i.2) (hr i.1 i.2) ho he hd
  refine ⟨Finset.univ.sup N, ?_⟩
  intro j hj b
  obtain ⟨a, ha⟩ := dyadic_stage j
  exact hN (a, b) j ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans hj)
    (target (2 ^ j) b) ((measurable_of_finite (project _ b)).comp (measurable_prefixBits _))
    (reads_target ha b)

/-- Lemma 5. At lengths 2^j the gain centres either tend to zero
or are eventually bounded below by a fixed positive fraction of 2^j.

For each fixed f and base x, the observation is Y z = f (join x z).
At p = 2^j, 'actual Y p z' evaluates the conditional mass of the realized
next p bits given Y and the first p bits. 'Ordinary' says that p plus the
base-two logarithm of this mass differs from d j by o(1) in probability.
The centres may depend on f and x but do not depend on the sample z. -/
theorem gain_regimes {f : Oracle → Oracle} (hf : Measurable f) (hi : TuringInvariant f)
    (x : Oracle) :
    ∃ d : ℕ → ℝ, (∀ j, d j ∈ Set.Icc 0 (2 ^ j : ℝ)) ∧
      Ordinary (fun z => f (join x z)) d ∧ Projected (fun z => f (join x z)) d ∧
      (Filter.Tendsto d Filter.atTop (nhds (0 : ℝ)) ∨
        ∃ c : ℝ, 0 < c ∧ ∃ n, ∀ j ≥ n, c * 2 ^ j ≤ d j) := by
  obtain ⟨d, hd, ho, h⟩ := regimes hf hi x
  have hm := projected_of_ordinary hf hi x (d := d) ho
  exact ⟨d, hd, ho, hm, h hm⟩

end Martin.RandomSlice.Blocks
