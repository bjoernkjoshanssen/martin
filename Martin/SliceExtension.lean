module

public import Martin.ExpansionEnd
public import Martin.UniversalMeasurability

/-!
# Extending a single measurable slice

A Borel representative on the random coordinate need not respect Turing
equivalence on exceptional inputs. Saturate the good inputs by equivalence
and choose a witness there, using the countable list of oracle readouts.
The resulting Borel map agrees in degree on the whole saturation.
-/

@[expose] public section

namespace Martin.RandomSlice

open MeasureTheory Martin.Computability Martin.Measure
open OracleCode

/-- The Borel map may depend on the base. No simultaneous choice across
bases or measurability of the original map off this slice is required. -/
theorem exists_invariant_borel_slice {f : Oracle → Oracle} (hi : TuringInvariant f)
    (b : Oracle) (hf : AEMeasurable (fun z => f (join b z)) fairCoin) :
    ∃ g : Oracle → Oracle, Measurable g ∧ TuringInvariant g ∧
      ∀ᵐ z ∂fairCoin, Equivalent (f (join b z)) (g (join b z)) := by
  classical
  let h := hf.mk (fun z => f (join b z))
  have hn : fairCoin {z | f (join b z) ≠ h z} = 0 := hf.ae_eq_mk
  obtain ⟨N, hsub, hN, hnull⟩ := exists_measurable_superset_of_null hn
  let A := fun e : ℕ => {x : Oracle | readout e x ∉ N ∧ Equivalent x (join b (readout e x))}
  have mA (e : ℕ) : MeasurableSet (A e) := by
    have mj : Measurable (fun x => join b (readout e x)) :=
      measurable_join measurable_const (measurable_readout e)
    exact (hN.compl.preimage (measurable_readout e)).inter
      ((reduces_measurable _ _ measurable_id mj).inter (reduces_measurable _ _ mj measurable_id))
  let D := ⋃ e, A e
  have mD : MeasurableSet D := MeasurableSet.iUnion mA
  -- A candidate need only pass the test. Completeness uses a genuine computation.
  have mem (x z : Oracle) (hz : z ∉ N) (hx : Equivalent x (join b z)) : x ∈ D := by
    have hr := reduces_trans (reduces_join_right b z) hx.2
    obtain ⟨c, hc⟩ := (turingReducible_iff_exists_code _ _).mp hr
    refine Set.mem_iUnion.mpr ⟨Encodable.encode c, ?_⟩
    have he : readout (Encodable.encode c) x = z :=
      readout_correct (by simpa only [decodeIndex_encode] using hc)
    change readout _ x ∉ N ∧ Equivalent x (join b (readout _ x))
    rw [he]
    exact ⟨hz, hx⟩
  have sat {x y : Oracle} (hxy : Equivalent x y) (hx : x ∈ D) : y ∈ D := by
    obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hx
    exact mem y (readout i x) hi'.1 (hxy.symm.trans hi'.2)
  have hex (x : Oracle) : ∃ e, x ∈ A e ∨ x ∉ D := by
    by_cases hx : x ∈ D
    · obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, Or.inl hi'⟩
    exact ⟨0, Or.inr hx⟩
  let k := fun x => Nat.find (hex x)
  have mk : Measurable k := measurable_find hex (fun i => (mA i).union mD.compl)
  let r := fun x => readout (k x) x
  have mr : Measurable (fun p : ℕ × Oracle => readout p.1 p.2) :=
    measurable_from_prod_countable_right measurable_readout
  have mr' : Measurable r := mr.comp (mk.prodMk measurable_id)
  let g := fun x => if x ∈ D then h (r x) else b
  have mg : Measurable g := Measurable.ite mD (hf.measurable_mk.comp mr') measurable_const
  have agree (x : Oracle) (hx : x ∈ D) : Equivalent (f x) (g x) := by
    have hc : x ∈ A (k x) := (Nat.find_spec (hex x)).resolve_right (not_not.mpr hx)
    have he : f (join b (r x)) = h (r x) := not_not.mp fun hne => hc.1 (hsub hne)
    simp only [g, ite_eq_left hx, ← he]
    exact hi hc.2
  refine ⟨g, mg, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ D
    · exact (agree x hx).symm.trans ((hi hxy).trans (agree y (sat hxy hx)))
    have hy : y ∉ D := fun h' => hx (sat hxy.symm h')
    simp only [g, ite_eq_right hx, ite_eq_right hy]
    exact equivalent_refl b
  · have good : ∀ᵐ z ∂fairCoin, z ∉ N := by
      rw [ae_iff]
      simpa using hnull
    exact good.mono fun z hz => agree _ (mem _ z hz (equivalent_refl _))

/-- Regularity is needed only under the law of the specified slice. -/
theorem randomSliceDichotomy_of_aemeasurable {f : Oracle → Oracle} (hi : TuringInvariant f)
    (b : Oracle) (hf : AEMeasurable (fun z => f (join b z)) fairCoin) :
    (∃ a, ∀ᵐ z ∂fairCoin, Equivalent (f (join b z)) a) ∨
      (∀ᵐ z ∂fairCoin, Reduces (join b z) (f (join b z))) := by
  obtain ⟨g, mg, ig, hag⟩ := exists_invariant_borel_slice hi b hf
  rcases randomSliceDichotomy mg ig b with ⟨a, ha⟩ | ha
  · exact Or.inl ⟨a, (hag.and ha).mono fun _ hz => hz.1.trans hz.2⟩
  · exact Or.inr ((hag.and ha).mono fun _ hz => reduces_trans hz.2 hz.1.2)

/-- Universal measurability supplies the local hypothesis at every base. -/
theorem randomSliceDichotomy_of_universallyMeasurable {f : Oracle → Oracle}
    (hf : UniversallyMeasurable f) (hi : TuringInvariant f) : Dichotomy f :=
  fun b => randomSliceDichotomy_of_aemeasurable hi b
    (hf.comp_measurable (measurable_join measurable_const measurable_id))

end Martin.RandomSlice
