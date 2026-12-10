module

/-
Adapted from Sven Manthe's Apache-2.0 project
A-formalization-of-Borel-determinacy-in-Lean, commit
42bc874b2357ca7e7573b31854a0d09761e11e41.
Source: BorelDet/Tree/tree_lim.lean
-/

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Martin.Determinacy.BorelDet.Tree.restrict_tree
public import Martin.Determinacy.BorelDet.Basic.inv_limit_nat

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
-- Preserve the original ported proof layout.
set_option linter.style.multiGoal false
set_option linter.style.openClassical false
set_option linter.style.cases false
set_option linter.style.longLine false

namespace Descriptive.Tree
open Classical CategoryTheory

noncomputable section
variable {A B : Type*} {m k n : ℕ}
/-- Object function of adjoint of `res k` -/
def constTreeObj (k : ℕ) (A : Type*) : tree A where
  val := {x | ∃ m ≤ k, x ∈ Set.range (List.replicate m)}
  property := by
    rintro x a ⟨m, hm, ⟨b, h⟩⟩; rcases m with _ | m
    · simp at h
    · rw [List.replicate_succ'] at h
      exact ⟨m, ⟨by omega, ⟨b, List.append_inj_left' h rfl⟩⟩⟩
@[simp] lemma mem_constTree (a : A) (h : m ≤ k) :
  List.replicate m a ∈ constTreeObj k A := by
  use m; simp [h]
def headD (x : constTreeObj k A) : A := x.prop.choose_spec.2.choose
@[simp] lemma eq_replicate_headD (x : constTreeObj k A) :
  List.replicate x.val.length (headD x) = x := by
  nth_rw 2 [← x.prop.choose_spec.2.choose_spec]
  nth_rw 1 [← x.prop.choose_spec.2.choose_spec]
  symm; apply List.eq_replicate_of_mem; intro _; apply List.eq_of_mem_replicate
lemma headD_nonempty (x : constTreeObj k A) (h : x.val ≠ []) : headD x = x.val.head h := by
  rw [← eq_replicate_headD] at h; rw [← List.head_replicate h]; simp
@[simp] lemma constTree_length (x : constTreeObj k A) : x.val.length ≤ k := by
  obtain ⟨_, ⟨_, h, ⟨_, rfl⟩⟩⟩ := x; simp [h]
@[simp] lemma constTree_zero (x : constTreeObj 0 A) : x.val = [] := by
  apply List.eq_nil_of_length_eq_zero; linarith [constTree_length x]
/-- Adjoint of `res k` -/
def constTree (k : ℕ) : Type* ⥤ Trees where
  obj A := ⟨A, constTreeObj k A⟩
  map f := {
    toFun := fun ⟨x, h⟩ ↦ ⟨List.map f x, by
      obtain ⟨n, hn, ⟨a, rfl⟩⟩ := h
      exact ⟨n, hn, f a, List.map_replicate.symm⟩⟩
    monotone' := fun _ _ h ↦ List.IsPrefix.map _ h
    h_length := by simp
  }
  map_id _ := ConcreteCategory.hom_ext (C := Trees) _ _ fun x ↦ tree_ext (by
    simp_rw [CategoryTheory.id_apply]; exact x.val.map_id)
  map_comp f g := by
    apply ConcreteCategory.hom_ext (C := Trees)
    intro x
    apply Subtype.ext
    change List.map (fun a => g (f a)) x.val = List.map g (List.map f x.val)
    exact List.map_map.symm
@[simp] lemma head_constTree_map {B} (k : ℕ) (f : A ⟶ B)
  {x : constTreeObj k A} (h : x.val ≠ []) :
  List.head (((constTree k).map f) x).val (LenHom.map_ne_nil _ h)
  = f (List.head x.val h) := by
  change (x.val.map f).head _ = f (x.val.head h)
  simp only [List.head_map]
def resEq_unit k : 𝟭 _ ⟶ constTree k ⋙ resEq k where
  app _ := TypeCat.ofHom (fun a => ⟨List.replicate k a, by simp [constTree]⟩)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦ resEq_ext _ _ List.map_replicate.symm
def resEq_counit_comp k T : (constTree k).obj ((resEq k).obj T) ⟶ T where
  toFun := fun x ↦ take x.val.length ⟨(headD x).val, by simp⟩
  monotone' := by
    intro x y h; dsimp only [rem_trees_snd]; by_cases hx : x.val = []
    · simp only [hx, take_coe, List.length_nil, le_def_trees, List.take_zero, List.nil_prefix]
    · have h' : headD x = headD y := by simpa only [← headD_nonempty] using h.head hx
      simp only [h', le_def_trees, List.prefix_take_iff,
        List.take_prefix, List.length_take, resEq_len, constTree_length,
        min_eq_left, List.IsPrefix.length_le h, and_self, take_coe]
  h_length _ := by simp only [take_coe, List.length_take, resEq_len, constTree_length, min_eq_left]
def resEq_counit k : resEq k ⋙ constTree k ⟶ 𝟭 _ where
  app := resEq_counit_comp k
  naturality := by
    rintro _ _ f
    apply ConcreteCategory.hom_ext (C := Trees)
    intro x
    simp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map, CategoryTheory.comp_apply,
      LenHom.mk_eval, LenHom.h_length_simp, Functor.id_map, resEq_counit_comp]
    rw [take_apply f x.val.length]
    apply Subtype.ext
    simp only [take_coe]
    by_cases hxl : x.val = []
    · rw [congr_arg List.length hxl]; rfl
    · rw [headD_nonempty]
      · simp_rw [headD_nonempty _ hxl]
        rw [head_constTree_map]; rfl
      · simpa [List.ne_nil_iff_length_pos] using hxl
def resEqAdj (k : ℕ) : constTree k ⊣ resEq k := Adjunction.mkOfUnitCounit {
  unit := resEq_unit k
  counit := resEq_counit k
  left_triangle := by
    apply NatTrans.ext
    funext A
    apply ConcreteCategory.hom_ext (C := Trees)
    intro x
    apply Subtype.ext
    simp only [Functor.comp_obj, Functor.id_obj, resEq_counit,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Category.id_comp, CategoryTheory.comp_apply, LenHom.mk_eval, LenHom.h_length_simp,
      Set.mem_ofPred_eq, NatTrans.id_app', CategoryTheory.id_apply, take_coe, resEq_counit_comp]
    by_cases hxl : x.val = []
    · rw [congr_arg List.length hxl, hxl]; rfl
    · rw [headD_nonempty, head_constTree_map, ← headD_nonempty _ hxl, resEq_unit]
      · change (List.replicate k (headD x)).take x.val.length = x.val
        simp only [List.take_replicate, constTree_length, min_eq_left, eq_replicate_headD]
      · exact hxl
      · simpa [List.ne_nil_iff_length_pos] using hxl
  right_triangle := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (headD (⟨List.replicate k x, mem_constTree x le_rfl⟩ :
      constTreeObj k ((resEq k).obj T))).val.take (List.replicate k x).length = x.val
    simp only [List.length_replicate]
    have hxl : x.val.length = k := x.prop.2
    rcases k with _ | _
    · simpa only [List.take_zero] using (List.eq_nil_of_length_eq_zero hxl).symm
    · rw [headD_nonempty _ (fun h ↦ by injection h)]
      simp only [List.head_replicate, ← hxl, List.take_length]
}
instance (k : ℕ) : Functor.IsRightAdjoint (Tree.resEq k) :=
  ⟨Tree.constTree k, ⟨Tree.resEqAdj k⟩⟩
instance (k : ℕ) : Limits.PreservesLimitsOfSize (Tree.resEq k) :=
  (Tree.resEqAdj k).rightAdjoint_preservesLimits

section TreeLimits
variable {J : Type} [Category J] (F : J ⥤ Trees)
/-- Object function of limit functor in `Trees` -/
def limObj : tree (∀ j, (F.obj j).1) where
  val := { x | ∃ (h : ∀ j, x.mapEval j ∈ (F.obj j).2),
    ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f ⟨_, h i⟩).val = x.mapEval j }
  property := by
    intro x a ⟨h1, h2⟩; use fun j ↦ mem_of_append (y := [a j]) (by
      simpa only [List.map_append, List.map_cons, List.map_nil] using h1 j)
    intro _ _ f; specialize h2 f; apply_fun List.take x.length at h2
    simp_rw [List.map_append, List.map_cons, List.map_nil, ← take_apply_val] at h2
    convert h2 <;> simp only [List.length_map, le_refl, List.take_append_of_le_length,
      ← List.map_take, List.take_length, take_coe]
def limCone : Limits.Cone F where
  pt := ⟨_, limObj F⟩
  π := {
    app := fun j ↦ {
      toFun := fun x ↦ ⟨x.val.mapEval j, x.prop.1 j⟩
      monotone' := fun _ _ h ↦ h.map _
      h_length := by simp_rw [List.length_map, implies_true]
    }
    naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ tree_ext (x.prop.2 f).symm
  }
def isLimit_lift (s : Limits.Cone F) : s.pt ⟶ (limCone F).pt where
  toFun x := ⟨List.zipFun (n := x.val.length) (fun j ↦ ((s.π.app j) x).val)
    (fun _ ↦ LenHom.h_length_simp _ x), by
    simp only [limCone, limObj, Functor.const_obj_obj, Set.mem_ofPred_eq, List.mapEval_zip,
      Subtype.coe_eta, SetLike.coe_mem, implies_true, exists_const]
    intro _ _ f; rw [← s.w f]; rfl⟩
  monotone' x y h := List.zipFun_mono _ _ _ _ h.length_le (fun j ↦ (s.π.app j).monotone' h)
  h_length _ := by simp only [List.zipFun_len]

def isLimit : Limits.IsLimit (limCone F) where
  lift := isLimit_lift F
  fac := by
    intro s j
    apply ConcreteCategory.hom_ext (C := Trees)
    intro x
    apply Subtype.ext
    change (List.zipFun (fun j => ((s.π.app j) x).val)
      (fun _ => LenHom.h_length_simp _ x)).mapEval j = ((s.π.app j) x).val
    exact List.mapEval_zip _ _
  uniq := by
    intro s f h
    apply ConcreteCategory.hom_ext (C := Trees)
    intro x
    apply Subtype.ext
    simp_rw [isLimit_lift, LenHom.mk_eval]
    apply List.mapEval_joint_epi <;>
      simp only [LenHom.h_length_simp, List.zipFun_len, List.mapEval_zip]
    simp_rw [← h]; intro _; rfl
end TreeLimits

lemma proj_fixing (F : ℕᵒᵖ ⥤ Trees) (k : ℕ)
  (hF : ∀ n, Tree.Fixing (k + n) (F.map (homOfLE (Nat.le_succ n)).op)) n :
  Fixing (k + n) ((limCone F).π.app (Opposite.op n)) :=
  (fixing_iff_fixingEq (k + n) _).mpr (fun m hm ↦
    ⟨nat_add_initial (Limits.isLimitOfPreserves (resEq m) (isLimit F)) n (fun p hp ↦
      ((fixing_iff_fixingEq (k + n) _).mp (by synth_fixing) m hm).prop) n le_rfl⟩)

end
end Descriptive.Tree
