module

/-
Adapted from Sven Manthe's Apache-2.0 project
A-formalization-of-Borel-determinacy-in-Lean, commit
42bc874b2357ca7e7573b31854a0d09761e11e41.
Source: BorelDet/Tree/len_tree_hom.lean
-/

public import Mathlib.Order.Category.PartOrd
public import Mathlib.Topology.Category.TopCat.Basic
public import Martin.Determinacy.BorelDet.Tree.trees
public import Martin.Determinacy.BorelDet.Basic.misc_cat

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
-- Preserve the original ported proof layout.
set_option linter.style.multiGoal false
set_option linter.style.openClassical false
set_option linter.style.cases false
set_option linter.style.longLine false

open CategoryTheory

namespace Descriptive.Tree
noncomputable section

/-- The objects of the category of trees -/
def Trees := Σ A, tree A
instance : CoeSort Trees (Type _) where
  coe T := T.2
variable {S T U : Trees}
/-- The morphisms in the category of trees, length-preserving order-preserving maps -/
@[ext] structure LenHom (S T : Trees) extends OrderHom S.2 T.2 where
  h_length : ∀ x : S.2, (toFun x).val.length = x.val.length
instance : FunLike (LenHom S T) S.2 T.2 where
  coe f := f.toOrderHom
  coe_injective _ _ h := LenHom.ext h

/-- The category of trees has as objects trees in some set of nodes and as morphisms
  length-preserving order-preserving maps. It is a topos (although this fact is not
  proved here). Namely, the map to Presheaves on ℕ such that evaluation becomes resEq
  and the transition maps are given by `List.take` induces an equivalence -/
instance : Category Trees where
  Hom := LenHom
  id S := ⟨OrderHom.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom, fun h ↦ by erw [g.h_length, f.h_length]⟩
instance : FunLike (S ⟶ T) S.2 T.2 :=
  inferInstanceAs (FunLike (LenHom S T) S.2 T.2)
def forget_PO : Trees ⥤ PartOrd where
  obj T := { carrier := T.2 }
  map f := PartOrd.ofHom f.toOrderHom
instance : forget_PO.Faithful where
  map_injective {_ _} _ _ h := LenHom.ext (congr_arg (OrderHom.toFun ∘ PartOrd.Hom.hom) h)
instance : ConcreteCategory Trees LenHom where
  hom := id
  ofHom := id
lemma concrete_hom (f : S ⟶ T) : ConcreteCategory.hom f = (show LenHom S T from f) := rfl
instance : OrderHomClass (S ⟶ T) S.2 T.2 where
  map_rel f _ _ h := f.toOrderHom.monotone' h

lemma rem_lenHom : LenHom S T = (S ⟶ T) := rfl
@[simp] lemma rem_trees_snd : (S.2 : Type _) = S := rfl
@[ext] lemma tree_ext {x y : S} (h : x.val = y.val) : x = y := Subtype.ext h
instance : PartialOrder S := by rw [← rem_trees_snd]; infer_instance
@[simp] lemma le_def_trees (x y : T) : x ≤ y ↔ x.val <+: y.val := Iff.rfl
@[simp] lemma rem_toOrderHom (f : S ⟶ T) :
  DFunLike.coe (F := S →o T) f.toOrderHom = f := rfl
lemma rem_toFun (f : S ⟶ T) (x : S) : f.toFun x = f x := by dsimp
@[simp] lemma forget_map (f : S ⟶ T) : (forget Trees).map f = TypeCat.ofHom f.toFun := rfl

namespace LenHom
lemma id_toFun (S : Trees) : (𝟙 S : S ⟶ S).toFun = _root_.id := rfl
lemma comp_toFun (f : S ⟶ T) (g : T ⟶ U) :
  (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
instance {S T : Trees} (f : S ⟶ T) [IsIso f] : IsIso (C := Type*) (TypeCat.ofHom f.toFun) :=
  inferInstanceAs (IsIso ((forget Trees).map f))
lemma inv_toFun {S T : Trees} (f : S ⟶ T) [IsIso f] :
  (inv f).toFun = inv (C := Type*) (TypeCat.ofHom f.toFun) :=
  funext fun x => ConcreteCategory.congr_hom
    (IsIso.Iso.inv_hom ((forget Trees).mapIso (asIso f))).symm x

@[simp, simp_lengths] lemma h_length_simp (f : S ⟶ T) (x : S) :
  (f x).val.length (α := no_index _) = x.val.length (α := no_index _) := f.h_length x
@[simp] lemma h_length_inv (f : S ⟶ T) [IsIso (C := Type*) (TypeCat.ofHom f.toFun)] (x : T) :
  (inv (C := Type _) (TypeCat.ofHom f.toFun) x).val.length = x.val.length := by
  have h := f.h_length (inv (TypeCat.ofHom f.toFun) x)
  have hc := cancel_inv_right_types (TypeCat.ofHom f.toFun) x
  change f.toFun (inv (TypeCat.ofHom f.toFun) x) = x at hc
  rw [hc] at h
  exact h.symm
@[simp] lemma map_nil (f : S ⟶ T) (h : [] ∈ S.2) : (f ⟨[], h⟩).val = [] := by
  exact List.eq_nil_of_length_eq_zero (f.h_length ⟨[], h⟩)
lemma map_ne_nil (f : S ⟶ T) {x : S} (h : x.val ≠ []) : (f x).val ≠ [] := by
  intro h'
  have hl : (f x).val.length = x.val.length := f.h_length x
  rw [h'] at hl
  exact h (List.length_eq_zero_iff.mp hl.symm)

lemma mk_eval (S T : Trees) (f : S → T) hf1 hf2 (x : S) :
  (show S ⟶ T from no_index ⟨⟨f, hf1⟩, hf2⟩) x = f x := rfl
end LenHom

lemma take_apply (f : S ⟶ T) (n : ℕ) (x : S) :
  f (take n x) = take n (f x) := by
  ext1; apply List.IsPrefix.eq_of_length
  · rw [take_coe, List.prefix_take_iff]
    constructor
    · exact f.monotone' (a := take n x) (b := x) (List.take_prefix n x.val)
    · simp only [LenHom.h_length_simp, take_coe, List.length_take, Nat.min_le_left]
  · simp only [LenHom.h_length_simp, take_coe, List.length_take]
lemma take_apply_val (f : S ⟶ T) (n : ℕ) (x : S) :
  (f (take n x)).val = (f x).val.take n :=
  congr_arg Subtype.val (take_apply f n x)
lemma prefix_iff (f : S ⟶ T) x y (hf : Function.Injective f) :
  f x ≤ f y ↔ x ≤ y := by
  constructor <;> intro h
  · have he := List.prefix_iff_eq_take.mp h
    have hl : (f x).val.length = x.val.length := f.h_length x
    rw [hl] at he
    have hxy : f x = f (take x.val.length y) :=
      Subtype.ext (he.trans (take_apply_val f x.val.length y).symm)
    exact List.prefix_iff_eq_take.mpr (congrArg Subtype.val (hf hxy))
  · exact f.monotone' h

instance : (forget Trees).ReflectsIsomorphisms where
  reflects := by
    intro S T f _; constructor
    have : IsIso (C := Type _) (TypeCat.ofHom f.toFun) := by
      change IsIso ((forget Trees).map f)
      infer_instance
    have hfinj : Function.Injective f :=
      ((isIso_iff_bijective (TypeCat.ofHom f.toFun)).mp inferInstance).1
    use {
      toFun := inv (C := Type _) (TypeCat.ofHom f.toFun)
      monotone' := by
        intro a b h
        apply (prefix_iff f _ _ hfinj).mp
        change (TypeCat.ofHom f.toFun) (inv (TypeCat.ofHom f.toFun) a) ≤
          (TypeCat.ofHom f.toFun) (inv (TypeCat.ofHom f.toFun) b)
        simpa only [cancel_inv_right_types] using h
      h_length := LenHom.h_length_inv _
    }
    constructor
    · apply ConcreteCategory.hom_ext
      intro x
      exact cancel_inv_left_types (TypeCat.ofHom f.toFun) x
    · apply ConcreteCategory.hom_ext
      intro x
      exact cancel_inv_right_types (TypeCat.ofHom f.toFun) x

end

end Descriptive.Tree
