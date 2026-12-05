module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Qingzhu Luo, "Cartesian
   closed and stable subconstructs of [0,1]-Cat", arXiv:2401.01071,
   https://arxiv.org/abs/2401.01071. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.Ideal
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Papers.arxiv_2401_01071.StableSubconstructs

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Order.CompleteLatticeIntervals

/-!
# Closed Stable Subconstructs of $[0, 1]\text{-}\mathbf{Cat}$

This module formalizes Section 4 (tensor monoidal closedness, finite cartesian products,
Adámek–Herrlich–Strecker preservation under reflective-coreflective subcategories, Gödel
residuation, power objects, and Clementino–Hofmann exponentiability) of Lai–Luo
(`arXiv:2401.01071`, `v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01071.realCatTensor`, `Papers.arxiv_2401_01071.tensorHomVal`,
  `Papers.arxiv_2401_01071.realCatTensorHom`, `Papers.arxiv_2401_01071.TensorRealCat`,
  `Papers.arxiv_2401_01071.monoidalClosed_stableTensorSubconstruct`: tensor product and monoidal
  closed structure on $[0, 1]\text{-}\mathbf{Cat}$ and every stable subconstruct.
- `Papers.arxiv_2401_01071.realCatProd`, `Papers.arxiv_2401_01071.realCatTerminal`,
  `Papers.arxiv_2401_01071.instCartesianMonoidalCategoryRealCat`,
  `Papers.arxiv_2401_01071.cartesianClosedOfReflectiveCoreflective`: finite products on
  $[0, 1]\text{-}\mathbf{Cat}$ and its stable subconstructs, plus closure of isomorphism-closed
  reflective and coreflective full subcategories under cartesian closedness.
- `Papers.arxiv_2401_01071.godelResid`, `Papers.arxiv_2401_01071.godelResid_iInf`,
  `Papers.arxiv_2401_01071.iSup_godelResid`: Gödel residuation $\rightarrow$ on $[0, 1]$.
- `Papers.arxiv_2401_01071.powerHomVal`, `Papers.arxiv_2401_01071.IsPowerObject`,
  `Papers.arxiv_2401_01071.isPowerObject_carrier_equiv`,
  `Papers.arxiv_2401_01071.powerHomVal_le_tensorHomVal`,
  `Papers.arxiv_2401_01071.powerHomVal_mem_of_isCompleteSubquantale`,
  `Papers.arxiv_2401_01071.IsExponentiableCondition`,
  `Papers.arxiv_2401_01071.exponentiable_kCat_iff`: power objects and exponentiability in
  $K\text{-}\mathbf{Cat}$.

## Source correspondence

From `main.tex` (`arXiv:2401.01071`, `v1`):

- Section 4 tensor & Proposition 4.1 (`\label{stab are monclo}`, lines 573–594): `realCatTensor`,
  `tensorHomVal`, `realCatTensorHom`, `TensorRealCat`, `TensorRealCat.instMonoidalCategory`,
  `TensorRealCat.instMonoidalClosed`, `isMonoidal_tensorSubconstruct`,
  `isMonoidalClosed_tensorSubconstruct`, `monoidalClosed_stableTensorSubconstruct`.
- Cartesian product & Lemma 4.2 (`\label{stable of ccc}`, lines 596–612): `realCatProd`,
  `realCatTerminal`, `instCartesianMonoidalCategoryRealCat`,
  `cartesianClosedOfReflectiveCoreflective`, `monoidalClosedOfReflectiveCoreflective`.
- Proposition 4.3 (`\label{resd prop}`, lines 640–652): `godelResid`, `inf_le_iff_le_godelResid`,
  `godelResid_iInf`, `iSup_godelResid`.
- Proposition 4.4 (`\label{powobj}`, lines 654–674): `powerHomVal`, `IsPowerObject`,
  `isPowerObject_carrier_equiv`, `isPowerObject_realCat_homVal_eq`, `powerHomVal_le_tensorHomVal`,
  `powerHomVal_mem_of_isCompleteSubquantale`.
- Proposition 4.5 (`\label{exp ob}`, lines 678–682): `IsExponentiableCondition`, `powerRealCat`,
  `exponentiable_kCat_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits unitInterval

@[simp] private lemma unitInterval_bot_eq_zero : (⊥ : I) = 0 := rfl
@[simp] private lemma unitInterval_top_eq_one : (⊤ : I) = 1 := rfl

section TensorAndMonoidalClosed

universe u

/-- Terminal $[0, 1]$-category $\mathbb{1} = (\{\star\}, e)$ with $e(\star, \star) = 1$. -/
def realCatTerminal (T : TNorm) : RealCat.{u} T where
  carrier := PUnit.{u + 1}
  homVal _ _ := 1
  refl' _ := rfl
  trans' _ _ _ := le_one'

@[simp, grind =] lemma realCatTerminal_carrier (T : TNorm) :
    (realCatTerminal.{u} T).carrier = PUnit.{u + 1} := rfl
@[simp, grind =] lemma realCatTerminal_homVal (T : TNorm) (x y : PUnit.{u + 1}) :
    (realCatTerminal.{u} T).homVal x y = 1 := rfl

/-- Tensor product $(X, r) \otimes (Y, s)$ of $[0, 1]$-categories with
$(r \otimes s)((x, y), (x', y')) = T(r(x, x'), s(y, y'))$. -/
def realCatTensor {T : TNorm} (A B : RealCat.{u} T) : RealCat.{u} T where
  carrier := A.carrier × B.carrier
  homVal p q := T (A.homVal p.1 q.1) (B.homVal p.2 q.2)
  refl' p := by rw [A.refl, B.refl, T.one_left]
  trans' p q r := by
    calc
      T (T (A.homVal q.1 r.1) (B.homVal q.2 r.2)) (T (A.homVal p.1 q.1) (B.homVal p.2 q.2))
        = T (T (A.homVal q.1 r.1) (A.homVal p.1 q.1))
            (T (B.homVal q.2 r.2) (B.homVal p.2 q.2)) := by
            rw [T.assoc, ← T.assoc (B.homVal q.2 r.2),
              T.comm (B.homVal q.2 r.2) (A.homVal p.1 q.1), T.assoc, ← T.assoc]
      _ ≤ T (A.homVal p.1 r.1) (B.homVal p.2 r.2) :=
          T.mono (A.trans p.1 q.1 r.1) (B.trans p.2 q.2 r.2)

@[simp, grind =] lemma realCatTensor_carrier {T : TNorm} (A B : RealCat.{u} T) :
    (realCatTensor A B).carrier = (A.carrier × B.carrier) := rfl
@[simp, grind =] lemma realCatTensor_homVal {T : TNorm} (A B : RealCat.{u} T)
    (p q : A.carrier × B.carrier) :
    (realCatTensor A B).homVal p q = T (A.homVal p.1 q.1) (B.homVal p.2 q.2) := rfl

/-- Pointwise enrichment $d_\otimes(f, g) = \bigwedge_{x \in X} s(f(x), g(x))$ on
$[(X, r), (Y, s)]$. -/
noncomputable def tensorHomVal {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) : I :=
  ⨅ x : A.carrier, B.homVal (f x) (g x)

lemma tensorHomVal_def {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) :
    tensorHomVal f g = ⨅ x : A.carrier, B.homVal (f x) (g x) := rfl

lemma tensorHomVal_le {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) (x : A.carrier) :
    tensorHomVal f g ≤ B.homVal (f x) (g x) :=
  iInf_le (fun z : A.carrier ↦ B.homVal (f z) (g z)) x

/-- Function-space $[0, 1]$-category $([(X, r), (Y, s)], d_\otimes)$ for any $T$. -/
noncomputable def realCatTensorHom {T : TNorm} (A B : RealCat.{u} T) : RealCat.{u} T where
  carrier := A ⟶ B
  homVal := tensorHomVal
  refl' f := le_antisymm le_one' (le_iInf fun x ↦ (B.refl (f x)).ge)
  trans' f g h := le_iInf fun x ↦
    (T.mono (tensorHomVal_le g h x) (tensorHomVal_le f g x)).trans (B.trans (f x) (g x) (h x))

@[simp, grind =] lemma realCatTensorHom_carrier {T : TNorm} (A B : RealCat.{u} T) :
    (realCatTensorHom A B).carrier = (A ⟶ B) := rfl
@[simp, grind =] lemma realCatTensorHom_homVal {T : TNorm} (A B : RealCat.{u} T) (f g : A ⟶ B) :
    (realCatTensorHom A B).homVal f g = tensorHomVal f g := rfl

/-- Wrapper type equipping $[0, 1]\text{-}\mathbf{Cat}$ with the tensor monoidal structure
$(\otimes, \mathbb{1})$ without conflicting with its canonical cartesian monoidal structure. -/
structure TensorRealCat (T : TNorm) where
  /-- Underlying $[0, 1]$-category. -/
  val : RealCat.{u} T

namespace TensorRealCat

instance instCategory (T : TNorm) : Category.{u} (TensorRealCat.{u} T) where
  Hom X Y := X.val ⟶ Y.val
  id X := 𝟙 X.val
  comp f g := f ≫ g

@[ext] lemma hom_ext {T : TNorm} {X Y : TensorRealCat.{u} T} {f g : X ⟶ Y}
    (h : ∀ x : X.val.carrier, RealFunctor.toFun f x = RealFunctor.toFun g x) : f = g :=
  RealFunctor.ext (funext h)

/-- Tensor product of $[0, 1]$-functors on `realCatTensor`. -/
def tensorMap {T : TNorm} {X₁ Y₁ X₂ Y₂ : RealCat.{u} T}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    realCatTensor X₁ X₂ ⟶ realCatTensor Y₁ Y₂ :=
  ⟨fun p ↦ (f p.1, g p.2),
    fun p q ↦ T.mono (RealCat.hom_map_le f p.1 q.1) (RealCat.hom_map_le g p.2 q.2)⟩

/-- Monoidal structure $(\otimes, \mathbb{1})$ on `TensorRealCat.{u} T` for any t-norm $T$. -/
@[instance_reducible]
def tensorRealCatMonoidalCategory (T : TNorm) : MonoidalCategory (TensorRealCat.{u} T) :=
  let mStruct : MonoidalCategoryStruct (TensorRealCat.{u} T) :=
    { tensorObj := fun X Y ↦ ⟨realCatTensor X.val Y.val⟩
      whiskerLeft := fun X _ _ g ↦ tensorMap (𝟙 X.val) g
      whiskerRight := fun f Y ↦ tensorMap f (𝟙 Y.val)
      tensorHom := fun f g ↦ tensorMap f g
      tensorUnit := ⟨realCatTerminal.{u} T⟩
      associator := fun X Y Z ↦
        { hom := (⟨fun p ↦ (p.1.1, (p.1.2, p.2)), fun _ _ ↦ (T.assoc _ _ _).le⟩ :
            realCatTensor (realCatTensor X.val Y.val) Z.val ⟶
              realCatTensor X.val (realCatTensor Y.val Z.val))
          inv := (⟨fun p ↦ ((p.1, p.2.1), p.2.2), fun _ _ ↦ (T.assoc _ _ _).symm.le⟩ :
            realCatTensor X.val (realCatTensor Y.val Z.val) ⟶
              realCatTensor (realCatTensor X.val Y.val) Z.val)
          hom_inv_id := RealCat.hom_ext fun _ ↦ rfl
          inv_hom_id := RealCat.hom_ext fun _ ↦ rfl }
      leftUnitor := fun X ↦
        { hom := (⟨Prod.snd, fun p q ↦ by
            change T 1 (X.val.homVal p.2 q.2) ≤ _; rw [T.one_left]⟩ :
            realCatTensor (realCatTerminal.{u} T) X.val ⟶ X.val)
          inv := (⟨fun x ↦ (PUnit.unit, x), fun x₁ x₂ ↦ by
            change X.val.homVal x₁ x₂ ≤ T 1 (X.val.homVal x₁ x₂); rw [T.one_left]⟩ :
            X.val ⟶ realCatTensor (realCatTerminal.{u} T) X.val)
          hom_inv_id := RealCat.hom_ext fun p ↦ by cases p.1; rfl
          inv_hom_id := RealCat.hom_ext fun _ ↦ rfl }
      rightUnitor := fun X ↦
        { hom := (⟨Prod.fst, fun p q ↦ by
            change T (X.val.homVal p.1 q.1) 1 ≤ _; rw [T.one_right]⟩ :
            realCatTensor X.val (realCatTerminal.{u} T) ⟶ X.val)
          inv := (⟨fun x ↦ (x, PUnit.unit), fun x₁ x₂ ↦ by
            change X.val.homVal x₁ x₂ ≤ T (X.val.homVal x₁ x₂) 1; rw [T.one_right]⟩ :
            X.val ⟶ realCatTensor X.val (realCatTerminal.{u} T))
          hom_inv_id := RealCat.hom_ext fun p ↦ by cases p.2; rfl
          inv_hom_id := RealCat.hom_ext fun _ ↦ rfl } }
  let : MonoidalCategoryStruct (TensorRealCat.{u} T) := mStruct
  { toMonoidalCategoryStruct := mStruct
    tensorHom_def := fun _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
    id_tensorHom_id := fun _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
    tensorHom_comp_tensorHom := fun _ _ _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
    whiskerLeft_id := fun _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
    id_whiskerRight := fun _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
    associator_naturality := fun _ _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
    leftUnitor_naturality := fun _ ↦ RealCat.hom_ext fun _ ↦ rfl
    rightUnitor_naturality := fun _ ↦ RealCat.hom_ext fun _ ↦ rfl
    pentagon := fun _ _ _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
    triangle := fun _ _ ↦ RealCat.hom_ext fun _ ↦ rfl }

instance instMonoidalCategory (T : TNorm) : MonoidalCategory (TensorRealCat.{u} T) :=
  tensorRealCatMonoidalCategory.{u} T

/-- Internal hom functor $([(X, r), -], d_\otimes)$ on `TensorRealCat.{u} T`. -/
noncomputable def ihomFunctor {T : TNorm} (X : TensorRealCat.{u} T) :
    TensorRealCat.{u} T ⥤ TensorRealCat.{u} T where
  obj Y := ⟨realCatTensorHom X.val Y.val⟩
  map {Y₁ Y₂} h :=
    let h' : Y₁.val ⟶ Y₂.val := h
    (⟨fun (g : X.val ⟶ Y₁.val) ↦ g ≫ h', fun (g₁ g₂ : X.val ⟶ Y₁.val) ↦ le_iInf fun x ↦
      (tensorHomVal_le g₁ g₂ x).trans (RealCat.hom_map_le h' (g₁ x) (g₂ x))⟩ :
      realCatTensorHom X.val Y₁.val ⟶ realCatTensorHom X.val Y₂.val)

/-- Evaluation morphism $(X, r) \otimes ([(X, r), (Y, s)], d_\otimes) \longrightarrow (Y, s)$. -/
noncomputable def evalHom {T : TNorm} (X Y : TensorRealCat.{u} T) :
    X ⊗ (ihomFunctor X).obj Y ⟶ Y :=
  (⟨fun p : X.val.carrier × (X.val ⟶ Y.val) ↦ (p.2 : X.val ⟶ Y.val) p.1,
    fun (p q : X.val.carrier × (X.val ⟶ Y.val)) ↦ by
    change T (X.val.homVal p.1 q.1) (tensorHomVal p.2 q.2) ≤ Y.val.homVal (p.2 p.1) (q.2 q.1)
    rw [T.comm]
    exact (T.mono (tensorHomVal_le p.2 q.2 q.1) (RealCat.hom_map_le p.2 p.1 q.1)).trans
      (Y.val.trans (p.2 p.1) (p.2 q.1) (q.2 q.1))⟩ :
    realCatTensor X.val (realCatTensorHom X.val Y.val) ⟶ Y.val)

/-- Currying morphism $Z \longrightarrow ([(X, r), (Y, s)], d_\otimes)$ for a morphism
$X \otimes Z \longrightarrow Y$. -/
noncomputable def curryHom {T : TNorm} {X Z Y : TensorRealCat.{u} T}
    (f : X ⊗ Z ⟶ Y) : Z ⟶ (ihomFunctor X).obj Y :=
  let f' : realCatTensor X.val Z.val ⟶ Y.val := f
  (⟨fun z ↦ ⟨fun x ↦ f' (x, z), fun x₁ x₂ ↦ by
      have h1 : X.val.homVal x₁ x₂ = T (X.val.homVal x₁ x₂) (Z.val.homVal z z) := by
        rw [Z.val.refl, T.one_right]
      exact h1.trans_le (RealCat.hom_map_le f' (x₁, z) (x₂, z))⟩,
    fun z₁ z₂ ↦ le_iInf fun x ↦ by
      have h1 : Z.val.homVal z₁ z₂ = T (X.val.homVal x x) (Z.val.homVal z₁ z₂) := by
        rw [X.val.refl, T.one_left]
      exact h1.trans_le (RealCat.hom_map_le f' (x, z₁) (x, z₂))⟩ :
    Z.val ⟶ realCatTensorHom X.val Y.val)

/-- Monoidal closed structure on `TensorRealCat.{u} T` for any t-norm $T$. -/
@[instance_reducible]
noncomputable def tensorRealCatMonoidalClosed (T : TNorm) :
    MonoidalClosed (TensorRealCat.{u} T) where
  closed X :=
    { rightAdj := ihomFunctor X
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Z Y ↦
            { toFun := fun f ↦ curryHom f
              invFun := fun g ↦ (X ◁ g) ≫ evalHom X Y
              left_inv := fun _ ↦ RealCat.hom_ext fun _ ↦ rfl
              right_inv := fun g ↦ by
                apply RealCat.hom_ext
                intro z; exact RealCat.hom_ext fun _ ↦ rfl }
          homEquiv_naturality_left_symm := fun _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
          homEquiv_naturality_right := fun _ _ ↦ by
            apply RealCat.hom_ext
            intro z
            exact RealCat.hom_ext fun _ ↦ rfl } }

noncomputable instance instMonoidalClosed (T : TNorm) : MonoidalClosed (TensorRealCat.{u} T) :=
  tensorRealCatMonoidalClosed.{u} T

@[simp] lemma ihom_obj_val {T : TNorm} (X Y : TensorRealCat.{u} T) :
    ((ihom X).obj Y).val = realCatTensorHom X.val Y.val := rfl

end TensorRealCat

/-- Object property on `TensorRealCat.{u} T` corresponding to an object property `P` on `RealCat`.
-/
def tensorSubconstruct {T : TNorm} (P : ObjectProperty (RealCat.{u} T)) :
    ObjectProperty (TensorRealCat.{u} T) := fun X ↦ P X.val

@[simp, grind =] lemma tensorSubconstruct_iff {T : TNorm} {P : ObjectProperty (RealCat.{u} T)}
    {X : TensorRealCat.{u} T} : tensorSubconstruct P X ↔ P X.val := Iff.rfl

/-- Every stable subconstruct of $[0, 1]\text{-}\mathbf{Cat}$ is closed under $\mathbb{1}$ and
$\otimes$. -/
theorem isMonoidal_tensorSubconstruct {T : TNorm} {P : ObjectProperty (RealCat.{u} T)}
    (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    (tensorSubconstruct P).IsMonoidal := by
  have hS := isSuitableSubset_subconstructTwoPointSet hP
  have heq := eq_realCatSubconstruct_subconstructTwoPointSet hP
  refine { prop_unit := ?_, prop_tensor := fun X₁ X₂ h₁ h₂ ↦ ?_ }
  · change P (realCatTerminal.{u} T); rw [heq]; exact fun _ _ ↦ hS.top_mem
  · change P (realCatTensor X₁.val X₂.val)
    rw [heq] at h₁ h₂ ⊢; exact fun p q ↦ hS.tnorm_mem (h₁ p.1 q.1) (h₂ p.2 q.2)

/-- Every stable subconstruct of $[0, 1]\text{-}\mathbf{Cat}$ is closed under internal homs
$([(X, r), (Y, s)], d_\otimes)$. -/
theorem isMonoidalClosed_tensorSubconstruct {T : TNorm} {P : ObjectProperty (RealCat.{u} T)}
    (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    (tensorSubconstruct P).IsMonoidalClosed where
  prop_ihom X Y _ hY := by
    have hS := isSuitableSubset_subconstructTwoPointSet hP
    have heq := eq_realCatSubconstruct_subconstructTwoPointSet hP
    have hHom : P (realCatTensorHom X.val Y.val) := by
      rw [heq] at hY ⊢
      intro f g
      let f' : X.val ⟶ Y.val := f
      let g' : X.val ⟶ Y.val := g
      have hpair : (tensorHomVal f' g', tensorHomVal g' f') =
          ⨅ x : X.val.carrier, (Y.val.homVal (f' x) (g' x), Y.val.homVal (g' x) (f' x)) :=
        Prod.ext
          (Prod.fst_iInf (fun x : X.val.carrier ↦
            (Y.val.homVal (f' x) (g' x), Y.val.homVal (g' x) (f' x)))).symm
          (Prod.snd_iInf (fun x : X.val.carrier ↦
            (Y.val.homVal (f' x) (g' x), Y.val.homVal (g' x) (f' x)))).symm
      change (tensorHomVal f' g', tensorHomVal g' f') ∈ subconstructTwoPointSet P
      rw [hpair]
      exact hS.iInf_mem fun x ↦ hY (f' x) (g' x)
    exact hHom

/-- Every stable subconstruct of $[0, 1]\text{-}\mathbf{Cat}$ carries a monoidal closed structure
$(\otimes, \mathbb{1})$. -/
@[instance_reducible]
noncomputable def monoidalClosed_stableTensorSubconstruct {T : TNorm}
    {P : ObjectProperty (RealCat.{u} T)} (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    let : (tensorSubconstruct P).IsMonoidal := isMonoidal_tensorSubconstruct hP
    MonoidalClosed (tensorSubconstruct P).FullSubcategory := by
  let : (tensorSubconstruct P).IsMonoidal := isMonoidal_tensorSubconstruct hP
  have : (tensorSubconstruct P).IsMonoidalClosed := isMonoidalClosed_tensorSubconstruct hP
  exact inferInstance

end TensorAndMonoidalClosed

section CartesianProductsAndLemma42

universe u

/-- Cartesian product $(X \times Y, r \times s)$ of $[0, 1]$-categories with
$(r \times s)((x, y), (x', y')) = r(x, x') \wedge s(y, y')$. -/
def realCatProd {T : TNorm} (A B : RealCat.{u} T) : RealCat.{u} T where
  carrier := A.carrier × B.carrier
  homVal p q := A.homVal p.1 q.1 ⊓ B.homVal p.2 q.2
  refl' p := by rw [A.refl, B.refl, inf_idem]
  trans' p q r := le_inf
    ((T.mono inf_le_left inf_le_left).trans (A.trans p.1 q.1 r.1))
    ((T.mono inf_le_right inf_le_right).trans (B.trans p.2 q.2 r.2))

@[simp, grind =] lemma realCatProd_carrier {T : TNorm} (A B : RealCat.{u} T) :
    (realCatProd A B).carrier = (A.carrier × B.carrier) := rfl
@[simp, grind =] lemma realCatProd_homVal {T : TNorm} (A B : RealCat.{u} T)
    (p q : A.carrier × B.carrier) :
    (realCatProd A B).homVal p q = (A.homVal p.1 q.1 ⊓ B.homVal p.2 q.2) := rfl

/-- First projection $(X \times Y, r \times s) \longrightarrow (X, r)$. -/
def realCatProdFst {T : TNorm} (A B : RealCat.{u} T) : realCatProd A B ⟶ A :=
  ⟨Prod.fst, fun _ _ ↦ inf_le_left⟩

/-- Second projection $(X \times Y, r \times s) \longrightarrow (Y, s)$. -/
def realCatProdSnd {T : TNorm} (A B : RealCat.{u} T) : realCatProd A B ⟶ B :=
  ⟨Prod.snd, fun _ _ ↦ inf_le_right⟩

/-- Product pairing $\langle f, g \rangle : Z \longrightarrow (X \times Y, r \times s)$. -/
def realCatProdLift {T : TNorm} {Z A B : RealCat.{u} T} (f : Z ⟶ A) (g : Z ⟶ B) :
    Z ⟶ realCatProd A B :=
  ⟨fun z ↦ (f z, g z), fun z₁ z₂ ↦ le_inf (RealCat.hom_map_le f z₁ z₂) (RealCat.hom_map_le g z₁ z₂)⟩

/-- Unique morphism $Z \longrightarrow \mathbb{1}$ to the terminal $[0, 1]$-category. -/
def realCatToTerminal {T : TNorm} (Z : RealCat.{u} T) : Z ⟶ realCatTerminal.{u} T :=
  ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ le_one'⟩

/-- Canonical chosen-finite-products `CartesianMonoidalCategory` structure on `RealCat.{u} T`. -/
instance instCartesianMonoidalCategoryRealCat (T : TNorm) :
    CartesianMonoidalCategory (RealCat.{u} T) :=
  let tCone : LimitCone (Functor.empty.{0} (RealCat.{u} T)) :=
    { cone := asEmptyCone (realCatTerminal.{u} T)
      isLimit := IsTerminal.ofUniqueHom realCatToTerminal fun _ _ ↦ by ext _; rfl }
  let bCone (A B : RealCat.{u} T) : LimitCone (pair A B) :=
    { cone := BinaryFan.mk (realCatProdFst A B) (realCatProdSnd A B)
      isLimit := BinaryFan.IsLimit.mk _ (fun f g ↦ realCatProdLift f g)
        (fun _ _ ↦ by ext _; rfl) (fun _ _ ↦ by ext _; rfl)
        (fun _ _ _ hf hg ↦ by
          ext z
          exact Prod.ext (congrArg (fun k : _ ⟶ A ↦ k z) hf)
            (congrArg (fun k : _ ⟶ B ↦ k z) hg)) }
  CartesianMonoidalCategory.ofChosenFiniteProducts tCone bCone

@[simp, grind =] lemma realCat_tensorUnit_eq (T : TNorm) :
    (𝟙_ (RealCat.{u} T)) = realCatTerminal.{u} T := rfl

@[simp, grind =] lemma realCat_tensorObj_eq {T : TNorm} (A B : RealCat.{u} T) :
    A ⊗ B = realCatProd A B := rfl

/-- Any stable subconstruct `P` of `RealCat.{u} T` is closed under finite products
(empty and pairwise limits) in `RealCat.{u} T`. -/
lemma isClosedUnderLimitsOfShape_discrete_of_isStableSubconstruct {T : TNorm}
    {P : ObjectProperty (RealCat.{u} T)} (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) ∧
      P.IsClosedUnderLimitsOfShape (Discrete.{0} WalkingPair) := by
  have hS := isSuitableSubset_subconstructTwoPointSet hP
  have heq := eq_realCatSubconstruct_subconstructTwoPointSet hP
  have hClosed := hP.isClosedUnderIsomorphisms
  refine ⟨ObjectProperty.IsClosedUnderLimitsOfShape.mk' (fun X hX ↦ ?_),
      ObjectProperty.IsClosedUnderLimitsOfShape.mk' (fun X hX ↦ ?_)⟩
  · rcases hX with ⟨F, hF⟩
    have hUnit : P (realCatTerminal.{u} T) := by rw [heq]; exact fun _ _ ↦ hS.top_mem
    have hTerm : IsTerminal (realCatTerminal.{u} T) :=
      IsTerminal.ofUniqueHom realCatToTerminal fun _ _ ↦ by ext _; rfl
    have hiso : realCatTerminal.{u} T ≅ limit F :=
      (IsLimit.conePointUniqueUpToIso hTerm (limit.isLimit (Functor.empty (RealCat.{u} T)))).trans
        (HasLimit.isoOfNatIso (Functor.emptyExt _ _))
    exact hClosed.of_iso hiso hUnit
  · rcases hX with ⟨F, hF⟩
    let A := F.obj ⟨WalkingPair.left⟩
    let B := F.obj ⟨WalkingPair.right⟩
    have hA : P A := hF ⟨WalkingPair.left⟩
    have hB : P B := hF ⟨WalkingPair.right⟩
    have hProd : P (realCatProd A B) := by
      rw [heq] at hA hB ⊢
      exact fun p q ↦ hS.inf_mem (hA p.1 q.1) (hB p.2 q.2)
    have hIsoDiag : pair A B ≅ F :=
      NatIso.ofComponents (fun ⟨j⟩ ↦ by cases j <;> exact Iso.refl _) fun {u v} f ↦ by
        rcases u with ⟨u⟩; rcases v with ⟨v⟩; cases u <;> cases v
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _; simp [hf]
        · exact False.elim (by cases f; cases ‹_ = _›)
        · exact False.elim (by cases f; cases ‹_ = _›)
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _; simp [hf]
    have hiso : realCatProd A B ≅ limit F :=
      (IsLimit.conePointUniqueUpToIso (tensorProductIsBinaryProduct A B)
        (limit.isLimit (pair A B))).trans (HasLimit.isoOfNatIso hIsoDiag)
    exact hClosed.of_iso hiso hProd

/-- Every stable subconstruct `P` of `RealCat.{u} T` inherits a `CartesianMonoidalCategory`
structure whose terminal object and binary products agree strictly with `realCatTerminal` and
`realCatProd`. -/
@[instance_reducible]
noncomputable def cartesianMonoidalCategoryOfIsStableSubconstruct {T : TNorm}
    {P : ObjectProperty (RealCat.{u} T)} (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    CartesianMonoidalCategory P.FullSubcategory :=
  have := (isClosedUnderLimitsOfShape_discrete_of_isStableSubconstruct hP).1
  have := (isClosedUnderLimitsOfShape_discrete_of_isStableSubconstruct hP).2
  CartesianMonoidalCategory.fullSubcategory

/-- Canonical `CartesianMonoidalCategory` instance on `RealCatSub.{u} T S` for suitable `S`. -/
noncomputable instance instCartesianMonoidalCategoryRealCatSub (T : TNorm) (S : Set (I × I))
    [hS : Fact (IsSuitableSubset T S)] :
    CartesianMonoidalCategory (RealCatSub.{u} T S) :=
  cartesianMonoidalCategoryOfIsStableSubconstruct (isStableSubconstruct_realCatSubconstruct hS.out)

/-- Canonical `CartesianMonoidalCategory` instance on `(KCat.{u} T K).FullSubcategory` for a
complete subquantale `K`. -/
noncomputable instance instCartesianMonoidalCategoryKCat (T : TNorm) (K : Set I)
    [hK : Fact (IsCompleteSubquantale T K)] :
    CartesianMonoidalCategory (KCat.{u} T K).FullSubcategory := by
  have hP : IsStableSubconstruct (realCatForget.{u} T) (KCat.{u} T K) :=
    realCatSubconstruct_prod T K ▸
      isStableSubconstruct_realCatSubconstruct (isSuitableSubset_prod hK.out)
  exact cartesianMonoidalCategoryOfIsStableSubconstruct hP

section Lemma42

lemma isClosedUnderLimitsOfShape_of_reflective {C : Type*} [Category* C]
    {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] [Reflective P.ι]
    {J : Type*} [Category* J] [HasLimitsOfShape J C] :
    P.IsClosedUnderLimitsOfShape J := by
  have : HasLimitsOfShape J P.FullSubcategory := hasLimitsOfShape_of_reflective P.ι
  have : PreservesLimitsOfShape J P.ι :=
    (Adjunction.rightAdjoint_preservesLimits (reflectorAdjunction P.ι)).preservesLimitsOfShape
  exact P.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι J

/-- Finite product structure (`CartesianMonoidalCategory`) on a reflective isomorphism-closed full
subcategory of a cartesian monoidal category. -/
@[instance_reducible]
noncomputable def cartesianMonoidalCategoryOfReflective {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [Reflective P.ι] : CartesianMonoidalCategory P.FullSubcategory := by
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  have : P.IsClosedUnderLimitsOfShape (Discrete PEmpty) :=
    isClosedUnderLimitsOfShape_of_reflective
  have : P.IsClosedUnderLimitsOfShape (Discrete WalkingPair) :=
    isClosedUnderLimitsOfShape_of_reflective
  exact CartesianMonoidalCategory.fullSubcategory

/-- Any isomorphism-closed reflective and coreflective full subcategory of a cartesian closed
category is cartesian closed (`MonoidalClosed`), with internal homs given by the coreflection of
the ambient internal hom (Adámek–Herrlich–Strecker Proposition 27.9). -/
@[instance_reducible]
noncomputable def monoidalClosedOfReflectiveCoreflective {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] [MonoidalClosed C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [Reflective P.ι] [Coreflective P.ι] :
    let : CartesianMonoidalCategory P.FullSubcategory := cartesianMonoidalCategoryOfReflective P
    MonoidalClosed P.FullSubcategory := by
  let : CartesianMonoidalCategory P.FullSubcategory := cartesianMonoidalCategoryOfReflective P
  refine { closed := fun A ↦ ?_ }
  let R : P.FullSubcategory ⥤ P.FullSubcategory := P.ι ⋙ ihom A.obj ⋙ coreflector P.ι
  let eqv (Z Y : P.FullSubcategory) : (A ⊗ Z ⟶ Y) ≃ (Z ⟶ R.obj Y) :=
    (((ObjectProperty.fullyFaithfulι P).homEquiv (X := A ⊗ Z) (Y := Y)).trans
      ((ihom.adjunction A.obj).homEquiv Z.obj Y.obj)).trans
      (((coreflectorAdjunction P.ι).homEquiv Z ((ihom A.obj).obj Y.obj)))
  refine
    { rightAdj := R
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := eqv
          homEquiv_naturality_left_symm := fun {Z₁ Z₂ Y} f g ↦ by
            apply (ObjectProperty.fullyFaithfulι P).map_injective
            dsimp [eqv, R]
            rw [Functor.FullyFaithful.homEquiv_symm_apply]
            change P.ι.map (P.fullyFaithfulι.preimage _) = P.ι.map (A ◁ f ≫ _)
            rw [Functor.FullyFaithful.map_preimage, P.ι.map_comp,
              Functor.FullyFaithful.homEquiv_symm_apply]
            change ((ihom.adjunction A.obj).homEquiv Z₁.obj Y.obj).symm
                (((coreflectorAdjunction P.ι).homEquiv Z₁ ((ihom A.obj).obj Y.obj)).symm
                  (f ≫ g)) =
              P.ι.map (A ◁ f) ≫
                P.ι.map (P.fullyFaithfulι.preimage
                  (((ihom.adjunction A.obj).homEquiv Z₂.obj Y.obj).symm
                    (((coreflectorAdjunction P.ι).homEquiv Z₂
                      ((ihom A.obj).obj Y.obj)).symm g)))
            rw [Functor.FullyFaithful.map_preimage]
            exact (congrArg (((ihom.adjunction A.obj).homEquiv Z₁.obj Y.obj).symm)
              (Adjunction.homEquiv_naturality_left_symm (coreflectorAdjunction P.ι) f g)).trans
              (Adjunction.homEquiv_naturality_left_symm (ihom.adjunction A.obj) (P.ι.map f) _)
          homEquiv_naturality_right := fun {Z Y₁ Y₂} f g ↦ by
            dsimp [eqv, R]
            have hihom := Adjunction.homEquiv_naturality_right (ihom.adjunction A.obj)
              (P.ι.map f) (P.ι.map g)
            have hcoref := Adjunction.homEquiv_naturality_right (coreflectorAdjunction P.ι)
              (((ihom.adjunction A.obj).homEquiv Z.obj Y₁.obj) (P.ι.map f))
              ((ihom A.obj).map (P.ι.map g))
            change ((coreflectorAdjunction P.ι).homEquiv Z _)
                (((ihom.adjunction A.obj).homEquiv Z.obj Y₂.obj) (P.ι.map (f ≫ g))) =
              ((coreflectorAdjunction P.ι).homEquiv Z _)
                (((ihom.adjunction A.obj).homEquiv Z.obj Y₁.obj) (P.ι.map f)) ≫
                (coreflector P.ι).map ((ihom A.obj).map (P.ι.map g))
            rw [P.ι.map_comp]
            exact hihom ▸ hcoref } }

/-- Bundled cartesian closed structure (`CartesianMonoidalCategory` and `MonoidalClosed`) on an
isomorphism-closed reflective and coreflective full subcategory of a cartesian closed category. -/
noncomputable def cartesianClosedOfReflectiveCoreflective {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] [MonoidalClosed C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [Reflective P.ι] [Coreflective P.ι] :
    Σ' (_ : CartesianMonoidalCategory P.FullSubcategory), MonoidalClosed P.FullSubcategory :=
  ⟨cartesianMonoidalCategoryOfReflective P, monoidalClosedOfReflectiveCoreflective P⟩

end Lemma42

end CartesianProductsAndLemma42

section GodelResiduationAndPowerObjects

universe u v

/-- Gödel residuation operation $x \rightarrow y$ on $[0, 1]$ adjoint to $\wedge$, equal to
$1$ if $x \le y$ and $y$ if $x > y$. -/
noncomputable def godelResid (x y : I) : I := by
  classical exact if x ≤ y then 1 else y

lemma godelResid_def (x y : I) : godelResid x y = by classical exact if x ≤ y then 1 else y :=
  rfl

/-- Explicit piecewise formula for `godelResid`. -/
lemma godelResid_eq_ite (x y : I) [Decidable (x ≤ y)] :
    godelResid x y = if x ≤ y then 1 else y := by
  classical simp only [godelResid]; split_ifs <;> rfl

/-- Equivalence between `godelResid` and the Heyting implication `⇨` on `unitInterval`. -/
@[simp, grind =] lemma godelResid_eq_himp (x y : I) : godelResid x y = x ⇨ y := by
  classical
  dsimp [godelResid]
  split_ifs with hxy
  · exact (himp_eq_top_iff.mpr hxy).symm
  · refine (le_antisymm ?_ le_himp).symm
    rcases inf_le_iff.mp (himp_inf_le (a := x) (b := y)) with hle | hxy'
    · exact hle
    · exact False.elim (hxy hxy')

/-- Residuation adjunction $x \wedge y \le z \iff y \le x \rightarrow z$ for `godelResid`. -/
lemma inf_le_iff_le_godelResid (x y z : I) : x ⊓ y ≤ z ↔ y ≤ godelResid x z := by
  rw [godelResid_eq_himp, inf_comm, le_himp_iff]

/-- Right-side complete-lattice law:
$x \rightarrow \bigwedge_{i \in J} x_i = \bigwedge_{i \in J} (x \rightarrow x_i)$. -/
theorem godelResid_iInf {ι : Sort v} (x : I) (f : ι → I) :
    godelResid x (⨅ i, f i) = ⨅ i, godelResid x (f i) := by
  refine eq_of_forall_le_iff fun z ↦ ?_
  simp only [← inf_le_iff_le_godelResid, le_iInf_iff]

/-- Left-side complete-lattice law:
$(\bigvee_{i \in J} x_i) \rightarrow x = \bigwedge_{i \in J} (x_i \rightarrow x)$. -/
theorem iSup_godelResid {ι : Sort v} (f : ι → I) (x : I) :
    godelResid (⨆ i, f i) x = ⨅ i, godelResid (f i) x := by
  refine eq_of_forall_le_iff fun z ↦ ?_
  simp only [← inf_le_iff_le_godelResid, le_iInf_iff, iSup_inf_eq, iSup_le_iff]

/-- Closure of any complete subquantale $K$ under Gödel residuation from arbitrary elements
$x \in [0, 1]$ and $y \in K$. -/
lemma godelResid_mem_of_isCompleteSubquantale {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) (x : I) {y : I} (hy : y ∈ K) :
    godelResid x y ∈ K := by
  classical
  dsimp [godelResid]; split_ifs
  · exact hK.toCompleteSublattice.top_mem
  · exact hy

private lemma iInf_mem_of_isCompleteSubquantale {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) {ι : Sort v} {f : ι → I} (hf : ∀ i, f i ∈ K) :
    (⨅ i, f i) ∈ K := by
  rw [iInf]; exact hK.2.1 (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Power enrichment hom-value
$d_\Pi(f, g) = \bigwedge_{x, y \in X} (r(x, y) \rightarrow s(f(x), g(y)))$ on $[(X, r), (Y, s)]$. -/
noncomputable def powerHomVal {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) : I :=
  ⨅ (x : A.carrier) (y : A.carrier), godelResid (A.homVal x y) (B.homVal (f x) (g y))

lemma powerHomVal_def {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) :
    powerHomVal f g =
      ⨅ (x : A.carrier) (y : A.carrier), godelResid (A.homVal x y) (B.homVal (f x) (g y)) := rfl

lemma powerHomVal_le_godelResid {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B)
    (x y : A.carrier) :
    powerHomVal f g ≤ godelResid (A.homVal x y) (B.homVal (f x) (g y)) :=
  (iInf_le (fun u : A.carrier ↦
    ⨅ v : A.carrier, godelResid (A.homVal u v) (B.homVal (f u) (g v))) x).trans
    (iInf_le (fun v : A.carrier ↦ godelResid (A.homVal x v) (B.homVal (f x) (g v))) y)

lemma inf_powerHomVal_le {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) (x y : A.carrier) :
    A.homVal x y ⊓ powerHomVal f g ≤ B.homVal (f x) (g y) :=
  (inf_le_iff_le_godelResid _ _ _).mpr (powerHomVal_le_godelResid f g x y)

lemma powerHomVal_inf_le {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) (x y : A.carrier) :
    powerHomVal f g ⊓ A.homVal x y ≤ B.homVal (f x) (g y) := by
  rw [inf_comm]; exact inf_powerHomVal_le f g x y

@[simp, grind =] lemma powerHomVal_self {T : TNorm} {A B : RealCat.{u} T} (f : A ⟶ B) :
    powerHomVal f f = 1 :=
  le_antisymm le_one' (le_iInf fun x ↦ le_iInf fun y ↦
    ((inf_le_iff_le_godelResid _ _ _).mp (inf_le_left.trans (RealCat.hom_map_le f x y))))

/-- Comparison inequality $d_\Pi(f, g) \le d_\otimes(f, g)$ for all $[0, 1]$-functors
$f, g : (X, r) \longrightarrow (Y, s)$. -/
theorem powerHomVal_le_tensorHomVal {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) :
    powerHomVal f g ≤ tensorHomVal f g := by
  refine le_iInf fun x ↦ ?_
  have h := inf_powerHomVal_le f g x x
  rwa [A.refl, ← unitInterval_top_eq_one, top_inf_eq] at h

/-- For a complete subquantale $(K, T, 1)$ and $K$-categories $(X, r)$ and $(Y, s)$, every value
$d_\Pi(f, g)$ lies in $K$. -/
theorem powerHomVal_mem_of_isCompleteSubquantale {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) {A B : RealCat.{u} T} (hB : KCat.{u} T K B) (f g : A ⟶ B) :
    powerHomVal f g ∈ K :=
  iInf_mem_of_isCompleteSubquantale hK fun x ↦
    iInf_mem_of_isCompleteSubquantale hK fun y ↦
      godelResid_mem_of_isCompleteSubquantale hK (A.homVal x y) (hB (f x) (g y))

/-- Exponential object witness for $(A, B)$ in a full subcategory `P.FullSubcategory` of
`RealCat.{u} T`, consisting of a power object `pow` in `P` and evaluation morphism
`ev : A ⊗ pow ⟶ B` satisfying the universal adjunction property in `P.FullSubcategory`. -/
structure IsPowerObject {T : TNorm} (P : ObjectProperty (RealCat.{u} T))
    (A B pow : P.FullSubcategory) (ev : realCatProd A.obj pow.obj ⟶ B.obj) : Prop where
  /-- Universal factorization through `ev` for every `Z` satisfying `P`. -/
  univ : ∀ ⦃Z : P.FullSubcategory⦄ (f : realCatProd A.obj Z.obj ⟶ B.obj),
    ∃! g : Z.obj ⟶ pow.obj, realCatProdLift (realCatProdFst A.obj Z.obj)
      (realCatProdSnd A.obj Z.obj ≫ g) ≫ ev = f

/-- Discrete one-point $[0, 1]$-category $(\{\star\}, 1)$ satisfying any `KCat T K`. -/
def kCatPoint (T : TNorm) : RealCat.{u} T := realCatTerminal.{u} T

lemma kCat_kCatPoint {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K) :
    KCat.{u} T K (kCatPoint.{u} T) :=
  fun _ _ ↦ hK.toCompleteSublattice.top_mem

/-- Two-point $K$-category $(\mathbb{2}, a, b)$ on `TwoPoint.{u}`. -/
lemma kCat_twoPointRealCat {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    {a b : I} (ha : a ∈ K) (hb : b ∈ K) : KCat.{u} T K (twoPointRealCat.{u} T a b) := by
  intro ⟨x⟩ ⟨y⟩
  fin_cases x <;> fin_cases y
  · exact hK.toCompleteSublattice.top_mem
  · exact ha
  · exact hb
  · exact hK.toCompleteSublattice.top_mem

/-- Characterization of morphisms $A \otimes \mathbb{1} \longrightarrow B$ in `RealCat.{u} T` as
morphisms $A \longrightarrow B$. -/
def realCatProdTerminalEquivHom {T : TNorm} (A B : RealCat.{u} T) :
    (realCatProd A (realCatTerminal.{u} T) ⟶ B) ≃ (A ⟶ B) where
  toFun f := ⟨fun a ↦ f (a, PUnit.unit), fun x₁ x₂ ↦ by
    have hle := RealCat.hom_map_le f (x₁, PUnit.unit) (x₂, PUnit.unit)
    rwa [realCatProd_homVal, realCatTerminal_homVal, ← unitInterval_top_eq_one, inf_top_eq] at hle⟩
  invFun f := ⟨fun p ↦ f p.1, fun _ _ ↦ inf_le_left.trans (RealCat.hom_map_le f _ _)⟩
  left_inv f := RealCat.hom_ext fun p ↦ by cases p.2; rfl
  right_inv f := RealCat.hom_ext fun _ ↦ rfl

/-- Characterization of morphisms $A \otimes (\mathbb{2}, \alpha, \beta) \longrightarrow B$ in
`RealCat.{u} T` in terms of `powerHomVal`. -/
lemma twoPoint_prod_hom_iff_le_powerHomVal {T : TNorm} (A B : RealCat.{u} T)
    (f g : A ⟶ B) (α β : I) :
    (∀ (p q : A.carrier × TwoPoint.{u}),
      (realCatProd A (twoPointRealCat.{u} T α β)).homVal p q ≤
        B.homVal (if p.2.down = 0 then f p.1 else g p.1)
          (if q.2.down = 0 then f q.1 else g q.1)) ↔
      α ≤ powerHomVal f g ∧ β ≤ powerHomVal g f := by
  constructor
  · intro hmap
    refine ⟨le_iInf fun x ↦ le_iInf fun y ↦ (inf_le_iff_le_godelResid _ _ _).mp ?_,
        le_iInf fun x ↦ le_iInf fun y ↦ (inf_le_iff_le_godelResid _ _ _).mp ?_⟩
    · exact hmap (x, ⟨0⟩) (y, ⟨1⟩)
    · exact hmap (x, ⟨1⟩) (y, ⟨0⟩)
  · rintro ⟨hα, hβ⟩ ⟨x, ⟨i⟩⟩ ⟨y, ⟨j⟩⟩
    fin_cases i <;> fin_cases j
    · change A.homVal x y ⊓ 1 ≤ B.homVal (f x) (f y)
      exact inf_le_left.trans (RealCat.hom_map_le f x y)
    · change A.homVal x y ⊓ α ≤ B.homVal (f x) (g y)
      exact (inf_le_inf_left _ hα).trans (inf_powerHomVal_le f g x y)
    · change A.homVal x y ⊓ β ≤ B.homVal (g x) (f y)
      exact (inf_le_inf_left _ hβ).trans (inf_powerHomVal_le g f x y)
    · change A.homVal x y ⊓ 1 ≤ B.homVal (g x) (g y)
      exact inf_le_left.trans (RealCat.hom_map_le g x y)

/-- Clementino–Hofmann power-object characterization: if an exponential object `pow` of `A` and
`B` with evaluation `ev` exists in `KCat.{u} T K`, then `pow.obj.carrier` is canonically
bijective with `A ⟶ B` and its hom-values satisfy `pow.obj.homVal u v = powerHomVal (e u) (e v)`.
-/
theorem isPowerObject_carrier_equiv {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    {A B pow : (KCat.{u} T K).FullSubcategory}
    {ev : realCatProd A.obj pow.obj ⟶ B.obj}
    (hPow : IsPowerObject (KCat.{u} T K) A B pow ev) :
    ∃ e : pow.obj.carrier ≃ (A.obj ⟶ B.obj),
      (∀ u : pow.obj.carrier, e u =
        ⟨fun a ↦ ev (a, u), fun a₁ a₂ ↦ by
          have h := RealCat.hom_map_le ev (a₁, u) (a₂, u)
          rwa [realCatProd_homVal, pow.obj.refl, ← unitInterval_top_eq_one, inf_top_eq] at h⟩) ∧
      (∀ u v : pow.obj.carrier, pow.obj.homVal u v = powerHomVal (e u) (e v)) := by
  let evalAt (u : pow.obj.carrier) : A.obj ⟶ B.obj :=
    ⟨fun a ↦ ev (a, u), fun a₁ a₂ ↦ by
      have h := RealCat.hom_map_le ev (a₁, u) (a₂, u)
      rwa [realCatProd_homVal, pow.obj.refl, ← unitInterval_top_eq_one, inf_top_eq] at h⟩
  let ptObj : (KCat.{u} T K).FullSubcategory := ⟨kCatPoint.{u} T, kCat_kCatPoint hK⟩
  let toPow (f : A.obj ⟶ B.obj) : ptObj.obj ⟶ pow.obj :=
    (hPow.univ (Z := ptObj) ((realCatProdTerminalEquivHom A.obj B.obj).symm f)).choose
  have htoPow (f : A.obj ⟶ B.obj) :
      realCatProdLift (realCatProdFst A.obj ptObj.obj)
        (realCatProdSnd A.obj ptObj.obj ≫ toPow f) ≫ ev =
        (realCatProdTerminalEquivHom A.obj B.obj).symm f :=
    (hPow.univ (Z := ptObj) ((realCatProdTerminalEquivHom A.obj B.obj).symm f)).choose_spec.1
  let invFn (f : A.obj ⟶ B.obj) : pow.obj.carrier := toPow f PUnit.unit
  have hleft (u : pow.obj.carrier) : invFn (evalAt u) = u := by
    let constU : ptObj.obj ⟶ pow.obj := ⟨fun _ ↦ u, fun _ _ ↦ le_one'.trans (pow.obj.refl u).ge⟩
    have hconst : realCatProdLift (realCatProdFst A.obj ptObj.obj)
        (realCatProdSnd A.obj ptObj.obj ≫ constU) ≫ ev =
        (realCatProdTerminalEquivHom A.obj B.obj).symm (evalAt u) :=
      RealCat.hom_ext fun _ ↦ rfl
    have huniq := (hPow.univ (Z := ptObj)
      ((realCatProdTerminalEquivHom A.obj B.obj).symm (evalAt u))).choose_spec.2 constU hconst
    exact congrArg (fun k : ptObj.obj ⟶ pow.obj ↦ k PUnit.unit) huniq.symm
  have hright (f : A.obj ⟶ B.obj) : evalAt (invFn f) = f := by
    apply RealCat.hom_ext; intro a
    exact congrArg (fun k : realCatProd A.obj ptObj.obj ⟶ B.obj ↦ k (a, PUnit.unit)) (htoPow f)
  let e : pow.obj.carrier ≃ (A.obj ⟶ B.obj) := ⟨evalAt, invFn, hleft, hright⟩
  refine ⟨e, fun _ ↦ rfl, fun u v ↦ ?_⟩
  have hle₁ : pow.obj.homVal u v ≤ powerHomVal (e u) (e v) := by
    refine le_iInf fun x ↦ le_iInf fun y ↦ (inf_le_iff_le_godelResid _ _ _).mp ?_
    exact RealCat.hom_map_le ev (x, u) (y, v)
  have hpowMem : powerHomVal (e u) (e v) ∈ K :=
    powerHomVal_mem_of_isCompleteSubquantale hK B.property (e u) (e v)
  have hpowMem' : powerHomVal (e v) (e u) ∈ K :=
    powerHomVal_mem_of_isCompleteSubquantale hK B.property (e v) (e u)
  let twoObj : (KCat.{u} T K).FullSubcategory :=
    ⟨twoPointRealCat.{u} T (powerHomVal (e u) (e v)) (powerHomVal (e v) (e u)),
      kCat_twoPointRealCat hK hpowMem hpowMem'⟩
  let f2 : realCatProd A.obj twoObj.obj ⟶ B.obj :=
    ⟨fun p ↦ if p.2.down = 0 then e u p.1 else e v p.1,
      (twoPoint_prod_hom_iff_le_powerHomVal A.obj B.obj (e u) (e v)
        (powerHomVal (e u) (e v)) (powerHomVal (e v) (e u))).mpr ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨g2, hg2, _⟩ := hPow.univ (Z := twoObj) f2
  have hg2_0 : g2 ⟨0⟩ = u := by
    rw [← hleft u, ← hleft (g2 ⟨0⟩)]
    congr 1; apply RealCat.hom_ext; intro a
    have h := congrArg (fun k : realCatProd A.obj twoObj.obj ⟶ B.obj ↦ k (a, ⟨0⟩)) hg2
    exact h.trans (by dsimp [f2]; rfl)
  have hg2_1 : g2 ⟨1⟩ = v := by
    rw [← hleft v, ← hleft (g2 ⟨1⟩)]
    congr 1; apply RealCat.hom_ext; intro a
    have h := congrArg (fun k : realCatProd A.obj twoObj.obj ⟶ B.obj ↦ k (a, ⟨1⟩)) hg2
    exact h.trans (by dsimp [f2]; rfl)
  have hle₂ : powerHomVal (e u) (e v) ≤ pow.obj.homVal u v := by
    have h := RealCat.hom_map_le g2 ⟨0⟩ ⟨1⟩
    rwa [hg2_0, hg2_1] at h
  exact le_antisymm hle₁ hle₂

/-- Power-object characterization bundled inside `RealCat.{u} T` ($K = [0, 1]$). -/
theorem isPowerObject_realCat_homVal_eq {T : TNorm} {A B pow : RealCat.{u} T}
    {ev : realCatProd A pow ⟶ B}
    (hPow : IsPowerObject (⊤ : ObjectProperty (RealCat.{u} T)) ⟨A, trivial⟩ ⟨B, trivial⟩
      ⟨pow, trivial⟩ ev) :
    ∃ e : pow.carrier ≃ (A ⟶ B),
      (∀ u : pow.carrier, e u =
        ⟨fun a ↦ ev (a, u), fun a₁ a₂ ↦ by
          have h := RealCat.hom_map_le ev (a₁, u) (a₂, u)
          rwa [realCatProd_homVal, pow.refl, ← unitInterval_top_eq_one, inf_top_eq] at h⟩) ∧
      (∀ u v : pow.carrier, pow.homVal u v = powerHomVal (e u) (e v)) := by
  have hK : IsCompleteSubquantale T (Set.univ : Set I) :=
    ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
  have hPowK : IsPowerObject (KCat.{u} T Set.univ) ⟨A, fun _ _ ↦ trivial⟩ ⟨B, fun _ _ ↦ trivial⟩
      ⟨pow, fun _ _ ↦ trivial⟩ ev :=
    ⟨fun {Z} f ↦ hPow.univ (Z := ⟨Z.obj, trivial⟩) f⟩
  exact isPowerObject_carrier_equiv hK hPowK

end GodelResiduationAndPowerObjects

section ExponentiabilityAndTheorem46

universe u

/-- Clementino–Hofmann exponentiability condition for $(X, r) \in K\text{-}\mathbf{Cat}$:
$(u \mathbin{\&} v) \wedge r(x, y) \le \bigvee_{z \in X} (u \wedge r(x, z)) \mathbin{\&}
(v \wedge r(z, y))$ for all $u, v \in K$ and $x, y \in X$. -/
def IsExponentiableCondition {T : TNorm} (K : Set I) (A : RealCat.{u} T) : Prop :=
  ∀ ⦃u v : I⦄, u ∈ K → v ∈ K → ∀ x y : A.carrier,
    T u v ⊓ A.homVal x y ≤ ⨆ z : A.carrier, T (u ⊓ A.homVal x z) (v ⊓ A.homVal z y)

lemma isExponentiableCondition_def {T : TNorm} (K : Set I) (A : RealCat.{u} T) :
    IsExponentiableCondition K A =
      (∀ ⦃u v : I⦄, u ∈ K → v ∈ K → ∀ x y : A.carrier,
        T u v ⊓ A.homVal x y ≤ ⨆ z : A.carrier, T (u ⊓ A.homVal x z) (v ⊓ A.homVal z y)) :=
  rfl

@[simp, grind =] lemma isExponentiableCondition_iff {T : TNorm} {K : Set I} {A : RealCat.{u} T} :
    IsExponentiableCondition K A ↔
      ∀ ⦃u v : I⦄, u ∈ K → v ∈ K → ∀ x y : A.carrier,
        T u v ⊓ A.homVal x y ≤ ⨆ z : A.carrier, T (u ⊓ A.homVal x z) (v ⊓ A.homVal z y) :=
  Iff.rfl

/-- Transitivity of `powerHomVal` directly from `IsExponentiableCondition K A`. -/
theorem powerHomVal_trans_of_isExponentiableCondition {T : TNorm}
    {K : Set I} (hK : IsCompleteSubquantale T K)
    {A B : RealCat.{u} T} (hB : KCat.{u} T K B)
    (hExp : IsExponentiableCondition K A) (f g h : A ⟶ B) :
    T (powerHomVal g h) (powerHomVal f g) ≤ powerHomVal f h := by
  refine le_iInf fun x ↦ le_iInf fun y ↦ (inf_le_iff_le_godelResid _ _ _).mp ?_
  rw [inf_comm, T.comm (powerHomVal g h) (powerHomVal f g)]
  have hu : powerHomVal f g ∈ K := powerHomVal_mem_of_isCompleteSubquantale hK hB f g
  have hv : powerHomVal g h ∈ K := powerHomVal_mem_of_isCompleteSubquantale hK hB g h
  refine (hExp hu hv x y).trans (iSup_le fun z ↦ ?_)
  rw [T.comm]
  exact (T.mono (powerHomVal_inf_le g h z y) (powerHomVal_inf_le f g x z)).trans
    (B.trans (f x) (g z) (h y))

/-- Power $[0, 1]$-category $([(X, r), (Y, s)], d_\Pi)$ when `A` satisfies
`IsExponentiableCondition K A` and $B \in K\text{-}\mathbf{Cat}$. -/
noncomputable def powerRealCat {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (A B : RealCat.{u} T) (hB : KCat.{u} T K B) (hExp : IsExponentiableCondition K A) :
    RealCat.{u} T where
  carrier := A ⟶ B
  homVal := powerHomVal
  refl' f := powerHomVal_self f
  trans' f g h := powerHomVal_trans_of_isExponentiableCondition hK hB hExp f g h

lemma kCat_powerRealCat {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (A B : RealCat.{u} T) (hB : KCat.{u} T K B) (hExp : IsExponentiableCondition K A) :
    KCat.{u} T K (powerRealCat hK A B hB hExp) :=
  fun f g ↦ powerHomVal_mem_of_isCompleteSubquantale hK hB f g

/-- Evaluation morphism $A \times ([(A, r), (B, s)], d_\Pi) \longrightarrow B$. -/
noncomputable def powerRealCatEv {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (A B : RealCat.{u} T) (hB : KCat.{u} T K B) (hExp : IsExponentiableCondition K A) :
    realCatProd A (powerRealCat hK A B hB hExp) ⟶ B where
  toFun (p : A.carrier × (A ⟶ B)) := p.2 p.1
  map_le' (p q : A.carrier × (A ⟶ B)) := inf_powerHomVal_le (A := A) (B := B) p.2 q.2 p.1 q.1

/-- Exponential transposition $Z \longrightarrow ([(A, r), (B, s)], d_\Pi)$ of
$f : A \times Z \longrightarrow B$. -/
noncomputable def powerRealCatCurry {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    {A B Z : RealCat.{u} T} (hB : KCat.{u} T K B) (hExp : IsExponentiableCondition K A)
    (f : realCatProd A Z ⟶ B) :
    Z ⟶ powerRealCat hK A B hB hExp where
  toFun z := ⟨fun a ↦ f (a, z), fun a₁ a₂ ↦ by
    have h := RealCat.hom_map_le f (a₁, z) (a₂, z)
    rwa [realCatProd_homVal, Z.refl, ← unitInterval_top_eq_one, inf_top_eq] at h⟩
  map_le' z₁ z₂ := le_iInf fun a₁ ↦ le_iInf fun a₂ ↦ (inf_le_iff_le_godelResid _ _ _).mp <| by
    exact RealCat.hom_map_le f (a₁, z₁) (a₂, z₂)

/-- Right adjoint functor $A \Rightarrow -$ on `(KCat.{u} T K).FullSubcategory` for an
exponentiable object `A`. -/
noncomputable def kCatPowerFunctor {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (A : (KCat.{u} T K).FullSubcategory) (hExp : IsExponentiableCondition K A.obj) :
    (KCat.{u} T K).FullSubcategory ⥤ (KCat.{u} T K).FullSubcategory where
  obj B :=
    ⟨powerRealCat hK A.obj B.obj B.property hExp,
      kCat_powerRealCat hK A.obj B.obj B.property hExp⟩
  map {B₁ B₂} h := ObjectProperty.homMk
    ⟨fun (g : A.obj ⟶ B₁.obj) ↦ g ≫ h.hom,
      fun (g₁ g₂ : A.obj ⟶ B₁.obj) ↦ le_iInf fun x ↦ le_iInf fun y ↦
        (inf_le_iff_le_godelResid _ _ _).mp
          ((inf_powerHomVal_le (A := A.obj) (B := B₁.obj) g₁ g₂ x y).trans
            (RealCat.hom_map_le h.hom (g₁ x) (g₂ y)))⟩

/-- Explicit isomorphism `(X ⊗ Y).obj ≅ realCatProd X.obj Y.obj` in `(KCat.{u} T K).FullSubcategory`
respecting the canonical cartesian projections. -/
noncomputable def kCatProdIso {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (X Y : (KCat.{u} T K).FullSubcategory) :
    have : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
    (X ⊗ Y).obj ≅ realCatProd X.obj Y.obj :=
  let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
  let hProdMem : KCat.{u} T K (realCatProd X.obj Y.obj) := by
    intro p q
    rcases min_choice (X.obj.homVal p.1 q.1) (Y.obj.homVal p.2 q.2) with hmin | hmin <;>
      { change min (X.obj.homVal p.1 q.1) (Y.obj.homVal p.2 q.2) ∈ K; rw [hmin]
        first | exact X.property p.1 q.1 | exact Y.property p.2 q.2 }
  let P : (KCat.{u} T K).FullSubcategory := ⟨realCatProd X.obj Y.obj, hProdMem⟩
  let fstP : P ⟶ X := ObjectProperty.homMk (realCatProdFst X.obj Y.obj)
  let sndP : P ⟶ Y := ObjectProperty.homMk (realCatProdSnd X.obj Y.obj)
  let liftXY : X ⊗ Y ⟶ P := ObjectProperty.homMk
    (realCatProdLift (CartesianMonoidalCategory.fst X Y).hom
      (CartesianMonoidalCategory.snd X Y).hom)
  { hom := liftXY.hom
    inv := (CartesianMonoidalCategory.lift fstP sndP).hom
    hom_inv_id := by
      have h : liftXY ≫ CartesianMonoidalCategory.lift fstP sndP = 𝟙 (X ⊗ Y) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply (KCat.{u} T K).hom_ext; dsimp [liftXY, fstP]; ext p; rfl
        · apply (KCat.{u} T K).hom_ext; dsimp [liftXY, sndP]; ext p; rfl
      exact congrArg (fun k : X ⊗ Y ⟶ X ⊗ Y ↦ k.hom) h
    inv_hom_id := RealCat.hom_ext fun p ↦ Prod.ext
      (congrArg (fun k : P ⟶ X ↦ k.hom p) (CartesianMonoidalCategory.lift_fst fstP sndP))
      (congrArg (fun k : P ⟶ Y ↦ k.hom p) (CartesianMonoidalCategory.lift_snd fstP sndP)) }

lemma kCatProdIso_hom_fst {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (X Y : (KCat.{u} T K).FullSubcategory) :
    let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
    (kCatProdIso hK X Y).hom ≫ realCatProdFst X.obj Y.obj =
      (CartesianMonoidalCategory.fst X Y).hom :=
  RealCat.hom_ext fun _ ↦ rfl

lemma kCatProdIso_hom_snd {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (X Y : (KCat.{u} T K).FullSubcategory) :
    let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
    (kCatProdIso hK X Y).hom ≫ realCatProdSnd X.obj Y.obj =
      (CartesianMonoidalCategory.snd X Y).hom :=
  RealCat.hom_ext fun _ ↦ rfl

lemma kCatProdIso_naturality_right {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (A : (KCat.{u} T K).FullSubcategory) {Z₁ Z₂ : (KCat.{u} T K).FullSubcategory} (f : Z₁ ⟶ Z₂) :
    let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
    (A ◁ f).hom ≫ (kCatProdIso hK A Z₂).hom =
      (kCatProdIso hK A Z₁).hom ≫
        realCatProdLift (realCatProdFst A.obj Z₁.obj)
          (realCatProdSnd A.obj Z₁.obj ≫ f.hom) := by
  let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
  apply RealCat.hom_ext; intro p
  exact Prod.ext
    (congrArg (fun k : A ⊗ Z₁ ⟶ A ↦ k.hom p) (CartesianMonoidalCategory.whiskerLeft_fst A f))
    (congrArg (fun k : A ⊗ Z₁ ⟶ Z₂ ↦ k.hom p) (CartesianMonoidalCategory.whiskerLeft_snd A f))

/-- Given `IsExponentiableCondition K A.obj`, the functor `tensorLeft A` in
`(KCat.{u} T K).FullSubcategory` admits a right adjoint (`Closed A`). -/
@[instance_reducible]
noncomputable def kCatClosedOfIsExponentiableCondition {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K)
    (A : (KCat.{u} T K).FullSubcategory) (hExp : IsExponentiableCondition K A.obj) :
    let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
    Closed A := by
  let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
  refine
    { rightAdj := kCatPowerFunctor hK A hExp
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Z Y ↦
            { toFun := fun f ↦
                ObjectProperty.homMk
                  (powerRealCatCurry hK Y.property hExp ((kCatProdIso hK A Z).inv ≫ f.hom))
              invFun := fun g ↦
                ObjectProperty.homMk
                  ((kCatProdIso hK A Z).hom ≫
                    realCatProdLift (realCatProdFst A.obj Z.obj)
                      (realCatProdSnd A.obj Z.obj ≫ g.hom) ≫
                    powerRealCatEv hK A.obj Y.obj Y.property hExp)
              left_inv := fun f ↦ by
                apply (KCat.{u} T K).hom_ext
                change ((kCatProdIso hK A Z).hom ≫
                    realCatProdLift (realCatProdFst A.obj Z.obj)
                      (realCatProdSnd A.obj Z.obj ≫
                        powerRealCatCurry hK Y.property hExp ((kCatProdIso hK A Z).inv ≫ f.hom)) ≫
                    powerRealCatEv hK A.obj Y.obj Y.property hExp) = f.hom
                have heq : realCatProdLift (realCatProdFst A.obj Z.obj)
                    (realCatProdSnd A.obj Z.obj ≫
                      powerRealCatCurry hK Y.property hExp ((kCatProdIso hK A Z).inv ≫ f.hom)) ≫
                    powerRealCatEv hK A.obj Y.obj Y.property hExp =
                    (kCatProdIso hK A Z).inv ≫ f.hom := RealCat.hom_ext fun _ ↦ rfl
                rw [heq, ← Category.assoc, (kCatProdIso hK A Z).hom_inv_id, Category.id_comp]
              right_inv := fun g ↦ by
                apply (KCat.{u} T K).hom_ext
                change powerRealCatCurry hK Y.property hExp
                    ((kCatProdIso hK A Z).inv ≫ (kCatProdIso hK A Z).hom ≫
                      realCatProdLift (realCatProdFst A.obj Z.obj)
                        (realCatProdSnd A.obj Z.obj ≫ g.hom) ≫
                      powerRealCatEv hK A.obj Y.obj Y.property hExp) = g.hom
                rw [← Category.assoc, (kCatProdIso hK A Z).inv_hom_id, Category.id_comp]
                apply RealCat.hom_ext; intro z
                have heq : ∀ x y : A.obj ⟶ Y.obj,
                    (∀ a : A.obj.carrier, x a = y a) → x = y := fun _ _ h ↦ RealCat.hom_ext h
                exact heq _ _ fun _ ↦ rfl }
          homEquiv_naturality_left_symm := fun {Z₁ Z₂ Y} f g ↦ by
            apply (KCat.{u} T K).hom_ext
            let g' : Z₂.obj ⟶ powerRealCat hK A.obj Y.obj Y.property hExp := g.hom
            have hnat := kCatProdIso_naturality_right hK A f
            dsimp
            rw [← Category.assoc, ← Category.assoc, hnat]
            simp only [Category.assoc]
            apply CategoryTheory.whisker_eq
            exact RealCat.hom_ext fun _ ↦ rfl
          homEquiv_naturality_right := fun {Z Y₁ Y₂} f g ↦ by
            apply (KCat.{u} T K).hom_ext
            apply RealCat.hom_ext; intro z
            have heq : ∀ x y : A.obj ⟶ Y₂.obj,
                (∀ a : A.obj.carrier, x a = y a) → x = y := fun _ _ h ↦ RealCat.hom_ext h
            exact heq _ _ fun _ ↦ rfl } }

/-- From a `Closed A` witness in `(KCat.{u} T K).FullSubcategory`, extract an `IsPowerObject`
witness for any `B : (KCat.{u} T K).FullSubcategory`. -/
lemma exists_isPowerObject_of_kCatClosed {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) (A B : (KCat.{u} T K).FullSubcategory)
    (hClosed : let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩; Closed A) :
    ∃ (pow : (KCat.{u} T K).FullSubcategory) (ev : realCatProd A.obj pow.obj ⟶ B.obj),
      IsPowerObject (KCat.{u} T K) A B pow ev := by
  let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
  let : Closed A := hClosed
  let adj := ihom.adjunction A
  let pow : (KCat.{u} T K).FullSubcategory := (ihom A).obj B
  let ev : realCatProd A.obj pow.obj ⟶ B.obj :=
    (kCatProdIso hK A pow).inv ≫ (adj.counit.app B).hom
  refine ⟨pow, ev, ⟨fun {Z} f ↦ ?_⟩⟩
  let fAZ : A ⊗ Z ⟶ B := ObjectProperty.homMk ((kCatProdIso hK A Z).hom ≫ f)
  let g0 : Z ⟶ pow := adj.homEquiv Z B fAZ
  have hfac0 : (A ◁ g0) ≫ adj.counit.app B = fAZ := by
    simpa [g0] using (adj.homEquiv_counit (X := Z) (Y := B) (g := g0)).symm.trans
      ((adj.homEquiv Z B).left_inv fAZ)
  have hlift_eq (g : Z.obj ⟶ pow.obj) :
      realCatProdLift (realCatProdFst A.obj Z.obj) (realCatProdSnd A.obj Z.obj ≫ g) =
        (kCatProdIso hK A Z).inv ≫ (A ◁ (ObjectProperty.homMk g : Z ⟶ pow)).hom ≫
          (kCatProdIso hK A pow).hom := by
    rw [kCatProdIso_naturality_right hK A (ObjectProperty.homMk g : Z ⟶ pow),
      ← Category.assoc, (kCatProdIso hK A Z).inv_hom_id, Category.id_comp]
    rfl
  refine ⟨g0.hom, ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [hlift_eq g0.hom]
    have hfac0' := congrArg (fun k : A ⊗ Z ⟶ B ↦ k.hom) hfac0
    dsimp [ev, fAZ] at hfac0' ⊢
    simp only [Category.assoc]
    rw [← Category.assoc (kCatProdIso hK A pow).hom, (kCatProdIso hK A pow).hom_inv_id,
      Category.id_comp]
    change (kCatProdIso hK A Z).inv ≫ ((A ◁ g0).hom ≫ (adj.counit.app B).hom) = f
    rw [hfac0', ← Category.assoc, (kCatProdIso hK A Z).inv_hom_id, Category.id_comp]
  · dsimp only at hg
    have hg' : ((A ◁ (ObjectProperty.homMk g : Z ⟶ pow)) ≫ adj.counit.app B) = fAZ := by
      apply (KCat.{u} T K).hom_ext
      have h1 := congrArg ((kCatProdIso hK A Z).hom ≫ ·) hg
      rw [hlift_eq g] at h1
      dsimp [ev, fAZ] at h1 ⊢
      simp only [Category.assoc] at h1
      rw [← Category.assoc (kCatProdIso hK A pow).hom, (kCatProdIso hK A pow).hom_inv_id,
        Category.id_comp, ← Category.assoc, (kCatProdIso hK A Z).hom_inv_id,
        Category.id_comp] at h1
      exact h1
    have hg_eq : (ObjectProperty.homMk g : Z ⟶ pow) = g0 := by
      apply (adj.homEquiv Z B).symm.injective
      change (adj.homEquiv Z B).symm (ObjectProperty.homMk g) =
        (adj.homEquiv Z B).symm ((adj.homEquiv Z B) fAZ)
      rw [Equiv.symm_apply_apply]
      exact (adj.homEquiv_counit (X := Z) (Y := B) (g := ObjectProperty.homMk g)).trans hg'
    exact congrArg (fun k : Z ⟶ pow ↦ k.hom) hg_eq

/-- Auxiliary three-layer carrier $X \sqcup X \sqcup X$ used to characterize exponentiable
objects for any continuous t-norm $T$ and complete subquantale $K$ (Clementino–Hofmann). -/
private inductive ExpTestCarrier (α : Type u) : Type u
  | left : α → ExpTestCarrier α
  | mid : α → ExpTestCarrier α
  | right : α → ExpTestCarrier α

private noncomputable def expTestHomVal {T : TNorm} (A : RealCat.{u} T) (u v : I) :
    ExpTestCarrier A.carrier → ExpTestCarrier A.carrier → I
  | .left x, .left y => A.homVal x y
  | .left x, .mid z => u ⊓ A.homVal x z
  | .left x, .right y => ⨆ z : A.carrier, T (u ⊓ A.homVal x z) (v ⊓ A.homVal z y)
  | .mid _, .left _ => 0
  | .mid z₁, .mid z₂ => A.homVal z₁ z₂
  | .mid z, .right y => v ⊓ A.homVal z y
  | .right _, .left _ => 0
  | .right _, .mid _ => 0
  | .right x, .right y => A.homVal x y

private noncomputable def expTestRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    (A : RealCat.{u} T) (u v : I) : RealCat.{u} T where
  carrier := ExpTestCarrier A.carrier
  homVal := expTestHomVal A u v
  refl' p := by cases p <;> simp [expTestHomVal]
  trans' p q r := by
    cases p <;> cases q <;> cases r <;> dsimp [expTestHomVal]
    · exact A.trans _ _ _
    · refine le_inf ((T.le_left _ _).trans inf_le_left) ?_
      exact (T.mono inf_le_right le_rfl).trans (A.trans _ _ _)
    · rw [hT.iSup_mul]
      refine iSup_le fun z ↦ le_iSup_of_le z ?_
      calc
        T (T (u ⊓ A.homVal _ z) (v ⊓ A.homVal z _)) (A.homVal _ _)
          = T (T (u ⊓ A.homVal _ z) (A.homVal _ _)) (v ⊓ A.homVal z _) := by
              rw [T.assoc, T.comm (v ⊓ A.homVal z _), ← T.assoc]
        _ ≤ T (u ⊓ A.homVal _ z) (v ⊓ A.homVal z _) :=
              T.mono (le_inf ((T.le_left _ _).trans inf_le_left)
                ((T.mono inf_le_right le_rfl).trans (A.trans _ _ _))) le_rfl
    · exact (T.zero_left _).trans_le nonneg'
    · refine le_inf ((T.le_right _ _).trans inf_le_left) ?_
      exact (T.mono le_rfl inf_le_right).trans (A.trans _ _ _)
    · rw [T.comm]
      exact le_iSup (fun z : A.carrier ↦ T (u ⊓ A.homVal _ z) (v ⊓ A.homVal z _)) _
    · exact (T.zero_left _).trans_le nonneg'
    · exact (T.zero_left _).trans_le nonneg'
    · rw [hT.mul_iSup]
      refine iSup_le fun z ↦ le_iSup_of_le z ?_
      calc
        T (A.homVal _ _) (T (u ⊓ A.homVal _ z) (v ⊓ A.homVal z _))
          = T (u ⊓ A.homVal _ z) (T (A.homVal _ _) (v ⊓ A.homVal z _)) := by
              rw [← T.assoc, T.comm (A.homVal _ _), T.assoc]
        _ ≤ T (u ⊓ A.homVal _ z) (v ⊓ A.homVal z _) :=
              T.mono le_rfl (le_inf ((T.le_right _ _).trans inf_le_left)
                ((T.mono le_rfl inf_le_right).trans (A.trans _ _ _)))
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_left _).trans_le nonneg'
    · exact A.trans _ _ _
    · refine le_inf ((T.le_left _ _).trans inf_le_left) ?_
      exact (T.mono inf_le_right le_rfl).trans (A.trans _ _ _)
    · exact (T.zero_left _).trans_le nonneg'
    · exact (T.zero_left _).trans_le nonneg'
    · refine le_inf ((T.le_right _ _).trans inf_le_left) ?_
      exact (T.mono le_rfl inf_le_right).trans (A.trans _ _ _)
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_right _).trans_le nonneg'
    · exact (T.zero_left _).trans_le nonneg'
    · exact (T.zero_left _).trans_le nonneg'
    · exact A.trans _ _ _

/-- Necessity of `IsExponentiableCondition` for `Closed A` in `(KCat.{u} T K).FullSubcategory`
for a continuous t-norm $T$ and complete subquantale $K$ (Clementino–Hofmann). -/
theorem isExponentiableCondition_of_kCatClosed {T : TNorm} (hT : IsContinuousTNorm T) {K : Set I}
    (hK : IsCompleteSubquantale T K) (A : (KCat.{u} T K).FullSubcategory)
    (hClosed : let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩; Closed A) :
    IsExponentiableCondition K A.obj := by
  intro u v hu hv x y
  have hinfMem (a b : I) (ha : a ∈ K) (hb : b ∈ K) : a ⊓ b ∈ K := by
    rcases min_choice a b with hm | hm <;>
      { rw [show a ⊓ b = min a b from rfl, hm]; first | exact ha | exact hb }
  have hBK : KCat.{u} T K (expTestRealCat hT A.obj u v) := by
    intro p q; cases p <;> cases q <;> dsimp [expTestRealCat, expTestHomVal]
    · exact A.property _ _
    · exact hinfMem _ _ hu (A.property _ _)
    · exact hK.1 (by
        rintro _ ⟨z, rfl⟩
        exact hK.2.2 (hinfMem _ _ hu (A.property _ z)) (hinfMem _ _ hv (A.property z _)))
    · exact hK.toCompleteSublattice.bot_mem
    · exact A.property _ _
    · exact hinfMem _ _ hv (A.property _ _)
    · exact hK.toCompleteSublattice.bot_mem
    · exact hK.toCompleteSublattice.bot_mem
    · exact A.property _ _
  let B : (KCat.{u} T K).FullSubcategory := ⟨expTestRealCat hT A.obj u v, hBK⟩
  obtain ⟨pow, ev, hPow⟩ := exists_isPowerObject_of_kCatClosed hK A B hClosed
  obtain ⟨e, _, heHom⟩ := isPowerObject_carrier_equiv hK hPow
  let f : A.obj ⟶ B.obj := ⟨ExpTestCarrier.left, fun _ _ ↦ le_rfl⟩
  let g : A.obj ⟶ B.obj := ⟨ExpTestCarrier.mid, fun _ _ ↦ le_rfl⟩
  let h : A.obj ⟶ B.obj := ⟨ExpTestCarrier.right, fun _ _ ↦ le_rfl⟩
  have hfg : u ≤ powerHomVal f g :=
    le_iInf fun z₁ ↦ le_iInf fun z₂ ↦ (inf_le_iff_le_godelResid _ _ _).mp <| by
      change A.obj.homVal z₁ z₂ ⊓ u ≤ u ⊓ A.obj.homVal z₁ z₂
      rw [inf_comm]
  have hgh : v ≤ powerHomVal g h :=
    le_iInf fun z₁ ↦ le_iInf fun z₂ ↦ (inf_le_iff_le_godelResid _ _ _).mp <| by
      change A.obj.homVal z₁ z₂ ⊓ v ≤ v ⊓ A.obj.homVal z₁ z₂
      rw [inf_comm]
  have htrans : T (powerHomVal g h) (powerHomVal f g) ≤ powerHomVal f h := by
    have htr := pow.obj.trans (e.symm f) (e.symm g) (e.symm h)
    rwa [heHom, heHom, heHom, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at htr
  have huv_le : T u v ≤ powerHomVal f h := by
    rw [T.comm u v]
    exact (T.mono hgh hfg).trans htrans
  have hfh_xy : A.obj.homVal x y ⊓ powerHomVal f h ≤
      ⨆ z : A.obj.carrier, T (u ⊓ A.obj.homVal x z) (v ⊓ A.obj.homVal z y) :=
    inf_powerHomVal_le f h x y
  rw [inf_comm]
  exact (inf_le_inf_left _ huv_le).trans hfh_xy

/-- Clementino–Hofmann exponentiability criterion: for a continuous t-norm $T$, a complete
subquantale $(K, T, 1)$ of $([0, 1], T, 1)$, and a $K$-category $A = (X, r)$, the product functor
$A \times - : K\text{-}\mathbf{Cat} \longrightarrow K\text{-}\mathbf{Cat}$ admits a right adjoint
if and only if `IsExponentiableCondition K A.obj` holds. -/
theorem exponentiable_kCat_iff {T : TNorm} (hT : IsContinuousTNorm T) {K : Set I}
    (hK : IsCompleteSubquantale T K) (A : (KCat.{u} T K).FullSubcategory) :
    (let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩; Nonempty (Closed A)) ↔
      IsExponentiableCondition K A.obj :=
  ⟨fun ⟨hClosed⟩ ↦ isExponentiableCondition_of_kCatClosed hT hK A hClosed,
    fun hExp ↦ ⟨kCatClosedOfIsExponentiableCondition hK A hExp⟩⟩

end ExponentiabilityAndTheorem46

end Papers.arxiv_2401_01071
