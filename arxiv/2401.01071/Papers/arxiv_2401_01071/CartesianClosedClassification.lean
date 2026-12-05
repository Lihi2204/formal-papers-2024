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
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Order.CompleteLatticeIntervals
public import Papers.arxiv_2401_01071.ClosedStable

import Mathlib.Data.Fin.VecNotation

/-!
# Classification of Cartesian Closed Stable Subconstructs of $[0, 1]\text{-}\mathbf{Cat}$

This module formalizes Theorems 4.6 and 4.7 and Remark 4.8 of Lai–Luo (`arXiv:2401.01071`, `v1`)
under standard Lean axioms: the four-way equivalence characterizing cartesian closedness of
$K\text{-}\mathbf{Cat}$ by square-idempotence $K \subseteq M$, the full classification of cartesian
closed stable subconstructs $[0, 1]\text{-}\mathbf{Cat}_S$ with $S \subseteq M^2$, the greatest
cartesian closed stable subconstruct $M\text{-}\mathbf{Cat}$, and the specializations to the Gödel
t-norm ($[0, 1]\text{-}\mathbf{Cat}$ itself), the product t-norm ($\mathbf{POrd}$ and
$\{0, \infty\}$-valued $\mathbf{GMet}$), the Łukasiewicz t-norm ($\mathsf{L}_3\text{-}\mathbf{Cat} <
M\text{-}\mathbf{Cat}$), and continuous t-norms with non-frame square-idempotent subquantale $M$.

## Main declarations

- `Papers.arxiv_2401_01071.realCatSubMonoidalClosedOfSubset`,
  `Papers.arxiv_2401_01071.realCatSubProdMonoidalClosedOfKCat`: stability transfer of cartesian
  closedness along inclusions $S_1 \subseteq S_2$ and $K\text{-}\mathbf{Cat} \simeq
  [0, 1]\text{-}\mathbf{Cat}_{K^2}$.
- `Papers.arxiv_2401_01071.kCat_cartesianClosed_tfae`: Theorem 4.6 four-way equivalence for
  cartesian closedness of $K\text{-}\mathbf{Cat}$.
- `Papers.arxiv_2401_01071.isCartesianClosed_stableSubconstruct_iff`,
  `Papers.arxiv_2401_01071.isGreatest_cartesianClosed_stableSubconstruct`: Theorem 4.7
  classification and $M\text{-}\mathbf{Cat}$ as greatest element.
- `Papers.arxiv_2401_01071.instMonoidalClosedRealCatGodel`,
  `Papers.arxiv_2401_01071.isGreatest_cartesianClosed_product`,
  `Papers.arxiv_2401_01071.gMetZeroTopSubconstruct_iff_preordSubconstruct`,
  `Papers.arxiv_2401_01071.lukasiewiczThree_lt_squareIdem_kCat`,
  `Papers.arxiv_2401_01071.not_mul_eq_inf_of_nonempty_lukasiewiczBlock`: Remark 4.8 examples.

## Source correspondence

From `main.tex` (`arXiv:2401.01071`, `v1`):

- Theorem 4.6 (`\label{ccc}`, lines 683–735): `inf_distrib_of_realCatSubDiag_monoidalClosed`,
  `subset_squareIdemSet_of_inf_distrib`, `isExponentiableCondition_of_subset_squareIdemSet`,
  `kCat_monoidalClosed_of_subset_squareIdemSet`, `kCat_cartesianClosed_tfae`.
- Theorem 4.7 (`\label{stable ccc conq}`, lines 768–779):
  `monoidalClosedOfSuitableSubsetSquareIdem`, `isCartesianClosed_stableSubconstruct_iff`,
  `isGreatest_cartesianClosed_stableSubconstruct`.
- Remark 4.8 (`\label{M}`, lines 781–799): `instMonoidalClosedRealCatGodel`,
  `isGreatest_cartesianClosed_product`, `gMetZeroTopSubconstruct`,
  `gMetZeroTopSubconstruct_iff_preordSubconstruct`, `lukasiewiczThree_lt_squareIdem_kCat`,
  `not_mul_eq_inf_of_nonempty_lukasiewiczBlock`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open CategoryTheory MonoidalCategory CartesianMonoidalCategory unitInterval

section Theorem46

universe u

/-- Explicit isomorphism `(X ⊗ Y).obj ≅ realCatProd X.obj Y.obj` in `RealCatSub.{u} T S`. -/
noncomputable def realCatSubProdIso {T : TNorm} {S : Set (I × I)} (hS : IsSuitableSubset T S)
    (X Y : RealCatSub.{u} T S) :
    let : Fact (IsSuitableSubset T S) := ⟨hS⟩
    (X ⊗ Y).obj ≅ realCatProd X.obj Y.obj :=
  let : Fact (IsSuitableSubset T S) := ⟨hS⟩
  let hProdMem : realCatSubconstruct.{u} T S (realCatProd X.obj Y.obj) :=
    fun p q ↦ hS.inf_mem (X.property p.1 q.1) (Y.property p.2 q.2)
  let P : RealCatSub.{u} T S := ⟨realCatProd X.obj Y.obj, hProdMem⟩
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
        · apply (realCatSubconstruct.{u} T S).hom_ext; dsimp [liftXY, fstP]; ext p; rfl
        · apply (realCatSubconstruct.{u} T S).hom_ext; dsimp [liftXY, sndP]; ext p; rfl
      exact congrArg (fun k : X ⊗ Y ⟶ X ⊗ Y ↦ k.hom) h
    inv_hom_id := RealCat.hom_ext fun p ↦ Prod.ext
      (congrArg (fun k : P ⟶ X ↦ k.hom p) (CartesianMonoidalCategory.lift_fst fstP sndP))
      (congrArg (fun k : P ⟶ Y ↦ k.hom p) (CartesianMonoidalCategory.lift_snd fstP sndP)) }

lemma realCatSubProdIso_naturality_right {T : TNorm} {S : Set (I × I)} (hS : IsSuitableSubset T S)
    (A : RealCatSub.{u} T S) {Z₁ Z₂ : RealCatSub.{u} T S} (f : Z₁ ⟶ Z₂) :
    let : Fact (IsSuitableSubset T S) := ⟨hS⟩
    (A ◁ f).hom ≫ (realCatSubProdIso hS A Z₂).hom =
      (realCatSubProdIso hS A Z₁).hom ≫
        realCatProdLift (realCatProdFst A.obj Z₁.obj)
          (realCatProdSnd A.obj Z₁.obj ≫ f.hom) := by
  let : Fact (IsSuitableSubset T S) := ⟨hS⟩
  apply RealCat.hom_ext; intro p
  exact Prod.ext
    (congrArg (fun k : A ⊗ Z₁ ⟶ A ↦ k.hom p) (CartesianMonoidalCategory.whiskerLeft_fst A f))
    (congrArg (fun k : A ⊗ Z₁ ⟶ Z₂ ↦ k.hom p) (CartesianMonoidalCategory.whiskerLeft_snd A f))

/-- Stability transfer of cartesian closedness along an inclusion of suitable subsets
$S_1 \subseteq S_2$: since $[0, 1]\text{-}\mathbf{Cat}_{S_1}$ is reflective and coreflective in
$[0, 1]\text{-}\mathbf{Cat}_{S_2}$, it inherits cartesian closedness whenever
$[0, 1]\text{-}\mathbf{Cat}_{S_2}$ is cartesian closed. -/
@[instance_reducible]
noncomputable def realCatSubMonoidalClosedOfSubset {T : TNorm} {S₁ S₂ : Set (I × I)}
    (hS₁ : IsSuitableSubset T S₁) (hS₂ : IsSuitableSubset T S₂) (hsub : S₁ ⊆ S₂)
    (hCC : let : Fact (IsSuitableSubset T S₂) := ⟨hS₂⟩; MonoidalClosed (RealCatSub.{u} T S₂)) :
    let : Fact (IsSuitableSubset T S₁) := ⟨hS₁⟩
    MonoidalClosed (RealCatSub.{u} T S₁) := by
  let : Fact (IsSuitableSubset T S₂) := ⟨hS₂⟩
  let : MonoidalClosed (RealCatSub.{u} T S₂) := hCC
  let : Fact (IsSuitableSubset T S₁) := ⟨hS₁⟩
  have hSubP : realCatSubconstruct.{u} T S₁ ≤ realCatSubconstruct.{u} T S₂ :=
    fun _ hA x y ↦ hsub (hA x y)
  let ι₁₂ : RealCatSub.{u} T S₁ ⥤ RealCatSub.{u} T S₂ := ObjectProperty.ιOfLE hSubP
  let : Coreflective ι₁₂ := coreflectiveRealCatSubOfSubset hS₁ (hsub := hSubP)
  let pIso (A Z : RealCatSub.{u} T S₁) : ι₁₂.obj (A ⊗ Z) ≅ ι₁₂.obj A ⊗ ι₁₂.obj Z :=
    ObjectProperty.isoMk _
      ((realCatSubProdIso hS₁ A Z).trans (realCatSubProdIso hS₂ (ι₁₂.obj A) (ι₁₂.obj Z)).symm)
  have hpIso_nat (A : RealCatSub.{u} T S₁) {Z₁ Z₂ : RealCatSub.{u} T S₁} (f : Z₁ ⟶ Z₂) :
      ι₁₂.map (A ◁ f) ≫ (pIso A Z₂).hom = (pIso A Z₁).hom ≫ (ι₁₂.obj A ◁ ι₁₂.map f) := by
    apply (realCatSubconstruct.{u} T S₂).hom_ext
    have h₁ := realCatSubProdIso_naturality_right hS₁ A f
    have h₂ := realCatSubProdIso_naturality_right hS₂ (ι₁₂.obj A) (ι₁₂.map f)
    change (A ◁ f).hom ≫ ((realCatSubProdIso hS₁ A Z₂).hom ≫
        (realCatSubProdIso hS₂ (ι₁₂.obj A) (ι₁₂.obj Z₂)).inv) =
      ((realCatSubProdIso hS₁ A Z₁).hom ≫
        (realCatSubProdIso hS₂ (ι₁₂.obj A) (ι₁₂.obj Z₁)).inv) ≫
        (ι₁₂.obj A ◁ ι₁₂.map f).hom
    rw [← Category.assoc, h₁, Category.assoc]
    have h₂' : (realCatSubProdIso hS₂ (ι₁₂.obj A) (ι₁₂.obj Z₁)).inv ≫
        (ι₁₂.obj A ◁ ι₁₂.map f).hom =
        realCatProdLift (realCatProdFst A.obj Z₁.obj)
          (realCatProdSnd A.obj Z₁.obj ≫ f.hom) ≫
          (realCatSubProdIso hS₂ (ι₁₂.obj A) (ι₁₂.obj Z₂)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h₂
    rw [Category.assoc (realCatSubProdIso hS₁ A Z₁).hom, h₂']
  refine { closed := fun A ↦ ?_ }
  let R : RealCatSub.{u} T S₁ ⥤ RealCatSub.{u} T S₁ :=
    ι₁₂ ⋙ ihom (ι₁₂.obj A) ⋙ coreflector ι₁₂
  let eqv (Z Y : RealCatSub.{u} T S₁) : (A ⊗ Z ⟶ Y) ≃ (Z ⟶ R.obj Y) :=
    ((((ObjectProperty.fullyFaithfulιOfLE hSubP).homEquiv (X := A ⊗ Z) (Y := Y)).trans
      (Iso.homCongr (pIso A Z).symm (Iso.refl (ι₁₂.obj Y)))).trans
      ((ihom.adjunction (ι₁₂.obj A)).homEquiv (ι₁₂.obj Z) (ι₁₂.obj Y))).trans
      ((coreflectorAdjunction ι₁₂).homEquiv Z ((ihom (ι₁₂.obj A)).obj (ι₁₂.obj Y)))
  refine
    { rightAdj := R
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := eqv
          homEquiv_naturality_left_symm := fun {Z₁ Z₂ Y} f g ↦ by
            apply (ObjectProperty.fullyFaithfulιOfLE hSubP).map_injective
            rw [ι₁₂.map_comp]
            change ι₁₂.map ((ObjectProperty.fullyFaithfulιOfLE hSubP).preimage _) =
              ι₁₂.map (A ◁ f) ≫ ι₁₂.map ((ObjectProperty.fullyFaithfulιOfLE hSubP).preimage _)
            rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]
            have hcoref := Adjunction.homEquiv_naturality_left_symm (coreflectorAdjunction ι₁₂) f g
            have hihom := Adjunction.homEquiv_naturality_left_symm
              (ihom.adjunction (ι₁₂.obj A)) (ι₁₂.map f)
              (((coreflectorAdjunction ι₁₂).homEquiv Z₂
                ((ihom (ι₁₂.obj A)).obj (ι₁₂.obj Y))).symm g)
            change (pIso A Z₁).hom ≫
                (((ihom.adjunction (ι₁₂.obj A)).homEquiv (ι₁₂.obj Z₁) (ι₁₂.obj Y)).symm
                  (((coreflectorAdjunction ι₁₂).homEquiv Z₁
                    ((ihom (ι₁₂.obj A)).obj (ι₁₂.obj Y))).symm (f ≫ g))) ≫ 𝟙 _ =
              ι₁₂.map (A ◁ f) ≫ (pIso A Z₂).hom ≫
                (((ihom.adjunction (ι₁₂.obj A)).homEquiv (ι₁₂.obj Z₂) (ι₁₂.obj Y)).symm
                  (((coreflectorAdjunction ι₁₂).homEquiv Z₂
                    ((ihom (ι₁₂.obj A)).obj (ι₁₂.obj Y))).symm g)) ≫ 𝟙 _
            simp only [Category.comp_id]
            rw [← Category.assoc (ι₁₂.map (A ◁ f)), hpIso_nat A f, Category.assoc]
            apply CategoryTheory.whisker_eq
            exact (congrArg (((ihom.adjunction (ι₁₂.obj A)).homEquiv (ι₁₂.obj Z₁) (ι₁₂.obj Y)).symm)
              hcoref).trans hihom
          homEquiv_naturality_right := fun {Z Y₁ Y₂} f g ↦ by
            have hihom := Adjunction.homEquiv_naturality_right
              (ihom.adjunction (ι₁₂.obj A)) ((pIso A Z).inv ≫ ι₁₂.map f) (ι₁₂.map g)
            have hcoref := Adjunction.homEquiv_naturality_right (coreflectorAdjunction ι₁₂)
              (((ihom.adjunction (ι₁₂.obj A)).homEquiv (ι₁₂.obj Z) (ι₁₂.obj Y₁))
                ((pIso A Z).inv ≫ ι₁₂.map f))
              ((ihom (ι₁₂.obj A)).map (ι₁₂.map g))
            change ((coreflectorAdjunction ι₁₂).homEquiv Z _)
                (((ihom.adjunction (ι₁₂.obj A)).homEquiv (ι₁₂.obj Z) (ι₁₂.obj Y₂))
                  ((pIso A Z).inv ≫ ι₁₂.map (f ≫ g) ≫ 𝟙 _)) =
              ((coreflectorAdjunction ι₁₂).homEquiv Z _)
                (((ihom.adjunction (ι₁₂.obj A)).homEquiv (ι₁₂.obj Z) (ι₁₂.obj Y₁))
                  ((pIso A Z).inv ≫ ι₁₂.map f ≫ 𝟙 _)) ≫
                (coreflector ι₁₂).map ((ihom (ι₁₂.obj A)).map (ι₁₂.map g))
            simp only [Category.comp_id, ι₁₂.map_comp, ← Category.assoc]
            exact hihom ▸ hcoref } }

/-- Equivalence transfer from `MonoidalClosed (KCat.{u} T K).FullSubcategory` to
`MonoidalClosed (RealCatSub.{u} T (K ×ˢ K))`. -/
@[instance_reducible]
noncomputable def realCatSubProdMonoidalClosedOfKCat {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K)
    (hCC : let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
      MonoidalClosed (KCat.{u} T K).FullSubcategory) :
    let : Fact (IsSuitableSubset T (K ×ˢ K)) := ⟨isSuitableSubset_prod hK⟩
    MonoidalClosed (RealCatSub.{u} T (K ×ˢ K)) := by
  let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
  let : MonoidalClosed (KCat.{u} T K).FullSubcategory := hCC
  have hS : IsSuitableSubset T (K ×ˢ K) := isSuitableSubset_prod hK
  let : Fact (IsSuitableSubset T (K ×ˢ K)) := ⟨hS⟩
  let toK : RealCatSub.{u} T (K ×ˢ K) ⥤ (KCat.{u} T K).FullSubcategory :=
    { obj := fun X ↦ ⟨X.obj, fun x y ↦ (X.property x y).1⟩
      map := fun f ↦ ObjectProperty.homMk f.hom }
  let fromK : (KCat.{u} T K).FullSubcategory ⥤ RealCatSub.{u} T (K ×ˢ K) :=
    { obj := fun X ↦ ⟨X.obj, fun x y ↦ ⟨X.property x y, X.property y x⟩⟩
      map := fun f ↦ ObjectProperty.homMk f.hom }
  let pIso (A Z : RealCatSub.{u} T (K ×ˢ K)) : toK.obj (A ⊗ Z) ≅ toK.obj A ⊗ toK.obj Z :=
    ObjectProperty.isoMk _
      ((realCatSubProdIso hS A Z).trans (kCatProdIso hK (toK.obj A) (toK.obj Z)).symm)
  have hpIso_nat (A : RealCatSub.{u} T (K ×ˢ K)) {Z₁ Z₂ : RealCatSub.{u} T (K ×ˢ K)} (f : Z₁ ⟶ Z₂) :
      toK.map (A ◁ f) ≫ (pIso A Z₂).hom = (pIso A Z₁).hom ≫ (toK.obj A ◁ toK.map f) := by
    apply (KCat.{u} T K).hom_ext
    have h₁ := realCatSubProdIso_naturality_right hS A f
    have h₂ := kCatProdIso_naturality_right hK (toK.obj A) (toK.map f)
    change (A ◁ f).hom ≫ ((realCatSubProdIso hS A Z₂).hom ≫
        (kCatProdIso hK (toK.obj A) (toK.obj Z₂)).inv) =
      ((realCatSubProdIso hS A Z₁).hom ≫
        (kCatProdIso hK (toK.obj A) (toK.obj Z₁)).inv) ≫ (toK.obj A ◁ toK.map f).hom
    rw [← Category.assoc, h₁, Category.assoc]
    have h₂' : (kCatProdIso hK (toK.obj A) (toK.obj Z₁)).inv ≫ (toK.obj A ◁ toK.map f).hom =
        realCatProdLift (realCatProdFst A.obj Z₁.obj) (realCatProdSnd A.obj Z₁.obj ≫ f.hom) ≫
          (kCatProdIso hK (toK.obj A) (toK.obj Z₂)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact h₂
    rw [Category.assoc (realCatSubProdIso hS A Z₁).hom, h₂']
  refine { closed := fun A ↦ ?_ }
  let R : RealCatSub.{u} T (K ×ˢ K) ⥤ RealCatSub.{u} T (K ×ˢ K) :=
    toK ⋙ ihom (toK.obj A) ⋙ fromK
  let toKEqv (X Y : RealCatSub.{u} T (K ×ˢ K)) : (X ⟶ Y) ≃ (toK.obj X ⟶ toK.obj Y) :=
    { toFun := fun f ↦ toK.map f, invFun := fun g ↦ ObjectProperty.homMk g.hom
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let fromKEqv (Z : RealCatSub.{u} T (K ×ˢ K)) (W : (KCat.{u} T K).FullSubcategory) :
      (toK.obj Z ⟶ W) ≃ (Z ⟶ fromK.obj W) :=
    { toFun := fun f ↦ ObjectProperty.homMk f.hom, invFun := fun g ↦ ObjectProperty.homMk g.hom
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine
    { rightAdj := R
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Z Y ↦ (((toKEqv (A ⊗ Z) Y).trans
            (Iso.homCongr (pIso A Z).symm (Iso.refl (toK.obj Y)))).trans
            ((ihom.adjunction (toK.obj A)).homEquiv (toK.obj Z) (toK.obj Y))).trans
            (fromKEqv Z ((ihom (toK.obj A)).obj (toK.obj Y)))
          homEquiv_naturality_left_symm := fun {Z₁ Z₂ Y} f g ↦ by
            apply (realCatSubconstruct.{u} T (K ×ˢ K)).hom_ext
            have hihom := Adjunction.homEquiv_naturality_left_symm
              (ihom.adjunction (toK.obj A)) (toK.map f) ((fromKEqv Z₂ _).symm g)
            have hnat := congrArg (fun k ↦ k.hom) (hpIso_nat A f)
            change ((pIso A Z₁).hom ≫
                (((ihom.adjunction (toK.obj A)).homEquiv (toK.obj Z₁) (toK.obj Y)).symm
                  (toK.map f ≫ (fromKEqv Z₂ _).symm g)) ≫ 𝟙 _).hom =
              (A ◁ f).hom ≫ ((pIso A Z₂).hom ≫
                (((ihom.adjunction (toK.obj A)).homEquiv (toK.obj Z₂) (toK.obj Y)).symm
                  ((fromKEqv Z₂ _).symm g)) ≫ 𝟙 _).hom
            simp only [Category.comp_id]
            rw [hihom]
            change (pIso A Z₁).hom.hom ≫ (toK.obj A ◁ toK.map f).hom ≫ _ =
              (A ◁ f).hom ≫ (pIso A Z₂).hom.hom ≫ _
            rw [← Category.assoc]
            have hnat' : (pIso A Z₁).hom.hom ≫ (toK.obj A ◁ toK.map f).hom =
                (A ◁ f).hom ≫ (pIso A Z₂).hom.hom := hnat.symm
            rw [hnat', Category.assoc]
          homEquiv_naturality_right := fun {Z Y₁ Y₂} f g ↦ by
            apply (realCatSubconstruct.{u} T (K ×ˢ K)).hom_ext
            have hihom := Adjunction.homEquiv_naturality_right
              (ihom.adjunction (toK.obj A)) ((pIso A Z).inv ≫ toK.map f) (toK.map g)
            have hihom' := congrArg
              (fun k : (toK.obj Z ⟶ (ihom (toK.obj A)).obj (toK.obj Y₂)) ↦ k.hom) hihom
            change (((ihom.adjunction (toK.obj A)).homEquiv (toK.obj Z) (toK.obj Y₂))
                ((pIso A Z).inv ≫ toK.map (f ≫ g) ≫ 𝟙 _)).hom =
              (((ihom.adjunction (toK.obj A)).homEquiv (toK.obj Z) (toK.obj Y₁))
                  ((pIso A Z).inv ≫ toK.map f ≫ 𝟙 _) ≫
                (ihom (toK.obj A)).map (toK.map g)).hom
            simp only [Category.comp_id, Functor.map_comp, ← Category.assoc]
            exact hihom' } }

private def diagSinkHomVal (T : TNorm) (u v : I) (i j : ULift.{u} (Fin 3)) : I :=
  if i = j then 1
  else if (i.down = 0 ∧ j.down = 1) ∨ (i.down = 1 ∧ j.down = 0) then u
  else if (i.down = 1 ∧ j.down = 2) ∨ (i.down = 2 ∧ j.down = 1) then v
  else T u v

/-- Three-point symmetric $[0, 1]$-category $D = (\{0, 1, 2\}, d)$ with $d(0, 1) = u$,
$d(1, 2) = v$, and $d(0, 2) = T(u, v)$. -/
private def diagSinkCat (T : TNorm) (u v : I) : RealCat.{u} T where
  carrier := ULift.{u} (Fin 3)
  homVal := diagSinkHomVal T u v
  refl' _ := by simp [diagSinkHomVal]
  trans' p q r := by
    rcases p with ⟨i⟩; rcases q with ⟨j⟩; rcases r with ⟨k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [diagSinkHomVal, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
    all_goals
      first
      | exact le_rfl
      | exact le_one'
      | exact (T.comm _ _).le
      | exact T.le_left _ _
      | exact T.le_right _ _
      | exact (T.le_left _ _).trans (T.le_left _ _)
      | exact (T.le_left _ _).trans (T.le_right _ _)
      | exact (T.le_right _ _).trans (T.le_left _ _)
      | exact (T.le_right _ _).trans (T.le_right _ _)

/-- Pushout witness in `RealCatSub.{u} T (diagSet K)` for `B ⟶ D ⟵ C`. -/
private lemma diagSinkCat_pushout {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    {u v : I} (hu : u ∈ K) (hv : v ∈ K) :
    let B : RealCatSub.{u} T (diagSet K) := ⟨twoPointRealCat.{u} T u u, fun ⟨i⟩ ⟨j⟩ ↦ by
      fin_cases i <;> fin_cases j <;>
        exact ⟨rfl, by first | exact hK.toCompleteSublattice.top_mem | exact hu⟩⟩
    let C : RealCatSub.{u} T (diagSet K) := ⟨twoPointRealCat.{u} T v v, fun ⟨i⟩ ⟨j⟩ ↦ by
      fin_cases i <;> fin_cases j <;>
        exact ⟨rfl, by first | exact hK.toCompleteSublattice.top_mem | exact hv⟩⟩
    let D : RealCatSub.{u} T (diagSet K) := ⟨diagSinkCat.{u} T u v, fun ⟨i⟩ ⟨j⟩ ↦ by
      fin_cases i <;> fin_cases j <;> refine ⟨by rfl, ?_⟩ <;>
        dsimp [diagSinkCat, diagSinkHomVal] <;>
        first | exact hK.toCompleteSublattice.top_mem | exact hu | exact hv | exact hK.2.2 hu hv⟩
    let iB : B ⟶ D := ObjectProperty.homMk
      ⟨fun z ↦ if z.down = 0 then ⟨0⟩ else ⟨1⟩,
        fun ⟨i⟩ ⟨j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
    let iC : C ⟶ D := ObjectProperty.homMk
      ⟨fun z ↦ if z.down = 0 then ⟨1⟩ else ⟨2⟩,
        fun ⟨i⟩ ⟨j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
    ∀ ⦃Z : RealCatSub.{u} T (diagSet K)⦄ (fB : B ⟶ Z) (fC : C ⟶ Z),
      fB.hom ⟨1⟩ = fC.hom ⟨0⟩ →
      ∃! k : D ⟶ Z, iB ≫ k = fB ∧ iC ≫ k = fC := by
  intro B C D iB iC Z fB fC hglue
  let kFun : ULift.{u} (Fin 3) → Z.obj.carrier := fun ⟨m⟩ ↦
    if m = 0 then fB.hom ⟨0⟩ else if m = 1 then fB.hom ⟨1⟩ else fC.hom ⟨1⟩
  have hkMap : ∀ p q : D.obj.carrier, D.obj.homVal p q ≤ Z.obj.homVal (kFun p) (kFun q) := by
    rintro ⟨i⟩ ⟨j⟩
    have hu_le : u ≤ Z.obj.homVal (fB.hom ⟨0⟩) (fB.hom ⟨1⟩) := RealCat.hom_map_le fB.hom ⟨0⟩ ⟨1⟩
    have hv_le : v ≤ Z.obj.homVal (fC.hom ⟨0⟩) (fC.hom ⟨1⟩) := RealCat.hom_map_le fC.hom ⟨0⟩ ⟨1⟩
    rw [← hglue] at hv_le
    have hsym (x y : Z.obj.carrier) : Z.obj.homVal x y = Z.obj.homVal y x := (Z.property x y).1
    fin_cases i <;> fin_cases j <;> dsimp [D, diagSinkCat, kFun]
    · exact (Z.obj.refl _).ge
    · exact hu_le
    · exact (T.comm u v).trans_le ((T.mono hv_le hu_le).trans (Z.obj.trans _ _ _))
    · rw [hsym]; exact hu_le
    · exact (Z.obj.refl _).ge
    · exact hv_le
    · rw [hsym]; exact (T.comm u v).trans_le ((T.mono hv_le hu_le).trans (Z.obj.trans _ _ _))
    · rw [hsym]; exact hv_le
    · exact (Z.obj.refl _).ge
  refine ⟨ObjectProperty.homMk ⟨kFun, hkMap⟩, ⟨?_, ?_⟩, fun k ⟨hkB, hkC⟩ ↦ ?_⟩
  · apply (realCatSubconstruct.{u} T (diagSet K)).hom_ext
    exact RealCat.hom_ext fun ⟨i⟩ ↦ by fin_cases i <;> rfl
  · apply (realCatSubconstruct.{u} T (diagSet K)).hom_ext
    exact RealCat.hom_ext fun ⟨i⟩ ↦ by
      fin_cases i
      · exact hglue
      · rfl
  · apply (realCatSubconstruct.{u} T (diagSet K)).hom_ext
    refine RealCat.hom_ext fun ⟨i⟩ ↦ ?_
    fin_cases i
    · exact congrArg (fun m : B ⟶ Z ↦ m.hom ⟨0⟩) hkB
    · exact congrArg (fun m : B ⟶ Z ↦ m.hom ⟨1⟩) hkB
    · exact congrArg (fun m : C ⟶ Z ↦ m.hom ⟨1⟩) hkC

private def prodFinFstVal (r : I) (p q : TwoPoint.{u} × ULift.{u} (Fin 3)) : I :=
  if p.1 = q.1 then 1 else r

private def prodFinSndVal (T : TNorm) (u v : I) (p q : TwoPoint.{u} × ULift.{u} (Fin 3)) : I :=
  if p.2 = q.2 then 1
  else if (p.2.down = 0 ∧ q.2.down = 1) ∨ (p.2.down = 1 ∧ q.2.down = 0) then u
  else if (p.2.down = 1 ∧ q.2.down = 2) ∨ (p.2.down = 2 ∧ q.2.down = 1) then v
  else T u v

private def prodFinHomVal (T : TNorm) (u v r : I) :
    (TwoPoint.{u} × ULift.{u} (Fin 3)) → (TwoPoint.{u} × ULift.{u} (Fin 3)) → I := fun p q ↦
  if p.2 = q.2 then prodFinFstVal r p q
  else if (p.2.down = 0 ∧ q.2.down = 1) ∨ (p.2.down = 1 ∧ q.2.down = 0) then
    u ⊓ prodFinFstVal r p q
  else if (p.2.down = 1 ∧ q.2.down = 2) ∨ (p.2.down = 2 ∧ q.2.down = 1) then
    v ⊓ prodFinFstVal r p q
  else if p.1 = q.1 then T u v else T (u ⊓ r) v ⊔ T (v ⊓ r) u

private lemma prodFinHomVal_le_prod (T : TNorm) (u v r : I)
    (p q : TwoPoint.{u} × ULift.{u} (Fin 3)) :
    prodFinHomVal.{u} T u v r p q ≤ prodFinFstVal r p q ⊓ prodFinSndVal T u v p q := by
  dsimp [prodFinHomVal, prodFinFstVal, prodFinSndVal]
  split_ifs
  · exact le_inf le_rfl le_one'
  · exact le_inf le_rfl le_one'
  · exact le_inf inf_le_right inf_le_left
  · exact le_inf inf_le_right inf_le_left
  · exact le_inf inf_le_right inf_le_left
  · exact le_inf inf_le_right inf_le_left
  · exact le_inf le_one' le_rfl
  · exact le_inf (sup_le ((T.le_left _ _).trans inf_le_right) ((T.le_left _ _).trans inf_le_right))
      (sup_le (T.mono inf_le_left le_rfl) ((T.mono inf_le_left le_rfl).trans_eq (T.comm v u)))

private lemma prodFinFstVal_trans (T : TNorm) (r : I)
    (a b c : TwoPoint.{u} × ULift.{u} (Fin 3)) :
    T (prodFinFstVal r b c) (prodFinFstVal r a b) ≤ prodFinFstVal r a c := by
  dsimp [prodFinFstVal]
  by_cases hbc : b.1 = c.1 <;> by_cases hab : a.1 = b.1 <;> by_cases hac : a.1 = c.1 <;>
    simp only [hbc, hab, hac, ↓reduceIte]
  · exact le_one'
  · exact False.elim (hac (hab.trans hbc))
  · exact le_one'
  · rw [T.one_left]
  · exact False.elim (hbc (hab.symm.trans hac))
  · rw [T.one_right]
  · exact le_one'
  · exact T.le_left _ _

private lemma prodFinSndVal_trans (T : TNorm) (u v : I)
    (a b c : TwoPoint.{u} × ULift.{u} (Fin 3)) :
    T (prodFinSndVal T u v b c) (prodFinSndVal T u v a b) ≤ prodFinSndVal T u v a c :=
  (diagSinkCat.{u} T u v).trans a.2 b.2 c.2

private lemma tnorm_mul_le_mul_inf (T : TNorm) (u v r : I) :
    T (T u v) r ≤ T (u ⊓ r) v := by
  rcases le_total u r with hur | hru
  · rw [inf_eq_left.mpr hur]; exact T.le_left (T u v) r
  · rw [inf_eq_right.mpr hru, T.assoc, T.comm v r, ← T.assoc]
    exact T.mono (T.le_right u r) le_rfl

private lemma prodFinRealCat_trans (T : TNorm) (u v r : I)
    (p q w : TwoPoint.{u} × ULift.{u} (Fin 3)) :
    T (prodFinHomVal.{u} T u v r q w) (prodFinHomVal.{u} T u v r p q) ≤
      prodFinHomVal.{u} T u v r p w := by
  have hfst : T (prodFinHomVal.{u} T u v r q w) (prodFinHomVal.{u} T u v r p q) ≤
      prodFinFstVal r p w :=
    (T.mono ((prodFinHomVal_le_prod T u v r q w).trans inf_le_left)
      ((prodFinHomVal_le_prod T u v r p q).trans inf_le_left)).trans
      (prodFinFstVal_trans T r p q w)
  have hsnd : T (prodFinHomVal.{u} T u v r q w) (prodFinHomVal.{u} T u v r p q) ≤
      prodFinSndVal T u v p w :=
    (T.mono ((prodFinHomVal_le_prod T u v r q w).trans inf_le_right)
      ((prodFinHomVal_le_prod T u v r p q).trans inf_le_right)).trans
      (prodFinSndVal_trans T u v p q w)
  by_cases hpw2 : p.2 = w.2
  · have hEq : prodFinHomVal.{u} T u v r p w = prodFinFstVal r p w := by
      dsimp [prodFinHomVal]; simp only [hpw2, ↓reduceIte]
    exact hfst.trans_eq hEq.symm
  · by_cases h01 : (p.2.down = 0 ∧ w.2.down = 1) ∨ (p.2.down = 1 ∧ w.2.down = 0)
    · have hs' : T (prodFinHomVal.{u} T u v r q w) (prodFinHomVal.{u} T u v r p q) ≤ u := by
        simpa [prodFinSndVal, hpw2, h01] using hsnd
      have hEq : prodFinHomVal.{u} T u v r p w = u ⊓ prodFinFstVal r p w := by
        dsimp [prodFinHomVal]; simp only [hpw2, ↓reduceIte, h01]
      exact (le_inf hs' hfst).trans_eq hEq.symm
    · by_cases h12 : (p.2.down = 1 ∧ w.2.down = 2) ∨ (p.2.down = 2 ∧ w.2.down = 1)
      · have hs' : T (prodFinHomVal.{u} T u v r q w) (prodFinHomVal.{u} T u v r p q) ≤ v := by
          simpa [prodFinSndVal, hpw2, h01, h12] using hsnd
        have hEq : prodFinHomVal.{u} T u v r p w = v ⊓ prodFinFstVal r p w := by
          dsimp [prodFinHomVal]; simp only [hpw2, ↓reduceIte, h01, h12]
        exact (le_inf hs' hfst).trans_eq hEq.symm
      · have h02 : (p.2.down = 0 ∧ w.2.down = 2) ∨ (p.2.down = 2 ∧ w.2.down = 0) := by
          have hne : p.2.down ≠ w.2.down := fun h ↦ hpw2 (ULift.ext h)
          have hp3 := p.2.down.isLt
          have hw3 := w.2.down.isLt
          simp only [not_or, not_and] at h01 h12
          omega
        by_cases hpw1 : p.1 = w.1
        · have hEq : prodFinHomVal.{u} T u v r p w = T u v := by
            dsimp [prodFinHomVal]; simp only [hpw2, ↓reduceIte, h01, h12, hpw1]
          simpa [prodFinSndVal, hpw2, h01, h12, hEq] using hsnd
        · have hEq : prodFinHomVal.{u} T u v r p w = T (u ⊓ r) v ⊔ T (v ⊓ r) u := by
            dsimp [prodFinHomVal]; simp only [hpw2, ↓reduceIte, h01, h12, hpw1]
          rw [hEq]
          have h_end : ∀ a b : TwoPoint.{u} × ULift.{u} (Fin 3),
              ((a.2.down = 0 ∧ b.2.down = 2) ∨ (a.2.down = 2 ∧ b.2.down = 0)) →
              a.1 ≠ b.1 →
              prodFinHomVal.{u} T u v r a b = T (u ⊓ r) v ⊔ T (v ⊓ r) u := by
            intro a b hab2 hab1
            have hab2_ne : a.2 ≠ b.2 := by
              rintro h; rw [h] at hab2; rcases hab2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            have hab_01 : ¬((a.2.down = 0 ∧ b.2.down = 1) ∨ (a.2.down = 1 ∧ b.2.down = 0)) := by
              rcases hab2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
            have hab_12 : ¬((a.2.down = 1 ∧ b.2.down = 2) ∨ (a.2.down = 2 ∧ b.2.down = 1)) := by
              rcases hab2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
            dsimp [prodFinHomVal]
            simp only [hab2_ne, ↓reduceIte, hab_01, hab_12, hab1]
          have hq_split : q.2 = p.2 ∨ q.2 = w.2 ∨ q.2.down = 1 := by
            have hq_lt := q.2.down.isLt
            have hcases : q.2.down = 0 ∨ q.2.down = 1 ∨ q.2.down = 2 := by omega
            rcases h02 with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> rcases hcases with h | h | h
            · exact Or.inl (ULift.ext (h.trans hp.symm))
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl (ULift.ext (h.trans hw.symm)))
            · exact Or.inr (Or.inl (ULift.ext (h.trans hw.symm)))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (ULift.ext (h.trans hp.symm))
          rcases hq_split with hqp2 | hqw2 | hq1
          · have hqw02 : (q.2.down = 0 ∧ w.2.down = 2) ∨ (q.2.down = 2 ∧ w.2.down = 0) :=
              hqp2.symm ▸ h02
            rcases eq_or_ne p.1 q.1 with hpq1 | hpq1
            · exact (T.le_left _ _).trans (le_of_eq (h_end q w hqw02 (hpq1 ▸ hpw1)))
            · have h1 : prodFinHomVal.{u} T u v r p q ≤ r := by
                have h := (prodFinHomVal_le_prod T u v r p q).trans inf_le_left
                simpa [prodFinFstVal, hpq1] using h
              have h2 : prodFinHomVal.{u} T u v r q w ≤ T u v := by
                have h := (prodFinHomVal_le_prod T u v r q w).trans inf_le_right
                have hq2ne : q.2 ≠ w.2 := hqp2.symm ▸ hpw2
                have hqw01 : ¬((q.2.down = 0 ∧ w.2.down = 1) ∨ (q.2.down = 1 ∧ w.2.down = 0)) :=
                  hqp2.symm ▸ h01
                have hqw12 : ¬((q.2.down = 1 ∧ w.2.down = 2) ∨ (q.2.down = 2 ∧ w.2.down = 1)) :=
                  hqp2.symm ▸ h12
                simpa [prodFinSndVal, hq2ne, hqw01, hqw12] using h
              exact (T.mono h2 h1).trans (le_sup_of_le_left (tnorm_mul_le_mul_inf T u v r))
          · have hpq02 : (p.2.down = 0 ∧ q.2.down = 2) ∨ (p.2.down = 2 ∧ q.2.down = 0) :=
              hqw2.symm ▸ h02
            rcases eq_or_ne q.1 w.1 with hqw1 | hqw1
            · exact (T.le_right _ _).trans (le_of_eq (h_end p q hpq02 (hqw1.symm ▸ hpw1)))
            · have h1 : prodFinHomVal.{u} T u v r q w ≤ r := by
                have h := (prodFinHomVal_le_prod T u v r q w).trans inf_le_left
                simpa [prodFinFstVal, hqw1] using h
              have h2 : prodFinHomVal.{u} T u v r p q ≤ T u v := by
                have h := (prodFinHomVal_le_prod T u v r p q).trans inf_le_right
                have hp2ne : p.2 ≠ q.2 := hqw2.symm ▸ hpw2
                have hpq01 : ¬((p.2.down = 0 ∧ q.2.down = 1) ∨ (p.2.down = 1 ∧ q.2.down = 0)) :=
                  hqw2.symm ▸ h01
                have hpq12 : ¬((p.2.down = 1 ∧ q.2.down = 2) ∨ (p.2.down = 2 ∧ q.2.down = 1)) :=
                  hqw2.symm ▸ h12
                simpa [prodFinSndVal, hp2ne, hpq01, hpq12] using h
              exact (T.mono h1 h2).trans (le_sup_of_le_left
                ((T.comm _ _).trans_le (tnorm_mul_le_mul_inf T u v r)))
          · have hpq1_or : p.1 ≠ q.1 ∨ q.1 ≠ w.1 := by
              by_contra! h; exact hpw1 (h.1.trans h.2)
            have h_01 : ∀ a b : TwoPoint.{u} × ULift.{u} (Fin 3),
                ((a.2.down = 0 ∧ b.2.down = 1) ∨ (a.2.down = 1 ∧ b.2.down = 0)) →
                prodFinHomVal.{u} T u v r a b ≤ u ∧
                  (a.1 ≠ b.1 → prodFinHomVal.{u} T u v r a b ≤ u ⊓ r) := by
              intro a b hab
              have ha2 : a.2 ≠ b.2 := by
                rintro h; rw [h] at hab; rcases hab with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              refine ⟨?_, fun hne ↦ ?_⟩
              · have h := (prodFinHomVal_le_prod T u v r a b).trans inf_le_right
                simpa [prodFinSndVal, ha2, hab] using h
              · have h := prodFinHomVal_le_prod T u v r a b
                simpa [prodFinFstVal, prodFinSndVal, hne, ha2, hab, inf_comm] using h
            have h_12 : ∀ a b : TwoPoint.{u} × ULift.{u} (Fin 3),
                ((a.2.down = 1 ∧ b.2.down = 2) ∨ (a.2.down = 2 ∧ b.2.down = 1)) →
                prodFinHomVal.{u} T u v r a b ≤ v ∧
                  (a.1 ≠ b.1 → prodFinHomVal.{u} T u v r a b ≤ v ⊓ r) := by
              intro a b hab
              have ha2 : a.2 ≠ b.2 := by
                rintro h; rw [h] at hab; rcases hab with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              have h01' : ¬((a.2.down = 0 ∧ b.2.down = 1) ∨ (a.2.down = 1 ∧ b.2.down = 0)) := by
                rcases hab with ⟨_, _⟩ | ⟨_, _⟩ <;> rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
              refine ⟨?_, fun hne ↦ ?_⟩
              · have h := (prodFinHomVal_le_prod T u v r a b).trans inf_le_right
                simpa [prodFinSndVal, ha2, h01', hab] using h
              · have h := prodFinHomVal_le_prod T u v r a b
                simpa [prodFinFstVal, prodFinSndVal, hne, ha2, h01', hab, inf_comm] using h
            rcases h02 with ⟨hp0, hw2⟩ | ⟨hp2, hw0⟩
            · have hA := h_01 p q (Or.inl ⟨hp0, hq1⟩)
              have hB := h_12 q w (Or.inl ⟨hq1, hw2⟩)
              rcases hpq1_or with hne | hne
              · exact (T.mono hB.1 (hA.2 hne)).trans ((T.comm _ _).trans_le le_sup_left)
              · exact (T.mono (hB.2 hne) hA.1).trans le_sup_right
            · have hA := h_12 p q (Or.inr ⟨hp2, hq1⟩)
              have hB := h_01 q w (Or.inr ⟨hq1, hw0⟩)
              rcases hpq1_or with hne | hne
              · exact (T.mono hB.1 (hA.2 hne)).trans ((T.comm _ _).trans_le le_sup_right)
              · exact (T.mono (hB.2 hne) hA.1).trans le_sup_left

private def prodFinCat (T : TNorm) (u v r : I) : RealCat.{u} T where
  carrier := TwoPoint.{u} × ULift.{u} (Fin 3)
  homVal := prodFinHomVal.{u} T u v r
  refl' p := by simp [prodFinHomVal, prodFinFstVal]
  trans' := prodFinRealCat_trans T u v r

private lemma twoPointRealCat_mem_diagSet {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) {a : I} (ha : a ∈ K) :
    realCatSubconstruct.{u} T (diagSet K) (twoPointRealCat.{u} T a a) := by
  rintro ⟨i⟩ ⟨j⟩
  fin_cases i <;> fin_cases j <;>
    exact ⟨rfl, by first | exact hK.toCompleteSublattice.top_mem | exact ha⟩

private lemma diagSinkCat_mem_diagSet {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) {u v : I} (hu : u ∈ K) (hv : v ∈ K) :
    realCatSubconstruct.{u} T (diagSet K) (diagSinkCat.{u} T u v) := by
  rintro ⟨i⟩ ⟨j⟩
  fin_cases i <;> fin_cases j <;> refine ⟨by rfl, ?_⟩ <;>
    dsimp [diagSinkCat, diagSinkHomVal] <;>
    first | exact hK.toCompleteSublattice.top_mem | exact hu | exact hv | exact hK.2.2 hu hv

private lemma prodFinCat_mem_diagSet {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) {u v r : I} (hu : u ∈ K) (hv : v ∈ K) (hr : r ∈ K) :
    realCatSubconstruct.{u} T (diagSet K) (prodFinCat.{u} T u v r) := by
  rintro ⟨⟨p₁⟩, ⟨p₂⟩⟩ ⟨⟨q₁⟩, ⟨q₂⟩⟩
  have hinfMem {a b : I} (ha : a ∈ K) (hb : b ∈ K) : a ⊓ b ∈ K := by
    rcases min_choice a b with hm | hm <;>
      { rw [show a ⊓ b = min a b from rfl, hm]; first | exact ha | exact hb }
  have hsupMem {a b : I} (ha : a ∈ K) (hb : b ∈ K) : a ⊔ b ∈ K := by
    rcases max_choice a b with hm | hm <;>
      { rw [show a ⊔ b = max a b from rfl, hm]; first | exact ha | exact hb }
  have hK_top : (1 : I) ∈ K := hK.toCompleteSublattice.top_mem
  have hc : T (u ⊓ r) v ⊔ T (v ⊓ r) u ∈ K :=
    hsupMem (hK.2.2 (hinfMem hu hr) hv) (hK.2.2 (hinfMem hv hr) hu)
  refine ⟨?_, ?_⟩
  · dsimp [prodFinCat, prodFinHomVal, prodFinFstVal]
    fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;> rfl
  · fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
      dsimp [prodFinCat, prodFinHomVal, prodFinFstVal] <;>
      (try rw [inf_of_le_left le_one']) <;>
      first
      | exact hK_top | exact hr | exact hu | exact hv
      | exact hinfMem hu hr | exact hinfMem hv hr | exact hK.2.2 hu hv | exact hc

private lemma twoPointRealCat_homVal_eq (T : TNorm) (a : I) (x y : TwoPoint.{u}) :
    (twoPointRealCat.{u} T a a).homVal x y = if x = y then 1 else a := by
  by_cases hxy : x = y
  · subst hxy
    exact (RealCat.refl (twoPointRealCat.{u} T a a) x).trans (by simp)
  · rcases x with ⟨⟨x, hx⟩⟩; rcases y with ⟨⟨y, hy⟩⟩
    have hx' : x = 0 ∨ x = 1 := by omega
    have hy' : y = 0 ∨ y = 1 := by omega
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact (twoPointRealCat_homVal_zero_one.{u} T a a).trans (by simp)
    · exact (twoPointRealCat_homVal_one_zero.{u} T a a).trans (by simp)
    · exact False.elim (hxy rfl)

private lemma prodFinHomVal_iB_le (T : TNorm) (u v r : I) (p q : TwoPoint.{u} × TwoPoint.{u}) :
    (realCatProd (twoPointRealCat.{u} T r r) (twoPointRealCat.{u} T u u)).homVal p q ≤
      (prodFinCat.{u} T u v r).homVal
        (p.1, if p.2.down = 0 then ⟨0⟩ else ⟨1⟩)
        (q.1, if q.2.down = 0 then ⟨0⟩ else ⟨1⟩) := by
  have hL : (realCatProd (twoPointRealCat.{u} T r r) (twoPointRealCat.{u} T u u)).homVal p q =
      (if p.1 = q.1 then 1 else r) ⊓ (if p.2 = q.2 then 1 else u) :=
    congrArg₂ (· ⊓ ·) (twoPointRealCat_homVal_eq T r p.1 q.1)
      (twoPointRealCat_homVal_eq T u p.2 q.2)
  rw [hL]
  rcases p with ⟨⟨a₁⟩, ⟨b₁⟩⟩; rcases q with ⟨⟨a₂⟩, ⟨b₂⟩⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [prodFinCat, prodFinHomVal, prodFinFstVal]

private lemma prodFinHomVal_iC_le (T : TNorm) (u v r : I) (p q : TwoPoint.{u} × TwoPoint.{u}) :
    (realCatProd (twoPointRealCat.{u} T r r) (twoPointRealCat.{u} T v v)).homVal p q ≤
      (prodFinCat.{u} T u v r).homVal
        (p.1, if p.2.down = 0 then ⟨1⟩ else ⟨2⟩)
        (q.1, if q.2.down = 0 then ⟨1⟩ else ⟨2⟩) := by
  have hL : (realCatProd (twoPointRealCat.{u} T r r) (twoPointRealCat.{u} T v v)).homVal p q =
      (if p.1 = q.1 then 1 else r) ⊓ (if p.2 = q.2 then 1 else v) :=
    congrArg₂ (· ⊓ ·) (twoPointRealCat_homVal_eq T r p.1 q.1)
      (twoPointRealCat_homVal_eq T v p.2 q.2)
  rw [hL]
  rcases p with ⟨⟨a₁⟩, ⟨c₁⟩⟩; rcases q with ⟨⟨a₂⟩, ⟨c₂⟩⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [prodFinCat, prodFinHomVal, prodFinFstVal]

/-- Infimum distributivity $(u \mathbin{\&} v) \wedge r = ((u \wedge r) \mathbin{\&} v) \vee
((v \wedge r) \mathbin{\&} u)$ in a complete subquantale $K$ whenever
$[0, 1]\text{-}\mathbf{Cat}_{K_\Delta}$ is cartesian closed. -/
theorem inf_distrib_of_realCatSubDiag_monoidalClosed {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K)
    (hCC : let : Fact (IsSuitableSubset T (diagSet K)) := ⟨isSuitableSubset_diagSet hK⟩
      MonoidalClosed (RealCatSub.{u} T (diagSet K))) :
    ∀ ⦃u v r : I⦄, u ∈ K → v ∈ K → r ∈ K →
      T u v ⊓ r = T (u ⊓ r) v ⊔ T (v ⊓ r) u := by
  have hS : IsSuitableSubset T (diagSet K) := isSuitableSubset_diagSet hK
  let : Fact (IsSuitableSubset T (diagSet K)) := ⟨hS⟩
  let : MonoidalClosed (RealCatSub.{u} T (diagSet K)) := hCC
  intro u v r hu hv hr
  refine le_antisymm ?_ (sup_le
    (le_inf (T.mono inf_le_left le_rfl) ((T.le_left _ _).trans inf_le_right))
    (le_inf ((T.comm _ _).trans_le (T.mono le_rfl inf_le_left))
      ((T.le_left _ _).trans inf_le_right)))
  let A : RealCatSub.{u} T (diagSet K) :=
    ⟨twoPointRealCat.{u} T r r, twoPointRealCat_mem_diagSet hK hr⟩
  let B : RealCatSub.{u} T (diagSet K) :=
    ⟨twoPointRealCat.{u} T u u, twoPointRealCat_mem_diagSet hK hu⟩
  let C : RealCatSub.{u} T (diagSet K) :=
    ⟨twoPointRealCat.{u} T v v, twoPointRealCat_mem_diagSet hK hv⟩
  let D : RealCatSub.{u} T (diagSet K) :=
    ⟨diagSinkCat.{u} T u v, diagSinkCat_mem_diagSet hK hu hv⟩
  let W : RealCatSub.{u} T (diagSet K) :=
    ⟨prodFinCat.{u} T u v r, prodFinCat_mem_diagSet hK hu hv hr⟩
  let iB : B ⟶ D := ObjectProperty.homMk
    ⟨fun z ↦ if z.down = 0 then ⟨0⟩ else ⟨1⟩, fun ⟨i⟩ ⟨j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
  let iC : C ⟶ D := ObjectProperty.homMk
    ⟨fun z ↦ if z.down = 0 then ⟨1⟩ else ⟨2⟩, fun ⟨i⟩ ⟨j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
  let fAB : A ⊗ B ⟶ W := ObjectProperty.homMk ((realCatSubProdIso hS A B).hom ≫
    ⟨fun p ↦ (p.1, iB.hom p.2), prodFinHomVal_iB_le T u v r⟩)
  let fAC : A ⊗ C ⟶ W := ObjectProperty.homMk ((realCatSubProdIso hS A C).hom ≫
    ⟨fun p ↦ (p.1, iC.hom p.2), prodFinHomVal_iC_le T u v r⟩)
  let adj := ihom.adjunction A
  let gB : B ⟶ (ihom A).obj W := adj.homEquiv B W fAB
  let gC : C ⟶ (ihom A).obj W := adj.homEquiv C W fAC
  have hglue : gB.hom ⟨1⟩ = gC.hom ⟨0⟩ := by
    let pt : RealCatSub.{u} T (diagSet K) := ⟨kCatPoint.{u} T,
      fun _ _ ↦ ⟨rfl, hK.toCompleteSublattice.top_mem⟩⟩
    let jB : pt ⟶ B := ObjectProperty.homMk ⟨fun _ ↦ ⟨1⟩, fun _ _ ↦ le_rfl⟩
    let jC : pt ⟶ C := ObjectProperty.homMk ⟨fun _ ↦ ⟨0⟩, fun _ _ ↦ le_rfl⟩
    have hj : jB ≫ gB = jC ≫ gC := by
      apply (adj.homEquiv pt W).symm.injective
      rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      apply (realCatSubconstruct.{u} T (diagSet K)).hom_ext
      have hnb := realCatSubProdIso_naturality_right hS A jB
      have hnc := realCatSubProdIso_naturality_right hS A jC
      dsimp [fAB, fAC]
      rw [← Category.assoc, hnb, ← Category.assoc, hnc, Category.assoc, Category.assoc]
      apply CategoryTheory.whisker_eq
      exact RealCat.hom_ext fun _ ↦ rfl
    exact congrArg (fun m : pt ⟶ (ihom A).obj W ↦ m.hom PUnit.unit) hj
  obtain ⟨gD, ⟨hgB, hgC⟩, _⟩ := diagSinkCat_pushout hK hu hv gB gC hglue
  let fAD : A ⊗ D ⟶ W := (adj.homEquiv D W).symm gD
  have hfAD_B : (A ◁ iB) ≫ fAD = fAB := by
    simpa [fAD, gB] using (Adjunction.homEquiv_naturality_left_symm adj iB gD).symm.trans
      (congrArg _ hgB)
  have hfAD_C : (A ◁ iC) ≫ fAD = fAC := by
    simpa [fAD, gC] using (Adjunction.homEquiv_naturality_left_symm adj iC gD).symm.trans
      (congrArg _ hgC)
  let k : realCatProd A.obj D.obj ⟶ W.obj := (realCatSubProdIso hS A D).inv ≫ fAD.hom
  have hf_B : (realCatSubProdIso hS A B).inv ≫ (A ◁ iB).hom ≫ fAD.hom =
      ⟨fun p ↦ (p.1, iB.hom p.2), prodFinHomVal_iB_le T u v r⟩ := by
    have h0 := congrArg (fun m : A ⊗ B ⟶ W ↦ (realCatSubProdIso hS A B).inv ≫ m.hom) hfAD_B
    dsimp [fAB] at h0
    rwa [← Category.assoc (realCatSubProdIso hS A B).inv (realCatSubProdIso hS A B).hom,
      Iso.inv_hom_id, Category.id_comp] at h0
  have hf_C : (realCatSubProdIso hS A C).inv ≫ (A ◁ iC).hom ≫ fAD.hom =
      ⟨fun p ↦ (p.1, iC.hom p.2), prodFinHomVal_iC_le T u v r⟩ := by
    have h0 := congrArg (fun m : A ⊗ C ⟶ W ↦ (realCatSubProdIso hS A C).inv ≫ m.hom) hfAD_C
    dsimp [fAC] at h0
    rwa [← Category.assoc (realCatSubProdIso hS A C).inv (realCatSubProdIso hS A C).hom,
      Iso.inv_hom_id, Category.id_comp] at h0
  have hk_pt (a : TwoPoint.{u}) (d : ULift.{u} (Fin 3)) : k (a, d) = (a, d) := by
    rcases d with ⟨d⟩; fin_cases d
    · have h1 := congrArg (fun m : realCatProd A.obj B.obj ⟶ W.obj ↦ m (a, ⟨0⟩)) hf_B
      have hnat := realCatSubProdIso_naturality_right hS A iB
      have hnat' : (realCatSubProdIso hS A B).inv ≫ (A ◁ iB).hom =
          realCatProdLift (realCatProdFst A.obj B.obj) (realCatProdSnd A.obj B.obj ≫ iB.hom) ≫
            (realCatSubProdIso hS A D).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hnat
      have h2 : ((realCatSubProdIso hS A B).inv ≫ (A ◁ iB).hom ≫ fAD.hom) (a, ⟨0⟩) =
          k (a, ⟨0⟩) := by
        rw [← Category.assoc, hnat', Category.assoc]; rfl
      exact h2.symm.trans h1
    · have h1 := congrArg (fun m : realCatProd A.obj B.obj ⟶ W.obj ↦ m (a, ⟨1⟩)) hf_B
      have hnat := realCatSubProdIso_naturality_right hS A iB
      have hnat' : (realCatSubProdIso hS A B).inv ≫ (A ◁ iB).hom =
          realCatProdLift (realCatProdFst A.obj B.obj) (realCatProdSnd A.obj B.obj ≫ iB.hom) ≫
            (realCatSubProdIso hS A D).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hnat
      have h2 : ((realCatSubProdIso hS A B).inv ≫ (A ◁ iB).hom ≫ fAD.hom) (a, ⟨1⟩) =
          k (a, ⟨1⟩) := by
        rw [← Category.assoc, hnat', Category.assoc]; rfl
      exact h2.symm.trans h1
    · have h1 := congrArg (fun m : realCatProd A.obj C.obj ⟶ W.obj ↦ m (a, ⟨1⟩)) hf_C
      have hnat := realCatSubProdIso_naturality_right hS A iC
      have hnat' : (realCatSubProdIso hS A C).inv ≫ (A ◁ iC).hom =
          realCatProdLift (realCatProdFst A.obj C.obj) (realCatProdSnd A.obj C.obj ≫ iC.hom) ≫
            (realCatSubProdIso hS A D).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hnat
      have h2 : ((realCatSubProdIso hS A C).inv ≫ (A ◁ iC).hom ≫ fAD.hom) (a, ⟨1⟩) =
          k (a, ⟨2⟩) := by
        rw [← Category.assoc, hnat', Category.assoc]; rfl
      exact h2.symm.trans h1
  have hle := RealCat.hom_map_le k (⟨0⟩, ⟨0⟩) (⟨1⟩, ⟨2⟩)
  rw [hk_pt, hk_pt] at hle
  change r ⊓ T u v ≤ T (u ⊓ r) v ⊔ T (v ⊓ r) u at hle
  rwa [inf_comm] at hle

/-- Square-idempotence $K \subseteq M$ from infimum distributivity in $K$. -/
lemma subset_squareIdemSet_of_inf_distrib {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K)
    (h3 : ∀ ⦃u v r : I⦄, u ∈ K → v ∈ K → r ∈ K → T u v ⊓ r = T (u ⊓ r) v ⊔ T (v ⊓ r) u) :
    K ⊆ squareIdemSet T := by
  intro a ha
  have h := h3 ha ha (hK.2.2 ha ha)
  rw [inf_idem, inf_eq_right.mpr (T.le_left a a), sup_idem] at h
  change T (T a a) (T a a) = T a a
  calc
    T (T a a) (T a a) = T (T (T a a) a) a := (T.assoc _ _ _).symm
    _ = T (T a a) a := congrArg (fun z ↦ T z a) h.symm
    _ = T a a := h.symm

/-- When $T$ is continuous and $K \subseteq M$, every $K$-category satisfies
`IsExponentiableCondition K A`, hence $K\text{-}\mathbf{Cat}$ is cartesian closed
(`MonoidalClosed`). -/
theorem isExponentiableCondition_of_subset_squareIdemSet {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hKM : K ⊆ squareIdemSet T) (A : RealCat.{u} T) :
    IsExponentiableCondition K A := by
  intro u v hu hv x y
  by_cases hIdem : ∃ p ∈ idemSet T, p ∈ Set.uIcc u v
  · rcases hIdem with ⟨p, hp, hpuv⟩
    rcases le_total u v with huv | hvu
    · refine le_iSup_of_le y ?_
      rw [A.refl y, show (1 : I) = ⊤ from rfl, inf_top_eq]
      rw [Set.uIcc_of_le huv] at hpuv
      rw [apply_eq_left_of_mem_idemSet_between hT hp hpuv.1 hpuv.2,
        apply_eq_left_of_mem_idemSet_between hT hp (inf_le_left.trans hpuv.1) hpuv.2]
    · refine le_iSup_of_le x ?_
      rw [A.refl x, show (1 : I) = ⊤ from rfl, inf_top_eq]
      rw [Set.uIcc_of_ge hvu] at hpuv
      rw [T.comm u v, apply_eq_left_of_mem_idemSet_between hT hp hpuv.1 hpuv.2,
        T.comm u (v ⊓ A.homVal x y),
        apply_eq_left_of_mem_idemSet_between hT hp (inf_le_left.trans hpuv.1) hpuv.2]
  · refine le_iSup_of_le y ?_
    rw [A.refl y, show (1 : I) = ⊤ from rfl, inf_top_eq]
    push Not at hIdem
    have huN : u ∉ idemSet T := fun huI ↦ hIdem u huI Set.left_mem_uIcc
    rcases exists_archimedeanBlock_of_not_mem_idemSet hT huN with ⟨B, huB⟩
    have hvB : v ∈ Set.Ioo B.fst B.snd := by
      refine ⟨lt_of_not_ge fun hvb ↦ ?_, lt_of_not_ge fun hbv ↦ ?_⟩
      · exact hIdem B.fst B.fst_mem_idemSet
          (Set.uIcc_of_ge (hvb.trans huB.1.le) ▸ ⟨hvb, huB.1.le⟩)
      · exact hIdem B.snd B.snd_mem_idemSet
          (Set.uIcc_of_le (huB.2.le.trans hbv) ▸ ⟨huB.2.le, hbv⟩)
    rw [mul_eq_fst_of_mem_archimedeanBlock_of_mem_squareIdemSet huB hvB (hKM hu) (hKM hv)]
    rcases le_total B.fst (A.homVal x y) with hpr | hrp
    · rw [inf_eq_left.mpr hpr]
      exact (apply_eq_left_of_mem_idemSet_between hT B.fst_mem_idemSet
        le_rfl hvB.1.le).symm.trans_le (T.mono (le_inf huB.1.le hpr) le_rfl)
    · rw [inf_eq_right.mpr hrp, inf_eq_right.mpr (hrp.trans huB.1.le),
        apply_eq_left_of_mem_idemSet_between hT B.fst_mem_idemSet hrp hvB.1.le]

/-- `MonoidalClosed` structure on `(KCat.{u} T K).FullSubcategory` whenever $T$ is continuous and
$K \subseteq M$. -/
@[instance_reducible]
noncomputable def kCat_monoidalClosed_of_subset_squareIdemSet {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) (hKM : K ⊆ squareIdemSet T) :
    let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
    MonoidalClosed (KCat.{u} T K).FullSubcategory := by
  let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
  exact
    { closed := fun A ↦
        kCatClosedOfIsExponentiableCondition hK A
          (isExponentiableCondition_of_subset_squareIdemSet hT hKM A.obj) }

/-- For a continuous t-norm $T$ and a complete subquantale $(K, T, 1)$ of $([0, 1], T, 1)$, the
following four statements are equivalent:
(1) $K\text{-}\mathbf{Cat}$ is cartesian closed;
(2) $[0, 1]\text{-}\mathbf{Cat}_{K_\Delta}$ is cartesian closed;
(3) $(u \mathbin{\&} v) \wedge r = ((u \wedge r) \mathbin{\&} v) \vee ((v \wedge r) \mathbin{\&} u)$
    for all $u, v, r \in K$;
(4) $a \mathbin{\&} a$ is idempotent for all $a \in K$ ($K \subseteq M$). -/
theorem kCat_cartesianClosed_tfae {T : TNorm} (hT : IsContinuousTNorm T) {K : Set I}
    (hK : IsCompleteSubquantale T K) :
    List.TFAE
      [(let : Fact (IsCompleteSubquantale T K) := ⟨hK⟩
        Nonempty (MonoidalClosed (KCat.{u} T K).FullSubcategory)),
       (let : Fact (IsSuitableSubset T (diagSet K)) := ⟨isSuitableSubset_diagSet hK⟩
        Nonempty (MonoidalClosed (RealCatSub.{u} T (diagSet K)))),
       ∀ ⦃u v r : I⦄, u ∈ K → v ∈ K → r ∈ K → T u v ⊓ r = T (u ⊓ r) v ⊔ T (v ⊓ r) u,
       ∀ a ∈ K, T a a ∈ idemSet T] := by
  tfae_have 1 → 2 := fun ⟨hCC⟩ ↦
    ⟨realCatSubMonoidalClosedOfSubset (isSuitableSubset_diagSet hK) (isSuitableSubset_prod hK)
      (fun p ⟨hp, hm⟩ ↦ ⟨hm, hp ▸ hm⟩) (realCatSubProdMonoidalClosedOfKCat hK hCC)⟩
  tfae_have 2 → 3 := fun ⟨hCC⟩ ↦ inf_distrib_of_realCatSubDiag_monoidalClosed hK hCC
  tfae_have 3 → 4 := fun h3 ↦ subset_squareIdemSet_of_inf_distrib hK h3
  tfae_have 4 → 1 := fun h4 ↦ ⟨kCat_monoidalClosed_of_subset_squareIdemSet hT hK h4⟩
  tfae_finish

end Theorem46

section Theorem47AndRemark48

universe u

/-- Equivalence transfer from `MonoidalClosed (KCat.{u} T K).FullSubcategory` to
`MonoidalClosed P.FullSubcategory` when $P = [0, 1]\text{-}\mathbf{Cat}_S$ for a suitable subset
$S \subseteq M^2$. -/
@[instance_reducible]
noncomputable def monoidalClosedOfSuitableSubsetSquareIdem {T : TNorm} (hT : IsContinuousTNorm T)
    {S : Set (I × I)} (hS : IsSuitableSubset T S)
    (hSM : S ⊆ squareIdemSet T ×ˢ squareIdemSet T) :
    let : CartesianMonoidalCategory (realCatSubconstruct.{u} T S).FullSubcategory :=
      cartesianMonoidalCategoryOfIsStableSubconstruct (isStableSubconstruct_realCatSubconstruct hS)
    MonoidalClosed (realCatSubconstruct.{u} T S).FullSubcategory := by
  have hM := isCompleteSubquantale_squareIdemSet hT
  have hCCM := kCat_monoidalClosed_of_subset_squareIdemSet.{u} hT hM Set.Subset.rfl
  exact realCatSubMonoidalClosedOfSubset hS (isSuitableSubset_prod hM) hSM
    (realCatSubProdMonoidalClosedOfKCat hM hCCM)

@[instance_reducible]
private noncomputable def monoidalClosed_congr_property {T : TNorm}
    {P Q : ObjectProperty (RealCat.{u} T)} (hPQ : P = Q)
    (hP : IsStableSubconstruct (realCatForget.{u} T) P)
    (hQ : IsStableSubconstruct (realCatForget.{u} T) Q)
    (hCC : let : CartesianMonoidalCategory P.FullSubcategory :=
        cartesianMonoidalCategoryOfIsStableSubconstruct hP
      MonoidalClosed P.FullSubcategory) :
    let : CartesianMonoidalCategory Q.FullSubcategory :=
      cartesianMonoidalCategoryOfIsStableSubconstruct hQ
    MonoidalClosed Q.FullSubcategory := by
  subst hPQ
  exact hCC

/-- For a continuous t-norm $T$, a stable subconstruct `P` of `[0, 1]-Cat` is cartesian closed if
and only if there exists a suitable subset $S \subseteq M^2$ such that
$P = [0, 1]\text{-}\mathbf{Cat}_S$. -/
theorem isCartesianClosed_stableSubconstruct_iff {T : TNorm} (hT : IsContinuousTNorm T)
    {P : ObjectProperty (RealCat.{u} T)} (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    (let : CartesianMonoidalCategory P.FullSubcategory :=
        cartesianMonoidalCategoryOfIsStableSubconstruct hP;
      Nonempty (MonoidalClosed P.FullSubcategory)) ↔
      ∃ S : Set (I × I), IsSuitableSubset T S ∧ S ⊆ squareIdemSet T ×ˢ squareIdemSet T ∧
        P = realCatSubconstruct.{u} T S := by
  constructor
  · rintro ⟨hCC⟩
    let S := subconstructTwoPointSet P
    have hS : IsSuitableSubset T S := isSuitableSubset_subconstructTwoPointSet hP
    have hPS : P = realCatSubconstruct.{u} T S := eq_realCatSubconstruct_subconstructTwoPointSet hP
    let K : Set I := { p : I | (p, p) ∈ S }
    have hpair_mem {p q : I} (hpq : (p, q) ∈ S) : p ∈ K ∧ q ∈ K := by
      have hqp : (q, p) ∈ S := hS.swap_mem hpq
      rcases le_total p q with hle | hge
      · have hp : (p, p) = (p, q) ⊓ (q, p) := Prod.ext (inf_eq_left.mpr hle).symm
          (inf_eq_right.mpr hle).symm
        have hq : (q, q) = (p, q) ⊔ (q, p) := Prod.ext (sup_eq_right.mpr hle).symm
          (sup_eq_left.mpr hle).symm
        refine ⟨?_, ?_⟩
        · change (p, p) ∈ S; rw [hp]; exact hS.inf_mem hpq hqp
        · change (q, q) ∈ S; rw [hq]; exact hS.sup_mem hpq hqp
      · have hq : (q, q) = (p, q) ⊓ (q, p) := Prod.ext (inf_eq_right.mpr hge).symm
          (inf_eq_left.mpr hge).symm
        have hp : (p, p) = (p, q) ⊔ (q, p) := Prod.ext (sup_eq_left.mpr hge).symm
          (sup_eq_right.mpr hge).symm
        refine ⟨?_, ?_⟩
        · change (p, p) ∈ S; rw [hp]; exact hS.sup_mem hpq hqp
        · change (q, q) ∈ S; rw [hq]; exact hS.inf_mem hpq hqp
    have hK : IsCompleteSubquantale T K := by
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun a b ha hb ↦ hS.tnorm_mem ha hb⟩
      · let u : Set (I × I) := (fun p ↦ (p, p)) '' t
        have huS : u ⊆ S := by rintro _ ⟨p, hpt, rfl⟩; exact ht hpt
        have heq : sSup u = (sSup t, sSup t) := by
          apply Prod.ext
          · rw [Prod.fst_sSup]; congr 1; ext x
            exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩; cases hy; exact hp,
              fun hx ↦ ⟨(x, x), ⟨x, hx, rfl⟩, rfl⟩⟩
          · rw [Prod.snd_sSup]; congr 1; ext x
            exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩; cases hy; exact hp,
              fun hx ↦ ⟨(x, x), ⟨x, hx, rfl⟩, rfl⟩⟩
        change (sSup t, sSup t) ∈ S
        rw [← heq]
        exact hS.sSup_mem huS
      · let u : Set (I × I) := (fun p ↦ (p, p)) '' t
        have huS : u ⊆ S := by rintro _ ⟨p, hpt, rfl⟩; exact ht hpt
        have heq : sInf u = (sInf t, sInf t) := by
          apply Prod.ext
          · rw [Prod.fst_sInf]; congr 1; ext x
            exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩; cases hy; exact hp,
              fun hx ↦ ⟨(x, x), ⟨x, hx, rfl⟩, rfl⟩⟩
          · rw [Prod.snd_sInf]; congr 1; ext x
            exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩; cases hy; exact hp,
              fun hx ↦ ⟨(x, x), ⟨x, hx, rfl⟩, rfl⟩⟩
        change (sInf t, sInf t) ∈ S
        rw [← heq]
        exact hS.sInf_mem huS
    have hCCS' : (let : Fact (IsSuitableSubset T S) := ⟨hS⟩
        MonoidalClosed (RealCatSub.{u} T S)) :=
      monoidalClosed_congr_property hPS hP (isStableSubconstruct_realCatSubconstruct hS) hCC
    have hDiagSub : diagSet K ⊆ S := fun ⟨a, b⟩ ⟨hab, haK⟩ ↦ by
      dsimp at hab haK; exact hab ▸ haK
    have hCCDiag : (let : Fact (IsSuitableSubset T (diagSet K)) := ⟨isSuitableSubset_diagSet hK⟩
        MonoidalClosed (RealCatSub.{u} T (diagSet K))) :=
      realCatSubMonoidalClosedOfSubset (isSuitableSubset_diagSet hK) hS hDiagSub hCCS'
    have hKM : K ⊆ squareIdemSet T :=
      subset_squareIdemSet_of_inf_distrib hK
        (inf_distrib_of_realCatSubDiag_monoidalClosed hK hCCDiag)
    exact ⟨S, hS, fun ⟨p, q⟩ hpq ↦ ⟨hKM (hpair_mem hpq).1, hKM (hpair_mem hpq).2⟩, hPS⟩
  · rintro ⟨S, hS, hSM, rfl⟩
    exact ⟨monoidalClosedOfSuitableSubsetSquareIdem hT hS hSM⟩

/-- Greatest-element characterization: $M\text{-}\mathbf{Cat}$ (`KCat.{u} T (squareIdemSet T)`)
is the greatest cartesian closed stable subconstruct of `[0, 1]-Cat`. -/
theorem isGreatest_cartesianClosed_stableSubconstruct {T : TNorm} (hT : IsContinuousTNorm T) :
    IsGreatest
      { P : ObjectProperty (RealCat.{u} T) |
        ∃ hP : IsStableSubconstruct (realCatForget.{u} T) P,
          let : CartesianMonoidalCategory P.FullSubcategory :=
            cartesianMonoidalCategoryOfIsStableSubconstruct hP
          Nonempty (MonoidalClosed P.FullSubcategory) }
      (KCat.{u} T (squareIdemSet T)) := by
  have hM := isCompleteSubquantale_squareIdemSet hT
  have hSM : IsSuitableSubset T (squareIdemSet T ×ˢ squareIdemSet T) := isSuitableSubset_prod hM
  have hStabM : IsStableSubconstruct (realCatForget.{u} T) (KCat.{u} T (squareIdemSet T)) :=
    realCatSubconstruct_prod T (squareIdemSet T) ▸ isStableSubconstruct_realCatSubconstruct hSM
  refine ⟨⟨hStabM, (isCartesianClosed_stableSubconstruct_iff hT hStabM).mpr
    ⟨_, hSM, Set.Subset.rfl, (realCatSubconstruct_prod T (squareIdemSet T)).symm⟩⟩, ?_⟩
  rintro P ⟨hP, hCC⟩
  obtain ⟨S, _, hSubM, rfl⟩ := (isCartesianClosed_stableSubconstruct_iff hT hP).mp hCC
  exact fun A hA x y ↦ (hSubM (hA x y)).1

/-- For the Gödel t-norm $T_{\mathrm{G}} = \wedge$, $M = [0, 1]$ and `RealCat.{u} TNorm.godel`
itself is cartesian closed (`MonoidalClosed`). -/
noncomputable instance instMonoidalClosedRealCatGodel :
    MonoidalClosed (RealCat.{u} TNorm.godel) where
  closed A :=
    let hU : IsCompleteSubquantale TNorm.godel (Set.univ : Set I) :=
      squareIdemSet_godel ▸ isCompleteSubquantale_squareIdemSet isContinuousTNorm_godel
    let hExp : IsExponentiableCondition (Set.univ : Set I) A :=
      isExponentiableCondition_of_subset_squareIdemSet isContinuousTNorm_godel
        (by rw [squareIdemSet_godel]) A
    { rightAdj :=
        { obj := fun B ↦ powerRealCat hU A B (fun _ _ ↦ trivial) hExp
          map := fun {B₁ B₂} h ↦
            ⟨fun (g : A ⟶ B₁) ↦ g ≫ h, fun (g₁ g₂ : A ⟶ B₁) ↦ le_iInf fun x ↦ le_iInf fun y ↦
              (inf_le_iff_le_godelResid _ _ _).mp
                ((inf_powerHomVal_le g₁ g₂ x y).trans (RealCat.hom_map_le h (g₁ x) (g₂ y)))⟩ }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Z Y ↦
            { toFun := fun f ↦ powerRealCatCurry hU (fun _ _ ↦ trivial) hExp f
              invFun := fun g ↦ realCatProdLift (realCatProdFst A Z) (realCatProdSnd A Z ≫ g) ≫
                powerRealCatEv hU A Y (fun _ _ ↦ trivial) hExp
              left_inv := fun _ ↦ RealCat.hom_ext fun _ ↦ rfl
              right_inv := fun _ ↦ RealCat.hom_ext fun _ ↦ RealCat.hom_ext fun _ ↦ rfl }
          homEquiv_naturality_left_symm := fun _ _ ↦ RealCat.hom_ext fun _ ↦ rfl
          homEquiv_naturality_right := fun _ _ ↦
            RealCat.hom_ext fun _ ↦ RealCat.hom_ext fun _ ↦ rfl } }

/-- For the product t-norm $T_{\mathrm{P}}$, $\mathbf{POrd}$ (`preordSubconstruct TNorm.product`)
is the greatest cartesian closed stable subconstruct of `RealCat.{u} TNorm.product`, and
corresponds under `realCatProductEquivGMet` to the $\{0, \infty\}$ generalized metric spaces in
$\mathbf{GMet}$. -/
theorem isGreatest_cartesianClosed_product :
    IsGreatest
      { P : ObjectProperty (RealCat.{u} TNorm.product) |
        ∃ hP : IsStableSubconstruct (realCatForget.{u} TNorm.product) P,
          let : CartesianMonoidalCategory P.FullSubcategory :=
            cartesianMonoidalCategoryOfIsStableSubconstruct hP
          Nonempty (MonoidalClosed P.FullSubcategory) }
      (preordSubconstruct.{u} TNorm.product) := by
  have h := isGreatest_cartesianClosed_stableSubconstruct.{u} isContinuousTNorm_product
  rwa [squareIdemSet_product, kCat_zero_one_eq_preordSubconstruct] at h

/-- Equivalence between $\mathbf{POrd}$ and the $\{0, \infty\}$-valued generalized metric spaces in
$\mathbf{GMet}$. -/
def gMetZeroTopSubconstruct : ObjectProperty GenMetricSpace.{u} :=
  fun X ↦ ∀ x y : X.carrier, X.dist x y = 0 ∨ X.dist x y = ⊤

lemma gMetZeroTopSubconstruct_iff_preordSubconstruct (X : GenMetricSpace.{u}) :
    gMetZeroTopSubconstruct.{u} X ↔
      preordSubconstruct.{u} TNorm.product (gMetToRealCatProduct.{u}.obj X) := by
  refine forall₂_congr fun x y ↦ ?_
  change (X.dist x y = 0 ∨ X.dist x y = ⊤) ↔
    (ennrealNegExp (X.dist x y) = 0 ∨ ennrealNegExp (X.dist x y) = 1)
  constructor
  · rintro (h0 | htop)
    · exact Or.inr (by rw [h0, ennrealNegExp_zero])
    · exact Or.inl (by rw [htop, ennrealNegExp_top])
  · rintro (h0 | h1)
    · right
      have := congrArg unitIntervalNegLog h0
      rwa [unitIntervalNegLog_ennrealNegExp, unitIntervalNegLog_zero] at this
    · left
      have := congrArg unitIntervalNegLog h1
      rwa [unitIntervalNegLog_ennrealNegExp, unitIntervalNegLog_one] at this

/-- For the Łukasiewicz t-norm $T_{\mathrm{L}}$, both $\mathsf{L}_3\text{-}\mathbf{Cat}$ and
$M\text{-}\mathbf{Cat}$ are cartesian closed stable subconstructs, with
$\mathsf{L}_3\text{-}\mathbf{Cat} < M\text{-}\mathbf{Cat}$ strictly. -/
theorem lukasiewiczThree_lt_squareIdem_kCat :
    KCat.{u} TNorm.lukasiewicz lukasiewiczThreeSet <
      KCat.{u} TNorm.lukasiewicz (squareIdemSet TNorm.lukasiewicz) := by
  refine lt_of_le_of_ne
    (fun A hA x y ↦ lukasiewiczThreeSet_subset_squareIdemSet (hA x y)) fun hEq ↦ ?_
  let q : I := ⟨1 / 4, by norm_num⟩
  have hqM : q ∈ squareIdemSet TNorm.lukasiewicz := by
    rw [squareIdemSet_lukasiewicz]; exact Or.inl ⟨nonneg', Subtype.coe_le_coe.mp (by norm_num)⟩
  have hA_M : KCat.{u} TNorm.lukasiewicz (squareIdemSet TNorm.lukasiewicz)
      (twoPointRealCat.{u} TNorm.lukasiewicz q q) :=
    kCat_twoPointRealCat (isCompleteSubquantale_squareIdemSet isContinuousTNorm_lukasiewicz) hqM hqM
  have hA_L3 : KCat.{u} TNorm.lukasiewicz lukasiewiczThreeSet
      (twoPointRealCat.{u} TNorm.lukasiewicz q q) := hEq ▸ hA_M
  have hqL3 : q ∈ lukasiewiczThreeSet := hA_L3 ⟨0⟩ ⟨1⟩
  rw [mem_lukasiewiczThreeSet_iff] at hqL3
  rcases hqL3 with h | h | h <;>
    { have hv := congrArg Subtype.val h; norm_num [q, Set.Icc.coe_zero, Set.Icc.coe_one] at hv }

/-- Whenever a continuous t-norm $T$ has a Łukasiewicz Archimedean block (e.g.,
`exampleOrdinalTNorm`), the complete subquantale $(M, T, 1)$ is *not* a frame (its monoid
operation does not coincide with $\wedge$), yet $M\text{-}\mathbf{Cat}$ is cartesian closed. -/
theorem not_mul_eq_inf_of_nonempty_lukasiewiczBlock {T : TNorm} (hT : IsContinuousTNorm T)
    (hne : Nonempty (LukasiewiczBlock T)) :
    ¬ (∀ x y : squareIdemSublattice T hT, T x.1 y.1 = (x ⊓ y : squareIdemSublattice T hT).1) ∧
    (let : Fact (IsCompleteSubquantale T (squareIdemSet T)) :=
        ⟨isCompleteSubquantale_squareIdemSet hT⟩;
      Nonempty (MonoidalClosed (KCat.{u} T (squareIdemSet T)).FullSubcategory)) := by
  refine ⟨fun hframe ↦ ?_,
    ⟨kCat_monoidalClosed_of_subset_squareIdemSet hT (isCompleteSubquantale_squareIdemSet hT)
      Set.Subset.rfl⟩⟩
  rcases hne with ⟨i⟩
  obtain ⟨φ, hφ⟩ := i.2
  let x : I := (φ ⟨1 / 2, by norm_num⟩ : I)
  have hx0 : (φ 0 : I) < x :=
    Subtype.mk_lt_mk.mp (φ.strictMono (Subtype.coe_lt_coe.mp (by norm_num)))
  obtain ⟨hxM, hxN⟩ := not_mem_idemSet_of_mem_Ioc_lukasiewiczBlock i φ hφ ⟨hx0, le_rfl⟩
  have heq := hframe ⟨x, hxM⟩ ⟨x, hxM⟩
  rw [inf_idem] at heq
  exact hxN heq

end Theorem47AndRemark48

end Papers.arxiv_2401_01071
