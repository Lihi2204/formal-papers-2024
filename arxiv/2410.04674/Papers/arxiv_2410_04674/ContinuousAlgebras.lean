module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Dexue Zhang, "The bounded ideal
   monad on the category of quasi-metric spaces and its algebras", arXiv:2410.04674,
   https://arxiv.org/abs/2410.04674v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.LocalDcpo
public import Papers.arxiv_2410_04674.BoundedIdealMonad
public import Papers.arxiv_2410_04674.ReflectiveCompletion

/-!
# Reflective Specialization for `qMet^↑` and Continuous `𝕁`-Algebras

This module completes the formalization of Kai Wang and Dexue Zhang, *"The bounded ideal monad on
the category of quasi-metric spaces and its algebras"* (`arXiv:2410.04674`), covering the reflective
specialization to `qMet^↑` in Section 4 (`main.tex`, lines 401 and 448) and all of Section 5
(`main.tex`, lines 458–492):

- **Reflective specialization to `QMetUp` (`qMet^↑`)**: equivalence `qMetTBoundedIdealEquivQMetUp`
  between `QMetT boundedIdealWeightClass` and `QMetUp`, reflector `boundedIdealUpReflector`,
  adjunction `boundedIdealUpAdjunction`, `CategoryTheory.Reflective` instance for
  `boundedIdealAlgebraToQMetUp`, and the Yoneda-completeness / local-Yoneda-completeness
  consequences of idempotent completion (`main.tex`, lines 401 and 448).
- **Continuous `𝕁`-algebras**: `IsContinuousJAlgebra` (`W ⊣ colim ⊣ y_X`), free-algebra
  continuity `isContinuousJAlgebra_boundedIdealSpace` (`main.tex`, lines 460–465).
- **The `𝒥`-below distributor `𝔴`**: `jColimMap`, `jBelowDist`, `jBelowDistributor`,
  characterization `isContinuousJAlgebra_iff_jBelowDist`, and interpolativity
  `jBelowDistributor_comp_self` (`𝔴 ∘ 𝔴 = 𝔴`, `main.tex`, lines 470–473).
- **Characterization via standardness and local domains** (`\label{local domain vs continuous alg}`,
  `main.tex`, lines 476–492): complete proof of
  `isContinuousJAlgebra_iff_isStandard_and_isLocalDomain` and the equivalence
  `wayBelow_formalBall_iff_jBelowDist` (`(x, r) ≪ (y, s) ↔ s + 𝔴(x, y) < r`).
- **Intended-domain `[Nontrivial]` separation witness**: `NatOrderQMet`, showing it is a
  nontrivial continuous `𝕁`-algebra (hence standard with a local-domain formal-ball poset) that
  is not Yoneda complete.

## Main declarations

* `Papers.arxiv_2410_04674.qMetTBoundedIdealEquivQMetUp`,
  `Papers.arxiv_2410_04674.boundedIdealUpReflector`,
  `Papers.arxiv_2410_04674.boundedIdealUpAdjunction`,
  `Papers.arxiv_2410_04674.instReflectiveBoundedIdealAlgebraToQMetUp`
* `Papers.arxiv_2410_04674.idealReflector_isYonedaComplete`,
  `Papers.arxiv_2410_04674.boundedIdealReflector_isLocalYonedaComplete`
* `Papers.arxiv_2410_04674.IsContinuousJAlgebra`,
  `Papers.arxiv_2410_04674.isContinuousJAlgebra_boundedIdealSpace`
* `Papers.arxiv_2410_04674.jColimMap`, `Papers.arxiv_2410_04674.jBelowDist`,
  `Papers.arxiv_2410_04674.jBelowDistributor`,
  `Papers.arxiv_2410_04674.isContinuousJAlgebra_iff_jBelowDist`,
  `Papers.arxiv_2410_04674.jBelowDistributor_comp_self`
* `Papers.arxiv_2410_04674.isContinuousJAlgebra_iff_isStandard_and_isLocalDomain`,
  `Papers.arxiv_2410_04674.wayBelow_formalBall_iff_jBelowDist`
* `Papers.arxiv_2410_04674.NatOrderQMet`,
  `Papers.arxiv_2410_04674.isContinuousJAlgebra_natOrderQMet`,
  `Papers.arxiv_2410_04674.not_isYonedaComplete_natOrderQMet`

## Source correspondence

* `main.tex`, Section 4 (lines 401 and 448) and Section 5
  (lines 458–492).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory Set

namespace Papers.arxiv_2410_04674

universe u v w

/-! ### Helper Lemmas on `ℝ≥0∞` Extrema and Enriched Adjunctions -/

private lemma exists_lt_of_iInf_lt_ennreal {ι : Type*} (f : ι → ℝ≥0∞) {b : ℝ≥0∞}
    (h : (⨅ i : ι, f i) < b) : ∃ i : ι, f i < b := by
  by_contra hnot
  push Not at hnot
  exact absurd (le_iInf hnot) (not_le_of_gt h)

private lemma isLeftAdjointMap_unique_left {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {L₁ L₂ : NonExpansiveMap X Y}
    {R : NonExpansiveMap Y X} (h₁ : IsLeftAdjointMap L₁ R) (h₂ : IsLeftAdjointMap L₂ R) :
    L₁ = L₂ := by
  ext1 x
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [isLeftAdjointMap_iff.mp h₁ x (L₂ x), ← isLeftAdjointMap_iff.mp h₂ x (L₂ x), qdist_self]
  · rw [isLeftAdjointMap_iff.mp h₂ x (L₁ x), ← isLeftAdjointMap_iff.mp h₁ x (L₁ x), qdist_self]

private lemma left_right_id_of_isIsometric {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {L : NonExpansiveMap X Y}
    {R : NonExpansiveMap Y X} (hLR : IsLeftAdjointMap L R) (hR : IsIsometric R) (y : Y) :
    L (R y) = y := by
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [isLeftAdjointMap_iff.mp hLR (R y) y, qdist_self]
  · have h := isLeftAdjointMap_iff.mp hLR (R y) (L (R y))
    rw [qdist_self, isIsometric_iff.mp hR y (L (R y))] at h
    exact h.symm

/-! ### Reflective Specialization for `𝕁-Alg ⥤ QMetUp` (`main.tex` lines 401 and 448) -/

/-- Equivalence between `QMetT boundedIdealWeightClass` and `QMetUp` (`main.tex`, line 401). -/
@[expose] noncomputable def qMetTBoundedIdealEquivQMetUp :
    QMetT boundedIdealWeightClass.{u} ≌ QMetUp.{u} where
  functor := qMetTBoundedIdealToQMetUp
  inverse := qMetUpToQMetTBoundedIdeal
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := QMetT.ofHom (NonExpansiveMap.id X) (preservesTColimits_id _ X)
        inv := QMetT.ofHom (NonExpansiveMap.id X) (preservesTColimits_id _ X)
        hom_inv_id := QMetT.hom_ext fun _ ↦ rfl
        inv_hom_id := QMetT.hom_ext fun _ ↦ rfl })
    fun _ ↦ QMetT.hom_ext fun _ ↦ rfl
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := QMetT.ofHom (NonExpansiveMap.id X) (preservesTColimits_id _ X)
        inv := QMetT.ofHom (NonExpansiveMap.id X) (preservesTColimits_id _ X)
        hom_inv_id := QMetT.hom_ext fun _ ↦ rfl
        inv_hom_id := QMetT.hom_ext fun _ ↦ rfl })
    fun _ ↦ QMetT.hom_ext fun _ ↦ rfl
  functor_unitIso_comp _ := QMetT.hom_ext fun _ ↦ rfl

@[simp]
theorem qMetTBoundedIdealEquivQMetUp_functor :
    qMetTBoundedIdealEquivQMetUp.{u}.functor = qMetTBoundedIdealToQMetUp.{u} := by rfl

@[simp]
theorem qMetTBoundedIdealEquivQMetUp_inverse :
    qMetTBoundedIdealEquivQMetUp.{u}.inverse = qMetUpToQMetTBoundedIdeal.{u} := by rfl

/-- Reflector functor `QMetUp ⥤ 𝕁-Alg` transporting `kappaReflector` across the equivalence
between `QMetT boundedIdealWeightClass` and `QMetUp` (`main.tex`, lines 401 and 448). -/
@[expose] noncomputable def boundedIdealUpReflector :
    QMetUp.{u} ⥤ boundedIdealMonad.{u}.Algebra :=
  qMetUpToQMetTBoundedIdeal ⋙
    kappaReflector boundedIdealWeightClass boundedIdealWeightClass_isSaturated

@[simp]
theorem boundedIdealUpReflector_obj_A (X : QMetUp.{u}) :
    (boundedIdealUpReflector.obj X).A = QMet.of (KappaSpace boundedIdealWeightClass.{u} X) := by
  rfl

@[simp]
theorem boundedIdealUpReflector_map_f {X Y : QMetUp.{u}} (f : X ⟶ Y) :
    (boundedIdealUpReflector.map f).f =
      QMet.ofHom (kappaFunctorMap boundedIdealWeightClass (QMetT.homToMap f)
        ((preservesTColimits_boundedIdeal_iff_ideal (QMetT.homToMap f)).mpr
          (QMetT.preservesTColimits f))) := by rfl

private noncomputable def qMetUpHomToBoundedT {X : QMetUp.{u}}
    {B : boundedIdealMonad.{u}.Algebra} (f : X ⟶ boundedIdealAlgebraToQMetUp.obj B) :
    qMetUpToQMetTBoundedIdeal.obj X ⟶
      (tAlgebraToQMetT boundedIdealWeightClass.{u} boundedIdealWeightClass_isSaturated).obj B :=
  QMetT.ofHom (QMetT.homToMap (T := idealWeightClass.{u}) f)
    ((preservesTColimits_boundedIdeal_iff_ideal _).mpr (QMetT.preservesTColimits f))

private noncomputable def boundedTHomToQMetUp {X : QMetUp.{u}}
    {B : boundedIdealMonad.{u}.Algebra}
    (h : qMetUpToQMetTBoundedIdeal.obj X ⟶
      (tAlgebraToQMetT boundedIdealWeightClass.{u} boundedIdealWeightClass_isSaturated).obj B) :
    X ⟶ boundedIdealAlgebraToQMetUp.obj B :=
  QMetT.ofHom (QMetT.homToMap (T := boundedIdealWeightClass.{u}) h)
    ((preservesTColimits_boundedIdeal_iff_ideal _).mp (QMetT.preservesTColimits h))

/-- Adjunction `boundedIdealUpReflector ⊣ boundedIdealAlgebraToQMetUp` witnessing that
`𝕁-Alg` is a reflective full subcategory of `qMet^↑` (`main.tex`, line 401). -/
noncomputable def boundedIdealUpAdjunction :
    boundedIdealUpReflector.{u} ⊣ boundedIdealAlgebraToQMetUp.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X B :=
        let κAdj := kappaAdjunction boundedIdealWeightClass.{u}
          boundedIdealWeightClass_isSaturated
        { toFun g := boundedTHomToQMetUp (κAdj.homEquiv (qMetUpToQMetTBoundedIdeal.obj X) B g)
          invFun f := (κAdj.homEquiv (qMetUpToQMetTBoundedIdeal.obj X) B).symm
            (qMetUpHomToBoundedT f)
          left_inv g := by
            have hEq : qMetUpHomToBoundedT (boundedTHomToQMetUp
                (κAdj.homEquiv (qMetUpToQMetTBoundedIdeal.obj X) B g)) =
                κAdj.homEquiv (qMetUpToQMetTBoundedIdeal.obj X) B g :=
              QMetT.hom_ext fun _ ↦ rfl
            change (κAdj.homEquiv (qMetUpToQMetTBoundedIdeal.obj X) B).symm _ = g
            rw [hEq]
            exact (κAdj.homEquiv (qMetUpToQMetTBoundedIdeal.obj X) B).left_inv g
          right_inv f := by
            apply QMetT.hom_ext; intro x
            exact congrArg (fun m ↦ QMetT.homToMap (T := boundedIdealWeightClass.{u}) m x)
              ((κAdj.homEquiv (qMetUpToQMetTBoundedIdeal.obj X) B).right_inv
                (qMetUpHomToBoundedT f)) }
      homEquiv_naturality_left_symm {X' X B} f g := by
        let κAdj := kappaAdjunction boundedIdealWeightClass.{u}
          boundedIdealWeightClass_isSaturated
        have hcomp : qMetUpHomToBoundedT (f ≫ g) =
            qMetUpToQMetTBoundedIdeal.map f ≫ qMetUpHomToBoundedT g :=
          QMetT.hom_ext fun _ ↦ rfl
        change (κAdj.homEquiv (qMetUpToQMetTBoundedIdeal.obj X') B).symm _ = _
        rw [hcomp]
        exact κAdj.homEquiv_naturality_left_symm (qMetUpToQMetTBoundedIdeal.map f) _
      homEquiv_naturality_right {X B B'} g k := by
        let κAdj := kappaAdjunction boundedIdealWeightClass.{u}
          boundedIdealWeightClass_isSaturated
        apply QMetT.hom_ext; intro x
        exact congrArg (fun m ↦ QMetT.homToMap (T := boundedIdealWeightClass.{u}) m x)
          (κAdj.homEquiv_naturality_right (X := qMetUpToQMetTBoundedIdeal.obj X) g k) }

@[simp]
theorem boundedIdealUpAdjunction_unit_app (X : QMetUp.{u}) :
    boundedIdealUpAdjunction.unit.app X =
      QMetT.ofHom (tMap boundedIdealWeightClass.{u} X)
        ((preservesTColimits_boundedIdeal_iff_ideal _).mp
          (tMap_preservesTColimits boundedIdealWeightClass.{u} X)) :=
  QMetT.hom_ext fun x ↦
    congrArg (fun m ↦ QMetT.homToMap (T := boundedIdealWeightClass.{u}) m x)
      (kappaAdjunction_unit_app boundedIdealWeightClass.{u}
        boundedIdealWeightClass_isSaturated (qMetUpToQMetTBoundedIdeal.obj X))

/-- The category of `𝕁`-algebras and homomorphisms is a reflective full subcategory of `QMetUp`
(`main.tex`, line 401). -/
noncomputable instance instReflectiveBoundedIdealAlgebraToQMetUp :
    CategoryTheory.Reflective boundedIdealAlgebraToQMetUp.{u} where
  L := boundedIdealUpReflector
  adj := boundedIdealUpAdjunction

/-- The reflector of `boundedIdealAlgebraToQMetUp` equals `boundedIdealUpReflector`. -/
theorem reflector_eq_boundedIdealUpReflector :
    reflector boundedIdealAlgebraToQMetUp.{u} = boundedIdealUpReflector.{u} := by rfl

/-- Applying the reflective completion to the class of ideals produces a Yoneda-complete
quasi-metric space (`main.tex`, line 448). -/
theorem idealReflector_isYonedaComplete (X : QMetT idealWeightClass.{u}) :
    IsYonedaComplete
      ((reflector (tAlgebraToQMetT idealWeightClass.{u} idealWeightClass_isSaturated)).obj X).A :=
  (isTCocomplete_ideal_iff_isYonedaComplete _).mp
    (WeightClass.algebra_isTCocomplete idealWeightClass idealWeightClass_isSaturated _)

/-- Applying the reflective completion to the class of bounded ideals produces a local
Yoneda-complete quasi-metric space (`main.tex`, line 448). -/
theorem boundedIdealReflector_isLocalYonedaComplete (X : QMetUp.{u}) :
    IsLocalYonedaComplete ((reflector boundedIdealAlgebraToQMetUp.{u}).obj X).A :=
  (isTCocomplete_boundedIdeal_iff_isLocalYonedaComplete _).mp
    (WeightClass.algebra_isTCocomplete boundedIdealWeightClass
      boundedIdealWeightClass_isSaturated _)

/-- The bounded-ideal reflection of any object in `QMetUp` is standard (`main.tex`, line 448). -/
theorem boundedIdealReflector_isStandard (X : QMetUp.{u}) :
    IsStandard ((reflector boundedIdealAlgebraToQMetUp.{u}).obj X).A :=
  ((isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete _).mp
    (WeightClass.algebra_isTCocomplete boundedIdealWeightClass
      boundedIdealWeightClass_isSaturated _)).1

/-- The formal-ball poset of the bounded-ideal reflection of any object in `QMetUp` is a local
dcpo (`main.tex`, line 448). -/
theorem boundedIdealReflector_isLocalDirectedComplete_formalBall (X : QMetUp.{u}) :
    Order.IsLocalDirectedComplete
      (FormalBall ((reflector boundedIdealAlgebraToQMetUp.{u}).obj X).A) :=
  ((isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete _).mp
    (WeightClass.algebra_isTCocomplete boundedIdealWeightClass
      boundedIdealWeightClass_isSaturated _)).2

/-! ### Continuous `𝕁`-Algebras (`main.tex` lines 458–465) -/

/-- A quasi-metric space `(X, d)` is a *continuous `𝕁`-algebra* if there exist non-expansive
enriched adjunctions `W ⊣ L ⊣ y_X` between `(X, d)` and `(𝒥 X, ρ_X)`
(`main.tex`, lines 460–463). -/
def IsContinuousJAlgebra (X : Type u) [QuasiMetricSpace X] : Prop :=
  ∃ (L : NonExpansiveMap (boundedIdealWeightClass.Space X) X)
    (W : NonExpansiveMap X (boundedIdealWeightClass.Space X)),
    IsLeftAdjointMap L (boundedIdealWeightClass.yonedaEmb X) ∧ IsLeftAdjointMap W L

@[simp, grind =]
theorem isContinuousJAlgebra_iff (X : Type u) [QuasiMetricSpace X] :
    IsContinuousJAlgebra X ↔
      ∃ (L : NonExpansiveMap (boundedIdealWeightClass.Space X) X)
        (W : NonExpansiveMap X (boundedIdealWeightClass.Space X)),
        IsLeftAdjointMap L (boundedIdealWeightClass.yonedaEmb X) ∧ IsLeftAdjointMap W L :=
  Iff.rfl

/-- Every continuous `𝕁`-algebra is `𝒥`-cocomplete (`main.tex`, lines 460–463). -/
theorem IsContinuousJAlgebra.isTCocomplete {X : Type u} [QuasiMetricSpace X]
    (h : IsContinuousJAlgebra X) :
    IsTCocomplete boundedIdealWeightClass.{u} X := by
  rcases h with ⟨L, _, hL, _⟩
  exact (WeightClass.isTCocomplete_iff_exists_leftAdjoint boundedIdealWeightClass X).mpr ⟨L, hL⟩

/-- When `L` is already a left adjoint to `boundedIdealWeightClass.yonedaEmb X`, `X` is a
continuous `𝕁`-algebra if and only if `L` itself admits a left adjoint
(`main.tex`, lines 460–463). -/
theorem isContinuousJAlgebra_iff_exists_leftAdjoint_of_leftAdjoint {X : Type u} [QuasiMetricSpace X]
    {L : NonExpansiveMap (boundedIdealWeightClass.Space X) X}
    (hL : IsLeftAdjointMap L (boundedIdealWeightClass.yonedaEmb X)) :
    IsContinuousJAlgebra X ↔
      ∃ W : NonExpansiveMap X (boundedIdealWeightClass.Space X), IsLeftAdjointMap W L := by
  constructor
  · rintro ⟨L', W, hL', hW⟩
    exact ⟨W, isLeftAdjointMap_unique_left hL' hL ▸ hW⟩
  · rintro ⟨W, hW⟩
    exact ⟨L, W, hL, hW⟩

/-- Direct characterization of continuity for an algebra `A : boundedIdealMonad.Algebra`:
`A.A` is a continuous `𝕁`-algebra if and only if its structure map `colim : 𝒥 A.A → A.A` admits a
left adjoint (`main.tex`, lines 460–463). -/
theorem isContinuousJAlgebra_algebra_iff (A : boundedIdealMonad.{u}.Algebra) :
    IsContinuousJAlgebra A.A ↔
      ∃ W : NonExpansiveMap A.A (boundedIdealWeightClass.Space A.A),
        IsLeftAdjointMap W
          (boundedIdealWeightClass.algebraStructMap boundedIdealWeightClass_isSaturated A) :=
  isContinuousJAlgebra_iff_exists_leftAdjoint_of_leftAdjoint
    (boundedIdealWeightClass.algebra_isLeftAdjoint boundedIdealWeightClass_isSaturated A)

/-- For every quasi-metric space `(X, d)`, the free `𝕁`-algebra `(𝒥 X, ρ_X)` is a continuous
`𝕁`-algebra via the Kock–Zöberlein adjunction string `𝒥 y_X ⊣ m_X ⊣ y_{𝒥 X}`
(`main.tex`, line 465). -/
theorem isContinuousJAlgebra_boundedIdealSpace (X : Type u) [QuasiMetricSpace X] :
    IsContinuousJAlgebra (boundedIdealWeightClass.Space X) :=
  ⟨boundedIdealWeightClass.mulMap boundedIdealWeightClass_isSaturated X,
    boundedIdealWeightClass.map (boundedIdealWeightClass.yonedaEmb X),
    WeightClass.mulMap_isLeftAdjoint boundedIdealWeightClass boundedIdealWeightClass_isSaturated X,
    WeightClass.map_yonedaEmb_isLeftAdjoint boundedIdealWeightClass
      boundedIdealWeightClass_isSaturated X⟩

/-! ### The `𝒥`-Below Distributor `𝔴` and Interpolativity (`main.tex` lines 470–473) -/

/-- The canonical colimit map `colim : 𝒥 X → X` on a `𝒥`-cocomplete quasi-metric space, left
adjoint to `boundedIdealWeightClass.yonedaEmb X` (`main.tex`, lines 461 and 470). -/
noncomputable def jColimMap (X : Type u) [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) :
    NonExpansiveMap (boundedIdealWeightClass.Space X) X :=
  Classical.choose ((WeightClass.isTCocomplete_iff_exists_leftAdjoint
    boundedIdealWeightClass.{u} X).mp hX)

/-- `jColimMap X hX` is left adjoint to `boundedIdealWeightClass.yonedaEmb X`. -/
theorem jColimMap_isLeftAdjoint (X : Type u) [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) :
    IsLeftAdjointMap (jColimMap X hX) (boundedIdealWeightClass.yonedaEmb X) :=
  Classical.choose_spec ((WeightClass.isTCocomplete_iff_exists_leftAdjoint
    boundedIdealWeightClass.{u} X).mp hX)

/-- Any left adjoint `L ⊣ y_X` coincides with `jColimMap X hX`. -/
theorem jColimMap_eq_of_isLeftAdjoint {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X)
    {L : NonExpansiveMap (boundedIdealWeightClass.Space X) X}
    (hL : IsLeftAdjointMap L (boundedIdealWeightClass.yonedaEmb X)) :
    L = jColimMap X hX :=
  isLeftAdjointMap_unique_left hL (jColimMap_isLeftAdjoint X hX)

/-- For every `φ : 𝒥 X`, `jColimMap X hX φ` is a colimit of `φ.toWeight`. -/
theorem isWeightColimit_jColimMap {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) (φ : boundedIdealWeightClass.Space X) :
    IsWeightColimit φ.toWeight (jColimMap X hX φ) :=
  (isWeightColimit_iff).mpr fun x ↦ by
    rw [isLeftAdjointMap_iff.mp (jColimMap_isLeftAdjoint X hX) φ x,
      WeightClass.qdist_space, WeightClass.yonedaEmb_apply]

/-- If `b` is a colimit of `φ.toWeight`, then `jColimMap X hX φ = b`. -/
theorem jColimMap_eq_of_isWeightColimit {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) {φ : boundedIdealWeightClass.Space X}
    {b : X} (hb : IsWeightColimit φ.toWeight b) :
    jColimMap X hX φ = b :=
  IsWeightColimit.unique (isWeightColimit_jColimMap hX φ) hb

/-- Left-inverse unit identity `jColimMap X hX (y_X x) = x` (`main.tex`, line 461). -/
@[simp]
theorem jColimMap_yonedaEmb (X : Type u) [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) (x : X) :
    jColimMap X hX (boundedIdealWeightClass.yonedaEmb X x) = x :=
  left_right_id_of_isIsometric (jColimMap_isLeftAdjoint X hX)
    (WeightClass.yonedaEmb_isIsometric boundedIdealWeightClass X) x

/-- The `𝒥`-below pairing `𝔴(x, y) = ⨆ φ ∈ 𝒥 X, (φ x ⊖ d(y, colim φ))` (`main.tex`, line 470). -/
noncomputable def jBelowDist {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) (x y : X) : ℝ≥0∞ :=
  ⨆ φ : boundedIdealWeightClass.Space X, (φ x - qdist y (jColimMap X hX φ))

theorem jBelowDist_def {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) (x y : X) :
    jBelowDist hX x y =
      ⨆ φ : boundedIdealWeightClass.Space X, (φ x - qdist y (jColimMap X hX φ)) := by rfl

/-- `jBelowDist hX` satisfies the distributor inequality (`main.tex`, line 470). -/
theorem isDistributor_jBelowDist {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) :
    IsDistributor (jBelowDist hX) := by
  rw [isDistributor_iff]
  intro x x' y y'
  rw [jBelowDist_def]
  refine iSup_le fun φ ↦ tsub_le_iff_right.mpr ?_
  have hφ_le : φ x ≤ jBelowDist hX x y + qdist y (jColimMap X hX φ) :=
    tsub_le_iff_right.mp (le_iSup
      (fun ψ : boundedIdealWeightClass.Space X ↦ ψ x - qdist y (jColimMap X hX ψ)) φ)
  calc
    φ x' ≤ φ x + qdist x' x := φ.toWeight.le_add_qdist x' x
    _ ≤ (jBelowDist hX x y + qdist y (jColimMap X hX φ)) + qdist x' x :=
      add_le_add hφ_le le_rfl
    _ ≤ (jBelowDist hX x y + (qdist y y' + qdist y' (jColimMap X hX φ))) + qdist x' x :=
      add_le_add (add_le_add le_rfl (qdist_triangle y y' (jColimMap X hX φ))) le_rfl
    _ = (qdist y y' + jBelowDist hX x y + qdist x' x) + qdist y' (jColimMap X hX φ) := by ac_rfl

/-- The `𝒥`-below distributor `𝔴 : (X, d) ⇸ (X, d)` (`main.tex`, line 470). -/
noncomputable def jBelowDistributor {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) : Distributor X X where
  toFun := jBelowDist hX
  isDistributor' := isDistributor_jBelowDist hX

@[simp]
theorem jBelowDistributor_apply {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) (x y : X) :
    jBelowDistributor hX x y = jBelowDist hX x y := by rfl

/-- For fixed `y : X`, `x ↦ jBelowDist hX x y` is a weight on `X` (`main.tex`, lines 470–471). -/
noncomputable def jBelowWeight {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) (y : X) : Weight X where
  toFun x := jBelowDist hX x y
  isWeight' := isWeight_iff.mpr fun x x' ↦ by
    have h := (jBelowDistributor hX).le_add x' x y y
    rw [jBelowDistributor_apply, jBelowDistributor_apply, qdist_self, zero_add] at h
    exact h

@[simp]
theorem jBelowWeight_apply {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) (y x : X) :
    jBelowWeight hX y x = jBelowDist hX x y := by rfl

/-- Lower bound `qdist x y ≤ jBelowDist hX x y` obtained by evaluating at the representable
bounded ideal `y_X y` (`main.tex`, line 470). -/
theorem qdist_le_jBelowDist {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) (x y : X) :
    qdist x y ≤ jBelowDist hX x y := by
  have hle := le_iSup
    (fun φ : boundedIdealWeightClass.Space X ↦ φ x - qdist y (jColimMap X hX φ))
    (boundedIdealWeightClass.yonedaEmb X y)
  change (boundedIdealWeightClass.yonedaEmb X y).toWeight x -
      qdist y (jColimMap X hX (boundedIdealWeightClass.yonedaEmb X y)) ≤
    jBelowDist hX x y at hle
  rwa [WeightClass.yonedaEmb_apply, Weight.rep_apply, jColimMap_yonedaEmb, qdist_self,
    tsub_zero] at hle

/-- A non-expansive map `W : X → 𝒥 X` is left adjoint to `jColimMap X hX` if and only if for
every `y : X`, `(W y).toWeight = jBelowWeight hX y` and `y` is a colimit of `(W y).toWeight`
(`main.tex`, line 471). -/
theorem isLeftAdjointMap_jColimMap_iff {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X)
    (W : NonExpansiveMap X (boundedIdealWeightClass.Space X)) :
    IsLeftAdjointMap W (jColimMap X hX) ↔
      ∀ y : X, (W y).toWeight = jBelowWeight hX y ∧ IsWeightColimit (W y).toWeight y := by
  constructor
  · intro hWL y
    have hW_eq : (W y).toWeight = jBelowWeight hX y := by
      ext x
      rw [jBelowWeight_apply]
      refine le_antisymm ?_ ?_
      · have hzero : qdist y (jColimMap X hX (W y)) = 0 := by
          rw [← isLeftAdjointMap_iff.mp hWL y (W y), qdist_self]
        refine (le_iSup
          (fun φ : boundedIdealWeightClass.Space X ↦ φ x - qdist y (jColimMap X hX φ))
          (W y)).trans_eq' ?_
        change (W y) x - qdist y (jColimMap X hX (W y)) = (W y) x
        rw [hzero, tsub_zero]
      · refine iSup_le fun φ ↦ tsub_le_iff_right.mpr ?_
        have hq : φ x - (W y) x ≤ qdist y (jColimMap X hX φ) := by
          rw [← isLeftAdjointMap_iff.mp hWL y φ, WeightClass.qdist_space, qdist_weight]
          exact le_iSup (fun z : X ↦ φ z - (W y) z) x
        exact le_tsub_add.trans ((add_le_add hq le_rfl).trans_eq (add_comm _ _))
    refine ⟨hW_eq, (isWeightColimit_iff).mpr fun z ↦ ?_⟩
    rw [← WeightClass.yonedaEmb_apply boundedIdealWeightClass X z, ← WeightClass.qdist_space,
      isLeftAdjointMap_iff.mp hWL y (boundedIdealWeightClass.yonedaEmb X z), jColimMap_yonedaEmb]
  · intro h
    rw [isLeftAdjointMap_iff]
    intro y φ
    obtain ⟨hW_eq, hW_col⟩ := h y
    refine le_antisymm ?_ ?_
    · rw [WeightClass.qdist_space, qdist_weight]
      refine iSup_le fun x ↦ tsub_le_iff_right.mpr ?_
      have hsub : φ x - qdist y (jColimMap X hX φ) ≤ jBelowDist hX x y :=
        le_iSup (fun ψ : boundedIdealWeightClass.Space X ↦ ψ x - qdist y (jColimMap X hX ψ)) φ
      have hwx : (W y).toWeight x = jBelowDist hX x y := by rw [hW_eq, jBelowWeight_apply]
      rw [hwx]
      exact le_tsub_add.trans ((add_le_add hsub le_rfl).trans_eq (add_comm _ _))
    · have hcol_y := (isWeightColimit_iff.mp hW_col) (jColimMap X hX φ)
      have hcol_φ : qdist φ.toWeight (Weight.rep (jColimMap X hX φ)) = 0 := by
        rw [← (isWeightColimit_iff.mp (isWeightColimit_jColimMap hX φ)) (jColimMap X hX φ),
          qdist_self]
      calc
        qdist y (jColimMap X hX φ)
            = qdist (W y).toWeight (Weight.rep (jColimMap X hX φ)) := hcol_y
        _ ≤ qdist (W y).toWeight φ.toWeight + qdist φ.toWeight (Weight.rep (jColimMap X hX φ)) :=
          qdist_triangle _ _ _
        _ = qdist (W y) φ := by rw [hcol_φ, add_zero, WeightClass.qdist_space]

/-- Whenever `W ⊣ jColimMap X hX`, we have `(W y) x = jBelowDist hX x y` (`main.tex`, line 471). -/
theorem eq_jBelowDist_of_isLeftAdjointMap {X : Type u} [QuasiMetricSpace X]
    {hX : IsTCocomplete boundedIdealWeightClass.{u} X}
    {W : NonExpansiveMap X (boundedIdealWeightClass.Space X)}
    (hWL : IsLeftAdjointMap W (jColimMap X hX)) (x y : X) :
    (W y) x = jBelowDist hX x y := by
  have h := ((isLeftAdjointMap_jColimMap_iff hX W).mp hWL y).1
  exact (congrArg (fun w : Weight X ↦ w x) h).trans (jBelowWeight_apply hX y x)

/-- Given `hX : IsTCocomplete boundedIdealWeightClass X`, `X` is a continuous `𝕁`-algebra if and
only if for every `y : X`, `jBelowWeight hX y` is a bounded ideal with colimit `y`
(`main.tex`, line 471). -/
theorem isContinuousJAlgebra_iff_jBelowDist_of_isTCocomplete {X : Type u} [QuasiMetricSpace X]
    (hX : IsTCocomplete boundedIdealWeightClass.{u} X) :
    IsContinuousJAlgebra X ↔
      ∀ y : X, IsBoundedIdeal (jBelowWeight hX y) ∧ IsWeightColimit (jBelowWeight hX y) y := by
  rw [isContinuousJAlgebra_iff_exists_leftAdjoint_of_leftAdjoint (jColimMap_isLeftAdjoint X hX)]
  constructor
  · rintro ⟨W, hWL⟩ y
    obtain ⟨hW_eq, hW_col⟩ := (isLeftAdjointMap_jColimMap_iff hX W).mp hWL y
    exact ⟨hW_eq ▸ mem_boundedIdealWeightClass_iff.mp (W y).mem, hW_eq ▸ hW_col⟩
  · intro h
    let W : NonExpansiveMap X (boundedIdealWeightClass.Space X) :=
      { toFun := fun y ↦ ⟨jBelowWeight hX y, mem_boundedIdealWeightClass_iff.mpr (h y).1⟩
        nonExpansive' := fun y₁ y₂ ↦ by
          rw [WeightClass.qdist_space, qdist_weight]
          refine iSup_le fun x ↦ tsub_le_iff_right.mpr ?_
          have hle := (jBelowDistributor hX).le_add x x y₁ y₂
          rw [jBelowDistributor_apply, jBelowDistributor_apply, qdist_self, add_zero] at hle
          exact hle }
    refine ⟨W, (isLeftAdjointMap_jColimMap_iff hX W).mpr fun y ↦ ⟨rfl, (h y).2⟩⟩

/-- A quasi-metric space `(X, d)` is a continuous `𝕁`-algebra if and only if it is `𝒥`-cocomplete
and for every `y : X`, the weight `jBelowWeight hX y` is a bounded ideal with colimit `y`
(`main.tex`, line 471). -/
theorem isContinuousJAlgebra_iff_jBelowDist (X : Type u) [QuasiMetricSpace X] :
    IsContinuousJAlgebra X ↔
      ∃ hX : IsTCocomplete boundedIdealWeightClass.{u} X,
        ∀ y : X, IsBoundedIdeal (jBelowWeight hX y) ∧ IsWeightColimit (jBelowWeight hX y) y :=
  ⟨fun hcont ↦ ⟨hcont.isTCocomplete,
    (isContinuousJAlgebra_iff_jBelowDist_of_isTCocomplete hcont.isTCocomplete).mp hcont⟩,
    fun ⟨hX, h⟩ ↦ (isContinuousJAlgebra_iff_jBelowDist_of_isTCocomplete hX).mpr h⟩

/-- **Interpolativity of `𝔴`** (`main.tex`, line 473): for a continuous `𝕁`-algebra `X`, the
`𝒥`-below distributor satisfies `𝔴 ∘ 𝔴 = 𝔴`. -/
theorem jBelowDistributor_comp_self {X : Type u} [QuasiMetricSpace X]
    (hcont : IsContinuousJAlgebra X) (hX : IsTCocomplete boundedIdealWeightClass.{u} X) :
    (jBelowDistributor hX).comp (jBelowDistributor hX) = jBelowDistributor hX := by
  obtain ⟨W, hWL⟩ := (isContinuousJAlgebra_iff_exists_leftAdjoint_of_leftAdjoint
    (jColimMap_isLeftAdjoint X hX)).mp hcont
  have hW_prop := (isLeftAdjointMap_jColimMap_iff hX W).mp hWL
  have hW_fix : ∀ z : X,
      W z = boundedIdealWeightClass.mulMap boundedIdealWeightClass_isSaturated X
        (boundedIdealWeightClass.map W (W z)) := by
    intro z
    have hcol_z : IsWeightedColimit (NonExpansiveMap.id X) (W z).toWeight z :=
      (isWeightColimit_iff_weightedColimit (W z).toWeight z).mp (hW_prop z).2
    have hcol_W : IsWeightedColimit W (W z).toWeight (W z) := by
      have hcomp : W.comp (NonExpansiveMap.id X) = W := by ext1 a; rfl
      simpa [hcomp] using isWeightedColimit_comp_of_isLeftAdjointMap hWL hcol_z
    have hcol_map : IsWeightColimit (boundedIdealWeightClass.map W (W z)).toWeight (W z) := by
      rw [WeightClass.map_apply, isWeightColimit_iff]
      exact hcol_W.qdist_eq
    have hcol_mul : IsWeightColimit (boundedIdealWeightClass.map W (W z)).toWeight
        (boundedIdealWeightClass.mulMap boundedIdealWeightClass_isSaturated X
          (boundedIdealWeightClass.map W (W z))) := by
      have hsat := WeightClass.isWeightColimit_space_of_isSaturated
        boundedIdealWeightClass_isSaturated X (boundedIdealWeightClass.map W (W z))
      have heq : (⟨Weight.colimWeight (Weight.pushforward (boundedIdealWeightClass.inclMap X)
              (boundedIdealWeightClass.map W (W z)).toWeight),
            boundedIdealWeightClass_isSaturated.colim_mem X
              (boundedIdealWeightClass.map W (W z))⟩ : boundedIdealWeightClass.Space X) =
          boundedIdealWeightClass.mulMap boundedIdealWeightClass_isSaturated X
            (boundedIdealWeightClass.map W (W z)) :=
        WeightClass.Space.ext
          (WeightClass.mulMap_apply boundedIdealWeightClass boundedIdealWeightClass_isSaturated
            X (boundedIdealWeightClass.map W (W z))).symm
      exact heq ▸ hsat
    exact IsWeightColimit.unique hcol_map hcol_mul
  ext x z
  rw [Distributor.comp_apply, jBelowDistributor_apply]
  have hxz_eq : jBelowDist hX x z =
      ⨅ φ : boundedIdealWeightClass.Space X,
        ((⨅ y : X, (qdist φ (W y) + jBelowDist hX y z)) + φ x) := by
    have hpt := congrArg (fun ψ : boundedIdealWeightClass.Space X ↦ ψ x) (hW_fix z)
    change (W z) x =
      (boundedIdealWeightClass.mulMap boundedIdealWeightClass_isSaturated X
        (boundedIdealWeightClass.map W (W z))).toWeight x at hpt
    rw [eq_jBelowDist_of_isLeftAdjointMap hWL x z, WeightClass.mulMap_apply,
      WeightClass.colimWeight_pushforward_incl_apply] at hpt
    refine hpt.trans (iInf_congr fun φ ↦ ?_)
    congr 1
    rw [WeightClass.map_apply, Weight.pushforward_apply]
    refine iInf_congr fun y ↦ ?_
    change qdist φ (W y) + (W z) y = qdist φ (W y) + jBelowDist hX y z
    rw [eq_jBelowDist_of_isLeftAdjointMap hWL y z]
  rw [hxz_eq]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun φ ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun y ↦ (iInf_le _ y).trans ?_
    rw [jBelowDistributor_apply, jBelowDistributor_apply]
    have hφx : jBelowDist hX x y ≤ qdist φ (W y) + φ x := by
      rw [← eq_jBelowDist_of_isLeftAdjointMap hWL x y, WeightClass.qdist_space, qdist_weight]
      exact le_tsub_add.trans
        (add_le_add (le_iSup (fun u : X ↦ (W y) u - φ u) x) le_rfl)
    exact (add_le_add le_rfl hφx).trans_eq (by ac_rfl)
  · refine le_iInf fun y ↦ (iInf_le _ (W y)).trans ?_
    rw [jBelowDistributor_apply, jBelowDistributor_apply,
      eq_jBelowDist_of_isLeftAdjointMap hWL x y]
    refine add_le_add ((iInf_le _ y).trans_eq ?_) le_rfl
    rw [qdist_self, zero_add]

/-! ### Continuous `𝕁`-Algebras via Standardness and Local Domains
(`\label{local domain vs continuous alg}`, `main.tex` lines 476–492) -/

private lemma isLUB_shift_idealSet_of_isWeightColimit {X : Type u} [QuasiMetricSpace X]
    {φ : Weight X} (hφ : IsIdealWeight φ) {b : X} (hb : IsWeightColimit φ b) (s : ℝ≥0) :
    (FormalBall.shift s '' idealSet φ).Nonempty ∧
      DirectedOn (· ≤ ·) (FormalBall.shift s '' idealSet φ) ∧
      IsLUB (FormalBall.shift s '' idealSet φ) ⟨b, s⟩ := by
  obtain ⟨hinf, hne, hdir⟩ := (isIdealWeight_iff_directed_idealSet φ).mp hφ
  have hq_le_φ : ∀ x : X, qdist x b ≤ φ x := fun x ↦ by
    have hzero : qdist φ (Weight.rep b) = 0 := by rw [← isWeightColimit_iff.mp hb b, qdist_self]
    rw [qdist_weight, ← nonpos_iff_eq_zero, iSup_le_iff] at hzero
    exact tsub_eq_zero_iff_le.mp (nonpos_iff_eq_zero.mp (by simpa [Weight.rep_apply] using hzero x))
  refine ⟨hne.image _, directedOn_image.mpr (hdir.mono fun _ _ h ↦ (FormalBall.shift s).monotone h),
    ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [FormalBall.shift_apply, FormalBall.le_iff, ENNReal.coe_add]
    exact (add_le_add ((hq_le_φ p.center).trans (mem_idealSet_iff.mp hp).le) le_rfl).trans_eq
      (add_comm _ _)
  · rintro ⟨z, u⟩ hzu
    have hu_le_s : u ≤ s := le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨a, ha⟩ := exists_lt_of_iInf_lt_ennreal _ (hinf ▸ ENNReal.coe_pos.mpr hε)
      simpa using FormalBall.radius_anti (hzu ⟨⟨a, ε⟩, mem_idealSet_iff.mpr ha, rfl⟩)
    have hadd_us : (u : ℝ≥0∞) + ((s - u : ℝ≥0) : ℝ≥0∞) = (s : ℝ≥0∞) := by
      exact_mod_cast add_tsub_cancel_of_le hu_le_s
    have hqz : qdist b z ≤ ((s - u : ℝ≥0) : ℝ≥0∞) := by
      rw [isWeightColimit_iff.mp hb z, qdist_weight]
      refine iSup_le fun a ↦ ?_
      by_cases ha_top : φ a = ⊤
      · simp [Weight.rep_apply, ha_top]
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        set r : ℝ≥0 := (φ a).toNNReal + ε
        have hr_eq : (r : ℝ≥0∞) = φ a + (ε : ℝ≥0∞) := by
          rw [ENNReal.coe_add, ENNReal.coe_toNNReal ha_top]
        have ha_mem : FormalBall.mk a r ∈ idealSet φ := by
          rw [mem_idealSet_iff, hr_eq]
          exact ENNReal.lt_add_right ha_top (ENNReal.coe_pos.mpr hε).ne'
        have hball := hzu ⟨⟨a, r⟩, ha_mem, rfl⟩
        rw [FormalBall.shift_apply, FormalBall.le_iff, ENNReal.coe_add, hr_eq, ← hadd_us] at hball
        have hball' : qdist a z + (u : ℝ≥0∞) ≤
            (φ a + (((s - u : ℝ≥0) : ℝ≥0∞) + (ε : ℝ≥0∞))) + (u : ℝ≥0∞) :=
          hball.trans_eq (by ac_rfl)
        rw [Weight.rep_apply]
        exact tsub_le_iff_left.mpr
          (((ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp hball').trans_eq (by ac_rfl))
    rw [FormalBall.le_iff]
    exact (add_le_add hqz le_rfl).trans_eq (by rw [add_comm ((s - u : ℝ≥0) : ℝ≥0∞) _, hadd_us])

private lemma isLUB_idealSet_of_isWeightColimit {X : Type u} [QuasiMetricSpace X]
    {φ : Weight X} (hφ : IsIdealWeight φ) {b : X} (hb : IsWeightColimit φ b) :
    (idealSet φ).Nonempty ∧ DirectedOn (· ≤ ·) (idealSet φ) ∧ IsLUB (idealSet φ) ⟨b, 0⟩ := by
  have h := isLUB_shift_idealSet_of_isWeightColimit hφ hb 0
  have himg : FormalBall.shift 0 '' idealSet φ = idealSet φ := by
    ext p
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by simpa [FormalBall.shift_apply] using hq,
      fun hp ↦ ⟨p, hp, by simp [FormalBall.shift_apply]⟩⟩
  rwa [himg] at h

private lemma formalBall_retract_le_iff {X : Type u} [QuasiMetricSpace X] {s : ℝ≥0}
    {p q : FormalBall X} (hp : s ≤ p.radius) (hq : s ≤ q.radius) :
    FormalBall.mk p.center (p.radius - s) ≤ ⟨q.center, q.radius - s⟩ ↔ p ≤ q := by
  rw [FormalBall.le_iff, FormalBall.le_iff]
  have hq' : ((q.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = q.radius := by
    exact_mod_cast tsub_add_cancel_of_le hq
  have hp' : ((p.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = p.radius := by
    exact_mod_cast tsub_add_cancel_of_le hp
  dsimp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd := add_le_add h (le_refl (s : ℝ≥0∞)); rwa [add_assoc, hq', hp'] at hadd
  · rw [← hp', ← hq', ← add_assoc] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp h

private lemma wayBelow_shift_of_isContinuousPreorder {X : Type u} [QuasiMetricSpace X]
    [Order.IsContinuousPreorder (FormalBall X)] {x y : X} {r : ℝ≥0}
    (hxy : Order.WayBelow (FormalBall.mk x r) (FormalBall.mk y 0)) (t : ℝ≥0) :
    Order.WayBelow (FormalBall.mk x (r + t)) (FormalBall.mk y t) := by
  set E : Set (FormalBall X) := { p : FormalBall X | Order.WayBelow p (FormalBall.mk y t) }
  have hE_ne := Order.IsContinuousPreorder.nonempty_wayBelow (FormalBall.mk y t)
  have hE_dir := Order.IsContinuousPreorder.directedOn_wayBelow (FormalBall.mk y t)
  have hE_lub := Order.IsContinuousPreorder.isLUB_wayBelow (FormalBall.mk y t)
  have ht_le : ∀ p ∈ E, t ≤ p.radius := fun p hp ↦
    FormalBall.radius_anti (Order.WayBelow.le_of_preorder hp)
  let retract : FormalBall X → FormalBall X := fun p ↦ ⟨p.center, p.radius - t⟩
  set E₀ : Set (FormalBall X) := retract '' E
  have hE₀_dir : DirectedOn (· ≤ ·) E₀ := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨k, hk, hpk, hqk⟩ := hE_dir p hp q hq
    exact ⟨retract k, ⟨k, hk, rfl⟩,
      (formalBall_retract_le_iff (ht_le p hp) (ht_le k hk)).mpr hpk,
      (formalBall_retract_le_iff (ht_le q hq) (ht_le k hk)).mpr hqk⟩
  have hE₀_lub : IsLUB E₀ ⟨y, 0⟩ := by
    refine ⟨?_, fun ⟨z, u⟩ hzu ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      simpa [retract, tsub_self] using
        (formalBall_retract_le_iff (ht_le p hp) le_rfl).mpr (Order.WayBelow.le_of_preorder hp)
    · have hzut : FormalBall.mk z (u + t) ∈ upperBounds E := fun p hp ↦ by
        have hret := FormalBall.le_iff.mp (hzu ⟨p, hp, rfl⟩)
        have hp' : ((p.radius - t : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞) = p.radius := by
          exact_mod_cast tsub_add_cancel_of_le (ht_le p hp)
        rw [FormalBall.le_iff]
        have hadd := add_le_add hret (le_refl (t : ℝ≥0∞))
        dsimp [retract] at hadd
        rw [add_assoc, ← ENNReal.coe_add, hp'] at hadd
        exact hadd
      have hle := FormalBall.le_iff.mp (hE_lub.2 hzut)
      rw [ENNReal.coe_add, ← add_assoc] at hle
      have h' : qdist y z + (u : ℝ≥0∞) + (t : ℝ≥0∞) ≤ 0 + (t : ℝ≥0∞) := by simpa using hle
      rw [FormalBall.le_iff]
      simpa using (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp h'
  obtain ⟨_, ⟨⟨w, a⟩, hwa, rfl⟩, hle⟩ :=
    (Order.wayBelow_iff.mp hxy) ⟨y, 0⟩ (hE_ne.image retract) hE₀_dir hE₀_lub le_rfl
  have hxa : FormalBall.mk x (r + t) ≤ ⟨w, a⟩ := by
    rw [FormalBall.le_iff] at hle ⊢
    dsimp [retract] at hle
    have ha' : ((a - t : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞) = a := by
      exact_mod_cast tsub_add_cancel_of_le (ht_le ⟨w, a⟩ hwa)
    have hadd := add_le_add hle (le_refl (t : ℝ≥0∞))
    rw [add_assoc, ha', ← ENNReal.coe_add] at hadd
    exact hadd
  exact hwa.mono hxa le_rfl

/-- **Way-below characterization on formal balls** (`\label{local domain vs continuous alg}`,
`main.tex` line 479): for a continuous `𝕁`-algebra `X`, `(x, r) ≪ (y, s)` in `FormalBall X` if
and only if `s + 𝔴(x, y) < r`. -/
theorem wayBelow_formalBall_iff_jBelowDist {X : Type u} [QuasiMetricSpace X]
    (hcont : IsContinuousJAlgebra X) (hX : IsTCocomplete boundedIdealWeightClass.{u} X)
    (x y : X) (r s : ℝ≥0) :
    Order.WayBelow (FormalBall.mk x r) (FormalBall.mk y s) ↔
      (s : ℝ≥0∞) + jBelowDist hX x y < (r : ℝ≥0∞) := by
  have hjb := (isContinuousJAlgebra_iff_jBelowDist_of_isTCocomplete hX).mp hcont y
  constructor
  · intro hwb
    obtain ⟨hne, hdir, hlub⟩ :=
      isLUB_shift_idealSet_of_isWeightColimit hjb.1.isIdealWeight hjb.2 s
    obtain ⟨_, ⟨⟨w, a⟩, hwa, rfl⟩, hle⟩ :=
      (Order.wayBelow_iff.mp hwb) ⟨y, s⟩ hne hdir hlub le_rfl
    rw [FormalBall.shift_apply, FormalBall.le_iff, ENNReal.coe_add] at hle
    have hsum_ne : (s : ℝ≥0∞) + qdist x w ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
      (lt_of_le_of_lt (le_self_add.trans hle) ENNReal.coe_lt_top).ne⟩
    calc
      (s : ℝ≥0∞) + jBelowDist hX x y
          = (s : ℝ≥0∞) + jBelowWeight hX y x := by rw [jBelowWeight_apply]
      _ ≤ (s : ℝ≥0∞) + (jBelowWeight hX y w + qdist x w) :=
        add_le_add le_rfl ((jBelowWeight hX y).le_add_qdist x w)
      _ = ((s : ℝ≥0∞) + qdist x w) + jBelowWeight hX y w := by ac_rfl
      _ < ((s : ℝ≥0∞) + qdist x w) + (a : ℝ≥0∞) :=
        ENNReal.add_lt_add_left hsum_ne (mem_idealSet_iff.mp hwa)
      _ = qdist x w + ((s : ℝ≥0∞) + (a : ℝ≥0∞)) := by ac_rfl
      _ ≤ (r : ℝ≥0∞) := hle
  · intro hlt D ⟨z, u⟩ hne hdir hlub hyu
    have hstd : IsStandard X :=
      ((isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete X).mp hX).1
    obtain ⟨hz_lim, hu_eq⟩ := (isLUB_formalBall_iff_of_isStandard hstd hne hdir).mp hlub
    have : IsDirectedIndex D := isDirectedIndex_of_directedOn hne hdir
    have hfc := isForwardCauchy_of_directed_formalBall hne hdir
    have hcol : IsWeightColimit (idealOfForwardCauchy (fun i : D ↦ i.1.center)) z :=
      (isYonedaLimit_iff_isWeightColimit_idealOfForwardCauchy hfc z).mp hz_lim
    let φ : boundedIdealWeightClass.Space X :=
      ⟨idealOfForwardCauchy (fun i : D ↦ i.1.center), mem_boundedIdealWeightClass_iff.mpr
        (isBoundedIdeal_iff.mpr
          ⟨isIdealWeight_idealOfForwardCauchy hfc, IsBoundedWeight.of_isWeightColimit hcol⟩)⟩
    have hj_eq : jColimMap X hX φ = z := jColimMap_eq_of_isWeightColimit hX hcol
    have hφ_le : φ x ≤ jBelowDist hX x y + qdist y z := tsub_le_iff_right.mp <| by
      rw [← hj_eq]
      exact le_iSup (fun ψ : boundedIdealWeightClass.Space X ↦ ψ x - qdist y (jColimMap X hX ψ)) φ
    have huφ_lt : (u : ℝ≥0∞) + φ x < (r : ℝ≥0∞) := calc
      (u : ℝ≥0∞) + φ x ≤ (u : ℝ≥0∞) + (jBelowDist hX x y + qdist y z) := add_le_add le_rfl hφ_le
      _ = jBelowDist hX x y + (qdist y z + (u : ℝ≥0∞)) := by ac_rfl
      _ ≤ jBelowDist hX x y + (s : ℝ≥0∞) := add_le_add le_rfl (FormalBall.le_iff.mp hyu)
      _ < (r : ℝ≥0∞) := by rwa [add_comm]
    have hφ_ne : φ x ≠ ⊤ := ne_top_of_lt ((le_add_self.trans_lt huφ_lt).trans ENNReal.coe_lt_top)
    set b : ℝ≥0 := (φ x).toNNReal
    have hb_eq : (b : ℝ≥0∞) = φ x := ENNReal.coe_toNNReal hφ_ne
    have hub_lt : u + b < r := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_add, hb_eq]; exact huφ_lt
    set δ : ℝ≥0 := (r - (u + b)) / 2
    have hδ_pos : 0 < δ := half_pos (tsub_pos_of_lt hub_lt)
    have : Nonempty D := hne.to_subtype
    obtain ⟨i₁, hi₁⟩ := exists_lt_of_ciInf_lt (by rw [← hu_eq]; exact lt_add_of_pos_right u hδ_pos)
    have hlt_φ : (⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist x j.1.center) <
        (b : ℝ≥0∞) + (δ : ℝ≥0∞) := by
      change (b : ℝ≥0∞) = idealOfForwardCauchy (fun i : D ↦ i.1.center) x at hb_eq
      rw [idealOfForwardCauchy_apply] at hb_eq
      rw [← hb_eq]
      exact ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.coe_pos.mpr hδ_pos).ne'
    obtain ⟨i₂, hi₂⟩ := exists_lt_of_iInf_lt_ennreal _ hlt_φ
    obtain ⟨j, hjD, hi₁j, hi₂j⟩ := hdir i₁.1 i₁.2 i₂.1 i₂.2
    refine ⟨j, hjD, FormalBall.le_iff.mpr ?_⟩
    have hrj : (j.radius : ℝ≥0∞) ≤ (u : ℝ≥0∞) + (δ : ℝ≥0∞) := by
      exact_mod_cast (FormalBall.radius_anti hi₁j).trans hi₁.le
    have hqj : qdist x j.center ≤ (b : ℝ≥0∞) + (δ : ℝ≥0∞) :=
      (le_iSup₂ (f := fun l (_ : i₂ ≤ l) ↦ qdist x l.1.center) (⟨j, hjD⟩ : D) hi₂j).trans hi₂.le
    have hsum_r : ((b + δ) + (u + δ) : ℝ≥0) = r := by
      calc (b + δ) + (u + δ) = (u + b) + (δ + δ) := by ring
        _ = r := by rw [add_halves, add_tsub_cancel_of_le hub_lt.le]
    calc qdist x j.center + (j.radius : ℝ≥0∞)
        ≤ ((b : ℝ≥0∞) + (δ : ℝ≥0∞)) + ((u : ℝ≥0∞) + (δ : ℝ≥0∞)) := add_le_add hqj hrj
      _ = (((b + δ) + (u + δ) : ℝ≥0) : ℝ≥0∞) := by simp [ENNReal.coe_add]
      _ = (r : ℝ≥0∞) := by rw [hsum_r]

/-- Converse mutual determination (`\label{local domain vs continuous alg}`, `main.tex` line 479):
for a continuous `𝕁`-algebra `X`, the `𝒥`-below distributor `𝔴(x, y)` is uniquely recovered from
the formal-ball way-below relation `≪` via `𝔴(x, y) = ⨅ { r : ℝ≥0 | (x, r) ≪ (y, 0) }`. -/
theorem jBelowDist_eq_iInf_wayBelow {X : Type u} [QuasiMetricSpace X]
    (hcont : IsContinuousJAlgebra X) (hX : IsTCocomplete boundedIdealWeightClass.{u} X)
    (x y : X) :
    jBelowDist hX x y =
      ⨅ (r : ℝ≥0) (_ : Order.WayBelow (FormalBall.mk x r) (FormalBall.mk y 0)), (r : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun r hr ↦ ?_
    have hlt := (wayBelow_formalBall_iff_jBelowDist hcont hX x y r 0).mp hr
    rw [ENNReal.coe_zero, zero_add] at hlt
    exact hlt.le
  · by_cases htop : jBelowDist hX x y = ⊤
    · rw [htop]
      exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set w₀ : ℝ≥0 := (jBelowDist hX x y).toNNReal
      have hw₀ : (w₀ : ℝ≥0∞) = jBelowDist hX x y := ENNReal.coe_toNNReal htop
      have hwb : Order.WayBelow (FormalBall.mk x (w₀ + ε)) (FormalBall.mk y 0) := by
        rw [wayBelow_formalBall_iff_jBelowDist hcont hX x y (w₀ + ε) 0, ENNReal.coe_zero,
          zero_add, ← hw₀, ENNReal.coe_add]
        exact ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.coe_pos.mpr hε).ne'
      calc
        (⨅ (r : ℝ≥0) (_ : Order.WayBelow (FormalBall.mk x r) (FormalBall.mk y 0)), (r : ℝ≥0∞))
            ≤ ((w₀ + ε : ℝ≥0) : ℝ≥0∞) :=
          iInf₂_le (w₀ + ε) hwb
        _ = jBelowDist hX x y + (ε : ℝ≥0∞) := by rw [ENNReal.coe_add, hw₀]

/-- **Characterization of continuous `𝕁`-algebras** (`\label{local domain vs continuous alg}`,
`main.tex` lines 476–492): a quasi-metric space `(X, d)` is a continuous `𝕁`-algebra if and only
if `(X, d)` is standard and `(FormalBall X, ⊑)` is a local domain. -/
theorem isContinuousJAlgebra_iff_isStandard_and_isLocalDomain (X : Type u) [QuasiMetricSpace X] :
    IsContinuousJAlgebra X ↔ IsStandard X ∧ Order.IsLocalDomain (FormalBall X) := by
  constructor
  · intro hcont
    have hX := hcont.isTCocomplete
    obtain ⟨hstd, hloc⟩ :=
      (isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete X).mp hX
    have hset : ∀ y : X, ∀ s : ℝ≥0,
        { p : FormalBall X | Order.WayBelow p ⟨y, s⟩ } =
          FormalBall.shift s '' idealSet (jBelowWeight hX y) := fun y s ↦ by
      ext ⟨x, r⟩
      rw [mem_ofPred_eq, wayBelow_formalBall_iff_jBelowDist hcont hX x y r s]
      constructor
      · intro hlt
        have hsr : s < r := by rw [← ENNReal.coe_lt_coe]; exact le_self_add.trans_lt hlt
        refine ⟨⟨x, r - s⟩, ?_, by simp [FormalBall.shift_apply, add_tsub_cancel_of_le hsr.le]⟩
        rw [mem_idealSet_iff, jBelowWeight_apply]
        by_contra hnot; push Not at hnot
        have hadd : ((s + (r - s) : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞) := by
          exact_mod_cast add_tsub_cancel_of_le hsr.le
        exact (not_le_of_gt hlt) (hadd ▸ (ENNReal.coe_add s (r - s)).symm ▸ add_le_add le_rfl hnot)
      · rintro ⟨⟨x', t⟩, ht, heq⟩
        rw [FormalBall.shift_apply, FormalBall.ext_iff] at heq
        rcases heq with ⟨rfl, rfl⟩
        rw [mem_idealSet_iff, jBelowWeight_apply] at ht
        rw [ENNReal.coe_add]; exact ENNReal.add_lt_add_left ENNReal.coe_ne_top ht
    have hjb := (isContinuousJAlgebra_iff_jBelowDist_of_isTCocomplete hX).mp hcont
    have hcont_ord : Order.IsContinuousPreorder (FormalBall X) :=
      { nonempty_wayBelow := fun ⟨y, s⟩ ↦
          hset y s ▸ (isLUB_shift_idealSet_of_isWeightColimit (hjb y).1.isIdealWeight (hjb y).2 s).1
        directedOn_wayBelow := fun ⟨y, s⟩ p₁ hp₁ p₂ hp₂ ↦
          hset y s ▸ (isLUB_shift_idealSet_of_isWeightColimit
            (hjb y).1.isIdealWeight (hjb y).2 s).2.1 p₁ (hset y s ▸ hp₁) p₂ (hset y s ▸ hp₂)
        isLUB_wayBelow := fun ⟨y, s⟩ ↦ hset y s ▸
          (isLUB_shift_idealSet_of_isWeightColimit (hjb y).1.isIdealWeight (hjb y).2 s).2.2 }
    exact ⟨hstd, @Order.IsLocalDomain.mk (FormalBall X) _ hloc hcont_ord⟩
  · rintro ⟨hstd, hdom⟩
    have : Order.IsLocalDirectedComplete (FormalBall X) := hdom.toIsLocalDirectedComplete
    have : Order.IsContinuousPreorder (FormalBall X) := hdom.toIsContinuousPreorder
    have hX : IsTCocomplete boundedIdealWeightClass.{u} X :=
      (isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete X).mpr ⟨hstd, ‹_›⟩
    let L := jColimMap X hX
    have hL := jColimMap_isLeftAdjoint X hX
    let Dy (y : X) : Set (FormalBall X) :=
      { p : FormalBall X | Order.WayBelow p (FormalBall.mk y 0) }
    have hDy_ne (y : X) := Order.IsContinuousPreorder.nonempty_wayBelow (FormalBall.mk y 0)
    have hDy_dir (y : X) := Order.IsContinuousPreorder.directedOn_wayBelow (FormalBall.mk y 0)
    have hDy_lim (y : X) :=
      (isLUB_formalBall_iff_of_isStandard hstd (hDy_ne y) (hDy_dir y)).mp
        (Order.IsContinuousPreorder.isLUB_wayBelow (FormalBall.mk y 0))
    let k (y : X) : Weight X := idealOfForwardCauchy (fun i : Dy y ↦ i.1.center)
    have hk_ideal (y : X) : IsIdealWeight (k y) := by
      have := isDirectedIndex_of_directedOn (hDy_ne y) (hDy_dir y)
      exact isIdealWeight_idealOfForwardCauchy
        (isForwardCauchy_of_directed_formalBall (hDy_ne y) (hDy_dir y))
    have hk_col (y : X) : IsWeightColimit (k y) y := by
      have := isDirectedIndex_of_directedOn (hDy_ne y) (hDy_dir y)
      exact (isYonedaLimit_iff_isWeightColimit_idealOfForwardCauchy
        (isForwardCauchy_of_directed_formalBall (hDy_ne y) (hDy_dir y)) y).mp (hDy_lim y).1
    let Wfun (y : X) : boundedIdealWeightClass.Space X :=
      ⟨k y, mem_boundedIdealWeightClass_iff.mpr
        (isBoundedIdeal_iff.mpr ⟨hk_ideal y, IsBoundedWeight.of_isWeightColimit (hk_col y)⟩)⟩
    have hk_wb : ∀ (y x : X) (r : ℝ≥0),
        k y x < (r : ℝ≥0∞) → Order.WayBelow (FormalBall.mk x r) (FormalBall.mk y 0) := by
      intro y x r hkr
      set c : ℝ≥0 := (k y x).toNNReal
      have hc_eq : (c : ℝ≥0∞) = k y x :=
        ENNReal.coe_toNNReal (ne_top_of_lt (hkr.trans ENNReal.coe_lt_top))
      obtain ⟨a, hca, har⟩ :=
        exists_between (show c < r by rw [← ENNReal.coe_lt_coe, hc_eq]; exact hkr)
      have hka : (⨅ i : Dy y, ⨆ (j : Dy y) (_ : i ≤ j), qdist x j.1.center) < (a : ℝ≥0∞) := by
        change (c : ℝ≥0∞) = idealOfForwardCauchy (fun i : Dy y ↦ i.1.center) x at hc_eq
        rw [idealOfForwardCauchy_apply] at hc_eq
        rw [← hc_eq, ENNReal.coe_lt_coe]; exact hca
      obtain ⟨i₁, hi₁⟩ := exists_lt_of_iInf_lt_ennreal _ hka
      have : Nonempty (Dy y) := (hDy_ne y).to_subtype
      obtain ⟨i₂, hi₂⟩ := exists_lt_of_ciInf_lt
        (show (⨅ i : Dy y, i.1.radius) < r - a by rw [← (hDy_lim y).2]; exact tsub_pos_of_lt har)
      obtain ⟨j, hjD, hi₁j, hi₂j⟩ := hDy_dir y i₁.1 i₁.2 i₂.1 i₂.2
      refine hjD.mono (FormalBall.le_iff.mpr ?_) le_rfl
      have hqx : qdist x j.center ≤ (a : ℝ≥0∞) :=
        (le_iSup₂ (f := fun l (_ : i₁ ≤ l) ↦ qdist x l.1.center) (⟨j, hjD⟩ : Dy y) hi₁j).trans
          hi₁.le
      have hrj : (j.radius : ℝ≥0∞) ≤ ((r - a : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast (FormalBall.radius_anti hi₂j).trans hi₂.le
      have har_eq : ((a + (r - a) : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞) := by
        exact_mod_cast add_tsub_cancel_of_le har.le
      exact (add_le_add hqx hrj).trans (by rw [← ENNReal.coe_add, har_eq])
    have hadj_raw : ∀ (y : X) (φ : boundedIdealWeightClass.Space X),
        qdist (Wfun y) φ = qdist y (L φ) := by
      intro y φ
      refine le_antisymm ?_ ?_
      · rw [WeightClass.qdist_space, qdist_weight]
        refine iSup_le fun x ↦ tsub_le_iff_left.mpr ?_
        by_cases ht_top : qdist y (L φ) = ⊤
        · simp [ht_top]
        · set t₀ : ℝ≥0 := (qdist y (L φ)).toNNReal
          have ht₀_eq : (t₀ : ℝ≥0∞) = qdist y (L φ) := ENNReal.coe_toNNReal ht_top
          rw [← ht₀_eq]
          change φ.toWeight x ≤ k y x + (t₀ : ℝ≥0∞)
          by_cases hk_top : k y x = ⊤
          · simp [hk_top]
          · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
            set r : ℝ≥0 := (k y x).toNNReal + ε
            have hr_eq : (r : ℝ≥0∞) = k y x + (ε : ℝ≥0∞) := by
              rw [ENNReal.coe_add, ENNReal.coe_toNNReal hk_top]
            have hwb := wayBelow_shift_of_isContinuousPreorder (hk_wb y x r
              (hr_eq ▸ ENNReal.lt_add_right hk_top (ENNReal.coe_pos.mpr hε).ne')) t₀
            obtain ⟨hne_φ, hdir_φ, hlub_φ⟩ := isLUB_idealSet_of_isWeightColimit
              (mem_boundedIdealWeightClass_iff.mp φ.mem).isIdealWeight
              (isWeightColimit_jColimMap hX φ)
            obtain ⟨⟨z, u⟩, hzu, hxz⟩ := (Order.wayBelow_iff.mp hwb) ⟨L φ, 0⟩ hne_φ hdir_φ hlub_φ
              (by rw [FormalBall.le_iff, ENNReal.coe_zero, add_zero, ht₀_eq])
            rw [FormalBall.le_iff, ENNReal.coe_add] at hxz
            calc φ.toWeight x ≤ φ.toWeight z + qdist x z := φ.toWeight.le_add_qdist x z
              _ ≤ (u : ℝ≥0∞) + qdist x z := add_le_add (mem_idealSet_iff.mp hzu).le le_rfl
              _ = qdist x z + (u : ℝ≥0∞) := add_comm _ _
              _ ≤ (r : ℝ≥0∞) + (t₀ : ℝ≥0∞) := hxz
              _ = (k y x + (t₀ : ℝ≥0∞)) + (ε : ℝ≥0∞) := by rw [hr_eq]; ac_rfl
      · have hcol_L : qdist φ.toWeight (Weight.rep (L φ)) = 0 := by
          rw [← (isWeightColimit_iff.mp (isWeightColimit_jColimMap hX φ)) (L φ), qdist_self]
        calc qdist y (L φ) = qdist (k y) (Weight.rep (L φ)) := (isWeightColimit_iff.mp (hk_col y)) _
          _ ≤ qdist (k y) φ.toWeight + qdist φ.toWeight (Weight.rep (L φ)) := qdist_triangle _ _ _
          _ = qdist (Wfun y) φ := by rw [hcol_L, add_zero, WeightClass.qdist_space]
    let W : NonExpansiveMap X (boundedIdealWeightClass.Space X) :=
      { toFun := Wfun
        nonExpansive' := fun y₁ y₂ ↦ by
          rw [hadj_raw y₁ (Wfun y₂), jColimMap_eq_of_isWeightColimit hX (hk_col y₂)] }
    exact (isContinuousJAlgebra_iff_exists_leftAdjoint_of_leftAdjoint hL).mpr
      ⟨W, (isLeftAdjointMap_iff).mpr hadj_raw⟩

/-! ### Intended-Domain `[Nontrivial]` Non-Vacuity and Separation Witness `NatOrderQMet` -/

/-- Natural numbers equipped with the order-induced discrete-infinity quasi-metric
`qdist a b = if a.val ≤ b.val then 0 else ⊤`. -/
@[ext]
structure NatOrderQMet : Type where
  /-- Underlying natural number. -/
  val : ℕ

/-- Quasi-metric space structure on `NatOrderQMet` (`qdist a b = 0` iff `a.val ≤ b.val`, else
`⊤`). -/
instance instQuasiMetricSpaceNatOrderQMet : QuasiMetricSpace NatOrderQMet where
  qdist a b := if a.val ≤ b.val then 0 else ⊤
  qdist_self a := by simp
  qdist_triangle a b c := by
    by_cases hab : a.val ≤ b.val <;> by_cases hbc : b.val ≤ c.val
    · simp [hab, hbc, hab.trans hbc]
    · simp [hbc]
    · simp [hab]
    · simp [hab]
  eq_of_qdist_eq_zero {a b} hab hba := by
    have h₁ : a.val ≤ b.val := by by_contra hnot; simp [hnot] at hab
    have h₂ : b.val ≤ a.val := by by_contra hnot; simp [hnot] at hba
    exact NatOrderQMet.ext (le_antisymm h₁ h₂)

@[simp, grind =]
theorem qdist_natOrderQMet (a b : NatOrderQMet) :
    qdist a b = if a.val ≤ b.val then 0 else ⊤ := by rfl

instance instNontrivialNatOrderQMet : Nontrivial NatOrderQMet :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

private lemma natOrderQMet_ideal_zero_or_top {φ : Weight NatOrderQMet} (hφ : IsIdealWeight φ)
    (n : ℕ) : φ ⟨n⟩ = 0 ∨ φ ⟨n⟩ = ⊤ := by
  by_cases htop : φ ⟨n⟩ = ⊤
  · exact Or.inr htop
  · left
    obtain ⟨hinf, _, hdir⟩ := (isIdealWeight_iff_directed_idealSet φ).mp hφ
    have h0 : φ ⟨0⟩ = 0 := le_antisymm
      ((le_iInf fun x : NatOrderQMet ↦ by simpa using φ.le_add_qdist ⟨0⟩ x).trans_eq hinf) bot_le
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    have hs_mem : FormalBall.mk ⟨n⟩ ((φ ⟨n⟩).toNNReal + 1) ∈ idealSet φ := by
      rw [mem_idealSet_iff, ENNReal.coe_add, ENNReal.coe_toNNReal htop, ENNReal.coe_one]
      exact ENNReal.lt_add_right htop one_ne_zero
    have h0_mem : FormalBall.mk ⟨0⟩ ε ∈ idealSet φ := by
      rw [mem_idealSet_iff, h0]; exact ENNReal.coe_pos.mpr hε
    obtain ⟨⟨⟨m⟩, t⟩, hm_mem, hm₀, hmn⟩ := hdir _ h0_mem _ hs_mem
    have hnm : n ≤ m := by
      by_contra hnot
      have hle := FormalBall.le_iff.mp hmn
      have hq : qdist (⟨n⟩ : NatOrderQMet) ⟨m⟩ = ⊤ := by simp [hnot]
      rw [hq, top_add] at hle
      exact (not_le_of_gt ENNReal.coe_lt_top) hle
    have hφnm : φ ⟨n⟩ ≤ φ ⟨m⟩ := by
      have hle := φ.le_add_qdist ⟨n⟩ ⟨m⟩
      have hq : qdist (⟨n⟩ : NatOrderQMet) ⟨m⟩ = 0 := by simp [hnm]
      rwa [hq, add_zero] at hle
    exact hφnm.trans
      ((mem_idealSet_iff.mp hm_mem).le.trans (ENNReal.coe_le_coe.mpr (FormalBall.radius_anti hm₀)))

private lemma exists_rep_eq_of_boundedIdeal_natOrderQMet
    (φ : boundedIdealWeightClass.Space NatOrderQMet) :
    ∃ m : ℕ, φ = boundedIdealWeightClass.yonedaEmb NatOrderQMet ⟨m⟩ := by
  classical
  obtain ⟨⟨M⟩, r, hbdd⟩ := (isBoundedWeight_iff_exists_addConst_rep φ.toWeight).mp
    (mem_boundedIdealWeightClass_iff.mp φ.mem).isBoundedWeight
  have hM1_top : φ ⟨M + 1⟩ = ⊤ := by
    have h := hbdd ⟨M + 1⟩
    have hq : qdist (⟨M + 1⟩ : NatOrderQMet) ⟨M⟩ = ⊤ := by simp
    rw [hq] at h; by_contra hne
    exact (not_le_of_gt (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, lt_top_iff_ne_top.mpr hne⟩)) h
  have hex : ∃ k : ℕ, φ ⟨k⟩ ≠ 0 := ⟨M + 1, by simp [hM1_top]⟩
  let k : ℕ := Nat.find hex
  have hk_ne : φ ⟨k⟩ ≠ 0 := Nat.find_spec hex
  have hk_top : φ ⟨k⟩ = ⊤ := (natOrderQMet_ideal_zero_or_top
    (mem_boundedIdealWeightClass_iff.mp φ.mem).isIdealWeight k).resolve_left hk_ne
  have h0 : φ ⟨0⟩ = 0 := by
    refine le_antisymm ?_ bot_le
    have hle : ∀ x : NatOrderQMet, φ ⟨0⟩ ≤ φ x := fun x ↦ by
      have hx := φ.toWeight.le_add_qdist ⟨0⟩ x
      have h0x : qdist ⟨0⟩ x = 0 := by simp
      rwa [h0x, add_zero] at hx
    exact (le_iInf hle).trans_eq
      (mem_boundedIdealWeightClass_iff.mp φ.mem).isIdealWeight.iInf_eq_zero
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_ne (by rw [hk0, h0])
  refine ⟨k - 1, WeightClass.Space.ext_apply fun ⟨n⟩ ↦ ?_⟩
  change φ.toWeight ⟨n⟩ =
    (boundedIdealWeightClass.yonedaEmb NatOrderQMet ⟨k - 1⟩).toWeight ⟨n⟩
  rw [WeightClass.yonedaEmb_apply, Weight.rep_apply, qdist_natOrderQMet]
  by_cases hn : n ≤ k - 1
  · simp only [hn, ↓reduceIte]; by_contra hne0
    exact Nat.find_min hex (Nat.lt_of_le_pred hk_pos hn) hne0
  · have hkn : k ≤ n := by omega
    simp only [hn, ↓reduceIte]
    have hle : φ ⟨k⟩ ≤ φ ⟨n⟩ := by
      have h := φ.toWeight.le_add_qdist ⟨k⟩ ⟨n⟩
      have hq : qdist (⟨k⟩ : NatOrderQMet) ⟨n⟩ = 0 := by simp [hkn]
      rwa [hq, add_zero] at h
    rw [hk_top] at hle
    exact top_unique hle

/-- Positive `[Nontrivial]` non-vacuity witness: `NatOrderQMet` is a continuous `𝕁`-algebra
(`main.tex`, lines 460–463). -/
theorem isContinuousJAlgebra_natOrderQMet : IsContinuousJAlgebra NatOrderQMet := by
  let y := boundedIdealWeightClass.yonedaEmb NatOrderQMet
  have hy_iso : IsIsometric y := WeightClass.yonedaEmb_isIsometric boundedIdealWeightClass _
  choose inv hinv using exists_rep_eq_of_boundedIdeal_natOrderQMet
  let L : NonExpansiveMap (boundedIdealWeightClass.Space NatOrderQMet) NatOrderQMet :=
    { toFun := fun φ ↦ ⟨inv φ⟩
      nonExpansive' := fun φ₁ φ₂ ↦ by rw [← hy_iso ⟨inv φ₁⟩ ⟨inv φ₂⟩, ← hinv φ₁, ← hinv φ₂] }
  have hLy : IsLeftAdjointMap L y := (isLeftAdjointMap_iff).mpr fun φ x ↦ by
    rw [← hy_iso (L φ) x]; change qdist (y ⟨inv φ⟩) (y x) = _; rw [← hinv φ]
  have hyL : IsLeftAdjointMap y L := (isLeftAdjointMap_iff).mpr fun x φ ↦ by
    have h1 : y (L φ) = φ := (hinv φ).symm; conv_lhs => rw [← h1]; exact hy_iso x (L φ)
  exact ⟨L, y, hLy, hyL⟩

/-- `NatOrderQMet` is standard (`main.tex`, line 478). -/
theorem isStandard_natOrderQMet : IsStandard NatOrderQMet :=
  ((isContinuousJAlgebra_iff_isStandard_and_isLocalDomain NatOrderQMet).mp
    isContinuousJAlgebra_natOrderQMet).1

/-- The formal-ball poset `FormalBall NatOrderQMet` is a local domain (`main.tex`, line 478). -/
theorem isLocalDomain_formalBall_natOrderQMet : Order.IsLocalDomain (FormalBall NatOrderQMet) :=
  ((isContinuousJAlgebra_iff_isStandard_and_isLocalDomain NatOrderQMet).mp
    isContinuousJAlgebra_natOrderQMet).2

/-- Negative separation witness: `NatOrderQMet` is not Yoneda complete (via the forward Cauchy
sequence `n ↦ ⟨n⟩`), demonstrating that continuous `𝕁`-algebras strictly generalize Yoneda
complete spaces. -/
theorem not_isYonedaComplete_natOrderQMet : ¬ IsYonedaComplete NatOrderQMet := by
  intro hyc
  rw [isYonedaComplete_iff] at hyc
  let : IsDirectedIndex ℕ := ⟨⟨0⟩, fun i j ↦ ⟨max i j, le_max_left i j, le_max_right i j⟩⟩
  let x : ℕ → NatOrderQMet := fun n ↦ ⟨n⟩
  have hfc : IsForwardCauchy x := by
    rw [isForwardCauchy_iff, ← nonpos_iff_eq_zero]
    exact (iInf_le _ 0).trans (iSup₂_le fun j _ ↦ iSup₂_le fun k hjk ↦ by simp [x, hjk])
  obtain ⟨⟨b⟩, hb⟩ := hyc x hfc
  have h0 : qdist (⟨b⟩ : NatOrderQMet) ⟨b + 1⟩ = 0 := by simp
  have htop : (⨅ i : ℕ, ⨆ (j : ℕ) (_ : i ≤ j), qdist (x j) ⟨b + 1⟩) = ⊤ :=
    eq_top_iff.mpr (le_iInf fun i ↦ by
      have hnot : ¬ max i (b + 2) ≤ b + 1 := by omega
      have hq : qdist (x (max i (b + 2))) ⟨b + 1⟩ = ⊤ := by simp [x, hnot]
      exact hq ▸ le_iSup₂ (f := fun j (_ : i ≤ j) ↦ qdist (x j) ⟨b + 1⟩) (max i (b + 2))
        (le_max_left i (b + 2)))
  have heq := hb.qdist_eq ⟨b + 1⟩
  rw [h0, htop] at heq
  exact ENNReal.zero_ne_top heq

/-- Non-vacuity witness for reflective completion (`Theorem 4.11` & `Corollary 4.13`) on the
nontrivial non-Yoneda-complete space `NNRealR`: `NNRealR` is not `ℐ`-cocomplete, its reflective
completion `KappaSpace idealWeightClass NNRealR` is `ℐ`-cocomplete (Yoneda complete), and
`SigmaSpace idealWeightClass NNRealR` is isometric to
`SigmaSpace idealWeightClass (KappaSpace idealWeightClass NNRealR)`. -/
theorem nonvacuity_reflectiveCompletion_nnrealR :
    Nontrivial NNRealR ∧
      ¬ IsTCocomplete idealWeightClass.{0} NNRealR ∧
      IsTCocomplete idealWeightClass.{0} (KappaSpace idealWeightClass.{0} NNRealR) ∧
      Nonempty (QuasiMetricIso (SigmaSpace idealWeightClass.{0} NNRealR)
        (SigmaSpace idealWeightClass.{0} (KappaSpace idealWeightClass.{0} NNRealR))) :=
  ⟨inferInstance,
    fun hcc ↦ not_isYonedaComplete_nnrealR ((isTCocomplete_ideal_iff_isYonedaComplete _).mp hcc),
    isTCocomplete_kappaSpace idealWeightClass.{0} NNRealR,
    ⟨kappaSigmaIso idealWeightClass.{0} NNRealR⟩⟩

/-- Combined `[Nontrivial]` non-vacuity and separation witness for Section 5: `NatOrderQMet` is
nontrivial, a continuous
`𝕁`-algebra, standard, has a local-domain formal-ball poset, satisfies interpolativity
`𝔴 ∘ 𝔴 = 𝔴`, and is not Yoneda complete. -/
theorem nonvacuity_continuousJAlgebra_natOrderQMet :
    Nontrivial NatOrderQMet ∧
      IsContinuousJAlgebra NatOrderQMet ∧
      IsStandard NatOrderQMet ∧
      Order.IsLocalDomain (FormalBall NatOrderQMet) ∧
      (jBelowDistributor isContinuousJAlgebra_natOrderQMet.isTCocomplete).comp
        (jBelowDistributor isContinuousJAlgebra_natOrderQMet.isTCocomplete) =
        jBelowDistributor isContinuousJAlgebra_natOrderQMet.isTCocomplete ∧
      ¬ IsYonedaComplete NatOrderQMet :=
  ⟨inferInstance,
    isContinuousJAlgebra_natOrderQMet,
    isStandard_natOrderQMet,
    isLocalDomain_formalBall_natOrderQMet,
    jBelowDistributor_comp_self isContinuousJAlgebra_natOrderQMet
      isContinuousJAlgebra_natOrderQMet.isTCocomplete,
    not_isYonedaComplete_natOrderQMet⟩

end Papers.arxiv_2410_04674
