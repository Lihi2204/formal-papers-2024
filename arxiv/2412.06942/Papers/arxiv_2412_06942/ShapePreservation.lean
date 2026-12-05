module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Mondéjar, "Hausdorff reflection
   preserves shape", arXiv:2412.06942, https://arxiv.org/abs/2412.06942v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_06942/README.md.
-/

public import PaperLib.Topology.Separation.HausdorffReflection
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.TietzeExtension

/-!
# Hausdorff Reflection Preserves Shape

This module formalizes Sections 2 and 3 of Diego Mondéjar, *"Hausdorff reflection preserves
shape"* (`arXiv:2412.06942v1`), proved under standard Lean axioms on top of
`TopologicalSpace.HausdorffReflection` and Mardešić's shape category `TopCat.ShapeCat`.

For an arbitrary topological space $X$ with Hausdorff reflection $\mu_X : X \to X_H$
(`TopologicalSpace.HausdorffReflection.mk X`), we establish:
1. Uniqueness of topological $P$-reflections up to a unique commuting homeomorphism, the
   Sharpe–Beattie–Marsden relation hierarchy $R_1 \subseteq R_2 \subseteq R_3$ realizing
   $X_H = X / R_3$, and Mardešić's shape equivalence criterion via bijectivity on free homotopy
   sets $[-, P]$ for metrizable absolute neighborhood retracts $P$.
2. Compatibility of the Hausdorff reflection with the cylinder functor $-\times I$ for the
   compact unit interval $I = [0, 1]$: the product map
   $\mu_X \times \mathrm{id}_I : X \times I \to X_H \times I$ is a quotient map whose fibers are
   identified in $(X \times I)_H$ via slice descents $X_H \to (X \times I)_H$, yielding a
   canonical homeomorphism $(X \times I)_H \simeq_t X_H \times I$.
3. Preservation of shape under Hausdorff reflection: precomposition with $\mu_X$ induces a
   bijection $[X_H, P] \to [X, P]$ for every Hausdorff space $P$ (descending homotopies across
   $(X \times I)_H \simeq_t X_H \times I$), so $\mu_X$ induces an isomorphism $X \cong X_H$ in
   `TopCat.ShapeCat`.
4. Concrete non-Hausdorff application to the line with two origins
   `TopologicalSpace.LineWithTwoOrigins`, which fails to be Hausdorff (and hence is not
   homeomorphic to $\mathbb{R}$) yet has shape isomorphic to $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2412_06942.reflection_homeomorph_unique`: uniqueness of topological
  $P$-reflections of a space up to a unique commuting homeomorphism.
- `Papers.arxiv_2412_06942.sharpe_beattie_marsden_relations`: the three-stage relation
  hierarchy $R_1 \subseteq R_2 \subseteq R_3$ and surjective Hausdorff reflection property of
  $X_H = X / R_3$.
- `Papers.arxiv_2412_06942.isIso_shapeFunctor_map_iff`: Mardešić's criterion characterizing
  continuous maps inducing shape isomorphisms via bijections $[Y, P] \to [X, P]$ on all metrizable
  ANRs $P$.
- `Papers.arxiv_2412_06942.isQuotientMap_hausdorffReflectionMk_prodMap_id`,
  `Papers.arxiv_2412_06942.hausdorffReflectionProdUnitIntervalHomeomorph`,
  `Papers.arxiv_2412_06942.nonempty_hausdorffReflection_prod_unitInterval_homeomorph`,
  `Papers.arxiv_2412_06942.hausdorffReflectionUnitIntervalProdHomeomorph`: quotient property of
  $\mu_X \times \mathrm{id}_I$ and canonical cylinder homeomorphisms
  $(X \times I)_H \simeq_t X_H \times I$ and $(I \times X)_H \simeq_t I \times X_H$.
- `Papers.arxiv_2412_06942.homotopic_comp_hausdorffReflectionMk_iff`,
  `Papers.arxiv_2412_06942.bijective_compLeft_hausdorffReflectionMk`,
  `Papers.arxiv_2412_06942.homotopicQuotientHausdorffReflectionEquiv`: homotopy descent and
  bijectivity of $[X_H, P] \to [X, P]$ for every Hausdorff space $P$.
- `Papers.arxiv_2412_06942.isIso_shapeFunctor_hausdorffReflectionMk`,
  `Papers.arxiv_2412_06942.hausdorffReflectionShapeIso`,
  `Papers.arxiv_2412_06942.nonempty_shapeIso_hausdorffReflection`,
  `Papers.arxiv_2412_06942.isIso_shapeFunctor_of_isTopologicalReflection_t2Space`: the Hausdorff
  reflection map $\mu_X : X \to X_H$ (and any topological Hausdorff reflection) induces an
  isomorphism in `TopCat.ShapeCat`.
- `Papers.arxiv_2412_06942.lineWithTwoOriginsShapeIsoReal`,
  `Papers.arxiv_2412_06942.isEmpty_lineWithTwoOrigins_homeomorph_real`,
  `Papers.arxiv_2412_06942.not_t2Space_lineWithTwoOrigins_and_nonempty_shapeIso_real`: shape
  isomorphism between the non-Hausdorff line with two origins and $\mathbb{R}$.

## Source correspondence

- Source file: `Haudorff_reflection.tex` (`arXiv:2412.06942v1`).
- Section 2 (`\label{sec:reflection}`, lines 171–191):
  - Uniqueness of reflections up to homeomorphism (line 177):
    `reflection_homeomorph_unique`.
  - Sharpe–Beattie–Marsden relations $R_1, R_2, R_3$ and $X_H = X / R_3$ (lines 180–185):
    `sharpe_beattie_marsden_relations`.
  - Theorem 1 (`\label{teo:funindiso}`, lines 189–191):
    `isIso_shapeFunctor_map_iff`.
- Section 3 (`\label{sec:result}`, lines 192–245):
  - Unlabelled Lemma ($(X \times I)_H \simeq_t X_H \times I$, lines 194–219):
    `isQuotientMap_hausdorffReflectionMk_prodMap_id`,
    `hausdorffReflectionProdUnitIntervalHomeomorph`,
    `hausdorffReflectionProdUnitIntervalHomeomorph_mk`,
    `hausdorffReflectionProdUnitIntervalHomeomorph_symm_mk`,
    `nonempty_hausdorffReflection_prod_unitInterval_homeomorph`,
    `hausdorffReflectionUnitIntervalProdHomeomorph`,
    `hausdorffReflectionUnitIntervalProdHomeomorph_mk`,
    `hausdorffReflectionUnitIntervalProdHomeomorph_symm_mk`.
  - Theorem 2 (`\label{teo:shapereflection}`, lines 220–245):
    `homotopic_comp_hausdorffReflectionMk_iff`,
    `bijective_compLeft_hausdorffReflectionMk`,
    `homotopicQuotientHausdorffReflectionEquiv`,
    `isIso_shapeFunctor_hausdorffReflectionMk`,
    `hausdorffReflectionShapeIso`,
    `hausdorffReflectionShapeIso_hom`,
    `quotientApp_hausdorffReflectionShapeIso_inv_mk`,
    `nonempty_shapeIso_hausdorffReflection`,
    `isIso_shapeFunctor_of_isTopologicalReflection_t2Space`.
- Section 4 benchmark reference (line with two origins, line 250):
  `lineWithTwoOriginsShapeIsoReal`, `lineWithTwoOriginsShapeIsoReal_hom`,
  `isEmpty_lineWithTwoOrigins_homeomorph_real`,
  `not_t2Space_lineWithTwoOrigins_and_nonempty_shapeIso_real`.

## Formalization Notes

None.
-/

public section

/-! ### 0. Free Homotopy Classes, Metrizable ANRs, and Mardešić's Shape Category -/

namespace ContinuousMap.Homotopic

universe u v w

/-- The setoid of free homotopy on `C(X, Y)`. -/
def setoid (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    Setoid C(X, Y) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

/-- The set `[X, Y]` of free homotopy classes of continuous maps `C(X, Y)`. -/
def Quotient (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    Type (max u v) :=
  _root_.Quotient (setoid X Y)

namespace Quotient

/-- The free homotopy class `[f] ∈ [X, Y]` of a continuous map `f : C(X, Y)`. -/
def mk {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Quotient X Y :=
  _root_.Quotient.mk (setoid X Y) f

/-- Induction principle for free homotopy classes `[X, Y]`. -/
@[elab_as_elim]
theorem ind {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {motive : Quotient X Y → Prop} (h : ∀ f : C(X, Y), motive (.mk f)) (q : Quotient X Y) :
    motive q :=
  _root_.Quotient.ind h q

/-- Binary induction principle for free homotopy classes `[X, Y]`. -/
@[elab_as_elim]
theorem ind₂ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {motive : Quotient X Y → Quotient X Y → Prop}
    (h : ∀ f g : C(X, Y), motive (.mk f) (.mk g)) (q₁ q₂ : Quotient X Y) :
    motive q₁ q₂ :=
  _root_.Quotient.ind₂ h q₁ q₂

/-- Homotopic continuous maps define equal free homotopy classes. -/
theorem sound {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) : mk f = mk g :=
  _root_.Quotient.sound h

/-- Equality of free homotopy classes is equivalent to free homotopy. -/
@[simp]
theorem eq {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} : mk f = mk g ↔ f.Homotopic g :=
  _root_.Quotient.eq (r := setoid X Y)

/-- Precomposition `[X₂, Y] → [X₁, Y]` induced by `f : C(X₁, X₂)`. -/
def compLeft {X₁ : Type u} {X₂ : Type v} {Y : Type w}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    (f : C(X₁, X₂)) : Quotient X₂ Y → Quotient X₁ Y :=
  _root_.Quotient.map (fun g : C(X₂, Y) ↦ g.comp f)
    (fun _ _ h ↦ ContinuousMap.Homotopic.comp h (.refl f))

@[simp]
theorem compLeft_mk {X₁ : Type u} {X₂ : Type v} {Y : Type w}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    (f : C(X₁, X₂)) (g : C(X₂, Y)) :
    compLeft f (mk g) = mk (g.comp f) := by rfl

/-- Postcomposition `[X, P] → [X, Q]` induced by `φ : C(P, Q)`. -/
def compRight {X : Type u} {P : Type v} {Q : Type w}
    [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
    (φ : C(P, Q)) : Quotient X P → Quotient X Q :=
  _root_.Quotient.map (fun g : C(X, P) ↦ φ.comp g)
    (fun _ _ h ↦ ContinuousMap.Homotopic.comp (.refl φ) h)

@[simp]
theorem compRight_mk {X : Type u} {P : Type v} {Q : Type w}
    [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
    (φ : C(P, Q)) (g : C(X, P)) :
    compRight φ (mk g) = mk (φ.comp g) := by rfl

end Quotient

end ContinuousMap.Homotopic

namespace TopologicalSpace

universe u

/-- A topological space `P` is a metrizable absolute neighborhood retract (ANR for the class of
metrizable spaces) if `P` is metrizable and every continuous map from a closed subset of a
metrizable space `M` into `P` extends continuously to an open neighborhood of that subset. -/
def IsAbsoluteNeighborhoodRetractForMetrizable (P : Type u) [TopologicalSpace P] : Prop :=
  MetrizableSpace P ∧
    ∀ (M : Type u) [TopologicalSpace M], MetrizableSpace M →
      ∀ (A : Set M), IsClosed A → ∀ (f : C(A, P)),
        ∃ (U : Set M), IsOpen U ∧ ∃ (hAU : A ⊆ U) (g : C(U, P)),
          ∀ x : A, g ⟨x.1, hAU x.2⟩ = f x

/-- Every metrizable ANR is Hausdorff (`T2Space`). -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.t2Space {P : Type u} [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) : T2Space P :=
  letI : MetrizableSpace P := hP.1
  inferInstance

/-- The unit circle `Circle` is a metrizable absolute neighborhood retract, by Tietze extension
into `ℂ` followed by radial normalization on the nonvanishing open neighborhood. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_circle :
    IsAbsoluteNeighborhoodRetractForMetrizable Circle := by
  refine ⟨inferInstance, fun M _ hM A hA f ↦ ?_⟩
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let fRe : C(A, ℝ) := ⟨fun a ↦ ((f a : Circle) : ℂ).re, by fun_prop⟩
  let fIm : C(A, ℝ) := ⟨fun a ↦ ((f a : Circle) : ℂ).im, by fun_prop⟩
  obtain ⟨FRe, hFRe⟩ := fRe.exists_restrict_eq hA
  obtain ⟨FIm, hFIm⟩ := fIm.exists_restrict_eq hA
  let F : C(M, ℂ) := ⟨fun m ↦ (FRe m : ℂ) + (FIm m : ℂ) * Complex.I, by fun_prop⟩
  have hFA : ∀ a : A, F a.1 = ((f a : Circle) : ℂ) := fun a ↦ by
    apply Complex.ext
    · simpa [F, fRe] using congrFun (congrArg DFunLike.coe hFRe) a
    · simpa [F, fIm] using congrFun (congrArg DFunLike.coe hFIm) a
  let U : Set M := {m : M | F m ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage F.continuous
  have hAU : A ⊆ U := fun m hm ↦ by
    change F m ≠ 0
    rw [hFA ⟨m, hm⟩]
    exact Circle.coe_ne_zero (f ⟨m, hm⟩)
  let gVal : U → ℂ := fun u ↦ ((‖F u.1‖ : ℝ) : ℂ)⁻¹ * F u.1
  have hgNorm : ∀ u : U, gVal u ∈ Metric.sphere (0 : ℂ) 1 := fun u ↦ by
    have hne : ‖F u.1‖ ≠ 0 := norm_ne_zero_iff.mpr u.2
    simp [gVal, norm_inv, Complex.norm_real, inv_mul_cancel₀ hne]
  have hgCont : Continuous gVal := by
    have hFsub : Continuous (fun u : U ↦ F u.1) := F.continuous.comp continuous_subtype_val
    have hnormNe : ∀ u : U, ((‖F u.1‖ : ℝ) : ℂ) ≠ 0 := fun u ↦
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u.2)
    exact ((Complex.continuous_ofReal.comp hFsub.norm).inv₀ hnormNe).mul hFsub
  let g : C(U, Circle) := ⟨fun u ↦ ⟨gVal u, hgNorm u⟩, hgCont.subtype_mk _⟩
  refine ⟨U, hU, hAU, g, fun x ↦ ?_⟩
  apply Subtype.ext
  change gVal ⟨x.1, hAU x.2⟩ = ((f x : Circle) : ℂ)
  simp [gVal, hFA x]

end TopologicalSpace

namespace TopCat

open CategoryTheory

universe u

/-- Mardešić's shape category `TopCat.ShapeCat`: objects are topological spaces in `TopCat.{u}`
and morphisms $X \to Y$ are natural families of maps $[Y, P] \to [X, P]$ over all metrizable
absolute neighborhood retracts $P$. -/
structure ShapeCat : Type (u + 1) where
  /-- The underlying object of `TopCat`. -/
  as : TopCat.{u}

namespace ShapeCat

/-- View an object of `TopCat.{u}` as an object of `TopCat.ShapeCat.{u}`. -/
abbrev of (X : TopCat.{u}) : ShapeCat.{u} := ⟨X⟩

/-- A morphism $X \to Y$ in Mardešić's shape category `TopCat.ShapeCat`. -/
@[ext]
structure Hom (X Y : ShapeCat.{u}) : Type (u + 1) where
  /-- Induced map on free homotopy classes `[Y, P] → [X, P]` for every metrizable ANR `P`. -/
  app (P : Type u) [TopologicalSpace P]
      (hP : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P) :
    ContinuousMap.Homotopic.Quotient Y.as P → ContinuousMap.Homotopic.Quotient X.as P
  /-- Naturality with respect to continuous maps between metrizable ANRs. -/
  naturality {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
      (hP : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P)
      (hQ : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable Q)
      (φ : C(P, Q)) (q : ContinuousMap.Homotopic.Quotient Y.as P) :
    app Q hQ (ContinuousMap.Homotopic.Quotient.compRight φ q) =
      ContinuousMap.Homotopic.Quotient.compRight φ (app P hP q)

instance instCategory : Category.{u + 1, u + 1} ShapeCat.{u} where
  Hom := Hom
  id X :=
    { app := fun _ _ _ ↦ id
      naturality := fun _ _ _ _ ↦ rfl }
  comp α β :=
    { app := fun P _ hP q ↦ α.app P hP (β.app P hP q)
      naturality := fun hP hQ φ q ↦ by
        rw [β.naturality hP hQ φ q, α.naturality hP hQ φ] }

/-- Action of a shape morphism `α : X ⟶ Y` on free homotopy classes `[Y, P] → [X, P]`. -/
@[expose] def quotientApp {X Y : ShapeCat.{u}} (α : X ⟶ Y) (P : Type u) [TopologicalSpace P]
    (hP : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P) :
    ContinuousMap.Homotopic.Quotient Y.as P → ContinuousMap.Homotopic.Quotient X.as P :=
  α.app P hP

@[simp]
theorem quotientApp_id (X : ShapeCat.{u}) (P : Type u) [TopologicalSpace P]
    (hP : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P) :
    quotientApp (𝟙 X) P hP = id := rfl

@[simp]
theorem quotientApp_comp_apply {X Y Z : ShapeCat.{u}} (α : X ⟶ Y) (β : Y ⟶ Z)
    (P : Type u) [TopologicalSpace P]
    (hP : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P)
    (q : ContinuousMap.Homotopic.Quotient Z.as P) :
    quotientApp (α ≫ β) P hP q = quotientApp α P hP (quotientApp β P hP q) := rfl

/-- The canonical shape functor `TopCat ⥤ TopCat.ShapeCat`. -/
@[expose] def functor : TopCat.{u} ⥤ ShapeCat.{u} where
  obj X := ShapeCat.of X
  map f :=
    { app := fun _ _ _ ↦ ContinuousMap.Homotopic.Quotient.compLeft f.hom
      naturality := fun _ _ φ q ↦ by
        induction q using ContinuousMap.Homotopic.Quotient.ind with | h g =>
        rfl }
  map_id X := by
    apply Hom.ext
    funext P _ hP q
    induction q using ContinuousMap.Homotopic.Quotient.ind with | h g =>
    rfl
  map_comp f g := by
    apply Hom.ext
    funext P _ hP q
    induction q using ContinuousMap.Homotopic.Quotient.ind with | h h =>
    rfl

@[simp]
theorem quotientApp_functor_map {X Y : TopCat.{u}} (f : X ⟶ Y) (P : Type u) [TopologicalSpace P]
    (hP : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P) :
    quotientApp (functor.map f) P hP = ContinuousMap.Homotopic.Quotient.compLeft f.hom := rfl

/-- Mardešić's shape equivalence criterion: a continuous map `f : C(X, Y)` induces an isomorphism
in `TopCat.ShapeCat` if and only if precomposition `[Y, P] → [X, P]` is bijective for every
metrizable ANR `P`. -/
theorem isIso_functor_map_iff_bijective_compLeft {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    IsIso (functor.map (TopCat.ofHom f)) ↔
      ∀ (P : Type u) [TopologicalSpace P],
        TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P →
        Function.Bijective (ContinuousMap.Homotopic.Quotient.compLeft (Y := P) f) := by
  constructor
  · intro hIso P _ hP
    let inv := CategoryTheory.inv (functor.map (TopCat.ofHom f))
    refine Function.bijective_iff_has_inverse.mpr ⟨quotientApp inv P hP, fun q ↦ ?_, fun q ↦ ?_⟩
    · have h1 : quotientApp (inv ≫ functor.map (TopCat.ofHom f)) P hP q = q := by
        rw [IsIso.inv_hom_id, quotientApp_id]; rfl
      exact h1
    · have h2 : quotientApp (functor.map (TopCat.ofHom f) ≫ inv) P hP q = q := by
        rw [IsIso.hom_inv_id, quotientApp_id]; rfl
      exact h2
  · intro hbij
    let invHom : ShapeCat.of (TopCat.of Y) ⟶ ShapeCat.of (TopCat.of X) :=
      { app := fun P _ hP ↦ (Equiv.ofBijective _ (hbij P hP)).symm
        naturality := fun {P Q} _ _ hP hQ φ q ↦ by
          apply (hbij Q hQ).1
          change ContinuousMap.Homotopic.Quotient.compLeft f
            ((Equiv.ofBijective _ (hbij Q hQ)).symm
              (ContinuousMap.Homotopic.Quotient.compRight φ q)) =
            ContinuousMap.Homotopic.Quotient.compLeft f
              (ContinuousMap.Homotopic.Quotient.compRight φ
                ((Equiv.ofBijective _ (hbij P hP)).symm q))
          have hL : ContinuousMap.Homotopic.Quotient.compLeft f
              ((Equiv.ofBijective _ (hbij Q hQ)).symm
                (ContinuousMap.Homotopic.Quotient.compRight φ q)) =
              ContinuousMap.Homotopic.Quotient.compRight φ q :=
            (Equiv.ofBijective _ (hbij Q hQ)).apply_symm_apply _
          have hcomm : ∀ r : ContinuousMap.Homotopic.Quotient Y P,
              ContinuousMap.Homotopic.Quotient.compLeft f
                (ContinuousMap.Homotopic.Quotient.compRight φ r) =
              ContinuousMap.Homotopic.Quotient.compRight φ
                (ContinuousMap.Homotopic.Quotient.compLeft f r) := fun r ↦ by
            induction r using ContinuousMap.Homotopic.Quotient.ind with | h g => rfl
          rw [hL, hcomm]
          exact congrArg (ContinuousMap.Homotopic.Quotient.compRight φ)
            ((Equiv.ofBijective _ (hbij P hP)).apply_symm_apply q).symm }
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · apply Hom.ext
      funext P _ hP q
      exact (Equiv.ofBijective _ (hbij P hP)).apply_symm_apply q
    · apply Hom.ext
      funext P _ hP q
      exact (Equiv.ofBijective _ (hbij P hP)).symm_apply_apply q

/-- Shape isomorphism induced by a homeomorphism `e : X ≃ₜ Y`. -/
@[expose] noncomputable def isoOfHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ShapeCat.of (TopCat.of X) ≅ ShapeCat.of (TopCat.of Y) where
  hom := functor.map (TopCat.ofHom (e : C(X, Y)))
  inv := functor.map (TopCat.ofHom (e.symm : C(Y, X)))
  hom_inv_id := by
    have h : TopCat.ofHom (e : C(X, Y)) ≫ TopCat.ofHom (e.symm : C(Y, X)) = 𝟙 (TopCat.of X) := by
      ext x; exact e.symm_apply_apply x
    exact (functor.map_comp _ _).symm.trans ((congrArg functor.map h).trans (functor.map_id _))
  inv_hom_id := by
    have h : TopCat.ofHom (e.symm : C(Y, X)) ≫ TopCat.ofHom (e : C(X, Y)) = 𝟙 (TopCat.of Y) := by
      ext y; exact e.apply_symm_apply y
    exact (functor.map_comp _ _).symm.trans ((congrArg functor.map h).trans (functor.map_id _))

@[simp]
theorem isoOfHomeomorph_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    (isoOfHomeomorph e).hom = functor.map (TopCat.ofHom (e : C(X, Y))) := rfl

@[simp]
theorem isoOfHomeomorph_inv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    (isoOfHomeomorph e).inv = functor.map (TopCat.ofHom (e.symm : C(Y, X))) := rfl

/-- Shape isomorphism induced by a homotopy equivalence `e : X ≃ₕ Y`. -/
@[expose] noncomputable def isoOfHomotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    ShapeCat.of (TopCat.of X) ≅ ShapeCat.of (TopCat.of Y) where
  hom := functor.map (TopCat.ofHom e.toFun)
  inv := functor.map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    apply Hom.ext
    funext P _ hP q
    induction q using ContinuousMap.Homotopic.Quotient.ind with | h g =>
    exact ContinuousMap.Homotopic.Quotient.sound
      (by simpa [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
        (ContinuousMap.Homotopic.refl g).comp e.left_inv)
  inv_hom_id := by
    apply Hom.ext
    funext P _ hP q
    induction q using ContinuousMap.Homotopic.Quotient.ind with | h g =>
    exact ContinuousMap.Homotopic.Quotient.sound
      (by simpa [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
        (ContinuousMap.Homotopic.refl g).comp e.right_inv)

private theorem not_homotopic_id_const_circle :
    ¬ (ContinuousMap.id Circle).Homotopic (ContinuousMap.const Circle (1 : Circle)) := by
  intro h
  let e : ContinuousMap.HomotopyEquiv Circle Unit :=
    { toFun := ContinuousMap.const Circle ()
      invFun := ContinuousMap.const Unit (1 : Circle)
      left_inv := h.symm
      right_inv := .refl _ }
  have : ContractibleSpace Circle := ⟨⟨e⟩⟩
  have : SimplyConnectedSpace Circle := inferInstance
  have : SimplyConnectedSpace (AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).toHomotopyEquiv.simplyConnectedSpace
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : Subsingleton (FundamentalGroup (AddCircle (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ))) :=
    inferInstance
  have heq :
      ((.of (.mk (AddCircle.zsmulLoop 1 0 1))) :
        FundamentalGroup (AddCircle (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ))) =
      .of (.mk (AddCircle.zsmulLoop 1 0 0)) :=
    Subsingleton.elim _ _
  have hw := congrArg AddCircle.windingNumber heq
  rw [AddCircle.windingNumber_zsmulLoop, AddCircle.windingNumber_zsmulLoop] at hw
  exact one_ne_zero hw

private theorem subsingleton_homotopicQuotient_punit_circle :
    Subsingleton (ContinuousMap.Homotopic.Quotient PUnit.{1} Circle) := by
  have : PathConnectedSpace Circle :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective.pathConnectedSpace
      (AddCircle.homeomorphCircle one_ne_zero).continuous
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  induction q₁, q₂ using ContinuousMap.Homotopic.Quotient.ind₂ with | h f g =>
  obtain ⟨γ⟩ := PathConnectedSpace.joined (f PUnit.unit) (g PUnit.unit)
  exact ContinuousMap.Homotopic.Quotient.sound
    ⟨{ toContinuousMap := ⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩
       map_zero_left := fun _ ↦ γ.source
       map_one_left := fun _ ↦ γ.target }⟩

/-- The circle `Circle` and the one-point space `PUnit` are not isomorphic in `TopCat.ShapeCat`. -/
theorem isEmpty_circle_iso_punit :
    IsEmpty (ShapeCat.of (TopCat.of Circle) ≅ ShapeCat.of (TopCat.of PUnit.{1})) := by
  refine ⟨fun e ↦ ?_⟩
  have hC := TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_circle
  have hinj : Function.Injective (quotientApp e.inv Circle hC) := by
    intro q₁ q₂ hq
    have h1 : quotientApp (e.hom ≫ e.inv) Circle hC q₁ =
        quotientApp (e.hom ≫ e.inv) Circle hC q₂ :=
      congrArg (quotientApp e.hom Circle hC) hq
    simpa [Iso.hom_inv_id] using h1
  have := subsingleton_homotopicQuotient_punit_circle
  have heq : ContinuousMap.Homotopic.Quotient.mk (ContinuousMap.id Circle) =
      ContinuousMap.Homotopic.Quotient.mk (ContinuousMap.const Circle (1 : Circle)) :=
    hinj (Subsingleton.elim _ _)
  exact not_homotopic_id_const_circle (ContinuousMap.Homotopic.Quotient.eq.mp heq)

/-- Shape endomorphisms of `Circle` are nontrivial, distinguished by `id` and `const 1`. -/
instance instNontrivialEndCircle :
    Nontrivial (ShapeCat.of (TopCat.of Circle) ⟶ ShapeCat.of (TopCat.of Circle)) := by
  refine ⟨⟨functor.map (TopCat.ofHom (ContinuousMap.id Circle)),
    functor.map (TopCat.ofHom (ContinuousMap.const Circle (1 : Circle))), fun h ↦ ?_⟩⟩
  have hC := TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_circle
  have hq := congrFun (congrArg (fun α ↦ quotientApp α Circle hC) h)
    (ContinuousMap.Homotopic.Quotient.mk (ContinuousMap.id Circle))
  exact not_homotopic_id_const_circle (ContinuousMap.Homotopic.Quotient.eq.mp hq)

end ShapeCat

end TopCat

namespace Papers.arxiv_2412_06942

open CategoryTheory Filter Set Topology
open scoped ContinuousMap

universe u v

/-! ### 1. Separation Reflections, Sharpe–Beattie–Marsden Relations, and Shape Criterion -/

/-- Any two topological $P$-reflections $\mu_1 : X \to Y_1$ and $\mu_2 : X \to Y_2$ of the same
topological space $X$ are homeomorphic via a unique homeomorphism $e : Y_1 \simeq_t Y_2$ commuting
with the reflection maps ($e \circ \mu_1 = \mu_2$). -/
theorem reflection_homeomorph_unique {P : CategoryTheory.ObjectProperty TopCat.{u}}
    {X Y₁ Y₂ : Type u} [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {μ₁ : C(X, Y₁)} {μ₂ : C(X, Y₂)}
    (h₁ : TopologicalSpace.IsTopologicalReflection P μ₁)
    (h₂ : TopologicalSpace.IsTopologicalReflection P μ₂) :
    ∃! e : Y₁ ≃ₜ Y₂, (e : C(Y₁, Y₂)).comp μ₁ = μ₂ :=
  h₁.existsUnique_homeomorph_comp_eq h₂

/-- Summary of the Sharpe–Beattie–Marsden relation hierarchy $R_1 \subseteq R_2 \subseteq R_3$ on
an arbitrary topological space $X$ and the realization of $X_H = X / R_3$ as a surjective
topological Hausdorff reflection:
1. $x\,R_1\,y$ (`nhdsInseparable X x y`) holds if and only if every pair of neighborhoods
   $U \in \mathcal{N}(x)$ and $V \in \mathcal{N}(y)$ has nonempty intersection;
2. $R_1$ is contained in its equivalence closure $R_2$ (`nhdsChainSetoid X`);
3. $R_2$ is contained in the Hausdorff-map kernel equivalence relation $R_3$
   (`hausdorffSetoid X`);
4. the quotient map $\mu_X : X \to X_H$ (`HausdorffReflection.mk X`) is a surjective topological
   reflection onto Hausdorff (`T2Space`) spaces. -/
theorem sharpe_beattie_marsden_relations (X : Type u) [TopologicalSpace X] :
    (∀ x y : X, TopologicalSpace.nhdsInseparable X x y ↔
      ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, (U ∩ V).Nonempty) ∧
    (∀ x y : X, TopologicalSpace.nhdsInseparable X x y →
      (TopologicalSpace.nhdsChainSetoid X).r x y) ∧
    TopologicalSpace.nhdsChainSetoid X ≤ TopologicalSpace.hausdorffSetoid X ∧
    TopologicalSpace.IsSurjectiveTopologicalReflection
      (fun Z : TopCat.{u} ↦ T2Space Z) (TopologicalSpace.HausdorffReflection.mk X) :=
  ⟨fun _ _ ↦ TopologicalSpace.nhdsInseparable_iff_forall_mem_nhds,
    fun _ _ h ↦ h.nhdsChain,
    TopologicalSpace.nhdsChain_le_hausdorffSetoid X,
    TopologicalSpace.HausdorffReflection.isSurjectiveTopologicalReflection X⟩

/-- **Mardešić's shape equivalence criterion**: for arbitrary topological spaces $X$ and $Y$, a
continuous map $f : C(X, Y)$ induces an isomorphism in Mardešić's shape category `TopCat.ShapeCat`
if and only if precomposition `[Y, P] → [X, P]`, $[h] \mapsto [h \circ f]$, is bijective for every
metrizable absolute neighborhood retract $P$. -/
theorem isIso_shapeFunctor_map_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    CategoryTheory.IsIso (TopCat.ShapeCat.functor.map (TopCat.ofHom f)) ↔
      ∀ (P : Type u) [TopologicalSpace P],
        TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P →
        Function.Bijective (ContinuousMap.Homotopic.Quotient.compLeft (Y := P) f) :=
  TopCat.ShapeCat.isIso_functor_map_iff_bijective_compLeft f

/-! ### 2. Compatibility of Hausdorff Reflection with Cylinder Products $X \times I$ -/

private theorem isQuotientMap_prodMap_id {X₀ X Y : Type*}
    [TopologicalSpace X₀] [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    {q : X₀ → X} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (Prod.map q (id : Y → Y)) := by
  rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
  refine ⟨fun U ↦ ⟨fun hpre ↦ ?_, fun hU ↦ hU.preimage (hq.continuous.prodMap continuous_id)⟩,
    hq.surjective.prodMap Function.surjective_id⟩
  let τ : TopologicalSpace (X × Y) :=
    TopologicalSpace.coinduced (Prod.map q (id : Y → Y)) instTopologicalSpaceProd
  have hcont : @Continuous (X × Y) (X × Y) instTopologicalSpaceProd τ id :=
    @Topology.IsQuotientMap.continuous_lift_prod_left X₀ X Y (X × Y) _ _ _ τ _ q hq id
      (@continuous_coinduced_rng (X₀ × Y) (X × Y) (Prod.map q (id : Y → Y))
        instTopologicalSpaceProd)
  exact @Continuous.isOpen_preimage (X × Y) (X × Y) instTopologicalSpaceProd τ id hcont U hpre

/-- For any topological space $X$, the product map
$\mu_X \times \mathrm{id}_I : X \times I \to X_H \times I$ sending $(x, t)$ to $(\mu_X(x), t)$ is a
topological quotient map, since $\mu_X : X \to X_H$ is a quotient map and the compact unit interval
$I = [0, 1]$ is locally compact. -/
theorem isQuotientMap_hausdorffReflectionMk_prodMap_id (X : Type u) [TopologicalSpace X] :
    Topology.IsQuotientMap
      ((TopologicalSpace.HausdorffReflection.mk X).prodMap (.id unitInterval)) :=
  isQuotientMap_prodMap_id (TopologicalSpace.HausdorffReflection.isQuotientMap_mk X)

private theorem hausdorffSetoid_prod_unitInterval_of_prodMap_eq {X : Type u}
    [TopologicalSpace X] (p₁ p₂ : X × unitInterval)
    (hp : ((TopologicalSpace.HausdorffReflection.mk X).prodMap (.id unitInterval)) p₁ =
      ((TopologicalSpace.HausdorffReflection.mk X).prodMap (.id unitInterval)) p₂) :
    (TopologicalSpace.hausdorffSetoid (X × unitInterval)).r p₁ p₂ := by
  rcases p₁ with ⟨x, t₁⟩
  rcases p₂ with ⟨y, t₂⟩
  have hmk : TopologicalSpace.HausdorffReflection.mk X x =
      TopologicalSpace.HausdorffReflection.mk X y :=
    congrArg Prod.fst hp
  have ht : t₁ = t₂ := congrArg Prod.snd hp
  subst ht
  let slice : C(X, TopologicalSpace.HausdorffReflection (X × unitInterval)) :=
    (TopologicalSpace.HausdorffReflection.mk (X × unitInterval)).comp
      (ContinuousMap.prodMk (.id X) (.const X t₁))
  let g : C(TopologicalSpace.HausdorffReflection X,
      TopologicalSpace.HausdorffReflection (X × unitInterval)) :=
    TopologicalSpace.HausdorffReflection.desc slice
  have hgx : g (TopologicalSpace.HausdorffReflection.mk X x) =
      TopologicalSpace.HausdorffReflection.mk (X × unitInterval) (x, t₁) :=
    TopologicalSpace.HausdorffReflection.desc_mk slice x
  have hgy : g (TopologicalSpace.HausdorffReflection.mk X y) =
      TopologicalSpace.HausdorffReflection.mk (X × unitInterval) (y, t₁) :=
    TopologicalSpace.HausdorffReflection.desc_mk slice y
  have hslice : TopologicalSpace.HausdorffReflection.mk (X × unitInterval) (x, t₁) =
      TopologicalSpace.HausdorffReflection.mk (X × unitInterval) (y, t₁) :=
    hgx.symm.trans ((congrArg g hmk).trans hgy)
  exact TopologicalSpace.HausdorffReflection.mk_eq_mk_iff.mp hslice

/-- Canonical homeomorphism $(X \times I)_H \simeq_t X_H \times I$ between the Hausdorff reflection
of $X \times I$ (where $I = [0, 1]$ is `unitInterval`) and $X_H \times I$, obtained by descending
the quotient map $\mu_X \times \mathrm{id}_I$ and identifying its fibers via slice descents
$X_H \to (X \times I)_H$. -/
noncomputable def hausdorffReflectionProdUnitIntervalHomeomorph (X : Type u)
    [TopologicalSpace X] :
    TopologicalSpace.HausdorffReflection (X × unitInterval) ≃ₜ
      TopologicalSpace.HausdorffReflection X × unitInterval :=
  TopologicalSpace.HausdorffReflection.homeomorphOfQuotientMap
    (isQuotientMap_hausdorffReflectionMk_prodMap_id X)
    hausdorffSetoid_prod_unitInterval_of_prodMap_eq

@[simp, grind =]
theorem hausdorffReflectionProdUnitIntervalHomeomorph_mk (X : Type u) [TopologicalSpace X]
    (x : X) (t : unitInterval) :
    hausdorffReflectionProdUnitIntervalHomeomorph X
      (TopologicalSpace.HausdorffReflection.mk (X × unitInterval) (x, t)) =
      (TopologicalSpace.HausdorffReflection.mk X x, t) :=
  TopologicalSpace.HausdorffReflection.homeomorphOfQuotientMap_apply_mk
    (isQuotientMap_hausdorffReflectionMk_prodMap_id X)
    hausdorffSetoid_prod_unitInterval_of_prodMap_eq (x, t)

@[simp, grind =]
theorem hausdorffReflectionProdUnitIntervalHomeomorph_symm_mk (X : Type u) [TopologicalSpace X]
    (x : X) (t : unitInterval) :
    (hausdorffReflectionProdUnitIntervalHomeomorph X).symm
      (TopologicalSpace.HausdorffReflection.mk X x, t) =
      TopologicalSpace.HausdorffReflection.mk (X × unitInterval) (x, t) :=
  TopologicalSpace.HausdorffReflection.homeomorphOfQuotientMap_symm_apply_apply_mk
    (isQuotientMap_hausdorffReflectionMk_prodMap_id X)
    hausdorffSetoid_prod_unitInterval_of_prodMap_eq (x, t)

/-- For every topological space $X$, the Hausdorff reflection $(X \times I)_H$ of the cylinder
$X \times I$ is homeomorphic to $X_H \times I$. -/
theorem nonempty_hausdorffReflection_prod_unitInterval_homeomorph (X : Type u)
    [TopologicalSpace X] :
    Nonempty
      (TopologicalSpace.HausdorffReflection (X × unitInterval) ≃ₜ
        TopologicalSpace.HausdorffReflection X × unitInterval) :=
  ⟨hausdorffReflectionProdUnitIntervalHomeomorph X⟩

/-- Symmetrical canonical homeomorphism $(I \times X)_H \simeq_t I \times X_H$ obtained by swapping
product coordinates in `hausdorffReflectionProdUnitIntervalHomeomorph`. -/
noncomputable def hausdorffReflectionUnitIntervalProdHomeomorph (X : Type u)
    [TopologicalSpace X] :
    TopologicalSpace.HausdorffReflection (unitInterval × X) ≃ₜ
      unitInterval × TopologicalSpace.HausdorffReflection X :=
  (Homeomorph.prodComm unitInterval X).hausdorffReflectionCongr.trans
    ((hausdorffReflectionProdUnitIntervalHomeomorph X).trans
      (Homeomorph.prodComm (TopologicalSpace.HausdorffReflection X) unitInterval))

@[simp, grind =]
theorem hausdorffReflectionUnitIntervalProdHomeomorph_mk (X : Type u) [TopologicalSpace X]
    (t : unitInterval) (x : X) :
    hausdorffReflectionUnitIntervalProdHomeomorph X
      (TopologicalSpace.HausdorffReflection.mk (unitInterval × X) (t, x)) =
      (t, TopologicalSpace.HausdorffReflection.mk X x) := by
  dsimp only [hausdorffReflectionUnitIntervalProdHomeomorph, Homeomorph.trans_apply]
  rw [Homeomorph.hausdorffReflectionCongr_mk]
  change Homeomorph.prodComm _ _
    (hausdorffReflectionProdUnitIntervalHomeomorph X
      (TopologicalSpace.HausdorffReflection.mk (X × unitInterval) (x, t))) = _
  rw [hausdorffReflectionProdUnitIntervalHomeomorph_mk]
  rfl

@[simp, grind =]
theorem hausdorffReflectionUnitIntervalProdHomeomorph_symm_mk (X : Type u) [TopologicalSpace X]
    (t : unitInterval) (x : X) :
    (hausdorffReflectionUnitIntervalProdHomeomorph X).symm
      (t, TopologicalSpace.HausdorffReflection.mk X x) =
      TopologicalSpace.HausdorffReflection.mk (unitInterval × X) (t, x) :=
  (hausdorffReflectionUnitIntervalProdHomeomorph X).injective <| by
    rw [Homeomorph.apply_symm_apply, hausdorffReflectionUnitIntervalProdHomeomorph_mk]

/-! ### 3. Hausdorff Reflection Preserves Shape -/

/-- Two continuous maps $h_1, h_2 : X_H \to P$ from the Hausdorff reflection of $X$ into a
Hausdorff space $P$ have freely homotopic precompositions $h_1 \circ \mu_X$ and $h_2 \circ \mu_X$
if and only if $h_1$ and $h_2$ are freely homotopic: any homotopy $G : X \times I \to P$ factors
uniquely through $(X \times I)_H \simeq_t X_H \times I$ to define a homotopy $F : X_H \times I \to
P$ between $h_1$ and $h_2$. -/
@[simp, grind =]
theorem homotopic_comp_hausdorffReflectionMk_iff {X : Type u} {P : Type v}
    [TopologicalSpace X] [TopologicalSpace P] [T2Space P]
    (h₁ h₂ : C(TopologicalSpace.HausdorffReflection X, P)) :
    (h₁.comp (TopologicalSpace.HausdorffReflection.mk X)).Homotopic
      (h₂.comp (TopologicalSpace.HausdorffReflection.mk X)) ↔
      h₁.Homotopic h₂ := by
  refine ⟨fun ⟨H⟩ ↦ ?_, fun h ↦ h.comp (.refl (TopologicalSpace.HausdorffReflection.mk X))⟩
  let G : C(X × unitInterval, P) := H.toContinuousMap.comp ContinuousMap.prodSwap
  let F₀ : C(TopologicalSpace.HausdorffReflection (X × unitInterval), P) :=
    TopologicalSpace.HausdorffReflection.desc G
  let F : C(TopologicalSpace.HausdorffReflection X × unitInterval, P) :=
    F₀.comp (hausdorffReflectionProdUnitIntervalHomeomorph X).symm
  refine ⟨{
    toContinuousMap := F.comp ContinuousMap.prodSwap
    map_zero_left := fun p ↦ ?_
    map_one_left := fun p ↦ ?_
  }⟩
  · refine TopologicalSpace.HausdorffReflection.ind (fun x ↦ ?_) p
    change F₀ ((hausdorffReflectionProdUnitIntervalHomeomorph X).symm
      (TopologicalSpace.HausdorffReflection.mk X x, 0)) = h₁ _
    rw [hausdorffReflectionProdUnitIntervalHomeomorph_symm_mk]
    exact (TopologicalSpace.HausdorffReflection.desc_mk G (x, 0)).trans (H.map_zero_left x)
  · refine TopologicalSpace.HausdorffReflection.ind (fun x ↦ ?_) p
    change F₀ ((hausdorffReflectionProdUnitIntervalHomeomorph X).symm
      (TopologicalSpace.HausdorffReflection.mk X x, 1)) = h₂ _
    rw [hausdorffReflectionProdUnitIntervalHomeomorph_symm_mk]
    exact (TopologicalSpace.HausdorffReflection.desc_mk G (x, 1)).trans (H.map_one_left x)

/-- For every topological space $X$ and every Hausdorff (`T2Space`) space $P$, precomposition with
the Hausdorff reflection map $\mu_X : X \to X_H$ induces a bijection $[X_H, P] \to [X, P]$ on free
homotopy classes of continuous maps. -/
theorem bijective_compLeft_hausdorffReflectionMk {X : Type u} [TopologicalSpace X]
    (P : Type v) [TopologicalSpace P] [T2Space P] :
    Function.Bijective
      (ContinuousMap.Homotopic.Quotient.compLeft (Y := P)
        (TopologicalSpace.HausdorffReflection.mk X)) := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · induction q₁, q₂ using ContinuousMap.Homotopic.Quotient.ind₂ with | h h₁ h₂ =>
    rw [ContinuousMap.Homotopic.Quotient.compLeft_mk,
      ContinuousMap.Homotopic.Quotient.compLeft_mk,
      ContinuousMap.Homotopic.Quotient.eq,
      homotopic_comp_hausdorffReflectionMk_iff] at hq
    exact ContinuousMap.Homotopic.Quotient.sound hq
  · induction q using ContinuousMap.Homotopic.Quotient.ind with | h g =>
    refine ⟨.mk (TopologicalSpace.HausdorffReflection.desc g), ?_⟩
    rw [ContinuousMap.Homotopic.Quotient.compLeft_mk,
      TopologicalSpace.HausdorffReflection.desc_comp_mk]

/-- Canonical bijection $[X_H, P] \simeq [X, P]$ induced by precomposition with the Hausdorff
reflection $\mu_X : X \to X_H$ for any topological space $X$ and Hausdorff space $P$. -/
noncomputable def homotopicQuotientHausdorffReflectionEquiv (X : Type u) (P : Type v)
    [TopologicalSpace X] [TopologicalSpace P] [T2Space P] :
    ContinuousMap.Homotopic.Quotient (TopologicalSpace.HausdorffReflection X) P ≃
      ContinuousMap.Homotopic.Quotient X P :=
  Equiv.ofBijective
    (ContinuousMap.Homotopic.Quotient.compLeft (Y := P)
      (TopologicalSpace.HausdorffReflection.mk X))
    (bijective_compLeft_hausdorffReflectionMk P)

@[simp, grind =]
theorem homotopicQuotientHausdorffReflectionEquiv_apply {X : Type u} {P : Type v}
    [TopologicalSpace X] [TopologicalSpace P] [T2Space P]
    (q : ContinuousMap.Homotopic.Quotient (TopologicalSpace.HausdorffReflection X) P) :
    homotopicQuotientHausdorffReflectionEquiv X P q =
      ContinuousMap.Homotopic.Quotient.compLeft (TopologicalSpace.HausdorffReflection.mk X) q := by
  rfl

@[simp, grind =]
theorem homotopicQuotientHausdorffReflectionEquiv_symm_mk {X : Type u} {P : Type v}
    [TopologicalSpace X] [TopologicalSpace P] [T2Space P] (g : C(X, P)) :
    (homotopicQuotientHausdorffReflectionEquiv X P).symm (.mk g) =
      .mk (TopologicalSpace.HausdorffReflection.desc g) := by
  apply (homotopicQuotientHausdorffReflectionEquiv X P).injective
  rw [Equiv.apply_symm_apply, homotopicQuotientHausdorffReflectionEquiv_apply,
    ContinuousMap.Homotopic.Quotient.compLeft_mk,
    TopologicalSpace.HausdorffReflection.desc_comp_mk]

/-- For every topological space $X$, the Hausdorff reflection map $\mu_X : X \to X_H$ induces an
isomorphism in Mardešić's shape category `TopCat.ShapeCat`. -/
theorem isIso_shapeFunctor_hausdorffReflectionMk (X : Type u) [TopologicalSpace X] :
    CategoryTheory.IsIso
      (TopCat.ShapeCat.functor.map
        (TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk X))) := by
  rw [isIso_shapeFunctor_map_iff]
  intro P _ hP
  have : T2Space P := hP.t2Space
  exact bijective_compLeft_hausdorffReflectionMk P

/-- **Hausdorff reflection preserves shape**: canonical isomorphism $X \cong X_H$ in Mardešić's
shape category `TopCat.ShapeCat` induced by the Hausdorff reflection $\mu_X : X \to X_H$ of an
arbitrary topological space $X$. -/
noncomputable def hausdorffReflectionShapeIso (X : Type u) [TopologicalSpace X] :
    TopCat.ShapeCat.of (TopCat.of X) ≅
      TopCat.ShapeCat.of (TopCat.of (TopologicalSpace.HausdorffReflection X)) :=
  @CategoryTheory.asIso _ _ _ _
    (TopCat.ShapeCat.functor.map (TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk X)))
    (isIso_shapeFunctor_hausdorffReflectionMk X)

@[simp, grind =]
theorem hausdorffReflectionShapeIso_hom (X : Type u) [TopologicalSpace X] :
    (hausdorffReflectionShapeIso X).hom =
      TopCat.ShapeCat.functor.map (TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk X)) := by
  rfl

/-- The inverse shape morphism $(X \cong X_H)^{-1} : X_H \to X$ acts on free homotopy classes
$[X, P] \to [X_H, P]$ into any metrizable ANR $P$ by universal Hausdorff descent
$[g] \mapsto [\mathrm{desc}(g)]$. -/
@[simp, grind =]
theorem quotientApp_hausdorffReflectionShapeIso_inv_mk (X : Type u) [TopologicalSpace X]
    (P : Type u) [TopologicalSpace P]
    (hP : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable P) (g : C(X, P)) :
    TopCat.ShapeCat.quotientApp (hausdorffReflectionShapeIso X).inv P hP (.mk g) =
      @ContinuousMap.Homotopic.Quotient.mk _ _ _ _
        (@TopologicalSpace.HausdorffReflection.desc X P _ _ hP.t2Space g) := by
  have : T2Space P := hP.t2Space
  have hhom : TopCat.ShapeCat.quotientApp (hausdorffReflectionShapeIso X).hom P hP =
      ContinuousMap.Homotopic.Quotient.compLeft (TopologicalSpace.HausdorffReflection.mk X) :=
    TopCat.ShapeCat.quotientApp_functor_map
      (TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk X)) P hP
  apply (bijective_compLeft_hausdorffReflectionMk P).1
  rw [← hhom, ← TopCat.ShapeCat.quotientApp_comp_apply, Iso.hom_inv_id,
    TopCat.ShapeCat.quotientApp_id, id_eq, hhom,
    ContinuousMap.Homotopic.Quotient.compLeft_mk,
    TopologicalSpace.HausdorffReflection.desc_comp_mk]

/-- Every topological space $X$ has the same shape type as its Hausdorff reflection $X_H$. -/
theorem nonempty_shapeIso_hausdorffReflection (X : Type u) [TopologicalSpace X] :
    Nonempty
      (TopCat.ShapeCat.of (TopCat.of X) ≅
        TopCat.ShapeCat.of (TopCat.of (TopologicalSpace.HausdorffReflection X))) :=
  ⟨hausdorffReflectionShapeIso X⟩

/-- Any topological Hausdorff reflection $\mu : X \to Y$ induces an isomorphism in Mardešić's shape
category `TopCat.ShapeCat`. -/
theorem isIso_shapeFunctor_of_isTopologicalReflection_t2Space {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {μ : C(X, Y)}
    (hμ : TopologicalSpace.IsTopologicalReflection (fun Z : TopCat.{u} ↦ T2Space Z) μ) :
    CategoryTheory.IsIso (TopCat.ShapeCat.functor.map (TopCat.ofHom μ)) := by
  obtain ⟨e, he, -⟩ :=
    reflection_homeomorph_unique (TopologicalSpace.HausdorffReflection.isTopologicalReflection X) hμ
  have hcomp : TopCat.ofHom μ =
      TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk X) ≫ TopCat.ofHom (e : C(_, Y)) := by
    ext x
    exact (DFunLike.congr_fun he x).symm
  have hmap : TopCat.ShapeCat.functor.map (TopCat.ofHom μ) =
      (hausdorffReflectionShapeIso X ≪≫ TopCat.ShapeCat.isoOfHomeomorph e).hom := by
    rw [hcomp, TopCat.ShapeCat.functor.map_comp]
    rfl
  rw [hmap]
  exact (hausdorffReflectionShapeIso X ≪≫ TopCat.ShapeCat.isoOfHomeomorph e).isIso_hom

/-! ### 4. Concrete Non-Hausdorff Benchmark: The Line with Two Origins -/

/-- Canonical shape isomorphism between the non-Hausdorff line with two origins
`TopologicalSpace.LineWithTwoOrigins` and the Euclidean real line $\mathbb{R}$, obtained by
composing `hausdorffReflectionShapeIso` with the Hausdorff reflection homeomorphism
`LineWithTwoOrigins.hausdorffReflectionHomeomorphReal`. -/
noncomputable def lineWithTwoOriginsShapeIsoReal :
    TopCat.ShapeCat.of (TopCat.of TopologicalSpace.LineWithTwoOrigins) ≅
      TopCat.ShapeCat.of (TopCat.of ℝ) :=
  hausdorffReflectionShapeIso TopologicalSpace.LineWithTwoOrigins ≪≫
    TopCat.ShapeCat.isoOfHomeomorph
      TopologicalSpace.LineWithTwoOrigins.hausdorffReflectionHomeomorphReal

@[simp, grind =]
theorem lineWithTwoOriginsShapeIsoReal_hom :
    lineWithTwoOriginsShapeIsoReal.hom =
      TopCat.ShapeCat.functor.map
        (TopCat.ofHom
          ⟨TopologicalSpace.LineWithTwoOrigins.proj,
            TopologicalSpace.LineWithTwoOrigins.continuous_proj⟩) := by
  have hcomp :
      TopCat.ofHom
          ⟨TopologicalSpace.LineWithTwoOrigins.proj,
            TopologicalSpace.LineWithTwoOrigins.continuous_proj⟩ =
        TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk TopologicalSpace.LineWithTwoOrigins) ≫
          TopCat.ofHom
            (TopologicalSpace.LineWithTwoOrigins.hausdorffReflectionHomeomorphReal : C(_, ℝ)) := by
    ext q
    exact (TopologicalSpace.LineWithTwoOrigins.hausdorffReflectionHomeomorphReal_mk q).symm
  rw [hcomp, TopCat.ShapeCat.functor.map_comp]
  rfl

/-- The line with two origins is not homeomorphic to $\mathbb{R}$, since $\mathbb{R}$ is Hausdorff
whereas `LineWithTwoOrigins` is not. -/
theorem isEmpty_lineWithTwoOrigins_homeomorph_real :
    IsEmpty (TopologicalSpace.LineWithTwoOrigins ≃ₜ ℝ) :=
  ⟨fun e ↦ TopologicalSpace.LineWithTwoOrigins.not_t2Space e.isEmbedding.t2Space⟩

/-- Domain-authentic non-vacuity witness: `TopologicalSpace.LineWithTwoOrigins` is a non-Hausdorff
topological space (not homeomorphic to $\mathbb{R}$) whose shape in `TopCat.ShapeCat` is isomorphic
to $\mathbb{R}$. -/
theorem not_t2Space_lineWithTwoOrigins_and_nonempty_shapeIso_real :
    ¬ T2Space TopologicalSpace.LineWithTwoOrigins ∧
      IsEmpty (TopologicalSpace.LineWithTwoOrigins ≃ₜ ℝ) ∧
      Nonempty
        (TopCat.ShapeCat.of (TopCat.of TopologicalSpace.LineWithTwoOrigins) ≅
          TopCat.ShapeCat.of (TopCat.of ℝ)) :=
  ⟨TopologicalSpace.LineWithTwoOrigins.not_t2Space,
    isEmpty_lineWithTwoOrigins_homeomorph_real,
    ⟨lineWithTwoOriginsShapeIsoReal⟩⟩

end Papers.arxiv_2412_06942
