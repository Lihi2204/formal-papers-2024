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

public import Papers.arxiv_2410_04674.SaturatedWeights

/-!
# `T`-Closed Weights, the Category `qMet^t`, and the Closure Adjunction

This module formalizes the theory of `T`-closed weights in Section 4 of Kai Wang and Dexue Zhang,
*"The bounded ideal monad on the category of quasi-metric spaces and its algebras"*
(`arXiv:2410.04674`), up to the `T`-colimit preservation of `s : X → σ X`:

- The category `QMetT T` (`qMet^t`) of quasi-metric spaces and non-expansive maps preserving
  `T`-colimits, with its faithful forgetful functor `qMetTToQMet T : QMetT T ⥤ QMet`.
- `T`-closed weights (`IsTClosedWeight`) and their equivalence with preservation of `T`-colimits
  into `([0, ∞], d_R)` (`isTClosedWeight_iff_preservesTColimits`).
- The subspace `SigmaSpace T X` (`σ X`) of `T`-closed weights, closure under representables,
  arbitrary suprema, constant truncated subtraction, and binary meets under `T`-distributivity,
  weighted limits of `sigmaIncl T X`, completeness, and cocompleteness of `SigmaSpace T X`.
- The closure adjunction `tClosure T X ⊣ sigmaIncl T X` (`c ⊣ i`), the induced adjunction
  `tPushforward T f ⊣ tPullback T f hf` (`f̂ ⊣ f⁻¹`), and `T`-colimit preservation of the
  canonical isometric embedding `sMap T X : X → SigmaSpace T X`.

## Main declarations

* `Papers.arxiv_2410_04674.QMetT`, `Papers.arxiv_2410_04674.QMetTHom`,
  `Papers.arxiv_2410_04674.qMetTToQMet`
* `Papers.arxiv_2410_04674.IsTClosedWeight`, `Papers.arxiv_2410_04674.Weight.toENNRealR`,
  `Papers.arxiv_2410_04674.isTClosedWeight_iff_preservesTColimits`
* `Papers.arxiv_2410_04674.SigmaSpace`, `Papers.arxiv_2410_04674.sigmaIncl`,
  `Papers.arxiv_2410_04674.sigmaLimCoweight`, `Papers.arxiv_2410_04674.isComplete_sigmaSpace`,
  `Papers.arxiv_2410_04674.isCocomplete_sigmaSpace`
* `Papers.arxiv_2410_04674.tClosure`, `Papers.arxiv_2410_04674.tClosure_isLeftAdjoint`
* `Papers.arxiv_2410_04674.tPullback`, `Papers.arxiv_2410_04674.tPushforward`,
  `Papers.arxiv_2410_04674.tPushforward_isLeftAdjoint`
* `Papers.arxiv_2410_04674.sMap`, `Papers.arxiv_2410_04674.sMap_preservesTColimits`

## Source correspondence

* `main.tex`, Section 4 (lines 403–425):
  - Category `qMet^t` (line 403)
  - `T`-closed weights and preservation of `T`-colimits into `([0, ∞], d_R)` (lines 405–408)
  - Subspace `σ X`, closure properties, completeness, and cocompleteness (lines 409–414)
  - Closure operator `c ⊣ i` and induced adjunction `f̂ ⊣ f⁻¹` (lines 416–418)
  - Canonical map `s : X → σ X` preserving `T`-colimits (`\label{s is T-cocontinuous}`,
    lines 420–425)

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory Set

namespace Papers.arxiv_2410_04674

universe u

/-! ### The Category `QMetT` of Quasi-Metric Spaces and `T`-Cocontinuous Maps -/

/-- Bundled object of the category of quasi-metric spaces with `T`-colimit-preserving
non-expansive maps (`qMet^t`, main.tex line 403). -/
structure QMetT (T : WeightClass.{u}) : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Quasi-metric space structure on `carrier`. -/
  [str : QuasiMetricSpace carrier]

instance instQuasiMetricSpaceQMetTCarrier {T : WeightClass.{u}} (X : QMetT T) :
    QuasiMetricSpace X.carrier :=
  X.str

instance instCoeSortQMetT (T : WeightClass.{u}) : CoeSort (QMetT T) (Type u) :=
  ⟨QMetT.carrier⟩

/-- Construct an object of `QMetT T` from a quasi-metric space `X`. -/
@[expose] def QMetT.of (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] : QMetT T :=
  ⟨X⟩

@[simp]
theorem QMetT.coe_of (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    (QMetT.of T X : Type u) = X := by rfl

/-- Underlying `QMet` object of an object in `QMetT T`. -/
@[expose] def QMetT.toQMet {T : WeightClass.{u}} (X : QMetT T) : QMet.{u} :=
  QMet.of X.carrier

/-- Bundled morphism in `QMetT T`: a non-expansive map preserving `T`-colimits
(main.tex, line 403). -/
structure QMetTHom (T : WeightClass.{u}) (X Y : QMetT T) where
  /-- Underlying non-expansive map. -/
  toMap : NonExpansiveMap X Y
  /-- Preservation of `T`-colimits. -/
  preserves' : PreservesTColimits T toMap

instance instFunLikeQMetTHom (T : WeightClass.{u}) (X Y : QMetT T) :
    FunLike (QMetTHom T X Y) X Y where
  coe f := f.toMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

@[ext]
theorem QMetTHom.ext {T : WeightClass.{u}} {X Y : QMetT T} {f g : QMetTHom T X Y}
    (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem QMetTHom.coe_toMap {T : WeightClass.{u}} {X Y : QMetT T} (f : QMetTHom T X Y) :
    ⇑f.toMap = ⇑f := by rfl

/-- Category structure on `QMetT T` with `T`-colimit-preserving non-expansive maps as
morphisms (main.tex, line 403). -/
instance instCategoryQMetT (T : WeightClass.{u}) : Category.{u, u + 1} (QMetT T) where
  Hom X Y := QMetTHom T X Y
  id X :=
    { toMap := NonExpansiveMap.id X
      preserves' := preservesTColimits_id T X }
  comp f g :=
    { toMap := g.toMap.comp f.toMap
      preserves' := preservesTColimits_comp T f.preserves' g.preserves' }
  id_comp _ := QMetTHom.ext fun _ ↦ rfl
  comp_id _ := QMetTHom.ext fun _ ↦ rfl
  assoc _ _ _ := QMetTHom.ext fun _ ↦ rfl

/-- Underlying `NonExpansiveMap` of a morphism in `QMetT T`. -/
@[expose] def QMetT.homToMap {T : WeightClass.{u}} {X Y : QMetT T} (f : X ⟶ Y) :
    NonExpansiveMap X Y :=
  f.toMap

/-- Package a `T`-colimit-preserving `NonExpansiveMap` as a morphism in `QMetT T`. -/
@[expose] def QMetT.ofHom {T : WeightClass.{u}} {X Y : QMetT T} (f : NonExpansiveMap X Y)
    (hf : PreservesTColimits T f) : X ⟶ Y :=
  ⟨f, hf⟩

@[simp]
theorem QMetT.homToMap_id {T : WeightClass.{u}} (X : QMetT T) :
    QMetT.homToMap (𝟙 X) = NonExpansiveMap.id X := by rfl

@[simp]
theorem QMetT.homToMap_comp {T : WeightClass.{u}} {X Y Z : QMetT T}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    QMetT.homToMap (f ≫ g) = (QMetT.homToMap g).comp (QMetT.homToMap f) := by rfl

@[simp]
theorem QMetT.homToMap_ofHom {T : WeightClass.{u}} {X Y : QMetT T}
    (f : NonExpansiveMap X Y) (hf : PreservesTColimits T f) :
    QMetT.homToMap (QMetT.ofHom f hf) = f := by rfl

theorem QMetT.homToMap_injective {T : WeightClass.{u}} {X Y : QMetT T} :
    Function.Injective (QMetT.homToMap (T := T) (X := X) (Y := Y)) := by
  intro f g h
  cases f
  cases g
  dsimp [QMetT.homToMap] at h
  subst h
  rfl

theorem QMetT.hom_ext {T : WeightClass.{u}} {X Y : QMetT T} {f g : X ⟶ Y}
    (h : ∀ x : X, QMetT.homToMap f x = QMetT.homToMap g x) : f = g :=
  QMetT.homToMap_injective (NonExpansiveMap.ext h)

/-- Every morphism in `QMetT T` preserves `T`-colimits. -/
theorem QMetT.preservesTColimits {T : WeightClass.{u}} {X Y : QMetT T} (f : X ⟶ Y) :
    PreservesTColimits T (QMetT.homToMap f) :=
  f.preserves'

/-- Forgetful functor from `QMetT T` to `QMet`. -/
@[expose] def qMetTToQMet (T : WeightClass.{u}) : QMetT T ⥤ QMet.{u} where
  obj X := X.toQMet
  map f := QMet.ofHom (QMetT.homToMap f)
  map_id _ := QMet.hom_ext fun _ ↦ rfl
  map_comp _ _ := QMet.hom_ext fun _ ↦ rfl

@[simp]
theorem qMetTToQMet_obj_coe (T : WeightClass.{u}) (X : QMetT T) :
    ((qMetTToQMet T).obj X : Type u) = X := by rfl

@[simp]
theorem qMetTToQMet_map (T : WeightClass.{u}) {X Y : QMetT T} (f : X ⟶ Y) :
    QMet.homToMap ((qMetTToQMet T).map f) = QMetT.homToMap f := by rfl

instance instFaithfulQMetTToQMet (T : WeightClass.{u}) : (qMetTToQMet T).Faithful where
  map_injective h := QMetT.hom_ext fun x ↦ congrArg (fun m ↦ QMet.homToMap m x) h

/-! ### `T`-Closed Weights and Preservation of `T`-Colimits into `([0, ∞], d_R)` -/

/-- A weight `φ : Weight X` is *`T`-closed* if for every `ψ ∈ T.mem X` admitting a colimit
`b : X`, `φ b ≤ qdist ψ.toWeight φ` (main.tex, line 405). -/
def IsTClosedWeight (T : WeightClass.{u}) {X : Type u} [QuasiMetricSpace X] (φ : Weight X) :
    Prop :=
  ∀ (ψ : T.Space X) (b : X), IsWeightColimit ψ.toWeight b → φ b ≤ qdist ψ.toWeight φ

@[simp, grind =]
theorem isTClosedWeight_iff (T : WeightClass.{u}) {X : Type u} [QuasiMetricSpace X]
    {φ : Weight X} :
    IsTClosedWeight T φ ↔
      ∀ (ψ : T.Space X) (b : X), IsWeightColimit ψ.toWeight b → φ b ≤ qdist ψ.toWeight φ :=
  Iff.rfl

/-- View a weight `φ : Weight X` as a non-expansive map `(X, d) → ([0, ∞], d_R)`
(main.tex, line 407). -/
def Weight.toENNRealR {X : Type u} [QuasiMetricSpace X] (φ : Weight X) :
    NonExpansiveMap X ENNRealR where
  toFun x := ⟨φ x⟩
  nonExpansive' x y := by
    rw [qdist_ennrealR]
    exact φ.sub_le_qdist x y

@[simp]
theorem Weight.toENNRealR_apply {X : Type u} [QuasiMetricSpace X] (φ : Weight X) (x : X) :
    φ.toENNRealR x = ⟨φ x⟩ := by rfl

private lemma ennreal_tsub_right_comm (a b c : ℝ≥0∞) : a - b - c = a - c - b := by
  refine le_antisymm ?_ ?_
  · rw [tsub_le_iff_right, tsub_le_iff_right]
    have h1 : a ≤ (a - c) + c := le_tsub_add
    have h2 : a - c ≤ (a - c - b) + b := le_tsub_add
    calc
      a ≤ ((a - c - b) + b) + c := h1.trans (add_le_add h2 le_rfl)
      _ = ((a - c - b) + c) + b := by ac_rfl
  · rw [tsub_le_iff_right, tsub_le_iff_right]
    have h1 : a ≤ (a - b) + b := le_tsub_add
    have h2 : a - b ≤ (a - b - c) + c := le_tsub_add
    calc
      a ≤ ((a - b - c) + c) + b := h1.trans (add_le_add h2 le_rfl)
      _ = ((a - b - c) + b) + c := by ac_rfl

/-- For any weights `φ, ψ : Weight X`, the colimit of `φ.toENNRealR` weighted by `ψ` in
`([0, ∞], d_R)` is `⟨qdist ψ φ⟩` (main.tex, line 407). -/
theorem isWeightColimit_pushforward_toENNRealR {X : Type u} [QuasiMetricSpace X]
    (φ ψ : Weight X) :
    IsWeightColimit (Weight.pushforward φ.toENNRealR ψ) ⟨qdist ψ φ⟩ := by
  rw [isWeightColimit_iff]
  intro y
  rw [isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint φ.toENNRealR) ψ (Weight.rep y),
    qdist_ennrealR, qdist_weight, qdist_weight]
  refine le_antisymm ?_ ?_
  · rw [tsub_le_iff_right, iSup_le_iff]
    intro x
    rw [tsub_le_iff_right]
    have hsub : (φ x - y.val) - ψ x ≤
        ⨆ x' : X, (Weight.pullback φ.toENNRealR (Weight.rep y) x' - ψ x') := by
      have hterm : (φ x - y.val) - ψ x =
          Weight.pullback φ.toENNRealR (Weight.rep y) x - ψ x := by
        rw [Weight.pullback_apply, Weight.rep_apply, Weight.toENNRealR_apply, qdist_ennrealR]
      rw [hterm]
      exact le_iSup (fun x' : X ↦ Weight.pullback φ.toENNRealR (Weight.rep y) x' - ψ x') x
    have h1 : φ x - y.val ≤
        (⨆ x' : X, (Weight.pullback φ.toENNRealR (Weight.rep y) x' - ψ x')) + ψ x :=
      le_tsub_add.trans (add_le_add hsub le_rfl)
    calc
      φ x ≤ (φ x - y.val) + y.val := le_tsub_add
      _ ≤ ((⨆ x' : X, (Weight.pullback φ.toENNRealR (Weight.rep y) x' - ψ x')) + ψ x) + y.val :=
        add_le_add h1 le_rfl
      _ = ((⨆ x' : X, (Weight.pullback φ.toENNRealR (Weight.rep y) x' - ψ x')) + y.val) + ψ x := by
        ac_rfl
  · refine iSup_le fun x ↦ ?_
    rw [Weight.pullback_apply, Weight.rep_apply, Weight.toENNRealR_apply, qdist_ennrealR,
      ennreal_tsub_right_comm]
    exact tsub_le_tsub (le_iSup (fun x' : X ↦ φ x' - ψ x') x) le_rfl

/-- For every weight `ψ : Weight X` with colimit `b : X` and every weight `φ : Weight X`,
`qdist ψ φ ≤ φ b` (main.tex, line 407). -/
theorem qdist_le_of_isWeightColimit {X : Type u} [QuasiMetricSpace X] {ψ φ : Weight X} {b : X}
    (hb : IsWeightColimit ψ b) : qdist ψ φ ≤ φ b := by
  have hzero : qdist ψ (Weight.rep b) = 0 := by
    rw [← isWeightColimit_iff.mp hb b, qdist_self]
  rw [qdist_weight] at hzero ⊢
  refine iSup_le fun x ↦ ?_
  have hx : qdist x b ≤ ψ x := by
    have hle : Weight.rep b x - ψ x ≤ 0 :=
      (le_iSup (fun y : X ↦ Weight.rep b y - ψ y) x).trans hzero.le
    rw [Weight.rep_apply] at hle
    exact tsub_eq_zero_iff_le.mp (nonpos_iff_eq_zero.mp hle)
  exact tsub_le_iff_right.mpr ((φ.le_add_qdist x b).trans (add_le_add le_rfl hx))

/-- A weight `φ : Weight X` is `T`-closed if and only if, viewed as a non-expansive map
`φ.toENNRealR : X → ([0, ∞], d_R)`, it preserves `T`-colimits (main.tex, lines 407–408). -/
theorem isTClosedWeight_iff_preservesTColimits (T : WeightClass.{u}) {X : Type u}
    [QuasiMetricSpace X] (φ : Weight X) :
    IsTClosedWeight T φ ↔ PreservesTColimits T φ.toENNRealR := by
  rw [isTClosedWeight_iff, preservesTColimits_iff_forall_weight]
  constructor
  · intro hclosed ψ b hb
    have heq : qdist ψ.toWeight φ = φ b :=
      le_antisymm (qdist_le_of_isWeightColimit hb) (hclosed ψ b hb)
    have hcol := isWeightColimit_pushforward_toENNRealR φ ψ.toWeight
    rw [isWeightedColimit_iff_pullback]
    intro y
    rw [Weight.toENNRealR_apply, ← heq,
      ← isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint φ.toENNRealR)
        ψ.toWeight (Weight.rep y)]
    exact (isWeightColimit_iff.mp hcol) y
  · intro hpres ψ b hb
    have h1 : IsWeightedColimit φ.toENNRealR ψ.toWeight (φ.toENNRealR b) := hpres ψ b hb
    have h2 : IsWeightedColimit φ.toENNRealR ψ.toWeight ⟨qdist ψ.toWeight φ⟩ := by
      rw [isWeightedColimit_iff_pullback]
      intro y
      rw [← isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint φ.toENNRealR)
        ψ.toWeight (Weight.rep y)]
      exact (isWeightColimit_iff.mp (isWeightColimit_pushforward_toENNRealR φ ψ.toWeight)) y
    have heq : φ.toENNRealR b = ⟨qdist ψ.toWeight φ⟩ := IsWeightedColimit.unique h1 h2
    rw [Weight.toENNRealR_apply] at heq
    exact (congrArg ENNRealR.val heq).le

/-! ### The Subspace `SigmaSpace` of `T`-Closed Weights and Limit Closure -/

/-- The subspace `σ X` of `(Weight X, ρ_X)` consisting of `T`-closed weights of `X`
(main.tex, line 409). -/
@[ext]
structure SigmaSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] : Type u where
  /-- Underlying weight in `Weight X`. -/
  toWeight : Weight X
  /-- Proof that `toWeight` is `T`-closed. -/
  closed' : IsTClosedWeight T toWeight

instance instFunLikeSigmaSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    FunLike (SigmaSpace T X) X ℝ≥0∞ where
  coe φ := φ.toWeight
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

theorem SigmaSpace.ext_apply {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    {φ ψ : SigmaSpace T X} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  SigmaSpace.ext (Weight.ext' h)

/-- Every element of `SigmaSpace T X` is a `T`-closed weight. -/
theorem SigmaSpace.closed {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (φ : SigmaSpace T X) : IsTClosedWeight T φ.toWeight :=
  φ.closed'

theorem SigmaSpace.toWeight_injective {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X] :
    Function.Injective (SigmaSpace.toWeight : SigmaSpace T X → Weight X) :=
  fun _ _ h ↦ SigmaSpace.ext h

/-- Inherited quasi-metric space structure on `SigmaSpace T X` (main.tex, line 409). -/
noncomputable instance instQuasiMetricSpaceSigmaSpace (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] : QuasiMetricSpace (SigmaSpace T X) where
  qdist φ ψ := qdist φ.toWeight ψ.toWeight
  qdist_self φ := qdist_self φ.toWeight
  qdist_triangle φ ψ χ := qdist_triangle φ.toWeight ψ.toWeight χ.toWeight
  eq_of_qdist_eq_zero h₁ h₂ := SigmaSpace.ext (eq_of_qdist_eq_zero h₁ h₂)

@[simp, grind =]
theorem qdist_sigmaSpace {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (φ ψ : SigmaSpace T X) : qdist φ ψ = qdist φ.toWeight ψ.toWeight := by rfl

/-- Inclusion map `i : SigmaSpace T X → Weight X` (main.tex, line 416). -/
def sigmaIncl (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap (SigmaSpace T X) (Weight X) where
  toFun := SigmaSpace.toWeight
  nonExpansive' _ _ := le_rfl

@[simp]
theorem sigmaIncl_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (φ : SigmaSpace T X) : sigmaIncl T X φ = φ.toWeight := by rfl

/-- The inclusion `sigmaIncl T X : SigmaSpace T X → Weight X` is isometric. -/
theorem sigmaIncl_isIsometric (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsIsometric (sigmaIncl T X) :=
  isIsometric_iff.mpr fun _ _ ↦ rfl

/-- Every representable weight `Weight.rep x` is `T`-closed (main.tex, line 410). -/
theorem isTClosedWeight_rep (T : WeightClass.{u}) {X : Type u} [QuasiMetricSpace X] (x : X) :
    IsTClosedWeight T (Weight.rep x) := by
  rw [isTClosedWeight_iff]
  intro ψ b hb
  rw [Weight.rep_apply, (isWeightColimit_iff.mp hb) x]

/-- Arbitrary pointwise suprema of `T`-closed weights are `T`-closed (main.tex, line 411). -/
theorem isTClosedWeight_pwSup {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    {ι : Type*} (φ : ι → Weight X) (hφ : ∀ i : ι, IsTClosedWeight T (φ i)) :
    IsTClosedWeight T (Weight.pwSup φ) := by
  rw [isTClosedWeight_iff]
  intro ψ b hb
  rw [Weight.pwSup_apply]
  refine iSup_le fun i ↦ (hφ i ψ b hb).trans ?_
  rw [qdist_weight, qdist_weight]
  refine iSup_mono fun x ↦ tsub_le_tsub ?_ le_rfl
  rw [Weight.pwSup_apply]
  exact le_iSup (fun j : ι ↦ φ j x) i

/-- Constant truncated subtraction `Weight.subConst φ r` preserves `T`-closedness
(main.tex, line 411). -/
theorem isTClosedWeight_subConst {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    {φ : Weight X} (hφ : IsTClosedWeight T φ) (r : ℝ≥0∞) :
    IsTClosedWeight T (Weight.subConst φ r) := by
  rw [isTClosedWeight_iff]
  intro ψ b hb
  rw [Weight.subConst_apply, tsub_le_iff_right]
  refine (hφ ψ b hb).trans ?_
  rw [qdist_weight, qdist_weight]
  refine iSup_le fun x ↦ tsub_le_iff_left.mpr ?_
  have h1 : φ x ≤ (φ x - r) + r := le_tsub_add
  have h2 : φ x - r ≤ (Weight.subConst φ r x - ψ.toWeight x) + ψ.toWeight x := by
    rw [Weight.subConst_apply]
    exact le_tsub_add
  have h3 : Weight.subConst φ r x - ψ.toWeight x ≤
      ⨆ y : X, (Weight.subConst φ r y - ψ.toWeight y) :=
    le_iSup (fun y : X ↦ Weight.subConst φ r y - ψ.toWeight y) x
  calc
    φ x ≤ ((Weight.subConst φ r x - ψ.toWeight x) + ψ.toWeight x) + r :=
      h1.trans (add_le_add h2 le_rfl)
    _ ≤ ((⨆ y : X, (Weight.subConst φ r y - ψ.toWeight y)) + ψ.toWeight x) + r :=
      add_le_add (add_le_add h3 le_rfl) le_rfl
    _ = ψ.toWeight x + ((⨆ y : X, (Weight.subConst φ r y - ψ.toWeight y)) + r) := by ac_rfl

/-- If `qdist ψ` commutes with binary pointwise meets `Weight.pwMin` for every `ψ ∈ T.mem X`,
then `T`-closed weights are closed under `Weight.pwMin`. -/
theorem isTClosedWeight_pwMin_of_forall_pwMin {T : WeightClass.{u}} {X : Type u}
    [QuasiMetricSpace X]
    (hmin : ∀ ψ ∈ T.mem X, ∀ μ₁ μ₂ : Weight X,
      qdist ψ (Weight.pwMin μ₁ μ₂) = min (qdist ψ μ₁) (qdist ψ μ₂))
    {φ₁ φ₂ : Weight X} (h₁ : IsTClosedWeight T φ₁) (h₂ : IsTClosedWeight T φ₂) :
    IsTClosedWeight T (Weight.pwMin φ₁ φ₂) := by
  rw [isTClosedWeight_iff]
  intro ψ b hb
  rw [Weight.pwMin_apply, hmin ψ.toWeight ψ.mem φ₁ φ₂]
  exact le_min (min_le_of_left_le (h₁ ψ b hb)) (min_le_of_right_le (h₂ ψ b hb))

/-- Explicit weighted limit of a coweight `Ψ : Coweight (SigmaSpace T X)` given pointwise by
`⨆ φ : SigmaSpace T X, (φ x - Ψ φ)` (main.tex, line 412). -/
noncomputable def sigmaLimCoweight (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (Ψ : Coweight (SigmaSpace T X)) : SigmaSpace T X where
  toWeight := Weight.pwSup fun φ : SigmaSpace T X ↦ Weight.subConst φ.toWeight (Ψ φ)
  closed' := isTClosedWeight_pwSup _ fun φ ↦ isTClosedWeight_subConst φ.closed (Ψ φ)

@[simp]
theorem sigmaLimCoweight_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (Ψ : Coweight (SigmaSpace T X)) (x : X) :
    sigmaLimCoweight T X Ψ x = ⨆ φ : SigmaSpace T X, (φ x - Ψ φ) := by
  change Weight.pwSup (fun φ : SigmaSpace T X ↦ Weight.subConst φ.toWeight (Ψ φ)) x = _
  rw [Weight.pwSup_apply]
  exact iSup_congr fun φ ↦ Weight.subConst_apply φ.toWeight (Ψ φ) x

/-- `sigmaLimCoweight T X Ψ` realizes the `Ψ`-weighted limit of the inclusion
`sigmaIncl T X : SigmaSpace T X → Weight X` inside `Weight X` (main.tex, line 412). -/
theorem isWeightedLimit_sigmaIncl_sigmaLimCoweight (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] (Ψ : Coweight (SigmaSpace T X)) :
    IsWeightedLimit (sigmaIncl T X) Ψ (sigmaLimCoweight T X Ψ).toWeight := by
  rw [isWeightedLimit_iff]
  intro χ
  rw [qdist_weight]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ tsub_le_iff_left.mpr ?_
    refine le_trans ?_
      (add_comm (⨆ φ : SigmaSpace T X, (qdist χ (sigmaIncl T X φ) - Ψ φ)) (χ x)).le
    have hx_eval : (sigmaLimCoweight T X Ψ).toWeight x = ⨆ φ : SigmaSpace T X, (φ x - Ψ φ) :=
      sigmaLimCoweight_apply T X Ψ x
    rw [hx_eval]
    refine iSup_le fun φ ↦ tsub_le_iff_left.mpr ?_
    have h1 : φ x ≤ qdist χ φ.toWeight + χ x := by
      rw [qdist_weight]
      exact le_tsub_add.trans (add_le_add (le_iSup (fun y : X ↦ φ.toWeight y - χ y) x) le_rfl)
    have h2 : qdist χ φ.toWeight ≤
        (⨆ φ' : SigmaSpace T X, (qdist χ (sigmaIncl T X φ') - Ψ φ')) + Ψ φ := by
      rw [← sigmaIncl_apply T X φ]
      exact le_tsub_add.trans
        (add_le_add (le_iSup (fun φ' : SigmaSpace T X ↦ qdist χ (sigmaIncl T X φ') - Ψ φ') φ)
          le_rfl)
    calc
      φ x ≤ ((⨆ φ' : SigmaSpace T X, (qdist χ (sigmaIncl T X φ') - Ψ φ')) + Ψ φ) + χ x :=
        h1.trans (add_le_add h2 le_rfl)
      _ = Ψ φ + ((⨆ φ' : SigmaSpace T X, (qdist χ (sigmaIncl T X φ') - Ψ φ')) + χ x) := by
        ac_rfl
  · refine iSup_le fun φ ↦ tsub_le_iff_left.mpr ?_
    rw [sigmaIncl_apply, qdist_weight]
    refine iSup_le fun x ↦ tsub_le_iff_left.mpr ?_
    have h1 : φ x ≤ (sigmaLimCoweight T X Ψ).toWeight x + Ψ φ := by
      have hx_eval : (sigmaLimCoweight T X Ψ).toWeight x =
          ⨆ φ' : SigmaSpace T X, (φ' x - Ψ φ') :=
        sigmaLimCoweight_apply T X Ψ x
      rw [hx_eval]
      exact le_tsub_add.trans
        (add_le_add (le_iSup (fun φ' : SigmaSpace T X ↦ φ' x - Ψ φ') φ) le_rfl)
    have h2 : (sigmaLimCoweight T X Ψ).toWeight x ≤
        (⨆ y : X, ((sigmaLimCoweight T X Ψ).toWeight y - χ y)) + χ x :=
      le_tsub_add.trans
        (add_le_add (le_iSup (fun y : X ↦ (sigmaLimCoweight T X Ψ).toWeight y - χ y) x) le_rfl)
    calc
      φ x ≤ ((⨆ y : X, ((sigmaLimCoweight T X Ψ).toWeight y - χ y)) + χ x) + Ψ φ :=
        h1.trans (add_le_add h2 le_rfl)
      _ = χ x + (Ψ φ + ⨆ y : X, ((sigmaLimCoweight T X Ψ).toWeight y - χ y)) := by ac_rfl

/-- `sigmaLimCoweight T X Ψ` is the limit of `Ψ` in `SigmaSpace T X` (main.tex, line 412). -/
theorem isCoweightLimit_sigmaLimCoweight (T : WeightClass.{u}) (X : Type u)
    [QuasiMetricSpace X] (Ψ : Coweight (SigmaSpace T X)) :
    IsCoweightLimit Ψ (sigmaLimCoweight T X Ψ) := by
  rw [isCoweightLimit_iff]
  intro χ
  rw [qdist_sigmaSpace,
    (isWeightedLimit_iff.mp (isWeightedLimit_sigmaIncl_sigmaLimCoweight T X Ψ)) χ.toWeight]
  refine iSup_congr fun φ ↦ ?_
  rw [sigmaIncl_apply, qdist_sigmaSpace]

/-- `(SigmaSpace T X, ρ_X)` is complete (main.tex, line 412). -/
theorem isComplete_sigmaSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsComplete (SigmaSpace T X) :=
  isComplete_iff_forall_coweight.mpr fun Ψ ↦
    ⟨sigmaLimCoweight T X Ψ, isCoweightLimit_sigmaLimCoweight T X Ψ⟩

/-- `(SigmaSpace T X, ρ_X)` is cocomplete (main.tex, line 412). -/
theorem isCocomplete_sigmaSpace (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsCocomplete (SigmaSpace T X) :=
  isCocomplete_iff_isComplete.mpr (isComplete_sigmaSpace T X)

/-! ### Closure Operator `c ⊣ i`, Induced Adjunction `f̂ ⊣ f⁻¹`, and `T`-Cocontinuity of `s` -/

private noncomputable def tClosureFun (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (φ : Weight X) : SigmaSpace T X where
  toWeight := Weight.pwSup fun ψ : { ψ : SigmaSpace T X // ∀ x : X, ψ x ≤ φ x } ↦ ψ.1.toWeight
  closed' := isTClosedWeight_pwSup _ fun ψ ↦ ψ.1.closed

private lemma tClosureFun_le_self {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (φ : Weight X) (x : X) : tClosureFun T X φ x ≤ φ x := by
  change Weight.pwSup
      (fun ψ : { ψ : SigmaSpace T X // ∀ y : X, ψ y ≤ φ y } ↦ ψ.1.toWeight) x ≤ φ x
  rw [Weight.pwSup_apply]
  exact iSup_le fun ψ ↦ ψ.2 x

private lemma qdist_tClosureFun_eq {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (φ : Weight X) (χ : SigmaSpace T X) :
    qdist (tClosureFun T X φ) χ = qdist φ (sigmaIncl T X χ) := by
  rw [qdist_sigmaSpace, sigmaIncl_apply]
  refine le_antisymm ?_ ?_
  · rw [qdist_weight]
    refine iSup_le fun x ↦ ?_
    let ψ₀ : SigmaSpace T X :=
      ⟨Weight.subConst χ.toWeight (qdist φ χ.toWeight),
        isTClosedWeight_subConst χ.closed (qdist φ χ.toWeight)⟩
    have hψ₀ : ∀ y : X, ψ₀ y ≤ φ y := fun y ↦ by
      change Weight.subConst χ.toWeight (qdist φ χ.toWeight) y ≤ φ y
      rw [Weight.subConst_apply, tsub_le_iff_left]
      have hq : χ y - φ y ≤ qdist φ χ.toWeight := by
        rw [qdist_weight]
        exact le_iSup (fun z : X ↦ χ z - φ z) y
      exact le_tsub_add.trans (add_le_add hq le_rfl)
    have hle : ψ₀ x ≤ tClosureFun T X φ x := by
      change ψ₀ x ≤
        Weight.pwSup (fun ψ : { ψ : SigmaSpace T X // ∀ z : X, ψ z ≤ φ z } ↦ ψ.1.toWeight) x
      rw [Weight.pwSup_apply]
      exact le_iSup (fun ψ : { ψ : SigmaSpace T X // ∀ z : X, ψ z ≤ φ z } ↦ ψ.1 x) ⟨ψ₀, hψ₀⟩
    have hsub : χ x - tClosureFun T X φ x ≤ χ x - ψ₀ x := tsub_le_tsub le_rfl hle
    have hψ₀_eval : ψ₀ x = χ x - qdist φ χ.toWeight :=
      Weight.subConst_apply χ.toWeight (qdist φ χ.toWeight) x
    rw [hψ₀_eval] at hsub
    have htri_sub : χ x - (χ x - qdist φ χ.toWeight) ≤ qdist φ χ.toWeight := by
      rw [tsub_le_iff_left]
      exact le_tsub_add
    exact hsub.trans htri_sub
  · rw [qdist_weight, qdist_weight]
    refine iSup_mono fun x ↦ tsub_le_tsub le_rfl (tClosureFun_le_self φ x)

/-- Closure operator `c : Weight X → SigmaSpace T X` sending `φ` to the largest `T`-closed
weight bounded pointwise by `φ`, i.e., the least element of `SigmaSpace T X` above `φ` in the
specialization order (main.tex, line 416). -/
noncomputable def tClosure (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap (Weight X) (SigmaSpace T X) where
  toFun := tClosureFun T X
  nonExpansive' φ₁ φ₂ := by
    rw [qdist_tClosureFun_eq φ₁ (tClosureFun T X φ₂), sigmaIncl_apply]
    have htri := qdist_triangle φ₁ φ₂ (tClosureFun T X φ₂).toWeight
    have hzero : qdist φ₂ (tClosureFun T X φ₂).toWeight = 0 := by
      rw [qdist_weight, ← nonpos_iff_eq_zero, iSup_le_iff]
      intro x
      exact (tsub_eq_zero_iff_le.mpr (tClosureFun_le_self φ₂ x)).le
    rw [hzero, add_zero] at htri
    exact htri

@[simp]
theorem tClosure_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X]
    (φ : Weight X) (x : X) :
    tClosure T X φ x =
      ⨆ ψ : { ψ : SigmaSpace T X // ∀ y : X, ψ y ≤ φ y }, ψ.1 x :=
  Weight.pwSup_apply _ x

/-- Pointwise bound `(tClosure T X φ) x ≤ φ x` (`φ ⊑ c(φ)` in `SpecOrder`;
main.tex, line 416). -/
theorem tClosure_le_self (T : WeightClass.{u}) {X : Type u} [QuasiMetricSpace X]
    (φ : Weight X) (x : X) : tClosure T X φ x ≤ φ x :=
  tClosureFun_le_self φ x

/-- Zero specialization distance `qdist φ (tClosure T X φ).toWeight = 0`. -/
theorem qdist_self_tClosure (T : WeightClass.{u}) {X : Type u} [QuasiMetricSpace X]
    (φ : Weight X) : qdist φ (tClosure T X φ).toWeight = 0 := by
  rw [qdist_weight, ← nonpos_iff_eq_zero, iSup_le_iff]
  intro x
  exact (tsub_eq_zero_iff_le.mpr (tClosure_le_self T φ x)).le

/-- Any `T`-closed weight bounded pointwise by `φ` lies pointwise below `tClosure T X φ`. -/
theorem le_tClosure {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    {φ : Weight X} {ψ : SigmaSpace T X} (h : ∀ x : X, ψ x ≤ φ x) (x : X) :
    ψ x ≤ tClosure T X φ x := by
  rw [tClosure_apply]
  exact le_iSup (fun χ : { χ : SigmaSpace T X // ∀ y : X, χ y ≤ φ y } ↦ χ.1 x) ⟨ψ, h⟩

/-- The closure map `tClosure T X` is left adjoint to the inclusion `sigmaIncl T X` (`c ⊣ i`;
main.tex, line 416). -/
theorem tClosure_isLeftAdjoint (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsLeftAdjointMap (tClosure T X) (sigmaIncl T X) :=
  (isLeftAdjointMap_iff).mpr fun φ χ ↦ qdist_tClosureFun_eq φ χ

/-- `tClosure T X` fixes every `T`-closed weight `χ : SigmaSpace T X`. -/
@[simp]
theorem tClosure_sigmaIncl {T : WeightClass.{u}} {X : Type u} [QuasiMetricSpace X]
    (χ : SigmaSpace T X) : tClosure T X χ.toWeight = χ :=
  SigmaSpace.ext_apply fun x ↦ le_antisymm (tClosure_le_self T χ.toWeight x)
    (le_tClosure (fun _ ↦ le_rfl) x)

/-- `tClosure T X φ` is the least element in `(SigmaSpace T X, ⊑)` above `φ` with respect to
`specLE` (`main.tex`, line 416). -/
theorem isLeast_tClosure_specOrder (T : WeightClass.{u}) {X : Type u} [QuasiMetricSpace X]
    (φ : Weight X) :
    IsLeast {χ : SpecOrder (SigmaSpace T X) | specLE φ χ.ofSpec.toWeight}
      (toSpec (tClosure T X φ)) := by
  refine ⟨specLE_weight_iff.mpr (tClosure_le_self T φ), fun χ hχ ↦ ?_⟩
  rw [specOrder_le_iff, ofSpec_toSpec, qdist_sigmaSpace, ← specLE_iff, specLE_weight_iff]
  exact le_tClosure (specLE_weight_iff.mp hχ)

/-- Pulling back a `T`-closed weight along a `T`-colimit-preserving non-expansive map yields a
`T`-closed weight (main.tex, line 418). -/
theorem isTClosedWeight_pullback {T : WeightClass.{u}} {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] {f : NonExpansiveMap X Y}
    (hf : PreservesTColimits T f) {ψ : Weight Y} (hψ : IsTClosedWeight T ψ) :
    IsTClosedWeight T (Weight.pullback f ψ) := by
  rw [isTClosedWeight_iff]
  intro φ b hb
  have hpush : IsWeightColimit (Weight.pushforward f φ.toWeight) (f b) :=
    (preservesTColimits_iff_forall_weight_colim T f).mp hf φ b hb
  let φY : T.Space Y := ⟨Weight.pushforward f φ.toWeight, T.pushforward_mem f φ.mem⟩
  have hle : ψ (f b) ≤ qdist φY.toWeight ψ := hψ φY (f b) hpush
  rw [Weight.pullback_apply]
  exact hle.trans_eq (isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint f) φ.toWeight ψ)

/-- Induced pullback `f⁻¹ : SigmaSpace T Y → SigmaSpace T X` along a `T`-colimit-preserving
map `f : X → Y` (main.tex, line 418). -/
noncomputable def tPullback (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    (hf : PreservesTColimits T f) :
    NonExpansiveMap (SigmaSpace T Y) (SigmaSpace T X) where
  toFun ψ := ⟨Weight.pullback f ψ.toWeight, isTClosedWeight_pullback hf ψ.closed⟩
  nonExpansive' ψ₁ ψ₂ := (Weight.pullback f).qdist_le ψ₁.toWeight ψ₂.toWeight

@[simp]
theorem tPullback_apply (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    (hf : PreservesTColimits T f) (ψ : SigmaSpace T Y) (x : X) :
    tPullback T f hf ψ x = ψ (f x) :=
  Weight.pullback_apply f ψ.toWeight x

theorem toWeight_tPullback (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    (hf : PreservesTColimits T f) (ψ : SigmaSpace T Y) :
    (tPullback T f hf ψ).toWeight = Weight.pullback f ψ.toWeight := by rfl

/-- Induced pushforward `f̂ : SigmaSpace T X → SigmaSpace T Y` given by
`φ ↦ tClosure T Y (Weight.pushforward f φ.toWeight)` (main.tex, line 418). -/
noncomputable def tPushforward (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) :
    NonExpansiveMap (SigmaSpace T X) (SigmaSpace T Y) where
  toFun φ := tClosure T Y (Weight.pushforward f φ.toWeight)
  nonExpansive' φ₁ φ₂ :=
    ((tClosure T Y).qdist_le _ _).trans ((Weight.pushforward f).qdist_le φ₁.toWeight φ₂.toWeight)

@[simp]
theorem tPushforward_apply (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (φ : SigmaSpace T X) :
    tPushforward T f φ = tClosure T Y (Weight.pushforward f φ.toWeight) := by rfl

/-- When `f : X → Y` preserves `T`-colimits, `tPushforward T f` is left adjoint to
`tPullback T f hf` (`f̂ ⊣ f⁻¹`, main.tex line 418). -/
theorem tPushforward_isLeftAdjoint (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    (hf : PreservesTColimits T f) :
    IsLeftAdjointMap (tPushforward T f) (tPullback T f hf) := by
  rw [isLeftAdjointMap_iff]
  intro φ ψ
  rw [tPushforward_apply,
    isLeftAdjointMap_iff.mp (tClosure_isLeftAdjoint T Y)
      (Weight.pushforward f φ.toWeight) ψ,
    sigmaIncl_apply,
    isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint f) φ.toWeight ψ.toWeight,
    ← toWeight_tPullback T f hf ψ, qdist_sigmaSpace]

/-- `tPushforward T f` sends representable `T`-closed weights to representable `T`-closed
weights. -/
theorem tPushforward_rep (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (x : X) :
    tPushforward T f ⟨Weight.rep x, isTClosedWeight_rep T x⟩ =
      ⟨Weight.rep (f x), isTClosedWeight_rep T (f x)⟩ := by
  rw [tPushforward_apply]
  have hto : (⟨Weight.rep x, isTClosedWeight_rep T x⟩ : SigmaSpace T X).toWeight = Weight.rep x :=
    rfl
  rw [hto, Weight.pushforward_rep]
  exact tClosure_sigmaIncl ⟨Weight.rep (f x), isTClosedWeight_rep T (f x)⟩

/-- Canonical embedding `s : X → SigmaSpace T X` sending `x` to `Weight.rep x`
(main.tex, line 420). -/
def sMap (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    NonExpansiveMap X (SigmaSpace T X) where
  toFun x := ⟨Weight.rep x, isTClosedWeight_rep T x⟩
  nonExpansive' x₁ x₂ := by
    rw [qdist_sigmaSpace]
    have hiso := isIsometric_iff.mp (yonedaEmb_isIsometric X) x₁ x₂
    rw [yonedaEmb_apply, yonedaEmb_apply] at hiso
    exact hiso.le

@[simp]
theorem sMap_apply (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] (x : X) :
    (sMap T X x).toWeight = Weight.rep x := by rfl

theorem tPushforward_sMap (T : WeightClass.{u}) {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) (x : X) :
    tPushforward T f (sMap T X x) = sMap T Y (f x) :=
  tPushforward_rep T f x

/-- The canonical map `sMap T X : X → SigmaSpace T X` is isometric. -/
theorem sMap_isIsometric (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    IsIsometric (sMap T X) := by
  rw [isIsometric_iff]
  intro x₁ x₂
  rw [qdist_sigmaSpace, sMap_apply, sMap_apply]
  have hiso := isIsometric_iff.mp (yonedaEmb_isIsometric X) x₁ x₂
  rw [yonedaEmb_apply, yonedaEmb_apply] at hiso
  exact hiso

/-- Factoring `sMap T X` as the Yoneda embedding followed by the closure map `tClosure T X`
(main.tex, line 422). -/
theorem sMap_eq_tClosure_comp_yonedaEmb (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    sMap T X = (tClosure T X).comp (yonedaEmb X) := by
  ext1 x
  rw [NonExpansiveMap.comp_apply, yonedaEmb_apply]
  have heq := tClosure_sigmaIncl (sMap T X x)
  rw [sMap_apply] at heq
  exact heq.symm

/-- For every `φ ∈ T.mem X` admitting a colimit `b : X`, the closure of `φ` equals `sMap T X b`
(main.tex, line 425). -/
theorem tClosure_eq_sMap_of_isWeightColimit {T : WeightClass.{u}} {X : Type u}
    [QuasiMetricSpace X] {φ : T.Space X} {b : X} (hb : IsWeightColimit φ.toWeight b) :
    tClosure T X φ.toWeight = sMap T X b := by
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [isLeftAdjointMap_iff.mp (tClosure_isLeftAdjoint T X) φ.toWeight (sMap T X b),
      sigmaIncl_apply, sMap_apply, ← (isWeightColimit_iff.mp hb) b, qdist_self]
  · rw [qdist_sigmaSpace, sMap_apply, yonedaLemma]
    have hle := (tClosure T X φ.toWeight).closed φ b hb
    rw [qdist_self_tClosure] at hle
    exact nonpos_iff_eq_zero.mp hle

/-- The canonical embedding `s : X → SigmaSpace T X` preserves `T`-colimits
(`\label{s is T-cocontinuous}`, main.tex line 420). -/
theorem sMap_preservesTColimits (T : WeightClass.{u}) (X : Type u) [QuasiMetricSpace X] :
    PreservesTColimits T (sMap T X) := by
  rw [preservesTColimits_iff_forall_weight]
  intro φ b hb
  rw [isWeightedColimit_iff_pullback]
  intro χ
  have hpb : Weight.pullback (sMap T X) (Weight.rep χ) = χ.toWeight := by
    ext x
    rw [Weight.pullback_apply, Weight.rep_apply, qdist_sigmaSpace, sMap_apply, yonedaLemma]
  rw [hpb, qdist_sigmaSpace, sMap_apply, yonedaLemma]
  exact le_antisymm (χ.closed φ b hb) (qdist_le_of_isWeightColimit hb)

end Papers.arxiv_2410_04674
