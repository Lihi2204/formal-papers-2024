/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Luiz Velho, "A simple and
   complete discrete exterior calculus on general polygonal meshes", arXiv:2401.15436,
   https://arxiv.org/abs/2401.15436, DOI: https://doi.org/10.1016/j.cagd.2021.102002. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HodgeDecomposition
public import Papers.arxiv_2401_15436.PolygonalMesh
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Continuous Differential Calculus, Hodge Decomposition, and Benchmark Torus Geometry

Continuous Riemannian differential calculus underlying the polygonal discrete exterior calculus
operators of Ptáčková–Velho (`arXiv:2401.15436v1`, `paper26_CAGD_revision3.tex`) inside
`namespace Papers.arxiv_2401_15436`:

1. **Continuous flat operator** (`subsec:ContractionOperator`): pointwise musical flat `X ↦ X♭`
   on rough and smooth tangent vector fields via `innerSL` and
   `ContinuousAlternatingMap.ofSubsingleton`.
2. **Interior product via Hodge star and wedge** (`subsec:ContractionOperator`, Hirani Lemma
   8.2.1): the fiberwise identity `α.curryLeft u = (-1)^((k + 1) l) ⋆(⋆α ∧ u♭)` lifted to rough
   and smooth differential forms and specialized to `1`- and `2`-forms on oriented surfaces
   (`eq:contraction`).
3. **$L^2$-Hodge inner product, Cartan magic formula, and two-component solenoidal HHD**
   (`subsec:HodgeInnerProduct`, `subsec:LieDerivative`, `subsec:HHD`): the continuous Hodge pairing
   `(α, β) = ∫_M α ∧ ⋆β = ∫_M ⟨α, β⟩ vol`, symmetry, nonnegativity, definiteness, adjointness
   with `d*`, bundled Lie derivative and Cartan's magic formula `L_X = ι_X d + d ι_X`, and the
   unique two-component Helmholtz–Hodge decomposition `ω = γ + d* β` for coclosed forms
   (`eq:HHD2`) alongside the full three-component decomposition (`eq:decomposition`).
4. **Surface geometry of the benchmark torus** (`fig:HodgeTorus`, `fig:contraction3D`,
   `fig:HHDTorus20k`, `subsec:LieAdvection`): the unit-major-radius torus of minor radius `1/2`,
   its outward unit normal `torusNormal`, orthogonal tangent frame
   `(torusRotField, torusDualField)`, and verification of the paper's benchmark points.

## Main declarations

* `flatRoughForm`, `isSmoothForm_flatRoughForm`, `flatSmoothForm`: rough and smooth continuous
  musical flat operators `X ↦ X♭`.
* `curryLeft_eq_smul_formHodgeStar_wedge_flat`, `roughInterior_eq_smul_hodgeStar_wedge_flat`,
  `smoothInterior`, `smoothInterior_eq_smul_hodgeStar_wedge_flat`, `smoothInterior_one_eq`,
  `smoothInterior_two_eq`: Hirani's Lemma 8.2.1 and its specialization to oriented surfaces.
* `hodgeInner`, `hodgeInner_eq_integralTopForm_inner`, `hodgeInner_comm`,
  `hodgeInner_self_nonneg`, `hodgeInner_self_eq_zero_iff`,
  `hodgeInner_mextDeriv_eq_codifferential`: continuous $L^2$-Hodge inner product and
  codifferential adjointness.
* `smoothLieDeriv`, `smoothLieDeriv_eq_interior_mextDeriv_add`,
  `smoothLieDeriv_zero_eq_interior_mextDeriv`: bundled Lie derivative and Cartan's magic formula.
* `exists_hodge_decomposition_add_one`, `existsUnique_solenoidal_hodge_decomposition`,
  `exists_solenoidal_hodge_decomposition`, `existsUnique_solenoidal_hodge_decomposition_surface`,
  `exists_solenoidal_hodge_decomposition_surface`: continuous three-component and solenoidal
  two-component Helmholtz–Hodge decompositions.
* `onUnitTorus`, `torusNormal`, `torusRotField`, `torusDualField`: analytic unit normal,
  orthogonal tangent frame, and vortex/advection benchmark points on the unit torus.

## Source correspondence

* Sections `subsec:HodgeInnerProduct`, `subsec:ContractionOperator` (`eq:contraction`, Hirani
  Lemma 8.2.1), `subsec:LieDerivative`, `subsec:Codifferential`, `subsec:HHD` (`eq:decomposition`,
  `eq:HHD2`), `subsec:LieAdvection`, and Figures `fig:HodgeTorus`, `fig:contraction3D`,
  `fig:HHDTorus20k`, `fig:LieAdvectionTorus` of Ptáčková–Velho, *A Simple and Complete Discrete
  Exterior Calculus on General Polygonal Meshes*, `arXiv:2401.15436v1`
  (`paper26_CAGD_revision3.tex`).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff EuclideanGeometry Manifold RealInnerProductSpace

namespace Papers.arxiv_2401_15436

/-! ### 1. Continuous musical flat operator -/

section FlatOperator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The continuous musical flat operator `X ↦ X♭` sending a rough tangent vector field `X` to
the rough real `1`-form `v ↦ ⟪X x, v 0⟫`. -/
def flatRoughForm [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x) : TauCeti.RoughForm I M ℝ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (innerSL ℝ (X x))

/-- Definitional expansion of `flatRoughForm`. -/
theorem flatRoughForm_def [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x) (x : M) :
    flatRoughForm X x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (X x)) :=
  (rfl)

/-- Pointwise evaluation of the continuous musical flat form `X♭`. -/
@[simp]
theorem flatRoughForm_apply [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x) (x : M) (v : Fin 1 → TangentSpace I x) :
    flatRoughForm X x v = ⟪X x, v 0⟫ :=
  (rfl)

/-- The rough musical flat of the zero vector field is zero. -/
@[simp]
theorem flatRoughForm_zero [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    flatRoughForm (0 : (x : M) → TangentSpace I x) = 0 := by
  ext x v
  simp

/-- The rough musical flat operator is additive in the vector field. -/
@[simp]
theorem flatRoughForm_add [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X Y : (x : M) → TangentSpace I x) :
    flatRoughForm (X + Y) = flatRoughForm X + flatRoughForm Y := by
  ext x v
  simp [inner_add_left]

/-- The rough musical flat operator respects real scalar multiplication. -/
@[simp]
theorem flatRoughForm_smul [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) (X : (x : M) → TangentSpace I x) :
    flatRoughForm (c • X) = c • flatRoughForm X := by
  ext x v
  simp [real_inner_smul_left]

/-- The rough musical flat `X♭` of a smooth vector field `X` on a smooth Riemannian manifold is a
smooth `1`-form. -/
theorem isSmoothForm_flatRoughForm [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (X x : TangentBundle I M))) :
    TauCeti.IsSmoothForm I ∞ (flatRoughForm X) := by
  rw [show flatRoughForm X = fun x ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (X x)) from rfl,
    TauCeti.isSmoothForm_ofSubsingleton_iff]
  intro x
  rw [← contMDiffWithinAt_univ]
  exact ContMDiffWithinAt.innerSL_bundle (n := ∞) (b := id)
    ((hX x).contMDiffWithinAt (s := Set.univ))

/-- The continuous musical flat operator `X ↦ X♭` sending a smooth vector field `X` on a smooth
Riemannian manifold to a bundled smooth real `1`-form. -/
def flatSmoothForm [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (X x : TangentBundle I M))) :
    TauCeti.SmoothForm I M ℝ 1 :=
  ⟨flatRoughForm X, (isSmoothForm_flatRoughForm hX).mem_smoothBundleForms⟩

/-- The rough form underlying `flatSmoothForm X hX` is `flatRoughForm X`. -/
@[simp]
theorem coe_flatSmoothForm [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (X x : TangentBundle I M))) :
    (flatSmoothForm X hX : TauCeti.RoughForm I M ℝ 1) = flatRoughForm X :=
  (rfl)

/-- Pointwise evaluation of the smooth musical flat form `X♭`. -/
theorem flatSmoothForm_apply [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (X x : TangentBundle I M)))
    (x : M) (v : Fin 1 → TangentSpace I x) :
    (flatSmoothForm X hX).1 x v = ⟪X x, v 0⟫ :=
  (rfl)

end FlatOperator

/-! ### 2. Hirani's Lemma 8.2.1: interior product via Hodge star and wedge -/

section ContractionIdentity

/-- **Hirani's Lemma 8.2.1 (fibrewise identity)**: on an oriented finite-dimensional real inner
product space `V` of dimension `n = k + 1 + l`, contracting a `(k + 1)`-form `α` with `u : V`
equals `(-1)^((k + 1) * l) ⋆(⋆α ∧ u♭)`. -/
theorem curryLeft_eq_smul_formHodgeStar_wedge_flat {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} [Fact (Module.finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))
    {k l : ℕ} (hkl : k + 1 + l = Module.finrank ℝ V) (hlk : l + 1 + k = Module.finrank ℝ V)
    (u : V) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    α.curryLeft u =
      (-1 : ℝ) ^ ((k + 1) * l) •
        o.formHodgeStar hlk
          ((o.formHodgeStar hkl α).wedge
            (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u))) := by
  have huFlat :
      ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u) =
        TauCeti.alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 ![u]) := by
    ext v
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      TauCeti.alternatingFormEquiv_ιMulti_apply, Matrix.det_unique, Matrix.of_apply,
      Fin.default_eq_zero, Matrix.cons_val_zero, innerSL_apply_apply]
  have hwedge (y : ⋀[ℝ]^l V) :
      exteriorPower.wedge ℝ V l 1 y (exteriorPower.ιMulti ℝ 1 ![u]) =
        (-1 : ℝ) ^ l • TauCeti.ExteriorAlgebra.wedgeLeft u l y := by
    let L₁ : ⋀[ℝ]^l V →ₗ[ℝ] ⋀[ℝ]^(l + 1) V :=
      (exteriorPower.wedge ℝ V l 1).flip (exteriorPower.ιMulti ℝ 1 ![u])
    let L₂ : ⋀[ℝ]^l V →ₗ[ℝ] ⋀[ℝ]^(l + 1) V :=
      (-1 : ℝ) ^ l • TauCeti.ExteriorAlgebra.wedgeLeft u l
    change L₁ y = L₂ y
    suffices L₁ = L₂ from LinearMap.congr_fun this y
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
    apply Subtype.ext
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.flip_apply,
      LinearMap.smul_apply, Submodule.coe_smul, exteriorPower.coe_wedge,
      TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, exteriorPower.ιMulti_apply_coe]
    have hu1 :
        (_root_.ExteriorAlgebra.ιMulti ℝ 1 ![u] : _root_.ExteriorAlgebra ℝ V) =
          _root_.ExteriorAlgebra.ι ℝ u := by
      simp [_root_.ExteriorAlgebra.ιMulti_apply]
    rw [← hu1, TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul, one_mul]
  obtain ⟨a, rfl⟩ := (TauCeti.alternatingFormEquiv V (k + 1)).surjective α
  rw [← TauCeti.alternatingFormEquiv_koszulDifferential,
    Orientation.koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar
      (o := o) u hkl hlk a,
    map_smul, Orientation.formHodgeStar_alternatingFormEquiv, huFlat,
    ← TauCeti.alternatingFormEquiv_wedge, hwedge, map_smul, map_smul,
    Orientation.formHodgeStar_alternatingFormEquiv, smul_smul, ← pow_add]
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have hsign : (-1 : ℝ) ^ (Module.finrank ℝ V * k) = (-1 : ℝ) ^ ((k + 1) * l + l) := by
    have hexp : (k + 1 + l) * k = k * (k + 1) + k * l := by ring
    have hexp2 : (k + 1) * l + l = k * l + 2 * l := by ring
    rw [← hkl, hexp, hexp2, hj, ← two_mul, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  rw [hsign]

section SmoothInterior

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Interior product `η ↦ ι_X η` of a smooth vector field `X` with a bundled smooth
`(k + 1)`-form. -/
def smoothInterior [IsManifold I 1 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M))) :
    TauCeti.SmoothForm I M F (k + 1) →ₗ[ℝ] TauCeti.SmoothForm I M F k where
  toFun η := ⟨TauCeti.RoughForm.interior (F := F) (k := k) X η.1,
    (η.isSmoothForm.interior hX).mem_smoothBundleForms⟩
  map_add' η₁ η₂ := Subtype.ext (TauCeti.RoughForm.interior_add (F := F) (k := k) X η₁.1 η₂.1)
  map_smul' c η := Subtype.ext <| by
    change TauCeti.RoughForm.interior (F := F) (k := k) X (c • η).1 =
      c • TauCeti.RoughForm.interior (F := F) (k := k) X η.1
    rw [TauCeti.SmoothForm.smul_toRoughForm, TauCeti.RoughForm.interior_smul]

/-- The rough form underlying `smoothInterior X hX η` is `TauCeti.RoughForm.interior X η.1`. -/
@[simp]
theorem coe_smoothInterior [IsManifold I 1 M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    (η : TauCeti.SmoothForm I M F (k + 1)) :
    (smoothInterior X hX η : TauCeti.RoughForm I M F k) =
      TauCeti.RoughForm.interior (F := F) (k := k) X η.1 :=
  (rfl)

/-- Pointwise evaluation of the smooth interior product `ι_X η`. -/
theorem smoothInterior_apply [IsManifold I 1 M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    (η : TauCeti.SmoothForm I M F (k + 1)) (x : M) (v : Fin k → TangentSpace I x) :
    (smoothInterior X hX η).1 x v = η.1 x (Matrix.vecCons (X x) v) := by
  rw [coe_smoothInterior, TauCeti.RoughForm.interior_apply]

end SmoothInterior

section ManifoldContraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Hirani's Lemma 8.2.1 on rough forms**: for a rough `(k + 1)`-form `α` on an oriented
Riemannian `m`-manifold with `k + 1 + l = m`, `ι_X α = (-1)^((k + 1) l) ⋆(⋆α ∧ X♭)`. -/
theorem roughInterior_eq_smul_hodgeStar_wedge_flat [IsManifold I 1 M] {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (hlk : l + 1 + k = m)
    (X : (x : M) → TangentSpace I x) (α : TauCeti.RoughForm I M ℝ (k + 1)) :
    TauCeti.RoughForm.interior X α =
      (-1 : ℝ) ^ ((k + 1) * l) •
        TauCeti.RoughForm.hodgeStar o hlk
          ((TauCeti.RoughForm.hodgeStar o hkl α).wedge (flatRoughForm X)) := by
  funext x
  have hfact := o.fact_finrank_tangentSpace x
  have hcur :
      TauCeti.RoughForm.interior X α x =
        ContinuousAlternatingMap.curryLeft (E := TangentSpace I x) (α x) (X x) := by
    ext v
    rw [TauCeti.RoughForm.interior_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [hcur, Pi.smul_apply, TauCeti.RoughForm.hodgeStar_apply, TauCeti.RoughForm.wedge_def,
    TauCeti.RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
    TauCeti.RoughForm.hodgeStar_apply, flatRoughForm_def]
  exact @curryLeft_eq_smul_formHodgeStar_wedge_flat (TangentSpace I x) _ _ _ m hfact
    (o.orientationAt x) k l _ _ (X x) (α x)

section SmoothContraction

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Hirani's Lemma 8.2.1 on smooth forms**: for a smooth `(k + 1)`-form `α` and smooth vector
field `X` on an oriented smooth Riemannian `m`-manifold with `k + 1 + l = m`,
`ι_X α = (-1)^((k + 1) l) ⋆(⋆α ∧ X♭)`. -/
theorem smoothInterior_eq_smul_hodgeStar_wedge_flat {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (hlk : l + 1 + k = m)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    (α : TauCeti.SmoothForm I M ℝ (k + 1)) :
    smoothInterior X hX α =
      (-1 : ℝ) ^ ((k + 1) * l) •
        TauCeti.SmoothForm.hodgeStar o hlk
          (TauCeti.SmoothForm.wedge (TauCeti.SmoothForm.hodgeStar o hkl α)
            (flatSmoothForm X hX)) := by
  apply Subtype.ext
  simp only [coe_smoothInterior, TauCeti.SmoothForm.smul_toRoughForm,
    TauCeti.SmoothForm.coe_hodgeStar, TauCeti.SmoothForm.coe_wedge, coe_flatSmoothForm]
  exact roughInterior_eq_smul_hodgeStar_wedge_flat o hkl hlk X α.1

/-- **Surface contraction formula for `1`-forms** (`eq:contraction`, `k = 1`): on an oriented
smooth Riemannian surface (`m = 2`), `ι_X β = -⋆(⋆β ∧ X♭)`. -/
theorem smoothInterior_one_eq (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    (β : TauCeti.SmoothForm I M ℝ 1) :
    smoothInterior X hX β =
      -TauCeti.SmoothForm.hodgeStar o (show 1 + 1 + 0 = 2 by decide)
        (TauCeti.SmoothForm.wedge
          (TauCeti.SmoothForm.hodgeStar o (show 0 + 1 + 1 = 2 by decide) β)
          (flatSmoothForm X hX)) := by
  rw [smoothInterior_eq_smul_hodgeStar_wedge_flat o
    (show 0 + 1 + 1 = 2 by decide) (show 1 + 1 + 0 = 2 by decide) X hX β]
  simp

/-- **Surface contraction formula for `2`-forms** (`eq:contraction`, `k = 2`): on an oriented
smooth Riemannian surface (`m = 2`), `ι_X η = ⋆(⋆η ∧ X♭)`. -/
theorem smoothInterior_two_eq (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    (η : TauCeti.SmoothForm I M ℝ 2) :
    smoothInterior X hX η =
      TauCeti.SmoothForm.hodgeStar o (show 0 + 1 + 1 = 2 by decide)
        (TauCeti.SmoothForm.wedge
          (TauCeti.SmoothForm.hodgeStar o (show 1 + 1 + 0 = 2 by decide) η)
          (flatSmoothForm X hX)) := by
  rw [smoothInterior_eq_smul_hodgeStar_wedge_flat o
    (show 1 + 1 + 0 = 2 by decide) (show 0 + 1 + 1 = 2 by decide) X hX η]
  simp

end SmoothContraction

end ManifoldContraction

end ContractionIdentity

/-! ### 3. Continuous $L^2$-Hodge inner product, Cartan magic formula, and solenoidal HHD -/

section HodgeInnerAndCartan

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section HodgeInnerProduct

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Continuous $L^2$-Hodge inner product `(α, β) = ∫_M α ∧ ⋆β` (`subsec:HodgeInnerProduct`) of
smooth `k`-forms on an oriented Riemannian `m`-manifold (`k + l = m`). -/
def hodgeInner {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : TauCeti.SmoothForm I M ℝ k) : ℝ :=
  TauCeti.integralTopForm o
    ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) hkl
      (TauCeti.SmoothForm.wedge α (TauCeti.SmoothForm.hodgeStar o hkl β))).1)

/-- Definitional expansion of `hodgeInner`. -/
theorem hodgeInner_def {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α β : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl α β =
      TauCeti.integralTopForm o
        ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) hkl
          (TauCeti.SmoothForm.wedge α (TauCeti.SmoothForm.hodgeStar o hkl β))).1) :=
  (rfl)

/-- The continuous $L^2$-Hodge pairing `∫_M α ∧ ⋆β` equals the integrated Riemannian pointwise
inner product `∫_M ⟨α, β⟩ vol`. -/
theorem hodgeInner_eq_integralTopForm_inner {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl α β =
      TauCeti.integralTopForm o (fun x ↦
        TauCeti.alternatingFormInner (TangentSpace I x) k (α.1 x) (β.1 x) •
          TauCeti.riemannianVolumeForm o x) :=
  (congrArg (TauCeti.integralTopForm o)
    (TauCeti.SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hkl α β)).symm

/-- Symmetry of the continuous $L^2$-Hodge inner product: `(α, β) = (β, α)`. -/
theorem hodgeInner_comm {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl α β = hodgeInner o hkl β α := by
  rw [hodgeInner_eq_integralTopForm_inner, hodgeInner_eq_integralTopForm_inner,
    TauCeti.RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm]

/-- Left homogeneity of the continuous $L^2$-Hodge inner product. -/
@[simp]
theorem hodgeInner_smul_left {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (c : ℝ) (α β : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl (c • α) β = c * hodgeInner o hkl α β := by
  rw [hodgeInner_def, hodgeInner_def]
  rw [map_smul, LinearMap.smul_apply, map_smul, Submodule.coe_smul, TauCeti.integralTopForm_smul]

/-- Right homogeneity of the continuous $L^2$-Hodge inner product. -/
@[simp]
theorem hodgeInner_smul_right {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (c : ℝ) (α β : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl α (c • β) = c * hodgeInner o hkl α β := by
  rw [hodgeInner_comm, hodgeInner_smul_left, hodgeInner_comm]

/-- Left vanishing of the continuous $L^2$-Hodge inner product. -/
@[simp]
theorem hodgeInner_zero_left {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (β : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl 0 β = 0 := by
  simpa using hodgeInner_smul_left o hkl 0 0 β

/-- Right vanishing of the continuous $L^2$-Hodge inner product. -/
@[simp]
theorem hodgeInner_zero_right {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl α 0 = 0 := by
  simpa using hodgeInner_smul_right o hkl 0 α 0

/-- Left additivity of the continuous $L^2$-Hodge inner product on a compact manifold. -/
@[simp]
theorem hodgeInner_add_left [CompactSpace M] {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α₁ α₂ β : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl (α₁ + α₂) β = hodgeInner o hkl α₁ β + hodgeInner o hkl α₂ β := by
  simp only [hodgeInner_eq_integralTopForm_inner]
  exact TauCeti.SmoothForm.integralTopForm_inner_add_left o hkl α₁ α₂ β
    (.inr (by simp [TauCeti.compactlySupportedForms_eq_top]))

/-- Right additivity of the continuous $L^2$-Hodge inner product on a compact manifold. -/
@[simp]
theorem hodgeInner_add_right [CompactSpace M] {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β₁ β₂ : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl α (β₁ + β₂) = hodgeInner o hkl α β₁ + hodgeInner o hkl α β₂ := by
  rw [hodgeInner_comm, hodgeInner_add_left, hodgeInner_comm o hkl β₁ α,
    hodgeInner_comm o hkl β₂ α]

/-- Nonnegativity of the continuous $L^2$-Hodge pairing in positive dimension (`NeZero m`). -/
theorem hodgeInner_self_nonneg {m : ℕ} [NeZero m] {k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : TauCeti.SmoothForm I M ℝ k) :
    0 ≤ hodgeInner o hkl α α := by
  rw [hodgeInner_eq_integralTopForm_inner]
  exact TauCeti.RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.1

/-- Positive definiteness of the continuous $L^2$-Hodge inner product on a compact oriented
Riemannian manifold of positive dimension (`NeZero m`). -/
theorem hodgeInner_self_eq_zero_iff {m : ℕ} [NeZero m] [CompactSpace M] {k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : TauCeti.SmoothForm I M ℝ k) :
    hodgeInner o hkl α α = 0 ↔ α = 0 := by
  rw [hodgeInner_eq_integralTopForm_inner]
  exact TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
    (by simp [TauCeti.compactlySupportedForms_eq_top])

/-- Formal $L^2$-adjointness `(dα, β) = (α, d*β)` on a compact Hausdorff boundaryless oriented
smooth Riemannian manifold (`subsec:Codifferential`). -/
theorem hodgeInner_mextDeriv_eq_codifferential [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (α : TauCeti.SmoothForm I M ℝ k) (β : TauCeti.SmoothForm I M ℝ (k + 1)) :
    hodgeInner o hkl (TauCeti.mextDerivₗ I k α) β =
      hodgeInner o hkl' α (TauCeti.SmoothForm.codifferential o hkl β) := by
  rw [hodgeInner_eq_integralTopForm_inner, hodgeInner_eq_integralTopForm_inner]
  exact TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl α β
    (.inl (by simp [TauCeti.compactlySupportedForms_eq_top]))

end HodgeInnerProduct

section CartanLieDerivative

/-- Bundled Lie derivative `η ↦ L_X η` of smooth differential forms along a smooth vector field
`X`. -/
def smoothLieDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M))) :
    TauCeti.SmoothForm I M F k →ₗ[ℝ] TauCeti.SmoothForm I M F k where
  toFun φ := ⟨TauCeti.mlieDerivForm X φ.1,
    TauCeti.SmoothForm.mlieDerivForm_mem_smoothBundleForms φ hX⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦
    TauCeti.mlieDerivForm_add
      (TauCeti.RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt φ.1
        (φ.mdifferentiableAt x))
      (TauCeti.RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt ψ.1
        (ψ.mdifferentiableAt x))
  map_smul' c φ := Subtype.ext (TauCeti.mlieDerivForm_smul c φ.1)

/-- The rough form underlying `smoothLieDeriv X hX φ` is `TauCeti.mlieDerivForm X φ.1`. -/
@[simp]
theorem coe_smoothLieDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    (φ : TauCeti.SmoothForm I M F k) :
    (smoothLieDeriv X hX φ : TauCeti.RoughForm I M F k) = TauCeti.mlieDerivForm X φ.1 :=
  (rfl)

/-- **Cartan's magic formula on smooth forms**: `L_X φ = ι_X dφ + d (ι_X φ)` for every smooth
`(k + 1)`-form `φ` along a smooth vector field `X`. -/
theorem smoothLieDeriv_eq_interior_mextDeriv_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    (φ : TauCeti.SmoothForm I M F (k + 1)) :
    smoothLieDeriv X hX φ =
      smoothInterior X hX (TauCeti.mextDerivₗ I (k + 1) φ) +
        TauCeti.mextDerivₗ I k (smoothInterior X hX φ) := by
  apply Subtype.ext
  simp only [coe_smoothLieDeriv, TauCeti.SmoothForm.add_toRoughForm, coe_smoothInterior,
    TauCeti.mextDerivₗ_apply]
  exact TauCeti.SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add (hX.mdifferentiable (by simp))

/-- **Cartan's magic formula on closed smooth forms**: `L_X φ = d (ι_X φ)` when `φ` is closed. -/
theorem smoothLieDeriv_eq_mextDeriv_interior {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    {φ : TauCeti.SmoothForm I M F (k + 1)} (hφ : φ.IsClosed) :
    smoothLieDeriv X hX φ = TauCeti.mextDerivₗ I k (smoothInterior X hX φ) := by
  apply Subtype.ext
  rw [coe_smoothLieDeriv, TauCeti.mextDerivₗ_apply, coe_smoothInterior]
  exact TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior (hX.mdifferentiable (by simp)) hφ

/-- **Cartan's magic formula in degree zero**: `L_X f = ι_X df` for every smooth `0`-form `f`. -/
theorem smoothLieDeriv_zero_eq_interior_mextDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (X y : TangentBundle I M)))
    (f : TauCeti.SmoothForm I M F 0) :
    smoothLieDeriv X hX f = smoothInterior X hX (TauCeti.mextDerivₗ I 0 f) := by
  apply Subtype.ext
  rw [coe_smoothLieDeriv, coe_smoothInterior, TauCeti.mextDerivₗ_apply]
  exact TauCeti.mlieDerivForm_eq_interior_mextDeriv X f.1

end CartanLieDerivative

section HelmholtzHodgeDecomposition

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Three-component Helmholtz–Hodge decomposition** (`subsec:HHD`, `eq:decomposition`): on a
compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = (k + 1) + (l + 1)`, every smooth `(k + 1)`-form `η` splits as `η = dα + d* β + γ` with
`α ∈ Ω^k(M)`, `β ∈ Ω^(k+2)(M)`, and `γ ∈ ℋ^(k+1)(M)`. -/
theorem exists_hodge_decomposition_add_one {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + 1 + (l + 1) = m)
    (hkl' : k + 2 + l = m) (η : TauCeti.SmoothForm I M ℝ (k + 1)) :
    ∃ α : TauCeti.SmoothForm I M ℝ k, ∃ β : TauCeti.SmoothForm I M ℝ (k + 2),
      ∃ γ ∈ TauCeti.harmonicForms o hkl,
        η = TauCeti.mextDerivₗ I k α + TauCeti.SmoothForm.codifferential o hkl' β + γ := by
  obtain ⟨⟨⟨γ, hγ⟩, ⟨ξ, hξ⟩, ⟨ζ, hζ⟩⟩, hdecomp, _⟩ :=
    TauCeti.existsUnique_hodge_decomposition o hkl η
  rw [TauCeti.exactForms_succ, LinearMap.mem_range] at hξ
  obtain ⟨α, rfl⟩ := hξ
  obtain ⟨β, rfl⟩ := (TauCeti.mem_coexactForms_add_one o hkl ζ).1 hζ
  have hproof : (by omega : k + 1 + 1 + l = m) = hkl' := Subsingleton.elim _ _
  refine ⟨α, β, γ, hγ, ?_⟩
  rw [hdecomp, ← hproof]
  abel

/-- **Unique two-component solenoidal Helmholtz–Hodge decomposition** (`subsec:HHD`, `eq:HHD2`): on
a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = (k + 1) + (l + 1)`, every coclosed smooth `(k + 1)`-form `η` (`d* η = 0`) splits uniquely as
`η = γ + ζ` with `γ ∈ ℋ^(k+1)(M)` harmonic and `ζ ∈ B*_(k+1)(M)` coexact. -/
theorem existsUnique_solenoidal_hodge_decomposition {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + 1 + (l + 1) = m)
    (η : TauCeti.SmoothForm I M ℝ (k + 1))
    (hη : TauCeti.SmoothForm.codifferential o hkl η = 0) :
    ∃! p : TauCeti.harmonicForms o hkl × TauCeti.coexactForms o hkl, η = p.1.1 + p.2.1 := by
  obtain ⟨⟨⟨γ, hγ⟩, ⟨ξ, hξ⟩, ⟨ζ, hζ⟩⟩, hdecomp, _⟩ :=
    TauCeti.existsUnique_hodge_decomposition o hkl η
  have hξ_cd : TauCeti.SmoothForm.codifferential o hkl ξ = 0 := by
    have hsum := congrArg (TauCeti.SmoothForm.codifferential o hkl) hdecomp
    rw [hη, map_add, map_add,
      TauCeti.codifferential_eq_zero_of_mem_harmonicForms o hkl hγ,
      TauCeti.codifferential_eq_zero_of_mem_coexactForms o hkl hζ, zero_add, add_zero] at hsum
    exact hsum.symm
  have hξ0 : ξ = 0 :=
    TauCeti.eq_zero_of_mem_exactForms_of_codifferential_eq_zero o hkl hξ hξ_cd
  have hη_eq : η = γ + ζ := by simpa [hξ0] using hdecomp
  refine ⟨(⟨γ, hγ⟩, ⟨ζ, hζ⟩), hη_eq, ?_⟩
  rintro ⟨⟨γ', hγ'⟩, ⟨ζ', hζ'⟩⟩ hη_eq'
  have hinj :
      TauCeti.hodgeDecompositionEquiv o hkl (⟨γ', hγ'⟩, ⟨0, zero_mem _⟩, ⟨ζ', hζ'⟩) =
        TauCeti.hodgeDecompositionEquiv o hkl (⟨γ, hγ⟩, ⟨0, zero_mem _⟩, ⟨ζ, hζ⟩) := by
    simp only [TauCeti.hodgeDecompositionEquiv_apply, add_zero]
    rw [← hη_eq', ← hη_eq]
  have hp := (TauCeti.hodgeDecompositionEquiv o hkl).injective hinj
  have h1 : (⟨γ', hγ'⟩ : TauCeti.harmonicForms o hkl) = ⟨γ, hγ⟩ := congrArg Prod.fst hp
  have h2 : (⟨ζ', hζ'⟩ : TauCeti.coexactForms o hkl) = ⟨ζ, hζ⟩ :=
    congrArg (fun q ↦ q.2.2) hp
  exact Prod.ext h1 h2

/-- **Two-component solenoidal Helmholtz–Hodge decomposition with coexact potential**
(`eq:HHD2`): every coclosed smooth `(k + 1)`-form `η` splits as `η = γ + d* β` for a harmonic
form `γ` and a `(k + 2)`-form `β`. -/
theorem exists_solenoidal_hodge_decomposition {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + 1 + (l + 1) = m)
    (hkl' : k + 2 + l = m) (η : TauCeti.SmoothForm I M ℝ (k + 1))
    (hη : TauCeti.SmoothForm.codifferential o hkl η = 0) :
    ∃ γ ∈ TauCeti.harmonicForms o hkl, ∃ β : TauCeti.SmoothForm I M ℝ (k + 2),
      η = γ + TauCeti.SmoothForm.codifferential o hkl' β := by
  obtain ⟨⟨⟨γ, hγ⟩, ⟨ζ, hζ⟩⟩, hη_eq, _⟩ :=
    existsUnique_solenoidal_hodge_decomposition o hkl η hη
  obtain ⟨β, rfl⟩ := (TauCeti.mem_coexactForms_add_one o hkl ζ).1 hζ
  have hproof : (by omega : k + 1 + 1 + l = m) = hkl' := Subsingleton.elim _ _
  exact ⟨γ, hγ, β, by simpa [hproof] using hη_eq⟩

/-- **Unique two-component solenoidal HHD for `1`-forms on a closed surface** (`m = 2`,
`eq:HHD2`): every coclosed smooth `1`-form `η` splits uniquely as `η = γ + ζ` with `γ ∈ ℋ¹(M)`
and `ζ ∈ B*₁(M)`. -/
theorem existsUnique_solenoidal_hodge_decomposition_surface
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (η : TauCeti.SmoothForm I M ℝ 1)
    (hη : TauCeti.SmoothForm.codifferential o (show 0 + 1 + (0 + 1) = 2 by decide) η = 0) :
    ∃! p : TauCeti.harmonicForms o (show 0 + 1 + (0 + 1) = 2 by decide) ×
        TauCeti.coexactForms o (show 0 + 1 + (0 + 1) = 2 by decide),
      η = p.1.1 + p.2.1 :=
  existsUnique_solenoidal_hodge_decomposition o (show 0 + 1 + (0 + 1) = 2 by decide) η hη

/-- **Two-component solenoidal HHD for `1`-forms on a closed surface** (`m = 2`, `eq:HHD2`):
every coclosed smooth `1`-form `η` splits as `η = γ + d* β` with `γ ∈ ℋ¹(M)` and `β ∈ Ω²(M)`. -/
theorem exists_solenoidal_hodge_decomposition_surface
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (η : TauCeti.SmoothForm I M ℝ 1)
    (hη : TauCeti.SmoothForm.codifferential o (show 0 + 1 + (0 + 1) = 2 by decide) η = 0) :
    ∃ γ ∈ TauCeti.harmonicForms o (show 0 + 1 + (0 + 1) = 2 by decide),
      ∃ β : TauCeti.SmoothForm I M ℝ 2,
        η = γ + TauCeti.SmoothForm.codifferential o (show 0 + 2 + 0 = 2 by decide) β :=
  exists_solenoidal_hodge_decomposition o
    (show 0 + 1 + (0 + 1) = 2 by decide) (show 0 + 2 + 0 = 2 by decide) η hη

end HelmholtzHodgeDecomposition

end HodgeInnerAndCartan

/-! ### 4. Surface geometry of the benchmark torus -/

section BenchmarkTorus

/-- Implicit defining equation `(√(x² + y²) - 1)² + z² = 1/4` for the unit-major-radius torus
of minor radius `1/2` centered at the origin (`fig:HodgeTorus`, `fig:contraction3D`,
`fig:HHDTorus20k`, `subsec:LieAdvection`). -/
def onUnitTorus (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) ^ 2 + p 2 ^ 2 = 1 / 4

/-- Definitional expansion of `onUnitTorus`. -/
theorem onUnitTorus_def (p : EuclideanSpace ℝ (Fin 3)) :
    onUnitTorus p ↔ (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) ^ 2 + p 2 ^ 2 = 1 / 4 :=
  Iff.rfl

/-- Analytic outward unit normal vector `n(p)` on the benchmark unit torus. -/
def torusNormal (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  (2 : ℝ) • !₂[(1 - 1 / r) * p 0, (1 - 1 / r) * p 1, p 2]

/-- Rotational azimuthal tangent vector field `X(p) = (-y, x, 0)` on the benchmark torus. -/
def torusRotField (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-p 1, p 0, 0]

/-- Dual orthogonal tangent vector field `Y(p) = 2(-xz, -yz, x² + y² - √(x² + y²))` on the
benchmark torus (`fig:HodgeTorus`, `fig:contraction3D`). -/
def torusDualField (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • !₂[-p 0 * p 2, -p 1 * p 2, p 0 ^ 2 + p 1 ^ 2 - Real.sqrt (p 0 ^ 2 + p 1 ^ 2)]

/-- Definitional expansion of `torusNormal`. -/
theorem torusNormal_def (p : EuclideanSpace ℝ (Fin 3)) :
    torusNormal p =
      (2 : ℝ) • !₂[(1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 0,
        (1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 1, p 2] :=
  (rfl)

/-- Definitional expansion of `torusRotField`. -/
theorem torusRotField_def (p : EuclideanSpace ℝ (Fin 3)) :
    torusRotField p = !₂[-p 1, p 0, 0] :=
  (rfl)

/-- Definitional expansion of `torusDualField`. -/
theorem torusDualField_def (p : EuclideanSpace ℝ (Fin 3)) :
    torusDualField p =
      (2 : ℝ) • !₂[-p 0 * p 2, -p 1 * p 2, p 0 ^ 2 + p 1 ^ 2 - Real.sqrt (p 0 ^ 2 + p 1 ^ 2)] :=
  (rfl)

@[simp] theorem torusNormal_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    torusNormal p 0 = 2 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 0) := by
  simp only [torusNormal_def, PiLp.smul_apply, smul_eq_mul]
  rfl

@[simp] theorem torusNormal_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    torusNormal p 1 = 2 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 1) := by
  simp only [torusNormal_def, PiLp.smul_apply, smul_eq_mul]
  rfl

@[simp] theorem torusNormal_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    torusNormal p 2 = 2 * p 2 := by
  simp only [torusNormal_def, PiLp.smul_apply, smul_eq_mul]
  rfl

@[simp] theorem torusRotField_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    torusRotField p 0 = -p 1 :=
  (rfl)

@[simp] theorem torusRotField_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    torusRotField p 1 = p 0 :=
  (rfl)

@[simp] theorem torusRotField_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    torusRotField p 2 = 0 :=
  (rfl)

@[simp] theorem torusDualField_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    torusDualField p 0 = 2 * (-p 0 * p 2) := by
  simp only [torusDualField_def, PiLp.smul_apply, smul_eq_mul]
  rfl

@[simp] theorem torusDualField_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    torusDualField p 1 = 2 * (-p 1 * p 2) := by
  simp only [torusDualField_def, PiLp.smul_apply, smul_eq_mul]
  rfl

@[simp] theorem torusDualField_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    torusDualField p 2 = 2 * (p 0 ^ 2 + p 1 ^ 2 - Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) := by
  simp only [torusDualField_def, PiLp.smul_apply, smul_eq_mul]
  rfl

/-- Every point on the benchmark unit torus has cylindrical radius at least `1/2`. -/
theorem half_le_sqrt_torus {p : EuclideanSpace ℝ (Fin 3)} (hp : onUnitTorus p) :
    1 / 2 ≤ Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  have hsq : (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [onUnitTorus_def] at hp
    nlinarith [sq_nonneg (p 2)]
  have hle : |Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1| ≤ 1 / 2 :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  linarith [(abs_le.mp hle).1]

/-- Every point on the benchmark unit torus avoids the `z`-axis: `0 < x² + y²`. -/
theorem torus_horiz_sq_pos {p : EuclideanSpace ℝ (Fin 3)} (hp : onUnitTorus p) :
    0 < p 0 ^ 2 + p 1 ^ 2 := by
  have hr := half_le_sqrt_torus hp
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ p 0 ^ 2 + p 1 ^ 2)
  nlinarith

/-- The analytic normal vector `torusNormal p` has unit Euclidean norm on the benchmark torus. -/
theorem norm_torusNormal {p : EuclideanSpace ℝ (Fin 3)} (hp : onUnitTorus p) :
    ‖torusNormal p‖ = 1 := by
  have hr : 0 < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) :=
    lt_of_lt_of_le (by norm_num) (half_le_sqrt_torus hp)
  have hsq : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hnorm_sq : ‖torusNormal p‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, torusNormal_apply_zero, torusNormal_apply_one,
      torusNormal_apply_two]
    have hne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := hr.ne'
    have hfac :
        (1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) =
          (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) ^ 2 := by
      field_simp
      nlinarith [hsq]
    have halg :
        2 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 0) *
            (2 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 0)) +
          2 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 1) *
            (2 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 1)) +
          2 * p 2 * (2 * p 2) =
          4 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + p 2 ^ 2) := by
      ring
    rw [halg, hfac]
    rw [onUnitTorus_def] at hp
    linarith
  nlinarith [norm_nonneg (torusNormal p)]

/-- The azimuthal field `torusRotField p` is orthogonal to the torus normal `torusNormal p`. -/
theorem inner_torusNormal_torusRotField (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪torusNormal p, torusRotField p⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, torusNormal_apply_zero, torusNormal_apply_one,
    torusNormal_apply_two, torusRotField_apply_zero, torusRotField_apply_one,
    torusRotField_apply_two]
  ring

/-- The cross product `torusNormal p × torusRotField p` equals `torusDualField p`. -/
theorem cross3_torusNormal_torusRotField (p : EuclideanSpace ℝ (Fin 3)) :
    cross3 (torusNormal p) (torusRotField p) = torusDualField p := by
  ext i
  fin_cases i
  · simp [cross3_apply_zero]
    ring
  · simp [cross3_apply_one]
    ring
  · dsimp only [Fin.reduceFinMk]
    simp only [cross3_apply_two, torusNormal_apply_zero, torusNormal_apply_one,
      torusRotField_apply_zero, torusRotField_apply_one, torusDualField_apply_two]
    by_cases h0 : p 0 ^ 2 + p 1 ^ 2 = 0
    · have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      simp [hp0, hp1]
    · have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hr : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
        Real.sq_sqrt hpos.le
      field_simp
      nlinarith [hsq]

/-- The tangent fields `torusRotField p` and `torusDualField p` are pointwise orthogonal. -/
theorem inner_torusRotField_torusDualField (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪torusRotField p, torusDualField p⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, torusRotField_apply_zero, torusRotField_apply_one,
    torusRotField_apply_two, torusDualField_apply_zero, torusDualField_apply_one,
    torusDualField_apply_two]
  ring

/-- The dual field `torusDualField p` is tangent to the torus (orthogonal to `torusNormal p`). -/
theorem inner_torusNormal_torusDualField (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪torusNormal p, torusDualField p⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, torusNormal_apply_zero, torusNormal_apply_one,
    torusNormal_apply_two, torusDualField_apply_zero, torusDualField_apply_one,
    torusDualField_apply_two]
  by_cases h0 : p 0 ^ 2 + p 1 ^ 2 = 0
  · have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    simp [hp0, hp1]
  · have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hr : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
      Real.sq_sqrt hpos.le
    have hkill :
        (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) * -(p 0 ^ 2 + p 1 ^ 2) +
          Real.sqrt (p 0 ^ 2 + p 1 ^ 2) *
            (p 0 ^ 2 + p 1 ^ 2 - Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) = 0 := by
      have : ∀ r u : ℝ, r ^ 2 = u → (r - 1) * (-u) + r * (u - r) = 0 := by
        intro r u hru
        rw [← hru]
        ring
      exact this _ _ hsq
    calc
      2 * (-p 0 * p 2) * (2 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 0)) +
          2 * (-p 1 * p 2) * (2 * ((1 - 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * p 1)) +
          2 * (p 0 ^ 2 + p 1 ^ 2 - Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) * (2 * p 2)
          = 4 * p 2 *
              (((Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) * -(p 0 ^ 2 + p 1 ^ 2) +
                Real.sqrt (p 0 ^ 2 + p 1 ^ 2) *
                  (p 0 ^ 2 + p 1 ^ 2 - Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) /
                Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) := by
        field_simp
        ring
      _ = 0 := by rw [hkill, zero_div, mul_zero]

/-- The CCW vortex center `(3/2, 0, 0)` lies on the benchmark unit torus (`fig:HHDTorus20k`). -/
theorem onUnitTorus_vortexPos : onUnitTorus !₂[(3 : ℝ) / 2, 0, 0] := by
  rw [onUnitTorus_def]
  have hsq : (3 / 2 : ℝ) ^ 2 + 0 ^ 2 = (3 / 2 : ℝ) ^ 2 := by norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hsq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The CW vortex center `(-√2/2, √2/2, 1/2)` lies on the benchmark unit torus
(`fig:HHDTorus20k`, `eq:YtoAdvect`). -/
theorem onUnitTorus_vortexNeg :
    onUnitTorus !₂[-Real.sqrt 2 / 2, Real.sqrt 2 / 2, 1 / 2] := by
  rw [onUnitTorus_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsum : (-Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hsum, Real.sqrt_one]
  norm_num

/-- The advection irregularity benchmark point `(√2/2, -√2/2, 1/2)` lies on the benchmark unit
torus (`fig:LieAdvectionTorus`). -/
theorem onUnitTorus_advectSpot :
    onUnitTorus !₂[Real.sqrt 2 / 2, -Real.sqrt 2 / 2, 1 / 2] := by
  rw [onUnitTorus_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsum : (Real.sqrt 2 / 2) ^ 2 + (-Real.sqrt 2 / 2) ^ 2 = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hsum, Real.sqrt_one]
  norm_num

end BenchmarkTorus

end Papers.arxiv_2401_15436
