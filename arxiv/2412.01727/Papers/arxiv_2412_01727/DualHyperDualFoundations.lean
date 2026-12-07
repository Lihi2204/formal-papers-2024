module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khadidja Derkaoui, Fouzi Hathout, Murat
   Bekar, Yusuf Yayli, "Ruled surfaces and hyper-dual tangent sphere bundle", arXiv:2412.01727,
   https://arxiv.org/abs/2412.01727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.Sphere.Triangle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dual and Hyper-Dual Vector Algebra, Sphere Tangent Bundles, and the E. Study Map

Foundational Euclidean, Riemannian, dual, and hyper-dual structures from Sections 2–3 of K.
Derkaoui, F. Hathout, M. Bekar, and Y. Yayli, *Ruled surfaces and hyper-dual tangent sphere bundle*
(`arXiv:2412.01727v1`), formalized under standard Lean axioms:

1. **Sphere tangent bundles & real ruled surfaces**: extrinsic `TangentSphere2` (`tangentSphereSet`)
   and `UnitTangentSphere2` (`unitTangentSphereSet`) in `ℝ³ × ℝ³`, bridged to
   `TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1)` and
   `IntrinsicUnitTangentSphere2` via
   `intrinsicTangentSphereEquiv` and `intrinsicUnitTangentSphereEquiv`; ruled surfaces
   `realRuledSurface` / `realRuledPatch`, `IsDevelopableRealAt` / `IsDevelopableReal`, and the `C²`
   Gaussian curvature criterion `gaussCurvature_realRuledPatch_eq_zero_iff`.
2. **Dual vectors, unit dual sphere & the E. Study map**: `DualReal`, `DualVec`, `mkDualVec`,
   `dualVecFst`, `dualVecSnd`, `dualVecEquiv`, `dualVecCLE`, componentwise `deriv` rules,
   `dualInner`, cross products, `dualVecNorm`, `UnitDualSphere`, `OrientedLineOver` /
   `orientedLineOverEquiv`, and Euclidean `OrientedLine3` / `studyMapEquiv`.
3. **Hyper-dual vectors, norm, spheres & Eq. (8)**: `HyperDualReal`, `HyperDualVec`, dual-pair and
   `4`-component `ℝ³` (`hdVec0`–`hdVec3`) APIs, `hyperDualInner`, `dualRealInv`, `hyperDualVecNorm`,
   `erratum_eq_2_4_printed_norm_counterexample`, `UnitHyperDualSphere`, `UnitHyperDualUnitSphere`.

## Main declarations

- `Papers.arxiv_2412_01727.{TangentSphere2,UnitTangentSphere2,IntrinsicUnitTangentSphere2,
  intrinsicTangentSphereEquiv,intrinsicUnitTangentSphereEquiv,realRuledSurface,realRuledPatch,
  IsDevelopableRealAt,IsDevelopableReal,gaussCurvature_realRuledPatch_eq_zero_iff}`
- `Papers.arxiv_2412_01727.{DualReal,DualVec,mkDualVec,dualVecFst,dualVecSnd,dualVecEquiv,
  dualInner,dualVecNorm,IsUnitDualVec,UnitDualSphere,OrientedLineOver,orientedLineOverEquiv,
  OrientedLine3,studyMapEquiv}`
- `Papers.arxiv_2412_01727.{HyperDualReal,HyperDualVec,mkHyperDualVec,hyperDualVecFst,
  hyperDualVecSnd,mkHyperDualVec4,hdVec0,hdVec1,hdVec2,hdVec3,hyperDualInner,dualRealInv,
  hyperDualVecNorm,erratum_eq_2_4_printed_norm_counterexample,IsUnitHyperDualVec,
  UnitHyperDualSphere,IsUnitHyperDualUnitVec,UnitHyperDualUnitSphere}`

## Source correspondence (`arXiv:2412.01727v1`)

- Section 2, Eqs. (1)–(2) and real ruled surfaces: `TangentSphere2`, `UnitTangentSphere2`,
  `intrinsicTangentSphereEquiv`, `intrinsicUnitTangentSphereEquiv`, `realRuledSurface`,
  `IsDevelopableRealAt`, `gaussCurvature_realRuledPatch_eq_zero_iff`.
- Section 2.1, Eqs. (3)–(5), Theorem 2: `dualVecNorm`, `sq_dualVecNorm`,
  `eq_dualVecNorm_of_sq_eq`, `UnitDualSphere`, `unitDualSphereEquivTangentSphere`,
  `unitDualSphereEquivIntrinsic`, `orientedLineOverEquiv`, `studyMapEquiv`.
- Section 3, Eqs. (6)–(10), and Section 4, Eq. (14): `hyperDualInner_eq_four_components`,
  `hyperDualVecSnd_cross`, `hyperDualVecNorm`, `sq_hyperDualVecNorm`,
  `eq_hyperDualVecNorm_of_sq_eq`, `hyperDualVecNorm_snd_snd`,
  `erratum_eq_2_4_printed_norm_counterexample`, `isUnitHyperDualVec_iff_four_components`,
  `isUnitHyperDualUnitVec_iff_four_components`, `exists_nondegenerate_unitHyperDualUnitVec`.

## Formalization notes

- **Section 3, Eq. (8) (`arXiv:2412.01727v1`)**: In the `ε ε*` coordinate of `|A₂|`, the printed
  `|a₀|³` numerator reads `a₀ · a₁ + a₀ · a₂` instead of `(a₀ · a₁)(a₀ · a₂)` (Eq. (10) uses
  `a₀ · a₁ = a₀ · a₂ = 0`, where both vanish). `hyperDualVecNorm_snd_snd` proves the product
  formula and `erratum_eq_2_4_printed_norm_counterexample` gives a unit-`a₀` counterexample.
-/

public section

open Bundle DualNumber Function Matrix Metric WithLp
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2412_01727

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Sphere tangent bundles and real ruled surfaces in `ℝ³` -/

/-- Dimension fact `finrank ℝ ℝ³ = 2 + 1` activating the round Riemannian metric on `S²`. -/
scoped instance instFactFinrankEuclideanSpaceThree : Fact (Module.finrank ℝ ℝ³ = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Extrinsic tangent bundle `{ (γ, v) ∈ ℝ³ × ℝ³ | ‖γ‖ = 1 ∧ ⟪γ, v⟫ = 0 }` of `S² ⊆ ℝ³`. -/
def tangentSphereSet : Set (ℝ³ × ℝ³) := {p | ‖p.1‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}
/-- Definitional unfolding of `tangentSphereSet`. -/
theorem tangentSphereSet_def : tangentSphereSet = {p : ℝ³ × ℝ³ | ‖p.1‖ = 1 ∧ ⟪p.1, p.2⟫ = 0} := by
  rfl
@[simp, grind =] theorem mem_tangentSphereSet_iff {p : ℝ³ × ℝ³} :
    p ∈ tangentSphereSet ↔ ‖p.1‖ = 1 ∧ ⟪p.1, p.2⟫ = 0 := by rfl

/-- Type alias for the extrinsic tangent bundle of the unit `2`-sphere in `ℝ³`. -/
abbrev TangentSphere2 : Type := tangentSphereSet
@[simp, grind =] theorem norm_fst_tangentSphere2 (z : TangentSphere2) : ‖z.1.1‖ = 1 := z.2.1
@[simp, grind =] theorem inner_tangentSphere2 (z : TangentSphere2) : ⟪z.1.1, z.1.2⟫ = 0 := z.2.2

/-- Extrinsic unit tangent bundle `{ (γ, v) ∈ ℝ³ × ℝ³ | ‖γ‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪γ, v⟫ = 0 }`. -/
def unitTangentSphereSet : Set (ℝ³ × ℝ³) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}
/-- Definitional unfolding of `unitTangentSphereSet`. -/
theorem unitTangentSphereSet_def :
    unitTangentSphereSet = {p : ℝ³ × ℝ³ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0} := by rfl
@[simp, grind =] theorem mem_unitTangentSphereSet_iff {p : ℝ³ × ℝ³} :
    p ∈ unitTangentSphereSet ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0 := by rfl

/-- Type alias for the extrinsic unit tangent bundle of the unit `2`-sphere in `ℝ³`. -/
abbrev UnitTangentSphere2 : Type := unitTangentSphereSet

/-- Characterization of `unitTangentSphereSet` as orthogonal pairs in `S² × S²`. -/
theorem mem_unitTangentSphereSet_iff_mem_sphere {p : ℝ³ × ℝ³} :
    p ∈ unitTangentSphereSet ↔
      p.1 ∈ Metric.sphere (0 : ℝ³) 1 ∧ p.2 ∈ Metric.sphere (0 : ℝ³) 1 ∧ ⟪p.1, p.2⟫ = 0 := by
  simp [mem_unitTangentSphereSet_iff]

/-- Inclusion of `unitTangentSphereSet` into `tangentSphereSet`. -/
theorem unitTangentSphereSet_subset_tangentSphereSet :
    unitTangentSphereSet ⊆ tangentSphereSet := fun _ hp ↦ ⟨hp.1, hp.2.2⟩

/-- Equivalence between `TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1)` and `TangentSphere2`
induced by `TauCeti.sphereTangentEquiv`. -/
def intrinsicTangentSphereEquiv :
    TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1) ≃ TangentSphere2 where
  toFun z :=
    ⟨((z.proj : ℝ³), (TauCeti.sphereTangentEquiv (n := 2) z.proj z.2 : ℝ³)),
      ⟨mem_sphere_zero_iff_norm.mp z.proj.2,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          (TauCeti.sphereTangentEquiv (n := 2) z.proj z.2).2⟩⟩
  invFun p :=
    let x : Metric.sphere (0 : ℝ³) 1 := ⟨p.1.1, mem_sphere_zero_iff_norm.mpr p.2.1⟩
    let v : (ℝ ∙ (x : ℝ³))ᗮ :=
      ⟨p.1.2, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr p.2.2⟩
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ((TauCeti.sphereTangentEquiv (n := 2) x).symm v)
  left_inv z := by
    dsimp only
    rw [(TauCeti.sphereTangentEquiv (n := 2) z.proj).symm_apply_apply z.2]
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · let x : Metric.sphere (0 : ℝ³) 1 := ⟨p.1.1, mem_sphere_zero_iff_norm.mpr p.2.1⟩
      let v : (ℝ ∙ (x : ℝ³))ᗮ :=
        ⟨p.1.2, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr p.2.2⟩
      change ((TauCeti.sphereTangentEquiv (n := 2) x
        ((TauCeti.sphereTangentEquiv (n := 2) x).symm v) : (ℝ ∙ (x : ℝ³))ᗮ) : ℝ³) = p.1.2
      rw [(TauCeti.sphereTangentEquiv (n := 2) x).apply_symm_apply]

@[simp, grind =] theorem intrinsicTangentSphereEquiv_fst
    (z : TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1)) :
    (intrinsicTangentSphereEquiv z).1.1 = (z.proj : ℝ³) := by rfl
@[simp, grind =] theorem intrinsicTangentSphereEquiv_snd
    (z : TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1)) :
    (intrinsicTangentSphereEquiv z).1.2 =
      (TauCeti.sphereTangentEquiv (n := 2) z.proj z.2 : ℝ³) := by rfl
@[simp, grind =] theorem intrinsicTangentSphereEquiv_symm_proj (p : TangentSphere2) :
    ((intrinsicTangentSphereEquiv.symm p).proj : ℝ³) = p.1.1 := by rfl

/-- `intrinsicTangentSphereEquiv` preserves the round fiber norm (`‖v‖` equals ambient `‖v‖`). -/
theorem norm_snd_intrinsicTangentSphereEquiv
    (z : TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1)) :
    ‖(intrinsicTangentSphereEquiv z).1.2‖ = ‖z.2‖ := by
  rw [intrinsicTangentSphereEquiv_snd, Submodule.norm_coe,
    (TauCeti.sphereTangentEquiv (n := 2) z.proj).norm_map]

/-- Intrinsic unit tangent bundle `{ v ∈ T𝕊² | ‖v.2‖ = 1 }` of the round unit `2`-sphere. -/
abbrev IntrinsicUnitTangentSphere2 : Type :=
  {v : TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1) // ‖v.2‖ = 1}

/-- Equivalence between `IntrinsicUnitTangentSphere2` and `UnitTangentSphere2`. -/
def intrinsicUnitTangentSphereEquiv :
    IntrinsicUnitTangentSphere2 ≃ UnitTangentSphere2 where
  toFun u :=
    ⟨(intrinsicTangentSphereEquiv u.1).1, ⟨(intrinsicTangentSphereEquiv u.1).2.1,
      by
        rw [norm_snd_intrinsicTangentSphereEquiv]
        exact u.2,
      (intrinsicTangentSphereEquiv u.1).2.2⟩⟩
  invFun q :=
    let p : TangentSphere2 := ⟨q.1, q.2.1, q.2.2.2⟩
    ⟨intrinsicTangentSphereEquiv.symm p, by
      rw [← norm_snd_intrinsicTangentSphereEquiv,
        intrinsicTangentSphereEquiv.apply_symm_apply]
      exact q.2.2.1⟩
  left_inv u := Subtype.ext (intrinsicTangentSphereEquiv.symm_apply_apply u.1)
  right_inv q := by
    apply Subtype.ext; dsimp only
    let p : TangentSphere2 := ⟨q.1, q.2.1, q.2.2.2⟩
    exact congrArg Subtype.val (intrinsicTangentSphereEquiv.apply_symm_apply p)

@[simp, grind =] theorem intrinsicUnitTangentSphereEquiv_fst
    (u : IntrinsicUnitTangentSphere2) :
    (intrinsicUnitTangentSphereEquiv u).1.1 = (u.1.proj : ℝ³) := by rfl
@[simp, grind =] theorem intrinsicUnitTangentSphereEquiv_snd
    (u : IntrinsicUnitTangentSphere2) :
    (intrinsicUnitTangentSphereEquiv u).1.2 =
      (TauCeti.sphereTangentEquiv (n := 2) u.1.proj u.1.2 : ℝ³) := by rfl
@[simp, grind =] theorem intrinsicUnitTangentSphereEquiv_symm_proj (q : UnitTangentSphere2) :
    ((intrinsicUnitTangentSphereEquiv.symm q).1.proj : ℝ³) = q.1.1 := by rfl

/-- Parametric ruled surface `Φ(t, u) = β(t) + u • α(t)` in `ℝ³` with base `β` and ruling `α`. -/
def realRuledSurface (β α : ℝ → ℝ³) (t u : ℝ) : ℝ³ := β t + u • α t
/-- Definitional unfolding of `realRuledSurface`. -/
theorem realRuledSurface_def (β α : ℝ → ℝ³) (t u : ℝ) :
    realRuledSurface β α t u = β t + u • α t := by rfl
@[simp, grind =] theorem realRuledSurface_zero_right (β α : ℝ → ℝ³) (t : ℝ) :
    realRuledSurface β α t 0 = β t := by simp [realRuledSurface_def]

/-- Two-parameter surface wrapper `p ↦ β(p 0) + p 1 • α(p 0)` on `ℝ²` for `ParametricSurface`. -/
def realRuledPatch (β α : ℝ → ℝ³) (p : ℝ²) : ℝ³ := realRuledSurface β α (p 0) (p 1)
/-- Definitional unfolding of `realRuledPatch`. -/
theorem realRuledPatch_def (β α : ℝ → ℝ³) (p : ℝ²) :
    realRuledPatch β α p = realRuledSurface β α (p 0) (p 1) := by rfl
@[simp, grind =] theorem realRuledPatch_toLp (β α : ℝ → ℝ³) (t u : ℝ) :
    realRuledPatch β α (toLp 2 ![t, u]) = realRuledSurface β α t u := by rfl

/-- Pointwise developability `(deriv β t).tripleProd (α t) (deriv α t) = 0` at parameter `t`. -/
def IsDevelopableRealAt (β α : ℝ → ℝ³) (t : ℝ) : Prop :=
  (deriv β t).tripleProd (α t) (deriv α t) = 0
/-- Definitional unfolding of `IsDevelopableRealAt`. -/
theorem isDevelopableRealAt_def (β α : ℝ → ℝ³) (t : ℝ) :
    IsDevelopableRealAt β α t ↔ (deriv β t).tripleProd (α t) (deriv α t) = 0 := by rfl

/-- Global developability `∀ t, IsDevelopableRealAt β α t` of `realRuledSurface β α`. -/
def IsDevelopableReal (β α : ℝ → ℝ³) : Prop := ∀ t, IsDevelopableRealAt β α t
/-- Definitional unfolding of `IsDevelopableReal`. -/
theorem isDevelopableReal_def (β α : ℝ → ℝ³) :
    IsDevelopableReal β α ↔ ∀ t, IsDevelopableRealAt β α t := by rfl

/-- Pointwise developability is equivalent to `det(β'(t), α(t), α'(t)) = 0`. -/
theorem isDevelopableRealAt_iff_det_eq_zero (β α : ℝ → ℝ³) (t : ℝ) :
    IsDevelopableRealAt β α t ↔
      Matrix.det ![ofLp (deriv β t), ofLp (α t), ofLp (deriv α t)] = 0 := by
  rw [isDevelopableRealAt_def, EuclideanSpace.tripleProd_eq_det]; rfl

/-- Global developability is equivalent to `∀ t, det(β'(t), α(t), α'(t)) = 0`. -/
theorem isDevelopableReal_iff_det_eq_zero (β α : ℝ → ℝ³) :
    IsDevelopableReal β α ↔
      ∀ t, Matrix.det ![ofLp (deriv β t), ofLp (α t), ofLp (deriv α t)] = 0 :=
  forall_congr' (isDevelopableRealAt_iff_det_eq_zero β α)

private lemma hasFDerivAt_comp_proj0 {γ : ℝ → ℝ³} {q : ℝ²} (hγ : DifferentiableAt ℝ γ (q 0)) :
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    HasFDerivAt (fun r : ℝ² ↦ γ (P0 r)) (P0.smulRight (deriv γ (q 0))) q := by
  intro P0
  exact (hγ.hasDerivAt.hasFDerivAt.comp q P0.hasFDerivAt).congr_fderiv (by ext v; simp [P0])

private lemma hasFDerivAt_realRuledPatch {β α : ℝ → ℝ³} {q : ℝ²}
    (hβ : DifferentiableAt ℝ β (q 0)) (hα : DifferentiableAt ℝ α (q 0)) :
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    HasFDerivAt (realRuledPatch β α)
      (P0.smulRight (deriv β (q 0)) +
        (q 1 • P0.smulRight (deriv α (q 0)) + P1.smulRight (α (q 0)))) q := by
  intro P0 P1
  exact (hasFDerivAt_comp_proj0 hβ).add (P1.hasFDerivAt.smul (hasFDerivAt_comp_proj0 hα))

/-- First coordinate tangent `∂_t Φ(t, u) = β'(t) + u • α'(t)` of `realRuledPatch β α`. -/
theorem paramTangent_realRuledPatch_zero {β α : ℝ → ℝ³} {q : ℝ²}
    (hβ : DifferentiableAt ℝ β (q 0)) (hα : DifferentiableAt ℝ α (q 0)) :
    ParametricSurface.paramTangent (realRuledPatch β α) q 0 =
      deriv β (q 0) + q 1 • deriv α (q 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_realRuledPatch hβ hα).fderiv]; simp

/-- Second coordinate tangent `∂_u Φ(t, u) = α(t)` of `realRuledPatch β α`. -/
theorem paramTangent_realRuledPatch_one {β α : ℝ → ℝ³} {q : ℝ²}
    (hβ : DifferentiableAt ℝ β (q 0)) (hα : DifferentiableAt ℝ α (q 0)) :
    ParametricSurface.paramTangent (realRuledPatch β α) q 1 = α (q 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_realRuledPatch hβ hα).fderiv]; simp

/-- Cross-product surface normal `(β'(t) + u • α'(t)) × α(t)` of `realRuledPatch β α`. -/
theorem normalCross_realRuledPatch {β α : ℝ → ℝ³} {q : ℝ²}
    (hβ : DifferentiableAt ℝ β (q 0)) (hα : DifferentiableAt ℝ α (q 0)) :
    ParametricSurface.normalCross (realRuledPatch β α) q =
      (deriv β (q 0) + q 1 • deriv α (q 0)).cross (α (q 0)) := by
  rw [ParametricSurface.normalCross_def, paramTangent_realRuledPatch_zero hβ hα,
    paramTangent_realRuledPatch_one hβ hα, EuclideanSpace.cross_def]

private lemma contDiff_realRuledPatch {β α : ℝ → ℝ³} {n : ℕ∞ω}
    (hβ : ContDiff ℝ n β) (hα : ContDiff ℝ n α) : ContDiff ℝ n (realRuledPatch β α) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  exact (hβ.comp P0.contDiff).add (P1.contDiff.smul (hα.comp P0.contDiff))

private lemma paramSecondDeriv_realRuledPatch_col_one {β α : ℝ → ℝ³}
    (hβ : Differentiable ℝ β) (hα : Differentiable ℝ α) (q : ℝ²) :
    ParametricSurface.paramSecondDeriv (realRuledPatch β α) q 0 1 = deriv α (q 0) ∧
      ParametricSurface.paramSecondDeriv (realRuledPatch β α) q 1 1 = 0 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hfun : (fun r : ℝ² ↦ ParametricSurface.paramTangent (realRuledPatch β α) r 1) =
      fun r : ℝ² ↦ α (P0 r) :=
    funext fun r ↦ paramTangent_realRuledPatch_one (hβ (r 0)) (hα (r 0))
  refine ⟨?_, ?_⟩ <;>
    · rw [ParametricSurface.paramSecondDeriv_def, hfun, (hasFDerivAt_comp_proj0 (hα (q 0))).fderiv]
      simp

/-- **Gaussian curvature criterion for developability of real ruled surfaces.**
For `C²` curves `β, α : ℝ → ℝ³` and any regular point `(t, u)`
(`ParametricSurface.normalCross (realRuledPatch β α) (toLp 2 ![t, u]) ≠ 0`), Gaussian curvature
vanishes at `(t, u)` if and only if the ruled surface is developable at `t`. -/
theorem gaussCurvature_realRuledPatch_eq_zero_iff {β α : ℝ → ℝ³}
    (hβ : ContDiff ℝ 2 β) (hα : ContDiff ℝ 2 α) {t u : ℝ}
    (hnc : ParametricSurface.normalCross (realRuledPatch β α) (toLp 2 ![t, u]) ≠ 0) :
    ParametricSurface.gaussCurvature (realRuledPatch β α) (toLp 2 ![t, u]) = 0 ↔
      IsDevelopableRealAt β α t := by
  set σ := realRuledPatch β α
  set p : ℝ² := toLp 2 ![t, u]
  have hp0 : p 0 = t := rfl
  have hp1 : p 1 = u := rfl
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hαd : Differentiable ℝ α := hα.differentiable (by simp)
  have hσ2 : ContDiffAt ℝ 2 σ p := (contDiff_realRuledPatch hβ hα).contDiffAt
  have hdetI_pos : 0 < (ParametricSurface.firstFundForm σ p).det :=
    (ParametricSurface.firstFundForm_det_pos_iff σ p).mpr hnc
  have h01 : ParametricSurface.paramSecondDeriv σ p 0 1 = deriv α t :=
    (paramSecondDeriv_realRuledPatch_col_one hβd hαd p).1
  have h11 : ParametricSurface.paramSecondDeriv σ p 1 1 = 0 :=
    (paramSecondDeriv_realRuledPatch_col_one hβd hαd p).2
  have h10 : ParametricSurface.paramSecondDeriv σ p 1 0 = deriv α t := by
    rw [ParametricSurface.paramSecondDeriv_comm hσ2 1 0, h01]
  have hdetII : (ParametricSurface.secondFundFormMat σ p).det =
      -⟪deriv α t, ParametricSurface.unitNormal σ p⟫ ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [ParametricSurface.secondFundFormMat_apply, h01, h10, h11, sq]
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc, div_eq_zero_iff,
    or_iff_left hdetI_pos.ne', hdetII, neg_eq_zero, sq_eq_zero_iff,
    ParametricSurface.unitNormal_def, real_inner_smul_right, mul_eq_zero,
    inv_eq_zero, norm_eq_zero, or_iff_right hnc,
    normalCross_realRuledPatch (hβd (p 0)) (hαd (p 0)), hp0, hp1,
    EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left, inner_add_right,
    real_inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero, add_zero,
    ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic (deriv α t),
    EuclideanSpace.tripleProd_swap_last, neg_eq_zero, EuclideanSpace.tripleProd_swap_last,
    neg_eq_zero, isDevelopableRealAt_def]

/-! ### 2. Dual numbers `DualReal`, dual vectors `DualVec`, norm, and the E. Study map -/

/-- Dual numbers `D = ℝ[ε]` over `ℝ`. -/
abbrev DualReal : Type := DualNumber ℝ
/-- Dual `3`-vectors `𝔻 = Fin 3 → ℝ[ε]` over `ℝ`. -/
abbrev DualVec : Type := Fin 3 → DualReal

/-- Constructs the dual vector `a + ε a*` from its real and dual `ℝ³` parts. -/
def mkDualVec (a aStar : ℝ³) : DualVec := fun i ↦ ⟨ofLp a i, ofLp aStar i⟩
/-- Definitional unfolding of `mkDualVec`. -/
theorem mkDualVec_def (a aStar : ℝ³) :
    mkDualVec a aStar = fun i ↦ ⟨ofLp a i, ofLp aStar i⟩ := by rfl
@[simp, grind =] theorem mkDualVec_apply (a aStar : ℝ³) (i : Fin 3) :
    mkDualVec a aStar i = ⟨ofLp a i, ofLp aStar i⟩ := by rfl

/-- Real (non-dual) vector part `a ∈ ℝ³` of a dual vector `A = a + ε a*`. -/
def dualVecFst (A : DualVec) : ℝ³ := toLp 2 fun i ↦ (A i).fst
/-- Definitional unfolding of `dualVecFst`. -/
theorem dualVecFst_def (A : DualVec) : dualVecFst A = toLp 2 fun i ↦ (A i).fst := by rfl
@[simp, grind =] theorem ofLp_dualVecFst_apply (A : DualVec) (i : Fin 3) :
    ofLp (dualVecFst A) i = (A i).fst := by rfl

/-- Dual vector part `a* ∈ ℝ³` of a dual vector `A = a + ε a*`. -/
def dualVecSnd (A : DualVec) : ℝ³ := toLp 2 fun i ↦ (A i).snd
/-- Definitional unfolding of `dualVecSnd`. -/
theorem dualVecSnd_def (A : DualVec) : dualVecSnd A = toLp 2 fun i ↦ (A i).snd := by rfl
@[simp, grind =] theorem ofLp_dualVecSnd_apply (A : DualVec) (i : Fin 3) :
    ofLp (dualVecSnd A) i = (A i).snd := by rfl

@[simp, grind =] theorem dualVecFst_mkDualVec (a aStar : ℝ³) :
    dualVecFst (mkDualVec a aStar) = a := by ext i; rfl
@[simp, grind =] theorem dualVecSnd_mkDualVec (a aStar : ℝ³) :
    dualVecSnd (mkDualVec a aStar) = aStar := by ext i; rfl
@[simp, grind =] theorem mkDualVec_dualVecFst_dualVecSnd (A : DualVec) :
    mkDualVec (dualVecFst A) (dualVecSnd A) = A := by funext i; exact TrivSqZeroExt.ext rfl rfl

/-- Two dual vectors are equal if and only if their real and dual `ℝ³` parts coincide. -/
@[ext] theorem dualVec_ext {A B : DualVec}
    (h1 : dualVecFst A = dualVecFst B) (h2 : dualVecSnd A = dualVecSnd B) : A = B := by
  funext i; exact TrivSqZeroExt.ext (congrFun (congrArg ofLp h1) i) (congrFun (congrArg ofLp h2) i)

@[simp, grind =] theorem dualVecFst_zero : dualVecFst 0 = 0 := by ext i; rfl
@[simp, grind =] theorem dualVecSnd_zero : dualVecSnd 0 = 0 := by ext i; rfl
@[simp, grind =] theorem mkDualVec_zero_zero : mkDualVec 0 0 = 0 := by ext <;> simp
@[simp, grind =] theorem dualVecFst_add (A B : DualVec) :
    dualVecFst (A + B) = dualVecFst A + dualVecFst B := by ext i; rfl
@[simp, grind =] theorem dualVecSnd_add (A B : DualVec) :
    dualVecSnd (A + B) = dualVecSnd A + dualVecSnd B := by ext i; rfl
@[simp, grind =] theorem mkDualVec_add (a₁ a₁Star a₂ a₂Star : ℝ³) :
    mkDualVec a₁ a₁Star + mkDualVec a₂ a₂Star = mkDualVec (a₁ + a₂) (a₁Star + a₂Star) := by
  ext <;> simp
@[simp, grind =] theorem dualVecFst_neg (A : DualVec) :
    dualVecFst (-A) = -dualVecFst A := by ext i; rfl
@[simp, grind =] theorem dualVecSnd_neg (A : DualVec) :
    dualVecSnd (-A) = -dualVecSnd A := by ext i; rfl
@[simp, grind =] theorem mkDualVec_neg (a aStar : ℝ³) :
    -mkDualVec a aStar = mkDualVec (-a) (-aStar) := by ext <;> simp
@[simp, grind =] theorem dualVecFst_sub (A B : DualVec) :
    dualVecFst (A - B) = dualVecFst A - dualVecFst B := by ext i; rfl
@[simp, grind =] theorem dualVecSnd_sub (A B : DualVec) :
    dualVecSnd (A - B) = dualVecSnd A - dualVecSnd B := by ext i; rfl
@[simp, grind =] theorem mkDualVec_sub (a₁ a₁Star a₂ a₂Star : ℝ³) :
    mkDualVec a₁ a₁Star - mkDualVec a₂ a₂Star = mkDualVec (a₁ - a₂) (a₁Star - a₂Star) := by
  ext <;> simp
@[simp, grind =] theorem dualVecFst_smul_real (c : ℝ) (A : DualVec) :
    dualVecFst (c • A) = c • dualVecFst A := by ext i; rfl
@[simp, grind =] theorem dualVecSnd_smul_real (c : ℝ) (A : DualVec) :
    dualVecSnd (c • A) = c • dualVecSnd A := by ext i; rfl
@[simp, grind =] theorem smul_real_mkDualVec (c : ℝ) (a aStar : ℝ³) :
    c • mkDualVec a aStar = mkDualVec (c • a) (c • aStar) := by ext <;> simp
@[simp, grind =] theorem dualVecFst_smul (U : DualReal) (A : DualVec) :
    dualVecFst (U • A) = U.fst • dualVecFst A := by ext i; simp [Pi.smul_apply, smul_eq_mul]
@[simp, grind =] theorem dualVecSnd_smul (U : DualReal) (A : DualVec) :
    dualVecSnd (U • A) = U.fst • dualVecSnd A + U.snd • dualVecFst A := by
  ext i; simp [Pi.smul_apply, smul_eq_mul]
@[simp, grind =] theorem smul_mkDualVec (U : DualReal) (a aStar : ℝ³) :
    U • mkDualVec a aStar = mkDualVec (U.fst • a) (U.fst • aStar + U.snd • a) := by ext <;> simp

/-- `ℝ`-linear equivalence `DualVec ≃ₗ[ℝ] ℝ³ × ℝ³`. -/
def dualVecEquiv : DualVec ≃ₗ[ℝ] ℝ³ × ℝ³ where
  toFun A := (dualVecFst A, dualVecSnd A)
  invFun p := mkDualVec p.1 p.2
  left_inv := mkDualVec_dualVecFst_dualVecSnd
  right_inv p := Prod.ext (dualVecFst_mkDualVec p.1 p.2) (dualVecSnd_mkDualVec p.1 p.2)
  map_add' A B := Prod.ext (dualVecFst_add A B) (dualVecSnd_add A B)
  map_smul' c A := Prod.ext (dualVecFst_smul_real c A) (dualVecSnd_smul_real c A)
@[simp, grind =] theorem dualVecEquiv_apply (A : DualVec) :
    dualVecEquiv A = (dualVecFst A, dualVecSnd A) := by rfl
@[simp, grind =] theorem dualVecEquiv_symm_apply (p : ℝ³ × ℝ³) :
    dualVecEquiv.symm p = mkDualVec p.1 p.2 := by rfl

/-- Continuous `ℝ`-linear equivalence `DualVec ≃L[ℝ] ℝ³ × ℝ³`. -/
def dualVecCLE : DualVec ≃L[ℝ] ℝ³ × ℝ³ :=
  { dualVecEquiv with
    continuous_toFun :=
      Continuous.prodMk
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ TrivSqZeroExt.continuous_fst.comp (continuous_apply i)))
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ TrivSqZeroExt.continuous_snd.comp (continuous_apply i)))
    continuous_invFun := by
      change Continuous fun p : ℝ³ × ℝ³ ↦ mkDualVec p.1 p.2
      have heq : (fun p : ℝ³ × ℝ³ ↦ mkDualVec p.1 p.2) =
          fun p i ↦ (TrivSqZeroExt.inl (p.1.ofLp i) : DualReal) +
            TrivSqZeroExt.inr (p.2.ofLp i) := by
        funext p i; exact TrivSqZeroExt.ext (by simp) (by simp)
      rw [heq]
      exact continuous_pi fun i ↦
        (TrivSqZeroExt.continuous_inl.comp
          ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp _root_.continuous_fst))).add
          (TrivSqZeroExt.continuous_inr.comp
            ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp _root_.continuous_snd))) }

private def dualVecFstCLM : DualVec →L[ℝ] ℝ³ :=
  (ContinuousLinearMap.fst ℝ ℝ³ ℝ³).comp dualVecCLE.toContinuousLinearMap
private def dualVecSndCLM : DualVec →L[ℝ] ℝ³ :=
  (ContinuousLinearMap.snd ℝ ℝ³ ℝ³).comp dualVecCLE.toContinuousLinearMap

/-- Derivative of `mkDualVec (a s) (aStar s)` from derivatives of its `ℝ³` components. -/
theorem hasDerivAt_mkDualVec {a aStar : ℝ → ℝ³} {a' aStar' : ℝ³} {t : ℝ}
    (ha : HasDerivAt a a' t) (haStar : HasDerivAt aStar aStar' t) :
    HasDerivAt (fun s ↦ mkDualVec (a s) (aStar s)) (mkDualVec a' aStar') t :=
  dualVecCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (ha.prodMk haStar)
/-- Projecting `HasDerivAt` along `dualVecFst`. -/
theorem hasDerivAt_dualVecFst {Γ : ℝ → DualVec} {Γ' : DualVec} {t : ℝ} (hΓ : HasDerivAt Γ Γ' t) :
    HasDerivAt (fun s ↦ dualVecFst (Γ s)) (dualVecFst Γ') t :=
  dualVecFstCLM.hasFDerivAt.comp_hasDerivAt t hΓ
/-- Projecting `HasDerivAt` along `dualVecSnd`. -/
theorem hasDerivAt_dualVecSnd {Γ : ℝ → DualVec} {Γ' : DualVec} {t : ℝ} (hΓ : HasDerivAt Γ Γ' t) :
    HasDerivAt (fun s ↦ dualVecSnd (Γ s)) (dualVecSnd Γ') t :=
  dualVecSndCLM.hasFDerivAt.comp_hasDerivAt t hΓ

/-- Differentiability of `mkDualVec (a s) (aStar s)` iff both `ℝ³` components are differentiable. -/
theorem differentiableAt_mkDualVec_iff {a aStar : ℝ → ℝ³} {t : ℝ} :
    DifferentiableAt ℝ (fun s ↦ mkDualVec (a s) (aStar s)) t ↔
      DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ aStar t :=
  ⟨fun h ↦ ⟨(hasDerivAt_dualVecFst h.hasDerivAt).differentiableAt,
    (hasDerivAt_dualVecSnd h.hasDerivAt).differentiableAt⟩,
    fun ⟨ha, haStar⟩ ↦ (hasDerivAt_mkDualVec ha.hasDerivAt haStar.hasDerivAt).differentiableAt⟩

/-- Commuting `deriv` with `dualVecFst` at a differentiable point. -/
@[simp] theorem deriv_dualVecFst {Γ : ℝ → DualVec} {t : ℝ} (hΓ : DifferentiableAt ℝ Γ t) :
    deriv (fun s ↦ dualVecFst (Γ s)) t = dualVecFst (deriv Γ t) :=
  (hasDerivAt_dualVecFst hΓ.hasDerivAt).deriv
/-- Commuting `deriv` with `dualVecSnd` at a differentiable point. -/
@[simp] theorem deriv_dualVecSnd {Γ : ℝ → DualVec} {t : ℝ} (hΓ : DifferentiableAt ℝ Γ t) :
    deriv (fun s ↦ dualVecSnd (Γ s)) t = dualVecSnd (deriv Γ t) :=
  (hasDerivAt_dualVecSnd hΓ.hasDerivAt).deriv
/-- Derivative of `mkDualVec (a s) (aStar s)` where both components are differentiable. -/
theorem deriv_mkDualVec {a aStar : ℝ → ℝ³} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (haStar : DifferentiableAt ℝ aStar t) :
    deriv (fun s ↦ mkDualVec (a s) (aStar s)) t = mkDualVec (deriv a t) (deriv aStar t) :=
  (hasDerivAt_mkDualVec ha.hasDerivAt haStar.hasDerivAt).deriv

/-- Dual inner product `⟨A, B⟩ = A ⬝ᵥ B` of two dual vectors in `DualVec`. -/
def dualInner (A B : DualVec) : DualReal := A ⬝ᵥ B
/-- Definitional unfolding of `dualInner`. -/
theorem dualInner_def (A B : DualVec) : dualInner A B = A ⬝ᵥ B := by rfl

private lemma inner_euc3_eq_dotProduct (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[simp, grind =] theorem fst_dualInner (A B : DualVec) :
    (dualInner A B).fst = ⟪dualVecFst A, dualVecFst B⟫ := by
  rw [dualInner_def, inner_euc3_eq_dotProduct, dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_three]; simp

@[simp, grind =] theorem snd_dualInner (A B : DualVec) :
    (dualInner A B).snd = ⟪dualVecSnd A, dualVecFst B⟫ + ⟪dualVecFst A, dualVecSnd B⟫ := by
  rw [dualInner_def, inner_euc3_eq_dotProduct, inner_euc3_eq_dotProduct, dotProduct, dotProduct,
    dotProduct, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, ofLp_dualVecFst_apply,
    ofLp_dualVecSnd_apply]; ring

/-- Symmetry of `dualInner`. -/
theorem dualInner_comm (A B : DualVec) : dualInner A B = dualInner B A := dotProduct_comm A B
@[simp, grind =] theorem dualInner_zero_left (B : DualVec) : dualInner 0 B = 0 := zero_dotProduct B
@[simp, grind =] theorem dualInner_zero_right (A : DualVec) : dualInner A 0 = 0 := dotProduct_zero A
@[simp, grind =] theorem dualInner_add_left (A₁ A₂ B : DualVec) :
    dualInner (A₁ + A₂) B = dualInner A₁ B + dualInner A₂ B := add_dotProduct A₁ A₂ B
@[simp, grind =] theorem dualInner_add_right (A B₁ B₂ : DualVec) :
    dualInner A (B₁ + B₂) = dualInner A B₁ + dualInner A B₂ := dotProduct_add A B₁ B₂
@[simp, grind =] theorem dualInner_smul_left (U : DualReal) (A B : DualVec) :
    dualInner (U • A) B = U * dualInner A B := smul_dotProduct U A B
@[simp, grind =] theorem dualInner_smul_right (U : DualReal) (A B : DualVec) :
    dualInner A (U • B) = U * dualInner A B := dotProduct_smul U A B

@[simp, grind =] theorem dualVecFst_cross (A B : DualVec) :
    dualVecFst (A ⨯₃ B) = (dualVecFst A).cross (dualVecFst B) := by
  ext i; fin_cases i <;> simp [cross_apply, EuclideanSpace.ofLp_cross]

@[simp, grind =] theorem dualVecSnd_cross (A B : DualVec) :
    dualVecSnd (A ⨯₃ B) =
      (dualVecFst A).cross (dualVecSnd B) + (dualVecSnd A).cross (dualVecFst B) := by
  ext i; fin_cases i <;> simp [cross_apply, EuclideanSpace.ofLp_cross] <;> ring

@[simp, grind =] theorem mkDualVec_cross (a aStar b bStar : ℝ³) :
    mkDualVec a aStar ⨯₃ mkDualVec b bStar =
      mkDualVec (a.cross b) (a.cross bStar + aStar.cross b) := by ext <;> simp
@[simp, grind =] theorem dualInner_self_cross (A B : DualVec) :
    dualInner A (A ⨯₃ B) = 0 := dot_self_cross A B
@[simp, grind =] theorem dualInner_cross_self (A B : DualVec) :
    dualInner B (A ⨯₃ B) = 0 := dot_cross_self A B

/-- Dual norm `|A| = ‖a‖ + ε (⟪a, a*⟫ / ‖a‖)` of `A = a + ε a*` (defined as a square root of
`dualInner A A` when `dualVecFst A ≠ 0`). -/
def dualVecNorm (A : DualVec) : DualReal :=
  ⟨‖dualVecFst A‖, ⟪dualVecFst A, dualVecSnd A⟫ / ‖dualVecFst A‖⟩
/-- Definitional unfolding of `dualVecNorm`. -/
theorem dualVecNorm_def (A : DualVec) :
    dualVecNorm A = ⟨‖dualVecFst A‖, ⟪dualVecFst A, dualVecSnd A⟫ / ‖dualVecFst A‖⟩ := by rfl
@[simp, grind =] theorem fst_dualVecNorm (A : DualVec) :
    (dualVecNorm A).fst = ‖dualVecFst A‖ := by rfl
@[simp, grind =] theorem snd_dualVecNorm (A : DualVec) :
    (dualVecNorm A).snd = ⟪dualVecFst A, dualVecSnd A⟫ / ‖dualVecFst A‖ := by rfl

/-- When `dualVecFst A ≠ 0`, the real part of `dualVecNorm A` is strictly positive. -/
theorem fst_dualVecNorm_pos {A : DualVec} (h : dualVecFst A ≠ 0) :
    0 < (dualVecNorm A).fst := norm_pos_iff.mpr h

/-- When `dualVecFst A ≠ 0`, `(dualVecNorm A) ^ 2 = dualInner A A`. -/
theorem sq_dualVecNorm {A : DualVec} (h : dualVecFst A ≠ 0) :
    dualVecNorm A ^ 2 = dualInner A A := by
  have hnorm : ‖dualVecFst A‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine TrivSqZeroExt.ext (by simp [sq]) ?_
  simp only [sq, DualNumber.snd_mul, fst_dualVecNorm, snd_dualVecNorm, snd_dualInner,
    real_inner_comm (dualVecFst A) (dualVecSnd A)]
  field_simp [hnorm]

/-- Uniqueness of `dualVecNorm A` as the dual square root of `dualInner A A` with nonnegative real
part when `dualVecFst A ≠ 0`. -/
theorem eq_dualVecNorm_of_sq_eq {A : DualVec} (h : dualVecFst A ≠ 0) {z : DualReal}
    (hz0 : 0 ≤ z.fst) (hz : z ^ 2 = dualInner A A) : z = dualVecNorm A := by
  have hnorm : ‖dualVecFst A‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hfst_sq : z.fst ^ 2 = ‖dualVecFst A‖ ^ 2 := by
    simpa [sq] using congrArg TrivSqZeroExt.fst hz
  have hfst : z.fst = ‖dualVecFst A‖ := by
    nlinarith [norm_nonneg (dualVecFst A), sq_eq_sq_iff_eq_or_eq_neg.mp hfst_sq]
  have hsnd_eq : z.fst * z.snd + z.snd * z.fst =
      ⟪dualVecSnd A, dualVecFst A⟫ + ⟪dualVecFst A, dualVecSnd A⟫ := by
    simpa [sq] using congrArg TrivSqZeroExt.snd hz
  rw [hfst, real_inner_comm (dualVecFst A) (dualVecSnd A)] at hsnd_eq
  refine TrivSqZeroExt.ext hfst ?_
  rw [snd_dualVecNorm, eq_div_iff hnorm]; linarith

/-- Predicate stating that `A : DualVec` is a unit dual vector (`dualVecFst A ≠ 0` and
`dualVecNorm A = 1`). -/
def IsUnitDualVec (A : DualVec) : Prop := dualVecFst A ≠ 0 ∧ dualVecNorm A = 1
/-- Definitional unfolding of `IsUnitDualVec`. -/
theorem isUnitDualVec_def (A : DualVec) :
    IsUnitDualVec A ↔ dualVecFst A ≠ 0 ∧ dualVecNorm A = 1 := by rfl

/-- Unit dual `2`-sphere `{ A ∈ DualVec | IsUnitDualVec A }`. -/
def unitDualSphereSet : Set DualVec := {A | IsUnitDualVec A}
/-- Definitional unfolding of `unitDualSphereSet`. -/
theorem unitDualSphereSet_def : unitDualSphereSet = {A : DualVec | IsUnitDualVec A} := by rfl
@[simp, grind =] theorem mem_unitDualSphereSet_iff {A : DualVec} :
    A ∈ unitDualSphereSet ↔ IsUnitDualVec A := by rfl

/-- Type alias `𝕊²_𝔻` for the unit dual sphere. -/
abbrev UnitDualSphere : Type := unitDualSphereSet

/-- Component characterization of unit dual vectors: `‖a‖ = 1` and `⟪a, a*⟫ = 0`. -/
theorem isUnitDualVec_iff {A : DualVec} :
    IsUnitDualVec A ↔ ‖dualVecFst A‖ = 1 ∧ ⟪dualVecFst A, dualVecSnd A⟫ = 0 := by
  rw [isUnitDualVec_def, TrivSqZeroExt.ext_iff, fst_dualVecNorm, snd_dualVecNorm,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, by rwa [h1, div_one] at h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h1, ?_⟩⟩
  · intro h0; rw [h0, norm_zero] at h1; norm_num at h1
  · rw [h1, h2, zero_div]

/-- Inner-product characterization of unit dual vectors: `‖a‖ = 1` and `dualInner A A = 1`. -/
theorem isUnitDualVec_iff_dualInner {A : DualVec} :
    IsUnitDualVec A ↔ ‖dualVecFst A‖ = 1 ∧ dualInner A A = 1 := by
  rw [isUnitDualVec_iff, TrivSqZeroExt.ext_iff, fst_dualInner, snd_dualInner,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, real_inner_self_eq_norm_sq,
    real_inner_comm (dualVecFst A)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h1, one_pow], by linarith⟩,
    fun ⟨h1, _, h3⟩ ↦ ⟨h1, by linarith⟩⟩

/-- Every unit dual vector satisfies `A ⬝ᵥ A = 1`. -/
theorem dotProduct_self_of_isUnitDualVec {A : DualVec} (hA : IsUnitDualVec A) : A ⬝ᵥ A = 1 :=
  (isUnitDualVec_iff_dualInner.mp hA).2

/-- Canonical isomorphism `UnitDualSphere ≃ TangentSphere2` (`A = a + ε a* ↦ (a, a*)`). -/
def unitDualSphereEquivTangentSphere : UnitDualSphere ≃ TangentSphere2 where
  toFun A := ⟨(dualVecFst A.1, dualVecSnd A.1), isUnitDualVec_iff.mp A.2⟩
  invFun p := ⟨mkDualVec p.1.1 p.1.2, isUnitDualVec_iff.mpr (by simp)⟩
  left_inv A := Subtype.ext (mkDualVec_dualVecFst_dualVecSnd A.1)
  right_inv p := Subtype.ext (Prod.ext (dualVecFst_mkDualVec _ _) (dualVecSnd_mkDualVec _ _))

@[simp, grind =] theorem unitDualSphereEquivTangentSphere_fst (A : UnitDualSphere) :
    (unitDualSphereEquivTangentSphere A).1.1 = dualVecFst A.1 := by rfl
@[simp, grind =] theorem unitDualSphereEquivTangentSphere_snd (A : UnitDualSphere) :
    (unitDualSphereEquivTangentSphere A).1.2 = dualVecSnd A.1 := by rfl
@[simp, grind =] theorem unitDualSphereEquivTangentSphere_symm_val (p : TangentSphere2) :
    (unitDualSphereEquivTangentSphere.symm p : DualVec) = mkDualVec p.1.1 p.1.2 := by rfl

/-- Identification of `UnitDualSphere` with `TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1)`. -/
def unitDualSphereEquivIntrinsic :
    UnitDualSphere ≃ TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1) :=
  unitDualSphereEquivTangentSphere.trans intrinsicTangentSphereEquiv.symm

@[simp, grind =] theorem unitDualSphereEquivIntrinsic_proj (A : UnitDualSphere) :
    ((unitDualSphereEquivIntrinsic A).proj : ℝ³) = dualVecFst A.1 := by rfl
@[simp, grind =] theorem unitDualSphereEquivIntrinsic_symm_val
    (z : TangentBundle (𝓡 2) (Metric.sphere (0 : ℝ³) 1)) :
    (unitDualSphereEquivIntrinsic.symm z : DualVec) =
      mkDualVec (z.proj : ℝ³) (TauCeti.sphereTangentEquiv (n := 2) z.proj z.2 : ℝ³) := by rfl

/-! #### General commutative-ring E. Study engine and Euclidean `OrientedLine3` -/

/-- Oriented line in `R³ = Fin 3 → R` over a commutative ring `R` with direction in `S`. -/
@[ext]
structure OrientedLineOver (R : Type*) [CommRing R] (S : Set (Fin 3 → R)) where
  /-- Point set of the line in `Fin 3 → R`. -/
  carrier : Set (Fin 3 → R)
  /-- Admissible direction vector of the oriented line. -/
  dir : Fin 3 → R
  /-- Membership of `dir` in `S`. -/
  dir_mem : dir ∈ S
  /-- Existence of a base point parametrizing `carrier` as `{ p + u • dir | u : R }`. -/
  exists_point : ∃ p : Fin 3 → R, carrier = {q | ∃ u : R, q = p + u • dir}

section OrientedLineOverAPI
variable {R : Type*} [CommRing R] {S : Set (Fin 3 → R)}

/-- Every `OrientedLineOver` has a nonempty carrier. -/
theorem OrientedLineOver.carrier_nonempty (L : OrientedLineOver R S) : L.carrier.Nonempty := by
  obtain ⟨p, hp⟩ := L.exists_point; exact ⟨p, hp ▸ ⟨0, by simp⟩⟩

/-- Re-centering `L.carrier` around any point `p ∈ L.carrier`. -/
theorem OrientedLineOver.carrier_eq_of_mem (L : OrientedLineOver R S) {p : Fin 3 → R}
    (hp : p ∈ L.carrier) : L.carrier = {q | ∃ u : R, q = p + u • L.dir} := by
  obtain ⟨p₀, hp₀⟩ := L.exists_point
  rw [hp₀] at hp ⊢; obtain ⟨u₀, rfl⟩ := hp; ext q; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v - u₀, by rw [hv, sub_smul]; abel⟩,
    fun ⟨u, hu⟩ ↦ ⟨u₀ + u, by rw [hu, add_smul, add_assoc]⟩⟩

/-- Independence of the Plücker moment `p ⨯₃ L.dir` from the choice of `p ∈ L.carrier`. -/
theorem OrientedLineOver.cross_dir_eq_of_mem (L : OrientedLineOver R S)
    {p₁ p₂ : Fin 3 → R} (hp₁ : p₁ ∈ L.carrier) (hp₂ : p₂ ∈ L.carrier) :
    p₁ ⨯₃ L.dir = p₂ ⨯₃ L.dir := by
  rw [L.carrier_eq_of_mem hp₁] at hp₂; obtain ⟨u, rfl⟩ := hp₂
  rw [LinearMap.map_add₂, LinearMap.map_smul₂, cross_self, smul_zero, add_zero]

/-- Canonical moment vector `p ⨯₃ L.dir` of `L : OrientedLineOver R S`. -/
def OrientedLineOver.moment (L : OrientedLineOver R S) : Fin 3 → R :=
  L.exists_point.choose ⨯₃ L.dir

/-- Evaluating `L.moment` using any point `p ∈ L.carrier` gives `p ⨯₃ L.dir`. -/
theorem OrientedLineOver.moment_eq_cross (L : OrientedLineOver R S) {p : Fin 3 → R}
    (hp : p ∈ L.carrier) : L.moment = p ⨯₃ L.dir :=
  L.cross_dir_eq_of_mem ((Set.ext_iff.mp L.exists_point.choose_spec _).mpr ⟨0, by simp⟩) hp

/-- Orthogonality `L.dir ⬝ᵥ L.moment = 0` over any commutative ring. -/
@[simp, grind =] theorem OrientedLineOver.dir_dot_moment (L : OrientedLineOver R S) :
    L.dir ⬝ᵥ L.moment = 0 := by
  obtain ⟨p, hp⟩ := L.carrier_nonempty; rw [L.moment_eq_cross hp, dot_cross_self]

/-- **Ring-polymorphic E. Study correspondence.**
Whenever `∀ a ∈ S, a ⬝ᵥ a = 1`, oriented lines over `R` with direction in `S` correspond
bijectively to `{ (a, a*) | a ∈ S ∧ a ⬝ᵥ a* = 0 }` via `L ↦ (L.dir, p ⨯₃ L.dir)` and
`(a, a*) ↦ { a ⨯₃ a* + u • a | u : R }`. -/
def orientedLineOverEquiv (hS : ∀ a ∈ S, a ⬝ᵥ a = 1) :
    OrientedLineOver R S ≃
      {p : (Fin 3 → R) × (Fin 3 → R) | p.1 ∈ S ∧ p.1 ⬝ᵥ p.2 = 0} where
  toFun L := ⟨(L.dir, L.moment), ⟨L.dir_mem, L.dir_dot_moment⟩⟩
  invFun q :=
    { carrier := {x | ∃ u : R, x = q.1.1 ⨯₃ q.1.2 + u • q.1.1}
      dir := q.1.1, dir_mem := q.2.1, exists_point := ⟨q.1.1 ⨯₃ q.1.2, rfl⟩ }
  left_inv L := by
    obtain ⟨p, hp⟩ := L.carrier_nonempty
    ext1
    · dsimp only; symm; refine L.carrier_eq_of_mem ?_
      rw [L.moment_eq_cross hp, cross_cross_eq_smul_sub_smul', hS L.dir L.dir_mem, one_smul,
        L.carrier_eq_of_mem hp]
      exact ⟨-(p ⬝ᵥ L.dir), by rw [neg_smul, sub_eq_add_neg]⟩
    · rfl
  right_inv q := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · dsimp only
      let L₀ : OrientedLineOver R S :=
        { carrier := {x | ∃ u : R, x = q.1.1 ⨯₃ q.1.2 + u • q.1.1}
          dir := q.1.1, dir_mem := q.2.1, exists_point := ⟨q.1.1 ⨯₃ q.1.2, rfl⟩ }
      have hmem : q.1.1 ⨯₃ q.1.2 ∈ L₀.carrier := ⟨0, by simp⟩
      rw [L₀.moment_eq_cross hmem]
      change (q.1.1 ⨯₃ q.1.2) ⨯₃ q.1.1 = q.1.2
      rw [cross_cross_eq_smul_sub_smul, hS q.1.1 q.2.1, dotProduct_comm q.1.2 q.1.1, q.2.2,
        one_smul, zero_smul, sub_zero]

@[simp, grind =] theorem orientedLineOverEquiv_fst (hS : ∀ a ∈ S, a ⬝ᵥ a = 1)
    (L : OrientedLineOver R S) : (orientedLineOverEquiv hS L).1.1 = L.dir := by rfl
@[simp, grind =] theorem orientedLineOverEquiv_snd (hS : ∀ a ∈ S, a ⬝ᵥ a = 1)
    (L : OrientedLineOver R S) : (orientedLineOverEquiv hS L).1.2 = L.moment := by rfl
@[simp, grind =] theorem orientedLineOverEquiv_symm_dir (hS : ∀ a ∈ S, a ⬝ᵥ a = 1)
    (q : {p : (Fin 3 → R) × (Fin 3 → R) | p.1 ∈ S ∧ p.1 ⬝ᵥ p.2 = 0}) :
    ((orientedLineOverEquiv hS).symm q).dir = q.1.1 := by rfl
@[simp, grind =] theorem orientedLineOverEquiv_symm_carrier (hS : ∀ a ∈ S, a ⬝ᵥ a = 1)
    (q : {p : (Fin 3 → R) × (Fin 3 → R) | p.1 ∈ S ∧ p.1 ⬝ᵥ p.2 = 0}) :
    ((orientedLineOverEquiv hS).symm q).carrier =
      {x | ∃ u : R, x = q.1.1 ⨯₃ q.1.2 + u • q.1.1} := by rfl
end OrientedLineOverAPI

/-- Oriented Euclidean line in `ℝ³ = EuclideanSpace ℝ (Fin 3)`: a `1`-dimensional affine line
together with a chosen unit direction vector `dir`. -/
@[ext]
structure OrientedLine3 where
  /-- Underlying point set of the line in `ℝ³`. -/
  carrier : Set ℝ³
  /-- Unit direction vector specifying the orientation of the line. -/
  dir : ℝ³
  /-- Unit-norm condition `‖dir‖ = 1`. -/
  norm_dir : ‖dir‖ = 1
  /-- Existence of a point `p ∈ ℝ³` parametrizing `carrier` as `{ p + t • dir | t : ℝ }`. -/
  exists_point : ∃ p : ℝ³, carrier = {q | ∃ t : ℝ, q = p + t • dir}

/-- Nonemptiness of every `OrientedLine3`. -/
theorem OrientedLine3.carrier_nonempty (L : OrientedLine3) : L.carrier.Nonempty := by
  obtain ⟨p, hp⟩ := L.exists_point; exact ⟨p, hp ▸ ⟨0, by simp⟩⟩

/-- Re-centering `L.carrier` around any point `p ∈ L.carrier`. -/
theorem OrientedLine3.carrier_eq_of_mem (L : OrientedLine3) {p : ℝ³} (hp : p ∈ L.carrier) :
    L.carrier = {q : ℝ³ | ∃ t : ℝ, q = p + t • L.dir} := by
  obtain ⟨p₀, hp₀⟩ := L.exists_point
  rw [hp₀] at hp ⊢; obtain ⟨t₀, rfl⟩ := hp; ext q; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s - t₀, by rw [hs, sub_smul]; abel⟩,
    fun ⟨t, ht⟩ ↦ ⟨t₀ + t, by rw [ht, add_smul, add_assoc]⟩⟩

/-- Identification of `L.carrier` with `(AffineSubspace.mk' p (ℝ ∙ L.dir) : Set ℝ³)`. -/
theorem OrientedLine3.carrier_eq_coe_affineSubspace_of_mem (L : OrientedLine3) {p : ℝ³}
    (hp : p ∈ L.carrier) : L.carrier = (AffineSubspace.mk' p (ℝ ∙ L.dir) : Set ℝ³) := by
  rw [L.carrier_eq_of_mem hp]; ext q
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_sub_cancel_left]⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]; abel⟩⟩

/-- Bundled `1`-dimensional `AffineSubspace ℝ ℝ³` underlying `L : OrientedLine3`. -/
def OrientedLine3.toAffineSubspace (L : OrientedLine3) : AffineSubspace ℝ ℝ³ :=
  AffineSubspace.mk' L.exists_point.choose (ℝ ∙ L.dir)

@[simp, grind =] theorem OrientedLine3.coe_toAffineSubspace (L : OrientedLine3) :
    (L.toAffineSubspace : Set ℝ³) = L.carrier :=
  (L.carrier_eq_coe_affineSubspace_of_mem
    ((Set.ext_iff.mp L.exists_point.choose_spec _).mpr ⟨0, by simp⟩)).symm

/-- The direction submodule of `L.toAffineSubspace` has `finrank` `1`. -/
theorem OrientedLine3.finrank_direction_toAffineSubspace (L : OrientedLine3) :
    Module.finrank ℝ L.toAffineSubspace.direction = 1 := by
  rw [OrientedLine3.toAffineSubspace, AffineSubspace.direction_mk']
  have hne : L.dir ≠ 0 := by
    intro h0; have hn := L.norm_dir; rw [h0, norm_zero] at hn; norm_num at hn
  exact finrank_span_singleton hne

/-- Equivalence between `OrientedLine3` and `OrientedLineOver ℝ { a | a ⬝ᵥ a = 1 }`. -/
def orientedLine3EquivOver :
    OrientedLine3 ≃ OrientedLineOver ℝ {a : Fin 3 → ℝ | a ⬝ᵥ a = 1} where
  toFun L :=
    { carrier := ofLp '' L.carrier, dir := ofLp L.dir
      dir_mem := by
        change ofLp L.dir ⬝ᵥ ofLp L.dir = 1
        rw [← inner_euc3_eq_dotProduct, real_inner_self_eq_norm_sq, L.norm_dir, one_pow]
      exists_point := by
        obtain ⟨p, hp⟩ := L.exists_point; refine ⟨ofLp p, ?_⟩; ext q
        simp only [hp, Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨r, ⟨t, hr⟩, hqr⟩ ↦ ⟨t, by rw [← hqr, hr]; rfl⟩,
          fun ⟨t, hq⟩ ↦ ⟨p + t • L.dir, ⟨t, rfl⟩, hq.symm⟩⟩ }
  invFun L :=
    { carrier := toLp 2 '' L.carrier, dir := toLp 2 L.dir
      norm_dir := by
        have hsq : ‖(toLp 2 L.dir : ℝ³)‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, inner_euc3_eq_dotProduct]; exact L.dir_mem
        nlinarith [norm_nonneg (toLp 2 L.dir : ℝ³)]
      exists_point := by
        obtain ⟨p, hp⟩ := L.exists_point; refine ⟨toLp 2 p, ?_⟩; ext q
        simp only [hp, Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨r, ⟨t, hr⟩, hqr⟩ ↦ ⟨t, by rw [← hqr, hr]; rfl⟩,
          fun ⟨t, hq⟩ ↦ ⟨p + t • L.dir, ⟨t, rfl⟩, by rw [hq]; rfl⟩⟩ }
  left_inv L := by ext1 <;> [ext q; rfl]; simp
  right_inv L := by ext1 <;> [ext q; rfl]; simp

/-- Moment vector `p × L.dir ∈ ℝ³` of `L : OrientedLine3`, independent of `p ∈ L.carrier`. -/
def OrientedLine3.moment (L : OrientedLine3) : ℝ³ := toLp 2 (orientedLine3EquivOver L).moment

/-- Evaluating `L.moment` using any point `p ∈ L.carrier` gives `p.cross L.dir`. -/
theorem OrientedLine3.moment_eq_cross (L : OrientedLine3) {p : ℝ³} (hp : p ∈ L.carrier) :
    L.moment = p.cross L.dir := by
  have hp' : ofLp p ∈ (orientedLine3EquivOver L).carrier := ⟨p, hp, rfl⟩
  rw [OrientedLine3.moment, (orientedLine3EquivOver L).moment_eq_cross hp']; rfl

/-- **E. Study Map (`OrientedLine3 ≃ UnitDualSphere`).**
Oriented lines in `ℝ³` correspond bijectively to points of the unit dual sphere `𝕊²_𝔻`:
`L ↦ L.dir + ε (p × L.dir)` (for any `p ∈ L.carrier`), with inverse sending `A = a + ε a*` to the
oriented line through `a × a*` in direction `a`. -/
def studyMapEquiv : OrientedLine3 ≃ UnitDualSphere :=
  (orientedLine3EquivOver.trans (orientedLineOverEquiv fun _ ha ↦ ha)).trans
    { toFun := fun q ↦
        ⟨mkDualVec (toLp 2 q.1.1) (toLp 2 q.1.2), by
          rw [mem_unitDualSphereSet_iff, isUnitDualVec_iff, dualVecFst_mkDualVec,
            dualVecSnd_mkDualVec, inner_euc3_eq_dotProduct]
          have hsq : ‖(toLp 2 q.1.1 : ℝ³)‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, inner_euc3_eq_dotProduct]; exact q.2.1
          exact ⟨by nlinarith [norm_nonneg (toLp 2 q.1.1 : ℝ³)], q.2.2⟩⟩
      invFun := fun A ↦
        ⟨(ofLp (dualVecFst A.1), ofLp (dualVecSnd A.1)), by
          obtain ⟨h1, h2⟩ := isUnitDualVec_iff.mp A.2
          refine ⟨?_, by rwa [← inner_euc3_eq_dotProduct]⟩
          change ofLp (dualVecFst A.1) ⬝ᵥ ofLp (dualVecFst A.1) = 1
          rw [← inner_euc3_eq_dotProduct, real_inner_self_eq_norm_sq, h1, one_pow]⟩
      left_inv := fun q ↦ by apply Subtype.ext; apply Prod.ext <;> simp
      right_inv := fun A ↦ by apply Subtype.ext; simp }

@[simp, grind =] theorem studyMapEquiv_val (L : OrientedLine3) :
    (studyMapEquiv L : DualVec) = mkDualVec L.dir L.moment := by rfl

/-- Explicit Plücker formula for the E. Study map using any point `p ∈ L.carrier`. -/
theorem studyMapEquiv_apply_of_mem (L : OrientedLine3) {p : ℝ³} (hp : p ∈ L.carrier) :
    (studyMapEquiv L : DualVec) = mkDualVec L.dir (p.cross L.dir) := by
  rw [studyMapEquiv_val, L.moment_eq_cross hp]

/-- Real part of `studyMapEquiv L` equals the line direction `L.dir`. -/
theorem dualVecFst_studyMapEquiv (L : OrientedLine3) : dualVecFst (studyMapEquiv L).1 = L.dir := by
  rw [studyMapEquiv_val L, dualVecFst_mkDualVec]
/-- Dual part of `studyMapEquiv L` equals the Plücker moment `L.moment`. -/
theorem dualVecSnd_studyMapEquiv (L : OrientedLine3) :
    dualVecSnd (studyMapEquiv L).1 = L.moment := by
  rw [studyMapEquiv_val L, dualVecSnd_mkDualVec]
@[simp, grind =] theorem studyMapEquiv_symm_dir (A : UnitDualSphere) :
    (studyMapEquiv.symm A).dir = dualVecFst A.1 := by rfl

/-- Explicit inverse formula for `studyMapEquiv`: base point `(dualVecFst A) × (dualVecSnd A)`. -/
@[simp, grind =] theorem studyMapEquiv_symm_carrier (A : UnitDualSphere) :
    (studyMapEquiv.symm A).carrier =
      {q : ℝ³ | ∃ t : ℝ, q = (dualVecFst A.1).cross (dualVecSnd A.1) + t • dualVecFst A.1} := by
  change toLp 2 ''
      {x : Fin 3 → ℝ |
        ∃ u : ℝ, x = ofLp (dualVecFst A.1) ⨯₃ ofLp (dualVecSnd A.1) + u • ofLp (dualVecFst A.1)} = _
  ext q; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨r, ⟨t, hr⟩, hqr⟩ ↦ ⟨t, by rw [← hqr, hr]; rfl⟩,
    fun ⟨t, hq⟩ ↦ ⟨ofLp (dualVecFst A.1) ⨯₃ ofLp (dualVecSnd A.1) + t • ofLp (dualVecFst A.1),
      ⟨t, rfl⟩, by rw [hq]; rfl⟩⟩

/-- `(dualVecFst A) × (dualVecSnd A)` lies on `studyMapEquiv.symm A` orthogonal to its direction. -/
theorem cross_mem_studyMapEquiv_symm (A : UnitDualSphere) :
    (dualVecFst A.1).cross (dualVecSnd A.1) ∈ (studyMapEquiv.symm A).carrier ∧
      ⟪(studyMapEquiv.symm A).dir, (dualVecFst A.1).cross (dualVecSnd A.1)⟫ = 0 := by
  rw [studyMapEquiv_symm_carrier, studyMapEquiv_symm_dir]
  exact ⟨⟨0, by simp⟩, EuclideanSpace.inner_self_cross _ _⟩

/-! ### 3. Hyper-dual numbers `HyperDualReal`, vectors `HyperDualVec`, norm, and spheres -/

/-- Hyper-dual numbers `D₂ = (ℝ[ε])[ε]` realized as `DualNumber DualReal`. -/
abbrev HyperDualReal : Type := DualNumber DualReal
/-- Hyper-dual `3`-vectors `𝔻₂ = Fin 3 → HyperDualReal`. -/
abbrev HyperDualVec : Type := Fin 3 → HyperDualReal

/-- Constructs `A₂ = A + ε* A* : HyperDualVec` from two dual vectors `A, A* : DualVec`. -/
def mkHyperDualVec (A AStar : DualVec) : HyperDualVec := fun i ↦ ⟨A i, AStar i⟩
/-- Definitional unfolding of `mkHyperDualVec`. -/
theorem mkHyperDualVec_def (A AStar : DualVec) :
    mkHyperDualVec A AStar = fun i ↦ ⟨A i, AStar i⟩ := by rfl
@[simp, grind =] theorem mkHyperDualVec_apply (A AStar : DualVec) (i : Fin 3) :
    mkHyperDualVec A AStar i = ⟨A i, AStar i⟩ := by rfl

/-- Non-`ε*` dual-vector component `A : DualVec` of `A₂ = A + ε* A* : HyperDualVec`. -/
def hyperDualVecFst (A₂ : HyperDualVec) : DualVec := fun i ↦ (A₂ i).fst
/-- Definitional unfolding of `hyperDualVecFst`. -/
theorem hyperDualVecFst_def (A₂ : HyperDualVec) :
    hyperDualVecFst A₂ = fun i ↦ (A₂ i).fst := by rfl
@[simp, grind =] theorem hyperDualVecFst_apply (A₂ : HyperDualVec) (i : Fin 3) :
    hyperDualVecFst A₂ i = (A₂ i).fst := by rfl

/-- `ε*` dual-vector component `A* : DualVec` of `A₂ = A + ε* A* : HyperDualVec`. -/
def hyperDualVecSnd (A₂ : HyperDualVec) : DualVec := fun i ↦ (A₂ i).snd
/-- Definitional unfolding of `hyperDualVecSnd`. -/
theorem hyperDualVecSnd_def (A₂ : HyperDualVec) :
    hyperDualVecSnd A₂ = fun i ↦ (A₂ i).snd := by rfl
@[simp, grind =] theorem hyperDualVecSnd_apply (A₂ : HyperDualVec) (i : Fin 3) :
    hyperDualVecSnd A₂ i = (A₂ i).snd := by rfl

@[simp, grind =] theorem hyperDualVecFst_mkHyperDualVec (A AStar : DualVec) :
    hyperDualVecFst (mkHyperDualVec A AStar) = A := by rfl
@[simp, grind =] theorem hyperDualVecSnd_mkHyperDualVec (A AStar : DualVec) :
    hyperDualVecSnd (mkHyperDualVec A AStar) = AStar := by rfl
@[simp, grind =] theorem mkHyperDualVec_hyperDualVecFst_hyperDualVecSnd (A₂ : HyperDualVec) :
    mkHyperDualVec (hyperDualVecFst A₂) (hyperDualVecSnd A₂) = A₂ := by
  funext i; exact TrivSqZeroExt.ext rfl rfl

/-- Extensionality of `HyperDualVec` via its two `DualVec` components. -/
@[ext] theorem hyperDualVec_ext {A₂ B₂ : HyperDualVec}
    (h1 : hyperDualVecFst A₂ = hyperDualVecFst B₂)
    (h2 : hyperDualVecSnd A₂ = hyperDualVecSnd B₂) : A₂ = B₂ := by
  funext i; exact TrivSqZeroExt.ext (congrFun h1 i) (congrFun h2 i)

@[simp, grind =] theorem hyperDualVecFst_zero : hyperDualVecFst 0 = 0 := by rfl
@[simp, grind =] theorem hyperDualVecSnd_zero : hyperDualVecSnd 0 = 0 := by rfl
@[simp, grind =] theorem mkHyperDualVec_zero_zero : mkHyperDualVec 0 0 = 0 := by ext <;> rfl
@[simp, grind =] theorem hyperDualVecFst_add (A₂ B₂ : HyperDualVec) :
    hyperDualVecFst (A₂ + B₂) = hyperDualVecFst A₂ + hyperDualVecFst B₂ := by rfl
@[simp, grind =] theorem hyperDualVecSnd_add (A₂ B₂ : HyperDualVec) :
    hyperDualVecSnd (A₂ + B₂) = hyperDualVecSnd A₂ + hyperDualVecSnd B₂ := by rfl
@[simp, grind =] theorem mkHyperDualVec_add (A₁ A₁Star A₂ A₂Star : DualVec) :
    mkHyperDualVec A₁ A₁Star + mkHyperDualVec A₂ A₂Star =
      mkHyperDualVec (A₁ + A₂) (A₁Star + A₂Star) := by rfl
@[simp, grind =] theorem hyperDualVecFst_neg (A₂ : HyperDualVec) :
    hyperDualVecFst (-A₂) = -hyperDualVecFst A₂ := by rfl
@[simp, grind =] theorem hyperDualVecSnd_neg (A₂ : HyperDualVec) :
    hyperDualVecSnd (-A₂) = -hyperDualVecSnd A₂ := by rfl
@[simp, grind =] theorem hyperDualVecFst_sub (A₂ B₂ : HyperDualVec) :
    hyperDualVecFst (A₂ - B₂) = hyperDualVecFst A₂ - hyperDualVecFst B₂ := by rfl
@[simp, grind =] theorem hyperDualVecSnd_sub (A₂ B₂ : HyperDualVec) :
    hyperDualVecSnd (A₂ - B₂) = hyperDualVecSnd A₂ - hyperDualVecSnd B₂ := by rfl
@[simp, grind =] theorem hyperDualVecFst_smul_real (c : ℝ) (A₂ : HyperDualVec) :
    hyperDualVecFst (c • A₂) = c • hyperDualVecFst A₂ := by rfl
@[simp, grind =] theorem hyperDualVecSnd_smul_real (c : ℝ) (A₂ : HyperDualVec) :
    hyperDualVecSnd (c • A₂) = c • hyperDualVecSnd A₂ := by rfl
@[simp, grind =] theorem hyperDualVecFst_smul (W : HyperDualReal) (A₂ : HyperDualVec) :
    hyperDualVecFst (W • A₂) = W.fst • hyperDualVecFst A₂ := by
  funext i; simp [Pi.smul_apply, smul_eq_mul]
@[simp, grind =] theorem hyperDualVecSnd_smul (W : HyperDualReal) (A₂ : HyperDualVec) :
    hyperDualVecSnd (W • A₂) = W.fst • hyperDualVecSnd A₂ + W.snd • hyperDualVecFst A₂ := by
  funext i; simp [Pi.smul_apply, smul_eq_mul]

/-- `ℝ`-linear equivalence `HyperDualVec ≃ₗ[ℝ] DualVec × DualVec`. -/
def hyperDualVecEquivDualPair : HyperDualVec ≃ₗ[ℝ] DualVec × DualVec where
  toFun A₂ := (hyperDualVecFst A₂, hyperDualVecSnd A₂)
  invFun p := mkHyperDualVec p.1 p.2
  left_inv := mkHyperDualVec_hyperDualVecFst_hyperDualVecSnd
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] theorem hyperDualVecEquivDualPair_apply (A₂ : HyperDualVec) :
    hyperDualVecEquivDualPair A₂ = (hyperDualVecFst A₂, hyperDualVecSnd A₂) := by rfl
@[simp, grind =] theorem hyperDualVecEquivDualPair_symm_apply (p : DualVec × DualVec) :
    hyperDualVecEquivDualPair.symm p = mkHyperDualVec p.1 p.2 := by rfl

/-- Continuous `ℝ`-linear equivalence `HyperDualVec ≃L[ℝ] DualVec × DualVec`. -/
def hyperDualVecCLEDualPair : HyperDualVec ≃L[ℝ] DualVec × DualVec :=
  { hyperDualVecEquivDualPair with
    continuous_toFun :=
      Continuous.prodMk
        (continuous_pi fun i ↦ TrivSqZeroExt.continuous_fst.comp (continuous_apply i))
        (continuous_pi fun i ↦ TrivSqZeroExt.continuous_snd.comp (continuous_apply i))
    continuous_invFun := by
      change Continuous fun p : DualVec × DualVec ↦ mkHyperDualVec p.1 p.2
      have heq : (fun p : DualVec × DualVec ↦ mkHyperDualVec p.1 p.2) =
          fun p i ↦ (TrivSqZeroExt.inl (p.1 i) : HyperDualReal) + TrivSqZeroExt.inr (p.2 i) := by
        funext p i; exact TrivSqZeroExt.ext (by simp) (by simp)
      rw [heq]
      exact continuous_pi fun i ↦
        (TrivSqZeroExt.continuous_inl.comp ((continuous_apply i).comp _root_.continuous_fst)).add
          (TrivSqZeroExt.continuous_inr.comp ((continuous_apply i).comp _root_.continuous_snd)) }

private def hyperDualVecFstCLM : HyperDualVec →L[ℝ] DualVec :=
  (ContinuousLinearMap.fst ℝ DualVec DualVec).comp hyperDualVecCLEDualPair.toContinuousLinearMap
private def hyperDualVecSndCLM : HyperDualVec →L[ℝ] DualVec :=
  (ContinuousLinearMap.snd ℝ DualVec DualVec).comp hyperDualVecCLEDualPair.toContinuousLinearMap

/-- Derivative of `mkHyperDualVec (A s) (AStar s)` from derivatives of its `DualVec` components. -/
theorem hasDerivAt_mkHyperDualVec {A AStar : ℝ → DualVec} {A' AStar' : DualVec} {t : ℝ}
    (hA : HasDerivAt A A' t) (hAStar : HasDerivAt AStar AStar' t) :
    HasDerivAt (fun s ↦ mkHyperDualVec (A s) (AStar s)) (mkHyperDualVec A' AStar') t :=
  hyperDualVecCLEDualPair.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hA.prodMk hAStar)
/-- Commuting `deriv` with `hyperDualVecFst` at a differentiable point. -/
@[simp] theorem deriv_hyperDualVecFst {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    deriv (fun s ↦ hyperDualVecFst (Γ₂ s)) t = hyperDualVecFst (deriv Γ₂ t) :=
  (hyperDualVecFstCLM.hasFDerivAt.comp_hasDerivAt t hΓ₂.hasDerivAt).deriv
/-- Commuting `deriv` with `hyperDualVecSnd` at a differentiable point. -/
@[simp] theorem deriv_hyperDualVecSnd {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    deriv (fun s ↦ hyperDualVecSnd (Γ₂ s)) t = hyperDualVecSnd (deriv Γ₂ t) :=
  (hyperDualVecSndCLM.hasFDerivAt.comp_hasDerivAt t hΓ₂.hasDerivAt).deriv

/-- Constructs `A₂ = a₀ + ε a₁ + ε* a₂ + ε ε* a₃ : HyperDualVec` from four vectors in `ℝ³`. -/
def mkHyperDualVec4 (a₀ a₁ a₂ a₃ : ℝ³) : HyperDualVec :=
  mkHyperDualVec (mkDualVec a₀ a₁) (mkDualVec a₂ a₃)
/-- Definitional unfolding of `mkHyperDualVec4`. -/
theorem mkHyperDualVec4_def (a₀ a₁ a₂ a₃ : ℝ³) :
    mkHyperDualVec4 a₀ a₁ a₂ a₃ = mkHyperDualVec (mkDualVec a₀ a₁) (mkDualVec a₂ a₃) := by rfl

/-- Real (`1`) vector component `a₀ ∈ ℝ³` of `A₂ = a₀ + ε a₁ + ε* a₂ + ε ε* a₃`. -/
def hdVec0 (A₂ : HyperDualVec) : ℝ³ := dualVecFst (hyperDualVecFst A₂)
/-- `ε` vector component `a₁ ∈ ℝ³` of `A₂ = a₀ + ε a₁ + ε* a₂ + ε ε* a₃`. -/
def hdVec1 (A₂ : HyperDualVec) : ℝ³ := dualVecSnd (hyperDualVecFst A₂)
/-- `ε*` vector component `a₂ ∈ ℝ³` of `A₂ = a₀ + ε a₁ + ε* a₂ + ε ε* a₃`. -/
def hdVec2 (A₂ : HyperDualVec) : ℝ³ := dualVecFst (hyperDualVecSnd A₂)
/-- `ε ε*` vector component `a₃ ∈ ℝ³` of `A₂ = a₀ + ε a₁ + ε* a₂ + ε ε* a₃`. -/
def hdVec3 (A₂ : HyperDualVec) : ℝ³ := dualVecSnd (hyperDualVecSnd A₂)
theorem hdVec0_def (A₂ : HyperDualVec) : hdVec0 A₂ = dualVecFst (hyperDualVecFst A₂) := by rfl
theorem hdVec1_def (A₂ : HyperDualVec) : hdVec1 A₂ = dualVecSnd (hyperDualVecFst A₂) := by rfl
theorem hdVec2_def (A₂ : HyperDualVec) : hdVec2 A₂ = dualVecFst (hyperDualVecSnd A₂) := by rfl
theorem hdVec3_def (A₂ : HyperDualVec) : hdVec3 A₂ = dualVecSnd (hyperDualVecSnd A₂) := by rfl

@[simp, grind =] theorem hdVec0_mkHyperDualVec (A AStar : DualVec) :
    hdVec0 (mkHyperDualVec A AStar) = dualVecFst A := by rfl
@[simp, grind =] theorem hdVec1_mkHyperDualVec (A AStar : DualVec) :
    hdVec1 (mkHyperDualVec A AStar) = dualVecSnd A := by rfl
@[simp, grind =] theorem hdVec2_mkHyperDualVec (A AStar : DualVec) :
    hdVec2 (mkHyperDualVec A AStar) = dualVecFst AStar := by rfl
@[simp, grind =] theorem hdVec3_mkHyperDualVec (A AStar : DualVec) :
    hdVec3 (mkHyperDualVec A AStar) = dualVecSnd AStar := by rfl
@[simp, grind =] theorem hdVec0_mkHyperDualVec4 (a₀ a₁ a₂ a₃ : ℝ³) :
    hdVec0 (mkHyperDualVec4 a₀ a₁ a₂ a₃) = a₀ := by simp [mkHyperDualVec4_def]
@[simp, grind =] theorem hdVec1_mkHyperDualVec4 (a₀ a₁ a₂ a₃ : ℝ³) :
    hdVec1 (mkHyperDualVec4 a₀ a₁ a₂ a₃) = a₁ := by simp [mkHyperDualVec4_def]
@[simp, grind =] theorem hdVec2_mkHyperDualVec4 (a₀ a₁ a₂ a₃ : ℝ³) :
    hdVec2 (mkHyperDualVec4 a₀ a₁ a₂ a₃) = a₂ := by simp [mkHyperDualVec4_def]
@[simp, grind =] theorem hdVec3_mkHyperDualVec4 (a₀ a₁ a₂ a₃ : ℝ³) :
    hdVec3 (mkHyperDualVec4 a₀ a₁ a₂ a₃) = a₃ := by simp [mkHyperDualVec4_def]
@[simp, grind =] theorem mkHyperDualVec4_hdVec (A₂ : HyperDualVec) :
    mkHyperDualVec4 (hdVec0 A₂) (hdVec1 A₂) (hdVec2 A₂) (hdVec3 A₂) = A₂ := by
  simp [mkHyperDualVec4_def, hdVec0_def, hdVec1_def, hdVec2_def, hdVec3_def]

/-- Four-component extensionality for `HyperDualVec`. -/
theorem hyperDualVec_ext4 {A₂ B₂ : HyperDualVec}
    (h0 : hdVec0 A₂ = hdVec0 B₂) (h1 : hdVec1 A₂ = hdVec1 B₂)
    (h2 : hdVec2 A₂ = hdVec2 B₂) (h3 : hdVec3 A₂ = hdVec3 B₂) : A₂ = B₂ :=
  hyperDualVec_ext (dualVec_ext h0 h1) (dualVec_ext h2 h3)

@[simp] theorem deriv_hdVec0 {Γ₂ : ℝ → HyperDualVec} {t : ℝ} (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    deriv (fun s ↦ hdVec0 (Γ₂ s)) t = hdVec0 (deriv Γ₂ t) := by
  have h1 : DifferentiableAt ℝ (fun s ↦ hyperDualVecFst (Γ₂ s)) t :=
    (hyperDualVecFstCLM.hasFDerivAt.comp_hasDerivAt t hΓ₂.hasDerivAt).differentiableAt
  change deriv (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s))) t = _
  rw [deriv_dualVecFst h1, deriv_hyperDualVecFst hΓ₂, hdVec0_def]
@[simp] theorem deriv_hdVec1 {Γ₂ : ℝ → HyperDualVec} {t : ℝ} (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    deriv (fun s ↦ hdVec1 (Γ₂ s)) t = hdVec1 (deriv Γ₂ t) := by
  have h1 : DifferentiableAt ℝ (fun s ↦ hyperDualVecFst (Γ₂ s)) t :=
    (hyperDualVecFstCLM.hasFDerivAt.comp_hasDerivAt t hΓ₂.hasDerivAt).differentiableAt
  change deriv (fun s ↦ dualVecSnd (hyperDualVecFst (Γ₂ s))) t = _
  rw [deriv_dualVecSnd h1, deriv_hyperDualVecFst hΓ₂, hdVec1_def]
@[simp] theorem deriv_hdVec2 {Γ₂ : ℝ → HyperDualVec} {t : ℝ} (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    deriv (fun s ↦ hdVec2 (Γ₂ s)) t = hdVec2 (deriv Γ₂ t) := by
  have h2 : DifferentiableAt ℝ (fun s ↦ hyperDualVecSnd (Γ₂ s)) t :=
    (hyperDualVecSndCLM.hasFDerivAt.comp_hasDerivAt t hΓ₂.hasDerivAt).differentiableAt
  change deriv (fun s ↦ dualVecFst (hyperDualVecSnd (Γ₂ s))) t = _
  rw [deriv_dualVecFst h2, deriv_hyperDualVecSnd hΓ₂, hdVec2_def]
@[simp] theorem deriv_hdVec3 {Γ₂ : ℝ → HyperDualVec} {t : ℝ} (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    deriv (fun s ↦ hdVec3 (Γ₂ s)) t = hdVec3 (deriv Γ₂ t) := by
  have h2 : DifferentiableAt ℝ (fun s ↦ hyperDualVecSnd (Γ₂ s)) t :=
    (hyperDualVecSndCLM.hasFDerivAt.comp_hasDerivAt t hΓ₂.hasDerivAt).differentiableAt
  change deriv (fun s ↦ dualVecSnd (hyperDualVecSnd (Γ₂ s))) t = _
  rw [deriv_dualVecSnd h2, deriv_hyperDualVecSnd hΓ₂, hdVec3_def]

/-- Hyper-dual inner product `⟨A₂, B₂⟩₂ = A₂ ⬝ᵥ B₂ : HyperDualReal`. -/
def hyperDualInner (A₂ B₂ : HyperDualVec) : HyperDualReal := A₂ ⬝ᵥ B₂
/-- Definitional unfolding of `hyperDualInner`. -/
theorem hyperDualInner_def (A₂ B₂ : HyperDualVec) : hyperDualInner A₂ B₂ = A₂ ⬝ᵥ B₂ := by rfl
/-- Symmetry of `hyperDualInner`. -/
theorem hyperDualInner_comm (A₂ B₂ : HyperDualVec) :
    hyperDualInner A₂ B₂ = hyperDualInner B₂ A₂ := dotProduct_comm A₂ B₂

/-- Non-`ε*` `DualReal` part of `hyperDualInner A₂ B₂` equals `dualInner A B`. -/
@[simp, grind =] theorem fst_hyperDualInner (A₂ B₂ : HyperDualVec) :
    (hyperDualInner A₂ B₂).fst = dualInner (hyperDualVecFst A₂) (hyperDualVecFst B₂) := by
  rw [hyperDualInner_def, dualInner_def, dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_three]; simp

/-- `ε*` `DualReal` part of `hyperDualInner A₂ B₂` equals `⟨A, B*⟩ + ⟨A*, B⟩`. -/
@[simp, grind =] theorem snd_hyperDualInner (A₂ B₂ : HyperDualVec) :
    (hyperDualInner A₂ B₂).snd =
      dualInner (hyperDualVecFst A₂) (hyperDualVecSnd B₂) +
        dualInner (hyperDualVecSnd A₂) (hyperDualVecFst B₂) := by
  rw [hyperDualInner_def, dualInner_def, dualInner_def, dotProduct, dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, hyperDualVecFst_apply,
    hyperDualVecSnd_apply]; ring

/-- Full `4`-component `ℝ³` inner-product expansion of `hyperDualInner A₂ B₂`. -/
theorem hyperDualInner_eq_four_components (A₂ B₂ : HyperDualVec) :
    hyperDualInner A₂ B₂ =
      (⟨(⟨⟪hdVec0 A₂, hdVec0 B₂⟫, ⟪hdVec0 A₂, hdVec1 B₂⟫ + ⟪hdVec1 A₂, hdVec0 B₂⟫⟩ : DualReal),
        (⟨⟪hdVec0 A₂, hdVec2 B₂⟫ + ⟪hdVec2 A₂, hdVec0 B₂⟫,
          ⟪hdVec0 A₂, hdVec3 B₂⟫ + ⟪hdVec1 A₂, hdVec2 B₂⟫ +
            ⟪hdVec2 A₂, hdVec1 B₂⟫ + ⟪hdVec3 A₂, hdVec0 B₂⟫⟩ : DualReal)⟩ : HyperDualReal) := by
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_)
  · change (hyperDualInner A₂ B₂).fst.fst = ⟪hdVec0 A₂, hdVec0 B₂⟫; simp [hdVec0_def]
  · change (hyperDualInner A₂ B₂).fst.snd = ⟪hdVec0 A₂, hdVec1 B₂⟫ + ⟪hdVec1 A₂, hdVec0 B₂⟫
    simp only [fst_hyperDualInner, snd_dualInner, hdVec0_def, hdVec1_def]; ring
  · change (hyperDualInner A₂ B₂).snd.fst = ⟪hdVec0 A₂, hdVec2 B₂⟫ + ⟪hdVec2 A₂, hdVec0 B₂⟫
    simp [hdVec0_def, hdVec2_def]
  · change (hyperDualInner A₂ B₂).snd.snd = ⟪hdVec0 A₂, hdVec3 B₂⟫ + ⟪hdVec1 A₂, hdVec2 B₂⟫ +
        ⟪hdVec2 A₂, hdVec1 B₂⟫ + ⟪hdVec3 A₂, hdVec0 B₂⟫
    simp only [snd_hyperDualInner, TrivSqZeroExt.snd_add, snd_dualInner, hdVec0_def, hdVec1_def,
      hdVec2_def, hdVec3_def]; ring

/-- Non-`ε*` `DualVec` component of the hyper-dual cross product `A₂ ⨯₃ B₂`. -/
@[simp, grind =] theorem hyperDualVecFst_cross (A₂ B₂ : HyperDualVec) :
    hyperDualVecFst (A₂ ⨯₃ B₂) = hyperDualVecFst A₂ ⨯₃ hyperDualVecFst B₂ := by
  funext i; fin_cases i <;> simp [cross_apply]

/-- `ε*` `DualVec` component of the hyper-dual cross product `A₂ ⨯₃ B₂`. -/
@[simp, grind =] theorem hyperDualVecSnd_cross (A₂ B₂ : HyperDualVec) :
    hyperDualVecSnd (A₂ ⨯₃ B₂) =
      hyperDualVecFst A₂ ⨯₃ hyperDualVecSnd B₂ + hyperDualVecSnd A₂ ⨯₃ hyperDualVecFst B₂ := by
  funext i; fin_cases i <;> simp [cross_apply] <;> ring

@[simp, grind =] theorem hdVec0_cross (A₂ B₂ : HyperDualVec) :
    hdVec0 (A₂ ⨯₃ B₂) = (hdVec0 A₂).cross (hdVec0 B₂) := by simp [hdVec0_def]
@[simp, grind =] theorem hdVec1_cross (A₂ B₂ : HyperDualVec) :
    hdVec1 (A₂ ⨯₃ B₂) = (hdVec0 A₂).cross (hdVec1 B₂) + (hdVec1 A₂).cross (hdVec0 B₂) := by
  simp [hdVec1_def, hdVec0_def]
@[simp, grind =] theorem hdVec2_cross (A₂ B₂ : HyperDualVec) :
    hdVec2 (A₂ ⨯₃ B₂) = (hdVec0 A₂).cross (hdVec2 B₂) + (hdVec2 A₂).cross (hdVec0 B₂) := by
  simp [hdVec2_def, hdVec0_def]

/-- `ε ε*` `ℝ³` component of the hyper-dual cross product `A₂ ⨯₃ B₂`. -/
@[simp, grind =] theorem hdVec3_cross (A₂ B₂ : HyperDualVec) :
    hdVec3 (A₂ ⨯₃ B₂) =
      (hdVec0 A₂).cross (hdVec3 B₂) + (hdVec1 A₂).cross (hdVec2 B₂) +
        (hdVec2 A₂).cross (hdVec1 B₂) + (hdVec3 A₂).cross (hdVec0 B₂) := by
  simp only [hdVec3_def, hyperDualVecSnd_cross, dualVecSnd_add, dualVecSnd_cross, ← hdVec0_def,
    ← hdVec1_def, ← hdVec2_def]; abel

/-- Full `4`-component `ℝ³` cross-product expansion of `A₂ ⨯₃ B₂`. -/
theorem hyperDualCross_eq_mkHyperDualVec4 (A₂ B₂ : HyperDualVec) :
    A₂ ⨯₃ B₂ =
      mkHyperDualVec4 ((hdVec0 A₂).cross (hdVec0 B₂))
        ((hdVec0 A₂).cross (hdVec1 B₂) + (hdVec1 A₂).cross (hdVec0 B₂))
        ((hdVec0 A₂).cross (hdVec2 B₂) + (hdVec2 A₂).cross (hdVec0 B₂))
        ((hdVec0 A₂).cross (hdVec3 B₂) + (hdVec1 A₂).cross (hdVec2 B₂) +
          (hdVec2 A₂).cross (hdVec1 B₂) + (hdVec3 A₂).cross (hdVec0 B₂)) := by
  rw [← hdVec0_cross, ← hdVec1_cross, ← hdVec2_cross, ← hdVec3_cross, mkHyperDualVec4_hdVec]

/-- Explicit multiplicative inverse `z⁻¹ = a⁻¹ - ε (b / a²)` for units `z = a + ε b : DualReal`
with `a ≠ 0` (totalized via `0⁻¹ = 0` at `a = 0`). -/
def dualRealInv (z : DualReal) : DualReal := ⟨z.fst⁻¹, -z.snd / (z.fst ^ 2)⟩
/-- Definitional unfolding of `dualRealInv`. -/
theorem dualRealInv_def (z : DualReal) : dualRealInv z = ⟨z.fst⁻¹, -z.snd / (z.fst ^ 2)⟩ := by rfl
@[simp, grind =] theorem fst_dualRealInv (z : DualReal) : (dualRealInv z).fst = z.fst⁻¹ := by rfl
@[simp, grind =] theorem snd_dualRealInv (z : DualReal) :
    (dualRealInv z).snd = -z.snd / (z.fst ^ 2) := by rfl
@[simp, grind =] theorem dualRealInv_one : dualRealInv 1 = 1 := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Right-inverse identity `z * dualRealInv z = 1` whenever `z.fst ≠ 0`. -/
theorem mul_dualRealInv {z : DualReal} (hz : z.fst ≠ 0) : z * dualRealInv z = 1 := by
  refine TrivSqZeroExt.ext (mul_inv_cancel₀ hz) ?_
  simp only [DualNumber.snd_mul, fst_dualRealInv, snd_dualRealInv, TrivSqZeroExt.snd_one]
  field_simp [hz]; ring
/-- Left-inverse identity `dualRealInv z * z = 1` whenever `z.fst ≠ 0`. -/
theorem dualRealInv_mul {z : DualReal} (hz : z.fst ≠ 0) : dualRealInv z * z = 1 := by
  rw [mul_comm, mul_dualRealInv hz]

/-- Hyper-dual norm `|A₂| = |A| + ε* (⟨A, A*⟩ / |A|)` of `A₂ = A + ε* A* : HyperDualVec`
(defined as a square root of `hyperDualInner A₂ A₂` when `hdVec0 A₂ ≠ 0`). -/
def hyperDualVecNorm (A₂ : HyperDualVec) : HyperDualReal :=
  ⟨dualVecNorm (hyperDualVecFst A₂),
   dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) *
     dualRealInv (dualVecNorm (hyperDualVecFst A₂))⟩
/-- Definitional unfolding of `hyperDualVecNorm`. -/
theorem hyperDualVecNorm_def (A₂ : HyperDualVec) :
    hyperDualVecNorm A₂ =
      ⟨dualVecNorm (hyperDualVecFst A₂),
       dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) *
         dualRealInv (dualVecNorm (hyperDualVecFst A₂))⟩ := by rfl
@[simp, grind =] theorem fst_hyperDualVecNorm (A₂ : HyperDualVec) :
    (hyperDualVecNorm A₂).fst = dualVecNorm (hyperDualVecFst A₂) := by rfl
@[simp, grind =] theorem snd_hyperDualVecNorm (A₂ : HyperDualVec) :
    (hyperDualVecNorm A₂).snd =
      dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) *
        dualRealInv (dualVecNorm (hyperDualVecFst A₂)) := by rfl

/-- When `hdVec0 A₂ ≠ 0`, `(hyperDualVecNorm A₂) ^ 2 = hyperDualInner A₂ A₂`. -/
theorem sq_hyperDualVecNorm {A₂ : HyperDualVec} (h : hdVec0 A₂ ≠ 0) :
    hyperDualVecNorm A₂ ^ 2 = hyperDualInner A₂ A₂ := by
  have hnorm : (dualVecNorm (hyperDualVecFst A₂)).fst ≠ 0 := by
    rw [fst_dualVecNorm, ← hdVec0_def]; exact norm_ne_zero_iff.mpr h
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [sq, TrivSqZeroExt.fst_mul, fst_hyperDualVecNorm, fst_hyperDualInner]
    rw [← sq, sq_dualVecNorm h]
  · simp only [sq, DualNumber.snd_mul, fst_hyperDualVecNorm, snd_hyperDualVecNorm,
      snd_hyperDualInner]
    calc
      dualVecNorm (hyperDualVecFst A₂) *
          (dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) *
            dualRealInv (dualVecNorm (hyperDualVecFst A₂))) +
        dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) *
          dualRealInv (dualVecNorm (hyperDualVecFst A₂)) * dualVecNorm (hyperDualVecFst A₂)
        = (dualVecNorm (hyperDualVecFst A₂) * dualRealInv (dualVecNorm (hyperDualVecFst A₂))) *
            (dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) +
              dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂)) := by ring
      _ = dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) +
            dualInner (hyperDualVecSnd A₂) (hyperDualVecFst A₂) := by
          rw [mul_dualRealInv hnorm, one_mul,
            dualInner_comm (hyperDualVecSnd A₂) (hyperDualVecFst A₂)]

/-- Uniqueness of `hyperDualVecNorm A₂` among hyper-dual numbers `w` with `0 ≤ w.fst.fst` and
`w ^ 2 = hyperDualInner A₂ A₂` when `hdVec0 A₂ ≠ 0`. -/
theorem eq_hyperDualVecNorm_of_sq_eq {A₂ : HyperDualVec} (h : hdVec0 A₂ ≠ 0)
    {w : HyperDualReal} (hw0 : 0 ≤ w.fst.fst) (hw : w ^ 2 = hyperDualInner A₂ A₂) :
    w = hyperDualVecNorm A₂ := by
  have hfst_sq : w.fst ^ 2 = dualInner (hyperDualVecFst A₂) (hyperDualVecFst A₂) := by
    simpa [sq] using congrArg TrivSqZeroExt.fst hw
  have hfst : w.fst = dualVecNorm (hyperDualVecFst A₂) := eq_dualVecNorm_of_sq_eq h hw0 hfst_sq
  have hnorm : (dualVecNorm (hyperDualVecFst A₂)).fst ≠ 0 := by
    rw [fst_dualVecNorm, ← hdVec0_def]; exact norm_ne_zero_iff.mpr h
  have hsnd_eq : w.fst * w.snd + w.snd * w.fst =
      dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) +
        dualInner (hyperDualVecSnd A₂) (hyperDualVecFst A₂) := by
    simpa [sq] using congrArg TrivSqZeroExt.snd hw
  rw [hfst, dualInner_comm (hyperDualVecSnd A₂)] at hsnd_eq
  have htwo_eq : (2 : DualReal) * (dualVecNorm (hyperDualVecFst A₂) * w.snd) =
      (2 : DualReal) * dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) := by
    linear_combination hsnd_eq
  have htwo_fst : (2 : DualReal).fst ≠ 0 := by change (2 : ℝ) ≠ 0; norm_num
  have hmul : dualVecNorm (hyperDualVecFst A₂) * w.snd =
      dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) := by
    calc
      dualVecNorm (hyperDualVecFst A₂) * w.snd
        = (dualRealInv 2 * 2) * (dualVecNorm (hyperDualVecFst A₂) * w.snd) := by
            rw [dualRealInv_mul htwo_fst, one_mul]
      _ = dualRealInv 2 * ((2 : DualReal) * (dualVecNorm (hyperDualVecFst A₂) * w.snd)) := by ring
      _ = dualRealInv 2 * ((2 : DualReal) *
            dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂)) := by rw [htwo_eq]
      _ = (dualRealInv 2 * 2) * dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) := by ring
      _ = dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) := by
            rw [dualRealInv_mul htwo_fst, one_mul]
  refine TrivSqZeroExt.ext hfst ?_
  rw [snd_hyperDualVecNorm, ← hmul]
  calc
    w.snd = (dualVecNorm (hyperDualVecFst A₂) *
        dualRealInv (dualVecNorm (hyperDualVecFst A₂))) * w.snd := by
      rw [mul_dualRealInv hnorm, one_mul]
    _ = (dualVecNorm (hyperDualVecFst A₂) * w.snd) *
        dualRealInv (dualVecNorm (hyperDualVecFst A₂)) := by ring

/-- Sharp `ε ε*` coordinate formula for `hyperDualVecNorm A₂`: the `‖hdVec0 A₂‖ ^ 3` numerator is
the product `⟪a₀, a₁⟫ * ⟪a₀, a₂⟫`. -/
theorem hyperDualVecNorm_snd_snd (A₂ : HyperDualVec) :
    (hyperDualVecNorm A₂).snd.snd =
      ⟪hdVec0 A₂, hdVec3 A₂⟫ / ‖hdVec0 A₂‖ + ⟪hdVec1 A₂, hdVec2 A₂⟫ / ‖hdVec0 A₂‖ -
        (⟪hdVec0 A₂, hdVec1 A₂⟫ * ⟪hdVec0 A₂, hdVec2 A₂⟫) / ‖hdVec0 A₂‖ ^ 3 := by
  simp only [snd_hyperDualVecNorm, DualNumber.snd_mul, fst_dualInner, snd_dualInner,
    fst_dualRealInv, snd_dualRealInv, fst_dualVecNorm, snd_dualVecNorm, ← hdVec0_def,
    ← hdVec1_def, ← hdVec2_def, ← hdVec3_def, div_eq_mul_inv]; ring

/-- Sharp `4`-component expansion of `hyperDualVecNorm A₂`. -/
theorem hyperDualVecNorm_eq_four_components (A₂ : HyperDualVec) :
    hyperDualVecNorm A₂ =
      (⟨(⟨‖hdVec0 A₂‖, ⟪hdVec0 A₂, hdVec1 A₂⟫ / ‖hdVec0 A₂‖⟩ : DualReal),
        (⟨⟪hdVec0 A₂, hdVec2 A₂⟫ / ‖hdVec0 A₂‖,
          ⟪hdVec0 A₂, hdVec3 A₂⟫ / ‖hdVec0 A₂‖ + ⟪hdVec1 A₂, hdVec2 A₂⟫ / ‖hdVec0 A₂‖ -
            (⟪hdVec0 A₂, hdVec1 A₂⟫ * ⟪hdVec0 A₂, hdVec2 A₂⟫) / ‖hdVec0 A₂‖ ^ 3⟩ : DualReal)⟩ :
        HyperDualReal) := by
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext ?_ ?_)
  · change (hyperDualVecNorm A₂).snd.fst = ⟪hdVec0 A₂, hdVec2 A₂⟫ / ‖hdVec0 A₂‖
    simp [← hdVec0_def, ← hdVec2_def, div_eq_mul_inv]
  · exact hyperDualVecNorm_snd_snd A₂

/-- Printed `ε ε*` component expression from the source display, containing the additive typo
`⟪a₀, a₁⟫ + ⟪a₀, a₂⟫` in the numerator of the `‖a₀‖ ^ 3` fraction. -/
def printedHyperDualVecNormSndSnd (A₂ : HyperDualVec) : ℝ :=
  ⟪hdVec0 A₂, hdVec3 A₂⟫ / ‖hdVec0 A₂‖ + ⟪hdVec1 A₂, hdVec2 A₂⟫ / ‖hdVec0 A₂‖ -
    (⟪hdVec0 A₂, hdVec1 A₂⟫ + ⟪hdVec0 A₂, hdVec2 A₂⟫) / ‖hdVec0 A₂‖ ^ 3
/-- Hyper-dual number assembled with `printedHyperDualVecNormSndSnd` in the `ε ε*` slot. -/
def printedHyperDualVecNorm (A₂ : HyperDualVec) : HyperDualReal :=
  ⟨(⟨‖hdVec0 A₂‖, ⟪hdVec0 A₂, hdVec1 A₂⟫ / ‖hdVec0 A₂‖⟩ : DualReal),
   (⟨⟪hdVec0 A₂, hdVec2 A₂⟫ / ‖hdVec0 A₂‖, printedHyperDualVecNormSndSnd A₂⟩ : DualReal)⟩

private lemma inner_single_euc3 (i j : Fin 3) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : ℝ³), EuclideanSpace.single j 1⟫ =
      if i = j then 1 else 0 := by
  rw [inner_euc3_eq_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

/-- **Counterexample to the printed `ε ε*` term in the hyper-dual norm formula.**
There exists `A₂ : HyperDualVec` satisfying `hdVec0 A₂ ≠ 0` (`‖hdVec0 A₂‖ = 1`) for which
`printedHyperDualVecNormSndSnd A₂ ≠ (hyperDualVecNorm A₂).snd.snd` and
`printedHyperDualVecNorm A₂ ^ 2 ≠ hyperDualInner A₂ A₂`. -/
theorem erratum_eq_2_4_printed_norm_counterexample :
    ∃ A₂ : HyperDualVec,
      hdVec0 A₂ ≠ 0 ∧
      printedHyperDualVecNormSndSnd A₂ ≠ (hyperDualVecNorm A₂).snd.snd ∧
      printedHyperDualVecNorm A₂ ^ 2 ≠ hyperDualInner A₂ A₂ := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1
  let e₁ : ℝ³ := EuclideanSpace.single 1 1
  let A₂ : HyperDualVec := mkHyperDualVec4 e₀ e₀ e₁ 0
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have h01 : ⟪e₀, e₁⟫ = 0 := by simpa [e₀, e₁] using inner_single_euc3 0 1
  have h10 : ⟪e₁, e₀⟫ = 0 := by simpa [e₀, e₁] using inner_single_euc3 1 0
  have hprt : printedHyperDualVecNormSndSnd A₂ = -1 := by
    simp [printedHyperDualVecNormSndSnd, A₂, he₀_norm, h01]
  have htrue : (hyperDualVecNorm A₂).snd.snd = 0 := by
    rw [hyperDualVecNorm_snd_snd]; simp [A₂, he₀_norm, h01]
  refine ⟨A₂, by simpa [A₂] using he₀_ne, by rw [hprt, htrue]; norm_num, ?_⟩
  intro hsq
  have hsnd2 := congrArg (fun w : HyperDualReal ↦ w.snd.snd) hsq
  have hlhs : (printedHyperDualVecNorm A₂ ^ 2).snd.snd = -2 := by
    rw [sq, DualNumber.snd_mul, TrivSqZeroExt.snd_add, DualNumber.snd_mul, DualNumber.snd_mul]
    have hf0 : (printedHyperDualVecNorm A₂).fst.fst = 1 := by
      change ‖hdVec0 A₂‖ = 1; simp [A₂, he₀_norm]
    have hf1 : (printedHyperDualVecNorm A₂).fst.snd = 1 := by
      change ⟪hdVec0 A₂, hdVec1 A₂⟫ / ‖hdVec0 A₂‖ = 1; simp [A₂, he₀_norm]
    have hs0 : (printedHyperDualVecNorm A₂).snd.fst = 0 := by
      change ⟪hdVec0 A₂, hdVec2 A₂⟫ / ‖hdVec0 A₂‖ = 0; simp [A₂, he₀_norm, h01]
    have hs1 : (printedHyperDualVecNorm A₂).snd.snd = -1 := hprt
    rw [hf0, hf1, hs0, hs1]; norm_num
  have hrhs : (hyperDualInner A₂ A₂).snd.snd = 0 := by
    rw [hyperDualInner_eq_four_components]
    change ⟪hdVec0 A₂, hdVec3 A₂⟫ + ⟪hdVec1 A₂, hdVec2 A₂⟫ +
      ⟪hdVec2 A₂, hdVec1 A₂⟫ + ⟪hdVec3 A₂, hdVec0 A₂⟫ = 0
    simp [A₂, h01, h10]
  linarith

/-- Predicate stating that `A₂ : HyperDualVec` lies on the unit hyper-dual sphere
(`hdVec0 A₂ ≠ 0` and `hyperDualVecNorm A₂ = 1`). -/
def IsUnitHyperDualVec (A₂ : HyperDualVec) : Prop := hdVec0 A₂ ≠ 0 ∧ hyperDualVecNorm A₂ = 1
/-- Definitional unfolding of `IsUnitHyperDualVec`. -/
theorem isUnitHyperDualVec_def (A₂ : HyperDualVec) :
    IsUnitHyperDualVec A₂ ↔ hdVec0 A₂ ≠ 0 ∧ hyperDualVecNorm A₂ = 1 := by rfl

/-- Unit hyper-dual `2`-sphere `{ A₂ ∈ HyperDualVec | IsUnitHyperDualVec A₂ }`. -/
def unitHyperDualSphereSet : Set HyperDualVec := {A₂ | IsUnitHyperDualVec A₂}
/-- Definitional unfolding of `unitHyperDualSphereSet`. -/
theorem unitHyperDualSphereSet_def :
    unitHyperDualSphereSet = {A₂ : HyperDualVec | IsUnitHyperDualVec A₂} := by rfl
@[simp, grind =] theorem mem_unitHyperDualSphereSet_iff {A₂ : HyperDualVec} :
    A₂ ∈ unitHyperDualSphereSet ↔ IsUnitHyperDualVec A₂ := by rfl
/-- Type alias `𝕊²_{𝔻₂}` for the unit hyper-dual sphere. -/
abbrev UnitHyperDualSphere : Type := unitHyperDualSphereSet

/-- Dual-pair characterization of `IsUnitHyperDualVec`: `IsUnitDualVec A` and `⟨A, A*⟩ = 0`. -/
theorem isUnitHyperDualVec_iff_dualPair {A₂ : HyperDualVec} :
    IsUnitHyperDualVec A₂ ↔
      IsUnitDualVec (hyperDualVecFst A₂) ∧
        dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) = 0 := by
  rw [isUnitHyperDualVec_def, isUnitDualVec_def, ← hdVec0_def, TrivSqZeroExt.ext_iff,
    fst_hyperDualVecNorm, snd_hyperDualVecNorm, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1⟩, by rwa [h1, dualRealInv_one, mul_one] at h2⟩,
    fun ⟨⟨h0, h1⟩, h2⟩ ↦ ⟨h0, h1, by rw [h2, zero_mul]⟩⟩

/-- Hyper-dual inner-product characterization: `‖a₀‖ = 1` and `hyperDualInner A₂ A₂ = 1`. -/
theorem isUnitHyperDualVec_iff_hyperDualInner {A₂ : HyperDualVec} :
    IsUnitHyperDualVec A₂ ↔ ‖hdVec0 A₂‖ = 1 ∧ hyperDualInner A₂ A₂ = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hnorm, hinner⟩ ↦ ?_⟩
  · have hnorm : ‖hdVec0 A₂‖ = 1 :=
      (isUnitDualVec_iff.mp (isUnitHyperDualVec_iff_dualPair.mp h).1).1
    have hsq := sq_hyperDualVecNorm h.1; rw [h.2, one_pow] at hsq; exact ⟨hnorm, hsq.symm⟩
  · have h0 : hdVec0 A₂ ≠ 0 := by intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm
    exact ⟨h0, (eq_hyperDualVecNorm_of_sq_eq h0 (by simp) (by rw [one_pow, hinner])).symm⟩

/-- Four-component `ℝ³` characterization of `IsUnitHyperDualVec`:
`‖a₀‖ = 1`, `⟪a₀, a₁⟫ = 0`, `⟪a₀, a₂⟫ = 0`, and `⟪a₀, a₃⟫ = -⟪a₁, a₂⟫`. -/
theorem isUnitHyperDualVec_iff_four_components {A₂ : HyperDualVec} :
    IsUnitHyperDualVec A₂ ↔
      ‖hdVec0 A₂‖ = 1 ∧ ⟪hdVec0 A₂, hdVec1 A₂⟫ = 0 ∧ ⟪hdVec0 A₂, hdVec2 A₂⟫ = 0 ∧
        ⟪hdVec0 A₂, hdVec3 A₂⟫ = -⟪hdVec1 A₂, hdVec2 A₂⟫ := by
  rw [isUnitHyperDualVec_iff_dualPair, isUnitDualVec_iff, TrivSqZeroExt.ext_iff, fst_dualInner,
    snd_dualInner, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, ← hdVec0_def, ← hdVec1_def,
    ← hdVec2_def, ← hdVec3_def]
  exact ⟨fun ⟨⟨h0, h1⟩, h2, h3⟩ ↦ ⟨h0, h1, h2, by linarith⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨h0, h1⟩, h2, by linarith⟩⟩

/-- Predicate stating that `A₂ = A + ε* A*` lies on the unit hyper-dual unit sphere `U𝕊²_{𝔻₂}`
(`IsUnitHyperDualVec A₂` and `IsUnitDualVec A*`). -/
def IsUnitHyperDualUnitVec (A₂ : HyperDualVec) : Prop :=
  IsUnitHyperDualVec A₂ ∧ IsUnitDualVec (hyperDualVecSnd A₂)
/-- Definitional unfolding of `IsUnitHyperDualUnitVec`. -/
theorem isUnitHyperDualUnitVec_def (A₂ : HyperDualVec) :
    IsUnitHyperDualUnitVec A₂ ↔
      IsUnitHyperDualVec A₂ ∧ IsUnitDualVec (hyperDualVecSnd A₂) := by rfl

/-- Unit hyper-dual unit `2`-sphere `{ A₂ ∈ HyperDualVec | IsUnitHyperDualUnitVec A₂ }`. -/
def unitHyperDualUnitSphereSet : Set HyperDualVec := {A₂ | IsUnitHyperDualUnitVec A₂}
/-- Definitional unfolding of `unitHyperDualUnitSphereSet`. -/
theorem unitHyperDualUnitSphereSet_def :
    unitHyperDualUnitSphereSet = {A₂ : HyperDualVec | IsUnitHyperDualUnitVec A₂} := by rfl
@[simp, grind =] theorem mem_unitHyperDualUnitSphereSet_iff {A₂ : HyperDualVec} :
    A₂ ∈ unitHyperDualUnitSphereSet ↔ IsUnitHyperDualUnitVec A₂ := by rfl
/-- Type alias `U𝕊²_{𝔻₂}` for the unit hyper-dual unit sphere. -/
abbrev UnitHyperDualUnitSphere : Type := unitHyperDualUnitSphereSet

/-- Dual-pair characterization of `IsUnitHyperDualUnitVec`: `|A| = |A*| = 1` and `⟨A, A*⟩ = 0`. -/
theorem isUnitHyperDualUnitVec_iff_dualPair {A₂ : HyperDualVec} :
    IsUnitHyperDualUnitVec A₂ ↔
      IsUnitDualVec (hyperDualVecFst A₂) ∧ IsUnitDualVec (hyperDualVecSnd A₂) ∧
        dualInner (hyperDualVecFst A₂) (hyperDualVecSnd A₂) = 0 := by
  rw [isUnitHyperDualUnitVec_def, isUnitHyperDualVec_iff_dualPair]; tauto

/-- Four-component `ℝ³` characterization of `IsUnitHyperDualUnitVec`:
`‖a₀‖ = 1`, `‖a₂‖ = 1`, `⟪a₀, a₁⟫ = 0`, `⟪a₀, a₂⟫ = 0`, `⟪a₂, a₃⟫ = 0`, and
`⟪a₀, a₃⟫ = -⟪a₁, a₂⟫`. -/
theorem isUnitHyperDualUnitVec_iff_four_components {A₂ : HyperDualVec} :
    IsUnitHyperDualUnitVec A₂ ↔
      ‖hdVec0 A₂‖ = 1 ∧ ‖hdVec2 A₂‖ = 1 ∧ ⟪hdVec0 A₂, hdVec1 A₂⟫ = 0 ∧
        ⟪hdVec0 A₂, hdVec2 A₂⟫ = 0 ∧ ⟪hdVec2 A₂, hdVec3 A₂⟫ = 0 ∧
        ⟪hdVec0 A₂, hdVec3 A₂⟫ = -⟪hdVec1 A₂, hdVec2 A₂⟫ := by
  rw [isUnitHyperDualUnitVec_def, isUnitHyperDualVec_iff_four_components, isUnitDualVec_iff,
    ← hdVec2_def, ← hdVec3_def]
  tauto

/-- Non-degenerate witness on `U𝕊²_{𝔻₂}` with all four `ℝ³` components nonzero and nonzero
off-diagonal coupling `⟪a₀, a₃⟫ = -⟪a₁, a₂⟫ = -1 ≠ 0`. -/
theorem exists_nondegenerate_unitHyperDualUnitVec :
    ∃ A₂ : HyperDualVec,
      IsUnitHyperDualUnitVec A₂ ∧
      hdVec1 A₂ ≠ 0 ∧ hdVec3 A₂ ≠ 0 ∧ ⟪hdVec0 A₂, hdVec3 A₂⟫ ≠ 0 := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1
  let e₁ : ℝ³ := EuclideanSpace.single 1 1
  let e₂ : ℝ³ := EuclideanSpace.single 2 1
  let A₂ : HyperDualVec := mkHyperDualVec4 e₀ (e₁ + e₂) e₁ (-e₀ + e₂)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have h00 : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have h11 : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
  have h01 : ⟪e₀, e₁⟫ = 0 := by simpa [e₀, e₁] using inner_single_euc3 0 1
  have h02 : ⟪e₀, e₂⟫ = 0 := by simpa [e₀, e₂] using inner_single_euc3 0 2
  have h10 : ⟪e₁, e₀⟫ = 0 := by simpa [e₁, e₀] using inner_single_euc3 1 0
  have h12 : ⟪e₁, e₂⟫ = 0 := by simpa [e₁, e₂] using inner_single_euc3 1 2
  have h21 : ⟪e₂, e₁⟫ = 0 := by simpa [e₂, e₁] using inner_single_euc3 2 1
  refine ⟨A₂, ?_, ?_, ?_, ?_⟩
  · rw [isUnitHyperDualUnitVec_iff_four_components]
    simp only [A₂, hdVec0_mkHyperDualVec4, hdVec1_mkHyperDualVec4, hdVec2_mkHyperDualVec4,
      hdVec3_mkHyperDualVec4, he₀, he₁, inner_add_right, inner_add_left, inner_neg_right, h00,
      h11, h01, h02, h10, h12, h21, true_and]
    norm_num
  · intro h; have hc := congrFun (congrArg ofLp h) 1; simp [A₂, e₁, e₂] at hc
  · intro h; have hc := congrFun (congrArg ofLp h) 2; simp [A₂, e₀, e₂] at hc
  · have h03 : ⟪hdVec0 A₂, hdVec3 A₂⟫ = -1 := by
      rw [hdVec0_mkHyperDualVec4, hdVec3_mkHyperDualVec4, inner_add_right, inner_neg_right, h00,
        h02]
      norm_num
    linarith

/-- Inhabitedness of `UnitHyperDualUnitSphere`. -/
scoped instance instNonemptyUnitHyperDualUnitSphere : Nonempty UnitHyperDualUnitSphere :=
  let ⟨A₂, hA₂, _⟩ := exists_nondegenerate_unitHyperDualUnitVec; ⟨⟨A₂, hA₂⟩⟩
/-- Inhabitedness of `UnitHyperDualSphere`. -/
scoped instance instNonemptyUnitHyperDualSphere : Nonempty UnitHyperDualSphere :=
  let ⟨A₂, hA₂, _⟩ := exists_nondegenerate_unitHyperDualUnitVec; ⟨⟨A₂, hA₂.1⟩⟩
/-- Inhabitedness of `UnitDualSphere`. -/
scoped instance instNonemptyUnitDualSphere : Nonempty UnitDualSphere :=
  let ⟨A₂, hA₂, _⟩ := exists_nondegenerate_unitHyperDualUnitVec; ⟨⟨hyperDualVecSnd A₂, hA₂.2⟩⟩

end Papers.arxiv_2412_01727
