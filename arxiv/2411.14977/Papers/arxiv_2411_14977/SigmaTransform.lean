module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14977.GoverningEquations
public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Diffeomorph

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Sigma-Coordinate Transformation, Metric Derivatives, and Pullback Operators

This module formalizes the vertical $\sigma$-coordinate transformation (Subsection 2.2,
`sn-article.tex`, lines 189–255) and the
two-stage $\sigma$-Laplacian (`Section 3.1`, lines 346–353) of Melander, Laskowski, Sherwin,
and Engsig-Karup (`arXiv:2411.14977v1`, 2024-11-22), connecting the $\sigma$-coordinate mapping
to `PaperLib.Analysis.CurvilinearCoordinate`. See `Papers/arxiv_2411_14977/AleEquivalence.lean`
for the dynamic-pressure $\sigma$-momentum equivalence, the Arbitrary Lagrangian–Eulerian (ALE)
formulation (`Subsection 2.3`, lines 256–304), and compiled-source discrepancy counterexamples.

## Main declarations (in `Papers.arxiv_2411_14977`)

- **Coordinate Map, Inverse, Bijection, and Jacobians**: `sigmaCoordMap`, `sigmaInvMap`,
  `sigmaInvMap_sigmaCoordMap`, `sigmaCoordMap_sigmaInvMap`, `bijOn_sigmaCoordMap`,
  `bijOn_sigmaCoordMap_unitHypercube`, `jacobianMatrix_sigmaCoordMap`,
  `jacobianDet_sigmaCoordMap_eq`, `jacobianDet_sigmaCoordMap_pos`,
  `jacobianMatrix_sigmaInvMap`, `jacobianDet_sigmaInvMap_eq`.
- **Exact Metric Derivatives and Vertical Reference Velocity**: `sigmaDerivT`, `sigmaDerivX`,
  `sigmaDerivXX`, `sigmaDerivZ`, `sigmaVelW`, `sigmaVelWRef`, `sigmaDerivT_eq_deriv`,
  `sigmaDerivX_eq_deriv`, `sigmaDerivX_eq_partialDeriv`, `sigmaDerivZ_eq_deriv`,
  `sigmaDerivZ_eq_partialDeriv`, `sigmaDerivXX_eq_deriv`, `sigmaDerivXX_eq_partialDeriv`,
  `sigmaVelW_freeSurface_eq_zero_iff`, `sigmaVelW_bathymetry_eq_zero_iff`.
- **Sigma-Transformed Operators and Pullback Identities**: `sigmaGrad`, `sigmaHatGrad`,
  `sigmaDiv`, `sigmaLaplacian`, `sigmaConvective`, `sigmaConvectiveRef`,
  `twoStageSigmaLaplacian`, `twoStageSigmaLaplacian_self`, `twoStageSigmaLaplacianLiteral`,
  `twoStageSigmaLaplacian_eq_sigmaDiv_sigmaGrad`,
  `dtScalar_sigma_pullback`, `dxScalar_sigma_pullback`, `dzScalar_sigma_pullback`,
  `physGrad_sigma_pullback`, `physDiv_sigma_pullback`, `physConvective_sigma_pullback`,
  `physLaplacian_sigma_pullback`.

## Source correspondence

- `sn-article.tex`, Subsection 2.2 (lines 189–255):
  - Eqs. (6)–(8) (lines 191–203): `sigmaCoordMap`, `sigmaInvMap`, `bijOn_sigmaCoordMap`.
  - Eq. (9) (lines 206–208): `dtScalar_sigma_pullback`, `dxScalar_sigma_pullback`,
    `dzScalar_sigma_pullback`.
  - Eq. (10) (line 212): `sigmaVelW`, `sigmaVelWRef`.
  - Eqs. (11a), (12a–c), (14) (lines 215–242): `sigmaDiv`, `sigmaGrad`, `sigmaLaplacian`,
    `sigmaHatGrad`.
  - Eq. (15) (lines 244–251): `sigmaDerivT`, `sigmaDerivX`,
    `sigmaDerivXX`, `sigmaDerivZ`.
  - Eq. (16) (lines 253–255): `deriv_waterDepth_freeSurface_eq`,
    `sigmaVelW_freeSurface_eq_zero_iff`, `sigmaVelW_bathymetry_eq_zero_iff`.
- `sn-article.tex`, Section 3.1, Eq. (32) (lines 346–353):
  - `twoStageSigmaLaplacian`, `twoStageSigmaLaplacian_self`, `twoStageSigmaLaplacianLiteral`,
    `twoStageSigmaLaplacian_eq_sigmaDiv_sigmaGrad` (see `AleEquivalence.lean` for the compiling
    discrepancy witness `erratum_eq32_mixedStageLaplacian_mismatch`).
-/

public section

namespace Papers.arxiv_2411_14977

open PaperLib

namespace Curvilinear

/-- Partial derivative $\partial_i f(x) = Df(x)(e_i)$ along the `i`-th coordinate axis. -/
@[expose] noncomputable def partialDeriv {D : ℕ} (i : Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

lemma partialDeriv_eq_fderiv {D : ℕ} (i : Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

lemma partialDeriv_congr_eventuallyEq {D : ℕ} {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (h : f =ᶠ[nhds x] g) (i : Fin D) :
    partialDeriv i f x = partialDeriv i g x := by
  simp only [partialDeriv_eq_fderiv, h.fderiv_eq]

lemma partialDeriv_const {D : ℕ} (i : Fin D) (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun _ ↦ c) x = 0 := by simp [partialDeriv_eq_fderiv]

lemma partialDeriv_coord {D : ℕ} (i j : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun w : EuclideanSpace ℝ (Fin D) ↦ w j) x = if j = i then 1 else 0 := by
  have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ w j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  rw [partialDeriv_eq_fderiv, hp.fderiv]
  simp [EuclideanSpace.single]

lemma partialDeriv_add {D : ℕ} {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin D) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  rw [partialDeriv_eq_fderiv, fderiv_fun_add hf hg]; rfl

lemma partialDeriv_sub {D : ℕ} {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin D) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  rw [partialDeriv_eq_fderiv, fderiv_fun_sub hf hg]; rfl

lemma partialDeriv_neg {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (i : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  rw [partialDeriv_eq_fderiv, fderiv_fun_neg]; rfl

lemma partialDeriv_mul {D : ℕ} {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin D) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  rw [partialDeriv_eq_fderiv, fderiv_fun_mul hf hg]
  simp only [partialDeriv_eq_fderiv]
  change f x * fderiv ℝ g x (EuclideanSpace.single i 1) +
    g x * fderiv ℝ f x (EuclideanSpace.single i 1) = _; ring

lemma partialDeriv_div {D : ℕ} {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) (i : Fin D) :
    partialDeriv i (fun y ↦ f y / g y) x =
      (partialDeriv i f x * g x - f x * partialDeriv i g x) / (g x) ^ 2 := by
  have hq : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
    rw [show (fun y ↦ f y / g y) = (fun y ↦ f y * (g y)⁻¹) from funext fun y ↦ div_eq_mul_inv _ _]
    exact hf.fun_mul ((differentiableAt_inv hg0).comp x hg)
  have heq : f =ᶠ[nhds x] fun y ↦ (f y / g y) * g y :=
    (hg.continuousAt.eventually_ne hg0).mono fun y hy ↦ (div_mul_cancel₀ (f y) hy).symm
  have h := partialDeriv_congr_eventuallyEq heq i
  rw [partialDeriv_mul hq hg i] at h
  rw [eq_div_iff (pow_ne_zero 2 hg0)]
  have h2 := congrArg (· * g x) h
  rw [add_mul, mul_assoc, ← sq, div_mul_eq_mul_div, div_mul_cancel₀ _ hg0] at h2
  linarith

lemma partialDeriv_comp {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hg : DifferentiableAt ℝ g (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin D) :
    partialDeriv i (fun w ↦ g (Φ w)) x =
      ∑ k : Fin D, partialDeriv k g (Φ x) * partialDeriv i (fun w ↦ Φ w k) x := by
  have h1 : fderiv ℝ (fun w ↦ g (Φ w)) x (EuclideanSpace.single i 1) =
      fderiv ℝ g (Φ x) (fderiv ℝ Φ x (EuclideanSpace.single i 1)) := by
    rw [show (fun w ↦ g (Φ w)) = g ∘ Φ from rfl, fderiv_comp x hg hΦ,
      ContinuousLinearMap.comp_apply]
  have hdecomp : fderiv ℝ Φ x (EuclideanSpace.single i 1) =
      ∑ k : Fin D,
        (fderiv ℝ Φ x (EuclideanSpace.single i 1) k) • EuclideanSpace.single k 1 := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  rw [partialDeriv_eq_fderiv, h1, hdecomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : partialDeriv i (fun w ↦ Φ w k) x =
      fderiv ℝ Φ x (EuclideanSpace.single i 1) k := by
    have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ w k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) (Φ x) := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    rw [partialDeriv_eq_fderiv,
      show (fun w ↦ Φ w k) = (fun w : EuclideanSpace ℝ (Fin D) ↦ w k) ∘ Φ from rfl,
      fderiv_comp x hp.differentiableAt hΦ, hp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_eq_fderiv, hk]

lemma differentiableAt_partialDeriv {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) (i : Fin D) :
    DifferentiableAt ℝ (partialDeriv i f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1))

lemma partialDeriv_comm {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin D) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hfd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x hfd
  have h2 := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x hfd
  rw [partialDeriv_eq_fderiv, partialDeriv_eq_fderiv,
    show partialDeriv j f = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
      fderiv ℝ f from rfl,
    show partialDeriv i f = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘
      fderiv ℝ f from rfl, h1.fderiv, h2.fderiv]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)

/-- Jacobian matrix $J_\Phi(x)_{ij} = \partial_j \Phi_i(x)$ of `Φ` at `x`. -/
noncomputable def jacobianMatrix {D : ℕ}
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ partialDeriv j (fun y ↦ Φ y i) x

lemma jacobianMatrix_apply {D : ℕ}
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    jacobianMatrix Φ x i j = partialDeriv j (fun y ↦ Φ y i) x := by rfl

/-- Jacobian determinant $\det J_\Phi(x)$ of `Φ` at `x`. -/
noncomputable def jacobianDet {D : ℕ}
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ := (jacobianMatrix Φ x).det

lemma jacobianDet_eq_det {D : ℕ}
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : jacobianDet Φ x = (jacobianMatrix Φ x).det := by rfl

end Curvilinear

/-! ### 1. Sigma-Coordinate Map, Inverse, Bijection, and Jacobians -/

section SigmaMap

/-- Forward vertical $\sigma$-coordinate transformation mapping physical `(x, z)` to reference
`(x*, σ) = (x, (z + h x) / d(t, x))` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def sigmaCoordMap (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toPhys2D (y 0) ((y 1 + h (y 0)) / waterDepth h η t (y 0))

lemma sigmaCoordMap_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    sigmaCoordMap h η t y = toPhys2D (y 0) ((y 1 + h (y 0)) / waterDepth h η t (y 0)) := by rfl

@[simp, grind =]
lemma sigmaCoordMap_apply_zero (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : sigmaCoordMap h η t y 0 = y 0 := by rfl

@[simp, grind =]
lemma sigmaCoordMap_apply_one (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    sigmaCoordMap h η t y 1 = (y 1 + h (y 0)) / waterDepth h η t (y 0) := by rfl

@[simp, grind =]
lemma sigmaCoordMap_toPhys2D (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x z : ℝ) :
    sigmaCoordMap h η t (toPhys2D x z) = toPhys2D x ((z + h x) / waterDepth h η t x) := by rfl

/-- Inverse $\sigma$-coordinate transformation mapping reference `(x*, σ)` to physical
`(x*, σ * d(t, x*) - h x*)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def sigmaInvMap (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toPhys2D (ξ 0) (ξ 1 * waterDepth h η t (ξ 0) - h (ξ 0))

lemma sigmaInvMap_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaInvMap h η t ξ = toPhys2D (ξ 0) (ξ 1 * waterDepth h η t (ξ 0) - h (ξ 0)) := by rfl

@[simp, grind =]
lemma sigmaInvMap_apply_zero (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : sigmaInvMap h η t ξ 0 = ξ 0 := by rfl

@[simp, grind =]
lemma sigmaInvMap_apply_one (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaInvMap h η t ξ 1 = ξ 1 * waterDepth h η t (ξ 0) - h (ξ 0) := by rfl

@[simp, grind =]
lemma sigmaInvMap_toPhys2D (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ : ℝ) :
    sigmaInvMap h η t (toPhys2D x σ) = toPhys2D x (σ * waterDepth h η t x - h x) := by rfl

@[grind =]
lemma sigmaInvMap_toPhys2D_zero (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    sigmaInvMap h η t (toPhys2D x 0) = toPhys2D x (-h x) := by
  simp [sigmaInvMap_toPhys2D]

@[grind =]
lemma sigmaInvMap_toPhys2D_one (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    sigmaInvMap h η t (toPhys2D x 1) = toPhys2D x (η t x) := by
  simp [sigmaInvMap_toPhys2D, waterDepth_def]

/-- Left-inverse identity `sigmaInvMap h η t (sigmaCoordMap h η t y) = y` when total depth is
nonzero at `y 0`. -/
theorem sigmaInvMap_sigmaCoordMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hd : waterDepth h η t (y 0) ≠ 0) :
    sigmaInvMap h η t (sigmaCoordMap h η t y) = y := by
  ext i
  fin_cases i
  · exact rfl
  · change ((y 1 + h (y 0)) / waterDepth h η t (y 0)) * waterDepth h η t (y 0) - h (y 0) = y 1
    rw [div_mul_cancel₀ _ hd]; ring

/-- Right-inverse identity `sigmaCoordMap h η t (sigmaInvMap h η t ξ) = ξ` when total depth is
nonzero at `ξ 0`. -/
theorem sigmaCoordMap_sigmaInvMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hd : waterDepth h η t (ξ 0) ≠ 0) :
    sigmaCoordMap h η t (sigmaInvMap h η t ξ) = ξ := by
  ext i
  fin_cases i
  · exact rfl
  · change (ξ 1 * waterDepth h η t (ξ 0) - h (ξ 0) + h (ξ 0)) / waterDepth h η t (ξ 0) = ξ 1
    have hnum : ξ 1 * waterDepth h η t (ξ 0) - h (ξ 0) + h (ξ 0) =
        ξ 1 * waterDepth h η t (ξ 0) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hd]

private lemma continuousAt_waterDepth_coord0 {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : ContinuousAt h (y 0))
    (hη : ContinuousAt (η t) (y 0)) :
    ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ waterDepth h η t (w 0)) y := by
  have h0 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt
  exact (hη.comp_of_eq h0 rfl).add (hh.comp_of_eq h0 rfl)

/-- Local left-inverse neighborhood identity for `sigmaCoordMap` and `sigmaInvMap`. -/
theorem eventuallyEq_sigmaInvMap_sigmaCoordMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : ContinuousAt h (y 0))
    (hη : ContinuousAt (η t) (y 0)) (hd : waterDepth h η t (y 0) ≠ 0) :
    ∀ᶠ w in nhds y, sigmaInvMap h η t (sigmaCoordMap h η t w) = w := by
  filter_upwards [(continuousAt_waterDepth_coord0 hh hη).eventually_ne hd] with w hw
  exact sigmaInvMap_sigmaCoordMap hw

/-- Local right-inverse neighborhood identity for `sigmaCoordMap` and `sigmaInvMap`. -/
theorem eventuallyEq_sigmaCoordMap_sigmaInvMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hh : ContinuousAt h (ξ 0))
    (hη : ContinuousAt (η t) (ξ 0)) (hd : waterDepth h η t (ξ 0) ≠ 0) :
    ∀ᶠ ζ in nhds ξ, sigmaCoordMap h η t (sigmaInvMap h η t ζ) = ζ := by
  filter_upwards [(continuousAt_waterDepth_coord0 hh hη).eventually_ne hd] with ζ hζ
  exact sigmaCoordMap_sigmaInvMap hζ

/-- The forward $\sigma$-transform `sigmaCoordMap h η t` maps `fluidDomain2D h η x₁ x₂ t`
bijectively onto `[x₁, x₂] × [0, 1]` when total water depth is strictly positive on `[x₁, x₂]`. -/
theorem bijOn_sigmaCoordMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ}
    (hdepth : ∀ x ∈ Set.Icc x₁ x₂, 0 < waterDepth h η t x) :
    Set.BijOn (sigmaCoordMap h η t) (fluidDomain2D h η x₁ x₂ t)
      {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Set.Icc x₁ x₂ ∧ ξ 1 ∈ Set.Icc 0 1} := by
  refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [mem_fluidDomain2D_iff] at hy
    have hd : 0 < waterDepth h η t (y 0) := hdepth (y 0) hy.1
    refine ⟨hy.1, ?_, ?_⟩
    · rw [sigmaCoordMap_apply_one]; exact div_nonneg (by linarith [hy.2.1]) hd.le
    · rw [sigmaCoordMap_apply_one, div_le_one hd, waterDepth_def]; linarith [hy.2.2]
  · rw [mem_fluidDomain2D_iff] at hy₁ hy₂
    have hd₁ : waterDepth h η t (y₁ 0) ≠ 0 := (hdepth (y₁ 0) hy₁.1).ne'
    have h0 : y₁ 0 = y₂ 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hd₂ : waterDepth h η t (y₂ 0) ≠ 0 := by rwa [← h0]
    calc y₁ = sigmaInvMap h η t (sigmaCoordMap h η t y₁) := (sigmaInvMap_sigmaCoordMap hd₁).symm
      _ = sigmaInvMap h η t (sigmaCoordMap h η t y₂) := congrArg (sigmaInvMap h η t) heq
      _ = y₂ := sigmaInvMap_sigmaCoordMap hd₂
  · refine ⟨sigmaInvMap h η t ξ, ?_, sigmaCoordMap_sigmaInvMap (hdepth (ξ 0) hξ.1).ne'⟩
    have hd : 0 < waterDepth h η t (ξ 0) := hdepth (ξ 0) hξ.1
    rw [mem_fluidDomain2D_iff, sigmaInvMap_apply_zero, sigmaInvMap_apply_one]
    refine ⟨hξ.1, by nlinarith [hξ.2.1, hd], ?_⟩
    have h1 : ξ 1 * waterDepth h η t (ξ 0) ≤ waterDepth h η t (ξ 0) :=
      mul_le_of_le_one_left hd.le hξ.2.2
    rw [waterDepth_def] at h1 ⊢; linarith

/-- Specialization of `bijOn_sigmaCoordMap` to `[0, 1]`: `sigmaCoordMap h η t` is a bijection
from `fluidDomain2D h η 0 1 t` onto `Curvilinear.unitHypercube 2`. -/
theorem bijOn_sigmaCoordMap_unitHypercube {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    (hdepth : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < waterDepth h η t x) :
    Set.BijOn (sigmaCoordMap h η t) (fluidDomain2D h η 0 1 t) (Curvilinear.unitHypercube 2) := by
  have hrect :
      {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Set.Icc 0 1 ∧ ξ 1 ∈ Set.Icc 0 1} =
        Curvilinear.unitHypercube 2 := by
    ext ξ; rw [Set.mem_ofPred_eq, Curvilinear.mem_unitHypercube]
    exact ⟨fun hξ i ↦ by fin_cases i <;> [exact hξ.1; exact hξ.2], fun hξ ↦ ⟨hξ 0, hξ 1⟩⟩
  rw [← hrect]; exact bijOn_sigmaCoordMap hdepth

/-- Inverse bijection `sigmaInvMap h η t` from `[x₁, x₂] × [0, 1]` onto `fluidDomain2D h η x₁ x₂ t`
when total water depth is strictly positive across `[x₁, x₂]`. -/
theorem bijOn_sigmaInvMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ}
    (hdepth : ∀ x ∈ Set.Icc x₁ x₂, 0 < waterDepth h η t x) :
    Set.BijOn (sigmaInvMap h η t)
      {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Set.Icc x₁ x₂ ∧ ξ 1 ∈ Set.Icc 0 1}
      (fluidDomain2D h η x₁ x₂ t) := by
  have hbij := bijOn_sigmaCoordMap hdepth
  refine ⟨fun ξ hξ ↦ ?_, fun ξ₁ hξ₁ ξ₂ hξ₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · have hd : 0 < waterDepth h η t (ξ 0) := hdepth (ξ 0) hξ.1
    rw [mem_fluidDomain2D_iff, sigmaInvMap_apply_zero, sigmaInvMap_apply_one]
    refine ⟨hξ.1, by nlinarith [hξ.2.1, hd], ?_⟩
    have h1 : ξ 1 * waterDepth h η t (ξ 0) ≤ waterDepth h η t (ξ 0) :=
      mul_le_of_le_one_left hd.le hξ.2.2
    rw [waterDepth_def] at h1 ⊢; linarith
  · calc ξ₁ = sigmaCoordMap h η t (sigmaInvMap h η t ξ₁) :=
        (sigmaCoordMap_sigmaInvMap (hdepth (ξ₁ 0) hξ₁.1).ne').symm
      _ = sigmaCoordMap h η t (sigmaInvMap h η t ξ₂) := congrArg (sigmaCoordMap h η t) heq
      _ = ξ₂ := sigmaCoordMap_sigmaInvMap (hdepth (ξ₂ 0) hξ₂.1).ne'
  · refine ⟨sigmaCoordMap h η t y, hbij.mapsTo hy, ?_⟩
    rw [mem_fluidDomain2D_iff] at hy; exact sigmaInvMap_sigmaCoordMap (hdepth (y 0) hy.1).ne'

/-- Higher-order `C^m` regularity of `sigmaCoordMap h η t` at `y`. -/
theorem contDiffAt_sigmaCoordMap {m : WithTop ℕ∞} {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : ContDiffAt ℝ m h (y 0))
    (hη : ContDiffAt ℝ m (η t) (y 0)) (hd : waterDepth h η t (y 0) ≠ 0) :
    ContDiffAt ℝ m (sigmaCoordMap h η t) y := by
  have h0 : ContDiffAt ℝ m (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ m (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hcomp : ContDiffAt ℝ m (fun w : EuclideanSpace ℝ (Fin 2) ↦
      fun i : Fin 2 ↦ if i = 0 then w 0 else (w 1 + h (w 0)) / waterDepth h η t (w 0)) y := by
    rw [contDiffAt_pi]
    intro i; fin_cases i
    · simpa using h0
    · change ContDiffAt ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x 1 + h (x 0)) / (η t (x 0) + h (x 0))) y
      exact (h1.add (hh.comp y h0)).fun_div ((hη.comp y h0).add (hh.comp y h0)) hd
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y hcomp

/-- Higher-order `C^m` regularity of `sigmaInvMap h η t` at `ξ`. -/
theorem contDiffAt_sigmaInvMap {m : WithTop ℕ∞} {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hh : ContDiffAt ℝ m h (ξ 0))
    (hη : ContDiffAt ℝ m (η t) (ξ 0)) :
    ContDiffAt ℝ m (sigmaInvMap h η t) ξ := by
  have h0 : ContDiffAt ℝ m (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 0) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ m (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hcomp : ContDiffAt ℝ m (fun ζ : EuclideanSpace ℝ (Fin 2) ↦
      fun i : Fin 2 ↦ if i = 0 then ζ 0 else ζ 1 * waterDepth h η t (ζ 0) - h (ζ 0)) ξ := by
    rw [contDiffAt_pi]
    intro i; fin_cases i
    · simpa using h0
    · change ContDiffAt ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x 1 * (η t (x 0) + h (x 0)) - h (x 0)) ξ
      exact (h1.mul ((hη.comp ξ h0).add (hh.comp ξ h0))).sub (hh.comp ξ h0)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp ξ hcomp

end SigmaMap

/-! ### 2. Exact Sigma-Metric Derivatives, Jacobians, and Reference Vertical Velocity -/

section SigmaMetricDerivatives

/-- Exact time metric coefficient $\partial_t \sigma = -d^{-1}(\sigma \partial_t d)$. -/
@[expose] noncomputable def sigmaDerivT (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ : ℝ) : ℝ :=
  -(waterDepth h η t x)⁻¹ * (σ * deriv (fun τ ↦ waterDepth h η τ x) t)

lemma sigmaDerivT_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ : ℝ) :
    sigmaDerivT h η t x σ =
      -(waterDepth h η t x)⁻¹ * (σ * deriv (fun τ ↦ waterDepth h η τ x) t) := by rfl

/-- Exact horizontal metric coefficient
$\partial_x \sigma = d^{-1}(\partial_x h - \sigma \partial_x d)$. -/
@[expose] noncomputable def sigmaDerivX (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ : ℝ) : ℝ :=
  (waterDepth h η t x)⁻¹ * (deriv h x - σ * deriv (waterDepth h η t) x)

lemma sigmaDerivX_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ : ℝ) :
    sigmaDerivX h η t x σ =
      (waterDepth h η t x)⁻¹ * (deriv h x - σ * deriv (waterDepth h η t) x) := by rfl

/-- Exact vertical metric coefficient $\partial_z \sigma = d^{-1}$. -/
@[expose] noncomputable def sigmaDerivZ (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (waterDepth h η t x)⁻¹

lemma sigmaDerivZ_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    sigmaDerivZ h η t x = (waterDepth h η t x)⁻¹ := by rfl

/-- Exact second horizontal metric coefficient
$\partial_{xx} \sigma = d^{-1}(\partial_{xx} h - \sigma \partial_{xx} d -
2 \partial_x \sigma \partial_x d)$. -/
@[expose] noncomputable def sigmaDerivXX (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ : ℝ) : ℝ :=
  (waterDepth h η t x)⁻¹ *
    (deriv (deriv h) x - σ * deriv (deriv (waterDepth h η t)) x -
      2 * sigmaDerivX h η t x σ * deriv (waterDepth h η t) x)

lemma sigmaDerivXX_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ : ℝ) :
    sigmaDerivXX h η t x σ =
      (waterDepth h η t x)⁻¹ *
        (deriv (deriv h) x - σ * deriv (deriv (waterDepth h η t)) x -
          2 * sigmaDerivX h η t x σ * deriv (waterDepth h η t) x) := by rfl

@[simp]
lemma deriv_waterDepth_t (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (fun τ ↦ waterDepth h η τ x) t = deriv (fun τ ↦ η τ x) t := by
  simp [waterDepth_def, deriv_add_const]

lemma deriv_waterDepth_x {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hη : DifferentiableAt ℝ (η t) x) :
    deriv (waterDepth h η t) x = deriv (η t) x + deriv h x := by
  change deriv (fun ξ ↦ η t ξ + h ξ) x = _; exact deriv_add hη hh

lemma sigmaDerivT_eq_deriv_eta (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ : ℝ) :
    sigmaDerivT h η t x σ = -(waterDepth h η t x)⁻¹ * (σ * deriv (fun τ ↦ η τ x) t) := by
  rw [sigmaDerivT_def, deriv_waterDepth_t]

@[simp]
lemma sigmaDerivX_zero (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    sigmaDerivX h η t x 0 = (waterDepth h η t x)⁻¹ * deriv h x := by
  simp [sigmaDerivX_def]

lemma sigmaDerivX_one {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hη : DifferentiableAt ℝ (η t) x) :
    sigmaDerivX h η t x 1 = -(waterDepth h η t x)⁻¹ * deriv (η t) x := by
  rw [sigmaDerivX_def, one_mul, deriv_waterDepth_x hh hη]; ring

private lemma differentiableAt_waterDepth {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hη : DifferentiableAt ℝ (η t) x) :
    DifferentiableAt ℝ (waterDepth h η t) x := by
  change DifferentiableAt ℝ (fun ξ ↦ η t ξ + h ξ) x; exact hη.fun_add hh

private lemma differentiableAt_coord0_comp {g : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g (y 0)) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ g (w 0)) y :=
  hg.comp (g := g) y (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt

private lemma differentiableAt_sigmaCoordMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (y 0))
    (hη : DifferentiableAt ℝ (η t) (y 0)) (hd : waterDepth h η t (y 0) ≠ 0) :
    DifferentiableAt ℝ (sigmaCoordMap h η t) y := by
  have h0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 : ℝ)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1 : ℝ)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hq : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1 + h (w 0)) / waterDepth h η t (w 0)) y :=
    (h1.fun_add (differentiableAt_coord0_comp hh)).fun_mul
      ((differentiableAt_coord0_comp (differentiableAt_waterDepth hh hη)).fun_inv hd)
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.differentiableAt).comp
    y (differentiableAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> [exact h0; exact hq]

private lemma partialDeriv_coord0_comp {g : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g (y 0)) (j : Fin 2) :
    Curvilinear.partialDeriv j (fun w : EuclideanSpace ℝ (Fin 2) ↦ g (w 0)) y =
      if j = 0 then deriv g (y 0) else 0 := by
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hcomp := hg.hasDerivAt.hasFDerivAt.comp y h0
  rw [Curvilinear.partialDeriv_eq_fderiv, show (fun w : EuclideanSpace ℝ (Fin 2) ↦ g (w 0)) =
      g ∘ fun w ↦ w 0 from rfl, hcomp.fderiv]
  fin_cases j <;> simp [smul_eq_mul]

private lemma partialDeriv_eq_dx_dz (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Curvilinear.partialDeriv 0 φ y = dxScalar (fun _ ↦ φ) 0 y ∧
      Curvilinear.partialDeriv 1 φ y = dzScalar (fun _ ↦ φ) 0 y := by
  simp only [dxScalar_def, dzScalar_def, Curvilinear.partialDeriv_eq_fderiv, and_self]

private lemma second_scalar_eq_partialDeriv (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxxScalar f t y = Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 (f t)) y ∧
    dzzScalar f t y = Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 (f t)) y ∧
    dzxScalar f t y = Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 (f t)) y ∧
    dxzScalar f t y = Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 1 (f t)) y := by
  have h0 : dxScalar f t = Curvilinear.partialDeriv 0 (f t) :=
    funext fun w ↦ (partialDeriv_eq_dx_dz (f t) w).1.symm
  have h1 : dzScalar f t = Curvilinear.partialDeriv 1 (f t) :=
    funext fun w ↦ (partialDeriv_eq_dx_dz (f t) w).2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dxxScalar_def, dxScalar_def, h0, Curvilinear.partialDeriv_eq_fderiv]
  · rw [dzzScalar_def, dzScalar_def, h1, Curvilinear.partialDeriv_eq_fderiv]
  · rw [dzxScalar_def, dzScalar_def, h0, Curvilinear.partialDeriv_eq_fderiv]
  · rw [dxzScalar_def, dxScalar_def, h1, Curvilinear.partialDeriv_eq_fderiv]

private lemma hasDerivAt_sigma_t {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ}
    (hη_t : DifferentiableAt ℝ (fun τ ↦ η τ x) t) (hd : waterDepth h η t x ≠ 0) :
    HasDerivAt (fun τ ↦ (z + h x) / waterDepth h η τ x)
      (sigmaDerivT h η t x ((z + h x) / waterDepth h η t x)) t := by
  have hd_has : HasDerivAt (fun τ ↦ waterDepth h η τ x)
      (deriv (fun τ ↦ waterDepth h η τ x) t) t := by
    have heq : (fun τ ↦ waterDepth h η τ x) = fun τ ↦ η τ x + h x := by
      ext τ; exact waterDepth_def h η τ x
    rw [heq, deriv_add_const]; exact hη_t.hasDerivAt.add_const (h x)
  have hdiv := (hasDerivAt_const t (z + h x)).fun_div hd_has hd
  convert hdiv using 1
  rw [sigmaDerivT_def]; field_simp [hd]; ring

/-- `sigmaDerivT` equals the true time derivative `∂_t ((z + h x) / d(t, x))`. -/
theorem sigmaDerivT_eq_deriv {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ}
    (hη_t : DifferentiableAt ℝ (fun τ ↦ η τ x) t) (hd : waterDepth h η t x ≠ 0) :
    deriv (fun τ ↦ (z + h x) / waterDepth h η τ x) t =
      sigmaDerivT h η t x ((z + h x) / waterDepth h η t x) :=
  (hasDerivAt_sigma_t hη_t hd).deriv

private lemma hasDerivAt_sigma_x {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ}
    (hh : DifferentiableAt ℝ h x) (hη : DifferentiableAt ℝ (η t) x)
    (hd : waterDepth h η t x ≠ 0) :
    HasDerivAt (fun ξ ↦ (z + h ξ) / waterDepth h η t ξ)
      (sigmaDerivX h η t x ((z + h x) / waterDepth h η t x)) x := by
  have hnum : HasDerivAt (fun ξ ↦ z + h ξ) (deriv h x) x := by
    simpa using (hasDerivAt_const x z).fun_add hh.hasDerivAt
  have hdiv := hnum.fun_div (differentiableAt_waterDepth hh hη).hasDerivAt hd
  convert hdiv using 1
  rw [sigmaDerivX_def]; field_simp [hd]

/-- `sigmaDerivX` equals the true 1D horizontal derivative `∂_x ((z + h x) / d(t, x))`. -/
theorem sigmaDerivX_eq_deriv {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ}
    (hh : DifferentiableAt ℝ h x) (hη : DifferentiableAt ℝ (η t) x)
    (hd : waterDepth h η t x ≠ 0) :
    deriv (fun ξ ↦ (z + h ξ) / waterDepth h η t ξ) x =
      sigmaDerivX h η t x ((z + h x) / waterDepth h η t x) :=
  (hasDerivAt_sigma_x hh hη hd).deriv

private lemma partialDeriv_sigmaCoordMap_one {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (y 0))
    (hη : DifferentiableAt ℝ (η t) (y 0)) (hd : waterDepth h η t (y 0) ≠ 0) (j : Fin 2) :
    Curvilinear.partialDeriv j (fun w ↦ sigmaCoordMap h η t w 1) y =
      if j = 0 then sigmaDerivX h η t (y 0) ((y 1 + h (y 0)) / waterDepth h η t (y 0))
      else sigmaDerivZ h η t (y 0) := by
  have h1_proj : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1 : ℝ)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hh0 := differentiableAt_coord0_comp hh (y := y)
  have hnum := h1_proj.fun_add hh0
  have hd_diff := differentiableAt_waterDepth hh hη
  have hden := differentiableAt_coord0_comp hd_diff (y := y)
  have hfun : (fun w ↦ sigmaCoordMap h η t w 1) =
      fun w ↦ (w 1 + h (w 0)) / waterDepth h η t (w 0) := rfl
  rw [hfun, Curvilinear.partialDeriv_div hnum hden hd j, Curvilinear.partialDeriv_add h1_proj hh0 j,
    Curvilinear.partialDeriv_coord j 1 y, partialDeriv_coord0_comp hh j,
    partialDeriv_coord0_comp hd_diff j]
  fin_cases j
  · simp [sigmaDerivX_def]; field_simp [hd]
  · simp [sigmaDerivZ_def]; field_simp [hd]

/-- `sigmaDerivX` equals `∂_x (sigmaCoordMap h η t · 1)` at `toPhys2D x z`. -/
theorem sigmaDerivX_eq_partialDeriv {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ}
    (hh : DifferentiableAt ℝ h x) (hη : DifferentiableAt ℝ (η t) x)
    (hd : waterDepth h η t x ≠ 0) :
    Curvilinear.partialDeriv 0 (fun y ↦ sigmaCoordMap h η t y 1) (toPhys2D x z) =
      sigmaDerivX h η t x ((z + h x) / waterDepth h η t x) := by
  simpa using partialDeriv_sigmaCoordMap_one (y := toPhys2D x z) hh hη hd 0

/-- `sigmaDerivZ` equals the true 1D vertical derivative `∂_z ((z + h x) / d(t, x))`. -/
theorem sigmaDerivZ_eq_deriv {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ} :
    deriv (fun ζ ↦ (ζ + h x) / waterDepth h η t x) z = sigmaDerivZ h η t x := by
  have hnum : HasDerivAt (fun ζ ↦ ζ + h x) 1 z := by
    simpa using (hasDerivAt_id z).add_const (h x)
  rw [(hnum.div_const (waterDepth h η t x)).deriv, sigmaDerivZ_def, one_div]

/-- `sigmaDerivZ` equals `∂_z (sigmaCoordMap h η t · 1)` at `toPhys2D x z`. -/
theorem sigmaDerivZ_eq_partialDeriv {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ}
    (hh : DifferentiableAt ℝ h x) (hη : DifferentiableAt ℝ (η t) x)
    (hd : waterDepth h η t x ≠ 0) :
    Curvilinear.partialDeriv 1 (fun y ↦ sigmaCoordMap h η t y 1) (toPhys2D x z) =
      sigmaDerivZ h η t x := by
  simpa using partialDeriv_sigmaCoordMap_one (y := toPhys2D x z) hh hη hd 1

/-- `sigmaDerivXX` equals `∂_x (∂_x ((z + h x) / d(t, x)))` for `C²` `h, η t` and `d ≠ 0`. -/
theorem sigmaDerivXX_eq_deriv {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ}
    (hh : ContDiffAt ℝ 2 h x) (hη : ContDiffAt ℝ 2 (η t) x) (hd : waterDepth h η t x ≠ 0) :
    deriv (fun ξ ↦ deriv (fun u ↦ (z + h u) / waterDepth h η t u) ξ) x =
      sigmaDerivXX h η t x ((z + h x) / waterDepth h η t x) := by
  have hd_c2 : ContDiffAt ℝ 2 (waterDepth h η t) x := hη.add hh
  have hcongr : (fun ξ ↦ deriv (fun u ↦ (z + h u) / waterDepth h η t u) ξ) =ᶠ[nhds x]
      fun ξ ↦ sigmaDerivX h η t ξ ((z + h ξ) / waterDepth h η t ξ) := by
    filter_upwards [(hh.eventually (by norm_num)).mono fun _ hξ ↦ hξ.differentiableAt (by norm_num),
      (hη.eventually (by norm_num)).mono fun _ hξ ↦ hξ.differentiableAt (by norm_num),
      hd_c2.continuousAt.eventually_ne hd] with ξ hξh hξη hξd
    exact sigmaDerivX_eq_deriv hξh hξη hξd
  rw [hcongr.deriv_eq]
  have hh1 : DifferentiableAt ℝ (deriv h) x :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd1 : DifferentiableAt ℝ (deriv (waterDepth h η t)) x :=
    ((hd_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hσ := hasDerivAt_sigma_x (z := z) (hh.differentiableAt (by norm_num))
    (hη.differentiableAt (by norm_num)) hd
  have hinv := (hd_c2.differentiableAt (by norm_num)).hasDerivAt.fun_inv hd
  have hfac := hh1.hasDerivAt.fun_sub (hσ.fun_mul hd1.hasDerivAt)
  have hfun : (fun ξ ↦ sigmaDerivX h η t ξ ((z + h ξ) / waterDepth h η t ξ)) =
      fun ξ ↦ (waterDepth h η t ξ)⁻¹ *
        (deriv h ξ - ((z + h ξ) / waterDepth h η t ξ) * deriv (waterDepth h η t) ξ) := by rfl
  rw [hfun, (hinv.fun_mul hfac).deriv, sigmaDerivXX_def, sigmaDerivX_def]
  field_simp [hd]; ring

/-- `sigmaDerivXX` equals `∂_x ∂_x (sigmaCoordMap h η t · 1)` at `toPhys2D x z`. -/
theorem sigmaDerivXX_eq_partialDeriv {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x z : ℝ}
    (hh : ContDiffAt ℝ 2 h x) (hη : ContDiffAt ℝ 2 (η t) x) (hd : waterDepth h η t x ≠ 0) :
    Curvilinear.partialDeriv 0
        (Curvilinear.partialDeriv 0 (fun y ↦ sigmaCoordMap h η t y 1)) (toPhys2D x z) =
      sigmaDerivXX h η t x ((z + h x) / waterDepth h η t x) := by
  have hcomp_c2 : ContDiffAt ℝ 2 (fun y ↦ sigmaCoordMap h η t y 1) (toPhys2D x z) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp (toPhys2D x z)
      (contDiffAt_sigmaCoordMap (by simpa using hh) (by simpa using hη) (by simpa using hd))
  have hslice := dxScalar_eq_deriv_toPhys2D
    (f := fun _ ↦ Curvilinear.partialDeriv 0 (fun y ↦ sigmaCoordMap h η t y 1))
    (t := 0) (y := toPhys2D x z) (Curvilinear.differentiableAt_partialDeriv hcomp_c2 0)
  rw [(partialDeriv_eq_dx_dz _ _).1, hslice]
  simp only [toPhys2D_zero, toPhys2D_one]
  have hcongr : (fun ξ ↦ Curvilinear.partialDeriv 0 (fun y ↦ sigmaCoordMap h η t y 1)
      (toPhys2D ξ z)) =ᶠ[nhds x]
      fun ξ ↦ deriv (fun u ↦ (z + h u) / waterDepth h η t u) ξ := by
    filter_upwards [(hh.eventually (by norm_num)).mono fun _ hξ ↦ hξ.differentiableAt (by norm_num),
      (hη.eventually (by norm_num)).mono fun _ hξ ↦ hξ.differentiableAt (by norm_num),
      (hη.add hh).continuousAt.eventually_ne hd] with ξ hξh hξη hξd
    rw [sigmaDerivX_eq_partialDeriv hξh hξη hξd, sigmaDerivX_eq_deriv hξh hξη hξd]
  rw [hcongr.deriv_eq]; exact sigmaDerivXX_eq_deriv hh hη hd

/-- Explicit Jacobian matrix of `sigmaCoordMap h η t` at `y`. -/
theorem jacobianMatrix_sigmaCoordMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (y 0))
    (hη : DifferentiableAt ℝ (η t) (y 0)) (hd : waterDepth h η t (y 0) ≠ 0) :
    Curvilinear.jacobianMatrix (sigmaCoordMap h η t) y =
      !![1, 0;
        sigmaDerivX h η t (y 0) ((y 1 + h (y 0)) / waterDepth h η t (y 0)),
        sigmaDerivZ h η t (y 0)] := by
  ext i j; rw [Curvilinear.jacobianMatrix_apply]
  fin_cases i <;> fin_cases j <;> dsimp
  · change Curvilinear.partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) y = 1
    rw [Curvilinear.partialDeriv_coord 0 0 y]; simp
  · change Curvilinear.partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) y = 0
    rw [Curvilinear.partialDeriv_coord 1 0 y]; simp
  · simpa using partialDeriv_sigmaCoordMap_one hh hη hd 0
  · simpa using partialDeriv_sigmaCoordMap_one hh hη hd 1

/-- Explicit Jacobian determinant `det(J_Φ(y)) = (waterDepth h η t (y 0))⁻¹`. -/
theorem jacobianDet_sigmaCoordMap_eq {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (y 0))
    (hη : DifferentiableAt ℝ (η t) (y 0)) (hd : waterDepth h η t (y 0) ≠ 0) :
    Curvilinear.jacobianDet (sigmaCoordMap h η t) y = (waterDepth h η t (y 0))⁻¹ := by
  rw [Curvilinear.jacobianDet_eq_det, jacobianMatrix_sigmaCoordMap hh hη hd, Matrix.det_fin_two]
  simp [sigmaDerivZ_def]

/-- Strict positivity of `jacobianDet (sigmaCoordMap h η t) y` under positive water depth. -/
theorem jacobianDet_sigmaCoordMap_pos {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (y 0))
    (hη : DifferentiableAt ℝ (η t) (y 0)) (hd : 0 < waterDepth h η t (y 0)) :
    0 < Curvilinear.jacobianDet (sigmaCoordMap h η t) y := by
  rw [jacobianDet_sigmaCoordMap_eq hh hη hd.ne']; exact inv_pos.mpr hd

/-- Explicit Jacobian matrix of `sigmaInvMap h η t` at `ξ`. -/
theorem jacobianMatrix_sigmaInvMap {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (ξ 0))
    (hη : DifferentiableAt ℝ (η t) (ξ 0)) :
    Curvilinear.jacobianMatrix (sigmaInvMap h η t) ξ =
      !![1, 0;
        ξ 1 * deriv (waterDepth h η t) (ξ 0) - deriv h (ξ 0),
        waterDepth h η t (ξ 0)] := by
  ext i j; rw [Curvilinear.jacobianMatrix_apply]
  have h1_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hd_diff := differentiableAt_waterDepth hh hη
  have hd0_diff := differentiableAt_coord0_comp hd_diff (y := ξ)
  have hh0_diff := differentiableAt_coord0_comp hh (y := ξ)
  fin_cases i <;> fin_cases j <;> dsimp
  · change Curvilinear.partialDeriv 0 (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 0) ξ = 1
    rw [Curvilinear.partialDeriv_coord 0 0 ξ]; simp
  · change Curvilinear.partialDeriv 1 (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 0) ξ = 0
    rw [Curvilinear.partialDeriv_coord 1 0 ξ]; simp
  · change Curvilinear.partialDeriv 0
      (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ) * waterDepth h η t (ζ 0) - h (ζ 0)) ξ = _
    rw [Curvilinear.partialDeriv_sub (h1_proj.fun_mul hd0_diff) hh0_diff 0,
      Curvilinear.partialDeriv_mul h1_proj hd0_diff 0, Curvilinear.partialDeriv_coord 0 1 ξ,
      partialDeriv_coord0_comp hd_diff 0, partialDeriv_coord0_comp hh 0]
    simp
  · change Curvilinear.partialDeriv 1
      (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ) * waterDepth h η t (ζ 0) - h (ζ 0)) ξ = _
    rw [Curvilinear.partialDeriv_sub (h1_proj.fun_mul hd0_diff) hh0_diff 1,
      Curvilinear.partialDeriv_mul h1_proj hd0_diff 1, Curvilinear.partialDeriv_coord 1 1 ξ,
      partialDeriv_coord0_comp hd_diff 1, partialDeriv_coord0_comp hh 1]
    simp

/-- Explicit Jacobian determinant `det(J_Ψ(ξ)) = waterDepth h η t (ξ 0)`. -/
theorem jacobianDet_sigmaInvMap_eq {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (ξ 0))
    (hη : DifferentiableAt ℝ (η t) (ξ 0)) :
    Curvilinear.jacobianDet (sigmaInvMap h η t) ξ = waterDepth h η t (ξ 0) := by
  rw [Curvilinear.jacobianDet_eq_det, jacobianMatrix_sigmaInvMap hh hη, Matrix.det_fin_two]; simp

/-- Consistency with `Curvilinear.jacobianDet_inv_eq`:
`jacobianDet (sigmaCoordMap h η t) (sigmaInvMap h η t ξ) = (jacobianDet (sigmaInvMap h η t) ξ)⁻¹`.
-/
theorem jacobianDet_sigmaCoordMap_inv_eq {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (ξ 0))
    (hη : DifferentiableAt ℝ (η t) (ξ 0)) (hd : waterDepth h η t (ξ 0) ≠ 0) :
    Curvilinear.jacobianDet (sigmaCoordMap h η t) (sigmaInvMap h η t ξ) =
      (Curvilinear.jacobianDet (sigmaInvMap h η t) ξ)⁻¹ := by
  rw [jacobianDet_sigmaCoordMap_eq (by simpa using hh) (by simpa using hη) (by simpa using hd),
    jacobianDet_sigmaInvMap_eq hh hη]
  simp

/-- Vertical $\sigma$-coordinate velocity $w_\sigma = \partial_t \sigma + u \partial_x \sigma +
w \partial_z \sigma$ for physical velocities `(u, w)` evaluated at `sigmaInvMap h η t ξ`. -/
@[expose] noncomputable def sigmaVelW (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sigmaDerivT h η t (ξ 0) (ξ 1) +
    u t (sigmaInvMap h η t ξ) * sigmaDerivX h η t (ξ 0) (ξ 1) +
    w t (sigmaInvMap h η t ξ) * sigmaDerivZ h η t (ξ 0)

lemma sigmaVelW_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaVelW h η u w t ξ =
      sigmaDerivT h η t (ξ 0) (ξ 1) +
        u t (sigmaInvMap h η t ξ) * sigmaDerivX h η t (ξ 0) (ξ 1) +
        w t (sigmaInvMap h η t ξ) * sigmaDerivZ h η t (ξ 0) := by rfl

/-- Vertical $\sigma$-coordinate velocity $w_\sigma$ in terms of reference velocities
`(u_ref, w_ref)`. -/
@[expose] noncomputable def sigmaVelWRef (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sigmaDerivT h η t (ξ 0) (ξ 1) +
    u_ref t ξ * sigmaDerivX h η t (ξ 0) (ξ 1) +
    w_ref t ξ * sigmaDerivZ h η t (ξ 0)

lemma sigmaVelWRef_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaVelWRef h η u_ref w_ref t ξ =
      sigmaDerivT h η t (ξ 0) (ξ 1) +
        u_ref t ξ * sigmaDerivX h η t (ξ 0) (ξ 1) +
        w_ref t ξ * sigmaDerivZ h η t (ξ 0) := by rfl

lemma sigmaVelW_eq_sigmaVelWRef {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {u w u_ref w_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)}
    (hu : u_ref t ξ = u t (sigmaInvMap h η t ξ))
    (hw : w_ref t ξ = w t (sigmaInvMap h η t ξ)) :
    sigmaVelW h η u w t ξ = sigmaVelWRef h η u_ref w_ref t ξ := by
  rw [sigmaVelW_def, sigmaVelWRef_def, hu, hw]

/-- Rate of change of total water depth under the kinematic free-surface boundary condition. -/
theorem deriv_waterDepth_freeSurface_eq {T : Set ℝ} {x₁ x₂ : ℝ} {h : ℝ → ℝ}
    {η : ℝ → ℝ → ℝ} {u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hkin : HasKinematicFreeSurfaceBC T x₁ x₂ η u w) {t x : ℝ}
    (ht : t ∈ T) (hx : x ∈ Set.Icc x₁ x₂) :
    deriv (fun τ ↦ waterDepth h η τ x) t =
      w t (toPhys2D x (η t x)) - u t (toPhys2D x (η t x)) * deriv (η t) x := by
  rw [deriv_waterDepth_t]; linarith [hkin t ht x hx]

/-- On the free surface `σ = 1` with positive depth and differentiable `h, η t`, `w_σ = 0` holds
if and only if the kinematic free-surface boundary condition holds at `(t, x)`. -/
theorem sigmaVelW_freeSurface_eq_zero_iff {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hη : DifferentiableAt ℝ (η t) x)
    (hd : 0 < waterDepth h η t x) :
    sigmaVelW h η u w t (toPhys2D x 1) = 0 ↔
      deriv (fun τ ↦ η τ x) t + u t (toPhys2D x (η t x)) * deriv (η t) x =
        w t (toPhys2D x (η t x)) := by
  rw [sigmaVelW_def]
  simp only [toPhys2D_zero, toPhys2D_one, sigmaInvMap_toPhys2D_one, sigmaDerivT_eq_deriv_eta,
    sigmaDerivX_one hh hη, sigmaDerivZ_def, one_mul]
  have hfac : -(waterDepth h η t x)⁻¹ * deriv (fun τ ↦ η τ x) t +
      u t (toPhys2D x (η t x)) * (-(waterDepth h η t x)⁻¹ * deriv (η t) x) +
      w t (toPhys2D x (η t x)) * (waterDepth h η t x)⁻¹ =
      (waterDepth h η t x)⁻¹ *
        (w t (toPhys2D x (η t x)) -
          (deriv (fun τ ↦ η τ x) t + u t (toPhys2D x (η t x)) * deriv (η t) x)) := by ring
  rw [hfac, mul_eq_zero]
  exact ⟨fun h0 ↦ by
    rcases h0 with hinv | hz
    · exact absurd hinv (inv_ne_zero hd.ne')
    · linarith,
    fun hbc ↦ Or.inr (by linarith)⟩

/-- On the bathymetry `σ = 0` with nonzero depth, `w_σ = 0` holds if and only if the bathymetry
impermeability slip condition `h'(x) u + w = 0` holds at `(t, x, -h x)`. -/
theorem sigmaVelW_bathymetry_eq_zero_iff {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t x : ℝ}
    (hd : waterDepth h η t x ≠ 0) :
    sigmaVelW h η u w t (toPhys2D x 0) = 0 ↔
      deriv h x * u t (toPhys2D x (-h x)) + w t (toPhys2D x (-h x)) = 0 := by
  rw [sigmaVelW_def]
  simp only [toPhys2D_zero, toPhys2D_one, sigmaInvMap_toPhys2D_zero, sigmaDerivT_def, zero_mul,
    mul_zero, zero_add, sigmaDerivX_zero, sigmaDerivZ_def]
  have hfac : u t (toPhys2D x (-h x)) * ((waterDepth h η t x)⁻¹ * deriv h x) +
      w t (toPhys2D x (-h x)) * (waterDepth h η t x)⁻¹ =
      (waterDepth h η t x)⁻¹ *
        (deriv h x * u t (toPhys2D x (-h x)) + w t (toPhys2D x (-h x))) := by ring
  rw [hfac, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left (inv_ne_zero hd), fun hbc ↦ Or.inr hbc⟩

end SigmaMetricDerivatives

/-! ### 3. Sigma-Transformed Operators, Two-Stage Laplacian, and Pullbacks -/

section SigmaOperators

/-- Unmetriced reference gradient $\hat{\nabla}_\sigma g = (\partial_{x^*} g, \partial_\sigma g)^T$
in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def sigmaHatGrad (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  physGrad g t ξ

lemma sigmaHatGrad_def (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : sigmaHatGrad g t ξ = physGrad g t ξ := by rfl

@[simp, grind =]
lemma sigmaHatGrad_apply (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sigmaHatGrad g t ξ i = if i = 0 then dxScalar g t ξ else dzScalar g t ξ := by rfl

@[grind =]
lemma sigmaHatGrad_zero (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : sigmaHatGrad g t ξ 0 = dxScalar g t ξ := by rfl

@[grind =]
lemma sigmaHatGrad_one (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : sigmaHatGrad g t ξ 1 = dzScalar g t ξ := by rfl

/-- Metric-transformed $\sigma$-gradient
$\nabla_\sigma g = (\partial_{x^*} g + \sigma_x \partial_\sigma g, \sigma_z \partial_\sigma g)^T$.
-/
@[expose] noncomputable def sigmaGrad (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  toPhys2D (dxScalar g t ξ + sigmaDerivX h η t (ξ 0) (ξ 1) * dzScalar g t ξ)
    (sigmaDerivZ h η t (ξ 0) * dzScalar g t ξ)

lemma sigmaGrad_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaGrad h η g t ξ =
      toPhys2D (dxScalar g t ξ + sigmaDerivX h η t (ξ 0) (ξ 1) * dzScalar g t ξ)
        (sigmaDerivZ h η t (ξ 0) * dzScalar g t ξ) := by rfl

@[simp, grind =]
lemma sigmaGrad_apply (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sigmaGrad h η g t ξ i =
      if i = 0 then dxScalar g t ξ + sigmaDerivX h η t (ξ 0) (ξ 1) * dzScalar g t ξ
      else sigmaDerivZ h η t (ξ 0) * dzScalar g t ξ := by rfl

@[grind =]
lemma sigmaGrad_zero (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaGrad h η g t ξ 0 =
      dxScalar g t ξ + sigmaDerivX h η t (ξ 0) (ξ 1) * dzScalar g t ξ := by rfl

@[grind =]
lemma sigmaGrad_one (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaGrad h η g t ξ 1 = sigmaDerivZ h η t (ξ 0) * dzScalar g t ξ := by rfl

/-- Metric-transformed $\sigma$-divergence
$\nabla_\sigma \cdot (u, w) = (\partial_{x^*} u + \sigma_x \partial_\sigma u) +
\sigma_z \partial_\sigma w$. -/
@[expose] noncomputable def sigmaDiv (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (dxScalar u_ref t ξ + sigmaDerivX h η t (ξ 0) (ξ 1) * dzScalar u_ref t ξ) +
    sigmaDerivZ h η t (ξ 0) * dzScalar w_ref t ξ

lemma sigmaDiv_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaDiv h η u_ref w_ref t ξ =
      (dxScalar u_ref t ξ + sigmaDerivX h η t (ξ 0) (ξ 1) * dzScalar u_ref t ξ) +
        sigmaDerivZ h η t (ξ 0) * dzScalar w_ref t ξ := by rfl

lemma sigmaDiv_eq_sigmaGrad (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaDiv h η u_ref w_ref t ξ = sigmaGrad h η u_ref t ξ 0 + sigmaGrad h η w_ref t ξ 1 := by rfl

/-- Metric-transformed $\sigma$-Laplacian
$\nabla_\sigma^2 g = \partial_{x^*}^2 g + (\sigma_x^2 + \sigma_z^2)\partial_\sigma^2 g +
2 \sigma_x \partial_\sigma \partial_{x^*} g + \sigma_{xx} \partial_\sigma g$. -/
@[expose] noncomputable def sigmaLaplacian (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dxxScalar g t ξ +
    ((sigmaDerivX h η t (ξ 0) (ξ 1)) ^ 2 + (sigmaDerivZ h η t (ξ 0)) ^ 2) * dzzScalar g t ξ +
    2 * sigmaDerivX h η t (ξ 0) (ξ 1) * dzxScalar g t ξ +
    sigmaDerivXX h η t (ξ 0) (ξ 1) * dzScalar g t ξ

lemma sigmaLaplacian_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaLaplacian h η g t ξ =
      dxxScalar g t ξ +
        ((sigmaDerivX h η t (ξ 0) (ξ 1)) ^ 2 + (sigmaDerivZ h η t (ξ 0)) ^ 2) *
          dzzScalar g t ξ +
        2 * sigmaDerivX h η t (ξ 0) (ξ 1) * dzxScalar g t ξ +
        sigmaDerivXX h η t (ξ 0) (ξ 1) * dzScalar g t ξ := by rfl

/-- Spatial $\sigma$-advective operator
$\mathbf{u}_\sigma \cdot \hat{\nabla}_\sigma g = u \partial_{x^*} g + w_\sigma \partial_\sigma g$.
-/
@[expose] noncomputable def sigmaConvectiveRef (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u_ref t ξ * dxScalar g t ξ + sigmaVelWRef h η u_ref w_ref t ξ * dzScalar g t ξ

lemma sigmaConvectiveRef_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaConvectiveRef h η u_ref w_ref g t ξ =
      u_ref t ξ * dxScalar g t ξ + sigmaVelWRef h η u_ref w_ref t ξ * dzScalar g t ξ := by rfl

/-- Total material derivative in $\sigma$-coordinates
$\partial_{t^*} g + u \partial_{x^*} g + w_\sigma \partial_\sigma g$. -/
@[expose] noncomputable def sigmaConvective (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dtScalar g t ξ + u_ref t ξ * dxScalar g t ξ + sigmaVelWRef h η u_ref w_ref t ξ * dzScalar g t ξ

lemma sigmaConvective_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaConvective h η u_ref w_ref g t ξ =
      dtScalar g t ξ + u_ref t ξ * dxScalar g t ξ +
        sigmaVelWRef h η u_ref w_ref t ξ * dzScalar g t ξ := by rfl

lemma sigmaConvective_eq_dt_add_sigmaConvectiveRef (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaConvective h η u_ref w_ref g t ξ =
      dtScalar g t ξ + sigmaConvectiveRef h η u_ref w_ref g t ξ := by
  rw [sigmaConvective_def, sigmaConvectiveRef_def]; ring

/-- Algebraic equivalence $u \partial_{x^*} g + w_\sigma \partial_\sigma g =
\partial_t \sigma\,\partial_\sigma g + \mathbf{u} \cdot \nabla_\sigma g$. -/
theorem sigmaConvectiveRef_eq_sigmaDerivT_add_dot_sigmaGrad (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaConvectiveRef h η u_ref w_ref g t ξ =
      sigmaDerivT h η t (ξ 0) (ξ 1) * dzScalar g t ξ +
        (u_ref t ξ * sigmaGrad h η g t ξ 0 + w_ref t ξ * sigmaGrad h η g t ξ 1) := by
  rw [sigmaConvectiveRef_def, sigmaVelWRef_def, sigmaGrad_zero, sigmaGrad_one]; ring

/-- Exact mixed-stage $\sigma$-Laplacian $\nabla_\sigma^{(1)} \cdot \nabla_\sigma^{(0)} f$:
$\partial_{x^*}^2 f + (\sigma_x^{(0)}\sigma_x^{(1)} +
\sigma_z^{(0)}\sigma_z^{(1)})\partial_\sigma^2 f$
plus $(\sigma_x^{(0)} + \sigma_x^{(1)})\partial_\sigma\partial_{x^*} f$ and
$(\partial_{x^*}\sigma_x^{(0)} + \sigma_x^{(1)}\partial_\sigma\sigma_x^{(0)})\partial_\sigma f$. -/
@[expose] noncomputable def twoStageSigmaLaplacian (h η₀ η₁ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let sx0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ζ ↦ sigmaDerivX h (fun _ ↦ η₀) 0 (ζ 0) (ζ 1)
  let sx1 := sigmaDerivX h (fun _ ↦ η₁) 0 (ξ 0) (ξ 1)
  let sz0 := sigmaDerivZ h (fun _ ↦ η₀) 0 (ξ 0)
  let sz1 := sigmaDerivZ h (fun _ ↦ η₁) 0 (ξ 0)
  dxxScalar (fun _ ↦ f) 0 ξ +
    (sx0 ξ * sx1 + sz0 * sz1) * dzzScalar (fun _ ↦ f) 0 ξ +
    (sx0 ξ + sx1) * dzxScalar (fun _ ↦ f) 0 ξ +
    (Curvilinear.partialDeriv 0 sx0 ξ + sx1 * Curvilinear.partialDeriv 1 sx0 ξ) *
      dzScalar (fun _ ↦ f) 0 ξ

lemma twoStageSigmaLaplacian_def (h η₀ η₁ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoStageSigmaLaplacian h η₀ η₁ f ξ =
      let sx0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun ζ ↦ sigmaDerivX h (fun _ ↦ η₀) 0 (ζ 0) (ζ 1)
      let sx1 := sigmaDerivX h (fun _ ↦ η₁) 0 (ξ 0) (ξ 1)
      let sz0 := sigmaDerivZ h (fun _ ↦ η₀) 0 (ξ 0)
      let sz1 := sigmaDerivZ h (fun _ ↦ η₁) 0 (ξ 0)
      dxxScalar (fun _ ↦ f) 0 ξ +
        (sx0 ξ * sx1 + sz0 * sz1) * dzzScalar (fun _ ↦ f) 0 ξ +
        (sx0 ξ + sx1) * dzxScalar (fun _ ↦ f) 0 ξ +
        (Curvilinear.partialDeriv 0 sx0 ξ + sx1 * Curvilinear.partialDeriv 1 sx0 ξ) *
          dzScalar (fun _ ↦ f) 0 ξ := by rfl

/-- Literal mixed-stage $\sigma$-Laplacian using $\sigma_{xx}^{(0)} \partial_\sigma f$ as the
first-order $\sigma$-drift coefficient. -/
@[expose] noncomputable def twoStageSigmaLaplacianLiteral (h η₀ η₁ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let sx0 := sigmaDerivX h (fun _ ↦ η₀) 0 (ξ 0) (ξ 1)
  let sx1 := sigmaDerivX h (fun _ ↦ η₁) 0 (ξ 0) (ξ 1)
  let sz0 := sigmaDerivZ h (fun _ ↦ η₀) 0 (ξ 0)
  let sz1 := sigmaDerivZ h (fun _ ↦ η₁) 0 (ξ 0)
  dxxScalar (fun _ ↦ f) 0 ξ +
    (sx0 * sx1 + sz0 * sz1) * dzzScalar (fun _ ↦ f) 0 ξ +
    (sx0 + sx1) * dzxScalar (fun _ ↦ f) 0 ξ +
    sigmaDerivXX h (fun _ ↦ η₀) 0 (ξ 0) (ξ 1) * dzScalar (fun _ ↦ f) 0 ξ

lemma twoStageSigmaLaplacianLiteral_def (h η₀ η₁ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoStageSigmaLaplacianLiteral h η₀ η₁ f ξ =
      let sx0 := sigmaDerivX h (fun _ ↦ η₀) 0 (ξ 0) (ξ 1)
      let sx1 := sigmaDerivX h (fun _ ↦ η₁) 0 (ξ 0) (ξ 1)
      let sz0 := sigmaDerivZ h (fun _ ↦ η₀) 0 (ξ 0)
      let sz1 := sigmaDerivZ h (fun _ ↦ η₁) 0 (ξ 0)
      dxxScalar (fun _ ↦ f) 0 ξ +
        (sx0 * sx1 + sz0 * sz1) * dzzScalar (fun _ ↦ f) 0 ξ +
        (sx0 + sx1) * dzxScalar (fun _ ↦ f) 0 ξ +
        sigmaDerivXX h (fun _ ↦ η₀) 0 (ξ 0) (ξ 1) * dzScalar (fun _ ↦ f) 0 ξ := by rfl

private lemma partialDeriv_sigmaDerivX_spatial {h η₀ : ℝ → ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hh : ContDiffAt ℝ 2 h (ξ 0)) (hη₀ : ContDiffAt ℝ 2 η₀ (ξ 0))
    (hd : waterDepth h (fun _ ↦ η₀) 0 (ξ 0) ≠ 0) :
    let sx0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ sigmaDerivX h (fun _ ↦ η₀) 0 (ζ 0) (ζ 1)
    Curvilinear.partialDeriv 0 sx0 ξ =
      (waterDepth h (fun _ ↦ η₀) 0 (ξ 0))⁻¹ *
        (deriv (deriv h) (ξ 0) - ξ 1 * deriv (deriv (waterDepth h (fun _ ↦ η₀) 0)) (ξ 0) -
          sx0 ξ * deriv (waterDepth h (fun _ ↦ η₀) 0) (ξ 0)) ∧
    Curvilinear.partialDeriv 1 sx0 ξ =
      -(waterDepth h (fun _ ↦ η₀) 0 (ξ 0))⁻¹ * deriv (waterDepth h (fun _ ↦ η₀) 0) (ξ 0) := by
  intro sx0
  have hd_c2 : ContDiffAt ℝ 2 (waterDepth h (fun _ ↦ η₀) 0) (ξ 0) := hη₀.add hh
  have hh1 : DifferentiableAt ℝ (deriv h) (ξ 0) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd1 : DifferentiableAt ℝ (deriv (waterDepth h (fun _ ↦ η₀) 0)) (ξ 0) :=
    ((hd_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd_diff := hd_c2.differentiableAt (by norm_num)
  have h1_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hd0_diff := differentiableAt_coord0_comp hd_diff (y := ξ)
  have hh1_0 := differentiableAt_coord0_comp hh1 (y := ξ)
  have hd1_0 := differentiableAt_coord0_comp hd1 (y := ξ)
  have hnum_diff := hh1_0.fun_sub (h1_proj.fun_mul hd1_0)
  have hsx_eq : sx0 = fun ζ : EuclideanSpace ℝ (Fin 2) ↦
      (deriv h (ζ 0) - (ζ 1 : ℝ) * deriv (waterDepth h (fun _ ↦ η₀) 0) (ζ 0)) /
        waterDepth h (fun _ ↦ η₀) 0 (ζ 0) := by
    ext ζ; dsimp only [sx0]; rw [sigmaDerivX_def, div_eq_inv_mul]
  constructor
  · rw [hsx_eq]
    exact (Curvilinear.partialDeriv_div hnum_diff hd0_diff hd 0).trans (by
      rw [Curvilinear.partialDeriv_sub hh1_0 (h1_proj.fun_mul hd1_0) 0,
        Curvilinear.partialDeriv_mul h1_proj hd1_0 0, Curvilinear.partialDeriv_coord 0 1 ξ,
        partialDeriv_coord0_comp hh1 0, partialDeriv_coord0_comp hd1 0,
        partialDeriv_coord0_comp hd_diff 0]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, zero_mul, zero_add, h10]
      field_simp [hd])
  · rw [hsx_eq]
    exact (Curvilinear.partialDeriv_div hnum_diff hd0_diff hd 1).trans (by
      rw [Curvilinear.partialDeriv_sub hh1_0 (h1_proj.fun_mul hd1_0) 1,
        Curvilinear.partialDeriv_mul h1_proj hd1_0 1, Curvilinear.partialDeriv_coord 1 1 ξ,
        partialDeriv_coord0_comp hh1 1, partialDeriv_coord0_comp hd1 1,
        partialDeriv_coord0_comp hd_diff 1]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10]
      field_simp [hd]; ring)

/-- When both elevation stages coincide (`η₀ = η₁ = η t`) with nonzero depth and `C²` regularity of
`h` and `η t`, `twoStageSigmaLaplacian` reduces to `sigmaLaplacian`. -/
theorem twoStageSigmaLaplacian_self {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hh : ContDiffAt ℝ 2 h (ξ 0)) (hη : ContDiffAt ℝ 2 (η t) (ξ 0))
    (hd : waterDepth h η t (ξ 0) ≠ 0) :
    twoStageSigmaLaplacian h (η t) (η t) (g t) ξ = sigmaLaplacian h η g t ξ := by
  have hpd := partialDeriv_sigmaDerivX_spatial hh hη hd
  dsimp only at hpd
  rw [twoStageSigmaLaplacian_def, sigmaLaplacian_def]
  have hsx_eq : sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) =
      sigmaDerivX h η t (ξ 0) (ξ 1) := by
    rw [sigmaDerivX_def, sigmaDerivX_def]; rfl
  have hsz_eq : sigmaDerivZ h (fun _ ↦ η t) 0 (ξ 0) = sigmaDerivZ h η t (ξ 0) := rfl
  have hwd : waterDepth h (fun _ ↦ η t) 0 = waterDepth h η t := rfl
  have hcoeff :
      (Curvilinear.partialDeriv 0 (fun ζ ↦ sigmaDerivX h (fun _ ↦ η t) 0 (ζ 0) (ζ 1)) ξ +
        sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) *
          Curvilinear.partialDeriv 1 (fun ζ ↦ sigmaDerivX h (fun _ ↦ η t) 0 (ζ 0) (ζ 1)) ξ) =
        sigmaDerivXX h η t (ξ 0) (ξ 1) := by
    rw [hpd.1, hpd.2, sigmaDerivXX_def, hwd, hsx_eq]; field_simp [hd]; ring
  dsimp only; rw [hcoeff, hsx_eq, hsz_eq]
  have hdxx : dxxScalar (fun _ ↦ g t) 0 ξ = dxxScalar g t ξ := rfl
  have hdzz : dzzScalar (fun _ ↦ g t) 0 ξ = dzzScalar g t ξ := rfl
  have hdzx : dzxScalar (fun _ ↦ g t) 0 ξ = dzxScalar g t ξ := rfl
  have hdz : dzScalar (fun _ ↦ g t) 0 ξ = dzScalar g t ξ := rfl
  rw [hdxx, hdzz, hdzx, hdz]; ring

/-- When both elevation stages coincide (`η₀ = η₁ = η t`), `twoStageSigmaLaplacianLiteral` reduces
to `sigmaLaplacian`. -/
theorem twoStageSigmaLaplacianLiteral_self (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoStageSigmaLaplacianLiteral h (η t) (η t) (g t) ξ = sigmaLaplacian h η g t ξ := by
  rw [twoStageSigmaLaplacianLiteral_def, sigmaLaplacian_def]; dsimp only
  have hsx : sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) = sigmaDerivX h η t (ξ 0) (ξ 1) := by
    rw [sigmaDerivX_def, sigmaDerivX_def]; rfl
  have hsz : sigmaDerivZ h (fun _ ↦ η t) 0 (ξ 0) = sigmaDerivZ h η t (ξ 0) := rfl
  have hsxx : sigmaDerivXX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) = sigmaDerivXX h η t (ξ 0) (ξ 1) := by
    rw [sigmaDerivXX_def, sigmaDerivXX_def, hsx]; rfl
  have hdxx : dxxScalar (fun _ ↦ g t) 0 ξ = dxxScalar g t ξ := rfl
  have hdzz : dzzScalar (fun _ ↦ g t) 0 ξ = dzzScalar g t ξ := rfl
  have hdzx : dzxScalar (fun _ ↦ g t) 0 ξ = dzxScalar g t ξ := rfl
  have hdz : dzScalar (fun _ ↦ g t) 0 ξ = dzScalar g t ξ := rfl
  rw [hsx, hsz, hsxx, hdxx, hdzz, hdzx, hdz]; ring

/-- Exact composition identity: applying the stage-`1` $\sigma$-divergence to the stage-`0`
$\sigma$-gradient of a `C²` field `f` equals `twoStageSigmaLaplacian h η₀ η₁ f`. -/
theorem twoStageSigmaLaplacian_eq_sigmaDiv_sigmaGrad {h η₀ η₁ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hh : ContDiffAt ℝ 2 h (ξ 0)) (hη₀ : ContDiffAt ℝ 2 η₀ (ξ 0))
    (hd₀ : waterDepth h (fun _ ↦ η₀) 0 (ξ 0) ≠ 0) (hf : ContDiffAt ℝ 2 f ξ) :
    twoStageSigmaLaplacian h η₀ η₁ f ξ =
      sigmaDiv h (fun _ ↦ η₁)
        (fun _ ζ ↦ sigmaGrad h (fun _ ↦ η₀) (fun _ ↦ f) 0 ζ 0)
        (fun _ ζ ↦ sigmaGrad h (fun _ ↦ η₀) (fun _ ↦ f) 0 ζ 1) 0 ξ := by
  have h1_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hd_c2 : ContDiffAt ℝ 2 (waterDepth h (fun _ ↦ η₀) 0) (ξ 0) := hη₀.add hh
  have hd_diff := hd_c2.differentiableAt (by norm_num)
  have hh1 : DifferentiableAt ℝ (deriv h) (ξ 0) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd1 : DifferentiableAt ℝ (deriv (waterDepth h (fun _ ↦ η₀) 0)) (ξ 0) :=
    ((hd_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  let sx0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ζ ↦ sigmaDerivX h (fun _ ↦ η₀) 0 (ζ 0) (ζ 1)
  let sz0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ sigmaDerivZ h (fun _ ↦ η₀) 0 (ζ 0)
  have hsx0_diff : DifferentiableAt ℝ sx0 ξ := by
    have hsx_eq : sx0 = fun ζ : EuclideanSpace ℝ (Fin 2) ↦
        (deriv h (ζ 0) - (ζ 1 : ℝ) * deriv (waterDepth h (fun _ ↦ η₀) 0) (ζ 0)) /
          waterDepth h (fun _ ↦ η₀) 0 (ζ 0) := by
      ext ζ; dsimp only [sx0]; rw [sigmaDerivX_def, div_eq_inv_mul]
    rw [hsx_eq]
    exact ((differentiableAt_coord0_comp hh1 (y := ξ)).fun_sub
      (h1_proj.fun_mul (differentiableAt_coord0_comp hd1 (y := ξ)))).fun_mul
        ((differentiableAt_coord0_comp hd_diff (y := ξ)).fun_inv hd₀)
  have hsz0_diff : DifferentiableAt ℝ sz0 ξ :=
    (differentiableAt_coord0_comp hd_diff (y := ξ)).fun_inv hd₀
  have hsz0_pd1 : Curvilinear.partialDeriv 1 sz0 ξ = 0 :=
    partialDeriv_coord0_comp (g := fun x ↦ (waterDepth h (fun _ ↦ η₀) 0 x)⁻¹)
      (hd_diff.fun_inv hd₀) 1
  have hfx_diff := Curvilinear.differentiableAt_partialDeriv hf 0
  have hfz_diff := Curvilinear.differentiableAt_partialDeriv hf 1
  have hcomp0 : (fun ζ ↦ sigmaGrad h (fun _ ↦ η₀) (fun _ ↦ f) 0 ζ 0) =
      fun ζ ↦ Curvilinear.partialDeriv 0 f ζ + sx0 ζ * Curvilinear.partialDeriv 1 f ζ := by
    ext ζ; simp only [sigmaGrad_zero, (partialDeriv_eq_dx_dz f ζ).1,
      (partialDeriv_eq_dx_dz f ζ).2, sx0]
  have hcomp1 : (fun ζ ↦ sigmaGrad h (fun _ ↦ η₀) (fun _ ↦ f) 0 ζ 1) =
      fun ζ ↦ sz0 ζ * Curvilinear.partialDeriv 1 f ζ := by
    ext ζ; simp only [sigmaGrad_one, (partialDeriv_eq_dx_dz f ζ).2, sz0]
  rw [sigmaDiv_def, ← (partialDeriv_eq_dx_dz _ ξ).1, ← (partialDeriv_eq_dx_dz _ ξ).2,
    ← (partialDeriv_eq_dx_dz _ ξ).2, hcomp0, hcomp1,
    Curvilinear.partialDeriv_add hfx_diff (hsx0_diff.fun_mul hfz_diff) 0,
    Curvilinear.partialDeriv_mul hsx0_diff hfz_diff 0,
    Curvilinear.partialDeriv_add hfx_diff (hsx0_diff.fun_mul hfz_diff) 1,
    Curvilinear.partialDeriv_mul hsx0_diff hfz_diff 1,
    Curvilinear.partialDeriv_mul hsz0_diff hfz_diff 1, hsz0_pd1, zero_mul, zero_add,
    Curvilinear.partialDeriv_comm hf 0 1, twoStageSigmaLaplacian_def]
  dsimp only
  have hsec := second_scalar_eq_partialDeriv (fun _ ↦ f) 0 ξ
  rw [hsec.1, hsec.2.1, hsec.2.2.1, (partialDeriv_eq_dx_dz f ξ).2]
  ring

/-- Time-derivative pullback law in $\sigma$-coordinates:
$\partial_t f = \partial_{t^*} g + \partial_t \sigma\,\partial_\sigma g$. -/
theorem dtScalar_sigma_pullback {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, sigmaCoordMap h η t y))
    (hη_t : DifferentiableAt ℝ (fun τ ↦ η τ (y 0)) t)
    (hd : waterDepth h η t (y 0) ≠ 0)
    (hf_eq : ∀ᶠ τ in nhds t, f τ y = g τ (sigmaCoordMap h η τ y)) :
    dtScalar f t y =
      dtScalar g t (sigmaCoordMap h η t y) +
        sigmaDerivT h η t (sigmaCoordMap h η t y 0) (sigmaCoordMap h η t y 1) *
          dzScalar g t (sigmaCoordMap h η t y) := by
  set ξ := sigmaCoordMap h η t y
  let σt := sigmaDerivT h η t (ξ 0) (ξ 1)
  have hσ_t : HasDerivAt (fun τ ↦ (y 1 + h (y 0)) / waterDepth h η τ (y 0)) σt t := by
    simpa [σt, ξ] using hasDerivAt_sigma_t (z := y 1) hη_t hd
  have hmap : HasDerivAt (fun τ ↦ sigmaCoordMap h η τ y)
      (σt • EuclideanSpace.single 1 1) t := by
    have hfun : (fun τ ↦ sigmaCoordMap h η τ y) =
        fun τ ↦ toPhys2D (y 0) 0 +
          ((y 1 + h (y 0)) / waterDepth h η τ (y 0)) • EuclideanSpace.single 1 1 := by
      ext τ i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hfun]
    have h1 := (hσ_t.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (toPhys2D (y 0) 0)
    change HasDerivAt
      (fun τ ↦ toPhys2D (y 0) 0 +
        ((y 1 + h (y 0)) / waterDepth h η τ (y 0)) • EuclideanSpace.single 1 1)
      (σt • EuclideanSpace.single 1 1) t
    exact h1
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).hasFDerivAt).prodMk hmap.hasFDerivAt).hasDerivAt
  have hdt_f : dtScalar f t y =
      fderiv ℝ (Function.uncurry g) (t, ξ)
        ((1 : ℝ), σt • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    have hfun : Function.uncurry g ∘ (fun τ ↦ (id τ, sigmaCoordMap h η τ y)) =
        fun τ ↦ g τ (sigmaCoordMap h η τ y) := rfl
    rw [dtScalar_def, Filter.EventuallyEq.deriv_eq hf_eq, ← hfun, hcomp.deriv]
    simp
  have hsplit :
      fderiv ℝ (Function.uncurry g) (t, ξ)
          ((1 : ℝ), σt • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        fderiv ℝ (Function.uncurry g) (t, ξ) (1, 0) +
          σt * fderiv ℝ (Function.uncurry g) (t, ξ) (0, EuclideanSpace.single 1 1) := by
    have hvec : ((1 : ℝ), σt • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
          σt • ((0 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul]
  have ht_part : fderiv ℝ (Function.uncurry g) (t, ξ) (1, 0) = dtScalar g t ξ := by
    have hgt := hg.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).hasFDerivAt).prodMk (hasDerivAt_const t ξ).hasFDerivAt).hasDerivAt
    have hfun : Function.uncurry g ∘ (fun τ ↦ (id τ, ξ)) = fun τ ↦ g τ ξ := rfl
    rw [dtScalar_def, ← hfun, hgt.deriv]; simp
  have hz_part : fderiv ℝ (Function.uncurry g) (t, ξ) (0, EuclideanSpace.single 1 1) =
      dzScalar g t ξ := by
    have hinj : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (t, ζ))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) ξ :=
      (hasFDerivAt_const t ξ).prodMk (hasFDerivAt_id ξ)
    have hgz := hg.hasFDerivAt.comp ξ hinj
    have hfun : Function.uncurry g ∘ (fun ζ ↦ (t, ζ)) = g t := rfl
    rw [dzScalar_def, ← hfun, hgz.fderiv]; simp
  rw [hdt_f, hsplit, ht_part, hz_part]

/-- Horizontal spatial derivative pullback law in $\sigma$-coordinates:
$\partial_x f = \partial_{x^*} g + \partial_x \sigma\,\partial_\sigma g$. -/
theorem dxScalar_sigma_pullback {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (g t) (sigmaCoordMap h η t y))
    (hh : DifferentiableAt ℝ h (y 0)) (hη : DifferentiableAt ℝ (η t) (y 0))
    (hd : waterDepth h η t (y 0) ≠ 0)
    (hf_eq : f t =ᶠ[nhds y] fun w ↦ g t (sigmaCoordMap h η t w)) :
    dxScalar f t y =
      dxScalar g t (sigmaCoordMap h η t y) +
        sigmaDerivX h η t (sigmaCoordMap h η t y 0) (sigmaCoordMap h η t y 1) *
          dzScalar g t (sigmaCoordMap h η t y) := by
  have hmap_diff := differentiableAt_sigmaCoordMap hh hη hd
  rw [dxScalar_congr_eventuallyEq (f := f)
      (g := fun _ w ↦ g t (sigmaCoordMap h η t w)) hf_eq,
    dxScalar_def, ← Curvilinear.partialDeriv_eq_fderiv,
    Curvilinear.partialDeriv_comp hg hmap_diff 0, Fin.sum_univ_two]
  have h00 : Curvilinear.partialDeriv 0 (fun w ↦ sigmaCoordMap h η t w 0) y = 1 := by
    have hfun : (fun w ↦ sigmaCoordMap h η t w 0) = fun w ↦ w 0 := rfl
    rw [hfun, Curvilinear.partialDeriv_coord 0 0 y]; simp
  have h01 : Curvilinear.partialDeriv 0 (fun w ↦ sigmaCoordMap h η t w 1) y =
      sigmaDerivX h η t (sigmaCoordMap h η t y 0) (sigmaCoordMap h η t y 1) := by
    simpa using partialDeriv_sigmaCoordMap_one hh hη hd 0
  rw [h00, h01]
  simp only [dxScalar_def, dzScalar_def, Curvilinear.partialDeriv_eq_fderiv]; ring

/-- Vertical spatial derivative pullback law in $\sigma$-coordinates:
$\partial_z f = \partial_z \sigma\,\partial_\sigma g$. -/
theorem dzScalar_sigma_pullback {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (g t) (sigmaCoordMap h η t y))
    (hh : DifferentiableAt ℝ h (y 0)) (hη : DifferentiableAt ℝ (η t) (y 0))
    (hd : waterDepth h η t (y 0) ≠ 0)
    (hf_eq : f t =ᶠ[nhds y] fun w ↦ g t (sigmaCoordMap h η t w)) :
    dzScalar f t y =
      sigmaDerivZ h η t (sigmaCoordMap h η t y 0) * dzScalar g t (sigmaCoordMap h η t y) := by
  have hmap_diff := differentiableAt_sigmaCoordMap hh hη hd
  rw [dzScalar_congr_eventuallyEq (f := f)
      (g := fun _ w ↦ g t (sigmaCoordMap h η t w)) hf_eq,
    dzScalar_def, ← Curvilinear.partialDeriv_eq_fderiv,
    Curvilinear.partialDeriv_comp hg hmap_diff 1, Fin.sum_univ_two]
  have h10 : Curvilinear.partialDeriv 1 (fun w ↦ sigmaCoordMap h η t w 0) y = 0 := by
    have hfun : (fun w ↦ sigmaCoordMap h η t w 0) = fun w ↦ w 0 := rfl
    rw [hfun, Curvilinear.partialDeriv_coord 1 0 y]; simp
  have h11 : Curvilinear.partialDeriv 1 (fun w ↦ sigmaCoordMap h η t w 1) y =
      sigmaDerivZ h η t (sigmaCoordMap h η t y 0) := by
    simpa using partialDeriv_sigmaCoordMap_one hh hη hd 1
  rw [h10, h11, mul_zero, zero_add]
  simp only [dzScalar_def, Curvilinear.partialDeriv_eq_fderiv]; ring

/-- Spatial gradient pullback law in $\sigma$-coordinates. -/
theorem physGrad_sigma_pullback {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (g t) (sigmaCoordMap h η t y))
    (hh : DifferentiableAt ℝ h (y 0)) (hη : DifferentiableAt ℝ (η t) (y 0))
    (hd : waterDepth h η t (y 0) ≠ 0)
    (hf_eq : f t =ᶠ[nhds y] fun w ↦ g t (sigmaCoordMap h η t w)) :
    physGrad f t y = sigmaGrad h η g t (sigmaCoordMap h η t y) := by
  rw [physGrad_def, sigmaGrad_def, dxScalar_sigma_pullback hg hh hη hd hf_eq,
    dzScalar_sigma_pullback hg hh hη hd hf_eq]

/-- Divergence pullback law in $\sigma$-coordinates. -/
theorem physDiv_sigma_pullback {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {u w u_ref w_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)}
    (hu_ref : DifferentiableAt ℝ (u_ref t) (sigmaCoordMap h η t y))
    (hw_ref : DifferentiableAt ℝ (w_ref t) (sigmaCoordMap h η t y))
    (hh : DifferentiableAt ℝ h (y 0)) (hη : DifferentiableAt ℝ (η t) (y 0))
    (hd : waterDepth h η t (y 0) ≠ 0)
    (hu_eq : u t =ᶠ[nhds y] fun p ↦ u_ref t (sigmaCoordMap h η t p))
    (hw_eq : w t =ᶠ[nhds y] fun p ↦ w_ref t (sigmaCoordMap h η t p)) :
    physDiv u w t y = sigmaDiv h η u_ref w_ref t (sigmaCoordMap h η t y) := by
  rw [physDiv_def, sigmaDiv_def, dxScalar_sigma_pullback hu_ref hh hη hd hu_eq,
    dzScalar_sigma_pullback hw_ref hh hη hd hw_eq]

/-- Full convective / material derivative pullback law in $\sigma$-coordinates:
$\partial_t f + u \partial_x f + w \partial_z f =
\partial_{t^*} g + u \partial_{x^*} g + w_\sigma \partial_\sigma g =
\partial_{t^*} g + \partial_t \sigma\,\partial_\sigma g + \mathbf{u} \cdot \nabla_\sigma g$. -/
theorem physConvective_sigma_pullback {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {u w f u_ref w_ref g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, sigmaCoordMap h η t y))
    (hη_t : DifferentiableAt ℝ (fun τ ↦ η τ (y 0)) t)
    (hh : DifferentiableAt ℝ h (y 0)) (hη : DifferentiableAt ℝ (η t) (y 0))
    (hd : waterDepth h η t (y 0) ≠ 0)
    (hf_t_eq : ∀ᶠ τ in nhds t, f τ y = g τ (sigmaCoordMap h η τ y))
    (hf_x_eq : f t =ᶠ[nhds y] fun p ↦ g t (sigmaCoordMap h η t p))
    (hu_pt : u t y = u_ref t (sigmaCoordMap h η t y))
    (hw_pt : w t y = w_ref t (sigmaCoordMap h η t y)) :
    dtScalar f t y + physConvective u w f t y =
      sigmaConvective h η u_ref w_ref g t (sigmaCoordMap h η t y) ∧
    sigmaConvective h η u_ref w_ref g t (sigmaCoordMap h η t y) =
      dtScalar g t (sigmaCoordMap h η t y) +
        sigmaDerivT h η t (sigmaCoordMap h η t y 0) (sigmaCoordMap h η t y 1) *
          dzScalar g t (sigmaCoordMap h η t y) +
        (u_ref t (sigmaCoordMap h η t y) * sigmaGrad h η g t (sigmaCoordMap h η t y) 0 +
          w_ref t (sigmaCoordMap h η t y) * sigmaGrad h η g t (sigmaCoordMap h η t y) 1) := by
  have hg_x : DifferentiableAt ℝ (g t) (sigmaCoordMap h η t y) :=
    hg.comp (sigmaCoordMap h η t y) ((differentiableAt_const t).prodMk differentiableAt_id)
  constructor
  · rw [physConvective_def, dtScalar_sigma_pullback hg hη_t hd hf_t_eq,
      dxScalar_sigma_pullback hg_x hh hη hd hf_x_eq,
      dzScalar_sigma_pullback hg_x hh hη hd hf_x_eq,
      sigmaConvective_def, sigmaVelWRef_def, hu_pt, hw_pt]
    ring
  · rw [sigmaConvective_eq_dt_add_sigmaConvectiveRef,
      sigmaConvectiveRef_eq_sigmaDerivT_add_dot_sigmaGrad]
    ring

/-- Spatial Laplacian pullback law in $\sigma$-coordinates via
`Curvilinear.secondOrder_nonConservative_pullback`. -/
theorem physLaplacian_sigma_pullback {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : ContDiffAt ℝ 2 (g t) (sigmaCoordMap h η t y))
    (hh : ContDiffAt ℝ 2 h (y 0)) (hη : ContDiffAt ℝ 2 (η t) (y 0))
    (hd : waterDepth h η t (y 0) ≠ 0)
    (hf_eq : f t =ᶠ[nhds y] fun w ↦ g t (sigmaCoordMap h η t w)) :
    physLaplacian f t y = sigmaLaplacian h η g t (sigmaCoordMap h η t y) := by
  let ξ := sigmaCoordMap h η t y
  let Ψ := sigmaCoordMap h η t
  have hΨ_c2 : ContDiffAt ℝ 2 Ψ y := contDiffAt_sigmaCoordMap hh hη hd
  have hΨ_diff : DifferentiableAt ℝ Ψ y := hΨ_c2.differentiableAt (by norm_num)
  have h0c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt
  have hh_ev : ∀ᶠ w in nhds y, DifferentiableAt ℝ h (w 0) :=
    (h0c.eventually (hh.eventually (by norm_num))).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hη_ev : ∀ᶠ w in nhds y, DifferentiableAt ℝ (η t) (w 0) :=
    (h0c.eventually (hη.eventually (by norm_num))).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hd_ev : ∀ᶠ w in nhds y, waterDepth h η t (w 0) ≠ 0 :=
    (continuousAt_waterDepth_coord0 hh.continuousAt hη.continuousAt).eventually_ne hd
  have hg_ev : ∀ᶠ w in nhds y, DifferentiableAt ℝ (g t) (Ψ w) :=
    (hΨ_c2.continuousAt.eventually (hg.eventually (by norm_num))).mono fun _ hw ↦
      hw.differentiableAt (by norm_num)
  have hΨ1_c2 : ContDiffAt ℝ 2 (fun w ↦ Ψ w 1) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hΨ_c2
  have hg0_d := Curvilinear.differentiableAt_partialDeriv hg 0
  have hg1_d := Curvilinear.differentiableAt_partialDeriv hg 1
  have hg0Ψ : DifferentiableAt ℝ (fun w ↦ Curvilinear.partialDeriv 0 (g t) (Ψ w)) y :=
    hg0_d.comp y hΨ_diff
  have hg1Ψ : DifferentiableAt ℝ (fun w ↦ Curvilinear.partialDeriv 1 (g t) (Ψ w)) y :=
    hg1_d.comp y hΨ_diff
  have h00_all : ∀ w, Curvilinear.partialDeriv 0 (fun z ↦ Ψ z 0) w = 1 := fun w ↦ by
    change Curvilinear.partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) w = 1
    rw [Curvilinear.partialDeriv_coord 0 0 w]; simp
  have h10_all : ∀ w, Curvilinear.partialDeriv 1 (fun z ↦ Ψ z 0) w = 0 := fun w ↦ by
    change Curvilinear.partialDeriv 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) w = 0
    rw [Curvilinear.partialDeriv_coord 1 0 w]; simp
  have hpd0_eq : Curvilinear.partialDeriv 0 (f t) =ᶠ[nhds y] fun w ↦
      Curvilinear.partialDeriv 0 (g t) (Ψ w) +
        Curvilinear.partialDeriv 1 (g t) (Ψ w) *
          Curvilinear.partialDeriv 0 (fun z ↦ Ψ z 1) w := by
    filter_upwards [hf_eq.eventually_nhds, hg_ev, hh_ev, hη_ev, hd_ev] with w hwf hwg hwh hwη hwd
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hwf 0,
      Curvilinear.partialDeriv_comp hwg (differentiableAt_sigmaCoordMap hwh hwη hwd) 0,
      Fin.sum_univ_two, h00_all w, mul_one]
  have hpd1_eq : Curvilinear.partialDeriv 1 (f t) =ᶠ[nhds y] fun w ↦
      Curvilinear.partialDeriv 1 (g t) (Ψ w) *
        Curvilinear.partialDeriv 1 (fun z ↦ Ψ z 1) w := by
    filter_upwards [hf_eq.eventually_nhds, hg_ev, hh_ev, hη_ev, hd_ev] with w hwf hwg hwh hwη hwd
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hwf 1,
      Curvilinear.partialDeriv_comp hwg (differentiableAt_sigmaCoordMap hwh hwη hwd) 1,
      Fin.sum_univ_two, h10_all w, mul_zero, zero_add]
  have hh_d := hh.differentiableAt (by norm_num)
  have hη_d := hη.differentiableAt (by norm_num)
  have hΨ_pd01 : Curvilinear.partialDeriv 0 (fun w ↦ Ψ w 1) y =
      sigmaDerivX h η t (ξ 0) (ξ 1) := by
    simpa [ξ, Ψ] using partialDeriv_sigmaCoordMap_one hh_d hη_d hd 0
  have hΨ_pd11 : Curvilinear.partialDeriv 1 (fun w ↦ Ψ w 1) y = sigmaDerivZ h η t (ξ 0) := by
    simpa [ξ, Ψ] using partialDeriv_sigmaCoordMap_one hh_d hη_d hd 1
  have h00_1 : Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 (fun w ↦ Ψ w 1)) y =
      sigmaDerivXX h η t (ξ 0) (ξ 1) := by
    simpa [ξ, Ψ, toPhys2D_eta] using sigmaDerivXX_eq_partialDeriv (x := y 0) (z := y 1) hh hη hd
  have h11_1 :
      Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 (fun w ↦ Ψ w 1)) y = 0 := by
    have hcongr : Curvilinear.partialDeriv 1 (fun w ↦ Ψ w 1) =ᶠ[nhds y]
        fun w ↦ sigmaDerivZ h η t (w 0) := by
      filter_upwards [hh_ev, hη_ev, hd_ev] with w hwh hwη hwd
      exact partialDeriv_sigmaCoordMap_one hwh hwη hwd 1
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hcongr 1]
    exact partialDeriv_coord0_comp (g := fun x ↦ (waterDepth h η t x)⁻¹)
      ((differentiableAt_waterDepth hh_d hη_d).fun_inv hd) 1
  have hdxx : Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 (f t)) y =
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 (g t)) ξ +
        2 * sigmaDerivX h η t (ξ 0) (ξ 1) *
          Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 (g t)) ξ +
        (sigmaDerivX h η t (ξ 0) (ξ 1)) ^ 2 *
          Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 (g t)) ξ +
        sigmaDerivXX h η t (ξ 0) (ξ 1) * Curvilinear.partialDeriv 1 (g t) ξ := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hpd0_eq 0,
      Curvilinear.partialDeriv_add hg0Ψ
        (hg1Ψ.fun_mul (Curvilinear.differentiableAt_partialDeriv hΨ1_c2 0)) 0,
      Curvilinear.partialDeriv_mul hg1Ψ (Curvilinear.differentiableAt_partialDeriv hΨ1_c2 0) 0,
      Curvilinear.partialDeriv_comp hg0_d hΨ_diff 0,
      Curvilinear.partialDeriv_comp hg1_d hΨ_diff 0,
      Fin.sum_univ_two, Fin.sum_univ_two, h00_all y, hΨ_pd01, h00_1,
      Curvilinear.partialDeriv_comm hg 0 1]; ring
  have hdzz : Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 (f t)) y =
      (sigmaDerivZ h η t (ξ 0)) ^ 2 *
        Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 (g t)) ξ := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hpd1_eq 1,
      Curvilinear.partialDeriv_mul hg1Ψ (Curvilinear.differentiableAt_partialDeriv hΨ1_c2 1) 1,
      Curvilinear.partialDeriv_comp hg1_d hΨ_diff 1,
      Fin.sum_univ_two, h10_all y, hΨ_pd11, h11_1]; ring
  have hsecf := second_scalar_eq_partialDeriv f t y
  have hsecg := second_scalar_eq_partialDeriv g t ξ
  have hpdg : Curvilinear.partialDeriv 1 (g t) ξ = dzScalar g t ξ := rfl
  rw [physLaplacian_def, sigmaLaplacian_def, hsecf.1, hsecf.2.1, hdxx, hdzz,
    ← hsecg.1, ← hsecg.2.1, ← hsecg.2.2.1, hpdg]; dsimp only [ξ]; ring

end SigmaOperators

end Papers.arxiv_2411_14977

end
