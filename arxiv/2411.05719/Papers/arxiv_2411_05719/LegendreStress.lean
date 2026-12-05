module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 1: Legendre Transforms for Moments", arXiv:2411.05719v1,
   https://arxiv.org/abs/2411.05719. Original paper copyright (c) 2024 Allan McRobie, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreDuality
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Legendre Transforms for Stress Functions and 4D Bivector Pushforwards

Formalizes Sections 2 and 3 of Allan McRobie, *"A Complete Graphic Statics for Rigid-Jointed 3D
Frames. Part 1: Legendre Transforms for Moments"* (`arXiv:2411.05719v1`):

* **Section 2 (Legendre Transform for Stress Functions)**:
  - `legendreDualAt`, `stressDualOfInv`, and `hasGradientAt_stressDualOfInv`: for any
    differentiable function `f : E → ℝ` and any differentiable local right-inverse `xInv` of
    `gradient f` at `ξ₀`, the dual stress function `φ ξ = ⟪ξ, xInv ξ⟫_ℝ - f (xInv ξ)` satisfies
    `HasGradientAt φ (xInv ξ₀) ξ₀` and `f (xInv ξ₀) + φ ξ₀ = ⟪ξ₀, xInv ξ₀⟫_ℝ`.
  - `fenchelConjugate_gradient_eq_legendreDualAt`: connection to `TauCeti.fenchelConjugate` for
    globally differentiable strictly convex potentials.
  - `airyStress` (2D Airy stress tensor, symmetry `airyStress_transpose`, equilibrium
    `airyStress_div_eq_zero`) and `maxwellStress` (3D Maxwell/Rankine cofactor Hessian stress
    tensor, symmetry `maxwellStress_transpose`, equilibrium `maxwellStress_div_eq_zero`).
* **Section 3 (4D Extended Space, Bivector Expansion, and Surface-Patch Integration)**:
  - Canonical spaces `Space3 := EuclideanSpace ℝ (Fin 3)`, `Space4 := EuclideanSpace ℝ (Fin 4)`,
    standard orthonormal basis `(h, i, j, k)`, cross product `cross3`, and exterior bivector space
    `Bivector4 := ⋀[ℝ]^2 Space4` with the six basis planes `bivJK`, `bivKI`, `bivIJ`, `bivIH`,
    `bivJH`, `bivKH`, normed by `bivectorEquiv6 : Bivector4 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6)`.
  - `legendreDualValue` (`Φ x = ⟪gradient f x, x⟫_ℝ - f x`), exact graph differential
    `hasFDerivAt_legendreDualValue` (`DΦ(x)(dx) = ⟪x, D(∇f)(x)(dx)⟫_ℝ`), vanishing vertical
    derivative `∂ξ/∂f = 0`, 4D pushforward `legendrePushforward4`, six-component bivector
    expansion `wedge4_legendrePushforward4_eq`, force and origin-moment identifications
    `forceVecOfBivector_legendrePushforward4` and `totalMomentVecOfBivector_legendrePushforward4`,
    and finite surface-patch integration.

## Main declarations

* `Papers.arxiv_2411_05719.legendreDualAt`, `Papers.arxiv_2411_05719.stressDualOfInv`,
  `Papers.arxiv_2411_05719.hasGradientAt_stressDualOfInv`,
  `Papers.arxiv_2411_05719.fenchelConjugate_gradient_eq_legendreDualAt`
* `Papers.arxiv_2411_05719.airyStress`, `Papers.arxiv_2411_05719.airyStress_transpose`,
  `Papers.arxiv_2411_05719.airyStress_div_eq_zero`,
  `Papers.arxiv_2411_05719.maxwellStress`, `Papers.arxiv_2411_05719.maxwellStress_transpose`,
  `Papers.arxiv_2411_05719.maxwellStress_div_eq_zero`
* `Papers.arxiv_2411_05719.Space3`, `Papers.arxiv_2411_05719.Space4`,
  `Papers.arxiv_2411_05719.Bivector4`, `Papers.arxiv_2411_05719.cross3`,
  `Papers.arxiv_2411_05719.wedge4`, `Papers.arxiv_2411_05719.forceVecOfBivector`,
  `Papers.arxiv_2411_05719.totalMomentVecOfBivector`,
  `Papers.arxiv_2411_05719.momentBivectorOfVec`,
  `Papers.arxiv_2411_05719.bivectorEquiv6`
* `Papers.arxiv_2411_05719.hasFDerivAt_legendreDualValue`,
  `Papers.arxiv_2411_05719.legendrePushforward4`,
  `Papers.arxiv_2411_05719.wedge4_legendrePushforward4_eq`,
  `Papers.arxiv_2411_05719.forceVecOfBivector_legendrePushforward4`,
  `Papers.arxiv_2411_05719.totalMomentVecOfBivector_legendrePushforward4`,
  `Papers.arxiv_2411_05719.forceVecOfBivector_integral_patch`,
  `Papers.arxiv_2411_05719.totalMomentVecOfBivector_integral_patch`

## Source correspondence

* `main.tex` (`arXiv:2411.05719v1`):
  - Section 2 (Eqs. (1)–(2)): Legendre transform, Airy/Rankine stress tensors.
  - Section 3: 4D mapping `(f, x, y, z) ↦ (φ, ξ, η, ζ)`, bivector expansion,
    force and moment projections, finite surface-patch integration.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2411_05719

/-! ### Section 2: Legendre Transform for Stress Functions -/

section LegendreTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre dual value `⟪ξ, x⟫_ℝ - f x` at primal point `x` and dual coordinate `ξ`. -/
def legendreDualAt (f : E → ℝ) (x ξ : E) : ℝ := ⟪ξ, x⟫_ℝ - f x

/-- Definitional unfolding of `legendreDualAt`. -/
theorem legendreDualAt_def (f : E → ℝ) (x ξ : E) :
    legendreDualAt f x ξ = ⟪ξ, x⟫_ℝ - f x := rfl

/-- Symmetric Legendre identity `f x + legendreDualAt f x ξ = ⟪ξ, x⟫_ℝ`. -/
@[simp, grind =]
theorem add_legendreDualAt (f : E → ℝ) (x ξ : E) :
    f x + legendreDualAt f x ξ = ⟪ξ, x⟫_ℝ := by
  rw [legendreDualAt_def]; ring

/-- Dual stress function `φ ξ = ⟪ξ, xInv ξ⟫_ℝ - f (xInv ξ)` induced by a primal inverse map
`xInv : E → E`. -/
def stressDualOfInv (f : E → ℝ) (xInv : E → E) (ξ : E) : ℝ :=
  legendreDualAt f (xInv ξ) ξ

/-- Definitional unfolding of `stressDualOfInv`. -/
theorem stressDualOfInv_def (f : E → ℝ) (xInv : E → E) (ξ : E) :
    stressDualOfInv f xInv ξ = ⟪ξ, xInv ξ⟫_ℝ - f (xInv ξ) := rfl

/-- Symmetric primal-dual energy identity `f (xInv ξ) + stressDualOfInv f xInv ξ = ⟪ξ, xInv ξ⟫_ℝ`.
-/
@[simp, grind =]
theorem add_stressDualOfInv (f : E → ℝ) (xInv : E → E) (ξ : E) :
    f (xInv ξ) + stressDualOfInv f xInv ξ = ⟪ξ, xInv ξ⟫_ℝ :=
  add_legendreDualAt f (xInv ξ) ξ

/-- **Legendre gradient reciprocity**: if `f` has gradient `ξ₀` at `xInv ξ₀` and
`xInv` is Fréchet differentiable at `ξ₀`, then `stressDualOfInv f xInv` has gradient `xInv ξ₀` at
`ξ₀` (the derivative of `xInv` cancels identically). -/
theorem hasGradientAt_stressDualOfInv [CompleteSpace E] {f : E → ℝ} {xInv : E → E} {ξ₀ : E}
    (hf : HasGradientAt f ξ₀ (xInv ξ₀)) (hx : DifferentiableAt ℝ xInv ξ₀) :
    HasGradientAt (stressDualOfInv f xInv) (xInv ξ₀) ξ₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : HasFDerivAt (fun ξ : E ↦ ξ) (ContinuousLinearMap.id ℝ E) ξ₀ := hasFDerivAt_id ξ₀
  have hinner : HasFDerivAt (fun ξ : E ↦ ⟪ξ, xInv ξ⟫_ℝ)
      ((toDual ℝ E (xInv ξ₀)).comp (ContinuousLinearMap.id ℝ E) +
        (toDual ℝ E ξ₀).comp (fderiv ℝ xInv ξ₀)) ξ₀ := by
    have hp := hid.inner ℝ hx.hasFDerivAt
    refine hp.congr_fderiv ?_
    ext h
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, toDual_apply_apply]
    rw [real_inner_comm (xInv ξ₀) h]
    ring
  have hfcomp : HasFDerivAt (fun ξ ↦ f (xInv ξ))
      ((toDual ℝ E ξ₀).comp (fderiv ℝ xInv ξ₀)) ξ₀ :=
    hf.hasFDerivAt.comp ξ₀ hx.hasFDerivAt
  have hsub := hinner.sub hfcomp
  refine hsub.congr_fderiv ?_
  ext h
  rw [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  ring

/-- Under `HasGradientAt f ξ₀ (xInv ξ₀)` and differentiability of `xInv` at `ξ₀`,
`gradient (stressDualOfInv f xInv) ξ₀ = xInv ξ₀`. -/
theorem gradient_stressDualOfInv [CompleteSpace E] {f : E → ℝ} {xInv : E → E} {ξ₀ : E}
    (hf : HasGradientAt f ξ₀ (xInv ξ₀)) (hx : DifferentiableAt ℝ xInv ξ₀) :
    gradient (stressDualOfInv f xInv) ξ₀ = xInv ξ₀ :=
  (hasGradientAt_stressDualOfInv hf hx).gradient

/-- **Bridge to global convex Legendre–Fenchel duality**: for a globally differentiable strictly
convex function `f : E → ℝ`, the real Fenchel conjugate at `gradient f x` equals
`legendreDualAt f x (gradient f x)`. -/
theorem fenchelConjugate_gradient_eq_legendreDualAt [CompleteSpace E] {f : E → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f) (x : E) :
    (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) (gradient f x)).toReal =
      legendreDualAt f x (gradient f x) := by
  have heq := (hf.fenchelConjugate_eq_iff_gradient_eq (hd x)).mpr rfl
  rw [heq, EReal.toReal_coe, legendreDualAt_def, real_inner_comm]

end LegendreTransform

/-! ### 2D Airy and 3D Maxwell/Rankine Stress Tensors -/

section StressTensors

/-- Canonical 2D Euclidean body/stress space. -/
abbrev Space2 := EuclideanSpace ℝ (Fin 2)

/-- Canonical 3D Euclidean body/stress space. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- Canonical 4D extended body/stress space `(h, i, j, k)`. -/
abbrev Space4 := EuclideanSpace ℝ (Fin 4)

/-- Standard orthonormal basis `(e₀, e₁)` of `Space2`. -/
def stdBasis2 : Module.Basis (Fin 2) ℝ Space2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- Standard orthonormal basis `(i, j, k)` of `Space3`. -/
def stdBasis3 : Module.Basis (Fin 3) ℝ Space3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- Standard orthonormal basis `(h, i, j, k)` of `Space4`. -/
def stdBasis4 : Module.Basis (Fin 4) ℝ Space4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

@[simp] theorem stdBasis2_apply (m : Fin 2) :
    stdBasis2 m = EuclideanSpace.basisFun (Fin 2) ℝ m := rfl

@[simp] theorem stdBasis3_apply (m : Fin 3) :
    stdBasis3 m = EuclideanSpace.basisFun (Fin 3) ℝ m := rfl

@[simp] theorem stdBasis4_apply (m : Fin 4) :
    stdBasis4 m = EuclideanSpace.basisFun (Fin 4) ℝ m := rfl

/-- Standard orthonormal coordinate `m` of `v : Space3`. -/
theorem stdBasis3_coord (v : Space3) (m : Fin 3) :
    stdBasis3.coord m v = v.ofLp m := by
  change (EuclideanSpace.basisFun (Fin 3) ℝ).repr v m = v.ofLp m
  rfl

/-- Standard orthonormal coordinate `m` of `v : Space4`. -/
theorem stdBasis4_coord (v : Space4) (m : Fin 4) :
    stdBasis4.coord m v = v.ofLp m := by
  change (EuclideanSpace.basisFun (Fin 4) ℝ).repr v m = v.ofLp m
  rfl

/-- Standard orthonormal representation `m` of `v : Space4`. -/
@[simp] theorem stdBasis4_repr (v : Space4) (m : Fin 4) :
    stdBasis4.repr v m = v.ofLp m := rfl

/-- Coordinate `m` of `stdBasis4 i`. -/
theorem stdBasis4_ofLp (i m : Fin 4) :
    (stdBasis4 i).ofLp m = if m = i then (1 : ℝ) else 0 := by
  rw [stdBasis4_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Second-order partial derivative `∂²f / ∂x_i ∂x_j` on `EuclideanSpace ℝ (Fin n)`. -/
def hessianEntry {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin n) ℝ j)) x
    (EuclideanSpace.basisFun (Fin n) ℝ i)

private theorem hessianEntry_eq_sndFDeriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    hessianEntry f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ j)
  have hcomp : HasFDerivAt (fun y ↦ ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x hfd.hasFDerivAt
  rw [hessianEntry]
  exact congrArg (fun L ↦ L (EuclideanSpace.basisFun (Fin n) ℝ i)) hcomp.fderiv

/-- **2D Airy stress tensor** of a stress function `f : Space2 → ℝ`:
`σ₀₀ = ∂²f/∂y²`, `σ₀₁ = σ₁₀ = -∂²f/∂x∂y`, `σ₁₁ = ∂²f/∂x²`. -/
def airyStress (f : Space2 → ℝ) (x : Space2) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![hessianEntry f x 1 1, -hessianEntry f x 0 1],
    ![-hessianEntry f x 1 0, hessianEntry f x 0 0]]

/-- Symmetry of the 2D Airy stress tensor at any `C²` point. -/
theorem airyStress_transpose {f : Space2 → ℝ} {x : Space2} (hf : ContDiffAt ℝ 2 f x) :
    (airyStress f x)ᵀ = airyStress f x := by
  have hsymm : hessianEntry f x 0 1 = hessianEntry f x 1 0 := by
    rw [hessianEntry_eq_sndFDeriv hf, hessianEntry_eq_sndFDeriv hf]
    exact hf.isSymmSndFDerivAt (by norm_num)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  ext i j
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [airyStress, hsymm]

private theorem fderiv_hessianEntry_comm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 3 f x) (a b c : Fin n) :
    fderiv ℝ (fun y ↦ hessianEntry f y a b) x (EuclideanSpace.basisFun (Fin n) ℝ c) =
      fderiv ℝ (fun y ↦ hessianEntry f y c b) x (EuclideanSpace.basisFun (Fin n) ℝ a) := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin n) ℝ b)
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ b)).contDiff.contDiffAt.comp
      x h1
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq (u v : Fin n) :
      fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun (Fin n) ℝ v)) x
        (EuclideanSpace.basisFun (Fin n) ℝ u) =
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.basisFun (Fin n) ℝ u)
          (EuclideanSpace.basisFun (Fin n) ℝ v) := by
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ v)
    have hc : HasFDerivAt (fun y ↦ ev (fderiv ℝ g y)) (ev.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    exact congrArg (fun L ↦ L (EuclideanSpace.basisFun (Fin n) ℝ u)) hc.fderiv
  change fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun (Fin n) ℝ a)) x
      (EuclideanSpace.basisFun (Fin n) ℝ c) =
    fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun (Fin n) ℝ c)) x
      (EuclideanSpace.basisFun (Fin n) ℝ a)
  rw [heq c a, heq a c]
  exact hg.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.basisFun (Fin n) ℝ c) (EuclideanSpace.basisFun (Fin n) ℝ a)

private theorem differentiableAt_hessianEntry {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 3 f x) (a b : Fin n) :
    DifferentiableAt ℝ (fun y ↦ hessianEntry f y a b) x := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin n) ℝ b)
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ b)).contDiff.contDiffAt.comp
      x h1
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (m := 1) (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.basisFun (Fin n) ℝ a)).contDiff.contDiffAt.comp x h2).differentiableAt
    (by norm_num)

/-- **2D Airy stress equilibrium**: for any `C³` stress function `f`, the row divergence of
`airyStress f` vanishes identically (`∂_x σ₀₀ + ∂_y σ₀₁ = 0` and `∂_x σ₁₀ + ∂_y σ₁₁ = 0`). -/
theorem airyStress_div_eq_zero {f : Space2 → ℝ} {x : Space2} (hf : ContDiffAt ℝ 3 f x)
    (i : Fin 2) :
    ∑ j : Fin 2, fderiv ℝ (fun y ↦ airyStress f y i j) x
      (EuclideanSpace.basisFun (Fin 2) ℝ j) = 0 := by
  have hcomm := fderiv_hessianEntry_comm hf
  rw [Fin.sum_univ_two]
  fin_cases i
  · dsimp
    have hrow0 : (fun y ↦ airyStress f y 0 0) = (fun y ↦ hessianEntry f y 1 1) := rfl
    have hrow1 : (fun y ↦ airyStress f y 0 1) = (fun y ↦ -hessianEntry f y 0 1) := rfl
    rw [hrow0, hrow1]
    have hneg : fderiv ℝ (fun y ↦ -hessianEntry f y 0 1) x (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
        -fderiv ℝ (fun y ↦ hessianEntry f y 0 1) x (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
      change fderiv ℝ (-fun y ↦ hessianEntry f y 0 1) x _ = _
      rw [fderiv_neg]; rfl
    rw [hneg, hcomm 1 1 0, add_neg_cancel]
  · dsimp
    have hrow0 : (fun y ↦ airyStress f y 1 0) = (fun y ↦ -hessianEntry f y 1 0) := rfl
    have hrow1 : (fun y ↦ airyStress f y 1 1) = (fun y ↦ hessianEntry f y 0 0) := rfl
    rw [hrow0, hrow1]
    have hneg : fderiv ℝ (fun y ↦ -hessianEntry f y 1 0) x (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        -fderiv ℝ (fun y ↦ hessianEntry f y 1 0) x (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
      change fderiv ℝ (-fun y ↦ hessianEntry f y 1 0) x _ = _
      rw [fderiv_neg]; rfl
    rw [hneg, hcomm 0 0 1, neg_add_cancel]

/-- **3D Maxwell/Rankine stress tensor** at `x : Space3`: the adjugate (cofactor matrix transpose)
of the Hessian matrix `i j ↦ hessianEntry f x i j`. -/
def maxwellStress (f : Space3 → ℝ) (x : Space3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.adjugate (Matrix.of fun i j : Fin 3 ↦ hessianEntry f x i j)

/-- Symmetry of the 3D Maxwell/Rankine stress tensor at any `C²` point. -/
theorem maxwellStress_transpose {f : Space3 → ℝ} {x : Space3} (hf : ContDiffAt ℝ 2 f x) :
    (maxwellStress f x)ᵀ = maxwellStress f x := by
  rw [maxwellStress, Matrix.adjugate_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply,
    hessianEntry_eq_sndFDeriv hf j i, hessianEntry_eq_sndFDeriv hf i j]
  exact hf.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem fderiv_det2 {f : Space3 → ℝ} {x : Space3} (hf : ContDiffAt ℝ 3 f x)
    (a b c d u v w p q : Fin 3) :
    fderiv ℝ (fun y ↦ hessianEntry f y a b * hessianEntry f y c d -
        hessianEntry f y u v * hessianEntry f y w p) x
      (EuclideanSpace.basisFun (Fin 3) ℝ q) =
      (fderiv ℝ (fun y ↦ hessianEntry f y a b) x (EuclideanSpace.basisFun (Fin 3) ℝ q) *
          hessianEntry f x c d +
        hessianEntry f x a b *
          fderiv ℝ (fun y ↦ hessianEntry f y c d) x (EuclideanSpace.basisFun (Fin 3) ℝ q)) -
      (fderiv ℝ (fun y ↦ hessianEntry f y u v) x (EuclideanSpace.basisFun (Fin 3) ℝ q) *
          hessianEntry f x w p +
        hessianEntry f x u v *
          fderiv ℝ (fun y ↦ hessianEntry f y w p) x (EuclideanSpace.basisFun (Fin 3) ℝ q)) := by
  have hsub := ((differentiableAt_hessianEntry hf a b).hasFDerivAt.mul
    (differentiableAt_hessianEntry hf c d).hasFDerivAt).sub
    ((differentiableAt_hessianEntry hf u v).hasFDerivAt.mul
      (differentiableAt_hessianEntry hf w p).hasFDerivAt)
  change (fderiv ℝ
    (((fun y ↦ hessianEntry f y a b) * fun y ↦ hessianEntry f y c d) -
      (fun y ↦ hessianEntry f y u v) * fun y ↦ hessianEntry f y w p) x)
    (EuclideanSpace.basisFun (Fin 3) ℝ q) = _
  rw [hsub.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem maxwellStress_apply_entry (f : Space3 → ℝ) (y : Space3) (i j : Fin 3) :
    maxwellStress f y i j =
      ![![hessianEntry f y 1 1 * hessianEntry f y 2 2 -
            hessianEntry f y 1 2 * hessianEntry f y 2 1,
          hessianEntry f y 0 2 * hessianEntry f y 2 1 -
            hessianEntry f y 0 1 * hessianEntry f y 2 2,
          hessianEntry f y 0 1 * hessianEntry f y 1 2 -
            hessianEntry f y 0 2 * hessianEntry f y 1 1],
        ![hessianEntry f y 1 2 * hessianEntry f y 2 0 -
            hessianEntry f y 1 0 * hessianEntry f y 2 2,
          hessianEntry f y 0 0 * hessianEntry f y 2 2 -
            hessianEntry f y 0 2 * hessianEntry f y 2 0,
          hessianEntry f y 0 2 * hessianEntry f y 1 0 -
            hessianEntry f y 0 0 * hessianEntry f y 1 2],
        ![hessianEntry f y 1 0 * hessianEntry f y 2 1 -
            hessianEntry f y 1 1 * hessianEntry f y 2 0,
          hessianEntry f y 0 1 * hessianEntry f y 2 0 -
            hessianEntry f y 0 0 * hessianEntry f y 2 1,
          hessianEntry f y 0 0 * hessianEntry f y 1 1 -
            hessianEntry f y 0 1 * hessianEntry f y 1 0]] i j := by
  rw [maxwellStress, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **3D Maxwell/Rankine stress equilibrium**: for any `C³` stress function `f`, the row divergence
of `maxwellStress f` vanishes identically (`∑ j, ∂_j (maxwellStress f)_ij = 0`). -/
theorem maxwellStress_div_eq_zero {f : Space3 → ℝ} {x : Space3} (hf : ContDiffAt ℝ 3 f x)
    (i : Fin 3) :
    ∑ j : Fin 3, fderiv ℝ (fun y ↦ maxwellStress f y i j) x
      (EuclideanSpace.basisFun (Fin 3) ℝ j) = 0 := by
  have h2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hsymm (a b : Fin 3) : hessianEntry f x a b = hessianEntry f x b a := by
    rw [hessianEntry_eq_sndFDeriv h2, hessianEntry_eq_sndFDeriv h2]
    exact h2.isSymmSndFDerivAt (by norm_num)
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  have hcomm := fderiv_hessianEntry_comm hf
  have h02 := hsymm 2 0
  have h12 := hsymm 2 1
  have h01 := hsymm 1 0
  rw [Fin.sum_univ_three]
  simp_rw [maxwellStress_apply_entry]
  fin_cases i
  · change fderiv ℝ (fun y ↦ hessianEntry f y 1 1 * hessianEntry f y 2 2 -
        hessianEntry f y 1 2 * hessianEntry f y 2 1) x (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
      fderiv ℝ (fun y ↦ hessianEntry f y 0 2 * hessianEntry f y 2 1 -
        hessianEntry f y 0 1 * hessianEntry f y 2 2) x (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
      fderiv ℝ (fun y ↦ hessianEntry f y 0 1 * hessianEntry f y 1 2 -
        hessianEntry f y 0 2 * hessianEntry f y 1 1) x (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0
    rw [fderiv_det2 hf, fderiv_det2 hf, fderiv_det2 hf, h12,
      hcomm 1 1 0, hcomm 2 2 0, hcomm 1 2 0, hcomm 2 1 0,
      hcomm 2 1 1, hcomm 2 2 1, hcomm 1 1 2, hcomm 1 2 2]
    ring
  · change fderiv ℝ (fun y ↦ hessianEntry f y 1 2 * hessianEntry f y 2 0 -
        hessianEntry f y 1 0 * hessianEntry f y 2 2) x (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
      fderiv ℝ (fun y ↦ hessianEntry f y 0 0 * hessianEntry f y 2 2 -
        hessianEntry f y 0 2 * hessianEntry f y 2 0) x (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
      fderiv ℝ (fun y ↦ hessianEntry f y 0 2 * hessianEntry f y 1 0 -
        hessianEntry f y 0 0 * hessianEntry f y 1 2) x (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0
    rw [fderiv_det2 hf, fderiv_det2 hf, fderiv_det2 hf, h02, h01,
      hcomm 1 2 0, hcomm 2 0 0, hcomm 1 0 0, hcomm 2 2 0,
      hcomm 2 2 1, hcomm 2 0 1, hcomm 1 0 2, hcomm 1 2 2]
    ring
  · change fderiv ℝ (fun y ↦ hessianEntry f y 1 0 * hessianEntry f y 2 1 -
        hessianEntry f y 1 1 * hessianEntry f y 2 0) x (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
      fderiv ℝ (fun y ↦ hessianEntry f y 0 1 * hessianEntry f y 2 0 -
        hessianEntry f y 0 0 * hessianEntry f y 2 1) x (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
      fderiv ℝ (fun y ↦ hessianEntry f y 0 0 * hessianEntry f y 1 1 -
        hessianEntry f y 0 1 * hessianEntry f y 1 0) x (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0
    rw [fderiv_det2 hf, fderiv_det2 hf, fderiv_det2 hf, h01, h02, h12,
      hcomm 1 0 0, hcomm 2 1 0, hcomm 1 1 0, hcomm 2 0 0,
      hcomm 2 0 1, hcomm 2 1 1, hcomm 1 1 2, hcomm 1 0 2]
    ring

end StressTensors

/-! ### Section 3: 4D Extended Space, Bivector Basis, and Cross Products -/

section Space4Geometry

/-- Exterior bivector space `⋀[ℝ]^2 Space4`. -/
abbrev Bivector4 := ⋀[ℝ]^2 Space4

/-- Wedge product bilinear map `Space4 →ₗ[ℝ] Space4 →ₗ[ℝ] Bivector4`. -/
def wedge4 : Space4 →ₗ[ℝ] Space4 →ₗ[ℝ] Bivector4 :=
  LinearMap.mk₂ ℝ (fun u v ↦ exteriorPower.ιMulti ℝ 2 ![u, v])
    (fun u₁ u₂ v ↦ by
      have h : (![u₁ + u₂, v] : Fin 2 → Space4) = Function.update ![u₁, v] 0 (u₁ + u₂) := by
        ext k; fin_cases k <;> rfl
      have h1 : (![u₁, v] : Fin 2 → Space4) = Function.update ![u₁, v] 0 u₁ := by
        ext k; fin_cases k <;> rfl
      have h2 : (![u₂, v] : Fin 2 → Space4) = Function.update ![u₁, v] 0 u₂ := by
        ext k; fin_cases k <;> rfl
      rw [h, (exteriorPower.ιMulti ℝ 2).map_update_add, ← h1, ← h2])
    (fun c u v ↦ by
      have h : (![c • u, v] : Fin 2 → Space4) = Function.update ![u, v] 0 (c • u) := by
        ext k; fin_cases k <;> rfl
      have h1 : (![u, v] : Fin 2 → Space4) = Function.update ![u, v] 0 u := by
        ext k; fin_cases k <;> rfl
      rw [h, (exteriorPower.ιMulti ℝ 2).map_update_smul, ← h1])
    (fun u v₁ v₂ ↦ by
      have h : (![u, v₁ + v₂] : Fin 2 → Space4) = Function.update ![u, v₁] 1 (v₁ + v₂) := by
        ext k; fin_cases k <;> rfl
      have h1 : (![u, v₁] : Fin 2 → Space4) = Function.update ![u, v₁] 1 v₁ := by
        ext k; fin_cases k <;> rfl
      have h2 : (![u, v₂] : Fin 2 → Space4) = Function.update ![u, v₁] 1 v₂ := by
        ext k; fin_cases k <;> rfl
      rw [h, (exteriorPower.ιMulti ℝ 2).map_update_add, ← h1, ← h2])
    (fun c u v ↦ by
      have h : (![u, c • v] : Fin 2 → Space4) = Function.update ![u, v] 1 (c • v) := by
        ext k; fin_cases k <;> rfl
      have h1 : (![u, v] : Fin 2 → Space4) = Function.update ![u, v] 1 v := by
        ext k; fin_cases k <;> rfl
      rw [h, (exteriorPower.ιMulti ℝ 2).map_update_smul, ← h1])

/-- Definitional unfolding of `wedge4`. -/
theorem wedge4_def (u v : Space4) :
    wedge4 u v = exteriorPower.ιMulti ℝ 2 ![u, v] := rfl

/-- `wedge4 u u = 0`. -/
@[simp, grind =]
theorem wedge4_self (u : Space4) : wedge4 u u = 0 := by
  rw [wedge4_def]
  exact (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)

/-- Skew-symmetry `wedge4 v u = -wedge4 u v`. -/
theorem wedge4_swap (u v : Space4) : wedge4 v u = -wedge4 u v := by
  have hswap : (![v, u] : Fin 2 → Space4) = ![u, v] ∘ Equiv.swap 0 1 := by
    ext k; fin_cases k <;> rfl
  rw [wedge4_def, wedge4_def, hswap,
    AlternatingMap.map_swap (exteriorPower.ιMulti ℝ 2) ![u, v] (by decide)]

/-- Standard basis vector `h = e₀` in `Space4` (the `f`/`φ` axis). -/
def hVec : Space4 := stdBasis4 0
/-- Standard basis vector `i = e₁` in `Space4`. -/
def iVec : Space4 := stdBasis4 1
/-- Standard basis vector `j = e₂` in `Space4`. -/
def jVec : Space4 := stdBasis4 2
/-- Standard basis vector `k = e₃` in `Space4`. -/
def kVec : Space4 := stdBasis4 3

/-- Canonical embedding of the `h`-axis `ℝ →ₗ[ℝ] Space4`. -/
def liftH : ℝ →ₗ[ℝ] Space4 where
  toFun c := c • hVec
  map_add' _ _ := add_smul _ _ _
  map_smul' c d := by simp [smul_smul]

/-- Canonical spatial embedding `Space3 →ₗ[ℝ] Space4` placing `(x, y, z)` in slots `(1, 2, 3)`. -/
def liftSpatial : Space3 →ₗ[ℝ] Space4 where
  toFun v := WithLp.toLp 2 ![0, v.ofLp 0, v.ofLp 1, v.ofLp 2]
  map_add' u v := by ext m; fin_cases m <;> simp
  map_smul' c u := by ext m; fin_cases m <;> simp

/-- Projection of `Space4` onto the `h`-coordinate. -/
def projH : Space4 →ₗ[ℝ] ℝ where
  toFun v := v.ofLp 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection of `Space4` onto the spatial `Space3` coordinates `(1, 2, 3)`. -/
def projSpatial : Space4 →ₗ[ℝ] Space3 where
  toFun v := WithLp.toLp 2 ![v.ofLp 1, v.ofLp 2, v.ofLp 3]
  map_add' u v := by ext m; fin_cases m <;> simp
  map_smul' c u := by ext m; fin_cases m <;> simp

@[simp, grind =] theorem liftH_apply_coord (c : ℝ) (m : Fin 4) :
    (liftH c).ofLp m = ![c, 0, 0, 0] m := by
  change c * (stdBasis4 0).ofLp m = _
  fin_cases m <;> simp

@[simp, grind =] theorem liftSpatial_apply_coord (v : Space3) (m : Fin 4) :
    (liftSpatial v).ofLp m = ![0, v.ofLp 0, v.ofLp 1, v.ofLp 2] m := by
  fin_cases m <;> rfl

@[grind =] theorem projH_apply (v : Space4) : projH v = v.ofLp 0 := rfl

@[simp, grind =] theorem projSpatial_apply_coord (v : Space4) (m : Fin 3) :
    (projSpatial v).ofLp m = ![v.ofLp 1, v.ofLp 2, v.ofLp 3] m := by
  fin_cases m <;> rfl

@[simp] theorem projH_liftH (c : ℝ) : projH (liftH c) = c := by
  change (liftH c).ofLp 0 = c
  simp
@[simp] theorem projH_liftSpatial (v : Space3) : projH (liftSpatial v) = 0 := rfl
@[simp] theorem projSpatial_liftH (c : ℝ) : projSpatial (liftH c) = 0 := by
  ext m; fin_cases m <;> simp
@[simp] theorem projSpatial_liftSpatial (v : Space3) : projSpatial (liftSpatial v) = v := by
  ext m; fin_cases m <;> simp

/-- Every `v : Space4` decomposes uniquely as `liftH (projH v) + liftSpatial (projSpatial v)`. -/
theorem eq_liftH_add_liftSpatial (v : Space4) :
    v = liftH (projH v) + liftSpatial (projSpatial v) := by
  ext m; fin_cases m <;> simp [projH_apply]

/-- Inner product on `Space4` splits into `h`-component plus spatial inner product. -/
theorem inner_space4_split (u v : Space4) :
    ⟪u, v⟫_ℝ = projH u * projH v + ⟪projSpatial u, projSpatial v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    Fin.sum_univ_three, projH_apply, projSpatial_apply_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

@[simp] theorem inner_liftSpatial (u v : Space3) :
    ⟪liftSpatial u, liftSpatial v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [inner_space4_split, projH_liftSpatial, zero_mul, zero_add,
    projSpatial_liftSpatial, projSpatial_liftSpatial]

/-- The 3D Euclidean cross product lifted to `Space3`. -/
def cross3 : Space3 →ₗ[ℝ] Space3 →ₗ[ℝ] Space3 where
  toFun u :=
    { toFun := fun v ↦ WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)
      map_add' := fun v₁ v₂ ↦ by
        ext m; change (crossProduct u.ofLp (v₁.ofLp + v₂.ofLp)) m =
          (crossProduct u.ofLp v₁.ofLp) m + (crossProduct u.ofLp v₂.ofLp) m
        rw [map_add, Pi.add_apply]
      map_smul' := fun c v ↦ by
        ext m; change (crossProduct u.ofLp (c • v.ofLp)) m =
          c * (crossProduct u.ofLp v.ofLp) m
        rw [map_smul, Pi.smul_apply, smul_eq_mul] }
  map_add' u₁ u₂ := by
    ext v m
    change (crossProduct (u₁.ofLp + u₂.ofLp) v.ofLp) m =
      (crossProduct u₁.ofLp v.ofLp) m + (crossProduct u₂.ofLp v.ofLp) m
    rw [map_add, LinearMap.add_apply, Pi.add_apply]
  map_smul' c u := by
    ext v m
    change (crossProduct (c • u.ofLp) v.ofLp) m =
      c * (crossProduct u.ofLp v.ofLp) m
    rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]

/-- Coordinate formula for `cross3 u v`. -/
@[simp, grind =]
theorem cross3_apply_coord (u v : Space3) (m : Fin 3) :
    (cross3 u v).ofLp m =
      ![u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1,
        u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2,
        u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0] m := by
  change (crossProduct u.ofLp v.ofLp) m = _
  rw [cross_apply]

@[simp] theorem cross3_self (u : Space3) : cross3 u u = 0 := by
  ext m; fin_cases m <;> simp <;> ring

/-- Anticommutativity `-cross3 u v = cross3 v u`. -/
theorem cross3_anticomm (u v : Space3) : -cross3 u v = cross3 v u := by
  ext m; fin_cases m <;> simp <;> ring

/-- Basis bivector `j ∧ k` in `Bivector4`. -/
def bivJK : Bivector4 := stdBasis4.bivector 2 3
/-- Basis bivector `k ∧ i` in `Bivector4`. -/
def bivKI : Bivector4 := stdBasis4.bivector 3 1
/-- Basis bivector `i ∧ j` in `Bivector4`. -/
def bivIJ : Bivector4 := stdBasis4.bivector 1 2
/-- Basis bivector `i ∧ h` in `Bivector4`. -/
def bivIH : Bivector4 := stdBasis4.bivector 1 0
/-- Basis bivector `j ∧ h` in `Bivector4`. -/
def bivJH : Bivector4 := stdBasis4.bivector 2 0
/-- Basis bivector `k ∧ h` in `Bivector4`. -/
def bivKH : Bivector4 := stdBasis4.bivector 3 0

/-- Identification of `bivJK` with `wedge4 jVec kVec`. -/
theorem bivJK_eq_wedge4 : bivJK = wedge4 jVec kVec := rfl
/-- Identification of `bivKI` with `wedge4 kVec iVec`. -/
theorem bivKI_eq_wedge4 : bivKI = wedge4 kVec iVec := rfl
/-- Identification of `bivIJ` with `wedge4 iVec jVec`. -/
theorem bivIJ_eq_wedge4 : bivIJ = wedge4 iVec jVec := rfl
/-- Identification of `bivIH` with `wedge4 iVec hVec`. -/
theorem bivIH_eq_wedge4 : bivIH = wedge4 iVec hVec := rfl
/-- Identification of `bivJH` with `wedge4 jVec hVec`. -/
theorem bivJH_eq_wedge4 : bivJH = wedge4 jVec hVec := rfl
/-- Identification of `bivKH` with `wedge4 kVec hVec`. -/
theorem bivKH_eq_wedge4 : bivKH = wedge4 kVec hVec := rfl

/-- The `Force` 3-vector extracted from the `(j∧k, k∧i, i∧j)` components of a 4D bivector. -/
def forceVecOfBivector : Bivector4 →ₗ[ℝ] Space3 where
  toFun α := WithLp.toLp 2
    ![stdBasis4.bivectorCoord 2 3 (by decide) α,
      -(stdBasis4.bivectorCoord 1 3 (by decide) α),
      stdBasis4.bivectorCoord 1 2 (by decide) α]
  map_add' α β := by
    ext m
    fin_cases m <;> simp [map_add]; ring
  map_smul' c α := by
    ext m
    fin_cases m <;> simp [map_smul]

/-- The `Total Moment` 3-vector extracted from the `(i∧h, j∧h, k∧h)` components of a 4D bivector. -/
def totalMomentVecOfBivector : Bivector4 →ₗ[ℝ] Space3 where
  toFun α := WithLp.toLp 2
    ![-(stdBasis4.bivectorCoord 0 1 (by decide) α),
      -(stdBasis4.bivectorCoord 0 2 (by decide) α),
      -(stdBasis4.bivectorCoord 0 3 (by decide) α)]
  map_add' α β := by
    ext m
    fin_cases m <;> simp [map_add] <;> ring
  map_smul' c α := by
    ext m
    fin_cases m <;> simp [map_smul]

/-- Embedding a 3D moment vector `(mx, my, mz)` into `Bivector4` as
`mx • (i ∧ h) + my • (j ∧ h) + mz • (k ∧ h)`. -/
def momentBivectorOfVec : Space3 →ₗ[ℝ] Bivector4 where
  toFun m := m.ofLp 0 • bivIH + m.ofLp 1 • bivJH + m.ofLp 2 • bivKH
  map_add' m₁ m₂ := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c m := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

/-- Embedding a 3D force vector `(fx, fy, fz)` into `Bivector4` as
`fx • (j ∧ k) + fy • (k ∧ i) + fz • (i ∧ j)`. -/
def forceBivectorOfVec : Space3 →ₗ[ℝ] Bivector4 where
  toFun f := f.ofLp 0 • bivJK + f.ofLp 1 • bivKI + f.ofLp 2 • bivIJ
  map_add' f₁ f₂ := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c f := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

/-- Canonical linear equivalence `Bivector4 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6)` matching the
six `(j∧k, k∧i, i∧j, i∧h, j∧h, k∧h)` coordinates. -/
def bivectorEquiv6 : Bivector4 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun α := WithLp.toLp 2
    ![stdBasis4.bivectorCoord 2 3 (by decide) α,
      -(stdBasis4.bivectorCoord 1 3 (by decide) α),
      stdBasis4.bivectorCoord 1 2 (by decide) α,
      -(stdBasis4.bivectorCoord 0 1 (by decide) α),
      -(stdBasis4.bivectorCoord 0 2 (by decide) α),
      -(stdBasis4.bivectorCoord 0 3 (by decide) α)]
  invFun v :=
    v.ofLp 0 • bivJK + v.ofLp 1 • bivKI + v.ofLp 2 • bivIJ +
    v.ofLp 3 • bivIH + v.ofLp 4 • bivJH + v.ofLp 5 • bivKH
  map_add' α β := by
    ext m
    fin_cases m <;> simp [map_add] <;> ring
  map_smul' c α := by
    ext m
    fin_cases m <;> simp [map_smul]
  left_inv α := by
    apply stdBasis4.ext_bivectorCoord <;>
      simp [bivJK, bivKI, bivIJ, bivIH, bivJH, bivKH]
  right_inv v := by
    ext m
    fin_cases m <;>
      simp [bivJK, bivKI, bivIJ, bivIH, bivJH, bivKH]

@[simp, grind =] theorem forceVecOfBivector_coord (α : Bivector4) (m : Fin 3) :
    (forceVecOfBivector α).ofLp m = ![
      stdBasis4.bivectorCoord 2 3 (by decide) α,
      -(stdBasis4.bivectorCoord 1 3 (by decide) α),
      stdBasis4.bivectorCoord 1 2 (by decide) α] m := by
  fin_cases m <;> rfl

@[simp, grind =] theorem totalMomentVecOfBivector_coord (α : Bivector4) (m : Fin 3) :
    (totalMomentVecOfBivector α).ofLp m = ![
      -(stdBasis4.bivectorCoord 0 1 (by decide) α),
      -(stdBasis4.bivectorCoord 0 2 (by decide) α),
      -(stdBasis4.bivectorCoord 0 3 (by decide) α)] m := by
  fin_cases m <;> rfl

@[simp, grind =] theorem totalMomentVecOfBivector_momentBivectorOfVec (m : Space3) :
    totalMomentVecOfBivector (momentBivectorOfVec m) = m := by
  ext k
  simp only [momentBivectorOfVec, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    bivIH, bivJH, bivKH]
  fin_cases k <;> simp

@[simp, grind =] theorem forceVecOfBivector_forceBivectorOfVec (f : Space3) :
    forceVecOfBivector (forceBivectorOfVec f) = f := by
  ext k
  simp only [forceBivectorOfVec, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    bivJK, bivKI, bivIJ]
  fin_cases k <;> simp

@[simp, grind =] theorem forceVecOfBivector_momentBivectorOfVec (m : Space3) :
    forceVecOfBivector (momentBivectorOfVec m) = 0 := by
  ext k
  simp only [momentBivectorOfVec, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    bivIH, bivJH, bivKH]
  fin_cases k <;> simp

@[simp, grind =] theorem totalMomentVecOfBivector_forceBivectorOfVec (f : Space3) :
    totalMomentVecOfBivector (forceBivectorOfVec f) = 0 := by
  ext k
  simp only [forceBivectorOfVec, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    bivJK, bivKI, bivIJ]
  fin_cases k <;> simp

/-- **Exact six-plane decomposition of any 4D bivector**: every `α : Bivector4` equals
`forceBivectorOfVec (forceVecOfBivector α) + momentBivectorOfVec (totalMomentVecOfBivector α)`. -/
theorem eq_forceBivector_add_momentBivector (α : Bivector4) :
    α = forceBivectorOfVec (forceVecOfBivector α) +
      momentBivectorOfVec (totalMomentVecOfBivector α) := by
  apply stdBasis4.ext_bivectorCoord <;>
    simp [forceBivectorOfVec, momentBivectorOfVec, bivJK, bivKI, bivIJ, bivIH, bivJH, bivKH]

/-- Six-component coordinate expansion of `wedge4 u v` in the `(j∧k, k∧i, i∧j, i∧h, j∧h, k∧h)`
basis. -/
theorem wedge4_eq_six_components (u v : Space4) :
    wedge4 u v =
      (u.ofLp 2 * v.ofLp 3 - v.ofLp 2 * u.ofLp 3) • bivJK +
      (u.ofLp 3 * v.ofLp 1 - v.ofLp 3 * u.ofLp 1) • bivKI +
      (u.ofLp 1 * v.ofLp 2 - v.ofLp 1 * u.ofLp 2) • bivIJ +
      (v.ofLp 0 * u.ofLp 1 - u.ofLp 0 * v.ofLp 1) • bivIH +
      (v.ofLp 0 * u.ofLp 2 - u.ofLp 0 * v.ofLp 2) • bivJH +
      (v.ofLp 0 * u.ofLp 3 - u.ofLp 0 * v.ofLp 3) • bivKH := by
  apply stdBasis4.ext_bivectorCoord <;>
    simp [wedge4_def, bivJK, bivKI, bivIJ, bivIH, bivJH, bivKH, Module.Basis.coord_apply] <;> ring

/-- The force 3-vector of `wedge4 u v` is the cross product `(projSpatial u) × (projSpatial v)`. -/
@[simp, grind =]
theorem forceVecOfBivector_wedge4 (u v : Space4) :
    forceVecOfBivector (wedge4 u v) = cross3 (projSpatial u) (projSpatial v) := by
  ext m
  fin_cases m <;> simp [wedge4_def, Module.Basis.coord_apply]

/-- The moment 3-vector of `wedge4 u v` is `projH v • projSpatial u - projH u • projSpatial v`. -/
@[simp, grind =]
theorem totalMomentVecOfBivector_wedge4 (u v : Space4) :
    totalMomentVecOfBivector (wedge4 u v) =
      projH v • projSpatial u - projH u • projSpatial v := by
  ext m
  fin_cases m <;> simp [wedge4_def, projH_apply, Module.Basis.coord_apply] <;> ring

/-- **`h`-wedge representation**: `(liftSpatial w) ∧ hVec = momentBivectorOfVec w`. -/
theorem wedge4_liftSpatial_hVec (w : Space3) :
    wedge4 (liftSpatial w) hVec = momentBivectorOfVec w := by
  apply stdBasis4.ext_bivectorCoord <;>
    simp [wedge4_def, hVec, momentBivectorOfVec, bivIH, bivJH, bivKH, Module.Basis.coord_apply]

/-- **`hVec ∧ liftSpatial w = -momentBivectorOfVec w`**. -/
theorem wedge4_hVec_liftSpatial (w : Space3) :
    wedge4 hVec (liftSpatial w) = -momentBivectorOfVec w := by
  rw [wedge4_swap, wedge4_liftSpatial_hVec]

end Space4Geometry

/-! ### Section 3: 4D Legendre Pushforward and Surface-Patch Integration -/

section LegendrePushforward

/-- Dual stress value along the graph of `f : Space3 → ℝ`, `Φ(x) = ⟪∇f(x), x⟫_ℝ - f(x)`. -/
def legendreDualValue (f : Space3 → ℝ) (x : Space3) : ℝ :=
  ⟪gradient f x, x⟫_ℝ - f x

/-- Definitional unfolding of `legendreDualValue`. -/
theorem legendreDualValue_def (f : Space3 → ℝ) (x : Space3) :
    legendreDualValue f x = ⟪gradient f x, x⟫_ℝ - f x := rfl

/-- **Exact graph differential identity**: if `f` is differentiable at `x` and
`gradient f` is differentiable at `x`, then the Fréchet derivative of `legendreDualValue f` at `x`
is `dx ↦ ⟪x, fderiv ℝ (gradient f) x dx⟫_ℝ` (the `∇f · dx` terms cancel identically). -/
theorem hasFDerivAt_legendreDualValue {f : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hgrad : DifferentiableAt ℝ (gradient f) x) :
    HasFDerivAt (legendreDualValue f)
      ((toDual ℝ Space3 x).comp (fderiv ℝ (gradient f) x)) x := by
  have hid : HasFDerivAt (fun y : Space3 ↦ y) (ContinuousLinearMap.id ℝ Space3) x :=
    hasFDerivAt_id x
  have hinner : HasFDerivAt (fun y : Space3 ↦ ⟪gradient f y, y⟫_ℝ)
      ((toDual ℝ Space3 x).comp (fderiv ℝ (gradient f) x) +
        (toDual ℝ Space3 (gradient f x)).comp (ContinuousLinearMap.id ℝ Space3)) x := by
    have hp := hgrad.hasFDerivAt.inner ℝ hid
    refine hp.congr_fderiv ?_
    ext h
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, toDual_apply_apply]
    rw [real_inner_comm (fderiv ℝ (gradient f) x h) x]
    ring
  have hfderiv : HasFDerivAt f
      ((toDual ℝ Space3 (gradient f x)).comp (ContinuousLinearMap.id ℝ Space3)) x := by
    simpa only [ContinuousLinearMap.comp_id] using hf.hasGradientAt.hasFDerivAt
  have hsub := hinner.sub hfderiv
  refine hsub.congr_fderiv ?_
  ext h
  rw [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  ring

/-- The vertical derivative of `x ↦ gradient f (projSpatial X)` in the `hVec` direction vanishes
identically (`∂ξ/∂f = 0`). -/
theorem fderiv_gradient_projSpatial_hVec (f : Space3 → ℝ) (X : Space4) :
    fderiv ℝ (fun Y : Space4 ↦ gradient f (projSpatial Y)) X hVec = 0 := by
  have hp : projSpatial hVec = 0 := by
    ext m; fin_cases m <;> simp [hVec]
  by_cases hd : DifferentiableAt ℝ (gradient f) (projSpatial X)
  · have hlin : HasFDerivAt (fun Y : Space4 ↦ projSpatial Y) projSpatial.toContinuousLinearMap X :=
      projSpatial.toContinuousLinearMap.hasFDerivAt
    have hcomp := hd.hasFDerivAt.comp X hlin
    have hf : fderiv ℝ (fun Y : Space4 ↦ gradient f (projSpatial Y)) X =
        (fderiv ℝ (gradient f) (projSpatial X)).comp projSpatial.toContinuousLinearMap :=
      hcomp.fderiv
    rw [hf, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', hp, map_zero]
  · have hnot : ¬DifferentiableAt ℝ (fun Y : Space4 ↦ gradient f (projSpatial Y)) X := fun hc ↦ by
      let shift : Space3 → Space4 := fun y ↦ liftSpatial y + (X - liftSpatial (projSpatial X))
      have hshift : gradient f = (fun Y ↦ gradient f (projSpatial Y)) ∘ shift := by
        ext y
        simp only [Function.comp_apply, shift, map_add, map_sub, projSpatial_liftSpatial,
          sub_self, add_zero]
      apply hd
      rw [hshift]
      have hdiff_shift : DifferentiableAt ℝ shift (projSpatial X) :=
        liftSpatial.toContinuousLinearMap.differentiableAt.add (differentiableAt_const _)
      have hsx : shift (projSpatial X) = X := by
        simp only [shift, add_sub_cancel]
      exact (hsx.symm ▸ hc).comp (projSpatial X) hdiff_shift
    simp [fderiv_zero_of_not_differentiableAt hnot]

/-- **4D Legendre pushforward** at `x : Space3`: sends `(df, dx) : Space4` to
`(⟪x, D(∇f)(x)(dx)⟫_ℝ, D(∇f)(x)(dx)) : Space4`. -/
def legendrePushforward4 (f : Space3 → ℝ) (x : Space3) : Space4 →ₗ[ℝ] Space4 :=
  let dxi : Space4 →ₗ[ℝ] Space3 := (fderiv ℝ (gradient f) x).toLinearMap.comp projSpatial
  (liftH.comp (innerₛₗ ℝ x) + liftSpatial).comp dxi

/-- The `h`-component of `legendrePushforward4 f x u4`. -/
@[simp, grind =]
theorem projH_legendrePushforward4 (f : Space3 → ℝ) (x : Space3) (u4 : Space4) :
    projH (legendrePushforward4 f x u4) =
      ⟪x, fderiv ℝ (gradient f) x (projSpatial u4)⟫_ℝ := by
  simp only [legendrePushforward4, LinearMap.comp_apply, LinearMap.add_apply,
    ContinuousLinearMap.coe_coe, innerₛₗ_apply_apply, map_add, projH_liftH, projH_liftSpatial,
    add_zero]

/-- The spatial component of `legendrePushforward4 f x u4`. -/
@[simp, grind =]
theorem projSpatial_legendrePushforward4 (f : Space3 → ℝ) (x : Space3) (u4 : Space4) :
    projSpatial (legendrePushforward4 f x u4) =
      fderiv ℝ (gradient f) x (projSpatial u4) := by
  simp only [legendrePushforward4, LinearMap.comp_apply, LinearMap.add_apply,
    ContinuousLinearMap.coe_coe, innerₛₗ_apply_apply, map_add, projSpatial_liftH,
    projSpatial_liftSpatial, zero_add]

/-- **Elemental 4D bivector expansion** of two vectors pushed forward by
`legendrePushforward4 f x`. -/
theorem wedge4_legendrePushforward4_eq (f : Space3 → ℝ) (x : Space3) (u4 v4 : Space4) :
    let ψu := legendrePushforward4 f x u4
    let ψv := legendrePushforward4 f x v4
    wedge4 ψu ψv =
      (ψu.ofLp 2 * ψv.ofLp 3 - ψv.ofLp 2 * ψu.ofLp 3) • bivJK +
      (ψu.ofLp 3 * ψv.ofLp 1 - ψv.ofLp 3 * ψu.ofLp 1) • bivKI +
      (ψu.ofLp 1 * ψv.ofLp 2 - ψv.ofLp 1 * ψu.ofLp 2) • bivIJ +
      (ψv.ofLp 0 * ψu.ofLp 1 - ψu.ofLp 0 * ψv.ofLp 1) • bivIH +
      (ψv.ofLp 0 * ψu.ofLp 2 - ψu.ofLp 0 * ψv.ofLp 2) • bivJH +
      (ψv.ofLp 0 * ψu.ofLp 3 - ψu.ofLp 0 * ψv.ofLp 3) • bivKH :=
  wedge4_eq_six_components _ _

/-- **Elemental Force representation**: the spatial bivector components of `ψu ∧ ψv` equal the
elemental cross-product force `dξ_u × dξ_v`. -/
theorem forceVecOfBivector_legendrePushforward4 (f : Space3 → ℝ) (x : Space3) (u4 v4 : Space4) :
    forceVecOfBivector (wedge4 (legendrePushforward4 f x u4) (legendrePushforward4 f x v4)) =
      cross3 (fderiv ℝ (gradient f) x (projSpatial u4))
        (fderiv ℝ (gradient f) x (projSpatial v4)) := by
  simp

/-- **Elemental Origin Moment representation**: the `h`-plane bivector components of `ψu ∧ ψv`
equal `x × (dξ_u × dξ_v)`, the moment about the origin of the elemental force `dξ_u × dξ_v`. -/
theorem totalMomentVecOfBivector_legendrePushforward4 (f : Space3 → ℝ) (x : Space3)
    (u4 v4 : Space4) :
    totalMomentVecOfBivector
        (wedge4 (legendrePushforward4 f x u4) (legendrePushforward4 f x v4)) =
      cross3 x (cross3 (fderiv ℝ (gradient f) x (projSpatial u4))
        (fderiv ℝ (gradient f) x (projSpatial v4))) := by
  rw [totalMomentVecOfBivector_wedge4, projH_legendrePushforward4, projH_legendrePushforward4,
    projSpatial_legendrePushforward4, projSpatial_legendrePushforward4]
  set dξu := fderiv ℝ (gradient f) x (projSpatial u4)
  set dξv := fderiv ℝ (gradient f) x (projSpatial v4)
  ext m
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, cross3_apply_coord]
  fin_cases m <;> simp <;> ring

/-- **Finite surface-patch force integration**: for any surface patch `S : ℝ × ℝ → Space3` and
stress function `f : Space3 → ℝ`, `p` times the oriented spatial projection of the image 4D patch
(represented in Euclidean 6-coordinates via `bivectorEquiv6`) equals the integrated force acting on
the patch. -/
theorem forceVecOfBivector_integral_patch (p : ℝ) (f : Space3 → ℝ) (S : ℝ × ℝ → Space3)
    (a b c d : ℝ)
    (hInt : IntervalIntegrable
      (fun u ↦ ∫ v in c..d,
        bivectorEquiv6 (wedge4 (legendrePushforward4 f (S (u, v))
          (liftSpatial (fderiv ℝ (fun t ↦ S (t, v)) u 1)))
          (legendrePushforward4 f (S (u, v))
            (liftSpatial (fderiv ℝ (fun s ↦ S (u, s)) v 1)))))
      volume a b)
    (hIntV : ∀ u ∈ Set.uIcc a b, IntervalIntegrable
      (fun v ↦ bivectorEquiv6 (wedge4 (legendrePushforward4 f (S (u, v))
          (liftSpatial (fderiv ℝ (fun t ↦ S (t, v)) u 1)))
          (legendrePushforward4 f (S (u, v))
            (liftSpatial (fderiv ℝ (fun s ↦ S (u, s)) v 1)))))
      volume c d) :
    p • forceVecOfBivector (bivectorEquiv6.symm (∫ u in a..b, ∫ v in c..d,
      bivectorEquiv6 (wedge4 (legendrePushforward4 f (S (u, v))
          (liftSpatial (fderiv ℝ (fun t ↦ S (t, v)) u 1)))
          (legendrePushforward4 f (S (u, v))
            (liftSpatial (fderiv ℝ (fun s ↦ S (u, s)) v 1)))))) =
      p • ∫ u in a..b, ∫ v in c..d,
        cross3 (fderiv ℝ (gradient f) (S (u, v)) (fderiv ℝ (fun t ↦ S (t, v)) u 1))
          (fderiv ℝ (gradient f) (S (u, v)) (fderiv ℝ (fun s ↦ S (u, s)) v 1)) := by
  congr 1
  let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] Space3 :=
    (forceVecOfBivector.comp bivectorEquiv6.symm.toLinearMap).toContinuousLinearMap
  have hL : ∀ z : EuclideanSpace ℝ (Fin 6),
      forceVecOfBivector (bivectorEquiv6.symm z) = L z := fun _ ↦ rfl
  rw [hL, ← L.intervalIntegral_comp_comm hInt]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [← L.intervalIntegral_comp_comm (hIntV u hu)]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, forceVecOfBivector_legendrePushforward4,
    projSpatial_liftSpatial]

/-- **Finite surface-patch moment integration**: `p` times the `(h, xᵢ)` oriented projections of
the image 4D patch equals the integrated moment about the origin exerted by the stresses on the
surface patch. -/
theorem totalMomentVecOfBivector_integral_patch (p : ℝ) (f : Space3 → ℝ) (S : ℝ × ℝ → Space3)
    (a b c d : ℝ)
    (hInt : IntervalIntegrable
      (fun u ↦ ∫ v in c..d,
        bivectorEquiv6 (wedge4 (legendrePushforward4 f (S (u, v))
          (liftSpatial (fderiv ℝ (fun t ↦ S (t, v)) u 1)))
          (legendrePushforward4 f (S (u, v))
            (liftSpatial (fderiv ℝ (fun s ↦ S (u, s)) v 1)))))
      volume a b)
    (hIntV : ∀ u ∈ Set.uIcc a b, IntervalIntegrable
      (fun v ↦ bivectorEquiv6 (wedge4 (legendrePushforward4 f (S (u, v))
          (liftSpatial (fderiv ℝ (fun t ↦ S (t, v)) u 1)))
          (legendrePushforward4 f (S (u, v))
            (liftSpatial (fderiv ℝ (fun s ↦ S (u, s)) v 1)))))
      volume c d) :
    p • totalMomentVecOfBivector (bivectorEquiv6.symm (∫ u in a..b, ∫ v in c..d,
      bivectorEquiv6 (wedge4 (legendrePushforward4 f (S (u, v))
          (liftSpatial (fderiv ℝ (fun t ↦ S (t, v)) u 1)))
          (legendrePushforward4 f (S (u, v))
            (liftSpatial (fderiv ℝ (fun s ↦ S (u, s)) v 1)))))) =
      p • ∫ u in a..b, ∫ v in c..d,
        cross3 (S (u, v))
          (cross3 (fderiv ℝ (gradient f) (S (u, v)) (fderiv ℝ (fun t ↦ S (t, v)) u 1))
            (fderiv ℝ (gradient f) (S (u, v)) (fderiv ℝ (fun s ↦ S (u, s)) v 1))) := by
  congr 1
  let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] Space3 :=
    (totalMomentVecOfBivector.comp bivectorEquiv6.symm.toLinearMap).toContinuousLinearMap
  have hL : ∀ z : EuclideanSpace ℝ (Fin 6),
      totalMomentVecOfBivector (bivectorEquiv6.symm z) = L z := fun _ ↦ rfl
  rw [hL, ← L.intervalIntegral_comp_comm hInt]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [← L.intervalIntegral_comp_comm (hIntV u hu)]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    totalMomentVecOfBivector_legendrePushforward4, projSpatial_liftSpatial]

end LegendrePushforward

end Papers.arxiv_2411_05719
