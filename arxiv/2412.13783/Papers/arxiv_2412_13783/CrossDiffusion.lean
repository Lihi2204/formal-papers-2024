module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier López-Pedrares, Marcos
   Suárez-Vázquez, Juan Pérez-Mercader, Alberto P. Muñuzuri, "Minimum nonlinearity for
   pattern-forming Turing instability in a mathematical autocatalytic model", arXiv:2412.13783
   (v2), https://arxiv.org/abs/2412.13783. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13783.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Cross-Diffusion Effect on Nonlinearity Degree and Turing Instability for `β = 1`

Formalization of Section 3.4 ("Cross-diffusion effect on nonlinearity degree",
`main.tex:464–523`, equations `(13)`–`(17)`) of
*Minimum nonlinearity for pattern-forming Turing instability in a mathematical autocatalytic
model* (`arXiv:2412.13783v2`).

## Main declarations

- `Papers.«arxiv-2412.13783».stateDependentDiff`, `crossDiffFluxU`, `crossDiffFluxV`,
  `effectiveDiffMatrix`, `hasFDerivAt_crossDiffFlux`: state-dependent diffusion coefficients
  `D_i(u, v) = D_i^0 + D_{iu}^0 u + D_{iv}^0 v`, diffusive fluxes `D_u(u, v) u` and
  `D_v(u, v) v`, and their exact Fréchet linearization `effectiveDiffMatrix`.
- `Papers.«arxiv-2412.13783».laplacian_mul`, `laplacian_mul_self`,
  `laplacian_crossDiffFluxU`, `laplacian_crossDiffFluxV`: spatial Laplacian product expansions on
  `EuclideanSpace ℝ (Fin N)` separating the linearized effective-diffusion Laplacian terms from
  the quadratic gradient terms.
- `Papers.«arxiv-2412.13783».betaOneReactionPolyF`, `betaOneReactionPolyG`,
  `eulerStepPolyU`, `eulerStepPolyV`, `crossDiffCouplingPolyU`, `crossDiffCouplingPolyV`,
  `crossDiffEulerBilinearU`, `crossDiffEulerBilinearV`, and their `MvPolynomial.totalDegree`
  theorems: degree increase by one (`totalDegree = 2` to `totalDegree = 3`) in the quadratic
  (`β = 1`) autocatalytic system under cross-diffusion.
- `Papers.«arxiv-2412.13783».generalDispersionDet`,
  `exists_crossDiff_turingInstability_betaOne`: existence of a positive steady state and a
  positive-definite effective cross-diffusion matrix producing Turing instability at `β = 1`.

## Source correspondence

- `main.tex:471–498` (eqs. `(13)`–`(15)`): reaction-diffusion system with state-dependent
  diffusion coefficients `D_i(u, v) = D_i^0 + D_{iu}^0 u + D_{iv}^0 v` and expanded Laplacian.
- `main.tex:501–517` (eqs. `(16)`–`(17)`): explicit Euler step and degree increase by one in the
  cross-diffusion coupling terms `D_{uv}^0 v u ∝ g(u, v) u` and `D_{vu}^0 u v ∝ f(u, v) v`.
- `main.tex:517–518`: Turing instability for the quadratic (`β = 1`) autocatalytic model in the
  presence of cross-diffusion.
-/

open Gradient InnerProductSpace Laplacian
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2412_13783

@[expose] public section

/-! ### 1. State-Dependent Diffusion Coefficients and Effective Diffusion Matrix -/

/-- Linearized state-dependent diffusion coefficient
`D_i(u, v) = D_i^0 + D_{iu}^0 u + D_{iv}^0 v` (`main.tex:482`, eq. `(14)`). -/
def stateDependentDiff (d0 du dv u v : ℝ) : ℝ :=
  d0 + du * u + dv * v

theorem stateDependentDiff_def (d0 du dv u v : ℝ) :
    stateDependentDiff d0 du dv u v = d0 + du * u + dv * v := rfl

@[simp, grind =] theorem stateDependentDiff_apply (d0 du dv u v : ℝ) :
    stateDependentDiff d0 du dv u v = d0 + du * u + dv * v := rfl

/-- State-dependent diffusive flux `D_u(u, v) u = (D_u^0 + D_{uu}^0 u + D_{uv}^0 v) u` inside
the spatial Laplacian (`main.tex:491`, eq. `(15)`). -/
def crossDiffFluxU (du0 duu duv u v : ℝ) : ℝ :=
  stateDependentDiff du0 duu duv u v * u

theorem crossDiffFluxU_def (du0 duu duv u v : ℝ) :
    crossDiffFluxU du0 duu duv u v = stateDependentDiff du0 duu duv u v * u := rfl

@[simp, grind =] theorem crossDiffFluxU_apply (du0 duu duv u v : ℝ) :
    crossDiffFluxU du0 duu duv u v = (du0 + duu * u + duv * v) * u := rfl

/-- State-dependent diffusive flux `D_v(u, v) v = (D_v^0 + D_{vu}^0 u + D_{vv}^0 v) v` inside
the spatial Laplacian (`main.tex:492`, eq. `(15)`). -/
def crossDiffFluxV (dv0 dvu dvv u v : ℝ) : ℝ :=
  stateDependentDiff dv0 dvu dvv u v * v

theorem crossDiffFluxV_def (dv0 dvu dvv u v : ℝ) :
    crossDiffFluxV dv0 dvu dvv u v = stateDependentDiff dv0 dvu dvv u v * v := rfl

@[simp, grind =] theorem crossDiffFluxV_apply (dv0 dvu dvv u v : ℝ) :
    crossDiffFluxV dv0 dvu dvv u v = (dv0 + dvu * u + dvv * v) * v := rfl

/-- Effective `2 × 2` diffusion matrix `D(u₀, v₀)` obtained by linearizing the state-dependent
diffusive flux `(D_u(u, v) u, D_v(u, v) v)` at `(u₀, v₀)` (`main.tex:490–498`). -/
def effectiveDiffMatrix (du0 duu duv dv0 dvu dvv u₀ v₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMatrix2
    (du0 + 2 * duu * u₀ + duv * v₀)
    (duv * u₀)
    (dvu * v₀)
    (dv0 + dvu * u₀ + 2 * dvv * v₀)

theorem effectiveDiffMatrix_def (du0 duu duv dv0 dvu dvv u₀ v₀ : ℝ) :
    effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀ =
      jacobianMatrix2
        (du0 + 2 * duu * u₀ + duv * v₀)
        (duv * u₀)
        (dvu * v₀)
        (dv0 + dvu * u₀ + 2 * dvv * v₀) := rfl

@[simp, grind =] theorem effectiveDiffMatrix_zero_zero (du0 duu duv dv0 dvu dvv u₀ v₀ : ℝ) :
    effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀ 0 0 =
      du0 + 2 * duu * u₀ + duv * v₀ := rfl

@[simp, grind =] theorem effectiveDiffMatrix_zero_one (du0 duu duv dv0 dvu dvv u₀ v₀ : ℝ) :
    effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀ 0 1 = duv * u₀ := rfl

@[simp, grind =] theorem effectiveDiffMatrix_one_zero (du0 duu duv dv0 dvu dvv u₀ v₀ : ℝ) :
    effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀ 1 0 = dvu * v₀ := rfl

@[simp, grind =] theorem effectiveDiffMatrix_one_one (du0 duu duv dv0 dvu dvv u₀ v₀ : ℝ) :
    effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀ 1 1 =
      dv0 + dvu * u₀ + 2 * dvv * v₀ := rfl

/-- Fréchet derivative of the state-dependent diffusive flux map
`(u, v) ↦ (D_u(u, v) u, D_v(u, v) v)` at `(u₀, v₀)` equals `effectiveDiffMatrix`. -/
theorem hasFDerivAt_crossDiffFlux (du0 duu duv dv0 dvu dvv u₀ v₀ : ℝ) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦
        (crossDiffFluxU du0 duu duv p.1 p.2, crossDiffFluxV dv0 dvu dvv p.1 p.2))
      (ODE.prodMatrixCLM (effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀)) (u₀, v₀) := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_fst
  have hv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_snd
  have hDu : HasFDerivAt (fun p : ℝ × ℝ ↦ stateDependentDiff du0 duu duv p.1 p.2)
      (duu • ContinuousLinearMap.fst ℝ ℝ ℝ + duv • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    (((hasFDerivAt_const du0 (u₀, v₀)).add (hu.const_mul duu)).add (hv.const_mul duv)).congr_fderiv
      (by rw [zero_add])
  have hDv : HasFDerivAt (fun p : ℝ × ℝ ↦ stateDependentDiff dv0 dvu dvv p.1 p.2)
      (dvu • ContinuousLinearMap.fst ℝ ℝ ℝ + dvv • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    (((hasFDerivAt_const dv0 (u₀, v₀)).add (hu.const_mul dvu)).add (hv.const_mul dvv)).congr_fderiv
      (by rw [zero_add])
  have hfluxU : HasFDerivAt (fun p : ℝ × ℝ ↦ crossDiffFluxU du0 duu duv p.1 p.2)
      (stateDependentDiff du0 duu duv u₀ v₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        u₀ • (duu • ContinuousLinearMap.fst ℝ ℝ ℝ + duv • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (u₀, v₀) :=
    hDu.mul hu
  have hfluxV : HasFDerivAt (fun p : ℝ × ℝ ↦ crossDiffFluxV dv0 dvu dvv p.1 p.2)
      (stateDependentDiff dv0 dvu dvv u₀ v₀ • ContinuousLinearMap.snd ℝ ℝ ℝ +
        v₀ • (dvu • ContinuousLinearMap.fst ℝ ℝ ℝ + dvv • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (u₀, v₀) :=
    hDv.mul hv
  refine HasFDerivAt.congr_fderiv (hfluxU.prodMk hfluxV) ?_
  ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring

/-! ### 2. Spatial Laplacian Expansion on `EuclideanSpace ℝ (Fin N)` -/

/-- Product rule for the spatial Laplacian on `EuclideanSpace ℝ (Fin N)`:
`Δ(u v)(x) = u(x) Δ v(x) + 2 ⟪∇ u(x), ∇ v(x)⟫ + v(x) Δ u(x)`. -/
theorem laplacian_mul {N : ℕ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (fun y ↦ u y * v y) x =
      u x * Δ v x + 2 * ⟪∇ u x, ∇ v x⟫_ℝ + v x * Δ u x :=
  (hu.contDiffAt).laplacian_fun_mul (hv.contDiffAt)

/-- Laplacian of a square `u * u` on `EuclideanSpace ℝ (Fin N)`:
`Δ(u^2)(x) = 2 u(x) Δ u(x) + 2 ‖∇ u(x)‖^2`. -/
theorem laplacian_mul_self {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (fun y ↦ u y * u y) x = 2 * u x * Δ u x + 2 * ‖∇ u x‖ ^ 2 := by
  rw [laplacian_mul hu hu x, real_inner_self_eq_norm_sq]
  ring

/-- Exact spatial Laplacian expansion of the `u`-species state-dependent diffusive flux
`Δ((D_u^0 + D_{uu}^0 u + D_{uv}^0 v) u)` on `EuclideanSpace ℝ (Fin N)` (`main.tex:491`,
eq. `(15)`): separates into the linearized effective-diffusion Laplacian terms and the
quadratic gradient terms. -/
theorem laplacian_crossDiffFluxU {N : ℕ} (du0 duu duv : ℝ)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (fun y ↦ crossDiffFluxU du0 duu duv (u y) (v y)) x =
      (du0 + 2 * duu * u x + duv * v x) * Δ u x + (duv * u x) * Δ v x +
        2 * duu * ‖∇ u x‖ ^ 2 + 2 * duv * ⟪∇ u x, ∇ v x⟫_ℝ := by
  have hfn : (fun y ↦ crossDiffFluxU du0 duu duv (u y) (v y)) =
      ((fun y ↦ du0 • u y) + fun y ↦ duu • (u y * u y)) + fun y ↦ duv • (u y * v y) := by
    ext y
    simp only [crossDiffFluxU_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hu2 : ContDiffAt ℝ 2 (fun y ↦ u y * u y) x := hu.contDiffAt.mul hu.contDiffAt
  have huv : ContDiffAt ℝ 2 (fun y ↦ u y * v y) x := hu.contDiffAt.mul hv.contDiffAt
  have h1 : ContDiffAt ℝ 2 ((fun y ↦ du0 • u y) + fun y ↦ duu • (u y * u y)) x :=
    (hu.contDiffAt.const_smul du0).add (hu2.const_smul duu)
  have hs0 : Δ (fun y ↦ du0 • u y) x = du0 • Δ u x :=
    InnerProductSpace.laplacian_smul du0 hu.contDiffAt
  have hsuu : Δ (fun y ↦ duu • (u y * u y)) x = duu • Δ (fun y ↦ u y * u y) x :=
    InnerProductSpace.laplacian_smul duu hu2
  have hsuv : Δ (fun y ↦ duv • (u y * v y)) x = duv • Δ (fun y ↦ u y * v y) x :=
    InnerProductSpace.laplacian_smul duv huv
  rw [hfn, h1.laplacian_add (huv.const_smul duv),
    (hu.contDiffAt.const_smul du0).laplacian_add (hu2.const_smul duu),
    hs0, hsuu, hsuv, laplacian_mul_self hu x, laplacian_mul hu hv x]
  simp only [smul_eq_mul]
  ring

/-- Exact spatial Laplacian expansion of the `v`-species state-dependent diffusive flux
`Δ((D_v^0 + D_{vu}^0 u + D_{vv}^0 v) v)` on `EuclideanSpace ℝ (Fin N)` (`main.tex:492`,
eq. `(15)`). -/
theorem laplacian_crossDiffFluxV {N : ℕ} (dv0 dvu dvv : ℝ)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (fun y ↦ crossDiffFluxV dv0 dvu dvv (u y) (v y)) x =
      (dvu * v x) * Δ u x + (dv0 + dvu * u x + 2 * dvv * v x) * Δ v x +
        2 * dvu * ⟪∇ u x, ∇ v x⟫_ℝ + 2 * dvv * ‖∇ v x‖ ^ 2 := by
  have hfn : (fun y ↦ crossDiffFluxV dv0 dvu dvv (u y) (v y)) =
      ((fun y ↦ dv0 • v y) + fun y ↦ dvu • (u y * v y)) + fun y ↦ dvv • (v y * v y) := by
    ext y
    simp only [crossDiffFluxV_apply, Pi.add_apply, smul_eq_mul]
    ring
  have huv : ContDiffAt ℝ 2 (fun y ↦ u y * v y) x := hu.contDiffAt.mul hv.contDiffAt
  have hv2 : ContDiffAt ℝ 2 (fun y ↦ v y * v y) x := hv.contDiffAt.mul hv.contDiffAt
  have h1 : ContDiffAt ℝ 2 ((fun y ↦ dv0 • v y) + fun y ↦ dvu • (u y * v y)) x :=
    (hv.contDiffAt.const_smul dv0).add (huv.const_smul dvu)
  have hs0 : Δ (fun y ↦ dv0 • v y) x = dv0 • Δ v x :=
    InnerProductSpace.laplacian_smul dv0 hv.contDiffAt
  have hsvu : Δ (fun y ↦ dvu • (u y * v y)) x = dvu • Δ (fun y ↦ u y * v y) x :=
    InnerProductSpace.laplacian_smul dvu huv
  have hsvv : Δ (fun y ↦ dvv • (v y * v y)) x = dvv • Δ (fun y ↦ v y * v y) x :=
    InnerProductSpace.laplacian_smul dvv hv2
  rw [hfn, h1.laplacian_add (hv2.const_smul dvv),
    (hv.contDiffAt.const_smul dv0).laplacian_add (huv.const_smul dvu),
    hs0, hsvu, hsvv, laplacian_mul hu hv x, laplacian_mul_self hv x]
  simp only [smul_eq_mul]
  ring

/-! ### 3. Explicit Euler Step and Polynomial Nonlinearity Degree Increase -/

/-- Indeterminate `u` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def uPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0

/-- Indeterminate `v` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def vPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1

theorem uPoly_def : uPoly = MvPolynomial.X 0 := rfl

theorem vPoly_def : vPoly = MvPolynomial.X 1 := rfl

/-- Quadratic (`β = 1`) autocatalytic reaction polynomial `f(u, v) = -λ u v + F(1 - u)`
in `MvPolynomial (Fin 2) ℝ` (`main.tex:240`, `main.tex:503`). -/
noncomputable def betaOneReactionPolyF (lam F : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (-lam) * uPoly * vPoly + MvPolynomial.C F * (1 - uPoly)

theorem betaOneReactionPolyF_def (lam F : ℝ) :
    betaOneReactionPolyF lam F =
      MvPolynomial.C (-lam) * uPoly * vPoly + MvPolynomial.C F * (1 - uPoly) := rfl

/-- Quadratic (`β = 1`) autocatalytic reaction polynomial `g(u, v) = λ u v - (F + k) v`
in `MvPolynomial (Fin 2) ℝ` (`main.tex:241`, `main.tex:504`). -/
noncomputable def betaOneReactionPolyG (lam F k : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C lam * uPoly * vPoly - MvPolynomial.C (F + k) * vPoly

theorem betaOneReactionPolyG_def (lam F k : ℝ) :
    betaOneReactionPolyG lam F k =
      MvPolynomial.C lam * uPoly * vPoly - MvPolynomial.C (F + k) * vPoly := rfl

/-- Evaluating `betaOneReactionPolyF lam F` at `(u, v)` agrees with `autocatalyticF lam F 1 u v`. -/
@[simp, grind =] theorem eval_betaOneReactionPolyF (lam F u v : ℝ) :
    MvPolynomial.eval ![u, v] (betaOneReactionPolyF lam F) = autocatalyticF lam F 1 u v := by
  simp [betaOneReactionPolyF_def, uPoly_def, vPoly_def, autocatalyticF_apply]

/-- Evaluating `betaOneReactionPolyG lam F k` at `(u, v)` agrees with
`autocatalyticG lam F k 1 u v`. -/
@[simp, grind =] theorem eval_betaOneReactionPolyG (lam F k u v : ℝ) :
    MvPolynomial.eval ![u, v] (betaOneReactionPolyG lam F k) =
      autocatalyticG lam F k 1 u v := by
  simp [betaOneReactionPolyG_def, uPoly_def, vPoly_def, autocatalyticG_apply]

/-- Homogeneous explicit-Euler polynomial update `u + Δt f(u, v)` (`main.tex:503`, eq. `(16)`). -/
noncomputable def eulerStepPolyU (lam F dt : ℝ) : MvPolynomial (Fin 2) ℝ :=
  uPoly + MvPolynomial.C dt * betaOneReactionPolyF lam F

theorem eulerStepPolyU_def (lam F dt : ℝ) :
    eulerStepPolyU lam F dt = uPoly + MvPolynomial.C dt * betaOneReactionPolyF lam F := rfl

/-- Homogeneous explicit-Euler polynomial update `v + Δt g(u, v)` (`main.tex:504`, eq. `(16)`). -/
noncomputable def eulerStepPolyV (lam F k dt : ℝ) : MvPolynomial (Fin 2) ℝ :=
  vPoly + MvPolynomial.C dt * betaOneReactionPolyG lam F k

theorem eulerStepPolyV_def (lam F k dt : ℝ) :
    eulerStepPolyV lam F k dt = vPoly + MvPolynomial.C dt * betaOneReactionPolyG lam F k := rfl

/-- Cross-diffusion coupling polynomial `D_{uv}^0 u g(u, v)` from equation `(17)`
(`main.tex:512`), showing how `D_{uv}^0 v u` inherits the nonlinearity of `g(u, v)` times `u`. -/
noncomputable def crossDiffCouplingPolyU (duv lam F k : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C duv * uPoly * betaOneReactionPolyG lam F k

theorem crossDiffCouplingPolyU_def (duv lam F k : ℝ) :
    crossDiffCouplingPolyU duv lam F k =
      MvPolynomial.C duv * uPoly * betaOneReactionPolyG lam F k := rfl

/-- Cross-diffusion coupling polynomial `D_{vu}^0 v f(u, v)` from equation `(17)`
(`main.tex:513`), showing how `D_{vu}^0 u v` inherits the nonlinearity of `f(u, v)` times `v`. -/
noncomputable def crossDiffCouplingPolyV (dvu lam F : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C dvu * vPoly * betaOneReactionPolyF lam F

theorem crossDiffCouplingPolyV_def (dvu lam F : ℝ) :
    crossDiffCouplingPolyV dvu lam F =
      MvPolynomial.C dvu * vPoly * betaOneReactionPolyF lam F := rfl

/-- Full explicit-Euler cross-diffusion bilinear term
`D_{uv}^0 (v + Δt g(u, v)) (u + Δt f(u, v))` (`main.tex:503`, `main.tex:512`). -/
noncomputable def crossDiffEulerBilinearU (duv lam F k dt : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C duv * eulerStepPolyV lam F k dt * eulerStepPolyU lam F dt

theorem crossDiffEulerBilinearU_def (duv lam F k dt : ℝ) :
    crossDiffEulerBilinearU duv lam F k dt =
      MvPolynomial.C duv * eulerStepPolyV lam F k dt * eulerStepPolyU lam F dt := rfl

/-- Full explicit-Euler cross-diffusion bilinear term
`D_{vu}^0 (u + Δt f(u, v)) (v + Δt g(u, v))` (`main.tex:504`, `main.tex:513`). -/
noncomputable def crossDiffEulerBilinearV (dvu lam F k dt : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C dvu * eulerStepPolyU lam F dt * eulerStepPolyV lam F k dt

theorem crossDiffEulerBilinearV_def (dvu lam F k dt : ℝ) :
    crossDiffEulerBilinearV dvu lam F k dt =
      MvPolynomial.C dvu * eulerStepPolyU lam F dt * eulerStepPolyV lam F k dt := rfl

/-- Expansion of `crossDiffEulerBilinearU` in powers of `Δt`, isolating the `O(Δt)` cubic
cross-diffusion coupling `crossDiffCouplingPolyU duv lam F k`. -/
theorem crossDiffEulerBilinearU_eq_expansion (duv lam F k dt : ℝ) :
    crossDiffEulerBilinearU duv lam F k dt =
      MvPolynomial.C duv * vPoly * uPoly +
        MvPolynomial.C dt *
          (crossDiffCouplingPolyU duv lam F k +
            MvPolynomial.C duv * vPoly * betaOneReactionPolyF lam F) +
        MvPolynomial.C (duv * dt ^ 2) *
          betaOneReactionPolyG lam F k * betaOneReactionPolyF lam F := by
  rw [crossDiffEulerBilinearU_def, eulerStepPolyU_def, eulerStepPolyV_def,
    crossDiffCouplingPolyU_def, map_mul, map_pow]
  ring

/-- Expansion of `crossDiffEulerBilinearV` in powers of `Δt`, isolating the `O(Δt)` cubic
cross-diffusion coupling `crossDiffCouplingPolyV dvu lam F`. -/
theorem crossDiffEulerBilinearV_eq_expansion (dvu lam F k dt : ℝ) :
    crossDiffEulerBilinearV dvu lam F k dt =
      MvPolynomial.C dvu * uPoly * vPoly +
        MvPolynomial.C dt *
          (crossDiffCouplingPolyV dvu lam F +
            MvPolynomial.C dvu * uPoly * betaOneReactionPolyG lam F k) +
        MvPolynomial.C (dvu * dt ^ 2) *
          betaOneReactionPolyF lam F * betaOneReactionPolyG lam F k := by
  rw [crossDiffEulerBilinearV_def, eulerStepPolyU_def, eulerStepPolyV_def,
    crossDiffCouplingPolyV_def, map_mul, map_pow]
  ring

private lemma totalDegree_uPoly : uPoly.totalDegree = 1 :=
  MvPolynomial.totalDegree_X 0

private lemma totalDegree_vPoly : vPoly.totalDegree = 1 :=
  MvPolynomial.totalDegree_X 1

private lemma uPoly_ne_zero : uPoly ≠ 0 :=
  MvPolynomial.X_ne_zero 0

private lemma vPoly_ne_zero : vPoly ≠ 0 :=
  MvPolynomial.X_ne_zero 1

/-- For `λ ≠ 0`, `betaOneReactionPolyF lam F` is nonzero and has total polynomial degree `2`. -/
theorem totalDegree_betaOneReactionPolyF_eq_two {lam : ℝ} (hlam : lam ≠ 0) (F : ℝ) :
    (betaOneReactionPolyF lam F).totalDegree = 2 := by
  rw [betaOneReactionPolyF_def]
  have h1 : (MvPolynomial.C (-lam) * uPoly * vPoly).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain
        (mul_ne_zero (MvPolynomial.C_ne_zero.mpr (neg_ne_zero.mpr hlam)) uPoly_ne_zero)
        vPoly_ne_zero,
      MvPolynomial.totalDegree_mul_of_isDomain
        (MvPolynomial.C_ne_zero.mpr (neg_ne_zero.mpr hlam)) uPoly_ne_zero,
      MvPolynomial.totalDegree_C, totalDegree_uPoly, totalDegree_vPoly]
  have h2 : (MvPolynomial.C F * (1 - uPoly)).totalDegree ≤ 1 := by
    calc (MvPolynomial.C F * (1 - uPoly)).totalDegree
        ≤ (MvPolynomial.C F).totalDegree + (1 - uPoly).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + max (1 : MvPolynomial (Fin 2) ℝ).totalDegree (-uPoly).totalDegree := by
          rw [MvPolynomial.totalDegree_C, sub_eq_add_neg]
          exact Nat.add_le_add_left (MvPolynomial.totalDegree_add _ _) 0
      _ ≤ 1 := by
          rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_neg, totalDegree_uPoly]
          omega
  have hlt : (MvPolynomial.C F * (1 - uPoly)).totalDegree <
      (MvPolynomial.C (-lam) * uPoly * vPoly).totalDegree := by omega
  exact (MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt).trans h1

/-- For `λ ≠ 0`, `betaOneReactionPolyG lam F k` is nonzero and has total polynomial degree `2`. -/
theorem totalDegree_betaOneReactionPolyG_eq_two {lam : ℝ} (hlam : lam ≠ 0) (F k : ℝ) :
    (betaOneReactionPolyG lam F k).totalDegree = 2 := by
  rw [betaOneReactionPolyG_def, sub_eq_add_neg]
  have h1 : (MvPolynomial.C lam * uPoly * vPoly).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain
        (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hlam) uPoly_ne_zero) vPoly_ne_zero,
      MvPolynomial.totalDegree_mul_of_isDomain
        (MvPolynomial.C_ne_zero.mpr hlam) uPoly_ne_zero,
      MvPolynomial.totalDegree_C, totalDegree_uPoly, totalDegree_vPoly]
  have h2 : (-(MvPolynomial.C (F + k) * vPoly)).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_neg]
    calc (MvPolynomial.C (F + k) * vPoly).totalDegree
        ≤ (MvPolynomial.C (F + k)).totalDegree + vPoly.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = 1 := by rw [MvPolynomial.totalDegree_C, totalDegree_vPoly, zero_add]
  have hlt : (-(MvPolynomial.C (F + k) * vPoly)).totalDegree <
      (MvPolynomial.C lam * uPoly * vPoly).totalDegree := by omega
  exact (MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt).trans h1

theorem betaOneReactionPolyF_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (F : ℝ) :
    betaOneReactionPolyF lam F ≠ 0 := by
  intro h
  have hd := totalDegree_betaOneReactionPolyF_eq_two hlam F
  simp [h] at hd

theorem betaOneReactionPolyG_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (F k : ℝ) :
    betaOneReactionPolyG lam F k ≠ 0 := by
  intro h
  have hd := totalDegree_betaOneReactionPolyG_eq_two hlam F k
  simp [h] at hd

/-- Cross-diffusion coupling `D_{uv}^0 u g(u, v)` (`main.tex:512`, eq. `(17)`) increases the
effective polynomial nonlinearity from degree `2` to cubic degree `3` whenever `D_{uv}^0 ≠ 0`
and `λ ≠ 0`. -/
theorem totalDegree_crossDiffCouplingPolyU_eq_three {duv lam : ℝ}
    (hduv : duv ≠ 0) (hlam : lam ≠ 0) (F k : ℝ) :
    (crossDiffCouplingPolyU duv lam F k).totalDegree = 3 ∧
      (crossDiffCouplingPolyU duv lam F k).totalDegree =
        (betaOneReactionPolyG lam F k).totalDegree + 1 := by
  rw [crossDiffCouplingPolyU_def]
  have hdegG := totalDegree_betaOneReactionPolyG_eq_two hlam F k
  have hdeg : (MvPolynomial.C duv * uPoly * betaOneReactionPolyG lam F k).totalDegree = 3 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain
        (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hduv) uPoly_ne_zero)
        (betaOneReactionPolyG_ne_zero hlam F k),
      MvPolynomial.totalDegree_mul_of_isDomain
        (MvPolynomial.C_ne_zero.mpr hduv) uPoly_ne_zero,
      MvPolynomial.totalDegree_C, totalDegree_uPoly, hdegG]
  exact ⟨hdeg, by omega⟩

/-- Cross-diffusion coupling `D_{vu}^0 v f(u, v)` (`main.tex:513`, eq. `(17)`) increases the
effective polynomial nonlinearity from degree `2` to cubic degree `3` whenever `D_{vu}^0 ≠ 0`
and `λ ≠ 0`. -/
theorem totalDegree_crossDiffCouplingPolyV_eq_three {dvu lam : ℝ}
    (hdvu : dvu ≠ 0) (hlam : lam ≠ 0) (F : ℝ) :
    (crossDiffCouplingPolyV dvu lam F).totalDegree = 3 ∧
      (crossDiffCouplingPolyV dvu lam F).totalDegree =
        (betaOneReactionPolyF lam F).totalDegree + 1 := by
  rw [crossDiffCouplingPolyV_def]
  have hdegF := totalDegree_betaOneReactionPolyF_eq_two hlam F
  have hdeg : (MvPolynomial.C dvu * vPoly * betaOneReactionPolyF lam F).totalDegree = 3 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain
        (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hdvu) vPoly_ne_zero)
        (betaOneReactionPolyF_ne_zero hlam F),
      MvPolynomial.totalDegree_mul_of_isDomain
        (MvPolynomial.C_ne_zero.mpr hdvu) vPoly_ne_zero,
      MvPolynomial.totalDegree_C, totalDegree_vPoly, hdegF]
  exact ⟨hdeg, by omega⟩

/-- For `λ ≠ 0` and `Δt ≠ 0`, `eulerStepPolyU lam F dt` has total degree `2`. -/
theorem totalDegree_eulerStepPolyU_eq_two {lam dt : ℝ} (hlam : lam ≠ 0) (hdt : dt ≠ 0) (F : ℝ) :
    (eulerStepPolyU lam F dt).totalDegree = 2 := by
  rw [eulerStepPolyU_def, add_comm]
  have h1 : (MvPolynomial.C dt * betaOneReactionPolyF lam F).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hdt)
        (betaOneReactionPolyF_ne_zero hlam F),
      MvPolynomial.totalDegree_C, totalDegree_betaOneReactionPolyF_eq_two hlam F, zero_add]
  have hlt : uPoly.totalDegree < (MvPolynomial.C dt * betaOneReactionPolyF lam F).totalDegree := by
    rw [totalDegree_uPoly, h1]; omega
  exact (MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt).trans h1

/-- For `λ ≠ 0` and `Δt ≠ 0`, `eulerStepPolyV lam F k dt` has total degree `2`. -/
theorem totalDegree_eulerStepPolyV_eq_two {lam dt : ℝ} (hlam : lam ≠ 0) (hdt : dt ≠ 0)
    (F k : ℝ) :
    (eulerStepPolyV lam F k dt).totalDegree = 2 := by
  rw [eulerStepPolyV_def, add_comm]
  have h1 : (MvPolynomial.C dt * betaOneReactionPolyG lam F k).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hdt)
        (betaOneReactionPolyG_ne_zero hlam F k),
      MvPolynomial.totalDegree_C, totalDegree_betaOneReactionPolyG_eq_two hlam F k, zero_add]
  have hlt : vPoly.totalDegree <
      (MvPolynomial.C dt * betaOneReactionPolyG lam F k).totalDegree := by
    rw [totalDegree_vPoly, h1]; omega
  exact (MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt).trans h1

/-- For `D_{uv}^0 ≠ 0`, `λ ≠ 0`, and `Δt ≠ 0`, the full explicit-Euler cross-diffusion product
`crossDiffEulerBilinearU duv lam F k dt` has total degree `4`. -/
theorem totalDegree_crossDiffEulerBilinearU_eq_four {duv lam dt : ℝ}
    (hduv : duv ≠ 0) (hlam : lam ≠ 0) (hdt : dt ≠ 0) (F k : ℝ) :
    (crossDiffEulerBilinearU duv lam F k dt).totalDegree = 4 := by
  rw [crossDiffEulerBilinearU_def]
  have hdegU := totalDegree_eulerStepPolyU_eq_two hlam hdt F
  have hdegV := totalDegree_eulerStepPolyV_eq_two hlam hdt F k
  have hneU : eulerStepPolyU lam F dt ≠ 0 := by intro h; simp [h] at hdegU
  have hneV : eulerStepPolyV lam F k dt ≠ 0 := by intro h; simp [h] at hdegV
  rw [MvPolynomial.totalDegree_mul_of_isDomain
      (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hduv) hneV) hneU,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hduv) hneV,
    MvPolynomial.totalDegree_C, hdegV, hdegU]

/-- For `D_{vu}^0 ≠ 0`, `λ ≠ 0`, and `Δt ≠ 0`, the full explicit-Euler cross-diffusion product
`crossDiffEulerBilinearV dvu lam F k dt` has total degree `4`. -/
theorem totalDegree_crossDiffEulerBilinearV_eq_four {dvu lam dt : ℝ}
    (hdvu : dvu ≠ 0) (hlam : lam ≠ 0) (hdt : dt ≠ 0) (F k : ℝ) :
    (crossDiffEulerBilinearV dvu lam F k dt).totalDegree = 4 := by
  rw [crossDiffEulerBilinearV_def]
  have hdegU := totalDegree_eulerStepPolyU_eq_two hlam hdt F
  have hdegV := totalDegree_eulerStepPolyV_eq_two hlam hdt F k
  have hneU : eulerStepPolyU lam F dt ≠ 0 := by intro h; simp [h] at hdegU
  have hneV : eulerStepPolyV lam F k dt ≠ 0 := by intro h; simp [h] at hdegV
  rw [MvPolynomial.totalDegree_mul_of_isDomain
      (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hdvu) hneU) hneV,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hdvu) hneU,
    MvPolynomial.totalDegree_C, hdegU, hdegV]

/-! ### 4. Cross-Diffusion-Induced Turing Instability for `β = 1` -/

/-- General matrix dispersion determinant `det(A - κ • D)` for a `2 × 2` reaction Jacobian `A`,
effective diffusion matrix `D`, and squared spatial wavenumber `κ = m²`. -/
def generalDispersionDet (A D : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) : ℝ :=
  (A - κ • D).det

theorem generalDispersionDet_def (A D : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) :
    generalDispersionDet A D κ = (A - κ • D).det := rfl

@[simp, grind =] theorem generalDispersionDet_apply (A D : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) :
    generalDispersionDet A D κ =
      D.det * κ ^ 2 - (D 1 1 * A 0 0 + D 0 0 * A 1 1 - D 0 1 * A 1 0 - D 1 0 * A 0 1) * κ +
        A.det := by
  simp only [generalDispersionDet_def, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- When `D = Matrix.diagonal ![Du, Dv]`, `generalDispersionDet` reduces to `dispersionDetFull`. -/
theorem generalDispersionDet_diagonal (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv κ : ℝ) :
    generalDispersionDet A (Matrix.diagonal ![Du, Dv]) κ = dispersionDetFull A Du Dv κ := by
  rw [generalDispersionDet_def, dispersionDetFull_def]

/-- Cross-diffusion-induced Turing instability at `β = 1` (`main.tex:517–518`): although the
quadratic (`β = 1`) autocatalytic model admits no Turing instability under standard diagonal
diffusion, there exist positive parameters `λ, F, k > 0`, a positive steady state `(u₀, v₀)`,
cross-diffusion coefficients with positive-definite effective diffusion matrix `D`
(`0 < D.trace` and `0 < D.det`), and a real wavenumber `m` such that the homogeneous system is
linearly stable (`turingCond1 A`, `turingCond2 A`) while `det(A - m² D) < 0`. -/
theorem exists_crossDiff_turingInstability_betaOne :
    ∃ (lam F k u₀ v₀ du0 duu duv dv0 dvu dvv m : ℝ),
      0 < lam ∧ 0 < F ∧ 0 < k ∧ 0 < u₀ ∧ 0 < v₀ ∧
      IsAutocatalyticSteadyState lam F k 1 u₀ v₀ ∧
      0 < (effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀).trace ∧
      0 < (effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀).det ∧
      turingCond1 (autocatalyticJacobian lam F k 1 u₀ v₀) ∧
      turingCond2 (autocatalyticJacobian lam F k 1 u₀ v₀) ∧
      generalDispersionDet
        (autocatalyticJacobian lam F k 1 u₀ v₀)
        (effectiveDiffMatrix du0 duu duv dv0 dvu dvv u₀ v₀) (m ^ 2) < 0 := by
  refine ⟨2, 1, 1 / 2, 3 / 4, 1 / 6, 5, 0, -24, 1, 0, 0, 1 / 2, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [isAutocatalyticSteadyState_iff, autocatalyticF_apply, autocatalyticG_apply]
    norm_num
  · simp [effectiveDiffMatrix_def, trace_jacobianMatrix2]
    norm_num
  · simp [effectiveDiffMatrix_def, det_jacobianMatrix2]
    norm_num
  · simp [turingCond1_iff, autocatalyticJacobian_def, trace_jacobianMatrix2]
    norm_num
  · simp [turingCond2_iff, autocatalyticJacobian_def, det_jacobianMatrix2]
    norm_num
  · simp [generalDispersionDet_apply, autocatalyticJacobian_def, effectiveDiffMatrix_def,
      det_jacobianMatrix2]
    norm_num

end

end Papers.arxiv_2412_13783
