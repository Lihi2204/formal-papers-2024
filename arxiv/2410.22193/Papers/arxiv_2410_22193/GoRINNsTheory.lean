/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from Dimitrios G. Patsatzis et al. (https://arxiv.org/abs/2410.22193v2); copyright (c)
   2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2410_22193/README.md.
-/

public import Papers.arxiv_2410_22193.GodunovScheme
public import Papers.arxiv_2410_22193.HyperbolicSystems
public import Papers.arxiv_2410_22193.SigmoidNetwork

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# GoRINNs Theory: Roe Linearization, Optimization Losses, and 1D-Closure Secant Solvers

Formalizes the core theoretical results of Godunov-Riemann Informed Neural Networks (GoRINNs) from
Sections 3.2 and 4.4 of Patsatzis, di Bernardo, Russo, and Siettos, *GoRINNs: Godunov-Riemann
Informed Neural Networks for Learning Hyperbolic Conservation Laws* (`arXiv:2410.22193`):

1. **Roe linearization, Rankine–Hugoniot decomposition, and conservation**
   (`\label{sb:InvGNN}`, `\label{prop1}`, `\label{eq:Roe_NN1}`, `\label{eq:Roe_NN2}`,
   `\label{eq:RoeGNN}`):
   defines `gorinnRoeMatrix`, `SatisfiesKnownRoeCond`, and `SatisfiesUnknownRoeCond`; proves the
   chain-rule matrix decomposition `gorinnRoeMatrix_eq_decomp`, Rankine–Hugoniot satisfaction
   `gorinn_prop1_rankineHugoniot`, diagonal Jacobian consistency `gorinn_prop1_consistent`, full
   Roe matrix certification `gorinn_isRoeMatrixOn`, conservative fluctuation recombination and
   periodic discrete mass preservation `gorinn_prop1_conservative`, and smoothness specializations
   for `gorinnNet`-parameterized closures (`differentiable_gorinnNet_lift`,
   `contDiff_gorinnNet_lift`, `gorinnNet_isRoeMatrixOn`).
2. **Optimization residual vectors, cellwise losses, and summed-loss discrepancy**
   (`\label{eq:RH_NN}`, `\label{eq:OptGen}`, `\label{eq:Opt1}`, `\label{eq:Opt2}`, line 334,
   `\label{algOptLM}`):
   defines the Rankine–Hugoniot residual `rhResidualVec`, the cellwise least-squares losses
   `gorinnVecFVGLoss`, `gorinnVecRHLoss`, and `gorinnVecLoss` (proving nonnegativity and the exact
   vanishing equivalence `gorinnVecLoss_eq_zero_iff`), and the summed-before-squaring losses
   `gorinnSumFVGLoss`, `gorinnSumRHLoss`, and `gorinnSumLoss` together with the Cauchy–Schwarz
   bound `gorinnSumLoss_le`. Constructs an explicit 2-cell periodic logistic-sigmoid counterexample
   (`sumRH_zero_not_implies_rhResidualVec_zero`) showing that `gorinnSumRHLoss = 0` does not force
   cellwise Rankine–Hugoniot satisfaction.
3. **1D-closure exact secant Roe matrix and non-vacuity witnesses** (`\label{eq:PWxx}`, lines
   525–533):
   defines `secantSlope`, `secantClosureFlux`, and `secantClosureRoeMatrix`; proves unconditional
   Rankine–Hugoniot exactness `secantClosureRoeMatrix_rankineHugoniot` (requiring no RH penalty
   term), Mean Value Theorem consistency `secantClosureRoeMatrix_consistent`, and full Roe matrix
   certification `secantClosureRoeMatrix_isRoeMatrixOn`, together with nontrivial witnesses for
   the 5-neuron `witnessParams` network, quadratic polynomial fluxes, and the Shallow-Water /
   Payne–Whitham convective flux.

## Main declarations

- **Proposition 1 and Roe linearization**: `Papers.«arxiv-2410.22193».gorinnRoeMatrix`,
  `Papers.«arxiv-2410.22193».SatisfiesKnownRoeCond`,
  `Papers.«arxiv-2410.22193».SatisfiesUnknownRoeCond`,
  `Papers.«arxiv-2410.22193».gorinnRoeMatrix_eq_decomp`,
  `Papers.«arxiv-2410.22193».gorinnRoeMatrix_rankineHugoniot_at`,
  `Papers.«arxiv-2410.22193».gorinn_prop1_rankineHugoniot`,
  `Papers.«arxiv-2410.22193».contDiffAt_partiallyKnownFlux`,
  `Papers.«arxiv-2410.22193».gorinn_prop1_consistent`,
  `Papers.«arxiv-2410.22193».gorinn_prop1_consistent_of_continuousWithinAt`,
  `Papers.«arxiv-2410.22193».gorinn_isRoeMatrixOn`,
  `Papers.«arxiv-2410.22193».exists_eigenDecomposition_of_isRealDiagonalizable`,
  `Papers.«arxiv-2410.22193».gorinn_prop1_conservative`,
  `Papers.«arxiv-2410.22193».gorinn_prop1_conservative_of_isRoeHyperbolicOn`,
  `Papers.«arxiv-2410.22193».contDiff_gorinnNet_lift`,
  `Papers.«arxiv-2410.22193».differentiable_gorinnNet_lift`,
  `Papers.«arxiv-2410.22193».gorinnNet_prop1_rankineHugoniot`,
  `Papers.«arxiv-2410.22193».gorinnNet_isRoeMatrixOn`.
- **Optimization losses and cellwise discrepancy**: `Papers.«arxiv-2410.22193».rhResidualVec`,
  `Papers.«arxiv-2410.22193».rhResidualVec_eq_zero_iff`,
  `Papers.«arxiv-2410.22193».gorinnVecFVGLoss`, `Papers.«arxiv-2410.22193».gorinnVecRHLoss`,
  `Papers.«arxiv-2410.22193».gorinnVecLoss`, `Papers.«arxiv-2410.22193».gorinnVecLoss_nonneg`,
  `Papers.«arxiv-2410.22193».gorinnVecLoss_eq_zero_iff`,
  `Papers.«arxiv-2410.22193».sumFVG`, `Papers.«arxiv-2410.22193».sumRH`,
  `Papers.«arxiv-2410.22193».gorinnSumFVGLoss`, `Papers.«arxiv-2410.22193».gorinnSumRHLoss`,
  `Papers.«arxiv-2410.22193».gorinnSumLoss`, `Papers.«arxiv-2410.22193».gorinnSumLoss_nonneg`,
  `Papers.«arxiv-2410.22193».gorinnSumLoss_le`,
  `Papers.«arxiv-2410.22193».gorinnSumLoss_eq_zero_of_vecLoss_eq_zero`,
  `Papers.«arxiv-2410.22193».sumRH_zero_not_implies_rhResidualVec_zero`.
- **1D-closure secant Roe solver and witnesses**: `Papers.«arxiv-2410.22193».secantSlope`,
  `Papers.«arxiv-2410.22193».secantSlope_mul_sub`,
  `Papers.«arxiv-2410.22193».tendsto_secantSlope`,
  `Papers.«arxiv-2410.22193».secantClosureFlux`,
  `Papers.«arxiv-2410.22193».secantClosureRoeMatrix`,
  `Papers.«arxiv-2410.22193».secantClosureRoeMatrix_rankineHugoniot_at`,
  `Papers.«arxiv-2410.22193».secantClosureRoeMatrix_rankineHugoniot`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_secantClosureFlux`,
  `Papers.«arxiv-2410.22193».secantClosureRoeMatrix_consistent`,
  `Papers.«arxiv-2410.22193».secantClosureRoeMatrix_isRoeMatrixOn`,
  `Papers.«arxiv-2410.22193».witness_gorinn_prop1_witnessParams`,
  `Papers.«arxiv-2410.22193».witness_gorinn_isRoeMatrixOn_quadratic`,
  `Papers.«arxiv-2410.22193».witness_secantClosureRoeMatrix_witnessParams`.

## Source correspondence

- `template2.tex` (`arXiv:2410.22193`):
  - Section 3.2 (`\label{sb:InvGNN}`), `\label{prop1}`, `\label{eq:Roe_NN1}`,
    `\label{eq:Roe_NN2}` (where lines 202 and 219 omit the `U` subscript on the left-state
    `\mathbf{f}_U(\mathbf{q}_l, \mathcal{N}(\mathbf{q}_l))`, written in full in `\label{eq:RH_NN}`
    line 228), `\label{eq:RoeGNN}`: `gorinnRoeMatrix`, `SatisfiesKnownRoeCond`,
    `SatisfiesUnknownRoeCond`, `gorinnRoeMatrix_eq_decomp`, `gorinn_prop1_rankineHugoniot`,
    `gorinn_prop1_consistent`, `gorinn_isRoeMatrixOn`, `gorinn_prop1_conservative`.
  - Section 3.2 (`\label{eq:RH_NN}`, `\label{eq:OptGen}`, `\label{eq:Opt1}`, `\label{eq:Opt2}`,
    line 334) and Section 3.3 (`\label{algOptLM}`, lines 370–378; line 379 prints
    `\partial_{\mathbf{P}} \mathcal{F}_{HR}` for `\partial_{\mathbf{P}} \mathcal{F}_{RH}`):
    `rhResidualVec`, `gorinnVecLoss`, `gorinnVecLoss_eq_zero_iff`, `gorinnSumLoss`,
    `gorinnSumLoss_le`, `sumRH_zero_not_implies_rhResidualVec_zero`.
  - Section 4.4 (`\label{eq:PWxx}`, lines 523–533; extended continuously onto the diagonal
    `\rho_r = \rho_l` via `deriv N` in `secantSlope` with `C¹` continuity proved by MVT):
    `secantSlope`, `secantClosureFlux`, `secantClosureRoeMatrix`,
    `secantClosureRoeMatrix_rankineHugoniot`, `secantClosureRoeMatrix_consistent`,
    `secantClosureRoeMatrix_isRoeMatrixOn`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2410_22193

/-! ### 1. Proposition 1: GoRINNs Roe Matrix, Rankine–Hugoniot Decomposition, and Conservation -/

section PropositionOne

section RoeDefs

variable {D M : ℕ} (fK : (Fin D → ℝ) → (Fin D → ℝ))
  (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)) (N : (Fin D → ℝ) → (Fin M → ℝ))
  (h : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ))

/-- GoRINNs linearized Roe matrix $\hat{A}(q_l, q_r) = \partial_u f(h(q_l, q_r))$ formed by
evaluating the Jacobian matrix of `partiallyKnownFlux fK fU N` at `h ql qr`. -/
noncomputable def gorinnRoeMatrix (ql qr : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  jacobianMatrix (partiallyKnownFlux fK fU N) (h ql qr)

theorem gorinnRoeMatrix_def (ql qr : Fin D → ℝ) :
    gorinnRoeMatrix fK fU N h ql qr =
      jacobianMatrix (partiallyKnownFlux fK fU N) (h ql qr) := rfl

@[simp, grind =]
theorem gorinnRoeMatrix_apply (ql qr : Fin D → ℝ) (i j : Fin D) :
    gorinnRoeMatrix fK fU N h ql qr i j =
      jacobianMatrix (partiallyKnownFlux fK fU N) (h ql qr) i j := rfl

end RoeDefs

/-- Known-flux Rankine–Hugoniot condition at an average state `qBar` for left and right states
`(ql, qr)`: `J(f_K, qBar) *ᵥ (qr - ql) = f_K qr - f_K ql`. -/
def SatisfiesKnownRoeCond {D : ℕ} (fK : (Fin D → ℝ) → (Fin D → ℝ)) (qBar ql qr : Fin D → ℝ) :
    Prop :=
  jacobianMatrix fK qBar *ᵥ (qr - ql) = fK qr - fK ql

theorem satisfiesKnownRoeCond_def {D : ℕ} (fK : (Fin D → ℝ) → (Fin D → ℝ))
    (qBar ql qr : Fin D → ℝ) :
    SatisfiesKnownRoeCond fK qBar ql qr =
      (jacobianMatrix fK qBar *ᵥ (qr - ql) = fK qr - fK ql) := rfl

@[simp, grind =]
theorem satisfiesKnownRoeCond_iff {D : ℕ} {fK : (Fin D → ℝ) → (Fin D → ℝ)}
    {qBar ql qr : Fin D → ℝ} :
    SatisfiesKnownRoeCond fK qBar ql qr ↔
      jacobianMatrix fK qBar *ᵥ (qr - ql) = fK qr - fK ql := Iff.rfl

/-- `SatisfiesKnownRoeCond` holds identically along the diagonal `ql = qr`. -/
theorem satisfiesKnownRoeCond_self {D : ℕ} (fK : (Fin D → ℝ) → (Fin D → ℝ)) (qBar q : Fin D → ℝ) :
    SatisfiesKnownRoeCond fK qBar q q := by simp

section UnknownRoeCond

variable {D M : ℕ} (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ))
  (N : (Fin D → ℝ) → (Fin M → ℝ))

/-- Unknown-closure Rankine–Hugoniot condition at an average state `qBar` for left and right
states `(ql, qr)`: `(∂_u f_U + ∂_N f_U * ∂_u N)(qBar) *ᵥ (qr - ql) = f_U qr (N qr) - f_U ql (N ql)`.
-/
def SatisfiesUnknownRoeCond (qBar ql qr : Fin D → ℝ) : Prop :=
  (jacobianMatrix (fun x ↦ fU x (N qBar)) qBar +
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
      (fderiv ℝ (fU qBar) (N qBar)).toLinearMap *
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
      (fderiv ℝ N qBar).toLinearMap) *ᵥ (qr - ql) =
    fU qr (N qr) - fU ql (N ql)

theorem satisfiesUnknownRoeCond_def (qBar ql qr : Fin D → ℝ) :
    SatisfiesUnknownRoeCond fU N qBar ql qr =
      ((jacobianMatrix (fun x ↦ fU x (N qBar)) qBar +
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
          (fderiv ℝ (fU qBar) (N qBar)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
          (fderiv ℝ N qBar).toLinearMap) *ᵥ (qr - ql) =
        fU qr (N qr) - fU ql (N ql)) := rfl

/-- `SatisfiesUnknownRoeCond` holds identically along the diagonal `ql = qr`. -/
theorem satisfiesUnknownRoeCond_self (qBar q : Fin D → ℝ) :
    SatisfiesUnknownRoeCond fU N qBar q q := by
  simp [satisfiesUnknownRoeCond_def]

end UnknownRoeCond

@[simp, grind =]
theorem satisfiesUnknownRoeCond_iff {D M : ℕ} {fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)}
    {N : (Fin D → ℝ) → (Fin M → ℝ)} {qBar ql qr : Fin D → ℝ} :
    SatisfiesUnknownRoeCond fU N qBar ql qr ↔
      (jacobianMatrix (fun x ↦ fU x (N qBar)) qBar +
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
          (fderiv ℝ (fU qBar) (N qBar)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
          (fderiv ℝ N qBar).toLinearMap) *ᵥ (qr - ql) =
        fU qr (N qr) - fU ql (N ql) := Iff.rfl

section Prop1Core

variable {D M : ℕ} {fK : (Fin D → ℝ) → (Fin D → ℝ)}
  {fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)} {N : (Fin D → ℝ) → (Fin M → ℝ)}
  {h : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)}

/-- Chain-rule decomposition of `gorinnRoeMatrix` at `h ql qr` into the known-flux Jacobian,
the partial state Jacobian of `f_U`, and `∂_N f_U * ∂_u N`. -/
theorem gorinnRoeMatrix_eq_decomp {ql qr : Fin D → ℝ}
    (hfK : DifferentiableAt ℝ fK (h ql qr))
    (hfU : DifferentiableAt ℝ (Function.uncurry fU) (h ql qr, N (h ql qr)))
    (hN : DifferentiableAt ℝ N (h ql qr)) :
    gorinnRoeMatrix fK fU N h ql qr =
      jacobianMatrix fK (h ql qr) + jacobianMatrix (fun x ↦ fU x (N (h ql qr))) (h ql qr) +
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
          (fderiv ℝ (fU (h ql qr)) (N (h ql qr))).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
          (fderiv ℝ N (h ql qr)).toLinearMap :=
  jacobianMatrix_partiallyKnownFlux hfK hfU hN

/-- Pointwise Rankine–Hugoniot jump identity for `gorinnRoeMatrix`: differentiability at `h ql qr`
together with `SatisfiesKnownRoeCond` and `SatisfiesUnknownRoeCond` implies
`gorinnRoeMatrix fK fU N h ql qr *ᵥ (qr - ql) = f qr - f ql`. -/
theorem gorinnRoeMatrix_rankineHugoniot_at {ql qr : Fin D → ℝ}
    (hfK : DifferentiableAt ℝ fK (h ql qr))
    (hfU : DifferentiableAt ℝ (Function.uncurry fU) (h ql qr, N (h ql qr)))
    (hN : DifferentiableAt ℝ N (h ql qr))
    (hRoe1 : SatisfiesKnownRoeCond fK (h ql qr) ql qr)
    (hRoe2 : SatisfiesUnknownRoeCond fU N (h ql qr) ql qr) :
    gorinnRoeMatrix fK fU N h ql qr *ᵥ (qr - ql) =
      partiallyKnownFlux fK fU N qr - partiallyKnownFlux fK fU N ql := by
  rw [gorinnRoeMatrix_eq_decomp hfK hfU hN, add_assoc, Matrix.add_mulVec,
    satisfiesKnownRoeCond_iff.mp hRoe1, satisfiesUnknownRoeCond_iff.mp hRoe2,
    partiallyKnownFlux_apply, partiallyKnownFlux_apply]
  abel

/-- Domain-wide Rankine–Hugoniot satisfaction for `gorinnRoeMatrix` on `U : Set (Fin D → ℝ)` from
differentiability at `h ql qr` and `SatisfiesKnownRoeCond`/`SatisfiesUnknownRoeCond`. -/
theorem gorinn_prop1_rankineHugoniot {U : Set (Fin D → ℝ)}
    (hfK : ∀ ql ∈ U, ∀ qr ∈ U, DifferentiableAt ℝ fK (h ql qr))
    (hfU : ∀ ql ∈ U, ∀ qr ∈ U, DifferentiableAt ℝ (Function.uncurry fU) (h ql qr, N (h ql qr)))
    (hN : ∀ ql ∈ U, ∀ qr ∈ U, DifferentiableAt ℝ N (h ql qr))
    (hRoe1 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesKnownRoeCond fK (h ql qr) ql qr)
    (hRoe2 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesUnknownRoeCond fU N (h ql qr) ql qr) :
    SatisfiesRankineHugoniotOn (partiallyKnownFlux fK fU N) U (gorinnRoeMatrix fK fU N h) :=
  fun ql hql qr hqr ↦
    gorinnRoeMatrix_rankineHugoniot_at (hfK ql hql qr hqr) (hfU ql hql qr hqr)
      (hN ql hql qr hqr) (hRoe1 ql hql qr hqr) (hRoe2 ql hql qr hqr)

/-- `C^n` regularity of `partiallyKnownFlux fK fU N` at `qHat` from `C^n` regularity of `fK`,
`Function.uncurry fU`, and `N`. -/
theorem contDiffAt_partiallyKnownFlux {n : WithTop ℕ∞} {qHat : Fin D → ℝ}
    (hfK : ContDiffAt ℝ n fK qHat)
    (hfU : ContDiffAt ℝ n (Function.uncurry fU) (qHat, N qHat))
    (hN : ContDiffAt ℝ n N qHat) :
    ContDiffAt ℝ n (partiallyKnownFlux fK fU N) qHat := by
  have heq : partiallyKnownFlux fK fU N =
      fun x ↦ fK x + (Function.uncurry fU ∘ fun y ↦ (y, N y)) x :=
    funext fun x ↦ partiallyKnownFlux_apply fK fU N x
  rw [heq]
  exact hfK.add (hfU.comp qHat (contDiffAt_id.prodMk hN))

/-- Consistency property (i) for `gorinnRoeMatrix` on `U` from `C¹` regularity at every
`qHat ∈ U` and diagonal convergence `h → id` within `U ×ˢ U`. -/
theorem gorinn_prop1_consistent {U : Set (Fin D → ℝ)}
    (hfK : ∀ qHat ∈ U, ContDiffAt ℝ 1 fK qHat)
    (hfU : ∀ qHat ∈ U, ContDiffAt ℝ 1 (Function.uncurry fU) (qHat, N qHat))
    (hN : ∀ qHat ∈ U, ContDiffAt ℝ 1 N qHat)
    (hh : ∀ qHat ∈ U, Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ h p.1 p.2)
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds qHat)) :
    IsRoeConsistentOn (partiallyKnownFlux fK fU N) U (gorinnRoeMatrix fK fU N h) :=
  isRoeConsistentOn_jacobianMatrix_comp
    (fun qHat hq ↦ contDiffAt_partiallyKnownFlux (hfK qHat hq) (hfU qHat hq) (hN qHat hq)) hh

/-- Consistency property (i) for `gorinnRoeMatrix` on `U` derived from diagonal idempotence
`h qHat qHat = qHat` and `ContinuousWithinAt` of `h` at `(qHat, qHat)` within `U ×ˢ U`. -/
theorem gorinn_prop1_consistent_of_continuousWithinAt {U : Set (Fin D → ℝ)}
    (hfK : ∀ qHat ∈ U, ContDiffAt ℝ 1 fK qHat)
    (hfU : ∀ qHat ∈ U, ContDiffAt ℝ 1 (Function.uncurry fU) (qHat, N qHat))
    (hN : ∀ qHat ∈ U, ContDiffAt ℝ 1 N qHat)
    (hh_diag : ∀ qHat ∈ U, h qHat qHat = qHat)
    (hh_cont : ∀ qHat ∈ U, ContinuousWithinAt
      (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ h p.1 p.2) (U ×ˢ U) (qHat, qHat)) :
    IsRoeConsistentOn (partiallyKnownFlux fK fU N) U (gorinnRoeMatrix fK fU N h) :=
  gorinn_prop1_consistent hfK hfU hN fun qHat hq ↦ by
    simpa only [hh_diag qHat hq] using (hh_cont qHat hq).tendsto

/-- Full Roe matrix theorem for GoRINNs combining `C¹` consistency, hyperbolicity
(`IsRoeHyperbolicOn`), and the known/unknown Rankine–Hugoniot conditions into `IsRoeMatrixOn`. -/
theorem gorinn_isRoeMatrixOn {U : Set (Fin D → ℝ)}
    (hfK_c1 : ∀ qHat ∈ U, ContDiffAt ℝ 1 fK qHat)
    (hfU_c1 : ∀ qHat ∈ U, ContDiffAt ℝ 1 (Function.uncurry fU) (qHat, N qHat))
    (hN_c1 : ∀ qHat ∈ U, ContDiffAt ℝ 1 N qHat)
    (hh : ∀ qHat ∈ U, Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ h p.1 p.2)
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds qHat))
    (hfK_diff : ∀ ql ∈ U, ∀ qr ∈ U, DifferentiableAt ℝ fK (h ql qr))
    (hfU_diff : ∀ ql ∈ U, ∀ qr ∈ U, DifferentiableAt ℝ (Function.uncurry fU) (h ql qr, N (h ql qr)))
    (hN_diff : ∀ ql ∈ U, ∀ qr ∈ U, DifferentiableAt ℝ N (h ql qr))
    (hHyp : IsRoeHyperbolicOn U (gorinnRoeMatrix fK fU N h))
    (hRoe1 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesKnownRoeCond fK (h ql qr) ql qr)
    (hRoe2 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesUnknownRoeCond fU N (h ql qr) ql qr) :
    IsRoeMatrixOn (partiallyKnownFlux fK fU N) U (gorinnRoeMatrix fK fU N h) :=
  ⟨gorinn_prop1_consistent hfK_c1 hfU_c1 hN_c1 hh, hHyp,
    gorinn_prop1_rankineHugoniot hfK_diff hfU_diff hN_diff hRoe1 hRoe2⟩

end Prop1Core

/-- Any real-diagonalizable `D × D` matrix `A` decomposes `qr - ql` into `D` eigenvectors `W p`
with `A *ᵥ W p = s p • W p` and `∑ p, W p = qr - ql`. -/
theorem exists_eigenDecomposition_of_isRealDiagonalizable {D : ℕ}
    {A : Matrix (Fin D) (Fin D) ℝ} (hA : IsRealDiagonalizable A) (ql qr : Fin D → ℝ) :
    ∃ (s : Fin D → ℝ) (W : Fin D → Fin D → ℝ),
      (∀ p : Fin D, A *ᵥ W p = s p • W p) ∧ ∑ p : Fin D, W p = qr - ql := by
  rw [isRealDiagonalizable_iff_exists_basis] at hA
  obtain ⟨b, s, hb⟩ := hA
  refine ⟨s, fun p ↦ (b.repr (qr - ql) p) • b p, fun p ↦ ?_, b.sum_repr (qr - ql)⟩
  rw [Matrix.mulVec_smul, hb p, smul_comm]

section Conservative

variable {D M : ℕ} {fK : (Fin D → ℝ) → (Fin D → ℝ)}
  {fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)} {N : (Fin D → ℝ) → (Fin M → ℝ)}
  {h : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)} (dt dx : ℝ) (Q corr : ℤ → Fin D → ℝ)

/-- **Conservative High-Resolution Godunov Theorem for GoRINNs**: whenever `gorinnRoeMatrix`
satisfies the known and unknown Rankine–Hugoniot conditions and admits an eigen-decomposition
`(s j, W j)` resolving `Q (j + 1) - Q j` at every interface `j : ℤ`:
1. left- and right-going fluctuations sum to the physical flux difference across every interface;
2. `godunovHRStep` coincides identically with `conservativeUpdate` for `godunovInterfaceFlux`;
3. under `Nc`-periodic data (`1 ≤ Nc`), the high-resolution Godunov update conserves total mass.
-/
theorem gorinn_prop1_conservative {Mw : ℕ} (s : ℤ → Fin Mw → ℝ) (W : ℤ → Fin Mw → Fin D → ℝ)
    (hfK : ∀ j : ℤ, DifferentiableAt ℝ fK (h (Q j) (Q (j + 1))))
    (hfU : ∀ j : ℤ,
      DifferentiableAt ℝ (Function.uncurry fU) (h (Q j) (Q (j + 1)), N (h (Q j) (Q (j + 1)))))
    (hN : ∀ j : ℤ, DifferentiableAt ℝ N (h (Q j) (Q (j + 1))))
    (hRoe1 : ∀ j : ℤ, SatisfiesKnownRoeCond fK (h (Q j) (Q (j + 1))) (Q j) (Q (j + 1)))
    (hRoe2 : ∀ j : ℤ, SatisfiesUnknownRoeCond fU N (h (Q j) (Q (j + 1))) (Q j) (Q (j + 1)))
    (heig : ∀ j : ℤ, ∀ p : Fin Mw,
      gorinnRoeMatrix fK fU N h (Q j) (Q (j + 1)) *ᵥ W j p = s j p • W j p)
    (hsumW : ∀ j : ℤ, ∑ p : Fin Mw, W j p = Q (j + 1) - Q j) :
    (∀ j : ℤ, fluctNeg (s j) (W j) + fluctPos (s j) (W j) =
      partiallyKnownFlux fK fU N (Q (j + 1)) - partiallyKnownFlux fK fU N (Q j)) ∧
    (∀ i : ℤ, godunovHRStep dt dx (fluctPos (s (i - 1)) (W (i - 1))) (fluctNeg (s i) (W i))
        (corr (i - 1)) (corr i) (Q i) =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx Q
        (fun j ↦ godunovInterfaceFlux (partiallyKnownFlux fK fU N (Q j))
          (fluctNeg (s j) (W j)) (corr j)) i) ∧
    (∀ {Nc : ℕ}, 1 ≤ Nc → (∀ j : ℤ, Q (j + Nc) = Q j) → (∀ j : ℤ, s (j + Nc) = s j) →
      (∀ j : ℤ, W (j + Nc) = W j) → (∀ j : ℤ, corr (j + Nc) = corr j) →
      ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), godunovHRStep dt dx
          (fluctPos (s (i - 1)) (W (i - 1))) (fluctNeg (s i) (W i)) (corr (i - 1)) (corr i) (Q i) =
        ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), Q i) := by
  have hflux : ∀ j : ℤ, fluctNeg (s j) (W j) + fluctPos (s j) (W j) =
      partiallyKnownFlux fK fU N (Q (j + 1)) - partiallyKnownFlux fK fU N (Q j) :=
    fun j ↦ fluctNeg_add_fluctPos_of_eigen (gorinnRoeMatrix fK fU N h (Q j) (Q (j + 1)))
      (s j) (W j) (Q j) (Q (j + 1))
      (partiallyKnownFlux fK fU N (Q j)) (partiallyKnownFlux fK fU N (Q (j + 1)))
      (heig j) (hsumW j)
      (gorinnRoeMatrix_rankineHugoniot_at (hfK j) (hfU j) (hN j) (hRoe1 j) (hRoe2 j))
  refine ⟨hflux, godunovHRStep_eq_conservativeUpdate dt dx (partiallyKnownFlux fK fU N) Q
      (fun j ↦ fluctPos (s j) (W j)) (fun j ↦ fluctNeg (s j) (W j)) corr hflux, ?_⟩
  intro Nc hNc hQ hs hW hcorr
  exact sum_periodic_godunovHRStep_eq dt dx (partiallyKnownFlux fK fU N) Q
    (fun j ↦ fluctPos (s j) (W j)) (fun j ↦ fluctNeg (s j) (W j)) corr
    hNc hQ (fun j ↦ by rw [hs j, hW j]) hcorr hflux

/-- Coherent-choice version of `gorinn_prop1_conservative` assuming only real diagonalizability of
`gorinnRoeMatrix` at every interface: constructs `(s, W)` canonically as functions of
`(Q j, Q (j + 1))`, so periodicity of `Q` automatically preserves `(s, W)` and discrete mass. -/
theorem gorinn_prop1_conservative_of_isRoeHyperbolicOn
    (hfK : ∀ j : ℤ, DifferentiableAt ℝ fK (h (Q j) (Q (j + 1))))
    (hfU : ∀ j : ℤ,
      DifferentiableAt ℝ (Function.uncurry fU) (h (Q j) (Q (j + 1)), N (h (Q j) (Q (j + 1)))))
    (hN : ∀ j : ℤ, DifferentiableAt ℝ N (h (Q j) (Q (j + 1))))
    (hHyp : ∀ j : ℤ, IsRealDiagonalizable (gorinnRoeMatrix fK fU N h (Q j) (Q (j + 1))))
    (hRoe1 : ∀ j : ℤ, SatisfiesKnownRoeCond fK (h (Q j) (Q (j + 1))) (Q j) (Q (j + 1)))
    (hRoe2 : ∀ j : ℤ, SatisfiesUnknownRoeCond fU N (h (Q j) (Q (j + 1))) (Q j) (Q (j + 1))) :
    ∃ (s : ℤ → Fin D → ℝ) (W : ℤ → Fin D → Fin D → ℝ),
      (∀ j : ℤ, ∀ p : Fin D,
        gorinnRoeMatrix fK fU N h (Q j) (Q (j + 1)) *ᵥ W j p = s j p • W j p) ∧
      (∀ j : ℤ, ∑ p : Fin D, W j p = Q (j + 1) - Q j) ∧
      (∀ j : ℤ, fluctNeg (s j) (W j) + fluctPos (s j) (W j) =
        partiallyKnownFlux fK fU N (Q (j + 1)) - partiallyKnownFlux fK fU N (Q j)) ∧
      (∀ i : ℤ, godunovHRStep dt dx (fluctPos (s (i - 1)) (W (i - 1))) (fluctNeg (s i) (W i))
          (corr (i - 1)) (corr i) (Q i) =
        NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx Q
          (fun j ↦ godunovInterfaceFlux (partiallyKnownFlux fK fU N (Q j))
            (fluctNeg (s j) (W j)) (corr j)) i) ∧
      (∀ {Nc : ℕ}, 1 ≤ Nc → (∀ j : ℤ, Q (j + Nc) = Q j) → (∀ j : ℤ, corr (j + Nc) = corr j) →
        ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), godunovHRStep dt dx
            (fluctPos (s (i - 1)) (W (i - 1))) (fluctNeg (s i) (W i))
            (corr (i - 1)) (corr i) (Q i) =
          ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), Q i) := by
  classical
  let sPair : (Fin D → ℝ) → (Fin D → ℝ) → Fin D → ℝ := fun ql qr ↦
    if hdiag : IsRealDiagonalizable (gorinnRoeMatrix fK fU N h ql qr) then
      (exists_eigenDecomposition_of_isRealDiagonalizable hdiag ql qr).choose else 0
  let WPair : (Fin D → ℝ) → (Fin D → ℝ) → Fin D → Fin D → ℝ := fun ql qr ↦
    if hdiag : IsRealDiagonalizable (gorinnRoeMatrix fK fU N h ql qr) then
      (exists_eigenDecomposition_of_isRealDiagonalizable hdiag ql qr).choose_spec.choose else 0
  let s : ℤ → Fin D → ℝ := fun j ↦ sPair (Q j) (Q (j + 1))
  let W : ℤ → Fin D → Fin D → ℝ := fun j ↦ WPair (Q j) (Q (j + 1))
  have heig : ∀ j : ℤ, ∀ p : Fin D,
      gorinnRoeMatrix fK fU N h (Q j) (Q (j + 1)) *ᵥ W j p = s j p • W j p := fun j p ↦ by
    simp only [s, W, sPair, WPair, hHyp j, ↓reduceDIte]
    exact (exists_eigenDecomposition_of_isRealDiagonalizable (hHyp j) (Q j)
      (Q (j + 1))).choose_spec.choose_spec.1 p
  have hsumW : ∀ j : ℤ, ∑ p : Fin D, W j p = Q (j + 1) - Q j := fun j ↦ by
    simp only [W, WPair, hHyp j, ↓reduceDIte]
    exact (exists_eigenDecomposition_of_isRealDiagonalizable (hHyp j) (Q j)
      (Q (j + 1))).choose_spec.choose_spec.2
  obtain ⟨hflux, hcons, hper⟩ :=
    gorinn_prop1_conservative dt dx Q corr s W hfK hfU hN hRoe1 hRoe2 heig hsumW
  refine ⟨s, W, heig, hsumW, hflux, hcons, fun {Nc} hNc hQ hcorr ↦ ?_⟩
  have hstep : ∀ j : ℤ, Q (j + Nc + 1) = Q (j + 1) := fun j ↦ by
    rw [show j + (Nc : ℤ) + 1 = (j + 1) + (Nc : ℤ) by omega]; exact hQ (j + 1)
  exact hper hNc hQ (fun j ↦ by dsimp only [s]; rw [hQ j, hstep j])
    (fun j ↦ by dsimp only [W]; rw [hQ j, hstep j]) hcorr

end Conservative

/-! #### Specialization to `gorinnNet` Scalar-Output Shallow Neural Networks -/

/-- `C^n` smoothness for arbitrary `n : WithTop ℕ∞` of `fun u _ ↦ gorinnNet P u`. -/
theorem contDiff_gorinnNet_lift {D L : ℕ} {n : WithTop ℕ∞} (P : ShallowNetwork.Params D L) :
    ContDiff ℝ n (fun (u : Fin D → ℝ) (_ : Fin 1) ↦ gorinnNet P u) :=
  contDiff_pi.mpr fun _ ↦ contDiff_gorinnNet P

/-- Global differentiability of `fun u _ ↦ gorinnNet P u`. -/
theorem differentiable_gorinnNet_lift {D L : ℕ} (P : ShallowNetwork.Params D L) :
    Differentiable ℝ (fun (u : Fin D → ℝ) (_ : Fin 1) ↦ gorinnNet P u) :=
  differentiable_pi.mpr fun _ ↦ differentiable_gorinnNet P

section GorinnNetSpec

variable {D L : ℕ} (P : ShallowNetwork.Params D L) {fK : (Fin D → ℝ) → (Fin D → ℝ)}
  {fU : (Fin D → ℝ) → (Fin 1 → ℝ) → (Fin D → ℝ)} {h : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)}
  {U : Set (Fin D → ℝ)}

/-- Rankine–Hugoniot specialization for `gorinnNet`-powered systems requiring zero smoothness
hypotheses on the neural network closure. -/
theorem gorinnNet_prop1_rankineHugoniot
    (hfK : ∀ ql ∈ U, ∀ qr ∈ U, DifferentiableAt ℝ fK (h ql qr))
    (hfU : ∀ ql ∈ U, ∀ qr ∈ U,
      DifferentiableAt ℝ (Function.uncurry fU) (h ql qr, fun _ ↦ gorinnNet P (h ql qr)))
    (hRoe1 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesKnownRoeCond fK (h ql qr) ql qr)
    (hRoe2 : ∀ ql ∈ U, ∀ qr ∈ U,
      SatisfiesUnknownRoeCond fU (fun u _ ↦ gorinnNet P u) (h ql qr) ql qr) :
    SatisfiesRankineHugoniotOn (partiallyKnownFlux fK fU (fun u _ ↦ gorinnNet P u)) U
      (gorinnRoeMatrix fK fU (fun u _ ↦ gorinnNet P u) h) :=
  gorinn_prop1_rankineHugoniot hfK hfU
    (fun ql _ qr _ ↦ (differentiable_gorinnNet_lift P) (h ql qr)) hRoe1 hRoe2

/-- Full Roe matrix specialization for `gorinnNet`-powered systems requiring zero smoothness
hypotheses on the neural network closure. -/
theorem gorinnNet_isRoeMatrixOn
    (hfK_c1 : ∀ qHat ∈ U, ContDiffAt ℝ 1 fK qHat)
    (hfU_c1 : ∀ qHat ∈ U, ContDiffAt ℝ 1 (Function.uncurry fU) (qHat, fun _ ↦ gorinnNet P qHat))
    (hh : ∀ qHat ∈ U, Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ h p.1 p.2)
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds qHat))
    (hfK_diff : ∀ ql ∈ U, ∀ qr ∈ U, DifferentiableAt ℝ fK (h ql qr))
    (hfU_diff : ∀ ql ∈ U, ∀ qr ∈ U,
      DifferentiableAt ℝ (Function.uncurry fU) (h ql qr, fun _ ↦ gorinnNet P (h ql qr)))
    (hHyp : IsRoeHyperbolicOn U (gorinnRoeMatrix fK fU (fun u _ ↦ gorinnNet P u) h))
    (hRoe1 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesKnownRoeCond fK (h ql qr) ql qr)
    (hRoe2 : ∀ ql ∈ U, ∀ qr ∈ U,
      SatisfiesUnknownRoeCond fU (fun u _ ↦ gorinnNet P u) (h ql qr) ql qr) :
    IsRoeMatrixOn (partiallyKnownFlux fK fU (fun u _ ↦ gorinnNet P u)) U
      (gorinnRoeMatrix fK fU (fun u _ ↦ gorinnNet P u) h) :=
  gorinn_isRoeMatrixOn hfK_c1 hfU_c1
    (fun _ _ ↦ (contDiff_gorinnNet_lift P (n := 1)).contDiffAt) hh
    hfK_diff hfU_diff (fun ql _ qr _ ↦ (differentiable_gorinnNet_lift P) (h ql qr))
    hHyp hRoe1 hRoe2

end GorinnNetSpec

end PropositionOne

/-! ### 2. GoRINNs Optimization Losses and Cellwise-vs-Summed Discrepancy -/

section OptimizationLosses

section RHResidual

variable {D M : ℕ} (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ))
  (N : (Fin D → ℝ) → (Fin M → ℝ)) (qBar : Fin D → ℝ)

/-- Helper identifying the matrix-vector action of the unknown-closure Roe matrix with Fréchet
derivatives. -/
theorem unknownRoeMatrix_mulVec (v : Fin D → ℝ) :
    (jacobianMatrix (fun x ↦ fU x (N qBar)) qBar +
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
        (fderiv ℝ (fU qBar) (N qBar)).toLinearMap *
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
        (fderiv ℝ N qBar).toLinearMap) *ᵥ v =
      fderiv ℝ (fun x ↦ fU x (N qBar)) qBar v +
        fderiv ℝ (fU qBar) (N qBar) (fderiv ℝ N qBar v) := by
  rw [Matrix.add_mulVec, jacobianMatrix_mulVec,
    ← LinearMap.toMatrix_comp (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
      (Pi.basisFun ℝ (Fin D))]
  congr 1
  have hv : v = ∑ j : Fin D, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_rhs => rw [hv, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, ContinuousLinearMap.coe_coe, LinearMap.coe_comp, Function.comp_apply,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Cellwise Rankine–Hugoniot residual vector for `f_U(u, N(u))` at `(ql, qr)` and `qBar`. -/
noncomputable def rhResidualVec (ql qr : Fin D → ℝ) : Fin D → ℝ :=
  (jacobianMatrix (fun x ↦ fU x (N qBar)) qBar +
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
      (fderiv ℝ (fU qBar) (N qBar)).toLinearMap *
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
      (fderiv ℝ N qBar).toLinearMap) *ᵥ (qr - ql) -
    (fU qr (N qr) - fU ql (N ql))

theorem rhResidualVec_def (ql qr : Fin D → ℝ) :
    rhResidualVec fU N qBar ql qr =
      (jacobianMatrix (fun x ↦ fU x (N qBar)) qBar +
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
          (fderiv ℝ (fU qBar) (N qBar)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
          (fderiv ℝ N qBar).toLinearMap) *ᵥ (qr - ql) -
        (fU qr (N qr) - fU ql (N ql)) := rfl

@[simp, grind =]
theorem rhResidualVec_apply (ql qr : Fin D → ℝ) (d : Fin D) :
    rhResidualVec fU N qBar ql qr d =
      ((jacobianMatrix (fun x ↦ fU x (N qBar)) qBar +
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
          (fderiv ℝ (fU qBar) (N qBar)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
          (fderiv ℝ N qBar).toLinearMap) *ᵥ (qr - ql)) d -
        (fU qr (N qr) d - fU ql (N ql) d) := rfl

/-- Fréchet-derivative evaluation of `rhResidualVec`. -/
theorem rhResidualVec_eq_fderiv (ql qr : Fin D → ℝ) :
    rhResidualVec fU N qBar ql qr =
      fderiv ℝ (fun x ↦ fU x (N qBar)) qBar (qr - ql) +
        fderiv ℝ (fU qBar) (N qBar) (fderiv ℝ N qBar (qr - ql)) -
        (fU qr (N qr) - fU ql (N ql)) := by
  rw [rhResidualVec_def, unknownRoeMatrix_mulVec]

/-- Vanishing of `rhResidualVec` is equivalent to `SatisfiesUnknownRoeCond`. -/
@[simp, grind =]
theorem rhResidualVec_eq_zero_iff (ql qr : Fin D → ℝ) :
    rhResidualVec fU N qBar ql qr = 0 ↔ SatisfiesUnknownRoeCond fU N qBar ql qr := by
  rw [rhResidualVec_def, satisfiesUnknownRoeCond_iff, sub_eq_zero]

end RHResidual

private lemma l2Sq_eq_zero_iff {D : ℕ} (v : Fin D → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = 0 ↔ v = 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero, ← WithLp.toLp_zero 2]
  exact (WithLp.toLp_injective 2).eq_iff

private lemma sum_Icc_l2Sq_eq_zero_iff {D nt : ℕ} (Nc : ℕ) (r : Fin nt → ℤ → Fin D → ℝ) :
    (∑ n : Fin nt, ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), ‖WithLp.toLp 2 (r n i)‖ ^ 2) = 0 ↔
      ∀ n : Fin nt, ∀ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), r n i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _]
  refine ⟨fun h n i hi ↦ ?_, fun h n _ ↦ ?_⟩
  · have hn := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h n (Finset.mem_univ n)) i hi
    exact (l2Sq_eq_zero_iff (r n i)).mp hn
  · exact Finset.sum_eq_zero fun i hi ↦ (l2Sq_eq_zero_iff (r n i)).mpr (h n i hi)

section FVGLosses

variable {D nt : ℕ} (Qnext Qpred : Fin nt → ℤ → Fin D → ℝ) (Nc : ℕ)

/-- Cellwise least-squares finite-volume Godunov data loss `‖F_{FVG}‖_2^2`. -/
noncomputable def gorinnVecFVGLoss : ℝ :=
  ∑ n : Fin nt, ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), ‖WithLp.toLp 2 (Qnext n i - Qpred n i)‖ ^ 2

theorem gorinnVecFVGLoss_def :
    gorinnVecFVGLoss Qnext Qpred Nc =
      ∑ n : Fin nt, ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        ‖WithLp.toLp 2 (Qnext n i - Qpred n i)‖ ^ 2 := rfl

/-- Nonnegativity of `gorinnVecFVGLoss`. -/
theorem gorinnVecFVGLoss_nonneg : 0 ≤ gorinnVecFVGLoss Qnext Qpred Nc :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact zero characterization for `gorinnVecFVGLoss`. -/
theorem gorinnVecFVGLoss_eq_zero_iff :
    gorinnVecFVGLoss Qnext Qpred Nc = 0 ↔
      ∀ n : Fin nt, ∀ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), Qpred n i = Qnext n i := by
  rw [gorinnVecFVGLoss_def, sum_Icc_l2Sq_eq_zero_iff]
  simp only [sub_eq_zero, eq_comm]

/-- Spatially summed finite-volume residual vector `∑ i ∈ Icc 1 Nc, (Qnext n i - Qpred n i)`. -/
def sumFVG (n : Fin nt) : Fin D → ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), (Qnext n i - Qpred n i)

theorem sumFVG_def (n : Fin nt) :
    sumFVG Qnext Qpred Nc n = ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), (Qnext n i - Qpred n i) := rfl

@[simp, grind =]
theorem sumFVG_apply (n : Fin nt) (d : Fin D) :
    sumFVG Qnext Qpred Nc n d = ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), (Qnext n i d - Qpred n i d) := by
  simp [sumFVG_def, Finset.sum_apply]

/-- Summed-before-squaring finite-volume loss `∑ n, ‖sumFVG Qnext Qpred Nc n‖_2^2`. -/
noncomputable def gorinnSumFVGLoss : ℝ :=
  ∑ n : Fin nt, ‖WithLp.toLp 2 (sumFVG Qnext Qpred Nc n)‖ ^ 2

theorem gorinnSumFVGLoss_def :
    gorinnSumFVGLoss Qnext Qpred Nc =
      ∑ n : Fin nt, ‖WithLp.toLp 2 (sumFVG Qnext Qpred Nc n)‖ ^ 2 := rfl

/-- Nonnegativity of `gorinnSumFVGLoss`. -/
theorem gorinnSumFVGLoss_nonneg : 0 ≤ gorinnSumFVGLoss Qnext Qpred Nc :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end FVGLosses

section RHLosses

variable {D M nt : ℕ} (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ))
  (N : (Fin D → ℝ) → (Fin M → ℝ)) (Q qBar : Fin nt → ℤ → Fin D → ℝ) (Nc : ℕ)

/-- Cellwise least-squares Rankine–Hugoniot loss `‖F_{RH}‖_2^2`. -/
noncomputable def gorinnVecRHLoss : ℝ :=
  ∑ n : Fin nt, ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
    ‖WithLp.toLp 2 (rhResidualVec fU N (qBar n i) (Q n (i - 1)) (Q n i))‖ ^ 2

theorem gorinnVecRHLoss_def :
    gorinnVecRHLoss fU N Q qBar Nc =
      ∑ n : Fin nt, ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        ‖WithLp.toLp 2 (rhResidualVec fU N (qBar n i) (Q n (i - 1)) (Q n i))‖ ^ 2 := rfl

/-- Nonnegativity of `gorinnVecRHLoss`. -/
theorem gorinnVecRHLoss_nonneg : 0 ≤ gorinnVecRHLoss fU N Q qBar Nc :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact zero characterization for `gorinnVecRHLoss`. -/
theorem gorinnVecRHLoss_eq_zero_iff :
    gorinnVecRHLoss fU N Q qBar Nc = 0 ↔
      ∀ n : Fin nt, ∀ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        SatisfiesUnknownRoeCond fU N (qBar n i) (Q n (i - 1)) (Q n i) := by
  rw [gorinnVecRHLoss_def, sum_Icc_l2Sq_eq_zero_iff]
  simp only [rhResidualVec_eq_zero_iff]

/-- Spatially summed Rankine–Hugoniot residual vector at time step `n`. -/
noncomputable def sumRH (n : Fin nt) : Fin D → ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), rhResidualVec fU N (qBar n i) (Q n (i - 1)) (Q n i)

theorem sumRH_def (n : Fin nt) :
    sumRH fU N Q qBar Nc n =
      ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        rhResidualVec fU N (qBar n i) (Q n (i - 1)) (Q n i) := rfl

@[simp, grind =]
theorem sumRH_apply (n : Fin nt) (d : Fin D) :
    sumRH fU N Q qBar Nc n d =
      ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        rhResidualVec fU N (qBar n i) (Q n (i - 1)) (Q n i) d := by
  simp [sumRH_def, Finset.sum_apply]

/-- Summed-before-squaring Rankine–Hugoniot loss `∑ n, ‖sumRH fU N Q qBar Nc n‖_2^2`. -/
noncomputable def gorinnSumRHLoss : ℝ :=
  ∑ n : Fin nt, ‖WithLp.toLp 2 (sumRH fU N Q qBar Nc n)‖ ^ 2

theorem gorinnSumRHLoss_def :
    gorinnSumRHLoss fU N Q qBar Nc =
      ∑ n : Fin nt, ‖WithLp.toLp 2 (sumRH fU N Q qBar Nc n)‖ ^ 2 := rfl

/-- Nonnegativity of `gorinnSumRHLoss`. -/
theorem gorinnSumRHLoss_nonneg : 0 ≤ gorinnSumRHLoss fU N Q qBar Nc :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end RHLosses

section TotalLosses

variable {D M nt : ℕ} (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ))
  (N : (Fin D → ℝ) → (Fin M → ℝ)) (Q Qnext Qpred qBar : Fin nt → ℤ → Fin D → ℝ) (Nc : ℕ)

/-- Total cellwise GoRINNs least-squares loss `‖F_{FVG}‖_2^2 + ‖F_{RH}‖_2^2`. -/
noncomputable def gorinnVecLoss : ℝ :=
  gorinnVecFVGLoss Qnext Qpred Nc + gorinnVecRHLoss fU N Q qBar Nc

theorem gorinnVecLoss_def :
    gorinnVecLoss fU N Q Qnext Qpred qBar Nc =
      gorinnVecFVGLoss Qnext Qpred Nc + gorinnVecRHLoss fU N Q qBar Nc := rfl

/-- Nonnegativity of `gorinnVecLoss`. -/
theorem gorinnVecLoss_nonneg : 0 ≤ gorinnVecLoss fU N Q Qnext Qpred qBar Nc :=
  add_nonneg (gorinnVecFVGLoss_nonneg Qnext Qpred Nc) (gorinnVecRHLoss_nonneg fU N Q qBar Nc)

/-- **Exact Vanishing Characterization of `gorinnVecLoss`**: the cellwise loss vanishes if and only
if every predicted state matches `Qnext n i` AND every cell interface satisfies
`SatisfiesUnknownRoeCond`. -/
theorem gorinnVecLoss_eq_zero_iff :
    gorinnVecLoss fU N Q Qnext Qpred qBar Nc = 0 ↔
      (∀ n : Fin nt, ∀ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), Qpred n i = Qnext n i) ∧
      (∀ n : Fin nt, ∀ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        SatisfiesUnknownRoeCond fU N (qBar n i) (Q n (i - 1)) (Q n i)) := by
  rw [gorinnVecLoss_def,
    add_eq_zero_iff_of_nonneg (gorinnVecFVGLoss_nonneg Qnext Qpred Nc)
      (gorinnVecRHLoss_nonneg fU N Q qBar Nc),
    gorinnVecFVGLoss_eq_zero_iff, gorinnVecRHLoss_eq_zero_iff]

/-- Total summed-before-squaring GoRINNs loss `∑ n, (‖sumFVG n‖_2^2 + ‖sumRH n‖_2^2)`. -/
noncomputable def gorinnSumLoss : ℝ :=
  gorinnSumFVGLoss Qnext Qpred Nc + gorinnSumRHLoss fU N Q qBar Nc

theorem gorinnSumLoss_def :
    gorinnSumLoss fU N Q Qnext Qpred qBar Nc =
      gorinnSumFVGLoss Qnext Qpred Nc + gorinnSumRHLoss fU N Q qBar Nc := rfl

/-- Nonnegativity of `gorinnSumLoss`. -/
theorem gorinnSumLoss_nonneg : 0 ≤ gorinnSumLoss fU N Q Qnext Qpred qBar Nc :=
  add_nonneg (gorinnSumFVGLoss_nonneg Qnext Qpred Nc) (gorinnSumRHLoss_nonneg fU N Q qBar Nc)

end TotalLosses

private lemma sum_Icc_l2Sq_le {D nt : ℕ} (Nc : ℕ) (r : Fin nt → ℤ → Fin D → ℝ) :
    ∑ n : Fin nt, ‖WithLp.toLp 2 (∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), r n i)‖ ^ 2 ≤
      (Nc : ℝ) * ∑ n : Fin nt, ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), ‖WithLp.toLp 2 (r n i)‖ ^ 2 := by
  have hcardNat : (Finset.Icc (1 : ℤ) (Nc : ℤ)).card = Nc := by
    rw [Int.card_Icc]; omega
  have hcard : ((Finset.Icc (1 : ℤ) (Nc : ℤ)).card : ℝ) = Nc := by rw [hcardNat]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_apply]
  have hcoord : ∀ d : Fin D, (∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), r n i d) ^ 2 ≤
      (Nc : ℝ) * ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), r n i d ^ 2 := fun d ↦ by
    simpa [hcard] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (1 : ℤ) (Nc : ℤ))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ r n i d)
  calc ∑ d : Fin D, (∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), r n i d) ^ 2
      ≤ ∑ d : Fin D, (Nc : ℝ) * ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), r n i d ^ 2 :=
        Finset.sum_le_sum fun d _ ↦ hcoord d
    _ = (Nc : ℝ) * ∑ d : Fin D, ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), r n i d ^ 2 := by
        rw [Finset.mul_sum]
    _ = (Nc : ℝ) * ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ), ‖WithLp.toLp 2 (r n i)‖ ^ 2 := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]

/-- Cauchy–Schwarz bound comparing `gorinnSumFVGLoss` to `gorinnVecFVGLoss`. -/
theorem gorinnSumFVGLoss_le {D nt : ℕ} (Qnext Qpred : Fin nt → ℤ → Fin D → ℝ) (Nc : ℕ) :
    gorinnSumFVGLoss Qnext Qpred Nc ≤ (Nc : ℝ) * gorinnVecFVGLoss Qnext Qpred Nc :=
  sum_Icc_l2Sq_le Nc (fun n i ↦ Qnext n i - Qpred n i)

/-- Cauchy–Schwarz bound comparing `gorinnSumRHLoss` to `gorinnVecRHLoss`. -/
theorem gorinnSumRHLoss_le {D M nt : ℕ} (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ))
    (N : (Fin D → ℝ) → (Fin M → ℝ)) (Q qBar : Fin nt → ℤ → Fin D → ℝ) (Nc : ℕ) :
    gorinnSumRHLoss fU N Q qBar Nc ≤ (Nc : ℝ) * gorinnVecRHLoss fU N Q qBar Nc :=
  sum_Icc_l2Sq_le Nc (fun n i ↦ rhResidualVec fU N (qBar n i) (Q n (i - 1)) (Q n i))

/-- Cauchy–Schwarz bound comparing `gorinnSumLoss` to `gorinnVecLoss`. -/
theorem gorinnSumLoss_le {D M nt : ℕ} (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ))
    (N : (Fin D → ℝ) → (Fin M → ℝ)) (Q Qnext Qpred qBar : Fin nt → ℤ → Fin D → ℝ)
    (Nc : ℕ) :
    gorinnSumLoss fU N Q Qnext Qpred qBar Nc ≤
      (Nc : ℝ) * gorinnVecLoss fU N Q Qnext Qpred qBar Nc := by
  rw [gorinnSumLoss_def, gorinnVecLoss_def, mul_add]
  exact add_le_add (gorinnSumFVGLoss_le Qnext Qpred Nc) (gorinnSumRHLoss_le fU N Q qBar Nc)

/-- Any zero of `gorinnVecLoss` automatically zeros `gorinnSumLoss`. -/
theorem gorinnSumLoss_eq_zero_of_vecLoss_eq_zero {D M nt : ℕ}
    {fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)} {N : (Fin D → ℝ) → (Fin M → ℝ)}
    {Q Qnext Qpred qBar : Fin nt → ℤ → Fin D → ℝ} {Nc : ℕ}
    (h : gorinnVecLoss fU N Q Qnext Qpred qBar Nc = 0) :
    gorinnSumLoss fU N Q Qnext Qpred qBar Nc = 0 := by
  have hle := gorinnSumLoss_le fU N Q Qnext Qpred qBar Nc
  rw [h, mul_zero] at hle
  exact le_antisymm hle (gorinnSumLoss_nonneg fU N Q Qnext Qpred qBar Nc)

/-- **Summed-vs-Cellwise Discrepancy Counterexample**: on `D = 1, L = 1` with the 1-neuron
logistic-sigmoid network `P = ShallowNetwork.Params.single 1 (WithLp.toLp 2 fun _ ↦ 1) 0`,
`fU u n := n`, arithmetic average `qBar i = (Q (i - 1) + Q i) / 2`, and `Nc = 2` periodic cells
`(Q 0, Q 1, Q 2) = (1, -1, 1)`:
`gorinnSumRHLoss` and `gorinnSumLoss` vanish identically by anti-symmetric cancellation across cells
`i = 1` and `i = 2`, yet `rhResidualVec ≠ 0` at both cells (`(exp 1 - 1) / (exp 1 + 1) < 1 / 2 =
2 * σ'(0)`), so `0 < gorinnVecRHLoss` and `0 < gorinnVecLoss`. -/
theorem sumRH_zero_not_implies_rhResidualVec_zero :
    let P : ShallowNetwork.Params 1 1 :=
      ShallowNetwork.Params.single 1 (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) 0
    let N : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ gorinnNet P u
    let fU : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ n ↦ n
    let Q₀ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then -1 else 1
    let Q : Fin 1 → ℤ → Fin 1 → ℝ := fun _ ↦ periodicGhostExtend (by norm_num : 2 ≤ 2) Q₀
    let qBar : Fin 1 → ℤ → Fin 1 → ℝ := fun n i ↦ (1 / 2 : ℝ) • (Q n (i - 1) + Q n i)
    Q 0 0 0 = 1 ∧ Q 0 1 0 = -1 ∧ Q 0 2 0 = 1 ∧
      gorinnSumRHLoss fU N Q qBar 2 = 0 ∧
      gorinnSumLoss fU N Q Q Q qBar 2 = 0 ∧
      rhResidualVec fU N (qBar 0 1) (Q 0 0) (Q 0 1) ≠ 0 ∧
      rhResidualVec fU N (qBar 0 2) (Q 0 1) (Q 0 2) ≠ 0 ∧
      0 < gorinnVecRHLoss fU N Q qBar 2 ∧
      0 < gorinnVecLoss fU N Q Q Q qBar 2 := by
  intro P N fU Q₀ Q qBar
  have hQ0 : Q 0 0 0 = 1 := by
    dsimp only [Q]; rw [periodicGhostExtend_zero (by norm_num : 2 ≤ 2) Q₀]; simp [Q₀]
  have hQ1 : Q 0 1 0 = -1 := by
    dsimp only [Q]
    have hm := periodicGhostExtend_mem (by norm_num : 2 ≤ 2) Q₀ (k := 1) le_rfl (by norm_num)
    norm_num at hm; rw [hm]; simp [Q₀]
  have hQ2 : Q 0 2 0 = 1 := by
    dsimp only [Q]
    have hm := periodicGhostExtend_mem (by norm_num : 2 ≤ 2) Q₀ (k := 2) (by norm_num) le_rfl
    norm_num at hm; rw [hm]; simp [Q₀]
  have hqBar1 : qBar 0 1 = 0 := by ext d; fin_cases d; simp [qBar, hQ0, hQ1]
  have hqBar2 : qBar 0 2 = 0 := by ext d; fin_cases d; simp [qBar, hQ1, hQ2]
  have hfderiv_N0 : ∀ v : Fin 1 → ℝ, fderiv ℝ N 0 v 0 = (1 / 4 : ℝ) * v 0 := by
    intro v
    have hNpi : HasFDerivAt N (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        fderiv ℝ (gorinnNet P) 0) 0 :=
      hasFDerivAt_pi.mpr fun _ ↦ (differentiable_gorinnNet P 0).hasFDerivAt
    rw [hNpi.fderiv, ContinuousLinearMap.pi_apply, fderiv_gorinnNet_apply]
    simp only [P, ShallowNetwork.Params.single_weights, ShallowNetwork.Params.single_dirs,
      ShallowNetwork.Params.single_biases, Fin.sum_univ_one, Fin.isValue, WithLp.ofLp_toLp,
      Pi.zero_apply, mul_zero, add_zero, logisticSigmoid_zero]
    ring
  have hres_formula : ∀ ql qr : Fin 1 → ℝ,
      rhResidualVec fU N 0 ql qr 0 =
        (1 / 4 : ℝ) * (qr 0 - ql 0) - (logisticSigmoid (qr 0) - logisticSigmoid (ql 0)) := by
    intro ql qr
    rw [rhResidualVec_eq_fderiv]
    have hconst : fderiv ℝ (fun x : Fin 1 → ℝ ↦ fU x (N 0)) 0 = 0 := by
      dsimp only [fU]; exact fderiv_const_apply (N 0)
    have hid : fderiv ℝ (fU (0 : Fin 1 → ℝ)) (N 0) = ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
      dsimp only [fU]; exact fderiv_fun_id
    simp only [Pi.sub_apply, hconst, zero_apply, zero_add, hid, ContinuousLinearMap.id_apply,
      hfderiv_N0]
    have hN_eval : ∀ x : Fin 1 → ℝ, fU x (N x) 0 = logisticSigmoid (x 0) := fun x ↦ by
      dsimp only [fU, N, P]; rw [gorinnNet_single]; simp
    rw [hN_eval qr, hN_eval ql]
  have hres1_eq : rhResidualVec fU N (qBar 0 1) (Q 0 0) (Q 0 1) 0 =
      logisticSigmoid 1 - logisticSigmoid (-1) - 1 / 2 := by
    rw [hqBar1, hres_formula, hQ0, hQ1]; ring
  have hres2_eq : rhResidualVec fU N (qBar 0 2) (Q 0 1) (Q 0 2) 0 =
      -(logisticSigmoid 1 - logisticSigmoid (-1) - 1 / 2) := by
    rw [hqBar2, hres_formula, hQ1, hQ2]; ring
  have hIcc2 : Finset.Icc (1 : ℤ) 2 = {1, 2} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hsumRH_zero : gorinnSumRHLoss fU N Q qBar 2 = 0 := by
    rw [gorinnSumRHLoss_def, Fin.sum_univ_one, sq_eq_zero_iff, norm_eq_zero,
      ← WithLp.toLp_zero 2, (WithLp.toLp_injective 2).eq_iff]
    ext d; obtain rfl : d = 0 := Fin.eq_zero d
    rw [sumRH_apply, show ((2 : ℕ) : ℤ) = 2 by rfl, hIcc2, Finset.sum_pair (by norm_num)]
    rw [show (1 : ℤ) - 1 = 0 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
      hres1_eq, hres2_eq, add_neg_cancel, Pi.zero_apply]
  have hsumFVG_zero : gorinnSumFVGLoss Q Q 2 = 0 := by
    rw [gorinnSumFVGLoss_def, Fin.sum_univ_one]; simp [sumFVG_def]
  have hsumLoss_zero : gorinnSumLoss fU N Q Q Q qBar 2 = 0 := by
    rw [gorinnSumLoss_def, hsumFVG_zero, hsumRH_zero, add_zero]
  have hsig_gap : logisticSigmoid 1 - logisticSigmoid (-1) < 1 / 2 := by
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : logisticSigmoid 1 = Real.exp 1 / (Real.exp 1 + 1) := by
      rw [logisticSigmoid_def, Real.exp_neg]
      field_simp [hexp_pos.ne', (add_pos hexp_pos one_pos).ne']
    have hn1 : logisticSigmoid (-1) = 1 / (Real.exp 1 + 1) := by
      rw [← one_sub_logisticSigmoid 1, h1]
      field_simp [(add_pos hexp_pos one_pos).ne']; ring
    rw [h1, hn1, ← sub_div,
      div_lt_div_iff₀ (add_pos hexp_pos one_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hres1_ne : rhResidualVec fU N (qBar 0 1) (Q 0 0) (Q 0 1) ≠ 0 := fun hz ↦ by
    have h0 := congr_fun hz 0; rw [hres1_eq, Pi.zero_apply] at h0; linarith
  have hres2_ne : rhResidualVec fU N (qBar 0 2) (Q 0 1) (Q 0 2) ≠ 0 := fun hz ↦ by
    have h0 := congr_fun hz 0; rw [hres2_eq, Pi.zero_apply] at h0; linarith
  have hvecRH_pos : 0 < gorinnVecRHLoss fU N Q qBar 2 := by
    by_contra hle
    have h0 : gorinnVecRHLoss fU N Q qBar 2 = 0 :=
      le_antisymm (not_lt.mp hle) (gorinnVecRHLoss_nonneg fU N Q qBar 2)
    rw [gorinnVecRHLoss_eq_zero_iff] at h0
    have hcell := h0 0 1 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    rw [show (1 : ℤ) - 1 = 0 by norm_num] at hcell
    exact hres1_ne ((rhResidualVec_eq_zero_iff fU N (qBar 0 1) (Q 0 0) (Q 0 1)).mpr hcell)
  have hvecLoss_pos : 0 < gorinnVecLoss fU N Q Q Q qBar 2 := by
    rw [gorinnVecLoss_def]
    exact lt_of_lt_of_le hvecRH_pos (le_add_of_nonneg_left (gorinnVecFVGLoss_nonneg Q Q 2))
  exact ⟨hQ0, hQ1, hQ2, hsumRH_zero, hsumLoss_zero, hres1_ne, hres2_ne, hvecRH_pos, hvecLoss_pos⟩

end OptimizationLosses

/-! ### 3. 1D-Closure Exact Secant Roe Theorem and Non-Vacuity Witnesses -/

section SecantClosureRoe

/-- Divided-difference secant slope of `N : ℝ → ℝ`: `(N y - N x) / (y - x)` for `x ≠ y`, extended
continuously along the diagonal `x = y` by `deriv N x`. -/
noncomputable def secantSlope (N : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then deriv N x else (N y - N x) / (y - x)

theorem secantSlope_def (N : ℝ → ℝ) (x y : ℝ) :
    secantSlope N x y = if x = y then deriv N x else (N y - N x) / (y - x) := rfl

@[simp, grind =]
theorem secantSlope_self (N : ℝ → ℝ) (x : ℝ) : secantSlope N x x = deriv N x := by
  simp [secantSlope_def]

/-- Off-diagonal evaluation of `secantSlope`: for `x ≠ y`,
`secantSlope N x y = (N y - N x) / (y - x)`. -/
theorem secantSlope_of_ne {N : ℝ → ℝ} {x y : ℝ} (h : x ≠ y) :
    secantSlope N x y = (N y - N x) / (y - x) := by simp [secantSlope_def, h]

/-- Symmetry of `secantSlope` in `(x, y)`. -/
theorem secantSlope_comm (N : ℝ → ℝ) (x y : ℝ) : secantSlope N x y = secantSlope N y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [secantSlope_of_ne h, secantSlope_of_ne (Ne.symm h)]
    field_simp [sub_ne_zero.mpr (Ne.symm h), sub_ne_zero.mpr h]; ring

/-- Unconditional secant jump identity: `secantSlope N x y * (y - x) = N y - N x`. -/
theorem secantSlope_mul_sub (N : ℝ → ℝ) (x y : ℝ) :
    secantSlope N x y * (y - x) = N y - N x := by
  by_cases h : x = y
  · subst h; simp
  · rw [secantSlope_of_ne h, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

private lemma abs_sub_lt_of_mem_Icc {a b x₀ r z : ℝ}
    (ha : |a - x₀| < r) (hb : |b - x₀| < r) (hz : z ∈ Set.Icc (min a b) (max a b)) :
    |z - x₀| < r := by
  obtain ⟨ha1, ha2⟩ := abs_lt.mp ha
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
  refine abs_lt.mpr ⟨?_, ?_⟩
  · rcases min_le_iff.mp hz.1 with h | h <;> linarith
  · rcases le_max_iff.mp hz.2 with h | h <;> linarith

private lemma exists_secantSlope_eq_deriv {N : ℝ → ℝ} {x y : ℝ} (hne : x ≠ y)
    (hcont : ContinuousOn N (Set.Icc (min x y) (max x y)))
    (hdiff : ∀ z ∈ Set.Ioo (min x y) (max x y), DifferentiableAt ℝ N z) :
    ∃ c ∈ Set.Ioo (min x y) (max x y), secantSlope N x y = deriv N c := by
  obtain ⟨c, hc, hderiv_c⟩ := exists_hasDerivAt_eq_slope N (deriv N) (min_lt_max.mpr hne)
    hcont (fun z hz ↦ (hdiff z hz).hasDerivAt)
  refine ⟨c, hc, ?_⟩
  rw [secantSlope_of_ne hne, hderiv_c]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    field_simp [sub_ne_zero.mpr hgt.ne, sub_ne_zero.mpr hgt.ne']; ring

/-- Mean Value Theorem continuity of `secantSlope`: whenever `N : ℝ → ℝ` is `C¹` at `x₀`,
`secantSlope N p.1 p.2 → deriv N x₀` as `(p.1, p.2) → (x₀, x₀)`. -/
theorem tendsto_secantSlope {N : ℝ → ℝ} {x₀ : ℝ} (hN : ContDiffAt ℝ 1 N x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ secantSlope N p.1 p.2) (nhds (x₀, x₀)) (nhds (deriv N x₀)) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hN.eventually (by norm_num))
  have hcont_deriv : ContinuousAt (deriv N) x₀ := by
    have h1 : deriv N = fun x ↦ fderiv ℝ N x 1 := funext fun x ↦ by simp
    rw [h1]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp
      (hN.continuousAt_fderiv one_ne_zero)
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hcont_deriv ε hε
  refine ⟨min r δ, lt_min hr_pos hδ_pos, fun p hp ↦ ?_⟩
  have hp1_r : |p.1 - x₀| < r := by
    rw [← Real.dist_eq]; exact (le_max_left _ _ |>.trans_lt hp).trans_le (min_le_left _ _)
  have hp2_r : |p.2 - x₀| < r := by
    rw [← Real.dist_eq]; exact (le_max_right _ _ |>.trans_lt hp).trans_le (min_le_left _ _)
  have hp1_δ : |p.1 - x₀| < δ := by
    rw [← Real.dist_eq]; exact (le_max_left _ _ |>.trans_lt hp).trans_le (min_le_right _ _)
  have hp2_δ : |p.2 - x₀| < δ := by
    rw [← Real.dist_eq]; exact (le_max_right _ _ |>.trans_lt hp).trans_le (min_le_right _ _)
  by_cases heq : p.1 = p.2
  · rw [heq, secantSlope_self]; exact hδ (by simpa [Real.dist_eq] using hp2_δ)
  · have hcontOn : ContinuousOn N (Set.Icc (min p.1 p.2) (max p.1 p.2)) := fun z hz ↦
      (hr (by rw [Real.dist_eq]
              exact abs_sub_lt_of_mem_Icc hp1_r hp2_r hz)).continuousAt.continuousWithinAt
    have hdiffOn : ∀ z ∈ Set.Ioo (min p.1 p.2) (max p.1 p.2), DifferentiableAt ℝ N z := by
      intro z hz
      have hz_r : dist z x₀ < r := by
        rw [Real.dist_eq]; exact abs_sub_lt_of_mem_Icc hp1_r hp2_r ⟨hz.1.le, hz.2.le⟩
      exact (hr hz_r).differentiableAt one_ne_zero
    obtain ⟨c, hc, hsec⟩ := exists_secantSlope_eq_deriv heq hcontOn hdiffOn
    rw [hsec]
    exact hδ (by rw [Real.dist_eq]; exact abs_sub_lt_of_mem_Icc hp1_δ hp2_δ ⟨hc.1.le, hc.2.le⟩)

section SecantDefs

variable (fK : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (N : ℝ → ℝ)

/-- Two-component partially known flux `f(u) = f_K(u) + [0, N(u₀)]^T` with scalar closure
`N : ℝ → ℝ` depending only on `u 0`. -/
def secantClosureFlux (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  partiallyKnownFlux fK (fun _ (n : Fin 1 → ℝ) i ↦ if i = 0 then 0 else n 0)
    (fun x _ ↦ N (x 0)) u

theorem secantClosureFlux_def (u : Fin 2 → ℝ) :
    secantClosureFlux fK N u =
      partiallyKnownFlux fK (fun _ (n : Fin 1 → ℝ) i ↦ if i = 0 then 0 else n 0)
        (fun x _ ↦ N (x 0)) u := rfl

@[simp, grind =]
theorem secantClosureFlux_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    secantClosureFlux fK N u i = fK u i + if i = 0 then 0 else N (u 0) := rfl

/-- Exact 2D secant Roe matrix `jacobianMatrix fK qBar + E₂₁(secantSlope N (ql 0) (qr 0))`. -/
noncomputable def secantClosureRoeMatrix (qBar ql qr : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMatrix fK qBar +
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then secantSlope N (ql 0) (qr 0) else 0

theorem secantClosureRoeMatrix_def (qBar ql qr : Fin 2 → ℝ) :
    secantClosureRoeMatrix fK N qBar ql qr =
      jacobianMatrix fK qBar +
        Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then secantSlope N (ql 0) (qr 0) else 0 :=
  rfl

@[simp, grind =]
theorem secantClosureRoeMatrix_apply (qBar ql qr : Fin 2 → ℝ) (i j : Fin 2) :
    secantClosureRoeMatrix fK N qBar ql qr i j =
      jacobianMatrix fK qBar i j +
        if i = 1 ∧ j = 0 then secantSlope N (ql 0) (qr 0) else 0 := rfl

end SecantDefs

/-- **Exact Secant Rankine–Hugoniot Theorem (Pointwise)**: whenever `SatisfiesKnownRoeCond fK qBar
ql qr` holds, `secantClosureRoeMatrix fK N qBar ql qr` satisfies the full Rankine–Hugoniot jump
condition identically for any scalar closure `N : ℝ → ℝ`. -/
theorem secantClosureRoeMatrix_rankineHugoniot_at
    {fK : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (N : ℝ → ℝ) {qBar ql qr : Fin 2 → ℝ}
    (hRoe1 : SatisfiesKnownRoeCond fK qBar ql qr) :
    secantClosureRoeMatrix fK N qBar ql qr *ᵥ (qr - ql) =
      secantClosureFlux fK N qr - secantClosureFlux fK N ql := by
  rw [secantClosureRoeMatrix_def, Matrix.add_mulVec, satisfiesKnownRoeCond_iff.mp hRoe1]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, secantSlope_mul_sub]; ring

/-- **Exact Secant Rankine–Hugoniot Theorem (Domain)**: if `SatisfiesKnownRoeCond fK (h ql qr) ql
qr` holds across `U ×ˢ U`, then `secantClosureRoeMatrix` satisfies `SatisfiesRankineHugoniotOn`
on `U`. -/
theorem secantClosureRoeMatrix_rankineHugoniot
    {fK : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (N : ℝ → ℝ) {h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {U : Set (Fin 2 → ℝ)}
    (hRoe1 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesKnownRoeCond fK (h ql qr) ql qr) :
    SatisfiesRankineHugoniotOn (secantClosureFlux fK N) U
      (fun ql qr ↦ secantClosureRoeMatrix fK N (h ql qr) ql qr) :=
  fun ql hql qr hqr ↦ secantClosureRoeMatrix_rankineHugoniot_at N (hRoe1 ql hql qr hqr)

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Exact Jacobian formula for `secantClosureFlux fK N` when `fK` is differentiable at `u` and
`N` is differentiable at `u 0`. -/
theorem jacobianMatrix_secantClosureFlux {fK : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {N : ℝ → ℝ}
    {u : Fin 2 → ℝ} (hfK : DifferentiableAt ℝ fK u) (hN : DifferentiableAt ℝ N (u 0)) :
    jacobianMatrix (secantClosureFlux fK N) u =
      jacobianMatrix fK u +
        Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then deriv N (u 0) else 0 := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then 0 else N (x 0)
  have hg_diff : DifferentiableAt ℝ g u := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    rcases finTwo_eq i with rfl | rfl
    · exact differentiableAt_const (0 : ℝ)
    · change DifferentiableAt ℝ (fun x : Fin 2 → ℝ ↦ N (x 0)) u
      exact hN.comp u ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
        0).differentiableAt)
  have heq : secantClosureFlux fK N = fun x ↦ fK x + g x := by
    ext x i; rcases finTwo_eq i with rfl | rfl <;> simp [g]
  rw [heq, jacobianMatrix_add hfK hg_diff]
  congr 1
  ext i j
  rw [jacobianMatrix_apply_eq_deriv hg_diff i j, Matrix.of_apply]
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
  · simp [g]
  · simp [g]
  · have hstep : (fun τ : ℝ ↦ g (u + τ • Pi.single 0 (1 : ℝ)) 1) = fun τ : ℝ ↦ N (u 0 + τ) := by
      ext τ; simp [g]
    have hN0 : HasDerivAt N (deriv N (u 0)) (u 0 + 0) := by rw [add_zero]; exact hN.hasDerivAt
    have hcomp : HasDerivAt (fun τ : ℝ ↦ N (u 0 + τ)) (deriv N (u 0) * 1) 0 :=
      hN0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (u 0))
    rw [hstep, hcomp.deriv, mul_one]; simp
  · simp [g]

/-- **Roe Consistency for the 2D Secant Closure Matrix**: if `fK` is `C¹` at every `qHat ∈ U`,
`qBar ql qr → qHat` along the diagonal within `U ×ˢ U`, and `N` is `C¹` at `qHat 0`, then
`secantClosureRoeMatrix` satisfies `IsRoeConsistentOn (secantClosureFlux fK N) U`. -/
theorem secantClosureRoeMatrix_consistent
    {fK : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {N : ℝ → ℝ}
    {h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {U : Set (Fin 2 → ℝ)}
    (hfK : ∀ qHat ∈ U, ContDiffAt ℝ 1 fK qHat)
    (hN : ∀ qHat ∈ U, ContDiffAt ℝ 1 N (qHat 0))
    (hh : ∀ qHat ∈ U,
      Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ h p.1 p.2)
        (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds qHat)) :
    IsRoeConsistentOn (secantClosureFlux fK N) U
      (fun ql qr ↦ secantClosureRoeMatrix fK N (h ql qr) ql qr) := by
  intro qHat hq
  rw [jacobianMatrix_secantClosureFlux ((hfK qHat hq).differentiableAt one_ne_zero)
    ((hN qHat hq).differentiableAt one_ne_zero)]
  have hjac : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ jacobianMatrix fK (h p.1 p.2))
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds (jacobianMatrix fK qHat)) :=
    (continuousAt_jacobianMatrix_of_contDiffAt (hfK qHat hq)).tendsto.comp (hh qHat hq)
  have hcoord : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.1 0, p.2 0))
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds (qHat 0, qHat 0)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_apply 0).comp continuous_snd)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hsec : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ secantSlope N (p.1 0) (p.2 0))
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds (deriv N (qHat 0))) :=
    (tendsto_secantSlope (hN qHat hq)).comp hcoord
  have hmat : Tendsto
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then secantSlope N (p.1 0) (p.2 0) else 0)
      (nhdsWithin (qHat, qHat) (U ×ˢ U))
      (nhds (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then deriv N (qHat 0) else 0)) := by
    change Tendsto
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ fun i j : Fin 2 ↦
        if i = 1 ∧ j = 0 then secantSlope N (p.1 0) (p.2 0) else 0)
      (nhdsWithin (qHat, qHat) (U ×ˢ U))
      (nhds fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then deriv N (qHat 0) else 0)
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
    · simpa using tendsto_const_nhds
    · simpa using tendsto_const_nhds
    · simpa using hsec
    · simpa using tendsto_const_nhds
  simpa [secantClosureRoeMatrix_def] using hjac.add hmat

/-- **Full Roe Matrix Theorem for 1D-Closure Secant Solvers**: combines `C¹` consistency,
hyperbolicity (`IsRoeHyperbolicOn`), and `SatisfiesKnownRoeCond` into `IsRoeMatrixOn`. -/
theorem secantClosureRoeMatrix_isRoeMatrixOn
    {fK : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {N : ℝ → ℝ}
    {h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {U : Set (Fin 2 → ℝ)}
    (hfK : ∀ qHat ∈ U, ContDiffAt ℝ 1 fK qHat)
    (hN : ∀ qHat ∈ U, ContDiffAt ℝ 1 N (qHat 0))
    (hh : ∀ qHat ∈ U,
      Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ h p.1 p.2)
        (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds qHat))
    (hHyp : IsRoeHyperbolicOn U (fun ql qr ↦ secantClosureRoeMatrix fK N (h ql qr) ql qr))
    (hRoe1 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesKnownRoeCond fK (h ql qr) ql qr) :
    IsRoeMatrixOn (secantClosureFlux fK N) U
      (fun ql qr ↦ secantClosureRoeMatrix fK N (h ql qr) ql qr) :=
  ⟨secantClosureRoeMatrix_consistent hfK hN hh, hHyp,
    secantClosureRoeMatrix_rankineHugoniot N hRoe1⟩

/-! #### Non-Vacuity Witnesses -/

private lemma satisfiesKnownRoeCond_zero {D : ℕ} (qBar ql qr : Fin D → ℝ) :
    SatisfiesKnownRoeCond (0 : (Fin D → ℝ) → Fin D → ℝ) qBar ql qr := by
  rw [satisfiesKnownRoeCond_iff, jacobianMatrix_mulVec]
  have hf : (0 : (Fin D → ℝ) → Fin D → ℝ) = fun _ ↦ 0 := rfl
  rw [hf, fderiv_const_apply (0 : Fin D → ℝ), zero_apply, sub_self]

private lemma witnessParams_deriv_coord0_pos (u : Fin 2 → ℝ) :
    0 < fderiv ℝ (gorinnNet witnessParams) u (Pi.single 0 1) := by
  rw [fderiv_gorinnNet_apply]
  refine Finset.sum_pos (fun l _ ↦ ?_) Finset.univ_nonempty
  set z := (∑ d : Fin 2, (witnessParams.dirs l).ofLp d * u d) + witnessParams.biases l
  have hw : 0 < witnessParams.weights l := by rw [witnessParams_weights]; positivity
  have hdot : ∑ d : Fin 2, (witnessParams.dirs l).ofLp d * (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) d =
      1 := by rw [Fin.sum_univ_two]; simp [witnessParams_dirs]
  rw [hdot, mul_one]
  exact mul_pos hw (mul_pos (logisticSigmoid_pos z) (sub_pos.mpr (logisticSigmoid_lt_one z)))

private lemma swConvective_roe_id (ql0 qr0 a b ql1 qr1 : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) (hsum : a ^ 2 + b ^ 2 ≠ 0) (ha2 : a ^ 2 = ql0) (hb2 : b ^ 2 = qr0) :
    -((a ^ 2 + b ^ 2) / 2 * (ql1 / a + qr1 / b) / (a + b)) ^ 2 / ((a ^ 2 + b ^ 2) / 2) ^ 2 *
        (qr0 - ql0) +
      2 * ((a ^ 2 + b ^ 2) / 2 * (ql1 / a + qr1 / b) / (a + b)) / ((a ^ 2 + b ^ 2) / 2) *
        (qr1 - ql1) = qr1 ^ 2 / qr0 - ql1 ^ 2 / ql0 := by
  subst ql0 qr0; field_simp [ha, hb, hab, hsum]; ring

/-- **Non-Vacuity Witness 1 (5-neuron `witnessParams`)**: instantiates
`gorinn_prop1_rankineHugoniot` on the 5-neuron shallow sigmoid network `witnessParams` (`D = 2`,
`L = 5`, `M = 1`) at distinct states `ql = 0` and `qr = Pi.single 0 1`. -/
theorem witness_gorinn_prop1_witnessParams :
    let fK : (Fin 2 → ℝ) → (Fin 2 → ℝ) := 0
    let fU : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun _ n i ↦ if i = 0 then n 0 else 0
    let N : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ gorinnNet witnessParams u
    let ql : Fin 2 → ℝ := 0
    let qr : Fin 2 → ℝ := Pi.single 0 1
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      SatisfiesRankineHugoniotOn (partiallyKnownFlux fK fU N) {ql, qr}
        (gorinnRoeMatrix fK fU N (fun _ _ ↦ c • qr)) ∧
      ql ≠ qr ∧ partiallyKnownFlux fK fU N qr ≠ partiallyKnownFlux fK fU N ql := by
  intro fK fU N ql qr
  let φ : ℝ → ℝ := fun t ↦ gorinnNet witnessParams (t • qr)
  have hderiv_φ : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ (gorinnNet witnessParams) (t • qr) qr) t :=
    fun t ↦ by
      have h : HasDerivAt (gorinnNet witnessParams ∘ fun s : ℝ ↦ id s • qr)
          (fderiv ℝ (gorinnNet witnessParams) (t • qr) ((1 : ℝ) • qr)) t :=
        (differentiable_gorinnNet witnessParams (t • qr)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).smul_const qr)
      simpa only [Function.comp_def, id_eq, one_smul] using h
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ fderiv ℝ (gorinnNet witnessParams) (t • qr) qr) zero_lt_one
    (fun t _ ↦ (hderiv_φ t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv_φ t)
  have hgap : fderiv ℝ (gorinnNet witnessParams) (c • qr) qr =
      gorinnNet witnessParams qr - gorinnNet witnessParams ql := by
    have hφ0 : φ 0 = gorinnNet witnessParams ql := by simp [φ, ql]
    have hφ1 : φ 1 = gorinnNet witnessParams qr := by simp [φ]
    rw [hslope, hφ0, hφ1, sub_zero, div_one]
  have hN_fderiv : ∀ u v : Fin 2 → ℝ,
      fderiv ℝ N u v = fun _ ↦ fderiv ℝ (gorinnNet witnessParams) u v := fun u v ↦ by
    have hpi := hasFDerivAt_pi.mpr fun _ : Fin 1 ↦
      (differentiable_gorinnNet witnessParams u).hasFDerivAt
    rw [hpi.fderiv]; rfl
  have hRoe2_pair : SatisfiesUnknownRoeCond fU N (c • qr) ql qr := by
    rw [satisfiesUnknownRoeCond_iff, unknownRoeMatrix_mulVec]
    have hconst : fderiv ℝ (fun x : Fin 2 → ℝ ↦ fU x (N (c • qr))) (c • qr) = 0 := by
      change fderiv ℝ (fun _ : Fin 2 → ℝ ↦ fU (c • qr) (N (c • qr))) (c • qr) = 0
      exact fderiv_const_apply _
    have hfU_der : HasFDerivAt (fU (c • qr))
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 else 0)
        (N (c • qr)) :=
      hasFDerivAt_pi.mpr fun i ↦ by
        rcases finTwo_eq i with rfl | rfl
        · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
        · exact hasFDerivAt_const _ _
    rw [hconst, zero_apply, zero_add, hfU_der.fderiv]
    ext i; rcases finTwo_eq i with rfl | rfl
    · simp only [ContinuousLinearMap.pi_apply, ↓reduceIte, ContinuousLinearMap.proj_apply,
        fU, hN_fderiv, ql, sub_zero]
      exact hgap
    · simp [fU]
  have hRoe2_swap : SatisfiesUnknownRoeCond fU N (c • qr) qr ql := by
    rw [satisfiesUnknownRoeCond_iff, show ql - qr = -(qr - ql) by abel, Matrix.mulVec_neg,
      satisfiesUnknownRoeCond_iff.mp hRoe2_pair]; abel
  have hRH : SatisfiesRankineHugoniotOn (partiallyKnownFlux fK fU N) {ql, qr}
      (gorinnRoeMatrix fK fU N (fun _ _ ↦ c • qr)) := by
    refine gorinn_prop1_rankineHugoniot (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun _ _ _ _ ↦ ?_) (fun _ _ _ _ ↦ differentiable_gorinnNet_lift witnessParams _)
      (fun _ _ _ _ ↦ satisfiesKnownRoeCond_zero _ _ _) (fun x hx y hy ↦ ?_)
    · change DifferentiableAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        fun i : Fin 2 ↦ if i = 0 then p.2 0 else 0) _
      refine differentiableAt_pi.mpr fun i ↦ ?_
      rcases finTwo_eq i with rfl | rfl
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
          0).differentiableAt.comp _ differentiableAt_snd
      · exact differentiableAt_const _
    · rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact satisfiesUnknownRoeCond_self fU N _ _
        · rw [Set.mem_singleton_iff.mp hy']; exact hRoe2_pair
      · rw [Set.mem_singleton_iff.mp hx']
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact hRoe2_swap
        · rw [Set.mem_singleton_iff.mp hy']; exact satisfiesUnknownRoeCond_self fU N _ _
  refine ⟨c, hc, hRH, fun heq ↦ by have h0 := congr_fun heq 0; simp [ql, qr] at h0, fun heq ↦ ?_⟩
  have h0 := congr_fun heq 0
  simp only [partiallyKnownFlux_apply, Pi.add_apply, fK, Pi.zero_apply, zero_add, fU, ↓reduceIte,
    N] at h0
  linarith [hgap, witnessParams_deriv_coord0_pos (c • qr)]

/-- **Non-Vacuity Witness 2 (Global Quadratic Flux & Periodic Conservative Godunov)**:
for `D = 1, M = 1`, quadratic Burgers flux `N u := fun _ ↦ (u 0)^2 / 2`, and arithmetic average
`h ql qr := (1 / 2 : ℝ) • (ql + qr)`, certifies `IsRoeMatrixOn` on `Set.univ` and exact 2-cell
periodic conservation via `gorinn_prop1_conservative`. -/
theorem witness_gorinn_isRoeMatrixOn_quadratic :
    let fK : (Fin 1 → ℝ) → (Fin 1 → ℝ) := 0
    let fU : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ n ↦ n
    let N : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ (u 0) ^ 2 / 2
    let h : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun ql qr ↦ (1 / 2 : ℝ) • (ql + qr)
    let Q₀ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 3
    let Q : ℤ → Fin 1 → ℝ := periodicGhostExtend (by norm_num : 2 ≤ 2) Q₀
    let s : ℤ → Fin 1 → ℝ := fun j _ ↦ gorinnRoeMatrix fK fU N h (Q j) (Q (j + 1)) 0 0
    let W : ℤ → Fin 1 → Fin 1 → ℝ := fun j _ ↦ Q (j + 1) - Q j
    IsRoeMatrixOn (partiallyKnownFlux fK fU N) Set.univ (gorinnRoeMatrix fK fU N h) ∧
      (∀ j : ℤ, fluctNeg (s j) (W j) + fluctPos (s j) (W j) =
        partiallyKnownFlux fK fU N (Q (j + 1)) - partiallyKnownFlux fK fU N (Q j)) ∧
      (∑ i ∈ Finset.Icc (1 : ℤ) 2,
          godunovHRStep (1 / 4) 1 (fluctPos (s (i - 1)) (W (i - 1))) (fluctNeg (s i) (W i))
            0 0 (Q i) =
        ∑ i ∈ Finset.Icc (1 : ℤ) 2, Q i) := by
  intro fK fU N h Q₀ Q s W
  have hN_c1 : ContDiff ℝ 1 N :=
    contDiff_pi.mpr fun _ ↦ ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).pow 2).div_const 2
  have hN_diff : Differentiable ℝ N := hN_c1.differentiable one_ne_zero
  have hh_tend : ∀ qHat ∈ (Set.univ : Set (Fin 1 → ℝ)),
      Tendsto (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ h p.1 p.2)
        (nhdsWithin (qHat, qHat) (Set.univ ×ˢ Set.univ)) (nhds qHat) := fun qHat _ ↦ by
    have hcont : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 2 : ℝ) • (p.1 + p.2)) :=
      (continuous_const : Continuous (fun _ : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 2 : ℝ))).smul
        (continuous_fst.add continuous_snd)
    have hdiag : (1 / 2 : ℝ) • (qHat + qHat) = qHat := by ext d; simp; ring
    have hlim := (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
      nhdsWithin (qHat, qHat) (Set.univ ×ˢ Set.univ) ≤ nhds (qHat, qHat)))
    rw [hdiag] at hlim
    exact hlim
  have hN_fderiv : ∀ u : Fin 1 → ℝ,
      fderiv ℝ N u = ContinuousLinearMap.pi fun _ : Fin 1 ↦
        u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 := fun u ↦ by
    refine (hasFDerivAt_pi.mpr fun _ ↦ ?_).fderiv
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt (x := u)
    simpa only [div_eq_mul_inv, one_div, one_mul, ContinuousLinearMap.proj_apply] using
      ((hproj.pow 2).mul_const (1 / 2 : ℝ)).congr_fderiv (by ext v; simp; ring)
  have hRoe2 : ∀ ql qr : Fin 1 → ℝ, SatisfiesUnknownRoeCond fU N (h ql qr) ql qr := by
    intro ql qr
    rw [satisfiesUnknownRoeCond_iff, unknownRoeMatrix_mulVec]
    dsimp only [fU]
    rw [fderiv_const_apply, fderiv_fun_id, zero_apply, zero_add,
      ContinuousLinearMap.id_apply, hN_fderiv]
    ext d; obtain rfl : d = 0 := Fin.eq_zero d
    simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.sub_apply, smul_eq_mul, N, h, Pi.smul_apply, Pi.add_apply]
    ring
  have hRoe : IsRoeMatrixOn (partiallyKnownFlux fK fU N) Set.univ (gorinnRoeMatrix fK fU N h) :=
    gorinn_isRoeMatrixOn (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ by change ContDiffAt ℝ 1 Prod.snd _; exact contDiffAt_snd)
      (fun _ _ ↦ hN_c1.contDiffAt) hh_tend
      (fun _ _ _ _ ↦ differentiableAt_const _) (fun _ _ _ _ ↦ differentiableAt_snd)
      (fun ql _ qr _ ↦ hN_diff (h ql qr)) (fun _ _ _ _ ↦ isRealDiagonalizable_finOne _)
      (fun _ _ _ _ ↦ satisfiesKnownRoeCond_zero _ _ _) (fun ql _ qr _ ↦ hRoe2 ql qr)
  have heig : ∀ j : ℤ, ∀ p : Fin 1,
      gorinnRoeMatrix fK fU N h (Q j) (Q (j + 1)) *ᵥ W j p = s j p • W j p := fun j p ↦ by
    obtain rfl : p = 0 := Fin.eq_zero p
    ext d; obtain rfl : d = 0 := Fin.eq_zero d
    simp [s, W, Matrix.mulVec, dotProduct]
  have hsumW : ∀ j : ℤ, ∑ p : Fin 1, W j p = Q (j + 1) - Q j := fun j ↦ Fin.sum_univ_one _
  obtain ⟨hflux, _, hper⟩ := gorinn_prop1_conservative (1 / 4) 1 Q 0 s W
    (fun _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_snd)
    (fun j ↦ hN_diff (h (Q j) (Q (j + 1)))) (fun _ ↦ satisfiesKnownRoeCond_zero _ _ _)
    (fun j ↦ hRoe2 (Q j) (Q (j + 1))) heig hsumW
  have hQper : ∀ j : ℤ, Q (j + (2 : ℕ)) = Q j := periodicGhostExtend_add_nat (by norm_num) Q₀
  have hstep : ∀ j : ℤ, Q (j + (2 : ℕ) + 1) = Q (j + 1) := fun j ↦ by
    rw [show j + (2 : ℕ) + 1 = (j + 1) + (2 : ℕ) by omega]; exact hQper (j + 1)
  exact ⟨hRoe, hflux, hper (by norm_num : 1 ≤ 2) hQper
    (fun j ↦ by ext p; dsimp only [s]; rw [hQper j, hstep j])
    (fun j ↦ by ext p d; dsimp only [W]; rw [hQper j, hstep j]) (fun _ ↦ rfl)⟩

/-- **Non-Vacuity Witness 3 (2D Shallow-Water / Payne–Whitham Convective Flux with 5-Neuron
`witnessParams` Pressure Closure)**: on `{u : Fin 2 → ℝ | 0 < u 0}`, combining the known
convective flux `fK([h, q]) = [q, q^2 / h]`, the Roe average `h(ql, qr)`, and the 5-neuron
`witnessParams` pressure closure yields a full 2D `IsRoeMatrixOn (secantClosureFlux fK N) U`. -/
theorem witness_secantClosureRoeMatrix_witnessParams :
    let U : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | 0 < u 0}
    let fK : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0
    let N : ℝ → ℝ := fun x ↦ gorinnNet witnessParams (fun i ↦ if i = 0 then x else 0)
    let h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ql qr i ↦
      if i = 0 then (ql 0 + qr 0) / 2
      else ((ql 0 + qr 0) / 2) * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
        (Real.sqrt (ql 0) + Real.sqrt (qr 0))
    IsRoeMatrixOn (secantClosureFlux fK N) U
      (fun ql qr ↦ secantClosureRoeMatrix fK N (h ql qr) ql qr) := by
  intro U fK N h
  have hfK_c1 : ∀ qHat ∈ U, ContDiffAt ℝ 1 fK qHat := fun qHat hq ↦ by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    rcases finTwo_eq i with rfl | rfl
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffAt
    · exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffAt.pow 2).div
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffAt hq.ne'
  have hN_c1 : ContDiff ℝ 1 N := (contDiff_gorinnNet witnessParams).comp
    (contDiff_pi.mpr fun i ↦ by
      rcases finTwo_eq i with rfl | rfl <;> [exact contDiff_id; exact contDiff_const])
  have hh_tend : ∀ qHat ∈ U,
      Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ h p.1 p.2)
        (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds qHat) := by
    intro qHat hq
    have hsq_pos : 0 < Real.sqrt (qHat 0) := Real.sqrt_pos.mpr hq
    have hden_ne : Real.sqrt (qHat 0) + Real.sqrt (qHat 0) ≠ 0 := (add_pos hsq_pos hsq_pos).ne'
    have hcont : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ h p.1 p.2) (qHat, qHat) := by
      refine continuousAt_pi.mpr fun i ↦ ?_
      rcases finTwo_eq i with rfl | rfl
      · exact (((continuous_apply 0).comp continuous_fst).add
          ((continuous_apply 0).comp continuous_snd)).continuousAt.div_const 2
      · have h0 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.1 0 + p.2 0) / 2)
            (qHat, qHat) :=
          (((continuous_apply 0).comp continuous_fst).add
            ((continuous_apply 0).comp continuous_snd)).continuousAt.div_const 2
        have h1 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1 / Real.sqrt (p.1 0))
            (qHat, qHat) := ((continuous_apply 1).comp continuous_fst).continuousAt.div
              (((continuous_apply 0).comp continuous_fst).continuousAt.sqrt) hsq_pos.ne'
        have h2 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1 / Real.sqrt (p.2 0))
            (qHat, qHat) := ((continuous_apply 1).comp continuous_snd).continuousAt.div
              (((continuous_apply 0).comp continuous_snd).continuousAt.sqrt) hsq_pos.ne'
        have h3 : ContinuousAt
            (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Real.sqrt (p.1 0) + Real.sqrt (p.2 0))
            (qHat, qHat) := (((continuous_apply 0).comp continuous_fst).continuousAt.sqrt).add
              (((continuous_apply 0).comp continuous_snd).continuousAt.sqrt)
        exact (h0.mul (h1.add h2)).div h3 hden_ne
    have hdiag : h qHat qHat = qHat := by
      ext i; rcases finTwo_eq i with rfl | rfl
      · simp [h]
      · simp only [h, one_ne_zero, ↓reduceIte]
        have hsq : Real.sqrt (qHat 0) ^ 2 = qHat 0 := Real.sq_sqrt hq.le
        field_simp [hsq_pos.ne', hden_ne]; rw [hsq]; ring
    simpa [hdiag] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hjac_fK : ∀ u : Fin 2 → ℝ, 0 < u 0 →
      jacobianMatrix fK u = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else 1)
        else if j = 0 then -(u 1) ^ 2 / (u 0) ^ 2 else 2 * u 1 / u 0 := by
    intro u hu; ext i j
    rw [jacobianMatrix_apply_eq_deriv ((hfK_c1 u hu).differentiableAt one_ne_zero) i j,
      Matrix.of_apply]
    rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
    · simp [fK]
    · have hline : (fun τ : ℝ ↦ fK (u + τ • Pi.single 1 (1 : ℝ)) 0) = fun τ : ℝ ↦ u 1 + τ := by
        ext τ; simp [fK]
      have hd : HasDerivAt (fun τ : ℝ ↦ u 1 + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (u 1)
      rw [hline, hd.deriv]; simp
    · have hline : (fun τ : ℝ ↦ fK (u + τ • Pi.single 0 (1 : ℝ)) 1) =
          fun τ : ℝ ↦ (u 1) ^ 2 / (u 0 + τ) := by ext τ; simp [fK]
      have hd : HasDerivAt (fun τ : ℝ ↦ (u 1) ^ 2 / (u 0 + τ))
          ((0 * (u 0 + 0) - (u 1) ^ 2 * 1) / (u 0 + 0) ^ 2) 0 :=
        (hasDerivAt_const (0 : ℝ) ((u 1) ^ 2)).fun_div
          ((hasDerivAt_id (0 : ℝ)).const_add (u 0)) (by simpa using hu.ne')
      rw [hline, hd.deriv]; simp
    · have hline : (fun τ : ℝ ↦ fK (u + τ • Pi.single 1 (1 : ℝ)) 1) =
          fun τ : ℝ ↦ (u 1 + τ) ^ 2 / u 0 := by ext τ; simp [fK]
      have hd : HasDerivAt (fun τ : ℝ ↦ (u 1 + τ) ^ 2 / u 0) (2 * u 1 / u 0) 0 := by
        simpa [pow_one] using (((hasDerivAt_id (0 : ℝ)).const_add (u 1)).pow 2).div_const (u 0)
      rw [hline, hd.deriv]; simp
  have hRoe1 : ∀ ql ∈ U, ∀ qr ∈ U, SatisfiesKnownRoeCond fK (h ql qr) ql qr := by
    intro ql hql qr hqr; change 0 < ql 0 at hql; change 0 < qr 0 at hqr
    rw [satisfiesKnownRoeCond_iff, hjac_fK (h ql qr) (by simp only [h, ↓reduceIte]; linarith)]
    ext i; rcases finTwo_eq i with rfl | rfl
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fK]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.sub_apply, fK,
        one_ne_zero, ↓reduceIte]
      have ha_pos : 0 < Real.sqrt (ql 0) := Real.sqrt_pos.mpr hql
      have hb_pos : 0 < Real.sqrt (qr 0) := Real.sqrt_pos.mpr hqr
      have ha2 : Real.sqrt (ql 0) ^ 2 = ql 0 := Real.sq_sqrt hql.le
      have hb2 : Real.sqrt (qr 0) ^ 2 = qr 0 := Real.sq_sqrt hqr.le
      have h0_eq : h ql qr 0 = (Real.sqrt (ql 0) ^ 2 + Real.sqrt (qr 0) ^ 2) / 2 := by
        simp [h, ha2, hb2]
      have h1_eq : h ql qr 1 = ((Real.sqrt (ql 0) ^ 2 + Real.sqrt (qr 0) ^ 2) / 2) *
          (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
          (Real.sqrt (ql 0) + Real.sqrt (qr 0)) := by simp [h, ha2, hb2]
      rw [h0_eq, h1_eq]
      exact swConvective_roe_id (ql 0) (qr 0) (Real.sqrt (ql 0)) (Real.sqrt (qr 0))
        (ql 1) (qr 1) ha_pos.ne' hb_pos.ne' (add_pos ha_pos hb_pos).ne'
        (add_pos (pow_pos ha_pos 2) (pow_pos hb_pos 2)).ne' ha2 hb2
  have hderiv_N_pos : ∀ x : ℝ, 0 < deriv N x := fun x ↦ by
    let e0 : Fin 2 → ℝ := Pi.single 0 1
    have hfun : (fun t : ℝ ↦ gorinnNet witnessParams (fun i : Fin 2 ↦ if i = 0 then t else 0)) =
        fun t : ℝ ↦ gorinnNet witnessParams (t • e0) := by
      ext t; congr 1; ext i; rcases finTwo_eq i with rfl | rfl <;> simp [e0]
    have hcomp : HasDerivAt (gorinnNet witnessParams ∘ fun t : ℝ ↦ id t • e0)
        (fderiv ℝ (gorinnNet witnessParams) (x • e0) ((1 : ℝ) • e0)) x :=
      (differentiable_gorinnNet witnessParams _).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).smul_const e0)
    have hhas : HasDerivAt N (fderiv ℝ (gorinnNet witnessParams) (x • e0) e0) x := by
      change HasDerivAt (fun t ↦ gorinnNet witnessParams
        (fun i : Fin 2 ↦ if i = 0 then t else 0)) _ x
      rw [hfun]; simpa only [Function.comp_def, id_eq, one_smul] using hcomp
    rw [hhas.deriv]; exact witnessParams_deriv_coord0_pos _
  have hsec_pos : ∀ x y : ℝ, 0 < secantSlope N x y := fun x y ↦ by
    by_cases heq : x = y
    · subst heq; rw [secantSlope_self]; exact hderiv_N_pos x
    · obtain ⟨c, _, hsec⟩ := exists_secantSlope_eq_deriv heq
        (fun _ _ ↦ hN_c1.continuous.continuousAt.continuousWithinAt)
        (fun z _ ↦ (hN_c1.differentiable one_ne_zero) z)
      rw [hsec]; exact hderiv_N_pos c
  have hHyp : IsRoeHyperbolicOn U (fun ql qr ↦ secantClosureRoeMatrix fK N (h ql qr) ql qr) := by
    intro ql hql qr hqr
    have hqBar0 : 0 < h ql qr 0 := by simp only [h, ↓reduceIte]; exact half_pos (add_pos hql hqr)
    refine isRealDiagonalizable_of_trace_sq_sub_four_det_pos ?_
    dsimp only
    rw [secantClosureRoeMatrix_def, hjac_fK (h ql qr) hqBar0, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.of_apply, Fin.isValue, zero_ne_one, and_false,
      ↓reduceIte, add_zero, one_ne_zero, false_and, true_and]
    have hdisc : (0 + 2 * h ql qr 1 / h ql qr 0) ^ 2 -
        4 * (0 * (2 * h ql qr 1 / h ql qr 0) -
          1 * (-(h ql qr 1) ^ 2 / (h ql qr 0) ^ 2 + secantSlope N (ql 0) (qr 0))) =
        4 * secantSlope N (ql 0) (qr 0) := by field_simp [hqBar0.ne']; ring
    rw [hdisc]
    exact mul_pos (by norm_num) (hsec_pos (ql 0) (qr 0))
  exact secantClosureRoeMatrix_isRoeMatrixOn hfK_c1 (fun _ _ ↦ hN_c1.contDiffAt) hh_tend hHyp hRoe1

end SecantClosureRoe

end Papers.arxiv_2410_22193
