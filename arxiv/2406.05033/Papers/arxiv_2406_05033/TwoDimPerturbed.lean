/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_05033.OneDimPerturbed
public import Papers.arxiv_2406_05033.Setup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Dimensional Directional ReLU Perturbation and Regularity (`lemma:ell-eps-cont-diff-2d`)

Formalizes the two-dimensional directional smooth ReLU perturbation `ellEps2D ℓ p ε w` obtained
by composing the one-dimensional perturbation `ellEps1D` with the linear functional
`w ↦ ⟪p, w⟫_ℝ`, together with its global continuity, off-singularity `C^1` regularity, `C^1`
spatial gradient, rank-one Hessian formula, continuous mixed spatial gradient of `∂_ε`, and
second partial derivative in `ε` on `{0 < ⟪p, w⟫_ℝ}`.

## Main declarations

* `Papers.arxiv_2406_05033.ellEps2D`: directional rescaled loss `ellEps1D ℓ ε ⟪p, w⟫_ℝ`.
* `Papers.arxiv_2406_05033.ellEpsHessScale`: scalar Hessian factor `ellEpsDerivWW ℓ ε u`.
* `Papers.arxiv_2406_05033.ellEps2D_du`, `Papers.arxiv_2406_05033.ellEps2D_de`,
  `Papers.arxiv_2406_05033.ellEps2D_dee`: scalar slope factor of `∇_w`, `∂_ε`, and `∂²_ε`.
* `Papers.arxiv_2406_05033.ellEps2D_hasGradientAt`,
  `Papers.arxiv_2406_05033.ellEps2D_de_hasGradientAt`,
  `Papers.arxiv_2406_05033.ellEps2D_de_grad_continuousOn`,
  `Papers.arxiv_2406_05033.ellEps2D_symmHessianMatrix_eq`,
  `Papers.arxiv_2406_05033.ell_eps_cont_diff_2d`: spatial gradients of `ellEps2D` and `∂_ε`,
  continuity of `∇_w(∂_ε)`, rank-one Hessian, and joint regularity (`lemma:ell-eps-cont-diff-2d`).

## Source correspondence

Read against `sections/appendix/app-2d-proofs.tex`
(`arXiv:2406.05033v3`, lines 330–389):
* `\label{lemma:ell-eps-cont-diff-2d}`:
  `ellEps2D`, `ellEpsHessScale`, `ellEps2D_du`, `ellEps2D_de`, `ellEps2D_dee`,
  `ellEps2D_continuous`, `ellEps2D_contDiffOn`, `ellEps2D_du_smul_contDiffOn`,
  `ellEps2D_de_hasGradientAt`, `ellEps2D_de_grad_continuousOn`,
  `ellEps2D_symmHessianMatrix_eq`, `ell_eps_cont_diff_2d`.

## Formalization notes

None for this lemma (see `Papers.arxiv_2406_05033.ErrataPerturbed` for the missing second kick
kink hyperplane in `lemma:perturbed-T-differentiable-2d`).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_05033

/-! ### 1. Directional Perturbation Definitions and Basic Identities -/

/-- Two-dimensional directional rescaled perturbation `ε^2 * ℓ (-⟪p, w⟫_ℝ / ε^2)` for `ε ≠ 0`
and `max (-⟪p, w⟫_ℝ) 0` for `ε = 0`. -/
def ellEps2D (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ellEps1D ℓ ε ⟪p, w⟫_ℝ

theorem ellEps2D_def (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D ℓ p ε w = ellEps1D ℓ ε ⟪p, w⟫_ℝ := by rfl

@[simp] theorem ellEps2D_apply (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D ℓ p ε w = ellEps1D ℓ ε ⟪p, w⟫_ℝ := by rfl

theorem ellEps2D_of_ne_zero (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : ε ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D ℓ p ε w = ε ^ 2 * ℓ (-⟪p, w⟫_ℝ / ε ^ 2) := by
  rw [ellEps2D_def, ellEps1D_of_ne_zero ℓ hε]

theorem ellEps2D_zero (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D ℓ p 0 w = max (-⟪p, w⟫_ℝ) 0 := by
  rw [ellEps2D_def, ellEps1D_zero]

theorem ellEps2D_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ellEps2D ℓ p ε w :=
  ellEps1D_nonneg hℓ ε ⟪p, w⟫_ℝ

theorem ellEps2D_convexOn_w {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    ConvexOn ℝ Set.univ (ellEps2D ℓ p ε) := by
  have heq : ellEps2D ℓ p ε = (fun u : ℝ ↦ ellEps1D ℓ ε u) ∘ (innerSL ℝ p).toLinearMap := by
    ext w; simp
  rw [heq]
  exact (ellEps1D_convexOn_w hℓ ε).comp_linearMap (innerSL ℝ p).toLinearMap

/-- Scalar Hessian prefactor `(ε ^ 2)⁻¹ * ℓ''(-u / ε ^ 2)` for `ε ≠ 0` and `0` at `ε = 0`. -/
def ellEpsHessScale (ℓ : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  ellEpsDerivWW ℓ ε u

theorem ellEpsHessScale_def (ℓ : ℝ → ℝ) (ε u : ℝ) :
    ellEpsHessScale ℓ ε u = ellEpsDerivWW ℓ ε u := by rfl

@[simp] theorem ellEpsHessScale_apply (ℓ : ℝ → ℝ) (ε u : ℝ) :
    ellEpsHessScale ℓ ε u = ellEpsDerivWW ℓ ε u := by rfl

theorem ellEpsHessScale_of_ne_zero (ℓ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) :
    ellEpsHessScale ℓ ε u = (ε ^ 2)⁻¹ * deriv (deriv ℓ) (-u / ε ^ 2) := by
  rw [ellEpsHessScale_def, ellEpsDerivWW_of_ne_zero ℓ hε]

theorem ellEpsHessScale_zero (ℓ : ℝ → ℝ) (u : ℝ) :
    ellEpsHessScale ℓ 0 u = 0 := by
  rw [ellEpsHessScale_def, ellEpsDerivWW_zero]

/-- Scalar slope factor of `∇_w (ellEps2D ℓ p ε) w`, so `∇_w = ellEps2D_du ℓ p ε w • p`. -/
def ellEps2D_du (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ellEpsDerivW ℓ ε ⟪p, w⟫_ℝ

theorem ellEps2D_du_def (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D_du ℓ p ε w = ellEpsDerivW ℓ ε ⟪p, w⟫_ℝ := by rfl

@[simp] theorem ellEps2D_du_apply (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D_du ℓ p ε w = ellEpsDerivW ℓ ε ⟪p, w⟫_ℝ := by rfl

/-- Partial derivative `∂_ε (ellEps2D ℓ p ε w)` away from `{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
def ellEps2D_de (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ellEpsDerivEps ℓ ε ⟪p, w⟫_ℝ

theorem ellEps2D_de_def (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D_de ℓ p ε w = ellEpsDerivEps ℓ ε ⟪p, w⟫_ℝ := by rfl

@[simp] theorem ellEps2D_de_apply (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D_de ℓ p ε w = ellEpsDerivEps ℓ ε ⟪p, w⟫_ℝ := by rfl

/-- Second partial derivative `∂²_ε (ellEps2D ℓ p ε w)` on `{0 < ⟪p, w⟫_ℝ}`. -/
def ellEps2D_dee (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ellEpsDerivEpsEps ℓ ε ⟪p, w⟫_ℝ

theorem ellEps2D_dee_def (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D_dee ℓ p ε w = ellEpsDerivEpsEps ℓ ε ⟪p, w⟫_ℝ := by rfl

@[simp] theorem ellEps2D_dee_apply (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ellEps2D_dee ℓ p ε w = ellEpsDerivEpsEps ℓ ε ⟪p, w⟫_ℝ := by rfl

/-! ### 2. Regularity, Gradient, and Rank-One Hessian of `ellEps2D` -/

private noncomputable def phiP (p : EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).prod
    ((innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))))

private lemma phiP_apply (p : EuclideanSpace ℝ (Fin 2)) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    phiP p q = (q.1, ⟪p, q.2⟫_ℝ) := rfl

/-- Joint continuity of `(ε, w) ↦ ellEps2D ℓ p ε w` on all of `ℝ × ℝ^2`. -/
theorem ellEps2D_continuous {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D ℓ p q.1 q.2) := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D ℓ p q.1 q.2) =
      (fun r : ℝ × ℝ ↦ ellEps1D ℓ r.1 r.2) ∘ (phiP p) := by
    ext q; simp [phiP_apply]
  rw [heq]
  exact (continuous_ellEps1D hℓ).comp (phiP p).continuous

/-- Joint `C^1` smoothness of `(ε, w) ↦ ellEps2D ℓ p ε w` away from
`{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
theorem ellEps2D_contDiffOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D ℓ p q.1 q.2)
      {q | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)} := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D ℓ p q.1 q.2) =
      (fun r : ℝ × ℝ ↦ ellEps1D ℓ r.1 r.2) ∘ (phiP p) := by
    ext q; simp [phiP_apply]
  rw [heq]
  exact (ellEps1D_contDiffOn hℓ).comp (phiP p).contDiff.contDiffOn
    fun q hq ↦ by simpa [phiP_apply, Prod.ext_iff] using hq

/-- For fixed `ε ≠ 0`, `w ↦ ellEps2D ℓ p ε w` is `C^3` on all of `ℝ^2`. -/
theorem ellEps2D_contDiff_of_ne_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ 3 (ellEps2D ℓ p ε) := by
  have heq : ellEps2D ℓ p ε = fun w ↦ ε ^ 2 * ℓ (-(ε ^ 2)⁻¹ * innerSL ℝ p w) := by
    ext w; rw [ellEps2D_of_ne_zero ℓ p hε w, innerSL_apply_apply]; ring_nf
  rw [heq]
  exact contDiff_const.mul (hℓ.contDiff.comp (contDiff_const.mul (innerSL ℝ p).contDiff))

/-- `HasGradientAt` for `w ↦ ellEps2D ℓ p ε w` away from `{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
theorem ellEps2D_hasGradientAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hq : ¬ (ε = 0 ∧ ⟪p, w⟫_ℝ = 0)) :
    HasGradientAt (ellEps2D ℓ p ε) (ellEps2D_du ℓ p ε w • p) w := by
  have h1 := ellEps1D_hasDerivAt_w hℓ (p := (ε, ⟪p, w⟫_ℝ))
    (by simpa [Prod.ext_iff] using hq)
  have hcomp := h1.comp_hasFDerivAt w (innerSL ℝ p).hasFDerivAt
  have heq : ((fun w_1 ↦ ellEps1D ℓ (ε, ⟪p, w⟫_ℝ).1 w_1) ∘ ⇑(innerSL ℝ p)) =
      ellEps2D ℓ p ε := by
    ext x; simp
  rw [heq] at hcomp
  refine hasGradientAt_iff_hasFDerivAt.mpr (hcomp.congr_fderiv ?_)
  ext v
  simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]

/-- Gradient formula `∇_w (ellEps2D ℓ p ε) w = ellEps2D_du ℓ p ε w • p` away from the
singularity. -/
theorem ellEps2D_gradient_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hq : ¬ (ε = 0 ∧ ⟪p, w⟫_ℝ = 0)) :
    gradient (ellEps2D ℓ p ε) w = ellEps2D_du ℓ p ε w • p :=
  (ellEps2D_hasGradientAt hℓ p hq).gradient

/-- Joint `C^1` smoothness of `(ε, w) ↦ ellEps2D_du ℓ p q.1 q.2 • p` away from
`{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
theorem ellEps2D_du_smul_contDiffOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D_du ℓ p q.1 q.2 • p)
      {q | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)} := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D_du ℓ p q.1 q.2 • p) =
      fun q ↦ (ellEpsDerivW ℓ (phiP p q).1 (phiP p q).2) • p := by
    ext q i; simp [phiP_apply]
  rw [heq]
  exact ((ellEpsDerivW_contDiffOn hℓ).comp (phiP p).contDiff.contDiffOn
    fun q hq ↦ by simpa [phiP_apply, Prod.ext_iff] using hq).smul contDiffOn_const

/-- Joint continuity of the scalar Hessian factor `(ε, w) ↦ ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ` away
from `{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
theorem ellEpsHessScale_continuousOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEpsHessScale ℓ q.1 ⟪p, q.2⟫_ℝ)
      {q | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)} := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEpsHessScale ℓ q.1 ⟪p, q.2⟫_ℝ) =
      (fun r : ℝ × ℝ ↦ ellEpsDerivWW ℓ r.1 r.2) ∘ (phiP p) := by
    ext q; simp [phiP_apply]
  rw [heq]
  exact (ellEpsDerivWW_continuousOn hℓ).comp (phiP p).continuous.continuousOn
    fun q hq ↦ by simpa [phiP_apply, Prod.ext_iff] using hq

/-- Spatial Fréchet derivative of `w ↦ gradient (ellEps2D ℓ p ε) w` away from
`{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
theorem ellEps2D_hasFDerivAt_gradient {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hq : ¬ (ε = 0 ∧ ⟪p, w⟫_ℝ = 0)) :
    HasFDerivAt (gradient (ellEps2D ℓ p ε))
      (ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ • (innerSL ℝ p).smulRight p) w := by
  have h1 := ellEpsDerivW_hasDerivAt_w hℓ (p := (ε, ⟪p, w⟫_ℝ))
    (by simpa [Prod.ext_iff] using hq)
  have hcomp := (h1.comp_hasFDerivAt w (innerSL ℝ p).hasFDerivAt).smul_const p
  have hU₁ : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ¬ (ε = 0 ∧ ⟪p, x⟫_ℝ = 0)} := by
    by_cases hε : ε = 0
    · simp only [hε, true_and]; exact isOpen_ne.preimage (innerSL ℝ p).continuous
    · simp [hε, isOpen_univ]
  have hagree : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ellEpsDerivW ℓ ε (innerSL ℝ p x) • p) =ᶠ[𝓝 w]
      gradient (ellEps2D ℓ p ε) := by
    filter_upwards [hU₁.mem_nhds hq] with x hx
    rw [ellEps2D_gradient_eq hℓ p hx, ellEps2D_du_def, innerSL_apply_apply]
  refine (hcomp.congr_of_eventuallyEq hagree.symm).congr_fderiv ?_
  ext v i
  simp [innerSL_apply_apply, smul_eq_mul]
  ring

/-- Rank-one Hessian matrix formula for `ellEps2D ℓ p ε` away from
`{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
theorem ellEps2D_symmHessianMatrix_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hq : ¬ (ε = 0 ∧ ⟪p, w⟫_ℝ = 0)) (j k : Fin 2) :
    symmHessianMatrix (ellEps2D ℓ p ε) w j k =
      ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ * p.ofLp j * p.ofLp k := by
  by_cases hε : ε = 0
  · subst hε
    have hp_ne : ⟪p, w⟫_ℝ ≠ 0 := fun h ↦ hq ⟨rfl, h⟩
    rcases lt_or_gt_of_ne hp_ne with hp | hp
    · have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ⟪p, x⟫_ℝ < 0} :=
        isOpen_lt (innerSL ℝ p).continuous continuous_const
      have hev : ellEps2D ℓ p 0 =ᶠ[𝓝 w] fun y ↦ -(innerSL ℝ p y) := by
        filter_upwards [hopen.mem_nhds hp] with x hx
        rw [ellEps2D_zero, max_eq_left (neg_pos.mpr hx).le, innerSL_apply_apply]
      have hcd2 : ContDiffAt ℝ 2 (ellEps2D ℓ p 0) w :=
        (innerSL ℝ p).contDiff.neg.contDiffAt.congr_of_eventuallyEq hev
      have hfd_eq : fderiv ℝ (ellEps2D ℓ p 0) =ᶠ[𝓝 w] fun _ ↦ -(innerSL ℝ p) := by
        filter_upwards [hev.eventuallyEq_nhds] with x hx_ev
        rw [hx_ev.fderiv_eq]
        exact (innerSL ℝ p).hasFDerivAt.neg.fderiv
      have hfd2 : fderiv ℝ (fderiv ℝ (ellEps2D ℓ p 0)) w = 0 := by
        rw [hfd_eq.fderiv_eq]; simp
      rw [symmHessianMatrix_eq_hessianMatrix hcd2, Optimization.hessianMatrix_apply, hfd2]
      simp
    · have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < ⟪p, x⟫_ℝ} :=
        isOpen_lt continuous_const (innerSL ℝ p).continuous
      have hev : ellEps2D ℓ p 0 =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hp] with x hx
        rw [ellEps2D_zero, max_eq_right (neg_nonpos.mpr hx.le)]
      have hcd2 : ContDiffAt ℝ 2 (ellEps2D ℓ p 0) w :=
        contDiffAt_const.congr_of_eventuallyEq hev
      have hfd_eq : fderiv ℝ (ellEps2D ℓ p 0) =ᶠ[𝓝 w] fun _ ↦
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
        filter_upwards [hev.eventuallyEq_nhds] with x hx_ev
        rw [hx_ev.fderiv_eq]; simp
      have hfd2 : fderiv ℝ (fderiv ℝ (ellEps2D ℓ p 0)) w = 0 := by
        rw [hfd_eq.fderiv_eq]; simp
      rw [symmHessianMatrix_eq_hessianMatrix hcd2, Optimization.hessianMatrix_apply, hfd2]
      simp
  · have hcd3 := ellEps2D_contDiff_of_ne_zero hℓ p hε
    have hcd2 : ContDiffAt ℝ 2 (ellEps2D ℓ p ε) w := (hcd3.of_le (by norm_num)).contDiffAt
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (ellEps2D ℓ p ε)) w :=
      (hcd3.fderiv_right (m := (2 : ℕ)) (by norm_num)).differentiable (by norm_num) w
    rw [symmHessianMatrix_eq_hessianMatrix hcd2,
      Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j k,
      (ellEps2D_hasFDerivAt_gradient hℓ p hq).fderiv]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, PiLp.smul_apply, smul_eq_mul,
      starRingEnd_apply, star_trivial]
    ring

/-- `HasGradientAt` for `w ↦ ellEps2D_de ℓ p ε w` away from `{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
theorem ellEps2D_de_hasGradientAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hq : ¬ (ε = 0 ∧ ⟪p, w⟫_ℝ = 0)) :
    HasGradientAt (ellEps2D_de ℓ p ε) (ellEpsDerivEpsW ℓ ε ⟪p, w⟫_ℝ • p) w := by
  have h1 := ellEpsDerivEps_hasDerivAt_w hℓ (p := (ε, ⟪p, w⟫_ℝ))
    (by simpa [Prod.ext_iff] using hq)
  have hcomp := h1.comp_hasFDerivAt w (innerSL ℝ p).hasFDerivAt
  have heq : ((fun w_1 ↦ ellEpsDerivEps ℓ (ε, ⟪p, w⟫_ℝ).1 w_1) ∘ ⇑(innerSL ℝ p)) =
      ellEps2D_de ℓ p ε := by
    ext x; simp
  rw [heq] at hcomp
  refine hasGradientAt_iff_hasFDerivAt.mpr (hcomp.congr_fderiv ?_)
  ext v
  simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]

/-- Joint continuity of `(ε, w) ↦ ellEpsDerivEpsW ℓ ε ⟪p, w⟫_ℝ • p` away from
`{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`. -/
theorem ellEps2D_de_grad_continuousOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ellEpsDerivEpsW ℓ q.1 ⟪p, q.2⟫_ℝ • p)
      {q | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)} := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ellEpsDerivEpsW ℓ q.1 ⟪p, q.2⟫_ℝ • p) =
      fun q ↦ (ellEpsDerivEpsW ℓ (phiP p q).1 (phiP p q).2) • p := by
    ext q i; simp [phiP_apply]
  rw [heq]
  exact ((ellEpsDerivEpsW_continuousOn hℓ).comp (phiP p).continuous.continuousOn
    fun q hq ↦ by simpa [phiP_apply, Prod.ext_iff] using hq).smul continuousOn_const

/-- Complete `lemma:ell-eps-cont-diff-2d`: global continuity, off-singularity `C^1` regularity,
`C^1` spatial gradient, continuous off-singularity Hessian prefactor and `∇_w(∂_ε)`, and
`∂_ε`/`∂²_ε` partial derivatives on `{0 < ⟪p, w⟫_ℝ}` for `ellEps2D`. -/
theorem ell_eps_cont_diff_2d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D ℓ p q.1 q.2) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D ℓ p q.1 q.2)
        {q | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)} ∧
      ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D_du ℓ p q.1 q.2 • p)
        {q | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)} ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEpsHessScale ℓ q.1 ⟪p, q.2⟫_ℝ)
        {q | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)} ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          ellEpsDerivEpsW ℓ q.1 ⟪p, q.2⟫_ℝ • p)
        {q | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)} ∧
      (∀ q ∈ ({q : ℝ × EuclideanSpace ℝ (Fin 2) | ¬ (q.1 = 0 ∧ ⟪p, q.2⟫_ℝ = 0)}),
        HasGradientAt (ellEps2D ℓ p q.1) (ellEps2D_du ℓ p q.1 q.2 • p) q.2 ∧
          HasDerivAt (fun ε : ℝ ↦ ellEps2D ℓ p ε q.2) (ellEps2D_de ℓ p q.1 q.2) q.1 ∧
          HasGradientAt (ellEps2D_de ℓ p q.1)
            (ellEpsDerivEpsW ℓ q.1 ⟪p, q.2⟫_ℝ • p) q.2) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D_dee ℓ p q.1 q.2)
        {q | 0 < ⟪p, q.2⟫_ℝ} ∧
      (∀ q ∈ ({q : ℝ × EuclideanSpace ℝ (Fin 2) | 0 < ⟪p, q.2⟫_ℝ}),
        HasDerivAt (fun ε : ℝ ↦ ellEps2D_de ℓ p ε q.2) (ellEps2D_dee ℓ p q.1 q.2) q.1) := by
  refine ⟨ellEps2D_continuous hℓ p, ellEps2D_contDiffOn hℓ p,
    ellEps2D_du_smul_contDiffOn hℓ p, ellEpsHessScale_continuousOn hℓ p,
    ellEps2D_de_grad_continuousOn hℓ p,
    fun q hq ↦ ⟨ellEps2D_hasGradientAt hℓ p hq, ?_, ellEps2D_de_hasGradientAt hℓ p hq⟩,
    ?_, ?_⟩
  · exact ellEps1D_hasDerivAt_eps hℓ (p := (q.1, ⟪p, q.2⟫_ℝ))
      (by simpa [Prod.ext_iff] using hq)
  · have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ellEps2D_dee ℓ p q.1 q.2) =
        (fun r : ℝ × ℝ ↦ ellEpsDerivEpsEps ℓ r.1 r.2) ∘ (phiP p) := by
      ext q; simp [phiP_apply]
    rw [heq]
    exact (ellEpsDerivEpsEps_continuousOn_pos hℓ).comp (phiP p).continuous.continuousOn
      fun q hq ↦ by simpa [phiP_apply] using hq
  · intro q hq
    exact ellEpsDerivEps_hasDerivAt_eps hℓ (p := (q.1, ⟪p, q.2⟫_ℝ)) hq

end Papers.arxiv_2406_05033
