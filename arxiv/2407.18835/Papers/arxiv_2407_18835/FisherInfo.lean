module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Welz, Patrick Mair, Andreas Alfons,
   "Robust Estimation of Polychoric Correlation", arXiv:2407.18835 (v5),
   https://arxiv.org/abs/2407.18835, DOI: https://doi.org/10.1017/psy.2025.10066. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18835.Derivatives
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Polychoric Probability Hessian, Likelihood Score, and Positive-Definite Fisher Information

Formalizes the closed-form symmetric Hessian matrix `polychoricProbHessian` of the polychoric cell
probability `polychoricProb`, the likelihood score `polychoricScore`, and the Fisher information
matrix `polychoricFisherInfo` together with its trivial gradient-span kernel, positive
definiteness, and invertibility on `polychoricParamSet K_X K_Y`.

## Main declarations

- `polychoricProbHessian`, `polychoricProbHessian_eq_corner_sum`, `isSymm_polychoricProbHessian`,
  `hasFDerivAt_polychoricProbGrad`, `hasDerivAt_polychoricProbGrad_coord`,
  `continuousOn_polychoricProbHessian`, `sum_polychoricProbHessian`: closed-form symmetric Hessian
  of `polychoricProb θ cell`, second-order calculus, and zero-sum identity across cells.
- `errata_crossThresh_hessian_counterexample`: concrete `3 × 3` admissible witness separating the
  true cross-threshold second partial derivative from the upper-right-corner display in Appendix
  A.2.2 of the source text.
- `polychoricScore`, `hasFDerivAt_log_polychoricProb`, `continuousOn_polychoricScore`,
  `sum_polychoricProb_smul_polychoricScore`: polychoric cell likelihood score and zero-mean score
  identity.
- `polychoricFisherInfo`, `polychoricFisherInfo_eq_sum_grad`,
  `eq_zero_of_forall_inner_polychoricProbGrad_eq_zero`,
  `eq_zero_of_forall_ne_inner_polychoricProbGrad_eq_zero`, `isSymm_polychoricFisherInfo`,
  `posDef_polychoricFisherInfo`, `isUnit_det_polychoricFisherInfo`, `isUnit_polychoricFisherInfo`:
  Fisher information matrix, trivial gradient-span kernel (even omitting one cell), positive
  definiteness, and invertibility for `2 ≤ K_X` and `2 ≤ K_Y`.

## Source correspondence

Formalizes `robpolycor.tex` (`arXiv:2407.18835v5`) under standard
Lean axioms:
- Appendix A.2.2 (`\label{app:derivatives}`, `(eq:pxyhessianapp)`, lines 1209–1333): closed-form
  symmetric Hessian `polychoricProbHessian` and all coordinate second-derivative blocks.
- Appendix A.1 & Section 5.2.3 (lines 587–589, 1045–1050, 1134–1136): likelihood score
  `polychoricScore`, zero-mean score identity, Fisher information `polychoricFisherInfo`, zero
  gradient-span kernel (including single-omitted-cell spanning), and positive definiteness.

## Formalization notes

In `arXiv:2407.18835v5`, Appendix A.2.2 (lines 1289–1298), the displayed formula for the
cross-threshold second partial derivative $\partial^2 p_{xy}(\boldsymbol{\theta}) /
(\partial a_k \partial b_l)$ writes $\pm \frac{\partial^2}{\partial a_k \partial b_l}
\Phi_2(a_x, b_y; \rho)$, evaluating the upper-right corner $\Phi_2(a_x, b_y; \rho)$ (or its
density $\phi_2(a_x, b_y; \rho)$) rather than the corner $(a_k, b_l)$ corresponding to the active
thresholds. By the four-corner expansion `(eq:pxyhessianapp)` (lines 1231–1240), the sharp formula
evaluates $\pm \phi_2(a_k, b_l; \rho)$, formalized in `polychoricProbHessian` and separated from
both literal readings of the display in `errata_crossThresh_hessian_counterexample`.
-/

public section

namespace Papers.arxiv_2407_18835

open ContinuousLinearMap Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Closed-form symmetric Hessian `polychoricProbHessian` and source-errata counterexample -/

/-- Closed-form symmetric Hessian matrix of `polychoricProb θ cell` with respect to `θ`. -/
noncomputable def polychoricProbHessian {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) :
    Matrix (PolychoricParamIdx K_X K_Y) (PolychoricParamIdx K_X K_Y) ℝ :=
  let ρ := θ .corr
  let a := extendedThresh (rowThreshVec θ)
  let b := extendedThresh (colThreshVec θ)
  Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
  | .corr, .corr =>
      bivariateStdGaussianCorrDeriv2EReal ρ (a cell.1.succ) (b cell.2.succ) -
        bivariateStdGaussianCorrDeriv2EReal ρ (a cell.1.succ) (b cell.2.castSucc) -
        bivariateStdGaussianCorrDeriv2EReal ρ (a cell.1.castSucc) (b cell.2.succ) +
        bivariateStdGaussianCorrDeriv2EReal ρ (a cell.1.castSucc) (b cell.2.castSucc)
  | .rowThresh k, .corr | .corr, .rowThresh k =>
      if k.val = cell.1.val then
        bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.rowThresh k)) (b cell.2.succ) -
          bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.rowThresh k)) (b cell.2.castSucc)
      else if k.val + 1 = cell.1.val then
        -bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.rowThresh k)) (b cell.2.succ) +
          bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.rowThresh k)) (b cell.2.castSucc)
      else 0
  | .colThresh l, .corr | .corr, .colThresh l =>
      if l.val = cell.2.val then
        bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.colThresh l)) (a cell.1.succ) -
          bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.colThresh l)) (a cell.1.castSucc)
      else if l.val + 1 = cell.2.val then
        -bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.colThresh l)) (a cell.1.succ) +
          bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.colThresh l)) (a cell.1.castSucc)
      else 0
  | .rowThresh k, .rowThresh k' =>
      if k = k' then
        if k'.val = cell.1.val then
          bivariateStdGaussianThreshDeriv2EReal ρ (θ (.rowThresh k')) (b cell.2.succ) -
            bivariateStdGaussianThreshDeriv2EReal ρ (θ (.rowThresh k')) (b cell.2.castSucc)
        else if k'.val + 1 = cell.1.val then
          -bivariateStdGaussianThreshDeriv2EReal ρ (θ (.rowThresh k')) (b cell.2.succ) +
            bivariateStdGaussianThreshDeriv2EReal ρ (θ (.rowThresh k')) (b cell.2.castSucc)
        else 0
      else 0
  | .colThresh l, .colThresh l' =>
      if l = l' then
        if l'.val = cell.2.val then
          bivariateStdGaussianThreshDeriv2EReal ρ (θ (.colThresh l')) (a cell.1.succ) -
            bivariateStdGaussianThreshDeriv2EReal ρ (θ (.colThresh l')) (a cell.1.castSucc)
        else if l'.val + 1 = cell.2.val then
          -bivariateStdGaussianThreshDeriv2EReal ρ (θ (.colThresh l')) (a cell.1.succ) +
            bivariateStdGaussianThreshDeriv2EReal ρ (θ (.colThresh l')) (a cell.1.castSucc)
        else 0
      else 0
  | .rowThresh k, .colThresh l | .colThresh l, .rowThresh k =>
      if (k.val = cell.1.val ∧ l.val = cell.2.val) ∨
          (k.val + 1 = cell.1.val ∧ l.val + 1 = cell.2.val) then
        bivariateStdGaussianPDFReal ρ (θ (.rowThresh k)) (θ (.colThresh l))
      else if (k.val + 1 = cell.1.val ∧ l.val = cell.2.val) ∨
          (k.val = cell.1.val ∧ l.val + 1 = cell.2.val) then
        -bivariateStdGaussianPDFReal ρ (θ (.rowThresh k)) (θ (.colThresh l))
      else 0

theorem polychoricProbHessian_def {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : polychoricProbHessian θ cell =
      Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
      | .corr, .corr =>
          bivariateStdGaussianCorrDeriv2EReal (θ .corr)
              (extendedThresh (rowThreshVec θ) cell.1.succ)
              (extendedThresh (colThreshVec θ) cell.2.succ) -
            bivariateStdGaussianCorrDeriv2EReal (θ .corr)
              (extendedThresh (rowThreshVec θ) cell.1.succ)
              (extendedThresh (colThreshVec θ) cell.2.castSucc) -
            bivariateStdGaussianCorrDeriv2EReal (θ .corr)
              (extendedThresh (rowThreshVec θ) cell.1.castSucc)
              (extendedThresh (colThreshVec θ) cell.2.succ) +
            bivariateStdGaussianCorrDeriv2EReal (θ .corr)
              (extendedThresh (rowThreshVec θ) cell.1.castSucc)
              (extendedThresh (colThreshVec θ) cell.2.castSucc)
      | .rowThresh k, .corr | .corr, .rowThresh k =>
          if k.val = cell.1.val then
            bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
                (extendedThresh (colThreshVec θ) cell.2.succ) -
              bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
                (extendedThresh (colThreshVec θ) cell.2.castSucc)
          else if k.val + 1 = cell.1.val then
            -bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
                (extendedThresh (colThreshVec θ) cell.2.succ) +
              bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
                (extendedThresh (colThreshVec θ) cell.2.castSucc)
          else 0
      | .colThresh l, .corr | .corr, .colThresh l =>
          if l.val = cell.2.val then
            bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
                (extendedThresh (rowThreshVec θ) cell.1.succ) -
              bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
                (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          else if l.val + 1 = cell.2.val then
            -bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
                (extendedThresh (rowThreshVec θ) cell.1.succ) +
              bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
                (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          else 0
      | .rowThresh k, .rowThresh k' =>
          if k = k' then
            if k'.val = cell.1.val then
              bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k'))
                  (extendedThresh (colThreshVec θ) cell.2.succ) -
                bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k'))
                  (extendedThresh (colThreshVec θ) cell.2.castSucc)
            else if k'.val + 1 = cell.1.val then
              -bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k'))
                  (extendedThresh (colThreshVec θ) cell.2.succ) +
                bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k'))
                  (extendedThresh (colThreshVec θ) cell.2.castSucc)
            else 0
          else 0
      | .colThresh l, .colThresh l' =>
          if l = l' then
            if l'.val = cell.2.val then
              bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l'))
                  (extendedThresh (rowThreshVec θ) cell.1.succ) -
                bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l'))
                  (extendedThresh (rowThreshVec θ) cell.1.castSucc)
            else if l'.val + 1 = cell.2.val then
              -bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l'))
                  (extendedThresh (rowThreshVec θ) cell.1.succ) +
                bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l'))
                  (extendedThresh (rowThreshVec θ) cell.1.castSucc)
            else 0
          else 0
      | .rowThresh k, .colThresh l | .colThresh l, .rowThresh k =>
          if (k.val = cell.1.val ∧ l.val = cell.2.val) ∨
              (k.val + 1 = cell.1.val ∧ l.val + 1 = cell.2.val) then
            bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh l))
          else if (k.val + 1 = cell.1.val ∧ l.val = cell.2.val) ∨
              (k.val = cell.1.val ∧ l.val + 1 = cell.2.val) then
            -bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh l))
          else 0 := by rfl

@[simp] theorem polychoricProbHessian_corr_corr {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : polychoricProbHessian θ cell .corr .corr =
      bivariateStdGaussianCorrDeriv2EReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.succ)
          (extendedThresh (colThreshVec θ) cell.2.succ) -
        bivariateStdGaussianCorrDeriv2EReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.succ)
          (extendedThresh (colThreshVec θ) cell.2.castSucc) -
        bivariateStdGaussianCorrDeriv2EReal (θ .corr)
          (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          (extendedThresh (colThreshVec θ) cell.2.succ) +
        bivariateStdGaussianCorrDeriv2EReal (θ .corr)
          (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          (extendedThresh (colThreshVec θ) cell.2.castSucc) := by rfl

@[simp] theorem polychoricProbHessian_rowThresh_corr {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) (k : Fin (K_X - 1)) :
    polychoricProbHessian θ cell (.rowThresh k) .corr =
      if k.val = cell.1.val then
        bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
            (extendedThresh (colThreshVec θ) cell.2.succ) -
          bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
            (extendedThresh (colThreshVec θ) cell.2.castSucc)
      else if k.val + 1 = cell.1.val then
        -bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
            (extendedThresh (colThreshVec θ) cell.2.succ) +
          bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
            (extendedThresh (colThreshVec θ) cell.2.castSucc)
      else 0 := by rfl

@[simp] theorem polychoricProbHessian_corr_rowThresh {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) (k : Fin (K_X - 1)) :
    polychoricProbHessian θ cell .corr (.rowThresh k) =
      if k.val = cell.1.val then
        bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
            (extendedThresh (colThreshVec θ) cell.2.succ) -
          bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
            (extendedThresh (colThreshVec θ) cell.2.castSucc)
      else if k.val + 1 = cell.1.val then
        -bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
            (extendedThresh (colThreshVec θ) cell.2.succ) +
          bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
            (extendedThresh (colThreshVec θ) cell.2.castSucc)
      else 0 := by rfl

@[simp] theorem polychoricProbHessian_colThresh_corr {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) (l : Fin (K_Y - 1)) :
    polychoricProbHessian θ cell (.colThresh l) .corr =
      if l.val = cell.2.val then
        bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
            (extendedThresh (rowThreshVec θ) cell.1.succ) -
          bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
            (extendedThresh (rowThreshVec θ) cell.1.castSucc)
      else if l.val + 1 = cell.2.val then
        -bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
            (extendedThresh (rowThreshVec θ) cell.1.succ) +
          bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
            (extendedThresh (rowThreshVec θ) cell.1.castSucc)
      else 0 := by rfl

@[simp] theorem polychoricProbHessian_corr_colThresh {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) (l : Fin (K_Y - 1)) :
    polychoricProbHessian θ cell .corr (.colThresh l) =
      if l.val = cell.2.val then
        bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
            (extendedThresh (rowThreshVec θ) cell.1.succ) -
          bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
            (extendedThresh (rowThreshVec θ) cell.1.castSucc)
      else if l.val + 1 = cell.2.val then
        -bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
            (extendedThresh (rowThreshVec θ) cell.1.succ) +
          bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
            (extendedThresh (rowThreshVec θ) cell.1.castSucc)
      else 0 := by rfl

@[simp] theorem polychoricProbHessian_rowThresh_rowThresh {K_X K_Y : ℕ}
    (θ : PolychoricParam K_X K_Y) (cell : Fin K_X × Fin K_Y) (k k' : Fin (K_X - 1)) :
    polychoricProbHessian θ cell (.rowThresh k) (.rowThresh k') =
      if k = k' then
        if k'.val = cell.1.val then
          bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k'))
              (extendedThresh (colThreshVec θ) cell.2.succ) -
            bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k'))
              (extendedThresh (colThreshVec θ) cell.2.castSucc)
        else if k'.val + 1 = cell.1.val then
          -bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k'))
              (extendedThresh (colThreshVec θ) cell.2.succ) +
            bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k'))
              (extendedThresh (colThreshVec θ) cell.2.castSucc)
        else 0
      else 0 := by rfl

@[simp] theorem polychoricProbHessian_colThresh_colThresh {K_X K_Y : ℕ}
    (θ : PolychoricParam K_X K_Y) (cell : Fin K_X × Fin K_Y) (l l' : Fin (K_Y - 1)) :
    polychoricProbHessian θ cell (.colThresh l) (.colThresh l') =
      if l = l' then
        if l'.val = cell.2.val then
          bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l'))
              (extendedThresh (rowThreshVec θ) cell.1.succ) -
            bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l'))
              (extendedThresh (rowThreshVec θ) cell.1.castSucc)
        else if l'.val + 1 = cell.2.val then
          -bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l'))
              (extendedThresh (rowThreshVec θ) cell.1.succ) +
            bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l'))
              (extendedThresh (rowThreshVec θ) cell.1.castSucc)
        else 0
      else 0 := by rfl

@[simp] theorem polychoricProbHessian_rowThresh_colThresh {K_X K_Y : ℕ}
    (θ : PolychoricParam K_X K_Y) (cell : Fin K_X × Fin K_Y) (k : Fin (K_X - 1))
    (l : Fin (K_Y - 1)) : polychoricProbHessian θ cell (.rowThresh k) (.colThresh l) =
      if (k.val = cell.1.val ∧ l.val = cell.2.val) ∨
          (k.val + 1 = cell.1.val ∧ l.val + 1 = cell.2.val) then
        bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh l))
      else if (k.val + 1 = cell.1.val ∧ l.val = cell.2.val) ∨
          (k.val = cell.1.val ∧ l.val + 1 = cell.2.val) then
        -bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh l))
      else 0 := by rfl

@[simp] theorem polychoricProbHessian_colThresh_rowThresh {K_X K_Y : ℕ}
    (θ : PolychoricParam K_X K_Y) (cell : Fin K_X × Fin K_Y) (l : Fin (K_Y - 1))
    (k : Fin (K_X - 1)) : polychoricProbHessian θ cell (.colThresh l) (.rowThresh k) =
      if (k.val = cell.1.val ∧ l.val = cell.2.val) ∨
          (k.val + 1 = cell.1.val ∧ l.val + 1 = cell.2.val) then
        bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh l))
      else if (k.val + 1 = cell.1.val ∧ l.val = cell.2.val) ∨
          (k.val = cell.1.val ∧ l.val + 1 = cell.2.val) then
        -bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh l))
      else 0 := by rfl

/-- Four-corner alternating-sum decomposition of `polychoricProbHessian θ cell` in terms of
`polychoricCornerHessian`. -/
theorem polychoricProbHessian_eq_corner_sum {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : polychoricProbHessian θ cell =
      polychoricCornerHessian cell.1.succ cell.2.succ θ -
        polychoricCornerHessian cell.1.succ cell.2.castSucc θ -
        polychoricCornerHessian cell.1.castSucc cell.2.succ θ +
        polychoricCornerHessian cell.1.castSucc cell.2.castSucc θ := by
  ext idx₁ idx₂
  have hrow (k : Fin (K_X - 1)) (A B : ℝ) :
      (if k.val = cell.1.val then A - B else if k.val + 1 = cell.1.val then -A + B else 0) =
        (if k.val + 1 = cell.1.val + 1 then A else 0) -
          (if k.val + 1 = cell.1.val + 1 then B else 0) -
          (if k.val + 1 = cell.1.val then A else 0) +
          (if k.val + 1 = cell.1.val then B else 0) := by
    by_cases h1 : k.val = cell.1.val
    · simp [h1]
    · by_cases h2 : k.val + 1 = cell.1.val <;> simp [h1, h2]
  have hcol (l : Fin (K_Y - 1)) (A B : ℝ) :
      (if l.val = cell.2.val then A - B else if l.val + 1 = cell.2.val then -A + B else 0) =
        (if l.val + 1 = cell.2.val + 1 then A else 0) -
          (if l.val + 1 = cell.2.val then A else 0) -
          (if l.val + 1 = cell.2.val + 1 then B else 0) +
          (if l.val + 1 = cell.2.val then B else 0) := by
    by_cases h1 : l.val = cell.2.val
    · simp [h1]
    · by_cases h2 : l.val + 1 = cell.2.val <;> simp [h1, h2]
  have hcross (k : Fin (K_X - 1)) (l : Fin (K_Y - 1)) (C : ℝ) :
      (if (k.val = cell.1.val ∧ l.val = cell.2.val) ∨
          (k.val + 1 = cell.1.val ∧ l.val + 1 = cell.2.val) then C
        else if (k.val + 1 = cell.1.val ∧ l.val = cell.2.val) ∨
          (k.val = cell.1.val ∧ l.val + 1 = cell.2.val) then -C else 0) =
        (if k.val + 1 = cell.1.val + 1 ∧ l.val + 1 = cell.2.val + 1 then C else 0) -
          (if k.val + 1 = cell.1.val + 1 ∧ l.val + 1 = cell.2.val then C else 0) -
          (if k.val + 1 = cell.1.val ∧ l.val + 1 = cell.2.val + 1 then C else 0) +
          (if k.val + 1 = cell.1.val ∧ l.val + 1 = cell.2.val then C else 0) := by
    by_cases hk1 : k.val = cell.1.val <;> by_cases hk2 : k.val + 1 = cell.1.val <;>
      by_cases hl1 : l.val = cell.2.val <;> by_cases hl2 : l.val + 1 = cell.2.val <;>
      try omega
    all_goals simp [hk1, hk2, hl1, hl2]
  rcases idx₁ with _ | k | l <;> rcases idx₂ with _ | k' | l' <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, polychoricProbHessian_def,
      polychoricCornerHessian_def, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
  · exact hrow _ _ _
  · exact hcol _ _ _
  · exact hrow _ _ _
  · by_cases hkk : k = k'
    · subst hkk; simp [hrow]
    · simp [hkk]
  · exact hcross _ _ _
  · exact hcol _ _ _
  · exact hcross _ _ _
  · by_cases hll : l = l'
    · subst hll; simp [hcol]
    · simp [hll]

/-- Every cell Hessian `polychoricProbHessian θ cell` is symmetric. -/
theorem isSymm_polychoricProbHessian {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : (polychoricProbHessian θ cell).IsSymm := by
  ext i j
  rcases i with _ | k | l <;> rcases j with _ | k' | l' <;> simp [Matrix.transpose_apply]
  · by_cases h : k = k'
    · subst h; simp
    · simp [h, Ne.symm h]
  · by_cases h : l = l'
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Fréchet derivative of `θ' ↦ polychoricProbGrad θ' cell` at any `θ` with `θ .corr ∈ (-1, 1)`,
represented by `Matrix.toEuclideanCLM (polychoricProbHessian θ cell)`. -/
theorem hasFDerivAt_polychoricProbGrad {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1) (cell : Fin K_X × Fin K_Y) :
    HasFDerivAt (fun θ' ↦ polychoricProbGrad θ' cell)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricProbHessian θ cell)) θ := by
  simp_rw [polychoricProbGrad_eq_corner_sum, polychoricProbHessian_eq_corner_sum, map_add, map_sub]
  exact (((hasFDerivAt_polychoricCornerGrad _ _ hρ).sub
    (hasFDerivAt_polychoricCornerGrad _ _ hρ)).sub
    (hasFDerivAt_polychoricCornerGrad _ _ hρ)).add
    (hasFDerivAt_polychoricCornerGrad _ _ hρ)

private lemma hasDerivAt_line_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {L : E →L[ℝ] F} {x v : E} (hf : HasFDerivAt f L x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (L v) 0 := by
  have hf0 : HasFDerivAt f L (x + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using hf
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact hf0.comp_hasDerivAt 0 hline

/-- Coordinate second partial derivative of `polychoricProb` (`idx₁`-coordinate of
`polychoricProbGrad` differentiated along basis coordinate `idx₂`) at any `θ` with
`θ .corr ∈ (-1, 1)`. -/
theorem hasDerivAt_polychoricProbGrad_coord {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1) (cell : Fin K_X × Fin K_Y)
    (idx₁ idx₂ : PolychoricParamIdx K_X K_Y) :
    HasDerivAt
      (fun t : ℝ ↦ polychoricProbGrad (θ + t • EuclideanSpace.single idx₂ (1 : ℝ)) cell idx₁)
      (polychoricProbHessian θ cell idx₁ idx₂) 0 :=
  (hasDerivAt_line_of_hasFDerivAt (v := EuclideanSpace.single idx₂ (1 : ℝ))
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) idx₁).hasFDerivAt.comp θ
      (hasFDerivAt_polychoricProbGrad hρ cell))).congr_deriv (by simp)

/-- `θ ↦ polychoricProbHessian θ cell` is continuous on `{θ | θ .corr ∈ (-1, 1)}`. -/
theorem continuousOn_polychoricProbHessian {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    ContinuousOn (fun θ : PolychoricParam K_X K_Y ↦ polychoricProbHessian θ cell)
      {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
  simp_rw [polychoricProbHessian_eq_corner_sum]
  exact (((continuousOn_polychoricCornerHessian _ _).sub
    (continuousOn_polychoricCornerHessian _ _)).sub
    (continuousOn_polychoricCornerHessian _ _)).add
    (continuousOn_polychoricCornerHessian _ _)

private lemma sum_fin_succ_sub_castSucc_ab {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ) (g : Fin (n + 1) → M), ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, _ => by simp [Fin.last]
  | n + 1, g => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_fin_succ_sub_castSucc_ab n (fun i ↦ g i.castSucc)
      simp_rw [show ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc from fun _ ↦ Fin.ext rfl]
      rw [ih, show (0 : Fin (n + 1)).castSucc = 0 from Fin.ext rfl,
        show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl]; abel

private lemma sum_rect_ab {M : Type*} [AddCommGroup M] {K_X K_Y : ℕ}
    (F : Fin (K_X + 1) → Fin (K_Y + 1) → M) :
    (∑ cell : Fin K_X × Fin K_Y,
        (F cell.1.succ cell.2.succ - F cell.1.succ cell.2.castSucc -
          F cell.1.castSucc cell.2.succ + F cell.1.castSucc cell.2.castSucc)) =
      F (Fin.last K_X) (Fin.last K_Y) - F (Fin.last K_X) 0 -
        F 0 (Fin.last K_Y) + F 0 0 := by
  rw [Fintype.sum_prod_type]
  have hcol (x : Fin K_X) :
      (∑ y : Fin K_Y, (F x.succ y.succ - F x.succ y.castSucc -
          F x.castSucc y.succ + F x.castSucc y.castSucc)) =
        (F x.succ (Fin.last K_Y) - F x.succ 0) -
          (F x.castSucc (Fin.last K_Y) - F x.castSucc 0) := by
    let g (q : Fin (K_Y + 1)) : M := F x.succ q - F x.castSucc q
    simp_rw [show ∀ y : Fin K_Y, F x.succ y.succ - F x.succ y.castSucc -
        F x.castSucc y.succ + F x.castSucc y.castSucc = g y.succ - g y.castSucc from
      fun _ ↦ by dsimp only [g]; abel, sum_fin_succ_sub_castSucc_ab K_Y g]
    dsimp only [g]; abel
  simp_rw [hcol]
  rw [sum_fin_succ_sub_castSucc_ab K_X (fun p ↦ F p (Fin.last K_Y) - F p 0)]; abel

/-- The cell-probability Hessians `polychoricProbHessian θ cell` sum to zero across all cells. -/
@[simp] theorem sum_polychoricProbHessian {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (θ : PolychoricParam K_X K_Y) :
    ∑ cell : Fin K_X × Fin K_Y, polychoricProbHessian θ cell = 0 := by
  simp_rw [polychoricProbHessian_eq_corner_sum]
  rw [sum_rect_ab (fun p q ↦ polychoricCornerHessian p q θ),
    polychoricCornerHessian_last_last (NeZero.pos K_X) (NeZero.pos K_Y),
    polychoricCornerHessian_zero_right, polychoricCornerHessian_zero_left,
    polychoricCornerHessian_zero_left]; abel

/-- Counterexample on `polychoricParamSet 3 3` separating the true lower-left cross-threshold
second partial derivative of `polychoricProb` at `cell = (1, 1)` from both literal readings of the
upper-right-corner formula in Appendix A.2.2 of the source text. -/
theorem errata_crossThresh_hessian_counterexample :
    let θ : PolychoricParam 3 3 := mkPolychoricParam 0 ![0, 1] ![0, 1]
    θ ∈ polychoricParamSet 3 3 ∧
      deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
          polychoricProb (mkPolychoricParam 0 ![t, 1] ![s, 1]) ((1 : Fin 3), (1 : Fin 3))) 0) 0 =
        bivariateStdGaussianPDFReal 0 0 0 ∧
      bivariateStdGaussianPDFReal 0 0 0 = (2 * Real.pi)⁻¹ ∧
      deriv (fun s : ℝ ↦
          deriv (fun t : ℝ ↦ bivariateStdGaussianCdf 0 (![t, 1] 1) (![s, 1] 1)) 0) 0 = 0 ∧
      deriv (fun s : ℝ ↦
          deriv (fun t : ℝ ↦ bivariateStdGaussianCdf 0 (![t, 1] 1) (![s, 1] 1)) 0) 0 ≠
        deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
          polychoricProb (mkPolychoricParam 0 ![t, 1] ![s, 1]) ((1 : Fin 3), (1 : Fin 3))) 0) 0 ∧
      bivariateStdGaussianPDFReal 0 1 1 ≠
        deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
          polychoricProb (mkPolychoricParam 0 ![t, 1] ![s, 1])
            ((1 : Fin 3), (1 : Fin 3))) 0) 0 := by
  have hmem : mkPolychoricParam 0 ![0, 1] ![0, 1] ∈ polychoricParamSet 3 3 := by
    rw [mem_polychoricParamSet_iff]
    refine ⟨by simp, ?_, ?_⟩ <;>
      (intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have hprob (t s : ℝ) :
      polychoricProb (mkPolychoricParam 0 ![t, 1] ![s, 1]) ((1 : Fin 3), (1 : Fin 3)) =
        (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) t) *
          (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) s) := by
    rw [polychoricProb_def,
      show (1 : Fin 3).succ = 2 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
      extendedThresh_coe_of_pos_lt _ (by decide) (by decide),
      extendedThresh_coe_of_pos_lt _ (by decide) (by decide),
      extendedThresh_coe_of_pos_lt _ (by decide) (by decide),
      extendedThresh_coe_of_pos_lt _ (by decide) (by decide),
      bivariateStdGaussianCdfEReal_coe_coe, bivariateStdGaussianCdfEReal_coe_coe,
      bivariateStdGaussianCdfEReal_coe_coe, bivariateStdGaussianCdfEReal_coe_coe]
    simp; ring
  have hdt (s : ℝ) : deriv (fun t : ℝ ↦
      polychoricProb (mkPolychoricParam 0 ![t, 1] ![s, 1]) ((1 : Fin 3), (1 : Fin 3))) 0 =
        -gaussianPDFReal 0 1 0 * (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) s) := by
    simp_rw [hprob]
    exact (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).const_sub
      (cdf (gaussianReal 0 1) 1)).mul_const _).deriv
  have hds : deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      polychoricProb (mkPolychoricParam 0 ![t, 1] ![s, 1]) ((1 : Fin 3), (1 : Fin 3))) 0) 0 =
        bivariateStdGaussianPDFReal 0 0 0 := by
    simp_rw [hdt]
    rw [(((hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).const_sub
      (cdf (gaussianReal 0 1) 1)).const_mul (-gaussianPDFReal 0 1 0)).deriv,
      bivariateStdGaussianPDFReal_zero]; ring
  have hpdf00 : bivariateStdGaussianPDFReal 0 0 0 = (2 * Real.pi)⁻¹ := by
    rw [bivariateStdGaussianPDFReal_of_mem_Ioo ⟨by norm_num, by norm_num⟩]; simp
  have hconst : deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ bivariateStdGaussianCdf 0 (![t, 1] 1) (![s, 1] 1)) 0) 0 = 0 := by
    simp
  have hpdf11_lt : bivariateStdGaussianPDFReal 0 1 1 < bivariateStdGaussianPDFReal 0 0 0 := by
    rw [bivariateStdGaussianPDFReal_of_mem_Ioo ⟨by norm_num, by norm_num⟩ 1 1, hpdf00]
    simp only [sq, mul_zero, sub_zero, Real.sqrt_one, mul_one]
    exact mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.mpr (by norm_num))
  exact ⟨hmem, hds, hpdf00, hconst, by rw [hconst, hds, hpdf00]; positivity,
    by rw [hds]; exact hpdf11_lt.ne⟩

/-! ### 2. Polychoric likelihood score and positive definiteness of Fisher information -/

/-- Likelihood score vector `(polychoricProb θ cell)⁻¹ • polychoricProbGrad θ cell` for `cell`. -/
noncomputable def polychoricScore {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : PolychoricParam K_X K_Y :=
  (polychoricProb θ cell)⁻¹ • polychoricProbGrad θ cell

theorem polychoricScore_def {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) :
    polychoricScore θ cell = (polychoricProb θ cell)⁻¹ • polychoricProbGrad θ cell := by rfl

@[simp] theorem polychoricScore_apply {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) (idx : PolychoricParamIdx K_X K_Y) :
    polychoricScore θ cell idx = (polychoricProb θ cell)⁻¹ * polychoricProbGrad θ cell idx := by
  rfl

/-- Fréchet derivative of the cell log-probability `θ' ↦ log (polychoricProb θ' cell)` at any
`θ ∈ polychoricParamSet K_X K_Y`. -/
theorem hasFDerivAt_log_polychoricProb {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hθ : θ ∈ polychoricParamSet K_X K_Y) (cell : Fin K_X × Fin K_Y) :
    HasFDerivAt (fun θ' ↦ Real.log (polychoricProb θ' cell))
      (innerSL ℝ (polychoricScore θ cell)) θ := by
  simpa [polychoricScore_def, map_smul] using
    (hasFDerivAt_polychoricProb (mem_polychoricParamSet_iff.mp hθ).1 cell).log
      (polychoricProb_pos hθ cell).ne'

/-- `θ ↦ polychoricScore θ cell` is continuous on `polychoricParamSet K_X K_Y`. -/
theorem continuousOn_polychoricScore {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    ContinuousOn (fun θ : PolychoricParam K_X K_Y ↦ polychoricScore θ cell)
      (polychoricParamSet K_X K_Y) :=
  (ContinuousOn.inv₀ ((continuousOn_polychoricProb cell).mono
      fun _ h ↦ (mem_polychoricParamSet_iff.mp h).1)
    fun _ hθ ↦ (polychoricProb_pos hθ cell).ne').smul
    ((continuousOn_polychoricProbGrad cell).mono fun _ h ↦ (mem_polychoricParamSet_iff.mp h).1)

/-- Zero-mean identity for the polychoric likelihood score under `polychoricProb θ`. -/
@[simp] theorem sum_polychoricProb_smul_polychoricScore {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    ∑ cell : Fin K_X × Fin K_Y, polychoricProb θ cell • polychoricScore θ cell = 0 := by
  have hcancel (cell : Fin K_X × Fin K_Y) :
      polychoricProb θ cell • polychoricScore θ cell = polychoricProbGrad θ cell := by
    rw [polychoricScore_def, smul_smul, mul_inv_cancel₀ (polychoricProb_pos hθ cell).ne', one_smul]
  simp_rw [hcancel, sum_polychoricProbGrad]

/-- Fisher information matrix of the polychoric model at parameter `θ`. -/
noncomputable def polychoricFisherInfo {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y) :
    Matrix (PolychoricParamIdx K_X K_Y) (PolychoricParamIdx K_X K_Y) ℝ :=
  ∑ cell : Fin K_X × Fin K_Y,
    polychoricProb θ cell • Matrix.vecMulVec (polychoricScore θ cell) (polychoricScore θ cell)

theorem polychoricFisherInfo_def {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y) :
    polychoricFisherInfo θ = ∑ cell : Fin K_X × Fin K_Y,
      polychoricProb θ cell •
        Matrix.vecMulVec (polychoricScore θ cell) (polychoricScore θ cell) := by rfl

@[simp] theorem polychoricFisherInfo_apply {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (i j : PolychoricParamIdx K_X K_Y) : polychoricFisherInfo θ i j =
      ∑ cell : Fin K_X × Fin K_Y,
        polychoricProb θ cell * (polychoricScore θ cell i * polychoricScore θ cell j) := by
  simp only [polychoricFisherInfo_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Equivalent outer-product representation of `polychoricFisherInfo θ` in terms of
`polychoricProbGrad θ cell` on `polychoricParamSet K_X K_Y`. -/
theorem polychoricFisherInfo_eq_sum_grad {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hθ : θ ∈ polychoricParamSet K_X K_Y) : polychoricFisherInfo θ =
      ∑ cell : Fin K_X × Fin K_Y, (polychoricProb θ cell)⁻¹ •
        Matrix.vecMulVec (polychoricProbGrad θ cell) (polychoricProbGrad θ cell) := by
  refine Finset.sum_congr rfl fun cell _ ↦ ?_
  ext i j; have hp := (polychoricProb_pos hθ cell).ne'
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, polychoricScore_apply, smul_eq_mul]
  field_simp [hp]

private lemma sum_filter_le_ab {M : Type*} [AddCommGroup M] {n : ℕ} (m : ℕ) (hm : m < n)
    (f : Fin n → M) :
    (∑ k : Fin n with k.val ≤ m, f k) = ∑ j : Fin (m + 1), f ⟨j.val, by omega⟩ :=
  (Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ (⟨j.val, by omega⟩ : Fin n))
    (fun _ _ ↦ by simp; omega) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ⟨⟨k.val, by simp at hk; omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

/-- For `2 ≤ K_X`, `2 ≤ K_Y`, and `θ ∈ polychoricParamSet K_X K_Y`, any vector orthogonal to all
cell-probability gradients `polychoricProbGrad θ cell` vanishes. -/
theorem eq_zero_of_forall_inner_polychoricProbGrad_eq_zero {K_X K_Y : ℕ} (hX : 2 ≤ K_X)
    (hY : 2 ≤ K_Y) {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {v : PolychoricParam K_X K_Y}
    (hv : ∀ cell : Fin K_X × Fin K_Y, ⟪polychoricProbGrad θ cell, v⟫ = 0) : v = 0 := by
  have hρ : θ .corr ∈ Ioo (-1 : ℝ) 1 := (mem_polychoricParamSet_iff.mp hθ).1
  have hcol_sum (x : Fin K_X) :
      (∑ y : Fin K_Y, polychoricProbGrad θ (x, y)) =
        polychoricCornerGrad x.succ (Fin.last K_Y) θ -
          polychoricCornerGrad x.castSucc (Fin.last K_Y) θ := by
    simp_rw [polychoricProbGrad_eq_corner_sum]
    let g (q : Fin (K_Y + 1)) := polychoricCornerGrad x.succ q θ -
      polychoricCornerGrad x.castSucc q θ
    simp_rw [show ∀ y : Fin K_Y, polychoricCornerGrad x.succ y.succ θ -
        polychoricCornerGrad x.succ y.castSucc θ -
        polychoricCornerGrad x.castSucc y.succ θ +
        polychoricCornerGrad x.castSucc y.castSucc θ = g y.succ - g y.castSucc from
      fun _ ↦ by dsimp only [g]; abel, sum_fin_succ_sub_castSucc_ab K_Y g]
    dsimp only [g]; simp
  have hrow_sum (y : Fin K_Y) :
      (∑ x : Fin K_X, polychoricProbGrad θ (x, y)) =
        polychoricCornerGrad (Fin.last K_X) y.succ θ -
          polychoricCornerGrad (Fin.last K_X) y.castSucc θ := by
    simp_rw [polychoricProbGrad_eq_corner_sum]
    let g (p : Fin (K_X + 1)) := polychoricCornerGrad p y.succ θ -
      polychoricCornerGrad p y.castSucc θ
    simp_rw [show ∀ x : Fin K_X, polychoricCornerGrad x.succ y.succ θ -
        polychoricCornerGrad x.succ y.castSucc θ -
        polychoricCornerGrad x.castSucc y.succ θ +
        polychoricCornerGrad x.castSucc y.castSucc θ = g x.succ - g x.castSucc from
      fun _ ↦ by dsimp only [g]; abel, sum_fin_succ_sub_castSucc_ab K_X g]
    dsimp only [g]; simp
  have hv_row (i : Fin (K_X - 1)) : v (.rowThresh i) = 0 := by
    have h0 : ⟪∑ k : Fin K_X with k.val ≤ i.val, ∑ y : Fin K_Y,
        polychoricProbGrad θ (k, y), v⟫ = 0 := by
      simp_rw [sum_inner, hv, Finset.sum_const_zero]
    simp_rw [hcol_sum] at h0
    rw [sum_filter_le_ab i.val (by omega)] at h0
    let g (p : Fin (i.val + 2)) :=
      polychoricCornerGrad (⟨p.val, by omega⟩ : Fin (K_X + 1)) (Fin.last K_Y) θ
    change ⟪∑ j : Fin (i.val + 1), (g j.succ - g j.castSucc), v⟫ = 0 at h0
    rw [sum_fin_succ_sub_castSucc_ab (i.val + 1) g] at h0
    dsimp only [g] at h0
    rw [show (⟨(0 : Fin (i.val + 2)).val, by omega⟩ : Fin (K_X + 1)) = 0 from Fin.ext (by simp),
      polychoricCornerGrad_zero_left, sub_zero, PiLp.inner_apply,
      sum_polychoricParamIdx, Finset.sum_eq_single i (fun k _ hki ↦ by
        simp [polychoricCornerGrad_rowThresh, Fin.val_last,
          show k.val ≠ i.val from fun h ↦ hki (Fin.ext h)]) (by simp),
      Finset.sum_eq_zero (fun l _ ↦ by
        simp [polychoricCornerGrad_colThresh, Fin.val_last, show l.val + 1 ≠ K_Y by omega])] at h0
    simp only [polychoricCornerGrad_corr, polychoricCornerGrad_rowThresh, Fin.val_last,
      extendedThresh_last (by omega : 1 ≤ K_Y), bivariateStdGaussianPDFEReal_top_right,
      condGaussianCdfEReal_top, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero,
      RCLike.inner_apply, conj_trivial] at h0
    exact (mul_eq_zero.mp h0).resolve_right (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hv_col (j : Fin (K_Y - 1)) : v (.colThresh j) = 0 := by
    have h0 : ⟪∑ l : Fin K_Y with l.val ≤ j.val, ∑ x : Fin K_X,
        polychoricProbGrad θ (x, l), v⟫ = 0 := by
      simp_rw [sum_inner, hv, Finset.sum_const_zero]
    simp_rw [hrow_sum] at h0
    rw [sum_filter_le_ab j.val (by omega)] at h0
    let g (q : Fin (j.val + 2)) :=
      polychoricCornerGrad (Fin.last K_X) (⟨q.val, by omega⟩ : Fin (K_Y + 1)) θ
    change ⟪∑ m : Fin (j.val + 1), (g m.succ - g m.castSucc), v⟫ = 0 at h0
    rw [sum_fin_succ_sub_castSucc_ab (j.val + 1) g] at h0
    dsimp only [g] at h0
    rw [show (⟨(0 : Fin (j.val + 2)).val, by omega⟩ : Fin (K_Y + 1)) = 0 from Fin.ext (by simp),
      polychoricCornerGrad_zero_right, sub_zero, PiLp.inner_apply,
      sum_polychoricParamIdx, Finset.sum_eq_zero (fun k _ ↦ by
        simp [polychoricCornerGrad_rowThresh, Fin.val_last, show k.val + 1 ≠ K_X by omega]),
      Finset.sum_eq_single j (fun l _ hlj ↦ by
        simp [polychoricCornerGrad_colThresh, Fin.val_last,
          show l.val ≠ j.val from fun h ↦ hlj (Fin.ext h)]) (by simp)] at h0
    simp only [polychoricCornerGrad_corr, polychoricCornerGrad_colThresh, Fin.val_last,
      extendedThresh_last (by omega : 1 ≤ K_X), bivariateStdGaussianPDFEReal_top_left,
      condGaussianCdfEReal_top, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero,
      RCLike.inner_apply, conj_trivial] at h0
    exact (mul_eq_zero.mp h0).resolve_right (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hv_corr : v .corr = 0 := by
    have h00 := hv (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [PiLp.inner_apply, sum_polychoricParamIdx,
      Finset.sum_eq_zero (fun i _ ↦ by simp [hv_row i]),
      Finset.sum_eq_zero (fun j _ ↦ by simp [hv_col j]), add_zero, add_zero] at h00
    have hx1 : extendedThresh (rowThreshVec θ) (⟨0, by omega⟩ : Fin K_X).succ =
        (θ (.rowThresh ⟨0, by omega⟩) : EReal) := by
      rw [extendedThresh_coe_of_pos_lt _ (by simp) (by simp; omega), rowThreshVec_apply]
      rfl
    have hy1 : extendedThresh (colThreshVec θ) (⟨0, by omega⟩ : Fin K_Y).succ =
        (θ (.colThresh ⟨0, by omega⟩) : EReal) := by
      rw [extendedThresh_coe_of_pos_lt _ (by simp) (by simp; omega), colThreshVec_apply]
      rfl
    simp only [RCLike.inner_apply, conj_trivial, polychoricProbGrad_corr,
      show (⟨0, by omega⟩ : Fin K_X).castSucc = 0 from rfl,
      show (⟨0, by omega⟩ : Fin K_Y).castSucc = 0 from rfl,
      hx1, hy1, extendedThresh_zero, bivariateStdGaussianPDFEReal_bot_left,
      bivariateStdGaussianPDFEReal_bot_right, bivariateStdGaussianPDFEReal_coe_coe,
      sub_zero, add_zero] at h00
    exact (mul_eq_zero.mp h00).resolve_right (bivariateStdGaussianPDFReal_pos hρ _ _).ne'
  ext idx; cases idx with
  | corr => exact hv_corr | rowThresh i => exact hv_row i | colThresh j => exact hv_col j

/-- Even after omitting any single cell `cell₀`, the remaining `K_X * K_Y - 1` cell-probability
gradients span `PolychoricParam K_X K_Y` whenever `2 ≤ K_X`, `2 ≤ K_Y`, and
`θ ∈ polychoricParamSet K_X K_Y`. -/
theorem eq_zero_of_forall_ne_inner_polychoricProbGrad_eq_zero {K_X K_Y : ℕ} (hX : 2 ≤ K_X)
    (hY : 2 ≤ K_Y) {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    (cell₀ : Fin K_X × Fin K_Y) {v : PolychoricParam K_X K_Y}
    (hv : ∀ cell ≠ cell₀, ⟪polychoricProbGrad θ cell, v⟫ = 0) : v = 0 := by
  have : NeZero K_X := ⟨by omega⟩; have : NeZero K_Y := ⟨by omega⟩
  refine eq_zero_of_forall_inner_polychoricProbGrad_eq_zero hX hY hθ fun cell ↦ ?_
  by_cases hne : cell = cell₀
  · subst hne
    have hsum : ∑ c : Fin K_X × Fin K_Y, ⟪polychoricProbGrad θ c, v⟫ = 0 := by
      rw [← sum_inner, sum_polychoricProbGrad, inner_zero_left]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cell),
      Finset.sum_eq_zero fun c hc ↦ hv c (Finset.ne_of_mem_erase hc), add_zero] at hsum
    exact hsum
  · exact hv cell hne

/-- The Fisher information matrix `polychoricFisherInfo θ` is symmetric. -/
theorem isSymm_polychoricFisherInfo {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y) :
    (polychoricFisherInfo θ).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, mul_comm]

/-- For `2 ≤ K_X`, `2 ≤ K_Y`, and `θ ∈ polychoricParamSet K_X K_Y`, the Fisher information matrix
`polychoricFisherInfo θ` is strictly positive definite. -/
theorem posDef_polychoricFisherInfo {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    (polychoricFisherInfo θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_polychoricFisherInfo θ)) fun x hx ↦ ?_
  let v : PolychoricParam K_X K_Y := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ (polychoricFisherInfo θ *ᵥ x) =
      ∑ cell : Fin K_X × Fin K_Y, polychoricProb θ cell * ⟪polychoricScore θ cell, v⟫ ^ 2 := by
    calc star x ⬝ᵥ (polychoricFisherInfo θ *ᵥ x)
      _ = ∑ i, ∑ j, ∑ cell : Fin K_X × Fin K_Y,
            x i * (polychoricProb θ cell *
              (polychoricScore θ cell i * polychoricScore θ cell j) * x j) := by
          simp only [star_trivial, dotProduct, mulVec, polychoricFisherInfo_apply,
            Finset.sum_mul, Finset.mul_sum]
      _ = ∑ cell : Fin K_X × Fin K_Y, ∑ i, ∑ j,
            x i * (polychoricProb θ cell *
              (polychoricScore θ cell i * polychoricScore θ cell j) * x j) := by
          conv_lhs => enter [2, i]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ cell : Fin K_X × Fin K_Y,
            polychoricProb θ cell * ⟪polychoricScore θ cell, v⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun cell _ ↦ ?_
          simp only [sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v,
            Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  have hnonneg : ∀ cell ∈ (Finset.univ : Finset (Fin K_X × Fin K_Y)),
      0 ≤ polychoricProb θ cell * ⟪polychoricScore θ cell, v⟫ ^ 2 :=
    fun cell _ ↦ mul_nonneg (polychoricProb_pos hθ cell).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun hzero ↦ hx ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm
  have hv0 : v = 0 := eq_zero_of_forall_inner_polychoricProbGrad_eq_zero hX hY hθ fun cell ↦ by
    have hc := hall cell (Finset.mem_univ cell)
    have hsq := (mul_eq_zero.mp hc).resolve_left (polychoricProb_pos hθ cell).ne'
    have hs := sq_eq_zero_iff.mp hsq
    rw [polychoricScore_def, inner_smul_left, RCLike.conj_to_real] at hs
    exact (mul_eq_zero.mp hs).resolve_left (inv_ne_zero (polychoricProb_pos hθ cell).ne')
  ext idx; exact congrArg (fun w : PolychoricParam K_X K_Y ↦ w idx) hv0

/-- For `2 ≤ K_X`, `2 ≤ K_Y`, and `θ ∈ polychoricParamSet K_X K_Y`, `(polychoricFisherInfo θ).det`
is a unit in `ℝ` (in particular nonzero). -/
theorem isUnit_det_polychoricFisherInfo {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    IsUnit (polychoricFisherInfo θ).det :=
  isUnit_iff_ne_zero.mpr (posDef_polychoricFisherInfo hX hY hθ).det_pos.ne'

/-- For `2 ≤ K_X`, `2 ≤ K_Y`, and `θ ∈ polychoricParamSet K_X K_Y`, `polychoricFisherInfo θ` is
invertible as a square matrix over `ℝ`. -/
theorem isUnit_polychoricFisherInfo {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    IsUnit (polychoricFisherInfo θ) :=
  (posDef_polychoricFisherInfo hX hY hθ).isUnit

end Papers.arxiv_2407_18835
