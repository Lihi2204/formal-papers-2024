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

public import Papers.arxiv_2407_18835.Model
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Polychoric Extended-Threshold Corner Calculus and Closed-Form Probability Gradient

Formalizes the extended-threshold (`EReal`) corner functions and first- and second-order corner
calculus of the bivariate standard Gaussian cumulative distribution function, together with the
closed-form gradient `polychoricProbGrad` and $C^2$ smoothness of `polychoricProb` on
`PolychoricParam K_X K_Y`.

## Main declarations

- `bivariateStdGaussianPDFEReal`, `condGaussianCdfEReal`, `bivariateStdGaussianCorrDeriv2EReal`,
  `bivariateStdGaussianThreshDeriv2EReal`, `bivariateStdGaussianThreshCorrDeriv2EReal`:
  extended-threshold (`EReal`) corner density, conditional CDF, and second-derivative kernels.
- `polychoricCornerGrad`, `polychoricCornerHessian`: closed-form gradient vector and symmetric
  Hessian matrix of a single extended-threshold corner `Φ₂(a_p, b_q; ρ)`.
- `contDiffOn_bivariateStdGaussianCdfEReal_corner`,
  `hasFDerivAt_bivariateStdGaussianCdfEReal_corner`,
  `hasFDerivAt_polychoricCornerGrad`, `continuousOn_polychoricCornerHessian`: corner $C^2$
  regularity and Fréchet derivatives on `{θ | θ .corr ∈ (-1, 1)}`.
- `polychoricProbGrad`, `polychoricProbGrad_eq_corner_sum`, `contDiffOn_polychoricProb`,
  `hasFDerivAt_polychoricProb`, `hasDerivAt_polychoricProb_coord`, `sum_polychoricProbGrad`:
  closed-form cell-probability gradient, first-order calculus, and zero-sum identity across cells.

## Source correspondence

Formalizes `robpolycor.tex` (`arXiv:2407.18835v5`) under standard
Lean axioms:
- Appendix A.2 (`\label{app:derivatives}`, lines 1148–1273): extended-threshold corner calculus,
  four-corner gradient expansion `(eq:pxygradientapp)` (lines 1152–1207), and corner second-order
  building blocks (lines 1243–1273).
-/

public section

namespace Papers.arxiv_2407_18835

open ContinuousLinearMap Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Extended-threshold corner functions and corner calculus on `EReal` -/

/-- Extended standard bivariate Gaussian density on `EReal × EReal`, vanishing at infinite
thresholds. -/
noncomputable def bivariateStdGaussianPDFEReal (ρ : ℝ) (u v : EReal) : ℝ :=
  EReal.rec 0 (fun x ↦ EReal.rec 0 (fun y ↦ bivariateStdGaussianPDFReal ρ x y) 0 v) 0 u

theorem bivariateStdGaussianPDFEReal_def (ρ : ℝ) (u v : EReal) :
    bivariateStdGaussianPDFEReal ρ u v =
      EReal.rec 0 (fun x ↦ EReal.rec 0 (fun y ↦ bivariateStdGaussianPDFReal ρ x y) 0 v) 0 u := by
  rfl
@[simp] theorem bivariateStdGaussianPDFEReal_bot_left (ρ : ℝ) (v : EReal) :
    bivariateStdGaussianPDFEReal ρ ⊥ v = 0 := by rfl
@[simp] theorem bivariateStdGaussianPDFEReal_top_left (ρ : ℝ) (v : EReal) :
    bivariateStdGaussianPDFEReal ρ ⊤ v = 0 := by rfl
@[simp] theorem bivariateStdGaussianPDFEReal_bot_right (ρ : ℝ) (u : EReal) :
    bivariateStdGaussianPDFEReal ρ u ⊥ = 0 := by induction u using EReal.rec <;> rfl
@[simp] theorem bivariateStdGaussianPDFEReal_top_right (ρ : ℝ) (u : EReal) :
    bivariateStdGaussianPDFEReal ρ u ⊤ = 0 := by induction u using EReal.rec <;> rfl
@[simp] theorem bivariateStdGaussianPDFEReal_coe_coe (ρ x y : ℝ) :
    bivariateStdGaussianPDFEReal ρ x y = bivariateStdGaussianPDFReal ρ x y := by rfl

/-- Extended conditional univariate normal cumulative distribution function at threshold `v`. -/
noncomputable def condGaussianCdfEReal (ρ x : ℝ) (v : EReal) : ℝ :=
  EReal.rec 0 (fun y ↦ cdf (gaussianReal 0 1) ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) 1 v

theorem condGaussianCdfEReal_def (ρ x : ℝ) (v : EReal) : condGaussianCdfEReal ρ x v =
    EReal.rec 0 (fun y ↦ cdf (gaussianReal 0 1) ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) 1 v := by
  rfl
@[simp] theorem condGaussianCdfEReal_bot (ρ x : ℝ) : condGaussianCdfEReal ρ x ⊥ = 0 := by rfl
@[simp] theorem condGaussianCdfEReal_top (ρ x : ℝ) : condGaussianCdfEReal ρ x ⊤ = 1 := by rfl
@[simp] theorem condGaussianCdfEReal_coe (ρ x y : ℝ) :
    condGaussianCdfEReal ρ x y =
      cdf (gaussianReal 0 1) ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) := by rfl

/-- Extended second pure correlation derivative of the bivariate standard Gaussian CDF. -/
noncomputable def bivariateStdGaussianCorrDeriv2EReal (ρ : ℝ) (u v : EReal) : ℝ :=
  EReal.rec 0 (fun x ↦ EReal.rec 0 (fun y ↦
    (bivariateStdGaussianPDFReal ρ x y / (1 - ρ ^ 2) ^ 2) *
      ((1 - ρ ^ 2) * (ρ + x * y) - ρ * (x ^ 2 - 2 * ρ * x * y + y ^ 2))) 0 v) 0 u

theorem bivariateStdGaussianCorrDeriv2EReal_def (ρ : ℝ) (u v : EReal) :
    bivariateStdGaussianCorrDeriv2EReal ρ u v = EReal.rec 0 (fun x ↦ EReal.rec 0 (fun y ↦
      (bivariateStdGaussianPDFReal ρ x y / (1 - ρ ^ 2) ^ 2) *
        ((1 - ρ ^ 2) * (ρ + x * y) - ρ * (x ^ 2 - 2 * ρ * x * y + y ^ 2))) 0 v) 0 u := by rfl
@[simp] theorem bivariateStdGaussianCorrDeriv2EReal_bot_left (ρ : ℝ) (v : EReal) :
    bivariateStdGaussianCorrDeriv2EReal ρ ⊥ v = 0 := by rfl
@[simp] theorem bivariateStdGaussianCorrDeriv2EReal_top_left (ρ : ℝ) (v : EReal) :
    bivariateStdGaussianCorrDeriv2EReal ρ ⊤ v = 0 := by rfl
@[simp] theorem bivariateStdGaussianCorrDeriv2EReal_bot_right (ρ : ℝ) (u : EReal) :
    bivariateStdGaussianCorrDeriv2EReal ρ u ⊥ = 0 := by induction u using EReal.rec <;> rfl
@[simp] theorem bivariateStdGaussianCorrDeriv2EReal_top_right (ρ : ℝ) (u : EReal) :
    bivariateStdGaussianCorrDeriv2EReal ρ u ⊤ = 0 := by induction u using EReal.rec <;> rfl
@[simp] theorem bivariateStdGaussianCorrDeriv2EReal_coe_coe (ρ x y : ℝ) :
    bivariateStdGaussianCorrDeriv2EReal ρ x y =
      (bivariateStdGaussianPDFReal ρ x y / (1 - ρ ^ 2) ^ 2) *
        ((1 - ρ ^ 2) * (ρ + x * y) - ρ * (x ^ 2 - 2 * ρ * x * y + y ^ 2)) := by rfl

/-- Extended second pure threshold derivative of the bivariate standard Gaussian CDF. -/
noncomputable def bivariateStdGaussianThreshDeriv2EReal (ρ x : ℝ) (v : EReal) : ℝ :=
  (-x * gaussianPDFReal 0 1 x) * condGaussianCdfEReal ρ x v -
    EReal.rec 0 (fun y ↦ (ρ / Real.sqrt (1 - ρ ^ 2)) * gaussianPDFReal 0 1 x *
      gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) 0 v

theorem bivariateStdGaussianThreshDeriv2EReal_def (ρ x : ℝ) (v : EReal) :
    bivariateStdGaussianThreshDeriv2EReal ρ x v =
      (-x * gaussianPDFReal 0 1 x) * condGaussianCdfEReal ρ x v -
        EReal.rec 0 (fun y ↦ (ρ / Real.sqrt (1 - ρ ^ 2)) * gaussianPDFReal 0 1 x *
          gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) 0 v := by rfl
@[simp] theorem bivariateStdGaussianThreshDeriv2EReal_bot (ρ x : ℝ) :
    bivariateStdGaussianThreshDeriv2EReal ρ x ⊥ = 0 := by
  simp [bivariateStdGaussianThreshDeriv2EReal]
@[simp] theorem bivariateStdGaussianThreshDeriv2EReal_top (ρ x : ℝ) :
    bivariateStdGaussianThreshDeriv2EReal ρ x ⊤ = -x * gaussianPDFReal 0 1 x := by
  simp [bivariateStdGaussianThreshDeriv2EReal]
@[simp] theorem bivariateStdGaussianThreshDeriv2EReal_coe (ρ x y : ℝ) :
    bivariateStdGaussianThreshDeriv2EReal ρ x y =
      (-x * gaussianPDFReal 0 1 x) *
          cdf (gaussianReal 0 1) ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) -
        (ρ / Real.sqrt (1 - ρ ^ 2)) * gaussianPDFReal 0 1 x *
          gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) := by rfl

/-- Extended mixed threshold-correlation second derivative of the bivariate standard Gaussian
CDF. -/
noncomputable def bivariateStdGaussianThreshCorrDeriv2EReal (ρ x : ℝ) (v : EReal) : ℝ :=
  EReal.rec 0 (fun y ↦ gaussianPDFReal 0 1 x *
    gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) *
    ((ρ * y - x) / (Real.sqrt (1 - ρ ^ 2)) ^ 3)) 0 v

theorem bivariateStdGaussianThreshCorrDeriv2EReal_def (ρ x : ℝ) (v : EReal) :
    bivariateStdGaussianThreshCorrDeriv2EReal ρ x v = EReal.rec 0 (fun y ↦ gaussianPDFReal 0 1 x *
      gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) *
      ((ρ * y - x) / (Real.sqrt (1 - ρ ^ 2)) ^ 3)) 0 v := by rfl
@[simp] theorem bivariateStdGaussianThreshCorrDeriv2EReal_bot (ρ x : ℝ) :
    bivariateStdGaussianThreshCorrDeriv2EReal ρ x ⊥ = 0 := by rfl
@[simp] theorem bivariateStdGaussianThreshCorrDeriv2EReal_top (ρ x : ℝ) :
    bivariateStdGaussianThreshCorrDeriv2EReal ρ x ⊤ = 0 := by rfl
@[simp] theorem bivariateStdGaussianThreshCorrDeriv2EReal_coe (ρ x y : ℝ) :
    bivariateStdGaussianThreshCorrDeriv2EReal ρ x y = gaussianPDFReal 0 1 x *
      gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) *
      ((ρ * y - x) / (Real.sqrt (1 - ρ ^ 2)) ^ 3) := by rfl

/-- Gradient vector of a single extended-threshold corner `Φ₂(a_p, b_q; ρ)` with respect to `θ`. -/
noncomputable def polychoricCornerGrad {K_X K_Y : ℕ} (p : Fin (K_X + 1)) (q : Fin (K_Y + 1))
    (θ : PolychoricParam K_X K_Y) : PolychoricParam K_X K_Y :=
  let u := extendedThresh (rowThreshVec θ) p
  let v := extendedThresh (colThreshVec θ) q
  mkPolychoricParam (bivariateStdGaussianPDFEReal (θ .corr) u v)
    (fun k ↦ if k.val + 1 = p.val then
      gaussianPDFReal 0 1 (θ (.rowThresh k)) * condGaussianCdfEReal (θ .corr) (θ (.rowThresh k)) v
    else 0)
    (fun l ↦ if l.val + 1 = q.val then
      gaussianPDFReal 0 1 (θ (.colThresh l)) * condGaussianCdfEReal (θ .corr) (θ (.colThresh l)) u
    else 0)

theorem polychoricCornerGrad_def {K_X K_Y : ℕ} (p : Fin (K_X + 1)) (q : Fin (K_Y + 1))
    (θ : PolychoricParam K_X K_Y) : polychoricCornerGrad p q θ =
      mkPolychoricParam
        (bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) p)
          (extendedThresh (colThreshVec θ) q))
        (fun k ↦ if k.val + 1 = p.val then gaussianPDFReal 0 1 (θ (.rowThresh k)) *
          condGaussianCdfEReal (θ .corr) (θ (.rowThresh k)) (extendedThresh (colThreshVec θ) q)
        else 0)
        (fun l ↦ if l.val + 1 = q.val then gaussianPDFReal 0 1 (θ (.colThresh l)) *
          condGaussianCdfEReal (θ .corr) (θ (.colThresh l)) (extendedThresh (rowThreshVec θ) p)
        else 0) := by rfl
@[simp] theorem polychoricCornerGrad_corr {K_X K_Y : ℕ} (p : Fin (K_X + 1)) (q : Fin (K_Y + 1))
    (θ : PolychoricParam K_X K_Y) : polychoricCornerGrad p q θ .corr =
      bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) p)
        (extendedThresh (colThreshVec θ) q) := by
  rw [polychoricCornerGrad_def, mkPolychoricParam_corr]
@[simp] theorem polychoricCornerGrad_rowThresh {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (q : Fin (K_Y + 1)) (θ : PolychoricParam K_X K_Y) (k : Fin (K_X - 1)) :
    polychoricCornerGrad p q θ (.rowThresh k) = if k.val + 1 = p.val then
      gaussianPDFReal 0 1 (θ (.rowThresh k)) *
        condGaussianCdfEReal (θ .corr) (θ (.rowThresh k)) (extendedThresh (colThreshVec θ) q)
    else 0 := by
  rw [polychoricCornerGrad_def, mkPolychoricParam_rowThresh]
@[simp] theorem polychoricCornerGrad_colThresh {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (q : Fin (K_Y + 1)) (θ : PolychoricParam K_X K_Y) (l : Fin (K_Y - 1)) :
    polychoricCornerGrad p q θ (.colThresh l) = if l.val + 1 = q.val then
      gaussianPDFReal 0 1 (θ (.colThresh l)) *
        condGaussianCdfEReal (θ .corr) (θ (.colThresh l)) (extendedThresh (rowThreshVec θ) p)
    else 0 := by
  rw [polychoricCornerGrad_def, mkPolychoricParam_colThresh]

@[simp] theorem polychoricCornerGrad_zero_left {K_X K_Y : ℕ} (q : Fin (K_Y + 1))
    (θ : PolychoricParam K_X K_Y) : polychoricCornerGrad 0 q θ = 0 := by
  ext idx; cases idx <;> simp

@[simp] theorem polychoricCornerGrad_zero_right {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (θ : PolychoricParam K_X K_Y) : polychoricCornerGrad p 0 θ = 0 := by
  ext idx; cases idx <;> simp

/-- At the upper-right infinite corner `(Fin.last K_X, Fin.last K_Y)`, `polychoricCornerGrad`
vanishes identically when `1 ≤ K_X` and `1 ≤ K_Y`. -/
theorem polychoricCornerGrad_last_last {K_X K_Y : ℕ} (hX : 1 ≤ K_X) (hY : 1 ≤ K_Y)
    (θ : PolychoricParam K_X K_Y) :
    polychoricCornerGrad (Fin.last K_X) (Fin.last K_Y) θ = 0 := by
  ext idx; cases idx with
  | corr => simp [hX, hY]
  | rowThresh k => simp [Fin.last, show k.val + 1 ≠ K_X by omega]
  | colThresh l => simp [Fin.last, show l.val + 1 ≠ K_Y by omega]

/-- Symmetric Hessian matrix of a single extended-threshold corner `Φ₂(a_p, b_q; ρ)` at `θ`. -/
noncomputable def polychoricCornerHessian {K_X K_Y : ℕ} (p : Fin (K_X + 1)) (q : Fin (K_Y + 1))
    (θ : PolychoricParam K_X K_Y) :
    Matrix (PolychoricParamIdx K_X K_Y) (PolychoricParamIdx K_X K_Y) ℝ :=
  let ρ := θ .corr
  let u := extendedThresh (rowThreshVec θ) p
  let v := extendedThresh (colThreshVec θ) q
  Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
  | .corr, .corr => bivariateStdGaussianCorrDeriv2EReal ρ u v
  | .rowThresh k, .corr | .corr, .rowThresh k =>
      if k.val + 1 = p.val then bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.rowThresh k)) v
      else 0
  | .colThresh l, .corr | .corr, .colThresh l =>
      if l.val + 1 = q.val then bivariateStdGaussianThreshCorrDeriv2EReal ρ (θ (.colThresh l)) u
      else 0
  | .rowThresh k, .rowThresh k' =>
      if k = k' ∧ k.val + 1 = p.val then
        bivariateStdGaussianThreshDeriv2EReal ρ (θ (.rowThresh k)) v
      else 0
  | .colThresh l, .colThresh l' =>
      if l = l' ∧ l.val + 1 = q.val then
        bivariateStdGaussianThreshDeriv2EReal ρ (θ (.colThresh l)) u
      else 0
  | .rowThresh k, .colThresh l | .colThresh l, .rowThresh k =>
      if k.val + 1 = p.val ∧ l.val + 1 = q.val then
        bivariateStdGaussianPDFReal ρ (θ (.rowThresh k)) (θ (.colThresh l))
      else 0

theorem polychoricCornerHessian_def {K_X K_Y : ℕ} (p : Fin (K_X + 1)) (q : Fin (K_Y + 1))
    (θ : PolychoricParam K_X K_Y) : polychoricCornerHessian p q θ =
      Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
      | .corr, .corr =>
          bivariateStdGaussianCorrDeriv2EReal (θ .corr) (extendedThresh (rowThreshVec θ) p)
            (extendedThresh (colThreshVec θ) q)
      | .rowThresh k, .corr | .corr, .rowThresh k =>
          if k.val + 1 = p.val then
            bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
              (extendedThresh (colThreshVec θ) q)
          else 0
      | .colThresh l, .corr | .corr, .colThresh l =>
          if l.val + 1 = q.val then
            bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
              (extendedThresh (rowThreshVec θ) p)
          else 0
      | .rowThresh k, .rowThresh k' =>
          if k = k' ∧ k.val + 1 = p.val then
            bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k))
              (extendedThresh (colThreshVec θ) q)
          else 0
      | .colThresh l, .colThresh l' =>
          if l = l' ∧ l.val + 1 = q.val then
            bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l))
              (extendedThresh (rowThreshVec θ) p)
          else 0
      | .rowThresh k, .colThresh l | .colThresh l, .rowThresh k =>
          if k.val + 1 = p.val ∧ l.val + 1 = q.val then
            bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh l))
          else 0 := by rfl

@[simp] theorem polychoricCornerHessian_zero_left {K_X K_Y : ℕ} (q : Fin (K_Y + 1))
    (θ : PolychoricParam K_X K_Y) : polychoricCornerHessian 0 q θ = 0 := by
  ext i j; cases i <;> cases j <;> simp [polychoricCornerHessian]

@[simp] theorem polychoricCornerHessian_zero_right {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (θ : PolychoricParam K_X K_Y) : polychoricCornerHessian p 0 θ = 0 := by
  ext i j; cases i <;> cases j <;> simp [polychoricCornerHessian]

/-- At the upper-right infinite corner `(Fin.last K_X, Fin.last K_Y)`, `polychoricCornerHessian`
vanishes identically when `1 ≤ K_X` and `1 ≤ K_Y`. -/
theorem polychoricCornerHessian_last_last {K_X K_Y : ℕ} (hX : 1 ≤ K_X) (hY : 1 ≤ K_Y)
    (θ : PolychoricParam K_X K_Y) :
    polychoricCornerHessian (Fin.last K_X) (Fin.last K_Y) θ = 0 := by
  ext i j; cases i <;> cases j <;>
    simp [polychoricCornerHessian, extendedThresh_last hX, extendedThresh_last hY,
      show ∀ k : Fin (K_X - 1), k.val + 1 ≠ K_X from fun k ↦ by omega,
      show ∀ l : Fin (K_Y - 1), l.val + 1 ≠ K_Y from fun l ↦ by omega]

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [hρ.1, hρ.2]

private lemma isOpen_corrIoo {K_X K_Y : ℕ} :
    IsOpen {θ : PolychoricParam K_X K_Y | θ .corr ∈ Ioo (-1 : ℝ) 1} :=
  isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ PolychoricParamIdx.corr)

private lemma hasFDerivAt_of_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f L₁ x) (hL : ∀ d, L₁ d = L₂ d) : HasFDerivAt f L₂ x :=
  (ContinuousLinearMap.ext hL) ▸ hf

private lemma hasDerivAt_line_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {L : E →L[ℝ] F} {x v : E} (hf : HasFDerivAt f L x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (L v) 0 := by
  have hf0 : HasFDerivAt f L (x + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using hf
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact hf0.comp_hasDerivAt 0 hline

private def prod3Linear (d₁ d₂ d₃ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  d₁ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    d₂ • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    d₃ • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private lemma hasFDerivAt_of_partials_prod3 {F : ℝ × ℝ × ℝ → ℝ} {r x y d₁ d₂ d₃ : ℝ}
    (hf : DifferentiableAt ℝ F (r, x, y))
    (hr : HasDerivAt (fun r' ↦ F (r', x, y)) d₁ r)
    (hx : HasDerivAt (fun x' ↦ F (r, x', y)) d₂ x)
    (hy : HasDerivAt (fun y' ↦ F (r, x, y')) d₃ y) :
    HasFDerivAt F (prod3Linear d₁ d₂ d₃) (r, x, y) := by
  have hf0 := hf.hasFDerivAt
  have h1 : fderiv ℝ F (r, x, y) (1, 0, 0) = d₁ :=
    (hf0.comp_hasDerivAt r ((hasDerivAt_id r).prodMk
      ((hasDerivAt_const r x).prodMk (hasDerivAt_const r y)))).unique hr
  have h2 : fderiv ℝ F (r, x, y) (0, 1, 0) = d₂ :=
    (hf0.comp_hasDerivAt x ((hasDerivAt_const x r).prodMk
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))).unique hx
  have h3 : fderiv ℝ F (r, x, y) (0, 0, 1) = d₃ :=
    (hf0.comp_hasDerivAt y ((hasDerivAt_const y r).prodMk
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))).unique hy
  refine hasFDerivAt_of_eq hf0 fun ⟨u, v, w⟩ ↦ ?_
  have hdecomp : (u, v, w) = u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      v • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
  simp [prod3Linear]; ring

private def cornerCoordsCLM {K_X K_Y : ℕ} (i : Fin (K_X - 1)) (j : Fin (K_Y - 1)) :
    PolychoricParam K_X K_Y →L[ℝ] ℝ × ℝ × ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) PolychoricParamIdx.corr).prod
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (PolychoricParamIdx.rowThresh i)).prod
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (PolychoricParamIdx.colThresh j)))

/-- Every extended-threshold corner `θ ↦ Φ₂(a_p(θ), b_q(θ); ρ)` is $C^2$ on `{θ | ρ ∈ (-1, 1)}`. -/
theorem contDiffOn_bivariateStdGaussianCdfEReal_corner {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (q : Fin (K_Y + 1)) : ContDiffOn ℝ 2
      (fun θ : PolychoricParam K_X K_Y ↦ bivariateStdGaussianCdfEReal (θ .corr)
        (extendedThresh (rowThreshVec θ) p) (extendedThresh (colThreshVec θ) q))
      {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
  have hp_lt := p.isLt; have hq_lt := q.isLt
  by_cases hp0 : p.val = 0
  · simp_rw [show p = 0 from Fin.ext hp0, extendedThresh_zero,
      bivariateStdGaussianCdfEReal_bot_left]; exact contDiffOn_const
  by_cases hq0 : q.val = 0
  · simp_rw [show q = 0 from Fin.ext hq0, extendedThresh_zero,
      bivariateStdGaussianCdfEReal_bot_right]; exact contDiffOn_const
  by_cases hpK : p.val < K_X
  · simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hp0) hpK, rowThreshVec_apply]
    by_cases hqK : q.val < K_Y
    · simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK, colThreshVec_apply,
        bivariateStdGaussianCdfEReal_coe_coe]
      let i : Fin (K_X - 1) := ⟨p.val - 1, by omega⟩
      let j : Fin (K_Y - 1) := ⟨q.val - 1, by omega⟩
      exact contDiffOn_bivariateStdGaussianCdf.comp
        (cornerCoordsCLM i j).contDiff.contDiffOn fun _ h ↦ h
    · simp_rw [show q = Fin.last K_Y from Fin.ext (by simp [Fin.last]; omega),
        extendedThresh_last (K := K_Y) (by omega), bivariateStdGaussianCdfEReal_coe_top]
      exact ((contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (PolychoricParamIdx.rowThresh _)).contDiff).contDiffOn
  · simp_rw [show p = Fin.last K_X from Fin.ext (by simp [Fin.last]; omega),
      extendedThresh_last (K := K_X) (by omega)]
    by_cases hqK : q.val < K_Y
    · simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK, colThreshVec_apply]
      exact (((contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ)
          (PolychoricParamIdx.colThresh _)).contDiff).contDiffOn).congr
          fun _ hθ ↦ bivariateStdGaussianCdfEReal_top_coe (Ioo_subset_Icc_self hθ) _
    · simp_rw [show q = Fin.last K_Y from Fin.ext (by simp [Fin.last]; omega),
        extendedThresh_last (K := K_Y) (by omega), bivariateStdGaussianCdfEReal_top_top]
      exact contDiffOn_const

/-- Fréchet derivative of an extended-threshold corner `Φ₂(a_p(θ), b_q(θ); ρ)` at any `θ` with
`θ .corr ∈ (-1, 1)`. -/
theorem hasFDerivAt_bivariateStdGaussianCdfEReal_corner {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (q : Fin (K_Y + 1)) {θ : PolychoricParam K_X K_Y} (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1) :
    HasFDerivAt (fun θ' ↦ bivariateStdGaussianCdfEReal (θ' .corr)
        (extendedThresh (rowThreshVec θ') p) (extendedThresh (colThreshVec θ') q))
      (innerSL ℝ (polychoricCornerGrad p q θ)) θ := by
  have hp_lt := p.isLt; have hq_lt := q.isLt
  by_cases hp0 : p.val = 0
  · obtain rfl : p = 0 := Fin.ext hp0
    simp_rw [extendedThresh_zero, bivariateStdGaussianCdfEReal_bot_left,
      polychoricCornerGrad_zero_left, map_zero]; exact hasFDerivAt_const 0 θ
  by_cases hq0 : q.val = 0
  · obtain rfl : q = 0 := Fin.ext hq0
    simp_rw [extendedThresh_zero, bivariateStdGaussianCdfEReal_bot_right,
      polychoricCornerGrad_zero_right, map_zero]; exact hasFDerivAt_const 0 θ
  by_cases hpK : p.val < K_X
  · let i : Fin (K_X - 1) := ⟨p.val - 1, by omega⟩
    simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hp0) hpK, rowThreshVec_apply]
    by_cases hqK : q.val < K_Y
    · let j : Fin (K_Y - 1) := ⟨q.val - 1, by omega⟩
      simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK, colThreshVec_apply,
        bivariateStdGaussianCdfEReal_coe_coe]
      have hdiff : DifferentiableAt ℝ (fun w : ℝ × ℝ × ℝ ↦ bivariateStdGaussianCdf w.1 w.2.1 w.2.2)
          (θ .corr, θ (.rowThresh i), θ (.colThresh j)) :=
        (contDiffOn_bivariateStdGaussianCdf.contDiffAt
          ((isOpen_Ioo.preimage continuous_fst).mem_nhds hρ)).differentiableAt (by norm_num)
      have hf := (hasFDerivAt_of_partials_prod3 hdiff
        (hasDerivAt_bivariateStdGaussianCdf_corr hρ _ _)
        (hasDerivAt_bivariateStdGaussianCdf_left hρ _ _)
        (hasDerivAt_bivariateStdGaussianCdf_right hρ _ _)).comp θ (cornerCoordsCLM i j).hasFDerivAt
      refine hasFDerivAt_of_eq hf fun d ↦ ?_
      rw [innerSL_apply_apply, PiLp.inner_apply, sum_polychoricParamIdx]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by
          simp [polychoricCornerGrad_rowThresh, show k.val + 1 ≠ p.val by
            intro h; exact hki (Fin.ext (by dsimp [i]; omega))]) (by simp),
        Finset.sum_eq_single j (fun l _ hlj ↦ by
          simp [polychoricCornerGrad_colThresh, show l.val + 1 ≠ q.val by
            intro h; exact hlj (Fin.ext (by dsimp [j]; omega))]) (by simp)]
      simp [prod3Linear, cornerCoordsCLM, polychoricCornerGrad_corr,
        polychoricCornerGrad_rowThresh, polychoricCornerGrad_colThresh,
        extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hp0) hpK,
        extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK,
        rowThreshVec_apply, colThreshVec_apply, i, j,
        show p.val - 1 + 1 = p.val by omega, show q.val - 1 + 1 = q.val by omega]
      ring
    · obtain rfl : q = Fin.last K_Y := Fin.ext (by simp [Fin.last]; omega)
      have hY : 1 ≤ K_Y := by simp [Fin.last] at hq0; omega
      simp_rw [extendedThresh_last hY, bivariateStdGaussianCdfEReal_coe_top]
      have hf := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (θ (.rowThresh i))).hasFDerivAt.comp θ
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (PolychoricParamIdx.rowThresh i)).hasFDerivAt
      refine hasFDerivAt_of_eq hf fun d ↦ ?_
      rw [innerSL_apply_apply, PiLp.inner_apply, sum_polychoricParamIdx,
        Finset.sum_eq_single i (fun k _ hki ↦ by
          simp [polychoricCornerGrad_rowThresh, show k.val + 1 ≠ p.val by
            intro h; exact hki (Fin.ext (by dsimp [i]; omega))]) (by simp),
        Finset.sum_eq_zero (fun l _ ↦ by
          simp [polychoricCornerGrad_colThresh, Fin.last, show l.val + 1 ≠ K_Y by omega])]
      simp [polychoricCornerGrad_corr, polychoricCornerGrad_rowThresh, extendedThresh_last hY, i,
        show p.val - 1 + 1 = p.val by omega]
  · obtain rfl : p = Fin.last K_X := Fin.ext (by simp [Fin.last]; omega)
    have hX : 1 ≤ K_X := by simp [Fin.last] at hp0; omega
    simp_rw [extendedThresh_last hX]
    by_cases hqK : q.val < K_Y
    · let j : Fin (K_Y - 1) := ⟨q.val - 1, by omega⟩
      simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK, colThreshVec_apply]
      have hf := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero
        (θ (.colThresh j))).hasFDerivAt.comp θ
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ)
            (PolychoricParamIdx.colThresh j)).hasFDerivAt).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_corrIoo.mem_nhds hρ) fun θ' hθ' ↦
              bivariateStdGaussianCdfEReal_top_coe (Ioo_subset_Icc_self hθ') _)
      refine hasFDerivAt_of_eq hf fun d ↦ ?_
      rw [innerSL_apply_apply, PiLp.inner_apply, sum_polychoricParamIdx,
        Finset.sum_eq_zero (fun k _ ↦ by
          simp [polychoricCornerGrad_rowThresh, Fin.last, show k.val + 1 ≠ K_X by omega]),
        Finset.sum_eq_single j (fun l _ hlj ↦ by
          simp [polychoricCornerGrad_colThresh, show l.val + 1 ≠ q.val by
            intro h; exact hlj (Fin.ext (by dsimp [j]; omega))]) (by simp)]
      simp [polychoricCornerGrad_corr, polychoricCornerGrad_colThresh, extendedThresh_last hX, j,
        show q.val - 1 + 1 = q.val by omega]
    · obtain rfl : q = Fin.last K_Y := Fin.ext (by simp [Fin.last]; omega)
      have hY : 1 ≤ K_Y := by simp [Fin.last] at hq0; omega
      simp_rw [extendedThresh_last hY, bivariateStdGaussianCdfEReal_top_top,
        polychoricCornerGrad_last_last hX hY, map_zero]; exact hasFDerivAt_const 1 θ

/-- Coordinate partial derivative of an extended-threshold corner `Φ₂(a_p(θ), b_q(θ); ρ)` along
basis coordinate `idx`. -/
theorem hasDerivAt_bivariateStdGaussianCdfEReal_corner {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (q : Fin (K_Y + 1)) {θ : PolychoricParam K_X K_Y} (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1)
    (idx : PolychoricParamIdx K_X K_Y) :
    HasDerivAt (fun t : ℝ ↦ bivariateStdGaussianCdfEReal
        ((θ + t • EuclideanSpace.single idx (1 : ℝ)) .corr)
        (extendedThresh (rowThreshVec (θ + t • EuclideanSpace.single idx (1 : ℝ))) p)
        (extendedThresh (colThreshVec (θ + t • EuclideanSpace.single idx (1 : ℝ))) q))
      (polychoricCornerGrad p q θ idx) 0 :=
  (hasDerivAt_line_of_hasFDerivAt
    (hasFDerivAt_bivariateStdGaussianCdfEReal_corner p q hρ)).congr_deriv
      (by simp [innerSL_apply_apply, EuclideanSpace.inner_single_right])

private lemma hasDerivAt_bivariateStdGaussianPDFReal_u {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (u v : ℝ) : HasDerivAt (fun x ↦ bivariateStdGaussianPDFReal ρ x v)
      (bivariateStdGaussianThreshCorrDeriv2EReal ρ u v) u := by
  have hpos := one_sub_sq_pos hρ
  have hσ : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [show (fun x : ℝ ↦ bivariateStdGaussianPDFReal ρ x v) =
      fun x ↦ gaussianPDFReal 0 1 x *
        gaussianPDFReal 0 1 ((v - ρ * x) / Real.sqrt (1 - ρ ^ 2)) / Real.sqrt (1 - ρ ^ 2) from
    funext fun x ↦ bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal hρ x v,
    bivariateStdGaussianThreshCorrDeriv2EReal_coe]
  have h1 : HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u := by
    simpa using hasDerivAt_gaussianPDFReal 0 1 u
  have hlin := (((hasDerivAt_id' u).const_mul ρ).const_sub v).div_const (Real.sqrt (1 - ρ ^ 2))
  have h2 := HasDerivAt.comp u
    (hasDerivAt_gaussianPDFReal 0 1 ((v - ρ * u) / Real.sqrt (1 - ρ ^ 2))) hlin
  refine ((h1.mul h2).div_const (Real.sqrt (1 - ρ ^ 2))).congr_deriv ?_
  dsimp only [Function.comp_apply]
  simp only [sub_zero, NNReal.coe_one, div_one]
  field_simp [hσ.ne']; rw [Real.sq_sqrt hpos.le]; ring

private lemma hasDerivAt_bivariateStdGaussianPDFReal_v {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (u v : ℝ) : HasDerivAt (fun y ↦ bivariateStdGaussianPDFReal ρ u y)
      (bivariateStdGaussianThreshCorrDeriv2EReal ρ v u) v := by
  simp_rw [bivariateStdGaussianPDFReal_comm ρ u]
  exact hasDerivAt_bivariateStdGaussianPDFReal_u hρ v u

private lemma differentiableAt_bivariateStdGaussianPDFReal {ρ u v : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ
      (fun w : ℝ × ℝ × ℝ ↦ bivariateStdGaussianPDFReal w.1 w.2.1 w.2.2) (ρ, u, v) := by
  have hpos := one_sub_sq_pos hρ
  have hd : DifferentiableAt ℝ (fun w : ℝ × ℝ × ℝ ↦
      (2 * Real.pi * Real.sqrt (1 - w.1 ^ 2))⁻¹ *
        Real.exp (-(w.2.1 ^ 2 - 2 * w.1 * w.2.1 * w.2.2 + w.2.2 ^ 2) /
          (2 * (1 - w.1 ^ 2)))) (ρ, u, v) := by fun_prop (disch := positivity)
  exact hd.congr_of_eventuallyEq (eventually_of_mem
    ((isOpen_Ioo.preimage continuous_fst).mem_nhds hρ) fun w hw ↦
      bivariateStdGaussianPDFReal_of_mem_Ioo hw w.2.1 w.2.2)

private lemma differentiableAt_condTerm {ρ u v : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ × ℝ ↦ gaussianPDFReal 0 1 w.2.1 *
      cdf (gaussianReal 0 1) ((w.2.2 - w.1 * w.2.1) / Real.sqrt (1 - w.1 ^ 2))) (ρ, u, v) := by
  have hpos := one_sub_sq_pos hρ
  have harg : DifferentiableAt ℝ
      (fun w : ℝ × ℝ × ℝ ↦ (w.2.2 - w.1 * w.2.1) / Real.sqrt (1 - w.1 ^ 2)) (ρ, u, v) := by
    fun_prop (disch := positivity)
  exact (((contDiff_gaussianPDFReal 0 1 (n := 1)).differentiable one_ne_zero _).comp (ρ, u, v)
    (differentiable_fst.comp differentiable_snd _)).mul
    (((contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).differentiable one_ne_zero _).comp
      (ρ, u, v) harg)

/-- Fréchet derivative of `polychoricCornerGrad p q` at any `θ` with `θ .corr ∈ (-1, 1)`, given by
`Matrix.toEuclideanCLM (polychoricCornerHessian p q θ)`. -/
theorem hasFDerivAt_polychoricCornerGrad {K_X K_Y : ℕ} (p : Fin (K_X + 1)) (q : Fin (K_Y + 1))
    {θ : PolychoricParam K_X K_Y} (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1) :
    HasFDerivAt (polychoricCornerGrad p q)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricCornerHessian p q θ)) θ := by
  have hp_lt := p.isLt; have hq_lt := q.isLt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro idx; rw [hasFDerivWithinAt_univ]
  cases idx with
  | corr =>
      by_cases hp : 0 < p.val ∧ p.val < K_X
      · by_cases hq : 0 < q.val ∧ q.val < K_Y
        · let i : Fin (K_X - 1) := ⟨p.val - 1, by omega⟩
          let j : Fin (K_Y - 1) := ⟨q.val - 1, by omega⟩
          simp_rw [polychoricCornerGrad_corr, extendedThresh_coe_of_pos_lt _ hp.1 hp.2,
            extendedThresh_coe_of_pos_lt _ hq.1 hq.2, rowThreshVec_apply, colThreshVec_apply,
            bivariateStdGaussianPDFEReal_coe_coe]
          have hf := (hasFDerivAt_of_partials_prod3
            (differentiableAt_bivariateStdGaussianPDFReal hρ)
            (hasDerivAt_bivariateStdGaussianPDFReal_corr hρ _ _)
            (hasDerivAt_bivariateStdGaussianPDFReal_u hρ _ _)
            (hasDerivAt_bivariateStdGaussianPDFReal_v hρ _ _)).comp θ
              (cornerCoordsCLM i j).hasFDerivAt
          refine hasFDerivAt_of_eq hf fun d ↦ ?_
          simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply,
            Matrix.toEuclideanCLM_apply_apply, sum_polychoricParamIdx]
          rw [Finset.sum_eq_single i (fun k _ hki ↦ by
              simp [polychoricCornerHessian, show k.val + 1 ≠ p.val by
                intro h; exact hki (Fin.ext (by dsimp [i]; omega))]) (by simp),
            Finset.sum_eq_single j (fun l _ hlj ↦ by
              simp [polychoricCornerHessian, show l.val + 1 ≠ q.val by
                intro h; exact hlj (Fin.ext (by dsimp [j]; omega))]) (by simp)]
          simp [prod3Linear, cornerCoordsCLM, polychoricCornerHessian,
            extendedThresh_coe_of_pos_lt _ hp.1 hp.2, extendedThresh_coe_of_pos_lt _ hq.1 hq.2,
            rowThreshVec_apply, colThreshVec_apply, i, j,
            show p.val - 1 + 1 = p.val by omega, show q.val - 1 + 1 = q.val by omega]
        · have hzero : ∀ θ' : PolychoricParam K_X K_Y, polychoricCornerGrad p q θ' .corr = 0 := by
            intro θ'; by_cases hq0 : q.val = 0
            · simp [show q = 0 from Fin.ext hq0]
            · rw [show q = Fin.last K_Y from Fin.ext (by simp [Fin.last]; omega)]
              simp [extendedThresh_last (by omega : 1 ≤ K_Y)]
          simp_rw [hzero]
          refine hasFDerivAt_of_eq (hasFDerivAt_const (0 : ℝ) θ) fun d ↦ ?_
          simp only [zero_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
            Matrix.toEuclideanCLM_apply_apply]
          refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
          by_cases hq0 : q.val = 0
          · obtain rfl : q = 0 := Fin.ext hq0
            cases m <;> simp [polychoricCornerHessian]
          · obtain rfl : q = Fin.last K_Y := Fin.ext (by simp [Fin.last]; omega)
            have hY : 1 ≤ K_Y := by simp [Fin.last] at hq0; omega
            cases m with
            | corr => simp [polychoricCornerHessian, extendedThresh_last hY]
            | rowThresh k => simp [polychoricCornerHessian, extendedThresh_last hY]
            | colThresh l => simp [polychoricCornerHessian, Fin.last, show l.val + 1 ≠ K_Y by omega]
      · have hzero : ∀ θ' : PolychoricParam K_X K_Y, polychoricCornerGrad p q θ' .corr = 0 := by
          intro θ'; by_cases hp0 : p.val = 0
          · simp [show p = 0 from Fin.ext hp0]
          · rw [show p = Fin.last K_X from Fin.ext (by simp [Fin.last]; omega)]
            simp [extendedThresh_last (by omega : 1 ≤ K_X)]
        simp_rw [hzero]
        refine hasFDerivAt_of_eq (hasFDerivAt_const (0 : ℝ) θ) fun d ↦ ?_
        simp only [zero_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
          Matrix.toEuclideanCLM_apply_apply]
        refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
        by_cases hp0 : p.val = 0
        · obtain rfl : p = 0 := Fin.ext hp0
          cases m <;> simp [polychoricCornerHessian]
        · obtain rfl : p = Fin.last K_X := Fin.ext (by simp [Fin.last]; omega)
          have hX : 1 ≤ K_X := by simp [Fin.last] at hp0; omega
          cases m with
          | corr => simp [polychoricCornerHessian, extendedThresh_last hX]
          | rowThresh k => simp [polychoricCornerHessian, Fin.last, show k.val + 1 ≠ K_X by omega]
          | colThresh l => simp [polychoricCornerHessian, extendedThresh_last hX]
  | rowThresh k =>
      by_cases hkp : k.val + 1 = p.val
      · simp only [polychoricCornerGrad_rowThresh, hkp, ↓reduceIte]
        by_cases hq0 : q.val = 0
        · obtain rfl : q = 0 := Fin.ext hq0
          simp_rw [extendedThresh_zero, condGaussianCdfEReal_bot, mul_zero]
          refine hasFDerivAt_of_eq (hasFDerivAt_const (0 : ℝ) θ) fun d ↦ ?_
          simp only [zero_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
            Matrix.toEuclideanCLM_apply_apply]
          exact (Finset.sum_eq_zero fun m _ ↦ by cases m <;> simp [polychoricCornerHessian]).symm
        by_cases hqK : q.val < K_Y
        · let j : Fin (K_Y - 1) := ⟨q.val - 1, by omega⟩
          simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK,
            colThreshVec_apply, condGaussianCdfEReal_coe]
          have hrc : HasDerivAt (fun r ↦ gaussianPDFReal 0 1 (θ (.rowThresh k)) *
              cdf (gaussianReal 0 1)
                ((θ (.colThresh j) - r * θ (.rowThresh k)) / Real.sqrt (1 - r ^ 2)))
              (bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.rowThresh k))
                (θ (.colThresh j))) (θ .corr) :=
            (hasDerivAt_deriv_bivariateStdGaussianCdf_left_corr hρ _ _).congr_of_eventuallyEq
              (eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun r hr ↦
                (hasDerivAt_bivariateStdGaussianCdf_left hr _ _).deriv.symm)
          have hrr : HasDerivAt (fun x ↦ gaussianPDFReal 0 1 x *
              cdf (gaussianReal 0 1) ((θ (.colThresh j) - θ .corr * x) /
                Real.sqrt (1 - θ .corr ^ 2)))
              (bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.rowThresh k))
                (θ (.colThresh j))) (θ (.rowThresh k)) :=
            (hasDerivAt_deriv_bivariateStdGaussianCdf_left hρ _ _).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun x ↦
                (hasDerivAt_bivariateStdGaussianCdf_left hρ x _).deriv.symm)
          have hrl : HasDerivAt (fun y ↦ gaussianPDFReal 0 1 (θ (.rowThresh k)) *
              cdf (gaussianReal 0 1) ((y - θ .corr * θ (.rowThresh k)) /
                Real.sqrt (1 - θ .corr ^ 2)))
              (bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh j)))
              (θ (.colThresh j)) :=
            (hasDerivAt_deriv_bivariateStdGaussianCdf_left_right hρ _ _).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun y ↦
                (hasDerivAt_bivariateStdGaussianCdf_left hρ _ y).deriv.symm)
          have hf := (hasFDerivAt_of_partials_prod3 (differentiableAt_condTerm hρ) hrc hrr hrl).comp
            θ (cornerCoordsCLM k j).hasFDerivAt
          refine hasFDerivAt_of_eq hf fun d ↦ ?_
          simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply,
            Matrix.toEuclideanCLM_apply_apply, sum_polychoricParamIdx]
          rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by
              simp [polychoricCornerHessian, hk'.symm]) (by simp),
            Finset.sum_eq_single j (fun l _ hlj ↦ by
              simp [polychoricCornerHessian, show l.val + 1 ≠ q.val by
                intro h; exact hlj (Fin.ext (by dsimp [j]; omega))]) (by simp)]
          simp [prod3Linear, cornerCoordsCLM, polychoricCornerHessian, hkp,
            extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK, colThreshVec_apply, j,
            show q.val - 1 + 1 = q.val by omega]
        · obtain rfl : q = Fin.last K_Y := Fin.ext (by simp [Fin.last]; omega)
          have hY : 1 ≤ K_Y := by simp [Fin.last] at hq0; omega
          simp_rw [extendedThresh_last hY, condGaussianCdfEReal_top, mul_one]
          have h1 : HasDerivAt (gaussianPDFReal 0 1)
              (-θ (.rowThresh k) * gaussianPDFReal 0 1 (θ (.rowThresh k))) (θ (.rowThresh k)) := by
            simpa using hasDerivAt_gaussianPDFReal 0 1 (θ (.rowThresh k))
          have hf := h1.hasFDerivAt.comp θ
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (PolychoricParamIdx.rowThresh k)).hasFDerivAt
          refine hasFDerivAt_of_eq hf fun d ↦ ?_
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
            PiLp.proj_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply,
            sum_polychoricParamIdx]
          rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by
              simp [polychoricCornerHessian, hk'.symm]) (by simp),
            Finset.sum_eq_zero (fun l _ ↦ by
              simp [polychoricCornerHessian, Fin.last, show l.val + 1 ≠ K_Y by omega])]
          simp [polychoricCornerHessian, hkp, extendedThresh_last hY]
          ring
      · simp only [polychoricCornerGrad_rowThresh, hkp, ↓reduceIte]
        refine hasFDerivAt_of_eq (hasFDerivAt_const (0 : ℝ) θ) fun d ↦ ?_
        simp only [zero_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
          Matrix.toEuclideanCLM_apply_apply]
        exact (Finset.sum_eq_zero fun m _ ↦ by cases m <;> simp [polychoricCornerHessian, hkp]).symm
  | colThresh l =>
      by_cases hlq : l.val + 1 = q.val
      · simp only [polychoricCornerGrad_colThresh, hlq, ↓reduceIte]
        by_cases hp0 : p.val = 0
        · obtain rfl : p = 0 := Fin.ext hp0
          simp_rw [extendedThresh_zero, condGaussianCdfEReal_bot, mul_zero]
          refine hasFDerivAt_of_eq (hasFDerivAt_const (0 : ℝ) θ) fun d ↦ ?_
          simp only [zero_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
            Matrix.toEuclideanCLM_apply_apply]
          exact (Finset.sum_eq_zero fun m _ ↦ by cases m <;> simp [polychoricCornerHessian]).symm
        by_cases hpK : p.val < K_X
        · let i : Fin (K_X - 1) := ⟨p.val - 1, by omega⟩
          simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hp0) hpK,
            rowThreshVec_apply, condGaussianCdfEReal_coe]
          let swapCLM : PolychoricParam K_X K_Y →L[ℝ] ℝ × ℝ × ℝ :=
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) PolychoricParamIdx.corr).prod
              ((PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (PolychoricParamIdx.colThresh l)).prod
                (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (PolychoricParamIdx.rowThresh i)))
          have hlc : HasDerivAt (fun r ↦ gaussianPDFReal 0 1 (θ (.colThresh l)) *
              cdf (gaussianReal 0 1)
                ((θ (.rowThresh i) - r * θ (.colThresh l)) / Real.sqrt (1 - r ^ 2)))
              (bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (θ (.colThresh l))
                (θ (.rowThresh i))) (θ .corr) :=
            (hasDerivAt_deriv_bivariateStdGaussianCdf_left_corr hρ _ _).congr_of_eventuallyEq
              (eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun r hr ↦
                (hasDerivAt_bivariateStdGaussianCdf_left hr _ _).deriv.symm)
          have hll : HasDerivAt (fun y ↦ gaussianPDFReal 0 1 y *
              cdf (gaussianReal 0 1) ((θ (.rowThresh i) - θ .corr * y) /
                Real.sqrt (1 - θ .corr ^ 2)))
              (bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ (.colThresh l))
                (θ (.rowThresh i))) (θ (.colThresh l)) :=
            (hasDerivAt_deriv_bivariateStdGaussianCdf_left hρ _ _).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun y ↦
                (hasDerivAt_bivariateStdGaussianCdf_left hρ y _).deriv.symm)
          have hlr : HasDerivAt (fun x ↦ gaussianPDFReal 0 1 (θ (.colThresh l)) *
              cdf (gaussianReal 0 1) ((x - θ .corr * θ (.colThresh l)) /
                Real.sqrt (1 - θ .corr ^ 2)))
              (bivariateStdGaussianPDFReal (θ .corr) (θ (.colThresh l)) (θ (.rowThresh i)))
              (θ (.rowThresh i)) :=
            (hasDerivAt_deriv_bivariateStdGaussianCdf_left_right hρ _ _).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun x ↦
                (hasDerivAt_bivariateStdGaussianCdf_left hρ _ x).deriv.symm)
          have hf := (hasFDerivAt_of_partials_prod3 (differentiableAt_condTerm hρ) hlc hll hlr).comp
            θ swapCLM.hasFDerivAt
          refine hasFDerivAt_of_eq hf fun d ↦ ?_
          simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply,
            Matrix.toEuclideanCLM_apply_apply, sum_polychoricParamIdx]
          rw [Finset.sum_eq_single i (fun k _ hki ↦ by
              simp [polychoricCornerHessian, show k.val + 1 ≠ p.val by
                intro h; exact hki (Fin.ext (by dsimp [i]; omega))]) (by simp),
            Finset.sum_eq_single l (fun l' _ hl' ↦ by
              simp [polychoricCornerHessian, hl'.symm]) (by simp)]
          simp [prod3Linear, swapCLM, polychoricCornerHessian, hlq,
            extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hp0) hpK, rowThreshVec_apply, i,
            show p.val - 1 + 1 = p.val by omega, bivariateStdGaussianPDFReal_comm]
          ring
        · obtain rfl : p = Fin.last K_X := Fin.ext (by simp [Fin.last]; omega)
          have hX : 1 ≤ K_X := by simp [Fin.last] at hp0; omega
          simp_rw [extendedThresh_last hX, condGaussianCdfEReal_top, mul_one]
          have h1 : HasDerivAt (gaussianPDFReal 0 1)
              (-θ (.colThresh l) * gaussianPDFReal 0 1 (θ (.colThresh l))) (θ (.colThresh l)) := by
            simpa using hasDerivAt_gaussianPDFReal 0 1 (θ (.colThresh l))
          have hf := h1.hasFDerivAt.comp θ
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (PolychoricParamIdx.colThresh l)).hasFDerivAt
          refine hasFDerivAt_of_eq hf fun d ↦ ?_
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
            PiLp.proj_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply,
            sum_polychoricParamIdx]
          rw [Finset.sum_eq_zero (fun k _ ↦ by
              simp [polychoricCornerHessian, Fin.last, show k.val + 1 ≠ K_X by omega]),
            Finset.sum_eq_single l (fun l' _ hl' ↦ by
              simp [polychoricCornerHessian, hl'.symm]) (by simp)]
          simp [polychoricCornerHessian, hlq, extendedThresh_last hX]
          ring
      · simp only [polychoricCornerGrad_colThresh, hlq, ↓reduceIte]
        refine hasFDerivAt_of_eq (hasFDerivAt_const (0 : ℝ) θ) fun d ↦ ?_
        simp only [zero_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
          Matrix.toEuclideanCLM_apply_apply]
        exact (Finset.sum_eq_zero fun m _ ↦ by cases m <;> simp [polychoricCornerHessian, hlq]).symm

/-- Coordinate second partial derivative of an extended-threshold corner `Φ₂(a_p(θ), b_q(θ); ρ)`
at `θ`. -/
theorem hasDerivAt_polychoricCornerGrad_coord {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (q : Fin (K_Y + 1)) {θ : PolychoricParam K_X K_Y} (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1)
    (idx₁ idx₂ : PolychoricParamIdx K_X K_Y) :
    HasDerivAt
      (fun t : ℝ ↦ polychoricCornerGrad p q (θ + t • EuclideanSpace.single idx₂ (1 : ℝ)) idx₁)
      (polychoricCornerHessian p q θ idx₁ idx₂) 0 :=
  (hasDerivAt_line_of_hasFDerivAt (v := EuclideanSpace.single idx₂ (1 : ℝ))
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) idx₁).hasFDerivAt.comp θ
      (hasFDerivAt_polychoricCornerGrad p q hρ))).congr_deriv (by simp)

/-- `polychoricCornerHessian p q` is continuous on `{θ | θ .corr ∈ (-1, 1)}`. -/
theorem continuousOn_polychoricCornerHessian {K_X K_Y : ℕ} (p : Fin (K_X + 1))
    (q : Fin (K_Y + 1)) : ContinuousOn (polychoricCornerHessian p q)
      {θ : PolychoricParam K_X K_Y | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
  have hp_lt := p.isLt; have hq_lt := q.isLt
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hpdf (k : Fin (K_X - 1)) (l : Fin (K_Y - 1)) : ContinuousOn
      (fun θ : PolychoricParam K_X K_Y ↦
        bivariateStdGaussianPDFReal (θ .corr) (θ (.rowThresh k)) (θ (.colThresh l)))
      {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := fun θ hθ ↦
    (ContinuousAt.comp (f := cornerCoordsCLM k l)
      (differentiableAt_bivariateStdGaussianPDFReal hθ).continuousAt
      (cornerCoordsCLM k l).continuous.continuousAt).continuousWithinAt
  have htc_u (x : PolychoricParam K_X K_Y → ℝ) (hx : Continuous x) :
      ContinuousOn (fun θ : PolychoricParam K_X K_Y ↦
        bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (x θ)
          (extendedThresh (colThreshVec θ) q)) {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
    by_cases hq0 : q.val = 0
    · simp_rw [show q = 0 from Fin.ext hq0, extendedThresh_zero,
        bivariateStdGaussianThreshCorrDeriv2EReal_bot]; exact continuousOn_const
    by_cases hqK : q.val < K_Y
    · simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK, colThreshVec_apply,
        bivariateStdGaussianThreshCorrDeriv2EReal_coe]
      intro θ hθ; have := one_sub_sq_pos hθ; refine ContinuousAt.continuousWithinAt ?_
      have hc : Continuous (fun θ' : PolychoricParam K_X K_Y ↦ θ' .corr) :=
        PiLp.continuous_apply 2 _ _
      have hy : Continuous (fun θ' : PolychoricParam K_X K_Y ↦
          θ' (.colThresh ⟨q.val - 1, by omega⟩)) := PiLp.continuous_apply 2 _ _
      have hpdf1 := (contDiff_gaussianPDFReal 0 1 (n := 1)).continuous
      refine (((hpdf1.comp hx).continuousAt.mul (hpdf1.continuousAt.comp ?_)).mul ?_)
      · fun_prop (disch := positivity)
      · fun_prop (disch := positivity)
    · simp_rw [show q = Fin.last K_Y from Fin.ext (by simp [Fin.last]; omega),
        extendedThresh_last (K := K_Y) (by omega), bivariateStdGaussianThreshCorrDeriv2EReal_top]
      exact continuousOn_const
  have htc_v (y : PolychoricParam K_X K_Y → ℝ) (hy : Continuous y) :
      ContinuousOn (fun θ : PolychoricParam K_X K_Y ↦
        bivariateStdGaussianThreshCorrDeriv2EReal (θ .corr) (y θ)
          (extendedThresh (rowThreshVec θ) p)) {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
    by_cases hp0 : p.val = 0
    · simp_rw [show p = 0 from Fin.ext hp0, extendedThresh_zero,
        bivariateStdGaussianThreshCorrDeriv2EReal_bot]; exact continuousOn_const
    by_cases hpK : p.val < K_X
    · simp_rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hp0) hpK, rowThreshVec_apply,
        bivariateStdGaussianThreshCorrDeriv2EReal_coe]
      intro θ hθ; have := one_sub_sq_pos hθ; refine ContinuousAt.continuousWithinAt ?_
      have hc : Continuous (fun θ' : PolychoricParam K_X K_Y ↦ θ' .corr) :=
        PiLp.continuous_apply 2 _ _
      have hx : Continuous (fun θ' : PolychoricParam K_X K_Y ↦
          θ' (.rowThresh ⟨p.val - 1, by omega⟩)) := PiLp.continuous_apply 2 _ _
      have hpdf1 := (contDiff_gaussianPDFReal 0 1 (n := 1)).continuous
      refine (((hpdf1.comp hy).continuousAt.mul (hpdf1.continuousAt.comp ?_)).mul ?_)
      · fun_prop (disch := positivity)
      · fun_prop (disch := positivity)
    · simp_rw [show p = Fin.last K_X from Fin.ext (by simp [Fin.last]; omega),
        extendedThresh_last (K := K_X) (by omega), bivariateStdGaussianThreshCorrDeriv2EReal_top]
      exact continuousOn_const
  have htd (k : PolychoricParamIdx K_X K_Y)
      (extV : PolychoricParam K_X K_Y → EReal)
      (hext : (∀ θ, extV θ = ⊥) ∨ (∀ θ, extV θ = ⊤) ∨
        ∃ m : PolychoricParamIdx K_X K_Y, ∀ θ, extV θ = (θ m : EReal)) :
      ContinuousOn (fun θ : PolychoricParam K_X K_Y ↦
        bivariateStdGaussianThreshDeriv2EReal (θ .corr) (θ k) (extV θ))
        {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
    have hpdf1 := (contDiff_gaussianPDFReal 0 1 (n := 1)).continuous
    have hcdf1 := (contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous
    have hk : Continuous (fun θ : PolychoricParam K_X K_Y ↦ θ k) := PiLp.continuous_apply 2 _ k
    have hc : Continuous (fun θ : PolychoricParam K_X K_Y ↦ θ .corr) :=
      PiLp.continuous_apply 2 _ _
    rcases hext with hbot | htop | ⟨m, hcoe⟩
    · simp_rw [hbot, bivariateStdGaussianThreshDeriv2EReal_bot]; exact continuousOn_const
    · simp_rw [htop, bivariateStdGaussianThreshDeriv2EReal_top]
      exact (hk.neg.mul (hpdf1.comp hk)).continuousOn
    · simp_rw [hcoe, bivariateStdGaussianThreshDeriv2EReal_coe]
      intro θ hθ; have := one_sub_sq_pos hθ; refine ContinuousAt.continuousWithinAt ?_
      have hm : Continuous (fun θ' : PolychoricParam K_X K_Y ↦ θ' m) :=
        PiLp.continuous_apply 2 _ m
      have harg : ContinuousAt (fun θ' : PolychoricParam K_X K_Y ↦
          (θ' m - θ' .corr * θ' k) / Real.sqrt (1 - θ' .corr ^ 2)) θ := by
        fun_prop (disch := positivity)
      have hcoef : ContinuousAt (fun θ' : PolychoricParam K_X K_Y ↦
          θ' .corr / Real.sqrt (1 - θ' .corr ^ 2)) θ := by
        fun_prop (disch := positivity)
      exact ((hk.neg.mul (hpdf1.comp hk)).continuousAt.mul (hcdf1.continuousAt.comp harg)).sub
        ((hcoef.mul (hpdf1.comp hk).continuousAt).mul (hpdf1.continuousAt.comp harg))
  have hext_p : (∀ θ : PolychoricParam K_X K_Y, extendedThresh (rowThreshVec θ) p = ⊥) ∨
      (∀ θ : PolychoricParam K_X K_Y, extendedThresh (rowThreshVec θ) p = ⊤) ∨
      ∃ m, ∀ θ : PolychoricParam K_X K_Y, extendedThresh (rowThreshVec θ) p = (θ m : EReal) := by
    by_cases hp0 : p.val = 0
    · exact Or.inl fun _ ↦ by simp [show p = 0 from Fin.ext hp0]
    by_cases hpK : p.val < K_X
    · exact Or.inr (Or.inr ⟨.rowThresh ⟨p.val - 1, by omega⟩, fun θ ↦ by
        rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hp0) hpK, rowThreshVec_apply]⟩)
    · exact Or.inr (Or.inl fun _ ↦ by
        rw [show p = Fin.last K_X from Fin.ext (by simp [Fin.last]; omega),
          extendedThresh_last (K := K_X) (by omega)])
  have hext_q : (∀ θ : PolychoricParam K_X K_Y, extendedThresh (colThreshVec θ) q = ⊥) ∨
      (∀ θ : PolychoricParam K_X K_Y, extendedThresh (colThreshVec θ) q = ⊤) ∨
      ∃ m, ∀ θ : PolychoricParam K_X K_Y, extendedThresh (colThreshVec θ) q = (θ m : EReal) := by
    by_cases hq0 : q.val = 0
    · exact Or.inl fun _ ↦ by simp [show q = 0 from Fin.ext hq0]
    by_cases hqK : q.val < K_Y
    · exact Or.inr (Or.inr ⟨.colThresh ⟨q.val - 1, by omega⟩, fun θ ↦ by
        rw [extendedThresh_coe_of_pos_lt _ (Nat.pos_of_ne_zero hq0) hqK, colThreshVec_apply]⟩)
    · exact Or.inr (Or.inl fun _ ↦ by
        rw [show q = Fin.last K_Y from Fin.ext (by simp [Fin.last]; omega),
          extendedThresh_last (K := K_Y) (by omega)])
  cases i <;> cases j <;> simp only [polychoricCornerHessian_def, Matrix.of_apply]
  · rcases hext_p with hp | hp | ⟨m₁, hp⟩ <;> simp_rw [hp]
    · simp_rw [bivariateStdGaussianCorrDeriv2EReal_bot_left]; exact continuousOn_const
    · simp_rw [bivariateStdGaussianCorrDeriv2EReal_top_left]; exact continuousOn_const
    · rcases hext_q with hq | hq | ⟨m₂, hq⟩ <;> simp_rw [hq]
      · simp_rw [bivariateStdGaussianCorrDeriv2EReal_bot_right]; exact continuousOn_const
      · simp_rw [bivariateStdGaussianCorrDeriv2EReal_top_right]; exact continuousOn_const
      · simp only [bivariateStdGaussianCorrDeriv2EReal_coe_coe]
        intro θ hθ; have := one_sub_sq_pos hθ; refine ContinuousAt.continuousWithinAt ?_
        have hc : Continuous (fun θ' : PolychoricParam K_X K_Y ↦ θ' .corr) :=
          PiLp.continuous_apply 2 _ _
        have hm₁ : Continuous (fun θ' : PolychoricParam K_X K_Y ↦ θ' m₁) :=
          PiLp.continuous_apply 2 _ m₁
        have hm₂ : Continuous (fun θ' : PolychoricParam K_X K_Y ↦ θ' m₂) :=
          PiLp.continuous_apply 2 _ m₂
        have hp_at : ContinuousAt (fun θ' : PolychoricParam K_X K_Y ↦
            bivariateStdGaussianPDFReal (θ' .corr) (θ' m₁) (θ' m₂)) θ :=
          ContinuousAt.comp (f := fun θ' : PolychoricParam K_X K_Y ↦ (θ' .corr, θ' m₁, θ' m₂))
            (differentiableAt_bivariateStdGaussianPDFReal hθ).continuousAt
            (hc.prodMk (hm₁.prodMk hm₂)).continuousAt
        refine (hp_at.div ?_ (by positivity)).mul ?_
        · fun_prop
        · fun_prop
  · split_ifs <;> [exact htc_u _ (PiLp.continuous_apply 2 _ _); exact continuousOn_const]
  · split_ifs <;> [exact htc_v _ (PiLp.continuous_apply 2 _ _); exact continuousOn_const]
  · split_ifs <;> [exact htc_u _ (PiLp.continuous_apply 2 _ _); exact continuousOn_const]
  · split_ifs <;> [exact htd _ _ hext_q; exact continuousOn_const]
  · split_ifs <;> [exact hpdf _ _; exact continuousOn_const]
  · split_ifs <;> [exact htc_v _ (PiLp.continuous_apply 2 _ _); exact continuousOn_const]
  · split_ifs <;> [exact hpdf _ _; exact continuousOn_const]
  · split_ifs <;> [exact htd _ _ hext_p; exact continuousOn_const]

/-! ### 2. Closed-form gradient `polychoricProbGrad` and first-order calculus -/

/-- Closed-form gradient vector of `polychoricProb θ cell` with respect to `θ`. -/
noncomputable def polychoricProbGrad {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : PolychoricParam K_X K_Y :=
  let ρ := θ .corr
  let a := extendedThresh (rowThreshVec θ)
  let b := extendedThresh (colThreshVec θ)
  mkPolychoricParam
    (bivariateStdGaussianPDFEReal ρ (a cell.1.succ) (b cell.2.succ) -
      bivariateStdGaussianPDFEReal ρ (a cell.1.succ) (b cell.2.castSucc) -
      bivariateStdGaussianPDFEReal ρ (a cell.1.castSucc) (b cell.2.succ) +
      bivariateStdGaussianPDFEReal ρ (a cell.1.castSucc) (b cell.2.castSucc))
    (fun k ↦
      if k.val = cell.1.val then
        gaussianPDFReal 0 1 (θ (.rowThresh k)) *
          (condGaussianCdfEReal ρ (θ (.rowThresh k)) (b cell.2.succ) -
            condGaussianCdfEReal ρ (θ (.rowThresh k)) (b cell.2.castSucc))
      else if k.val + 1 = cell.1.val then
        -gaussianPDFReal 0 1 (θ (.rowThresh k)) *
          (condGaussianCdfEReal ρ (θ (.rowThresh k)) (b cell.2.succ) -
            condGaussianCdfEReal ρ (θ (.rowThresh k)) (b cell.2.castSucc))
      else 0)
    (fun l ↦
      if l.val = cell.2.val then
        gaussianPDFReal 0 1 (θ (.colThresh l)) *
          (condGaussianCdfEReal ρ (θ (.colThresh l)) (a cell.1.succ) -
            condGaussianCdfEReal ρ (θ (.colThresh l)) (a cell.1.castSucc))
      else if l.val + 1 = cell.2.val then
        -gaussianPDFReal 0 1 (θ (.colThresh l)) *
          (condGaussianCdfEReal ρ (θ (.colThresh l)) (a cell.1.succ) -
            condGaussianCdfEReal ρ (θ (.colThresh l)) (a cell.1.castSucc))
      else 0)

theorem polychoricProbGrad_def {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : polychoricProbGrad θ cell =
      mkPolychoricParam
        (bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.succ)
            (extendedThresh (colThreshVec θ) cell.2.succ) -
          bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.succ)
            (extendedThresh (colThreshVec θ) cell.2.castSucc) -
          bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.castSucc)
            (extendedThresh (colThreshVec θ) cell.2.succ) +
          bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.castSucc)
            (extendedThresh (colThreshVec θ) cell.2.castSucc))
        (fun k ↦ if k.val = cell.1.val then
          gaussianPDFReal 0 1 (θ (.rowThresh k)) *
            (condGaussianCdfEReal (θ .corr) (θ (.rowThresh k))
                (extendedThresh (colThreshVec θ) cell.2.succ) -
              condGaussianCdfEReal (θ .corr) (θ (.rowThresh k))
                (extendedThresh (colThreshVec θ) cell.2.castSucc))
        else if k.val + 1 = cell.1.val then
          -gaussianPDFReal 0 1 (θ (.rowThresh k)) *
            (condGaussianCdfEReal (θ .corr) (θ (.rowThresh k))
                (extendedThresh (colThreshVec θ) cell.2.succ) -
              condGaussianCdfEReal (θ .corr) (θ (.rowThresh k))
                (extendedThresh (colThreshVec θ) cell.2.castSucc))
        else 0)
        (fun l ↦ if l.val = cell.2.val then
          gaussianPDFReal 0 1 (θ (.colThresh l)) *
            (condGaussianCdfEReal (θ .corr) (θ (.colThresh l))
                (extendedThresh (rowThreshVec θ) cell.1.succ) -
              condGaussianCdfEReal (θ .corr) (θ (.colThresh l))
                (extendedThresh (rowThreshVec θ) cell.1.castSucc))
        else if l.val + 1 = cell.2.val then
          -gaussianPDFReal 0 1 (θ (.colThresh l)) *
            (condGaussianCdfEReal (θ .corr) (θ (.colThresh l))
                (extendedThresh (rowThreshVec θ) cell.1.succ) -
              condGaussianCdfEReal (θ .corr) (θ (.colThresh l))
                (extendedThresh (rowThreshVec θ) cell.1.castSucc))
        else 0) := by rfl

@[simp] theorem polychoricProbGrad_corr {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : polychoricProbGrad θ cell .corr =
      bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.succ)
          (extendedThresh (colThreshVec θ) cell.2.succ) -
        bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.succ)
          (extendedThresh (colThreshVec θ) cell.2.castSucc) -
        bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          (extendedThresh (colThreshVec θ) cell.2.succ) +
        bivariateStdGaussianPDFEReal (θ .corr) (extendedThresh (rowThreshVec θ) cell.1.castSucc)
          (extendedThresh (colThreshVec θ) cell.2.castSucc) := by
  rw [polychoricProbGrad_def, mkPolychoricParam_corr]

@[simp] theorem polychoricProbGrad_rowThresh {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) (k : Fin (K_X - 1)) :
    polychoricProbGrad θ cell (.rowThresh k) =
      if k.val = cell.1.val then
        gaussianPDFReal 0 1 (θ (.rowThresh k)) *
          (condGaussianCdfEReal (θ .corr) (θ (.rowThresh k))
              (extendedThresh (colThreshVec θ) cell.2.succ) -
            condGaussianCdfEReal (θ .corr) (θ (.rowThresh k))
              (extendedThresh (colThreshVec θ) cell.2.castSucc))
      else if k.val + 1 = cell.1.val then
        -gaussianPDFReal 0 1 (θ (.rowThresh k)) *
          (condGaussianCdfEReal (θ .corr) (θ (.rowThresh k))
              (extendedThresh (colThreshVec θ) cell.2.succ) -
            condGaussianCdfEReal (θ .corr) (θ (.rowThresh k))
              (extendedThresh (colThreshVec θ) cell.2.castSucc))
      else 0 := by
  rw [polychoricProbGrad_def, mkPolychoricParam_rowThresh]

@[simp] theorem polychoricProbGrad_colThresh {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) (l : Fin (K_Y - 1)) :
    polychoricProbGrad θ cell (.colThresh l) =
      if l.val = cell.2.val then
        gaussianPDFReal 0 1 (θ (.colThresh l)) *
          (condGaussianCdfEReal (θ .corr) (θ (.colThresh l))
              (extendedThresh (rowThreshVec θ) cell.1.succ) -
            condGaussianCdfEReal (θ .corr) (θ (.colThresh l))
              (extendedThresh (rowThreshVec θ) cell.1.castSucc))
      else if l.val + 1 = cell.2.val then
        -gaussianPDFReal 0 1 (θ (.colThresh l)) *
          (condGaussianCdfEReal (θ .corr) (θ (.colThresh l))
              (extendedThresh (rowThreshVec θ) cell.1.succ) -
            condGaussianCdfEReal (θ .corr) (θ (.colThresh l))
              (extendedThresh (rowThreshVec θ) cell.1.castSucc))
      else 0 := by
  rw [polychoricProbGrad_def, mkPolychoricParam_colThresh]

/-- Four-corner alternating-sum decomposition of `polychoricProbGrad θ cell` in terms of
`polychoricCornerGrad`. -/
theorem polychoricProbGrad_eq_corner_sum {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (cell : Fin K_X × Fin K_Y) : polychoricProbGrad θ cell =
      polychoricCornerGrad cell.1.succ cell.2.succ θ -
        polychoricCornerGrad cell.1.succ cell.2.castSucc θ -
        polychoricCornerGrad cell.1.castSucc cell.2.succ θ +
        polychoricCornerGrad cell.1.castSucc cell.2.castSucc θ := by
  ext idx; cases idx with
  | corr => simp
  | rowThresh k =>
      simp only [PiLp.add_apply, PiLp.sub_apply, polychoricProbGrad_rowThresh,
        polychoricCornerGrad_rowThresh, Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : k.val = cell.1.val
      · simp [h1]; ring
      · by_cases h2 : k.val + 1 = cell.1.val
        · simp [h1, h2]; ring
        · simp [h1, h2]
  | colThresh l =>
      simp only [PiLp.add_apply, PiLp.sub_apply, polychoricProbGrad_colThresh,
        polychoricCornerGrad_colThresh, Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : l.val = cell.2.val
      · simp [h1]; ring
      · by_cases h2 : l.val + 1 = cell.2.val
        · simp [h1, h2]; ring
        · simp [h1, h2]

/-- Every cell probability `θ ↦ polychoricProb θ cell` is $C^2$ on `{θ | θ .corr ∈ (-1, 1)}`. -/
theorem contDiffOn_polychoricProb {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    ContDiffOn ℝ 2 (fun θ : PolychoricParam K_X K_Y ↦ polychoricProb θ cell)
      {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} := by
  simp_rw [polychoricProb_def]
  exact (((contDiffOn_bivariateStdGaussianCdfEReal_corner _ _).sub
    (contDiffOn_bivariateStdGaussianCdfEReal_corner _ _)).sub
    (contDiffOn_bivariateStdGaussianCdfEReal_corner _ _)).add
    (contDiffOn_bivariateStdGaussianCdfEReal_corner _ _)

/-- Every cell probability `θ ↦ polychoricProb θ cell` is $C^2$ on `polychoricParamSet K_X K_Y`. -/
theorem contDiffOn_polychoricProb_polychoricParamSet {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    ContDiffOn ℝ 2 (fun θ : PolychoricParam K_X K_Y ↦ polychoricProb θ cell)
      (polychoricParamSet K_X K_Y) :=
  (contDiffOn_polychoricProb cell).mono fun _ h ↦ (mem_polychoricParamSet_iff.mp h).1

/-- Fréchet derivative of `θ' ↦ polychoricProb θ' cell` at any `θ` with `θ .corr ∈ (-1, 1)`. -/
theorem hasFDerivAt_polychoricProb {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1) (cell : Fin K_X × Fin K_Y) :
    HasFDerivAt (fun θ' ↦ polychoricProb θ' cell)
      (innerSL ℝ (polychoricProbGrad θ cell)) θ := by
  simp_rw [polychoricProb_def, polychoricProbGrad_eq_corner_sum, map_add, map_sub]
  exact (((hasFDerivAt_bivariateStdGaussianCdfEReal_corner _ _ hρ).sub
    (hasFDerivAt_bivariateStdGaussianCdfEReal_corner _ _ hρ)).sub
    (hasFDerivAt_bivariateStdGaussianCdfEReal_corner _ _ hρ)).add
    (hasFDerivAt_bivariateStdGaussianCdfEReal_corner _ _ hρ)

/-- Directional derivative of `polychoricProb` along `v` at any `θ` with `θ .corr ∈ (-1, 1)`. -/
theorem hasDerivAt_polychoricProb_line {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1) (cell : Fin K_X × Fin K_Y) (v : PolychoricParam K_X K_Y) :
    HasDerivAt (fun t : ℝ ↦ polychoricProb (θ + t • v) cell)
      ⟪polychoricProbGrad θ cell, v⟫ 0 :=
  (hasDerivAt_line_of_hasFDerivAt (hasFDerivAt_polychoricProb hρ cell)).congr_deriv
    (by simp [innerSL_apply_apply])

/-- Coordinate partial derivative of `polychoricProb` along `idx` at any `θ` with
`θ .corr ∈ (-1, 1)`. -/
theorem hasDerivAt_polychoricProb_coord {K_X K_Y : ℕ} {θ : PolychoricParam K_X K_Y}
    (hρ : θ .corr ∈ Ioo (-1 : ℝ) 1) (cell : Fin K_X × Fin K_Y)
    (idx : PolychoricParamIdx K_X K_Y) :
    HasDerivAt (fun t : ℝ ↦ polychoricProb (θ + t • EuclideanSpace.single idx (1 : ℝ)) cell)
      (polychoricProbGrad θ cell idx) 0 :=
  (hasDerivAt_polychoricProb_line hρ cell (EuclideanSpace.single idx (1 : ℝ))).congr_deriv
    (by simp [EuclideanSpace.inner_single_right])

/-- `θ ↦ polychoricProbGrad θ cell` is continuous on `{θ | θ .corr ∈ (-1, 1)}`. -/
theorem continuousOn_polychoricProbGrad {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    ContinuousOn (fun θ : PolychoricParam K_X K_Y ↦ polychoricProbGrad θ cell)
      {θ | θ .corr ∈ Ioo (-1 : ℝ) 1} :=
  fun _ hθ ↦ (hasFDerivAt_polychoricCornerGrad cell.1.succ cell.2.succ hθ |>.sub
    (hasFDerivAt_polychoricCornerGrad cell.1.succ cell.2.castSucc hθ) |>.sub
    (hasFDerivAt_polychoricCornerGrad cell.1.castSucc cell.2.succ hθ) |>.add
    (hasFDerivAt_polychoricCornerGrad cell.1.castSucc cell.2.castSucc hθ) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ' ↦ polychoricProbGrad_eq_corner_sum θ' cell)).continuousAt
        |>.continuousWithinAt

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

/-- The cell-probability gradients `polychoricProbGrad θ cell` sum to zero across all cells. -/
@[simp] theorem sum_polychoricProbGrad {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (θ : PolychoricParam K_X K_Y) :
    ∑ cell : Fin K_X × Fin K_Y, polychoricProbGrad θ cell = 0 := by
  simp_rw [polychoricProbGrad_eq_corner_sum]
  rw [sum_rect_ab (fun p q ↦ polychoricCornerGrad p q θ),
    polychoricCornerGrad_last_last (NeZero.pos K_X) (NeZero.pos K_Y),
    polychoricCornerGrad_zero_right, polychoricCornerGrad_zero_left,
    polychoricCornerGrad_zero_left]; abel

end Papers.arxiv_2407_18835
