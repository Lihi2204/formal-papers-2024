module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Sérgio
   Pequito, "Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent
   Networks", arXiv:2410.20345 (v1), https://arxiv.org/abs/2410.20345. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2410_20345.ProblemAndGraphs
public import Papers.arxiv_2410_20345.Quantization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Distributed Support Vector Machine Application and Smooth Hinge-Loss Analysis

This module formalizes the distributed support vector machine (SVM) application in Lean with
standard axioms, covering the $C^2$ convex smooth hinge-loss surrogate $L(z, \mu)$, uniform
$\mu^{-1} \log 2$ approximation to the non-differentiable hinge loss $\max\{z, 0\}$, exact
first- and second-order Hessian characterizations verifying aggregate positive definiteness and
uniform upper bounds, a concrete $3$-agent $2$-dimensional benchmark witness on `directedCycle3`,
and the logarithmic versus uniform quantizer error comparison at $\rho = 1/8$.

## Main declarations

- **Smooth hinge-loss surrogate and convexity**:
  `Papers.«arxiv-2410.20345».smoothHingeLoss`,
  `Papers.«arxiv-2410.20345».logisticSigmoid`,
  `Papers.«arxiv-2410.20345».smoothHingeSecondDeriv`,
  `Papers.«arxiv-2410.20345».hingeLoss`,
  `Papers.«arxiv-2410.20345».smoothHingeLoss_pos`,
  `Papers.«arxiv-2410.20345».hasDerivAt_smoothHingeLoss`,
  `Papers.«arxiv-2410.20345».logisticSigmoid_pos`,
  `Papers.«arxiv-2410.20345».logisticSigmoid_lt_one`,
  `Papers.«arxiv-2410.20345».hasDerivAt_logisticSigmoid_comp`,
  `Papers.«arxiv-2410.20345».smoothHingeSecondDeriv_pos`,
  `Papers.«arxiv-2410.20345».smoothHingeSecondDeriv_le`,
  `Papers.«arxiv-2410.20345».contDiff_smoothHingeLoss`,
  `Papers.«arxiv-2410.20345».convexOn_smoothHingeLoss`,
  `Papers.«arxiv-2410.20345».strictConvexOn_smoothHingeLoss`.
- **Uniform approximation to hinge loss**:
  `Papers.«arxiv-2410.20345».hingeLoss_le_smoothHingeLoss`,
  `Papers.«arxiv-2410.20345».smoothHingeLoss_le_hingeLoss_add`,
  `Papers.«arxiv-2410.20345».abs_smoothHingeLoss_sub_hingeLoss_le`,
  `Papers.«arxiv-2410.20345».tendsto_smoothHingeLoss_atTop`.
- **Centralized and distributed SVM objectives and Hessian conditions**:
  `Papers.«arxiv-2410.20345».svmWeight`,
  `Papers.«arxiv-2410.20345».svmBias`,
  `Papers.«arxiv-2410.20345».mkSVMParam`,
  `Papers.«arxiv-2410.20345».SVMPoint`,
  `Papers.«arxiv-2410.20345».svmMargin`,
  `Papers.«arxiv-2410.20345».distributedSVMLocalObj`,
  `Papers.«arxiv-2410.20345».centralizedSVMHingeObj`,
  `Papers.«arxiv-2410.20345».distributedSVM_consensus_approx`,
  `Papers.«arxiv-2410.20345».distributedSVMLocalObj_contDiff`,
  `Papers.«arxiv-2410.20345».distributedSVM_isSmoothCost`,
  `Papers.«arxiv-2410.20345».dotProduct_hessianMatrix_distributedSVMLocalObj_mulVec`,
  `Papers.«arxiv-2410.20345».distributedSVM_hasAggregatePosDefHessian`,
  `Papers.«arxiv-2410.20345».distributedSVM_hasUniformHessianUpperBound`.
- **Benchmark witness and quantizer comparison**:
  `Papers.«arxiv-2410.20345».svmBenchPtPos1`,
  `Papers.«arxiv-2410.20345».svmBenchPtPos2`,
  `Papers.«arxiv-2410.20345».svmBenchPtNeg1`,
  `Papers.«arxiv-2410.20345».svmBenchPtNeg2`,
  `Papers.«arxiv-2410.20345».svmBenchData`,
  `Papers.«arxiv-2410.20345».svmBenchObj`,
  `Papers.«arxiv-2410.20345».section_iv_svm_witness`,
  `Papers.«arxiv-2410.20345».svm_quantizer_comparison_at_eighth`.

## Source correspondence

Corresponds to `quant_revis3_revised_short2.tex`, Section IV
(`\label{sec_sim}`: centralized hinge-loss SVM `\eqref{eq_svm_cent}`, smooth surrogate
$L(z, \mu) = \frac{1}{\mu}\log(1 + \exp(\mu z))$, distributed consensus SVM `\eqref{eq_svm_dist}`,
simulation parameters $C = 40$, $\mu = 2$, $\rho = 1/4$ with zero consensus bias $\nu_i = 0$,
and uniform versus logarithmic quantization comparison at $\rho = 1/8$ for
$q_u(z) = \rho [z / \rho]$).
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2410_20345

/-! ### Twice-Differentiable Smooth Hinge-Loss Surrogate -/

section SmoothHinge

/-- Smooth logistic-log surrogate $L(z, \mu) = \frac{1}{\mu} \log(1 + \exp(\mu z))$ approximating
the hinge loss $\max\{z, 0\}$ for $\mu > 0$. -/
noncomputable def smoothHingeLoss (μ z : ℝ) : ℝ :=
  Real.log (1 + Real.exp (μ * z)) / μ

theorem smoothHingeLoss_def (μ z : ℝ) :
    smoothHingeLoss μ z = Real.log (1 + Real.exp (μ * z)) / μ :=
  rfl

/-- Logistic sigmoid function $\sigma(u) = \frac{\exp(u)}{1 + \exp(u)}$. -/
noncomputable def logisticSigmoid (u : ℝ) : ℝ :=
  Real.exp u / (1 + Real.exp u)

theorem logisticSigmoid_def (u : ℝ) :
    logisticSigmoid u = Real.exp u / (1 + Real.exp u) :=
  rfl

/-- Second derivative $L''(z, \mu) = \frac{\mu \exp(\mu z)}{(1 + \exp(\mu z))^2}$ of the smooth
hinge-loss surrogate with respect to $z$. -/
noncomputable def smoothHingeSecondDeriv (μ z : ℝ) : ℝ :=
  μ * Real.exp (μ * z) / (1 + Real.exp (μ * z)) ^ 2

theorem smoothHingeSecondDeriv_def (μ z : ℝ) :
    smoothHingeSecondDeriv μ z = μ * Real.exp (μ * z) / (1 + Real.exp (μ * z)) ^ 2 :=
  rfl

/-- Classical hinge loss $\max\{z, 0\}$. -/
def hingeLoss (z : ℝ) : ℝ :=
  max z 0

theorem hingeLoss_def (z : ℝ) : hingeLoss z = max z 0 :=
  rfl

/-- The smooth hinge-loss surrogate is strictly positive everywhere when `0 < μ`. -/
theorem smoothHingeLoss_pos {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    0 < smoothHingeLoss μ z := by
  rw [smoothHingeLoss_def]
  have h1 : 1 < 1 + Real.exp (μ * z) := lt_add_of_pos_right 1 (Real.exp_pos (μ * z))
  exact div_pos (Real.log_pos h1) hμ

/-- The logistic sigmoid is strictly positive everywhere on `ℝ`. -/
theorem logisticSigmoid_pos (u : ℝ) : 0 < logisticSigmoid u := by
  rw [logisticSigmoid_def]
  positivity

/-- The logistic sigmoid is strictly less than `1` everywhere on `ℝ`. -/
theorem logisticSigmoid_lt_one (u : ℝ) : logisticSigmoid u < 1 := by
  rw [logisticSigmoid_def]
  exact (div_lt_one (by positivity)).mpr (lt_one_add (Real.exp u))

/-- First derivative of `smoothHingeLoss μ` with respect to `z`:
$\frac{d}{dz} L(z, \mu) = \sigma(\mu z)$. -/
theorem hasDerivAt_smoothHingeLoss {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    HasDerivAt (smoothHingeLoss μ) (logisticSigmoid (μ * z)) z := by
  have hlin : HasDerivAt (fun t : ℝ => μ * t) (μ * 1) z :=
    (hasDerivAt_id z).const_mul μ
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (μ * t)) (Real.exp (μ * z) * (μ * 1)) z :=
    hlin.exp
  have hadd : HasDerivAt (fun t : ℝ => 1 + Real.exp (μ * t)) (Real.exp (μ * z) * (μ * 1)) z :=
    hexp.const_add 1
  have hne : 1 + Real.exp (μ * z) ≠ 0 := by positivity
  have hlog :
      HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp (μ * t)))
        ((Real.exp (μ * z) * (μ * 1)) / (1 + Real.exp (μ * z))) z :=
    hadd.log hne
  have hdiv :
      HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp (μ * t)) / μ)
        (((Real.exp (μ * z) * (μ * 1)) / (1 + Real.exp (μ * z))) / μ) z :=
    hlog.div_const μ
  have heq :
      ((Real.exp (μ * z) * (μ * 1)) / (1 + Real.exp (μ * z))) / μ =
        logisticSigmoid (μ * z) := by
    rw [logisticSigmoid_def]
    field_simp [hμ.ne']
  rw [heq] at hdiv
  exact hdiv

private theorem hasDerivAt_logisticSigmoid (u : ℝ) :
    HasDerivAt logisticSigmoid (Real.exp u / (1 + Real.exp u) ^ 2) u := by
  have hexp : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
  have hden : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp u) u := hexp.const_add 1
  have hne : 1 + Real.exp u ≠ 0 := by positivity
  have hdiv := hexp.div hden hne
  have heq :
      (Real.exp u * (1 + Real.exp u) - Real.exp u * Real.exp u) / (1 + Real.exp u) ^ 2 =
        Real.exp u / (1 + Real.exp u) ^ 2 := by
    ring
  rw [heq] at hdiv
  exact hdiv

/-- Second derivative of `smoothHingeLoss μ` for any `μ : ℝ`:
$\frac{d}{dz} \sigma(\mu z) = \frac{\mu \exp(\mu z)}{(1 + \exp(\mu z))^2}$. -/
theorem hasDerivAt_logisticSigmoid_comp (μ z : ℝ) :
    HasDerivAt (fun t : ℝ => logisticSigmoid (μ * t)) (smoothHingeSecondDeriv μ z) z := by
  have hlin : HasDerivAt (fun t : ℝ => μ * t) (μ * 1) z :=
    (hasDerivAt_id z).const_mul μ
  have hcomp := (hasDerivAt_logisticSigmoid (μ * z)).comp z hlin
  have heq :
      (Real.exp (μ * z) / (1 + Real.exp (μ * z)) ^ 2) * (μ * 1) =
        smoothHingeSecondDeriv μ z := by
    rw [smoothHingeSecondDeriv_def]
    ring
  rw [heq] at hcomp
  exact hcomp

/-- The second derivative of `smoothHingeLoss μ` is strictly positive everywhere for `0 < μ`. -/
theorem smoothHingeSecondDeriv_pos {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    0 < smoothHingeSecondDeriv μ z := by
  rw [smoothHingeSecondDeriv_def]
  positivity

/-- Uniform upper bound $L''(z, \mu) \le \mu / 4$ on the curvature of the smooth hinge-loss
surrogate. -/
theorem smoothHingeSecondDeriv_le {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    smoothHingeSecondDeriv μ z ≤ μ / 4 := by
  rw [smoothHingeSecondDeriv_def]
  set e : ℝ := Real.exp (μ * z)
  have hden : 0 < (1 + e) ^ 2 := by positivity
  have hquad : 4 * e ≤ (1 + e) ^ 2 := by
    nlinarith [sq_nonneg (1 - e)]
  have hfrac : e / (1 + e) ^ 2 ≤ 1 / 4 :=
    (div_le_div_iff₀ hden (by norm_num)).mpr (by linarith)
  calc
    μ * e / (1 + e) ^ 2 = μ * (e / (1 + e) ^ 2) := by ring
    _ ≤ μ * (1 / 4) := mul_le_mul_of_nonneg_left hfrac hμ.le
    _ = μ / 4 := by ring

/-- `smoothHingeLoss μ` is $C^2$-smooth on `ℝ` for every `μ : ℝ`. -/
theorem contDiff_smoothHingeLoss (μ : ℝ) :
    ContDiff ℝ 2 (smoothHingeLoss μ) := by
  have hlin : ContDiff ℝ 2 (fun z : ℝ => μ * z) := contDiff_const.mul contDiff_id
  have hexp : ContDiff ℝ 2 (fun z : ℝ => Real.exp (μ * z)) := hlin.exp
  have hadd : ContDiff ℝ 2 (fun z : ℝ => 1 + Real.exp (μ * z)) := contDiff_const.add hexp
  have hlog : ContDiff ℝ 2 (fun z : ℝ => Real.log (1 + Real.exp (μ * z))) :=
    hadd.log fun z => by positivity
  exact hlog.div_const μ

/-- `smoothHingeLoss μ` is convex on `ℝ` for every `0 < μ`. -/
theorem convexOn_smoothHingeLoss {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (smoothHingeLoss μ) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    ((contDiff_smoothHingeLoss μ).continuous.continuousOn)
    (fun z _ => (hasDerivAt_smoothHingeLoss hμ z).hasDerivWithinAt)
    (fun z _ => (hasDerivAt_logisticSigmoid_comp μ z).hasDerivWithinAt)
    (fun z _ => (smoothHingeSecondDeriv_pos hμ z).le)

/-- `smoothHingeLoss μ` is strictly convex on `ℝ` for every `0 < μ`. -/
theorem strictConvexOn_smoothHingeLoss {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ Set.univ (smoothHingeLoss μ) := by
  have hmono : StrictMono (fun z : ℝ => logisticSigmoid (μ * z)) :=
    strictMono_of_deriv_pos fun z => by
      rw [(hasDerivAt_logisticSigmoid_comp μ z).deriv]
      exact smoothHingeSecondDeriv_pos hμ z
  have hderiv : deriv (smoothHingeLoss μ) = fun z => logisticSigmoid (μ * z) :=
    funext fun z => (hasDerivAt_smoothHingeLoss hμ z).deriv
  exact (hderiv ▸ hmono).strictConvexOn_univ_of_deriv (contDiff_smoothHingeLoss μ).continuous

end SmoothHinge

/-! ### Uniform Approximation to Hinge Loss -/

section HingeApprox

/-- Lower bound $\max\{z, 0\} \le L(z, \mu)$ for all $z \in \mathbb{R}$ and $\mu > 0$. -/
theorem hingeLoss_le_smoothHingeLoss {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    hingeLoss z ≤ smoothHingeLoss μ z := by
  rw [hingeLoss_def]
  refine max_le ?_ (smoothHingeLoss_pos hμ z).le
  rw [smoothHingeLoss_def, le_div_iff₀ hμ]
  have hlt : Real.exp (μ * z) < 1 + Real.exp (μ * z) := lt_one_add (Real.exp (μ * z))
  have hlog := Real.log_lt_log (Real.exp_pos (μ * z)) hlt
  rw [Real.log_exp] at hlog
  linarith

/-- Upper bound $L(z, \mu) \le \max\{z, 0\} + \frac{\log 2}{\mu}$ for all $z \in \mathbb{R}$ and
$\mu > 0$. -/
theorem smoothHingeLoss_le_hingeLoss_add {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    smoothHingeLoss μ z ≤ hingeLoss z + Real.log 2 / μ := by
  rw [smoothHingeLoss_def, hingeLoss_def]
  have hz_le : μ * z ≤ μ * max z 0 :=
    mul_le_mul_of_nonneg_left (le_max_left z 0) hμ.le
  have h0_le : (0 : ℝ) ≤ μ * max z 0 :=
    mul_nonneg hμ.le (le_max_right z 0)
  have hexp1 : 1 ≤ Real.exp (μ * max z 0) := Real.one_le_exp h0_le
  have hexp2 : Real.exp (μ * z) ≤ Real.exp (μ * max z 0) := Real.exp_le_exp.mpr hz_le
  have hsum : 1 + Real.exp (μ * z) ≤ 2 * Real.exp (μ * max z 0) := by linarith
  have hlog := Real.log_le_log (by positivity) hsum
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiv : Real.log (1 + Real.exp (μ * z)) / μ ≤ (Real.log 2 + μ * max z 0) / μ :=
    div_le_div_of_nonneg_right hlog hμ.le
  have hsplit : (Real.log 2 + μ * max z 0) / μ = max z 0 + Real.log 2 / μ := by
    field_simp [hμ.ne']
    ring
  linarith

/-- Uniform approximation error $|L(z, \mu) - \max\{z, 0\}| \le \frac{\log 2}{\mu}$ across all
$z \in \mathbb{R}$. -/
theorem abs_smoothHingeLoss_sub_hingeLoss_le {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    |smoothHingeLoss μ z - hingeLoss z| ≤ Real.log 2 / μ := by
  have hlo := hingeLoss_le_smoothHingeLoss hμ z
  have hhi := smoothHingeLoss_le_hingeLoss_add hμ z
  have hnonneg : 0 ≤ Real.log 2 / μ := div_nonneg (Real.log_nonneg one_le_two) hμ.le
  rw [abs_le]
  constructor <;> linarith

/-- Pointwise convergence $\lim_{\mu \to \infty} L(z, \mu) = \max\{z, 0\}$ for every
$z \in \mathbb{R}$. -/
theorem tendsto_smoothHingeLoss_atTop (z : ℝ) :
    Filter.Tendsto (fun μ => smoothHingeLoss μ z) Filter.atTop (𝓝 (hingeLoss z)) := by
  have h_upper :
      Filter.Tendsto (fun μ : ℝ => hingeLoss z + Real.log 2 / μ) Filter.atTop
        (𝓝 (hingeLoss z + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  rw [add_zero] at h_upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
    exact hingeLoss_le_smoothHingeLoss hμ z
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
    exact smoothHingeLoss_le_hingeLoss_add hμ z

end HingeApprox

/-! ### Centralized and Distributed SVM Objectives -/

section SVMObjectives

/-- Normal weight vector $\boldsymbol{\omega} \in \mathbb{R}^d$ extracted from the first $d$
coordinates of $z = (\boldsymbol{\omega}, \nu) \in \mathbb{R}^{d+1}$. -/
noncomputable def svmWeight {d : ℕ} (z : AgentVec (d + 1)) : AgentVec d :=
  WithLp.toLp 2 (fun k : Fin d => z.ofLp k.castSucc)

theorem svmWeight_def {d : ℕ} (z : AgentVec (d + 1)) :
    svmWeight z = WithLp.toLp 2 (fun k : Fin d => z.ofLp k.castSucc) :=
  rfl

/-- Bias scalar $\nu \in \mathbb{R}$ extracted from the last coordinate of
$z = (\boldsymbol{\omega}, \nu) \in \mathbb{R}^{d+1}$. -/
def svmBias {d : ℕ} (z : AgentVec (d + 1)) : ℝ :=
  z.ofLp (Fin.last d)

theorem svmBias_def {d : ℕ} (z : AgentVec (d + 1)) :
    svmBias z = z.ofLp (Fin.last d) :=
  rfl

/-- Assemble an SVM classifier parameter vector $z = (\boldsymbol{\omega}, \nu) \in
\mathbb{R}^{d+1}$ from weight vector $\boldsymbol{\omega} \in \mathbb{R}^d$ and bias
$\nu \in \mathbb{R}$. -/
noncomputable def mkSVMParam {d : ℕ} (ω : AgentVec d) (ν : ℝ) : AgentVec (d + 1) :=
  WithLp.toLp 2 (Fin.snoc ω.ofLp ν)

theorem mkSVMParam_def {d : ℕ} (ω : AgentVec d) (ν : ℝ) :
    mkSVMParam ω ν = WithLp.toLp 2 (Fin.snoc ω.ofLp ν) :=
  rfl

@[simp]
theorem svmWeight_mkSVMParam {d : ℕ} (ω : AgentVec d) (ν : ℝ) :
    svmWeight (mkSVMParam ω ν) = ω := by
  ext k
  simp [svmWeight_def, mkSVMParam_def]

@[simp]
theorem svmBias_mkSVMParam {d : ℕ} (ω : AgentVec d) (ν : ℝ) :
    svmBias (mkSVMParam ω ν) = ν := by
  simp [svmBias_def, mkSVMParam_def]

@[simp]
theorem mkSVMParam_svmWeight_svmBias {d : ℕ} (z : AgentVec (d + 1)) :
    mkSVMParam (svmWeight z) (svmBias z) = z := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [mkSVMParam_def, svmBias_def]
  · intro k
    simp [mkSVMParam_def, svmWeight_def]

@[simp]
theorem norm_sq_eq_norm_svmWeight_sq_add_svmBias_sq {d : ℕ} (z : AgentVec (d + 1)) :
    ‖z‖ ^ 2 = ‖svmWeight z‖ ^ 2 + (svmBias z) ^ 2 := by
  have h1 : ‖z‖ ^ 2 = ∑ j : Fin (d + 1), z.ofLp j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have h2 : ‖svmWeight z‖ ^ 2 = ∑ k : Fin d, z.ofLp k.castSucc ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rw [h1, h2, Fin.sum_univ_castSucc, svmBias_def]

@[simp]
theorem svmWeight_zero {d : ℕ} : svmWeight (0 : AgentVec (d + 1)) = 0 := by
  ext k
  rfl

@[simp]
theorem svmBias_zero {d : ℕ} : svmBias (0 : AgentVec (d + 1)) = 0 :=
  rfl

/-- A labeled binary classification training point $(\boldsymbol{\chi}, l) \in \mathbb{R}^d \times
\{-1, 1\}$. -/
@[ext]
structure SVMPoint (d : ℕ) where
  /-- Feature vector $\boldsymbol{\chi} \in \mathbb{R}^d$. -/
  features : AgentVec d
  /-- Binary class label $l \in \{-1, 1\}$. -/
  label : ℝ
  /-- Unit-square label condition $l^2 = 1$. -/
  label_sq : label ^ 2 = 1

/-- Signed SVM classification margin residual $1 - l (\boldsymbol{\omega}^\top \boldsymbol{\chi} -
\nu)$ at parameter vector $z = (\boldsymbol{\omega}, \nu)$. -/
noncomputable def svmMargin {d : ℕ} (pt : SVMPoint d) (z : AgentVec (d + 1)) : ℝ :=
  1 - pt.label * (inner ℝ (svmWeight z) pt.features - svmBias z)

theorem svmMargin_def {d : ℕ} (pt : SVMPoint d) (z : AgentVec (d + 1)) :
    svmMargin pt z = 1 - pt.label * (inner ℝ (svmWeight z) pt.features - svmBias z) :=
  rfl

/-- Local smooth SVM objective $f_i(z_i) = \|\boldsymbol{\omega}_i\|_2^2 + C \sum_{j=1}^{N_i}
L(1 - l_j (\boldsymbol{\omega}_i^\top \boldsymbol{\chi}_j^i - \nu_i), \mu)$ at a network node. -/
noncomputable def distributedSVMLocalObj {d : ℕ} (C μ : ℝ) (pts : List (SVMPoint d))
    (z : AgentVec (d + 1)) : ℝ :=
  ‖svmWeight z‖ ^ 2 + C * (pts.map fun pt => smoothHingeLoss μ (svmMargin pt z)).sum

theorem distributedSVMLocalObj_def {d : ℕ} (C μ : ℝ) (pts : List (SVMPoint d))
    (z : AgentVec (d + 1)) :
    distributedSVMLocalObj C μ pts z =
      ‖svmWeight z‖ ^ 2 + C * (pts.map fun pt => smoothHingeLoss μ (svmMargin pt z)).sum :=
  rfl

/-- Centralized hinge-loss SVM objective
$\|\boldsymbol{\omega}\|_2^2 + C \sum_{j=1}^N \max\{1 - l_j (\boldsymbol{\omega}^\top
\boldsymbol{\chi}_j - \nu), 0\}$ with exponent $p = 1$. -/
noncomputable def centralizedSVMHingeObj {d : ℕ} (C : ℝ) (pts : List (SVMPoint d))
    (z : AgentVec (d + 1)) : ℝ :=
  ‖svmWeight z‖ ^ 2 + C * (pts.map fun pt => hingeLoss (svmMargin pt z)).sum

theorem centralizedSVMHingeObj_def {d : ℕ} (C : ℝ) (pts : List (SVMPoint d))
    (z : AgentVec (d + 1)) :
    centralizedSVMHingeObj C pts z =
      ‖svmWeight z‖ ^ 2 + C * (pts.map fun pt => hingeLoss (svmMargin pt z)).sum :=
  rfl

private lemma abs_sum_smoothHingeLoss_sub_hingeLoss {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (pts : List (SVMPoint d)) (z : AgentVec (d + 1)) :
    |(pts.map fun pt => smoothHingeLoss μ (svmMargin pt z)).sum -
        (pts.map fun pt => hingeLoss (svmMargin pt z)).sum| ≤
      (pts.length : ℝ) * (Real.log 2 / μ) := by
  induction pts with
  | nil => simp
  | cons pt rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have hhead := abs_smoothHingeLoss_sub_hingeLoss_le hμ (svmMargin pt z)
    have hsplit :
        (smoothHingeLoss μ (svmMargin pt z) +
            (rest.map fun p => smoothHingeLoss μ (svmMargin p z)).sum) -
          (hingeLoss (svmMargin pt z) +
            (rest.map fun p => hingeLoss (svmMargin p z)).sum) =
          (smoothHingeLoss μ (svmMargin pt z) - hingeLoss (svmMargin pt z)) +
            ((rest.map fun p => smoothHingeLoss μ (svmMargin p z)).sum -
              (rest.map fun p => hingeLoss (svmMargin p z)).sum) := by
      ring
    rw [hsplit]
    calc
      |(smoothHingeLoss μ (svmMargin pt z) - hingeLoss (svmMargin pt z)) +
          ((rest.map fun p => smoothHingeLoss μ (svmMargin p z)).sum -
            (rest.map fun p => hingeLoss (svmMargin p z)).sum)|
          ≤ |smoothHingeLoss μ (svmMargin pt z) - hingeLoss (svmMargin pt z)| +
              |(rest.map fun p => smoothHingeLoss μ (svmMargin p z)).sum -
                (rest.map fun p => hingeLoss (svmMargin p z)).sum| := abs_add_le _ _
      _ ≤ Real.log 2 / μ + (rest.length : ℝ) * (Real.log 2 / μ) := add_le_add hhead ih
      _ = ((rest.length : ℝ) + 1) * (Real.log 2 / μ) := by ring

/-- At any consensus state `consensusVec z`, the distributed smooth SVM objective approximates the
multi-agent hinge-loss SVM objective within $C \left(\sum_{i=1}^n N_i\right) \frac{\log 2}{\mu}$. -/
theorem distributedSVM_consensus_approx {n d : ℕ} {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ)
    (data : Fin n → List (SVMPoint d)) (z : AgentVec (d + 1)) :
    |globalObjective (fun i => distributedSVMLocalObj C μ (data i)) (consensusVec z) -
        ((n : ℝ) * ‖svmWeight z‖ ^ 2 +
          C * (∑ i : Fin n, ((data i).map fun pt => hingeLoss (svmMargin pt z)).sum))| ≤
      C * (∑ i : Fin n, ((data i).length : ℝ)) * (Real.log 2 / μ) := by
  have hglob :
      globalObjective (fun i => distributedSVMLocalObj C μ (data i)) (consensusVec z) =
        (n : ℝ) * ‖svmWeight z‖ ^ 2 +
          C * (∑ i : Fin n,
            ((data i).map fun pt => smoothHingeLoss μ (svmMargin pt z)).sum) := by
    simp [globalObjective_consensusVec, distributedSVMLocalObj_def, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hdiff :
      globalObjective (fun i => distributedSVMLocalObj C μ (data i)) (consensusVec z) -
        ((n : ℝ) * ‖svmWeight z‖ ^ 2 +
          C * (∑ i : Fin n, ((data i).map fun pt => hingeLoss (svmMargin pt z)).sum)) =
        C * ∑ i : Fin n,
          (((data i).map fun pt => smoothHingeLoss μ (svmMargin pt z)).sum -
            ((data i).map fun pt => hingeLoss (svmMargin pt z)).sum) := by
    rw [hglob, Finset.sum_sub_distrib]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hC, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [Finset.sum_mul]
  calc
    |∑ i : Fin n,
        (((data i).map fun pt => smoothHingeLoss μ (svmMargin pt z)).sum -
          ((data i).map fun pt => hingeLoss (svmMargin pt z)).sum)|
        ≤ ∑ i : Fin n,
            |((data i).map fun pt => smoothHingeLoss μ (svmMargin pt z)).sum -
              ((data i).map fun pt => hingeLoss (svmMargin pt z)).sum| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ((data i).length : ℝ) * (Real.log 2 / μ) :=
          Finset.sum_le_sum fun i _ => abs_sum_smoothHingeLoss_sub_hingeLoss hμ (data i) z

end SVMObjectives

/-! ### Smoothness and Hessian Conditions for Distributed SVM -/

section SVMHessian

private noncomputable def svmWeightCLM (d : ℕ) : AgentVec (d + 1) →L[ℝ] AgentVec d :=
  ({ toFun := svmWeight
     map_add' := fun _ _ => by ext k; rfl
     map_smul' := fun _ _ => by ext k; rfl } : AgentVec (d + 1) →ₗ[ℝ] AgentVec d)
    |>.toContinuousLinearMap

private noncomputable def svmBiasCLM (d : ℕ) : AgentVec (d + 1) →L[ℝ] ℝ :=
  ({ toFun := svmBias
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : AgentVec (d + 1) →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def svmMarginLinear {d : ℕ} (pt : SVMPoint d) :
    AgentVec (d + 1) →L[ℝ] ℝ :=
  pt.label • ((innerSL ℝ pt.features).comp (svmWeightCLM d) - svmBiasCLM d)

private lemma svmMarginLinear_apply {d : ℕ} (pt : SVMPoint d) (z : AgentVec (d + 1)) :
    svmMarginLinear pt z = pt.label * (inner ℝ (svmWeight z) pt.features - svmBias z) := by
  simp only [svmMarginLinear, FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    Pi.smul_apply, Pi.sub_apply, Function.comp_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm]
  rfl

private lemma svmMargin_eq_one_sub {d : ℕ} (pt : SVMPoint d) (z : AgentVec (d + 1)) :
    svmMargin pt z = 1 - svmMarginLinear pt z := by
  rw [svmMargin_def, svmMarginLinear_apply]

private lemma contDiff_svmMargin {d : ℕ} (pt : SVMPoint d) :
    ContDiff ℝ 2 (svmMargin pt) := by
  have heq : svmMargin pt = fun z => 1 - svmMarginLinear pt z :=
    funext (svmMargin_eq_one_sub pt)
  rw [heq]
  exact contDiff_const.sub (svmMarginLinear pt).contDiff

private lemma hasFDerivAt_svmMargin {d : ℕ} (pt : SVMPoint d) (z : AgentVec (d + 1)) :
    HasFDerivAt (svmMargin pt) (-svmMarginLinear pt) z := by
  have heq : svmMargin pt = fun y => 1 - svmMarginLinear pt y :=
    funext (svmMargin_eq_one_sub pt)
  have h :
      HasFDerivAt (fun y : AgentVec (d + 1) => 1 - svmMarginLinear pt y)
        (0 - svmMarginLinear pt) z :=
    (hasFDerivAt_const (1 : ℝ) z).sub (svmMarginLinear pt).hasFDerivAt
  rw [zero_sub] at h
  rw [heq]
  exact h

private noncomputable def svmLossList {d : ℕ} (μ : ℝ) (pts : List (SVMPoint d))
    (z : AgentVec (d + 1)) : ℝ :=
  (pts.map fun pt => smoothHingeLoss μ (svmMargin pt z)).sum

private noncomputable def dSvmLossList {d : ℕ} (μ : ℝ) (pts : List (SVMPoint d))
    (y : AgentVec (d + 1)) : AgentVec (d + 1) →L[ℝ] ℝ :=
  (pts.map fun pt => (logisticSigmoid (μ * svmMargin pt y)) • (-svmMarginLinear pt)).sum

private noncomputable def ddSvmLossList {d : ℕ} (μ : ℝ) (pts : List (SVMPoint d))
    (z u : AgentVec (d + 1)) : AgentVec (d + 1) →L[ℝ] ℝ :=
  (pts.map fun pt =>
    (-(svmMarginLinear pt u)) •
      ((smoothHingeSecondDeriv μ (svmMargin pt z)) • (-svmMarginLinear pt))).sum

private lemma contDiff_svmLossList {d : ℕ} (μ : ℝ) (pts : List (SVMPoint d)) :
    ContDiff ℝ 2 (svmLossList μ pts) := by
  induction pts with
  | nil =>
    exact (contDiff_const : ContDiff ℝ 2 (fun _ : AgentVec (d + 1) => (0 : ℝ)))
  | cons pt rest ih =>
    have hhead : ContDiff ℝ 2 (fun z => smoothHingeLoss μ (svmMargin pt z)) :=
      (contDiff_smoothHingeLoss μ).comp (contDiff_svmMargin pt)
    exact hhead.add ih

private lemma hasFDerivAt_svmLossList {d : ℕ} {μ : ℝ} (hμ : 0 < μ) (pts : List (SVMPoint d))
    (y : AgentVec (d + 1)) :
    HasFDerivAt (svmLossList μ pts) (dSvmLossList μ pts y) y := by
  induction pts with
  | nil =>
    exact hasFDerivAt_const (0 : ℝ) y
  | cons pt rest ih =>
    have hhead :
        HasFDerivAt (fun z => smoothHingeLoss μ (svmMargin pt z))
          ((logisticSigmoid (μ * svmMargin pt y)) • (-svmMarginLinear pt)) y :=
      (hasDerivAt_smoothHingeLoss hμ (svmMargin pt y)).comp_hasFDerivAt y
        (hasFDerivAt_svmMargin pt y)
    exact hhead.add ih

private lemma dSvmLossList_apply {d : ℕ} (μ : ℝ) (pts : List (SVMPoint d))
    (y u : AgentVec (d + 1)) :
    dSvmLossList μ pts y u =
      (pts.map fun pt => -(svmMarginLinear pt u) * logisticSigmoid (μ * svmMargin pt y)).sum := by
  induction pts with
  | nil => simp [dSvmLossList]
  | cons pt rest ih =>
    simp only [dSvmLossList, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_apply, FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, ih]
    ring

private lemma hasFDerivAt_dSvmLossList_apply {d : ℕ} (μ : ℝ)
    (pts : List (SVMPoint d)) (z u : AgentVec (d + 1)) :
    HasFDerivAt (fun y => dSvmLossList μ pts y u) (ddSvmLossList μ pts z u) z := by
  have haux :
      HasFDerivAt
        (fun y =>
          (pts.map fun pt =>
            -(svmMarginLinear pt u) * logisticSigmoid (μ * svmMargin pt y)).sum)
        (ddSvmLossList μ pts z u) z := by
    induction pts with
    | nil =>
      exact hasFDerivAt_const (0 : ℝ) z
    | cons pt rest ih =>
      have hsig :
          HasFDerivAt (fun y => logisticSigmoid (μ * svmMargin pt y))
            ((smoothHingeSecondDeriv μ (svmMargin pt z)) • (-svmMarginLinear pt)) z :=
        (hasDerivAt_logisticSigmoid_comp μ (svmMargin pt z)).comp_hasFDerivAt z
          (hasFDerivAt_svmMargin pt z)
      have hhead :
          HasFDerivAt (fun y => -(svmMarginLinear pt u) * logisticSigmoid (μ * svmMargin pt y))
            ((-(svmMarginLinear pt u)) •
              ((smoothHingeSecondDeriv μ (svmMargin pt z)) • (-svmMarginLinear pt))) z :=
        hsig.const_mul (-(svmMarginLinear pt u))
      exact hhead.add ih
  have heq :
      (fun y => dSvmLossList μ pts y u) =
        fun y =>
          (pts.map fun pt =>
            -(svmMarginLinear pt u) * logisticSigmoid (μ * svmMargin pt y)).sum :=
    funext fun y => dSvmLossList_apply μ pts y u
  rw [heq]
  exact haux

private lemma ddSvmLossList_apply_self {d : ℕ} (μ : ℝ) (pts : List (SVMPoint d))
    (z u : AgentVec (d + 1)) :
    ddSvmLossList μ pts z u u =
      (pts.map fun pt =>
        smoothHingeSecondDeriv μ (svmMargin pt z) *
          (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2).sum := by
  induction pts with
  | nil => simp [ddSvmLossList]
  | cons pt rest ih =>
    simp only [ddSvmLossList, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_neg, Pi.neg_apply, smul_eq_mul, smul_eq_mul, ih, svmMarginLinear_apply]
    ring

private lemma fderiv_apply_fderiv_of_contDiff {m : ℕ} {g : AgentVec m → ℝ}
    (hg : ContDiff ℝ 2 g) (z v w : AgentVec m) :
    fderiv ℝ (fun y => fderiv ℝ g y w) z v = fderiv ℝ (fderiv ℝ g) z v w := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right le_rfl).differentiable one_ne_zero) z
  let ev : (AgentVec m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hcomp :
      HasFDerivAt (fun y => ev (fderiv ℝ g y)) (ev.comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    ev.hasFDerivAt.comp z hdiff.hasFDerivAt
  exact DFunLike.congr_fun hcomp.fderiv v

private lemma dotProduct_hessianMatrix_mulVec_eq_fderiv {m : ℕ} {g : AgentVec m → ℝ}
    (hg : ContDiff ℝ 2 g) (z u : AgentVec m) :
    dotProduct u.ofLp (hessianMatrix g z *ᵥ u.ofLp) =
      fderiv ℝ (fun y => fderiv ℝ g y u) z u := by
  have hgrad_vec : hessianMatrix g z *ᵥ u.ofLp = (fderiv ℝ (gradient g) z u).ofLp :=
    (fderiv_gradient_eq_hessian_mulVec hg z u).symm
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right le_rfl).differentiable one_ne_zero) z
  let e : (AgentVec m →L[ℝ] ℝ) →L[ℝ] AgentVec m :=
    (InnerProductSpace.toDual ℝ (AgentVec m)).symm.toContinuousLinearMap
  have hcomp :
      HasFDerivAt (fun y => e (fderiv ℝ g y)) (e.comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    e.hasFDerivAt.comp z hdiff.hasFDerivAt
  have hgrad_fderiv :
      fderiv ℝ (gradient g) z u =
        (InnerProductSpace.toDual ℝ (AgentVec m)).symm (fderiv ℝ (fderiv ℝ g) z u) := by
    have hgrad : gradient g = fun y => e (fderiv ℝ g y) := rfl
    rw [hgrad]
    exact DFunLike.congr_fun hcomp.fderiv u
  rw [hgrad_vec]
  have hinner :
      dotProduct u.ofLp (fderiv ℝ (gradient g) z u).ofLp =
        ⟪fderiv ℝ (gradient g) z u, u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
  rw [hinner, hgrad_fderiv, InnerProductSpace.toDual_symm_apply,
    fderiv_apply_fderiv_of_contDiff hg z u u]

private lemma dotProduct_hessianMatrix_mulVec_of_hasFDerivAt {m : ℕ} {g : AgentVec m → ℝ}
    (hg : ContDiff ℝ 2 g) {F' : AgentVec m → (AgentVec m →L[ℝ] ℝ)}
    (hF' : ∀ y, HasFDerivAt g (F' y) y) {z u : AgentVec m} {F'' : AgentVec m →L[ℝ] ℝ}
    (hF'' : HasFDerivAt (fun y => F' y u) F'' z) :
    dotProduct u.ofLp (hessianMatrix g z *ᵥ u.ofLp) = F'' u := by
  rw [dotProduct_hessianMatrix_mulVec_eq_fderiv hg z u]
  have heq : (fun y => fderiv ℝ g y u) = (fun y => F' y u) :=
    funext fun y => by rw [(hF' y).fderiv]
  rw [heq, hF''.fderiv]

private lemma hasFDerivAt_norm_svmWeight_sq {d : ℕ} (y : AgentVec (d + 1)) :
    HasFDerivAt (fun w : AgentVec (d + 1) => ‖svmWeight w‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (svmWeight y)).comp (svmWeightCLM d))) y := by
  have hsq : HasFDerivAt (fun ω : AgentVec d => ‖ω‖ ^ 2) ((2 : ℝ) • innerSL ℝ (svmWeight y))
      (svmWeight y) := by
    have h := (hasStrictFDerivAt_norm_sq (svmWeight y)).hasFDerivAt
    have hsmul : (2 : ℕ) • innerSL ℝ (svmWeight y) = (2 : ℝ) • innerSL ℝ (svmWeight y) := by
      ext w
      simp [two_smul]
    rwa [hsmul] at h
  have hcomp :
      HasFDerivAt ((fun ω : AgentVec d => ‖ω‖ ^ 2) ∘ svmWeightCLM d)
        (((2 : ℝ) • innerSL ℝ (svmWeight y)).comp (svmWeightCLM d)) y :=
    hsq.comp y (svmWeightCLM d).hasFDerivAt
  have heq :
      ((2 : ℝ) • innerSL ℝ (svmWeight y)).comp (svmWeightCLM d) =
        (2 : ℝ) • ((innerSL ℝ (svmWeight y)).comp (svmWeightCLM d)) := by
    ext w
    simp
  rw [← heq]
  exact hcomp

/-- Each local smooth SVM objective is $C^2$-smooth on $\mathbb{R}^{d+1}$ for all `C, μ : ℝ`. -/
theorem distributedSVMLocalObj_contDiff {d : ℕ} (C μ : ℝ)
    (pts : List (SVMPoint d)) :
    ContDiff ℝ 2 (distributedSVMLocalObj C μ pts) := by
  have hnorm : ContDiff ℝ 2 (fun z : AgentVec (d + 1) => ‖svmWeight z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (svmWeightCLM d).contDiff
  have hloss : ContDiff ℝ 2 (fun z : AgentVec (d + 1) => C * svmLossList μ pts z) :=
    contDiff_const.mul (contDiff_svmLossList μ pts)
  exact hnorm.add hloss

/-- The family of local smooth SVM objectives satisfies `IsSmoothCost` for all `C, μ : ℝ`. -/
theorem distributedSVM_isSmoothCost {n d : ℕ} (C μ : ℝ)
    (data : Fin n → List (SVMPoint d)) :
    IsSmoothCost (fun i => distributedSVMLocalObj C μ (data i)) :=
  fun i => distributedSVMLocalObj_contDiff C μ (data i)

/-- Exact Hessian quadratic form identity for the local smooth SVM objective:
$u^\top \nabla^2 f_i(z) u = 2 \|\boldsymbol{\omega}_u\|_2^2 + C \sum_{j=1}^{N_i}
L''(z_j(z), \mu) \left(l_j (\boldsymbol{\omega}_u^\top \boldsymbol{\chi}_j - \nu_u)\right)^2$. -/
theorem dotProduct_hessianMatrix_distributedSVMLocalObj_mulVec {d : ℕ} (C : ℝ) {μ : ℝ}
    (hμ : 0 < μ) (pts : List (SVMPoint d)) (z u : AgentVec (d + 1)) :
    dotProduct u.ofLp (hessianMatrix (distributedSVMLocalObj C μ pts) z *ᵥ u.ofLp) =
      2 * ‖svmWeight u‖ ^ 2 +
        C * (pts.map fun pt =>
          smoothHingeSecondDeriv μ (svmMargin pt z) *
            (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2).sum := by
  let F' : AgentVec (d + 1) → (AgentVec (d + 1) →L[ℝ] ℝ) := fun y =>
    (2 : ℝ) • ((innerSL ℝ (svmWeight y)).comp (svmWeightCLM d)) + C • dSvmLossList μ pts y
  let F'' : AgentVec (d + 1) →L[ℝ] ℝ :=
    (2 : ℝ) • ((innerSL ℝ (svmWeight u)).comp (svmWeightCLM d)) + C • ddSvmLossList μ pts z u
  have hF' : ∀ y, HasFDerivAt (distributedSVMLocalObj C μ pts) (F' y) y := by
    intro y
    exact (hasFDerivAt_norm_svmWeight_sq y).add ((hasFDerivAt_svmLossList hμ pts y).const_mul C)
  have hF'_u :
      (fun y => F' y u) =
        fun y =>
          ((2 : ℝ) • ((innerSL ℝ (svmWeight u)).comp (svmWeightCLM d))) y +
            C * dSvmLossList μ pts y u := by
    ext y
    simp only [F', add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul]
    change 2 * ⟪svmWeight y, svmWeight u⟫_ℝ + C * dSvmLossList μ pts y u =
      2 * ⟪svmWeight u, svmWeight y⟫_ℝ + C * dSvmLossList μ pts y u
    rw [real_inner_comm (svmWeight u) (svmWeight y)]
  have hF'' : HasFDerivAt (fun y => F' y u) F'' z := by
    rw [hF'_u]
    exact ((2 : ℝ) • ((innerSL ℝ (svmWeight u)).comp (svmWeightCLM d))).hasFDerivAt.add
      ((hasFDerivAt_dSvmLossList_apply μ pts z u).const_mul C)
  rw [dotProduct_hessianMatrix_mulVec_of_hasFDerivAt
    (distributedSVMLocalObj_contDiff C μ pts) hF' hF'']
  dsimp only [F'']
  rw [add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
    smul_eq_mul, smul_eq_mul, ddSvmLossList_apply_self]
  change 2 * ⟪svmWeight u, svmWeight u⟫_ℝ + _ = _
  rw [real_inner_self_eq_norm_sq]

private lemma dotProduct_hessianMatrix_distributedSVMLocalObj_nonneg {d : ℕ} {C μ : ℝ}
    (hC : 0 ≤ C) (hμ : 0 < μ) (pts : List (SVMPoint d)) (z u : AgentVec (d + 1)) :
    0 ≤ dotProduct u.ofLp (hessianMatrix (distributedSVMLocalObj C μ pts) z *ᵥ u.ofLp) := by
  rw [dotProduct_hessianMatrix_distributedSVMLocalObj_mulVec C hμ pts z u]
  have hsum :
      0 ≤ (pts.map fun pt =>
        smoothHingeSecondDeriv μ (svmMargin pt z) *
          (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2).sum := by
    refine List.sum_nonneg ?_
    intro r hr
    obtain ⟨pt, _, rfl⟩ := List.mem_map.mp hr
    exact mul_nonneg (smoothHingeSecondDeriv_pos hμ (svmMargin pt z)).le (sq_nonneg _)
  positivity

private lemma dotProduct_hessianMatrix_distributedSVMLocalObj_pos_of_ne_nil {d : ℕ} {C μ : ℝ}
    (hC : 0 < C) (hμ : 0 < μ) {pts : List (SVMPoint d)} (hpts : pts ≠ [])
    (z : AgentVec (d + 1)) {u : AgentVec (d + 1)} (hu : u ≠ 0) :
    0 < dotProduct u.ofLp (hessianMatrix (distributedSVMLocalObj C μ pts) z *ᵥ u.ofLp) := by
  rcases eq_or_ne (svmWeight u) 0 with hw0 | hw_ne
  · have hb_ne : svmBias u ≠ 0 := by
      intro hb0
      apply hu
      rw [← mkSVMParam_svmWeight_svmBias u, hw0, hb0]
      ext k
      simp only [mkSVMParam_def, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
      refine Fin.lastCases ?_ ?_ k <;> simp
    obtain ⟨pt₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hpts
    rw [dotProduct_hessianMatrix_distributedSVMLocalObj_mulVec C hμ (pt₀ :: rest) z u]
    simp only [List.map_cons, List.sum_cons, hw0, norm_zero, inner_zero_left, zero_sub]
    have hrest :
        0 ≤ (rest.map fun pt =>
          smoothHingeSecondDeriv μ (svmMargin pt z) *
            (pt.label * -svmBias u) ^ 2).sum := by
      refine List.sum_nonneg ?_
      intro r hr
      obtain ⟨pt, _, rfl⟩ := List.mem_map.mp hr
      exact mul_nonneg (smoothHingeSecondDeriv_pos hμ (svmMargin pt z)).le (sq_nonneg _)
    have hsq : (pt₀.label * -svmBias u) ^ 2 = (svmBias u) ^ 2 := by
      calc
        (pt₀.label * -svmBias u) ^ 2 = pt₀.label ^ 2 * (svmBias u) ^ 2 := by ring
        _ = 1 * (svmBias u) ^ 2 := by rw [pt₀.label_sq]
        _ = (svmBias u) ^ 2 := one_mul _
    have hhead :
        0 < smoothHingeSecondDeriv μ (svmMargin pt₀ z) * (pt₀.label * -svmBias u) ^ 2 := by
      rw [hsq]
      exact mul_pos (smoothHingeSecondDeriv_pos hμ (svmMargin pt₀ z)) (sq_pos_of_ne_zero hb_ne)
    nlinarith
  · rw [dotProduct_hessianMatrix_distributedSVMLocalObj_mulVec C hμ pts z u]
    have hsum :
        0 ≤ (pts.map fun pt =>
          smoothHingeSecondDeriv μ (svmMargin pt z) *
            (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2).sum := by
      refine List.sum_nonneg ?_
      intro r hr
      obtain ⟨pt, _, rfl⟩ := List.mem_map.mp hr
      exact mul_nonneg (smoothHingeSecondDeriv_pos hμ (svmMargin pt z)).le (sq_nonneg _)
    have hw_pos : 0 < 2 * ‖svmWeight u‖ ^ 2 := by
      have : 0 < ‖svmWeight u‖ := norm_pos_iff.mpr hw_ne
      positivity
    nlinarith

/-- Whenever `0 < C`, `0 < μ`, and at least one agent holds a nonempty training set, the distributed
smooth SVM objectives satisfy the aggregate positive-definite Hessian condition
$\sum_{i=1}^n \nabla^2 f_i(x_i) \succ 0$. -/
theorem distributedSVM_hasAggregatePosDefHessian {n d : ℕ} {C μ : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    {data : Fin n → List (SVMPoint d)} (hne : ∃ i : Fin n, data i ≠ []) :
    HasAggregatePosDefHessian (fun i => distributedSVMLocalObj C μ (data i)) := by
  intro x
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hessianMatrix_isSymm (distributedSVMLocalObj_contDiff C μ (data i)) (x i)
  · simp only [star_trivial]
    let u : AgentVec (d + 1) := WithLp.toLp 2 v
    have hu_ofLp : u.ofLp = v := rfl
    have hu_ne : u ≠ 0 := fun h0 => hv (congrArg WithLp.ofLp h0)
    rw [← hu_ofLp, Matrix.sum_mulVec, dotProduct_sum]
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact dotProduct_hessianMatrix_distributedSVMLocalObj_nonneg hC.le hμ (data i) (x i) u
    · exact dotProduct_hessianMatrix_distributedSVMLocalObj_pos_of_ne_nil hC hμ hi₀ (x i₀) hu_ne

private lemma dotProduct_hessianMatrix_distributedSVMLocalObj_le {d : ℕ} {C μ : ℝ}
    (hC : 0 < C) (hμ : 0 < μ) (pts : List (SVMPoint d)) (z u : AgentVec (d + 1)) :
    dotProduct u.ofLp (hessianMatrix (distributedSVMLocalObj C μ pts) z *ᵥ u.ofLp) ≤
      (2 + (C * μ / 4) * (pts.map fun pt => ‖pt.features‖ ^ 2 + 1).sum) * ‖u‖ ^ 2 := by
  rw [dotProduct_hessianMatrix_distributedSVMLocalObj_mulVec C hμ pts z u]
  have hw_le : 2 * ‖svmWeight u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
    rw [norm_sq_eq_norm_svmWeight_sq_add_svmBias_sq]
    nlinarith [sq_nonneg (svmBias u)]
  have hsum_le :
      (pts.map fun pt =>
        smoothHingeSecondDeriv μ (svmMargin pt z) *
          (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2).sum ≤
        (μ / 4) * ((pts.map fun pt => ‖pt.features‖ ^ 2 + 1).sum * ‖u‖ ^ 2) := by
    induction pts with
    | nil => simp
    | cons pt rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hcurv := smoothHingeSecondDeriv_le hμ (svmMargin pt z)
      have hcurv_pos := (smoothHingeSecondDeriv_pos hμ (svmMargin pt z)).le
      have hcs : |inner ℝ (svmWeight u) pt.features| ≤ ‖svmWeight u‖ * ‖pt.features‖ :=
        abs_real_inner_le_norm (svmWeight u) pt.features
      have habs_sub :
          |inner ℝ (svmWeight u) pt.features - svmBias u| ≤
            ‖pt.features‖ * ‖svmWeight u‖ + |svmBias u| := by
        linarith [abs_sub (inner ℝ (svmWeight u) pt.features) (svmBias u), hcs]
      have hsq_sub :
          (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2 ≤
            (‖pt.features‖ ^ 2 + 1) * ‖u‖ ^ 2 := by
        have hlab :
            (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2 =
              |inner ℝ (svmWeight u) pt.features - svmBias u| ^ 2 := by
          rw [sq_abs]
          calc
            (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2
                = pt.label ^ 2 * (inner ℝ (svmWeight u) pt.features - svmBias u) ^ 2 := by ring
            _ = 1 * (inner ℝ (svmWeight u) pt.features - svmBias u) ^ 2 := by rw [pt.label_sq]
            _ = (inner ℝ (svmWeight u) pt.features - svmBias u) ^ 2 := one_mul _
        rw [hlab, norm_sq_eq_norm_svmWeight_sq_add_svmBias_sq]
        have h1 :
            |inner ℝ (svmWeight u) pt.features - svmBias u| ^ 2 ≤
              (‖pt.features‖ * ‖svmWeight u‖ + |svmBias u|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_sub 2
        have h2 :
            (‖pt.features‖ * ‖svmWeight u‖ + |svmBias u|) ^ 2 ≤
              (‖pt.features‖ ^ 2 + 1) * (‖svmWeight u‖ ^ 2 + (svmBias u) ^ 2) := by
          rw [← sq_abs (svmBias u)]
          nlinarith [sq_nonneg (‖pt.features‖ * |svmBias u| - ‖svmWeight u‖)]
        exact h1.trans h2
      have hhead :
          smoothHingeSecondDeriv μ (svmMargin pt z) *
            (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2 ≤
            (μ / 4) * ((‖pt.features‖ ^ 2 + 1) * ‖u‖ ^ 2) :=
        mul_le_mul hcurv hsq_sub (sq_nonneg _) (by positivity)
      calc
        smoothHingeSecondDeriv μ (svmMargin pt z) *
            (pt.label * (inner ℝ (svmWeight u) pt.features - svmBias u)) ^ 2 +
            (rest.map fun p =>
              smoothHingeSecondDeriv μ (svmMargin p z) *
                (p.label * (inner ℝ (svmWeight u) p.features - svmBias u)) ^ 2).sum
            ≤ (μ / 4) * ((‖pt.features‖ ^ 2 + 1) * ‖u‖ ^ 2) +
                (μ / 4) * ((rest.map fun p => ‖p.features‖ ^ 2 + 1).sum * ‖u‖ ^ 2) :=
              add_le_add hhead ih
        _ = (μ / 4) *
              (((‖pt.features‖ ^ 2 + 1) +
                (rest.map fun p => ‖p.features‖ ^ 2 + 1).sum) * ‖u‖ ^ 2) := by
              ring
  have hC_mul := mul_le_mul_of_nonneg_left hsum_le hC.le
  linarith

/-- Uniform Hessian upper bound $\nabla^2 f_i(z) \preceq \gamma I_{d+1}$ for all agents $i$ and
parameters $z$, with explicit Lipschitz constant
$\gamma = 2 + \frac{C\mu}{4} \sum_{i=1}^n \sum_{j=1}^{N_i} (\|\boldsymbol{\chi}_j^i\|_2^2 + 1)
+ 1$. -/
theorem distributedSVM_hasUniformHessianUpperBound {n d : ℕ} {C μ : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (data : Fin n → List (SVMPoint d)) :
    HasUniformHessianUpperBound (fun i => distributedSVMLocalObj C μ (data i))
      (2 + (C * μ / 4) *
        (∑ i : Fin n, ((data i).map fun pt => ‖pt.features‖ ^ 2 + 1).sum) + 1) := by
  let S : Fin n → ℝ := fun i => ((data i).map fun pt => ‖pt.features‖ ^ 2 + 1).sum
  have hS_nonneg : ∀ i : Fin n, 0 ≤ S i := by
    intro i
    refine List.sum_nonneg ?_
    intro r hr
    obtain ⟨pt, _, rfl⟩ := List.mem_map.mp hr
    positivity
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, S i := Finset.sum_nonneg fun i _ => hS_nonneg i
  let γ : ℝ := 2 + (C * μ / 4) * (∑ i : Fin n, S i) + 1
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  refine ⟨hγ_pos, fun i z => ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    rw [hessianMatrix_isSymm (distributedSVMLocalObj_contDiff C μ (data i)) z]
  · simp only [star_trivial]
    let u : AgentVec (d + 1) := WithLp.toLp 2 v
    have hu_ofLp : u.ofLp = v := rfl
    have hdot_self : dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
    have hSi_le : S i ≤ ∑ j : Fin n, S j :=
      Finset.single_le_sum (fun j _ => hS_nonneg j) (Finset.mem_univ i)
    have hle := dotProduct_hessianMatrix_distributedSVMLocalObj_le hC hμ (data i) z u
    have hγ_ge : 2 + (C * μ / 4) * S i ≤ γ := by
      dsimp only [γ]
      have hmul : (C * μ / 4) * S i ≤ (C * μ / 4) * (∑ j : Fin n, S j) :=
        mul_le_mul_of_nonneg_left hSi_le (by positivity)
      linarith
    have hquad_le :
        dotProduct u.ofLp (hessianMatrix (distributedSVMLocalObj C μ (data i)) z *ᵥ u.ofLp) ≤
          γ * ‖u‖ ^ 2 :=
      hle.trans (mul_le_mul_of_nonneg_right hγ_ge (sq_nonneg _))
    dsimp only [γ] at hquad_le
    rw [← hu_ofLp, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul, hdot_self]
    linarith

end SVMHessian

/-! ### Intended-Domain Multi-Agent 2D SVM Benchmark Witness -/

section BenchmarkWitness

/-- First positive $2$-dimensional training point $(+1, (2, 1))$. -/
noncomputable def svmBenchPtPos1 : SVMPoint 2 where
  features := WithLp.toLp 2 ![2, 1]
  label := 1
  label_sq := by norm_num

/-- Second positive $2$-dimensional training point $(+1, (1, 2))$. -/
noncomputable def svmBenchPtPos2 : SVMPoint 2 where
  features := WithLp.toLp 2 ![1, 2]
  label := 1
  label_sq := by norm_num

/-- First negative $2$-dimensional training point $(-1, (-2, -1))$. -/
noncomputable def svmBenchPtNeg1 : SVMPoint 2 where
  features := WithLp.toLp 2 ![-2, -1]
  label := -1
  label_sq := by norm_num

/-- Second negative $2$-dimensional training point $(-1, (-1, -2))$. -/
noncomputable def svmBenchPtNeg2 : SVMPoint 2 where
  features := WithLp.toLp 2 ![-1, -2]
  label := -1
  label_sq := by norm_num

/-- Partition of the four $2$-dimensional training points across the three agents of
`directedCycle3`: agent `0` holds `[(+1, (2, 1))]`, agent `1` holds `[(+1, (1, 2))]`, and
agent `2` holds `[(-1, (-2, -1)), (-1, (-1, -2))]`. -/
noncomputable def svmBenchData : Fin 3 → List (SVMPoint 2)
  | 0 => [svmBenchPtPos1]
  | 1 => [svmBenchPtPos2]
  | 2 => [svmBenchPtNeg1, svmBenchPtNeg2]

/-- Local smooth SVM objectives on the $3$-agent network with margin penalty $C = 40$ and
smoothing parameter $\mu = 2$. -/
noncomputable def svmBenchObj : Fin 3 → AgentVec 3 → ℝ :=
  fun i => distributedSVMLocalObj 40 2 (svmBenchData i)

private lemma inner_svmWeight_features (z : AgentVec 3) (a b : ℝ) :
    inner ℝ (svmWeight z) (WithLp.toLp 2 ![a, b]) = a * z.ofLp 0 + b * z.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [svmWeight_def]

private lemma svmMargin_svmBenchPtPos1 (z : AgentVec 3) :
    svmMargin svmBenchPtPos1 z = 1 - 2 * z.ofLp 0 - z.ofLp 1 + z.ofLp 2 := by
  rw [svmMargin_def, svmBenchPtPos1, inner_svmWeight_features, svmBias_def]
  change 1 - 1 * (2 * z.ofLp 0 + 1 * z.ofLp 1 - z.ofLp 2) = _
  ring

private lemma svmMargin_svmBenchPtPos2 (z : AgentVec 3) :
    svmMargin svmBenchPtPos2 z = 1 - z.ofLp 0 - 2 * z.ofLp 1 + z.ofLp 2 := by
  rw [svmMargin_def, svmBenchPtPos2, inner_svmWeight_features, svmBias_def]
  change 1 - 1 * (1 * z.ofLp 0 + 2 * z.ofLp 1 - z.ofLp 2) = _
  ring

private lemma svmMargin_svmBenchPtNeg1 (z : AgentVec 3) :
    svmMargin svmBenchPtNeg1 z = 1 - 2 * z.ofLp 0 - z.ofLp 1 - z.ofLp 2 := by
  rw [svmMargin_def, svmBenchPtNeg1, inner_svmWeight_features, svmBias_def]
  change 1 - (-1) * ((-2) * z.ofLp 0 + (-1) * z.ofLp 1 - z.ofLp 2) = _
  ring

private lemma svmMargin_svmBenchPtNeg2 (z : AgentVec 3) :
    svmMargin svmBenchPtNeg2 z = 1 - z.ofLp 0 - 2 * z.ofLp 1 - z.ofLp 2 := by
  rw [svmMargin_def, svmBenchPtNeg2, inner_svmWeight_features, svmBias_def]
  change 1 - (-1) * ((-1) * z.ofLp 0 + (-2) * z.ofLp 1 - z.ofLp 2) = _
  ring

private lemma globalObjective_svmBenchObj_eq (z : AgentVec 3) :
    globalObjective svmBenchObj (consensusVec z) =
      3 * ‖svmWeight z‖ ^ 2 +
        40 * (smoothHingeLoss 2 (svmMargin svmBenchPtPos1 z) +
          smoothHingeLoss 2 (svmMargin svmBenchPtPos2 z) +
          smoothHingeLoss 2 (svmMargin svmBenchPtNeg1 z) +
          smoothHingeLoss 2 (svmMargin svmBenchPtNeg2 z)) := by
  rw [globalObjective_consensusVec, Fin.sum_univ_three]
  simp only [svmBenchObj, svmBenchData, distributedSVMLocalObj_def, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  ring

private noncomputable def flipSVMBias (z : AgentVec 3) : AgentVec 3 :=
  mkSVMParam (svmWeight z) (-svmBias z)

private lemma flipSVMBias_ofLp_zero (z : AgentVec 3) :
    (flipSVMBias z).ofLp 0 = z.ofLp 0 := by
  simp [flipSVMBias, mkSVMParam_def, svmWeight_def]

private lemma flipSVMBias_ofLp_one (z : AgentVec 3) :
    (flipSVMBias z).ofLp 1 = z.ofLp 1 := by
  change Fin.snoc (α := fun _ => ℝ) (svmWeight z).ofLp (-svmBias z) (1 : Fin 2).castSucc = z.ofLp 1
  rw [Fin.snoc_castSucc (α := fun _ => ℝ) (i := (1 : Fin 2))]
  rfl

private lemma flipSVMBias_ofLp_two (z : AgentVec 3) :
    (flipSVMBias z).ofLp 2 = -z.ofLp 2 := by
  change Fin.snoc (α := fun _ => ℝ) (svmWeight z).ofLp (-svmBias z) (Fin.last 2) = -z.ofLp 2
  rw [Fin.snoc_last (α := fun _ => ℝ)]
  rfl

private lemma globalObjective_svmBenchObj_flipSVMBias (z : AgentVec 3) :
    globalObjective svmBenchObj (consensusVec (flipSVMBias z)) =
      globalObjective svmBenchObj (consensusVec z) := by
  rw [globalObjective_svmBenchObj_eq, globalObjective_svmBenchObj_eq]
  have hw : svmWeight (flipSVMBias z) = svmWeight z := svmWeight_mkSVMParam _ _
  have hm1 : svmMargin svmBenchPtPos1 (flipSVMBias z) = svmMargin svmBenchPtNeg1 z := by
    rw [svmMargin_svmBenchPtPos1, svmMargin_svmBenchPtNeg1,
      flipSVMBias_ofLp_zero, flipSVMBias_ofLp_one, flipSVMBias_ofLp_two]
    ring
  have hm2 : svmMargin svmBenchPtPos2 (flipSVMBias z) = svmMargin svmBenchPtNeg2 z := by
    rw [svmMargin_svmBenchPtPos2, svmMargin_svmBenchPtNeg2,
      flipSVMBias_ofLp_zero, flipSVMBias_ofLp_one, flipSVMBias_ofLp_two]
    ring
  have hm3 : svmMargin svmBenchPtNeg1 (flipSVMBias z) = svmMargin svmBenchPtPos1 z := by
    rw [svmMargin_svmBenchPtNeg1, svmMargin_svmBenchPtPos1,
      flipSVMBias_ofLp_zero, flipSVMBias_ofLp_one, flipSVMBias_ofLp_two]
    ring
  have hm4 : svmMargin svmBenchPtNeg2 (flipSVMBias z) = svmMargin svmBenchPtPos2 z := by
    rw [svmMargin_svmBenchPtNeg2, svmMargin_svmBenchPtPos2,
      flipSVMBias_ofLp_zero, flipSVMBias_ofLp_one, flipSVMBias_ofLp_two]
    ring
  rw [hw, hm1, hm2, hm3, hm4]
  ring

private noncomputable def swapSVMWeight (z : AgentVec 3) : AgentVec 3 :=
  WithLp.toLp 2 ![z.ofLp 1, z.ofLp 0, z.ofLp 2]

private lemma globalObjective_svmBenchObj_swapSVMWeight (z : AgentVec 3) :
    globalObjective svmBenchObj (consensusVec (swapSVMWeight z)) =
      globalObjective svmBenchObj (consensusVec z) := by
  rw [globalObjective_svmBenchObj_eq, globalObjective_svmBenchObj_eq]
  have hw : ‖svmWeight (swapSVMWeight z)‖ ^ 2 = ‖svmWeight z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [swapSVMWeight, svmWeight_def]
    ring
  have hm1 : svmMargin svmBenchPtPos1 (swapSVMWeight z) = svmMargin svmBenchPtPos2 z := by
    rw [svmMargin_svmBenchPtPos1, svmMargin_svmBenchPtPos2]
    simp [swapSVMWeight]
    ring
  have hm2 : svmMargin svmBenchPtPos2 (swapSVMWeight z) = svmMargin svmBenchPtPos1 z := by
    rw [svmMargin_svmBenchPtPos2, svmMargin_svmBenchPtPos1]
    simp [swapSVMWeight]
    ring
  have hm3 : svmMargin svmBenchPtNeg1 (swapSVMWeight z) = svmMargin svmBenchPtNeg2 z := by
    rw [svmMargin_svmBenchPtNeg1, svmMargin_svmBenchPtNeg2]
    simp [swapSVMWeight]
    ring
  have hm4 : svmMargin svmBenchPtNeg2 (swapSVMWeight z) = svmMargin svmBenchPtNeg1 z := by
    rw [svmMargin_svmBenchPtNeg2, svmMargin_svmBenchPtNeg1]
    simp [swapSVMWeight]
    ring
  rw [hw, hm1, hm2, hm3, hm4]
  ring

private lemma globalObjective_svmBenchObj_zero_le :
    globalObjective svmBenchObj (consensusVec 0) ≤ 240 := by
  rw [globalObjective_svmBenchObj_eq]
  have hm1 : svmMargin svmBenchPtPos1 0 = 1 := by simp [svmMargin_svmBenchPtPos1]
  have hm2 : svmMargin svmBenchPtPos2 0 = 1 := by simp [svmMargin_svmBenchPtPos2]
  have hm3 : svmMargin svmBenchPtNeg1 0 = 1 := by simp [svmMargin_svmBenchPtNeg1]
  have hm4 : svmMargin svmBenchPtNeg2 0 = 1 := by simp [svmMargin_svmBenchPtNeg2]
  have hlog2 : Real.log 2 < 1 := by
    have hlt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hlt
  have hsh : smoothHingeLoss 2 1 ≤ 3 / 2 := by
    have hle := smoothHingeLoss_le_hingeLoss_add (by norm_num : (0 : ℝ) < 2) 1
    have hhinge : hingeLoss 1 = 1 := by simp [hingeLoss_def]
    linarith
  rw [svmWeight_zero, norm_zero, hm1, hm2, hm3, hm4]
  linarith

private lemma globalObjective_svmBenchObj_gt_of_norm_gt {z : AgentVec 3} (hz : 50 < ‖z‖) :
    globalObjective svmBenchObj (consensusVec 0) <
      globalObjective svmBenchObj (consensusVec z) := by
  have h0 := globalObjective_svmBenchObj_zero_le
  have hz_eq := globalObjective_svmBenchObj_eq z
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hp1_pos := (smoothHingeLoss_pos h2 (svmMargin svmBenchPtPos1 z)).le
  have hp2_pos := (smoothHingeLoss_pos h2 (svmMargin svmBenchPtPos2 z)).le
  have hn1_pos := (smoothHingeLoss_pos h2 (svmMargin svmBenchPtNeg1 z)).le
  have hn2_pos := (smoothHingeLoss_pos h2 (svmMargin svmBenchPtNeg2 z)).le
  by_cases hw : 10 < ‖svmWeight z‖
  · rw [hz_eq]
    have hw_sq : 100 < ‖svmWeight z‖ ^ 2 := by nlinarith [norm_nonneg (svmWeight z)]
    linarith
  · push Not at hw
    have hb_gt : 40 < |svmBias z| := by
      by_contra! hb
      have hw_sq : ‖svmWeight z‖ ^ 2 ≤ 100 := by nlinarith [norm_nonneg (svmWeight z)]
      have hb_sq : (svmBias z) ^ 2 ≤ 1600 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (svmBias z)]
      have hz_sq : ‖z‖ ^ 2 ≤ 1700 := by
        rw [norm_sq_eq_norm_svmWeight_sq_add_svmBias_sq]
        linarith
      nlinarith [norm_nonneg z]
    have hfeat_norm : ‖svmBenchPtPos1.features‖ ≤ 3 := by
      have hsq : ‖svmBenchPtPos1.features‖ ^ 2 = 5 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [svmBenchPtPos1]
        norm_num
      nlinarith [norm_nonneg svmBenchPtPos1.features]
    have hcs : |inner ℝ (svmWeight z) svmBenchPtPos1.features| ≤ 30 := by
      calc
        |inner ℝ (svmWeight z) svmBenchPtPos1.features|
            ≤ ‖svmWeight z‖ * ‖svmBenchPtPos1.features‖ :=
              abs_real_inner_le_norm _ _
        _ ≤ 10 * 3 := mul_le_mul hw hfeat_norm (norm_nonneg _) (by norm_num)
        _ = 30 := by norm_num
    have hinner_le : inner ℝ (svmWeight z) svmBenchPtPos1.features ≤ 30 := (abs_le.mp hcs).2
    have h_mpos :
        1 - inner ℝ (svmWeight z) svmBenchPtPos1.features + svmBias z ≤
          smoothHingeLoss 2 (svmMargin svmBenchPtPos1 z) := by
      have h1 := hingeLoss_le_smoothHingeLoss h2 (svmMargin svmBenchPtPos1 z)
      have h2' : svmMargin svmBenchPtPos1 z ≤ hingeLoss (svmMargin svmBenchPtPos1 z) :=
        le_max_left _ _
      have hm_eq :
          svmMargin svmBenchPtPos1 z =
            1 - inner ℝ (svmWeight z) svmBenchPtPos1.features + svmBias z := by
        rw [svmMargin_def]
        change 1 - 1 * (inner ℝ (svmWeight z) svmBenchPtPos1.features - svmBias z) = _
        ring
      linarith
    have h_mneg :
        1 - inner ℝ (svmWeight z) svmBenchPtPos1.features - svmBias z ≤
          smoothHingeLoss 2 (svmMargin svmBenchPtNeg1 z) := by
      have h1 := hingeLoss_le_smoothHingeLoss h2 (svmMargin svmBenchPtNeg1 z)
      have h2' : svmMargin svmBenchPtNeg1 z ≤ hingeLoss (svmMargin svmBenchPtNeg1 z) :=
        le_max_left _ _
      have hm_eq :
          svmMargin svmBenchPtNeg1 z =
            1 - inner ℝ (svmWeight z) svmBenchPtPos1.features - svmBias z := by
        rw [svmMargin_svmBenchPtNeg1, svmBenchPtPos1, inner_svmWeight_features, svmBias_def]
        change 1 - 2 * z.ofLp 0 - z.ofLp 1 - z.ofLp 2 =
          1 - (2 * z.ofLp 0 + 1 * z.ofLp 1) - z.ofLp 2
        ring
      linarith
    have hsum_ge : |svmBias z| - 29 ≤
        smoothHingeLoss 2 (svmMargin svmBenchPtPos1 z) +
          smoothHingeLoss 2 (svmMargin svmBenchPtNeg1 z) := by
      rcases le_or_gt 0 (svmBias z) with hb0 | hb0
      · rw [abs_of_nonneg hb0]
        linarith
      · rw [abs_of_neg hb0]
        linarith
    rw [hz_eq]
    have hwnorm : 0 ≤ 3 * ‖svmWeight z‖ ^ 2 := by positivity
    linarith

private lemma exists_globalMinimizer_svmBenchObj :
    ∃ zStar : AgentVec 3,
      IsMinOn (fun z => globalObjective svmBenchObj (consensusVec z)) Set.univ zStar := by
  let Φ : AgentVec 3 → ℝ := fun z => globalObjective svmBenchObj (consensusVec z)
  have hcont : Continuous Φ := by
    have hdiff : ∀ i : Fin 3, Continuous (svmBenchObj i) := fun i =>
      (distributedSVMLocalObj_contDiff 40 2 (svmBenchData i)).continuous
    have hfun : Φ = fun z => svmBenchObj 0 z + svmBenchObj 1 z + svmBenchObj 2 z := by
      ext z
      simp only [Φ, globalObjective_consensusVec, Fin.sum_univ_three]
    rw [hfun]
    exact ((hdiff 0).add (hdiff 1)).add (hdiff 2)
  have hcomp : IsCompact (Metric.closedBall (0 : AgentVec 3) 50) :=
    isCompact_closedBall (0 : AgentVec 3) 50
  have hne : (Metric.closedBall (0 : AgentVec 3) 50).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨zStar, _, hzStar_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨zStar, fun z _ => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : AgentVec 3) 50
  · exact hzStar_min hz
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have h0_mem : (0 : AgentVec 3) ∈ Metric.closedBall (0 : AgentVec 3) 50 :=
      Metric.mem_closedBall_self (by norm_num)
    exact (hzStar_min h0_mem).trans (globalObjective_svmBenchObj_gt_of_norm_gt hz).le

/-- Intended-domain $3$-agent $2$-dimensional distributed SVM benchmark witness with $C = 40$,
$\mu = 2$, and logarithmic quantization level $\rho = 1/4$ on `directedCycle3`: verifies network
weight balance, strong connectivity, positive algebraic connectivity, smoothness, aggregate
positive-definite Hessians, uniform Hessian upper bound $\gamma = 483$, logarithmic sector error,
and existence and uniqueness of the consensus classifier $z^*$ with zero bias $\nu^* = 0$ and
equal weight coordinates $\omega_1^* = \omega_2^*$. -/
theorem section_iv_svm_witness :
    directedCycle3.IsWeightBalanced ∧
      directedCycle3.IsStronglyConnected ∧
      0 < directedCycle3.algebraicConnectivity ∧
      IsSmoothCost svmBenchObj ∧
      HasAggregatePosDefHessian svmBenchObj ∧
      HasUniformHessianUpperBound svmBenchObj 483 ∧
      (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 2) ∧
      (∀ r : ℝ, |logQuant (1 / 4) r - r| ≤ (Real.exp (1 / 8) - 1) * |r|) ∧
      ∃ zStar : AgentVec 3,
        IsMinOn (fun z => globalObjective svmBenchObj (consensusVec z)) Set.univ zStar ∧
        (∀ z : AgentVec 3,
          IsMinOn (fun w => globalObjective svmBenchObj (consensusVec w)) Set.univ z →
            z = zStar) ∧
        svmBias zStar = 0 ∧
        (svmWeight zStar).ofLp 0 = (svmWeight zStar).ofLp 1 := by
  have hC : (0 : ℝ) < 40 := by norm_num
  have hμ : (0 : ℝ) < 2 := by norm_num
  have hne : ∃ i : Fin 3, svmBenchData i ≠ [] := ⟨0, by simp [svmBenchData]⟩
  have hsmooth : IsSmoothCost svmBenchObj := distributedSVM_isSmoothCost 40 2 svmBenchData
  have hpd : HasAggregatePosDefHessian svmBenchObj :=
    distributedSVM_hasAggregatePosDefHessian hC hμ hne
  have hub_raw := distributedSVM_hasUniformHessianUpperBound hC hμ svmBenchData
  have hγ_eq :
      2 + (40 * 2 / 4) *
          (∑ i : Fin 3, ((svmBenchData i).map fun pt => ‖pt.features‖ ^ 2 + 1).sum) + 1 =
        (483 : ℝ) := by
    have hn1 : ‖svmBenchPtPos1.features‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [svmBenchPtPos1]
      norm_num
    have hn2 : ‖svmBenchPtPos2.features‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [svmBenchPtPos2]
      norm_num
    have hn3 : ‖svmBenchPtNeg1.features‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [svmBenchPtNeg1]
      norm_num
    have hn4 : ‖svmBenchPtNeg2.features‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [svmBenchPtNeg2]
      norm_num
    rw [Fin.sum_univ_three]
    simp only [svmBenchData, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hn1, hn2, hn3, hn4]
    norm_num
  have hub : HasUniformHessianUpperBound svmBenchObj 483 := hγ_eq ▸ hub_raw
  have hquant : ∀ r : ℝ, |logQuant (1 / 4) r - r| ≤ (Real.exp (1 / 8) - 1) * |r| := by
    intro r
    have h := abs_logQuant_sub_le (by norm_num : (0 : ℝ) < 1 / 4) r
    have hdiv : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
    rwa [hdiv] at h
  obtain ⟨zStar, hzStar_min⟩ := exists_globalMinimizer_svmBenchObj
  have huniq :
      ∀ z : AgentVec 3,
        IsMinOn (fun w => globalObjective svmBenchObj (consensusVec w)) Set.univ z →
          z = zStar :=
    fun z hz => eq_of_isConsensusMinimizer hsmooth hpd hz hzStar_min
  have hflip_min :
      IsMinOn (fun w => globalObjective svmBenchObj (consensusVec w)) Set.univ
        (flipSVMBias zStar) := by
    intro y hy
    change globalObjective svmBenchObj (consensusVec (flipSVMBias zStar)) ≤
      globalObjective svmBenchObj (consensusVec y)
    rw [globalObjective_svmBenchObj_flipSVMBias]
    exact hzStar_min hy
  have hflip_eq : flipSVMBias zStar = zStar := huniq (flipSVMBias zStar) hflip_min
  have hbias_zero : svmBias zStar = 0 := by
    have h := congrArg svmBias hflip_eq
    simp only [flipSVMBias, svmBias_mkSVMParam] at h
    linarith
  have hswap_min :
      IsMinOn (fun w => globalObjective svmBenchObj (consensusVec w)) Set.univ
        (swapSVMWeight zStar) := by
    intro y hy
    change globalObjective svmBenchObj (consensusVec (swapSVMWeight zStar)) ≤
      globalObjective svmBenchObj (consensusVec y)
    rw [globalObjective_svmBenchObj_swapSVMWeight]
    exact hzStar_min hy
  have hswap_eq : swapSVMWeight zStar = zStar := huniq (swapSVMWeight zStar) hswap_min
  have hweight_symm : (svmWeight zStar).ofLp 0 = (svmWeight zStar).ofLp 1 := by
    have h0 := congrFun (congrArg WithLp.ofLp hswap_eq) 0
    simp only [swapSVMWeight, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    exact h0.symm
  exact ⟨directedCycle3_isWeightBalanced,
    directedCycle3_isStronglyConnected,
    directedCycle3_algebraicConnectivity_pos,
    hsmooth,
    hpd,
    hub,
    by norm_num,
    hquant,
    zStar,
    hzStar_min,
    huniq,
    hbias_zero,
    hweight_symm⟩

/-- Quantizer comparison at resolution $\rho = 1/8$: within the uniform deadzone
$|\varepsilon| < 1/16$, logarithmic quantization satisfies
$|q(\varepsilon) - \varepsilon| \le (\exp(1/16) - 1)|\varepsilon|$ whereas uniform quantization
collapses to $q_u(\varepsilon) = 0$. -/
theorem svm_quantizer_comparison_at_eighth {ε : ℝ} (hε : |ε| < 1 / 16) :
    |logQuant (1 / 8) ε - ε| ≤ (Real.exp (1 / 16) - 1) * |ε| ∧
      uniQuant (1 / 8) ε = 0 := by
  have hρ : (0 : ℝ) < 1 / 8 := by norm_num
  have hdiv : (1 / 8 : ℝ) / 2 = 1 / 16 := by norm_num
  refine ⟨?_, ?_⟩
  · have h := abs_logQuant_sub_le hρ ε
    rwa [hdiv] at h
  · exact uniQuant_eq_zero_of_abs_lt hρ (by linarith)

end BenchmarkWitness

end Papers.arxiv_2410_20345
