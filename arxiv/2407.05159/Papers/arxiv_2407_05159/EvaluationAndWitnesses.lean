
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna De Magistris, Valentina De Simone,
   Elvira Romano, Gerardo Toraldo, "Roughness regularization for functional data analysis with
   free knots spline estimation", arXiv:2407.05159, https://arxiv.org/abs/2407.05159, DOI:
   https://doi.org/10.1007/s11222-024-10474-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Statistics.Classification.ConfusionMetrics
public import PaperLib.Statistics.Clustering.Standardization
public import Papers.arxiv_2407_05159.FreeKnotsSpline

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Evaluation Metrics, Regimes FS0/FS1/FS2, Standardization, and Joint Intended-Domain Witnesses

This module formalizes the mathematical definitions and analytical properties of Sections 4 and 5
of De Magistris, De Simone, Romano, and Toraldo, *Roughness regularization for functional data
analysis with free knots spline estimation* (`arXiv:2407.05159v1`), together with joint
intended-domain non-vacuity witnesses for the paper's core definitions and Proposition 1:

1. **Regularization regimes FS0, FS1, FS2 (Section 4, p. 6)**:
   traditional unpenalized free-knot spline (`FS0`: $\lambda_1 = \lambda_2 = 0$), single
   second-derivative penalty (`FS1`: $\lambda_1 = 0, \lambda_2 > 0$), and double first- and
   second-derivative penalty (`FS2`: $\lambda_1 > 0, \lambda_2 > 0$), together with the spectral
   monotonicity inequality
   $\sigma_{\min}(\mathbf{H}_{\mathrm{FS0}}) \le \sigma_{\min}(\mathbf{H}_{\mathrm{FS1}}) \le
   \sigma_{\min}(\mathbf{H}_{\mathrm{FS2}})$.
2. **Synthetic benchmark mean curves, ISSE, local tail ISSE, $df$, and GCV (Section 4.1, pp. 7–8)**:
   the four benchmark mean functions $y_1, y_2, y_3, y_4$ on $[0, 5]$, integrated sum of squared
   errors (`intervalISSE`), local tail errors ($\mathrm{ISSE}_{\inf}$ and
   $\mathrm{ISSE}_{\sup}$) with additive interval decomposition, smoother matrix
   $\mathbf{S}(\mathbf{k}) = \boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}}
   \mathbf{H}(\mathbf{k})^{-1}\boldsymbol{\Phi}(\mathbf{k})$, effective degrees of freedom
   $df = \mathrm{tr}(\mathbf{S}(\mathbf{k}))$, and generalized cross-validation score
   $\mathrm{GCV}$.
3. **Rand Index ($\mathrm{RI}$) and Adjusted Rand Index ($\mathrm{ARI}$) (Section 4.1, p. 10)**:
   $\mathrm{RI} = \frac{\mathrm{TP} + \mathrm{TN}}{\mathrm{TP} + \mathrm{FP} + \mathrm{FN} +
   \mathrm{TN}}$ bridged to `Statistics.binaryAccuracy`, range $[0, 1]$ and boundary
   characterizations, and $\mathrm{ARI} = \frac{\mathrm{RI} - E[\mathrm{RI}]}{\max(\mathrm{RI}) -
   E[\mathrm{RI}]}$ with fixed-point, chance-baseline, and monotonicity theorems.
4. **Country time-series standardization (Section 5, p. 11)**:
   $y_{i, t}^* = \frac{y_{i, t} - \bar{y}_i}{s_i}$ bridged to `ProbabilityTheory.sampleMean` and
   `ProbabilityTheory.centerVec`, proving zero empirical mean and unit empirical variance.
5. **Joint intended-domain non-vacuity witnesses**:
   explicit free-knot B-spline and roughness-penalty instantiation on $[0, 2]$ simultaneously
   inhabiting the Jupp bijection, B-spline partition of unity, full-rank evaluation matrix
   $\boldsymbol{\Phi}$, non-zero positive semidefinite derivative Gram matrices $\mathbf{R}_1$ and
   $\mathbf{R}_2$, and all hypotheses and conclusions of **Proposition 1**.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2407_05159

/-! ### Section 4: Regularization Regimes FS0, FS1, and FS2 -/

section RegularizationRegimes

variable {p n_B h n : ℕ}

/-- Coefficient matrix $\mathbf{H}_{\mathrm{FS0}}(\mathbf{k}) =
\boldsymbol{\Phi}(\mathbf{k})\boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}}$ for the unpenalized
free-knot spline approximation *FS0* ($\lambda_1 = \lambda_2 = 0$; Section 4, p. 6). -/
def fs0SystemMatrix (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (k : Fin p → ℝ) : Matrix (Fin n_B) (Fin n_B) ℝ :=
  freeKnotSystemMatrix Φ R₁ R₂ 0 0 k

/-- Coefficient matrix $\mathbf{H}_{\mathrm{FS1}}(\mathbf{k}) =
\boldsymbol{\Phi}(\mathbf{k})\boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}} + \lambda_2 \mathbf{R}_2$
for the single-penalty free-knot spline approximation *FS1* ($\lambda_1 = 0, \lambda_2 > 0$;
Section 4, p. 6). -/
def fs1SystemMatrix (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₂ : ℝ) (k : Fin p → ℝ) : Matrix (Fin n_B) (Fin n_B) ℝ :=
  freeKnotSystemMatrix Φ R₁ R₂ 0 lam₂ k

/-- Coefficient matrix $\mathbf{H}_{\mathrm{FS2}}(\mathbf{k}) =
\boldsymbol{\Phi}(\mathbf{k})\boldsymbol{\Phi}(\mathbf{k})^{\mathsf{T}} +
\lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$ for the double-penalty free-knot spline
approximation *FS2* ($\lambda_1 > 0, \lambda_2 > 0$; Section 4, p. 6). -/
def fs2SystemMatrix (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (k : Fin p → ℝ) : Matrix (Fin n_B) (Fin n_B) ℝ :=
  freeKnotSystemMatrix Φ R₁ R₂ lam₁ lam₂ k

@[simp]
theorem fs0SystemMatrix_eq (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ) (k : Fin p → ℝ) :
    fs0SystemMatrix Φ R₁ R₂ k = Φ k * (Φ k)ᵀ := by
  rw [fs0SystemMatrix, freeKnotSystemMatrix_def]
  simp

@[simp]
theorem fs1SystemMatrix_eq (Φ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : (Fin p → ℝ) → Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₂ : ℝ) (k : Fin p → ℝ) :
    fs1SystemMatrix Φ R₁ R₂ lam₂ k = Φ k * (Φ k)ᵀ + lam₂ • R₂ k := by
  rw [fs1SystemMatrix, freeKnotSystemMatrix_def]
  simp

/-- Spectral conditioning progression from *FS0* to *FS1* to *FS2*: for positive semidefinite
penalty matrices $\mathbf{R}_1, \mathbf{R}_2$ and $\lambda_1, \lambda_2 \ge 0$,
$\sigma_{\min}(\mathbf{H}_{\mathrm{FS0}}(\mathbf{k})) \le
  \sigma_{\min}(\mathbf{H}_{\mathrm{FS1}}(\mathbf{k})) \le
  \sigma_{\min}(\mathbf{H}_{\mathrm{FS2}}(\mathbf{k}))$. -/
theorem minEigenvalue_fs0_le_fs1_le_fs2 [NeZero n_B]
    (Φk : Matrix (Fin n_B) (Fin h) ℝ)
    {R₁k R₂k : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁k.PosSemidef) (hR₂ : R₂k.PosSemidef)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    minEigenvalue (doublePenalizedSystemMatrix_isHermitian Φk hR₁.isHermitian hR₂.isHermitian 0 0) ≤
        minEigenvalue
          (doublePenalizedSystemMatrix_isHermitian Φk hR₁.isHermitian hR₂.isHermitian 0 lam₂) ∧
      minEigenvalue
          (doublePenalizedSystemMatrix_isHermitian Φk hR₁.isHermitian hR₂.isHermitian 0 lam₂) ≤
        minEigenvalue
          (doublePenalizedSystemMatrix_isHermitian Φk hR₁.isHermitian hR₂.isHermitian
            lam₁ lam₂) := by
  let hH0 := doublePenalizedSystemMatrix_isHermitian Φk hR₁.isHermitian hR₂.isHermitian 0 0
  let hH1 := doublePenalizedSystemMatrix_isHermitian Φk hR₁.isHermitian hR₂.isHermitian 0 lam₂
  let hH2 := doublePenalizedSystemMatrix_isHermitian Φk hR₁.isHermitian hR₂.isHermitian lam₁ lam₂
  let hPen1 := (hR₁.smul hlam₁).isHermitian
  let hPen2 := (hR₂.smul hlam₂).isHermitian
  have h1_nonneg : 0 ≤ minEigenvalue hPen1 := (hR₁.smul hlam₁).eigenvaluesInc_nonneg _
  have h2_nonneg : 0 ≤ minEigenvalue hPen2 := (hR₂.smul hlam₂).eigenvaluesInc_nonneg _
  have heq1 : doublePenalizedSystemMatrix Φk R₁k R₂k 0 lam₂ =
      doublePenalizedSystemMatrix Φk R₁k R₂k 0 0 + lam₂ • R₂k := by
    rw [doublePenalizedSystemMatrix_def, doublePenalizedSystemMatrix_def]
    simp
  have heq2 : doublePenalizedSystemMatrix Φk R₁k R₂k lam₁ lam₂ =
      doublePenalizedSystemMatrix Φk R₁k R₂k 0 lam₂ + lam₁ • R₁k := by
    rw [doublePenalizedSystemMatrix_def, doublePenalizedSystemMatrix_def, zero_smul, add_zero]
    abel
  have hW1 := hH0.add_eigenvaluesInc_zero_le hPen2 (by rw [← heq1]; exact hH1)
    (by simp [NeZero.pos n_B])
  have hW2 := hH1.add_eigenvaluesInc_zero_le hPen1 (by rw [← heq2]; exact hH2)
    (by simp [NeZero.pos n_B])
  have hcongr1 : (by rw [← heq1]; exact hH1 :
      (doublePenalizedSystemMatrix Φk R₁k R₂k 0 0 + lam₂ • R₂k).IsHermitian).eigenvaluesInc =
      hH1.eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr heq1.symm _ hH1
  have hcongr2 : (by rw [← heq2]; exact hH2 :
      (doublePenalizedSystemMatrix Φk R₁k R₂k 0 lam₂ + lam₁ • R₁k).IsHermitian).eigenvaluesInc =
      hH2.eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr heq2.symm _ hH2
  rw [minEigenvalue_def] at h1_nonneg h2_nonneg
  simp only [minEigenvalue_def]
  rw [hcongr1] at hW1
  rw [hcongr2] at hW2
  exact ⟨by linarith, by linarith⟩

end RegularizationRegimes

/-! ### Section 4.1: Synthetic Benchmark Mean Functions, ISSE, Local ISSE, $df$, and GCV -/

section SyntheticCurvesAndFitMetrics

variable {n_B h n : ℕ}

/-- First synthetic benchmark mean curve on $[0, 5]$ (Section 4.1, line 403):
$y_1(t) = -2 \sin(t - 1) \log(t + 0.5)$. -/
noncomputable def syntheticCurve₁ (t : ℝ) : ℝ :=
  -2 * Real.sin (t - 1) * Real.log (t + 0.5)

/-- Second synthetic benchmark mean curve on $[0, 5]$ (Section 4.1, line 405):
$y_2(t) = 2 \cos(t) \log(t + 0.5)$. -/
noncomputable def syntheticCurve₂ (t : ℝ) : ℝ :=
  2 * Real.cos t * Real.log (t + 0.5)

/-- Third synthetic benchmark mean curve on $[0, 5]$ (Section 4.1, line 407):
$y_3(t) = -0.5 - 0.2 \cos(0.5(t - 1)) t^{1.5} \sqrt{5\sqrt{t} + 0.5}$. -/
noncomputable def syntheticCurve₃ (t : ℝ) : ℝ :=
  -0.5 - 0.2 * Real.cos (0.5 * (t - 1)) * t ^ (1.5 : ℝ) *
    Real.sqrt (5 * Real.sqrt t + 0.5)

/-- Fourth synthetic benchmark mean curve on $[0, 5]$ (Section 4.1, line 408):
$y_4(t) = 1.2 \cos(t) \log(t + 0.5) \sqrt{t + 0.5}$. -/
noncomputable def syntheticCurve₄ (t : ℝ) : ℝ :=
  1.2 * Real.cos t * Real.log (t + 0.5) * Real.sqrt (t + 0.5)

/-- Strict positivity of the shifted argument $t + 0.5 > 0$ and inner radical $5\sqrt{t} + 0.5 > 0$
across the paper's sampling domain $t \in [0, 5]$ (Section 4.1, line 414). -/
theorem synthetic_log_and_sqrt_arg_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 5) :
    0 < t + 0.5 ∧ 0 < 5 * Real.sqrt t + 0.5 := by
  have ht0 : 0 ≤ t := ht.1
  have hsqrt : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `syntheticCurve₁` on the sampling interval $[0, 5]$. -/
theorem continuousOn_syntheticCurve₁ : ContinuousOn syntheticCurve₁ (Set.Icc 0 5) := by
  unfold syntheticCurve₁
  refine ((continuousOn_const.mul
    (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn).mul ?_)
  exact (continuousOn_id.add continuousOn_const).log fun t ht ↦
    (synthetic_log_and_sqrt_arg_pos ht).1.ne'

/-- Continuity of `syntheticCurve₂` on the sampling interval $[0, 5]$. -/
theorem continuousOn_syntheticCurve₂ : ContinuousOn syntheticCurve₂ (Set.Icc 0 5) := by
  unfold syntheticCurve₂
  refine (continuousOn_const.mul Real.continuous_cos.continuousOn).mul ?_
  exact (continuousOn_id.add continuousOn_const).log fun t ht ↦
    (synthetic_log_and_sqrt_arg_pos ht).1.ne'

/-- Continuity of `syntheticCurve₄` on the sampling interval $[0, 5]$. -/
theorem continuousOn_syntheticCurve₄ : ContinuousOn syntheticCurve₄ (Set.Icc 0 5) := by
  unfold syntheticCurve₄
  refine ((continuousOn_const.mul Real.continuous_cos.continuousOn).mul ?_).mul
    (continuousOn_id.add continuousOn_const).sqrt
  exact (continuousOn_id.add continuousOn_const).log fun t ht ↦
    (synthetic_log_and_sqrt_arg_pos ht).1.ne'

/-- Integrated Sum of Squared Errors (ISSE) over an interval $[u, v]$ between true curves
$x_j$ and fitted curves $\hat{x}_j$ (Section 4.1, lines 424–437):
$\mathrm{ISSE}_{[u, v]} = \sum_{j=1}^n \int_u^v (x_j(s) - \hat{x}_j(s))^2\,ds$.
When $[u, v] = [a, b]$ this is the global $\mathrm{ISSE}$; when $[u, v] = [a, t_{\inf}]$ or
$[t_{\sup}, b]$ it gives the local tail errors $\mathrm{ISSE}_{\inf}$ and
$\mathrm{ISSE}_{\sup}$. -/
noncomputable def intervalISSE (u v : ℝ) (x x_hat : Fin n → ℝ → ℝ) : ℝ :=
  ∑ j : Fin n, ∫ s in u..v, (x j s - x_hat j s) ^ 2

theorem intervalISSE_nonneg {u v : ℝ} (huv : u ≤ v) (x x_hat : Fin n → ℝ → ℝ) :
    0 ≤ intervalISSE u v x x_hat :=
  Finset.sum_nonneg fun j _ ↦
    intervalIntegral.integral_nonneg huv fun s _ ↦ sq_nonneg (x j s - x_hat j s)

/-- Additive decomposition of the global $\mathrm{ISSE}$ on $[a, b]$ into the initial-tail error
$\mathrm{ISSE}_{\inf}$ on $[a, t_{\inf}]$, the interior error on $[t_{\inf}, t_{\sup}]$, and the
final-tail error $\mathrm{ISSE}_{\sup}$ on $[t_{\sup}, b]$ (Section 4.1, lines 434–436). -/
theorem intervalISSE_split_tails {a t_inf t_sup b : ℝ}
    (h1 : a ≤ t_inf) (h2 : t_inf ≤ t_sup) (h3 : t_sup ≤ b)
    (x x_hat : Fin n → ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (fun s ↦ (x j s - x_hat j s) ^ 2) (Set.Icc a b)) :
    intervalISSE a t_inf x x_hat + intervalISSE t_inf t_sup x x_hat +
        intervalISSE t_sup b x x_hat =
      intervalISSE a b x x_hat := by
  unfold intervalISSE
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint1 : IntervalIntegrable (fun s ↦ (x j s - x_hat j s) ^ 2) volume a t_inf :=
    ((hcont j).mono (Set.Icc_subset_Icc_right (h2.trans h3))).intervalIntegrable_of_Icc h1
  have hint2 : IntervalIntegrable (fun s ↦ (x j s - x_hat j s) ^ 2) volume t_inf t_sup :=
    ((hcont j).mono (Set.Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
  have hint3 : IntervalIntegrable (fun s ↦ (x j s - x_hat j s) ^ 2) volume t_sup b :=
    ((hcont j).mono (Set.Icc_subset_Icc_left (h1.trans h2))).intervalIntegrable_of_Icc h3
  have hint12 : IntervalIntegrable (fun s ↦ (x j s - x_hat j s) ^ 2) volume a t_sup :=
    hint1.trans hint2
  rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_add_adjacent_intervals hint12 hint3]

/-- Penalized spline smoother (hat) matrix
$\mathbf{S}(\lambda_1, \lambda_2) = \boldsymbol{\Phi}^{\mathsf{T}}
(\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} + \lambda_1 \mathbf{R}_1 +
\lambda_2 \mathbf{R}_2)^{-1}\boldsymbol{\Phi} \in \mathbb{R}^{h \times h}$. -/
noncomputable def smootherMatrix (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ) (lam₁ lam₂ : ℝ) :
    Matrix (Fin h) (Fin h) ℝ :=
  Φᵀ * (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂)⁻¹ * Φ

/-- Effective degrees of freedom $df = \mathrm{tr}(\mathbf{S}(\lambda_1, \lambda_2))$
reported in Tables 1 and 5 (Section 4.1, line 436, and Section 5, line 623). -/
noncomputable def effectiveDegreesOfFreedom (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ) (lam₁ lam₂ : ℝ) : ℝ :=
  Matrix.trace (smootherMatrix Φ R₁ R₂ lam₁ lam₂)

/-- By cyclic trace invariance, in the unpenalized full-row-rank case ($\lambda_1 = \lambda_2 = 0$),
the effective degrees of freedom equal the number of basis functions $n_{\mathcal{B}}$
(matching Table 1 where $n_{\mathcal{B}} = 12$ and $df(\mathrm{FS0}) = 12.0$). -/
theorem effectiveDegreesOfFreedom_zero_penalties {Φ : Matrix (Fin n_B) (Fin h) ℝ}
    (hΦ : Function.Injective Φᵀ.mulVec) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ) :
    effectiveDegreesOfFreedom Φ R₁ R₂ 0 0 = (n_B : ℝ) := by
  have hdet : IsUnit (Φ * Φᵀ).det := (isUnit_det_mul_transpose_iff_injective Φ).mpr hΦ
  unfold effectiveDegreesOfFreedom smootherMatrix
  rw [doublePenalizedSystemMatrix_zero_penalties, Matrix.trace_mul_cycle,
    Matrix.mul_nonsing_inv _ hdet]
  simp [Matrix.trace]

/-- Generalized Cross-Validation (GCV) score (Section 2.1, line 222, and Section 4.1, line 436):
$\mathrm{GCV} = \frac{h^{-1} \|\mathbf{Y} - \hat{\mathbf{Y}}\|_2^2}{(1 - h^{-1} df)^2}$. -/
noncomputable def gcvScore (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) : ℝ :=
  (matrixSqNorm (Y - doublePenalizedFitted Φ Y R₁ R₂ lam₁ lam₂) / (h : ℝ)) /
    (1 - effectiveDegreesOfFreedom Φ R₁ R₂ lam₁ lam₂ / (h : ℝ)) ^ 2

theorem gcvScore_nonneg (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) :
    0 ≤ gcvScore Φ Y R₁ R₂ lam₁ lam₂ :=
  div_nonneg (div_nonneg (matrixSqNorm_nonneg _) (Nat.cast_nonneg h)) (sq_nonneg _)

end SyntheticCurvesAndFitMetrics

/-! ### Section 4.1: Clustering Performance via Rand Index (RI) and Adjusted Rand Index (ARI) -/

section RandAndAdjustedRandIndex

/-- The **Rand Index (RI)** of a clustering pair-count confusion table
$(\mathrm{TP}, \mathrm{TN}, \mathrm{FP}, \mathrm{FN})$ (Section 4.1, p. 10):
$\mathrm{RI} = \frac{\mathrm{TP} + \mathrm{TN}}{\mathrm{TP} + \mathrm{FP} + \mathrm{FN} +
  \mathrm{TN}}$. -/
noncomputable def randIndex (tp tn fp fn : ℝ) : ℝ :=
  (tp + tn) / (tp + fp + fn + tn)

theorem randIndex_def (tp tn fp fn : ℝ) :
    randIndex tp tn fp fn = (tp + tn) / (tp + fp + fn + tn) := rfl

/-- Exact bridge between `randIndex` and canonical `Statistics.binaryAccuracy` from
`PaperLib.Statistics.Classification.ConfusionMetrics`. -/
theorem randIndex_eq_binaryAccuracy (tp tn fp fn : ℝ) :
    randIndex tp tn fp fn = Statistics.binaryAccuracy tp tn fp fn := by
  rw [randIndex_def, Statistics.binaryAccuracy_def]
  ring_nf

/-- For nonnegative pair counts, the Rand index lies in $[0, 1]$ (Section 4.1, line 557). -/
theorem randIndex_mem_Icc {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    randIndex tp tn fp fn ∈ Set.Icc (0 : ℝ) 1 := by
  rw [randIndex_def, Set.mem_Icc]
  refine ⟨div_nonneg (add_nonneg htp htn) (by linarith), ?_⟩
  by_cases h0 : tp + fp + fn + tn = 0
  · rw [h0, div_zero]
    norm_num
  · have hpos : 0 < tp + fp + fn + tn := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    rw [div_le_one hpos]
    linarith

/-- A Rand index of $1$ means the two clusterings agree on all pairs ($\mathrm{FP} = 0$ and
$\mathrm{FN} = 0$; Section 4.1, line 557). -/
theorem randIndex_eq_one_iff {tp tn fp fn : ℝ}
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (htot : 0 < tp + tn + fp + fn) :
    randIndex tp tn fp fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  rw [randIndex_def]
  have hpos : 0 < tp + fp + fn + tn := by linarith
  rw [div_eq_one_iff_eq hpos.ne']
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- A Rand index of $0$ means the two clusterings do not agree on any pair ($\mathrm{TP} = 0$ and
$\mathrm{TN} = 0$; Section 4.1, line 557). -/
theorem randIndex_eq_zero_iff {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (htot : 0 < tp + tn + fp + fn) :
    randIndex tp tn fp fn = 0 ↔ tp = 0 ∧ tn = 0 := by
  rw [randIndex_def]
  have hne : tp + fp + fn + tn ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact ⟨by linarith, by linarith⟩
    · exact absurd h hne
  · rintro ⟨rfl, rfl⟩
    left
    ring

/-- The **Adjusted Rand Index (ARI)** (Section 4.1, p. 10):
$\mathrm{ARI} = \frac{\mathrm{RI} - E[\mathrm{RI}]}{\max(\mathrm{RI}) - E[\mathrm{RI}]}$. -/
noncomputable def adjustedRandIndex (ri expectedRI maxRI : ℝ) : ℝ :=
  (ri - expectedRI) / (maxRI - expectedRI)

theorem adjustedRandIndex_def (ri expectedRI maxRI : ℝ) :
    adjustedRandIndex ri expectedRI maxRI = (ri - expectedRI) / (maxRI - expectedRI) := rfl

/-- At the chance baseline $\mathrm{RI} = E[\mathrm{RI}]$, $\mathrm{ARI} = 0$. -/
@[simp]
theorem adjustedRandIndex_self (expectedRI maxRI : ℝ) :
    adjustedRandIndex expectedRI expectedRI maxRI = 0 := by
  simp [adjustedRandIndex]

/-- At maximal agreement $\mathrm{RI} = \max(\mathrm{RI}) > E[\mathrm{RI}]$, $\mathrm{ARI} = 1$. -/
theorem adjustedRandIndex_max {expectedRI maxRI : ℝ} (h : expectedRI < maxRI) :
    adjustedRandIndex maxRI expectedRI maxRI = 1 :=
  div_self (sub_ne_zero.mpr h.ne')

/-- When $2 E[\mathrm{RI}] - \max(\mathrm{RI}) \le \mathrm{RI} \le \max(\mathrm{RI})$ and
$E[\mathrm{RI}] < \max(\mathrm{RI})$, $\mathrm{ARI} \in [-1, 1]$ (Section 4.1, line 578). -/
theorem adjustedRandIndex_mem_Icc {ri expectedRI maxRI : ℝ}
    (hmax : expectedRI < maxRI)
    (hlow : 2 * expectedRI - maxRI ≤ ri) (hhigh : ri ≤ maxRI) :
    adjustedRandIndex ri expectedRI maxRI ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < maxRI - expectedRI := sub_pos.mpr hmax
  rw [Set.mem_Icc, adjustedRandIndex_def, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of $\mathrm{ARI}$ with respect to $\mathrm{RI}$ whenever
$E[\mathrm{RI}] < \max(\mathrm{RI})$. -/
theorem adjustedRandIndex_strictMono {expectedRI maxRI : ℝ} (hmax : expectedRI < maxRI) :
    StrictMono (fun ri ↦ adjustedRandIndex ri expectedRI maxRI) := by
  intro r₁ r₂ hr
  unfold adjustedRandIndex
  exact div_lt_div_of_pos_right (sub_lt_sub_right hr expectedRI) (sub_pos.mpr hmax)

end RandAndAdjustedRandIndex

/-! ### Section 5: Country Time-Series Standardization -/

section CountryStandardization

variable {T : ℕ}

/-- Standardized daily COVID-19 case series for country $i$ on day $t$ (Section 5, p. 11):
$y_{i, t}^* = \frac{y_{i, t} - \bar{y}_i}{s_i}$, where
$\bar{y}_i = \frac{1}{T}\sum_{t=1}^T y_{i, t}$ is `ProbabilityTheory.sampleMean y` from
`PaperLib.Statistics.Clustering.Standardization`. -/
noncomputable def countryStandardize (y : Fin T → ℝ) (s : ℝ) (t : Fin T) : ℝ :=
  ProbabilityTheory.centerVec y t / s

theorem countryStandardize_def (y : Fin T → ℝ) (s : ℝ) (t : Fin T) :
    countryStandardize y s t = (y t - ProbabilityTheory.sampleMean y) / s := rfl

/-- The standardized series $y_{i, t}^*$ has empirical mean equal to $0$. -/
theorem sampleMean_countryStandardize (y : Fin T → ℝ) (s : ℝ) :
    ProbabilityTheory.sampleMean (countryStandardize y s) = 0 := by
  simp only [ProbabilityTheory.sampleMean_apply, countryStandardize,
    ← Finset.sum_div, ProbabilityTheory.sum_centerVec, zero_div]

/-- When $s > 0$ is the sample standard deviation satisfying
$(T - 1) s^2 = \sum_{t=1}^T (y_t - \bar{y})^2$, the standardized series satisfies
$\sum_{t=1}^T (y_t^*)^2 = T - 1$ (unit sample variance). -/
theorem sum_sq_countryStandardize {y : Fin T → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hvar : ((T : ℝ) - 1) * s ^ 2 = ∑ t : Fin T, (ProbabilityTheory.centerVec y t) ^ 2) :
    ∑ t : Fin T, (countryStandardize y s t) ^ 2 = (T : ℝ) - 1 := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  simp only [countryStandardize, div_pow, ← Finset.sum_div, ← hvar,
    mul_div_cancel_right₀ _ hs2]

end CountryStandardization

/-! ### Section 6: Joint Intended-Domain Non-Vacuity Witnesses -/

section JointIntendedDomainWitnesses

/-- Concrete intended-domain affine-quadratic basis
$\phi : \mathrm{Fin}\, 2 \to \mathbb{R} \to \mathbb{R}$ with $\phi_0(t) = 1 + t$ and
$\phi_1(t) = t^2$ on $[a, b] = [0, 2]$. -/
def witnessBasis : Fin 2 → ℝ → ℝ :=
  ![fun t ↦ 1 + t, fun t ↦ t ^ 2]

/-- Concrete 3-point observation grid $t = (0, 1, 2)$ on $[0, 2]$. -/
def witnessGrid : Fin 3 → ℝ :=
  ![0, 1, 2]

/-- The witness evaluation matrix $\boldsymbol{\Phi} \in \mathbb{R}^{2 \times 3}$ on `witnessGrid`
has full row rank (`Function.Injective Φᵀ.mulVec`). -/
theorem witnessBasis_evalMatrix_injective :
    Function.Injective (basisEvalMatrix witnessBasis witnessGrid)ᵀ.mulVec := by
  intro u v huv
  have h0 : ((basisEvalMatrix witnessBasis witnessGrid)ᵀ *ᵥ u) 0 =
      ((basisEvalMatrix witnessBasis witnessGrid)ᵀ *ᵥ v) 0 := congrFun huv 0
  have h1 : ((basisEvalMatrix witnessBasis witnessGrid)ᵀ *ᵥ u) 1 =
      ((basisEvalMatrix witnessBasis witnessGrid)ᵀ *ᵥ v) 1 := congrFun huv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    basisEvalMatrix_apply, witnessBasis, witnessGrid, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  ext i
  fin_cases i
  · change u 0 = v 0
    linarith
  · change u 1 = v 1
    linarith

/-- Explicit formulas for the first and second iterated derivatives of `witnessBasis`. -/
theorem iteratedDeriv_witnessBasis :
    (∀ t, iteratedDeriv 1 (witnessBasis 0) t = 1) ∧
    (∀ t, iteratedDeriv 1 (witnessBasis 1) t = 2 * t) ∧
    (∀ t, iteratedDeriv 2 (witnessBasis 0) t = 0) ∧
    (∀ t, iteratedDeriv 2 (witnessBasis 1) t = 2) := by
  have hd10 : deriv (fun t : ℝ ↦ 1 + t) = fun _ ↦ 1 := by
    ext t
    simp
  have hd11 : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by
    ext t
    simp
  have hd20 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext t
    exact deriv_const t 1
  have hd21 : deriv (fun t : ℝ ↦ 2 * t) = fun _ ↦ 2 := by
    ext t
    simp
  have h0 : witnessBasis 0 = fun t : ℝ ↦ 1 + t := rfl
  have h1 : witnessBasis 1 = fun t : ℝ ↦ t ^ 2 := rfl
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [h0, iteratedDeriv_one, hd10]
  · rw [h1, iteratedDeriv_one, hd11]
  · rw [h0, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd10, hd20]
  · rw [h1, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd11, hd21]

/-- Both the first-order roughness matrix $\mathbf{R}_1$ and the second-order roughness matrix
$\mathbf{R}_2$ of `witnessBasis` on $[0, 2]$ are positive semidefinite and strictly non-zero. -/
theorem witnessBasis_roughnessMatrices_posSemidef_and_ne_zero :
    (roughnessMatrix 0 2 1 witnessBasis).PosSemidef ∧
    (roughnessMatrix 0 2 2 witnessBasis).PosSemidef ∧
    roughnessMatrix 0 2 1 witnessBasis ≠ 0 ∧
    roughnessMatrix 0 2 2 witnessBasis ≠ 0 := by
  obtain ⟨h10, h11, h20, h21⟩ := iteratedDeriv_witnessBasis
  have hc1 : ∀ i : Fin 2, ContinuousOn (iteratedDeriv 1 (witnessBasis i)) (Set.Icc 0 2) := by
    intro i
    fin_cases i
    · change ContinuousOn (iteratedDeriv 1 (witnessBasis 0)) (Set.Icc 0 2)
      rw [show iteratedDeriv 1 (witnessBasis 0) = fun _ ↦ (1 : ℝ) from funext h10]
      exact continuousOn_const
    · change ContinuousOn (iteratedDeriv 1 (witnessBasis 1)) (Set.Icc 0 2)
      rw [show iteratedDeriv 1 (witnessBasis 1) = fun t ↦ 2 * t from funext h11]
      exact continuousOn_const.mul continuousOn_id
  have hc2 : ∀ i : Fin 2, ContinuousOn (iteratedDeriv 2 (witnessBasis i)) (Set.Icc 0 2) := by
    intro i
    fin_cases i
    · change ContinuousOn (iteratedDeriv 2 (witnessBasis 0)) (Set.Icc 0 2)
      rw [show iteratedDeriv 2 (witnessBasis 0) = fun _ ↦ (0 : ℝ) from funext h20]
      exact continuousOn_const
    · change ContinuousOn (iteratedDeriv 2 (witnessBasis 1)) (Set.Icc 0 2)
      rw [show iteratedDeriv 2 (witnessBasis 1) = fun _ ↦ (2 : ℝ) from funext h21]
      exact continuousOn_const
  refine ⟨roughnessMatrix_posSemidef (by norm_num) 1 hc1,
    roughnessMatrix_posSemidef (by norm_num) 2 hc2, ?_, ?_⟩
  · intro hzero
    have h00 : roughnessMatrix 0 2 1 witnessBasis 0 0 = 0 := by rw [hzero]; rfl
    rw [roughnessMatrix_apply] at h00
    simp_rw [h10] at h00
    norm_num at h00
  · intro hzero
    have h11_entry : roughnessMatrix 0 2 2 witnessBasis 1 1 = 0 := by rw [hzero]; rfl
    rw [roughnessMatrix_apply] at h11_entry
    simp_rw [h21] at h11_entry
    norm_num at h11_entry

/-- **Joint intended-domain non-vacuity witness for Jupp's bijection, free-knot B-splines, double
roughness regularization, and Proposition 1**:
on $[a, b] = [0, 2]$ with unconstrained Jupp knot coordinate $\mathbf{k}_0 = 0 \in \mathbb{R}^1$,
regularization parameters $\lambda_1 = 10^{-3} > 0$ and $\lambda_2 = 10^{-5} > 0$:
1. the inverse Jupp knot $\hat{\tau}_1 = J^{-1}(\mathbf{k}_0)_0 = 1 \in (0, 2)$ is strictly
   ascending and satisfies $J(J^{-1}(\mathbf{k}_0)) = \mathbf{k}_0$;
2. the degree-$1$ free-knot B-spline basis functions on $\mathbf{k}_0$ sum to $1$ on $[0, 2]$;
3. the evaluation matrix $\boldsymbol{\Phi}$ has full row rank and the derivative roughness
   matrices $\mathbf{R}_1, \mathbf{R}_2$ are positive semidefinite and non-zero;
4. the double-penalized system matrix
   $\mathbf{H}(\mathbf{k}_0) = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
   \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$ is symmetric positive definite (`PosDef`),
   the lower spectral bound satisfies $0 < \sigma^-$, and the spectrum satisfies
   $\sigma(\mathbf{H}(\mathbf{k}_0)) \subseteq [\sigma^-, \sigma^+]$. -/
theorem exists_joint_intended_domain_proposition_one_witness :
    ∃ (a b : ℝ) (k₀ : Fin 1 → ℝ)
      (Φ : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 3) ℝ)
      (R₁ R₂ : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (lam₁ lam₂ : ℝ),
      a < b ∧ 0 < lam₁ ∧ 0 < lam₂ ∧
      IsStrictlyAscendingKnots a b (juppInverse a b k₀) ∧
      juppTransform a b (juppInverse a b k₀) = k₀ ∧
      (∀ t ∈ Set.Icc a b, ∑ m : Fin 3, freeKnotBSplineBasis 1 a b k₀ m t = 1) ∧
      Function.Injective (Φ k₀)ᵀ.mulVec ∧
      ∃ (hR₁ : (R₁ k₀).PosSemidef) (hR₂ : (R₂ k₀).PosSemidef),
        R₁ k₀ ≠ 0 ∧ R₂ k₀ ≠ 0 ∧
        (freeKnotSystemMatrix Φ R₁ R₂ lam₁ lam₂ k₀).PosDef ∧
        0 < sigmaMinus (Φ k₀) hR₁.isHermitian hR₂.isHermitian lam₁ lam₂ ∧
        eigenvalueSpectrum
          (doublePenalizedSystemMatrix_isHermitian (Φ k₀) hR₁.isHermitian hR₂.isHermitian
            lam₁ lam₂) ⊆
          Set.Icc (sigmaMinus (Φ k₀) hR₁.isHermitian hR₂.isHermitian lam₁ lam₂)
            (sigmaPlus (Φ k₀) hR₁.isHermitian hR₂.isHermitian lam₁ lam₂) := by
  have hab : (0 : ℝ) < 2 := by norm_num
  let k₀ : Fin 1 → ℝ := 0
  let Φ : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 3) ℝ :=
    fun _ ↦ basisEvalMatrix witnessBasis witnessGrid
  let R₁ : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ roughnessMatrix 0 2 1 witnessBasis
  let R₂ : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ roughnessMatrix 0 2 2 witnessBasis
  obtain ⟨hR₁_psd, hR₂_psd, hR₁_ne, hR₂_ne⟩ :=
    witnessBasis_roughnessMatrices_posSemidef_and_ne_zero
  have hprop1 := proposition_one_posDef_and_spectrum_subset Φ R₁ R₂
    (lam₁ := (1e-3 : ℝ)) (lam₂ := (1e-5 : ℝ)) (by norm_num) (by norm_num) k₀
    witnessBasis_evalMatrix_injective hR₁_psd hR₂_psd
  refine ⟨0, 2, k₀, Φ, R₁, R₂, 1e-3, 1e-5, hab, by norm_num, by norm_num,
    juppInverse_isStrictlyAscendingKnots hab k₀,
    juppTransform_juppInverse hab k₀,
    fun t ht ↦ sum_freeKnotBSplineBasis_eq_one 1 hab k₀ ht,
    witnessBasis_evalMatrix_injective,
    hR₁_psd, hR₂_psd, hR₁_ne, hR₂_ne, hprop1.1,
    sigmaMinus_pos witnessBasis_evalMatrix_injective hR₁_psd hR₂_psd (by norm_num) (by norm_num),
    hprop1.2⟩

end JointIntendedDomainWitnesses

end Papers.arxiv_2407_05159
