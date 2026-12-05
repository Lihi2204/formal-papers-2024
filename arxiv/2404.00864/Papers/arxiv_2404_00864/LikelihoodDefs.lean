module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00864.Defs
public import TauCeti.Probability.Moments.Covariance

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.MultivariateT.Moments

/-!
# Standardized Convolution-$t$ Distributions and Log-Likelihood Building Blocks

This module defines the standardized Student-$t$ and convolution-$t$ laws (for $\nu_k > 2$),
the cluster-additive linear representation, and the exact log-likelihood and score-weight
functions from Hansen and Tong (2024, Sections 3, 4, and 6.2, and the Appendix).

## Main declarations

* `stdScaleFactor`, `stdTOrGaussianMeasure`, `stdConvTBaseMeasure`, `stdConvTMeasure`:
  standardized $t_{n,\nu}^{\mathrm{std}}(m, S)$ and
  $\mathrm{CT}_{\boldsymbol{n},\boldsymbol{\nu}}^{\mathrm{std}}(\mu, \Xi)$ with covariance $S$.
* `stdTOrGaussianPDFReal_eq`, `covMatrix_stdTOrGaussianMeasure`,
  `stdConvTMeasure_eq_convTMeasure`: exact density `(eq:Std-t-density)`, covariance recovery,
  and rescaling reduction to `convTMeasure`.
* `tLogConst`, `convTResponse`, `convTClusterResponse`, `convTWeight`, `convTLogLik`,
  `stdConvTLogLik`: exact log-likelihood `(eq:LLequ)`/`(eq:LogL)` and boundedness of $W_k$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix MatrixOrder BigOperators

namespace Papers.arxiv_2404_00864

/-! ### 1. Standardized Multivariate $t$ and Convolution-$t$ Distributions -/

section StdConvolutionT

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Scaling factor $\sqrt{(\nu - 2) / \nu}$ for standardized $t$ (`1` for Gaussian `ν = ⊤`). -/
def stdScaleFactor (ν : WithTop ℝ) : ℝ :=
  match ν with
  | ⊤ => 1
  | (r : ℝ) => √((r - 2) / r)

@[simp]
theorem stdScaleFactor_top : stdScaleFactor ⊤ = 1 := by
  rfl

@[simp]
theorem stdScaleFactor_coe (r : ℝ) : stdScaleFactor (r : WithTop ℝ) = √((r - 2) / r) := by
  rfl

/-- Standardized multivariate $t$ (or Gaussian) law $t_{n,\nu}^{\mathrm{std}}(m, S)$ with
mean $m$ and covariance $S$ for $\nu > 2$ (`(eq:Std-t-density)`). -/
def stdTOrGaussianMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (ν : WithTop ℝ) :
    Measure (EuclideanSpace ℝ α) :=
  tOrGaussianMeasure m ((stdScaleFactor ν) ^ 2 • S) ν

theorem stdTOrGaussianMeasure_def {α : Type*} [Fintype α] [DecidableEq α]
    (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (ν : WithTop ℝ) :
    stdTOrGaussianMeasure m S ν = tOrGaussianMeasure m ((stdScaleFactor ν) ^ 2 • S) ν := by
  rfl

/-- Standardized convolution-$t$ base law `stdConvTBaseMeasure` with independent
$X_k \sim t_{n_k,\nu_k}^{\mathrm{std}}(0, I_{n_k})$. -/
def stdConvTBaseMeasure (ν : κ → WithTop ℝ) :
    Measure (EuclideanSpace ℝ ((k : κ) × ι k)) :=
  (Measure.pi fun k : κ =>
    stdTOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ) (ν k)).map
      sigmaPackCLE

omit [DecidableEq κ] in
theorem stdConvTBaseMeasure_def (ν : κ → WithTop ℝ) :
    stdConvTBaseMeasure ι ν =
      (Measure.pi fun k : κ =>
        stdTOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ) (ν k)).map
          sigmaPackCLE := by
  rfl

/-- Standardized convolution-$t$ distribution
$\mathrm{CT}_{\boldsymbol{n},\boldsymbol{\nu}}^{\mathrm{std}}(\mu, \Xi)$ (`Section 4`). -/
def stdConvTMeasure {α : Type*}
    (μ : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ) :
    Measure (EuclideanSpace ℝ α) :=
  (stdConvTBaseMeasure ι ν).map fun x => μ + Ξ.toEuclideanLin x

theorem stdConvTMeasure_def {α : Type*}
    (μ : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ) :
    stdConvTMeasure ι μ Ξ ν = (stdConvTBaseMeasure ι ν).map fun x => μ + Ξ.toEuclideanLin x := by
  rfl

/-- Affine standardization representation
$t_{n,\nu}^{\mathrm{std}}(m, S) = \mathrm{Law}(m + \sqrt{(\nu - 2)/\nu}\, Z)$ for
$Z \sim t_{n,\nu}(0, S)$ and $\nu > 2$ (`Convolt.tex:1230, 1250`). -/
theorem stdTOrGaussianMeasure_eq_map {α : Type*} [Fintype α] [DecidableEq α]
    (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosSemidef) {ν : WithTop ℝ}
    (hν : (2 : WithTop ℝ) < ν) :
    stdTOrGaussianMeasure m S ν =
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ α) S ν).map
        fun z => m + stdScaleFactor ν • z := by
  cases ν with
  | top =>
    have h := map_affine_tOrGaussianMeasure (0 : EuclideanSpace ℝ α) hS ⊤
      (1 : Matrix α α ℝ) m
    have hm : (1 : Matrix α α ℝ).toEuclideanLin 0 + m = m := by simp
    have hscale : (1 : Matrix α α ℝ) * S * (1 : Matrix α α ℝ)ᵀ = S := by simp
    rw [stdTOrGaussianMeasure, stdScaleFactor_top, one_pow, one_smul]
    conv_lhs => rw [← hscale, ← hm, ← h]
    congr 1
    funext z
    simp [add_comm]
  | coe r =>
    have hr : 2 < r := WithTop.coe_lt_coe.mp hν
    have hc : 0 ≤ (r - 2) / r := div_nonneg (by linarith) (by linarith)
    have hsq : stdScaleFactor (r : WithTop ℝ) ^ 2 = (r - 2) / r := Real.sq_sqrt hc
    have hscale : (stdScaleFactor (r : WithTop ℝ) • (1 : Matrix α α ℝ)) * S *
        (stdScaleFactor (r : WithTop ℝ) • (1 : Matrix α α ℝ))ᵀ = ((r - 2) / r) • S := by
      simp [smul_smul, Real.mul_self_sqrt hc]
    have h := map_affine_tOrGaussianMeasure (0 : EuclideanSpace ℝ α) hS (r : WithTop ℝ)
      (stdScaleFactor (r : WithTop ℝ) • (1 : Matrix α α ℝ)) m
    have hm :
        (stdScaleFactor (r : WithTop ℝ) • (1 : Matrix α α ℝ)).toEuclideanLin 0 + m = m := by
      simp
    rw [stdTOrGaussianMeasure, hsq]
    conv_lhs => rw [← hscale, ← hm, ← h]
    congr 1
    funext z
    simp [add_comm]

theorem stdTOrGaussianPDFReal_eq {α : Type*} [Fintype α] [DecidableEq α]
    (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosDef) {r : ℝ} (hr : 2 < r)
    (x : EuclideanSpace ℝ α) :
    tOrGaussianPDFReal m ((stdScaleFactor (r : WithTop ℝ)) ^ 2 • S) (r : WithTop ℝ) x =
      Real.Gamma ((r + Fintype.card α) / 2) /
          (Real.Gamma (r / 2) * ((r - 2) * π) ^ ((Fintype.card α : ℝ) / 2) * √S.det) *
        (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / (r - 2)) ^ (-((r + Fintype.card α) / 2)) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hc : 0 < (r - 2) / r := div_pos hr2 hr0
  have hsq : stdScaleFactor (r : WithTop ℝ) ^ 2 = (r - 2) / r := Real.sq_sqrt hc.le
  have hSc : ((stdScaleFactor (r : WithTop ℝ)) ^ 2 • S).PosDef := by
    rw [hsq]
    exact hS.smul hc
  have hdet : √(((r - 2) / r) ^ Fintype.card α * S.det) =
      ((r - 2) / r) ^ ((Fintype.card α : ℝ) / 2) * √S.det := by
    rw [Real.sqrt_mul (pow_nonneg hc.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul hc.le, mul_one_div]
  have hinv : (((r - 2) / r) • S)⁻¹ = ((r - 2) / r)⁻¹ • S⁻¹ := by
    simpa [Units.smul_def] using Matrix.inv_smul' S (Units.mk0 _ hc.ne') hS.det_pos.ne'.isUnit
  rw [tOrGaussianPDFReal_coe,
    TauCeti.Probability.multivariateTPDFReal_of_posDef m hr0 hSc, hsq, Matrix.det_smul, hdet, hinv]
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right]
  have hrp1 : (r * π) ^ ((Fintype.card α : ℝ) / 2) * ((r - 2) / r) ^ ((Fintype.card α : ℝ) / 2) =
      ((r - 2) * π) ^ ((Fintype.card α : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hc.le]
    congr 1
    field_simp
  have hq : ((r - 2) / r)⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / r =
      ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / (r - 2) := by
    field_simp
  rw [hq]
  have hG : 0 < Real.Gamma (r / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hdet_pos : 0 < √S.det := Real.sqrt_pos.mpr hS.det_pos
  have hp1 : 0 < (r * π) ^ ((Fintype.card α : ℝ) / 2) := by positivity
  have hp2 : 0 < ((r - 2) * π) ^ ((Fintype.card α : ℝ) / 2) := by positivity
  rw [← hrp1]
  field_simp

theorem covMatrix_stdTOrGaussianMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosSemidef) {ν : WithTop ℝ}
    (hν : (2 : WithTop ℝ) < ν) :
    TauCeti.covMatrix (stdTOrGaussianMeasure m S ν) = S := by
  cases ν with
  | top =>
    have h1 : stdScaleFactor ⊤ = 1 := rfl
    rw [stdTOrGaussianMeasure, h1, one_pow, one_smul,
      tOrGaussianMeasure_top_of_posSemidef m hS,
      TauCeti.Probability.covMatrix_multivariateGaussian m hS]
  | coe r =>
    have hr : 2 < r := WithTop.coe_lt_coe.mp hν
    have hr0 : 0 < r := by linarith
    have hc : 0 < (r - 2) / r := div_pos (by linarith) hr0
    have hsq : stdScaleFactor (r : WithTop ℝ) ^ 2 = (r - 2) / r := Real.sq_sqrt hc.le
    rw [stdTOrGaussianMeasure, tOrGaussianMeasure_coe, hsq,
      TauCeti.Probability.covMatrix_multivariateTMeasure hr (hS.smul hc.le), smul_smul]
    have h1 : r / (r - 2) * ((r - 2) / r) = 1 := by field_simp
    rw [h1, one_smul]

/-- Reduction of the standardized convolution-$t$ distribution
$\mathrm{CT}_{\boldsymbol{n},\boldsymbol{\nu}}^{\mathrm{std}}(\mu, \Xi)$ to an ordinary
convolution-$t$ distribution with column-scaled loading matrix for $\nu_k > 2$
(`Convolt.tex:1250`). -/
theorem stdConvTMeasure_eq_convTMeasure {α : Type*} [Finite α]
    (μ : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) {ν : κ → WithTop ℝ}
    (hν : ∀ k, (2 : WithTop ℝ) < ν k) :
    stdConvTMeasure ι μ Ξ ν =
      convTMeasure ι μ
        (Ξ * Matrix.blockDiagonal' fun k => stdScaleFactor (ν k) • (1 : Matrix (ι k) (ι k) ℝ))
        ν := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S_mat : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
    Matrix.blockDiagonal' fun k => stdScaleFactor (ν k) • (1 : Matrix (ι k) (ι k) ℝ)
  have hpack : stdConvTBaseMeasure ι ν = (convTBaseMeasure ι ν).map S_mat.toEuclideanLin := by
    let g : (Π k : κ, EuclideanSpace ℝ (ι k)) → (Π k : κ, EuclideanSpace ℝ (ι k)) :=
      fun z k => stdScaleFactor (ν k) • z k
    have hg_meas : Measurable g :=
      Measurable.of_eval fun k =>
        (continuous_const_smul (stdScaleFactor (ν k))).measurable.comp (measurable_pi_apply k)
    have hpi : (Measure.pi fun k : κ =>
          stdTOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) =
        (Measure.pi fun k : κ =>
          tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)).map g := by
      have hprob (k : κ) : IsProbabilityMeasure
          (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) :=
        isProbabilityMeasure_tOrGaussianMeasure _
          (lt_trans (by norm_num : (0 : WithTop ℝ) < 2) (hν k)) Matrix.PosSemidef.one
      have hfam : (fun k : κ =>
          stdTOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) =
          fun k : κ => (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)).map
            (fun z => stdScaleFactor (ν k) • z) := by
        funext k
        rw [stdTOrGaussianMeasure_eq_map 0 Matrix.PosSemidef.one (hν k)]
        simp
      rw [hfam, ← Measure.pi_map_pi fun k =>
        (continuous_const_smul (stdScaleFactor (ν k))).measurable.aemeasurable]
    have hcomm : (sigmaPackCLE (ι := ι) : _ → _) ∘ g =
        S_mat.toEuclideanLin ∘ (sigmaPackCLE (ι := ι) : _ → _) := by
      funext z
      ext ⟨k, i⟩
      simp only [Function.comp_apply, sigmaPackCLE_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, S_mat, g, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨k, i⟩]
      · simp [Matrix.blockDiagonal'_apply_eq]
      · rintro ⟨k', i'⟩ _ hne
        by_cases hk : k' = k
        · subst hk
          have hii' : i ≠ i' := fun h => hne (by subst h; rfl)
          simp [Matrix.blockDiagonal'_apply_eq, hii']
        · simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk)]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [stdConvTBaseMeasure, hpi,
      Measure.map_map (sigmaPackCLE (ι := ι)).continuous.measurable hg_meas, hcomm,
      ← Measure.map_map S_mat.toEuclideanLin.continuous_of_finiteDimensional.measurable
        (sigmaPackCLE (ι := ι)).continuous.measurable,
      ← convTBaseMeasure_def]
  rw [stdConvTMeasure, convTMeasure_def, hpack,
    Measure.map_map (by fun_prop) S_mat.toEuclideanLin.continuous_of_finiteDimensional.measurable]
  congr 1
  funext x
  simp [Matrix.toLpLin_mul_same, S_mat]

end StdConvolutionT

/-! ### 2. Likelihood Building Blocks & Weight Bounds -/

section LogLikelihood

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Normalization log-constant $c(\nu, n) = \log \Gamma((\nu + n)/2) - \log \Gamma(\nu/2) -
\frac{n}{2} \log(\nu \pi)$ from the log-likelihood `(eq:LLequ)` / line 1961. -/
def tLogConst (ν : ℝ) (n : ℕ) : ℝ :=
  Real.log (Real.Gamma ((ν + n) / 2)) - Real.log (Real.Gamma (ν / 2)) -
    (n : ℝ) / 2 * Real.log (ν * π)

theorem tLogConst_def (ν : ℝ) (n : ℕ) :
    tLogConst ν n = Real.log (Real.Gamma ((ν + n) / 2)) - Real.log (Real.Gamma (ν / 2)) -
      (n : ℝ) / 2 * Real.log (ν * π) := by
  rfl

/-- Standardized residual vector $X = \tilde{\Xi}^{-1}(y - \mu)$. -/
@[expose] def convTResponse (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) : EuclideanSpace ℝ ((k : κ) × ι k) :=
  Ξ⁻¹.toEuclideanLin (y - μ)

theorem convTResponse_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTResponse ι μ Ξ y = Ξ⁻¹.toEuclideanLin (y - μ) := by
  rfl

/-- Cluster subvector $X_k = e_k' \tilde{\Xi}^{-1}(y - \mu)$ (`Convolt.tex` line 965 / 1954). -/
def convTClusterResponse (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (k : κ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) : EuclideanSpace ℝ (ι k) :=
  (eBlock (ι := ι) k)ᵀ.toEuclideanLin (convTResponse ι μ Ξ y)

theorem convTClusterResponse_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (k : κ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTClusterResponse ι μ Ξ k y =
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin (convTResponse ι μ Ξ y) := by
  rfl

/-- Score damping weight $W_k = \frac{\nu_k + n_k}{\nu_k + X_k' X_k}$ (`Convolt.tex` line 965). -/
def convTWeight {k : κ} (ν : ℝ) (x : EuclideanSpace ℝ (ι k)) : ℝ :=
  (ν + Fintype.card (ι k)) / (ν + ‖x‖ ^ 2)

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem convTWeight_def {k : κ} (ν : ℝ) (x : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν x = (ν + Fintype.card (ι k)) / (ν + ‖x‖ ^ 2) := by
  rfl

/-- Log-likelihood $\ell(y; \mu, \tilde{\Xi}, \boldsymbol{\nu})$ (`(eq:LLequ)` / line 1959). -/
def convTLogLik (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det +
    ∑ k : κ, (tLogConst (ν k) (Fintype.card (ι k)) -
      ((ν k + Fintype.card (ι k)) / 2) *
        Real.log (1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / ν k))

theorem convTLogLik_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTLogLik ι μ Ξ ν y =
      -(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det +
        ∑ k : κ, (tLogConst (ν k) (Fintype.card (ι k)) -
          ((ν k + Fintype.card (ι k)) / 2) *
            Real.log (1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / ν k)) := by
  rfl

/-- Standardized log-likelihood `(eq:LogL)` for $\nu_k > 2$. -/
def stdConvTLogLik (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det +
    ∑ k : κ, (Real.log (Real.Gamma ((ν k + Fintype.card (ι k)) / 2)) -
      Real.log (Real.Gamma (ν k / 2)) -
      (Fintype.card (ι k) : ℝ) / 2 * Real.log ((ν k - 2) * π) -
      ((ν k + Fintype.card (ι k)) / 2) *
        Real.log (1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / (ν k - 2)))

theorem stdConvTLogLik_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    stdConvTLogLik ι μ Ξ ν y =
      -(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det +
        ∑ k : κ, (Real.log (Real.Gamma ((ν k + Fintype.card (ι k)) / 2)) -
          Real.log (Real.Gamma (ν k / 2)) -
          (Fintype.card (ι k) : ℝ) / 2 * Real.log ((ν k - 2) * π) -
          ((ν k + Fintype.card (ι k)) / 2) *
            Real.log (1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / (ν k - 2))) := by
  rfl

theorem exp_convTLogLik_eq_convTPDFReal (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    Real.exp (convTLogLik ι μ Ξ ν y) =
      convTPDFReal ι μ Ξ (fun k => (ν k : WithTop ℝ)) y := by
  have hdet_sq : (Ξ * Ξᵀ).det = |Ξ.det| ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, sq_abs]
  have hlogdet : Real.exp (-(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det) = |Ξ.det|⁻¹ := by
    rw [hdet_sq, Real.log_pow, Nat.cast_ofNat]
    have harg : -(1 / 2 : ℝ) * (2 * Real.log |Ξ.det|) = -Real.log |Ξ.det| := by ring
    rw [harg, Real.exp_neg, Real.exp_log (abs_pos.mpr hΞ)]
  have hfac (k : κ) :
      Real.exp (tLogConst (ν k) (Fintype.card (ι k)) -
        ((ν k + Fintype.card (ι k)) / 2) *
          Real.log (1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / ν k)) =
        TauCeti.Probability.multivariateTPDFReal 0 1 (ν k) (convTClusterResponse ι μ Ξ k y) := by
    have hνk := hν k
    have hG1 : 0 < Real.Gamma ((ν k + Fintype.card (ι k)) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma (ν k / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hπ : 0 < ν k * π := by positivity
    have hq : 0 ≤ ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 := sq_nonneg _
    have h1q : 0 < 1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / ν k := by positivity
    rw [TauCeti.Probability.multivariateTPDFReal_of_posDef 0 hνk Matrix.PosDef.one]
    simp only [sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, Matrix.det_one, Real.sqrt_one, mul_one]
    rw [tLogConst, sub_eq_add_neg, Real.exp_add, Real.exp_sub, Real.exp_sub,
      Real.exp_log hG1, Real.exp_log hG2, mul_comm ((Fintype.card (ι k) : ℝ) / 2),
      ← Real.rpow_def_of_pos hπ, Real.exp_neg,
      mul_comm ((ν k + Fintype.card (ι k)) / 2), ← Real.rpow_def_of_pos h1q, Real.rpow_neg h1q.le]
    ring
  rw [convTLogLik, Real.exp_add, Real.exp_sum, hlogdet,
    convTPDFReal_of_det_ne_zero ι μ hΞ, convTBasePDFReal_def]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hfac k, tOrGaussianPDFReal_coe, convTClusterResponse, convTResponse]

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem convTWeight_pos {k : κ} {ν : ℝ} (hν : 0 < ν) (x : EuclideanSpace ℝ (ι k)) :
    0 < convTWeight ι ν x := by
  unfold convTWeight
  positivity

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem convTWeight_le {k : κ} {ν : ℝ} (hν : 0 < ν) (x : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν x ≤ (ν + Fintype.card (ι k)) / ν := by
  unfold convTWeight
  gcongr
  linarith [sq_nonneg ‖x‖]

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem convTWeight_mul_norm_sq_le {k : κ} {ν : ℝ} (hν : 0 < ν) (x : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν x * ‖x‖ ^ 2 ≤ ν + Fintype.card (ι k) := by
  unfold convTWeight
  have hden : 0 < ν + ‖x‖ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hn : (0 : ℝ) ≤ (ν + Fintype.card (ι k)) * ν := by positivity
  linarith

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem convTWeight_mul_norm_le {k : κ} {ν : ℝ} (hν : 0 < ν) (x : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν x * ‖x‖ ≤ (ν + Fintype.card (ι k)) / (2 * √ν) := by
  unfold convTWeight
  have hden : 0 < ν + ‖x‖ ^ 2 := by positivity
  have hsq : 2 * √ν * ‖x‖ ≤ ν + ‖x‖ ^ 2 := by
    have h0 : 0 ≤ (√ν - ‖x‖) ^ 2 := sq_nonneg _
    have hs : √ν ^ 2 = ν := Real.sq_sqrt hν.le
    linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by positivity)]
  calc
    (ν + Fintype.card (ι k)) * ‖x‖ * (2 * √ν) =
        (ν + Fintype.card (ι k)) * (2 * √ν * ‖x‖) := by ring
    _ ≤ (ν + Fintype.card (ι k)) * (ν + ‖x‖ ^ 2) := by gcongr

end LogLikelihood

end Papers.arxiv_2404_00864
