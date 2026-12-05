module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v1),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2412_12207.LegendreBasis
public import Papers.arxiv_2412_12207.SpectralCalculus

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Approximate Representation of Fractional Brownian Motion, Error Decomposition, and Cholesky

Formalizes Section 8 (`\label{secSpFBM}`) of Konstantin A. Rybakov, *Spectral Representation and
Simulation of Fractional Brownian Motion* (`arXiv:2412.12207v1`, *Computation* 2025, 13(1), 19):
truncated strong and weak spectral approximations $\tilde B_H$ and $\hat B_H$, non-commutativity of
matrix truncation and multiplication, exact $L^2(\mathbb{T}^2)$ covariance error decomposition
$\varepsilon^2 = \varepsilon_1^2 + \varepsilon_2^2$ via Parseval's identity and orthogonality,
positive semidefiniteness and Cholesky factorization of the truncated covariance spectral
characteristic $\bar S^H = \hat K^H (\hat K^H)^\top$, and an intended-domain non-vacuity check on
canonical Brownian motion and Legendre bases. All results are proved under standard Lean axioms.

## Main declarations

* Strong approximation operator & covariance matrices: `strongApproxKernelMatrix`,
  `approxCovMatrix`, `approxCovMatrix_isSymm`, `approxCovMatrix_posSemidef`,
  `exists_truncMatrix_mul_ne`.
* Finite-rank 2D spectral inversion & Parseval identities: `spectralInv2D`,
  `spectralInv2D_memLp_prod`, `spectralInv2D_inner`, `spectralInv2D_norm_sq`,
  `integral_mul_spectralInv2D`.
* Finite-sum approximate Gaussian processes (strong and weak): `approxProcess`, `approxCovFun`,
  `approxProcess_isGaussianProcess`, `approxProcess_integral_eq_zero`,
  `approxProcess_integral_mul`, `approxProcess_covariance`.
* Exact $L^2(\mathbb{T}^2)$ covariance error decomposition: `fbmCov_sub_trunc_orthogonal`,
  `trunc_error_sq_eq`, `frobeniusNormSq_truncFbmCovMatrix_le`, `trunc_error_closed_form`,
  `approx_diff_error_sq_eq`, `total_cov_error_sq_eq`, `total_cov_error_closed_form`,
  `total_cov_error_sq_ge_trunc_error_sq`, `total_cov_error_ge_trunc_error`.
* Positive semidefiniteness & Cholesky weak approximation: `truncFbmCovMatrix_isSymm`,
  `truncFbmCovMatrix_posSemidef`, `exists_cholesky_truncFbmCovMatrix`,
  `weak_approx_cov_error_sq_eq_trunc_error_sq`, `weak_approx_cov_error_eq_trunc_error`,
  `exists_weak_approx_cholesky`.
* White-noise spectral characteristic independence & non-vacuity: `whiteNoiseSpectralChar_hasLaw`,
  `whiteNoiseSpectralChar_iIndepFun`, `nonvacuity_strong_and_weak_approx`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v1`, published in
*Computation* 2025, 13(1), 19):
* Section 8 (`\label{secSpFBM}`, L873–1047): `\label{eqSpFBMFiniteApprox}`,
  `\label{eqSpFBMFiniteOperApprox}`, `\label{eqSpFBMApprox}`, truncation non-commutativity (L897),
  mean/covariance identities (L935–939), Parseval error decomposition
  $\varepsilon^2 = \varepsilon_1^2 + \varepsilon_2^2$ (L941–972), weak approximation via Cholesky
  decomposition (`\label{eqSpFBMApproxRoot}`, `\label{eqSpFBMFiniteApproxRoot}`, L1030–1040).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2412_12207

/-! ### Strong approximation operator matrix, covariance matrix, and truncation non-commutativity -/

section TruncatedMatrices

/-- Truncated strong-approximation operator matrix $\tilde K^H$ of size $L \times L$
(`\label{eqSpFBMFiniteOperApprox}` and the $H = 1/2$ specialization):
* for $H < 1/2$: $a_H \bar P^{-2H} \bar A^{1/2-H} \bar P^{-(1/2-H)} \bar A^{H-1/2}$,
* for $H = 1/2$: $\bar P^{-1}$,
* for $H > 1/2$: $a_H \bar P^{-1} \bar A^{H-1/2} \bar P^{-(H-1/2)} \bar A^{1/2-H}$. -/
def strongApproxKernelMatrix (T H : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  if H < 1 / 2 then
    fbmConstA H •
      (truncMatrix L (fracIntLeftSpectralChar T (2 * H)) *
        truncMatrix L (mulPowerSpectralChar T (1 / 2 - H)) *
        truncMatrix L (fracIntLeftSpectralChar T (1 / 2 - H)) *
        truncMatrix L (mulPowerSpectralChar T (H - 1 / 2)))
  else if H = 1 / 2 then
    truncMatrix L (fracIntLeftSpectralChar T 1)
  else
    fbmConstA H •
      (truncMatrix L (fracIntLeftSpectralChar T 1) *
        truncMatrix L (mulPowerSpectralChar T (H - 1 / 2)) *
        truncMatrix L (fracIntLeftSpectralChar T (H - 1 / 2)) *
        truncMatrix L (mulPowerSpectralChar T (1 / 2 - H)))

/-- Definitional unfolding of `strongApproxKernelMatrix`. -/
lemma strongApproxKernelMatrix_def (T H : ℝ) (L : ℕ) :
    strongApproxKernelMatrix T H L =
      if H < 1 / 2 then
        fbmConstA H •
          (truncMatrix L (fracIntLeftSpectralChar T (2 * H)) *
            truncMatrix L (mulPowerSpectralChar T (1 / 2 - H)) *
            truncMatrix L (fracIntLeftSpectralChar T (1 / 2 - H)) *
            truncMatrix L (mulPowerSpectralChar T (H - 1 / 2)))
      else if H = 1 / 2 then
        truncMatrix L (fracIntLeftSpectralChar T 1)
      else
        fbmConstA H •
          (truncMatrix L (fracIntLeftSpectralChar T 1) *
            truncMatrix L (mulPowerSpectralChar T (H - 1 / 2)) *
            truncMatrix L (fracIntLeftSpectralChar T (H - 1 / 2)) *
            truncMatrix L (mulPowerSpectralChar T (1 / 2 - H))) := by
  rfl

/-- Explicit branch of `strongApproxKernelMatrix` for `H < 1 / 2`. -/
theorem strongApproxKernelMatrix_lt_half {T H : ℝ} (hH : H < 1 / 2) (L : ℕ) :
    strongApproxKernelMatrix T H L =
      fbmConstA H •
        (truncMatrix L (fracIntLeftSpectralChar T (2 * H)) *
          truncMatrix L (mulPowerSpectralChar T (1 / 2 - H)) *
          truncMatrix L (fracIntLeftSpectralChar T (1 / 2 - H)) *
          truncMatrix L (mulPowerSpectralChar T (H - 1 / 2))) := by
  rw [strongApproxKernelMatrix_def]; simp only [hH, ↓reduceIte]

/-- Explicit branch of `strongApproxKernelMatrix` for `H = 1 / 2`. -/
theorem strongApproxKernelMatrix_half (T : ℝ) (L : ℕ) :
    strongApproxKernelMatrix T (1 / 2) L = truncMatrix L (fracIntLeftSpectralChar T 1) := by
  rw [strongApproxKernelMatrix_def]; simp only [lt_irrefl, ↓reduceIte]

/-- Explicit branch of `strongApproxKernelMatrix` for `1 / 2 < H`. -/
theorem strongApproxKernelMatrix_gt_half {T H : ℝ} (hH : 1 / 2 < H) (L : ℕ) :
    strongApproxKernelMatrix T H L =
      fbmConstA H •
        (truncMatrix L (fracIntLeftSpectralChar T 1) *
          truncMatrix L (mulPowerSpectralChar T (H - 1 / 2)) *
          truncMatrix L (fracIntLeftSpectralChar T (H - 1 / 2)) *
          truncMatrix L (mulPowerSpectralChar T (1 / 2 - H))) := by
  rw [strongApproxKernelMatrix_def]; simp only [not_lt_of_gt hH, ne_of_gt hH, ↓reduceIte]

/-- Approximate covariance spectral characteristic matrix $\tilde S = K K^\top$. -/
def approxCovMatrix {L : ℕ} (K : Matrix (Fin L) (Fin L) ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  K * Kᵀ

/-- Definitional unfolding of `approxCovMatrix`. -/
lemma approxCovMatrix_def {L : ℕ} (K : Matrix (Fin L) (Fin L) ℝ) :
    approxCovMatrix K = K * Kᵀ := by rfl

/-- Entry evaluation of `approxCovMatrix`. -/
@[simp]
lemma approxCovMatrix_apply {L : ℕ} (K : Matrix (Fin L) (Fin L) ℝ) (i j : Fin L) :
    approxCovMatrix K i j = ∑ k : Fin L, K i k * K j k := by
  rw [approxCovMatrix_def, Matrix.mul_apply]; rfl

/-- `approxCovMatrix K = K * Kᵀ` is symmetric. -/
theorem approxCovMatrix_isSymm {L : ℕ} (K : Matrix (Fin L) (Fin L) ℝ) :
    (approxCovMatrix K).IsSymm := by
  rw [approxCovMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `approxCovMatrix K = K * Kᵀ` is positive semidefinite. -/
theorem approxCovMatrix_posSemidef {L : ℕ} (K : Matrix (Fin L) (Fin L) ℝ) :
    (approxCovMatrix K).PosSemidef := by
  rw [approxCovMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose K

/-- **Truncation does not commute with infinite matrix multiplication** (`\bar C \ne \bar A \bar B`
in general): there exist infinite matrices $A, B : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ and a
truncation order $L$ such that $\overline{AB} \neq \bar A \bar B$. -/
theorem exists_truncMatrix_mul_ne :
    ∃ (A B : ℕ → ℕ → ℝ) (L : ℕ),
      truncMatrix L (fun i j ↦ ∑' r, A i r * B r j) ≠ truncMatrix L A * truncMatrix L B := by
  let A : ℕ → ℕ → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : ℕ → ℕ → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, 1, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0
  have hlhs : truncMatrix 1 (fun i j ↦ ∑' r, A i r * B r j) 0 0 = 1 := by
    simp only [truncMatrix_apply, Fin.val_zero]
    have hfun : (fun r : ℕ ↦ A 0 r * B r 0) = fun r : ℕ ↦ if r = 1 then (1 : ℝ) else 0 := by
      ext r; by_cases hr : r = 1 <;> simp [A, B, hr]
    rw [hfun, tsum_ite_eq]
  have hrhs : (truncMatrix 1 A * truncMatrix 1 B) 0 0 = 0 := by
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, truncMatrix_apply,
      truncMatrix_apply]
    simp [A, B]
  rw [hlhs, hrhs] at h00; norm_num at h00

end TruncatedMatrices

/-! ### Finite-rank 2D spectral inversion and Parseval identities -/

section SpectralInv2D

private lemma basisProd_memLp {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (i j : ℕ) :
    MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ q i p.1 * q j p.2) 2 ((timeMeasure T).prod (timeMeasure T)) := by
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ q i p.1 * q j p.2)
      ((timeMeasure T).prod (timeMeasure T)) :=
    (Lp.aestronglyMeasurable (q i)).comp_fst.mul (Lp.aestronglyMeasurable (q j)).comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  have hsq : (fun p : ℝ≥0 × ℝ≥0 ↦ (q i p.1 * q j p.2) ^ 2) =
      fun p : ℝ≥0 × ℝ≥0 ↦ (q i p.1) ^ 2 * (q j p.2) ^ 2 := funext fun _ ↦ mul_pow _ _ 2
  rw [hsq]
  exact (Lp.memLp (q i)).integrable_sq.mul_prod (Lp.memLp (q j)).integrable_sq

private lemma integral_basis_mul {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (i j : ℕ) :
    ∫ t, q i t * q j t ∂(timeMeasure T) = if i = j then 1 else 0 := by
  have horth : ⟪q i, q j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.mp q.orthonormal i j
  rw [← horth, L2.inner_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integral_basisProd_mul {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (i₁ j₁ i₂ j₂ : ℕ) :
    ∫ p : ℝ≥0 × ℝ≥0, (q i₁ p.1 * q j₁ p.2) * (q i₂ p.1 * q j₂ p.2)
        ∂((timeMeasure T).prod (timeMeasure T)) =
      (if i₁ = i₂ then 1 else 0) * (if j₁ = j₂ then 1 else 0) := by
  have hrew : (fun p : ℝ≥0 × ℝ≥0 ↦ (q i₁ p.1 * q j₁ p.2) * (q i₂ p.1 * q j₂ p.2)) =
      fun p : ℝ≥0 × ℝ≥0 ↦ (q i₁ p.1 * q i₂ p.1) * (q j₁ p.2 * q j₂ p.2) :=
    funext fun _ ↦ by ring
  rw [hrew, MeasureTheory.integral_prod_mul (f := fun t ↦ q i₁ t * q i₂ t)
      (g := fun τ ↦ q j₁ τ * q j₂ τ),
    integral_basis_mul, integral_basis_mul]

/-- Finite-rank two-dimensional inverse spectral transform
$(\mathbb{S}^{-1}[M])(t, \tau) = \sum_{i,j=0}^{L-1} M_{ij}\,q(i, t)\,q(j, \tau)$ relative to an
orthonormal basis `q` of `Lp ℝ 2 (timeMeasure T)`. -/
def spectralInv2D {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) (t τ : ℝ≥0) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, M i j * (q i t * q j τ)

/-- Definitional unfolding of `spectralInv2D`. -/
lemma spectralInv2D_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    spectralInv2D q M = fun t τ ↦ ∑ i : Fin L, ∑ j : Fin L, M i j * (q i t * q j τ) := by rfl

/-- Evaluation of `spectralInv2D`. -/
@[simp]
lemma spectralInv2D_apply {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) (t τ : ℝ≥0) :
    spectralInv2D q M t τ = ∑ i : Fin L, ∑ j : Fin L, M i j * (q i t * q j τ) := by rfl

/-- Linearity (subtraction) of `spectralInv2D` in the coefficient matrix. -/
theorem spectralInv2D_sub {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {L : ℕ} (M₁ M₂ : Matrix (Fin L) (Fin L) ℝ) (t τ : ℝ≥0) :
    spectralInv2D q (M₁ - M₂) t τ = spectralInv2D q M₁ t τ - spectralInv2D q M₂ t τ := by
  simp only [spectralInv2D_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Square-integrability of `spectralInv2D q M` on `(timeMeasure T).prod (timeMeasure T)`. -/
theorem spectralInv2D_memLp_prod {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ spectralInv2D q M p.1 p.2) 2
      ((timeMeasure T).prod (timeMeasure T)) := by
  simp only [spectralInv2D_apply]
  exact memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
    (basisProd_memLp q i.1 j.1).const_mul (M i j)

/-- **Two-dimensional Parseval inner product** for finite-rank spectral inversions:
$\int_{\mathbb{T}^2} \mathbb{S}^{-1}[M_1]\,\mathbb{S}^{-1}[M_2] =
\sum_{i,j} (M_1)_{ij} (M_2)_{ij}$. -/
theorem spectralInv2D_inner {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {L : ℕ} (M₁ M₂ : Matrix (Fin L) (Fin L) ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0, spectralInv2D q M₁ p.1 p.2 * spectralInv2D q M₂ p.1 p.2
        ∂((timeMeasure T).prod (timeMeasure T)) =
      ∑ i : Fin L, ∑ j : Fin L, M₁ i j * M₂ i j := by
  set μ := (timeMeasure T).prod (timeMeasure T)
  have hexpand :
      (fun p : ℝ≥0 × ℝ≥0 ↦ spectralInv2D q M₁ p.1 p.2 * spectralInv2D q M₂ p.1 p.2) =
        fun p ↦ ∑ i₁ : Fin L, ∑ j₁ : Fin L, ∑ i₂ : Fin L, ∑ j₂ : Fin L,
          (M₁ i₁ j₁ * M₂ i₂ j₂) * ((q i₁.1 p.1 * q j₁.1 p.2) * (q i₂.1 p.1 * q j₂.1 p.2)) := by
    ext p
    simp only [spectralInv2D_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  have hint_term : ∀ i₁ j₁ i₂ j₂ : Fin L,
      Integrable (fun p : ℝ≥0 × ℝ≥0 ↦
        (M₁ i₁ j₁ * M₂ i₂ j₂) * ((q i₁.1 p.1 * q j₁.1 p.2) * (q i₂.1 p.1 * q j₂.1 p.2))) μ :=
    fun i₁ j₁ i₂ j₂ ↦
      ((basisProd_memLp q i₁.1 j₁.1).integrable_mul (basisProd_memLp q i₂.1 j₂.1)).const_mul _
  rw [hexpand, integral_finsetSum _ fun i₁ _ ↦
    integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
      integrable_finsetSum _ fun j₂ _ ↦ hint_term i₁ j₁ i₂ j₂]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [integral_finsetSum _ fun j₁ _ ↦
    integrable_finsetSum _ fun i₂ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint_term i₁ j₁ i₂ j₂]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [integral_finsetSum _ fun i₂ _ ↦
    integrable_finsetSum _ fun j₂ _ ↦ hint_term i₁ j₁ i₂ j₂]
  have hinner : ∀ i₂ : Fin L,
      ∫ p : ℝ≥0 × ℝ≥0,
        (∑ j₂ : Fin L, (M₁ i₁ j₁ * M₂ i₂ j₂) *
          ((q i₁.1 p.1 * q j₁.1 p.2) * (q i₂.1 p.1 * q j₂.1 p.2))) ∂μ =
        if i₁ = i₂ then M₁ i₁ j₁ * M₂ i₁ j₁ else 0 := fun i₂ ↦ by
    rw [integral_finsetSum _ fun j₂ _ ↦ hint_term i₁ j₁ i₂ j₂]
    have hterm : ∀ j₂ : Fin L,
        ∫ p : ℝ≥0 × ℝ≥0, (M₁ i₁ j₁ * M₂ i₂ j₂) *
            ((q i₁.1 p.1 * q j₁.1 p.2) * (q i₂.1 p.1 * q j₂.1 p.2)) ∂μ =
          if j₁ = j₂ then (if i₁ = i₂ then M₁ i₁ j₁ * M₂ i₁ j₁ else 0) else 0 := fun j₂ ↦ by
      rw [integral_const_mul, integral_basisProd_mul]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi; subst hj; simp
      · subst hi; simp [hj, Fin.val_ne_of_ne hj]
      · subst hj; simp [hi, Fin.val_ne_of_ne hi]
      · simp [hj, Fin.val_ne_of_ne hi, Fin.val_ne_of_ne hj]
    simp_rw [hterm]; simp
  simp_rw [hinner]; simp

/-- **Two-dimensional Parseval norm identity** for `spectralInv2D`:
$\|\mathbb{S}^{-1}[M]\|_{L^2(\mathbb{T}^2)}^2 = \|M\|_F^2$. -/
theorem spectralInv2D_norm_sq {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0, (spectralInv2D q M p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T)) =
      frobeniusNormSq M := by
  have hsq : (fun p : ℝ≥0 × ℝ≥0 ↦ (spectralInv2D q M p.1 p.2) ^ 2) =
      fun p ↦ spectralInv2D q M p.1 p.2 * spectralInv2D q M p.1 p.2 := funext fun _ ↦ sq _
  rw [hsq, spectralInv2D_inner, frobeniusNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm

/-- Inner product of any $k \in L^2(\mathbb{T}^2)$ against a finite-rank spectral inversion
$\mathbb{S}^{-1}[M]$ equals $\sum_{i,j} M_{ij}\,\Phi_{ij}(k)$. -/
theorem integral_mul_spectralInv2D {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {k : ℝ≥0 → ℝ≥0 → ℝ}
    (hk : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2) 2 ((timeMeasure T).prod (timeMeasure T)))
    {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0, k p.1 p.2 * spectralInv2D q M p.1 p.2
        ∂((timeMeasure T).prod (timeMeasure T)) =
      ∑ i : Fin L, ∑ j : Fin L, M i j * spectralChar2D q k i.1 j.1 := by
  set μ := (timeMeasure T).prod (timeMeasure T)
  have hexpand : (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2 * spectralInv2D q M p.1 p.2) =
      fun p ↦ ∑ i : Fin L, ∑ j : Fin L, M i j * (q i.1 p.1 * q j.1 p.2 * k p.1 p.2) := by
    ext p
    simp only [spectralInv2D_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_term : ∀ i j : Fin L,
      Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ M i j * (q i.1 p.1 * q j.1 p.2 * k p.1 p.2)) μ :=
    fun i j ↦ ((basisProd_memLp q i.1 j.1).integrable_mul hk).const_mul (M i j)
  rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_term i j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, spectralChar2D_def]

end SpectralInv2D

/-! ### Finite-sum approximate Gaussian processes (strong and weak) -/

section ApproxProcess

/-- Finite-sum approximate stochastic process
$\tilde B(t, \omega) = \sum_{i=0}^{L-1} \bigl(\sum_{j=0}^{L-1} K_{ij} V_j(\omega)\bigr) b_i(t)$
representing both the strong approximation (`\label{eqSpFBMApprox}`, `\label{eqSpFBMFiniteApprox}`)
and the weak approximation (`\label{eqSpFBMApproxRoot}`, `\label{eqSpFBMFiniteApproxRoot}`). -/
def approxProcess {Ω : Type*} {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (K : Matrix (Fin L) (Fin L) ℝ)
    (V : Fin L → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin L, (∑ j : Fin L, K i j * V j ω) * b i t

/-- Definitional unfolding of `approxProcess`. -/
lemma approxProcess_def {Ω : Type*} {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (K : Matrix (Fin L) (Fin L) ℝ)
    (V : Fin L → Ω → ℝ) :
    approxProcess b K V =
      fun t ω ↦ ∑ i : Fin L, (∑ j : Fin L, K i j * V j ω) * b i t := by rfl

/-- Evaluation of `approxProcess`. -/
@[simp]
lemma approxProcess_apply {Ω : Type*} {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (K : Matrix (Fin L) (Fin L) ℝ)
    (V : Fin L → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    approxProcess b K V t ω = ∑ i : Fin L, (∑ j : Fin L, K i j * V j ω) * b i t := by rfl

/-- Finite-rank approximate covariance kernel
$\tilde R(t, \tau) = \sum_{i,j=0}^{L-1} S_{ij}\,b_i(t)\,b_j(\tau)$. -/
def approxCovFun {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (S : Matrix (Fin L) (Fin L) ℝ) (t τ : ℝ≥0) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, S i j * (b i t * b j τ)

/-- Definitional unfolding of `approxCovFun`. -/
lemma approxCovFun_def {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (S : Matrix (Fin L) (Fin L) ℝ) :
    approxCovFun b S = fun t τ ↦ ∑ i : Fin L, ∑ j : Fin L, S i j * (b i t * b j τ) := by rfl

/-- Evaluation of `approxCovFun`. -/
@[simp]
lemma approxCovFun_apply {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (S : Matrix (Fin L) (Fin L) ℝ) (t τ : ℝ≥0) :
    approxCovFun b S t τ = ∑ i : Fin L, ∑ j : Fin L, S i j * (b i t * b j τ) := by rfl

private lemma hasLaw_stdNormal_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ ω, X ω ∂P = 0 := by
  have h1 : ∫ ω, X ω ∂P = ∫ x, x ∂(P.map X) :=
    (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
  rw [h1, hX.map_eq, integral_id_gaussianReal]

private lemma hasLaw_stdNormal_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ ω, X ω * X ω ∂P = 1 := by
  have h1 : ∫ ω, X ω * X ω ∂P = ∫ x, x * x ∂(P.map X) :=
    (integral_map hX.aemeasurable (measurable_id.mul measurable_id).aestronglyMeasurable).symm
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  rw [variance_eq_integral (memLp_id_gaussianReal' 2 (by norm_num)).aemeasurable] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  rw [h1, hX.map_eq]
  simpa only [sq] using hvar

private lemma iid_stdNormal_integral_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {V : Fin L → Ω → ℝ} (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P)
    (hV_indep : iIndepFun V P) (j₁ j₂ : Fin L) :
    ∫ ω, V j₁ ω * V j₂ ω ∂P = if j₁ = j₂ then 1 else 0 := by
  by_cases h : j₁ = j₂
  · subst h; simp [hasLaw_stdNormal_integral_sq (hV_law j₁)]
  · have hind : IndepFun (V j₁) (V j₂) P := hV_indep.indepFun h
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      hind.integral_fun_mul_eq_mul_integral (hV_law j₁).aemeasurable.aestronglyMeasurable
        (hV_law j₂).aemeasurable.aestronglyMeasurable,
      hasLaw_stdNormal_integral_eq_zero (hV_law j₁), zero_mul]

/-- The finite-sum approximate process `approxProcess b K V` driven by i.i.d. standard normal
random variables `V` is a Gaussian process (Section 8, L935). -/
theorem approxProcess_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (K : Matrix (Fin L) (Fin L) ℝ)
    {V : Fin L → Ω → ℝ} (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P)
    (hV_indep : iIndepFun V P) :
    IsGaussianProcess (approxProcess b K V) P := by
  have hV_joint : HasGaussianLaw (fun ω ↦ (V · ω)) P :=
    hV_indep.hasGaussianLaw fun j ↦ (hV_law j).hasGaussianLaw
  have hV_proc : IsGaussianProcess V P := by
    refine ⟨fun I ↦ ?_⟩
    let R : (Fin L → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun v i ↦ v i.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact hV_joint.map R.toContinuousLinearMap
  refine hV_proc.of_isGaussianProcess fun t ↦ ?_
  let F : (Finset.univ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : Fin L, (∑ j : Fin L, K i j * v ⟨j, Finset.mem_univ j⟩) * b i t
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  exact ⟨Finset.univ, F.toContinuousLinearMap, fun _ ↦ rfl⟩

/-- The finite-sum approximate process `approxProcess b K V` has zero expectation
($\mathbb{E}[\tilde B(t)] = 0$, Section 8, L937). -/
theorem approxProcess_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (K : Matrix (Fin L) (Fin L) ℝ)
    {V : Fin L → Ω → ℝ} (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) (t : ℝ≥0) :
    ∫ ω, approxProcess b K V t ω ∂P = 0 := by
  have hV_int : ∀ j, Integrable (V j) P := fun j ↦ (hV_law j).hasGaussianLaw.integrable
  have hinner_int : ∀ i : Fin L, Integrable (fun ω ↦ (∑ j : Fin L, K i j * V j ω) * b i t) P :=
    fun i ↦ (integrable_finsetSum _ fun j _ ↦ (hV_int j).const_mul (K i j)).mul_const (b i t)
  simp only [approxProcess_apply]
  rw [integral_finsetSum _ fun i _ ↦ hinner_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_mul_const, integral_finsetSum _ fun j _ ↦ (hV_int j).const_mul (K i j)]
  have h0 : ∑ j : Fin L, ∫ ω, K i j * V j ω ∂P = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_const_mul, hasLaw_stdNormal_integral_eq_zero (hV_law j), mul_zero]
  rw [h0, zero_mul]

/-- Second-moment / product-expectation formula for `approxProcess b K V`:
$\mathbb{E}[\tilde B(t)\tilde B(\tau)] = \tilde R(t, \tau)$ with $\tilde S = K K^\top$
(Section 8, L892 & L937). -/
theorem approxProcess_integral_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (K : Matrix (Fin L) (Fin L) ℝ)
    {V : Fin L → Ω → ℝ} (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P)
    (hV_indep : iIndepFun V P) (t τ : ℝ≥0) :
    ∫ ω, approxProcess b K V t ω * approxProcess b K V τ ω ∂P =
      approxCovFun b (approxCovMatrix K) t τ := by
  have hV_l2 : ∀ j, MemLp (V j) 2 P := fun j ↦ (hV_law j).hasGaussianLaw.memLp_two
  have hint : ∀ i₁ i₂ j₁ j₂ : Fin L,
      Integrable (fun ω ↦
        (K i₁ j₁ * K i₂ j₂ * (b i₁ t * b i₂ τ)) * (V j₁ ω * V j₂ ω)) P :=
    fun i₁ i₂ j₁ j₂ ↦ ((hV_l2 j₁).integrable_mul (hV_l2 j₂)).const_mul _
  have hexpand : (fun ω ↦ approxProcess b K V t ω * approxProcess b K V τ ω) =
      fun ω ↦ ∑ i₁ : Fin L, ∑ i₂ : Fin L, ∑ j₁ : Fin L, ∑ j₂ : Fin L,
        (K i₁ j₁ * K i₂ j₂ * (b i₁ t * b i₂ τ)) * (V j₁ ω * V j₂ ω) := by
    ext ω
    simp only [approxProcess_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [hexpand, approxCovFun_apply, integral_finsetSum _ fun i₁ _ ↦
    integrable_finsetSum _ fun i₂ _ ↦ integrable_finsetSum _ fun j₁ _ ↦
      integrable_finsetSum _ fun j₂ _ ↦ hint i₁ i₂ j₁ j₂]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [integral_finsetSum _ fun i₂ _ ↦
    integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint i₁ i₂ j₁ j₂]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint i₁ i₂ j₁ j₂,
    approxCovMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [integral_finsetSum _ fun j₂ _ ↦ hint i₁ i₂ j₁ j₂]
  have hterm : ∀ j₂ : Fin L,
      ∫ ω, (K i₁ j₁ * K i₂ j₂ * (b i₁ t * b i₂ τ)) * (V j₁ ω * V j₂ ω) ∂P =
        if j₁ = j₂ then K i₁ j₁ * K i₂ j₁ * (b i₁ t * b i₂ τ) else 0 := fun j₂ ↦ by
    rw [integral_const_mul, iid_stdNormal_integral_mul hV_law hV_indep j₁ j₂]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h]
  simp_rw [hterm]; simp

/-- Covariance function of `approxProcess b K V` equals `approxCovFun b (approxCovMatrix K)`:
$\mathrm{Cov}(\tilde B(t), \tilde B(\tau)) = \sum_{i,j} (K K^\top)_{ij}\,b_i(t)\,b_j(\tau)$
(Section 8, L892 & L937). -/
theorem approxProcess_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} (b : ℕ → ℝ≥0 → ℝ) (K : Matrix (Fin L) (Fin L) ℝ)
    {V : Fin L → Ω → ℝ} (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P)
    (hV_indep : iIndepFun V P) (t τ : ℝ≥0) :
    cov[approxProcess b K V t, approxProcess b K V τ; P] =
      approxCovFun b (approxCovMatrix K) t τ := by
  have hgp := approxProcess_isGaussianProcess b K hV_law hV_indep
  rw [covariance_eq_sub (hgp.hasGaussianLaw_eval t).memLp_two
      (hgp.hasGaussianLaw_eval τ).memLp_two,
    approxProcess_integral_eq_zero b K hV_law t,
    approxProcess_integral_eq_zero b K hV_law τ, mul_zero, sub_zero]
  simp only [Pi.mul_apply]
  exact approxProcess_integral_mul b K hV_law hV_indep t τ

end ApproxProcess

/-! ### Exact $L^2(\mathbb{T}^2)$ covariance approximation error decomposition -/

section ErrorDecomposition

/-- **Orthogonality condition** (Section 8, L961): for any `L × L` matrix `M`, the truncation
residual $R_H - \bar R_H$ is orthogonal in $L^2(\mathbb{T}^2)$ to $\mathbb{S}^{-1}[M]$. -/
theorem fbmCov_sub_trunc_orthogonal {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H)
    {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0,
        (fbmCov H p.1 p.2 -
          spectralInv2D q (truncMatrix L (fbmCovSpectralChar q H)) p.1 p.2) *
          spectralInv2D q M p.1 p.2
        ∂((timeMeasure T).prod (timeMeasure T)) = 0 := by
  set μ := (timeMeasure T).prod (timeMeasure T)
  set Sbar := truncMatrix L (fbmCovSpectralChar q H)
  have hR := fbmCov_memLp_prod T hH0
  have hSbar := spectralInv2D_memLp_prod q Sbar
  have hM := spectralInv2D_memLp_prod q M
  have h1 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ fbmCov H p.1 p.2 * spectralInv2D q M p.1 p.2) μ :=
    hR.integrable_mul hM
  have h2 : Integrable
      (fun p : ℝ≥0 × ℝ≥0 ↦ spectralInv2D q Sbar p.1 p.2 * spectralInv2D q M p.1 p.2) μ :=
    hSbar.integrable_mul hM
  have hsub :
      (fun p : ℝ≥0 × ℝ≥0 ↦ (fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) *
        spectralInv2D q M p.1 p.2) =
        fun p ↦ fbmCov H p.1 p.2 * spectralInv2D q M p.1 p.2 -
          spectralInv2D q Sbar p.1 p.2 * spectralInv2D q M p.1 p.2 :=
    funext fun _ ↦ sub_mul _ _ _
  rw [hsub, integral_sub h1 h2, integral_mul_spectralInv2D q hR M, spectralInv2D_inner q Sbar M,
    sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Sbar]; rw [truncMatrix_apply, fbmCovSpectralChar_def, mul_comm]

/-- **Truncation error squared $\varepsilon_1^2$** (Section 8, L949):
$\|R_H - \bar R_H\|_{L^2(\mathbb{T}^2)}^2 = \|R_H\|_{L^2(\mathbb{T}^2)}^2 - \|\bar S^H\|_F^2$. -/
theorem trunc_error_sq_eq {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {H : ℝ} (hH0 : 0 < H) (L : ℕ) :
    ∫ p : ℝ≥0 × ℝ≥0,
        (fbmCov H p.1 p.2 -
          spectralInv2D q (truncMatrix L (fbmCovSpectralChar q H)) p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T)) =
      (∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T))) -
        frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H)) := by
  set μ := (timeMeasure T).prod (timeMeasure T)
  set Sbar := truncMatrix L (fbmCovSpectralChar q H)
  have hR := fbmCov_memLp_prod T hH0
  have hSbar := spectralInv2D_memLp_prod q Sbar
  have h1 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (fbmCov H p.1 p.2) ^ 2) μ := hR.integrable_sq
  have h2 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ 2 * (fbmCov H p.1 p.2 * spectralInv2D q Sbar p.1 p.2))
      μ := (hR.integrable_mul hSbar).const_mul 2
  have h12 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (fbmCov H p.1 p.2) ^ 2 -
      2 * (fbmCov H p.1 p.2 * spectralInv2D q Sbar p.1 p.2)) μ := h1.sub h2
  have h3 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (spectralInv2D q Sbar p.1 p.2) ^ 2) μ :=
    hSbar.integrable_sq
  have hexpand :
      (fun p : ℝ≥0 × ℝ≥0 ↦ (fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) ^ 2) =
        fun p ↦ ((fbmCov H p.1 p.2) ^ 2 -
          2 * (fbmCov H p.1 p.2 * spectralInv2D q Sbar p.1 p.2)) +
          (spectralInv2D q Sbar p.1 p.2) ^ 2 := funext fun _ ↦ by ring
  have hcross : ∫ p : ℝ≥0 × ℝ≥0, fbmCov H p.1 p.2 * spectralInv2D q Sbar p.1 p.2 ∂μ =
      frobeniusNormSq Sbar := by
    rw [integral_mul_spectralInv2D q hR Sbar, frobeniusNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Sbar]; rw [truncMatrix_apply, fbmCovSpectralChar_def, sq]
  rw [hexpand, integral_add h12 h3, integral_sub h1 h2, integral_const_mul, hcross,
    spectralInv2D_norm_sq q Sbar]
  ring

/-- **Bessel's inequality** for the truncated covariance spectral characteristic:
$\|\bar S^H\|_F^2 \le \|R_H\|_{L^2(\mathbb{T}^2)}^2$. -/
theorem frobeniusNormSq_truncFbmCovMatrix_le {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H) (L : ℕ) :
    frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H)) ≤
      ∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T)) := by
  have hnn : 0 ≤ ∫ p : ℝ≥0 × ℝ≥0,
      (fbmCov H p.1 p.2 -
        spectralInv2D q (truncMatrix L (fbmCovSpectralChar q H)) p.1 p.2) ^ 2
      ∂((timeMeasure T).prod (timeMeasure T)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [trunc_error_sq_eq q hH0 L] at hnn; linarith

/-- **Closed-form truncation error $\varepsilon_1$** (Section 8, L949 & L971):
$\varepsilon_1 = \sqrt{\|R_H\|_{L^2(\mathbb{T}^2)}^2 - \|\bar S^H\|_F^2}$ with the explicit
Appendix formula for $\|R_H\|_{L^2(\mathbb{T}^2)}^2$. -/
theorem trunc_error_closed_form {T : ℝ≥0} (hT : 0 < T)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H) (L : ℕ) :
    Real.sqrt (∫ p : ℝ≥0 × ℝ≥0,
        (fbmCov H p.1 p.2 -
          spectralInv2D q (truncMatrix L (fbmCovSpectralChar q H)) p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T))) =
      Real.sqrt (((T : ℝ) ^ (4 * H + 2) / 4) *
          ((4 * H + 3) / ((2 * H + 1) * (4 * H + 1)) -
            4 * (Real.Gamma (2 * H + 1)) ^ 2 / Real.Gamma (4 * H + 3)) -
        frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H))) := by
  rw [trunc_error_sq_eq q hH0 L, fbmCov_prod_integral_sq hT hH0]

/-- **Inaccuracy error squared $\varepsilon_2^2$** (Section 8, L958):
$\|\mathbb{S}^{-1}[M_1] - \mathbb{S}^{-1}[M_2]\|_{L^2(\mathbb{T}^2)}^2 = \|M_1 - M_2\|_F^2$. -/
theorem approx_diff_error_sq_eq {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {L : ℕ} (M₁ M₂ : Matrix (Fin L) (Fin L) ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0, (spectralInv2D q M₁ p.1 p.2 - spectralInv2D q M₂ p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T)) =
      frobeniusNormSq (M₁ - M₂) := by
  have hsub : (fun p : ℝ≥0 × ℝ≥0 ↦ (spectralInv2D q M₁ p.1 p.2 - spectralInv2D q M₂ p.1 p.2) ^ 2) =
      fun p ↦ (spectralInv2D q (M₁ - M₂) p.1 p.2) ^ 2 :=
    funext fun p ↦ by rw [spectralInv2D_sub]
  rw [hsub, spectralInv2D_norm_sq]

/-- **Inaccuracy error $\varepsilon_2$** (Section 8, L958):
$\|\mathbb{S}^{-1}[M_1] - \mathbb{S}^{-1}[M_2]\|_{L^2(\mathbb{T}^2)} = \|M_1 - M_2\|_F$. -/
theorem approx_diff_error_eq_frobeniusNorm {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {L : ℕ}
    (M₁ M₂ : Matrix (Fin L) (Fin L) ℝ) :
    Real.sqrt (∫ p : ℝ≥0 × ℝ≥0, (spectralInv2D q M₁ p.1 p.2 - spectralInv2D q M₂ p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T))) =
      frobeniusNorm (M₁ - M₂) := by
  rw [approx_diff_error_sq_eq, frobeniusNorm_def]

/-- **Pythagorean total covariance error decomposition $\varepsilon^2 = \varepsilon_1^2 +
\varepsilon_2^2$** (Section 8, L963 & L967): for any `L × L` approximation matrix `Stilde`,
$$\|R_H - \tilde R_H\|_{L^2(\mathbb{T}^2)}^2
  = \bigl(\|R_H\|_{L^2(\mathbb{T}^2)}^2 - \|\bar S^H\|_F^2\bigr)
    + \|\bar S^H - \tilde S^H\|_F^2.$$ -/
theorem total_cov_error_sq_eq {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {H : ℝ} (hH0 : 0 < H) {L : ℕ} (Stilde : Matrix (Fin L) (Fin L) ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2 - spectralInv2D q Stilde p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T)) =
      ((∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T))) -
        frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H))) +
        frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H) - Stilde) := by
  set μ := (timeMeasure T).prod (timeMeasure T)
  set Sbar := truncMatrix L (fbmCovSpectralChar q H)
  have hu : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) 2 μ :=
    (fbmCov_memLp_prod T hH0).sub (spectralInv2D_memLp_prod q Sbar)
  have hv : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ spectralInv2D q (Sbar - Stilde) p.1 p.2) 2 μ :=
    spectralInv2D_memLp_prod q (Sbar - Stilde)
  have h1 : Integrable
      (fun p : ℝ≥0 × ℝ≥0 ↦ (fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) ^ 2) μ :=
    hu.integrable_sq
  have h2 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦
      2 * ((fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) *
        spectralInv2D q (Sbar - Stilde) p.1 p.2)) μ := (hu.integrable_mul hv).const_mul 2
  have h12 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦
      (fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) ^ 2 +
        2 * ((fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) *
          spectralInv2D q (Sbar - Stilde) p.1 p.2)) μ := h1.add h2
  have h3 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (spectralInv2D q (Sbar - Stilde) p.1 p.2) ^ 2) μ :=
    hv.integrable_sq
  have hexpand : (fun p : ℝ≥0 × ℝ≥0 ↦ (fbmCov H p.1 p.2 - spectralInv2D q Stilde p.1 p.2) ^ 2) =
      fun p ↦ ((fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) ^ 2 +
        2 * ((fbmCov H p.1 p.2 - spectralInv2D q Sbar p.1 p.2) *
          spectralInv2D q (Sbar - Stilde) p.1 p.2)) +
        (spectralInv2D q (Sbar - Stilde) p.1 p.2) ^ 2 := by
    ext p; rw [spectralInv2D_sub]; ring
  rw [hexpand, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    fbmCov_sub_trunc_orthogonal q hH0 (Sbar - Stilde), mul_zero, add_zero,
    trunc_error_sq_eq q hH0 L, spectralInv2D_norm_sq q (Sbar - Stilde)]

/-- **Closed-form total covariance error $\varepsilon$** (Section 8, L967–972):
$\varepsilon = \sqrt{\|R_H\|_{L^2(\mathbb{T}^2)}^2 - \|\bar S^H\|_F^2
  + \|\bar S^H - \tilde S^H\|_F^2}$ with the Appendix closed form for $\|R_H\|_{L^2}^2$. -/
theorem total_cov_error_closed_form {T : ℝ≥0} (hT : 0 < T)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H)
    {L : ℕ} (Stilde : Matrix (Fin L) (Fin L) ℝ) :
    Real.sqrt (∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2 - spectralInv2D q Stilde p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T))) =
      Real.sqrt ((((T : ℝ) ^ (4 * H + 2) / 4) *
          ((4 * H + 3) / ((2 * H + 1) * (4 * H + 1)) -
            4 * (Real.Gamma (2 * H + 1)) ^ 2 / Real.Gamma (4 * H + 3)) -
          frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H))) +
        frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H) - Stilde)) := by
  rw [total_cov_error_sq_eq q hH0 Stilde, fbmCov_prod_integral_sq hT hH0]

/-- **Comparison $\varepsilon^2 \ge \varepsilon_1^2$** (Section 8, L1040): the squared covariance
error of any `L × L` approximation matrix is at least the squared truncation error. -/
theorem total_cov_error_sq_ge_trunc_error_sq {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H)
    {L : ℕ} (Stilde : Matrix (Fin L) (Fin L) ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0,
        (fbmCov H p.1 p.2 -
          spectralInv2D q (truncMatrix L (fbmCovSpectralChar q H)) p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T)) ≤
      ∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2 - spectralInv2D q Stilde p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T)) := by
  rw [trunc_error_sq_eq q hH0 L, total_cov_error_sq_eq q hH0 Stilde]
  linarith [frobeniusNormSq_nonneg (truncMatrix L (fbmCovSpectralChar q H) - Stilde)]

/-- **Comparison $\varepsilon \ge \varepsilon_1$** (Section 8, L1040): the $L^2(\mathbb{T}^2)$
covariance approximation error is at least the truncation error $\varepsilon_1$ for every
`H > 0`, `L : ℕ`, and `Stilde : Matrix (Fin L) (Fin L) ℝ`. -/
theorem total_cov_error_ge_trunc_error {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H)
    {L : ℕ} (Stilde : Matrix (Fin L) (Fin L) ℝ) :
    Real.sqrt (∫ p : ℝ≥0 × ℝ≥0,
        (fbmCov H p.1 p.2 -
          spectralInv2D q (truncMatrix L (fbmCovSpectralChar q H)) p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T))) ≤
      Real.sqrt (∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2 - spectralInv2D q Stilde p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T))) :=
  Real.sqrt_le_sqrt (total_cov_error_sq_ge_trunc_error_sq q hH0 Stilde)

end ErrorDecomposition

/-! ### Positive semidefiniteness of $\bar S^H$ and Cholesky weak approximation -/

section CholeskyWeakApprox

/-- Symmetry of the two-dimensional spectral characteristic `fbmCovSpectralChar q H`. -/
theorem fbmCovSpectralChar_symm {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {H : ℝ} (hH0 : 0 < H) (i j : ℕ) :
    fbmCovSpectralChar q H i j = fbmCovSpectralChar q H j i := by
  rw [prop_fbmCovSpectralChar q hH0 i j, prop_fbmCovSpectralChar q hH0 j i]; ring

/-- The truncated covariance spectral characteristic $\bar S^H$ is symmetric. -/
theorem truncFbmCovMatrix_isSymm {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {H : ℝ} (hH0 : 0 < H) (L : ℕ) :
    (truncMatrix L (fbmCovSpectralChar q H)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, truncMatrix_apply]
  exact fbmCovSpectralChar_symm q hH0 j.1 i.1

private lemma ae_le_T_timeMeasure (T : ℝ≥0) : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), t ≤ T := by
  rw [ae_iff]
  have hmeas : MeasurableSet {t : ℝ≥0 | ¬ t ≤ T} :=
    (measurableSet_le measurable_id measurable_const).compl
  rw [timeMeasure_apply T hmeas]
  have hsub : {t : ℝ≥0 | ¬ t ≤ T} ∩ Ioc (0 : ℝ≥0) T = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
    rintro ⟨hnot, _, hle⟩
    exact hnot hle
  rw [hsub, Set.image_empty, measure_empty]

private lemma aestronglyMeasurable_continuous_process_fst {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX_meas : ∀ t : ℝ≥0, AEMeasurable (X t) P) (hX_cont : ∀ ω : Ω, Continuous (X · ω)) :
    AEStronglyMeasurable (fun p : Ω × (ℝ≥0 × ℝ≥0) ↦ X p.2.1 p.1)
      (P.prod ((timeMeasure T).prod (timeMeasure T))) := by
  set μ := (timeMeasure T).prod (timeMeasure T)
  let N (n : ℕ) : ℕ := ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ + 1
  let approx (n : ℕ) (p : Ω × (ℝ≥0 × ℝ≥0)) : ℝ :=
    ∑ k ∈ Finset.range (N n),
      (if ⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ = k then (1 : ℝ) else 0) *
        X ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) p.1
  have hmeas_approx : ∀ n, AEStronglyMeasurable (approx n) (P.prod μ) := fun n ↦ by
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    have hfl : Measurable (fun p : Ω × (ℝ≥0 × ℝ≥0) ↦ ⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊) :=
      Nat.measurable_floor.comp
        (measurable_const.mul (measurable_coe_nnreal_real.comp
          (measurable_fst.comp measurable_snd)))
    have h1 : Measurable (fun p : Ω × (ℝ≥0 × ℝ≥0) ↦
        if ⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ = k then (1 : ℝ) else 0) :=
      Measurable.ite (hfl (measurableSet_singleton k)) measurable_const measurable_const
    exact h1.aestronglyMeasurable.mul (hX_meas _).aestronglyMeasurable.comp_fst
  have hae_le : ∀ᵐ p : Ω × (ℝ≥0 × ℝ≥0) ∂(P.prod μ), p.2.1 ≤ T :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_le_T_timeMeasure T))
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas_approx ?_
  filter_upwards [hae_le] with p hp
  have hval : ∀ n : ℕ, approx n p =
      X ((⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)) p.1 := fun n ↦ by
    have hmem : ⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ ∈ Finset.range (N n) := by
      rw [Finset.mem_range]
      have hle : ⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ ≤ ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp) (by positivity))
      dsimp only [N]; omega
    simp only [approx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hmem, ↓reduceIte]
  simp_rw [hval]
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1))
      Filter.atTop (nhds p.2.1) := by
    rw [← NNReal.tendsto_coe]
    have hdist : ∀ n : ℕ,
        |(((⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) - (p.2.1 : ℝ)| ≤
          1 / ((n : ℝ) + 1) := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl1 : (⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * (p.2.1 : ℝ) :=
        Nat.floor_le (by positivity)
      have hfl2 : ((n : ℝ) + 1) * (p.2.1 : ℝ) < (⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hhi : (⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) ≤ (p.2.1 : ℝ) :=
        (div_le_iff₀ hn).mpr (by linarith)
      have hlo : (p.2.1 : ℝ) - 1 / ((n : ℝ) + 1) ≤
          (⌊((n : ℝ) + 1) * (p.2.1 : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]; linarith
      push_cast; rw [abs_le]; constructor <;> linarith
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp h0) ε hε
      refine ⟨M, fun n hn ↦ ?_⟩
      have h1 := hM n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at h1
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hdist n) h1
  exact (hX_cont p.1).continuousAt.tendsto.comp htend

private lemma aestronglyMeasurable_continuous_process_snd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX_meas : ∀ t : ℝ≥0, AEMeasurable (X t) P) (hX_cont : ∀ ω : Ω, Continuous (X · ω)) :
    AEStronglyMeasurable (fun p : Ω × (ℝ≥0 × ℝ≥0) ↦ X p.2.2 p.1)
      (P.prod ((timeMeasure T).prod (timeMeasure T))) := by
  set μ := (timeMeasure T).prod (timeMeasure T)
  have hmp : MeasurePreserving (fun p : Ω × (ℝ≥0 × ℝ≥0) ↦ (p.1, p.2.swap))
      (P.prod μ) (P.prod μ) :=
    (MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := timeMeasure T)
      (ν := timeMeasure T))
  exact (aestronglyMeasurable_continuous_process_fst hX_meas hX_cont).comp_measurePreserving hmp

/-- **Positive semidefiniteness of $\bar S^H$** (Section 8, L1038): for every $0 < H \le 1$,
horizon $T \ge 0$, orthonormal basis `q` of `Lp ℝ 2 (timeMeasure T)`, and truncation order $L$,
the truncated covariance spectral characteristic $\bar S^H$ is positive semidefinite. -/
theorem truncFbmCovMatrix_posSemidef {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (L : ℕ) :
    (truncMatrix L (fbmCovSpectralChar q H)).PosSemidef := by
  obtain ⟨P, hP, X, hX, hcont, _, _⟩ := exists_continuous_isFractionalBrownianMotion hH0 hH1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact truncFbmCovMatrix_isSymm q hH0 L
  set μ := (timeMeasure T).prod (timeMeasure T)
  let φ : ℝ≥0 → ℝ := fun t ↦ ∑ i : Fin L, x i * q i.1 t
  have hφ_l2 : MemLp φ 2 (timeMeasure T) :=
    memLp_finsetSum _ fun i _ ↦ (Lp.memLp (q i.1)).const_mul (x i)
  have hφ_int : Integrable φ (timeMeasure T) := hφ_l2.integrable one_le_two
  have hφ_prod_l2 : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ φ p.1 * φ p.2) 2 μ := by
    have hm : AEStronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ φ p.1 * φ p.2) μ :=
      hφ_l2.aestronglyMeasurable.comp_fst.mul hφ_l2.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq hm]
    have hsq : (fun p : ℝ≥0 × ℝ≥0 ↦ (φ p.1 * φ p.2) ^ 2) =
        fun p : ℝ≥0 × ℝ≥0 ↦ (φ p.1) ^ 2 * (φ p.2) ^ 2 := funext fun _ ↦ mul_pow _ _ 2
    rw [hsq]
    exact hφ_l2.integrable_sq.mul_prod hφ_l2.integrable_sq
  have hX_l2 : ∀ t : ℝ≥0, MemLp (X t) 2 P := fun t ↦
    (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hX_mul_eq : ∀ s t : ℝ≥0, ∫ ω, X s ω * X t ω ∂P = fbmCov H s t := fun s t ↦ by
    have hcov := hX.covariance_eval s t
    rw [covariance_eq_sub (hX_l2 s) (hX_l2 t), hX.integral_eval s, hX.integral_eval t,
      mul_zero, sub_zero] at hcov
    exact hcov
  have hX_sq_eq : ∀ t : ℝ≥0, ∫ ω, (X t ω) ^ 2 ∂P = (t : ℝ) ^ (2 * H) := fun t ↦ by
    have h := hX_mul_eq t t
    rw [fbmCov_self hH0.ne'] at h
    simpa only [sq] using h
  let F : (ℝ≥0 → ℝ) × (ℝ≥0 × ℝ≥0) → ℝ := fun p ↦ (φ p.2.1 * φ p.2.2) * (X p.2.1 p.1 * X p.2.2 p.1)
  have hF_meas : AEStronglyMeasurable F (P.prod μ) :=
    (hφ_prod_l2.aestronglyMeasurable.comp_snd).mul
      ((aestronglyMeasurable_continuous_process_fst hX.aemeasurable hcont).mul
        (aestronglyMeasurable_continuous_process_snd hX.aemeasurable hcont))
  have hF_int : Integrable F (P.prod μ) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨.of_forall fun p ↦ show Integrable (fun ω ↦ F (ω, p)) P from
        ((hX_l2 p.1).integrable_mul (hX_l2 p.2)).const_mul (φ p.1 * φ p.2), ?_⟩
    have hdom : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (T : ℝ) ^ (2 * H) * (|φ p.1| * |φ p.2|)) μ :=
      (hφ_int.abs.mul_prod hφ_int.abs).const_mul _
    refine hdom.mono'
      ((hF_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right') ?_
    have hae1 : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂μ, p.1 ≤ T :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_le_T_timeMeasure T)
    have hae2 : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂μ, p.2 ≤ T :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_le_T_timeMeasure T)
    filter_upwards [hae1, hae2] with p hp1 hp2
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hpt : ∀ ω, ‖F (ω, p)‖ ≤
        (|φ p.1| * |φ p.2|) * ((1 / 2 : ℝ) * ((X p.1 ω) ^ 2 + (X p.2 ω) ^ 2)) := fun ω ↦ by
      simp only [F, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [sq_nonneg (|X p.1 ω| - |X p.2 ω|), sq_abs (X p.1 ω), sq_abs (X p.2 ω)]
    have hint_lhs : Integrable (fun ω ↦ ‖F (ω, p)‖) P :=
      (show Integrable (fun ω ↦ F (ω, p)) P from
        ((hX_l2 p.1).integrable_mul (hX_l2 p.2)).const_mul (φ p.1 * φ p.2)).norm
    have hint_rhs : Integrable (fun ω ↦
        (|φ p.1| * |φ p.2|) * ((1 / 2 : ℝ) * ((X p.1 ω) ^ 2 + (X p.2 ω) ^ 2))) P :=
      (((hX_l2 p.1).integrable_sq.add (hX_l2 p.2).integrable_sq).const_mul _).const_mul _
    have hle1 := integral_mono hint_lhs hint_rhs hpt
    rw [integral_const_mul, integral_const_mul,
      integral_add (hX_l2 p.1).integrable_sq (hX_l2 p.2).integrable_sq,
      hX_sq_eq p.1, hX_sq_eq p.2] at hle1
    have h1 : (p.1 : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr hp1) (by positivity)
    have h2 : (p.2 : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr hp2) (by positivity)
    calc ∫ ω, ‖F (ω, p)‖ ∂P
        ≤ |φ p.1| * |φ p.2| * ((1 / 2 : ℝ) * ((p.1 : ℝ) ^ (2 * H) + (p.2 : ℝ) ^ (2 * H))) := hle1
      _ ≤ |φ p.1| * |φ p.2| * ((1 / 2 : ℝ) * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H))) := by
          gcongr
      _ = (T : ℝ) ^ (2 * H) * (|φ p.1| * |φ p.2|) := by ring
  have hquad : star x ⬝ᵥ (truncMatrix L (fbmCovSpectralChar q H) *ᵥ x) =
      ∫ p : ℝ≥0 × ℝ≥0, φ p.1 * φ p.2 * fbmCov H p.1 p.2 ∂μ := by
    have hexpand : (fun p : ℝ≥0 × ℝ≥0 ↦ φ p.1 * φ p.2 * fbmCov H p.1 p.2) =
        fun p ↦ ∑ i : Fin L, ∑ j : Fin L,
          (x i * x j) * (q i.1 p.1 * q j.1 p.2 * fbmCov H p.1 p.2) := by
      ext p
      simp only [φ]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij : ∀ i j : Fin L,
        Integrable (fun p : ℝ≥0 × ℝ≥0 ↦
          (x i * x j) * (q i.1 p.1 * q j.1 p.2 * fbmCov H p.1 p.2)) μ :=
      fun i j ↦ ((basisProd_memLp q i.1 j.1).integrable_mul (fbmCov_memLp_prod T hH0)).const_mul _
    rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec, truncMatrix_apply,
      fbmCovSpectralChar_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, spectralChar2D_def]; ring
  rw [hquad]
  have hfub1 : ∫ p : ℝ≥0 × ℝ≥0, φ p.1 * φ p.2 * fbmCov H p.1 p.2 ∂μ =
      ∫ p : ℝ≥0 × ℝ≥0, ∫ ω, F (ω, p) ∂P ∂μ :=
    integral_congr_ae (.of_forall fun p ↦ by simp only [F, integral_const_mul, hX_mul_eq])
  have hfub2 : ∫ p : ℝ≥0 × ℝ≥0, ∫ ω, F (ω, p) ∂P ∂μ =
      ∫ ω, ∫ p : ℝ≥0 × ℝ≥0, F (ω, p) ∂μ ∂P := by
    rw [← integral_prod_symm _ hF_int, integral_prod _ hF_int]
  have hsq : ∀ ω : ℝ≥0 → ℝ, ∫ p : ℝ≥0 × ℝ≥0, F (ω, p) ∂μ =
      (∫ t, φ t * X t ω ∂(timeMeasure T)) ^ 2 := fun ω ↦ by
    have hrew : (fun p : ℝ≥0 × ℝ≥0 ↦ F (ω, p)) =
        fun p ↦ (φ p.1 * X p.1 ω) * (φ p.2 * X p.2 ω) := funext fun _ ↦ by simp only [F]; ring
    rw [hrew, MeasureTheory.integral_prod_mul (f := fun t ↦ φ t * X t ω)
        (g := fun τ ↦ φ τ * X τ ω), sq]
  rw [hfub1, hfub2]
  simp_rw [hsq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Cholesky factorization for weak approximation** (`\label{eqSpFBMApproxRoot}`,
`\label{eqSpFBMFiniteApproxRoot}`, Section 8, L1038): for every $0 < H \le 1$, horizon $T \ge 0$,
orthonormal basis `q`, and truncation order $L$, there exists a lower-triangular matrix
$\hat K^H$ with nonnegative diagonal entries such that $\bar S^H = \hat K^H (\hat K^H)^\top$. -/
theorem exists_cholesky_truncFbmCovMatrix {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (L : ℕ) :
    ∃ K_hat : Matrix (Fin L) (Fin L) ℝ,
      K_hat.IsLowerTriangular ∧ (∀ i, 0 ≤ K_hat i i) ∧
        truncMatrix L (fbmCovSpectralChar q H) = K_hat * K_hatᵀ :=
  (truncFbmCovMatrix_posSemidef q hH0 hH1 L).exists_isLowerTriangular_mul_transpose_self

/-- **Weak approximation squared covariance error equals $\varepsilon_1^2$** (Section 8,
L1030–1039): if $\bar S^H = \hat K^H (\hat K^H)^\top$, then the squared $L^2(\mathbb{T}^2)$
covariance error of the weak approximation equals the pure truncation error $\varepsilon_1^2$. -/
theorem weak_approx_cov_error_sq_eq_trunc_error_sq {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H)
    {L : ℕ} {K_hat : Matrix (Fin L) (Fin L) ℝ}
    (hK : truncMatrix L (fbmCovSpectralChar q H) = K_hat * K_hatᵀ) :
    ∫ p : ℝ≥0 × ℝ≥0,
        (fbmCov H p.1 p.2 - spectralInv2D q (approxCovMatrix K_hat) p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T)) =
      (∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T))) -
        frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H)) := by
  rw [approxCovMatrix_def, ← hK, trunc_error_sq_eq q hH0 L]

/-- **Weak approximation covariance error equals $\varepsilon_1$** (Section 8, L1030–1039). -/
theorem weak_approx_cov_error_eq_trunc_error {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H)
    {L : ℕ} {K_hat : Matrix (Fin L) (Fin L) ℝ}
    (hK : truncMatrix L (fbmCovSpectralChar q H) = K_hat * K_hatᵀ) :
    Real.sqrt (∫ p : ℝ≥0 × ℝ≥0,
        (fbmCov H p.1 p.2 - spectralInv2D q (approxCovMatrix K_hat) p.1 p.2) ^ 2
        ∂((timeMeasure T).prod (timeMeasure T))) =
      Real.sqrt ((∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2) ^ 2
          ∂((timeMeasure T).prod (timeMeasure T))) -
        frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H))) := by
  rw [weak_approx_cov_error_sq_eq_trunc_error_sq q hH0 hK]

/-- **Bundled weak-approximation theorem** (Section 8, `\label{eqSpFBMApproxRoot}`–L1040):
given any $0 < H \le 1$, orthonormal basis `q`, continuous basis representatives `b`, and i.i.d.
standard normal vector `V`, there exists a lower-triangular Cholesky factor $\hat K^H$ with
nonnegative diagonal such that the weak approximation $\hat B_H = \mathrm{approxProcess}\ b\ \hat
K^H\ V$ is a centered Gaussian process with exact truncated covariance
$\bar R_H(t, \tau) = \sum_{i,j} \bar S_{ij}^H b_i(t) b_j(\tau)$ and $L^2(\mathbb{T}^2)$ error
$\varepsilon_1$. -/
theorem exists_weak_approx_cholesky {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (b : ℕ → ℝ≥0 → ℝ) {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) {L : ℕ}
    {V : Fin L → Ω → ℝ} (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P)
    (hV_indep : iIndepFun V P) :
    ∃ K_hat : Matrix (Fin L) (Fin L) ℝ,
      K_hat.IsLowerTriangular ∧ (∀ i, 0 ≤ K_hat i i) ∧
        truncMatrix L (fbmCovSpectralChar q H) = K_hat * K_hatᵀ ∧
        IsGaussianProcess (approxProcess b K_hat V) P ∧
        (∀ t, ∫ ω, approxProcess b K_hat V t ω ∂P = 0) ∧
        (∀ t τ, cov[approxProcess b K_hat V t, approxProcess b K_hat V τ; P] =
          approxCovFun b (truncMatrix L (fbmCovSpectralChar q H)) t τ) ∧
        Real.sqrt (∫ p : ℝ≥0 × ℝ≥0,
            (fbmCov H p.1 p.2 - spectralInv2D q (approxCovMatrix K_hat) p.1 p.2) ^ 2
            ∂((timeMeasure T).prod (timeMeasure T))) =
          Real.sqrt ((∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2) ^ 2
              ∂((timeMeasure T).prod (timeMeasure T))) -
            frobeniusNormSq (truncMatrix L (fbmCovSpectralChar q H))) := by
  obtain ⟨K_hat, htri, hdiag, hfac⟩ := exists_cholesky_truncFbmCovMatrix q hH0 hH1 L
  refine ⟨K_hat, htri, hdiag, hfac,
    approxProcess_isGaussianProcess b K_hat hV_law hV_indep,
    approxProcess_integral_eq_zero b K_hat hV_law,
    fun t τ ↦ ?_,
    weak_approx_cov_error_eq_trunc_error q hH0 hfac⟩
  rw [approxProcess_covariance b K_hat hV_law hV_indep t τ, approxCovMatrix_def, ← hfac]

end CholeskyWeakApprox

/-! ### White-noise spectral characteristic independence and intended-domain non-vacuity -/

section NonVacuity

/-- Each white-noise spectral coordinate $\mathcal{V}_i = \int_{\mathbb{T}} q(i, t)\,dB(t)$ has
standard normal law $\mathcal{N}(0, 1)$. -/
theorem whiteNoiseSpectralChar_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (i : ℕ) :
    HasLaw (whiteNoiseSpectralChar hB T q i) (gaussianReal 0 1) P := by
  rw [whiteNoiseSpectralChar_def]
  have hnorm : ‖q i‖₊ = 1 := by ext; exact q.orthonormal.1 i
  simpa only [hnorm, one_pow] using hB.hasLaw_wienerIntegralL2 T (q i)

private lemma whiteNoiseSpectralChar_hasGaussianLaw_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (L : ℕ) :
    HasGaussianLaw (fun ω (j : Fin L) ↦ whiteNoiseSpectralChar hB T q j.1 ω) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have haemeas : AEMeasurable (fun ω (j : Fin L) ↦ whiteNoiseSpectralChar hB T q j.1 ω) P :=
    AEMeasurable.of_eval fun j ↦ (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun φ ↦ ?_⟩
  let c : Fin L → ℝ := fun j ↦ φ (Pi.single j 1)
  have hφ_apply : ∀ v : Fin L → ℝ, φ v = ∑ j : Fin L, c j * v j := fun v ↦ by
    have hv : v = ∑ j : Fin L, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let h : Lp ℝ 2 (timeMeasure T) := ∑ j : Fin L, c j • q j.1
  refine ⟨0, ‖h‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable φ.continuous.measurable.aemeasurable haemeas]
  have hlin : hB.wienerIntegralL2 T h =
      ∑ j : Fin L, c j • whiteNoiseSpectralChar hB T q j.1 := by
    simp only [h, map_sum, map_smul, whiteNoiseSpectralChar_def]
  have hsum_ae : ∀ (s : Finset (Fin L)),
      (∑ j ∈ s, c j • whiteNoiseSpectralChar hB T q j.1 : Lp ℝ 2 P) =ᵐ[P]
        fun ω ↦ ∑ j ∈ s, c j * whiteNoiseSpectralChar hB T q j.1 ω := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 P
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • whiteNoiseSpectralChar hB T q a.1)
          (∑ j ∈ s, c j • whiteNoiseSpectralChar hB T q j.1),
        Lp.coeFn_smul (c a) (whiteNoiseSpectralChar hB T q a.1), ih] with ω hadd hsmul hs
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hs]
  have hae : (φ ∘ fun ω (j : Fin L) ↦ whiteNoiseSpectralChar hB T q j.1 ω) =ᵐ[P]
      hB.wienerIntegralL2 T h := by
    rw [hlin]
    filter_upwards [hsum_ae Finset.univ] with ω hω
    simp only [Function.comp_apply, hφ_apply, hω]
  rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 T h).map_eq]

/-- Any finite prefix of the white-noise spectral characteristic
`fun j : Fin L ↦ whiteNoiseSpectralChar hB T q j.1` consists of mutually independent standard
normal random variables. -/
theorem whiteNoiseSpectralChar_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (L : ℕ) :
    iIndepFun (fun (j : Fin L) ↦ (whiteNoiseSpectralChar hB T q j.1 : Ω → ℝ)) P := by
  refine (whiteNoiseSpectralChar_hasGaussianLaw_fin hB T q L).iIndepFun_of_covariance_eq_zero
    fun i j hij ↦ ?_
  simp only [whiteNoiseSpectralChar_def]
  rw [hB.covariance_wienerIntegralL2 T (q i.1) (q j.1),
    orthonormal_iff_ite.mp q.orthonormal i.1 j.1,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc (Fin.val_ne_of_ne hij)]

/-- **Intended-domain non-vacuity check** for Section 8 strong and weak approximations: on a
genuine continuous Brownian probability space `(ℝ≥0 → ℝ, P, B)` with horizon $T = 1$, Legendre
Hilbert basis `scaledLegendreBasis 1 one_pos`, and truncation order $L = 4$, the white-noise
spectral coordinates $\mathcal{V}_0, \dots, \mathcal{V}_3$ are i.i.d. $\mathcal{N}(0, 1)$, and
for all three Hurst regimes $H \in \{1/4, 1/2, 3/4\}$ both the strong approximation
$\tilde B_H$ and a Cholesky weak approximation $\hat B_H$ exist as centered Gaussian processes
satisfying the covariance identities and error inequality $\varepsilon_1 \le \varepsilon$. -/
theorem nonvacuity_strong_and_weak_approx :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (hB : IsBrownianReal B P),
      let q := scaledLegendreBasis (1 : ℝ≥0) one_pos
      let b : ℕ → ℝ≥0 → ℝ := fun i t ↦ scaledLegendre 1 i (t : ℝ)
      let V : Fin 4 → (ℝ≥0 → ℝ) → ℝ :=
        fun j ↦ (whiteNoiseSpectralChar hB.toIsPreBrownianReal 1 q j.1 : (ℝ≥0 → ℝ) → ℝ)
      (∀ j, HasLaw (V j) (gaussianReal 0 1) P) ∧
      iIndepFun V P ∧
      ∀ H ∈ ({(1 / 4 : ℝ), (1 / 2 : ℝ), (3 / 4 : ℝ)} : Finset ℝ),
        let Ktilde := strongApproxKernelMatrix 1 H 4
        IsGaussianProcess (approxProcess b Ktilde V) P ∧
        (∀ t τ, cov[approxProcess b Ktilde V t, approxProcess b Ktilde V τ; P] =
          approxCovFun b (approxCovMatrix Ktilde) t τ) ∧
        ∃ K_hat : Matrix (Fin 4) (Fin 4) ℝ,
          K_hat.IsLowerTriangular ∧ (∀ i, 0 ≤ K_hat i i) ∧
          truncMatrix 4 (fbmCovSpectralChar q H) = K_hat * K_hatᵀ ∧
          IsGaussianProcess (approxProcess b K_hat V) P ∧
          (∀ t τ, cov[approxProcess b K_hat V t, approxProcess b K_hat V τ; P] =
            approxCovFun b (truncMatrix 4 (fbmCovSpectralChar q H)) t τ) ∧
          Real.sqrt (∫ p : ℝ≥0 × ℝ≥0,
              (fbmCov H p.1 p.2 - spectralInv2D q (approxCovMatrix K_hat) p.1 p.2) ^ 2
              ∂((timeMeasure 1).prod (timeMeasure 1))) ≤
            Real.sqrt (∫ p : ℝ≥0 × ℝ≥0,
              (fbmCov H p.1 p.2 - spectralInv2D q (approxCovMatrix Ktilde) p.1 p.2) ^ 2
              ∂((timeMeasure 1).prod (timeMeasure 1))) := by
  obtain ⟨P, hP, B, hB_fbm, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hB : IsBrownianReal B P := isBrownianReal_iff_isFractionalBrownianMotion_half.mpr hB_fbm
  refine ⟨P, hP, B, hB, ?_⟩
  dsimp only
  set q := scaledLegendreBasis (1 : ℝ≥0) one_pos
  set b : ℕ → ℝ≥0 → ℝ := fun i t ↦ scaledLegendre 1 i (t : ℝ)
  set V : Fin 4 → (ℝ≥0 → ℝ) → ℝ :=
    fun j ↦ (whiteNoiseSpectralChar hB.toIsPreBrownianReal 1 q j.1 : (ℝ≥0 → ℝ) → ℝ)
  have hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P := fun j ↦
    whiteNoiseSpectralChar_hasLaw hB.toIsPreBrownianReal 1 q j.1
  have hV_indep : iIndepFun V P :=
    whiteNoiseSpectralChar_iIndepFun hB.toIsPreBrownianReal 1 q 4
  refine ⟨hV_law, hV_indep, fun H hH ↦ ?_⟩
  have hH0 : 0 < H := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl <;> norm_num
  have hH1 : H ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl <;> norm_num
  set Ktilde := strongApproxKernelMatrix 1 H 4
  obtain ⟨K_hat, htri, hdiag, hfac, hgp_hat, _, hcov_hat, _⟩ :=
    exists_weak_approx_cholesky q b hH0 hH1 hV_law hV_indep
  refine ⟨approxProcess_isGaussianProcess b Ktilde hV_law hV_indep,
    approxProcess_covariance b Ktilde hV_law hV_indep,
    K_hat, htri, hdiag, hfac, hgp_hat, hcov_hat, ?_⟩
  rw [approxCovMatrix_def, ← hfac]
  exact total_cov_error_ge_trunc_error q hH0 (approxCovMatrix Ktilde)

end NonVacuity

end Papers.arxiv_2412_12207
