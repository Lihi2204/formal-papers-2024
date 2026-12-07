module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v2),
   https://arxiv.org/abs/2402.08563v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08563.VariationalForward
public import Papers.arxiv_2402_08563.BrownianBridge

/-!
# Inverse Laplace DDRM Variational and Sampling Distributions

This module formalizes the inverse Denoising Diffusion Restoration Model (DDRM) spectral
projections, variational transitions, and sampling distributions for sampling the Poisson source
term $f$ conditioned on the Dirichlet solution $u$ on $\Omega = [0, 1]^2$, together with their
Gaussian marginalization proofs via convolution, `Measure.bind`, and `HasLaw` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2402_08563.inverseDstU`, `inverseDstF`,
  `inverseDstU_eq_inverseDstF_of_isPoissonSolution`: spectral DST projections
  $\overline{\mathbf{u}}^{(n,m)}$ and $\overline{\mathbf{f}}_t^{(n,m)}$ and their equality for
  classical $C^2$ Dirichlet Poisson solutions.
* `Papers.arxiv_2402_08563.inverseDstU_add_brownianBridgeSeries`,
  `inverseDstU_add_brownianBridgeSeries_hasLaw`: bridge from Section 2.3.2
  (`brownianBridgeSeries`) to Section 3.2 (`inverseDstU`, `inverseDstF`), showing the exact
  $1/4$ factor from `integral_eigenfunction2D_sq` vs. the $L^2(\Omega)$-orthonormal convention
  `inverseObsLaw`.
* `Papers.arxiv_2402_08563.inverseObsLaw`, `inverseVariationalStepTLaw`,
  `inverseVariationalStepLaw`, `inverseSamplingStepTLaw`, `inverseSamplingStepLaw`: inverse DDRM
  observation, variational, and sampling distributions.
* `Papers.arxiv_2402_08563.inverseVariationalStepT_marginal`, `inverseVariationalStepT_bind`,
  `prop_variational_inverse_marginal`, `prop_variational_inverse_bind`,
  `prop_variational_inverse_hasLaw`: Gaussian marginal consistency for Proposition 5
  (`prop:variational_inverse`, `app:pf_variational_inverse`).
* `Papers.arxiv_2402_08563.prop_variational_inverse_main_text_variance_discrepancy`,
  `prop_variational_inverse_bind_ne_main_text`,
  `prop_variational_inverse_stepT_bind_ne_main_text`,
  `signed_eigenvalue_threshold_variance_neg`: counterexamples documenting the main-text variance
  typo and the necessity of $|\lambda_{n,m}|$ in the noise-regime threshold.

## Source correspondence

* `eq:w_mn` (`colt2024-sample.tex:191-197`) and `eq:inverse_dst_u`, `eq:inverse_dst_f`
  (`colt2024-sample.tex:272-275`): `inverseDstU`, `inverseDstF`,
  `inverseDstU_eigenfunction2D_eq_inverseDstF_laplacian2D`,
  `inverseDstU_eq_inverseDstF_of_isPoissonSolution`, `inverseDstU_add_brownianBridgeSeries`,
  `inverseDstU_add_brownianBridgeSeries_hasLaw`
* `eq:variational_inverse_1` (`colt2024-sample.tex:280`, `303-305`): `inverseVariationalStepTVar`,
  `inverseVariationalStepTVar_pos_of_gt`, `inverseVariationalStepTLaw`, `inverseSamplingStepTLaw`
* `eq:variational_inverse_t` (`colt2024-sample.tex:284-288`, `311-314`): `inverseLowNoiseMean`,
  `inverseLowNoiseSignedMean`, `inverseLowNoiseVar`, `inverseLowNoiseLaw`,
  `inverseLowNoiseSignedLaw`, `inverseHighNoiseMean`, `inverseHighNoiseVar`, `inverseHighNoiseLaw`,
  `inverseVariationalStepLaw`, `inverseSamplingStepLaw`
* `prop:variational_inverse` (`colt2024-sample.tex:290-295`, `389`) and `app:pf_variational_inverse`
  (`colt2024-sample.tex:578-621`): `inverseVariationalStepT_marginal`,
  `inverseVariationalStepT_bind`, `inverseVariationalStepT_hasLaw`,
  `prop_variational_inverse_marginal`, `prop_variational_inverse_bind`,
  `prop_variational_inverse_hasLaw`, `inverseSpectralStd_lt_one_of_le_sixtyFour`,
  `inverseVariationalStepTVar_pos_of_sixtyFour`
-/

public section

namespace Papers.arxiv_2402_08563

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

/-! ### 1. Inverse DDRM Process: Sampling $f$ Conditioned on $u$ -/

/-- Eigenvalue-scaled spectral DST projection
$\overline{\mathbf{u}}^{(n,m)} = \lambda_{n,m} \langle u, u_{n,m} \rangle_\Omega$ of the observed
solution $u$ in the inverse DDRM process. -/
noncomputable def inverseDstU (u : ℝ × ℝ → ℝ) (n m : ℕ) : ℝ :=
  eigenvalue2D n m * dst2D u n m

theorem inverseDstU_def (u : ℝ × ℝ → ℝ) (n m : ℕ) :
    inverseDstU u n m = eigenvalue2D n m * dst2D u n m := by rfl

/-- Spectral DST projection $\overline{\mathbf{f}}_t^{(n,m)} = \langle f_t, u_{n,m} \rangle_\Omega$
of $f_t$ in the inverse DDRM process. -/
noncomputable def inverseDstF (f_t : ℝ × ℝ → ℝ) (n m : ℕ) : ℝ := dst2D f_t n m

theorem inverseDstF_def (f_t : ℝ × ℝ → ℝ) (n m : ℕ) :
    inverseDstF f_t n m = dst2D f_t n m := by rfl

/-- Eigenmode inverse spectral identity: for $u_0 = c \, u_{n,m}$ and $f_0 = \Delta u_0$,
$\overline{\mathbf{u}}_0^{(n,m)} = \overline{\mathbf{f}}_0^{(n,m)}$. -/
theorem inverseDstU_eigenfunction2D_eq_inverseDstF_laplacian2D (c : ℝ) (n m : ℕ) :
    inverseDstU (fun p ↦ c * eigenfunction2D n m p) n m =
      inverseDstF (laplacian2D (fun p ↦ c * eigenfunction2D n m p)) n m := by
  unfold inverseDstU inverseDstF
  have hlap : laplacian2D (fun p ↦ c * eigenfunction2D n m p) =
      fun p ↦ eigenvalue2D n m * (c * eigenfunction2D n m p) := by
    ext p; rw [laplacian2D_const_mul, laplacian2D_eigenfunction2D]; ring
  rw [hlap, dst2D_const_mul (eigenvalue2D n m)]

/-- General PDE spectral inverse identity: for any classical $C^2$ homogeneous Dirichlet Poisson
solution pair $(u_0, f_0)$ on $[0, 1]^2$, $\overline{\mathbf{u}}_0^{(n,m)} =
\overline{\mathbf{f}}_0^{(n,m)}$ for all $n, m \in \mathbb{N}$. -/
theorem inverseDstU_eq_inverseDstF_of_isPoissonSolution {u₀ f₀ : ℝ × ℝ → ℝ}
    (h : IsPoissonSolution u₀ f₀) (hu₀_cd : ContDiffOn ℝ 2 u₀ unitSquare) (n m : ℕ) :
    inverseDstU u₀ n m = inverseDstF f₀ n m := by
  rw [inverseDstU_def, inverseDstF_def,
    dst2D_eq_eigenvalue2D_mul_of_isPoissonSolution h hu₀_cd n m]

/-- Effective spectral observation standard deviation $\sigma_{n,m} |\lambda_{n,m}|$ in the inverse
DDRM process. -/
noncomputable def inverseSpectralStd (σ_nm : ℝ) (n m : ℕ) : ℝ := σ_nm * |eigenvalue2D n m|

theorem inverseSpectralStd_def (σ_nm : ℝ) (n m : ℕ) :
    inverseSpectralStd σ_nm n m = σ_nm * |eigenvalue2D n m| := by rfl

/-- Signed spectral scale $\sigma_{n,m} \lambda_{n,m}$ written with the signed eigenvalue
$\lambda_{n,m}$. -/
noncomputable def inverseSpectralSignedScale (σ_nm : ℝ) (n m : ℕ) : ℝ := σ_nm * eigenvalue2D n m

theorem inverseSpectralSignedScale_def (σ_nm : ℝ) (n m : ℕ) :
    inverseSpectralSignedScale σ_nm n m = σ_nm * eigenvalue2D n m := by rfl

/-- Effective spectral observation variance $\sigma_{n,m}^2 \lambda_{n,m}^2$ of
$\overline{\mathbf{u}}^{(n,m)}$ given $\overline{\mathbf{f}}_0^{(n,m)}$ in the inverse DDRM
process. -/
noncomputable def inverseSpectralVar (σ_nm : ℝ) (n m : ℕ) : ℝ :=
  σ_nm ^ 2 * (eigenvalue2D n m) ^ 2

theorem inverseSpectralVar_def (σ_nm : ℝ) (n m : ℕ) :
    inverseSpectralVar σ_nm n m = σ_nm ^ 2 * (eigenvalue2D n m) ^ 2 := by rfl

theorem inverseSpectralVar_nonneg (σ_nm : ℝ) (n m : ℕ) : 0 ≤ inverseSpectralVar σ_nm n m := by
  unfold inverseSpectralVar; positivity

/-- The square of `inverseSpectralStd` equals `inverseSpectralVar`. -/
theorem inverseSpectralStd_sq (σ_nm : ℝ) (n m : ℕ) :
    (inverseSpectralStd σ_nm n m) ^ 2 = inverseSpectralVar σ_nm n m := by
  unfold inverseSpectralStd inverseSpectralVar; rw [mul_pow, sq_abs]

/-- The square of `inverseSpectralSignedScale` equals `inverseSpectralVar`. -/
theorem inverseSpectralSignedScale_sq (σ_nm : ℝ) (n m : ℕ) :
    (inverseSpectralSignedScale σ_nm n m) ^ 2 = inverseSpectralVar σ_nm n m := by
  unfold inverseSpectralSignedScale inverseSpectralVar; rw [mul_pow]

theorem inverseSpectralStd_ne_zero {σ_nm : ℝ} {n m : ℕ} (hσ : σ_nm ≠ 0) (hnm : 0 < n ∨ 0 < m) :
    inverseSpectralStd σ_nm n m ≠ 0 :=
  mul_ne_zero hσ (abs_eigenvalue2D_pos hnm).ne'

theorem inverseSpectralSignedScale_ne_zero {σ_nm : ℝ} {n m : ℕ} (hσ : σ_nm ≠ 0)
    (hnm : 0 < n ∨ 0 < m) :
    inverseSpectralSignedScale σ_nm n m ≠ 0 :=
  mul_ne_zero hσ (eigenvalue2D_ne_zero hnm)

/-- Conditional observation law
$\mathcal{N}(\overline{\mathbf{f}}_0^{(n,m)}, \sigma_{n,m}^2 \lambda_{n,m}^2)$ in the inverse DDRM
process. -/
noncomputable def inverseObsLaw (f₀_nm σ_nm : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal f₀_nm (NNReal.mk (inverseSpectralVar σ_nm n m) (inverseSpectralVar_nonneg σ_nm n m))

theorem inverseObsLaw_def (f₀_nm σ_nm : ℝ) (n m : ℕ) :
    inverseObsLaw f₀_nm σ_nm n m =
      gaussianReal f₀_nm
        (NNReal.mk (inverseSpectralVar σ_nm n m) (inverseSpectralVar_nonneg σ_nm n m)) := by rfl

/-- Bridge between Section 2.3.2 (`brownianBridgeSeries`) and Section 3.2 (`inverseDstU`,
`inverseDstF`): for any classical $C^2$ Dirichlet Poisson solution pair $(u_0, f_0)$ perturbed by a
Brownian bridge expansion `brownianBridgeSeries N w`, projecting onto mode $(n, m)$ ($1 \le n, m
\le N$) picks up the exact $1/4$ factor from `integral_eigenfunction2D_sq` (yielding
$\lambda_{n,m}/4$ rather than $\lambda_{n,m}$, which corresponds to the $L^2(\Omega)$-orthonormal
basis convention used in `inverseObsLaw`). -/
theorem inverseDstU_add_brownianBridgeSeries {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    (hu₀_cd : ContDiffOn ℝ 2 u₀ unitSquare)
    {N n m : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (w : ℕ × ℕ → ℝ) :
    inverseDstU (fun p ↦ u₀ p + brownianBridgeSeries N w p) n m =
      inverseDstF f₀ n m + (eigenvalue2D n m / 4) * w (n, m) := by
  have hu₀_cont : ContinuousOn u₀ unitSquare := (isPoissonSolution_iff.mp hu₀).1
  have hw_cont : ContinuousOn (brownianBridgeSeries N w) unitSquare :=
    (contDiff_brownianBridgeSeries N w).continuous.continuousOn
  rw [inverseDstU_def, dst2D_add hu₀_cont hw_cont,
    dst2D_brownianBridgeSeries hn1 hnN hm1 hmN w, mul_add, ← inverseDstU_def,
    inverseDstU_eq_inverseDstF_of_isPoissonSolution hu₀ hu₀_cd n m]
  ring

/-- Distributional bridge between Section 2.3.2 (`brownianBridgeSeries`) and Section 3.2
(`inverseDstU`, `inverseDstF`): under $w_{n,m} \sim \mathcal{N}(0, \sigma_{n,m}^2)$, the
unnormalized DST coefficient `inverseDstU` of $u_0 + z_u$ has law
$\mathcal{N}(\overline{\mathbf{f}}_0^{(n,m)}, (\sigma_{n,m}/4)^2 \lambda_{n,m}^2)$, capturing the
exact $1/4$ norm squared from `integral_eigenfunction2D_sq` relative to the
$L^2(\Omega)$-orthonormal basis convention `inverseObsLaw` (which uses $\sigma_{n,m}^2
\lambda_{n,m}^2$). -/
theorem inverseDstU_add_brownianBridgeSeries_hasLaw
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    (hu₀_cd : ContDiffOn ℝ 2 u₀ unitSquare)
    {N n m : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (σ : ℕ → ℕ → ℝ) {w : ℕ × ℕ → Ω_P → ℝ}
    (hw : HasLaw (w (n, m)) (gaussianReal 0 ⟨(σ n m) ^ 2, sq_nonneg _⟩) P) :
    HasLaw (fun ω ↦ inverseDstU (fun p ↦ u₀ p + brownianBridgeSeries N (fun k ↦ w k ω) p) n m)
      (gaussianReal (inverseDstF f₀ n m)
        ⟨(σ n m / 4) ^ 2 * (eigenvalue2D n m) ^ 2, by positivity⟩) P := by
  have heq :
      (fun ω ↦ inverseDstU (fun p ↦ u₀ p + brownianBridgeSeries N (fun k ↦ w k ω) p) n m) =
        fun ω ↦ inverseDstF f₀ n m + (eigenvalue2D n m / 4) * w (n, m) ω := by
    ext ω
    exact inverseDstU_add_brownianBridgeSeries hu₀ hu₀_cd hn1 hnN hm1 hmN (fun k ↦ w k ω)
  rw [heq]
  have haff := hasLaw_gaussianReal_affine hw (inverseDstF f₀ n m) (eigenvalue2D n m / 4)
  have hpar :
      gaussianReal (inverseDstF f₀ n m + (eigenvalue2D n m / 4) * 0)
        (NNReal.mk ((eigenvalue2D n m / 4) ^ 2) (sq_nonneg _) *
          ⟨(σ n m) ^ 2, sq_nonneg _⟩) =
        gaussianReal (inverseDstF f₀ n m)
          ⟨(σ n m / 4) ^ 2 * (eigenvalue2D n m) ^ 2, by positivity⟩ := by
    refine congr_arg₂ gaussianReal (by ring) (Subtype.ext ?_)
    change (eigenvalue2D n m / 4) ^ 2 * (σ n m) ^ 2 = (σ n m / 4) ^ 2 * (eigenvalue2D n m) ^ 2
    ring
  exact hpar ▸ haff

/-- Innovation variance $\sigma_T^2 - \sigma_{n,m}^2 \lambda_{n,m}^2$ of the top-step inverse
variational distribution. -/
noncomputable def inverseVariationalStepTVar (σ_T σ_nm : ℝ) (n m : ℕ) : ℝ :=
  σ_T ^ 2 - inverseSpectralVar σ_nm n m

theorem inverseVariationalStepTVar_def (σ_T σ_nm : ℝ) (n m : ℕ) :
    inverseVariationalStepTVar σ_T σ_nm n m = σ_T ^ 2 - inverseSpectralVar σ_nm n m := by rfl

theorem inverseVariationalStepTVar_nonneg {σ_T σ_nm : ℝ} {n m : ℕ}
    (h : inverseSpectralVar σ_nm n m ≤ σ_T ^ 2) :
    0 ≤ inverseVariationalStepTVar σ_T σ_nm n m :=
  sub_nonneg.mpr h

/-- When $\sigma_{n,m} \ge 0$ and $\sigma_T > \sigma_{n,m} ((n\pi)^2 + (m\pi)^2)$, the top-step
inverse variational variance $\sigma_T^2 - \sigma_{n,m}^2 \lambda_{n,m}^2$ is strictly positive. -/
theorem inverseVariationalStepTVar_pos_of_gt {σ_T σ_nm : ℝ} {n m : ℕ}
    (hσ_nm : 0 ≤ σ_nm)
    (hσ_T : σ_nm * (((n : ℝ) * Real.pi) ^ 2 + ((m : ℝ) * Real.pi) ^ 2) < σ_T) :
    0 < inverseVariationalStepTVar σ_T σ_nm n m := by
  unfold inverseVariationalStepTVar inverseSpectralVar
  have hlam : (eigenvalue2D n m) ^ 2 =
      (((n : ℝ) * Real.pi) ^ 2 + ((m : ℝ) * Real.pi) ^ 2) ^ 2 := by
    rw [eigenvalue2D_def]; ring
  rw [hlam]
  have hnonneg : 0 ≤ σ_nm * (((n : ℝ) * Real.pi) ^ 2 + ((m : ℝ) * Real.pi) ^ 2) := by positivity
  nlinarith

/-- Over the $64 \times 64$ mode grid $\{0, \dots, 64\}^2$ (and in particular $\{1, \dots, 64\}^2$),
$\sigma_{n,m} = 10^{-6}$ guarantees that the inverse spectral threshold
$\sigma_{n,m} |\lambda_{n,m}|$ is strictly less than $1$. -/
theorem inverseSpectralStd_lt_one_of_le_sixtyFour {n m : ℕ} (hn64 : n ≤ 64) (hm64 : m ≤ 64) :
    inverseSpectralStd (1e-6 : ℝ) n m < 1 := by
  rw [inverseSpectralStd_def, abs_eigenvalue2D]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hn' : (n : ℝ) ≤ 64 := by exact_mod_cast hn64
  have hm' : (m : ℝ) ≤ 64 := by exact_mod_cast hm64
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnm_sq : (n : ℝ) ^ 2 + (m : ℝ) ^ 2 ≤ 64 ^ 2 + 64 ^ 2 := by nlinarith
  calc (1e-6 : ℝ) * (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))
      ≤ (1e-6 : ℝ) * (16 * (64 ^ 2 + 64 ^ 2)) := by gcongr
    _ < 1 := by norm_num

/-- Section 5.2 tractability witness: for $\sigma_{n,m} = 10^{-6}$ and any $\sigma_T > 1$, the
top-step inverse variational variance $\sigma_T^2 - \sigma_{n,m}^2 \lambda_{n,m}^2$ is strictly
positive on every mode $(n, m) \in \{0, \dots, 64\}^2$ (in particular $\{1, \dots, 64\}^2$). -/
theorem inverseVariationalStepTVar_pos_of_sixtyFour {σ_T : ℝ} (hσ_T : 1 < σ_T) {n m : ℕ}
    (hn64 : n ≤ 64) (hm64 : m ≤ 64) :
    0 < inverseVariationalStepTVar σ_T (1e-6 : ℝ) n m := by
  rw [inverseVariationalStepTVar_def, ← inverseSpectralStd_sq]
  have hstd_nonneg : 0 ≤ inverseSpectralStd (1e-6 : ℝ) n m := by
    rw [inverseSpectralStd_def]; positivity
  have hstd_lt : inverseSpectralStd (1e-6 : ℝ) n m < σ_T :=
    (inverseSpectralStd_lt_one_of_le_sixtyFour hn64 hm64).trans hσ_T
  nlinarith

/-- Top-step variational distribution
$q^{(T)}(\overline{\mathbf{f}}_T^{(n,m)} \mid \mathbf{f}_0, \mathbf{u})$ in the inverse DDRM
process. -/
noncomputable def inverseVariationalStepTLaw (u_nm σ_T σ_nm : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal u_nm (Real.toNNReal (inverseVariationalStepTVar σ_T σ_nm n m))

theorem inverseVariationalStepTLaw_def (u_nm σ_T σ_nm : ℝ) (n m : ℕ) :
    inverseVariationalStepTLaw u_nm σ_T σ_nm n m =
      gaussianReal u_nm (Real.toNNReal (inverseVariationalStepTVar σ_T σ_nm n m)) := by rfl

/-- DDRM top-step sampling distribution
$p_\theta^{(T)}(\overline{\mathbf{f}}_T^{(n,m)} \mid \mathbf{u})$. -/
noncomputable def inverseSamplingStepTLaw (u_nm σ_T σ_nm : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal u_nm (Real.toNNReal (inverseVariationalStepTVar σ_T σ_nm n m))

theorem inverseSamplingStepTLaw_def (u_nm σ_T σ_nm : ℝ) (n m : ℕ) :
    inverseSamplingStepTLaw u_nm σ_T σ_nm n m =
      gaussianReal u_nm (Real.toNNReal (inverseVariationalStepTVar σ_T σ_nm n m)) := by rfl

/-- $p_\theta^{(T)}(\overline{\mathbf{f}}_T^{(n,m)} \mid \mathbf{u})$ coincides with
$q^{(T)}(\overline{\mathbf{f}}_T^{(n,m)} \mid \mathbf{f}_0, \mathbf{u})$. -/
theorem inverseSamplingStepTLaw_eq_variationalStepTLaw (u_nm σ_T σ_nm : ℝ) (n m : ℕ) :
    inverseSamplingStepTLaw u_nm σ_T σ_nm n m =
      inverseVariationalStepTLaw u_nm σ_T σ_nm n m := by rfl

/-- Mean of the low-noise branch of the step-$t$ inverse variational distribution (magnitude
denominator $\sigma_{n,m} |\lambda_{n,m}|$). -/
noncomputable def inverseLowNoiseMean (f₀_nm u_nm σ_t σ_nm η : ℝ) (n m : ℕ) : ℝ :=
  f₀_nm + Real.sqrt (1 - η ^ 2) * σ_t * ((u_nm - f₀_nm) / inverseSpectralStd σ_nm n m)

theorem inverseLowNoiseMean_def (f₀_nm u_nm σ_t σ_nm η : ℝ) (n m : ℕ) :
    inverseLowNoiseMean f₀_nm u_nm σ_t σ_nm η n m =
      f₀_nm + Real.sqrt (1 - η ^ 2) * σ_t * ((u_nm - f₀_nm) / inverseSpectralStd σ_nm n m) := by
  rfl

/-- Mean of the low-noise branch of the step-$t$ inverse variational distribution (signed
denominator $\sigma_{n,m} \lambda_{n,m}$). -/
noncomputable def inverseLowNoiseSignedMean (f₀_nm u_nm σ_t σ_nm η : ℝ) (n m : ℕ) : ℝ :=
  f₀_nm + Real.sqrt (1 - η ^ 2) * σ_t * ((u_nm - f₀_nm) / inverseSpectralSignedScale σ_nm n m)

theorem inverseLowNoiseSignedMean_def (f₀_nm u_nm σ_t σ_nm η : ℝ) (n m : ℕ) :
    inverseLowNoiseSignedMean f₀_nm u_nm σ_t σ_nm η n m =
      f₀_nm + Real.sqrt (1 - η ^ 2) * σ_t *
        ((u_nm - f₀_nm) / inverseSpectralSignedScale σ_nm n m) := by rfl

/-- Innovation variance $\eta^2 \sigma_t^2$ of the low-noise branch in the step-$t$ inverse
variational distribution. -/
def inverseLowNoiseVar (σ_t η : ℝ) : ℝ := η ^ 2 * σ_t ^ 2

theorem inverseLowNoiseVar_def (σ_t η : ℝ) : inverseLowNoiseVar σ_t η = η ^ 2 * σ_t ^ 2 := by rfl

@[simp]
theorem inverseLowNoiseVar_zero_eta (σ_t : ℝ) : inverseLowNoiseVar σ_t 0 = 0 := by
  simp [inverseLowNoiseVar]

theorem inverseLowNoiseVar_nonneg (σ_t η : ℝ) : 0 ≤ inverseLowNoiseVar σ_t η := by
  unfold inverseLowNoiseVar; positivity

/-- Low-noise branch Gaussian distribution for the step-$t$ inverse variational transition
(magnitude denominator). -/
noncomputable def inverseLowNoiseLaw (f₀_nm u_nm σ_t σ_nm η : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal (inverseLowNoiseMean f₀_nm u_nm σ_t σ_nm η n m)
    (NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η))

theorem inverseLowNoiseLaw_def (f₀_nm u_nm σ_t σ_nm η : ℝ) (n m : ℕ) :
    inverseLowNoiseLaw f₀_nm u_nm σ_t σ_nm η n m =
      gaussianReal (inverseLowNoiseMean f₀_nm u_nm σ_t σ_nm η n m)
        (NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η)) := by rfl

/-- Low-noise branch Gaussian distribution for the step-$t$ inverse variational transition
(signed denominator). -/
noncomputable def inverseLowNoiseSignedLaw (f₀_nm u_nm σ_t σ_nm η : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal (inverseLowNoiseSignedMean f₀_nm u_nm σ_t σ_nm η n m)
    (NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η))

theorem inverseLowNoiseSignedLaw_def (f₀_nm u_nm σ_t σ_nm η : ℝ) (n m : ℕ) :
    inverseLowNoiseSignedLaw f₀_nm u_nm σ_t σ_nm η n m =
      gaussianReal (inverseLowNoiseSignedMean f₀_nm u_nm σ_t σ_nm η n m)
        (NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η)) := by rfl

/-- Mean $(1 - \eta_b)\overline{\mathbf{f}}_0^{(n,m)} + \eta_b \overline{\mathbf{u}}^{(n,m)}$ of
the high-noise branch in the step-$t$ inverse variational distribution. -/
def inverseHighNoiseMean (f₀_nm u_nm η_b : ℝ) : ℝ := (1 - η_b) * f₀_nm + η_b * u_nm

theorem inverseHighNoiseMean_def (f₀_nm u_nm η_b : ℝ) :
    inverseHighNoiseMean f₀_nm u_nm η_b = (1 - η_b) * f₀_nm + η_b * u_nm := by rfl

@[simp]
theorem inverseHighNoiseMean_zero_eta_b (f₀_nm u_nm : ℝ) :
    inverseHighNoiseMean f₀_nm u_nm 0 = f₀_nm := by simp [inverseHighNoiseMean]

@[simp]
theorem inverseHighNoiseMean_one_eta_b (f₀_nm u_nm : ℝ) :
    inverseHighNoiseMean f₀_nm u_nm 1 = u_nm := by simp [inverseHighNoiseMean]

/-- Innovation variance $\sigma_t^2 - \sigma_{n,m}^2 \lambda_{n,m}^2 \eta_b^2$ of the high-noise
branch in the step-$t$ inverse variational distribution. -/
noncomputable def inverseHighNoiseVar (σ_t σ_nm η_b : ℝ) (n m : ℕ) : ℝ :=
  σ_t ^ 2 - inverseSpectralVar σ_nm n m * η_b ^ 2

theorem inverseHighNoiseVar_def (σ_t σ_nm η_b : ℝ) (n m : ℕ) :
    inverseHighNoiseVar σ_t σ_nm η_b n m = σ_t ^ 2 - inverseSpectralVar σ_nm n m * η_b ^ 2 := by
  rfl

/-- Symmetry of mode indices $(n, m)$ vs. $(m, n)$ in `inverseHighNoiseVar`. -/
theorem inverseHighNoiseVar_comm_modes (σ_t σ_nm η_b : ℝ) (n m : ℕ) :
    σ_t ^ 2 - σ_nm ^ 2 * (eigenvalue2D m n) ^ 2 * η_b ^ 2 =
      inverseHighNoiseVar σ_t σ_nm η_b n m := by
  rw [inverseHighNoiseVar, inverseSpectralVar, eigenvalue2D_comm]

/-- Nonnegativity of `inverseHighNoiseVar` in the high-noise regime. -/
theorem inverseHighNoiseVar_nonneg_of_ge {σ_t σ_nm η_b : ℝ} {n m : ℕ}
    (hσ_nm : 0 ≤ σ_nm) (hσ_t : inverseSpectralStd σ_nm n m ≤ σ_t)
    (hη₀ : 0 ≤ η_b) (hη₁ : η_b ≤ 1) :
    0 ≤ inverseHighNoiseVar σ_t σ_nm η_b n m := by
  unfold inverseHighNoiseVar
  have hstd_nonneg : 0 ≤ inverseSpectralStd σ_nm n m := by unfold inverseSpectralStd; positivity
  have hsq : inverseSpectralVar σ_nm n m ≤ σ_t ^ 2 := by rw [← inverseSpectralStd_sq]; nlinarith
  have hη_sq : η_b ^ 2 ≤ 1 := by nlinarith
  have hvar_nonneg : 0 ≤ inverseSpectralVar σ_nm n m := inverseSpectralVar_nonneg σ_nm n m
  nlinarith

/-- High-noise branch Gaussian distribution for the step-$t$ inverse variational transition. -/
noncomputable def inverseHighNoiseLaw (f₀_nm u_nm σ_t σ_nm η_b : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal (inverseHighNoiseMean f₀_nm u_nm η_b)
    (Real.toNNReal (inverseHighNoiseVar σ_t σ_nm η_b n m))

theorem inverseHighNoiseLaw_def (f₀_nm u_nm σ_t σ_nm η_b : ℝ) (n m : ℕ) :
    inverseHighNoiseLaw f₀_nm u_nm σ_t σ_nm η_b n m =
      gaussianReal (inverseHighNoiseMean f₀_nm u_nm η_b)
        (Real.toNNReal (inverseHighNoiseVar σ_t σ_nm η_b n m)) := by rfl

/-- Combined piecewise step-$t$ inverse variational distribution
$q^{(t)}(\overline{\mathbf{f}}_t^{(n,m)} \mid \mathbf{f}_0, \mathbf{f}_{t+1}, \mathbf{u})$. -/
noncomputable def inverseVariationalStepLaw (f₀_nm u_nm σ_t σ_nm η η_b : ℝ) (n m : ℕ) :
    Measure ℝ :=
  if σ_t < inverseSpectralStd σ_nm n m then
    inverseLowNoiseLaw f₀_nm u_nm σ_t σ_nm η n m
  else
    inverseHighNoiseLaw f₀_nm u_nm σ_t σ_nm η_b n m

theorem inverseVariationalStepLaw_def (f₀_nm u_nm σ_t σ_nm η η_b : ℝ) (n m : ℕ) :
    inverseVariationalStepLaw f₀_nm u_nm σ_t σ_nm η η_b n m =
      if σ_t < inverseSpectralStd σ_nm n m then
        inverseLowNoiseLaw f₀_nm u_nm σ_t σ_nm η n m
      else
        inverseHighNoiseLaw f₀_nm u_nm σ_t σ_nm η_b n m := by rfl

/-- Combined piecewise step-$t$ inverse DDRM sampling distribution
$p_\theta^{(t)}(\overline{\mathbf{f}}_t^{(n,m)} \mid \mathbf{f}_{t+1}, \mathbf{u})$. -/
noncomputable def inverseSamplingStepLaw (f_θ_nm u_nm σ_t σ_nm η η_b : ℝ) (n m : ℕ) :
    Measure ℝ :=
  inverseVariationalStepLaw f_θ_nm u_nm σ_t σ_nm η η_b n m

theorem inverseSamplingStepLaw_def (f_θ_nm u_nm σ_t σ_nm η η_b : ℝ) (n m : ℕ) :
    inverseSamplingStepLaw f_θ_nm u_nm σ_t σ_nm η η_b n m =
      inverseVariationalStepLaw f_θ_nm u_nm σ_t σ_nm η η_b n m := by rfl

/-! ### 2. Proof of the Inverse DDRM Gaussian Marginal Property -/

/-- Top-step ($t = T$) inverse DDRM Gaussian marginal identity (measure convolution form). -/
theorem inverseVariationalStepT_marginal (f₀_nm σ_T σ_nm : ℝ) (n m : ℕ)
    (hσ_T : inverseSpectralVar σ_nm n m ≤ σ_T ^ 2) :
    (inverseObsLaw f₀_nm σ_nm n m) ∗
      (gaussianReal 0 (Real.toNNReal (inverseVariationalStepTVar σ_T σ_nm n m))) =
        gaussianReal f₀_nm (NNReal.mk (σ_T ^ 2) (sq_nonneg σ_T)) := by
  rw [inverseObsLaw_def, gaussianReal_conv_gaussianReal, add_zero]
  congr 1; ext
  rw [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_mk,
    Real.coe_toNNReal _ (inverseVariationalStepTVar_nonneg hσ_T), inverseVariationalStepTVar_def]
  ring

/-- Top-step ($t = T$) inverse DDRM Gaussian marginal identity (`Measure.bind` form). -/
theorem inverseVariationalStepT_bind (f₀_nm σ_T σ_nm : ℝ) (n m : ℕ)
    (hσ_T : inverseSpectralVar σ_nm n m ≤ σ_T ^ 2) :
    (inverseObsLaw f₀_nm σ_nm n m).bind
        (fun u_nm ↦ inverseVariationalStepTLaw u_nm σ_T σ_nm n m) =
      gaussianReal f₀_nm (NNReal.mk (σ_T ^ 2) (sq_nonneg σ_T)) := by
  have hfun : (fun u_nm ↦ inverseVariationalStepTLaw u_nm σ_T σ_nm n m) =
      fun u_nm ↦ gaussianReal (0 + 1 * u_nm)
        (Real.toNNReal (inverseVariationalStepTVar σ_T σ_nm n m)) := by
    ext u_nm; rw [inverseVariationalStepTLaw_def, zero_add, one_mul]
  have hid : (fun y : ℝ ↦ 0 + 1 * y) = id := by ext y; simp
  rw [hfun, inverseObsLaw_def, gaussianReal_bind_affine_gaussianReal, hid, Measure.map_id,
    ← inverseObsLaw_def]
  exact inverseVariationalStepT_marginal f₀_nm σ_T σ_nm n m hσ_T

/-- Top-step ($t = T$) inverse DDRM Gaussian marginal identity (random-variable `HasLaw` form). -/
theorem inverseVariationalStepT_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {U_nm ε : Ω_P → ℝ} (f₀_nm σ_T σ_nm : ℝ) (n m : ℕ)
    (hσ_T : inverseSpectralVar σ_nm n m ≤ σ_T ^ 2)
    (hU : HasLaw U_nm (inverseObsLaw f₀_nm σ_nm n m) P)
    (hε : HasLaw ε (gaussianReal 0 (Real.toNNReal (inverseVariationalStepTVar σ_T σ_nm n m))) P)
    (hindep : IndepFun U_nm ε P) :
    HasLaw (fun ω ↦ U_nm ω + ε ω) (gaussianReal f₀_nm (NNReal.mk (σ_T ^ 2) (sq_nonneg σ_T))) P := by
  have hU' : HasLaw U_nm
      (gaussianReal f₀_nm
        (NNReal.mk (inverseSpectralVar σ_nm n m) (inverseSpectralVar_nonneg σ_nm n m))) P := hU
  have hadd := hindep.hasLaw_fun_add hU' hε
  rw [← inverseObsLaw_def, inverseVariationalStepT_marginal f₀_nm σ_T σ_nm n m hσ_T] at hadd
  exact hadd

/-- Step-$t$ low-noise branch inverse DDRM Gaussian marginal identity (measure convolution form). -/
theorem inverseLowNoise_marginal (f₀_nm σ_t σ_nm η : ℝ) {n m : ℕ}
    (hσ_nm : σ_nm ≠ 0) (hnm : 0 < n ∨ 0 < m) (hη : η ^ 2 ≤ 1) :
    ((inverseObsLaw f₀_nm σ_nm n m).map
      (fun u_nm ↦ inverseLowNoiseMean f₀_nm u_nm σ_t σ_nm η n m)) ∗
      (gaussianReal 0 (NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η))) =
        gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) :=
  gaussianReal_lowNoise_conv f₀_nm σ_t η (inverseSpectralStd σ_nm n m)
    (NNReal.mk (inverseSpectralVar σ_nm n m) (inverseSpectralVar_nonneg σ_nm n m))
    (inverseSpectralStd_ne_zero hσ_nm hnm) (inverseSpectralStd_sq σ_nm n m) hη

/-- Step-$t$ low-noise branch inverse DDRM Gaussian marginal identity (random-variable `HasLaw`
form). -/
theorem inverseLowNoise_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {U_nm ε : Ω_P → ℝ} (f₀_nm σ_t σ_nm η : ℝ) {n m : ℕ}
    (hσ_nm : σ_nm ≠ 0) (hnm : 0 < n ∨ 0 < m) (hη : η ^ 2 ≤ 1)
    (hU : HasLaw U_nm (inverseObsLaw f₀_nm σ_nm n m) P)
    (hε : HasLaw ε
      (gaussianReal 0 (NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η))) P)
    (hindep : IndepFun U_nm ε P) :
    HasLaw (fun ω ↦ inverseLowNoiseMean f₀_nm (U_nm ω) σ_t σ_nm η n m + ε ω)
      (gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P :=
  hasLaw_gaussianReal_lowNoise f₀_nm σ_t η (inverseSpectralStd σ_nm n m)
    (NNReal.mk (inverseSpectralVar σ_nm n m) (inverseSpectralVar_nonneg σ_nm n m))
    (inverseSpectralStd_ne_zero hσ_nm hnm) (inverseSpectralStd_sq σ_nm n m) hη hU hε hindep

/-- Step-$t$ low-noise branch inverse DDRM Gaussian marginal identity (signed denominator, measure
convolution form). -/
theorem inverseLowNoiseSigned_marginal (f₀_nm σ_t σ_nm η : ℝ) {n m : ℕ}
    (hσ_nm : σ_nm ≠ 0) (hnm : 0 < n ∨ 0 < m) (hη : η ^ 2 ≤ 1) :
    ((inverseObsLaw f₀_nm σ_nm n m).map
      (fun u_nm ↦ inverseLowNoiseSignedMean f₀_nm u_nm σ_t σ_nm η n m)) ∗
      (gaussianReal 0 (NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η))) =
        gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) :=
  gaussianReal_lowNoise_conv f₀_nm σ_t η (inverseSpectralSignedScale σ_nm n m)
    (NNReal.mk (inverseSpectralVar σ_nm n m) (inverseSpectralVar_nonneg σ_nm n m))
    (inverseSpectralSignedScale_ne_zero hσ_nm hnm) (inverseSpectralSignedScale_sq σ_nm n m) hη

/-- Step-$t$ low-noise branch inverse DDRM Gaussian marginal identity (signed denominator, `HasLaw`
form). -/
theorem inverseLowNoiseSigned_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {U_nm ε : Ω_P → ℝ} (f₀_nm σ_t σ_nm η : ℝ) {n m : ℕ}
    (hσ_nm : σ_nm ≠ 0) (hnm : 0 < n ∨ 0 < m) (hη : η ^ 2 ≤ 1)
    (hU : HasLaw U_nm (inverseObsLaw f₀_nm σ_nm n m) P)
    (hε : HasLaw ε
      (gaussianReal 0 (NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η))) P)
    (hindep : IndepFun U_nm ε P) :
    HasLaw (fun ω ↦ inverseLowNoiseSignedMean f₀_nm (U_nm ω) σ_t σ_nm η n m + ε ω)
      (gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P :=
  hasLaw_gaussianReal_lowNoise f₀_nm σ_t η (inverseSpectralSignedScale σ_nm n m)
    (NNReal.mk (inverseSpectralVar σ_nm n m) (inverseSpectralVar_nonneg σ_nm n m))
    (inverseSpectralSignedScale_ne_zero hσ_nm hnm)
    (inverseSpectralSignedScale_sq σ_nm n m) hη hU hε hindep

/-- Step-$t$ high-noise branch inverse DDRM Gaussian marginal identity (measure convolution
form). -/
theorem inverseHighNoise_marginal (f₀_nm σ_t σ_nm η_b : ℝ) (n m : ℕ)
    (hvar : inverseSpectralVar σ_nm n m * η_b ^ 2 ≤ σ_t ^ 2) :
    ((inverseObsLaw f₀_nm σ_nm n m).map
      (fun u_nm ↦ inverseHighNoiseMean f₀_nm u_nm η_b)) ∗
      (gaussianReal 0 (Real.toNNReal (inverseHighNoiseVar σ_t σ_nm η_b n m))) =
        gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) := by
  rw [inverseObsLaw_def]
  apply gaussianReal_affine_conv_zero_eq_of_eq
  · ring
  · rw [inverseHighNoiseVar_def, Real.coe_toNNReal _ (sub_nonneg.mpr hvar),
      NNReal.coe_mk, NNReal.coe_mk]
    ring

/-- Step-$t$ high-noise branch inverse DDRM Gaussian marginal identity (random-variable `HasLaw`
form). -/
theorem inverseHighNoise_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {U_nm ε : Ω_P → ℝ} (f₀_nm σ_t σ_nm η_b : ℝ) (n m : ℕ)
    (hvar : inverseSpectralVar σ_nm n m * η_b ^ 2 ≤ σ_t ^ 2)
    (hU : HasLaw U_nm (inverseObsLaw f₀_nm σ_nm n m) P)
    (hε : HasLaw ε (gaussianReal 0 (Real.toNNReal (inverseHighNoiseVar σ_t σ_nm η_b n m))) P)
    (hindep : IndepFun U_nm ε P) :
    HasLaw (fun ω ↦ inverseHighNoiseMean f₀_nm (U_nm ω) η_b + ε ω)
      (gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P := by
  rw [inverseObsLaw_def] at hU
  apply hasLaw_gaussianReal_affine_add_indep_of_eq hU hε hindep ((1 - η_b) * f₀_nm) η_b
  · ring
  · rw [inverseHighNoiseVar_def, Real.coe_toNNReal _ (sub_nonneg.mpr hvar),
      NNReal.coe_mk, NNReal.coe_mk]
    ring

/-- Unified piecewise conditional mean for the step-$t$ inverse DDRM variational transition. -/
noncomputable def inverseVariationalStepMean (f₀_nm u_nm σ_t σ_nm η η_b : ℝ) (n m : ℕ) : ℝ :=
  if σ_t < inverseSpectralStd σ_nm n m then
    inverseLowNoiseMean f₀_nm u_nm σ_t σ_nm η n m
  else
    inverseHighNoiseMean f₀_nm u_nm η_b

theorem inverseVariationalStepMean_def (f₀_nm u_nm σ_t σ_nm η η_b : ℝ) (n m : ℕ) :
    inverseVariationalStepMean f₀_nm u_nm σ_t σ_nm η η_b n m =
      if σ_t < inverseSpectralStd σ_nm n m then
        inverseLowNoiseMean f₀_nm u_nm σ_t σ_nm η n m
      else
        inverseHighNoiseMean f₀_nm u_nm η_b := by rfl

/-- Unified piecewise innovation variance for the step-$t$ inverse DDRM variational transition. -/
noncomputable def inverseVariationalStepVar (σ_t σ_nm η η_b : ℝ) (n m : ℕ) : ℝ≥0 :=
  if σ_t < inverseSpectralStd σ_nm n m then
    NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η)
  else
    Real.toNNReal (inverseHighNoiseVar σ_t σ_nm η_b n m)

theorem inverseVariationalStepVar_def (σ_t σ_nm η η_b : ℝ) (n m : ℕ) :
    inverseVariationalStepVar σ_t σ_nm η η_b n m =
      if σ_t < inverseSpectralStd σ_nm n m then
        NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η)
      else
        Real.toNNReal (inverseHighNoiseVar σ_t σ_nm η_b n m) := by rfl

private theorem exists_inverseVariationalStep_affine (f₀_nm σ_t σ_nm η η_b : ℝ) {n m : ℕ}
    (hσ_nm : 0 < σ_nm) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1) :
    ∃ (a b : ℝ) (v₁ : ℝ≥0),
      (∀ u_nm, inverseVariationalStepLaw f₀_nm u_nm σ_t σ_nm η η_b n m =
        gaussianReal (a + b * u_nm) v₁) ∧
      (∀ u_nm, inverseVariationalStepMean f₀_nm u_nm σ_t σ_nm η η_b n m = a + b * u_nm) ∧
      inverseVariationalStepVar σ_t σ_nm η η_b n m = v₁ ∧
      a + b * f₀_nm = f₀_nm ∧
      b ^ 2 * inverseSpectralVar σ_nm n m + (v₁ : ℝ) = σ_t ^ 2 := by
  by_cases hlt : σ_t < inverseSpectralStd σ_nm n m
  · let b := Real.sqrt (1 - η ^ 2) * σ_t / inverseSpectralStd σ_nm n m
    let a := f₀_nm - b * f₀_nm
    refine ⟨a, b, NNReal.mk (inverseLowNoiseVar σ_t η) (inverseLowNoiseVar_nonneg σ_t η),
      ?_, ?_, ite_eq_left hlt, by simp only [a]; ring, ?_⟩
    · intro u_nm
      rw [inverseVariationalStepLaw_def, ite_eq_left hlt, inverseLowNoiseLaw_def,
        inverseLowNoiseMean_def]
      dsimp only [a, b]; ring_nf
    · intro u_nm
      rw [inverseVariationalStepMean_def, ite_eq_left hlt, inverseLowNoiseMean_def]
      dsimp only [a, b]; ring
    · simp only [NNReal.coe_mk, inverseLowNoiseVar_def, b, div_pow, mul_pow,
        Real.sq_sqrt (sub_nonneg.mpr hη), inverseSpectralStd_sq]
      have hv_ne : inverseSpectralVar σ_nm n m ≠ 0 := by
        rw [← inverseSpectralStd_sq]
        exact pow_ne_zero 2 (inverseSpectralStd_ne_zero hσ_nm.ne' hnm)
      rw [div_mul_cancel₀ _ hv_ne]; ring
  · have hlt' := hlt
    push Not at hlt'
    have hvar_nn : 0 ≤ inverseHighNoiseVar σ_t σ_nm η_b n m :=
      inverseHighNoiseVar_nonneg_of_ge hσ_nm.le hlt' hη_b₀ hη_b₁
    refine ⟨(1 - η_b) * f₀_nm, η_b, Real.toNNReal (inverseHighNoiseVar σ_t σ_nm η_b n m),
      ?_, ?_, ite_eq_right hlt, by ring, ?_⟩
    · intro u_nm
      rw [inverseVariationalStepLaw_def, ite_eq_right hlt, inverseHighNoiseLaw_def,
        inverseHighNoiseMean_def]
    · intro u_nm
      rw [inverseVariationalStepMean_def, ite_eq_right hlt, inverseHighNoiseMean_def]
    · rw [Real.coe_toNNReal _ hvar_nn, inverseHighNoiseVar_def]; ring

/-- Unified piecewise Gaussian marginal property for the inverse DDRM variational transition
(measure convolution form). -/
theorem prop_variational_inverse_marginal (f₀_nm σ_t σ_nm η η_b : ℝ) {n m : ℕ}
    (hσ_nm : 0 < σ_nm) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1) :
    ((inverseObsLaw f₀_nm σ_nm n m).map
      (fun u_nm ↦ inverseVariationalStepMean f₀_nm u_nm σ_t σ_nm η η_b n m)) ∗
      (gaussianReal 0 (inverseVariationalStepVar σ_t σ_nm η η_b n m)) =
        gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) := by
  rcases exists_inverseVariationalStep_affine f₀_nm σ_t σ_nm η η_b hσ_nm hnm hη hη_b₀ hη_b₁ with
    ⟨a, b, v₁, _, hmean, hvar, hm, hv⟩
  rw [show (fun u_nm ↦ inverseVariationalStepMean f₀_nm u_nm σ_t σ_nm η η_b n m) =
      fun u_nm ↦ a + b * u_nm from funext hmean, hvar, inverseObsLaw_def]
  exact gaussianReal_affine_conv_zero_eq_of_eq _ _ a b v₁ _ _ hm hv

/-- Unified piecewise Gaussian marginal property for the inverse DDRM variational transition
(`Measure.bind` transition kernel form). -/
theorem prop_variational_inverse_bind (f₀_nm σ_t σ_nm η η_b : ℝ) {n m : ℕ}
    (hσ_nm : 0 < σ_nm) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1) :
    (inverseObsLaw f₀_nm σ_nm n m).bind
        (fun u_nm ↦ inverseVariationalStepLaw f₀_nm u_nm σ_t σ_nm η η_b n m) =
      gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) := by
  rcases exists_inverseVariationalStep_affine f₀_nm σ_t σ_nm η η_b hσ_nm hnm hη hη_b₀ hη_b₁ with
    ⟨a, b, v₁, hlaw, _, _, hm, hv⟩
  rw [funext hlaw, inverseObsLaw_def, gaussianReal_bind_affine_gaussianReal]
  exact gaussianReal_affine_conv_zero_eq_of_eq _ _ a b v₁ _ _ hm hv

/-- Unified piecewise Gaussian marginal property for the inverse DDRM variational transition
(random-variable `HasLaw` form). -/
theorem prop_variational_inverse_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {U_nm ε : Ω_P → ℝ} (f₀_nm σ_t σ_nm η η_b : ℝ) {n m : ℕ}
    (hσ_nm : 0 < σ_nm) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1)
    (hU : HasLaw U_nm (inverseObsLaw f₀_nm σ_nm n m) P)
    (hε : HasLaw ε (gaussianReal 0 (inverseVariationalStepVar σ_t σ_nm η η_b n m)) P)
    (hindep : IndepFun U_nm ε P) :
    HasLaw (fun ω ↦ inverseVariationalStepMean f₀_nm (U_nm ω) σ_t σ_nm η η_b n m + ε ω)
      (gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P := by
  rcases exists_inverseVariationalStep_affine f₀_nm σ_t σ_nm η η_b hσ_nm hnm hη hη_b₀ hη_b₁ with
    ⟨a, b, v₁, _, hmean, hvar, hm, hv⟩
  rw [hvar] at hε
  rw [show (fun ω ↦ inverseVariationalStepMean f₀_nm (U_nm ω) σ_t σ_nm η η_b n m + ε ω) =
      fun ω ↦ (a + b * U_nm ω) + ε ω by ext ω; rw [hmean]]
  exact hasLaw_gaussianReal_affine_add_indep_of_eq hU hε hindep a b _ _ hm hv

/-- At $t = 0$ ($\sigma_0 = 0$), $\mathcal{N}(\overline{\mathbf{f}}_0^{(n,m)}, \sigma_0^2)$
collapses to the Dirac point mass $\delta_{\overline{\mathbf{f}}_0^{(n,m)}}$. -/
theorem inverseMarginal_zero_noise (f₀_nm : ℝ) :
    gaussianReal f₀_nm (NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0)) = Measure.dirac f₀_nm :=
  forwardMarginal_zero_noise f₀_nm

/-! ### 3. Inverse Statement-Discrepancy Counterexamples -/

/-- Concrete counterexample showing that under the paper's inverse-problem parameters
($\sigma_{1,1} = 10^{-6}$, $\sigma_T = 2 > 1$, mode $(1, 1)$), the true marginal distribution
$\mathcal{N}(\overline{\mathbf{f}}_0^{(1,1)}, \sigma_T^2)$ is unequal to the main-text formula
$\mathcal{N}(\overline{\mathbf{f}}_0^{(1,1)}, \sigma_{1,1}^2)$. -/
theorem prop_variational_inverse_main_text_variance_discrepancy (f₀_11 : ℝ) :
    gaussianReal f₀_11 (NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg 2)) ≠
      gaussianReal f₀_11 (NNReal.mk ((1e-6 : ℝ) ^ 2) (sq_nonneg (1e-6 : ℝ))) := by
  intro h
  have hval : ((2 : ℝ) ^ 2 : ℝ) = (1e-6 : ℝ) ^ 2 :=
    congrArg NNReal.toReal (gaussianReal_ext_iff.mp h).2
  norm_num at hval

/-- `Measure.bind` corollary for Proposition 5 under the Section 5.2 inverse parameters
($\sigma_{1,1} = 10^{-6}$, $\sigma_t = 2$, $\eta = 8 \times 10^{-4}$, $\eta_b = 9 \times 10^{-4}$,
mode $(1, 1)$). -/
theorem prop_variational_inverse_bind_ne_main_text (f₀_11 : ℝ) :
    (inverseObsLaw f₀_11 (1e-6) 1 1).bind
        (fun u_11 ↦ inverseVariationalStepLaw f₀_11 u_11 2 (1e-6) (8e-4) (9e-4) 1 1) ≠
      gaussianReal f₀_11 (NNReal.mk ((1e-6 : ℝ) ^ 2) (sq_nonneg (1e-6 : ℝ))) := by
  rw [prop_variational_inverse_bind f₀_11 2 (1e-6) (8e-4) (9e-4) (by norm_num)
    (Or.inl Nat.one_pos) (by norm_num) (by norm_num) (by norm_num)]
  exact prop_variational_inverse_main_text_variance_discrepancy f₀_11

/-- `Measure.bind` corollary for Proposition 5 at step $t = T$ under the Section 5.2 inverse
parameters ($\sigma_{1,1} = 10^{-6}$, $\sigma_T = 2$, mode $(1, 1)$). -/
theorem prop_variational_inverse_stepT_bind_ne_main_text (f₀_11 : ℝ) :
    (inverseObsLaw f₀_11 (1e-6) 1 1).bind
        (fun u_11 ↦ inverseVariationalStepTLaw u_11 2 (1e-6) 1 1) ≠
      gaussianReal f₀_11 (NNReal.mk ((1e-6 : ℝ) ^ 2) (sq_nonneg (1e-6 : ℝ))) := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hpi_pow4 : Real.pi ^ 4 ≤ 256 := by nlinarith
  have hlam : eigenvalue2D 1 1 = -(2 * Real.pi ^ 2) := by rw [eigenvalue2D_def]; ring
  have hvar_le : inverseSpectralVar (1e-6) 1 1 ≤ (2 : ℝ) ^ 2 := by
    rw [inverseSpectralVar_def, hlam]
    calc (1e-6 : ℝ) ^ 2 * (-(2 * Real.pi ^ 2)) ^ 2
        = (1e-6 : ℝ) ^ 2 * (4 * Real.pi ^ 4) := by ring
      _ ≤ (1e-6 : ℝ) ^ 2 * (4 * 256) := by gcongr
      _ ≤ (2 : ℝ) ^ 2 := by norm_num
  rw [inverseVariationalStepT_bind f₀_11 2 (1e-6) 1 1 hvar_le]
  exact prop_variational_inverse_main_text_variance_discrepancy f₀_11

/-- Concrete counterexample demonstrating why the regime threshold in the piecewise variational
distribution must use $|\lambda_{n,m}| = (n\pi)^2 + (m\pi)^2$ rather than the signed negative
eigenvalue $\lambda_{n,m} = -(n\pi)^2 - (m\pi)^2 < 0$. -/
theorem signed_eigenvalue_threshold_variance_neg :
    (0 : ℝ) < 1 ∧
      (1 : ℝ) * eigenvalue2D 1 1 ≤ 1 ∧
      inverseHighNoiseVar 1 1 1 1 1 < 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hneg : eigenvalue2D 1 1 < 0 := eigenvalue2D_neg (Or.inl Nat.one_pos)
    linarith
  · unfold inverseHighNoiseVar inverseSpectralVar
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hpi2 : 4 ≤ Real.pi ^ 2 := by nlinarith
    have hlam : eigenvalue2D 1 1 = -(2 * Real.pi ^ 2) := by rw [eigenvalue2D_def]; ring
    rw [hlam]
    nlinarith

/-- Disproof of the literal main-text Equation (28) marginal variance in Proposition 5
(`prop:variational_inverse`, `colt2024-sample.tex:290-295`) under the standing hypotheses
$\sigma_{n,m} > 0$, $n, m \ge 1$, $\eta^2 \le 1$, $0 \le \eta_b \le 1$: for any $\sigma_t \ge 0$
with $\sigma_t \ne \sigma_{n,m}$, the true variational marginal
$\mathcal{N}(\overline{\mathbf{f}}_0^{(n,m)}, \sigma_t^2)$ (Appendix D, `colt2024-sample.tex:609,
619`) is unequal to $\mathcal{N}(\overline{\mathbf{f}}_0^{(n,m)}, \sigma_{n,m}^2)$. -/
theorem prop_variational_inverse_false_literal (f₀_nm σ_t σ_nm η η_b : ℝ) {n m : ℕ}
    (hσ_t0 : 0 ≤ σ_t) (hσ_nm : 0 < σ_nm) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1) (hne : σ_t ≠ σ_nm) :
    (inverseObsLaw f₀_nm σ_nm n m).bind
        (fun u_nm ↦ inverseVariationalStepLaw f₀_nm u_nm σ_t σ_nm η η_b n m) ≠
      gaussianReal f₀_nm (NNReal.mk (σ_nm ^ 2) (sq_nonneg σ_nm)) := by
  rw [prop_variational_inverse_bind f₀_nm σ_t σ_nm η η_b hσ_nm hnm hη hη_b₀ hη_b₁]
  intro h
  have hval : σ_t ^ 2 = σ_nm ^ 2 :=
    congrArg NNReal.toReal (gaussianReal_ext_iff.mp h).2
  have hsq : (σ_t - σ_nm) * (σ_t + σ_nm) = 0 := by linarith
  rcases mul_eq_zero.mp hsq with hsub | hadd
  · exact hne (sub_eq_zero.mp hsub)
  · linarith

/-- Standing-hypothesis non-vacuity witness for Proposition 5 (`prop:variational_inverse`) and
its literal main-text variance disproof using Section 5.2 inverse parameters ($\sigma_{1,1} =
10^{-6}$, $\sigma_t = 2 > 1$, $\eta = 8 \times 10^{-4}$, $\eta_b = 9 \times 10^{-4}$, mode
$(1, 1)$). -/
theorem prop_variational_inverse_standing_nonvacuity :
    ∃ (f₀_nm σ_t σ_nm η η_b : ℝ) (n m : ℕ),
      0 < σ_nm ∧ (0 < n ∨ 0 < m) ∧ η ^ 2 ≤ 1 ∧ 0 ≤ η_b ∧ η_b ≤ 1 ∧
      σ_nm * (((n : ℝ) * Real.pi) ^ 2 + ((m : ℝ) * Real.pi) ^ 2) < σ_t ∧
      (inverseObsLaw f₀_nm σ_nm n m).bind
          (fun u_nm ↦ inverseVariationalStepLaw f₀_nm u_nm σ_t σ_nm η η_b n m) =
        gaussianReal f₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) ∧
      (inverseObsLaw f₀_nm σ_nm n m).bind
          (fun u_nm ↦ inverseVariationalStepLaw f₀_nm u_nm σ_t σ_nm η η_b n m) ≠
        gaussianReal f₀_nm (NNReal.mk (σ_nm ^ 2) (sq_nonneg σ_nm)) := by
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith
  have htract' : (1e-6 : ℝ) * ((((1 : ℕ) : ℝ) * Real.pi) ^ 2 +
      (((1 : ℕ) : ℝ) * Real.pi) ^ 2) < 2 := by
    nlinarith
  exact ⟨0, 2, 1e-6, 8e-4, 9e-4, 1, 1, by norm_num, Or.inl Nat.one_pos, by norm_num, by norm_num,
    by norm_num, htract',
    prop_variational_inverse_bind 0 2 (1e-6) (8e-4) (9e-4) (by norm_num) (Or.inl Nat.one_pos)
      (by norm_num) (by norm_num) (by norm_num),
    prop_variational_inverse_bind_ne_main_text 0⟩

end Papers.arxiv_2402_08563
