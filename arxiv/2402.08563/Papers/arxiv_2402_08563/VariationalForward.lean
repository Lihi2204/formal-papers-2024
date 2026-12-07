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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_08563.LaplaceEigen

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Linear-Gaussian Kernel Marginalization and Forward Laplace DDRM

This module formalizes linear-Gaussian marginalization for `ProbabilityTheory.gaussianReal` (via
measure convolution, `Measure.bind` transition kernels, and random-variable `HasLaw`) together with
the forward Denoising Diffusion Restoration Model (DDRM) variational and sampling transitions for
sampling $u$ conditioned on $f$ on $\Omega = [0, 1]^2$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_08563.gaussianReal_map_affine`, `gaussianReal_affine_conv_zero`,
  `gaussianReal_bind_affine_gaussianReal`, `hasLaw_gaussianReal_affine_add_indep`: linear-Gaussian
  pushforward, convolution, `Measure.bind` marginalization, and `HasLaw` identities.
* `Papers.arxiv_2402_08563.forwardDstU`, `forwardDstF`,
  `forwardDstF_eq_forwardDstU_of_isPoissonSolution`: spectral DST projections
  $\overline{\mathbf{u}}_t^{(n,m)}$ and $\overline{\mathbf{f}}^{(n,m)}$ and their equality for
  classical $C^2$ Dirichlet Poisson solutions.
* `Papers.arxiv_2402_08563.dstVarianceCoeff_one_sixtyFour_bounds`,
  `forwardTractability_threshold_bound`, `forwardSpectralStd_le_tractability_threshold`,
  `forwardVariationalStepTVar_pos_of_gt_tractability`, `forwardSpectralStd_lt_one_of_le_sixtyFour`,
  `forwardVariationalStepTVar_pos_of_sixtyFour`: Section 3.1 variance coefficient enclosure,
  tractability threshold bounds, and $64 \times 64$ grid bounds for $\sigma_f = 10^{-6}$.
* `Papers.arxiv_2402_08563.forwardObsLaw`, `forwardVariationalStepTLaw`,
  `forwardVariationalStepLaw`, `forwardSamplingStepTLaw`, `forwardSamplingStepLaw`: forward DDRM
  observation, variational, and sampling laws.
* `Papers.arxiv_2402_08563.forwardVariationalStepT_marginal`, `forwardVariationalStepT_bind`,
  `prop_variational_forward_marginal`, `prop_variational_forward_bind`,
  `prop_variational_forward_hasLaw`: Gaussian marginal consistency for Proposition 4
  (`prop:variational_forward`, `app:pf_variational_forward`).
* `Papers.arxiv_2402_08563.prop_variational_forward_main_text_variance_discrepancy`,
  `prop_variational_forward_bind_ne_main_text`,
  `prop_variational_forward_stepT_bind_ne_main_text`,
  `forward_signed_eigenvalue_threshold_variance_neg`: counterexamples showing the main-text
  variance typo differs from the appendix-proved $\sigma_t^2$ and $\sigma_T^2$ marginals and why
  the literal signed eigenvalue threshold produces a negative high-noise variance.

## Source correspondence

* `eq:forward_dst_u`, `eq:forward_dst_f` (`colt2024-sample.tex:219-222`): `forwardDstU`,
  `forwardDstF`, `forwardDstF_laplacian2D_eigenfunction2D_eq_forwardDstU`,
  `forwardDstF_eq_forwardDstU_of_isPoissonSolution`
* `eq:variational_forward_1` (`colt2024-sample.tex:228`, `231`, `254-256`):
  `dstVarianceCoeff_one_sixtyFour_bounds`, `forwardVariationalStepTVar`,
  `forwardVariationalStepTLaw`, `forwardSamplingStepTLaw`, `forwardTractability_threshold_bound`,
  `forwardSpectralStd_le_tractability_threshold`,
  `forwardVariationalStepTVar_pos_of_gt_tractability`
* `eq:variational_forward_t` (`colt2024-sample.tex:235-239`, `262-265`): `forwardLowNoiseMean`,
  `forwardLowNoiseSignedMean`, `forwardLowNoiseVar`, `forwardLowNoiseLaw`,
  `forwardLowNoiseSignedLaw`, `forwardHighNoiseMean`, `forwardHighNoiseVar`, `forwardHighNoiseLaw`,
  `forwardVariationalStepLaw`, `forwardSamplingStepLaw`,
  `forward_signed_eigenvalue_threshold_variance_neg`
* `prop:variational_forward` (`colt2024-sample.tex:241-246`, `369`) and `app:pf_variational_forward`
  (`colt2024-sample.tex:623-668`): `forwardVariationalStepT_marginal`,
  `forwardVariationalStepT_bind`, `forwardVariationalStepT_hasLaw`,
  `prop_variational_forward_marginal`, `prop_variational_forward_bind`,
  `prop_variational_forward_hasLaw`, `forwardSpectralStd_lt_one_of_le_sixtyFour`,
  `forwardVariationalStepTVar_pos_of_sixtyFour`
-/

public section

namespace Papers.arxiv_2402_08563

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

/-! ### 1. General Gaussian Marginalization Engine -/

/-- Pushing forward a real Gaussian measure `gaussianReal m₀ v₀` along $y \mapsto a + b y$
yields `gaussianReal (a + b * m₀) (b² v₀)`. -/
theorem gaussianReal_map_affine (m₀ : ℝ) (v₀ : ℝ≥0) (a b : ℝ) :
    (gaussianReal m₀ v₀).map (fun y ↦ a + b * y) =
      gaussianReal (a + b * m₀) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₀) := by
  have hcomp : (fun y : ℝ ↦ a + b * y) = (fun z : ℝ ↦ a + z) ∘ (fun y : ℝ ↦ b * y) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add, add_comm]

/-- Linear-Gaussian marginalization via measure convolution. -/
theorem gaussianReal_affine_conv_zero (m₀ : ℝ) (v₀ : ℝ≥0) (a b : ℝ) (v₁ : ℝ≥0) :
    ((gaussianReal m₀ v₀).map (fun y ↦ a + b * y)) ∗ (gaussianReal 0 v₁) =
      gaussianReal (a + b * m₀) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₀ + v₁) := by
  rw [gaussianReal_map_affine, gaussianReal_conv_gaussianReal, add_zero]

/-- Linear-Gaussian marginalization with target mean and variance simplification. -/
theorem gaussianReal_affine_conv_zero_eq_of_eq (m₀ : ℝ) (v₀ : ℝ≥0) (a b : ℝ) (v₁ : ℝ≥0)
    (m_target : ℝ) (v_target : ℝ≥0) (hm : a + b * m₀ = m_target)
    (hv : b ^ 2 * (v₀ : ℝ) + (v₁ : ℝ) = (v_target : ℝ)) :
    ((gaussianReal m₀ v₀).map (fun y ↦ a + b * y)) ∗ (gaussianReal 0 v₁) =
      gaussianReal m_target v_target := by
  rw [gaussianReal_affine_conv_zero, hm]
  congr 1; ext; simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]; exact hv

private theorem gaussianReal_bind_shift (μ : Measure ℝ) (v₁ : ℝ≥0) :
    μ.bind (fun x ↦ gaussianReal x v₁) = μ ∗ (gaussianReal 0 v₁) := by
  have hm : Measurable (fun x : ℝ ↦ gaussianReal x v₁) :=
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
  refine lintegral_congr fun x ↦ ?_
  have hshift : gaussianReal x v₁ = (gaussianReal 0 v₁).map (fun z ↦ x + z) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [hshift, Measure.map_apply (measurable_const_add x) hs]; rfl

/-- Linear-Gaussian kernel marginalization via `Measure.bind`: integrating the affine Gaussian
transition kernel $y \mapsto \mathcal{N}(a + b y, v_1)$ against $\mathcal{N}(m_0, v_0)$ equals
the convolution of the affinely pushed-forward Gaussian law with $\mathcal{N}(0, v_1)$. -/
theorem gaussianReal_bind_affine_gaussianReal (m₀ : ℝ) (v₀ : ℝ≥0) (a b : ℝ) (v₁ : ℝ≥0) :
    ((gaussianReal m₀ v₀).bind (fun y ↦ gaussianReal (a + b * y) v₁)) =
      ((gaussianReal m₀ v₀).map (fun y ↦ a + b * y)) ∗ (gaussianReal 0 v₁) := by
  have haff : Measurable (fun y : ℝ ↦ a + b * y) := by fun_prop
  have hm : Measurable (fun x : ℝ ↦ gaussianReal x v₁) :=
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  rw [← gaussianReal_bind_shift, Measure.bind_map haff.aemeasurable hm.aemeasurable]

/-- Affine transformation of a real Gaussian random variable (`HasLaw`). -/
theorem hasLaw_gaussianReal_affine {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {Y : Ω_P → ℝ} {m₀ : ℝ} {v₀ : ℝ≥0} (hY : HasLaw Y (gaussianReal m₀ v₀) P) (a b : ℝ) :
    HasLaw (fun ω ↦ a + b * Y ω)
      (gaussianReal (a + b * m₀) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₀)) P := by
  have h1 := gaussianReal_const_add (gaussianReal_const_mul hY b) a
  rwa [add_comm (b * m₀) a] at h1

/-- Random-variable (`HasLaw`) linear-Gaussian marginalization for independent innovation. -/
theorem hasLaw_gaussianReal_affine_add_indep {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {Y ε : Ω_P → ℝ} {m₀ : ℝ} {v₀ v₁ : ℝ≥0} (hY : HasLaw Y (gaussianReal m₀ v₀) P)
    (hε : HasLaw ε (gaussianReal 0 v₁) P) (hindep : IndepFun Y ε P) (a b : ℝ) :
    HasLaw (fun ω ↦ (a + b * Y ω) + ε ω)
      (gaussianReal (a + b * m₀) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₀ + v₁)) P := by
  have hindep_aff : IndepFun (fun ω ↦ a + b * Y ω) ε P :=
    hindep.comp (φ := fun y ↦ a + b * y) (ψ := id) (by fun_prop) measurable_id
  have hadd := hindep_aff.hasLaw_fun_add (hasLaw_gaussianReal_affine hY a b) hε
  rwa [gaussianReal_conv_gaussianReal, add_zero] at hadd

/-- Random-variable (`HasLaw`) linear-Gaussian marginalization with target mean and variance. -/
theorem hasLaw_gaussianReal_affine_add_indep_of_eq {Ω_P : Type*} [MeasurableSpace Ω_P]
    {P : Measure Ω_P} {Y ε : Ω_P → ℝ} {m₀ : ℝ} {v₀ v₁ : ℝ≥0}
    (hY : HasLaw Y (gaussianReal m₀ v₀) P) (hε : HasLaw ε (gaussianReal 0 v₁) P)
    (hindep : IndepFun Y ε P) (a b m_target : ℝ) (v_target : ℝ≥0)
    (hm : a + b * m₀ = m_target) (hv : b ^ 2 * (v₀ : ℝ) + (v₁ : ℝ) = (v_target : ℝ)) :
    HasLaw (fun ω ↦ (a + b * Y ω) + ε ω) (gaussianReal m_target v_target) P := by
  have h := hasLaw_gaussianReal_affine_add_indep hY hε hindep a b
  rw [hm] at h; convert h using 2; ext
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]; exact hv.symm

private theorem lowNoise_var_eq {σ_t η s : ℝ} {v₀ : ℝ≥0}
    (hs : s ≠ 0) (hs_sq : s ^ 2 = (v₀ : ℝ)) (hη : η ^ 2 ≤ 1) :
    (Real.sqrt (1 - η ^ 2) * σ_t / s) ^ 2 * (v₀ : ℝ) + η ^ 2 * σ_t ^ 2 = σ_t ^ 2 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hη), hs_sq]
  have hv₀_ne : (v₀ : ℝ) ≠ 0 := by rw [← hs_sq]; exact pow_ne_zero 2 hs
  rw [div_mul_cancel₀ _ hv₀_ne]; ring

/-- Low-noise DDRM marginalization engine (measure convolution form). -/
theorem gaussianReal_lowNoise_conv (m₀ σ_t η s : ℝ) (v₀ : ℝ≥0) {hv₁ : 0 ≤ η ^ 2 * σ_t ^ 2}
    (hs : s ≠ 0) (hs_sq : s ^ 2 = (v₀ : ℝ)) (hη : η ^ 2 ≤ 1) :
    ((gaussianReal m₀ v₀).map (fun y ↦ m₀ + Real.sqrt (1 - η ^ 2) * σ_t * ((y - m₀) / s))) ∗
      (gaussianReal 0 (NNReal.mk (η ^ 2 * σ_t ^ 2) hv₁)) =
        gaussianReal m₀ (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) := by
  let b := Real.sqrt (1 - η ^ 2) * σ_t / s
  let a := m₀ - b * m₀
  rw [show (fun y ↦ m₀ + Real.sqrt (1 - η ^ 2) * σ_t * ((y - m₀) / s)) =
      fun y ↦ a + b * y by ext y; simp only [a, b]; ring]
  exact gaussianReal_affine_conv_zero_eq_of_eq _ _ a b _ _ _ (by simp only [a]; ring)
    (by simpa only [NNReal.coe_mk, b] using lowNoise_var_eq hs hs_sq hη)

/-- Low-noise DDRM marginalization engine (random-variable `HasLaw` form). -/
theorem hasLaw_gaussianReal_lowNoise {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {Y ε : Ω_P → ℝ} (m₀ σ_t η s : ℝ) (v₀ : ℝ≥0) {hv₁ : 0 ≤ η ^ 2 * σ_t ^ 2}
    (hs : s ≠ 0) (hs_sq : s ^ 2 = (v₀ : ℝ)) (hη : η ^ 2 ≤ 1)
    (hY : HasLaw Y (gaussianReal m₀ v₀) P)
    (hε : HasLaw ε (gaussianReal 0 (NNReal.mk (η ^ 2 * σ_t ^ 2) hv₁)) P)
    (hindep : IndepFun Y ε P) :
    HasLaw (fun ω ↦ (m₀ + Real.sqrt (1 - η ^ 2) * σ_t * ((Y ω - m₀) / s)) + ε ω)
      (gaussianReal m₀ (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P := by
  let b := Real.sqrt (1 - η ^ 2) * σ_t / s
  let a := m₀ - b * m₀
  rw [show (fun ω ↦ (m₀ + Real.sqrt (1 - η ^ 2) * σ_t * ((Y ω - m₀) / s)) + ε ω) =
      fun ω ↦ (a + b * Y ω) + ε ω by ext ω; simp only [a, b]; ring]
  exact hasLaw_gaussianReal_affine_add_indep_of_eq hY hε hindep a b _ _ (by simp only [a]; ring)
    (by simpa only [NNReal.coe_mk, b] using lowNoise_var_eq hs hs_sq hη)

/-! ### 2. Forward DDRM Process: Sampling $u$ Conditioned on $f$ -/

/-- Spectral DST projection $\overline{\mathbf{u}}_t^{(n,m)} = \langle u_t, u_{n,m} \rangle_\Omega$
of $u_t$ in the forward DDRM process. -/
noncomputable def forwardDstU (u_t : ℝ × ℝ → ℝ) (n m : ℕ) : ℝ := dst2D u_t n m
theorem forwardDstU_def (u_t : ℝ × ℝ → ℝ) (n m : ℕ) : forwardDstU u_t n m = dst2D u_t n m := by rfl

/-- Normalized spectral DST projection
$\overline{\mathbf{f}}^{(n,m)} = \langle f, u_{n,m} \rangle_\Omega / \lambda_{n,m}$
of $f$ in the forward DDRM process. -/
noncomputable def forwardDstF (f : ℝ × ℝ → ℝ) (n m : ℕ) : ℝ := dst2D f n m / eigenvalue2D n m
theorem forwardDstF_def (f : ℝ × ℝ → ℝ) (n m : ℕ) :
    forwardDstF f n m = dst2D f n m / eigenvalue2D n m := by rfl

/-- Eigenmode forward spectral identity: for $u_0 = c \, u_{n,m}$ and $f_0 = \Delta u_0$,
$\overline{\mathbf{f}}_0^{(n,m)} =
  \overline{\mathbf{u}}_0^{(n,m)}$ whenever $n \ge 1$ or $m \ge 1$. -/
theorem forwardDstF_laplacian2D_eigenfunction2D_eq_forwardDstU (c : ℝ) {n m : ℕ}
    (hnm : 0 < n ∨ 0 < m) :
    forwardDstF (laplacian2D (fun p ↦ c * eigenfunction2D n m p)) n m =
      forwardDstU (fun p ↦ c * eigenfunction2D n m p) n m := by
  unfold forwardDstF forwardDstU
  have hlap : laplacian2D (fun p ↦ c * eigenfunction2D n m p) =
      fun p ↦ eigenvalue2D n m * (c * eigenfunction2D n m p) := by
    ext p; rw [laplacian2D_const_mul, laplacian2D_eigenfunction2D]; ring
  rw [hlap, dst2D_const_mul (eigenvalue2D n m), mul_div_cancel_left₀ _ (eigenvalue2D_ne_zero hnm)]

/-- General PDE spectral forward identity: for any classical $C^2$ homogeneous Dirichlet Poisson
solution pair $(u_0, f_0)$ on $[0, 1]^2$, $\overline{\mathbf{f}}_0^{(n,m)} =
\overline{\mathbf{u}}_0^{(n,m)}$ for every nonzero mode ($n \ge 1$ or $m \ge 1$). -/
theorem forwardDstF_eq_forwardDstU_of_isPoissonSolution {u₀ f₀ : ℝ × ℝ → ℝ}
    (h : IsPoissonSolution u₀ f₀) (hu₀_cd : ContDiffOn ℝ 2 u₀ unitSquare)
    {n m : ℕ} (hnm : 0 < n ∨ 0 < m) :
    forwardDstF f₀ n m = forwardDstU u₀ n m := by
  rw [forwardDstF_def, forwardDstU_def,
    dst2D_eq_eigenvalue2D_mul_of_isPoissonSolution h hu₀_cd n m,
    mul_div_cancel_left₀ _ (eigenvalue2D_ne_zero hnm)]

/-- Effective spectral observation standard deviation
$\sigma_f \sqrt{\overline{\mathbf{K}}^{(n,m)}} / |\lambda_{n,m}|$ in the forward DDRM process. -/
noncomputable def forwardSpectralStd (σ_f : ℝ) (n m : ℕ) : ℝ :=
  σ_f * Real.sqrt (dstVarianceCoeff n m) / |eigenvalue2D n m|
theorem forwardSpectralStd_def (σ_f : ℝ) (n m : ℕ) :
    forwardSpectralStd σ_f n m =
      σ_f * Real.sqrt (dstVarianceCoeff n m) / |eigenvalue2D n m| := by rfl

/-- Signed spectral scale $\sigma_f \sqrt{\overline{\mathbf{K}}^{(n,m)}} / \lambda_{n,m}$. -/
noncomputable def forwardSpectralSignedScale (σ_f : ℝ) (n m : ℕ) : ℝ :=
  σ_f * Real.sqrt (dstVarianceCoeff n m) / eigenvalue2D n m
theorem forwardSpectralSignedScale_def (σ_f : ℝ) (n m : ℕ) :
    forwardSpectralSignedScale σ_f n m =
      σ_f * Real.sqrt (dstVarianceCoeff n m) / eigenvalue2D n m := by rfl

/-- Effective spectral observation variance
$\sigma_f^2 \overline{\mathbf{K}}^{(n,m)} / \lambda_{n,m}^2$ in the forward DDRM process. -/
noncomputable def forwardSpectralVar (σ_f : ℝ) (n m : ℕ) : ℝ :=
  σ_f ^ 2 * dstVarianceCoeff n m / (eigenvalue2D n m) ^ 2
theorem forwardSpectralVar_def (σ_f : ℝ) (n m : ℕ) :
    forwardSpectralVar σ_f n m =
      σ_f ^ 2 * dstVarianceCoeff n m / (eigenvalue2D n m) ^ 2 := by rfl

theorem forwardSpectralVar_nonneg (σ_f : ℝ) (n m : ℕ) : 0 ≤ forwardSpectralVar σ_f n m := by
  unfold forwardSpectralVar; have hK : 0 ≤ dstVarianceCoeff n m := dstVarianceCoeff_nonneg n m
  positivity

/-- The square of `forwardSpectralStd` equals `forwardSpectralVar`. -/
theorem forwardSpectralStd_sq (σ_f : ℝ) (n m : ℕ) :
    (forwardSpectralStd σ_f n m) ^ 2 = forwardSpectralVar σ_f n m := by
  unfold forwardSpectralStd forwardSpectralVar
  rw [div_pow, mul_pow, Real.sq_sqrt (dstVarianceCoeff_nonneg n m), sq_abs]

/-- The square of `forwardSpectralSignedScale` equals `forwardSpectralVar`. -/
theorem forwardSpectralSignedScale_sq (σ_f : ℝ) (n m : ℕ) :
    (forwardSpectralSignedScale σ_f n m) ^ 2 = forwardSpectralVar σ_f n m := by
  unfold forwardSpectralSignedScale forwardSpectralVar
  rw [div_pow, mul_pow, Real.sq_sqrt (dstVarianceCoeff_nonneg n m)]

theorem forwardSpectralStd_ne_zero {σ_f : ℝ} {n m : ℕ} (hσ : σ_f ≠ 0) (hnm : 0 < n ∨ 0 < m) :
    forwardSpectralStd σ_f n m ≠ 0 := by
  unfold forwardSpectralStd
  exact div_ne_zero (mul_ne_zero hσ (Real.sqrt_pos.mpr (dstVarianceCoeff_pos hnm)).ne')
    (abs_eigenvalue2D_pos hnm).ne'

theorem forwardSpectralSignedScale_ne_zero {σ_f : ℝ} {n m : ℕ} (hσ : σ_f ≠ 0)
    (hnm : 0 < n ∨ 0 < m) :
    forwardSpectralSignedScale σ_f n m ≠ 0 := by
  unfold forwardSpectralSignedScale
  exact div_ne_zero (mul_ne_zero hσ (Real.sqrt_pos.mpr (dstVarianceCoeff_pos hnm)).ne')
    (eigenvalue2D_ne_zero hnm)

/-- Eigenvalue-denominator tractability bound: for all interior modes $n, m \ge 1$ and
$\sigma_f \ge 0$, $\sigma_f / |\lambda_{n,m}| \le \sigma_f / (\pi \sqrt{2})$. -/
theorem forwardTractability_threshold_bound {σ_f : ℝ} (hσ : 0 ≤ σ_f) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    σ_f / |eigenvalue2D n m| ≤ σ_f / (Real.pi * Real.sqrt 2) := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hpi2 : 4 ≤ Real.pi ^ 2 := by nlinarith
  have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnm2 : 2 ≤ (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by nlinarith
  have hlam_ge : Real.pi * Real.sqrt 2 ≤ |eigenvalue2D n m| := by rw [abs_eigenvalue2D]; nlinarith
  exact div_le_div_of_nonneg_left hσ (by positivity) hlam_ge

/-- Full spectral tractability bound: for all interior modes $n, m \ge 1$ and $\sigma_f \ge 0$,
$\sigma_f \sqrt{\overline{\mathbf{K}}^{(n,m)}} / |\lambda_{n,m}| \le \sigma_f / (\pi \sqrt{2})$. -/
theorem forwardSpectralStd_le_tractability_threshold {σ_f : ℝ} (hσ : 0 ≤ σ_f) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    forwardSpectralStd σ_f n m ≤ σ_f / (Real.pi * Real.sqrt 2) := by
  rw [forwardSpectralStd_def, sqrt_dstVarianceCoeff, dstVarianceFactor_def, abs_eigenvalue2D]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hpi2 : 2 * Real.pi ≤ Real.pi ^ 2 := by nlinarith
  have hpi_sq : 4 ≤ Real.pi ^ 2 := by nlinarith
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS_ge : (2 : ℝ) ≤ (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by nlinarith
  have hM_nonneg : (0 : ℝ) ≤ ((max n m : ℕ) : ℝ) := by positivity
  have hM_le : 2 * ((max n m : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
    rcases max_choice n m with hmax | hmax <;> rw [hmax]
    · nlinarith [sq_nonneg ((n : ℝ) - 1)]
    · nlinarith [sq_nonneg ((m : ℝ) - 1)]
  have hpiS : 2 * Real.pi * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤
      Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hpi2 (by positivity)
  have hden_ge : 8 ≤ Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by nlinarith
  have hinv_le : 1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) hden_ge
  have hfac_le :
      (1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) +
          Real.log 2 * ((max n m : ℕ) : ℝ)) * (Real.pi * Real.sqrt 2) ≤
        Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
    have hlog_mul : Real.log 2 * ((max n m : ℕ) : ℝ) ≤ ((max n m : ℕ) : ℝ) :=
      mul_le_of_le_one_left hM_nonneg hlog2
    have hnum_le :
        1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) +
          Real.log 2 * ((max n m : ℕ) : ℝ) ≤
          1 / 8 + ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / 2 := by
      linarith
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 :
        (1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) +
            Real.log 2 * ((max n m : ℕ) : ℝ)) * (Real.pi * Real.sqrt 2) ≤
          (1 / 8 + ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / 2) * (Real.pi * 2) :=
      mul_le_mul hnum_le (by nlinarith) (by positivity) (by positivity)
    have h2 :
        (1 / 8 + ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / 2) * (Real.pi * 2) ≤
          2 * Real.pi * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
      nlinarith
    exact h1.trans (h2.trans hpiS)
  have hratio :
      (1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) +
          Real.log 2 * ((max n m : ℕ) : ℝ)) /
        (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) ≤
        1 / (Real.pi * Real.sqrt 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hfac_le
  calc
    σ_f * (1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) +
        Real.log 2 * ((max n m : ℕ) : ℝ)) /
      (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))
      = σ_f * ((1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) +
          Real.log 2 * ((max n m : ℕ) : ℝ)) /
          (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))) := by ring
    _ ≤ σ_f * (1 / (Real.pi * Real.sqrt 2)) := mul_le_mul_of_nonneg_left hratio hσ
    _ = σ_f / (Real.pi * Real.sqrt 2) := by ring

/-- Numerical enclosure $1967.937 \le \overline{\mathbf{K}}^{(1,64)} \le 1967.939$ around the
reported maximum $1967.938$ on the $64 \times 64$ mode grid. -/
theorem dstVarianceCoeff_one_sixtyFour_bounds :
    (1967.937 : ℝ) ≤ dstVarianceCoeff 1 64 ∧ dstVarianceCoeff 1 64 ≤ 1967.939 := by
  rw [dstVarianceCoeff_eq_sq_dstVarianceFactor, dstVarianceFactor_def]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hden_pos : 0 < Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2) := by positivity
  have hden_gt : (40433 : ℝ) ≤ Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2) := by
    norm_num; nlinarith
  have hden_lt : Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2) ≤ (40436 : ℝ) := by
    norm_num; nlinarith
  have hinv_lo : (0.00002473 : ℝ) ≤
      1 / (Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2)) := by
    rw [le_div_iff₀ hden_pos]; nlinarith
  have hinv_hi : 1 / (Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2)) ≤
      (0.00002474 : ℝ) := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  have hmax : ((max (1 : ℕ) 64 : ℕ) : ℝ) = 64 := by norm_num
  rw [hmax]
  set s : ℝ :=
    1 / (Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2)) + Real.log 2 * 64
  have hs_lo : (44.361444 : ℝ) ≤ s := by dsimp [s]; linarith
  have hs_hi : s ≤ (44.36145 : ℝ) := by dsimp [s]; linarith
  constructor
  · calc (1967.937 : ℝ) ≤ (44.361444 : ℝ) ^ 2 := by norm_num
      _ ≤ s ^ 2 := by nlinarith
  · calc s ^ 2 ≤ (44.36145 : ℝ) ^ 2 := by nlinarith
      _ ≤ (1967.939 : ℝ) := by norm_num

/-- Over the $64 \times 64$ mode grid $\{1, \dots, 64\}^2$, $\sigma_f = 10^{-6}$ guarantees that the
forward spectral threshold $\sigma_f \sqrt{\overline{\mathbf{K}}^{(n,m)}} / |\lambda_{n,m}|$ is
strictly less than $1$. -/
theorem forwardSpectralStd_lt_one_of_le_sixtyFour {n m : ℕ}
    (hn1 : 1 ≤ n) (hn64 : n ≤ 64) (hm1 : 1 ≤ m) (hm64 : m ≤ 64) :
    forwardSpectralStd (1e-6 : ℝ) n m < 1 := by
  rw [forwardSpectralStd_def]
  have hK_le : Real.sqrt (dstVarianceCoeff n m) ≤ Real.sqrt (dstVarianceCoeff 1 64) :=
    Real.sqrt_le_sqrt (dstVarianceCoeff_le_one_sixtyFour hn1 hn64 hm1 hm64)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hpi2 : 4 ≤ Real.pi ^ 2 := by nlinarith
  have hK64 : Real.sqrt (dstVarianceCoeff 1 64) ≤ 65 := by
    rw [sqrt_dstVarianceCoeff, dstVarianceFactor_def]
    have hmax : ((max 1 64 : ℕ) : ℝ) = 64 := by norm_num
    have hinv : 1 / (Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((64 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; norm_num; nlinarith
    rw [hmax]; nlinarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hnm2 : 2 ≤ (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by nlinarith
  have hlam : 8 ≤ |eigenvalue2D n m| := by rw [abs_eigenvalue2D]; nlinarith
  calc (1e-6 : ℝ) * Real.sqrt (dstVarianceCoeff n m) / |eigenvalue2D n m|
      ≤ ((1e-6 : ℝ) * 65) / 8 := div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hlam
    _ < 1 := by norm_num

/-- Conditional observation law
$\mathcal{N}(\overline{\mathbf{u}}_0^{(n,m)}, \sigma_f^2 \overline{\mathbf{K}}^{(n,m)} /
\lambda_{n,m}^2)$ in the forward DDRM process. -/
noncomputable def forwardObsLaw (u₀_nm σ_f : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal u₀_nm (NNReal.mk (forwardSpectralVar σ_f n m) (forwardSpectralVar_nonneg σ_f n m))
theorem forwardObsLaw_def (u₀_nm σ_f : ℝ) (n m : ℕ) :
    forwardObsLaw u₀_nm σ_f n m =
      gaussianReal u₀_nm
        (NNReal.mk (forwardSpectralVar σ_f n m) (forwardSpectralVar_nonneg σ_f n m)) := by rfl

/-- Innovation variance $\sigma_T^2 - \sigma_f^2 \overline{\mathbf{K}}^{(n,m)} / \lambda_{n,m}^2$
of the top-step forward variational distribution. -/
noncomputable def forwardVariationalStepTVar (σ_T σ_f : ℝ) (n m : ℕ) : ℝ :=
  σ_T ^ 2 - forwardSpectralVar σ_f n m
theorem forwardVariationalStepTVar_def (σ_T σ_f : ℝ) (n m : ℕ) :
    forwardVariationalStepTVar σ_T σ_f n m = σ_T ^ 2 - forwardSpectralVar σ_f n m := by rfl

theorem forwardVariationalStepTVar_nonneg {σ_T σ_f : ℝ} {n m : ℕ}
    (h : forwardSpectralVar σ_f n m ≤ σ_T ^ 2) :
    0 ≤ forwardVariationalStepTVar σ_T σ_f n m := sub_nonneg.mpr h

/-- Spectral tractability criterion: for all interior modes $n, m \ge 1$ and $\sigma_f \ge 0$,
choosing $\sigma_T > \sigma_f / (\pi \sqrt{2})$ ensures that the top-step forward variational
variance $\sigma_T^2 - \sigma_f^2 \overline{\mathbf{K}}^{(n,m)} / \lambda_{n,m}^2$ is strictly
positive. -/
theorem forwardVariationalStepTVar_pos_of_gt_tractability {σ_T σ_f : ℝ} (hσ_f : 0 ≤ σ_f)
    (hσ_T : σ_f / (Real.pi * Real.sqrt 2) < σ_T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < forwardVariationalStepTVar σ_T σ_f n m := by
  rw [forwardVariationalStepTVar_def, ← forwardSpectralStd_sq]
  have hstd_nonneg : 0 ≤ forwardSpectralStd σ_f n m := by
    rw [forwardSpectralStd_def]
    positivity
  have hstd_lt : forwardSpectralStd σ_f n m < σ_T :=
    lt_of_le_of_lt (forwardSpectralStd_le_tractability_threshold hσ_f hn hm) hσ_T
  nlinarith

/-- Section 5.1 tractability witness: for $\sigma_f = 10^{-6}$ and any $\sigma_T > 1$, the top-step
forward variational variance $\sigma_T^2 - \sigma_f^2 \overline{\mathbf{K}}^{(n,m)} /
\lambda_{n,m}^2$ is strictly positive on every mode $(n, m) \in \{1, \dots, 64\}^2$. -/
theorem forwardVariationalStepTVar_pos_of_sixtyFour {σ_T : ℝ} (hσ_T : 1 < σ_T) {n m : ℕ}
    (hn1 : 1 ≤ n) (hn64 : n ≤ 64) (hm1 : 1 ≤ m) (hm64 : m ≤ 64) :
    0 < forwardVariationalStepTVar σ_T (1e-6 : ℝ) n m := by
  rw [forwardVariationalStepTVar_def, ← forwardSpectralStd_sq]
  have hstd_nonneg : 0 ≤ forwardSpectralStd (1e-6 : ℝ) n m := by
    rw [forwardSpectralStd_def]; positivity
  have hstd_lt : forwardSpectralStd (1e-6 : ℝ) n m < σ_T :=
    (forwardSpectralStd_lt_one_of_le_sixtyFour hn1 hn64 hm1 hm64).trans hσ_T
  nlinarith

/-- Top-step variational distribution
$q^{(T)}(\overline{\mathbf{u}}_T^{(n,m)} \mid \mathbf{u}_0, \mathbf{f})$ in the forward DDRM
process. -/
noncomputable def forwardVariationalStepTLaw (f_nm σ_T σ_f : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal f_nm (Real.toNNReal (forwardVariationalStepTVar σ_T σ_f n m))
theorem forwardVariationalStepTLaw_def (f_nm σ_T σ_f : ℝ) (n m : ℕ) :
    forwardVariationalStepTLaw f_nm σ_T σ_f n m =
      gaussianReal f_nm (Real.toNNReal (forwardVariationalStepTVar σ_T σ_f n m)) := by rfl

/-- DDRM top-step sampling distribution
$p_\theta^{(T)}(\overline{\mathbf{u}}_T^{(n,m)} \mid \mathbf{f})$. -/
noncomputable def forwardSamplingStepTLaw (f_nm σ_T σ_f : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal f_nm (Real.toNNReal (forwardVariationalStepTVar σ_T σ_f n m))
theorem forwardSamplingStepTLaw_def (f_nm σ_T σ_f : ℝ) (n m : ℕ) :
    forwardSamplingStepTLaw f_nm σ_T σ_f n m =
      gaussianReal f_nm (Real.toNNReal (forwardVariationalStepTVar σ_T σ_f n m)) := by rfl

/-- $p_\theta^{(T)}(\overline{\mathbf{u}}_T^{(n,m)} \mid \mathbf{f})$ coincides with
$q^{(T)}(\overline{\mathbf{u}}_T^{(n,m)} \mid \mathbf{u}_0, \mathbf{f})$. -/
theorem forwardSamplingStepTLaw_eq_variationalStepTLaw (f_nm σ_T σ_f : ℝ) (n m : ℕ) :
    forwardSamplingStepTLaw f_nm σ_T σ_f n m =
      forwardVariationalStepTLaw f_nm σ_T σ_f n m := by rfl

/-- Mean of the low-noise branch of the step-$t$ forward variational distribution (with magnitude
denominator). -/
noncomputable def forwardLowNoiseMean (u₀_nm f_nm σ_t σ_f η : ℝ) (n m : ℕ) : ℝ :=
  u₀_nm + Real.sqrt (1 - η ^ 2) * σ_t * ((f_nm - u₀_nm) / forwardSpectralStd σ_f n m)
theorem forwardLowNoiseMean_def (u₀_nm f_nm σ_t σ_f η : ℝ) (n m : ℕ) :
    forwardLowNoiseMean u₀_nm f_nm σ_t σ_f η n m =
      u₀_nm + Real.sqrt (1 - η ^ 2) * σ_t * ((f_nm - u₀_nm) / forwardSpectralStd σ_f n m) := by
  rfl

/-- Mean of the low-noise branch of the step-$t$ forward variational distribution (with signed
eigenvalue denominator). -/
noncomputable def forwardLowNoiseSignedMean (u₀_nm f_nm σ_t σ_f η : ℝ) (n m : ℕ) : ℝ :=
  u₀_nm + Real.sqrt (1 - η ^ 2) * σ_t * ((f_nm - u₀_nm) / forwardSpectralSignedScale σ_f n m)
theorem forwardLowNoiseSignedMean_def (u₀_nm f_nm σ_t σ_f η : ℝ) (n m : ℕ) :
    forwardLowNoiseSignedMean u₀_nm f_nm σ_t σ_f η n m =
      u₀_nm + Real.sqrt (1 - η ^ 2) * σ_t *
        ((f_nm - u₀_nm) / forwardSpectralSignedScale σ_f n m) := by rfl

/-- Innovation variance $\eta^2 \sigma_t^2$ of the low-noise branch in the step-$t$ forward
variational distribution. -/
def forwardLowNoiseVar (σ_t η : ℝ) : ℝ := η ^ 2 * σ_t ^ 2
theorem forwardLowNoiseVar_def (σ_t η : ℝ) : forwardLowNoiseVar σ_t η = η ^ 2 * σ_t ^ 2 := by rfl

@[simp]
theorem forwardLowNoiseVar_zero_eta (σ_t : ℝ) : forwardLowNoiseVar σ_t 0 = 0 := by
  simp [forwardLowNoiseVar]

theorem forwardLowNoiseVar_nonneg (σ_t η : ℝ) : 0 ≤ forwardLowNoiseVar σ_t η := by
  unfold forwardLowNoiseVar; positivity

/-- Low-noise branch Gaussian distribution for the step-$t$ forward variational transition
(magnitude denominator). -/
noncomputable def forwardLowNoiseLaw (u₀_nm f_nm σ_t σ_f η : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal (forwardLowNoiseMean u₀_nm f_nm σ_t σ_f η n m)
    (NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η))
theorem forwardLowNoiseLaw_def (u₀_nm f_nm σ_t σ_f η : ℝ) (n m : ℕ) :
    forwardLowNoiseLaw u₀_nm f_nm σ_t σ_f η n m =
      gaussianReal (forwardLowNoiseMean u₀_nm f_nm σ_t σ_f η n m)
        (NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η)) := by rfl

/-- Low-noise branch Gaussian distribution for the step-$t$ forward variational transition
(signed denominator). -/
noncomputable def forwardLowNoiseSignedLaw (u₀_nm f_nm σ_t σ_f η : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal (forwardLowNoiseSignedMean u₀_nm f_nm σ_t σ_f η n m)
    (NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η))
theorem forwardLowNoiseSignedLaw_def (u₀_nm f_nm σ_t σ_f η : ℝ) (n m : ℕ) :
    forwardLowNoiseSignedLaw u₀_nm f_nm σ_t σ_f η n m =
      gaussianReal (forwardLowNoiseSignedMean u₀_nm f_nm σ_t σ_f η n m)
        (NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η)) := by rfl

/-- Mean $(1 - \eta_b)\overline{\mathbf{u}}_0^{(n,m)} + \eta_b \overline{\mathbf{f}}^{(n,m)}$ of
the high-noise branch in the step-$t$ forward variational distribution. -/
def forwardHighNoiseMean (u₀_nm f_nm η_b : ℝ) : ℝ := (1 - η_b) * u₀_nm + η_b * f_nm
theorem forwardHighNoiseMean_def (u₀_nm f_nm η_b : ℝ) :
    forwardHighNoiseMean u₀_nm f_nm η_b = (1 - η_b) * u₀_nm + η_b * f_nm := by rfl

@[simp]
theorem forwardHighNoiseMean_zero_eta_b (u₀_nm f_nm : ℝ) :
    forwardHighNoiseMean u₀_nm f_nm 0 = u₀_nm := by simp [forwardHighNoiseMean]

@[simp]
theorem forwardHighNoiseMean_one_eta_b (u₀_nm f_nm : ℝ) :
    forwardHighNoiseMean u₀_nm f_nm 1 = f_nm := by simp [forwardHighNoiseMean]

/-- Innovation variance
$\sigma_t^2 - \frac{\sigma_f^2 \overline{\mathbf{K}}^{(n,m)}}{\lambda_{n,m}^2} \eta_b^2$ of the
high-noise branch in the step-$t$ forward variational distribution. -/
noncomputable def forwardHighNoiseVar (σ_t σ_f η_b : ℝ) (n m : ℕ) : ℝ :=
  σ_t ^ 2 - forwardSpectralVar σ_f n m * η_b ^ 2
theorem forwardHighNoiseVar_def (σ_t σ_f η_b : ℝ) (n m : ℕ) :
    forwardHighNoiseVar σ_t σ_f η_b n m = σ_t ^ 2 - forwardSpectralVar σ_f n m * η_b ^ 2 := by rfl

/-- Nonnegativity of `forwardHighNoiseVar` in the high-noise regime. -/
theorem forwardHighNoiseVar_nonneg_of_ge {σ_t σ_f η_b : ℝ} {n m : ℕ}
    (hσ_f : 0 ≤ σ_f) (hσ_t : forwardSpectralStd σ_f n m ≤ σ_t)
    (hη₀ : 0 ≤ η_b) (hη₁ : η_b ≤ 1) :
    0 ≤ forwardHighNoiseVar σ_t σ_f η_b n m := by
  unfold forwardHighNoiseVar
  have hstd_nonneg : 0 ≤ forwardSpectralStd σ_f n m := by unfold forwardSpectralStd; positivity
  have hsq : forwardSpectralVar σ_f n m ≤ σ_t ^ 2 := by rw [← forwardSpectralStd_sq]; nlinarith
  have hη_sq : η_b ^ 2 ≤ 1 := by nlinarith
  have hvar_nonneg : 0 ≤ forwardSpectralVar σ_f n m := forwardSpectralVar_nonneg σ_f n m
  nlinarith

/-- High-noise branch Gaussian distribution for the step-$t$ forward variational transition. -/
noncomputable def forwardHighNoiseLaw (u₀_nm f_nm σ_t σ_f η_b : ℝ) (n m : ℕ) : Measure ℝ :=
  gaussianReal (forwardHighNoiseMean u₀_nm f_nm η_b)
    (Real.toNNReal (forwardHighNoiseVar σ_t σ_f η_b n m))
theorem forwardHighNoiseLaw_def (u₀_nm f_nm σ_t σ_f η_b : ℝ) (n m : ℕ) :
    forwardHighNoiseLaw u₀_nm f_nm σ_t σ_f η_b n m =
      gaussianReal (forwardHighNoiseMean u₀_nm f_nm η_b)
        (Real.toNNReal (forwardHighNoiseVar σ_t σ_f η_b n m)) := by rfl

/-- Combined piecewise step-$t$ forward variational distribution
$q^{(t)}(\overline{\mathbf{u}}_t^{(n,m)} \mid \mathbf{u}_0, \mathbf{u}_{t+1}, \mathbf{f})$. -/
noncomputable def forwardVariationalStepLaw (u₀_nm f_nm σ_t σ_f η η_b : ℝ) (n m : ℕ) :
    Measure ℝ :=
  if σ_t < forwardSpectralStd σ_f n m then forwardLowNoiseLaw u₀_nm f_nm σ_t σ_f η n m
  else forwardHighNoiseLaw u₀_nm f_nm σ_t σ_f η_b n m
theorem forwardVariationalStepLaw_def (u₀_nm f_nm σ_t σ_f η η_b : ℝ) (n m : ℕ) :
    forwardVariationalStepLaw u₀_nm f_nm σ_t σ_f η η_b n m =
      if σ_t < forwardSpectralStd σ_f n m then forwardLowNoiseLaw u₀_nm f_nm σ_t σ_f η n m
      else forwardHighNoiseLaw u₀_nm f_nm σ_t σ_f η_b n m := by rfl

/-- Combined piecewise step-$t$ forward DDRM sampling distribution
$p_\theta^{(t)}(\overline{\mathbf{u}}_t^{(n,m)} \mid \mathbf{u}_{t+1}, \mathbf{f})$. -/
noncomputable def forwardSamplingStepLaw (u_θ_nm f_nm σ_t σ_f η η_b : ℝ) (n m : ℕ) :
    Measure ℝ :=
  forwardVariationalStepLaw u_θ_nm f_nm σ_t σ_f η η_b n m
theorem forwardSamplingStepLaw_def (u_θ_nm f_nm σ_t σ_f η η_b : ℝ) (n m : ℕ) :
    forwardSamplingStepLaw u_θ_nm f_nm σ_t σ_f η η_b n m =
      forwardVariationalStepLaw u_θ_nm f_nm σ_t σ_f η η_b n m := by rfl

/-! ### 3. Proof of the Forward DDRM Gaussian Marginal Property -/

/-- Top-step ($t = T$) forward DDRM Gaussian marginal identity (measure convolution form). -/
theorem forwardVariationalStepT_marginal (u₀_nm σ_T σ_f : ℝ) (n m : ℕ)
    (hσ_T : forwardSpectralVar σ_f n m ≤ σ_T ^ 2) :
    (forwardObsLaw u₀_nm σ_f n m) ∗
      (gaussianReal 0 (Real.toNNReal (forwardVariationalStepTVar σ_T σ_f n m))) =
        gaussianReal u₀_nm (NNReal.mk (σ_T ^ 2) (sq_nonneg σ_T)) := by
  rw [forwardObsLaw_def, gaussianReal_conv_gaussianReal, add_zero]
  congr 1; ext
  rw [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_mk,
    Real.coe_toNNReal _ (forwardVariationalStepTVar_nonneg hσ_T), forwardVariationalStepTVar_def]
  ring

/-- Top-step ($t = T$) forward DDRM Gaussian marginal identity (`Measure.bind` form). -/
theorem forwardVariationalStepT_bind (u₀_nm σ_T σ_f : ℝ) (n m : ℕ)
    (hσ_T : forwardSpectralVar σ_f n m ≤ σ_T ^ 2) :
    (forwardObsLaw u₀_nm σ_f n m).bind
        (fun f_nm ↦ forwardVariationalStepTLaw f_nm σ_T σ_f n m) =
      gaussianReal u₀_nm (NNReal.mk (σ_T ^ 2) (sq_nonneg σ_T)) := by
  have hfun : (fun f_nm ↦ forwardVariationalStepTLaw f_nm σ_T σ_f n m) =
      fun f_nm ↦ gaussianReal (0 + 1 * f_nm)
        (Real.toNNReal (forwardVariationalStepTVar σ_T σ_f n m)) := by
    ext f_nm; rw [forwardVariationalStepTLaw_def, zero_add, one_mul]
  have hid : (fun y : ℝ ↦ 0 + 1 * y) = id := by ext y; simp
  rw [hfun, forwardObsLaw_def, gaussianReal_bind_affine_gaussianReal, hid, Measure.map_id,
    ← forwardObsLaw_def]
  exact forwardVariationalStepT_marginal u₀_nm σ_T σ_f n m hσ_T

/-- Top-step ($t = T$) forward DDRM Gaussian marginal identity (random-variable `HasLaw` form). -/
theorem forwardVariationalStepT_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {F_nm ε : Ω_P → ℝ} (u₀_nm σ_T σ_f : ℝ) (n m : ℕ)
    (hσ_T : forwardSpectralVar σ_f n m ≤ σ_T ^ 2)
    (hF : HasLaw F_nm (forwardObsLaw u₀_nm σ_f n m) P)
    (hε : HasLaw ε (gaussianReal 0 (Real.toNNReal (forwardVariationalStepTVar σ_T σ_f n m))) P)
    (hindep : IndepFun F_nm ε P) :
    HasLaw (fun ω ↦ F_nm ω + ε ω) (gaussianReal u₀_nm (NNReal.mk (σ_T ^ 2) (sq_nonneg σ_T))) P := by
  rw [forwardObsLaw_def] at hF
  have hadd := hindep.hasLaw_fun_add hF hε
  rwa [← forwardObsLaw_def, forwardVariationalStepT_marginal u₀_nm σ_T σ_f n m hσ_T] at hadd

/-- Step-$t$ low-noise branch forward DDRM Gaussian marginal identity (measure convolution form). -/
theorem forwardLowNoise_marginal (u₀_nm σ_t σ_f η : ℝ) {n m : ℕ}
    (hσ_f : σ_f ≠ 0) (hnm : 0 < n ∨ 0 < m) (hη : η ^ 2 ≤ 1) :
    ((forwardObsLaw u₀_nm σ_f n m).map
      (fun f_nm ↦ forwardLowNoiseMean u₀_nm f_nm σ_t σ_f η n m)) ∗
      (gaussianReal 0 (NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η))) =
        gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) :=
  gaussianReal_lowNoise_conv u₀_nm σ_t η (forwardSpectralStd σ_f n m)
    (NNReal.mk (forwardSpectralVar σ_f n m) (forwardSpectralVar_nonneg σ_f n m))
    (forwardSpectralStd_ne_zero hσ_f hnm) (forwardSpectralStd_sq σ_f n m) hη

/-- Step-$t$ low-noise branch forward DDRM Gaussian marginal identity (random-variable `HasLaw`
form). -/
theorem forwardLowNoise_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {F_nm ε : Ω_P → ℝ} (u₀_nm σ_t σ_f η : ℝ) {n m : ℕ}
    (hσ_f : σ_f ≠ 0) (hnm : 0 < n ∨ 0 < m) (hη : η ^ 2 ≤ 1)
    (hF : HasLaw F_nm (forwardObsLaw u₀_nm σ_f n m) P)
    (hε : HasLaw ε
      (gaussianReal 0 (NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η))) P)
    (hindep : IndepFun F_nm ε P) :
    HasLaw (fun ω ↦ forwardLowNoiseMean u₀_nm (F_nm ω) σ_t σ_f η n m + ε ω)
      (gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P :=
  hasLaw_gaussianReal_lowNoise u₀_nm σ_t η (forwardSpectralStd σ_f n m)
    (NNReal.mk (forwardSpectralVar σ_f n m) (forwardSpectralVar_nonneg σ_f n m))
    (forwardSpectralStd_ne_zero hσ_f hnm) (forwardSpectralStd_sq σ_f n m) hη hF hε hindep

/-- Step-$t$ low-noise branch forward DDRM Gaussian marginal identity (signed denominator, measure
convolution form). -/
theorem forwardLowNoiseSigned_marginal (u₀_nm σ_t σ_f η : ℝ) {n m : ℕ}
    (hσ_f : σ_f ≠ 0) (hnm : 0 < n ∨ 0 < m) (hη : η ^ 2 ≤ 1) :
    ((forwardObsLaw u₀_nm σ_f n m).map
      (fun f_nm ↦ forwardLowNoiseSignedMean u₀_nm f_nm σ_t σ_f η n m)) ∗
      (gaussianReal 0 (NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η))) =
        gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) :=
  gaussianReal_lowNoise_conv u₀_nm σ_t η (forwardSpectralSignedScale σ_f n m)
    (NNReal.mk (forwardSpectralVar σ_f n m) (forwardSpectralVar_nonneg σ_f n m))
    (forwardSpectralSignedScale_ne_zero hσ_f hnm) (forwardSpectralSignedScale_sq σ_f n m) hη

/-- Step-$t$ low-noise branch forward DDRM Gaussian marginal identity (signed denominator, `HasLaw`
form). -/
theorem forwardLowNoiseSigned_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {F_nm ε : Ω_P → ℝ} (u₀_nm σ_t σ_f η : ℝ) {n m : ℕ}
    (hσ_f : σ_f ≠ 0) (hnm : 0 < n ∨ 0 < m) (hη : η ^ 2 ≤ 1)
    (hF : HasLaw F_nm (forwardObsLaw u₀_nm σ_f n m) P)
    (hε : HasLaw ε
      (gaussianReal 0 (NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η))) P)
    (hindep : IndepFun F_nm ε P) :
    HasLaw (fun ω ↦ forwardLowNoiseSignedMean u₀_nm (F_nm ω) σ_t σ_f η n m + ε ω)
      (gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P :=
  hasLaw_gaussianReal_lowNoise u₀_nm σ_t η (forwardSpectralSignedScale σ_f n m)
    (NNReal.mk (forwardSpectralVar σ_f n m) (forwardSpectralVar_nonneg σ_f n m))
    (forwardSpectralSignedScale_ne_zero hσ_f hnm)
    (forwardSpectralSignedScale_sq σ_f n m) hη hF hε hindep

/-- Step-$t$ high-noise branch forward DDRM Gaussian marginal identity (measure convolution
form). -/
theorem forwardHighNoise_marginal (u₀_nm σ_t σ_f η_b : ℝ) (n m : ℕ)
    (hvar : forwardSpectralVar σ_f n m * η_b ^ 2 ≤ σ_t ^ 2) :
    ((forwardObsLaw u₀_nm σ_f n m).map
      (fun f_nm ↦ forwardHighNoiseMean u₀_nm f_nm η_b)) ∗
      (gaussianReal 0 (Real.toNNReal (forwardHighNoiseVar σ_t σ_f η_b n m))) =
        gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) := by
  rw [forwardObsLaw_def]
  exact gaussianReal_affine_conv_zero_eq_of_eq _ _ _ _ _ _ _ (by ring)
    (by rw [forwardHighNoiseVar_def, Real.coe_toNNReal _ (sub_nonneg.mpr hvar), NNReal.coe_mk,
      NNReal.coe_mk]; ring)

/-- Step-$t$ high-noise branch forward DDRM Gaussian marginal identity (random-variable `HasLaw`
form). -/
theorem forwardHighNoise_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {F_nm ε : Ω_P → ℝ} (u₀_nm σ_t σ_f η_b : ℝ) (n m : ℕ)
    (hvar : forwardSpectralVar σ_f n m * η_b ^ 2 ≤ σ_t ^ 2)
    (hF : HasLaw F_nm (forwardObsLaw u₀_nm σ_f n m) P)
    (hε : HasLaw ε (gaussianReal 0 (Real.toNNReal (forwardHighNoiseVar σ_t σ_f η_b n m))) P)
    (hindep : IndepFun F_nm ε P) :
    HasLaw (fun ω ↦ forwardHighNoiseMean u₀_nm (F_nm ω) η_b + ε ω)
      (gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P := by
  rw [forwardObsLaw_def] at hF
  exact hasLaw_gaussianReal_affine_add_indep_of_eq hF hε hindep ((1 - η_b) * u₀_nm) η_b _ _
    (by ring) (by rw [forwardHighNoiseVar_def, Real.coe_toNNReal _ (sub_nonneg.mpr hvar),
      NNReal.coe_mk, NNReal.coe_mk]; ring)

/-- Unified piecewise conditional mean for the step-$t$ forward DDRM variational transition. -/
noncomputable def forwardVariationalStepMean (u₀_nm f_nm σ_t σ_f η η_b : ℝ) (n m : ℕ) : ℝ :=
  if σ_t < forwardSpectralStd σ_f n m then forwardLowNoiseMean u₀_nm f_nm σ_t σ_f η n m
  else forwardHighNoiseMean u₀_nm f_nm η_b
theorem forwardVariationalStepMean_def (u₀_nm f_nm σ_t σ_f η η_b : ℝ) (n m : ℕ) :
    forwardVariationalStepMean u₀_nm f_nm σ_t σ_f η η_b n m =
      if σ_t < forwardSpectralStd σ_f n m then forwardLowNoiseMean u₀_nm f_nm σ_t σ_f η n m
      else forwardHighNoiseMean u₀_nm f_nm η_b := by rfl

/-- Unified piecewise innovation variance for the step-$t$ forward DDRM variational transition. -/
noncomputable def forwardVariationalStepVar (σ_t σ_f η η_b : ℝ) (n m : ℕ) : ℝ≥0 :=
  if σ_t < forwardSpectralStd σ_f n m then
    NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η)
  else Real.toNNReal (forwardHighNoiseVar σ_t σ_f η_b n m)
theorem forwardVariationalStepVar_def (σ_t σ_f η η_b : ℝ) (n m : ℕ) :
    forwardVariationalStepVar σ_t σ_f η η_b n m =
      if σ_t < forwardSpectralStd σ_f n m then
        NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η)
      else Real.toNNReal (forwardHighNoiseVar σ_t σ_f η_b n m) := by rfl

private theorem exists_forwardVariationalStep_affine (u₀_nm σ_t σ_f η η_b : ℝ) {n m : ℕ}
    (hσ_f : 0 < σ_f) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1) :
    ∃ (a b : ℝ) (v₁ : ℝ≥0),
      (∀ f_nm, forwardVariationalStepLaw u₀_nm f_nm σ_t σ_f η η_b n m =
        gaussianReal (a + b * f_nm) v₁) ∧
      (∀ f_nm, forwardVariationalStepMean u₀_nm f_nm σ_t σ_f η η_b n m = a + b * f_nm) ∧
      forwardVariationalStepVar σ_t σ_f η η_b n m = v₁ ∧
      a + b * u₀_nm = u₀_nm ∧
      b ^ 2 * forwardSpectralVar σ_f n m + (v₁ : ℝ) = σ_t ^ 2 := by
  by_cases hlt : σ_t < forwardSpectralStd σ_f n m
  · let b := Real.sqrt (1 - η ^ 2) * σ_t / forwardSpectralStd σ_f n m
    let a := u₀_nm - b * u₀_nm
    refine ⟨a, b, NNReal.mk (forwardLowNoiseVar σ_t η) (forwardLowNoiseVar_nonneg σ_t η),
      ?_, ?_, ite_eq_left hlt, by simp only [a]; ring, ?_⟩
    · intro f_nm
      rw [forwardVariationalStepLaw_def, ite_eq_left hlt, forwardLowNoiseLaw_def,
        forwardLowNoiseMean_def]
      dsimp only [a, b]; ring_nf
    · intro f_nm
      rw [forwardVariationalStepMean_def, ite_eq_left hlt, forwardLowNoiseMean_def]
      dsimp only [a, b]; ring
    · simp only [NNReal.coe_mk, forwardLowNoiseVar_def, b, div_pow, mul_pow,
        Real.sq_sqrt (sub_nonneg.mpr hη), forwardSpectralStd_sq]
      have hv_ne : forwardSpectralVar σ_f n m ≠ 0 := by
        rw [← forwardSpectralStd_sq]
        exact pow_ne_zero 2 (forwardSpectralStd_ne_zero hσ_f.ne' hnm)
      rw [div_mul_cancel₀ _ hv_ne]; ring
  · have hlt' := hlt; push Not at hlt'
    have hvar_nn := forwardHighNoiseVar_nonneg_of_ge hσ_f.le hlt' hη_b₀ hη_b₁
    refine ⟨(1 - η_b) * u₀_nm, η_b, Real.toNNReal (forwardHighNoiseVar σ_t σ_f η_b n m),
      ?_, ?_, ite_eq_right hlt, by ring, ?_⟩
    · intro f_nm
      rw [forwardVariationalStepLaw_def, ite_eq_right hlt, forwardHighNoiseLaw_def,
        forwardHighNoiseMean_def]
    · intro f_nm; rw [forwardVariationalStepMean_def, ite_eq_right hlt, forwardHighNoiseMean_def]
    · rw [Real.coe_toNNReal _ hvar_nn, forwardHighNoiseVar_def]; ring

/-- Unified piecewise Gaussian marginal property for the forward DDRM variational transition
(measure convolution form). -/
theorem prop_variational_forward_marginal (u₀_nm σ_t σ_f η η_b : ℝ) {n m : ℕ}
    (hσ_f : 0 < σ_f) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1) :
    ((forwardObsLaw u₀_nm σ_f n m).map
      (fun f_nm ↦ forwardVariationalStepMean u₀_nm f_nm σ_t σ_f η η_b n m)) ∗
      (gaussianReal 0 (forwardVariationalStepVar σ_t σ_f η η_b n m)) =
        gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) := by
  rcases exists_forwardVariationalStep_affine u₀_nm σ_t σ_f η η_b hσ_f hnm hη hη_b₀ hη_b₁ with
    ⟨a, b, v₁, _, hmean, hvar, hm, hv⟩
  rw [show (fun f_nm ↦ forwardVariationalStepMean u₀_nm f_nm σ_t σ_f η η_b n m) =
      fun f_nm ↦ a + b * f_nm from funext hmean, hvar, forwardObsLaw_def]
  exact gaussianReal_affine_conv_zero_eq_of_eq _ _ a b v₁ _ _ hm hv

/-- Unified piecewise Gaussian marginal property for the forward DDRM variational transition
(`Measure.bind` transition kernel form). -/
theorem prop_variational_forward_bind (u₀_nm σ_t σ_f η η_b : ℝ) {n m : ℕ}
    (hσ_f : 0 < σ_f) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1) :
    (forwardObsLaw u₀_nm σ_f n m).bind
        (fun f_nm ↦ forwardVariationalStepLaw u₀_nm f_nm σ_t σ_f η η_b n m) =
      gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) := by
  rcases exists_forwardVariationalStep_affine u₀_nm σ_t σ_f η η_b hσ_f hnm hη hη_b₀ hη_b₁ with
    ⟨a, b, v₁, hlaw, _, _, hm, hv⟩
  rw [funext hlaw, forwardObsLaw_def, gaussianReal_bind_affine_gaussianReal]
  exact gaussianReal_affine_conv_zero_eq_of_eq _ _ a b v₁ _ _ hm hv

/-- Unified piecewise Gaussian marginal property for the forward DDRM variational transition
(random-variable `HasLaw` form). -/
theorem prop_variational_forward_hasLaw {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {F_nm ε : Ω_P → ℝ} (u₀_nm σ_t σ_f η η_b : ℝ) {n m : ℕ}
    (hσ_f : 0 < σ_f) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1)
    (hF : HasLaw F_nm (forwardObsLaw u₀_nm σ_f n m) P)
    (hε : HasLaw ε (gaussianReal 0 (forwardVariationalStepVar σ_t σ_f η η_b n m)) P)
    (hindep : IndepFun F_nm ε P) :
    HasLaw (fun ω ↦ forwardVariationalStepMean u₀_nm (F_nm ω) σ_t σ_f η η_b n m + ε ω)
      (gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t))) P := by
  rcases exists_forwardVariationalStep_affine u₀_nm σ_t σ_f η η_b hσ_f hnm hη hη_b₀ hη_b₁ with
    ⟨a, b, v₁, _, hmean, hvar, hm, hv⟩
  rw [hvar] at hε
  rw [show (fun ω ↦ forwardVariationalStepMean u₀_nm (F_nm ω) σ_t σ_f η η_b n m + ε ω) =
      fun ω ↦ (a + b * F_nm ω) + ε ω by ext ω; rw [hmean]]
  exact hasLaw_gaussianReal_affine_add_indep_of_eq hF hε hindep a b _ _ hm hv

/-- At $t = 0$ ($\sigma_0 = 0$), $\mathcal{N}(\overline{\mathbf{u}}_0^{(n,m)}, \sigma_0^2)$
collapses to the Dirac point mass $\delta_{\overline{\mathbf{u}}_0^{(n,m)}}$. -/
theorem forwardMarginal_zero_noise (u₀_nm : ℝ) :
    gaussianReal u₀_nm (NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0)) = Measure.dirac u₀_nm := by
  have h0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by ext; simp
  rw [h0, gaussianReal_zero_var]

/-! ### 4. Forward Statement-Discrepancy Counterexamples -/

/-- Upper bound $\overline{\mathbf{K}}^{(1,1)} < 4$ on the fundamental mode $(n, m) = (1, 1)$. -/
theorem dstVarianceCoeff_one_one_lt_four : dstVarianceCoeff 1 1 < 4 := by
  rw [dstVarianceCoeff_def]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have habs : |eigenvalue2D 1 1| = Real.pi ^ 2 * 2 := by rw [abs_eigenvalue2D]; norm_num
  have hinv : 1 / |eigenvalue2D 1 1| < 1 := by rw [habs, div_lt_iff₀ (by positivity)]; nlinarith
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmax : ((max (1 : ℕ) 1 : ℕ) : ℝ) = 1 := by norm_num
  have hpos : 0 ≤ 1 / |eigenvalue2D 1 1| + Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
  rw [hmax, mul_one]; nlinarith

/-- Concrete counterexample showing that under the paper's forward-problem parameters
($\sigma_f = 10^{-6}$, $\sigma_T = 2 > 1$, mode $(1, 1)$), the true marginal distribution
$\mathcal{N}(\overline{\mathbf{u}}_0^{(1,1)}, \sigma_T^2)$ is unequal to the main-text formula
$\mathcal{N}(\overline{\mathbf{u}}_0^{(1,1)}, \sigma_f^2 \overline{\mathbf{K}}^{(1,1)})$. -/
theorem prop_variational_forward_main_text_variance_discrepancy (u₀_11 : ℝ) :
    gaussianReal u₀_11 (NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg 2)) ≠
      gaussianReal u₀_11
        (NNReal.mk ((1e-6 : ℝ) ^ 2 * dstVarianceCoeff 1 1)
          (mul_nonneg (sq_nonneg _) (dstVarianceCoeff_nonneg 1 1))) := by
  intro h
  have hval : ((2 : ℝ) ^ 2 : ℝ) = (1e-6 : ℝ) ^ 2 * dstVarianceCoeff 1 1 :=
    congrArg NNReal.toReal (gaussianReal_ext_iff.mp h).2
  linarith [dstVarianceCoeff_one_one_lt_four]

/-- `Measure.bind` counterexample for the forward variational marginal under the forward-problem
parameters ($\sigma_f = 10^{-6}$, $\sigma_t = 2$, $\eta = 8 \times 10^{-9}$,
$\eta_b = 9 \times 10^{-9}$, mode $(1, 1)$). -/
theorem prop_variational_forward_bind_ne_main_text (u₀_11 : ℝ) :
    (forwardObsLaw u₀_11 (1e-6) 1 1).bind
        (fun f_11 ↦ forwardVariationalStepLaw u₀_11 f_11 2 (1e-6) (8e-9) (9e-9) 1 1) ≠
      gaussianReal u₀_11
        (NNReal.mk ((1e-6 : ℝ) ^ 2 * dstVarianceCoeff 1 1)
          (mul_nonneg (sq_nonneg _) (dstVarianceCoeff_nonneg 1 1))) := by
  rw [prop_variational_forward_bind u₀_11 2 (1e-6) (8e-9) (9e-9) (by norm_num)
    (Or.inl Nat.one_pos) (by norm_num) (by norm_num) (by norm_num)]
  exact prop_variational_forward_main_text_variance_discrepancy u₀_11

/-- `Measure.bind` counterexample for the top-step ($t = T$) forward variational marginal under
the forward-problem parameters ($\sigma_f = 10^{-6}$, $\sigma_T = 2$, mode $(1, 1)$). -/
theorem prop_variational_forward_stepT_bind_ne_main_text (u₀_11 : ℝ) :
    (forwardObsLaw u₀_11 (1e-6) 1 1).bind
        (fun f_11 ↦ forwardVariationalStepTLaw f_11 2 (1e-6) 1 1) ≠
      gaussianReal u₀_11
        (NNReal.mk ((1e-6 : ℝ) ^ 2 * dstVarianceCoeff 1 1)
          (mul_nonneg (sq_nonneg _) (dstVarianceCoeff_nonneg 1 1))) := by
  have hstd_nonneg : 0 ≤ forwardSpectralStd (1e-6 : ℝ) 1 1 := by
    rw [forwardSpectralStd_def]; positivity
  have hstd_lt : forwardSpectralStd (1e-6 : ℝ) 1 1 < 1 :=
    forwardSpectralStd_lt_one_of_le_sixtyFour le_rfl (by norm_num) le_rfl (by norm_num)
  have hvar_le : forwardSpectralVar (1e-6) 1 1 ≤ (2 : ℝ) ^ 2 := by
    rw [← forwardSpectralStd_sq]; nlinarith
  rw [forwardVariationalStepT_bind u₀_11 2 (1e-6) 1 1 hvar_le]
  exact prop_variational_forward_main_text_variance_discrepancy u₀_11

/-- Explicit counterexample showing why the literal signed threshold
$\sigma_t \ge \sigma_f \sqrt{\overline{\mathbf{K}}^{(n,m)}} / \lambda_{n,m}$ in
`eq:variational_forward_t` produces a negative high-noise variance: because $\lambda_{n,m} < 0$,
taking $\sigma_t = 1$, $\sigma_f = 100$, $(n, m) = (1, 1)$, and $\eta_b = 1$ satisfies
$\sigma_t \ge \sigma_f \sqrt{\overline{\mathbf{K}}^{(1,1)}} / \lambda_{1,1}$ while yielding
$\sigma_t^2 - (\sigma_f^2 \overline{\mathbf{K}}^{(1,1)} / \lambda_{1,1}^2) \eta_b^2 < 0$. -/
theorem forward_signed_eigenvalue_threshold_variance_neg :
    (0 : ℝ) < 1 ∧ forwardSpectralSignedScale 100 1 1 ≤ 1 ∧
      forwardHighNoiseVar 1 100 1 1 1 < 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [forwardSpectralSignedScale_def]
    have hlam_neg : eigenvalue2D 1 1 < 0 := eigenvalue2D_neg (Or.inl Nat.one_pos)
    have hnum_nonneg : 0 ≤ (100 : ℝ) * Real.sqrt (dstVarianceCoeff 1 1) := by positivity
    have hdiv_nonpos : (100 : ℝ) * Real.sqrt (dstVarianceCoeff 1 1) / eigenvalue2D 1 1 ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum_nonneg hlam_neg.le
    linarith
  · rw [forwardHighNoiseVar_def, forwardSpectralVar_def]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hlam_sq_pos : 0 < (eigenvalue2D 1 1) ^ 2 :=
      sq_pos_of_ne_zero (eigenvalue2D_ne_zero (Or.inl Nat.one_pos))
    have hlam_sq_lt : (eigenvalue2D 1 1) ^ 2 < 1024 := by
      have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith
      rw [eigenvalue2D_eq_neg_pi_sq_mul]
      norm_num
      nlinarith
    have hK_gt : (0.4761 : ℝ) < dstVarianceCoeff 1 1 := by
      rw [dstVarianceCoeff_eq_sq_dstVarianceFactor, dstVarianceFactor_def]
      have hlog_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hinv_pos : 0 < 1 / (Real.pi ^ 2 * (((1 : ℕ) : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2)) := by
        positivity
      have hmax : ((max (1 : ℕ) 1 : ℕ) : ℝ) = 1 := by norm_num
      rw [hmax, mul_one]
      nlinarith
    have hvar_gt : (1 : ℝ) < (100 : ℝ) ^ 2 * dstVarianceCoeff 1 1 / (eigenvalue2D 1 1) ^ 2 := by
      rw [lt_div_iff₀ hlam_sq_pos]
      nlinarith
    nlinarith

/-- Disproof of the literal main-text Equation (21) marginal variance in Proposition 4
(`prop:variational_forward`, `colt2024-sample.tex:241-246`) under the standing hypotheses
$\sigma_f > 0$, $n, m \ge 1$, $\eta^2 \le 1$, $0 \le \eta_b \le 1$: for any $\sigma_t > 0$ with
$\sigma_t^2 \ne \sigma_f^2 \overline{\mathbf{K}}^{(n,m)}$, the true variational marginal
$\mathcal{N}(\overline{\mathbf{u}}_0^{(n,m)}, \sigma_t^2)$ (Appendix E, `colt2024-sample.tex:656,
666`) is unequal to $\mathcal{N}(\overline{\mathbf{u}}_0^{(n,m)}, \sigma_f^2
\overline{\mathbf{K}}^{(n,m)})$. -/
theorem prop_variational_forward_false_literal (u₀_nm σ_t σ_f η η_b : ℝ) {n m : ℕ}
    (hσ_f : 0 < σ_f) (hnm : 0 < n ∨ 0 < m)
    (hη : η ^ 2 ≤ 1) (hη_b₀ : 0 ≤ η_b) (hη_b₁ : η_b ≤ 1)
    (hne : σ_t ^ 2 ≠ σ_f ^ 2 * dstVarianceCoeff n m) :
    (forwardObsLaw u₀_nm σ_f n m).bind
        (fun f_nm ↦ forwardVariationalStepLaw u₀_nm f_nm σ_t σ_f η η_b n m) ≠
      gaussianReal u₀_nm
        (NNReal.mk (σ_f ^ 2 * dstVarianceCoeff n m)
          (mul_nonneg (sq_nonneg σ_f) (dstVarianceCoeff_nonneg n m))) := by
  rw [prop_variational_forward_bind u₀_nm σ_t σ_f η η_b hσ_f hnm hη hη_b₀ hη_b₁]
  intro h
  have hval : σ_t ^ 2 = σ_f ^ 2 * dstVarianceCoeff n m :=
    congrArg NNReal.toReal (gaussianReal_ext_iff.mp h).2
  exact hne hval

/-- Standing-hypothesis non-vacuity witness for Proposition 4 (`prop:variational_forward`) and
its literal main-text variance disproof using Section 5.1 forward parameters ($\sigma_f = 10^{-6}$,
$\sigma_t = 2 > 1$, $\eta = 8 \times 10^{-9}$, $\eta_b = 9 \times 10^{-9}$, mode $(1, 1)$). -/
theorem prop_variational_forward_standing_nonvacuity :
    ∃ (u₀_nm σ_t σ_f η η_b : ℝ) (n m : ℕ),
      0 < σ_f ∧ (0 < n ∨ 0 < m) ∧ η ^ 2 ≤ 1 ∧ 0 ≤ η_b ∧ η_b ≤ 1 ∧
      σ_f / (Real.pi * Real.sqrt 2) < σ_t ∧
      (forwardObsLaw u₀_nm σ_f n m).bind
          (fun f_nm ↦ forwardVariationalStepLaw u₀_nm f_nm σ_t σ_f η η_b n m) =
        gaussianReal u₀_nm (NNReal.mk (σ_t ^ 2) (sq_nonneg σ_t)) ∧
      (forwardObsLaw u₀_nm σ_f n m).bind
          (fun f_nm ↦ forwardVariationalStepLaw u₀_nm f_nm σ_t σ_f η η_b n m) ≠
        gaussianReal u₀_nm
          (NNReal.mk (σ_f ^ 2 * dstVarianceCoeff n m)
            (mul_nonneg (sq_nonneg σ_f) (dstVarianceCoeff_nonneg n m))) := by
  have htract : (1e-6 : ℝ) / (Real.pi * Real.sqrt 2) < 2 := by
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hsq : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hden : 2 ≤ Real.pi * Real.sqrt 2 := by nlinarith
    have hdiv : (1e-6 : ℝ) / (Real.pi * Real.sqrt 2) ≤ (1e-6 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    linarith
  exact ⟨0, 2, 1e-6, 8e-9, 9e-9, 1, 1, by norm_num, Or.inl Nat.one_pos, by norm_num, by norm_num,
    by norm_num, htract,
    prop_variational_forward_bind 0 2 (1e-6) (8e-9) (9e-9) (by norm_num) (Or.inl Nat.one_pos)
      (by norm_num) (by norm_num) (by norm_num),
    prop_variational_forward_bind_ne_main_text 0⟩

end Papers.arxiv_2402_08563
