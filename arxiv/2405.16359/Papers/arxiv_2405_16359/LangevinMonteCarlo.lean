module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import PaperLib.MeasureTheory.OptimalTransport.WeightedSobolevComparison.Linearization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Langevin Monte Carlo

Formalization of Daniel Sanz-Alonso & Omar Al-Ghattas, *A First Course in Monte Carlo Methods*,
`arXiv:2405.16359v1`, Chapter 6 (`\label{chap:diffusions}`, `booksamp.tex`, lines 2410–2728):

* **Section 6.1 (ULA)**: `ulaIterate` (`\label{algo:ULA}`), `gaussianPotential`, `gaussianGradV`,
  `hasGradientAt_gaussianPotential`, `ula_gaussian_recursion` (`\label{eq:ULArecursion}`),
  `ulaMean`, `ulaLimitCov`, `ulaCov`, `ulaCov_eq_geomSum`, `ula_gaussian_hasLaw`
  (`\label{lemma:recursionULA}`), `ula_wasserstein_to_limit_le` (`\label{eq:bound1ULA}`),
  `ula_limit_wasserstein_to_target_le` (`\label{eq:bound2ULA}`),
  `ula_limit_wasserstein_to_target_ge`, `ula_limit_wasserstein_isBigO`, and
  `ula_gaussian_wasserstein_bound` (`\label{thm:ULAtheorem}`).
* **Section 6.2 (MALA)**: `malaProposalDensity`, `malaProposalKernel`, `malaAcceptProb`,
  `malaKernel`, `gibbsTargetMeasure`, `malaKernel_isReversible`, and `malaKernel_invariant`
  (`\label{algo:MALA}`).
* **Section 6.3 (Fokker–Planck)**: `divergence`, `eucGrad`, `eucGrad_gibbsDensity`,
  `eucGrad_log_gibbsDensity`, `fokkerPlanckFlux_eq_zero`, and `fokkerPlanck_stationary_gibbs`
  (`\label{sec:LangevinSDE}`), plus `anisotropic_gaussian_langevin_witness`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Gradient Matrix MatrixOrder NNReal ProbabilityTheory
open scoped RealInnerProductSpace Topology
open Asymptotics Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2405_16359

/-! ### Unadjusted Langevin Algorithm and Gaussian Recursion -/

section ULAAlgorithm

variable {d : ℕ}

/-- Iterates $X^{(n)}$ of the Unadjusted Langevin Algorithm (ULA) with gradient field `gradV`,
step-size `ε`, initial state `x₀`, and noise sequence `ξ`. -/
def ulaIterate (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 => ulaIterate gradV ε x₀ ξ n - ε • gradV (ulaIterate gradV ε x₀ ξ n) +
      Real.sqrt (2 * ε) • ξ n

/-- Base-step evaluation of `ulaIterate`. -/
@[simp] theorem ulaIterate_zero (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ulaIterate gradV ε x₀ ξ 0 = x₀ := rfl

/-- Recursive step evaluation of `ulaIterate`. -/
@[simp] theorem ulaIterate_succ (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ulaIterate gradV ε x₀ ξ (n + 1) =
      ulaIterate gradV ε x₀ ξ n - ε • gradV (ulaIterate gradV ε x₀ ξ n) +
        Real.sqrt (2 * ε) • ξ n := rfl

/-- Quadratic potential $V(x) = \frac{1}{2}\langle x - \mu, H(x - \mu)\rangle$ for
$\mathcal{N}(\mu, H^{-1})$. -/
def gaussianPotential (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - μ, H.toEuclideanLin (x - μ)⟫

/-- Gradient field $\nabla V(x) = H(x - \mu)$ of `gaussianPotential μ H`. -/
def gaussianGradV (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  H.toEuclideanLin (x - μ)

/-- For symmetric $H$, `gaussianPotential μ H` has Fréchet gradient $H(x - \mu)$ at every `x`. -/
theorem hasGradientAt_gaussianPotential (μ : EuclideanSpace ℝ (Fin d))
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (gaussianPotential μ H) (gaussianGradV μ H x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const μ
  have hLsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ L (y - μ)) L x := by
    simpa [Function.comp_def] using L.hasFDerivAt.comp x hsub
  have hsymm (v w : EuclideanSpace ℝ (Fin d)) : ⟪v, L w⟫ = ⟪L v, w⟫ := by
    simpa [L, Matrix.toEuclideanCLM_apply] using
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH v w).symm
  refine ((hsub.inner ℝ hLsub).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    gaussianGradV, smul_eq_mul]
  have h3 : ⟪L (x - μ), v⟫ = ⟪H.toEuclideanLin (x - μ), v⟫ := rfl
  linarith [hsymm (x - μ) v, real_inner_comm v (L (x - μ)), h3]

/-- For symmetric $H$, `gradient (gaussianPotential μ H) x = gaussianGradV μ H x`. -/
theorem gradient_gaussianPotential (μ : EuclideanSpace ℝ (Fin d))
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gaussianPotential μ H) x = gaussianGradV μ H x :=
  (hasGradientAt_gaussianPotential μ hH x).gradient

/-- Centered one-step Gaussian ULA update:
$X^{(n+1)} - \mu = (I - \varepsilon H)(X^{(n)} - \mu) + \sqrt{2\varepsilon}\,\xi^{(n)}$. -/
theorem ulaIterate_gaussian_sub_succ (μ : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ulaIterate (gaussianGradV μ H) ε x₀ ξ (n + 1) - μ =
      ((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H).toEuclideanLin
        (ulaIterate (gaussianGradV μ H) ε x₀ ξ n - μ) + Real.sqrt (2 * ε) • ξ n := by
  simp only [ulaIterate_succ, gaussianGradV, map_sub, map_smul, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]; module

/-- Unrolled Gaussian ULA recursion (`\label{eq:ULArecursion}`). -/
theorem ula_gaussian_recursion (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ulaIterate (gaussianGradV μ H) ε x₀ ξ (n + 1) - μ =
      (((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ (n + 1)).toEuclideanLin (x₀ - μ) +
        Real.sqrt (2 * ε) • ∑ i ∈ Finset.range (n + 1),
          (((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ (n - i)).toEuclideanLin (ξ i) := by
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - ε • H
  induction n with
  | zero => rw [ulaIterate_gaussian_sub_succ, ulaIterate_zero]; simp [A, Matrix.toLpLin_one]
  | succ n ih =>
    rw [ulaIterate_gaussian_sub_succ, ih, map_add, map_smul, map_sum, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul, ← pow_succ']
    have hsum : ∑ i ∈ Finset.range (n + 1), A.toEuclideanLin ((A ^ (n - i)).toEuclideanLin (ξ i)) =
        ∑ i ∈ Finset.range (n + 1), (A ^ (n + 1 - i)).toEuclideanLin (ξ i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, ← pow_succ',
          Nat.sub_add_comm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    rw [hsum]; conv_rhs => rw [Finset.sum_range_succ]
    rw [Nat.sub_self, pow_zero, Matrix.toLpLin_one, LinearMap.id_apply, smul_add, add_assoc]

/-- Closed-form $n$-step Gaussian ULA mean $\mu_n = \mu + (I - \varepsilon H)^n (\mu_0 - \mu)$. -/
def ulaMean (μ μ₀ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  μ + (((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ n).toEuclideanLin (μ₀ - μ)

/-- Asymptotic biased ULA limit covariance
$\Sigma_\varepsilon = (H - \frac{\varepsilon}{2}H^2)^{-1}$. -/
def ulaLimitCov (H : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (H - (ε / 2) • (H * H))⁻¹

/-- Closed-form $n$-step Gaussian ULA covariance
$\Sigma_n = \Sigma_\varepsilon + (I - \varepsilon H)^{2n}(\sigma_0^2 I - \Sigma_\varepsilon)$. -/
def ulaCov (H : Matrix (Fin d) (Fin d) ℝ) (σ₀ ε : ℝ) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ulaLimitCov H ε + ((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ (2 * n) *
    (σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - ulaLimitCov H ε)

/-- Initial ULA mean at $n = 0$ equals $\mu_0$. -/
@[simp] theorem ulaMean_zero (μ μ₀ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) : ulaMean μ μ₀ H ε 0 = μ₀ := by simp [ulaMean, Matrix.toLpLin_one]

/-- Initial ULA covariance at $n = 0$ equals $\sigma_0^2 I$. -/
@[simp] theorem ulaCov_zero (H : Matrix (Fin d) (Fin d) ℝ) (σ₀ ε : ℝ) :
    ulaCov H σ₀ ε 0 = σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [ulaCov]

private lemma mul_pow_two_mul_mul (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    A * A ^ (2 * k) * A = A ^ (2 * (k + 1)) := by
  rw [← pow_succ', ← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]

private lemma isHermitian_one_sub_smul {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (ε : ℝ) : ((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_trivial, hH.eq]

private lemma isHermitian_pow {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).IsHermitian := by
  induction k with
  | zero => exact Matrix.isHermitian_one
  | succ k ih =>
    rw [Matrix.IsHermitian, pow_succ, Matrix.conjTranspose_mul, hA.eq, ih.eq, ← pow_succ', pow_succ]

/-- One-step covariance Lyapunov recursion:
$(I - \varepsilon H)\,\Sigma_n\,(I - \varepsilon H)^{\top} + 2\varepsilon I = \Sigma_{n+1}$. -/
theorem ulaCov_succ_identity {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {ε : ℝ} (hM : IsUnit (H - (ε / 2) • (H * H))) (σ₀ : ℝ) (n : ℕ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) * ulaCov H σ₀ ε n *
        ((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H)ᵀ +
      (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) = ulaCov H σ₀ ε (n + 1) := by
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - ε • H
  set M : Matrix (Fin d) (Fin d) ℝ := H - (ε / 2) • (H * H)
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_one_sub_smul hH ε).eq
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hAM : A * M = M * A := by
    ext i j; simp only [A, M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hcomm : A * M⁻¹ = M⁻¹ * A := by
    rw [← Matrix.one_mul (A * M⁻¹), ← Matrix.nonsing_inv_mul M hdet, Matrix.mul_assoc,
      ← Matrix.mul_assoc M A, ← hAM, Matrix.mul_assoc A M, hMinv, Matrix.mul_one]
  have hfix : A ^ 2 * M⁻¹ + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) = M⁻¹ := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) - A ^ 2 = (2 * ε) • M := by
      ext i j; simp only [A, M, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]; ring
    have h2 := congrArg (· * M⁻¹) h1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hMinv] at h2; rw [← h2]; abel
  have hcdiff : (σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - M⁻¹) * A =
      A * (σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - M⁻¹) := by
    rw [Matrix.sub_mul (σ₀ ^ 2 • 1) M⁻¹ A, Matrix.mul_sub A (σ₀ ^ 2 • 1) M⁻¹,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hcomm]
  rw [hAt]
  change A * (M⁻¹ + A ^ (2 * n) * (σ₀ ^ 2 • 1 - M⁻¹)) * A + (2 * ε) • 1 =
    M⁻¹ + A ^ (2 * (n + 1)) * (σ₀ ^ 2 • 1 - M⁻¹)
  rw [Matrix.mul_add, Matrix.add_mul,
    show A * M⁻¹ * A = A ^ 2 * M⁻¹ by rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, sq],
    show A * (A ^ (2 * n) * (σ₀ ^ 2 • 1 - M⁻¹)) * A = A ^ (2 * (n + 1)) * (σ₀ ^ 2 • 1 - M⁻¹) by
      calc A * (A ^ (2 * n) * (σ₀ ^ 2 • 1 - M⁻¹)) * A
          = A * A ^ (2 * n) * ((σ₀ ^ 2 • 1 - M⁻¹) * A) := by simp only [Matrix.mul_assoc]
        _ = (A * A ^ (2 * n) * A) * (σ₀ ^ 2 • 1 - M⁻¹) := by
            rw [hcdiff]; simp only [Matrix.mul_assoc]
        _ = A ^ (2 * (n + 1)) * (σ₀ ^ 2 • 1 - M⁻¹) := by rw [mul_pow_two_mul_mul],
    add_right_comm, hfix]

/-- Geometric-series identity:
$\sigma_0^2 (I - \varepsilon H)^{2n} + 2\varepsilon \sum_{i=0}^{n-1} (I - \varepsilon H)^{2i}
= \Sigma_n$. -/
theorem ulaCov_eq_geomSum {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {ε : ℝ} (hM : IsUnit (H - (ε / 2) • (H * H))) (σ₀ : ℝ) (n : ℕ) :
    σ₀ ^ 2 • ((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ (2 * n) +
      (2 * ε) • ∑ i ∈ Finset.range n, ((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ (2 * i) =
      ulaCov H σ₀ ε n := by
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - ε • H
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_one_sub_smul hH ε).eq
  induction n with
  | zero => simp [ulaCov]
  | succ n ih =>
    have hstep := ulaCov_succ_identity hH hM σ₀ n; rw [hAt, ← ih] at hstep
    rw [← hstep, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, mul_pow_two_mul_mul,
      Finset.sum_congr rfl fun i _ ↦ mul_pow_two_mul_mul A i,
      Finset.sum_range_succ', pow_zero, smul_add, add_assoc]

/-- The asymptotic ULA limit covariance $\Sigma_\varepsilon$ is positive definite when
$H - \frac{\varepsilon}{2}H^2 \succ 0$. -/
theorem ulaLimitCov_posDef {H : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hM : (H - (ε / 2) • (H * H)).PosDef) : (ulaLimitCov H ε).PosDef := hM.inv

private lemma posSemidef_pow_two_mul {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ (2 * k)).PosSemidef := by
  rw [show A ^ (2 * k) = (A ^ k)ᴴ * (A ^ k) by rw [(isHermitian_pow hA k).eq, two_mul, pow_add]]
  exact Matrix.posSemidef_conjTranspose_mul_self (A ^ k)

private lemma posSemidef_sum_pow_two_mul {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (f : ℕ → ℕ) (m : ℕ) : (∑ i ∈ Finset.range m, A ^ (2 * f i)).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
    (by simpa using Matrix.PosSemidef.zero) fun _ _ ↦ posSemidef_pow_two_mul hA _

/-- The $n$-step ULA covariance $\Sigma_n$ is positive semidefinite for $\varepsilon \ge 0$. -/
theorem ulaCov_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 ≤ ε) (hM : IsUnit (H - (ε / 2) • (H * H))) (σ₀ : ℝ) (n : ℕ) :
    (ulaCov H σ₀ ε n).PosSemidef := by
  rw [← ulaCov_eq_geomSum hH hM σ₀ n]; have hA := isHermitian_one_sub_smul hH ε
  exact ((posSemidef_pow_two_mul hA n).smul (sq_nonneg σ₀)).add
    ((posSemidef_sum_pow_two_mul hA id n).smul (by linarith))

/-- The $n$-step ULA covariance $\Sigma_n$ is positive definite for $\varepsilon > 0$ and
$\sigma_0 \ne 0$. -/
theorem ulaCov_posDef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) (hM : IsUnit (H - (ε / 2) • (H * H))) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    (n : ℕ) : (ulaCov H σ₀ ε n).PosDef := by
  cases n with
  | zero => rw [ulaCov_zero]; exact Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ₀)
  | succ n =>
    rw [← ulaCov_eq_geomSum hH hM σ₀ (n + 1), Finset.sum_range_succ', pow_zero, smul_add,
      ← add_assoc]; have hA := isHermitian_one_sub_smul hH ε
    exact Matrix.PosDef.posSemidef_add
      (((posSemidef_pow_two_mul hA (n + 1)).smul (sq_nonneg σ₀)).add
        ((posSemidef_sum_pow_two_mul hA (· + 1) n).smul (by linarith : 0 ≤ 2 * ε)))
      (Matrix.PosDef.one.smul (by linarith))

/-- The sum of two independent multivariate Gaussian random vectors is multivariate Gaussian with
summed mean and covariance. -/
theorem hasLaw_add_of_indepFun_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    {m₁ m₂ : EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m₁ S₁) P)
    (hY : HasLaw Y (multivariateGaussian m₂ S₂) P) (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω) (multivariateGaussian (m₁ + m₂) (S₁ + S₂)) P := by
  have hconv : multivariateGaussian m₁ S₁ ∗ multivariateGaussian m₂ S₂ =
      multivariateGaussian (m₁ + m₂) (S₁ + S₂) := by
    apply Measure.ext_of_charFun; funext t
    rw [charFun_conv, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
      charFun_multivariateGaussian (hS₁.add hS₂), ← Complex.exp_add]
    congr 1; simp only [inner_add_right, Matrix.add_mulVec, dotProduct_add]; push_cast; ring
  simpa only [hconv] using hXY.hasLaw_fun_add hX hY

private lemma ulaIterate_eq_measurable_comp
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradV : Measurable gradV)
    (ε : ℝ) (S : Finset (Option ℕ)) (hnone : none ∈ S) (n : ℕ) (hmem : ∀ k < n, some k ∈ S) :
    ∃ Φ : (S → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
      Measurable Φ ∧ ∀ x₀ noise, ulaIterate gradV ε x₀ noise n = Φ (fun i ↦ i.1.elim x₀ noise) := by
  have hstep : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - ε • gradV x) :=
    measurable_id.sub (hgradV.const_smul ε)
  have hnoise : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (2 * ε) • x) := by fun_prop
  induction n with
  | zero => exact ⟨fun v ↦ v ⟨none, hnone⟩, measurable_pi_apply (⟨none, hnone⟩ : S), fun _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨Φ, hΦm, hΦeq⟩ := ih fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj)
    have hkS : some k ∈ S := hmem k (Nat.lt_succ_self k)
    exact ⟨fun v ↦ (Φ v - ε • gradV (Φ v)) + Real.sqrt (2 * ε) • v ⟨some k, hkS⟩,
      (hstep.comp hΦm).add (hnoise.comp (measurable_pi_apply (⟨some k, hkS⟩ : S))),
      fun x₀ noise ↦ by rw [ulaIterate_succ, hΦeq x₀ noise]; rfl⟩

/-- Under mutual independence of $(X^{(0)}, \xi^{(0)}, \ldots)$ and measurability of `gradV`,
$X^{(n)}$ is independent of the next noise $\xi^{(n)}$. -/
theorem ulaIterate_indepFun_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradV : Measurable gradV)
    (ε : ℝ) {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : AEMeasurable X₀ P) (hξ : ∀ k, AEMeasurable (ξ k) P)
    (hind : iIndepFun (fun o : Option ℕ ↦ o.elim X₀ ξ) P) (n : ℕ) :
    IndepFun (fun ω ↦ ulaIterate gradV ε (X₀ ω) (fun k ↦ ξ k ω) n) (ξ n) P := by
  let S : Finset (Option ℕ) := insert none ((Finset.range n).image some)
  let T : Finset (Option ℕ) := {some n}
  obtain ⟨Φ, hΦm, hΦeq⟩ := ulaIterate_eq_measurable_comp hgradV ε S (Finset.mem_insert_self _ _) n
    fun k hk ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hk))
  refine ((hind.indepFun_finset₀ S T (by rw [Finset.disjoint_singleton_right]; simp [S])
      fun o ↦ match o with | none => hX₀ | some k => hξ k).comp hΦm
    (measurable_pi_apply (⟨some n, Finset.mem_singleton_self _⟩ : T))).congr
    (ae_of_all P fun ω ↦ (congrArg Φ (funext fun ⟨o, _⟩ ↦ by cases o <;> rfl)).trans
      (hΦeq (X₀ ω) (fun k ↦ ξ k ω)).symm)
    (ae_of_all P fun _ ↦ rfl)

/-- Exact Gaussian law of ULA iterates (`\label{lemma:recursionULA}`): if
$X^{(0)} \sim \mathcal{N}(\mu_0, \sigma_0^2 I)$, $\xi^{(k)} \sim \mathcal{N}(0, I)$ are mutually
independent, then $X^{(n)} \sim \mathcal{N}(\mu_n, \Sigma_n)$ for all $n \ge 0$. -/
theorem ula_gaussian_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ μ₀ : EuclideanSpace ℝ (Fin d)) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 ≤ ε) (hM : IsUnit (H - (ε / 2) • (H * H))) (σ₀ : ℝ)
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : HasLaw X₀ (multivariateGaussian μ₀ (σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hξ : ∀ i, HasLaw (ξ i) (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hind : iIndepFun (fun o : Option ℕ ↦ o.elim X₀ ξ) P) (n : ℕ) :
    HasLaw (fun ω ↦ ulaIterate (gaussianGradV μ H) ε (X₀ ω) (fun k ↦ ξ k ω) n)
      (multivariateGaussian (ulaMean μ μ₀ H ε n) (ulaCov H σ₀ ε n)) P := by
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - ε • H
  have hgradV_m : Measurable (gaussianGradV μ H) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).continuous.comp
      (continuous_id.sub continuous_const)).measurable
  induction n with
  | zero => simpa [ulaIterate_zero, ulaMean_zero, ulaCov_zero] using hX₀
  | succ n ih =>
    set c : EuclideanSpace ℝ (Fin d) := μ - A.toEuclideanLin μ
    have hS := ulaCov_posSemidef hH hε hM σ₀ n
    have hAffM : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x + c) :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.add continuous_const).measurable
    have hmpA : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x + c)
        (multivariateGaussian (ulaMean μ μ₀ H ε n) (ulaCov H σ₀ ε n))
        (multivariateGaussian (A.toEuclideanLin (ulaMean μ μ₀ H ε n) + c)
          (A * ulaCov H σ₀ ε n * Aᵀ)) :=
      ⟨hAffM, TauCeti.Probability.map_affine_multivariateGaussian _ hS A c⟩
    have hmpN : MeasurePreserving
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d)) + Real.sqrt (2 * ε) • z)
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
        (multivariateGaussian 0 ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      ⟨by fun_prop, by
        rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0
          (Real.sqrt (2 * ε)), smul_zero, add_zero, Real.sq_sqrt (by linarith)]⟩
    have hN1 : HasLaw (fun ω ↦ Real.sqrt (2 * ε) • ξ n ω)
        (multivariateGaussian 0 ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
      simpa only [zero_add] using hmpN.fun_comp_hasLaw (hξ n)
    have hYZ := (ulaIterate_indepFun_noise hgradV_m ε hX₀.aemeasurable
      (fun k ↦ (hξ k).aemeasurable) hind n).comp hAffM
      (show Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (2 * ε) • z by fun_prop)
    have hS1 : (A * ulaCov H σ₀ ε n * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.mul_mul_conjTranspose_same A
    have hmean : A.toEuclideanLin (ulaMean μ μ₀ H ε n) + c = ulaMean μ μ₀ H ε (n + 1) := by
      simp only [ulaMean, c, A, map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, ← pow_succ']
      abel
    have hsum := hasLaw_add_of_indepFun_multivariateGaussian hS1
      (Matrix.PosSemidef.one.smul (by linarith)) (hmpA.fun_comp_hasLaw ih) hN1 hYZ
    rw [add_zero, hmean, ulaCov_succ_identity hH hM σ₀ n] at hsum
    refine hsum.congr (ae_of_all P fun ω ↦ ?_); dsimp only
    rw [eq_add_of_sub_eq (ulaIterate_gaussian_sub_succ μ H ε (X₀ ω) (fun k ↦ ξ k ω) n), map_sub]
    simp only [c, A]; abel

end ULAAlgorithm

/-! ### Spectral Analysis and Wasserstein-2 Convergence of ULA -/

section ULAConvergence

variable {d : ℕ}

/-- Minimum eigenvalue $\lambda_{\min}(H)$ of a symmetric matrix $H$ on nonempty `Fin d`. -/
def lambdaMin [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Maximum eigenvalue $\lambda_{\max}(H)$ of a symmetric matrix $H$ on nonempty `Fin d`. -/
def lambdaMax [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Every eigenvalue of $H$ is at least $\lambda_{\min}(H)$. -/
theorem lambdaMin_le_eigenvalues [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (i : Fin d) : lambdaMin hH ≤ hH.eigenvalues i :=
  Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)

/-- Every eigenvalue of $H$ is at most $\lambda_{\max}(H)$. -/
theorem eigenvalues_le_lambdaMax [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (i : Fin d) : hH.eigenvalues i ≤ lambdaMax hH :=
  Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)

/-- Every positive definite matrix on nonempty `Fin d` has $\lambda_{\min}(H) > 0$. -/
theorem lambdaMin_pos [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    0 < lambdaMin hH.isHermitian :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hH.eigenvalues_pos i

/-- Every positive definite matrix on nonempty `Fin d` has $\lambda_{\max}(H) > 0$. -/
theorem lambdaMax_pos [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    0 < lambdaMax hH.isHermitian := by
  obtain ⟨i⟩ := ‹Nonempty (Fin d)›
  exact (hH.eigenvalues_pos i).trans_le (eigenvalues_le_lambdaMax hH.isHermitian i)

private lemma mul_lambdaMax_lt_two [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {ε : ℝ} (hε : ε ≤ (lambdaMax hH.isHermitian)⁻¹) :
    ε * lambdaMax hH.isHermitian < 2 := by
  have h1 := mul_le_mul_of_nonneg_right hε (lambdaMax_pos hH).le
  rw [inv_mul_cancel₀ (lambdaMax_pos hH).ne'] at h1; linarith

private lemma mul_eig_le_one [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ (lambdaMax hH.isHermitian)⁻¹) (i : Fin d) :
    ε * hH.isHermitian.eigenvalues i ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left (eigenvalues_le_lambdaMax hH.isHermitian i) hε0
  have h2 := mul_le_mul_of_nonneg_right hε (lambdaMax_pos hH).le
  rw [inv_mul_cancel₀ (lambdaMax_pos hH).ne'] at h2; linarith

private lemma eig_sub_half_pos [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {ε : ℝ} (hε : ε * lambdaMax hH.isHermitian < 2) (i : Fin d) :
    0 < hH.isHermitian.eigenvalues i - (ε / 2) * hH.isHermitian.eigenvalues i ^ 2 := by
  have hlt : ε * hH.isHermitian.eigenvalues i < 2 := by
    rcases le_or_gt 0 ε with h0 | h0
    · exact (mul_le_mul_of_nonneg_left (eigenvalues_le_lambdaMax hH.isHermitian i) h0).trans_lt hε
    · exact (mul_neg_of_neg_of_pos h0 (hH.eigenvalues_pos i)).trans (by norm_num)
  have h1 : 0 < 1 - (ε / 2) * hH.isHermitian.eigenvalues i := by linarith
  nlinarith [mul_pos (hH.eigenvalues_pos i) h1]

private lemma posSemidef_cfc {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hH.eigenvalues i)) : (cfc f H).PosSemidef := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  exact (Matrix.PosSemidef.diagonal fun i ↦ by simpa using hf i).mul_mul_conjTranspose_same _

private lemma sub_half_smul_sq_eq_cfc {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (ε : ℝ) :
    H - (ε / 2) • (H * H) = cfc (fun x : ℝ ↦ x - (ε / 2) * x ^ 2) H := by
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ H) := H.finite_real_spectrum.continuousOn g
  rw [cfc_sub _ _ H (hc _) (hc _), cfc_id' ℝ H hH.isSelfAdjoint,
    cfc_const_mul (ε / 2) _ H (hc _), cfc_pow_id H 2 hH.isSelfAdjoint, sq]

/-- For $H \succ 0$ and $\varepsilon\,\lambda_{\max}(H) < 2$, the matrix
$H - \frac{\varepsilon}{2}H^2$ is positive definite. -/
theorem posDef_sub_half_smul_sq [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {ε : ℝ} (hε : ε * lambdaMax hH.isHermitian < 2) : (H - (ε / 2) • (H * H)).PosDef := by
  rw [sub_half_smul_sq_eq_cfc hH.isHermitian ε, hH.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  refine (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := hH.isHermitian.eigenvectorUnitary))).mpr
    (Matrix.PosDef.diagonal fun i ↦ by simpa using eig_sub_half_pos hH hε i)

private lemma inv_eq_cfc {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    H⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) H := by
  have hnz : ∀ x ∈ spectrum ℝ H, x ≠ 0 := fun x hx ↦ by
    rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx; exact (hH.eigenvalues_pos i).ne'
  calc H⁻¹ = Ring.inverse (cfc (fun x : ℝ ↦ x) H) := by
        simp [cfc_id' ℝ H hH.isHermitian.isSelfAdjoint, Matrix.nonsing_inv_eq_ringInverse]
    _ = cfc (fun x : ℝ ↦ x⁻¹) H := (cfc_inv _ H hnz
        (H.finite_real_spectrum.continuousOn _) hH.isHermitian.isSelfAdjoint).symm

private lemma ulaLimitCov_eq_cfc [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {ε : ℝ} (hε : ε * lambdaMax hH.isHermitian < 2) :
    ulaLimitCov H ε = cfc (fun x : ℝ ↦ (x - (ε / 2) * x ^ 2)⁻¹) H := by
  have hnz : ∀ x ∈ spectrum ℝ H, x - (ε / 2) * x ^ 2 ≠ 0 := fun x hx ↦ by
    rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx; exact (eig_sub_half_pos hH hε i).ne'
  rw [ulaLimitCov, sub_half_smul_sq_eq_cfc hH.isHermitian ε, Matrix.nonsing_inv_eq_ringInverse]
  exact (cfc_inv _ H hnz (H.finite_real_spectrum.continuousOn _) hH.isHermitian.isSelfAdjoint).symm

private lemma one_sub_smul_pow_eq_cfc {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (ε : ℝ) (k : ℕ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ k = cfc (fun x : ℝ ↦ (1 - ε * x) ^ k) H := by
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ H) := H.finite_real_spectrum.continuousOn g
  rw [show (1 : Matrix (Fin d) (Fin d) ℝ) - ε • H = cfc (fun x : ℝ ↦ 1 - ε * x) H by
      rw [cfc_sub _ _ H (hc _) (hc _), cfc_const (1 : ℝ) H hH.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one, one_smul, cfc_const_mul ε _ H (hc _),
        cfc_id' ℝ H hH.isSelfAdjoint],
    ← cfc_pow _ k H (hc _)]

private lemma ulaCov_eq_cfc [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {ε : ℝ} (hε : ε * lambdaMax hH.isHermitian < 2) (σ₀ : ℝ) (n : ℕ) :
    ulaCov H σ₀ ε n = cfc (fun x : ℝ ↦ (x - (ε / 2) * x ^ 2)⁻¹ +
      (1 - ε * x) ^ (2 * n) * (σ₀ ^ 2 - (x - (ε / 2) * x ^ 2)⁻¹)) H := by
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ H) := H.finite_real_spectrum.continuousOn g
  rw [ulaCov, ulaLimitCov_eq_cfc hH hε, one_sub_smul_pow_eq_cfc hH.isHermitian ε (2 * n),
    show σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) = cfc (fun _ : ℝ ↦ σ₀ ^ 2) H by
      rw [cfc_const (σ₀ ^ 2) H hH.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one],
    ← cfc_sub _ _ H (hc _) (hc _), ← cfc_mul _ _ H (hc _) (hc _),
    ← cfc_add (a := H) _ _ (hc _) (hc _)]

private lemma gaussianWassersteinSq_cfc {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {f g : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hH.eigenvalues i)) (hg : ∀ i, 0 ≤ g (hH.eigenvalues i)) :
    TauCeti.gaussianWassersteinSq m₁ m₂ (cfc f H) (cfc g H) =
      ‖m₁ - m₂‖ ^ 2 + ∑ i, (Real.sqrt (f (hH.eigenvalues i)) - Real.sqrt (g (hH.eigenvalues i))) ^ 2
    := by
  have hc (k : ℝ → ℝ) : ContinuousOn k (spectrum ℝ H) := H.finite_real_spectrum.continuousOn k
  have hsqrt (k : ℝ → ℝ) (hk : ∀ i, 0 ≤ k (hH.eigenvalues i)) :
      CFC.sqrt (cfc k H) = cfc (fun x ↦ Real.sqrt (k x)) H :=
    CFC.sqrt_unique (by
      rw [← cfc_mul _ _ H (hc _) (hc _)]
      refine cfc_congr fun x hx ↦ ?_
      rw [hH.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx; exact Real.mul_self_sqrt (hk i))
      (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_cfc hH fun _ ↦ Real.sqrt_nonneg _))
  have hcomm : cfc f H * cfc g H = cfc g H * cfc f H := by
    rw [← cfc_mul _ _ H (hc _) (hc _), ← cfc_mul _ _ H (hc _) (hc _)]
    exact cfc_congr fun _ _ ↦ mul_comm _ _
  rw [gaussianWassersteinSq_of_commute m₁ m₂ (posSemidef_cfc hH hf) (posSemidef_cfc hH hg) hcomm,
    hsqrt f hf, hsqrt g hg, ← cfc_sub _ _ H (hc _) (hc _), ← cfc_pow _ 2 H (hc _),
    hH.trace_cfc]; rfl

private lemma norm_pow_one_sub_smul_sq_le [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ (lambdaMax hH.isHermitian)⁻¹) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ n).toEuclideanLin v‖ ^ 2 ≤
      (1 - ε * lambdaMin hH.isHermitian) ^ (2 * n) * ‖v‖ ^ 2 := by
  set b := hH.isHermitian.eigenvectorBasis
  have hnorm (w : EuclideanSpace ℝ (Fin d)) : ‖w‖ ^ 2 = ∑ i : Fin d, ⟪b i, w⟫ ^ 2 := by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs, b.repr_apply_apply]
  rw [hnorm, hnorm, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig : (((1 : Matrix (Fin d) (Fin d) ℝ) - ε • H) ^ n).toEuclideanLin (b i) =
      (1 - ε * hH.isHermitian.eigenvalues i) ^ n • b i := by
    rw [one_sub_smul_pow_eq_cfc hH.isHermitian ε n]
    exact hH.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (by
      ext j; simpa [b, Matrix.toLpLin_apply] using
        congrFun (hH.isHermitian.mulVec_eigenvectorBasis i) j)
  rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_pow (isHermitian_one_sub_smul hH.isHermitian ε) n) (b i) v,
    heig, real_inner_smul_left, mul_pow, ← pow_mul, mul_comm n 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [mul_eig_le_one hH hε0 hε i])
    (by linarith [mul_le_mul_of_nonneg_left (lambdaMin_le_eigenvalues hH.isHermitian i) hε0]) _)
    (sq_nonneg _)

/-- Exponential $W_2$ convergence (`\label{eq:bound1ULA}`) of $\pi_n$ to $f_\varepsilon$ with an
explicit uniform prefactor independent of $\varepsilon \in (0, \lambda_{\max}(H)^{-1}]$ and $n$.
-/
theorem ula_wasserstein_to_limit_le [Nonempty (Fin d)] (μ μ₀ : EuclideanSpace ℝ (Fin d))
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {σ₀ ε : ℝ}
    (hσ₀ : σ₀ ^ 2 ≤ (lambdaMax hH.isHermitian)⁻¹)
    (hε0 : 0 < ε) (hε : ε ≤ (lambdaMax hH.isHermitian)⁻¹) (n : ℕ) :
    (TauCeti.wassersteinEDist 2
        (multivariateGaussian (ulaMean μ μ₀ H ε n) (ulaCov H σ₀ ε n))
        (multivariateGaussian μ (ulaLimitCov H ε))).toReal ≤
      Real.sqrt (‖μ₀ - μ‖ ^ 2 + 2 * H⁻¹.trace) * (1 - ε * lambdaMin hH.isHermitian) ^ n := by
  let ev := hH.isHermitian.eigenvalues
  let α : ℝ → ℝ := fun x ↦ (x - (ε / 2) * x ^ 2)⁻¹
  have hε2 := mul_lambdaMax_lt_two hH hε; have hM := posDef_sub_half_smul_sq hH hε2
  have h1m_nn : 0 ≤ 1 - ε * lambdaMin hH.isHermitian := by
    obtain ⟨i⟩ := ‹Nonempty (Fin d)›
    linarith [mul_eig_le_one hH hε0.le hε i,
      mul_le_mul_of_nonneg_left (lambdaMin_le_eigenvalues hH.isHermitian i) hε0.le]
  have htr_inv : H⁻¹.trace = ∑ i, (ev i)⁻¹ := by rw [inv_eq_cfc hH, hH.isHermitian.trace_cfc]; rfl
  have htr_nn : 0 ≤ H⁻¹.trace :=
    htr_inv ▸ Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hH.eigenvalues_pos i).le
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg h1m_nn n))
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2,
    wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
      (ulaCov_posSemidef hH.isHermitian hε0.le hM.isUnit σ₀ n) (ulaLimitCov_posDef hM).posSemidef,
    ulaCov_eq_cfc hH hε2 σ₀ n, ulaLimitCov_eq_cfc hH hε2]
  have hα_pos (i : Fin d) : 0 < α (ev i) := inv_pos.mpr (eig_sub_half_pos hH hε2 i)
  have hα_ge (i : Fin d) : σ₀ ^ 2 ≤ α (ev i) :=
    hσ₀.trans ((inv_anti₀ (hH.eigenvalues_pos i) (eigenvalues_le_lambdaMax hH.isHermitian i)).trans
      (inv_anti₀ (inv_pos.mp (hα_pos i)) (by nlinarith [sq_nonneg (ev i)])))
  have hcov_nn (i : Fin d) : 0 ≤ α (ev i) + (1 - ε * ev i) ^ (2 * n) * (σ₀ ^ 2 - α (ev i)) := by
    have hle1 := mul_eig_le_one hH hε0.le hε i
    have hp1 : (1 - ε * ev i) ^ (2 * n) ≤ 1 :=
      pow_le_one₀ (by linarith) (by nlinarith [hH.eigenvalues_pos i])
    have hp0 : 0 ≤ (1 - ε * ev i) ^ (2 * n) := pow_nonneg (by linarith) _
    nlinarith [hα_pos i, hα_ge i, sq_nonneg σ₀]
  rw [gaussianWassersteinSq_cfc hH.isHermitian _ _ hcov_nn fun i ↦ (hα_pos i).le]
  have hmean : ‖ulaMean μ μ₀ H ε n - μ‖ ^ 2 ≤
      (1 - ε * lambdaMin hH.isHermitian) ^ (2 * n) * ‖μ₀ - μ‖ ^ 2 := by
    simpa [ulaMean] using norm_pow_one_sub_smul_sq_le hH hε0.le hε n (μ₀ - μ)
  have hcov_le : ∑ i : Fin d, (Real.sqrt (α (ev i) +
        (1 - ε * ev i) ^ (2 * n) * (σ₀ ^ 2 - α (ev i))) - Real.sqrt (α (ev i))) ^ 2 ≤
      (1 - ε * lambdaMin hH.isHermitian) ^ (2 * n) * (2 * H⁻¹.trace) := by
    rw [htr_inv, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    set βi := (1 - ε * ev i) ^ (2 * n) * (α (ev i) - σ₀ ^ 2)
    have hle1 : ε * ev i ≤ 1 := mul_eig_le_one hH hε0.le hε i
    have hα_le : α (ev i) ≤ 2 * (ev i)⁻¹ := by
      have hden : ev i / 2 ≤ ev i - (ε / 2) * ev i ^ 2 := by nlinarith [hH.eigenvalues_pos i]
      simpa [α, inv_div, div_eq_mul_inv, mul_comm] using
        inv_anti₀ (half_pos (hH.eigenvalues_pos i)) hden
    have hβ_nn : 0 ≤ βi := mul_nonneg (pow_nonneg (by linarith) _) (sub_nonneg.mpr (hα_ge i))
    have hαβ : α (ev i) + (1 - ε * ev i) ^ (2 * n) * (σ₀ ^ 2 - α (ev i)) = α (ev i) - βi := by ring
    have hsqrt_le : (Real.sqrt (α (ev i) - βi) - Real.sqrt (α (ev i))) ^ 2 ≤ βi := by
      nlinarith [Real.sqrt_nonneg (α (ev i) - βi), Real.sq_sqrt (hαβ ▸ hcov_nn i),
        Real.sq_sqrt (hα_pos i).le, Real.sqrt_le_sqrt (show α (ev i) - βi ≤ α (ev i) by linarith)]
    have hpow_le : (1 - ε * ev i) ^ (2 * n) ≤ (1 - ε * lambdaMin hH.isHermitian) ^ (2 * n) :=
      pow_le_pow_left₀ (by linarith) (by
        linarith [mul_le_mul_of_nonneg_left (lambdaMin_le_eigenvalues hH.isHermitian i) hε0.le]) _
    exact (hαβ ▸ hsqrt_le).trans (mul_le_mul hpow_le (by linarith [hα_le, sq_nonneg σ₀])
      (sub_nonneg.mpr (hα_ge i)) (pow_nonneg h1m_nn _))
  nlinarith [hmean, hcov_le]

/-- Two-sided bounds on $[0, 1/2]$: $0 \le (1 - z)^{-1/2} - 1$ and
$\frac{z^2}{4} \le \bigl((1 - z)^{-1/2} - 1\bigr)^2 \le \frac{z^2}{4} + 2 z^3$. -/
theorem one_div_sqrt_one_sub_sub_one_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) :
    0 ≤ 1 / Real.sqrt (1 - z) - 1 ∧
      z ^ 2 / 4 ≤ (1 / Real.sqrt (1 - z) - 1) ^ 2 ∧
      (1 / Real.sqrt (1 - z) - 1) ^ 2 ≤ z ^ 2 / 4 + 2 * z ^ 3 := by
  set s := Real.sqrt (1 - z)
  have hs_sq : s ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_le1 : s ≤ 1 := by nlinarith
  have hs_half : 1 / 2 ≤ s := by nlinarith
  have hden_pos : 0 < s * (1 + s) := by positivity
  have hid : 1 / s - 1 = z / (s * (1 + s)) := by
    rw [div_sub_one hs_pos.ne', eq_div_iff hden_pos.ne']
    have : (1 - s) / s * (s * (1 + s)) = 1 - s ^ 2 := by field_simp; ring
    rw [this, hs_sq]; ring
  refine ⟨by rw [hid]; exact div_nonneg hz0 hden_pos.le, ?_, ?_⟩
  · rw [hid, div_pow, div_le_div_iff₀ (by norm_num) (pow_pos hden_pos 2)]
    have : (s * (1 + s)) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg z]
  · rw [hid, div_pow, show z ^ 2 / 4 + 2 * z ^ 3 = z ^ 2 * (1 + 8 * z) / 4 by ring,
      div_le_div_iff₀ (pow_pos hden_pos 2) (by norm_num)]
    have h1ms : 1 - s ≤ z := by nlinarith
    have hden1 : 1 ≤ s * (1 + s) := by nlinarith
    have hsq1 : 1 ≤ (s * (1 + s)) ^ 2 := by nlinarith
    have hgap : 4 - (s * (1 + s)) ^ 2 = (2 - s - s ^ 2) * (2 + s + s ^ 2) := by ring
    have hprod : 4 - (s * (1 + s)) ^ 2 ≤ 8 * z := by nlinarith
    have h4 : 4 ≤ (1 + 8 * z) * (s * (1 + s)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg z]

private lemma wasserstein_limit_to_target_sq_eq [Nonempty (Fin d)] (μ : EuclideanSpace ℝ (Fin d))
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {ε : ℝ}
    (hε : ε * lambdaMax hH.isHermitian < 2) :
    (TauCeti.wassersteinEDist 2
        (multivariateGaussian μ (ulaLimitCov H ε)) (multivariateGaussian μ H⁻¹)).toReal ^ 2 =
      ∑ i : Fin d, (hH.isHermitian.eigenvalues i)⁻¹ *
        (1 / Real.sqrt (1 - (ε / 2) * hH.isHermitian.eigenvalues i) - 1) ^ 2 := by
  have hα_nn (i : Fin d) :
      0 ≤ (hH.isHermitian.eigenvalues i - (ε / 2) * hH.isHermitian.eigenvalues i ^ 2)⁻¹ :=
    inv_nonneg.mpr (eig_sub_half_pos hH hε i).le
  rw [wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
    (ulaLimitCov_posDef (posDef_sub_half_smul_sq hH hε)).posSemidef hH.inv.posSemidef,
    ulaLimitCov_eq_cfc hH hε, inv_eq_cfc hH, gaussianWassersteinSq_cfc hH.isHermitian _ _ hα_nn
      (fun i ↦ inv_nonneg.mpr (hH.eigenvalues_pos i).le),
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set hi := hH.isHermitian.eigenvalues i
  have hfac : (hi - (ε / 2) * hi ^ 2)⁻¹ = hi⁻¹ * (1 - (ε / 2) * hi)⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  rw [hfac, Real.sqrt_mul (inv_nonneg.mpr (hH.eigenvalues_pos i).le), ← mul_sub_one, mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr (hH.eigenvalues_pos i).le), Real.sqrt_inv, one_div]

private lemma trace_sq_eq_sum_sq_eigenvalues {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    (H * H).trace = ∑ i : Fin d, hH.eigenvalues i ^ 2 := by
  rw [show H * H = cfc (fun x : ℝ ↦ x ^ 2) H by rw [cfc_pow_id H 2 hH.isSelfAdjoint, sq],
    hH.trace_cfc]; rfl

/-- Explicit $W_2$ bias upper bound (`\label{eq:bound2ULA}`):
$W_2(f_\varepsilon, f) \le \frac{\varepsilon}{4}\sqrt{\mathrm{Tr}(H)} +
\frac{\mathrm{Tr}(H^2)}{2\sqrt{\mathrm{Tr}(H)}}\varepsilon^2$ for
$0 < \varepsilon \le \lambda_{\max}(H)^{-1}$. -/
theorem ula_limit_wasserstein_to_target_le [Nonempty (Fin d)] (μ : EuclideanSpace ℝ (Fin d))
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ (lambdaMax hH.isHermitian)⁻¹) :
    (TauCeti.wassersteinEDist 2
        (multivariateGaussian μ (ulaLimitCov H ε)) (multivariateGaussian μ H⁻¹)).toReal ≤
      (ε / 4) * Real.sqrt H.trace + ((H * H).trace / (2 * Real.sqrt H.trace)) * ε ^ 2 := by
  have htr : H.trace = ∑ i, hH.isHermitian.eigenvalues i := by
    simpa using hH.isHermitian.trace_eq_sum_eigenvalues
  have htr_pos : 0 < H.trace :=
    htr ▸ Finset.sum_pos (fun i _ ↦ hH.eigenvalues_pos i) Finset.univ_nonempty
  have htr2_nn : 0 ≤ (H * H).trace :=
    trace_sq_eq_sum_sq_eigenvalues hH.isHermitian ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [wasserstein_limit_to_target_sq_eq μ hH (mul_lambdaMax_lt_two hH hε)]
  have hsum_le : ∑ i : Fin d, (hH.isHermitian.eigenvalues i)⁻¹ *
        (1 / Real.sqrt (1 - (ε / 2) * hH.isHermitian.eigenvalues i) - 1) ^ 2 ≤
      (ε ^ 2 / 16) * H.trace + (ε ^ 3 / 4) * (H * H).trace := by
    rw [htr, trace_sq_eq_sum_sq_eigenvalues hH.isHermitian, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hhi := hH.eigenvalues_pos i
    have hbd := (one_div_sqrt_one_sub_sub_one_bounds
      (z := (ε / 2) * hH.isHermitian.eigenvalues i) (by positivity)
      (by linarith [mul_eig_le_one hH hε0.le hε i])).2.2
    exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hhi.le)).trans_eq
      (by field_simp [hhi.ne']; ring)
  have h1 : ((ε / 4) * Real.sqrt H.trace) ^ 2 = (ε ^ 2 / 16) * H.trace := by
    rw [mul_pow, Real.sq_sqrt htr_pos.le]; ring
  have h2 : 2 * ((ε / 4) * Real.sqrt H.trace) *
      (((H * H).trace / (2 * Real.sqrt H.trace)) * ε ^ 2) = (ε ^ 3 / 4) * (H * H).trace := by
    field_simp [(Real.sqrt_pos.mpr htr_pos).ne']
  nlinarith [hsum_le, add_sq ((ε / 4) * Real.sqrt H.trace)
    (((H * H).trace / (2 * Real.sqrt H.trace)) * ε ^ 2),
    sq_nonneg (((H * H).trace / (2 * Real.sqrt H.trace)) * ε ^ 2)]

/-- Lower bound $\frac{\varepsilon}{4}\sqrt{\mathrm{Tr}(H)} \le W_2(f_\varepsilon, f)$ showing
strict ULA bias for every $0 < \varepsilon \le \lambda_{\max}(H)^{-1}$. -/
theorem ula_limit_wasserstein_to_target_ge [Nonempty (Fin d)] (μ : EuclideanSpace ℝ (Fin d))
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ (lambdaMax hH.isHermitian)⁻¹) :
    (ε / 4) * Real.sqrt H.trace ≤
      (TauCeti.wassersteinEDist 2
        (multivariateGaussian μ (ulaLimitCov H ε)) (multivariateGaussian μ H⁻¹)).toReal := by
  have htr : H.trace = ∑ i, hH.isHermitian.eigenvalues i := by
    simpa using hH.isHermitian.trace_eq_sum_eigenvalues
  have htr_pos : 0 < H.trace :=
    htr ▸ Finset.sum_pos (fun i _ ↦ hH.eigenvalues_pos i) Finset.univ_nonempty
  refine le_of_sq_le_sq ?_ ENNReal.toReal_nonneg
  rw [wasserstein_limit_to_target_sq_eq μ hH (mul_lambdaMax_lt_two hH hε), mul_pow,
    Real.sq_sqrt htr_pos.le, htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hhi := hH.eigenvalues_pos i
  have hbd := (one_div_sqrt_one_sub_sub_one_bounds
    (z := (ε / 2) * hH.isHermitian.eigenvalues i) (by positivity)
    (by linarith [mul_eig_le_one hH hε0.le hε i])).2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hhi.le))
  field_simp [hhi.ne']; linarith

/-- Asymptotic $\mathcal{O}(\varepsilon^2)$ bias remainder as $\varepsilon \to 0^+$:
$W_2(f_\varepsilon, f) - \frac{\varepsilon}{4}\sqrt{\mathrm{Tr}(H)} = \mathcal{O}(\varepsilon^2)$.
-/
theorem ula_limit_wasserstein_isBigO [Nonempty (Fin d)] (μ : EuclideanSpace ℝ (Fin d))
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    (fun ε : ℝ ↦ (TauCeti.wassersteinEDist 2
        (multivariateGaussian μ (ulaLimitCov H ε))
        (multivariateGaussian μ H⁻¹)).toReal - (ε / 4) * Real.sqrt H.trace) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ 2) := by
  refine IsBigO.of_bound ((H * H).trace / (2 * Real.sqrt H.trace)) ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (lambdaMax_pos hH))] with ε hε
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (ula_limit_wasserstein_to_target_ge μ hH hε.1 hε.2.le)),
    Real.norm_of_nonneg (sq_nonneg ε)]
  linarith [ula_limit_wasserstein_to_target_le μ hH hε.1 hε.2.le]

/-- Explicit non-asymptotic $W_2$ convergence bound for ULA on Gaussian targets. -/
theorem ula_gaussian_wasserstein_bound_explicit [Nonempty (Fin d)]
    (μ μ₀ : EuclideanSpace ℝ (Fin d)) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {σ₀ ε : ℝ} (hσ₀ : σ₀ ^ 2 ≤ (lambdaMax hH.isHermitian)⁻¹)
    (hε0 : 0 < ε) (hε : ε ≤ (lambdaMax hH.isHermitian)⁻¹) (n : ℕ) :
    (TauCeti.wassersteinEDist 2
        (multivariateGaussian (ulaMean μ μ₀ H ε n) (ulaCov H σ₀ ε n))
        (multivariateGaussian μ H⁻¹)).toReal ≤
      Real.sqrt (‖μ₀ - μ‖ ^ 2 + 2 * H⁻¹.trace) * (1 - ε * lambdaMin hH.isHermitian) ^ n +
        (ε / 4) * Real.sqrt H.trace +
        ((H * H).trace / (2 * Real.sqrt H.trace)) * ε ^ 2 := by
  have hM := posDef_sub_half_smul_sq hH (mul_lambdaMax_lt_two hH hε)
  have hSn := ulaCov_posSemidef hH.isHermitian hε0.le hM.isUnit σ₀ n
  have hSε := (ulaLimitCov_posDef hM).posSemidef
  set πn := multivariateGaussian (ulaMean μ μ₀ H ε n) (ulaCov H σ₀ ε n)
  set fε := multivariateGaussian μ (ulaLimitCov H ε); set f := multivariateGaussian μ H⁻¹
  have hfin1 : TauCeti.wassersteinEDist 2 πn fε ≠ ⊤ :=
    (wassersteinEDist_two_multivariateGaussian_of_posSemidef hSn hSε _ _).symm ▸
      ENNReal.ofReal_ne_top
  have hfin2 : TauCeti.wassersteinEDist 2 fε f ≠ ⊤ :=
    (wassersteinEDist_two_multivariateGaussian_of_posSemidef hSε hH.inv.posSemidef _ _).symm ▸
      ENNReal.ofReal_ne_top
  have htri : (TauCeti.wassersteinEDist 2 πn f).toReal ≤
      (TauCeti.wassersteinEDist 2 πn fε).toReal + (TauCeti.wassersteinEDist 2 fε f).toReal := by
    rw [← ENNReal.toReal_add hfin1 hfin2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      (TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num : (1 : ℝ≥0∞) ≤ 2) πn fε f)
  linarith [ula_wasserstein_to_limit_le μ μ₀ hH hσ₀ hε0 hε n,
    ula_limit_wasserstein_to_target_le μ hH hε0 hε]

/-- Convergence of ULA for Gaussian targets in $W_2$ (`\label{thm:ULAtheorem}`). -/
theorem ula_gaussian_wasserstein_bound [Nonempty (Fin d)]
    (μ μ₀ : EuclideanSpace ℝ (Fin d)) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {σ₀ : ℝ} (hσ₀ : σ₀ ^ 2 ≤ (lambdaMax hH.isHermitian)⁻¹) :
    ∃ c ≥ 0, ∃ C_bias ≥ 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ (lambdaMax hH.isHermitian)⁻¹ → ∀ n : ℕ,
      (TauCeti.wassersteinEDist 2
          (multivariateGaussian (ulaMean μ μ₀ H ε n) (ulaCov H σ₀ ε n))
          (multivariateGaussian μ H⁻¹)).toReal ≤
        c * (1 - ε * lambdaMin hH.isHermitian) ^ n +
          (ε / 4) * Real.sqrt H.trace + C_bias * ε ^ 2 := by
  have htr2_nn : 0 ≤ (H * H).trace :=
    trace_sq_eq_sum_sq_eigenvalues hH.isHermitian ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨Real.sqrt (‖μ₀ - μ‖ ^ 2 + 2 * H⁻¹.trace), Real.sqrt_nonneg _,
    (H * H).trace / (2 * Real.sqrt H.trace), by positivity,
    fun hε0 hε n ↦ ula_gaussian_wasserstein_bound_explicit μ μ₀ hH hσ₀ hε0 hε n⟩

end ULAConvergence

/-! ### Metropolis-Adjusted Langevin Algorithm (MALA) -/

section MALA

variable {d : ℕ}

/-- Real-valued Gaussian proposal density of MALA:
$q_{\mathrm{lgv}}(x, z) = \mathcal{N}(x - \varepsilon\,\mathrm{gradV}(x), 2\varepsilon I)(z)$. -/
def malaProposalDensity (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (x - ε • gradV x)
    ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) z

/-- For $\varepsilon > 0$, the MALA proposal density is strictly positive everywhere. -/
theorem malaProposalDensity_pos (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (x z : EuclideanSpace ℝ (Fin d)) :
    0 < malaProposalDensity gradV ε x z :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one.smul (by linarith : 0 < 2 * ε)).det_pos _ _

/-- Joint measurability of $(x, z) \mapsto q_{\mathrm{lgv}}(x, z)$ for measurable `gradV`. -/
theorem measurable_uncurry_malaProposalDensity
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradV : Measurable gradV)
    (ε : ℝ) : Measurable (Function.uncurry (malaProposalDensity gradV ε)) := by
  have hdiff : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2 - (p.1 - ε • gradV p.1)) :=
    measurable_snd.sub (measurable_fst.sub ((hgradV.comp measurable_fst).const_smul ε))
  set S : Matrix (Fin d) (Fin d) ℝ := (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hinner : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.2 - (p.1 - ε • gradV p.1), S⁻¹.toEuclideanLin (p.2 - (p.1 - ε • gradV p.1))⟫) :=
    continuous_inner.measurable.comp
      (hdiff.prodMk ((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous.measurable.comp hdiff))
  rw [show Function.uncurry (malaProposalDensity gradV ε) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - (p.1 - ε • gradV p.1),
          S⁻¹.toEuclideanLin (p.2 - (p.1 - ε • gradV p.1))⟫ / 2) from funext fun ⟨x, z⟩ ↦ by
      simpa [Function.uncurry, malaProposalDensity, S] using
        congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (x - ε • gradV x) S) z]
  exact ((hinner.neg.div_const 2).exp).const_mul _

/-- For $\varepsilon > 0$ and every $x$, `malaProposalDensity gradV ε x` integrates to $1$. -/
theorem lintegral_malaProposalDensity_eq_one
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z, ENNReal.ofReal (malaProposalDensity gradV ε x z) = 1 := by
  have hu := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ)
    (TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul (by linarith : 0 < 2 * ε)) (x - ε • gradV x))
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    TauCeti.Probability.multivariateGaussianPDF_def] at hu
  exact hu.symm

/-- MALA proposal kernel $q_{\mathrm{lgv}}(x, \cdot)$ built from `malaProposalDensity`. -/
def malaProposalKernel (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.proposalDensityKernel volume
    (fun x z ↦ ENNReal.ofReal (malaProposalDensity gradV ε x z))

/-- For measurable `gradV` and $\varepsilon > 0$, `malaProposalKernel gradV ε x` equals
$\mathcal{N}(x - \varepsilon\,\mathrm{gradV}(x), 2\varepsilon I)$. -/
theorem malaProposalKernel_apply_eq_multivariateGaussian
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradV : Measurable gradV)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    malaProposalKernel gradV ε x =
      multivariateGaussian (x - ε • gradV x) ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [malaProposalKernel, ProbabilityTheory.proposalDensityKernel_apply volume
      ((measurable_uncurry_malaProposalDensity hgradV ε).ennreal_ofReal) x,
    TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul (by linarith : 0 < 2 * ε)) (x - ε • gradV x),
    TauCeti.Probability.multivariateGaussianPDF_def]; rfl

/-- Metropolis–Hastings acceptance probability for MALA. -/
def malaAcceptProb (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ProbabilityTheory.mhAcceptProb (fun y ↦ ENNReal.ofReal (Real.exp (-V y)))
    (fun u v ↦ ENNReal.ofReal (malaProposalDensity gradV ε u v)) x z

/-- Explicit Hastings ratio formula for `malaAcceptProb` when $\varepsilon > 0$. -/
theorem malaAcceptProb_toReal_eq (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (x z : EuclideanSpace ℝ (Fin d)) :
    (malaAcceptProb V gradV ε x z).toReal =
      min 1 ((Real.exp (-V z) / Real.exp (-V x)) *
        (malaProposalDensity gradV ε z x / malaProposalDensity gradV ε x z)) := by
  have hfx := Real.exp_pos (-V x); have hfz := Real.exp_pos (-V z)
  have hmul_pos := mul_pos hfx (malaProposalDensity_pos gradV hε x z)
  have hmul_ne : ENNReal.ofReal (Real.exp (-V x)) *
      ENNReal.ofReal (malaProposalDensity gradV ε x z) ≠ 0 := by
    rw [← ENNReal.ofReal_mul hfx.le]; exact (ENNReal.ofReal_pos.mpr hmul_pos).ne'
  rw [malaAcceptProb, ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hmul_ne,
    ← ENNReal.ofReal_mul hfx.le, ← ENNReal.ofReal_mul hfz.le,
    ← ENNReal.ofReal_div_of_pos hmul_pos, ← ENNReal.ofReal_one,
    ENNReal.toReal_min ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal
      (div_nonneg (mul_pos hfz (malaProposalDensity_pos gradV hε z x)).le hmul_pos.le),
    mul_div_mul_comm]

/-- Metropolis-Adjusted Langevin Algorithm (MALA) transition kernel (`\label{algo:MALA}`). -/
def malaKernel (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.mhKernel volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (fun x z ↦ ENNReal.ofReal (malaProposalDensity gradV ε x z))

/-- Normalized Gibbs target measure with density $x \mapsto \exp(-V(x)) / \int \exp(-V(y))\,dy$. -/
def gibbsTargetMeasure (V : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y))

/-- Under integrability and positivity of $\int \exp(-V)$, `gibbsTargetMeasure V` equals
`ProbabilityTheory.normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))`. -/
theorem gibbsTargetMeasure_eq_normalizedDensityMeasure {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hint : Integrable (fun x ↦ Real.exp (-V x)))
    (hpos : 0 < ∫ x, Real.exp (-V x)) :
    gibbsTargetMeasure V =
      ProbabilityTheory.normalizedDensityMeasure volume
        (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by
  have hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) = ENNReal.ofReal (∫ x, Real.exp (-V x)) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  have hm : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-V x)) := hV.neg.exp.ennreal_ofReal
  rw [ProbabilityTheory.normalizedDensityMeasure_def, hZ, ← ENNReal.ofReal_inv_of_pos hpos,
    ← withDensity_smul _ hm, gibbsTargetMeasure]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div])

/-- Under integrability and positivity of $\int \exp(-V)$, `gibbsTargetMeasure V` is a probability
measure. -/
theorem isProbabilityMeasure_gibbsTargetMeasure {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hint : Integrable (fun x ↦ Real.exp (-V x)))
    (hpos : 0 < ∫ x, Real.exp (-V x)) : IsProbabilityMeasure (gibbsTargetMeasure V) := by
  rw [gibbsTargetMeasure_eq_normalizedDensityMeasure hV hint hpos]
  have hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) = ENNReal.ofReal (∫ x, Real.exp (-V x)) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  exact ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure
    (hZ.symm ▸ ENNReal.ofReal_pos.mpr hpos) (hZ.symm ▸ ENNReal.ofReal_ne_top)

/-- For measurable `V`, `gradV`, and $\varepsilon > 0$, `malaKernel V gradV ε` is a Markov kernel.
-/
theorem isMarkovKernel_malaKernel {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradV : Measurable gradV)
    {ε : ℝ} (hε : 0 < ε) : IsMarkovKernel (malaKernel V gradV ε) :=
  ProbabilityTheory.isMarkovKernel_mhKernel volume hV.neg.exp.ennreal_ofReal
    ((measurable_uncurry_malaProposalDensity hgradV ε).ennreal_ofReal)
    (lintegral_malaProposalDensity_eq_one gradV hε)

/-- Detailed balance (reversibility) of `malaKernel V gradV ε` w.r.t. `gibbsTargetMeasure V`. -/
theorem malaKernel_isReversible {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    (hint : Integrable (fun x ↦ Real.exp (-V x))) (hpos : 0 < ∫ x, Real.exp (-V x))
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradV : Measurable gradV)
    (ε : ℝ) : (malaKernel V gradV ε).IsReversible (gibbsTargetMeasure V) := by
  rw [gibbsTargetMeasure_eq_normalizedDensityMeasure hV hint hpos, malaKernel]
  exact ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure volume
    hV.neg.exp.ennreal_ofReal ((measurable_uncurry_malaProposalDensity hgradV ε).ennreal_ofReal)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Exact invariance of `gibbsTargetMeasure V` under `malaKernel V gradV ε` for every
$\varepsilon > 0$ (removing the discretization bias of ULA). -/
theorem malaKernel_invariant {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    (hint : Integrable (fun x ↦ Real.exp (-V x))) (hpos : 0 < ∫ x, Real.exp (-V x))
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradV : Measurable gradV)
    {ε : ℝ} (hε : 0 < ε) : (malaKernel V gradV ε).Invariant (gibbsTargetMeasure V) := by
  rw [gibbsTargetMeasure_eq_normalizedDensityMeasure hV hint hpos, malaKernel]
  exact ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure volume
    hV.neg.exp.ennreal_ofReal ((measurable_uncurry_malaProposalDensity hgradV ε).ennreal_ofReal)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_malaProposalDensity_eq_one gradV hε)

end MALA

/-! ### Fokker–Planck Stationarity of Gibbs Densities -/

section FokkerPlanck

variable {d : ℕ}

/-- Euclidean divergence $\mathrm{div}\,F(x) = \sum_{i=1}^{d} \partial_{e_i} F_i(x)$. -/
def divergence (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

/-- Coordinate Euclidean gradient $\nabla u(x) = (\partial_{e_i} u(x))_{i=1}^{d}$. -/
def eucGrad (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ fderiv ℝ u x (EuclideanSpace.single i 1)

/-- `eucGrad u x` agrees everywhere with Mathlib's canonical Riesz gradient `gradient u x`. -/
theorem eucGrad_eq_gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad u x = gradient u x := by
  ext i; change fderiv ℝ u x (EuclideanSpace.single i 1) = (gradient u x) i
  rw [← inner_gradient_left (𝕜 := ℝ) (f := u) (x := x), EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial]

/-- The divergence of the zero vector field vanishes identically. -/
@[simp] theorem divergence_zero (x : EuclideanSpace ℝ (Fin d)) :
    divergence (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp [divergence]

/-- Gradient of a Gibbs density $f(y) = \exp(-V(y)) / Z$: $\nabla f(x) = -f(x)\,\nabla V(x)$. -/
theorem eucGrad_gibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V x) (Z : ℝ) :
    eucGrad (fun y ↦ Real.exp (-V y) / Z) x = -(Real.exp (-V x) / Z) • eucGrad V x := by
  rw [eucGrad_eq_gradient, eucGrad_eq_gradient]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-V x)) (V x) := by
    simpa [Function.comp_def, mul_neg_one] using
      (Real.hasDerivAt_exp (-V x)).comp (V x) (hasDerivAt_neg (V x))
  have hprof : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) / Z) (-(Real.exp (-V x) / Z)) (V x) := by
    simpa [neg_div] using h1.div_const Z
  exact (hprof.comp_hasGradientAt hV.hasGradientAt).gradient

/-- Log-gradient identity for $f(y) = \exp(-V(y)) / Z$ with $Z > 0$:
$\nabla \log f(x) = -\nabla V(x)$. -/
theorem eucGrad_log_gibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V x) {Z : ℝ} (hZ : 0 < Z) :
    eucGrad (fun y ↦ Real.log (Real.exp (-V y) / Z)) x = -eucGrad V x := by
  rw [show (fun y ↦ Real.log (Real.exp (-V y) / Z)) = fun y ↦ -V y - Real.log Z from
      funext fun y ↦ by rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp],
    eucGrad_eq_gradient, eucGrad_eq_gradient]
  exact ((hasGradientAt_iff_hasFDerivAt.mpr
    ((hV.hasFDerivAt.neg.sub_const (Real.log Z)).congr_fderiv (by ext v; simp)))).gradient

/-- Vanishing of the Fokker–Planck probability flux $J(x) = f(x)\,\nabla V(x) + \nabla f(x)$. -/
theorem fokkerPlanckFlux_eq_zero {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V x) (Z : ℝ) :
    (Real.exp (-V x) / Z) • eucGrad V x + eucGrad (fun y ↦ Real.exp (-V y) / Z) x = 0 := by
  rw [eucGrad_gibbsDensity hV Z, neg_smul, add_neg_cancel]

/-- Fokker–Planck stationarity of Gibbs densities: $\mathrm{div}(f\,\nabla V + \nabla f)(x) = 0$.
-/
theorem fokkerPlanck_stationary_gibbs {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Differentiable ℝ V) (Z : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divergence (fun y ↦ (Real.exp (-V y) / Z) • eucGrad V y +
      eucGrad (fun z ↦ Real.exp (-V z) / Z) y) x = 0 := by
  rw [show (fun y ↦ (Real.exp (-V y) / Z) • eucGrad V y +
      eucGrad (fun z ↦ Real.exp (-V z) / Z) y) = fun _ ↦ 0 from
    funext fun y ↦ fokkerPlanckFlux_eq_zero (hV y) Z, divergence_zero]

end FokkerPlanck

/-! ### Anisotropic Two-Dimensional Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on $\mathbb{R}^2$ with $H = \mathrm{diag}(1, 2)$, $\mu = 0$,
$\mu_0 = e_0$, $\sigma_0 = 1/2$, and $\varepsilon = 1/4$: jointly instantiates the ULA convergence
bound, strict positive ULA bias, MALA reversibility and exact invariance for the Gaussian Gibbs
target, and Fokker–Planck stationarity. -/
theorem anisotropic_gaussian_langevin_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    ∃ hH : H.PosDef,
      let μ : EuclideanSpace ℝ (Fin 2) := 0
      let μ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let σ₀ : ℝ := 1 / 2
      let ε : ℝ := 1 / 4
      σ₀ ^ 2 ≤ (lambdaMax hH.isHermitian)⁻¹ ∧ 0 < ε ∧ ε ≤ (lambdaMax hH.isHermitian)⁻¹ ∧
      0 < (TauCeti.wassersteinEDist 2
        (multivariateGaussian μ (ulaLimitCov H ε)) (multivariateGaussian μ H⁻¹)).toReal ∧
      (∀ n : ℕ, (TauCeti.wassersteinEDist 2
          (multivariateGaussian (ulaMean μ μ₀ H ε n) (ulaCov H σ₀ ε n))
          (multivariateGaussian μ H⁻¹)).toReal ≤
        Real.sqrt (‖μ₀ - μ‖ ^ 2 + 2 * H⁻¹.trace) * (1 - ε * lambdaMin hH.isHermitian) ^ n +
          (ε / 4) * Real.sqrt H.trace + ((H * H).trace / (2 * Real.sqrt H.trace)) * ε ^ 2) ∧
      (malaKernel (gaussianPotential μ H) (gaussianGradV μ H) ε).IsReversible
        (gibbsTargetMeasure (gaussianPotential μ H)) ∧
      (malaKernel (gaussianPotential μ H) (gaussianGradV μ H) ε).Invariant
        (gibbsTargetMeasure (gaussianPotential μ H)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        divergence (fun y ↦ (Real.exp (-gaussianPotential μ H y) / 1) •
            eucGrad (gaussianPotential μ H) y +
          eucGrad (fun z ↦ Real.exp (-gaussianPotential μ H z) / 1) y) x = 0) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hmax_le : lambdaMax hH.isHermitian ≤ 2 := by
    rw [lambdaMax, Finset.sup'_le_iff]; intro i _
    set v := hH.isHermitian.eigenvectorBasis i
    have hnorm : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hH.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
    have heig := hH.isHermitian.eigenvalues_eq i
    simp only [RCLike.re_to_real, dotProduct, Fin.sum_univ_two, H, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial,
      one_mul] at heig
    change hH.isHermitian.eigenvalues i ≤ 2; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hinv_ge : (1 / 2 : ℝ) ≤ (lambdaMax hH.isHermitian)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (lambdaMax_pos hH) hmax_le
  have hσ₀ : (1 / 2 : ℝ) ^ 2 ≤ (lambdaMax hH.isHermitian)⁻¹ := by linarith
  have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hε : (1 / 4 : ℝ) ≤ (lambdaMax hH.isHermitian)⁻¹ := by linarith
  have htr : H.trace = 3 := by simp [H, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hbias_pos : 0 < (TauCeti.wassersteinEDist 2
      (multivariateGaussian 0 (ulaLimitCov H (1 / 4)))
      (multivariateGaussian 0 H⁻¹)).toReal := by
    have hge := ula_limit_wasserstein_to_target_ge 0 hH hε0 hε
    rw [htr] at hge; linarith [show 0 < ((1 / 4 : ℝ) / 4) * Real.sqrt 3 by positivity]
  have hdiff : Differentiable ℝ (gaussianPotential 0 H) := fun y ↦
    (hasGradientAt_gaussianPotential 0 hH.isHermitian y).differentiableAt
  have hV_m : Measurable (gaussianPotential 0 H) := hdiff.continuous.measurable
  have hgradV_m : Measurable (gaussianGradV 0 H) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).continuous.comp
      (continuous_id.sub continuous_const)).measurable
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * H⁻¹.det ^ (-(1 : ℝ) / 2)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hH.inv.det_pos _)
  have hHinv_inv : (H⁻¹)⁻¹ = H :=
    Matrix.nonsing_inv_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hpdf_eq : TauCeti.Probability.multivariateGaussianPDFReal 0 H⁻¹ =
      fun x ↦ c * Real.exp (-gaussianPotential 0 H x) := funext fun x ↦ by
    rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 H⁻¹) x]
    simp only [c, gaussianPotential, hHinv_inv]; congr 2; ring
  have hlint : ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 H⁻¹ x) =
      1 := by
    have hu := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν Set.univ)
      (TauCeti.Probability.multivariateGaussian_eq_withDensity hH.inv 0)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      TauCeti.Probability.multivariateGaussianPDF_def] at hu
    exact hu.symm
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 H⁻¹) := by
    refine ⟨(hpdf_eq ▸ hV_m.neg.exp.const_mul c).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    exact hlint ▸ ENNReal.one_lt_top
  have hint : Integrable (fun x ↦ Real.exp (-gaussianPotential 0 H x)) :=
    (hpdf_int.const_mul c⁻¹).congr (ae_of_all _ fun x ↦ by rw [hpdf_eq]; field_simp [hc.ne'])
  have hpos : 0 < ∫ x, Real.exp (-gaussianPotential 0 H x) := by
    have hI_nn : 0 ≤ ∫ x, TauCeti.Probability.multivariateGaussianPDFReal 0 H⁻¹ x :=
      integral_nonneg fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
    have hI : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal 0 H⁻¹ x = 1 := by
      have h1 := (ofReal_integral_eq_lintegral_ofReal hpdf_int
        (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)).trans
        hlint
      simpa [ENNReal.toReal_ofReal hI_nn] using congrArg ENNReal.toReal h1
    rw [hpdf_eq, integral_const_mul] at hI; nlinarith
  exact ⟨hH, hσ₀, hε0, hε, hbias_pos,
    fun n ↦ ula_gaussian_wasserstein_bound_explicit 0 (EuclideanSpace.single 0 1) hH hσ₀ hε0 hε n,
    malaKernel_isReversible hV_m hint hpos hgradV_m (1 / 4),
    malaKernel_invariant hV_m hint hpos hgradV_m hε0,
    fun x ↦ fokkerPlanck_stationary_gibbs hdiff 1 x⟩

end Witness

end Papers.arxiv_2405_16359

end
