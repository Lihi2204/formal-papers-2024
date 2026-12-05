module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy
   S. Smith, John Lygeros, "Finite Sample Frequency Domain Identification", arXiv:2404.01100
   (v1), https://arxiv.org/abs/2404.01100. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for Finite-Sample Frequency-Domain Identification

This module defines the discrete-time linear time-invariant (LTI) system, noise model,
normalized discrete Fourier transforms (DFTs), Empirical Transfer Function Estimate (ETFE),
periodic excitation condition, noise power spectra, and signal-to-noise ratios for
finite-sample frequency-domain identification.

## Main declarations

* `Papers.«arxiv-2404.01100».strictStabilityNorm`,
  `Papers.«arxiv-2404.01100».IsStrictlyStable`,
  `Papers.«arxiv-2404.01100».summable_l2_opNorm_of_isStrictlyStable`,
  `Papers.«arxiv-2404.01100».summable_frobSq_of_isStrictlyStable`: $\ell^1$-weighted
  impulse-response norm and strict stability.
* `Papers.«arxiv-2404.01100».freqResp`, `Papers.«arxiv-2404.01100».freqResp_add_two_pi`,
  `Papers.«arxiv-2404.01100».l2_opNorm_map_ofReal`, `Papers.«arxiv-2404.01100».norm_freqResp_le`,
  `Papers.«arxiv-2404.01100».norm_freqResp_sub_le`: LTI frequency response, $2\pi$-periodicity,
  complexification isometry, and Lipschitz continuity under strict stability.
* `Papers.«arxiv-2404.01100».IsBoundedInput`, `Papers.«arxiv-2404.01100».noiselessOutput`,
  `Papers.«arxiv-2404.01100».summable_noiselessOutput`,
  `Papers.«arxiv-2404.01100».IsSquareSummableFilter`,
  `Papers.«arxiv-2404.01100».IsSubgaussianNoise`,
  `Papers.«arxiv-2404.01100».sigma_le_subgaussianParam`,
  `Papers.«arxiv-2404.01100».filteredNoise`, `Papers.«arxiv-2404.01100».observedOutput`:
  input-output system and sub-Gaussian filtered noise model.
* `Papers.«arxiv-2404.01100».normDft`, `Papers.«arxiv-2404.01100».vecNormDft`,
  `Papers.«arxiv-2404.01100».stackedDft`, `Papers.«arxiv-2404.01100».stackedRealDft`,
  `Papers.«arxiv-2404.01100».IsPeriodicExcitation`, `Papers.«arxiv-2404.01100».etfe`,
  `Papers.«arxiv-2404.01100».transientMatrix`: normalized DFTs, periodic excitation, ETFE, and
  transient error matrix.
* `Papers.«arxiv-2404.01100».autocorr`, `Papers.«arxiv-2404.01100».aliasedPSD`,
  `Papers.«arxiv-2404.01100».signedAutocorr`, `Papers.«arxiv-2404.01100».powerSpec`,
  `Papers.«arxiv-2404.01100».snr`, `Papers.«arxiv-2404.01100».worstCaseSNR`,
  `Papers.«arxiv-2404.01100».worstCaseSigma`: noise autocovariance, aliased and true power
  spectra, and frequency-wise / worst-case SNR.

## Source correspondence

From `arXiv:2404.01100v1` (`sections/introduction.tex`, `sections/formulation.tex`,
`sections/analysis.tex`):

* `\label{eq:system}`: `noiselessOutput`, `filteredNoise`, `observedOutput`.
* `\label{assum:noise}`: `IsSubgaussianNoise`, `IsSquareSummableFilter`.
* `\label{assum:input_bounded}`: `IsBoundedInput`.
* `\label{eq:ETFE}`: `normDft`, `vecNormDft`, `stackedDft`, `stackedRealDft`, `etfe`.
* `\label{assum:excitation}`: `IsPeriodicExcitation`.
* `\label{assum:strict_stability}`: `strictStabilityNorm`, `IsStrictlyStable`, `autocorr`.
* `\label{eq:system_frequency_domain}`: `transientMatrix`.
* `\label{eq:snr}`: `aliasedPSD`, `snr`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace Papers.arxiv_2404_01100

/-! ### 1. Strict Stability and Frequency Response -/

/-- The $\ell^1$-weighted impulse-response stability norm
$\|F\|_\star = \sum_{s=0}^\infty s \|F_s\|_{\mathrm{op}}$ of a matrix-valued sequence. -/
noncomputable def strictStabilityNorm {m n : ℕ}
    (f : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑' s : ℕ, (s : ℝ) * ‖f s‖

/-- Definitional unfolding of `strictStabilityNorm`. -/
theorem strictStabilityNorm_def {m n : ℕ}
    (f : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    strictStabilityNorm f = ∑' s : ℕ, (s : ℝ) * ‖f s‖ := by
  rfl

/-- Nonnegativity of `strictStabilityNorm`. -/
theorem strictStabilityNorm_nonneg {m n : ℕ}
    (f : ℕ → Matrix (Fin m) (Fin n) ℝ) : 0 ≤ strictStabilityNorm f :=
  tsum_nonneg fun s ↦ mul_nonneg (Nat.cast_nonneg s) (norm_nonneg (f s))

/-- A matrix-valued impulse response $F$ is strictly stable when
$\sum_{s=0}^\infty s \|F_s\|_{\mathrm{op}} < \infty$. -/
def IsStrictlyStable {m n : ℕ} (f : ℕ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Summable fun s : ℕ ↦ (s : ℝ) * ‖f s‖

/-- Equivalence characterizing `IsStrictlyStable`. -/
@[simp]
theorem isStrictlyStable_iff {m n : ℕ}
    (f : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    IsStrictlyStable f ↔ Summable fun s : ℕ ↦ (s : ℝ) * ‖f s‖ := by
  rfl

/-- Strict stability implies $\ell^1$-summability of the $\ell^2$ operator norms. -/
theorem summable_l2_opNorm_of_isStrictlyStable {m n : ℕ}
    {f : ℕ → Matrix (Fin m) (Fin n) ℝ} (hf : IsStrictlyStable f) :
    Summable fun s : ℕ ↦ ‖f s‖ := by
  refine (summable_nat_add_iff 1).1 ?_
  refine Summable.of_nonneg_of_le (fun s ↦ norm_nonneg (f (s + 1))) (fun s ↦ ?_)
    ((summable_nat_add_iff 1).2 hf)
  have hs : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
  calc ‖f (s + 1)‖ = 1 * ‖f (s + 1)‖ := (one_mul _).symm
    _ ≤ ((s + 1 : ℕ) : ℝ) * ‖f (s + 1)‖ :=
      mul_le_mul_of_nonneg_right hs (norm_nonneg _)

/-- Strict stability implies square-summability of the Frobenius norms. -/
theorem summable_frobSq_of_isStrictlyStable {m n : ℕ}
    {f : ℕ → Matrix (Fin m) (Fin n) ℝ} (hf : IsStrictlyStable f) :
    Summable fun s : ℕ ↦ ∑ r : Fin m, ∑ q : Fin n, f s r q ^ 2 := by
  have hnorm : Summable fun s : ℕ ↦ ‖f s‖ := summable_l2_opNorm_of_isStrictlyStable hf
  have hsq : Summable fun s : ℕ ↦ ‖f s‖ ^ 2 := by
    have htend : Tendsto (fun s : ℕ ↦ ‖f s‖) atTop (𝓝 0) := hnorm.tendsto_atTop_zero
    have hev : ∀ᶠ s in atTop, ‖f s‖ ^ 2 ≤ ‖f s‖ := by
      filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with s hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hs
      nlinarith [norm_nonneg (f s)]
    refine hnorm.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hev] with s hs
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine Summable.of_nonneg_of_le
    (fun s ↦ Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _)
    (fun s ↦ ?_) (hsq.mul_left ((m : ℝ) * (n : ℝ)))
  calc ∑ r : Fin m, ∑ q : Fin n, f s r q ^ 2
      ≤ ∑ _r : Fin m, ∑ _q : Fin n, ‖f s‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
        have hle := Matrix.norm_apply_le_l2_opNorm (f s) r q
        rw [Real.norm_eq_abs] at hle
        exact sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
    _ = (m : ℝ) * (n : ℝ) * ‖f s‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Complexification `A.map Complex.ofReal` preserves the $\ell^2$ operator norm. -/
theorem l2_opNorm_map_ofReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    let xRe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ (x.ofLp j).re)
    let xIm : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ (x.ofLp j).im)
    have hx_norm : ‖xRe‖ ^ 2 + ‖xIm‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
        Complex.normSq_apply, xRe, xIm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sq]
    let y : EuclideanSpace ℂ (Fin m) :=
      (EuclideanSpace.equiv (Fin m) ℂ).symm ((A.map Complex.ofReal) *ᵥ x.ofLp)
    have hy_sq : ‖y‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
      have hy_expand : ‖y‖ ^ 2 =
          ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ xRe.ofLp)‖ ^ 2 +
            ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ xIm.ofLp)‖ ^ 2 := by
        simp only [y, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hre : (((A.map Complex.ofReal) *ᵥ x.ofLp) i).re =
            (A *ᵥ xRe.ofLp) i := by
          simp [Matrix.mulVec, dotProduct, xRe]
        have him : (((A.map Complex.ofReal) *ᵥ x.ofLp) i).im =
            (A *ᵥ xIm.ofLp) i := by
          simp [Matrix.mulVec, dotProduct, xIm]
        change ‖((A.map Complex.ofReal) *ᵥ x.ofLp) i‖ ^ 2 =
          ((A *ᵥ xRe.ofLp) i) ^ 2 + ((A *ᵥ xIm.ofLp) i) ^ 2
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
      have h1 : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ xRe.ofLp)‖ ≤ ‖A‖ * ‖xRe‖ :=
        A.l2_opNorm_mulVec xRe
      have h2 : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ xIm.ofLp)‖ ≤ ‖A‖ * ‖xIm‖ :=
        A.l2_opNorm_mulVec xIm
      have h1sq : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ xRe.ofLp)‖ ^ 2 ≤
          (‖A‖ * ‖xRe‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ xIm.ofLp)‖ ^ 2 ≤
          (‖A‖ * ‖xIm‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      calc ‖y‖ ^ 2
          ≤ (‖A‖ * ‖xRe‖) ^ 2 + (‖A‖ * ‖xIm‖) ^ 2 := hy_expand ▸ add_le_add h1sq h2sq
        _ = ‖A‖ ^ 2 * (‖xRe‖ ^ 2 + ‖xIm‖ ^ 2) := by ring
        _ = (‖A‖ * ‖x‖) ^ 2 := by rw [hx_norm]; ring
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact (pow_le_pow_iff_left₀ (norm_nonneg y)
      (mul_nonneg (norm_nonneg A) (norm_nonneg x)) two_ne_zero).1 hy_sq
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A.map Complex.ofReal)) fun u ↦ ?_
    set uC : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ (u.ofLp j : ℂ))
    have huC : ‖uC‖ = ‖u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg uC) (norm_nonneg u)).1 ?_
      simp [uC, EuclideanSpace.norm_sq_eq]
    have hmul : ‖(EuclideanSpace.equiv (Fin m) ℂ).symm
        ((A.map Complex.ofReal) *ᵥ uC.ofLp)‖ ≤ ‖A.map Complex.ofReal‖ * ‖uC‖ :=
      (A.map Complex.ofReal).l2_opNorm_mulVec uC
    have hyC : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ u.ofLp)‖ =
        ‖(EuclideanSpace.equiv (Fin m) ℂ).symm ((A.map Complex.ofReal) *ᵥ uC.ofLp)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      simp only [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum : ((A.map Complex.ofReal) *ᵥ uC.ofLp) i = (((A *ᵥ u.ofLp) i : ℝ) : ℂ) := by
        simp [Matrix.mulVec, dotProduct, uC]
      have hre : ‖((EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ u.ofLp)).ofLp i‖ ^ 2 =
          ((A *ᵥ u.ofLp) i) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      have him : ‖((EuclideanSpace.equiv (Fin m) ℂ).symm
            ((A.map Complex.ofReal) *ᵥ uC.ofLp)).ofLp i‖ ^ 2 =
          ‖((A.map Complex.ofReal) *ᵥ uC.ofLp) i‖ ^ 2 := rfl
      rw [hre, him, hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    change ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ u.ofLp)‖ ≤
      ‖A.map Complex.ofReal‖ * ‖u‖
    rw [hyC, ← huC]
    exact hmul

/-- The frequency response $G(e^{j\omega}) = \sum_{s=0}^\infty g_s e^{-j\omega s}$ of a
discrete-time LTI system with real impulse response $g$. -/
noncomputable def freqResp {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ) (ω : ℝ) :
    Matrix (Fin d_y) (Fin d_u) ℂ :=
  ∑' s : ℕ, (Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal

/-- Definitional unfolding of `freqResp`. -/
theorem freqResp_def {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ) (ω : ℝ) :
    freqResp g ω =
      ∑' s : ℕ, (Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal := by
  rfl

/-- $2\pi$-periodicity of the LTI frequency response. -/
theorem freqResp_add_two_pi {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ) (ω : ℝ) :
    freqResp g (ω + 2 * Real.pi) = freqResp g ω := by
  simp only [freqResp_def]
  congr 1
  ext s
  have hexp : Complex.exp (-Complex.I * ((ω + 2 * Real.pi : ℝ) : ℂ) * (s : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) := by
    have hsplit : -Complex.I * ((ω + 2 * Real.pi : ℝ) : ℂ) * (s : ℂ) =
        (-Complex.I * (ω : ℂ) * (s : ℂ)) +
          ((-(s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma norm_exp_neg_I_mul (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-θ)

/-- Summability of the frequency-response series when `‖g s‖` is summable. -/
theorem summable_freqResp {d_y d_u : ℕ}
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ}
    (hg : Summable fun s : ℕ ↦ ‖g s‖) (ω : ℝ) :
    Summable fun s : ℕ ↦
      (Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal := by
  refine Summable.of_norm ?_
  have hnorm : (fun s : ℕ ↦
      ‖(Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal‖) =
      fun s : ℕ ↦ ‖g s‖ := by
    ext s
    rw [norm_smul, show -Complex.I * (ω : ℂ) * (s : ℂ) = -Complex.I * ((ω * s : ℝ) : ℂ) by
      push_cast; ring, norm_exp_neg_I_mul, one_mul, l2_opNorm_map_ofReal]
  rw [hnorm]
  exact hg

/-- Uniform $\ell^2$ operator-norm bound on `freqResp g ω`. -/
theorem norm_freqResp_le {d_y d_u : ℕ}
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ}
    (hg : Summable fun s : ℕ ↦ ‖g s‖) (ω : ℝ) :
    ‖freqResp g ω‖ ≤ ∑' s : ℕ, ‖g s‖ := by
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · exact (summable_freqResp hg ω).norm
  · congr 1
    ext s
    rw [norm_smul, show -Complex.I * (ω : ℂ) * (s : ℂ) = -Complex.I * ((ω * s : ℝ) : ℂ) by
      push_cast; ring, norm_exp_neg_I_mul, one_mul, l2_opNorm_map_ofReal]

/-- Global Lipschitz bound $\|G(e^{j\omega_1}) - G(e^{j\omega_2})\|_{\mathrm{op}} \le
\|G\|_\star |\omega_1 - \omega_2|$ for strictly stable impulse responses. -/
theorem norm_freqResp_sub_le {d_y d_u : ℕ}
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ}
    (hg : IsStrictlyStable g) (ω₁ ω₂ : ℝ) :
    ‖freqResp g ω₁ - freqResp g ω₂‖ ≤ strictStabilityNorm g * |ω₁ - ω₂| := by
  have h1 : Summable fun s : ℕ ↦
      (Complex.exp (-Complex.I * (ω₁ : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal :=
    summable_freqResp (summable_l2_opNorm_of_isStrictlyStable hg) ω₁
  have h2 : Summable fun s : ℕ ↦
      (Complex.exp (-Complex.I * (ω₂ : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal :=
    summable_freqResp (summable_l2_opNorm_of_isStrictlyStable hg) ω₂
  rw [freqResp_def, freqResp_def, ← h1.tsum_sub h2]
  simp_rw [← sub_smul]
  have hmaj : Summable fun s : ℕ ↦ ((s : ℝ) * ‖g s‖) * |ω₁ - ω₂| := hg.mul_right |ω₁ - ω₂|
  have hterm : ∀ s : ℕ,
      ‖(Complex.exp (-Complex.I * (ω₁ : ℂ) * (s : ℂ)) -
          Complex.exp (-Complex.I * (ω₂ : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal‖ ≤
        ((s : ℝ) * ‖g s‖) * |ω₁ - ω₂| := by
    intro s
    rw [norm_smul, l2_opNorm_map_ofReal]
    have hexp : Complex.exp (-Complex.I * (ω₁ : ℂ) * (s : ℂ)) -
        Complex.exp (-Complex.I * (ω₂ : ℂ) * (s : ℂ)) =
        Complex.exp (-Complex.I * ((ω₂ * s : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (((ω₂ - ω₁) * s : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sub]
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hdiff : ‖Complex.exp (-Complex.I * (ω₁ : ℂ) * (s : ℂ)) -
        Complex.exp (-Complex.I * (ω₂ : ℂ) * (s : ℂ))‖ ≤ (s : ℝ) * |ω₁ - ω₂| := by
      rw [hexp, norm_mul, norm_exp_neg_I_mul, one_mul]
      refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le (le_of_eq ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, Nat.abs_cast, mul_comm]
    calc ‖Complex.exp (-Complex.I * (ω₁ : ℂ) * (s : ℂ)) -
            Complex.exp (-Complex.I * (ω₂ : ℂ) * (s : ℂ))‖ * ‖g s‖
        ≤ ((s : ℝ) * |ω₁ - ω₂|) * ‖g s‖ := mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      _ = ((s : ℝ) * ‖g s‖) * |ω₁ - ω₂| := by ring
  have hsum_norm : Summable fun s : ℕ ↦
      ‖(Complex.exp (-Complex.I * (ω₁ : ℂ) * (s : ℂ)) -
          Complex.exp (-Complex.I * (ω₂ : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj
  calc ‖∑' s : ℕ, (Complex.exp (-Complex.I * (ω₁ : ℂ) * (s : ℂ)) -
          Complex.exp (-Complex.I * (ω₂ : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal‖
      ≤ ∑' s : ℕ, ‖(Complex.exp (-Complex.I * (ω₁ : ℂ) * (s : ℂ)) -
          Complex.exp (-Complex.I * (ω₂ : ℂ) * (s : ℂ))) • (g s).map Complex.ofReal‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' s : ℕ, ((s : ℝ) * ‖g s‖) * |ω₁ - ω₂| :=
        hsum_norm.tsum_le_tsum hterm hmaj
    _ = strictStabilityNorm g * |ω₁ - ω₂| := by
        rw [tsum_mul_right, strictStabilityNorm_def]

/-! ### 2. Input-Output System and Sub-Gaussian Noise -/

/-- Uniform Euclidean norm bound $\|u^{(i)}_t\|_2 \le D_u$ across all experiments $i$ and
integer times $t$, with $D_u > 0$. -/
def IsBoundedInput {d_u : ℕ} (u : Fin d_u → ℤ → Fin d_u → ℝ) (D_u : ℝ) : Prop :=
  0 < D_u ∧ ∀ i : Fin d_u, ∀ t : ℤ, ‖WithLp.toLp 2 (u i t)‖ ≤ D_u

/-- Equivalence characterizing `IsBoundedInput`. -/
@[simp]
theorem isBoundedInput_iff {d_u : ℕ} (u : Fin d_u → ℤ → Fin d_u → ℝ) (D_u : ℝ) :
    IsBoundedInput u D_u ↔
      0 < D_u ∧ ∀ i : Fin d_u, ∀ t : ℤ, ‖WithLp.toLp 2 (u i t)‖ ≤ D_u := by
  rfl

/-- The noiseless output $\bar{y}^{(i)}_t = \sum_{s=0}^\infty g_s u^{(i)}_{t-s}$ driven by
impulse response $g$ and input $u$. -/
noncomputable def noiselessOutput {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (i : Fin d_u) (t : ℤ) (r : Fin d_y) : ℝ :=
  ∑' s : ℕ, (g s *ᵥ u i (t - (s : ℤ))) r

/-- Definitional unfolding of `noiselessOutput`. -/
theorem noiselessOutput_def {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (i : Fin d_u) (t : ℤ) (r : Fin d_y) :
    noiselessOutput g u i t r = ∑' s : ℕ, (g s *ᵥ u i (t - (s : ℤ))) r := by
  rfl

/-- Absolute summability of the noiseless output series under strict stability and bounded
inputs. -/
theorem summable_noiselessOutput {d_y d_u : ℕ}
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ}
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ}
    (hg : IsStrictlyStable g) (hu : IsBoundedInput u D_u)
    (i : Fin d_u) (t : ℤ) (r : Fin d_y) :
    Summable fun s : ℕ ↦ (g s *ᵥ u i (t - (s : ℤ))) r := by
  refine Summable.of_norm_bounded ((summable_l2_opNorm_of_isStrictlyStable hg).mul_right D_u)
    fun s ↦ ?_
  let v : EuclideanSpace ℝ (Fin d_y) :=
    (EuclideanSpace.equiv (Fin d_y) ℝ).symm (g s *ᵥ (WithLp.toLp 2 (u i (t - (s : ℤ)))).ofLp)
  have hv_apply : v.ofLp r = (g s *ᵥ u i (t - (s : ℤ))) r := rfl
  rw [← hv_apply]
  calc ‖v.ofLp r‖ ≤ ‖v‖ := PiLp.norm_apply_le v r
    _ ≤ ‖g s‖ * ‖WithLp.toLp 2 (u i (t - (s : ℤ)))‖ :=
      (g s).l2_opNorm_mulVec (WithLp.toLp 2 (u i (t - (s : ℤ))))
    _ ≤ ‖g s‖ * D_u := mul_le_mul_of_nonneg_left (hu.2 i (t - (s : ℤ))) (norm_nonneg _)

/-- Square-summability $\sum_{s=0}^\infty \|h_s\|_{\mathrm{F}}^2 < \infty$ of the noise shaping
filter $h$. -/
def IsSquareSummableFilter {d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ) : Prop :=
  Summable fun s : ℕ ↦ ∑ r : Fin d_y, ∑ q : Fin d_e, h s r q ^ 2

/-- Equivalence characterizing `IsSquareSummableFilter`. -/
@[simp]
theorem isSquareSummableFilter_iff {d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ) :
    IsSquareSummableFilter h ↔
      Summable fun s : ℕ ↦ ∑ r : Fin d_y, ∑ q : Fin d_e, h s r q ^ 2 := by
  rfl

/-- Every strictly stable filter is square-summable. -/
theorem isSquareSummableFilter_of_isStrictlyStable {d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsStrictlyStable h) :
    IsSquareSummableFilter h :=
  summable_frobSq_of_isStrictlyStable hh

/-- Independent zero-mean $K^2$-sub-Gaussian white noise across experiments, time steps, and
noise coordinates with per-coordinate variance $\sigma_e^2 > 0$. -/
def IsSubgaussianNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_e : ℕ} (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (σ_e K : ℝ) : Prop :=
  0 < σ_e ∧ 0 < K ∧
    iIndepFun (fun (idx : Fin d_u × ℤ × Fin d_e) ω ↦ e idx.1 idx.2.1 idx.2.2 ω) P ∧
    (∀ i t r, ∫ ω, e i t r ω ∂P = 0) ∧
    (∀ i t r, ∫ ω, e i t r ω ^ 2 ∂P = σ_e ^ 2) ∧
    (∀ i t r, HasSubgaussianMGF (e i t r) ⟨K ^ 2, sq_nonneg K⟩ P)

/-- Equivalence characterizing `IsSubgaussianNoise`. -/
@[simp]
theorem isSubgaussianNoise_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_e : ℕ} (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (σ_e K : ℝ) :
    IsSubgaussianNoise P e σ_e K ↔
      0 < σ_e ∧ 0 < K ∧
        iIndepFun (fun (idx : Fin d_u × ℤ × Fin d_e) ω ↦ e idx.1 idx.2.1 idx.2.2 ω) P ∧
        (∀ i t r, ∫ ω, e i t r ω ∂P = 0) ∧
        (∀ i t r, ∫ ω, e i t r ω ^ 2 ∂P = σ_e ^ 2) ∧
        (∀ i t r, HasSubgaussianMGF (e i t r) ⟨K ^ 2, sq_nonneg K⟩ P) := by
  rfl

/-- Under `IsSubgaussianNoise`, the coordinate standard deviation satisfies $\sigma_e \le K$
whenever the input and noise dimensions are positive. -/
theorem sigma_le_subgaussianParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_e : ℕ} [NeZero d_u] [NeZero d_e]
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ}
    (he : IsSubgaussianNoise P e σ_e K) : σ_e ≤ K := by
  have hprob : IsProbabilityMeasure P := he.2.2.1.isProbabilityMeasure
  have hsq : ∫ ω, e 0 0 0 ω ^ 2 ∂P ≤ K ^ 2 :=
    (he.2.2.2.2.2 0 0 0).integral_sq_le
  rw [he.2.2.2.2.1 0 0 0] at hsq
  exact le_of_sq_le_sq hsq he.2.1.le

/-- Filtered colored noise $v^{(i)}_t = \lim_{M \to \infty} \sum_{s=0}^{M-1} h_s e^{(i)}_{t-s}$
defined via sequential limit of partial sums. -/
noncomputable def filteredNoise {Ω : Type*} {d_u d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (i : Fin d_u) (t : ℤ) (ω : Ω) (r : Fin d_y) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun M : ℕ ↦ ∑ s ∈ Finset.range M, (h s *ᵥ fun q ↦ e i (t - (s : ℤ)) q ω) r)

/-- Definitional unfolding of `filteredNoise`. -/
theorem filteredNoise_def {Ω : Type*} {d_u d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (i : Fin d_u) (t : ℤ) (ω : Ω) (r : Fin d_y) :
    filteredNoise h e i t ω r =
      Filter.limUnder Filter.atTop
        (fun M : ℕ ↦ ∑ s ∈ Finset.range M, (h s *ᵥ fun q ↦ e i (t - (s : ℤ)) q ω) r) := by
  rfl

/-- Observed noisy output $y^{(i)}_t = \bar{y}^{(i)}_t + v^{(i)}_t$ of the LTI system. -/
noncomputable def observedOutput {Ω : Type*} {d_u d_y d_e : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (i : Fin d_u) (t : ℤ) (ω : Ω) (r : Fin d_y) : ℝ :=
  noiselessOutput g u i t r + filteredNoise h e i t ω r

/-- Definitional unfolding of `observedOutput`. -/
theorem observedOutput_def {Ω : Type*} {d_u d_y d_e : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (i : Fin d_u) (t : ℤ) (ω : Ω) (r : Fin d_y) :
    observedOutput g u h e i t ω r =
      noiselessOutput g u i t r + filteredNoise h e i t ω r := by
  rfl

/-! ### 3. Normalized DFTs, ETFE, Periodic Excitation, and Transient -/

/-- Normalized $N$-point discrete Fourier transform
$\mathcal{F}^N_k(z) = \frac{1}{\sqrt{N}} \sum_{t=0}^{N-1} z_t e^{-j (2\pi k / N) t}$. -/
noncomputable def normDft (N : ℕ) (z : ℕ → ℂ) (k : ℕ) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ *
    ∑ t ∈ Finset.range N,
      z t * Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))

/-- Definitional unfolding of `normDft`. -/
theorem normDft_def (N : ℕ) (z : ℕ → ℂ) (k : ℕ) :
    normDft N z k = (Real.sqrt N : ℂ)⁻¹ *
      ∑ t ∈ Finset.range N,
        z t * Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) := by
  rfl

/-- Additivity of `normDft` in the signal argument. -/
theorem normDft_add (N : ℕ) (z₁ z₂ : ℕ → ℂ) (k : ℕ) :
    normDft N (fun t ↦ z₁ t + z₂ t) k = normDft N z₁ k + normDft N z₂ k := by
  simp only [normDft_def, add_mul, Finset.sum_add_distrib, mul_add]

/-- Coordinatewise normalized $N$-point DFT of a vector-valued signal. -/
noncomputable def vecNormDft {d : ℕ} (N : ℕ) (z : ℕ → Fin d → ℂ) (k : ℕ) (r : Fin d) : ℂ :=
  normDft N (fun t ↦ z t r) k

/-- Definitional unfolding of `vecNormDft`. -/
theorem vecNormDft_def {d : ℕ} (N : ℕ) (z : ℕ → Fin d → ℂ) (k : ℕ) (r : Fin d) :
    vecNormDft N z k r = normDft N (fun t ↦ z t r) k := by
  rfl

/-- Stacked $d \times d_u$ matrix of normalized $N$-point DFTs across $d_u$ experiments. -/
noncomputable def stackedDft {d d_u : ℕ}
    (N : ℕ) (z : Fin d_u → ℕ → Fin d → ℂ) (k : ℕ) : Matrix (Fin d) (Fin d_u) ℂ :=
  Matrix.of fun r i ↦ vecNormDft N (z i) k r

/-- Evaluation of `stackedDft` at entry `(r, i)`. -/
@[simp]
theorem stackedDft_apply {d d_u : ℕ}
    (N : ℕ) (z : Fin d_u → ℕ → Fin d → ℂ) (k : ℕ) (r : Fin d) (i : Fin d_u) :
    stackedDft N z k r i = vecNormDft N (z i) k r := by
  rfl

/-- Additivity of `stackedDft` in the signal family. -/
theorem stackedDft_add {d d_u : ℕ}
    (N : ℕ) (z₁ z₂ : Fin d_u → ℕ → Fin d → ℂ) (k : ℕ) :
    stackedDft N (fun i t r ↦ z₁ i t r + z₂ i t r) k =
      stackedDft N z₁ k + stackedDft N z₂ k := by
  ext r i
  simp [vecNormDft_def, normDft_add]

/-- Stacked $d \times d_u$ matrix of normalized $N$-point DFTs for real-valued signals. -/
noncomputable def stackedRealDft {d d_u : ℕ}
    (N : ℕ) (z : Fin d_u → ℕ → Fin d → ℝ) (k : ℕ) : Matrix (Fin d) (Fin d_u) ℂ :=
  stackedDft N (fun i t r ↦ (z i t r : ℂ)) k

/-- Definitional unfolding of `stackedRealDft`. -/
theorem stackedRealDft_def {d d_u : ℕ}
    (N : ℕ) (z : Fin d_u → ℕ → Fin d → ℝ) (k : ℕ) :
    stackedRealDft N z k = stackedDft N (fun i t r ↦ (z i t r : ℂ)) k := by
  rfl

/-- Evaluation of `stackedRealDft` at entry `(r, i)`. -/
@[simp]
theorem stackedRealDft_apply {d d_u : ℕ}
    (N : ℕ) (z : Fin d_u → ℕ → Fin d → ℝ) (k : ℕ) (r : Fin d) (i : Fin d_u) :
    stackedRealDft N z k r i = normDft N (fun t ↦ (z i t r : ℂ)) k := by
  rfl

/-- Additivity of `stackedRealDft` in the real signal family. -/
theorem stackedRealDft_add {d d_u : ℕ}
    (N : ℕ) (z₁ z₂ : Fin d_u → ℕ → Fin d → ℝ) (k : ℕ) :
    stackedRealDft N (fun i t r ↦ z₁ i t r + z₂ i t r) k =
      stackedRealDft N z₁ k + stackedRealDft N z₂ k := by
  simp only [stackedRealDft_def, Complex.ofReal_add]
  exact stackedDft_add N _ _ k

/-- Periodic excitation condition with period $M < N$, $M \mid N$, and uniform spectral lower
bounds $\tilde{U}_\ell \tilde{U}_\ell^* \succeq \sigma_{u,\ell}^2 I_{d_u}$ on one-period
stacked DFTs. -/
def IsPeriodicExcitation {d_u : ℕ}
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (M N : ℕ) (σ_u : Fin M → ℝ) : Prop :=
  0 < M ∧ M < N ∧ M ∣ N ∧
    (∀ i : Fin d_u, ∀ t : ℕ, ∀ r : Fin d_u, u i ((t + M : ℕ) : ℤ) r = u i (t : ℤ) r) ∧
    (∀ l : Fin M, 0 < σ_u l) ∧
    (∀ l : Fin M,
      let U_tilde := stackedDft M (fun i t r ↦ (u i (t : ℤ) r : ℂ)) l.val
      Matrix.PosSemidef
        (U_tilde * U_tildeᴴ - ((σ_u l ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ)))

/-- Equivalence characterizing `IsPeriodicExcitation`. -/
@[simp]
theorem isPeriodicExcitation_iff {d_u : ℕ}
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (M N : ℕ) (σ_u : Fin M → ℝ) :
    IsPeriodicExcitation u M N σ_u ↔
      0 < M ∧ M < N ∧ M ∣ N ∧
        (∀ i : Fin d_u, ∀ t : ℕ, ∀ r : Fin d_u, u i ((t + M : ℕ) : ℤ) r = u i (t : ℤ) r) ∧
        (∀ l : Fin M, 0 < σ_u l) ∧
        (∀ l : Fin M,
          let U_tilde := stackedDft M (fun i t r ↦ (u i (t : ℤ) r : ℂ)) l.val
          Matrix.PosSemidef
            (U_tilde * U_tildeᴴ - ((σ_u l ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ))) := by
  rfl

/-- Empirical Transfer Function Estimate $\hat{G}_k = Y_k U_k^{-1}$ at DFT bin $k$ over
horizon $N$. -/
noncomputable def etfe {d_y d_u : ℕ}
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (y : Fin d_u → ℤ → Fin d_y → ℝ) (N k : ℕ) :
    Matrix (Fin d_y) (Fin d_u) ℂ :=
  stackedRealDft N (fun i t r ↦ y i (t : ℤ) r) k *
    (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k)⁻¹

/-- Definitional unfolding of `etfe`. -/
theorem etfe_def {d_y d_u : ℕ}
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (y : Fin d_u → ℤ → Fin d_y → ℝ) (N k : ℕ) :
    etfe u y N k = stackedRealDft N (fun i t r ↦ y i (t : ℤ) r) k *
      (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k)⁻¹ := by
  rfl

/-- Transient and time-aliasing error matrix
$T_{k,N} = \bar{Y}_k - G(e^{j 2\pi k / N}) U_k$ at DFT bin $k$ over horizon $N$. -/
noncomputable def transientMatrix {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (N k : ℕ) :
    Matrix (Fin d_y) (Fin d_u) ℂ :=
  stackedRealDft N (fun i t r ↦ noiselessOutput g u i (t : ℤ) r) k -
    freqResp g (2 * Real.pi * (k : ℝ) / (N : ℝ)) *
      stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k

/-- Definitional unfolding of `transientMatrix`. -/
theorem transientMatrix_def {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (N k : ℕ) :
    transientMatrix g u N k =
      stackedRealDft N (fun i t r ↦ noiselessOutput g u i (t : ℤ) r) k -
        freqResp g (2 * Real.pi * (k : ℝ) / (N : ℝ)) *
          stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k := by
  rfl

/-- Frequency-domain input-output decomposition
$Y_k = G(e^{j 2\pi k / N}) U_k + V_k + T_{k,N}$. -/
theorem stackedRealDft_observedOutput_eq {Ω : Type*}
    {d_u d_y d_e : ℕ} (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (N k : ℕ) (ω : Ω) :
    stackedRealDft N (fun i t r ↦ observedOutput g u h e i (t : ℤ) ω r) k =
      freqResp g (2 * Real.pi * (k : ℝ) / (N : ℝ)) *
        stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k +
      stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k +
      transientMatrix g u N k := by
  simp_rw [observedOutput_def]
  rw [stackedRealDft_add, transientMatrix_def]
  abel

/-! ### 4. Autocovariance, Power Spectra, and Signal-to-Noise Ratios -/

/-- Noise autocovariance matrix $R_t = \mathbb{E}[v_t v_0^\top]$ at lag $t \in \mathbb{N}$. -/
noncomputable def autocorr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (t : ℕ) :
    Matrix (Fin d_y) (Fin d_y) ℝ :=
  Matrix.of fun r₁ r₂ ↦
    ∫ ω, filteredNoise h e 0 (t : ℤ) ω r₁ * filteredNoise h e 0 0 ω r₂ ∂P

/-- Evaluation of `autocorr` at entry `(r₁, r₂)`. -/
@[simp]
theorem autocorr_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (t : ℕ) (r₁ r₂ : Fin d_y) :
    autocorr P h e t r₁ r₂ =
      ∫ ω, filteredNoise h e 0 (t : ℤ) ω r₁ * filteredNoise h e 0 0 ω r₂ ∂P := by
  rfl

/-- Aliased noise power spectral density $\Phi_{v,N}(k) = \mathbb{E}[V^{(0)}_k (V^{(0)}_k)^*]$
at DFT bin $k$ over horizon $N$. -/
noncomputable def aliasedPSD {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (N k : ℕ) :
    Matrix (Fin d_y) (Fin d_y) ℂ :=
  Matrix.of fun r₁ r₂ ↦
    ∫ ω, vecNormDft N (fun t r ↦ (filteredNoise h e 0 (t : ℤ) ω r : ℂ)) k r₁ *
      star (vecNormDft N (fun t r ↦ (filteredNoise h e 0 (t : ℤ) ω r : ℂ)) k r₂) ∂P

/-- Evaluation of `aliasedPSD` at entry `(r₁, r₂)`. -/
@[simp]
theorem aliasedPSD_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (N k : ℕ) (r₁ r₂ : Fin d_y) :
    aliasedPSD P h e N k r₁ r₂ =
      ∫ ω, vecNormDft N (fun t r ↦ (filteredNoise h e 0 (t : ℤ) ω r : ℂ)) k r₁ *
        star (vecNormDft N (fun t r ↦ (filteredNoise h e 0 (t : ℤ) ω r : ℂ)) k r₂) ∂P := by
  rfl

/-- Two-sided extension of the noise autocovariance $R_t$ to $t \in \mathbb{Z}$ via
$R_{-t} = R_t^\top$ for $t > 0$. -/
def signedAutocorr {d_y : ℕ} (R : ℕ → Matrix (Fin d_y) (Fin d_y) ℝ)
    (t : ℤ) : Matrix (Fin d_y) (Fin d_y) ℝ :=
  if 0 ≤ t then R t.natAbs else (R t.natAbs)ᵀ

/-- Definitional unfolding of `signedAutocorr`. -/
theorem signedAutocorr_def {d_y : ℕ} (R : ℕ → Matrix (Fin d_y) (Fin d_y) ℝ) (t : ℤ) :
    signedAutocorr R t = if 0 ≤ t then R t.natAbs else (R t.natAbs)ᵀ := by
  rfl

/-- True noise power spectrum $\Phi_v(k) = \sum_{t=-\infty}^\infty R_t e^{-j (2\pi k / N) t}$
at DFT bin $k$ over horizon $N$. -/
noncomputable def powerSpec {d_y : ℕ}
    (R : ℕ → Matrix (Fin d_y) (Fin d_y) ℝ) (N k : ℕ) :
    Matrix (Fin d_y) (Fin d_y) ℂ :=
  ∑' t : ℤ,
    Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) •
      (signedAutocorr R t).map Complex.ofReal

/-- Definitional unfolding of `powerSpec`. -/
theorem powerSpec_def {d_y : ℕ}
    (R : ℕ → Matrix (Fin d_y) (Fin d_y) ℝ) (N k : ℕ) :
    powerSpec R N k = ∑' t : ℤ,
      Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) •
        (signedAutocorr R t).map Complex.ofReal := by
  rfl

/-- Signal-to-noise ratio $\mathrm{SNR}_{\ell N_p, N} =
\sigma_{u,\ell} / \sqrt{\|\Phi_{v,N}(\ell N_p)\|_{\mathrm{op}}}$ at grid index $\ell$. -/
noncomputable def snr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (σ_u : Fin M → ℝ) (N : ℕ) (l : Fin M) : ℝ :=
  σ_u l / Real.sqrt ‖aliasedPSD P h e N (l.val * (N / M))‖

/-- Definitional unfolding of `snr`. -/
theorem snr_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (σ_u : Fin M → ℝ) (N : ℕ) (l : Fin M) :
    snr P h e σ_u N l = σ_u l / Real.sqrt ‖aliasedPSD P h e N (l.val * (N / M))‖ := by
  rfl

/-- Worst-case signal-to-noise ratio $\underline{\mathrm{SNR}}_N =
\min_{\ell \in [M]} \mathrm{SNR}_{\ell N_p, N}$ over the $M$-point frequency grid. -/
noncomputable def worstCaseSNR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (σ_u : Fin M → ℝ) (N : ℕ) : ℝ :=
  ⨅ l : Fin M, snr P h e σ_u N l

/-- Definitional unfolding of `worstCaseSNR`. -/
theorem worstCaseSNR_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (σ_u : Fin M → ℝ) (N : ℕ) :
    worstCaseSNR P h e σ_u N = ⨅ l : Fin M, snr P h e σ_u N l := by
  rfl

/-- `worstCaseSNR` lower-bounds `snr` at every grid index $\ell \in \mathrm{Fin}\,M$. -/
theorem worstCaseSNR_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u] (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (σ_u : Fin M → ℝ) (N : ℕ) (l : Fin M) :
    worstCaseSNR P h e σ_u N ≤ snr P h e σ_u N l :=
  ciInf_le (Finite.bddBelow_range _) l

/-- Worst-case excitation level $\underline{\sigma}_u = \min_{\ell \in [M]} \sigma_{u,\ell}$
across the $M$-point frequency grid. -/
noncomputable def worstCaseSigma {M : ℕ} (σ_u : Fin M → ℝ) : ℝ :=
  ⨅ l : Fin M, σ_u l

/-- Definitional unfolding of `worstCaseSigma`. -/
theorem worstCaseSigma_def {M : ℕ} (σ_u : Fin M → ℝ) :
    worstCaseSigma σ_u = ⨅ l : Fin M, σ_u l := by
  rfl

/-- `worstCaseSigma` lower-bounds $\sigma_{u,\ell}$ at every grid index $\ell \in \mathrm{Fin}\,M$.
-/
theorem worstCaseSigma_le {M : ℕ} (σ_u : Fin M → ℝ) (l : Fin M) :
    worstCaseSigma σ_u ≤ σ_u l :=
  ciInf_le (Finite.bddBelow_range _) l

/-- `worstCaseSigma` is strictly positive whenever $M > 0$ and every $\sigma_{u,\ell} > 0$. -/
theorem worstCaseSigma_pos {M : ℕ} (hM : 0 < M) {σ_u : Fin M → ℝ}
    (hσ : ∀ l : Fin M, 0 < σ_u l) : 0 < worstCaseSigma σ_u := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := σ_u)
  rw [worstCaseSigma_def, ← hl]
  exact hσ l

end Papers.arxiv_2404_01100
