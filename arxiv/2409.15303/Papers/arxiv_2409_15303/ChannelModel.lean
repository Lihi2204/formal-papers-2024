module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hibatallah Alwazani, Anas Chaaban,
   "Disruptive RIS for Enhancing Key Generation and Secret Transmission in Low-Entropy
   Environments", arXiv:2409.15303 (v1), https://arxiv.org/abs/2409.15303. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# RIS Channel Model, Least-Squares Estimation, Spatial Correlation, and Complex CLT

This module formalizes the physical wireless channel model, least-squares channel estimation,
spatial correlation model, exact cascaded RIS channel second-order moments, and asymptotic
circularly symmetric complex Gaussian convergence for the disruptive reconfigurable intelligent
surface (RIS) system studied in Alwazani and Chaaban (`arXiv:2409.15303v1`), proved entirely
under standard Lean axioms.

## Main declarations

* `risCorrelationMatrix`, `risPhaseMatrix`, `aggregateChannel`, `aggregateChannel_reciprocity`:
  isotropic-scattering RIS correlation matrix, unitary diagonal RIS phase-shift matrix, aggregate
  direct-plus-cascaded channel, and time-division duplexing (TDD) reciprocity.
* `pilotReceivedSignal`, `estNoiseVar`, `lsChannelEstimate`, `paperRawEstimate`,
  `lsChannelEstimate_pilotReceivedSignal`, `law_lsEstimationNoise`,
  `erratum1_lsEstimator_conjugation_counterexample`: pilot reception, unbiased least-squares
  channel estimation, exact complex Gaussian estimation-noise law, and counterexample showing the
  conjugation error in the raw estimator formula.
* `pearsonCorr`, `pearsonCorr_nonneg`, `pearsonCorr_le_one`, `pearsonCorr_zero`,
  `pearsonCorr_eq_zero_of_besselJZero`: squared zeroth-order Bessel spatial correlation model.
* `rhoAB`, `rhoAE`, `rhoABTilde`, `rhoAETilde`, `rhoABAE`, `rhoABAE_sq_le`, `frobeniusNormSq`,
  `frobeniusNormSq_eq_norm_sq`, `risPhaseTraceFactor`, `risPhaseTraceFactor_eq_trace_re`,
  `risPhaseTraceFactor_le_frobeniusNormSq`, `risPhaseTraceFactor_const`: parametrized channel
  variances, Cauchy–Schwarz bound, squared Frobenius norm, and phase-dependent trace factor.
* `cascadedChannel_mean_zero`, `cascadedChannel_variance_fixedPhase`,
  `integral_risPhaseTraceFactor_uniformPhase`, `cascadedChannel_variance_randomPhase`,
  `erratum2a_crossCov_estimate_counterexample`, `erratum2b_cascadedVariance_counterexample`: exact
  zero mean and cascaded variance under fixed and random uniform phases, together with genuine
  counterexamples for the noisy cross-covariance identity and the random-phase variance formula.
* `charFun_complexGaussian1D`, `lemma1_aggregateChannel_clt`, `theorem3_aggregateChannel_clt`,
  `theorem3_aggregateChannel_clt_randomPhase`: characteristic function of scalar complex Gaussians
  and Lindeberg–Feller complex central limit theorems for the aggregate RIS channel under fixed
  and random RIS phase shifts.

## Source correspondence

Mapping to `main.tex` (`arXiv:2409.15303v1`):

* Section II (`main.tex:257–313`): channel distributions `\eqref{model_1}`, RIS isotropic spatial
  correlation `\eqref{corrRIS}` (`risCorrelationMatrix`), received signal
  `\eqref{RxSignalBobandEve}` (`aggregateChannel`, `pilotReceivedSignal`), lossless RIS reflection
  matrix `\eqref{Phi_def}` (`risPhaseMatrix`), and TDD reciprocity (`aggregateChannel_reciprocity`).
* Section III.A (`main.tex:358–380`): pilot estimation `\eqref{Estimate_ba}`, `\eqref{Estimate_ab}`,
  and `\eqref{Estimate_be}` (`lsChannelEstimate`, `paperRawEstimate`, `estNoiseVar`,
  `lsChannelEstimate_pilotReceivedSignal`, `law_lsEstimationNoise`).
* Section III.B (`main.tex:384–400`): spatial Pearson correlation `\eqref{pearson}` (`pearsonCorr`,
  `pearsonCorr_nonneg`, `pearsonCorr_le_one`, `pearsonCorr_zero`,
  `pearsonCorr_eq_zero_of_besselJZero`).
* Section III.C (`main.tex:405–449`): channel variances and covariances `\eqref{Covab}` and
  `\eqref{Covabe}` (`rhoAB`, `rhoAE`, `rhoABTilde`, `rhoAETilde`, `rhoABAE`, `rhoABAE_sq_le`,
  `frobeniusNormSq`, `risPhaseTraceFactor`, `cascadedChannel_mean_zero`,
  `cascadedChannel_variance_fixedPhase`, `cascadedChannel_variance_randomPhase`) and Lemma 1
  `\label{LemmaGaussian}` (`lemma1_aggregateChannel_clt`).
* Section V.A (`main.tex:1021–1031`): Theorem 3 `\label{corChannelDist}`
  (`theorem3_aggregateChannel_clt`, `theorem3_aggregateChannel_clt_randomPhase`).

## Formalization Notes

1. **Conjugation in least-squares channel estimation (`main.tex:370–371`, `\eqref{Estimate_ba}`–
   `\eqref{Estimate_ab}`)**: writing `yᴴ x / ‖x‖²` (`paperRawEstimate`) yields
   `conj g + zᴴ x / ‖x‖²` rather than `g + zᴴ x / ‖x‖²`
   (`erratum1_lsEstimator_conjugation_counterexample`); the unbiased estimator is `xᴴ y / ‖x‖²`
   (`lsChannelEstimate_pilotReceivedSignal`).
2. **Noisy cross-covariance display and cascaded RIS variance under non-uniform or random phases
   (`main.tex:416, 418, 1025`, `\eqref{Covab}`, Theorem 3 `\label{corChannelDist}`)**:
   (a) line 418 chains `E[Ḡ_ab Ḡ_ba*] = ρ_ab + σ̄²`, whereas independent estimation noises give
   `E[Ḡ_ab Ḡ_ba*] = ρ_ab` as subsequently used in `\eqref{Covab}`
   (`erratum2a_crossCov_estimate_counterexample`);
   (b) for fixed phases `θ`, the cascaded variance is `β_ar β_rb tr(R Φ R Φᴴ)`
   (`cascadedChannel_variance_fixedPhase`), whose expectation over i.i.d. uniform phases on
   `(0, 2π]` is `β_ar β_rb ∑_m R_{mm}²` (`cascadedChannel_variance_randomPhase`), strictly smaller
   than `β_ar β_rb ‖R‖_F²` whenever `R` has nonzero off-diagonal entries
   (`erratum2b_cascadedVariance_counterexample`), while `‖R‖_F²` is attained for uniform phases
   (`risPhaseTraceFactor_const`) and equals `N` when `R = I` (`risPhaseTraceFactor_one`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_15303

private theorem exp_mul_star_exp (a b : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) * star (Complex.exp ((b : ℂ) * Complex.I)) =
      Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem isSymm_of_posSemidef {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) : R.IsSymm := by
  ext m n
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
    congr_fun (congr_fun hR.isHermitian m) n

private theorem isHermitian_of_isSymm {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsSymm) : R.IsHermitian := by
  ext m n
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congr_fun (congr_fun hR m) n

/-! ### System Model: Spatial Correlation Matrix, RIS Reflection Matrix, and Reciprocity -/

section SystemModel

/-- Isotropic-scattering spatial correlation matrix of an `N`-element RIS with operating wavelength
`lam` and 3D element positions `u`. -/
noncomputable def risCorrelationMatrix {N : ℕ} (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦ Real.sinc (2 * Real.pi / lam * ‖u n - u m‖)

/-- Definitional unfolding of `risCorrelationMatrix`. -/
theorem risCorrelationMatrix_def {N : ℕ} (lam : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 3)) :
    risCorrelationMatrix lam u =
      Matrix.of fun m n ↦ Real.sinc (2 * Real.pi / lam * ‖u n - u m‖) := by rfl

/-- Entrywise evaluation of `risCorrelationMatrix`. -/
@[simp, grind =]
theorem risCorrelationMatrix_apply {N : ℕ} (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 3)) (m n : Fin N) :
    risCorrelationMatrix lam u m n = Real.sinc (2 * Real.pi / lam * ‖u n - u m‖) := by rfl

/-- Diagonal entries of `risCorrelationMatrix` are identically `1`. -/
@[grind =]
theorem risCorrelationMatrix_diag {N : ℕ} (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin N) :
    risCorrelationMatrix lam u m m = 1 := by simp [risCorrelationMatrix_apply]

/-- The RIS spatial correlation matrix is symmetric. -/
theorem risCorrelationMatrix_isSymm {N : ℕ} (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (risCorrelationMatrix lam u).IsSymm := by
  ext m n; simp [risCorrelationMatrix_apply, norm_sub_rev]

/-- Every entry of `risCorrelationMatrix` has absolute value at most `1`. -/
theorem abs_risCorrelationMatrix_le_one {N : ℕ} (lam : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 3)) (m n : Fin N) :
    |risCorrelationMatrix lam u m n| ≤ 1 := by
  simpa [risCorrelationMatrix_apply] using Real.abs_sinc_le_one _

/-- Unit-modulus diagonal reflection matrix of an `N`-element lossless RIS with elementwise phase
shifts `θ`. -/
noncomputable def risPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)

/-- Definitional unfolding of `risPhaseMatrix`. -/
theorem risPhaseMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    risPhaseMatrix θ = Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I) := by rfl

/-- Entrywise evaluation of `risPhaseMatrix`. -/
@[simp, grind =]
theorem risPhaseMatrix_apply {N : ℕ} (θ : Fin N → ℝ) (m n : Fin N) :
    risPhaseMatrix θ m n = if m = n then Complex.exp ((θ m : ℂ) * Complex.I) else 0 := by
  simp [risPhaseMatrix_def, Matrix.diagonal_apply]

/-- The diagonal RIS reflection matrix equals its transpose. -/
@[simp, grind =]
theorem risPhaseMatrix_transpose {N : ℕ} (θ : Fin N → ℝ) :
    (risPhaseMatrix θ)ᵀ = risPhaseMatrix θ := by simp [risPhaseMatrix_def]

/-- Left unitarity `Φᴴ Φ = I` of the lossless RIS reflection matrix. -/
@[simp, grind =]
theorem risPhaseMatrix_conjTranspose_mul_self {N : ℕ} (θ : Fin N → ℝ) :
    (risPhaseMatrix θ)ᴴ * risPhaseMatrix θ = 1 := by
  ext m n
  simp only [risPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs with h
  · rw [mul_comm, exp_mul_star_exp, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  · rfl

/-- Right unitarity `Φ Φᴴ = I` of the lossless RIS reflection matrix. -/
@[simp, grind =]
theorem risPhaseMatrix_mul_conjTranspose_self {N : ℕ} (θ : Fin N → ℝ) :
    risPhaseMatrix θ * (risPhaseMatrix θ)ᴴ = 1 := by
  ext m n
  simp only [risPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs with h
  · rw [exp_mul_star_exp, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  · rfl

/-- The lossless RIS reflection matrix belongs to the unitary group. -/
theorem risPhaseMatrix_mem_unitaryGroup {N : ℕ} (θ : Fin N → ℝ) :
    risPhaseMatrix θ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact risPhaseMatrix_mul_conjTranspose_self θ

/-- Aggregate direct-plus-RIS channel `hDir + hTxᴴ Φ hRx`. -/
noncomputable def aggregateChannel {N : ℕ} (hDir : ℂ) (hTx hRx : Fin N → ℂ)
    (θ : Fin N → ℝ) : ℂ :=
  hDir + star hTx ⬝ᵥ (risPhaseMatrix θ *ᵥ hRx)

/-- Definitional unfolding of `aggregateChannel`. -/
theorem aggregateChannel_def {N : ℕ} (hDir : ℂ) (hTx hRx : Fin N → ℂ) (θ : Fin N → ℝ) :
    aggregateChannel hDir hTx hRx θ = hDir + star hTx ⬝ᵥ (risPhaseMatrix θ *ᵥ hRx) := by rfl

/-- Sum expansion of the aggregate RIS channel across the `N` reflecting elements. -/
theorem aggregateChannel_eq_sum {N : ℕ} (hDir : ℂ) (hTx hRx : Fin N → ℂ) (θ : Fin N → ℝ) :
    aggregateChannel hDir hTx hRx θ =
      hDir + ∑ n : Fin N, star (hTx n) * Complex.exp ((θ n : ℂ) * Complex.I) * hRx n := by
  simp only [aggregateChannel, risPhaseMatrix_def, dotProduct, Matrix.mulVec_diagonal,
    Pi.star_apply, mul_assoc]

/-- Time-division duplexing reciprocity of the aggregate channel when direct and RIS-link channels
are reciprocal (`h_ba = h_ab`, `h_ra = star h_ar`, `h_rb = star h_br`). -/
theorem aggregateChannel_reciprocity {N : ℕ} {h_ab h_ba : ℂ}
    {h_ar h_br h_ra h_rb : Fin N → ℂ} (θ : Fin N → ℝ)
    (hdir : h_ba = h_ab) (hra : h_ra = star h_ar) (hrb : h_rb = star h_br) :
    aggregateChannel h_ba h_br h_ra θ = aggregateChannel h_ab h_ar h_rb θ := by
  rw [aggregateChannel_eq_sum, aggregateChannel_eq_sum, hdir, hra, hrb]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; simp only [Pi.star_apply]; ring

end SystemModel

/-! ### Pilot Transmission, Least-Squares Channel Estimation, and Conjugation Counterexample -/

section ChannelEstimation

/-- Received pilot vector `g • x + z` over `M` pilot symbol slots. -/
def pilotReceivedSignal {M : ℕ} (g : ℂ) (x z : Fin M → ℂ) : Fin M → ℂ := g • x + z

/-- Definitional unfolding of `pilotReceivedSignal`. -/
theorem pilotReceivedSignal_def {M : ℕ} (g : ℂ) (x z : Fin M → ℂ) :
    pilotReceivedSignal g x z = g • x + z := by rfl

/-- Entrywise evaluation of `pilotReceivedSignal`. -/
@[simp, grind =]
theorem pilotReceivedSignal_apply {M : ℕ} (g : ℂ) (x z : Fin M → ℂ) (m : Fin M) :
    pilotReceivedSignal g x z m = g * x m + z m := by rfl

/-- Effective estimation noise variance `2 * σ² / (Ts * P)` after pilot projection. -/
noncomputable def estNoiseVar (σSq Ts P : ℝ) : ℝ := 2 * σSq / (Ts * P)

/-- Definitional unfolding of `estNoiseVar`. -/
theorem estNoiseVar_def (σSq Ts P : ℝ) : estNoiseVar σSq Ts P = 2 * σSq / (Ts * P) := by rfl

/-- Nonnegativity of `estNoiseVar` under nonnegative noise variance and positive pilot duration and
power. -/
theorem estNoiseVar_nonneg {σSq Ts P : ℝ} (hσ : 0 ≤ σSq) (hTs : 0 < Ts) (hP : 0 < P) :
    0 ≤ estNoiseVar σSq Ts P := by rw [estNoiseVar_def]; positivity

/-- Positivity of `estNoiseVar` under strictly positive noise variance, pilot duration, and
power. -/
theorem estNoiseVar_pos {σSq Ts P : ℝ} (hσ : 0 < σSq) (hTs : 0 < Ts) (hP : 0 < P) :
    0 < estNoiseVar σSq Ts P := by rw [estNoiseVar_def]; positivity

/-- Unbiased complex least-squares channel estimator `xᴴ y / ‖x‖²`. -/
noncomputable def lsChannelEstimate {M : ℕ} (x y : Fin M → ℂ) : ℂ :=
  (star x ⬝ᵥ y) / ((∑ m, Complex.normSq (x m) : ℝ) : ℂ)

/-- Definitional unfolding of `lsChannelEstimate`. -/
theorem lsChannelEstimate_def {M : ℕ} (x y : Fin M → ℂ) :
    lsChannelEstimate x y = (star x ⬝ᵥ y) / ((∑ m, Complex.normSq (x m) : ℝ) : ℂ) := by rfl

/-- Raw estimator expression `yᴴ x / ‖x‖²` with conjugation applied to the received vector rather
than the pilot vector. -/
noncomputable def paperRawEstimate {M : ℕ} (x y : Fin M → ℂ) : ℂ :=
  (star y ⬝ᵥ x) / ((∑ m, Complex.normSq (x m) : ℝ) : ℂ)

/-- Definitional unfolding of `paperRawEstimate`. -/
theorem paperRawEstimate_def {M : ℕ} (x y : Fin M → ℂ) :
    paperRawEstimate x y = (star y ⬝ᵥ x) / ((∑ m, Complex.normSq (x m) : ℝ) : ℂ) := by rfl

private theorem star_dotProduct_self_eq_normSq {M : ℕ} (x : Fin M → ℂ) :
    star x ⬝ᵥ x = ((∑ m, Complex.normSq (x m) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_pow]

private theorem sum_normSq_pos_of_ne_zero {M : ℕ} {x : Fin M → ℂ} (hx : x ≠ 0) :
    0 < ∑ m, Complex.normSq (x m) := by
  have hex : ∃ m, x m ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨m, hm⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (x i))
    ⟨m, Finset.mem_univ m, Complex.normSq_pos.mpr hm⟩

/-- The unbiased least-squares estimator recovers `g` plus projected additive noise for every
nonzero pilot vector `x`. -/
theorem lsChannelEstimate_pilotReceivedSignal {M : ℕ} (g : ℂ) {x : Fin M → ℂ}
    (hx : x ≠ 0) (z : Fin M → ℂ) :
    lsChannelEstimate x (pilotReceivedSignal g x z) =
      g + (star x ⬝ᵥ z) / ((∑ m, Complex.normSq (x m) : ℝ) : ℂ) := by
  have hS : ((∑ m, Complex.normSq (x m) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sum_normSq_pos_of_ne_zero hx).ne'
  simp only [lsChannelEstimate, pilotReceivedSignal, dotProduct_add, dotProduct_smul,
    smul_eq_mul, star_dotProduct_self_eq_normSq, add_div]
  rw [mul_div_cancel_right₀ g hS]

/-- The raw estimator `yᴴ x / ‖x‖²` recovers the complex conjugate `star g` rather than `g`. -/
theorem paperRawEstimate_pilotReceivedSignal {M : ℕ} (g : ℂ) {x : Fin M → ℂ}
    (hx : x ≠ 0) (z : Fin M → ℂ) :
    paperRawEstimate x (pilotReceivedSignal g x z) =
      star g + (star z ⬝ᵥ x) / ((∑ m, Complex.normSq (x m) : ℝ) : ℂ) := by
  have hS : ((∑ m, Complex.normSq (x m) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sum_normSq_pos_of_ne_zero hx).ne'
  simp only [paperRawEstimate, pilotReceivedSignal, star_add, star_smul, add_dotProduct,
    smul_dotProduct, smul_eq_mul, star_dotProduct_self_eq_normSq, add_div]
  rw [mul_div_cancel_right₀ (star g) hS]

private theorem posSemidef_smul_one_complex {M : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ((σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.star_def, eq_comm]
    split_ifs <;> simp
  · have hsum : star v ⬝ᵥ (((σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ v) =
        ((σSq * ∑ m, Complex.normSq (v m) : ℝ) : ℂ) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        star_dotProduct_self_eq_normSq, Complex.ofReal_mul]
    rw [hsum, Complex.zero_le_real]
    exact mul_nonneg hσ (Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg (v m))

/-- For i.i.d. complex Gaussian receiver noise `z ~ CN(0, σ² I)` and pilot energy
`‖x‖² = (Ts / 2) * P`, the projected least-squares estimation noise `(xᴴ z) / ‖x‖²` is exactly
circularly symmetric complex Gaussian with mean `0` and variance `2 * σ² / (Ts * P)`. -/
theorem law_lsEstimationNoise {M : ℕ} (x : Fin M → ℂ) {σSq Ts P : ℝ}
    (hσ : 0 ≤ σSq) (hTs : 0 < Ts) (hP : 0 < P)
    (hx : ∑ m, Complex.normSq (x m) = Ts / 2 * P) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map
      (fun z ↦ (star x ⬝ᵥ z) / ((∑ m, Complex.normSq (x m) : ℝ) : ℂ)) =
      InformationTheory.complexGaussian1D 0 (estNoiseVar σSq Ts P) := by
  set S : ℝ := ∑ m, Complex.normSq (x m)
  have hS_pos : 0 < S := by rw [show S = Ts / 2 * P from hx]; positivity
  set L : Matrix Unit (Fin M) ℂ := Matrix.of fun _ m ↦ star (x m) / (S : ℂ)
  have hcomp : (fun z : Fin M → ℂ ↦ (star x ⬝ᵥ z) / (S : ℂ)) =
      (fun w : Unit → ℂ ↦ w ()) ∘ (fun z : Fin M → ℂ ↦ L *ᵥ z + 0) := by
    ext z; simp [L, Matrix.mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  have hmeas_aff : Measurable (fun z : Fin M → ℂ ↦ L *ᵥ z + 0) :=
    (Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun m _ ↦
      measurable_const.mul (measurable_pi_apply m)).add measurable_const
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin M → ℂ) (posSemidef_smul_one_complex (M := M) hσ) L 0
  rw [hcomp, ← Measure.map_map (measurable_pi_apply ()) hmeas_aff, hmap,
    InformationTheory.complexGaussian1D_def]
  refine congr_arg (Measure.map fun w : Unit → ℂ ↦ w ()) ?_
  congr 1
  · ext; simp
  · ext i j
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hS_star : star (S : ℂ) = (S : ℂ) := Complex.conj_ofReal S
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      L, smul_eq_mul, star_div₀, star_star, hS_star]
    have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
    have hsum : ∑ m : Fin M, (star (x m) / (S : ℂ)) * (x m / (S : ℂ)) = ((S : ℂ))⁻¹ := by
      have h1 : ∀ m : Fin M, (star (x m) / (S : ℂ)) * (x m / (S : ℂ)) =
          (star (x m) * x m) / ((S : ℂ) * (S : ℂ)) := fun _ ↦ by ring
      simp_rw [h1, ← Finset.sum_div]
      have hnorm : ∑ m : Fin M, star (x m) * x m = (S : ℂ) := by
        simpa [dotProduct, Pi.star_apply, S] using star_dotProduct_self_eq_normSq x
      rw [hnorm]; field_simp [hSc]
    rw [hsum, estNoiseVar_def, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1; rw [show S = Ts / 2 * P from hx]; field_simp [hTs.ne', hP.ne']

/-- Counterexample showing that `yᴴ x / ‖x‖²` fails to recover a non-real channel gain even in
the noiseless single-pilot case: for `M = 1`, `g = i`, `x = ![1]`, `z = 0`, the raw formula yields
`-i ≠ i`, whereas `lsChannelEstimate` recovers `i`. -/
theorem erratum1_lsEstimator_conjugation_counterexample :
    let g : ℂ := Complex.I
    let x : Fin 1 → ℂ := ![1]
    let z : Fin 1 → ℂ := 0
    paperRawEstimate x (pilotReceivedSignal g x z) = -Complex.I ∧
      paperRawEstimate x (pilotReceivedSignal g x z) ≠
        g + (star z ⬝ᵥ x) / ((∑ m, Complex.normSq (x m) : ℝ) : ℂ) ∧
      lsChannelEstimate x (pilotReceivedSignal g x z) = g := by
  intro g x z
  have hx : x ≠ 0 := fun h ↦ by simpa [x] using congr_fun h 0
  have hraw : paperRawEstimate x (pilotReceivedSignal g x z) = -Complex.I := by
    rw [paperRawEstimate_pilotReceivedSignal g hx z]; simp [g, z]
  refine ⟨hraw, ?_, by rw [lsChannelEstimate_pilotReceivedSignal g hx z]; simp [z]⟩
  rw [hraw]; simp only [g, z, star_zero, zero_dotProduct, zero_div, add_zero]
  intro hEq; have him := congr_arg Complex.im hEq; norm_num at him

end ChannelEstimation

/-! ### Spatial Pearson Correlation Coefficient -/

section ChannelCorrelation

/-- Squared zeroth-order Bessel spatial correlation coefficient between two receivers separated by
distance `d` at carrier wavelength `lam`. -/
noncomputable def pearsonCorr (d lam : ℝ) : ℝ :=
  (Real.besselJ 0 (2 * Real.pi * d / lam)) ^ 2

/-- Definitional unfolding of `pearsonCorr`. -/
theorem pearsonCorr_def (d lam : ℝ) :
    pearsonCorr d lam = (Real.besselJ 0 (2 * Real.pi * d / lam)) ^ 2 := by
  rfl

/-- The Pearson correlation coefficient is nonnegative. -/
theorem pearsonCorr_nonneg (d lam : ℝ) : 0 ≤ pearsonCorr d lam :=
  sq_nonneg _

/-- The Pearson correlation coefficient is bounded above by `1`. -/
theorem pearsonCorr_le_one (d lam : ℝ) : pearsonCorr d lam ≤ 1 := by
  rw [pearsonCorr_def]
  have hle : |Real.besselJ 0 (2 * Real.pi * d / lam)| ≤ 1 := by
    simpa using Real.abs_besselJ_natCast_le_one 0 (2 * Real.pi * d / lam)
  calc (Real.besselJ 0 (2 * Real.pi * d / lam)) ^ 2
      = |Real.besselJ 0 (2 * Real.pi * d / lam)| ^ 2 := (sq_abs _).symm
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = 1 := one_pow 2

/-- Zero antenna separation yields unit correlation `1`. -/
@[simp, grind =]
theorem pearsonCorr_zero (lam : ℝ) : pearsonCorr 0 lam = 1 := by
  simp [pearsonCorr_def]

/-- At separation distances corresponding to positive zeros of `J₀`, the Pearson correlation
vanishes identically. -/
theorem pearsonCorr_eq_zero_of_besselJZero {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ≠ 0) :
    pearsonCorr (Real.besselJZero k * lam / (2 * Real.pi)) lam = 0 := by
  rw [pearsonCorr_def]
  have harg : 2 * Real.pi * (Real.besselJZero k * lam / (2 * Real.pi)) / lam =
      Real.besselJZero k := by field_simp [hlam, Real.pi_ne_zero]
  rw [harg, Real.besselJ_besselJZero hk, zero_pow (by norm_num)]

end ChannelCorrelation

/-! ### Parametrized Channel Variances, Frobenius Norm, and RIS Phase Trace Factor -/

section ChannelVariances

/-- Alice–Bob aggregate channel variance `β_ab + β_ar * β_rb * risFactor`. -/
def rhoAB (βab βar βrb risFactor : ℝ) : ℝ := βab + βar * βrb * risFactor

/-- Definitional unfolding of `rhoAB`. -/
theorem rhoAB_def (βab βar βrb risFactor : ℝ) :
    rhoAB βab βar βrb risFactor = βab + βar * βrb * risFactor := by rfl

/-- Nonnegativity of `rhoAB` for nonnegative path-loss and RIS trace factors. -/
theorem rhoAB_nonneg {βab βar βrb risFactor : ℝ}
    (hβab : 0 ≤ βab) (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb) (hris : 0 ≤ risFactor) :
    0 ≤ rhoAB βab βar βrb risFactor := by rw [rhoAB_def]; positivity

/-- Alice–Eve aggregate channel variance `β_ae + β_ar * β_re * risFactor`. -/
def rhoAE (βae βar βre risFactor : ℝ) : ℝ := βae + βar * βre * risFactor

/-- Definitional unfolding of `rhoAE`. -/
theorem rhoAE_def (βae βar βre risFactor : ℝ) :
    rhoAE βae βar βre risFactor = βae + βar * βre * risFactor := by rfl

/-- Nonnegativity of `rhoAE` for nonnegative path-loss and RIS trace factors. -/
theorem rhoAE_nonneg {βae βar βre risFactor : ℝ}
    (hβae : 0 ≤ βae) (hβar : 0 ≤ βar) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) :
    0 ≤ rhoAE βae βar βre risFactor := by rw [rhoAE_def]; positivity

/-- Noisy Alice–Bob channel estimate variance `rhoAB + σBarSq`. -/
def rhoABTilde (βab βar βrb risFactor σBarSq : ℝ) : ℝ :=
  rhoAB βab βar βrb risFactor + σBarSq

/-- Definitional unfolding of `rhoABTilde`. -/
theorem rhoABTilde_def (βab βar βrb risFactor σBarSq : ℝ) :
    rhoABTilde βab βar βrb risFactor σBarSq = rhoAB βab βar βrb risFactor + σBarSq := by rfl

/-- Positivity of `rhoABTilde` under nonnegative channel parameters and positive estimation noise
variance. -/
theorem rhoABTilde_pos {βab βar βrb risFactor σBarSq : ℝ}
    (hβab : 0 ≤ βab) (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb) (hris : 0 ≤ risFactor)
    (hσ : 0 < σBarSq) :
    0 < rhoABTilde βab βar βrb risFactor σBarSq := by
  rw [rhoABTilde_def]; linarith [rhoAB_nonneg hβab hβar hβrb hris]

/-- Noisy Alice–Eve channel estimate variance `rhoAE + σBarSq`. -/
def rhoAETilde (βae βar βre risFactor σBarSq : ℝ) : ℝ :=
  rhoAE βae βar βre risFactor + σBarSq

/-- Definitional unfolding of `rhoAETilde`. -/
theorem rhoAETilde_def (βae βar βre risFactor σBarSq : ℝ) :
    rhoAETilde βae βar βre risFactor σBarSq = rhoAE βae βar βre risFactor + σBarSq := by rfl

/-- Positivity of `rhoAETilde` under nonnegative channel parameters and positive estimation noise
variance. -/
theorem rhoAETilde_pos {βae βar βre risFactor σBarSq : ℝ}
    (hβae : 0 ≤ βae) (hβar : 0 ≤ βar) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor)
    (hσ : 0 < σBarSq) :
    0 < rhoAETilde βae βar βre risFactor σBarSq := by
  rw [rhoAETilde_def]; linarith [rhoAE_nonneg hβae hβar hβre hris]

/-- Cross-covariance between the Alice–Bob and Alice–Eve aggregate channels. -/
noncomputable def rhoABAE (ρ βab βae βar βrb βre risFactor : ℝ) : ℝ :=
  ρ * (Real.sqrt (βab * βae) + βar * Real.sqrt (βrb * βre) * risFactor)

/-- Definitional unfolding of `rhoABAE`. -/
theorem rhoABAE_def (ρ βab βae βar βrb βre risFactor : ℝ) :
    rhoABAE ρ βab βae βar βrb βre risFactor =
      ρ * (Real.sqrt (βab * βae) + βar * Real.sqrt (βrb * βre) * risFactor) := by rfl

/-- Cauchy–Schwarz upper bound on the squared Alice–Bob / Alice–Eve cross-covariance. -/
theorem rhoABAE_sq_le (ρ : ℝ) {βab βae βar βrb βre risFactor : ℝ}
    (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) :
    (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 ≤
      ρ ^ 2 * rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor := by
  rw [rhoABAE_def, rhoAB_def, rhoAE_def, mul_pow, mul_assoc (ρ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ρ)
  have h1 : Real.sqrt (βab * βae) ^ 2 = βab * βae := Real.sq_sqrt (mul_nonneg hβab hβae)
  have h2 : Real.sqrt (βrb * βre) ^ 2 = βrb * βre := Real.sq_sqrt (mul_nonneg hβrb hβre)
  have h3 : Real.sqrt (βab * βre) ^ 2 = βab * βre := Real.sq_sqrt (mul_nonneg hβab hβre)
  have h4 : Real.sqrt (βrb * βae) ^ 2 = βrb * βae := Real.sq_sqrt (mul_nonneg hβrb hβae)
  have hprod : Real.sqrt (βab * βae) * Real.sqrt (βrb * βre) =
      Real.sqrt (βab * βre) * Real.sqrt (βrb * βae) := by
    rw [← Real.sqrt_mul (mul_nonneg hβab hβae), ← Real.sqrt_mul (mul_nonneg hβab hβre)]
    congr 1; ring
  have hcs : 0 ≤ βar * risFactor * (Real.sqrt (βab * βre) - Real.sqrt (βrb * βae)) ^ 2 := by
    positivity
  have halg : (βab + βar * βrb * risFactor) * (βae + βar * βre * risFactor) -
      (Real.sqrt (βab * βae) + βar * Real.sqrt (βrb * βre) * risFactor) ^ 2 =
      βar * risFactor * (Real.sqrt (βab * βre) - Real.sqrt (βrb * βae)) ^ 2 := by
    linear_combination -h1 - βar ^ 2 * risFactor ^ 2 * h2 - βar * risFactor * h3 -
      βar * risFactor * h4 - 2 * βar * risFactor * hprod
  linarith

/-- Entrywise squared Frobenius norm `∑ m, ∑ n, (R m n) ^ 2` of a real square matrix. -/
def frobeniusNormSq {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ m, ∑ n, (R m n) ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusNormSq R = ∑ m, ∑ n, (R m n) ^ 2 := by rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ frobeniusNormSq R :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Frobenius norm of the `N × N` identity matrix is `N`. -/
@[simp, grind =]
theorem frobeniusNormSq_one (N : ℕ) :
    frobeniusNormSq (1 : Matrix (Fin N) (Fin N) ℝ) = (N : ℝ) := by
  simp [frobeniusNormSq, Matrix.one_apply]

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- `frobeniusNormSq R` agrees with the squared Frobenius norm of `R.map Complex.ofReal`. -/
theorem frobeniusNormSq_eq_norm_sq {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusNormSq R = ‖R.map Complex.ofReal‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, frobeniusNormSq]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Complex.normSq_ofReal, sq]

end FrobeniusNorm

/-- Phase-dependent RIS trace factor `∑ m, ∑ n, (R m n) ^ 2 * cos (θ m - θ n)`. -/
noncomputable def risPhaseTraceFactor {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (θ : Fin N → ℝ) : ℝ :=
  ∑ m, ∑ n, (R m n) ^ 2 * Real.cos (θ m - θ n)

/-- Definitional unfolding of `risPhaseTraceFactor`. -/
theorem risPhaseTraceFactor_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (θ : Fin N → ℝ) :
    risPhaseTraceFactor R θ = ∑ m, ∑ n, (R m n) ^ 2 * Real.cos (θ m - θ n) := by rfl

/-- For a symmetric real matrix `R`, `risPhaseTraceFactor R θ` equals the complex matrix trace
`tr(R Φ R Φᴴ)` (whose imaginary part vanishes by symmetry). -/
theorem risPhaseTraceFactor_eq_trace {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsSymm) (θ : Fin N → ℝ) :
    ((risPhaseTraceFactor R θ : ℝ) : ℂ) =
      (R.map Complex.ofReal * risPhaseMatrix θ * R.map Complex.ofReal *
        (risPhaseMatrix θ)ᴴ).trace := by
  have htrace :
      (R.map Complex.ofReal * risPhaseMatrix θ * R.map Complex.ofReal *
          (risPhaseMatrix θ)ᴴ).trace =
        ∑ m : Fin N, ∑ n : Fin N,
          ((R m n ^ 2 : ℝ) : ℂ) * Complex.exp (((θ n - θ m : ℝ) : ℂ) * Complex.I) := by
    simp only [Matrix.trace, Matrix.diag, risPhaseMatrix_def, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.map_apply, Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsym : R n m = R m n := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hR m) n
    rw [hsym, ← exp_mul_star_exp (θ n) (θ m)]; push_cast; ring
  rw [htrace]
  have him : (∑ m : Fin N, ∑ n : Fin N,
      ((R m n ^ 2 : ℝ) : ℂ) * Complex.exp (((θ n - θ m : ℝ) : ℂ) * Complex.I)).im = 0 := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    set S : ℝ := ∑ m : Fin N, ∑ n : Fin N, R m n ^ 2 * Real.sin (θ n - θ m)
    have hneg : S = -S := by
      calc S = ∑ n : Fin N, ∑ m : Fin N, R m n ^ 2 * Real.sin (θ n - θ m) := Finset.sum_comm
        _ = ∑ n : Fin N, ∑ m : Fin N, -(R n m ^ 2 * Real.sin (θ m - θ n)) := by
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            have hsym : R m n = R n m := by
              simpa [Matrix.transpose_apply] using congr_fun (congr_fun hR n) m
            rw [hsym, ← neg_sub (θ m) (θ n), Real.sin_neg, mul_neg]
        _ = -S := by simp [S]
    linarith
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, risPhaseTraceFactor]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [← neg_sub (θ m) (θ n), Real.cos_neg]
  · rw [Complex.ofReal_im, him]

/-- For a symmetric real matrix `R`, `risPhaseTraceFactor R θ` equals the real part of
`tr(R Φ R Φᴴ)`. -/
theorem risPhaseTraceFactor_eq_trace_re {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsSymm) (θ : Fin N → ℝ) :
    risPhaseTraceFactor R θ =
      ((R.map Complex.ofReal * risPhaseMatrix θ * R.map Complex.ofReal *
        (risPhaseMatrix θ)ᴴ).trace).re := by
  rw [← risPhaseTraceFactor_eq_trace hR θ, Complex.ofReal_re]

/-- For any real matrix `R` and phase vector `θ`, the phase trace factor is bounded above by the
squared Frobenius norm `frobeniusNormSq R`. -/
theorem risPhaseTraceFactor_le_frobeniusNormSq {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) :
    risPhaseTraceFactor R θ ≤ frobeniusNormSq R :=
  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (sq_nonneg _)).trans_eq (mul_one _)

/-- Uniform phase shifts attain the Frobenius upper bound `risPhaseTraceFactor R = ‖R‖_F²`. -/
theorem risPhaseTraceFactor_const {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) :
    risPhaseTraceFactor R (fun _ ↦ c) = frobeniusNormSq R := by
  simp [risPhaseTraceFactor, frobeniusNormSq]

/-- Under i.i.d. Rayleigh fading (`R = I`), the phase trace factor equals `N` for every phase
vector `θ`. -/
@[simp, grind =]
theorem risPhaseTraceFactor_one {N : ℕ} (θ : Fin N → ℝ) :
    risPhaseTraceFactor (1 : Matrix (Fin N) (Fin N) ℝ) θ = (N : ℝ) := by
  simp [risPhaseTraceFactor, Matrix.one_apply]

end ChannelVariances

/-! ### Exact Cascaded Channel Moments and Covariance Counterexamples -/

section CascadedMoments

private theorem posSemidef_smul_map_ofReal {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) {β : ℝ} (hβ : 0 ≤ β) :
    ((β : ℂ) • R.map Complex.ofReal).PosSemidef := by
  have hsym := isSymm_of_posSemidef hR
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext m n
    have hmn : R n m = R m n := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym m) n
    simp [Matrix.conjTranspose_apply, hmn]
  · set a : Fin N → ℝ := fun n ↦ (v n).re
    set b : Fin N → ℝ := fun n ↦ (v n).im
    have hquad : star v ⬝ᵥ (R.map Complex.ofReal *ᵥ v) =
        ((a ⬝ᵥ (R *ᵥ a) + b ⬝ᵥ (R *ᵥ b) : ℝ) : ℂ) := by
      have him : (star v ⬝ᵥ (R.map Complex.ofReal *ᵥ v)).im = 0 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply,
          Complex.im_sum, Finset.mul_sum, Complex.mul_im, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        set S : ℝ := ∑ m : Fin N, ∑ n : Fin N,
          ((v m).re * (R m n * (v n).im) + -(v m).im * (R m n * (v n).re))
        have hneg : S = -S := by
          calc S = ∑ n : Fin N, ∑ m : Fin N,
                ((v m).re * (R m n * (v n).im) + -(v m).im * (R m n * (v n).re)) :=
                Finset.sum_comm
            _ = ∑ n : Fin N, ∑ m : Fin N,
                -((v n).re * (R n m * (v m).im) + -(v n).im * (R n m * (v m).re)) :=
                Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
                  have hmn : R m n = R n m := by
                    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym n) m
                  rw [hmn]; ring
            _ = -S := by simp only [S, Finset.sum_neg_distrib]
        linarith
      apply Complex.ext
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply,
          Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, a, b, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      · rw [him, Complex.ofReal_im]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad, ← Complex.ofReal_mul,
      Complex.zero_le_real]
    have ha : 0 ≤ a ⬝ᵥ (R *ᵥ a) := by simpa using hR.dotProduct_mulVec_nonneg a
    have hb : 0 ≤ b ⬝ᵥ (R *ᵥ b) := by simpa using hR.dotProduct_mulVec_nonneg b
    exact mul_nonneg hβ (add_nonneg ha hb)

private theorem integral_apply_properComplexGaussianMeasure_zero {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    ∫ z : Fin N → ℂ, z n ∂TauCeti.Probability.properComplexGaussianMeasure 0 C = 0 := by
  have hint : Integrable (fun z : Fin N → ℂ ↦ z)
      (TauCeti.Probability.properComplexGaussianMeasure 0 C) :=
    integrable_pi_iff.mpr fun i ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C i 1
        ENNReal.one_ne_top).integrable le_rfl
  simpa [TauCeti.Probability.integral_id_properComplexGaussianMeasure] using
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) n).integral_comp_comm hint

/-- The cascaded RIS channel `h_arᴴ Φ h_rb` has zero mean for independent centered proper complex
Gaussian links `h_ar ~ CN(0, β_ar R)` and `h_rb ~ CN(0, β_rb R)`. -/
theorem cascadedChannel_mean_zero {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (βar βrb : ℝ) (θ : Fin N → ℝ) :
    let μar := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((βar : ℂ) • R.map Complex.ofReal)
    let μrb := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((βrb : ℂ) • R.map Complex.ofReal)
    ∫ z : (Fin N → ℂ) × (Fin N → ℂ),
        star z.1 ⬝ᵥ (risPhaseMatrix θ *ᵥ z.2) ∂(μar.prod μrb) = 0 := by
  intro μar μrb
  have hsum : (fun z : (Fin N → ℂ) × (Fin N → ℂ) ↦ star z.1 ⬝ᵥ (risPhaseMatrix θ *ᵥ z.2)) =
      fun z ↦ ∑ n : Fin N, star (z.1 n) * (Complex.exp ((θ n : ℂ) * Complex.I) * z.2 n) := by
    ext z; simp [risPhaseMatrix_def, dotProduct, Matrix.mulVec_diagonal]
  rw [hsum, integral_finsetSum]
  · refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [MeasureTheory.integral_prod_mul (f := fun u : Fin N → ℂ ↦ star (u n))
      (g := fun v : Fin N → ℂ ↦ Complex.exp ((θ n : ℂ) * Complex.I) * v n),
      integral_const_mul, integral_apply_properComplexGaussianMeasure_zero, mul_zero, mul_zero]
  · intro n _
    have h1 : Integrable (fun u : Fin N → ℂ ↦ star (u n)) μar :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ n 1
          ENNReal.one_ne_top).integrable le_rfl)
    have h2 : Integrable (fun v : Fin N → ℂ ↦ Complex.exp ((θ n : ℂ) * Complex.I) * v n) μrb :=
      ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ n 1
        ENNReal.one_ne_top).integrable le_rfl).const_mul _
    exact h1.mul_prod h2

/-- Exact second moment of the cascaded RIS channel `h_arᴴ Φ h_rb` for a fixed phase-shift vector
`θ` and independent centered proper complex Gaussian links `h_ar ~ CN(0, β_ar R)` and
`h_rb ~ CN(0, β_rb R)` with `R` positive semidefinite. -/
theorem cascadedChannel_variance_fixedPhase {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) {βar βrb : ℝ} (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb) (θ : Fin N → ℝ) :
    let μar := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((βar : ℂ) • R.map Complex.ofReal)
    let μrb := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((βrb : ℂ) • R.map Complex.ofReal)
    ∫ z : (Fin N → ℂ) × (Fin N → ℂ),
        ‖star z.1 ⬝ᵥ (risPhaseMatrix θ *ᵥ z.2)‖ ^ 2 ∂(μar.prod μrb) =
      βar * βrb * risPhaseTraceFactor R θ := by
  intro μar μrb
  have hCar := posSemidef_smul_map_ofReal hR hβar
  have hCrb := posSemidef_smul_map_ofReal hR hβrb
  have hsym := isSymm_of_posSemidef hR
  let f : (Fin N → ℂ) × (Fin N → ℂ) → ℂ := fun z ↦ star z.1 ⬝ᵥ (risPhaseMatrix θ *ᵥ z.2)
  have hexpand : ∀ z, f z * star (f z) =
      ∑ m : Fin N, ∑ n : Fin N,
        Complex.exp (((θ m - θ n : ℝ) : ℂ) * Complex.I) *
          ((z.1 n * star (z.1 m)) * (z.2 m * star (z.2 n))) := fun z ↦ by
    have hf : f z = ∑ m : Fin N,
        star (z.1 m) * Complex.exp ((θ m : ℂ) * Complex.I) * z.2 m := by
      simp [f, risPhaseMatrix_def, dotProduct, Matrix.mulVec_diagonal, mul_assoc]
    rw [hf, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [star_mul, star_star, ← exp_mul_star_exp (θ m) (θ n)]; ring
  have hint_term : ∀ m n : Fin N,
      Integrable (fun z : (Fin N → ℂ) × (Fin N → ℂ) ↦
        Complex.exp (((θ m - θ n : ℝ) : ℂ) * Complex.I) *
          ((z.1 n * star (z.1 m)) * (z.2 m * star (z.2 n)))) (μar.prod μrb) := fun m n ↦ by
    have h1 : Integrable (fun u : Fin N → ℂ ↦ u n * star (u m)) μar := by
      have h := TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
        0 ((βar : ℂ) • R.map Complex.ofReal) n m
      simp only [Pi.zero_apply, sub_zero] at h; exact h
    have h2 : Integrable (fun v : Fin N → ℂ ↦ v m * star (v n)) μrb := by
      have h := TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
        0 ((βrb : ℂ) • R.map Complex.ofReal) m n
      simp only [Pi.zero_apply, sub_zero] at h; exact h
    exact (h1.mul_prod h2).const_mul _
  have hint_prod : Integrable (fun z ↦ f z * star (f z)) (μar.prod μrb) := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint_term m n
  have hnorm_eq : (fun z ↦ ‖f z‖ ^ 2) = fun z ↦ Complex.reCLM (f z * star (f z)) := by
    ext z
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  change ∫ z, ‖f z‖ ^ 2 ∂(μar.prod μrb) = βar * βrb * risPhaseTraceFactor R θ
  rw [hnorm_eq, Complex.reCLM.integral_comp_comm hint_prod]
  have hcomplex :
      ∫ z, f z * star (f z) ∂(μar.prod μrb) =
        ∑ m : Fin N, ∑ n : Fin N,
          ((βar * βrb * (R m n) ^ 2 : ℝ) : ℂ) *
            Complex.exp (((θ m - θ n : ℝ) : ℂ) * Complex.I) := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint_term m n]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum _ fun n _ ↦ hint_term m n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul,
      MeasureTheory.integral_prod_mul (f := fun u : Fin N → ℂ ↦ u n * star (u m))
        (g := fun v : Fin N → ℂ ↦ v m * star (v n))]
    have h1 : ∫ u : Fin N → ℂ, u n * star (u m) ∂μar = (βar : ℂ) * (R n m : ℂ) := by
      have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
        0 hCar n m
      simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h
      exact h
    have h2 : ∫ v : Fin N → ℂ, v m * star (v n) ∂μrb = (βrb : ℂ) * (R m n : ℂ) := by
      have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
        0 hCrb m n
      simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h
      exact h
    have hmn : R n m = R m n := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym m) n
    rw [h1, h2, hmn]; push_cast; ring
  rw [hcomplex]
  simp only [Complex.reCLM_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
    risPhaseTraceFactor, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

/-- For every positive semidefinite correlation matrix `R` and phase vector `θ`, the phase trace
factor is nonnegative. -/
theorem risPhaseTraceFactor_nonneg {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) (θ : Fin N → ℝ) :
    0 ≤ risPhaseTraceFactor R θ := by
  have h := cascadedChannel_variance_fixedPhase hR zero_le_one zero_le_one θ
  have hnn : 0 ≤ ∫ z : (Fin N → ℂ) × (Fin N → ℂ),
      ‖star z.1 ⬝ᵥ (risPhaseMatrix θ *ᵥ z.2)‖ ^ 2 ∂
        ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
            ((1 : ℂ) • R.map Complex.ofReal)).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
            ((1 : ℂ) • R.map Complex.ofReal))) := integral_nonneg fun _ ↦ sq_nonneg _
  simpa using h.symm.trans_ge hnn

/-- Averaging `risPhaseTraceFactor R θ` over i.i.d. uniform phase shifts on `(0, 2π]` cancels all
off-diagonal correlation terms and leaves the diagonal sum `∑ m, (R m m) ^ 2`. -/
theorem integral_risPhaseTraceFactor_uniformPhase {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    let μθ : Measure (Fin N → ℝ) :=
      Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
    ∫ θ, risPhaseTraceFactor R θ ∂μθ = ∑ m : Fin N, (R m m) ^ 2 := by
  intro μθ
  have hprob1 : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  have hprob : IsProbabilityMeasure μθ := inferInstance
  have hint_cos : ∀ m n : Fin N,
      Integrable (fun θ : Fin N → ℝ ↦ (R m n) ^ 2 * Real.cos (θ m - θ n)) μθ := fun m n ↦
    Integrable.of_bound
      ((Real.continuous_cos.comp
        ((continuous_apply m).sub (continuous_apply n))).const_mul _).aestronglyMeasurable
      ((R m n) ^ 2) (.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _)).trans_eq
          (mul_one _))
  simp only [risPhaseTraceFactor]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint_cos m n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun n _ ↦ hint_cos m n]
  have hoff : ∀ n ∈ Finset.univ, n ≠ m →
      ∫ θ, (R m n) ^ 2 * Real.cos (θ m - θ n) ∂μθ = 0 := fun n _ hnm ↦ by
    rw [integral_const_mul]
    have hmn_ind : IndepFun (fun θ : Fin N → ℝ ↦ θ m) (fun θ : Fin N → ℝ ↦ θ n) μθ :=
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hnm.symm
    have hcos_ind : IndepFun (fun θ : Fin N → ℝ ↦ Real.cos (θ m))
        (fun θ : Fin N → ℝ ↦ Real.cos (θ n)) μθ :=
      hmn_ind.comp Real.continuous_cos.measurable Real.continuous_cos.measurable
    have hsin_ind : IndepFun (fun θ : Fin N → ℝ ↦ Real.sin (θ m))
        (fun θ : Fin N → ℝ ↦ Real.sin (θ n)) μθ :=
      hmn_ind.comp Real.continuous_sin.measurable Real.continuous_sin.measurable
    have hcos_int : Integrable (fun θ : Fin N → ℝ ↦ Real.cos (θ m) * Real.cos (θ n)) μθ :=
      Integrable.of_bound ((Real.continuous_cos.comp (continuous_apply m)).mul
        (Real.continuous_cos.comp (continuous_apply n))).aestronglyMeasurable 1
        (.of_forall fun θ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1))
    have hsin_int : Integrable (fun θ : Fin N → ℝ ↦ Real.sin (θ m) * Real.sin (θ n)) μθ :=
      Integrable.of_bound ((Real.continuous_sin.comp (continuous_apply m)).mul
        (Real.continuous_sin.comp (continuous_apply n))).aestronglyMeasurable 1
        (.of_forall fun θ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1))
    have hsub : (fun θ : Fin N → ℝ ↦ Real.cos (θ m - θ n)) =
        fun θ ↦ Real.cos (θ m) * Real.cos (θ n) + Real.sin (θ m) * Real.sin (θ n) :=
      funext fun θ ↦ Real.cos_sub (θ m) (θ n)
    rw [hsub, integral_add hcos_int hsin_int,
      hcos_ind.integral_fun_mul_eq_mul_integral
        (Real.continuous_cos.comp (continuous_apply m)).aestronglyMeasurable
        (Real.continuous_cos.comp (continuous_apply n)).aestronglyMeasurable,
      hsin_ind.integral_fun_mul_eq_mul_integral
        (Real.continuous_sin.comp (continuous_apply m)).aestronglyMeasurable
        (Real.continuous_sin.comp (continuous_apply n)).aestronglyMeasurable]
    have hmp := measurePreserving_eval
      (fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) m
    have hcos0 : ∫ θ : Fin N → ℝ, Real.cos (θ m) ∂μθ = 0 := by
      rw [← integral_map hmp.measurable.aemeasurable (by fun_prop), hmp.map_eq,
        TauCeti.Probability.integral_uniformMeasure (by positivity), integral_cos]; simp
    have hsin0 : ∫ θ : Fin N → ℝ, Real.sin (θ m) ∂μθ = 0 := by
      rw [← integral_map hmp.measurable.aemeasurable (by fun_prop), hmp.map_eq,
        TauCeti.Probability.integral_uniformMeasure (by positivity), integral_sin]; simp
    rw [hcos0, hsin0, zero_mul, zero_mul, add_zero, mul_zero]
  rw [Finset.sum_eq_single m hoff (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  simp only [sub_self, Real.cos_zero, mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Expected cascaded RIS channel power over i.i.d. uniform phase shifts equals
`β_ar * β_rb * ∑ m, (R m m) ^ 2` (which equals `β_ar * β_rb * N` when `R` has unit diagonal). -/
theorem cascadedChannel_variance_randomPhase {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) {βar βrb : ℝ} (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb) :
    let μar := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((βar : ℂ) • R.map Complex.ofReal)
    let μrb := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((βrb : ℂ) • R.map Complex.ofReal)
    let μθ : Measure (Fin N → ℝ) :=
      Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
    ∫ θ, (∫ z : (Fin N → ℂ) × (Fin N → ℂ),
        ‖star z.1 ⬝ᵥ (risPhaseMatrix θ *ᵥ z.2)‖ ^ 2 ∂(μar.prod μrb)) ∂μθ =
      βar * βrb * ∑ m : Fin N, (R m m) ^ 2 := by
  intro μar μrb μθ
  have hfix : ∀ θ, ∫ z : (Fin N → ℂ) × (Fin N → ℂ),
      ‖star z.1 ⬝ᵥ (risPhaseMatrix θ *ᵥ z.2)‖ ^ 2 ∂(μar.prod μrb) =
      βar * βrb * risPhaseTraceFactor R θ :=
    fun θ ↦ cascadedChannel_variance_fixedPhase hR hβar hβrb θ
  simp_rw [hfix, integral_const_mul]
  rw [integral_risPhaseTraceFactor_uniformPhase R]

private theorem integral_mul_star_complexGaussian1D {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, z * star z ∂InformationTheory.complexGaussian1D 0 v = (v : ℂ) := by
  have h1 : (fun z : ℂ ↦ z * star z) = fun z ↦ Complex.ofRealCLM (‖z‖ ^ 2) := funext fun z ↦ by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, Complex.ofRealCLM.integral_comp_comm
    (InformationTheory.integrable_norm_sq_complexGaussian1D 0 v),
    InformationTheory.integral_norm_sq_complexGaussian1D hv]; rfl

private theorem integral_star_complexGaussian1D_zero (v : ℝ) :
    ∫ z : ℂ, star z ∂InformationTheory.complexGaussian1D 0 v = 0 := by
  have h := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    ((InformationTheory.memLp_id_complexGaussian1D 0 v 1 ENNReal.one_ne_top).integrable le_rfl)
  simpa [InformationTheory.integral_id_complexGaussian1D] using h

/-- Counterexample showing that for genuine independent proper complex Gaussians
`G_ab ~ CN(0, ρ_ab)` and estimation noises `Z_ab, Z_ba ~ CN(0, σ̄²)` with `σ̄² > 0`, the cross-
covariance `E[(G_ab + Z_ab) * conj (G_ab + Z_ba)]` equals `ρ_ab`, not `ρ_ab + σ̄²`, while both
marginal variances equal `ρ_ab + σ̄²`. -/
theorem erratum2a_crossCov_estimate_counterexample {ρab σBarSq : ℝ}
    (hρ : 0 ≤ ρab) (hσ : 0 < σBarSq) :
    let μ := (InformationTheory.complexGaussian1D 0 ρab).prod
      ((InformationTheory.complexGaussian1D 0 σBarSq).prod
        (InformationTheory.complexGaussian1D 0 σBarSq))
    (∫ p : ℂ × ℂ × ℂ, (p.1 + p.2.1) * star (p.1 + p.2.2) ∂μ = (ρab : ℂ)) ∧
      (∫ p : ℂ × ℂ × ℂ, (p.1 + p.2.1) * star (p.1 + p.2.2) ∂μ ≠ ((ρab + σBarSq : ℝ) : ℂ)) ∧
      (∫ p : ℂ × ℂ × ℂ, (p.1 + p.2.1) * star (p.1 + p.2.1) ∂μ = ((ρab + σBarSq : ℝ) : ℂ)) := by
  intro μ
  set νg := InformationTheory.complexGaussian1D 0 ρab
  set νz := InformationTheory.complexGaussian1D 0 σBarSq
  have hμ : μ = νg.prod (νz.prod νz) := rfl
  have hint_g1 : Integrable (fun z : ℂ ↦ z) νg :=
    (InformationTheory.memLp_id_complexGaussian1D 0 ρab 1 ENNReal.one_ne_top).integrable le_rfl
  have hint_z1 : Integrable (fun z : ℂ ↦ z) νz :=
    (InformationTheory.memLp_id_complexGaussian1D 0 σBarSq 1 ENNReal.one_ne_top).integrable le_rfl
  have hint_g1c : Integrable (fun z : ℂ ↦ star z) νg :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_g1
  have hint_z1c : Integrable (fun z : ℂ ↦ star z) νz :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_z1
  have hint_sq : ∀ {v : ℝ}, Integrable (fun z : ℂ ↦ z * star z)
      (InformationTheory.complexGaussian1D 0 v) := fun {v} ↦
    (Complex.ofRealCLM.integrable_comp
      (InformationTheory.integrable_norm_sq_complexGaussian1D 0 v)).congr
      (.of_forall fun z ↦ by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq])
  have h1 : Integrable (fun p : ℂ × ℂ × ℂ ↦ p.1 * star p.1) μ :=
    hint_sq.comp_fst (ν := νz.prod νz)
  have h3 : Integrable (fun p : ℂ × ℂ × ℂ ↦ p.2.1 * star p.1) μ :=
    (hint_g1c.mul_prod (hint_z1.comp_fst (ν := νz))).congr (.of_forall fun _ ↦ mul_comm _ _)
  have i1 : ∫ p : ℂ × ℂ × ℂ, p.1 * star p.1 ∂μ = (ρab : ℂ) := by
    rw [hμ, show (fun p : ℂ × ℂ × ℂ ↦ p.1 * star p.1) = fun p ↦ (p.1 * star p.1) * (1 : ℂ) from
      funext fun _ ↦ (mul_one _).symm,
      MeasureTheory.integral_prod_mul (f := fun z : ℂ ↦ z * star z) (g := fun _ : ℂ × ℂ ↦ (1 : ℂ)),
      integral_mul_star_complexGaussian1D hρ, integral_const, probReal_univ, one_smul, mul_one]
  have i3 : ∫ p : ℂ × ℂ × ℂ, p.2.1 * star p.1 ∂μ = 0 := by
    rw [hμ, show (fun p : ℂ × ℂ × ℂ ↦ p.2.1 * star p.1) = fun p ↦ star p.1 * p.2.1 from
      funext fun _ ↦ mul_comm _ _,
      MeasureTheory.integral_prod_mul (f := fun z : ℂ ↦ star z) (g := fun q : ℂ × ℂ ↦ q.1),
      integral_star_complexGaussian1D_zero ρab, zero_mul]
  have hstep : ∀ (g : ℂ × ℂ → ℂ),
      Integrable (fun q ↦ star (g q)) (νz.prod νz) →
      Integrable (fun q ↦ q.1 * star (g q)) (νz.prod νz) →
      ∫ p : ℂ × ℂ × ℂ, (p.1 + p.2.1) * star (p.1 + g p.2) ∂μ =
        (ρab : ℂ) + ∫ q : ℂ × ℂ, q.1 * star (g q) ∂(νz.prod νz) := fun g hgc hqg ↦ by
    have h2 : Integrable (fun p : ℂ × ℂ × ℂ ↦ p.1 * star (g p.2)) μ := hint_g1.mul_prod hgc
    have h4 : Integrable (fun p : ℂ × ℂ × ℂ ↦ p.2.1 * star (g p.2)) μ := hqg.comp_snd (μ := νg)
    have h12 : Integrable (fun p : ℂ × ℂ × ℂ ↦ p.1 * star p.1 + p.1 * star (g p.2)) μ := h1.add h2
    have h34 : Integrable (fun p : ℂ × ℂ × ℂ ↦ p.2.1 * star p.1 + p.2.1 * star (g p.2)) μ :=
      h3.add h4
    have hexp : (fun p : ℂ × ℂ × ℂ ↦ (p.1 + p.2.1) * star (p.1 + g p.2)) =
        fun p ↦ (p.1 * star p.1 + p.1 * star (g p.2)) +
          (p.2.1 * star p.1 + p.2.1 * star (g p.2)) := funext fun _ ↦ by simp only [star_add]; ring
    rw [hexp, integral_add h12 h34, integral_add h1 h2, integral_add h3 h4, i1, i3, zero_add]
    have i2 : ∫ p : ℂ × ℂ × ℂ, p.1 * star (g p.2) ∂μ = 0 := by
      rw [hμ, MeasureTheory.integral_prod_mul (f := fun z : ℂ ↦ z)
          (g := fun q : ℂ × ℂ ↦ star (g q)),
        InformationTheory.integral_id_complexGaussian1D, zero_mul]
    have i4 : ∫ p : ℂ × ℂ × ℂ, p.2.1 * star (g p.2) ∂μ =
        ∫ q : ℂ × ℂ, q.1 * star (g q) ∂(νz.prod νz) := by
      rw [hμ, show (fun p : ℂ × ℂ × ℂ ↦ p.2.1 * star (g p.2)) =
          fun p ↦ (1 : ℂ) * (p.2.1 * star (g p.2)) from funext fun _ ↦ (one_mul _).symm,
        MeasureTheory.integral_prod_mul (f := fun _ : ℂ ↦ (1 : ℂ))
          (g := fun q : ℂ × ℂ ↦ q.1 * star (g q)),
        integral_const, probReal_univ, one_smul, one_mul]
    rw [i2, i4, add_zero]
  have hcross : ∫ p : ℂ × ℂ × ℂ, (p.1 + p.2.1) * star (p.1 + p.2.2) ∂μ = (ρab : ℂ) := by
    rw [hstep Prod.snd (hint_z1c.comp_snd (μ := νz)) (hint_z1.mul_prod hint_z1c),
      MeasureTheory.integral_prod_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ star z),
      InformationTheory.integral_id_complexGaussian1D, zero_mul, add_zero]
  have hdiag :
      ∫ p : ℂ × ℂ × ℂ, (p.1 + p.2.1) * star (p.1 + p.2.1) ∂μ = ((ρab + σBarSq : ℝ) : ℂ) := by
    rw [hstep Prod.fst (hint_z1c.comp_fst (ν := νz)) (hint_sq.comp_fst (ν := νz)),
      Complex.ofReal_add]
    congr 1
    rw [show (fun q : ℂ × ℂ ↦ q.1 * star q.1) = fun q ↦ (q.1 * star q.1) * (1 : ℂ) from
        funext fun _ ↦ (mul_one _).symm,
      MeasureTheory.integral_prod_mul (f := fun z : ℂ ↦ z * star z) (g := fun _ : ℂ ↦ (1 : ℂ)),
      integral_mul_star_complexGaussian1D hσ.le, integral_const, probReal_univ, one_smul, mul_one]
  refine ⟨hcross, ?_, hdiag⟩
  rw [hcross]; intro hEq; linarith [Complex.ofReal_injective hEq]

/-- Counterexample showing that for a correlated two-element RIS spaced by `λ / 4`, the isotropic
correlation matrix `R` is positive semidefinite with `R 0 1 = 2 / π` and
`‖R‖_F² = 2 + 8 / π² > 2`, so both the random-phase variance and the fixed-phase variance at
`θ = ![0, π]` are strictly smaller than `β_ab + β_ar * β_rb * ‖R‖_F²`. -/
theorem erratum2b_cascadedVariance_counterexample {lam βab βar βrb : ℝ}
    (hlam : 0 < lam) (hβar : 0 < βar) (hβrb : 0 < βrb) :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![0, EuclideanSpace.single (0 : Fin 3) (lam / 4)]
    let R : Matrix (Fin 2) (Fin 2) ℝ := risCorrelationMatrix lam u
    let θ : Fin 2 → ℝ := ![0, Real.pi]
    let μθ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
    R.PosSemidef ∧
      R 0 1 = 2 / Real.pi ∧
      frobeniusNormSq R = 2 + 8 / Real.pi ^ 2 ∧
      βab + βar * βrb * (∫ ϕ, risPhaseTraceFactor R ϕ ∂μθ) <
        βab + βar * βrb * frobeniusNormSq R ∧
      βab + βar * βrb * risPhaseTraceFactor R θ <
        βab + βar * βrb * frobeniusNormSq R := by
  intro u R θ μθ
  have hdist : ‖u 1 - u 0‖ = lam / 4 := by
    simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (div_pos hlam (by norm_num))]
  have h01 : R 0 1 = 2 / Real.pi := by
    rw [show R 0 1 = Real.sinc (2 * Real.pi / lam * ‖u 1 - u 0‖) from rfl, hdist]
    have harg : 2 * Real.pi / lam * (lam / 4) = Real.pi / 2 := by
      field_simp [hlam.ne']; norm_num
    rw [harg, Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]
  have h10 : R 1 0 = 2 / Real.pi := by
    have heq : R 1 0 = R 0 1 := by simp [R, risCorrelationMatrix_apply, norm_sub_rev]
    rw [heq, h01]
  have h00 : R 0 0 = 1 := risCorrelationMatrix_diag lam u 0
  have h11 : R 1 1 = 1 := risCorrelationMatrix_diag lam u 1
  have hR_psd : R.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_isSymm (risCorrelationMatrix_isSymm lam u)) fun v ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
    have hcoeff : 0 < 1 - 4 / Real.pi ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.pi_gt_three]
    have hid : v 0 * (1 * v 0 + 2 / Real.pi * v 1) + v 1 * (2 / Real.pi * v 0 + 1 * v 1) =
        (v 0 + 2 / Real.pi * v 1) ^ 2 + (1 - 4 / Real.pi ^ 2) * v 1 ^ 2 := by ring
    rw [hid]
    positivity
  have hfrob : frobeniusNormSq R = 2 + 8 / Real.pi ^ 2 := by
    simp only [frobeniusNormSq, Fin.sum_univ_two, h00, h01, h10, h11]; ring
  have hrand : ∫ ϕ, risPhaseTraceFactor R ϕ ∂μθ = 2 := by
    rw [integral_risPhaseTraceFactor_uniformPhase R, Fin.sum_univ_two, h00, h11]; norm_num
  have hfix : risPhaseTraceFactor R θ = 2 - 8 / Real.pi ^ 2 := by
    simp only [risPhaseTraceFactor, Fin.sum_univ_two, h00, h01, h10, h11, θ,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Real.cos_zero,
      zero_sub, Real.cos_neg, sub_zero, Real.cos_pi]; ring
  have hgap : (0 : ℝ) < 8 / Real.pi ^ 2 := by positivity
  refine ⟨hR_psd, h01, hfrob, ?_, ?_⟩
  · rw [hrand, hfrob]; nlinarith [mul_pos hβar hβrb]
  · rw [hfix, hfrob]; nlinarith [mul_pos hβar hβrb]

end CascadedMoments

/-! ### Complex Characteristic Function and Asymptotic Gaussianity (Complex CLT) -/

section ComplexCLT

/-- Characteristic function of the centered scalar proper complex Gaussian law
`InformationTheory.complexGaussian1D 0 v` (`0 ≤ v`). -/
theorem charFun_complexGaussian1D {v : ℝ} (hv : 0 ≤ v) (t : ℂ) :
    charFun (InformationTheory.complexGaussian1D 0 v) t =
      Complex.exp (-((‖t‖ ^ 2 * v / 4 : ℝ) : ℂ)) := by
  have hC : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext; simp) fun w ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_unique, Pi.star_apply]
    have hrew : star (w ()) * ((v : ℂ) * w ()) = ((v * ‖w ()‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]; ring
    rw [hrew, Complex.zero_le_real]; positivity
  have h1 : charFun (InformationTheory.complexGaussian1D 0 v) t =
      charFun ((InformationTheory.complexGaussian1D 0 v).map (fun z : ℂ ↦ ⟪z, t⟫_ℝ)) 1 := by
    simpa [Measure.map_id] using MeasureTheory.charFun_map_eq_charFun_map_inner_one
      (μ := InformationTheory.complexGaussian1D 0 v) (Y := id) aemeasurable_id t
  have hm : Measurable (fun z : ℂ ↦ ⟪z, t⟫_ℝ) := by fun_prop
  rw [h1, InformationTheory.complexGaussian1D_def,
    Measure.map_map hm (measurable_pi_apply ())]
  have hinner : ((fun z : ℂ ↦ ⟪z, t⟫_ℝ) ∘ fun x : Unit → ℂ ↦ x ()) =
      fun z : Unit → ℂ ↦ (star (fun _ : Unit ↦ t) ⬝ᵥ z).re := funext fun z ↦ by
    simp only [Function.comp_apply, Complex.inner, dotProduct, Fintype.sum_unique,
      Pi.star_apply, Complex.star_def, PUnit.default_eq_unit, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hinner,
    show (fun _ : Unit ↦ (0 : ℂ)) = 0 from rfl,
    TauCeti.Probability.charFun_map_re_dotProduct_properComplexGaussianMeasure
      0 (fun _ : Unit ↦ t) hC 1]
  congr 1
  have hquad : (star (fun _ : Unit ↦ t) ⬝ᵥ
      (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) *ᵥ (fun _ : Unit ↦ t)).re = ‖t‖ ^ 2 * v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_unique, Pi.star_apply]
    have hrew : star t * ((v : ℂ) * t) = ((‖t‖ ^ 2 * v : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]; ring
    rw [hrew, Complex.ofReal_re]
  simp only [dotProduct_zero, Complex.zero_re, hquad]
  push_cast; ring

private noncomputable def cascadedTermLaw (βar βrb : ℝ) : Measure ℂ :=
  ((InformationTheory.complexGaussian1D 0 βar).prod
    (InformationTheory.complexGaussian1D 0 βrb)).map (fun p : ℂ × ℂ ↦ star p.1 * p.2)

private theorem cascadedTermLaw_rotation {βar βrb : ℝ} (hβrb : 0 ≤ βrb)
    {a : ℂ} (ha : ‖a‖ = 1) :
    (cascadedTermLaw βar βrb).map (a * ·) = cascadedTermLaw βar βrb := by
  unfold cascadedTermLaw
  have hmul : Measurable fun p : ℂ × ℂ ↦ star p.1 * p.2 := by fun_prop
  have hrot : Measurable fun z : ℂ ↦ a * z := by fun_prop
  rw [Measure.map_map hrot hmul]
  have hcomp : ((fun z : ℂ ↦ a * z) ∘ fun p : ℂ × ℂ ↦ star p.1 * p.2) =
      (fun p : ℂ × ℂ ↦ star p.1 * p.2) ∘ Prod.map id (a * ·) := by
    ext ⟨x, y⟩; simp only [Function.comp_apply, Prod.map_apply, id_eq]; ring
  rw [hcomp, ← Measure.map_map hmul (measurable_id.prodMap hrot),
    ← Measure.map_prod_map _ _ measurable_id hrot, Measure.map_id,
    InformationTheory.map_const_mul_complexGaussian1D a 0 hβrb, mul_zero, ha, one_pow, mul_one]

private theorem integrable_norm_sq_cascadedTermLaw {βar βrb : ℝ} :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (cascadedTermLaw βar βrb) := by
  unfold cascadedTermLaw
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun p : ℂ × ℂ ↦ ‖star p.1 * p.2‖ ^ 2) _
  have hrew : (fun p : ℂ × ℂ ↦ ‖star p.1 * p.2‖ ^ 2) = fun p ↦ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 :=
    funext fun _ ↦ by simp [mul_pow]
  rw [hrew]
  exact (InformationTheory.integrable_norm_sq_complexGaussian1D 0 βar).mul_prod
    (InformationTheory.integrable_norm_sq_complexGaussian1D 0 βrb)

private theorem integral_norm_sq_cascadedTermLaw {βar βrb : ℝ}
    (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂cascadedTermLaw βar βrb = βar * βrb := by
  unfold cascadedTermLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun p : ℂ × ℂ ↦ ‖star p.1 * p.2‖ ^ 2) = fun p ↦ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 :=
    funext fun _ ↦ by simp [mul_pow]
  rw [hrew, MeasureTheory.integral_prod_mul (f := fun x : ℂ ↦ ‖x‖ ^ 2)
    (g := fun y : ℂ ↦ ‖y‖ ^ 2),
    InformationTheory.integral_norm_sq_complexGaussian1D hβar,
    InformationTheory.integral_norm_sq_complexGaussian1D hβrb]

private theorem memLp_inner_cascadedTermLaw {βar βrb : ℝ} (t : ℂ) :
    MemLp (fun z : ℂ ↦ ⟪z, t⟫_ℝ) 2 (cascadedTermLaw βar βrb) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrable_norm_sq_cascadedTermLaw.const_mul (‖t‖ ^ 2)).mono' (by fun_prop)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ⟪z, t⟫_ℝ ^ 2 = |⟪z, t⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖z‖ * ‖t‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z t) 2
    _ = ‖t‖ ^ 2 * ‖z‖ ^ 2 := by ring

private theorem integral_inner_cascadedTermLaw {βar βrb : ℝ} (hβrb : 0 ≤ βrb) (t : ℂ) :
    ∫ z : ℂ, ⟪z, t⟫_ℝ ∂cascadedTermLaw βar βrb = 0 := by
  have hrot := cascadedTermLaw_rotation (βar := βar) hβrb (a := (-1 : ℂ)) (by simp)
  have heq : ∫ z : ℂ, ⟪z, t⟫_ℝ ∂cascadedTermLaw βar βrb =
      - ∫ z : ℂ, ⟪z, t⟫_ℝ ∂cascadedTermLaw βar βrb := by
    calc ∫ z : ℂ, ⟪z, t⟫_ℝ ∂cascadedTermLaw βar βrb
        = ∫ z : ℂ, ⟪z, t⟫_ℝ ∂((cascadedTermLaw βar βrb).map ((-1 : ℂ) * ·)) := by rw [hrot]
      _ = ∫ z : ℂ, ⟪(-1 : ℂ) * z, t⟫_ℝ ∂cascadedTermLaw βar βrb :=
          integral_map (by fun_prop) (by fun_prop)
      _ = ∫ z : ℂ, -⟪z, t⟫_ℝ ∂cascadedTermLaw βar βrb :=
          integral_congr_ae (.of_forall fun _ ↦ by simp [inner_neg_left])
      _ = - ∫ z : ℂ, ⟪z, t⟫_ℝ ∂cascadedTermLaw βar βrb := integral_neg _
  linarith

private theorem integral_sq_inner_cascadedTermLaw {βar βrb : ℝ}
    (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb) (t : ℂ) :
    ∫ z : ℂ, ⟪z, t⟫_ℝ ^ 2 ∂cascadedTermLaw βar βrb = ‖t‖ ^ 2 * (βar * βrb) / 2 := by
  have hrot := cascadedTermLaw_rotation (βar := βar) hβrb (a := Complex.I) Complex.norm_I
  have hint1 : Integrable (fun z : ℂ ↦ ⟪z, t⟫_ℝ ^ 2) (cascadedTermLaw βar βrb) :=
    (memLp_inner_cascadedTermLaw t).integrable_sq
  have hint2 : Integrable (fun z : ℂ ↦ ⟪Complex.I * z, t⟫_ℝ ^ 2) (cascadedTermLaw βar βrb) :=
    (integrable_map_measure (f := fun z : ℂ ↦ Complex.I * z) (g := fun z : ℂ ↦ ⟪z, t⟫_ℝ ^ 2)
      (by fun_prop) (by fun_prop)).mp (by rwa [hrot])
  have hrot_eq : ∫ z : ℂ, ⟪Complex.I * z, t⟫_ℝ ^ 2 ∂cascadedTermLaw βar βrb =
      ∫ z : ℂ, ⟪z, t⟫_ℝ ^ 2 ∂cascadedTermLaw βar βrb := by
    rw [← integral_map (φ := fun z : ℂ ↦ Complex.I * z) (f := fun z : ℂ ↦ ⟪z, t⟫_ℝ ^ 2)
      (by fun_prop) (by fun_prop), hrot]
  have hpyth : ∀ z : ℂ, ⟪z, t⟫_ℝ ^ 2 + ⟪Complex.I * z, t⟫_ℝ ^ 2 = ‖t‖ ^ 2 * ‖z‖ ^ 2 := fun z ↦ by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring
  have hsum : ∫ z : ℂ, (⟪z, t⟫_ℝ ^ 2 + ⟪Complex.I * z, t⟫_ℝ ^ 2) ∂cascadedTermLaw βar βrb =
      ‖t‖ ^ 2 * (βar * βrb) := by
    simp_rw [hpyth]; rw [integral_const_mul, integral_norm_sq_cascadedTermLaw hβar hβrb]
  rw [integral_add hint1 hint2, hrot_eq] at hsum; linarith

private theorem aggregateChannel_clt_of_hasLaw {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h_ab : Ω → ℂ} {W : ℕ → Ω → ℂ} {Z : Ω' → ℂ} {k : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    {βab βar βrb v_ris : ℝ} (hβab : 0 ≤ βab) (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb)
    (hhab : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) P)
    (hW : ∀ n, HasLaw (W n) (cascadedTermLaw βar βrb) P)
    (hindep_W : iIndepFun W P)
    (hindep_dir : ∀ N, h_ab ⟂ᵢ[P] (fun ω ↦ ∑ n ∈ Finset.range (k N), (c N n : ℂ) * W n ω))
    (hc_sq : Tendsto (fun N ↦ ∑ n ∈ Finset.range (k N), c N n ^ 2) atTop (𝓝 v_ris))
    (hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ n < k N, |c N n| ≤ ε)
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 (βab + βar * βrb * v_ris)) P') :
    TendstoInDistribution
      (fun N ω ↦ h_ab ω + ∑ n ∈ Finset.range (k N), (c N n : ℂ) * W n ω) atTop Z
      (fun _ ↦ P) P' := by
  have hv_nonneg : 0 ≤ v_ris :=
    ge_of_tendsto' hc_sq fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_aem : ∀ N, AEMeasurable (fun ω ↦ ∑ n ∈ Finset.range (k N), (c N n : ℂ) * W n ω) P :=
    fun N ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ aemeasurable_const.mul (hW n).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N ↦ hhab.aemeasurable.add (hS_aem N)) hZ.aemeasurable fun t ↦ ?_
  have hchar_add : ∀ N,
      charFun (P.map (fun ω ↦ h_ab ω + ∑ n ∈ Finset.range (k N), (c N n : ℂ) * W n ω)) t =
        charFun (P.map h_ab) t *
          charFun (P.map (fun ω ↦ ∑ n ∈ Finset.range (k N), (c N n : ℂ) * W n ω)) t := fun N ↦
    congr_fun ((hindep_dir N).charFun_map_fun_add_eq_mul hhab.aemeasurable (hS_aem N)) t
  simp_rw [hchar_add, hhab.map_eq, hZ.map_eq, charFun_complexGaussian1D hβab t,
    charFun_complexGaussian1D (by positivity : 0 ≤ βab + βar * βrb * v_ris) t]
  let X : ℕ → Ω → ℝ := fun n ω ↦ ⟪W n ω, t⟫_ℝ
  have hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦
    IdentDistrib.comp ⟨(hW n).aemeasurable, (hW 0).aemeasurable,
      (hW n).map_eq.trans (hW 0).map_eq.symm⟩
      (continuous_id.inner continuous_const).measurable
  have hX0_mem : MemLp (X 0) 2 P :=
    ((by rw [(hW 0).map_eq]; exact memLp_inner_cascadedTermLaw t) :
      MemLp (fun z : ℂ ↦ ⟪z, t⟫_ℝ) 2 (P.map (W 0))).comp_of_map (hW 0).aemeasurable
  have hX_mean : ∀ n, ∫ ω, X n ω ∂P = 0 := fun n ↦ by
    change ∫ ω, ⟪W n ω, t⟫_ℝ ∂P = 0
    rw [← integral_map (f := fun z : ℂ ↦ ⟪z, t⟫_ℝ) (hW n).aemeasurable (by fun_prop),
      (hW n).map_eq]
    exact integral_inner_cascadedTermLaw hβrb t
  have hX_var : ∀ n, ∫ ω, X n ω ^ 2 ∂P = ‖t‖ ^ 2 * (βar * βrb) / 2 := fun n ↦ by
    change ∫ ω, ⟪W n ω, t⟫_ℝ ^ 2 ∂P = ‖t‖ ^ 2 * (βar * βrb) / 2
    rw [← integral_map (f := fun z : ℂ ↦ ⟪z, t⟫_ℝ ^ 2) (hW n).aemeasurable (by fun_prop),
      (hW n).map_eq]
    exact integral_sq_inner_cascadedTermLaw hβar hβrb t
  let vt : ℝ≥0 := ⟨‖t‖ ^ 2 * (βar * βrb) * v_ris / 2, by positivity⟩
  have hrow_var : Tendsto (fun N ↦ ∑ n ∈ Finset.range (k N), ∫ ω, (c N n * X n ω) ^ 2 ∂P)
      atTop (𝓝 (vt : ℝ)) := by
    have hrew : (fun N ↦ ∑ n ∈ Finset.range (k N), ∫ ω, (c N n * X n ω) ^ 2 ∂P) =
        fun N ↦ (∑ n ∈ Finset.range (k N), c N n ^ 2) * (‖t‖ ^ 2 * (βar * βrb) / 2) := by
      ext N; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by simp_rw [mul_pow, integral_const_mul, hX_var n]
    rw [hrew]
    have hlim := hc_sq.mul_const (‖t‖ ^ 2 * (βar * βrb) / 2)
    rwa [show v_ris * (‖t‖ ^ 2 * (βar * βrb) / 2) = (vt : ℝ) by
      change v_ris * (‖t‖ ^ 2 * (βar * βrb) / 2) = ‖t‖ ^ 2 * (βar * βrb) * v_ris / 2; ring]
      at hlim
  have hS_char :
      Tendsto (fun N ↦ charFun (P.map (fun ω ↦ ∑ n ∈ Finset.range (k N), (c N n : ℂ) * W n ω)) t)
        atTop (𝓝 (Complex.exp (-(vt : ℝ) * (1 : ℝ) ^ 2 / 2))) := by
    have hchar_eq : ∀ N,
        charFun (P.map (fun ω ↦ ∑ n ∈ Finset.range (k N), (c N n : ℂ) * W n ω)) t =
          charFun (P.map (fun ω ↦ ∑ n ∈ Finset.range (k N), c N n * X n ω)) (1 : ℝ) := fun N ↦ by
      rw [MeasureTheory.charFun_map_eq_charFun_map_inner_one (hS_aem N) t]
      congr 2; ext ω; rw [sum_inner]
      exact Finset.sum_congr rfl fun n _ ↦ by
        change ⟪(c N n : ℝ) • W n ω, t⟫_ℝ = c N n * ⟪W n ω, t⟫_ℝ; rw [real_inner_smul_left]
    simp_rw [hchar_eq]
    exact (isLindebergArray_mul_of_identDistrib hX0_mem hX_ident hc_sq
      hc_max).tendsto_charFun_sum_exp
      (fun N ↦ (hindep_W.restrict (Finset.range (k N))).comp
        (fun n z ↦ c N n.1 * ⟪z, t⟫_ℝ) (fun _ ↦ by fun_prop))
      (fun N n _ ↦ by rw [integral_const_mul, hX_mean n, mul_zero]) hrow_var 1
  have hprod := hS_char.const_mul (Complex.exp (-((‖t‖ ^ 2 * βab / 4 : ℝ) : ℂ)))
  have hexp_eq :
      Complex.exp (-((‖t‖ ^ 2 * βab / 4 : ℝ) : ℂ)) * Complex.exp (-(vt : ℝ) * (1 : ℝ) ^ 2 / 2) =
        Complex.exp (-((‖t‖ ^ 2 * (βab + βar * βrb * v_ris) / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    rw [show (vt : ℝ) = ‖t‖ ^ 2 * (βar * βrb) * v_ris / 2 from rfl]
    push_cast; ring
  rwa [hexp_eq] at hprod

private theorem tendsto_inv_sqrt_weights :
    Tendsto (fun N : ℕ ↦ ∑ _n ∈ Finset.range (N + 1), ((Real.sqrt ((N : ℝ) + 1))⁻¹) ^ 2)
        atTop (𝓝 (1 : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ n < N + 1, |(Real.sqrt ((N : ℝ) + 1))⁻¹| ≤ ε := by
  refine ⟨tendsto_const_nhds.congr fun N ↦ ?_, fun ε hε ↦ ?_⟩
  · have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow, Real.sq_sqrt hpos.le,
      Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ hpos.ne']
  · have ht : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with N hN n _
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact hN.le

/-- **Complex central limit theorem for the aggregate RIS channel**: given a centered complex
Gaussian direct channel `h_ab ~ CN(0, β_ab)` independent of an i.i.d. sequence of independent
complex Gaussian link pairs `(u_n, v_n)` (`u_n ~ CN(0, β_ar)`, `v_n ~ CN(0, β_rb)`), deterministic
RIS phases `θ_n`, and asymptotically negligible real weights `c N n` with
`∑_{n < k N} (c N n) ^ 2 → v_ris`, the weighted aggregate channel converges in distribution to
`CN(0, β_ab + β_ar * β_rb * v_ris)`. -/
theorem lemma1_aggregateChannel_clt {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h_ab : Ω → ℂ} {u v : ℕ → Ω → ℂ} {θ : ℕ → ℝ} {Z : Ω' → ℂ} {k : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    {βab βar βrb v_ris : ℝ} (hβab : 0 ≤ βab) (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb)
    (hhab : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) P)
    (hu : ∀ n, HasLaw (u n) (InformationTheory.complexGaussian1D 0 βar) P)
    (hv : ∀ n, HasLaw (v n) (InformationTheory.complexGaussian1D 0 βrb) P)
    (hindep_uv : ∀ n, u n ⟂ᵢ[P] v n)
    (hindep_pairs : iIndepFun (fun n ω ↦ (u n ω, v n ω)) P)
    (hindep_dir : h_ab ⟂ᵢ[P] (fun ω (n : ℕ) ↦ (u n ω, v n ω)))
    (hc_sq : Tendsto (fun N ↦ ∑ n ∈ Finset.range (k N), c N n ^ 2) atTop (𝓝 v_ris))
    (hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ n < k N, |c N n| ≤ ε)
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 (βab + βar * βrb * v_ris)) P') :
    TendstoInDistribution
      (fun N ω ↦ h_ab ω + ∑ n ∈ Finset.range (k N),
        (c N n : ℂ) * (star (u n ω) * Complex.exp ((θ n : ℂ) * Complex.I) * v n ω))
      atTop Z (fun _ ↦ P) P' := by
  let W : ℕ → Ω → ℂ := fun n ω ↦ star (u n ω) * Complex.exp ((θ n : ℂ) * Complex.I) * v n ω
  have hW_law : ∀ n, HasLaw (W n) (cascadedTermLaw βar βrb) P := fun n ↦ by
    have hpair_aem : AEMeasurable (fun ω ↦ (u n ω, v n ω)) P :=
      (hu n).aemeasurable.prodMk (hv n).aemeasurable
    have hpair_map : P.map (fun ω ↦ (u n ω, v n ω)) =
        (InformationTheory.complexGaussian1D 0 βar).prod
          (InformationTheory.complexGaussian1D 0 βrb) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hu n).aemeasurable (hv n).aemeasurable).mp
        (hindep_uv n), (hu n).map_eq, (hv n).map_eq]
    have hmul : Measurable fun p : ℂ × ℂ ↦ star p.1 * p.2 := by fun_prop
    have hrot : Measurable fun z : ℂ ↦ Complex.exp ((θ n : ℂ) * Complex.I) * z := by fun_prop
    have hrot_eq : W n =
        ((fun z : ℂ ↦ Complex.exp ((θ n : ℂ) * Complex.I) * z) ∘
          (fun p : ℂ × ℂ ↦ star p.1 * p.2)) ∘ (fun ω ↦ (u n ω, v n ω)) :=
      funext fun _ ↦ by simp only [W, Function.comp_apply]; ring
    have hW_aem : AEMeasurable (W n) P := by
      rw [hrot_eq]
      exact (hrot.comp hmul).comp_aemeasurable hpair_aem
    refine ⟨hW_aem, ?_⟩
    rw [hrot_eq, ← (hrot.comp hmul).aemeasurable.map_map_of_aemeasurable hpair_aem,
      hpair_map, ← Measure.map_map hrot hmul]
    exact cascadedTermLaw_rotation hβrb (Complex.norm_exp_ofReal_mul_I (θ n))
  have hindep_W : iIndepFun W P :=
    hindep_pairs.comp (fun n p ↦ star p.1 * Complex.exp ((θ n : ℂ) * Complex.I) * p.2)
      (fun _ ↦ by fun_prop)
  have hindep_dir' : ∀ N, h_ab ⟂ᵢ[P] (fun ω ↦ ∑ n ∈ Finset.range (k N), (c N n : ℂ) * W n ω) :=
    fun N ↦ by
      have hmeas : Measurable (fun g : ℕ → ℂ × ℂ ↦ ∑ n ∈ Finset.range (k N),
          (c N n : ℂ) * (star (g n).1 * Complex.exp ((θ n : ℂ) * Complex.I) * (g n).2)) :=
        Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
          (((continuous_star.measurable.comp
            (measurable_fst.comp (measurable_pi_apply n))).mul measurable_const).mul
              (measurable_snd.comp (measurable_pi_apply n)))
      simpa [W, Function.comp_def] using hindep_dir.comp measurable_id hmeas
  exact aggregateChannel_clt_of_hasLaw hβab hβar hβrb hhab hW_law hindep_W hindep_dir'
    hc_sq hc_max hZ

/-- **Asymptotic Gaussianity under i.i.d. Rayleigh fading and deterministic RIS phases**:
specializing `lemma1_aggregateChannel_clt` to uniform `1 / √(N + 1)` normalization yields
convergence in distribution of the aggregate RIS channel to `CN(0, β_ab + β_ar * β_rb)`. -/
theorem theorem3_aggregateChannel_clt {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h_ab : Ω → ℂ} {u v : ℕ → Ω → ℂ} {θ : ℕ → ℝ} {Z : Ω' → ℂ}
    {βab βar βrb : ℝ} (hβab : 0 ≤ βab) (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb)
    (hhab : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) P)
    (hu : ∀ n, HasLaw (u n) (InformationTheory.complexGaussian1D 0 βar) P)
    (hv : ∀ n, HasLaw (v n) (InformationTheory.complexGaussian1D 0 βrb) P)
    (hindep_uv : ∀ n, u n ⟂ᵢ[P] v n)
    (hindep_pairs : iIndepFun (fun n ω ↦ (u n ω, v n ω)) P)
    (hindep_dir : h_ab ⟂ᵢ[P] (fun ω (n : ℕ) ↦ (u n ω, v n ω)))
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 (βab + βar * βrb)) P') :
    TendstoInDistribution
      (fun N ω ↦ h_ab ω + ∑ n ∈ Finset.range (N + 1),
        (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
          (star (u n ω) * Complex.exp ((θ n : ℂ) * Complex.I) * v n ω))
      atTop Z (fun _ ↦ P) P' :=
  lemma1_aggregateChannel_clt hβab hβar hβrb hhab hu hv hindep_uv hindep_pairs hindep_dir
    tendsto_inv_sqrt_weights.1 tendsto_inv_sqrt_weights.2 (by simpa [mul_one] using hZ)

/-- **Asymptotic Gaussianity under random RIS rotations**: if the phase shifts `θ n` are random
variables independent of `(u n, v n)` and the triples `(u n, v n, θ n)` are mutually independent
and independent of the direct channel `h_ab`, then the normalized aggregate RIS channel converges
in distribution to `CN(0, β_ab + β_ar * β_rb)`. -/
theorem theorem3_aggregateChannel_clt_randomPhase {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h_ab : Ω → ℂ} {u v : ℕ → Ω → ℂ} {θ : ℕ → Ω → ℝ} {Z : Ω' → ℂ}
    {βab βar βrb : ℝ} (hβab : 0 ≤ βab) (hβar : 0 ≤ βar) (hβrb : 0 ≤ βrb)
    (hhab : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) P)
    (hu : ∀ n, HasLaw (u n) (InformationTheory.complexGaussian1D 0 βar) P)
    (hv : ∀ n, HasLaw (v n) (InformationTheory.complexGaussian1D 0 βrb) P)
    (hθ_aem : ∀ n, AEMeasurable (θ n) P)
    (hindep_uv : ∀ n, u n ⟂ᵢ[P] v n)
    (hindep_θ : ∀ n, (fun ω ↦ (u n ω, v n ω)) ⟂ᵢ[P] θ n)
    (hindep_triples : iIndepFun (fun n ω ↦ ((u n ω, v n ω), θ n ω)) P)
    (hindep_dir : h_ab ⟂ᵢ[P] (fun ω (n : ℕ) ↦ ((u n ω, v n ω), θ n ω)))
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 (βab + βar * βrb)) P') :
    TendstoInDistribution
      (fun N ω ↦ h_ab ω + ∑ n ∈ Finset.range (N + 1),
        (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
          (star (u n ω) * Complex.exp ((θ n ω : ℂ) * Complex.I) * v n ω))
      atTop Z (fun _ ↦ P) P' := by
  let W : ℕ → Ω → ℂ := fun n ω ↦ star (u n ω) * Complex.exp ((θ n ω : ℂ) * Complex.I) * v n ω
  let f : (ℂ × ℂ) × ℝ → ℂ := fun q ↦ star q.1.1 * Complex.exp ((q.2 : ℂ) * Complex.I) * q.1.2
  have hf_meas : Measurable f := by fun_prop
  have hW_law : ∀ n, HasLaw (W n) (cascadedTermLaw βar βrb) P := fun n ↦ by
    have hpair_aem : AEMeasurable (fun ω ↦ (u n ω, v n ω)) P :=
      (hu n).aemeasurable.prodMk (hv n).aemeasurable
    have hpair_map : P.map (fun ω ↦ (u n ω, v n ω)) =
        (InformationTheory.complexGaussian1D 0 βar).prod
          (InformationTheory.complexGaussian1D 0 βrb) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hu n).aemeasurable (hv n).aemeasurable).mp
        (hindep_uv n), (hu n).map_eq, (hv n).map_eq]
    have htriple_aem : AEMeasurable (fun ω ↦ ((u n ω, v n ω), θ n ω)) P :=
      hpair_aem.prodMk (hθ_aem n)
    have htriple_map : P.map (fun ω ↦ ((u n ω, v n ω), θ n ω)) =
        ((InformationTheory.complexGaussian1D 0 βar).prod
          (InformationTheory.complexGaussian1D 0 βrb)).prod (P.map (θ n)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hpair_aem (hθ_aem n)).mp (hindep_θ n), hpair_map]
    refine ⟨hf_meas.comp_aemeasurable htriple_aem, ?_⟩
    rw [show W n = f ∘ fun ω ↦ ((u n ω, v n ω), θ n ω) from rfl,
      ← hf_meas.aemeasurable.map_map_of_aemeasurable htriple_aem, htriple_map]
    ext s hs
    rw [Measure.map_apply hf_meas hs, Measure.prod_apply_symm (hf_meas hs)]
    have hslice : ∀ t : ℝ,
        ((InformationTheory.complexGaussian1D 0 βar).prod
          (InformationTheory.complexGaussian1D 0 βrb))
            ((fun p : ℂ × ℂ ↦ (p, t)) ⁻¹' (f ⁻¹' s)) = cascadedTermLaw βar βrb s := fun t ↦ by
      have hset : ((fun p : ℂ × ℂ ↦ (p, t)) ⁻¹' (f ⁻¹' s)) =
          ((fun z : ℂ ↦ Complex.exp ((t : ℂ) * Complex.I) * z) ∘
            (fun p : ℂ × ℂ ↦ star p.1 * p.2)) ⁻¹' s := by
        ext p; simp only [Set.mem_preimage, Function.comp_apply, f]
        rw [show star p.1 * Complex.exp ((t : ℂ) * Complex.I) * p.2 =
          Complex.exp ((t : ℂ) * Complex.I) * (star p.1 * p.2) by ring]
      rw [hset, ← Measure.map_apply (by fun_prop) hs, ← Measure.map_map (by fun_prop) (by fun_prop)]
      exact congr_arg (fun μ : Measure ℂ ↦ μ s)
        (cascadedTermLaw_rotation (βar := βar) hβrb (Complex.norm_exp_ofReal_mul_I t))
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
  have hindep_dir' : ∀ N, h_ab ⟂ᵢ[P] (fun ω ↦ ∑ n ∈ Finset.range (N + 1),
      (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) * W n ω) := fun N ↦ by
    have hmeas : Measurable (fun g : ℕ → (ℂ × ℂ) × ℝ ↦ ∑ n ∈ Finset.range (N + 1),
        (((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) * f (g n)) :=
      Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (hf_meas.comp (measurable_pi_apply n))
    simpa [W, f, Function.comp_def] using hindep_dir.comp measurable_id hmeas
  exact aggregateChannel_clt_of_hasLaw hβab hβar hβrb hhab hW_law
    (hindep_triples.comp (fun _ ↦ f) (fun _ ↦ hf_meas)) hindep_dir'
    tendsto_inv_sqrt_weights.1 tendsto_inv_sqrt_weights.2 (by simpa [mul_one] using hZ)

end ComplexCLT

end Papers.arxiv_2409_15303
