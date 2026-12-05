module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Ma, Lipeng Zhu, Rui Zhang, "Movable
   Antenna Enhanced Wireless Sensing Via Antenna Position Optimization", arXiv:2405.01215 (v1),
   https://arxiv.org/abs/2405.01215. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Movable Antenna Enhanced Wireless Sensing: System Models, Objectives, and Regions

Core mathematical definitions and foundational algebraic identities for movable-antenna (MA)
wireless sensing via antenna position optimization, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.01215».sampleVariance_eq_mean_sq_sub_sq`,
  `Papers.«arxiv-2405.01215».sampleCovariance_eq_mean_mul_sub_mul`: second-moment algebraic
  identities for `ProbabilityTheory.sampleVariance` and `ProbabilityTheory.sampleCovariance`.
* `Papers.«arxiv-2405.01215».spatialAoA1D`, `Papers.«arxiv-2405.01215».steeringVec1D`,
  `Papers.«arxiv-2405.01215».losChannel1D`, `Papers.«arxiv-2405.01215».receivedSignalSnapshot`,
  `Papers.«arxiv-2405.01215».receivedSignalMatrix`,
  `Papers.«arxiv-2405.01215».ensembleCovMatrix`: 1D MA array channel and multi-snapshot signal
  model (reusing `Matrix.sampleCovariance` from `TauCeti`).
* `Papers.«arxiv-2405.01215».steeringCorr1D`, `Papers.«arxiv-2405.01215».musicNullDenom`,
  `Papers.«arxiv-2405.01215».musicObjective`: steering-vector correlation and MUSIC spectrum.
* `Papers.«arxiv-2405.01215».crbPrefactor`, `Papers.«arxiv-2405.01215».crb1D`,
  `Papers.«arxiv-2405.01215».IsFeasibleP1`, `Papers.«arxiv-2405.01215».optimalAPV1D`,
  `Papers.«arxiv-2405.01215».optimalVar1D`, `Papers.«arxiv-2405.01215».ulahAPV`,
  `Papers.«arxiv-2405.01215».ulafAPV`: 1D Cramér–Rao bound, optimization problem (P1), closed-form
  optimal antenna positioning vector, optimal variance, and uniform linear array benchmarks.
* `Papers.«arxiv-2405.01215».waveVec2D`, `Papers.«arxiv-2405.01215».spatialAoA2D`,
  `Papers.«arxiv-2405.01215».propDistDiff2D`, `Papers.«arxiv-2405.01215».steeringVec2D`,
  `Papers.«arxiv-2405.01215».losChannel2D`, `Papers.«arxiv-2405.01215».steeringCorr2D`:
  2D MA array geometry, propagation path difference, steering vector, LoS channel, and angular
  correlation.
* `Papers.«arxiv-2405.01215».xCoord`, `Papers.«arxiv-2405.01215».yCoord`,
  `Papers.«arxiv-2405.01215».condSampleVar`, `Papers.«arxiv-2405.01215».crb2DU`,
  `Papers.«arxiv-2405.01215».crb2DV`, `Papers.«arxiv-2405.01215».IsFeasibleP2`:
  2D coordinate projections, Schur-complement conditional sample variance, 2D Cramér–Rao bounds,
  and min-max problem (P2) feasibility.
* `Papers.«arxiv-2405.01215».circularRegion`, `Papers.«arxiv-2405.01215».squareRegion`,
  `Papers.«arxiv-2405.01215».circularGroupPoint`, `Papers.«arxiv-2405.01215».circularOptimalAPV`,
  `Papers.«arxiv-2405.01215».IsValidCircularAngles`, `Papers.«arxiv-2405.01215».upafSpacing`,
  `Papers.«arxiv-2405.01215».upahAPV`, `Papers.«arxiv-2405.01215».upafAPV`:
  circular and square movement regions, four-fold symmetric circular array construction, and
  uniform planar array benchmarks.

## Source correspondence

* Wenyan Ma, Lipeng Zhu, and Rui Zhang, "Movable Antenna Enhanced Wireless Sensing Via Antenna
  Position Optimization", `arXiv:2405.01215v1` (`manuscript.tex`):
  - Section II (`manuscript.tex:91–184`), equations `\eqref{g}`, `\eqref{H}`, `\eqref{Y}`,
    `\eqref{MUSIC1D}`, `\eqref{CRB1D}`, `\eqref{P1a}`–`\eqref{P1c}`, `\eqref{1Doptimal}`, and
    Appendix A equation `\eqref{PAND}`.
  - Section III (`manuscript.tex:206–310`), equations `\eqref{rho}`, `\eqref{g2}`, `\eqref{H2}`,
    `\eqref{MUSIC2D}`, `\eqref{CRBr}`, `\eqref{P2a}`–`\eqref{P2e}`, and Appendix B equations
    `\eqref{xkyk}`, `\eqref{rho1}`, `\eqref{rho2}`.
  - Section V (`manuscript.tex:434–549`), steering correlations and ULAH/ULAF/UPAH/UPAF benchmark
    configurations.
-/

public section

namespace Papers.arxiv_2405_01215

open ProbabilityTheory Matrix

/-! ### Sample Moment Bridges -/

/-- The empirical variance equals the mean of squared entries minus the squared sample mean. -/
theorem sampleVariance_eq_mean_sq_sub_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleVariance x = (∑ i : ι, x i ^ 2) / (Fintype.card ι : ℝ) - sampleMean x ^ 2 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [sampleVariance_of_isEmpty]
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sampleVariance_def, sampleCentralMoment_def]
    have hsum : ∑ i : ι, x i = (Fintype.card ι : ℝ) * sampleMean x := by
      rw [sampleMean_apply, mul_div_cancel₀ _ hn]
    have hexp : ∑ i : ι, (x i - sampleMean x) ^ 2 =
        (∑ i : ι, x i ^ 2) - 2 * sampleMean x * (∑ i : ι, x i) +
          (Fintype.card ι : ℝ) * sampleMean x ^ 2 := by
      calc
        ∑ i : ι, (x i - sampleMean x) ^ 2
          = ∑ i : ι, ((x i ^ 2 - 2 * sampleMean x * x i) + sampleMean x ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : ι, x i ^ 2) - 2 * sampleMean x * (∑ i : ι, x i) +
              (Fintype.card ι : ℝ) * sampleMean x ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hsum]
    field_simp [hn]
    ring

/-- The empirical covariance equals the mean of entrywise products minus the product of sample
means. -/
theorem sampleCovariance_eq_mean_mul_sub_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sampleCovariance x y =
      (∑ i : ι, x i * y i) / (Fintype.card ι : ℝ) - sampleMean x * sampleMean y := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [sampleCovariance_of_isEmpty]
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sampleCovariance_def]
    have hx : ∑ i : ι, x i = (Fintype.card ι : ℝ) * sampleMean x := by
      rw [sampleMean_apply, mul_div_cancel₀ _ hn]
    have hy : ∑ i : ι, y i = (Fintype.card ι : ℝ) * sampleMean y := by
      rw [sampleMean_apply, mul_div_cancel₀ _ hn]
    have hexp : ∑ i : ι, (x i - sampleMean x) * (y i - sampleMean y) =
        (∑ i : ι, x i * y i) - sampleMean x * (∑ i : ι, y i) -
          sampleMean y * (∑ i : ι, x i) +
          (Fintype.card ι : ℝ) * (sampleMean x * sampleMean y) := by
      calc
        ∑ i : ι, (x i - sampleMean x) * (y i - sampleMean y)
          = ∑ i : ι, ((x i * y i - sampleMean x * y i - sampleMean y * x i) +
              sampleMean x * sampleMean y) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : ι, x i * y i) - sampleMean x * (∑ i : ι, y i) -
              sampleMean y * (∑ i : ι, x i) +
              (Fintype.card ι : ℝ) * (sampleMean x * sampleMean y) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
    rw [hexp, hx, hy]
    field_simp [hn]
    ring

/-! ### 1D Movable-Antenna Array Model and Problem (P1) -/

/-- The 1D spatial angle of arrival `u = cos ϑ` associated with physical angle `ϑ`. -/
noncomputable def spatialAoA1D (ϑ : ℝ) : ℝ := Real.cos ϑ

theorem spatialAoA1D_def : spatialAoA1D = fun ϑ ↦ Real.cos ϑ := by rfl

@[simp]
theorem spatialAoA1D_apply (ϑ : ℝ) : spatialAoA1D ϑ = Real.cos ϑ := by rfl

/-- Every 1D spatial angle of arrival lies in `[-1, 1]`. -/
theorem spatialAoA1D_mem_Icc (ϑ : ℝ) : spatialAoA1D ϑ ∈ Set.Icc (-1) 1 := by
  simp [Real.neg_one_le_cos, Real.cos_le_one]

/-- The 1D array steering vector `α(x, u)` with `n`-th entry `exp(i * (2π / λ) * x_n * u)`. -/
noncomputable def steeringVec1D {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x n * u))

theorem steeringVec1D_def {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u : ℝ) :
    steeringVec1D lam x u =
      fun n ↦ Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x n * u)) := by rfl

@[simp]
theorem steeringVec1D_apply {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u : ℝ) (n : Fin N) :
    steeringVec1D lam x u n = Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x n * u)) := by rfl

/-- Each entry of the 1D steering vector has unit modulus. -/
theorem norm_steeringVec1D_apply {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u : ℝ) (n : Fin N) :
    ‖steeringVec1D lam x u n‖ = 1 := by
  rw [steeringVec1D_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The squared Euclidean norm of the `N`-element 1D steering vector equals `N`. -/
theorem sum_norm_sq_steeringVec1D {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u : ℝ) :
    ∑ n : Fin N, ‖steeringVec1D lam x u n‖ ^ 2 = (N : ℝ) := by
  simp_rw [norm_steeringVec1D_apply]
  simp

/-- Entrywise product of a conjugated 1D steering-vector entry with another 1D steering-vector
entry at spatial angles `u` and `uBar`. -/
theorem star_steeringVec1D_mul_steeringVec1D {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u uBar : ℝ)
    (n : Fin N) :
    star (steeringVec1D lam x u n) * steeringVec1D lam x uBar n =
      Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x n * (uBar - u))) := by
  rw [steeringVec1D_apply, steeringVec1D_apply, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The 1D line-of-sight channel vector `h(x, u) = β α(x, u)`. -/
noncomputable def losChannel1D {N : ℕ} (lam : ℝ) (β : ℂ) (x : Fin N → ℝ) (u : ℝ) : Fin N → ℂ :=
  fun n ↦ β * steeringVec1D lam x u n

theorem losChannel1D_def {N : ℕ} (lam : ℝ) (β : ℂ) (x : Fin N → ℝ) (u : ℝ) :
    losChannel1D lam β x u = fun n ↦ β * steeringVec1D lam x u n := by rfl

@[simp]
theorem losChannel1D_apply {N : ℕ} (lam : ℝ) (β : ℂ) (x : Fin N → ℝ) (u : ℝ) (n : Fin N) :
    losChannel1D lam β x u n = β * steeringVec1D lam x u n := by rfl

/-- Single-snapshot received baseband signal vector `y_t = h s_t + z_t`. -/
def receivedSignalSnapshot {N : ℕ} (h : Fin N → ℂ) (s_t : ℂ) (z_t : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ h n * s_t + z_t n

theorem receivedSignalSnapshot_def {N : ℕ} (h : Fin N → ℂ) (s_t : ℂ) (z_t : Fin N → ℂ) :
    receivedSignalSnapshot h s_t z_t = fun n ↦ h n * s_t + z_t n := by rfl

@[simp]
theorem receivedSignalSnapshot_apply {N : ℕ} (h : Fin N → ℂ) (s_t : ℂ) (z_t : Fin N → ℂ)
    (n : Fin N) :
    receivedSignalSnapshot h s_t z_t n = h n * s_t + z_t n := by rfl

/-- Multi-snapshot received signal matrix `Y = h s^T + Z` over `T` snapshots. -/
def receivedSignalMatrix {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (Z : Matrix (Fin N) (Fin T) ℂ) : Matrix (Fin N) (Fin T) ℂ :=
  Matrix.of fun n t ↦ h n * s t + Z n t

theorem receivedSignalMatrix_def {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (Z : Matrix (Fin N) (Fin T) ℂ) :
    receivedSignalMatrix h s Z = Matrix.of fun n t ↦ h n * s t + Z n t := by rfl

@[simp]
theorem receivedSignalMatrix_apply {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (Z : Matrix (Fin N) (Fin T) ℂ) (n : Fin N) (t : Fin T) :
    receivedSignalMatrix h s Z n t = h n * s t + Z n t := by rfl

/-- Outer-product decomposition `Y = h s^T + Z` of the multi-snapshot received signal matrix. -/
theorem receivedSignalMatrix_eq_vecMulVec_add {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ)
    (Z : Matrix (Fin N) (Fin T) ℂ) :
    receivedSignalMatrix h s Z = Matrix.vecMulVec h s + Z := by
  ext n t
  simp [Matrix.vecMulVec_apply]

/-- Ensemble signal-plus-noise covariance matrix `(1 / T) (∑ |s_t|^2) h h^H + σ^2 I_N`. -/
noncomputable def ensembleCovMatrix {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    (((∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) : ℝ) : ℂ) * (h m * star (h n)) +
      if m = n then ((σ ^ 2 : ℝ) : ℂ) else 0

theorem ensembleCovMatrix_def {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ) :
    ensembleCovMatrix h s σ =
      Matrix.of fun m n ↦
        (((∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) : ℝ) : ℂ) * (h m * star (h n)) +
          if m = n then ((σ ^ 2 : ℝ) : ℂ) else 0 := by rfl

@[simp]
theorem ensembleCovMatrix_apply {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ)
    (m n : Fin N) :
    ensembleCovMatrix h s σ m n =
      (((∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) : ℝ) : ℂ) * (h m * star (h n)) +
        if m = n then ((σ ^ 2 : ℝ) : ℂ) else 0 := by rfl

/-- Matrix-product form `(1 / T) (h s^T)(h s^T)^H + σ^2 I_N` of `ensembleCovMatrix` via
`Matrix.vecMulVec`. -/
theorem ensembleCovMatrix_eq_vecMulVec {N T : ℕ} (h : Fin N → ℂ) (s : Fin T → ℂ) (σ : ℝ) :
    ensembleCovMatrix h s σ =
      ((T : ℂ)⁻¹) • (Matrix.vecMulVec h s * (Matrix.vecMulVec h s)ᴴ) +
        ((σ ^ 2 : ℝ) : ℂ) • 1 := by
  ext m n
  simp only [ensembleCovMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul', smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  congr 1
  have hterm : ∀ t : Fin T, h m * s t * (star (h n) * star (s t)) =
      ((‖s t‖ ^ 2 : ℝ) : ℂ) * (h m * star (h n)) := by
    intro t
    have hs : s t * star (s t) = ((‖s t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      h m * s t * (star (h n) * star (s t)) = (s t * star (s t)) * (h m * star (h n)) := by ring
      _ = ((‖s t‖ ^ 2 : ℝ) : ℂ) * (h m * star (h n)) := by rw [hs]
  simp_rw [hterm, ← Finset.sum_mul]
  rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, div_eq_inv_mul, mul_assoc]

/-- Matrix-product form `(1 / T) (h s^T)(h s^T)^H + σ^2 I_N` of `ensembleCovMatrix` written using
single-column and single-row matrices `Matrix.replicateCol` and `Matrix.replicateRow`. -/
theorem ensembleCovMatrix_eq_replicateCol_mul_replicateRow {N T : ℕ} (h : Fin N → ℂ)
    (s : Fin T → ℂ) (σ : ℝ) :
    ensembleCovMatrix h s σ =
      ((T : ℂ)⁻¹) •
        ((Matrix.replicateCol (Fin 1) h * Matrix.replicateRow (Fin 1) s) *
          (Matrix.replicateCol (Fin 1) h * Matrix.replicateRow (Fin 1) s)ᴴ) +
        ((σ ^ 2 : ℝ) : ℂ) • 1 := by
  have hcolrow : Matrix.replicateCol (Fin 1) h * Matrix.replicateRow (Fin 1) s =
      Matrix.vecMulVec h s := by
    ext m t
    simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Matrix.vecMulVec_apply]
  rw [hcolrow, ensembleCovMatrix_eq_vecMulVec]

/-- Normalized squared inner-product correlation `q(uBar | u) = |α(x, u)^H α(x, uBar)|^2 / N^2`
for a 1D array. -/
noncomputable def steeringCorr1D {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u uBar : ℝ) : ℝ :=
  ‖∑ n : Fin N, star (steeringVec1D lam x u n) * steeringVec1D lam x uBar n‖ ^ 2 / (N : ℝ) ^ 2

theorem steeringCorr1D_def {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u uBar : ℝ) :
    steeringCorr1D lam x u uBar =
      ‖∑ n : Fin N, star (steeringVec1D lam x u n) * steeringVec1D lam x uBar n‖ ^ 2 /
        (N : ℝ) ^ 2 := by rfl

/-- The 1D steering-vector correlation is always nonnegative. -/
theorem steeringCorr1D_nonneg {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u uBar : ℝ) :
    0 ≤ steeringCorr1D lam x u uBar := by
  rw [steeringCorr1D_def]
  positivity

/-- At `uBar = u`, a nonempty 1D array has unit steering-vector self-correlation. -/
theorem steeringCorr1D_self {N : ℕ} (hN : 0 < N) (lam : ℝ) (x : Fin N → ℝ) (u : ℝ) :
    steeringCorr1D lam x u u = 1 := by
  rw [steeringCorr1D_def]
  have hunit : ∀ n : Fin N, star (steeringVec1D lam x u n) * steeringVec1D lam x u n = 1 := by
    intro n
    rw [star_steeringVec1D_mul_steeringVec1D]
    simp
  simp_rw [hunit]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Finset.sum_const, Finset.card_univ, div_self (pow_ne_zero 2 hNne)]

/-- The 1D steering-vector correlation is at most `1`. -/
theorem steeringCorr1D_le_one {N : ℕ} (lam : ℝ) (x : Fin N → ℝ) (u uBar : ℝ) :
    steeringCorr1D lam x u uBar ≤ 1 := by
  rw [steeringCorr1D_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hbound :
        ‖∑ n : Fin N, star (steeringVec1D lam x u n) * steeringVec1D lam x uBar n‖ ≤ (N : ℝ) := by
      calc
        ‖∑ n : Fin N, star (steeringVec1D lam x u n) * steeringVec1D lam x uBar n‖
          ≤ ∑ n : Fin N, ‖star (steeringVec1D lam x u n) * steeringVec1D lam x uBar n‖ :=
            norm_sum_le _ _
        _ = ∑ _n : Fin N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, norm_star, norm_steeringVec1D_apply, norm_steeringVec1D_apply, mul_one]
        _ = (N : ℝ) := by simp
    have hsq :
        ‖∑ n : Fin N, star (steeringVec1D lam x u n) * steeringVec1D lam x uBar n‖ ^ 2 ≤
          (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    exact (div_le_one hNsq).mpr hsq

/-- Noise-subspace projection denominator `∑_k |α^H u_{z, k}|^2` of the MUSIC spectrum. -/
noncomputable def musicNullDenom {N M : ℕ} (αVec : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) :
    ℝ :=
  ∑ k : Fin M, ‖∑ n : Fin N, star (αVec n) * Uz n k‖ ^ 2

theorem musicNullDenom_def {N M : ℕ} (αVec : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) :
    musicNullDenom αVec Uz = ∑ k : Fin M, ‖∑ n : Fin N, star (αVec n) * Uz n k‖ ^ 2 := by rfl

/-- The MUSIC noise-subspace projection denominator is nonnegative. -/
theorem musicNullDenom_nonneg {N M : ℕ} (αVec : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) :
    0 ≤ musicNullDenom αVec Uz := by
  rw [musicNullDenom_def]
  positivity

/-- The MUSIC denominator vanishes if and only if `αVec` is orthogonal to every column of `Uz`. -/
theorem musicNullDenom_eq_zero_iff {N M : ℕ} (αVec : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) :
    musicNullDenom αVec Uz = 0 ↔ ∀ k : Fin M, ∑ n : Fin N, star (αVec n) * Uz n k = 0 := by
  rw [musicNullDenom_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- Quadratic-form identity `α^H (U_z U_z^H α) = musicNullDenom α U_z` in `ℂ`. -/
theorem dotProduct_star_mulVec_conjTranspose {N M : ℕ} (αVec : Fin N → ℂ)
    (Uz : Matrix (Fin N) (Fin M) ℂ) :
    star αVec ⬝ᵥ ((Uz * Uzᴴ) *ᵥ αVec) = (musicNullDenom αVec Uz : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, musicNullDenom_def, Complex.ofReal_sum]
  change ∑ k : Fin M, (star αVec ᵥ* Uz) k * (Uzᴴ *ᵥ αVec) k =
    ∑ k : Fin M, ((‖∑ n : Fin N, star (αVec n) * Uz n k‖ ^ 2 : ℝ) : ℂ)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hl : (star αVec ᵥ* Uz) k = ∑ n : Fin N, star (αVec n) * Uz n k := by
    simp [Matrix.vecMul, dotProduct]
  have hr : (Uzᴴ *ᵥ αVec) k = star (∑ n : Fin N, star (αVec n) * Uz n k) := by
    rw [Matrix.mulVec, dotProduct, star_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.conjTranspose_apply, star_mul', star_star, mul_comm]
  rw [hl, hr, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real-part quadratic-form identity `Re(α^H U_z U_z^H α) = musicNullDenom α U_z`. -/
theorem re_dotProduct_star_mulVec_conjTranspose {N M : ℕ} (αVec : Fin N → ℂ)
    (Uz : Matrix (Fin N) (Fin M) ℂ) :
    (star αVec ⬝ᵥ ((Uz * Uzᴴ) *ᵥ αVec)).re = musicNullDenom αVec Uz := by
  rw [dotProduct_star_mulVec_conjTranspose, Complex.ofReal_re]

/-- Real-part quadratic-form identity written via `vecMul`:
`Re((α^H U_z U_z^H) α) = musicNullDenom α U_z`. -/
theorem re_vecMul_dotProduct_conjTranspose {N M : ℕ} (αVec : Fin N → ℂ)
    (Uz : Matrix (Fin N) (Fin M) ℂ) :
    ((star αVec ᵥ* (Uz * Uzᴴ)) ⬝ᵥ αVec).re = musicNullDenom αVec Uz := by
  rw [← Matrix.dotProduct_mulVec, re_dotProduct_star_mulVec_conjTranspose]

/-- Reciprocal MUSIC pseudo-spectrum objective `(α^H U_z U_z^H α)⁻¹`. -/
noncomputable def musicObjective {N M : ℕ} (αVec : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) :
    ℝ :=
  (musicNullDenom αVec Uz)⁻¹

theorem musicObjective_def {N M : ℕ} (αVec : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) :
    musicObjective αVec Uz = (musicNullDenom αVec Uz)⁻¹ := by rfl

/-- The MUSIC pseudo-spectrum objective is nonnegative. -/
theorem musicObjective_nonneg {N M : ℕ} (αVec : Fin N → ℂ) (Uz : Matrix (Fin N) (Fin M) ℂ) :
    0 ≤ musicObjective αVec Uz :=
  inv_nonneg.mpr (musicNullDenom_nonneg αVec Uz)

/-- Common geometry-independent Cramér–Rao bound prefactor `σ^2 λ^2 / (8 π^2 T P N |β|^2)`. -/
noncomputable def crbPrefactor (σ lam P : ℝ) (T N : ℕ) (β : ℂ) : ℝ :=
  σ ^ 2 * lam ^ 2 / (8 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2)

theorem crbPrefactor_def (σ lam P : ℝ) (T N : ℕ) (β : ℂ) :
    crbPrefactor σ lam P T N β =
      σ ^ 2 * lam ^ 2 / (8 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2) := by rfl

/-- Under positive noise std-dev, wavelength, snapshot count, signal power, antenna count, and
nonzero path gain, the Cramér–Rao prefactor is strictly positive. -/
theorem crbPrefactor_pos {σ lam P : ℝ} {T N : ℕ} {β : ℂ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hT : 0 < T) (hP : 0 < P) (hN : 0 < N) (hβ : β ≠ 0) :
    0 < crbPrefactor σ lam P T N β := by
  rw [crbPrefactor_def]
  have hT' : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hβ' : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- For nonnegative signal power `P`, the Cramér–Rao prefactor is nonnegative. -/
theorem crbPrefactor_nonneg {σ lam P : ℝ} (hP : 0 ≤ P) (T N : ℕ) (β : ℂ) :
    0 ≤ crbPrefactor σ lam P T N β := by
  rw [crbPrefactor_def]
  positivity

/-- The 1D spatial-AoA Cramér–Rao bound `CRB_u(x) = crbPrefactor / var(x)`. -/
noncomputable def crb1D {N : ℕ} (σ lam P : ℝ) (T : ℕ) (β : ℂ) (x : Fin N → ℝ) : ℝ :=
  crbPrefactor σ lam P T N β / sampleVariance x

theorem crb1D_def {N : ℕ} (σ lam P : ℝ) (T : ℕ) (β : ℂ) (x : Fin N → ℝ) :
    crb1D σ lam P T β x = crbPrefactor σ lam P T N β / sampleVariance x := by rfl

/-- Minimizing the 1D Cramér–Rao bound over non-degenerate APVs is equivalent to maximizing the
empirical variance of antenna positions. -/
theorem crb1D_le_crb1D_iff {N : ℕ} {σ lam P : ℝ} {T : ℕ} {β : ℂ} {x y : Fin N → ℝ}
    (hc : 0 < crbPrefactor σ lam P T N β) (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) :
    crb1D σ lam P T β x ≤ crb1D σ lam P T β y ↔ sampleVariance y ≤ sampleVariance x := by
  rw [crb1D_def, crb1D_def, div_le_div_iff₀ hx hy, mul_le_mul_iff_right₀ hc]

/-- Feasibility predicate for the 1D antenna position optimization problem (P1): ordered positions
within `[0, A]` with adjacent inter-antenna spacing at least `D`. -/
def IsFeasibleP1 {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) : Prop :=
  (∀ h : 0 < N, 0 ≤ x ⟨0, h⟩ ∧ x ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ ≤ A) ∧
    ∀ i j : Fin N, i.val + 1 = j.val → D ≤ x j - x i

theorem isFeasibleP1_def {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) :
    IsFeasibleP1 A D x =
      ((∀ h : 0 < N, 0 ≤ x ⟨0, h⟩ ∧ x ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ ≤ A) ∧
        ∀ i j : Fin N, i.val + 1 = j.val → D ≤ x j - x i) := by rfl

@[simp]
theorem isFeasibleP1_iff {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) :
    IsFeasibleP1 A D x ↔
      (∀ h : 0 < N, 0 ≤ x ⟨0, h⟩ ∧ x ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ ≤ A) ∧
        ∀ i j : Fin N, i.val + 1 = j.val → D ≤ x j - x i := by rfl

/-- Telescoping minimum-spacing lower bound `(j - i) D ≤ x_j - x_i` for `i ≤ j` under
`IsFeasibleP1`. -/
theorem IsFeasibleP1.sub_ge_mul {N : ℕ} {A D : ℝ} {x : Fin N → ℝ} (hfeas : IsFeasibleP1 A D x)
    {i j : Fin N} (hij : i ≤ j) :
    ((j.val - i.val : ℕ) : ℝ) * D ≤ x j - x i := by
  have hstep := hfeas.2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  have hk_sub : j.val - i.val = k := by omega
  rw [hk_sub]
  induction k generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    simp
  | succ m ih =>
    let j' : Fin N := ⟨i.val + m, by omega⟩
    have hj'_val : j'.val = i.val + m := rfl
    have hij' : i ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _)
    have hm := ih (j := j') hij' hj'_val (by omega)
    have hadj : D ≤ x j - x j' := hstep j' j (by omega)
    push_cast
    linarith

/-- Every antenna position of a feasible 1D APV with `0 ≤ D` lies in `[0, A]`. -/
theorem IsFeasibleP1.mem_Icc {N : ℕ} {A D : ℝ} {x : Fin N → ℝ} (hfeas : IsFeasibleP1 A D x)
    (hD : 0 ≤ D) (n : Fin N) :
    x n ∈ Set.Icc 0 A := by
  have hN : 0 < N := Nat.zero_lt_of_lt n.isLt
  obtain ⟨h0, hlast⟩ := hfeas.1 hN
  let i0 : Fin N := ⟨0, hN⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hle0 : i0 ≤ n := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  have hleLast : n ≤ iLast := Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt n.isLt)
  have hlow := hfeas.sub_ge_mul hle0
  have hhigh := hfeas.sub_ge_mul hleLast
  have hmul0 : 0 ≤ ((n.val - i0.val : ℕ) : ℝ) * D := by positivity
  have hmul1 : 0 ≤ ((iLast.val - n.val : ℕ) : ℝ) * D := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Any nonempty feasible 1D APV satisfies the aperture condition `(N - 1) D ≤ A`. -/
theorem IsFeasibleP1.bound_length {N : ℕ} {A D : ℝ} {x : Fin N → ℝ} (hfeas : IsFeasibleP1 A D x)
    (hN : 0 < N) :
    ((N - 1 : ℕ) : ℝ) * D ≤ A := by
  obtain ⟨h0, hlast⟩ := hfeas.1 hN
  let i0 : Fin N := ⟨0, hN⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hle : i0 ≤ iLast := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  have hsub := hfeas.sub_ge_mul hle
  simp only [i0, iLast, Nat.sub_zero] at hsub
  linarith

/-- Closed-form globally optimal 1D antenna positioning vector `x⋆` partitioning the `N` antennas
into two clusters of sizes `⌊N / 2⌋` and `N - ⌊N / 2⌋` at the left and right ends of `[0, A]`. -/
noncomputable def optimalAPV1D (N : ℕ) (A D : ℝ) (n : Fin N) : ℝ :=
  if (n : ℕ) < N / 2 then (n : ℝ) * D else A - ((N - 1 - (n : ℕ) : ℕ) : ℝ) * D

theorem optimalAPV1D_def (N : ℕ) (A D : ℝ) :
    optimalAPV1D N A D =
      fun (n : Fin N) ↦
        if (n : ℕ) < N / 2 then (n : ℝ) * D else A - ((N - 1 - (n : ℕ) : ℕ) : ℝ) * D := by rfl

@[simp]
theorem optimalAPV1D_apply (N : ℕ) (A D : ℝ) (n : Fin N) :
    optimalAPV1D N A D n =
      if (n : ℕ) < N / 2 then (n : ℝ) * D else A - ((N - 1 - (n : ℕ) : ℕ) : ℝ) * D := by rfl

/-- Left-cluster formula `x⋆_n = n D` for `n < N / 2` (0-indexed). -/
theorem optimalAPV1D_of_lt {N : ℕ} (A D : ℝ) {n : Fin N} (hn : (n : ℕ) < N / 2) :
    optimalAPV1D N A D n = (n : ℝ) * D := by
  rw [optimalAPV1D_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

/-- Right-cluster formula `x⋆_n = A - (N - 1 - n) D` for `N / 2 ≤ n` (0-indexed). -/
theorem optimalAPV1D_of_ge {N : ℕ} (A D : ℝ) {n : Fin N} (hn : N / 2 ≤ (n : ℕ)) :
    optimalAPV1D N A D n = A - ((N - 1 - (n : ℕ) : ℕ) : ℝ) * D := by
  rw [optimalAPV1D_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn))]

/-- Closed-form maximum empirical variance `p(A, N, D)` of the optimal 1D APV `optimalAPV1D`,
distinguishing even and odd antenna counts `N`. -/
noncomputable def optimalVar1D (A : ℝ) (N : ℕ) (D : ℝ) : ℝ :=
  if Even N then
    (3 * A ^ 2 - 3 * ((N : ℝ) - 2) * D * A + ((N : ℝ) - 2) * ((N : ℝ) - 1) * D ^ 2) / 12
  else
    (((N : ℝ) - 1) * ((N : ℝ) + 1) / (12 * (N : ℝ) ^ 2)) *
      (3 * A ^ 2 - 3 * ((N : ℝ) - 2) * D * A + ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * D ^ 2)

theorem optimalVar1D_def (A : ℝ) (N : ℕ) (D : ℝ) :
    optimalVar1D A N D =
      if Even N then
        (3 * A ^ 2 - 3 * ((N : ℝ) - 2) * D * A + ((N : ℝ) - 2) * ((N : ℝ) - 1) * D ^ 2) / 12
      else
        (((N : ℝ) - 1) * ((N : ℝ) + 1) / (12 * (N : ℝ) ^ 2)) *
          (3 * A ^ 2 - 3 * ((N : ℝ) - 2) * D * A +
            ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * D ^ 2) := by rfl

/-- Closed-form optimal 1D variance for even `N`. -/
theorem optimalVar1D_of_even (A : ℝ) {N : ℕ} (D : ℝ) (hN : Even N) :
    optimalVar1D A N D =
      (3 * A ^ 2 - 3 * ((N : ℝ) - 2) * D * A + ((N : ℝ) - 2) * ((N : ℝ) - 1) * D ^ 2) / 12 := by
  rw [optimalVar1D_def, ite_eq_left_iff.mpr (fun h ↦ absurd hN h)]

/-- Closed-form optimal 1D variance for odd `N`. -/
theorem optimalVar1D_of_odd (A : ℝ) {N : ℕ} (D : ℝ) (hN : Odd N) :
    optimalVar1D A N D =
      (((N : ℝ) - 1) * ((N : ℝ) + 1) / (12 * (N : ℝ) ^ 2)) *
        (3 * A ^ 2 - 3 * ((N : ℝ) - 2) * D * A +
          ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * D ^ 2) := by
  have hnotEven : ¬Even N := Nat.not_even_iff_odd.mpr hN
  rw [optimalVar1D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotEven)]

/-- Benchmark 1D uniform linear array with half-wavelength spacing `λ / 2` (ULAH). -/
noncomputable def ulahAPV (N : ℕ) (lam : ℝ) (n : Fin N) : ℝ := (n : ℝ) * (lam / 2)

theorem ulahAPV_def (N : ℕ) (lam : ℝ) :
    ulahAPV N lam = fun (n : Fin N) ↦ (n : ℝ) * (lam / 2) := by rfl

@[simp]
theorem ulahAPV_apply (N : ℕ) (lam : ℝ) (n : Fin N) :
    ulahAPV N lam n = (n : ℝ) * (lam / 2) := by rfl

/-- Benchmark 1D uniform linear array with full aperture `A / (N - 1)` spacing (ULAF). -/
noncomputable def ulafAPV (N : ℕ) (A : ℝ) (n : Fin N) : ℝ := (n : ℝ) * (A / ((N : ℝ) - 1))

theorem ulafAPV_def (N : ℕ) (A : ℝ) :
    ulafAPV N A = fun (n : Fin N) ↦ (n : ℝ) * (A / ((N : ℝ) - 1)) := by rfl

@[simp]
theorem ulafAPV_apply (N : ℕ) (A : ℝ) (n : Fin N) :
    ulafAPV N A n = (n : ℝ) * (A / ((N : ℝ) - 1)) := by rfl

/-! ### 2D Movable-Antenna Array Model and Problem (P2) -/

/-- Three-dimensional normalized LoS wave vector `n = [sin θ cos φ, cos θ, sin θ sin φ]^T` for
elevation angle `θ` and azimuth angle `φ`. -/
noncomputable def waveVec2D (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.sin θ * Real.cos φ, Real.cos θ, Real.sin θ * Real.sin φ]

theorem waveVec2D_def (θ φ : ℝ) :
    waveVec2D θ φ =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![Real.sin θ * Real.cos φ, Real.cos θ, Real.sin θ * Real.sin φ] := by rfl

@[simp]
theorem waveVec2D_apply (θ φ : ℝ) (i : Fin 3) :
    waveVec2D θ φ i =
      (![Real.sin θ * Real.cos φ, Real.cos θ, Real.sin θ * Real.sin φ] : Fin 3 → ℝ) i := by rfl

/-- The 3D LoS wave vector `waveVec2D θ φ` has unit Euclidean norm. -/
theorem norm_waveVec2D (θ φ : ℝ) : ‖waveVec2D θ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖waveVec2D θ φ i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_three, waveVec2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
    calc
      (Real.sin θ * Real.cos φ) ^ 2 + Real.cos θ ^ 2 + (Real.sin θ * Real.sin φ) ^ 2
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = 1 := Real.sin_sq_add_cos_sq θ
  rw [hsum, Real.sqrt_one]

/-- Two-dimensional spatial AoA vector `η = [u, v]^T = [sin θ cos φ, cos θ]^T`. -/
noncomputable def spatialAoA2D (θ φ : ℝ) : Fin 2 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.cos θ]

theorem spatialAoA2D_def (θ φ : ℝ) :
    spatialAoA2D θ φ = ![Real.sin θ * Real.cos φ, Real.cos θ] := by rfl

@[simp]
theorem spatialAoA2D_zero (θ φ : ℝ) : spatialAoA2D θ φ 0 = Real.sin θ * Real.cos φ := by rfl

@[simp]
theorem spatialAoA2D_one (θ φ : ℝ) : spatialAoA2D θ φ 1 = Real.cos θ := by rfl

/-- Both components of `spatialAoA2D θ φ` lie in `[-1, 1]`. -/
theorem spatialAoA2D_mem_Icc (θ φ : ℝ) :
    spatialAoA2D θ φ 0 ∈ Set.Icc (-1) 1 ∧ spatialAoA2D θ φ 1 ∈ Set.Icc (-1) 1 := by
  refine ⟨?_, ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩⟩
  rw [spatialAoA2D_zero, Set.mem_Icc, ← abs_le]
  calc
    |Real.sin θ * Real.cos φ| = |Real.sin θ| * |Real.cos φ| := abs_mul _ _
    _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one φ) (abs_nonneg _)
        zero_le_one
    _ = 1 := mul_one 1

/-- Planar signal propagation path difference `τ(r) = x u + y v` relative to the origin. -/
noncomputable def propDistDiff2D (r : EuclideanSpace ℝ (Fin 2)) (η : Fin 2 → ℝ) : ℝ :=
  r 0 * η 0 + r 1 * η 1

theorem propDistDiff2D_def :
    propDistDiff2D =
      fun (r : EuclideanSpace ℝ (Fin 2)) (η : Fin 2 → ℝ) ↦ r 0 * η 0 + r 1 * η 1 := by rfl

@[simp]
theorem propDistDiff2D_apply (r : EuclideanSpace ℝ (Fin 2)) (η : Fin 2 → ℝ) :
    propDistDiff2D r η = r 0 * η 0 + r 1 * η 1 := by rfl

/-- Three-dimensional geometric identity `n^T r^{3D} = τ(r)` linking `waveVec2D` to
`propDistDiff2D`. -/
theorem inner_waveVec2D_lift3D (θ φ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (waveVec2D θ φ) ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![r 0, r 1, 0]) =
      propDistDiff2D r (spatialAoA2D θ φ) := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, waveVec2D_apply, propDistDiff2D_apply, spatialAoA2D_zero,
    spatialAoA2D_one, RCLike.inner_apply, conj_trivial]
  change r 0 * (Real.sin θ * Real.cos φ) + r 1 * Real.cos θ + 0 * (Real.sin θ * Real.sin φ) =
    r 0 * (Real.sin θ * Real.cos φ) + r 1 * Real.cos θ
  ring

/-- The 2D array steering vector `α(r̃, η)` with `n`-th entry `exp(i * (2π / λ) * τ(r_n))`. -/
noncomputable def steeringVec2D {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (Complex.I * ↑(2 * Real.pi / lam * propDistDiff2D (r n) η))

theorem steeringVec2D_def {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) :
    steeringVec2D lam r η =
      fun n ↦ Complex.exp (Complex.I * ↑(2 * Real.pi / lam * propDistDiff2D (r n) η)) := by rfl

@[simp]
theorem steeringVec2D_apply {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) (n : Fin N) :
    steeringVec2D lam r η n =
      Complex.exp (Complex.I * ↑(2 * Real.pi / lam * propDistDiff2D (r n) η)) := by rfl

/-- Each entry of the 2D steering vector has unit modulus. -/
theorem norm_steeringVec2D_apply {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) (n : Fin N) :
    ‖steeringVec2D lam r η n‖ = 1 := by
  rw [steeringVec2D_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The squared Euclidean norm of the `N`-element 2D steering vector equals `N`. -/
theorem sum_norm_sq_steeringVec2D {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) :
    ∑ n : Fin N, ‖steeringVec2D lam r η n‖ ^ 2 = (N : ℝ) := by
  simp_rw [norm_steeringVec2D_apply]
  simp

/-- Entrywise product of a conjugated 2D steering-vector entry with another 2D steering-vector
entry at spatial AoA pairs `η` and `ηBar`. -/
theorem star_steeringVec2D_mul_steeringVec2D {N : ℕ} (lam : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) (η ηBar : Fin 2 → ℝ) (n : Fin N) :
    star (steeringVec2D lam r η n) * steeringVec2D lam r ηBar n =
      Complex.exp (Complex.I * ↑(2 * Real.pi / lam *
        (propDistDiff2D (r n) ηBar - propDistDiff2D (r n) η))) := by
  rw [steeringVec2D_apply, steeringVec2D_apply, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The 2D line-of-sight channel vector `h(r̃, η) = β α(r̃, η)`. -/
noncomputable def losChannel2D {N : ℕ} (lam : ℝ) (β : ℂ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) : Fin N → ℂ :=
  fun n ↦ β * steeringVec2D lam r η n

theorem losChannel2D_def {N : ℕ} (lam : ℝ) (β : ℂ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) :
    losChannel2D lam β r η = fun n ↦ β * steeringVec2D lam r η n := by rfl

@[simp]
theorem losChannel2D_apply {N : ℕ} (lam : ℝ) (β : ℂ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) (n : Fin N) :
    losChannel2D lam β r η n = β * steeringVec2D lam r η n := by rfl

/-- Normalized squared inner-product correlation `|α(r̃, η)^H α(r̃, ηBar)|^2 / N^2` for a
2D array. -/
noncomputable def steeringCorr2D {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η ηBar : Fin 2 → ℝ) : ℝ :=
  ‖∑ n : Fin N, star (steeringVec2D lam r η n) * steeringVec2D lam r ηBar n‖ ^ 2 / (N : ℝ) ^ 2

theorem steeringCorr2D_def {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η ηBar : Fin 2 → ℝ) :
    steeringCorr2D lam r η ηBar =
      ‖∑ n : Fin N, star (steeringVec2D lam r η n) * steeringVec2D lam r ηBar n‖ ^ 2 /
        (N : ℝ) ^ 2 := by rfl

/-- The 2D steering-vector correlation is always nonnegative. -/
theorem steeringCorr2D_nonneg {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η ηBar : Fin 2 → ℝ) :
    0 ≤ steeringCorr2D lam r η ηBar := by
  rw [steeringCorr2D_def]
  positivity

/-- At `ηBar = η`, a nonempty 2D array has unit steering-vector self-correlation. -/
theorem steeringCorr2D_self {N : ℕ} (hN : 0 < N) (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η : Fin 2 → ℝ) :
    steeringCorr2D lam r η η = 1 := by
  rw [steeringCorr2D_def]
  have hunit : ∀ n : Fin N, star (steeringVec2D lam r η n) * steeringVec2D lam r η n = 1 := by
    intro n
    rw [star_steeringVec2D_mul_steeringVec2D]
    simp
  simp_rw [hunit]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Finset.sum_const, Finset.card_univ, div_self (pow_ne_zero 2 hNne)]

/-- The 2D steering-vector correlation is at most `1`. -/
theorem steeringCorr2D_le_one {N : ℕ} (lam : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (η ηBar : Fin 2 → ℝ) :
    steeringCorr2D lam r η ηBar ≤ 1 := by
  rw [steeringCorr2D_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hbound :
        ‖∑ n : Fin N, star (steeringVec2D lam r η n) * steeringVec2D lam r ηBar n‖ ≤ (N : ℝ) := by
      calc
        ‖∑ n : Fin N, star (steeringVec2D lam r η n) * steeringVec2D lam r ηBar n‖
          ≤ ∑ n : Fin N, ‖star (steeringVec2D lam r η n) * steeringVec2D lam r ηBar n‖ :=
            norm_sum_le _ _
        _ = ∑ _n : Fin N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, norm_star, norm_steeringVec2D_apply, norm_steeringVec2D_apply, mul_one]
        _ = (N : ℝ) := by simp
    have hsq :
        ‖∑ n : Fin N, star (steeringVec2D lam r η n) * steeringVec2D lam r ηBar n‖ ^ 2 ≤
          (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    exact (div_le_one hNsq).mpr hsq

/-- Horizontal coordinate vector `x = [x_1, ..., x_N]^T` extracted from 2D antenna positions. -/
def xCoord {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) : Fin N → ℝ := fun n ↦ r n 0

theorem xCoord_def {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    xCoord r = fun n ↦ r n 0 := by rfl

@[simp]
theorem xCoord_apply {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    xCoord r n = r n 0 := by rfl

/-- Vertical coordinate vector `y = [y_1, ..., y_N]^T` extracted from 2D antenna positions. -/
def yCoord {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) : Fin N → ℝ := fun n ↦ r n 1

theorem yCoord_def {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    yCoord r = fun n ↦ r n 1 := by rfl

@[simp]
theorem yCoord_apply {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    yCoord r n = r n 1 := by rfl

/-- Schur-complement conditional sample variance `var(x) - cov(x, y)^2 / var(y)` governing the 2D
Cramér–Rao bound. -/
noncomputable def condSampleVar {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleVariance x - sampleCovariance x y ^ 2 / sampleVariance y

theorem condSampleVar_def {N : ℕ} (x y : Fin N → ℝ) :
    condSampleVar x y = sampleVariance x - sampleCovariance x y ^ 2 / sampleVariance y := by rfl

/-- By the empirical Cauchy–Schwarz inequality, `condSampleVar x y` is always nonnegative. -/
theorem condSampleVar_nonneg {N : ℕ} (x y : Fin N → ℝ) : 0 ≤ condSampleVar x y := by
  rw [condSampleVar_def]
  rcases eq_or_lt_of_le (sampleVariance_nonneg y) with hy0 | hy_pos
  · rw [← hy0, div_zero, sub_zero]
    exact sampleVariance_nonneg x
  · have hcs := abs_sampleCovariance_le x y
    have hsq : sampleCovariance x y ^ 2 ≤ sampleVariance x * sampleVariance y := by
      have h1 : |sampleCovariance x y| ^ 2 ≤ (sampleStdDev x * sampleStdDev y) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow, sampleStdDev_sq, sampleStdDev_sq] at h1
      exact h1
    have hdiv : sampleCovariance x y ^ 2 / sampleVariance y ≤ sampleVariance x :=
      (div_le_iff₀ hy_pos).mpr hsq
    linarith

/-- The conditional sample variance is bounded above by the marginal `sampleVariance x`. -/
theorem condSampleVar_le_sampleVariance {N : ℕ} (x y : Fin N → ℝ) :
    condSampleVar x y ≤ sampleVariance x := by
  rw [condSampleVar_def]
  have hnonneg : 0 ≤ sampleCovariance x y ^ 2 / sampleVariance y :=
    div_nonneg (sq_nonneg _) (sampleVariance_nonneg y)
  linarith

/-- Cramér–Rao bound `CRB_u(r̃)` for horizontal spatial AoA `u` in a 2D MA array. -/
noncomputable def crb2DU {N : ℕ} (σ lam P : ℝ) (T : ℕ) (β : ℂ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  crbPrefactor σ lam P T N β / condSampleVar (xCoord r) (yCoord r)

theorem crb2DU_def {N : ℕ} (σ lam P : ℝ) (T : ℕ) (β : ℂ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    crb2DU σ lam P T β r =
      crbPrefactor σ lam P T N β / condSampleVar (xCoord r) (yCoord r) := by rfl

/-- Cramér–Rao bound `CRB_v(r̃)` for vertical spatial AoA `v` in a 2D MA array. -/
noncomputable def crb2DV {N : ℕ} (σ lam P : ℝ) (T : ℕ) (β : ℂ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  crbPrefactor σ lam P T N β / condSampleVar (yCoord r) (xCoord r)

theorem crb2DV_def {N : ℕ} (σ lam P : ℝ) (T : ℕ) (β : ℂ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    crb2DV σ lam P T β r =
      crbPrefactor σ lam P T N β / condSampleVar (yCoord r) (xCoord r) := by rfl

/-- Min-max duality identity: the worst-case 2D Cramér–Rao bound `max(CRB_u, CRB_v)` equals
`crbPrefactor / min(condSampleVar x y, condSampleVar y x)` whenever both conditional variances
are positive. -/
theorem max_crb2D_eq_div_min {N : ℕ} {σ lam P : ℝ} {T : ℕ} {β : ℂ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hc : 0 < crbPrefactor σ lam P T N β)
    (hxy : 0 < condSampleVar (xCoord r) (yCoord r))
    (hyx : 0 < condSampleVar (yCoord r) (xCoord r)) :
    max (crb2DU σ lam P T β r) (crb2DV σ lam P T β r) =
      crbPrefactor σ lam P T N β /
        min (condSampleVar (xCoord r) (yCoord r)) (condSampleVar (yCoord r) (xCoord r)) := by
  rw [crb2DU_def, crb2DV_def]
  rcases le_total (condSampleVar (xCoord r) (yCoord r)) (condSampleVar (yCoord r) (xCoord r)) with
    hle | hge
  · rw [min_eq_left hle, max_eq_left]
    exact div_le_div_of_nonneg_left hc.le hxy hle
  · rw [min_eq_right hge, max_eq_right]
    exact div_le_div_of_nonneg_left hc.le hyx hge

/-- Feasibility predicate for the 2D min-max optimization problem (P2) over movement region `C`
with minimum separation `D` and epigraph threshold `δ`. -/
def IsFeasibleP2 {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) : Prop :=
  0 < sampleVariance (xCoord r) ∧
    0 < sampleVariance (yCoord r) ∧
    δ ≤ condSampleVar (xCoord r) (yCoord r) ∧
    δ ≤ condSampleVar (yCoord r) (xCoord r) ∧
    (∀ n : Fin N, r n ∈ C) ∧
    ∀ k l : Fin N, k ≠ l → D ≤ ‖r k - r l‖

theorem isFeasibleP2_def {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    IsFeasibleP2 C D r δ =
      (0 < sampleVariance (xCoord r) ∧
        0 < sampleVariance (yCoord r) ∧
        δ ≤ condSampleVar (xCoord r) (yCoord r) ∧
        δ ≤ condSampleVar (yCoord r) (xCoord r) ∧
        (∀ n : Fin N, r n ∈ C) ∧
        ∀ k l : Fin N, k ≠ l → D ≤ ‖r k - r l‖) := by rfl

@[simp]
theorem isFeasibleP2_iff {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    IsFeasibleP2 C D r δ ↔
      0 < sampleVariance (xCoord r) ∧
        0 < sampleVariance (yCoord r) ∧
        δ ≤ condSampleVar (xCoord r) (yCoord r) ∧
        δ ≤ condSampleVar (yCoord r) (xCoord r) ∧
        (∀ n : Fin N, r n ∈ C) ∧
        ∀ k l : Fin N, k ≠ l → D ≤ ‖r k - r l‖ := by rfl

/-- Feasibility for problem (P2) is monotone under inclusion of 2D movement regions. -/
theorem IsFeasibleP2.mono_set {N : ℕ} {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hsub : C₁ ⊆ C₂)
    (hfeas : IsFeasibleP2 C₁ D r δ) :
    IsFeasibleP2 C₂ D r δ :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, fun n ↦ hsub (hfeas.2.2.2.2.1 n),
    hfeas.2.2.2.2.2⟩

/-! ### 2D Regions, Circular Optimal Construction, and UPA Benchmarks -/

/-- Squared Euclidean norm of a point in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_euclideanSpace_fin2 (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Circular 2D antenna movement region `C^{cir}` of radius `A` centered at the origin. -/
noncomputable def circularRegion (A : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 A

theorem circularRegion_def (A : ℝ) : circularRegion A = Metric.closedBall 0 A := by rfl

/-- Norm characterization `p ∈ circularRegion A ↔ ‖p‖ ≤ A`. -/
theorem mem_circularRegion_norm_iff (A : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ circularRegion A ↔ ‖p‖ ≤ A := by
  simp [circularRegion_def, Metric.mem_closedBall, dist_zero_right]

/-- Algebraic disk characterization `p ∈ circularRegion A ↔ x^2 + y^2 ≤ A^2` for `0 ≤ A`. -/
theorem mem_circularRegion_iff {A : ℝ} (hA : 0 ≤ A) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ circularRegion A ↔ p 0 ^ 2 + p 1 ^ 2 ≤ A ^ 2 := by
  rw [mem_circularRegion_norm_iff, ← norm_sq_euclideanSpace_fin2]
  exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg p) h 2,
    fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero hA h⟩

/-- Square 2D antenna movement region `C^{squ} = [-A/2, A/2] × [-A/2, A/2]` of side length `A`
centered at the origin. -/
def squareRegion (A : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0| ≤ A / 2 ∧ |p 1| ≤ A / 2}

theorem squareRegion_def (A : ℝ) :
    squareRegion A = {p | |p 0| ≤ A / 2 ∧ |p 1| ≤ A / 2} := by rfl

@[simp]
theorem mem_squareRegion_iff (A : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ squareRegion A ↔ |p 0| ≤ A / 2 ∧ |p 1| ≤ A / 2 := by rfl

/-- The `i`-th point (`i ∈ Fin 4`) of a four-fold rotationally symmetric group on the boundary
circle of radius `A` generated by base angle `ρ`. -/
noncomputable def circularGroupPoint (A ρ : ℝ) (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![A * Real.cos (ρ + (i : ℝ) * (Real.pi / 2)), A * Real.sin (ρ + (i : ℝ) * (Real.pi / 2))]

theorem circularGroupPoint_def (A ρ : ℝ) (i : Fin 4) :
    circularGroupPoint A ρ i =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![A * Real.cos (ρ + (i : ℝ) * (Real.pi / 2)),
          A * Real.sin (ρ + (i : ℝ) * (Real.pi / 2))] := by rfl

theorem circularGroupPoint_apply (A ρ : ℝ) (i : Fin 4) (c : Fin 2) :
    circularGroupPoint A ρ i c =
      (![A * Real.cos (ρ + (i : ℝ) * (Real.pi / 2)),
        A * Real.sin (ρ + (i : ℝ) * (Real.pi / 2))] : Fin 2 → ℝ) c := by rfl

@[simp]
theorem circularGroupPoint_coord_zero (A ρ : ℝ) (i : Fin 4) :
    circularGroupPoint A ρ i 0 = A * Real.cos (ρ + (i : ℝ) * (Real.pi / 2)) := by rfl

@[simp]
theorem circularGroupPoint_coord_one (A ρ : ℝ) (i : Fin 4) :
    circularGroupPoint A ρ i 1 = A * Real.sin (ρ + (i : ℝ) * (Real.pi / 2)) := by rfl

/-- Explicit quadrant-0 coordinates `(A cos ρ, A sin ρ)` for `i = 0`. -/
theorem circularGroupPoint_zero (A ρ : ℝ) :
    circularGroupPoint A ρ 0 0 = A * Real.cos ρ ∧
      circularGroupPoint A ρ 0 1 = A * Real.sin ρ := by
  simp

/-- Explicit quadrant-1 coordinates `(-A sin ρ, A cos ρ)` for `i = 1`. -/
theorem circularGroupPoint_one (A ρ : ℝ) :
    circularGroupPoint A ρ 1 0 = -(A * Real.sin ρ) ∧
      circularGroupPoint A ρ 1 1 = A * Real.cos ρ := by
  simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Explicit quadrant-2 coordinates `(-A cos ρ, -A sin ρ)` for `i = 2`. -/
theorem circularGroupPoint_two (A ρ : ℝ) :
    circularGroupPoint A ρ 2 0 = -(A * Real.cos ρ) ∧
      circularGroupPoint A ρ 2 1 = -(A * Real.sin ρ) := by
  rw [circularGroupPoint_coord_zero, circularGroupPoint_coord_one]
  have hangle : ρ + ((2 : Fin 4) : ℝ) * (Real.pi / 2) = ρ + Real.pi := by
    norm_num
    ring
  rw [hangle, Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg]
  exact ⟨rfl, rfl⟩

/-- Explicit quadrant-3 coordinates `(A sin ρ, -A cos ρ)` for `i = 3`. -/
theorem circularGroupPoint_three (A ρ : ℝ) :
    circularGroupPoint A ρ 3 0 = A * Real.sin ρ ∧
      circularGroupPoint A ρ 3 1 = -(A * Real.cos ρ) := by
  rw [circularGroupPoint_coord_zero, circularGroupPoint_coord_one]
  have hangle : ρ + ((3 : Fin 4) : ℝ) * (Real.pi / 2) = (ρ + Real.pi) + Real.pi / 2 := by
    norm_num
    ring
  rw [hangle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
  exact ⟨by ring, by ring⟩

/-- Every `circularGroupPoint A ρ i` lies on the circle `x^2 + y^2 = A^2`. -/
theorem circularGroupPoint_sq_add_sq (A ρ : ℝ) (i : Fin 4) :
    circularGroupPoint A ρ i 0 ^ 2 + circularGroupPoint A ρ i 1 ^ 2 = A ^ 2 := by
  simp only [circularGroupPoint_coord_zero, circularGroupPoint_coord_one]
  calc
    (A * Real.cos (ρ + (i : ℝ) * (Real.pi / 2))) ^ 2 +
        (A * Real.sin (ρ + (i : ℝ) * (Real.pi / 2))) ^ 2
      = A ^ 2 * (Real.cos (ρ + (i : ℝ) * (Real.pi / 2)) ^ 2 +
          Real.sin (ρ + (i : ℝ) * (Real.pi / 2)) ^ 2) := by ring
    _ = A ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Optimal `4K`-antenna circular position family partitioning the antennas into `K` four-element
rotationally symmetric boundary groups parameterized by `ρ : Fin K → ℝ`. -/
noncomputable def circularOptimalAPV {K : ℕ} (A : ℝ) (ρ : Fin K → ℝ) (n : Fin (4 * K)) :
    EuclideanSpace ℝ (Fin 2) :=
  circularGroupPoint A (ρ ⟨n.val / 4, Nat.div_lt_of_lt_mul (by linarith [n.isLt])⟩)
    ⟨n.val % 4, Nat.mod_lt _ (by norm_num)⟩

theorem circularOptimalAPV_def {K : ℕ} (A : ℝ) (ρ : Fin K → ℝ) :
    circularOptimalAPV A ρ =
      fun n ↦
        circularGroupPoint A (ρ ⟨n.val / 4, Nat.div_lt_of_lt_mul (by linarith [n.isLt])⟩)
          ⟨n.val % 4, Nat.mod_lt _ (by norm_num)⟩ := by rfl

theorem circularOptimalAPV_apply {K : ℕ} (A : ℝ) (ρ : Fin K → ℝ) (n : Fin (4 * K)) :
    circularOptimalAPV A ρ n =
      circularGroupPoint A (ρ ⟨n.val / 4, Nat.div_lt_of_lt_mul (by linarith [n.isLt])⟩)
        ⟨n.val % 4, Nat.mod_lt _ (by norm_num)⟩ := by rfl

/-- Evaluating `circularOptimalAPV` at block-offset index `4 * k + i` recovers
`circularGroupPoint A (ρ k) i`. -/
theorem circularOptimalAPV_mul_add {K : ℕ} (A : ℝ) (ρ : Fin K → ℝ) (k : Fin K) (i : Fin 4) :
    circularOptimalAPV A ρ ⟨4 * k.val + i.val, by omega⟩ = circularGroupPoint A (ρ k) i := by
  rw [circularOptimalAPV_apply]
  have hdiv : (4 * k.val + i.val) / 4 = k.val := by omega
  have hmod : (4 * k.val + i.val) % 4 = i.val := by omega
  congr 1
  · congr 1
    exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Angular admissibility conditions on the `K` first-quadrant rotation angles `ρ` ensuring
minimum chord distance `D` around the boundary circle of radius `A`. -/
def IsValidCircularAngles {K : ℕ} (A D : ℝ) (ρ : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ ρ k ∧ ρ k ≤ Real.pi / 2) ∧
    StrictMono ρ ∧
    (∀ i j : Fin K, i.val + 1 = j.val → 2 * Real.arcsin (D / (2 * A)) ≤ ρ j - ρ i) ∧
    ∀ hK : 0 < K,
      2 * Real.arcsin (D / (2 * A)) ≤
        ρ ⟨0, hK⟩ - ρ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ + Real.pi / 2

theorem isValidCircularAngles_def {K : ℕ} (A D : ℝ) (ρ : Fin K → ℝ) :
    IsValidCircularAngles A D ρ =
      ((∀ k : Fin K, 0 ≤ ρ k ∧ ρ k ≤ Real.pi / 2) ∧
        StrictMono ρ ∧
        (∀ i j : Fin K, i.val + 1 = j.val → 2 * Real.arcsin (D / (2 * A)) ≤ ρ j - ρ i) ∧
        ∀ hK : 0 < K,
          2 * Real.arcsin (D / (2 * A)) ≤
            ρ ⟨0, hK⟩ - ρ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ + Real.pi / 2) := by rfl

@[simp]
theorem isValidCircularAngles_iff {K : ℕ} (A D : ℝ) (ρ : Fin K → ℝ) :
    IsValidCircularAngles A D ρ ↔
      (∀ k : Fin K, 0 ≤ ρ k ∧ ρ k ≤ Real.pi / 2) ∧
        StrictMono ρ ∧
        (∀ i j : Fin K, i.val + 1 = j.val → 2 * Real.arcsin (D / (2 * A)) ≤ ρ j - ρ i) ∧
        ∀ hK : 0 < K,
          2 * Real.arcsin (D / (2 * A)) ≤
            ρ ⟨0, hK⟩ - ρ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ + Real.pi / 2 := by rfl

/-- Inter-antenna grid spacing `A / (⌈√N⌉ - 1)` for the full-aperture 2D uniform planar array
benchmark (UPAF). -/
noncomputable def upafSpacing (N : ℕ) (A : ℝ) : ℝ :=
  A / ((⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) - 1)

theorem upafSpacing_def :
    upafSpacing = fun (N : ℕ) (A : ℝ) ↦ A / ((⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) - 1) := by rfl

@[simp]
theorem upafSpacing_apply (N : ℕ) (A : ℝ) :
    upafSpacing N A = A / ((⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) - 1) := by rfl

/-- For a square antenna count `N = M * M`, `upafSpacing (M * M) A = A / (M - 1)`. -/
theorem upafSpacing_mul_self (M : ℕ) (A : ℝ) :
    upafSpacing (M * M) A = A / ((M : ℝ) - 1) := by
  rw [upafSpacing_apply, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg M), Nat.ceil_natCast]

/-- Benchmark `M × M` uniform planar array centered at the origin with half-wavelength spacing
`λ / 2` along both axes (UPAH). -/
noncomputable def upahAPV (M : ℕ) (lam : ℝ) (n : Fin (M * M)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(((n.val / M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * (lam / 2),
      (((n.val % M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * (lam / 2)]

theorem upahAPV_def (M : ℕ) (lam : ℝ) :
    upahAPV M lam =
      fun n ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![(((n.val / M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * (lam / 2),
            (((n.val % M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * (lam / 2)] := by rfl

@[simp]
theorem upahAPV_apply (M : ℕ) (lam : ℝ) (n : Fin (M * M)) (c : Fin 2) :
    upahAPV M lam n c =
      (![(((n.val / M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * (lam / 2),
        (((n.val % M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * (lam / 2)] : Fin 2 → ℝ) c := by rfl

/-- Benchmark `M × M` uniform planar array centered at the origin with full-aperture spacing
`upafSpacing (M * M) A` inside `squareRegion A` (UPAF). -/
noncomputable def upafAPV (M : ℕ) (A : ℝ) (n : Fin (M * M)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(((n.val / M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * upafSpacing (M * M) A,
      (((n.val % M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * upafSpacing (M * M) A]

theorem upafAPV_def (M : ℕ) (A : ℝ) :
    upafAPV M A =
      fun n ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![(((n.val / M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * upafSpacing (M * M) A,
            (((n.val % M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * upafSpacing (M * M) A] := by rfl

@[simp]
theorem upafAPV_apply (M : ℕ) (A : ℝ) (n : Fin (M * M)) (c : Fin 2) :
    upafAPV M A n c =
      (![(((n.val / M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * upafSpacing (M * M) A,
        (((n.val % M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * upafSpacing (M * M) A] : Fin 2 → ℝ) c := by
  rfl

private lemma centered_grid_coord_abs_le {M k : ℕ} {A : ℝ} (hA : 0 ≤ A) (hk : k < M) :
    |((k : ℝ) - ((M : ℝ) - 1) / 2) * (A / ((M : ℝ) - 1))| ≤ A / 2 := by
  have hMpos : 1 ≤ M := by omega
  rcases eq_or_lt_of_le hMpos with rfl | hM2
  · have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.cast_one, Nat.cast_zero, sub_self, zero_div, zero_mul, abs_zero]
    linarith
  · have hMsub : (0 : ℝ) < (M : ℝ) - 1 := by
      have h1M : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM2
      linarith
    have hk_le : (k : ℝ) ≤ (M : ℝ) - 1 := by
      have hk1 : k + 1 ≤ M := hk
      have hk1' : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk1
      linarith
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have habs : |(k : ℝ) - ((M : ℝ) - 1) / 2| ≤ ((M : ℝ) - 1) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hspac_nonneg : 0 ≤ A / ((M : ℝ) - 1) := div_nonneg hA hMsub.le
    rw [abs_mul, abs_of_nonneg hspac_nonneg]
    calc
      |(k : ℝ) - ((M : ℝ) - 1) / 2| * (A / ((M : ℝ) - 1))
        ≤ (((M : ℝ) - 1) / 2) * (A / ((M : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right habs hspac_nonneg
      _ = A / 2 := by field_simp [hMsub.ne']

/-- Every antenna of the full-aperture benchmark array `upafAPV M A` lies inside `squareRegion A`
whenever `0 ≤ A`. -/
theorem upafAPV_mem_squareRegion (M : ℕ) {A : ℝ} (hA : 0 ≤ A) (n : Fin (M * M)) :
    upafAPV M A n ∈ squareRegion A := by
  have hM : 0 < M := by
    by_contra h
    simp only [not_lt, Nat.le_zero] at h
    subst h
    exact Nat.not_lt_zero _ n.isLt
  rw [mem_squareRegion_iff]
  simp only [upafAPV_apply, Matrix.cons_val_zero, Matrix.cons_val_one, upafSpacing_mul_self]
  exact ⟨centered_grid_coord_abs_le hA (Nat.div_lt_of_lt_mul (by linarith [n.isLt])),
    centered_grid_coord_abs_le hA (Nat.mod_lt _ hM)⟩

end Papers.arxiv_2405_01215
