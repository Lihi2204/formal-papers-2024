module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanz Martin Cheng, Tapio Helin,
   Ville-Petteri Manninen, Timo Holopainen, Juha Jokinen, Samu Sorvari, Andreas Rupp, "Recovery
   of transversely-isotropic elastic material parameters in induction motor rotors",
   arXiv:2405.06388 (v1), https://arxiv.org/abs/2405.06388v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Least-Squares Parameter Recovery, Multiplicative Gaussian MLE, and Ensemble Kalman Inversion

Formalizes the finite-dimensional inverse eigenvalue recovery algorithms, statistical likelihood
models, ensemble Kalman inversion updates, iterative Tikhonov variational characterizations, and
termination and relative-error criteria from Sections 3.1, 3.2, and 4.3 of `arXiv:2405.06388v1`
under standard Lean axioms.

All definitions and theorems are formulated over general parameter dimension `d : ℕ`, spectral
observation dimension `N : ℕ`, and ensemble size `J : ℕ`, with explicit specializations to the
rotor parameter dimension `d = 5` and observed mode count `N = 7` (three bending mode pairs plus
one torsional mode).

## Main declarations

- **Noiseless least-squares minimization**:
  `leastSquaresCost`, `leastSquaresCost_eq_norm_sq`, `leastSquaresCost_nonneg`,
  `leastSquaresCost_eq_zero_iff`, `isMinOn_leastSquaresCost_univ`,
  `unique_isMinOn_leastSquaresCost_of_injOn`.
- **Multiplicative Gaussian noise model and maximum likelihood estimation**:
  `multNoisyObs`, `hasLaw_multNoisyObs`, `map_multNoisyObs_eq_gaussianReal`,
  `multNoiseLikelihood`, `paperApproxCost`, `repairedMleCost`, `multNoiseLikelihood_pos`,
  `neg_log_multNoiseLikelihood`, `isMaxOn_multNoiseLikelihood_iff_isMinOn_repairedMleCost`,
  `isMinOn_paperApproxCost_rayleigh`, `isMaxOn_multNoiseLikelihood_rayleigh`,
  `paperApproxCost_minimizer_ne_mle`, `not_isMaxOn_multNoiseLikelihood_of_isMinOn_paperApproxCost`,
  `rotor_five_seven_paperApproxCost_not_mle`, `mle_rayleigh_noiseless_consistency`.
- **Ensemble Kalman inversion update and subspace invariance**:
  `ensembleMean`, `sampleCovPG`, `sampleCovGG`, `sampleCovPP`, `multNoiseCov`,
  `posSemidef_multNoiseCov`, `posDef_multNoiseCov`, `posSemidef_sampleCovPP`,
  `posSemidef_sampleCovGG`, `posDef_sampleCovGG_add_smul`, `isUnit_sampleCovGG_add_smul`,
  `ekiStep`, `ekiTrajectory`, `ensembleSpan`, `ekiStep_sub_mem_centered_span`,
  `ensembleSpan_ekiStep_le`, `ensembleSpan_ekiTrajectory_le`, `ekiTrajectory_mem_ensembleSpan`,
  `ensembleMean_ekiTrajectory_mem_ensembleSpan`.
- **Iterative Tikhonov variational optimality and linearized EKI moment bridges**:
  `weightedNormSq`, `weightedNormSq_eq_dotProduct_posSemidefRpow`,
  `weightedNormSq_eq_dotProduct_inv`, `ekiTikhonovObjective`, `ekiTikhonovMeanStep`,
  `ekiTikhonovCovStep`, `ekiTikhonovCovStep_eq_kalmanMeasUpdateCov`,
  `posSemidef_ekiTikhonovCovStep`, `posDef_ekiTikhonovCovStep`,
  `unique_isMinOn_ekiTikhonovObjective_range`, `unique_isMinOn_ekiTikhonovObjective_univ`,
  `half_minimizer_ne_ekiTikhonovMeanStep`, `rotor_five_seven_half_minimizer_ne_ekiTikhonovMeanStep`,
  `ensembleMean_ekiStep_linearized`, `ekiPopulationMean_and_cov_linearized`.
- **Stopping criteria, discrepancy principle, and parameter relative error**:
  `ekiRelChange`, `ekiRelChangeNorm`, `ekiNormalizedSpreadVar`, `SatisfiesNoiselessStopping`,
  `paramRelError`, `paramRelError_nonneg`, `paramRelError_eq_zero_iff`,
  `SatisfiesDiscrepancyPrinciple`, `satisfiesDiscrepancyPrinciple_iff_norm_le`,
  `weightedNormSq_multNoiseCov`, `satisfiesDiscrepancyPrinciple_true_param`,
  `eventually_tau_discrepancyPrinciple_of_tendsto`.

## Source correspondence

All references below correspond to compiled sections and equations in
`numerical_methods.tex` (`arXiv:2405.06388v1`):

- Section 3.1 (line 16):
  noiseless least-squares cost `leastSquaresCost` and unique neighborhood minimizer under local
  injectivity (`unique_isMinOn_leastSquaresCost_of_injOn`).
- Section 3.1 (Eq. (3.2), lines 27–32):
  multiplicative Gaussian noise law `map_multNoisyObs_eq_gaussianReal`, Gaussian likelihood
  `multNoiseLikelihood`, printed cost `paperApproxCost`, exact negative log-likelihood cost
  `repairedMleCost`, equivalence `isMaxOn_multNoiseLikelihood_iff_isMinOn_repairedMleCost`, and
  noise-level scaling bound `mle_rayleigh_noiseless_consistency`.
- Section 3.2 (lines 45–73, 86–88):
  ensemble mean `ensembleMean`, sample covariances `sampleCovGG`, `sampleCovPG`, `sampleCovPP`,
  diagonal multiplicative noise covariance `multNoiseCov`, single-step and multi-step updates
  `ekiStep` and `ekiTrajectory`, and initial-ensemble subspace invariance `ensembleSpan_ekiStep_le`
  and `ekiTrajectory_mem_ensembleSpan`.
- Section 3.2 (Eq. (3.3), lines 74–87):
  weighted quadratic norm `weightedNormSq`, Tikhonov functional `ekiTikhonovObjective`, posterior
  mean and covariance updates `ekiTikhonovMeanStep` and `ekiTikhonovCovStep`, unique global and
  rank-deficient subspace variational optimality (`unique_isMinOn_ekiTikhonovObjective_univ`,
  `unique_isMinOn_ekiTikhonovObjective_range`), and sample/population linearized moment bridges
  (`ensembleMean_ekiStep_linearized`, `ekiPopulationMean_and_cov_linearized`).
- Section 3.2 (Eq. (3.5), lines 90–101) and Section 4.3 (line 313):
  noiseless stopping criteria `ekiRelChange`, `SatisfiesNoiselessStopping`, discrepancy principle
  `SatisfiesDiscrepancyPrinciple`, and parameter relative error `paramRelError` ($E_r$).

## Formalization Notes

Three clarifications and typographical repairs for `numerical_methods.tex`
(`arXiv:2405.06388v1`) are documented with exact counterexamples and sharp theorems:

1. **Missing factor of $2$ in the denominator of Eq. (3.2) (line 29)**:
   For independent observations $\Lambda_i^\delta \mid \Lambda_i \sim \mathcal{N}(\Lambda_i,
   \Lambda_i^2 \delta^2)$ with $\Lambda_i = f(\mathbf{p})_i > 0$ and $\delta > 0$, the negative
   log-likelihood equals $\sum_{i=1}^N \left(\frac{(f(\mathbf{p})_i - \Lambda_i^\delta)^2}{2
   f(\mathbf{p})_i^2 \delta^2} + \log f(\mathbf{p})_i\right) + \frac{N}{2}\log(2\pi\delta^2)$
   (`neg_log_multNoiseLikelihood`), whereas Eq. (3.2) omits the factor $2$ in the denominator of
   the quadratic term. On linear Rayleigh-quotient eigenvalue scalings $f(\mathbf{p})_i = c_i p_0$
   ($c_i > 0$), `not_isMaxOn_multNoiseLikelihood_of_isMinOn_paperApproxCost` and
   `rotor_five_seven_paperApproxCost_not_mle` prove that no minimizer of `paperApproxCost`
   maximizes `multNoiseLikelihood`.
2. **Misplaced prefactor $\frac{1}{2}$ outside $\mathrm{argmin}$ in Eq. (3.3) (line 78)**:
   The first line of Eq. (3.3) writes
   $m_{n+1} = \frac{1}{2}\mathrm{argmin}_{\mathbf{p} \in S_0}\{\dots\}$, placing $\frac{1}{2}$
   outside $\mathrm{argmin}$ rather than inside the objective functional. Multiplying the
   objective by $\frac{1}{2}$ leaves its unique minimizer equal to the Kalman update
   (`unique_isMinOn_half_ekiTikhonovObjective_univ`), whereas multiplying the minimizer itself by
   $\frac{1}{2}$ disagrees whenever $\bm{\Lambda}^\delta = f_n$ and $m_n \neq 0$
   (`half_minimizer_ne_ekiTikhonovMeanStep`,
   `rotor_five_seven_half_minimizer_ne_ekiTikhonovMeanStep`).
3. **Discrepancy-principle noise vector and noiseless variance convention (Section 3.2, lines
   94–100)**:
   Eq. (3.5) writes $\|\Gamma^{-1/2}\bm{\zeta}\|$ on the right-hand side; since $\Gamma =
   \mathrm{diag}(\Lambda_i^2\delta^2)$ scales with $\Lambda_i$, `SatisfiesDiscrepancyPrinciple`
   parameterizes the noise residual vector explicitly as `noiseVec` (matching
   $\bm{\Lambda}^\delta - \bm{\Lambda}$ in `satisfiesDiscrepancyPrinciple_true_param`), and
   `ekiNormalizedSpreadVar` uses the sample $(J - 1)^{-1}$ normalization for the relative spread
   variance.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2405_06388

/-! ### Section 1: Noiseless Least-Squares Minimization -/

/-- Noiseless least-squares cost functional $\sum_{i=1}^N (f(\mathbf{p})_i - \Lambda_i)^2$. -/
def leastSquaresCost {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Λ : Fin N → ℝ) (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, (f p i - Λ i) ^ 2
/-- Definitional unfolding of `leastSquaresCost f Λ p`. -/
lemma leastSquaresCost_def {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Λ : Fin N → ℝ) (p : Fin d → ℝ) :
    leastSquaresCost f Λ p = ∑ i : Fin N, (f p i - Λ i) ^ 2 := by rfl
/-- At exact noise-free spectral data `Λ = f p`, the least-squares cost vanishes. -/
@[simp, grind =] lemma leastSquaresCost_self {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (p : Fin d → ℝ) : leastSquaresCost f (f p) p = 0 := by simp [leastSquaresCost]
/-- Equivalence between `leastSquaresCost f Λ p` and $\|f(\mathbf{p}) - \bm{\Lambda}\|_2^2$. -/
theorem leastSquaresCost_eq_norm_sq {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Λ : Fin N → ℝ) (p : Fin d → ℝ) :
    leastSquaresCost f Λ p = ‖WithLp.toLp 2 (f p - Λ)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, leastSquaresCost]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
/-- Nonnegativity of `leastSquaresCost`. -/
theorem leastSquaresCost_nonneg {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Λ : Fin N → ℝ) (p : Fin d → ℝ) : 0 ≤ leastSquaresCost f Λ p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `leastSquaresCost f Λ p` vanishes if and only if `f p = Λ`. -/
@[simp, grind =] theorem leastSquaresCost_eq_zero_iff {d N : ℕ}
    (f : (Fin d → ℝ) → (Fin N → ℝ)) (Λ : Fin N → ℝ) (p : Fin d → ℝ) :
    leastSquaresCost f Λ p = 0 ↔ f p = Λ := by
  rw [leastSquaresCost, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero, funext_iff]
/-- Any ground-truth parameter `pTrue` globally minimizes `leastSquaresCost f (f pTrue)`. -/
theorem isMinOn_leastSquaresCost_univ {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (pTrue : Fin d → ℝ) : IsMinOn (leastSquaresCost f (f pTrue)) Set.univ pTrue := by
  intro p _; simpa [leastSquaresCost_self] using leastSquaresCost_nonneg f (f pTrue) p
/-- On any region `U` where `f` is injective, `pTrue ∈ U` is the unique minimizer of
`leastSquaresCost f (f pTrue)` on `U`. -/
theorem unique_isMinOn_leastSquaresCost_of_injOn {d N : ℕ}
    {f : (Fin d → ℝ) → (Fin N → ℝ)} {U : Set (Fin d → ℝ)} {pTrue : Fin d → ℝ}
    (hinj : Set.InjOn f U) (hpTrue : pTrue ∈ U) :
    IsMinOn (leastSquaresCost f (f pTrue)) U pTrue ∧
      ∀ p ∈ U, IsMinOn (leastSquaresCost f (f pTrue)) U p → p = pTrue := by
  refine ⟨fun p _ ↦ (isMinOn_leastSquaresCost_univ f pTrue) (Set.mem_univ p), fun p hp hmin ↦ ?_⟩
  have hle : leastSquaresCost f (f pTrue) p ≤ 0 := by
    simpa [leastSquaresCost_self] using hmin hpTrue
  exact hinj hp hpTrue ((leastSquaresCost_eq_zero_iff f (f pTrue) p).mp
    (le_antisymm hle (leastSquaresCost_nonneg f (f pTrue) p)))
/-! ### Section 2: Multiplicative Gaussian Noise Model and Repaired MLE -/
/-- Multiplicative noisy spectral measurement $\Lambda^\delta = (1 + \zeta)\Lambda$. -/
def multNoisyObs (Λ ζ : ℝ) : ℝ := (1 + ζ) * Λ
/-- Definitional unfolding of `multNoisyObs Λ ζ`. -/
lemma multNoisyObs_def (Λ ζ : ℝ) : multNoisyObs Λ ζ = (1 + ζ) * Λ := by rfl
/-- Zero multiplicative noise perturbation leaves the clean eigenvalue unchanged. -/
@[simp, grind =] lemma multNoisyObs_zero (Λ : ℝ) : multNoisyObs Λ 0 = Λ := by simp [multNoisyObs]
/-- Additive-perturbation form $(1 + \zeta)\Lambda = \Lambda + \Lambda\zeta$ of `multNoisyObs`. -/
lemma multNoisyObs_eq_add (Λ ζ : ℝ) : multNoisyObs Λ ζ = Λ + Λ * ζ := by unfold multNoisyObs; ring
/-- If $\zeta$ has Gaussian law $\mathcal{N}(0, \delta^2)$ under `P`, then `(1 + ζ) * Λ` has
Gaussian law $\mathcal{N}(\Lambda, \Lambda^2 \delta^2)$. -/
theorem hasLaw_multNoisyObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : Ω → ℝ} (Λ δ : ℝ)
    (hζ : HasLaw ζ (gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩) P) :
    HasLaw (fun ω ↦ multNoisyObs Λ (ζ ω))
      (gaussianReal Λ ⟨Λ ^ 2 * δ ^ 2, mul_nonneg (sq_nonneg Λ) (sq_nonneg δ)⟩) P := by
  have hmul := gaussianReal_const_mul hζ Λ
  have hadd := gaussianReal_const_add hmul Λ
  have hmean : Λ * 0 + Λ = Λ := by ring
  have hvar : (NNReal.mk (Λ ^ 2) (sq_nonneg Λ) * ⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) =
      ⟨Λ ^ 2 * δ ^ 2, mul_nonneg (sq_nonneg Λ) (sq_nonneg δ)⟩ := by ext; rfl
  rw [hmean, hvar] at hadd
  simpa only [multNoisyObs_eq_add] using hadd
/-- Pushforward measure formulation of the multiplicative Gaussian observation law. -/
theorem map_multNoisyObs_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ζ : Ω → ℝ} (Λ δ : ℝ) (hζ : AEMeasurable ζ P)
    (hmap : Measure.map ζ P = gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩) :
    Measure.map (fun ω ↦ multNoisyObs Λ (ζ ω)) P =
      gaussianReal Λ ⟨Λ ^ 2 * δ ^ 2, mul_nonneg (sq_nonneg Λ) (sq_nonneg δ)⟩ :=
  (hasLaw_multNoisyObs Λ δ ⟨hζ, hmap⟩).map_eq
/-- Joint Gaussian likelihood $\prod_{i=1}^N p_{\mathcal{N}(f(\mathbf{p})_i, f(\mathbf{p})_i^2
\delta^2)}(\Lambda_i^\delta)$ under independent multiplicative normal measurement noise. -/
noncomputable def multNoiseLikelihood {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (δ : ℝ) (Λδ : Fin N → ℝ) (p : Fin d → ℝ) : ℝ :=
  ∏ i : Fin N,
    gaussianPDFReal (f p i) ⟨(f p i) ^ 2 * δ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ (Λδ i)
/-- Definitional unfolding of `multNoiseLikelihood f δ Λδ p`. -/
lemma multNoiseLikelihood_def {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (δ : ℝ) (Λδ : Fin N → ℝ) (p : Fin d → ℝ) :
    multNoiseLikelihood f δ Λδ p =
      ∏ i : Fin N, gaussianPDFReal (f p i)
        ⟨(f p i) ^ 2 * δ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ (Λδ i) := by rfl
/-- Printed approximate noisy cost functional omitting the factor $2$ in the denominator. -/
noncomputable def paperApproxCost {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (δ : ℝ) (Λδ : Fin N → ℝ) (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, ((f p i - Λδ i) ^ 2 / ((f p i) ^ 2 * δ ^ 2) + Real.log (f p i))
/-- Definitional unfolding of `paperApproxCost f δ Λδ p`. -/
lemma paperApproxCost_def {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (δ : ℝ) (Λδ : Fin N → ℝ) (p : Fin d → ℝ) :
    paperApproxCost f δ Λδ p =
      ∑ i : Fin N, ((f p i - Λδ i) ^ 2 / ((f p i) ^ 2 * δ ^ 2) + Real.log (f p i)) := by rfl
/-- Repaired exact Gaussian negative log-likelihood objective up to an additive constant. -/
noncomputable def repairedMleCost {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (δ : ℝ) (Λδ : Fin N → ℝ) (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, ((f p i - Λδ i) ^ 2 / (2 * (f p i) ^ 2 * δ ^ 2) + Real.log (f p i))
/-- Definitional unfolding of `repairedMleCost f δ Λδ p`. -/
lemma repairedMleCost_def {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (δ : ℝ) (Λδ : Fin N → ℝ) (p : Fin d → ℝ) :
    repairedMleCost f δ Λδ p =
      ∑ i : Fin N, ((f p i - Λδ i) ^ 2 / (2 * (f p i) ^ 2 * δ ^ 2) + Real.log (f p i)) := by rfl
private lemma var_nnreal_ne_zero {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    (⟨μ ^ 2 * δ ^ 2, mul_nonneg (sq_nonneg μ) (sq_nonneg δ)⟩ : ℝ≥0) ≠ 0 := by
  intro h; exact (mul_pos (sq_pos_of_pos hμ) (sq_pos_of_pos hδ)).ne' (congrArg NNReal.toReal h)
private lemma neg_log_gaussianPDFReal_mult {μ δ y : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    -Real.log (gaussianPDFReal μ ⟨μ ^ 2 * δ ^ 2, mul_nonneg (sq_nonneg μ) (sq_nonneg δ)⟩ y) =
      ((μ - y) ^ 2 / (2 * μ ^ 2 * δ ^ 2) + Real.log μ) +
        1 / 2 * Real.log (2 * Real.pi * δ ^ 2) := by
  unfold gaussianPDFReal
  change -Real.log ((Real.sqrt (2 * Real.pi * (μ ^ 2 * δ ^ 2)))⁻¹ *
    Real.exp (-(y - μ) ^ 2 / (2 * (μ ^ 2 * δ ^ 2)))) = _
  have hpiδ : 0 < 2 * Real.pi * δ ^ 2 := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * (μ ^ 2 * δ ^ 2)) =
      Real.sqrt (2 * Real.pi * δ ^ 2) * μ := by
    rw [show 2 * Real.pi * (μ ^ 2 * δ ^ 2) = (2 * Real.pi * δ ^ 2) * μ ^ 2 by ring,
      Real.sqrt_mul hpiδ.le, Real.sqrt_sq hμ.le]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * δ ^ 2) := Real.sqrt_pos.mpr hpiδ
  rw [hsqrt, Real.log_mul (inv_ne_zero (mul_pos hsqrt_pos hμ).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_mul hsqrt_pos.ne' hμ.ne', Real.log_sqrt hpiδ.le, Real.log_exp]
  rw [show -(y - μ) ^ 2 / (2 * (μ ^ 2 * δ ^ 2)) = -((μ - y) ^ 2 / (2 * μ ^ 2 * δ ^ 2)) by ring]
  ring

/-- Strict positivity of `multNoiseLikelihood` when `0 < δ` and `∀ i, 0 < f p i`. -/
theorem multNoiseLikelihood_pos {d N : ℕ} {f : (Fin d → ℝ) → (Fin N → ℝ)}
    {δ : ℝ} (Λδ : Fin N → ℝ) {p : Fin d → ℝ}
    (hδ : 0 < δ) (hf : ∀ i : Fin N, 0 < f p i) :
    0 < multNoiseLikelihood f δ Λδ p :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos (f p i) _ (Λδ i) (var_nnreal_ne_zero (hf i) hδ)

/-- Exact negative log-likelihood decomposition for multiplicative Gaussian noise. -/
theorem neg_log_multNoiseLikelihood {d N : ℕ} {f : (Fin d → ℝ) → (Fin N → ℝ)}
    {δ : ℝ} (Λδ : Fin N → ℝ) {p : Fin d → ℝ}
    (hδ : 0 < δ) (hf : ∀ i : Fin N, 0 < f p i) :
    -Real.log (multNoiseLikelihood f δ Λδ p) =
      repairedMleCost f δ Λδ p + (N : ℝ) / 2 * Real.log (2 * Real.pi * δ ^ 2) := by
  rw [multNoiseLikelihood, Real.log_prod fun i _ ↦
    (gaussianPDFReal_pos (f p i) _ (Λδ i) (var_nnreal_ne_zero (hf i) hδ)).ne',
    ← Finset.sum_neg_distrib]
  have hsum : ∑ i : Fin N, -Real.log (gaussianPDFReal (f p i)
        ⟨(f p i) ^ 2 * δ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ (Λδ i)) =
      ∑ i : Fin N, (((f p i - Λδ i) ^ 2 / (2 * (f p i) ^ 2 * δ ^ 2) + Real.log (f p i)) +
        1 / 2 * Real.log (2 * Real.pi * δ ^ 2)) :=
    Finset.sum_congr rfl fun i _ ↦ neg_log_gaussianPDFReal_mult (hf i) hδ
  rw [hsum, Finset.sum_add_distrib, repairedMleCost, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Repaired maximum-likelihood equivalence on `S ⊆ {p | ∀ i, 0 < f p i}` for `0 < δ`. -/
theorem isMaxOn_multNoiseLikelihood_iff_isMinOn_repairedMleCost {d N : ℕ}
    {f : (Fin d → ℝ) → (Fin N → ℝ)} {δ : ℝ} (Λδ : Fin N → ℝ)
    {S : Set (Fin d → ℝ)} {pStar : Fin d → ℝ}
    (hS : S ⊆ {p : Fin d → ℝ | ∀ i : Fin N, 0 < f p i}) (hpStar : pStar ∈ S) (hδ : 0 < δ) :
    IsMaxOn (multNoiseLikelihood f δ Λδ) S pStar ↔
      IsMinOn (repairedMleCost f δ Λδ) S pStar := by
  have hposStar : 0 < multNoiseLikelihood f δ Λδ pStar :=
    multNoiseLikelihood_pos Λδ hδ (hS hpStar)
  have hlogStar := neg_log_multNoiseLikelihood Λδ hδ (hS hpStar)
  constructor
  · intro hmax p hp
    have hposP := multNoiseLikelihood_pos Λδ hδ (hS hp)
    have hlogP := neg_log_multNoiseLikelihood Λδ hδ (hS hp)
    have hle := (Real.log_le_log_iff hposP hposStar).mpr (hmax hp)
    change repairedMleCost f δ Λδ pStar ≤ repairedMleCost f δ Λδ p
    linarith
  · intro hmin p hp
    have hposP := multNoiseLikelihood_pos Λδ hδ (hS hp)
    have hlogP := neg_log_multNoiseLikelihood Λδ hδ (hS hp)
    have hle : repairedMleCost f δ Λδ pStar ≤ repairedMleCost f δ Λδ p := hmin hp
    exact (Real.log_le_log_iff hposP hposStar).mp (by linarith)

/-! #### Scalar Profile & Rayleigh-Scaling Counterexample for the Printed Cost -/

private noncomputable def scaledLogQuadProfile (a y u : ℝ) : ℝ :=
  (u - y) ^ 2 / (a * u ^ 2) + Real.log u
private noncomputable def scaledLogQuadMinimizer (a y : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 2 * a)) / a * y

private lemma scaledLogQuadMinimizer_pos {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    0 < scaledLogQuadMinimizer a y := by
  unfold scaledLogQuadMinimizer
  have hs : 1 < Real.sqrt (1 + 2 * a) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 2 * a) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hnum : 0 < -1 + Real.sqrt (1 + 2 * a) := by linarith
  positivity

private lemma scaledLogQuadProfile_diff_identity {a y u : ℝ}
    (ha : 0 < a) (hy : 0 < y) (hu : 0 < u) :
    let u₀ := scaledLogQuadMinimizer a y
    let t := y / u
    let t₀ := y / u₀
    scaledLogQuadProfile a y u - scaledLogQuadProfile a y u₀ =
      (t - t₀) ^ 2 / a + (t / t₀ - 1 - Real.log (t / t₀)) := by
  intro u₀ t t₀
  have hu₀ : 0 < u₀ := scaledLogQuadMinimizer_pos ha hy
  have ht : 0 < t := div_pos hy hu
  have ht₀ : 0 < t₀ := div_pos hy hu₀
  set s := Real.sqrt (1 + 2 * a)
  have hs_pos : 1 < s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 2 * a) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hs_sq : s ^ 2 = 1 + 2 * a := Real.sq_sqrt (by linarith)
  have ht₀_val : t₀ = (s + 1) / 2 := by
    dsimp [t₀, u₀, scaledLogQuadMinimizer]
    have hsm1 : -1 + s ≠ 0 := by linarith
    have hnum : y / ((-1 + s) / a * y) = a / (-1 + s) := by field_simp [hy.ne', ha.ne', hsm1]
    rw [hnum, div_eq_div_iff hsm1 two_ne_zero]
    nlinarith [hs_sq]
  have ht₀_quad : 2 * t₀ ^ 2 - 2 * t₀ - a = 0 := by rw [ht₀_val]; nlinarith [hs_sq]
  have hlog_diff : Real.log u - Real.log u₀ = -Real.log (t / t₀) := by
    have hdiv : t / t₀ = u₀ / u := by dsimp [t, t₀]; field_simp [hy.ne', hu.ne', hu₀.ne']
    rw [hdiv, Real.log_div hu₀.ne' hu.ne']; ring
  have hfrac_u : (u - y) ^ 2 / (a * u ^ 2) = (1 - t) ^ 2 / a := by
    dsimp [t]; field_simp [ha.ne', hu.ne']
  have hfrac_u₀ : (u₀ - y) ^ 2 / (a * u₀ ^ 2) = (1 - t₀) ^ 2 / a := by
    dsimp [t₀]; field_simp [ha.ne', hu₀.ne']
  unfold scaledLogQuadProfile
  have halg : (1 - t) ^ 2 / a - (1 - t₀) ^ 2 / a = (t - t₀) ^ 2 / a + (t / t₀ - 1) := by
    field_simp [ha.ne', ht₀.ne']; nlinarith [ht₀_quad]
  linarith [hfrac_u, hfrac_u₀, hlog_diff, halg]

private lemma scaledLogQuadProfile_min_and_unique {a y u : ℝ}
    (ha : 0 < a) (hy : 0 < y) (hu : 0 < u) :
    scaledLogQuadProfile a y (scaledLogQuadMinimizer a y) ≤ scaledLogQuadProfile a y u ∧
      (scaledLogQuadProfile a y u ≤ scaledLogQuadProfile a y (scaledLogQuadMinimizer a y) →
        u = scaledLogQuadMinimizer a y) := by
  set u₀ := scaledLogQuadMinimizer a y
  have hu₀ : 0 < u₀ := scaledLogQuadMinimizer_pos ha hy
  set t := y / u; set t₀ := y / u₀
  have hid := scaledLogQuadProfile_diff_identity ha hy hu
  have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hy hu) (div_pos hy hu₀))
  have hsq : 0 ≤ (t - t₀) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
  refine ⟨by linarith, fun hle ↦ ?_⟩
  have hsq_zero : (t - t₀) ^ 2 / a ≤ 0 := by linarith
  have ht_eq : t = t₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp (le_antisymm hsq_zero hsq)).resolve_right ha.ne'))
  exact (mul_right_inj' hy.ne').mp ((div_eq_div_iff hu.ne' hu₀.ne').mp ht_eq).symm

private lemma paperApproxCost_eq_rayleigh {d N : ℕ} [NeZero d]
    {c : Fin N → ℝ} (hc : ∀ i, 0 < c i) (δ y : ℝ) {p : Fin d → ℝ} (hp : 0 < p 0) :
    paperApproxCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y) p =
      (N : ℝ) * scaledLogQuadProfile (δ ^ 2) y (p 0) + ∑ i : Fin N, Real.log (c i) := by
  rw [paperApproxCost]
  have hterm : ∀ i : Fin N,
      ((c i * p 0 - c i * y) ^ 2 / ((c i * p 0) ^ 2 * δ ^ 2) + Real.log (c i * p 0)) =
        scaledLogQuadProfile (δ ^ 2) y (p 0) + Real.log (c i) := fun i ↦ by
    have hci : c i ≠ 0 := (hc i).ne'
    rw [Real.log_mul hci hp.ne']
    unfold scaledLogQuadProfile
    by_cases hδ : δ = 0
    · simp [hδ]; ring
    · field_simp [hci, hp.ne', hδ]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma repairedMleCost_eq_rayleigh {d N : ℕ} [NeZero d]
    {c : Fin N → ℝ} (hc : ∀ i, 0 < c i) (δ y : ℝ) {p : Fin d → ℝ} (hp : 0 < p 0) :
    repairedMleCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y) p =
      (N : ℝ) * scaledLogQuadProfile (2 * δ ^ 2) y (p 0) + ∑ i : Fin N, Real.log (c i) := by
  rw [repairedMleCost]
  have hterm : ∀ i : Fin N,
      ((c i * p 0 - c i * y) ^ 2 / (2 * (c i * p 0) ^ 2 * δ ^ 2) + Real.log (c i * p 0)) =
        scaledLogQuadProfile (2 * δ ^ 2) y (p 0) + Real.log (c i) := fun i ↦ by
    have hci : c i ≠ 0 := (hc i).ne'
    rw [Real.log_mul hci hp.ne']
    unfold scaledLogQuadProfile
    by_cases hδ : δ = 0
    · simp [hδ]; ring
    · field_simp [hci, hp.ne', hδ]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact minimizer characterization of `paperApproxCost` for linear Rayleigh-quotient eigenvalue
scalings $f(\mathbf{p})_i = c_i p_0$ ($c_i > 0$) on $S = \{\mathbf{p} \mid p_0 > 0\}$. -/
theorem isMinOn_paperApproxCost_rayleigh {d N : ℕ} [NeZero d] [NeZero N]
    {c : Fin N → ℝ} (hc : ∀ i, 0 < c i) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y)
    {pPaper : Fin d → ℝ}
    (hpPaper : pPaper 0 = (-1 + Real.sqrt (1 + 2 * δ ^ 2)) / δ ^ 2 * y) :
    let S : Set (Fin d → ℝ) := {p | 0 < p 0}
    pPaper ∈ S ∧
      IsMinOn (paperApproxCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y)) S pPaper ∧
      ∀ q ∈ S, IsMinOn (paperApproxCost (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y)) S q →
        q 0 = (-1 + Real.sqrt (1 + 2 * δ ^ 2)) / δ ^ 2 * y := by
  intro S
  have ha : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hp0_eq : pPaper 0 = scaledLogQuadMinimizer (δ ^ 2) y := hpPaper
  have hp_mem : pPaper ∈ S := by
    change 0 < pPaper 0; rw [hp0_eq]; exact scaledLogQuadMinimizer_pos ha hy
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨hp_mem, ?_, ?_⟩
  · intro q hq
    change paperApproxCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y) pPaper ≤
      paperApproxCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y) q
    rw [paperApproxCost_eq_rayleigh hc δ y hp_mem, paperApproxCost_eq_rayleigh hc δ y hq, hp0_eq]
    have hmin := (scaledLogQuadProfile_min_and_unique ha hy hq).1
    nlinarith
  · intro q hq hq_min
    have hle : paperApproxCost (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y) q ≤
        paperApproxCost (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y) pPaper := hq_min hp_mem
    rw [paperApproxCost_eq_rayleigh hc δ y hp_mem, paperApproxCost_eq_rayleigh hc δ y hq,
      hp0_eq] at hle
    exact (scaledLogQuadProfile_min_and_unique ha hy hq).2 (by nlinarith)

/-- Exact maximum-likelihood characterization for linear Rayleigh-quotient eigenvalue scalings
$f(\mathbf{p})_i = c_i p_0$ ($c_i > 0$) on $S = \{\mathbf{p} \mid p_0 > 0\}$. -/
theorem isMaxOn_multNoiseLikelihood_rayleigh {d N : ℕ} [NeZero d] [NeZero N]
    {c : Fin N → ℝ} (hc : ∀ i, 0 < c i) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y)
    {pMle : Fin d → ℝ}
    (hpMle : pMle 0 = (-1 + Real.sqrt (1 + 4 * δ ^ 2)) / (2 * δ ^ 2) * y) :
    let S : Set (Fin d → ℝ) := {p | 0 < p 0}
    pMle ∈ S ∧
      IsMinOn (repairedMleCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y)) S pMle ∧
      IsMaxOn (multNoiseLikelihood (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y)) S pMle ∧
      ∀ q ∈ S, IsMaxOn (multNoiseLikelihood (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y)) S q →
        q 0 = (-1 + Real.sqrt (1 + 4 * δ ^ 2)) / (2 * δ ^ 2) * y := by
  intro S
  have ha : 0 < 2 * δ ^ 2 := by positivity
  have h24 : 2 * (2 * δ ^ 2) = 4 * δ ^ 2 := by ring
  have hp0_eq : pMle 0 = scaledLogQuadMinimizer (2 * δ ^ 2) y := by
    rw [hpMle, scaledLogQuadMinimizer, h24]
  have hp_mem : pMle ∈ S := by
    change 0 < pMle 0; rw [hp0_eq]; exact scaledLogQuadMinimizer_pos ha hy
  have hS_pos : S ⊆ {p : Fin d → ℝ | ∀ i : Fin N, 0 < c i * p 0} := fun p hp i ↦
    mul_pos (hc i) hp
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hmin_mle : IsMinOn (repairedMleCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y)) S pMle := by
    intro q hq
    change repairedMleCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y) pMle ≤
      repairedMleCost (fun q i ↦ c i * q 0) δ (fun i ↦ c i * y) q
    rw [repairedMleCost_eq_rayleigh hc δ y hp_mem, repairedMleCost_eq_rayleigh hc δ y hq, hp0_eq]
    have hmin := (scaledLogQuadProfile_min_and_unique ha hy hq).1
    nlinarith
  have hmax_mle := (isMaxOn_multNoiseLikelihood_iff_isMinOn_repairedMleCost
      (fun i ↦ c i * y) hS_pos hp_mem hδ).mpr hmin_mle
  refine ⟨hp_mem, hmin_mle, hmax_mle, fun q hq hq_max ↦ ?_⟩
  have hq_min := (isMaxOn_multNoiseLikelihood_iff_isMinOn_repairedMleCost
      (fun i ↦ c i * y) hS_pos hq hδ).mp hq_max
  have hle : repairedMleCost (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y) q ≤
      repairedMleCost (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y) pMle := hq_min hp_mem
  rw [repairedMleCost_eq_rayleigh hc δ y hp_mem, repairedMleCost_eq_rayleigh hc δ y hq,
    hp0_eq] at hle
  have hq0 := (scaledLogQuadProfile_min_and_unique ha hy hq).2 (by nlinarith)
  rw [hq0, scaledLogQuadMinimizer, h24]

/-- Strict overestimation of the true Gaussian MLE by the printed cost minimizer for `δ, y > 0`. -/
theorem paperApproxCost_minimizer_gt_mle {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    (-1 + Real.sqrt (1 + 4 * δ ^ 2)) / (2 * δ ^ 2) * y <
      (-1 + Real.sqrt (1 + 2 * δ ^ 2)) / δ ^ 2 * y := by
  set s₁ := Real.sqrt (1 + 2 * δ ^ 2)
  set s₂ := Real.sqrt (1 + 4 * δ ^ 2)
  have hs₁_pos : 1 < s₁ := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < s₁ := Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos hδ])
  have hs₂_pos : 1 < s₂ := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < s₂ := Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos hδ])
  have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hδ])
  have hs₁_sq : s₁ ^ 2 = 1 + 2 * δ ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂_sq : s₂ ^ 2 = 1 + 4 * δ ^ 2 := Real.sq_sqrt (by positivity)
  have hrew₁ : (-1 + s₁) / δ ^ 2 = 2 / (s₁ + 1) := by
    field_simp [hδ.ne', (by linarith : s₁ + 1 ≠ 0)]; nlinarith [hs₁_sq]
  have hrew₂ : (-1 + s₂) / (2 * δ ^ 2) = 2 / (s₂ + 1) := by
    field_simp [hδ.ne', (by linarith : s₂ + 1 ≠ 0)]; nlinarith [hs₂_sq]
  rw [hrew₁, hrew₂]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left zero_lt_two (by linarith) (by linarith)) hy

/-- Non-equality between the printed cost minimizer coordinate and the Gaussian MLE coordinate. -/
theorem paperApproxCost_minimizer_ne_mle {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    (-1 + Real.sqrt (1 + 2 * δ ^ 2)) / δ ^ 2 * y ≠
      (-1 + Real.sqrt (1 + 4 * δ ^ 2)) / (2 * δ ^ 2) * y :=
  (paperApproxCost_minimizer_gt_mle hδ hy).ne'

/-- Counterexample showing that no minimizer of `paperApproxCost` on `{p | 0 < p 0}` maximizes
`multNoiseLikelihood` for linear Rayleigh-quotient scalings `f p i = c i * p 0`. -/
theorem not_isMaxOn_multNoiseLikelihood_of_isMinOn_paperApproxCost
    {d N : ℕ} [NeZero d] [NeZero N]
    {c : Fin N → ℝ} (hc : ∀ i, 0 < c i) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y)
    {q : Fin d → ℝ} (hqS : q ∈ ({p : Fin d → ℝ | 0 < p 0} : Set (Fin d → ℝ)))
    (hqMin : IsMinOn (paperApproxCost (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y))
      {p : Fin d → ℝ | 0 < p 0} q) :
    ¬ IsMaxOn (multNoiseLikelihood (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y))
      {p : Fin d → ℝ | 0 < p 0} q := by
  intro hqMax
  let pPaper : Fin d → ℝ := fun _ ↦ (-1 + Real.sqrt (1 + 2 * δ ^ 2)) / δ ^ 2 * y
  let pMle : Fin d → ℝ := fun _ ↦ (-1 + Real.sqrt (1 + 4 * δ ^ 2)) / (2 * δ ^ 2) * y
  have h1 := (isMinOn_paperApproxCost_rayleigh hc hδ hy (pPaper := pPaper) rfl).2.2 q hqS hqMin
  have h2 := (isMaxOn_multNoiseLikelihood_rayleigh hc hδ hy (pMle := pMle) rfl).2.2.2 q hqS hqMax
  exact paperApproxCost_minimizer_ne_mle hδ hy (h1.symm.trans h2)

/-- Rotor specialization (`d = 5`, `N = 7`): `pPaper` minimizes `paperApproxCost` on
`{p : Fin 5 → ℝ | 0 < p 0}` yet fails to maximize `multNoiseLikelihood`. -/
theorem rotor_five_seven_paperApproxCost_not_mle
    {c : Fin 7 → ℝ} (hc : ∀ i, 0 < c i) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    let S : Set (Fin 5 → ℝ) := {p | 0 < p 0}
    let pPaper : Fin 5 → ℝ := fun _ ↦ (-1 + Real.sqrt (1 + 2 * δ ^ 2)) / δ ^ 2 * y
    pPaper ∈ S ∧
      IsMinOn (paperApproxCost (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y)) S pPaper ∧
      ¬ IsMaxOn (multNoiseLikelihood (fun p i ↦ c i * p 0) δ (fun i ↦ c i * y)) S pPaper := by
  intro S pPaper
  have hPaper := isMinOn_paperApproxCost_rayleigh (d := 5) (N := 7) hc hδ hy (pPaper := pPaper) rfl
  exact ⟨hPaper.1, hPaper.2.1,
    not_isMaxOn_multNoiseLikelihood_of_isMinOn_paperApproxCost hc hδ hy hPaper.1 hPaper.2.1⟩

/-- Noiseless consistency rate of the multiplicative-noise Gaussian MLE as `δ → 0⁺`. -/
theorem mle_rayleigh_noiseless_consistency {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    |(-1 + Real.sqrt (1 + 4 * δ ^ 2)) / (2 * δ ^ 2) * y - y| ≤ δ ^ 2 * y := by
  set s := Real.sqrt (1 + 4 * δ ^ 2)
  have hs_gt : 1 < s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < s := Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos hδ])
  have hs_sq : s ^ 2 = 1 + 4 * δ ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff : (-1 + s) / (2 * δ ^ 2) * y - y = -(4 * δ ^ 2 / (s + 1) ^ 2 * y) := by
    field_simp [hδ.ne', (by linarith : s + 1 ≠ 0)]; nlinarith [hs_sq]
  rw [hdiff, abs_neg, abs_of_pos (by positivity)]
  have hden : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have hfrac : 4 * δ ^ 2 / (s + 1) ^ 2 ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hδ]
  exact mul_le_mul_of_nonneg_right hfrac hy.le

/-! ### Section 3: Ensemble Kalman Inversion Update and Subspace Invariance -/

/-- Sample mean $\bar{\mathbf{p}} = \frac{1}{J} \sum_{j=1}^J \mathbf{p}^{(j)}$. -/
noncomputable def ensembleMean {J d : ℕ} (ens : Fin J → Fin d → ℝ) : Fin d → ℝ :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, ens j
/-- Definitional unfolding of `ensembleMean ens`. -/
lemma ensembleMean_def {J d : ℕ} (ens : Fin J → Fin d → ℝ) :
    ensembleMean ens = (J : ℝ)⁻¹ • ∑ j : Fin J, ens j := by rfl
/-- Coordinate `i` of `ensembleMean ens`. -/
@[simp, grind =] lemma ensembleMean_apply {J d : ℕ} (ens : Fin J → Fin d → ℝ) (i : Fin d) :
    ensembleMean ens i = (J : ℝ)⁻¹ * ∑ j : Fin J, ens j i := by simp [ensembleMean]
/-- Ensemble mean of the identically zero ensemble. -/
@[simp] lemma ensembleMean_zero (J d : ℕ) : ensembleMean (0 : Fin J → Fin d → ℝ) = 0 := by
  simp [ensembleMean]
/-- For `0 < J`, the ensemble mean of a constant ensemble equals that constant vector. -/
lemma ensembleMean_const {J d : ℕ} (hJ : 0 < J) (c : Fin d → ℝ) :
    ensembleMean (fun _ : Fin J ↦ c) = c := by
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  ext i; simp [ensembleMean, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hJ_ne]
/-- For `0 < J`, the sum of centered ensemble members `ens j - ensembleMean ens` vanishes. -/
lemma sum_sub_ensembleMean_eq_zero {J d : ℕ} (hJ : 0 < J) (ens : Fin J → Fin d → ℝ) :
    ∑ j : Fin J, (ens j - ensembleMean ens) = 0 := by
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  ext i
  simp only [Finset.sum_apply, Pi.sub_apply, ensembleMean_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  rw [mul_inv_cancel_left₀ hJ_ne, sub_self]

/-- Sample cross-covariance matrix $C^{\mathbf{p}G}$. -/
noncomputable def sampleCovPG {J d N : ℕ} (ens : Fin J → Fin d → ℝ) (G : Fin J → Fin N → ℝ) :
    Matrix (Fin d) (Fin N) ℝ :=
  ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J, vecMulVec (ens j - ensembleMean ens) (G j - ensembleMean G)
/-- Definitional unfolding of `sampleCovPG ens G`. -/
lemma sampleCovPG_def {J d N : ℕ} (ens : Fin J → Fin d → ℝ) (G : Fin J → Fin N → ℝ) :
    sampleCovPG ens G =
      ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J,
        vecMulVec (ens j - ensembleMean ens) (G j - ensembleMean G) := by rfl
/-- Entry `(i, k)` of `sampleCovPG ens G`. -/
@[simp, grind =] lemma sampleCovPG_apply {J d N : ℕ} (ens : Fin J → Fin d → ℝ)
    (G : Fin J → Fin N → ℝ) (i : Fin d) (k : Fin N) :
    sampleCovPG ens G i k =
      ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J,
        (ens j i - ensembleMean ens i) * (G j k - ensembleMean G k) := by
  simp [sampleCovPG, Matrix.sum_apply, vecMulVec_apply]

/-- Sample observation covariance matrix $C^{GG}$. -/
noncomputable def sampleCovGG {J N : ℕ} (G : Fin J → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J, vecMulVec (G j - ensembleMean G) (G j - ensembleMean G)
/-- Definitional unfolding of `sampleCovGG G`. -/
lemma sampleCovGG_def {J N : ℕ} (G : Fin J → Fin N → ℝ) :
    sampleCovGG G =
      ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J, vecMulVec (G j - ensembleMean G) (G j - ensembleMean G) := by
  rfl
/-- Entry `(i, k)` of `sampleCovGG G`. -/
@[simp, grind =] lemma sampleCovGG_apply {J N : ℕ} (G : Fin J → Fin N → ℝ) (i k : Fin N) :
    sampleCovGG G i k =
      ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, (G j i - ensembleMean G i) * (G j k - ensembleMean G k) := by
  simp [sampleCovGG, Matrix.sum_apply, vecMulVec_apply]

/-- Sample parameter covariance matrix $C^{\mathbf{p}\mathbf{p}}$. -/
noncomputable def sampleCovPP {J d : ℕ} (ens : Fin J → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J, vecMulVec (ens j - ensembleMean ens) (ens j - ensembleMean ens)
/-- Definitional unfolding of `sampleCovPP ens`. -/
lemma sampleCovPP_def {J d : ℕ} (ens : Fin J → Fin d → ℝ) :
    sampleCovPP ens =
      ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J,
        vecMulVec (ens j - ensembleMean ens) (ens j - ensembleMean ens) := by rfl
/-- Entry `(i, k)` of `sampleCovPP ens`. -/
@[simp, grind =] lemma sampleCovPP_apply {J d : ℕ} (ens : Fin J → Fin d → ℝ) (i k : Fin d) :
    sampleCovPP ens i k =
      ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J,
        (ens j i - ensembleMean ens i) * (ens j k - ensembleMean ens k) := by
  simp [sampleCovPP, Matrix.sum_apply, vecMulVec_apply]

/-- Diagonal multiplicative-noise covariance matrix
$\Gamma = \mathrm{diag}(\Lambda_1^2 \delta^2, \dots, \Lambda_N^2 \delta^2)$. -/
def multNoiseCov {N : ℕ} (Λ : Fin N → ℝ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  diagonal fun i ↦ (Λ i) ^ 2 * δ ^ 2
/-- Definitional unfolding of `multNoiseCov Λ δ`. -/
lemma multNoiseCov_def {N : ℕ} (Λ : Fin N → ℝ) (δ : ℝ) :
    multNoiseCov Λ δ = diagonal fun i ↦ (Λ i) ^ 2 * δ ^ 2 := by rfl
/-- Diagonal entry `(i, i)` of `multNoiseCov Λ δ`. -/
@[simp, grind =] lemma multNoiseCov_apply_same {N : ℕ} (Λ : Fin N → ℝ) (δ : ℝ) (i : Fin N) :
    multNoiseCov Λ δ i i = (Λ i) ^ 2 * δ ^ 2 := by simp [multNoiseCov]
/-- Unconditional positive semidefiniteness of `multNoiseCov Λ δ`. -/
theorem posSemidef_multNoiseCov {N : ℕ} (Λ : Fin N → ℝ) (δ : ℝ) :
    (multNoiseCov Λ δ).PosSemidef :=
  PosSemidef.diagonal fun i ↦ mul_nonneg (sq_nonneg (Λ i)) (sq_nonneg δ)
/-- Strict positive definiteness of `multNoiseCov Λ δ` whenever `δ ≠ 0` and all `Λ i ≠ 0`. -/
theorem posDef_multNoiseCov {N : ℕ} {Λ : Fin N → ℝ} {δ : ℝ}
    (hδ : δ ≠ 0) (hΛ : ∀ i : Fin N, Λ i ≠ 0) :
    (multNoiseCov Λ δ).PosDef :=
  PosDef.diagonal fun i ↦ mul_pos (sq_pos_of_ne_zero (hΛ i)) (sq_pos_of_ne_zero hδ)

private lemma isSymm_sampleCovPP {J d : ℕ} (ens : Fin J → Fin d → ℝ) :
    (sampleCovPP ens).IsSymm := by ext i k; simp [sampleCovPP_apply, mul_comm]

/-- For ensemble size `1 < J`, `sampleCovPP ens` is symmetric positive semidefinite. -/
theorem posSemidef_sampleCovPP {J d : ℕ} (hJ : 1 < J) (ens : Fin J → Fin d → ℝ) :
    (sampleCovPP ens).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_sampleCovPP ens)) fun x ↦ ?_
  have hJ_pos : 0 < ((J : ℝ) - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr (Nat.one_lt_cast.mpr hJ))
  have hquad : star x ⬝ᵥ (sampleCovPP ens *ᵥ x) =
      ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, ((ens j - ensembleMean ens) ⬝ᵥ x) ^ 2 := by
    have hL : star x ⬝ᵥ (sampleCovPP ens *ᵥ x) = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin J,
        ((J : ℝ) - 1)⁻¹ * (x i * (ens j i - ensembleMean ens i) *
          ((ens j k - ensembleMean ens k) * x k)) := by
      simp only [star_trivial, dotProduct, mulVec, sampleCovPP_apply, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, ((ens j - ensembleMean ens) ⬝ᵥ x) ^ 2 =
        ∑ j : Fin J, ∑ i : Fin d, ∑ k : Fin d,
          ((J : ℝ) - 1)⁻¹ * (x i * (ens j i - ensembleMean ens i) *
            ((ens j k - ensembleMean ens k) * x k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct, sq, Pi.sub_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hL, hR]
    have hcomm1 : (∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin J,
        ((J : ℝ) - 1)⁻¹ * (x i * (ens j i - ensembleMean ens i) *
          ((ens j k - ensembleMean ens k) * x k))) =
        ∑ j : Fin J, ∑ i : Fin d, ∑ k : Fin d,
          ((J : ℝ) - 1)⁻¹ * (x i * (ens j i - ensembleMean ens i) *
            ((ens j k - ensembleMean ens k) * x k)) := by
      have hinner : ∀ i : Fin d, (∑ k : Fin d, ∑ j : Fin J,
          ((J : ℝ) - 1)⁻¹ * (x i * (ens j i - ensembleMean ens i) *
            ((ens j k - ensembleMean ens k) * x k))) =
          ∑ j : Fin J, ∑ k : Fin d,
            ((J : ℝ) - 1)⁻¹ * (x i * (ens j i - ensembleMean ens i) *
              ((ens j k - ensembleMean ens k) * x k)) := fun i ↦ Finset.sum_comm
      simp_rw [hinner]
      exact Finset.sum_comm
    exact hcomm1
  rw [hquad]
  exact mul_nonneg hJ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- For ensemble size `1 < J`, `sampleCovGG G` is symmetric positive semidefinite. -/
theorem posSemidef_sampleCovGG {J N : ℕ} (hJ : 1 < J) (G : Fin J → Fin N → ℝ) :
    (sampleCovGG G).PosSemidef := posSemidef_sampleCovPP hJ G
/-- Well-posedness of `sampleCovGG G + α • Γ` for `1 < J`, `0 < α`, and `Γ.PosDef`. -/
theorem posDef_sampleCovGG_add_smul {J N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {α : ℝ}
    (hJ : 1 < J) (hα : 0 < α) (hΓ : Γ.PosDef) (G : Fin J → Fin N → ℝ) :
    (sampleCovGG G + α • Γ).PosDef := by
  rw [add_comm]; exact (hΓ.smul hα).add_posSemidef (posSemidef_sampleCovGG hJ G)
/-- Invertibility of `sampleCovGG G + α • Γ` for `1 < J`, `0 < α`, and `Γ.PosDef`. -/
theorem isUnit_sampleCovGG_add_smul {J N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {α : ℝ}
    (hJ : 1 < J) (hα : 0 < α) (hΓ : Γ.PosDef) (G : Fin J → Fin N → ℝ) :
    IsUnit (sampleCovGG G + α • Γ) := (posDef_sampleCovGG_add_smul hJ hα hΓ G).isUnit
/-- Unit regularization `α = 1`: `sampleCovGG G + Γ` is positive definite and invertible. -/
theorem posDef_and_isUnit_sampleCovGG_add {J N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hJ : 1 < J) (hΓ : Γ.PosDef) (G : Fin J → Fin N → ℝ) :
    (sampleCovGG G + Γ).PosDef ∧ IsUnit (sampleCovGG G + Γ) := by
  have hpos := posDef_sampleCovGG_add_smul hJ zero_lt_one hΓ G
  have hunit := isUnit_sampleCovGG_add_smul hJ zero_lt_one hΓ G
  rw [one_smul] at hpos hunit; exact ⟨hpos, hunit⟩

/-- Single ensemble Kalman inversion update step
$\mathbf{p}_{n+1}^{(j)} = \mathbf{p}_n^{(j)} + C_n^{\mathbf{p}G}(C_n^{GG} + \alpha_n \Gamma)^{-1}
(\bm{\Lambda}^\delta + \sqrt{\alpha_n}\eta_n^{(j)} - f(\mathbf{p}_n^{(j)}))$. -/
noncomputable def ekiStep {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (Λδ : Fin N → ℝ)
    (η : Fin J → Fin N → ℝ) (ens : Fin J → Fin d → ℝ) : Fin J → Fin d → ℝ :=
  fun j ↦ ens j +
    (sampleCovPG ens (f ∘ ens) * (sampleCovGG (f ∘ ens) + α • Γ)⁻¹) *ᵥ
      (Λδ + Real.sqrt α • η j - f (ens j))
/-- Definitional unfolding of `ekiStep`. -/
lemma ekiStep_def {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (Λδ : Fin N → ℝ)
    (η : Fin J → Fin N → ℝ) (ens : Fin J → Fin d → ℝ) :
    ekiStep f Γ α Λδ η ens = fun j ↦ ens j +
      (sampleCovPG ens (f ∘ ens) * (sampleCovGG (f ∘ ens) + α • Γ)⁻¹) *ᵥ
        (Λδ + Real.sqrt α • η j - f (ens j)) := by rfl
/-- Ensemble member `j` of `ekiStep`. -/
@[simp, grind =] lemma ekiStep_apply {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (Λδ : Fin N → ℝ)
    (η : Fin J → Fin N → ℝ) (ens : Fin J → Fin d → ℝ) (j : Fin J) :
    ekiStep f Γ α Λδ η ens j =
      ens j + (sampleCovPG ens (f ∘ ens) * (sampleCovGG (f ∘ ens) + α • Γ)⁻¹) *ᵥ
        (Λδ + Real.sqrt α • η j - f (ens j)) := by rfl
/-- Multi-step ensemble Kalman inversion trajectory from an initial ensemble `ens₀`. -/
noncomputable def ekiTrajectory {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λδ : Fin N → ℝ)
    (η : ℕ → Fin J → Fin N → ℝ) (ens₀ : Fin J → Fin d → ℝ) : ℕ → Fin J → Fin d → ℝ
  | 0 => ens₀
  | n + 1 => ekiStep f Γ (α n) Λδ (η n) (ekiTrajectory f Γ α Λδ η ens₀ n)
/-- Initial state of `ekiTrajectory`. -/
@[simp, grind =] lemma ekiTrajectory_zero {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λδ : Fin N → ℝ)
    (η : ℕ → Fin J → Fin N → ℝ) (ens₀ : Fin J → Fin d → ℝ) :
    ekiTrajectory f Γ α Λδ η ens₀ 0 = ens₀ := by rfl
/-- Recursive step of `ekiTrajectory`. -/
@[simp, grind =] lemma ekiTrajectory_succ {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λδ : Fin N → ℝ)
    (η : ℕ → Fin J → Fin N → ℝ) (ens₀ : Fin J → Fin d → ℝ) (n : ℕ) :
    ekiTrajectory f Γ α Λδ η ens₀ (n + 1) =
      ekiStep f Γ (α n) Λδ (η n) (ekiTrajectory f Γ α Λδ η ens₀ n) := by rfl
/-- Linear subspace $S(\mathbf{p}) := \mathrm{span}\{\mathbf{p}^{(j)}\}_{j=1}^J \subseteq
\mathbb{R}^d$. -/
def ensembleSpan {J d : ℕ} (ens : Fin J → Fin d → ℝ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range ens)
/-- Definitional unfolding of `ensembleSpan ens`. -/
lemma ensembleSpan_def {J d : ℕ} (ens : Fin J → Fin d → ℝ) :
    ensembleSpan ens = Submodule.span ℝ (Set.range ens) := by rfl
/-- Every member of `ens` belongs to `ensembleSpan ens`. -/
lemma mem_ensembleSpan_self {J d : ℕ} (ens : Fin J → Fin d → ℝ) (j : Fin J) :
    ens j ∈ ensembleSpan ens := Submodule.subset_span ⟨j, rfl⟩
/-- The ensemble mean always belongs to `ensembleSpan ens`. -/
lemma ensembleMean_mem_ensembleSpan {J d : ℕ} (ens : Fin J → Fin d → ℝ) :
    ensembleMean ens ∈ ensembleSpan ens :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ mem_ensembleSpan_self ens j)

private lemma sampleCovPG_mulVec_eq_sum {J d N : ℕ} (ens : Fin J → Fin d → ℝ)
    (G : Fin J → Fin N → ℝ) (w : Fin N → ℝ) :
    sampleCovPG ens G *ᵥ w = ((J : ℝ) - 1)⁻¹ • ∑ k : Fin J,
      ((G k - ensembleMean G) ⬝ᵥ w) • (ens k - ensembleMean ens) := by
  ext i
  simp only [mulVec, dotProduct, sampleCovPG_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
/-- Every EKI increment lies in the span of centered deviations `ens k - ensembleMean ens`. -/
theorem ekiStep_sub_mem_centered_span {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (Λδ : Fin N → ℝ)
    (η : Fin J → Fin N → ℝ) (ens : Fin J → Fin d → ℝ) (j : Fin J) :
    ekiStep f Γ α Λδ η ens j - ens j ∈
      Submodule.span ℝ (Set.range fun k : Fin J ↦ ens k - ensembleMean ens) := by
  rw [ekiStep_apply, add_sub_cancel_left, ← mulVec_mulVec, sampleCovPG_mulVec_eq_sum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
/-- One-step subspace invariance: `ensembleSpan (ekiStep f Γ α Λδ η ens) ≤ ensembleSpan ens`. -/
theorem ensembleSpan_ekiStep_le {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (Λδ : Fin N → ℝ)
    (η : Fin J → Fin N → ℝ) (ens : Fin J → Fin d → ℝ) :
    ensembleSpan (ekiStep f Γ α Λδ η ens) ≤ ensembleSpan ens := by
  rw [ensembleSpan, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hcent_le :
      Submodule.span ℝ (Set.range fun k : Fin J ↦ ens k - ensembleMean ens) ≤
        ensembleSpan ens := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact Submodule.sub_mem _ (mem_ensembleSpan_self ens k) (ensembleMean_mem_ensembleSpan ens)
  simpa using Submodule.add_mem _ (mem_ensembleSpan_self ens j)
    (hcent_le (ekiStep_sub_mem_centered_span f Γ α Λδ η ens j))
/-- Multi-step subspace invariance: `ensembleSpan (ekiTrajectory ... n) ≤ ensembleSpan ens₀`. -/
theorem ensembleSpan_ekiTrajectory_le {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λδ : Fin N → ℝ)
    (η : ℕ → Fin J → Fin N → ℝ) (ens₀ : Fin J → Fin d → ℝ) (n : ℕ) :
    ensembleSpan (ekiTrajectory f Γ α Λδ η ens₀ n) ≤ ensembleSpan ens₀ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (ensembleSpan_ekiStep_le f Γ (α n) Λδ (η n) _).trans ih
/-- Every ensemble member at every iteration `n : ℕ` lies in `ensembleSpan ens₀`. -/
theorem ekiTrajectory_mem_ensembleSpan {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λδ : Fin N → ℝ)
    (η : ℕ → Fin J → Fin N → ℝ) (ens₀ : Fin J → Fin d → ℝ) (n : ℕ) (j : Fin J) :
    ekiTrajectory f Γ α Λδ η ens₀ n j ∈ ensembleSpan ens₀ :=
  ensembleSpan_ekiTrajectory_le f Γ α Λδ η ens₀ n (mem_ensembleSpan_self _ j)
/-- The ensemble mean at every iteration `n : ℕ` lies in `ensembleSpan ens₀`. -/
theorem ensembleMean_ekiTrajectory_mem_ensembleSpan {J d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λδ : Fin N → ℝ)
    (η : ℕ → Fin J → Fin N → ℝ) (ens₀ : Fin J → Fin d → ℝ) (n : ℕ) :
    ensembleMean (ekiTrajectory f Γ α Λδ η ens₀ n) ∈ ensembleSpan ens₀ :=
  ensembleSpan_ekiTrajectory_le f Γ α Λδ η ens₀ n (ensembleMean_mem_ensembleSpan _)

/-! ### Section 4: Iterative Tikhonov Characterization and Linearized Moment Bridges -/

/-- Precision-weighted squared Euclidean norm $\|W^{-1/2} v\|_2^2$ via `Matrix.posSemidefRpow`. -/
noncomputable def weightedNormSq {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (posSemidefRpow (-(1 / 2 : ℝ)) W *ᵥ v)‖ ^ 2
/-- Definitional unfolding of `weightedNormSq W v`. -/
lemma weightedNormSq_def {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    weightedNormSq W v = ‖WithLp.toLp 2 (posSemidefRpow (-(1 / 2 : ℝ)) W *ᵥ v)‖ ^ 2 := by rfl
/-- Nonnegativity of `weightedNormSq W v`. -/
theorem weightedNormSq_nonneg {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    0 ≤ weightedNormSq W v := sq_nonneg _
/-- At the zero vector, `weightedNormSq W 0 = 0`. -/
@[simp, grind =] lemma weightedNormSq_zero {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) :
    weightedNormSq W 0 = 0 := by simp [weightedNormSq]
/-- Coordinatewise sum formula for `weightedNormSq W v`. -/
lemma weightedNormSq_eq_sum {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    weightedNormSq W v = ∑ i : Fin k, ((posSemidefRpow (-(1 / 2 : ℝ)) W *ᵥ v) i) ^ 2 := by
  rw [weightedNormSq, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- For `W.PosSemidef`, `weightedNormSq W v = v ⬝ᵥ (posSemidefRpow (-1) W *ᵥ v)`. -/
theorem weightedNormSq_eq_dotProduct_posSemidefRpow {k : ℕ}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosSemidef) (v : Fin k → ℝ) :
    weightedNormSq W v = v ⬝ᵥ (posSemidefRpow (-1) W *ᵥ v) := by
  rw [weightedNormSq_eq_sum]
  set H := posSemidefRpow (-(1 / 2 : ℝ)) W
  have hsum : ∑ i : Fin k, ((H *ᵥ v) i) ^ 2 = (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := by simp [dotProduct, sq]
  have hsymm : Hᵀ = H := isSymm_posSemidefRpow (-(1 / 2 : ℝ)) W
  have hmul : H * H = posSemidefRpow (-1) W := by
    calc H * H = posSemidefRpow (-(1 / 2 : ℝ)) W * posSemidefRpow (-(1 / 2 : ℝ)) W := rfl
      _ = posSemidefRpow (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) W :=
          posSemidefRpow_mul_posSemidefRpow hW _ _
      _ = posSemidefRpow (-1) W := by norm_num
  calc ∑ i : Fin k, (H *ᵥ v) i ^ 2
      = (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := hsum
    _ = (v ᵥ* Hᵀ) ⬝ᵥ (H *ᵥ v) := by rw [vecMul_transpose]
    _ = (v ᵥ* H) ⬝ᵥ (H *ᵥ v) := by rw [hsymm]
    _ = v ⬝ᵥ (H *ᵥ (H *ᵥ v)) := (dotProduct_mulVec v H (H *ᵥ v)).symm
    _ = v ⬝ᵥ (posSemidefRpow (-1) W *ᵥ v) := by rw [mulVec_mulVec, hmul]
private lemma posSemidefRpow_neg_one_of_posDef {k : ℕ}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosDef) :
    posSemidefRpow (-1) W = W⁻¹ := by
  have hmul : posSemidefRpow (-1) W * W = 1 := by
    calc posSemidefRpow (-1) W * W
        = posSemidefRpow (-1) W * posSemidefRpow 1 W := by rw [posSemidefRpow_one hW.isHermitian]
      _ = posSemidefRpow (-1 + 1) W := posSemidefRpow_mul_posSemidefRpow hW.posSemidef (-1) 1
      _ = posSemidefRpow 0 W := by norm_num
      _ = 1 := posSemidefRpow_zero_of_posDef hW
  have hdet : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW.isUnit
  calc posSemidefRpow (-1) W
      = posSemidefRpow (-1) W * (W * W⁻¹) := by rw [mul_nonsing_inv W hdet, Matrix.mul_one]
    _ = (posSemidefRpow (-1) W * W) * W⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = W⁻¹ := by rw [hmul, Matrix.one_mul]
/-- For a strictly positive definite matrix `W`, `weightedNormSq W v = v ⬝ᵥ (W⁻¹ *ᵥ v)`. -/
theorem weightedNormSq_eq_dotProduct_inv {k : ℕ}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosDef) (v : Fin k → ℝ) :
    weightedNormSq W v = v ⬝ᵥ (W⁻¹ *ᵥ v) := by
  rw [weightedNormSq_eq_dotProduct_posSemidefRpow hW.posSemidef,
    posSemidefRpow_neg_one_of_posDef hW]
/-- Kernel characterization of `weightedNormSq` for `W.PosSemidef`. -/
theorem weightedNormSq_eq_zero_iff_of_posSemidef {k : ℕ}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosSemidef) (v : Fin k → ℝ) :
    weightedNormSq W v = 0 ↔ W *ᵥ v = 0 := by
  rw [weightedNormSq, sq_eq_zero_iff, norm_eq_zero]
  have hiff : WithLp.toLp 2 (posSemidefRpow (-(1 / 2 : ℝ)) W *ᵥ v) = 0 ↔
      posSemidefRpow (-(1 / 2 : ℝ)) W *ᵥ v = 0 :=
    ⟨congrArg WithLp.ofLp, fun h ↦ by rw [h]; rfl⟩
  rw [hiff]; exact posSemidefRpow_mulVec_eq_zero_iff hW (-(1 / 2 : ℝ)) v
/-- On vectors `W *ᵥ u` (`W.PosSemidef`), `weightedNormSq W (W *ᵥ u) = u ⬝ᵥ (W *ᵥ u)`. -/
theorem weightedNormSq_mulVec_self {k : ℕ}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosSemidef) (u : Fin k → ℝ) :
    weightedNormSq W (W *ᵥ u) = u ⬝ᵥ (W *ᵥ u) := by
  rw [weightedNormSq_eq_dotProduct_posSemidefRpow hW (W *ᵥ u)]
  have hsymm : Wᵀ = W := hW.isHermitian.isSymm
  have htriple : (W * posSemidefRpow (-1) W) * W = W := by
    calc (W * posSemidefRpow (-1) W) * W
        = (posSemidefRpow 1 W * posSemidefRpow (-1) W) * posSemidefRpow 1 W := by
            rw [posSemidefRpow_one hW.isHermitian]
      _ = posSemidefRpow (1 + -1 + 1) W := by
            rw [posSemidefRpow_mul_posSemidefRpow hW 1 (-1),
              posSemidefRpow_mul_posSemidefRpow hW (1 + -1) 1]
      _ = posSemidefRpow 1 W := by norm_num
      _ = W := posSemidefRpow_one hW.isHermitian
  calc (W *ᵥ u) ⬝ᵥ (posSemidefRpow (-1) W *ᵥ (W *ᵥ u))
      = (u ᵥ* Wᵀ) ⬝ᵥ (posSemidefRpow (-1) W *ᵥ (W *ᵥ u)) := by rw [vecMul_transpose]
    _ = (u ᵥ* W) ⬝ᵥ (posSemidefRpow (-1) W *ᵥ (W *ᵥ u)) := by rw [hsymm]
    _ = u ⬝ᵥ (W *ᵥ (posSemidefRpow (-1) W *ᵥ (W *ᵥ u))) := (dotProduct_mulVec _ _ _).symm
    _ = u ⬝ᵥ (((W * posSemidefRpow (-1) W) * W) *ᵥ u) := by rw [mulVec_mulVec, mulVec_mulVec]
    _ = u ⬝ᵥ (W *ᵥ u) := by rw [htriple]
/-- Linearized iterative Tikhonov objective functional
$\|\Gamma^{-1/2}(\bm{\Lambda}^\delta - f_n - Df_n(\mathbf{p} - m_n))\|_2^2 +
\alpha \|\mathcal{C}_n^{-1/2}(\mathbf{p} - m_n)\|_2^2$. -/
noncomputable def ekiTikhonovObjective {d N : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn p : Fin d → ℝ) : ℝ :=
  weightedNormSq Γ (Λδ - fn - Dfn *ᵥ (p - mn)) + α * weightedNormSq C (p - mn)
/-- Definitional unfolding of `ekiTikhonovObjective`. -/
lemma ekiTikhonovObjective_def {d N : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn p : Fin d → ℝ) :
    ekiTikhonovObjective Γ C α Λδ fn Dfn mn p =
      weightedNormSq Γ (Λδ - fn - Dfn *ᵥ (p - mn)) + α * weightedNormSq C (p - mn) := by rfl
/-- Iterative Tikhonov mean update
$m_{n+1} = m_n + \mathcal{C}_n Df_n^\top (Df_n \mathcal{C}_n Df_n^\top + \alpha \Gamma)^{-1}
(\bm{\Lambda}^\delta - f_n)$. -/
noncomputable def ekiTikhonovMeanStep {d N : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn : Fin d → ℝ) : Fin d → ℝ :=
  mn + (C * Dfnᵀ * (Dfn * C * Dfnᵀ + α • Γ)⁻¹) *ᵥ (Λδ - fn)
/-- Definitional unfolding of `ekiTikhonovMeanStep`. -/
lemma ekiTikhonovMeanStep_def {d N : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn : Fin d → ℝ) :
    ekiTikhonovMeanStep Γ C α Λδ fn Dfn mn =
      mn + (C * Dfnᵀ * (Dfn * C * Dfnᵀ + α • Γ)⁻¹) *ᵥ (Λδ - fn) := by rfl
/-- At zero innovation `Λδ = fn`, `ekiTikhonovMeanStep` leaves the prior mean `mn` fixed. -/
@[simp, grind =] lemma ekiTikhonovMeanStep_same {d N : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn : Fin d → ℝ) :
    ekiTikhonovMeanStep Γ C α fn fn Dfn mn = mn := by simp [ekiTikhonovMeanStep]
/-- Iterative Tikhonov posterior covariance update
$\mathcal{C}_{n+1} = \mathcal{C}_n - \mathcal{C}_n Df_n^\top
(Df_n \mathcal{C}_n Df_n^\top + \alpha \Gamma)^{-1} Df_n \mathcal{C}_n$. -/
noncomputable def ekiTikhonovCovStep {d N : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (Dfn : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  C - C * Dfnᵀ * (Dfn * C * Dfnᵀ + α • Γ)⁻¹ * Dfn * C
/-- Definitional unfolding of `ekiTikhonovCovStep`. -/
lemma ekiTikhonovCovStep_def {d N : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (Dfn : Matrix (Fin N) (Fin d) ℝ) :
    ekiTikhonovCovStep Γ C α Dfn =
      C - C * Dfnᵀ * (Dfn * C * Dfnᵀ + α • Γ)⁻¹ * Dfn * C := by rfl
/-- Equivalence between `ekiTikhonovCovStep` and `kalmanMeasUpdateCov Dfn (α • Γ) C`. -/
theorem ekiTikhonovCovStep_eq_kalmanMeasUpdateCov {d N : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (Dfn : Matrix (Fin N) (Fin d) ℝ) :
    ekiTikhonovCovStep Γ C α Dfn = kalmanMeasUpdateCov Dfn (α • Γ) C := by
  rw [kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def, ekiTikhonovCovStep_def]
/-- Positive semidefiniteness of `ekiTikhonovCovStep` for `C.PosSemidef`, `Γ.PosDef`, `0 < α`. -/
theorem posSemidef_ekiTikhonovCovStep {d N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hΓ : Γ.PosDef) (hC : C.PosSemidef) (hα : 0 < α) (Dfn : Matrix (Fin N) (Fin d) ℝ) :
    (ekiTikhonovCovStep Γ C α Dfn).PosSemidef := by
  rw [ekiTikhonovCovStep_eq_kalmanMeasUpdateCov]
  exact posSemidef_kalmanMeasUpdateCov Dfn hC (hΓ.smul hα)
/-- Strict positive definiteness of `ekiTikhonovCovStep` for `C.PosDef`, `Γ.PosDef`, `0 < α`. -/
theorem posDef_ekiTikhonovCovStep {d N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hΓ : Γ.PosDef) (hC : C.PosDef) (hα : 0 < α) (Dfn : Matrix (Fin N) (Fin d) ℝ) :
    (ekiTikhonovCovStep Γ C α Dfn).PosDef := by
  rw [ekiTikhonovCovStep_eq_kalmanMeasUpdateCov]
  exact posDef_kalmanMeasUpdateCov_of_posDef Dfn hC (hΓ.smul hα)
private lemma dotProduct_symm_mulVec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) (u v : Fin k → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  calc u ⬝ᵥ (M *ᵥ v)
      = ∑ i, ∑ j, u i * (M i j * v j) := by simp [dotProduct, mulVec, Finset.mul_sum]
    _ = ∑ j, ∑ i, v j * (M j i * u i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hji : M i j = M j i := by rw [← hM.apply i j]
        rw [hji]; ring
    _ = v ⬝ᵥ (M *ᵥ u) := by simp [dotProduct, mulVec, Finset.mul_sum]
private lemma weightedNormSq_sub_of_posDef {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : Γ.PosDef) (a b : Fin N → ℝ) :
    weightedNormSq Γ (a - b) =
      weightedNormSq Γ a - 2 * (b ⬝ᵥ (Γ⁻¹ *ᵥ a)) + weightedNormSq Γ b := by
  have hsymm : Γ⁻¹.IsSymm := hΓ.inv.isHermitian.isSymm
  rw [weightedNormSq_eq_dotProduct_inv hΓ (a - b), weightedNormSq_eq_dotProduct_inv hΓ a,
    weightedNormSq_eq_dotProduct_inv hΓ b, mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_symm_mulVec hsymm a b]
  ring
/-- Quadratic completion-of-squares identity for `ekiTikhonovObjective` along `mn + range(C)`. -/
theorem ekiTikhonovObjective_completion_of_squares {d N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hΓ : Γ.PosDef) (hC : C.PosSemidef) (hα : 0 < α)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn : Fin d → ℝ)
    {p : Fin d → ℝ} (hp : ∃ v : Fin d → ℝ, p - mn = C *ᵥ v) :
    let pStar := ekiTikhonovMeanStep Γ C α Λδ fn Dfn mn
    ekiTikhonovObjective Γ C α Λδ fn Dfn mn p =
      ekiTikhonovObjective Γ C α Λδ fn Dfn mn pStar +
        weightedNormSq Γ (Dfn *ᵥ (p - pStar)) + α * weightedNormSq C (p - pStar) := by
  intro pStar
  rcases hp with ⟨v, hv⟩
  set y := Λδ - fn; set S := Dfn * C * Dfnᵀ + α • Γ
  have hS_pos : S.PosDef := posDef_kalmanInnovCov Dfn hC (hΓ.smul hα)
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_pos.isUnit
  have hΓ_det : IsUnit Γ.det := (isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  set vStar : Fin d → ℝ := Dfnᵀ *ᵥ (S⁻¹ *ᵥ y)
  have hpStar_sub : pStar - mn = C *ᵥ vStar := by
    dsimp [pStar, ekiTikhonovMeanStep, vStar, y, S]
    rw [add_sub_cancel_left, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  set w : Fin d → ℝ := v - vStar
  have hp_sub_pStar : p - pStar = C *ᵥ w := by
    rw [show p - pStar = (p - mn) - (pStar - mn) by abel, hv, hpStar_sub, ← mulVec_sub]
  have hp_sub_mn : p - mn = C *ᵥ (vStar + w) := by dsimp [w]; rw [add_sub_cancel, hv]
  set rStar : Fin N → ℝ := y - Dfn *ᵥ (pStar - mn)
  have hrStar_eq : rStar = α • (Γ *ᵥ (S⁻¹ *ᵥ y)) := by
    dsimp [rStar]; rw [hpStar_sub]; dsimp [vStar]
    have hmat : y - Dfn *ᵥ (C *ᵥ (Dfnᵀ *ᵥ (S⁻¹ *ᵥ y))) = (S - Dfn * C * Dfnᵀ) *ᵥ (S⁻¹ *ᵥ y) := by
      have hSS : S *ᵥ (S⁻¹ *ᵥ y) = y := by
        rw [mulVec_mulVec, mul_nonsing_inv S hS_det, one_mulVec]
      rw [sub_mulVec, hSS, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rw [hmat, add_sub_cancel_left (Dfn * C * Dfnᵀ) (α • Γ), smul_mulVec]
  have hgrad_rStar : Dfnᵀ *ᵥ (Γ⁻¹ *ᵥ rStar) = α • vStar := by
    rw [hrStar_eq, mulVec_smul]
    calc Dfnᵀ *ᵥ (α • (Γ⁻¹ *ᵥ (Γ *ᵥ (S⁻¹ *ᵥ y))))
        = Dfnᵀ *ᵥ (α • (((Γ⁻¹ * Γ) *ᵥ (S⁻¹ *ᵥ y)))) := by rw [mulVec_mulVec]
      _ = α • vStar := by rw [nonsing_inv_mul Γ hΓ_det, one_mulVec, mulVec_smul]
  have hmisfit_arg : Λδ - fn - Dfn *ᵥ (p - mn) = rStar - Dfn *ᵥ (p - pStar) := by
    dsimp [rStar, y]; rw [show p - mn = (pStar - mn) + (p - pStar) by abel, mulVec_add]; abel
  have hmisfit : weightedNormSq Γ (Λδ - fn - Dfn *ᵥ (p - mn)) =
      weightedNormSq Γ rStar - 2 * α * ((C *ᵥ w) ⬝ᵥ vStar) +
        weightedNormSq Γ (Dfn *ᵥ (p - pStar)) := by
    rw [hmisfit_arg, weightedNormSq_sub_of_posDef hΓ rStar (Dfn *ᵥ (p - pStar))]
    have hcross : (Dfn *ᵥ (p - pStar)) ⬝ᵥ (Γ⁻¹ *ᵥ rStar) = α * ((C *ᵥ w) ⬝ᵥ vStar) := by
      calc (Dfn *ᵥ (p - pStar)) ⬝ᵥ (Γ⁻¹ *ᵥ rStar)
          = (Dfn *ᵥ (C *ᵥ w)) ⬝ᵥ (Γ⁻¹ *ᵥ rStar) := by rw [hp_sub_pStar]
        _ = ((C *ᵥ w) ᵥ* Dfnᵀ) ⬝ᵥ (Γ⁻¹ *ᵥ rStar) := by rw [vecMul_transpose]
        _ = (C *ᵥ w) ⬝ᵥ (Dfnᵀ *ᵥ (Γ⁻¹ *ᵥ rStar)) := (dotProduct_mulVec _ _ _).symm
        _ = α * ((C *ᵥ w) ⬝ᵥ vStar) := by rw [hgrad_rStar, dotProduct_smul, smul_eq_mul]
    rw [hcross]; ring
  have hCsymm : C.IsSymm := hC.isHermitian.isSymm
  have hreg : α * weightedNormSq C (p - mn) =
      α * weightedNormSq C (pStar - mn) + 2 * α * ((C *ᵥ w) ⬝ᵥ vStar) +
        α * weightedNormSq C (p - pStar) := by
    rw [hp_sub_mn, hpStar_sub, hp_sub_pStar, weightedNormSq_mulVec_self hC (vStar + w),
      weightedNormSq_mulVec_self hC vStar, weightedNormSq_mulVec_self hC w,
      mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_symm_mulVec hCsymm vStar w, dotProduct_comm w (C *ᵥ vStar)]
    have hcw : (C *ᵥ vStar) ⬝ᵥ w = (C *ᵥ w) ⬝ᵥ vStar := by
      rw [dotProduct_comm (C *ᵥ vStar) w, dotProduct_symm_mulVec hCsymm w vStar,
        dotProduct_comm vStar (C *ᵥ w)]
    rw [hcw]; ring
  unfold ekiTikhonovObjective; dsimp [rStar, y] at hmisfit; linarith
/-- Identification of `{p | ∃ v, p - mn = C *ᵥ v}` with any `S₀ : Submodule ℝ (Fin d → ℝ)`
satisfying `mn ∈ S₀` and `LinearMap.range C.mulVecLin = S₀`. -/
lemma affineRange_eq_submodule_of_range_eq {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {mn : Fin d → ℝ} {S₀ : Submodule ℝ (Fin d → ℝ)}
    (hmn : mn ∈ S₀) (hrange : LinearMap.range C.mulVecLin = S₀) :
    {p : Fin d → ℝ | ∃ v : Fin d → ℝ, p - mn = C *ᵥ v} = (S₀ : Set (Fin d → ℝ)) := by
  ext p
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  have hmem : p - mn ∈ S₀ ↔ p ∈ S₀ :=
    ⟨fun h ↦ by simpa using S₀.add_mem h hmn, fun h ↦ S₀.sub_mem h hmn⟩
  rw [← hmem, ← hrange, LinearMap.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
/-- Rank-deficient subspace variational optimality: `ekiTikhonovMeanStep` belongs to
`A := {p | ∃ v, p - mn = C *ᵥ v}` and is the unique minimizer of `ekiTikhonovObjective` on `A`. -/
theorem unique_isMinOn_ekiTikhonovObjective_range {d N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hΓ : Γ.PosDef) (hC : C.PosSemidef) (hα : 0 < α)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn : Fin d → ℝ) :
    let A : Set (Fin d → ℝ) := {p | ∃ v : Fin d → ℝ, p - mn = C *ᵥ v}
    let pStar := ekiTikhonovMeanStep Γ C α Λδ fn Dfn mn
    pStar ∈ A ∧
      IsMinOn (ekiTikhonovObjective Γ C α Λδ fn Dfn mn) A pStar ∧
      ∀ p ∈ A, IsMinOn (ekiTikhonovObjective Γ C α Λδ fn Dfn mn) A p → p = pStar := by
  intro A pStar
  have hpStar_mem : pStar ∈ A := by
    refine ⟨Dfnᵀ *ᵥ ((Dfn * C * Dfnᵀ + α • Γ)⁻¹ *ᵥ (Λδ - fn)), ?_⟩
    dsimp [pStar, ekiTikhonovMeanStep]
    rw [add_sub_cancel_left, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨hpStar_mem, ?_, ?_⟩
  · intro p hp
    change ekiTikhonovObjective Γ C α Λδ fn Dfn mn pStar ≤
      ekiTikhonovObjective Γ C α Λδ fn Dfn mn p
    rw [ekiTikhonovObjective_completion_of_squares hΓ hC hα Λδ fn Dfn mn hp]
    have h1 := weightedNormSq_nonneg Γ (Dfn *ᵥ (p - pStar))
    have h2 : 0 ≤ α * weightedNormSq C (p - pStar) :=
      mul_nonneg hα.le (weightedNormSq_nonneg C (p - pStar))
    linarith
  · intro p hp hp_min
    have hle : ekiTikhonovObjective Γ C α Λδ fn Dfn mn p ≤
        ekiTikhonovObjective Γ C α Λδ fn Dfn mn pStar := hp_min hpStar_mem
    rw [ekiTikhonovObjective_completion_of_squares hΓ hC hα Λδ fn Dfn mn hp] at hle
    have h1 := weightedNormSq_nonneg Γ (Dfn *ᵥ (p - pStar))
    have h2 := weightedNormSq_nonneg C (p - pStar)
    have hα_nonneg : 0 ≤ α * weightedNormSq C (p - pStar) := mul_nonneg hα.le h2
    have hreg_zero : weightedNormSq C (p - pStar) = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hα.ne'
    have hC_ker := (weightedNormSq_eq_zero_iff_of_posSemidef hC (p - pStar)).mp hreg_zero
    rcases hp with ⟨v, hv⟩; rcases hpStar_mem with ⟨vStar, hvStar⟩
    have hw : p - pStar = C *ᵥ (v - vStar) := by
      rw [show p - pStar = (p - mn) - (pStar - mn) by abel, hv, hvStar, ← mulVec_sub]
    have hnorm_zero : (p - pStar) ⬝ᵥ (p - pStar) = 0 := by
      calc (p - pStar) ⬝ᵥ (p - pStar)
          = (C *ᵥ (v - vStar)) ⬝ᵥ (p - pStar) := by rw [← hw]
        _ = (v - vStar) ⬝ᵥ (C *ᵥ (p - pStar)) := by
              rw [dotProduct_comm, dotProduct_symm_mulVec hC.isHermitian.isSymm, dotProduct_comm]
        _ = 0 := by rw [hC_ker, dotProduct_zero]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hnorm_zero)
/-- Submodule formulation of rank-deficient Tikhonov optimality on $S_0$. -/
theorem unique_isMinOn_ekiTikhonovObjective_submodule {d N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    {S₀ : Submodule ℝ (Fin d → ℝ)} {mn : Fin d → ℝ}
    (hΓ : Γ.PosDef) (hC : C.PosSemidef) (hα : 0 < α)
    (hmn : mn ∈ S₀) (hrange : LinearMap.range C.mulVecLin = S₀)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) :
    let pStar := ekiTikhonovMeanStep Γ C α Λδ fn Dfn mn
    pStar ∈ S₀ ∧
      IsMinOn (ekiTikhonovObjective Γ C α Λδ fn Dfn mn) (S₀ : Set (Fin d → ℝ)) pStar ∧
      ∀ p ∈ S₀, IsMinOn (ekiTikhonovObjective Γ C α Λδ fn Dfn mn) (S₀ : Set (Fin d → ℝ)) p →
        p = pStar := by
  have hset := affineRange_eq_submodule_of_range_eq hmn hrange
  have h := unique_isMinOn_ekiTikhonovObjective_range hΓ hC hα Λδ fn Dfn mn
  dsimp only at h ⊢
  rw [hset] at h
  exact ⟨h.1, h.2.1, fun p hp ↦ h.2.2 p hp⟩
/-- Full-rank global Tikhonov variational optimality on `Set.univ : Set (Fin d → ℝ)`. -/
theorem unique_isMinOn_ekiTikhonovObjective_univ {d N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hΓ : Γ.PosDef) (hC : C.PosDef) (hα : 0 < α)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn : Fin d → ℝ) :
    let pStar := ekiTikhonovMeanStep Γ C α Λδ fn Dfn mn
    IsMinOn (ekiTikhonovObjective Γ C α Λδ fn Dfn mn) Set.univ pStar ∧
      ∀ p : Fin d → ℝ, IsMinOn (ekiTikhonovObjective Γ C α Λδ fn Dfn mn) Set.univ p →
        p = pStar := by
  have hA_univ : {p : Fin d → ℝ | ∃ v : Fin d → ℝ, p - mn = C *ᵥ v} = Set.univ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨C⁻¹ *ᵥ (p - mn), ?_⟩
    rw [mulVec_mulVec, mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp hC.isUnit), one_mulVec]
  have h := unique_isMinOn_ekiTikhonovObjective_range hΓ hC.posSemidef hα Λδ fn Dfn mn
  dsimp only at h
  rw [hA_univ] at h
  exact ⟨h.2.1, fun p hp ↦ h.2.2 p (Set.mem_univ p) hp⟩
/-- Scaling the Tikhonov objective *inside* $\mathrm{argmin}$ by $\frac{1}{2}$ preserves
`ekiTikhonovMeanStep` as the unique global minimizer. -/
theorem unique_isMinOn_half_ekiTikhonovObjective_univ {d N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hΓ : Γ.PosDef) (hC : C.PosDef) (hα : 0 < α)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn : Fin d → ℝ) :
    let pStar := ekiTikhonovMeanStep Γ C α Λδ fn Dfn mn
    let objHalf : (Fin d → ℝ) → ℝ := fun p ↦ (1 / 2 : ℝ) * ekiTikhonovObjective Γ C α Λδ fn Dfn mn p
    IsMinOn objHalf Set.univ pStar ∧
      ∀ p : Fin d → ℝ, IsMinOn objHalf Set.univ p → p = pStar := by
  intro pStar objHalf
  have h := unique_isMinOn_ekiTikhonovObjective_univ hΓ hC hα Λδ fn Dfn mn
  dsimp only at h
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ h.2 p fun q hq ↦ ?_⟩
  · have hle : ekiTikhonovObjective Γ C α Λδ fn Dfn mn pStar ≤
        ekiTikhonovObjective Γ C α Λδ fn Dfn mn p := h.1 hp
    change (1 / 2 : ℝ) * ekiTikhonovObjective Γ C α Λδ fn Dfn mn pStar ≤
      (1 / 2 : ℝ) * ekiTikhonovObjective Γ C α Λδ fn Dfn mn p
    linarith
  · have hle : objHalf p ≤ objHalf q := hp hq
    dsimp [objHalf] at hle
    change ekiTikhonovObjective Γ C α Λδ fn Dfn mn p ≤
      ekiTikhonovObjective Γ C α Λδ fn Dfn mn q
    linarith
/-- Counterexample to placing the factor $\frac{1}{2}$ *outside* $\mathrm{argmin}$: for `mn ≠ 0`
and `Λδ = fn`, `(1 / 2 : ℝ) • pStar ≠ ekiTikhonovMeanStep Γ C α fn fn Dfn mn`. -/
theorem half_minimizer_ne_ekiTikhonovMeanStep {d N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ} {mn : Fin d → ℝ}
    (hΓ : Γ.PosDef) (hC : C.PosDef) (hα : 0 < α) (hmn : mn ≠ 0)
    (fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) :
    ∃! pStar : Fin d → ℝ, IsMinOn (ekiTikhonovObjective Γ C α fn fn Dfn mn) Set.univ pStar ∧
      pStar = mn ∧
      (1 / 2 : ℝ) • pStar ≠ ekiTikhonovMeanStep Γ C α fn fn Dfn mn := by
  have h := unique_isMinOn_ekiTikhonovObjective_univ hΓ hC hα fn fn Dfn mn
  dsimp only at h
  rw [ekiTikhonovMeanStep_same] at h
  have hhalf_ne : (1 / 2 : ℝ) • mn ≠ mn := by
    intro heq; apply hmn; ext i; have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
  refine ⟨mn, ⟨h.1, rfl, by simpa [ekiTikhonovMeanStep_same] using hhalf_ne⟩, fun p hp ↦ h.2 p hp.1⟩
/-- Rotor specialization (`d = 5`, `N = 7`, `α = 1`, `mn = ![2e11, 2e8, 7.6923e10, 5e8, 0.3]`):
multiplying the unique Tikhonov minimizer by `1 / 2` disagrees with `ekiTikhonovMeanStep`. -/
theorem rotor_five_seven_half_minimizer_ne_ekiTikhonovMeanStep
    (fn : Fin 7 → ℝ) (Dfn : Matrix (Fin 7) (Fin 5) ℝ) :
    let mn : Fin 5 → ℝ := ![2e11, 2e8, 7.6923e10, 5e8, 0.3]
    let Γ : Matrix (Fin 7) (Fin 7) ℝ := 1
    let C : Matrix (Fin 5) (Fin 5) ℝ := 1
    ∃! pStar : Fin 5 → ℝ, IsMinOn (ekiTikhonovObjective Γ C 1 fn fn Dfn mn) Set.univ pStar ∧
      pStar = mn ∧
      (1 / 2 : ℝ) • pStar ≠ ekiTikhonovMeanStep Γ C 1 fn fn Dfn mn := by
  intro mn Γ C
  have hmn : mn ≠ 0 := by intro h; have h0 : mn 0 = 0 := congrFun h 0; norm_num [mn] at h0
  exact half_minimizer_ne_ekiTikhonovMeanStep PosDef.one PosDef.one zero_lt_one hmn fn Dfn

/-! #### Linearized EKI Sample and Population Moment Bridges -/

/-- Sample-level linearized EKI bridge: for `0 < J`, affine forward map
`f p = fn + Dfn *ᵥ (p - ensembleMean ens)`, and `ensembleMean η = 0`, the updated sample mean
equals `ekiTikhonovMeanStep Γ (sampleCovPP ens) α Λδ fn Dfn (ensembleMean ens)`. -/
theorem ensembleMean_ekiStep_linearized {J d N : ℕ}
    {f : (Fin d → ℝ) → (Fin N → ℝ)} (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ)
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ)
    {η : Fin J → Fin N → ℝ} {ens : Fin J → Fin d → ℝ}
    (hJ : 0 < J)
    (hf : ∀ p : Fin d → ℝ, f p = fn + Dfn *ᵥ (p - ensembleMean ens))
    (hη : ensembleMean η = 0) :
    ensembleMean (ekiStep f Γ α Λδ η ens) =
      ekiTikhonovMeanStep Γ (sampleCovPP ens) α Λδ fn Dfn (ensembleMean ens) := by
  set mn := ensembleMean ens
  have hmean_f : ensembleMean (f ∘ ens) = fn := by
    have hcomp : (f ∘ ens) = fun j ↦ fn + Dfn *ᵥ (ens j - mn) := funext fun j ↦ hf (ens j)
    rw [hcomp, ensembleMean, Finset.sum_add_distrib, ← mulVec_sum,
      sum_sub_ensembleMean_eq_zero hJ ens, mulVec_zero, add_zero]
    exact ensembleMean_const hJ fn
  have hdev_f : ∀ j : Fin J, (f ∘ ens) j - ensembleMean (f ∘ ens) = Dfn *ᵥ (ens j - mn) :=
    fun j ↦ by rw [Function.comp_apply, hf (ens j), hmean_f, add_sub_cancel_left]
  have hrow : ∀ j : Fin J, ∀ m : Fin N,
      (f ∘ ens) j m - ensembleMean (f ∘ ens) m = ∑ a : Fin d, Dfn m a * (ens j a - mn a) :=
    fun j m ↦ by simpa [mulVec, dotProduct] using congrFun (hdev_f j) m
  have hPG : sampleCovPG ens (f ∘ ens) = sampleCovPP ens * Dfnᵀ := by
    ext i k
    simp only [sampleCovPG_apply, sampleCovPP_apply, Matrix.mul_apply, transpose_apply, hrow]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hGG : sampleCovGG (f ∘ ens) = Dfn * sampleCovPP ens * Dfnᵀ := by
    ext i k
    have hL : sampleCovGG (f ∘ ens) i k = ∑ b : Fin d, ∑ a : Fin d, ∑ j : Fin J,
        ((J : ℝ) - 1)⁻¹ * (Dfn i a * (ens j a - mn a) * (Dfn k b * (ens j b - mn b))) := by
      simp only [sampleCovGG_apply, hrow, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
    have hR : (Dfn * sampleCovPP ens * Dfnᵀ) i k = ∑ b : Fin d, ∑ a : Fin d, ∑ j : Fin J,
        ((J : ℝ) - 1)⁻¹ * (Dfn i a * (ens j a - mn a) * (Dfn k b * (ens j b - mn b))) := by
      simp only [sampleCovPP_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    exact hL.trans hR.symm
  set K := sampleCovPG ens (f ∘ ens) * (sampleCovGG (f ∘ ens) + α • Γ)⁻¹
  have hK : K = sampleCovPP ens * Dfnᵀ * (Dfn * sampleCovPP ens * Dfnᵀ + α • Γ)⁻¹ := by
    dsimp [K]; rw [hPG, hGG]
  have hsum_innov : (J : ℝ)⁻¹ • ∑ j : Fin J, (Λδ + Real.sqrt α • η j - f (ens j)) = Λδ - fn := by
    have hterm : (fun j : Fin J ↦ Λδ + Real.sqrt α • η j - f (ens j)) =
        fun j ↦ (Λδ - fn) + Real.sqrt α • η j - Dfn *ᵥ (ens j - mn) := by
      ext j; simp [hf (ens j)]; ring
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← mulVec_sum,
      sum_sub_ensembleMean_eq_zero hJ ens, mulVec_zero, sub_zero, smul_add,
      smul_comm (J : ℝ)⁻¹ (Real.sqrt α)]
    change ensembleMean (fun _ : Fin J ↦ Λδ - fn) + Real.sqrt α • ensembleMean η = Λδ - fn
    rw [ensembleMean_const hJ (Λδ - fn), hη, smul_zero, add_zero]
  rw [ensembleMean, Finset.sum_congr rfl fun j _ ↦ ekiStep_apply f Γ α Λδ η ens j,
    Finset.sum_add_distrib, smul_add, ← mulVec_sum, ← mulVec_smul, hsum_innov]
  change mn + K *ᵥ (Λδ - fn) = ekiTikhonovMeanStep Γ (sampleCovPP ens) α Λδ fn Dfn mn
  rw [hK, ekiTikhonovMeanStep_def]
/-- Population-level linearized EKI first- and second-moment bridge on `(Ω, P)`. -/
theorem ekiPopulationMean_and_cov_linearized
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d N : ℕ} {X : Ω → Fin d → ℝ} {η : Ω → Fin N → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (Λδ fn : Fin N → ℝ) (Dfn : Matrix (Fin N) (Fin d) ℝ) (mn : Fin d → ℝ)
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hη : ∀ j, MemLp (fun ω ↦ η ω j) 2 P)
    (hUncorr : IsVecUncorrelated P X η)
    (hMeanX : vecMean P X = mn) (hCovX : vecCov P X = C) (hC : C.PosSemidef)
    (hMeanη : vecMean P η = 0) (hCovη : vecCov P η = Γ) (hΓ : Γ.PosDef) (hα : 0 < α) :
    let K := C * Dfnᵀ * (Dfn * C * Dfnᵀ + α • Γ)⁻¹
    let X' : Ω → Fin d → ℝ := fun ω ↦
      X ω + K *ᵥ (Λδ + Real.sqrt α • η ω - (fn + Dfn *ᵥ (X ω - mn)))
    vecMean P X' = ekiTikhonovMeanStep Γ C α Λδ fn Dfn mn ∧
      vecCov P X' = ekiTikhonovCovStep Γ C α Dfn := by
  intro K X'
  have hK_gain : K = kalmanFilterGain Dfn (α • Γ) C := rfl
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - K * Dfn
  set B : Matrix (Fin d) (Fin N) ℝ := Real.sqrt α • K
  set c : Fin d → ℝ := K *ᵥ (Λδ - fn + Dfn *ᵥ mn)
  have hX'_decomp : X' = fun ω ↦ (A *ᵥ X ω + B *ᵥ η ω) + c := by
    ext ω i; dsimp [X', A, B, c]
    simp only [sub_mulVec, one_mulVec, mulVec_mulVec, smul_mulVec, mulVec_add, mulVec_sub,
      mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    ring
  have hAX_int : ∀ i, Integrable (fun ω ↦ (A *ᵥ X ω) i) P :=
    fun i ↦ (memLp_mulVec A hX i).integrable one_le_two
  have hBη_int : ∀ i, Integrable (fun ω ↦ (B *ᵥ η ω) i) P :=
    fun i ↦ (memLp_mulVec B hη i).integrable one_le_two
  have hX_int : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hX i).integrable one_le_two
  have hη_int : ∀ j, Integrable (fun ω ↦ η ω j) P := fun j ↦ (hη j).integrable one_le_two
  constructor
  · rw [hX'_decomp]
    have hmean1 := vecMean_add (P := P) (X := fun ω ↦ A *ᵥ X ω + B *ᵥ η ω) (Y := fun _ ↦ c)
      (fun i ↦ (hAX_int i).add (hBη_int i)) (fun i ↦ integrable_const (c i))
    have hmean2 := vecMean_add (P := P) hAX_int hBη_int
    rw [hmean1, hmean2, vecMean_mulVec A hX_int, vecMean_mulVec B hη_int, vecMean_const P c,
      hMeanX, hMeanη, mulVec_zero, add_zero]
    dsimp [A, c]; rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, ekiTikhonovMeanStep_def]
    abel
  · rw [hX'_decomp]
    have hcov1 := vecCov_add_const (P := P) (X := fun ω ↦ A *ᵥ X ω + B *ᵥ η ω)
      (fun i ↦ (hAX_int i).add (hBη_int i)) c
    rw [hcov1]
    have hUncorr_AB : IsVecUncorrelated P (fun ω ↦ A *ᵥ X ω) (fun ω ↦ B *ᵥ η ω) :=
      isVecUncorrelated_mulVec_right (fun i ↦ memLp_mulVec A hX i) hη
        (isVecUncorrelated_mulVec_left hX hη hUncorr A) B
    rw [vecCov_add_of_isVecUncorrelated (fun i ↦ memLp_mulVec A hX i)
      (fun i ↦ memLp_mulVec B hη i) hUncorr_AB,
      vecCov_mulVec A hX, vecCov_mulVec B hη, hCovX, hCovη]
    have hB_quad : B * Γ * Bᵀ = K * (α • Γ) * Kᵀ := by
      ext i j
      simp only [B, Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      calc Real.sqrt α * K i b * Γ b a * (Real.sqrt α * K j a)
          = (Real.sqrt α * Real.sqrt α) * (K i b * Γ b a * K j a) := by ring
        _ = α * (K i b * Γ b a * K j a) := by rw [Real.mul_self_sqrt hα.le]
        _ = K i b * (α * Γ b a) * K j a := by ring
    rw [hB_quad]; dsimp [A]
    rw [hK_gain, ← kalmanMeasUpdateCov_eq_joseph Dfn hC (hΓ.smul hα),
      ← ekiTikhonovCovStep_eq_kalmanMeasUpdateCov]

/-! ### Section 5: Stopping Criteria, Discrepancy Principle, and Relative Error -/

/-- Elementwise relative change $r_{n+1}^{(j, i)} = \frac{|p_{n+1}^{(j, i)} - p_n^{(j, i)}|}
{p_n^{(j, i)}}$. -/
noncomputable def ekiRelChange {J d : ℕ} (ensNext ensCurr : Fin J → Fin d → ℝ)
    (j : Fin J) (i : Fin d) : ℝ := |ensNext j i - ensCurr j i| / ensCurr j i
/-- Definitional unfolding of `ekiRelChange`. -/
lemma ekiRelChange_def {J d : ℕ} (ensNext ensCurr : Fin J → Fin d → ℝ)
    (j : Fin J) (i : Fin d) :
    ekiRelChange ensNext ensCurr j i = |ensNext j i - ensCurr j i| / ensCurr j i := by rfl
/-- Zero relative change when successive ensembles coincide. -/
@[simp, grind =] lemma ekiRelChange_self {J d : ℕ} (ens : Fin J → Fin d → ℝ)
    (j : Fin J) (i : Fin d) : ekiRelChange ens ens j i = 0 := by simp [ekiRelChange]
/-- Euclidean Frobenius norm $\|\mathbf{r}_{n+1}\|_2$ of the ensemble relative-change array. -/
noncomputable def ekiRelChangeNorm {J d : ℕ} (ensNext ensCurr : Fin J → Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin J, ∑ i : Fin d, (ekiRelChange ensNext ensCurr j i) ^ 2)
/-- Normalized ensemble spread variance relative to `ensembleMean ens`. -/
noncomputable def ekiNormalizedSpreadVar {J d : ℕ} (ens : Fin J → Fin d → ℝ) : ℝ :=
  ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, ∑ i : Fin d, (ens j i / ensembleMean ens i - 1) ^ 2
/-- Noiseless EKI stopping predicate with change tolerance `tolC` and variance tolerance `tolV`. -/
def SatisfiesNoiselessStopping {J d : ℕ} (tolC tolV : ℝ)
    (ensNext ensCurr : Fin J → Fin d → ℝ) : Prop :=
  ekiRelChangeNorm ensNext ensCurr ≤ tolC ∧ ekiNormalizedSpreadVar ensNext ≤ tolV
/-- Definitional characterization of `SatisfiesNoiselessStopping`. -/
@[simp, grind =] lemma satisfiesNoiselessStopping_iff {J d : ℕ} (tolC tolV : ℝ)
    (ensNext ensCurr : Fin J → Fin d → ℝ) :
    SatisfiesNoiselessStopping tolC tolV ensNext ensCurr ↔
      ekiRelChangeNorm ensNext ensCurr ≤ tolC ∧ ekiNormalizedSpreadVar ensNext ≤ tolV := Iff.rfl
/-- For `1 < J` and nonzero mean coordinates, zero spread variance means ensemble collapse. -/
theorem ekiNormalizedSpreadVar_eq_zero_iff {J d : ℕ} (hJ : 1 < J)
    {ens : Fin J → Fin d → ℝ} (hmean : ∀ i : Fin d, ensembleMean ens i ≠ 0) :
    ekiNormalizedSpreadVar ens = 0 ↔ ∀ j : Fin J, ens j = ensembleMean ens := by
  have hJ_ne : ((J : ℝ) - 1)⁻¹ ≠ 0 :=
    inv_ne_zero (sub_pos.mpr (Nat.one_lt_cast.mpr hJ)).ne'
  rw [ekiNormalizedSpreadVar, mul_eq_zero, or_iff_right hJ_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, true_implies,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, sub_eq_zero]
  refine forall_congr' fun j ↦ ?_
  rw [funext_iff]; exact forall_congr' fun i ↦ div_eq_one_iff_eq (hmean i)

/-- Coordinatewise parameter relative error $E_{r, i} = \frac{|p_{\mathrm{true}, i} -
\bar{p}_{N, i}|}{p_{\mathrm{true}, i}}$. -/
noncomputable def paramRelError {d : ℕ} (pTrue pEst : Fin d → ℝ) (i : Fin d) : ℝ :=
  |pTrue i - pEst i| / pTrue i
/-- Definitional unfolding of `paramRelError pTrue pEst i`. -/
lemma paramRelError_def {d : ℕ} (pTrue pEst : Fin d → ℝ) (i : Fin d) :
    paramRelError pTrue pEst i = |pTrue i - pEst i| / pTrue i := by rfl
/-- Zero relative error when `pEst = pTrue`. -/
@[simp, grind =] lemma paramRelError_self {d : ℕ} (pTrue : Fin d → ℝ) (i : Fin d) :
    paramRelError pTrue pTrue i = 0 := by simp [paramRelError]
/-- Nonnegativity of `paramRelError` for positive ground-truth parameter `0 < pTrue i`. -/
theorem paramRelError_nonneg {d : ℕ} {pTrue : Fin d → ℝ} (pEst : Fin d → ℝ)
    {i : Fin d} (hp : 0 < pTrue i) :
    0 ≤ paramRelError pTrue pEst i := div_nonneg (abs_nonneg _) hp.le
/-- For `0 < pTrue i`, `paramRelError pTrue pEst i = 0 ↔ pEst i = pTrue i`. -/
theorem paramRelError_eq_zero_iff {d : ℕ} {pTrue pEst : Fin d → ℝ}
    {i : Fin d} (hp : 0 < pTrue i) :
    paramRelError pTrue pEst i = 0 ↔ pEst i = pTrue i := by
  rw [paramRelError, div_eq_zero_iff, or_iff_left hp.ne', abs_eq_zero, sub_eq_zero, eq_comm]

/-- Discrepancy-principle stopping condition
$\|\Gamma^{-1/2}(\bm{\Lambda}^\delta - f(\bar{\mathbf{p}}))\|_2^2 \le
\|\Gamma^{-1/2} \bm{\eta}_{\mathrm{noise}}\|_2^2$. -/
def SatisfiesDiscrepancyPrinciple {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (Λδ noiseVec : Fin N → ℝ) (pBar : Fin d → ℝ) : Prop :=
  weightedNormSq Γ (Λδ - f pBar) ≤ weightedNormSq Γ noiseVec
/-- Definitional characterization of `SatisfiesDiscrepancyPrinciple`. -/
@[simp, grind =] lemma satisfiesDiscrepancyPrinciple_iff {d N : ℕ}
    (f : (Fin d → ℝ) → (Fin N → ℝ)) (Γ : Matrix (Fin N) (Fin N) ℝ)
    (Λδ noiseVec : Fin N → ℝ) (pBar : Fin d → ℝ) :
    SatisfiesDiscrepancyPrinciple f Γ Λδ noiseVec pBar ↔
      weightedNormSq Γ (Λδ - f pBar) ≤ weightedNormSq Γ noiseVec := Iff.rfl
/-- Equivalence between `SatisfiesDiscrepancyPrinciple` and the unsquared norm inequality. -/
theorem satisfiesDiscrepancyPrinciple_iff_norm_le {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    (Γ : Matrix (Fin N) (Fin N) ℝ) (Λδ noiseVec : Fin N → ℝ) (pBar : Fin d → ℝ) :
    SatisfiesDiscrepancyPrinciple f Γ Λδ noiseVec pBar ↔
      ‖WithLp.toLp 2 (posSemidefRpow (-(1 / 2 : ℝ)) Γ *ᵥ (Λδ - f pBar))‖ ≤
        ‖WithLp.toLp 2 (posSemidefRpow (-(1 / 2 : ℝ)) Γ *ᵥ noiseVec)‖ := by
  rw [SatisfiesDiscrepancyPrinciple, weightedNormSq, weightedNormSq]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Closed-form diagonal formula for `weightedNormSq (multNoiseCov Λ δ) v` when `δ > 0` and
`∀ i, 0 < Λ i`. -/
theorem weightedNormSq_multNoiseCov {N : ℕ} {Λ : Fin N → ℝ} {δ : ℝ}
    (hΛ : ∀ i : Fin N, 0 < Λ i) (hδ : 0 < δ) (v : Fin N → ℝ) :
    weightedNormSq (multNoiseCov Λ δ) v = δ⁻¹ ^ 2 * ∑ i : Fin N, (v i / Λ i) ^ 2 := by
  have hpos : (multNoiseCov Λ δ).PosDef := posDef_multNoiseCov hδ.ne' fun i ↦ (hΛ i).ne'
  have hinv_eq : (multNoiseCov Λ δ)⁻¹ = diagonal fun i ↦ (Λ i ^ 2 * δ ^ 2)⁻¹ := by
    refine inv_eq_left_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij
      have hΛi : Λ i ≠ 0 := (hΛ i).ne'
      simp only [multNoiseCov, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq]
      field_simp [hΛi, hδ.ne']
    · simp [multNoiseCov, hij]
  rw [weightedNormSq_eq_dotProduct_inv hpos, hinv_eq]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hΛi : Λ i ≠ 0 := (hΛ i).ne'
  field_simp [hΛi, hδ.ne']

/-- Specialization of `weightedNormSq_multNoiseCov` to the EKI data residual `Λδ - f pBar`. -/
theorem weightedNormSq_multNoiseCov_residual {d N : ℕ} (f : (Fin d → ℝ) → (Fin N → ℝ))
    {Λ Λδ : Fin N → ℝ} {δ : ℝ} (hΛ : ∀ i : Fin N, 0 < Λ i) (hδ : 0 < δ) (pBar : Fin d → ℝ) :
    weightedNormSq (multNoiseCov Λ δ) (Λδ - f pBar) =
      δ⁻¹ ^ 2 * ∑ i : Fin N, ((Λδ i - f pBar i) / Λ i) ^ 2 :=
  weightedNormSq_multNoiseCov hΛ hδ (Λδ - f pBar)
/-- For multiplicative observations `Λδ i = multNoisyObs (Λ i) (ζ i)`, the discrepancy
principle holds at any `pTrue` satisfying `f pTrue = Λ`. -/
theorem satisfiesDiscrepancyPrinciple_true_param {d N : ℕ}
    {f : (Fin d → ℝ) → (Fin N → ℝ)} (Γ : Matrix (Fin N) (Fin N) ℝ)
    {Λ ζ : Fin N → ℝ} {pTrue : Fin d → ℝ} (hf : f pTrue = Λ) :
    let Λδ : Fin N → ℝ := fun i ↦ multNoisyObs (Λ i) (ζ i)
    SatisfiesDiscrepancyPrinciple f Γ Λδ (Λδ - Λ) pTrue := by
  intro Λδ; rw [SatisfiesDiscrepancyPrinciple, hf]
/-- Asymptotic $\tau$-discrepancy principle along sequences `seq n → pTrue`. -/
theorem eventually_tau_discrepancyPrinciple_of_tendsto {d N : ℕ}
    {f : (Fin d → ℝ) → (Fin N → ℝ)} {Λ ζ : Fin N → ℝ} {δ τ : ℝ}
    {pTrue : Fin d → ℝ} {seq : ℕ → Fin d → ℝ}
    (hf_cont : ContinuousAt f pTrue) (hf_true : f pTrue = Λ)
    (hΛ : ∀ i : Fin N, 0 < Λ i) (hδ : 0 < δ)
    (hζ : ∃ i : Fin N, ζ i ≠ 0) (hτ : 1 < τ)
    (hseq : Tendsto seq atTop (nhds pTrue)) :
    let Λδ : Fin N → ℝ := fun i ↦ multNoisyObs (Λ i) (ζ i)
    let Γ := multNoiseCov Λ δ
    ∀ᶠ n in atTop,
      weightedNormSq Γ (Λδ - f (seq n)) ≤ τ ^ 2 * weightedNormSq Γ (Λδ - Λ) := by
  intro Λδ Γ
  have hnoise_pos : 0 < weightedNormSq Γ (Λδ - Λ) := by
    rw [weightedNormSq_multNoiseCov hΛ hδ (Λδ - Λ)]
    rcases hζ with ⟨i₀, hi₀⟩
    have hterm_eq : ∀ i : Fin N, ((Λδ - Λ) i / Λ i) ^ 2 = (ζ i) ^ 2 := fun i ↦ by
      have hsub : Λδ i - Λ i = Λ i * ζ i := by
        dsimp [Λδ]; rw [multNoisyObs_eq_add, add_sub_cancel_left]
      rw [Pi.sub_apply, hsub, mul_div_cancel_left₀ _ (hΛ i).ne']
    have hsum_pos : 0 < ∑ i : Fin N, ((Λδ - Λ) i / Λ i) ^ 2 := by
      simp_rw [hterm_eq]
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero hδ.ne')) hsum_pos
  have hτ_sq : 1 < τ ^ 2 := by nlinarith
  have hstrict : weightedNormSq Γ (Λδ - Λ) < τ ^ 2 * weightedNormSq Γ (Λδ - Λ) := by nlinarith
  have hcont_quad : Continuous (fun v : Fin N → ℝ ↦ weightedNormSq Γ v) := by
    have hfun : (fun v : Fin N → ℝ ↦ weightedNormSq Γ v) =
        fun v ↦ δ⁻¹ ^ 2 * ∑ i : Fin N, (v i / Λ i) ^ 2 :=
      funext (weightedNormSq_multNoiseCov hΛ hδ)
    rw [hfun]; fun_prop
  have htend_res : Tendsto (fun n ↦ Λδ - f (seq n)) atTop (nhds (Λδ - Λ)) := by
    rw [← hf_true]; exact tendsto_const_nhds.sub (hf_cont.tendsto.comp hseq)
  have htend_norm : Tendsto (fun n ↦ weightedNormSq Γ (Λδ - f (seq n))) atTop
      (nhds (weightedNormSq Γ (Λδ - Λ))) := (hcont_quad.tendsto _).comp htend_res
  exact (htend_norm.eventually (gt_mem_nhds hstrict)).mono fun _ hn ↦ hn.le

end Papers.arxiv_2405_06388
