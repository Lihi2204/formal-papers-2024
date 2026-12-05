module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v1),
   https://arxiv.org/abs/2407.12225v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2407_12225.ExpectationBound

import PaperLib.Analysis.ODE.LogarithmicNorm
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiDriverIto
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Integral.Prod

/-!
# LTI Expectation vs Gaussian Concentration Comparison (`arXiv:2407.12225v1`, Section IV-B)

Exact variation-of-constants representation, mean, covariance matrix `\Sigma(t)`, Loewner bounds,
Gaussianity, sub-Gaussian norm tail bounds `\eqref{eq:bound1}`, `\eqref{eq: cov(X_t)}`,
`\eqref{eq: bound cov(X_t)}`, `\eqref{eq: Gaussian tail}`, and `\eqref{eq:bound2}` for the LTI
system `\eqref{eq:LS}`–`\eqref{eq:LD}`.

## Main declarations

* `Papers.arxiv_2407_12225.ltiDrift`, `Papers.arxiv_2407_12225.ltiDiffusion`,
  `Papers.arxiv_2407_12225.hasBoundedSystemRates_lti`.
* `Papers.arxiv_2407_12225.ltiMarkovRadius`, `Papers.arxiv_2407_12225.prob_lti_markov_bound`,
  `Papers.arxiv_2407_12225.prob_lti_markov_bound_of_matrixMeasure_eq_zero`.
* `Papers.arxiv_2407_12225.ltiCovMatrix`, `Papers.arxiv_2407_12225.posSemidef_ltiCovMatrix`,
  `Papers.arxiv_2407_12225.lti_sub_det_eq_multiLocalItoIntegral`,
  `Papers.arxiv_2407_12225.integral_lti_eq_det`,
  `Papers.arxiv_2407_12225.vecCrossMoment_lti_sub_det`.
* `Papers.arxiv_2407_12225.ltiCovMatrix_le_exp_of_ne_zero`,
  `Papers.arxiv_2407_12225.isGaussian_map_lti_sub_det`,
  `Papers.arxiv_2407_12225.isSubgaussianVec_lti_sub_det`,
  `Papers.arxiv_2407_12225.prob_lti_cov_tail_bound`,
  `Papers.arxiv_2407_12225.ltiGaussianRadius`,
  `Papers.arxiv_2407_12225.prob_lti_gaussian_bound`.

## Source correspondence

* `main.tex` (`arXiv:2407.12225v1`, Section IV-B):
  * `\eqref{eq:LS}`, `\eqref{eq:LD}`, `\eqref{eq:bound1}`: `ltiDrift`, `ltiDiffusion`,
    `ltiMarkovRadius`, `prob_lti_markov_bound`.
  * `\eqref{eq: cov(X_t)}`, `\eqref{eq: bound cov(X_t)}`: `ltiCovMatrix`,
    `vecCrossMoment_lti_sub_det`, `ltiCovMatrix_le_exp_of_ne_zero`.
  * `\eqref{eq: Gaussian tail}`, `\eqref{eq:bound2}`: `prob_lti_cov_tail_bound`,
    `ltiGaussianRadius`, `prob_lti_gaussian_bound`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev IocVol (T : ℝ≥0) := nnvolume.restrict (Set.Ioc 0 T)

private lemma isPred_det {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] (z : ℝ≥0 → E) (hz : Continuous z) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ z s) :=
  (show StronglyAdapted ℱ (fun s (_ : Ω) ↦ z s) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦ hz

private lemma isPred_sub_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    {X : ℝ≥0 → Ω → Euc n} (hX : IsStronglyPredictable ℱ X) {x : ℝ≥0 → Euc n} (hx : Continuous x) :
    IsStronglyPredictable ℱ (fun s ω ↦ X s ω - x s) := hX.sub (isPred_det x hx)

private lemma isPred_clm {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : ℝ≥0 → Ω → E} (hZ : IsStronglyPredictable ℱ Z) (L : E →L[ℝ] F) :
    IsStronglyPredictable ℱ (fun s ω ↦ L (Z s ω)) :=
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; L.continuous.comp_stronglyMeasurable hZ

/-- LTI drift field `f(x, u, t) = A x + B u` of `\eqref{eq:LS}` and `\eqref{eq:LD}`. -/
def ltiDrift {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) (_ : ℝ≥0) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp)

/-- Definitional unfolding of `ltiDrift`. -/
theorem ltiDrift_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) (t : ℝ≥0) :
    ltiDrift A B x u t = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) := by rfl

@[simp, grind =] theorem ltiDrift_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p))
    (t : ℝ≥0) (i : Fin n) :
    (ltiDrift A B x u t).ofLp i = (A *ᵥ x.ofLp) i + (B *ᵥ u.ofLp) i := by rfl

/-- Constant isotropic LTI diffusion matrix `g_t(x) = \sigma I_n` of `\eqref{eq:LS}`. -/
def ltiDiffusion (n : ℕ) (σ : ℝ) (_ : ℝ≥0) (_ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := σ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `ltiDiffusion`. -/
theorem ltiDiffusion_def (n : ℕ) (σ : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    ltiDiffusion n σ t x = σ • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp, grind =] theorem ltiDiffusion_apply (n : ℕ) (σ : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ltiDiffusion n σ t x i j = if i = j then σ else 0 := by
  simp [ltiDiffusion_def, Matrix.one_apply]

/-- The LTI system `\eqref{eq:LS}` satisfies `HasBoundedSystemRates` with `c ≡ \mu(A)`, `\sigma`. -/
theorem hasBoundedSystemRates_lti {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) (𝒰 : Set (EuclideanSpace ℝ (Fin p))) :
    HasBoundedSystemRates (ltiDrift A B) (ltiDiffusion n σ) 𝒰
      (fun _ ↦ matrixMeasure A) (fun _ ↦ σ) := by
  have hfin (T : ℝ≥0) : nnvolume (Set.Iic T) ≠ ∞ := by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top
  have hd (u : Euc p) (t : ℝ≥0) (x : Euc n) :
      HasFDerivAt (fun z ↦ ltiDrift A B z u t) (Matrix.toLpCLM 2 A) x := by
    rw [show (fun z ↦ ltiDrift A B z u t) = fun z ↦ Matrix.toLpCLM 2 A z +
      WithLp.toLp 2 (B *ᵥ u.ofLp) from by ext z i; simp [ltiDrift_apply, Matrix.toLpCLM_apply]]
    exact (Matrix.toLpCLM 2 A).hasFDerivAt.add_const _
  refine ⟨fun x u _ t ↦ (hd u t x).differentiableAt, fun T ↦ integrableOn_const (hs := hfin T),
    fun T ↦ integrableOn_const (hs := hfin T), fun T ↦ integrableOn_const (hs := hfin T),
    fun t u _ x ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [matrixMeasure_jacobianMatrix, (hd u t x).fderiv, ← Matrix.lpLogNorm_def,
      ← matrixMeasure_def]
  · rw [ltiDiffusion_def, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]

/-- Markov-based LTI deviation radius `r_{\delta, t}^{(1)}` from `\eqref{eq:bound1}`. -/
def ltiMarkovRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ δ : ℝ) (t : ℝ≥0) : ℝ :=
  Real.sqrt ((n : ℝ) * σ ^ 2 * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) /
    (2 * matrixMeasure A * δ))

/-- Definitional unfolding of `ltiMarkovRadius`. -/
theorem ltiMarkovRadius_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ δ : ℝ) (t : ℝ≥0) :
    ltiMarkovRadius A σ δ t = Real.sqrt ((n : ℝ) * σ ^ 2 *
      (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) / (2 * matrixMeasure A * δ)) := by rfl

/-- Equation `\eqref{eq:bound1}`: Markov-based LTI bound when `\mu(A) ≠ 0`. -/
theorem prob_lti_markov_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} (hμ : matrixMeasure A ≠ 0)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ ltiMarkovRadius A σ δ t} ≥ 1 - δ := by
  have h := prob_norm_sub_le_sqrt_markov hW (hasBoundedSystemRates_lti A B σ Set.univ)
    (fun _ ↦ Set.mem_univ _) hx hX hδ t
  rw [varianceFactor_const_of_ne_zero hμ σ t] at h
  simpa only [ltiMarkovRadius_def, show (n : ℝ) / δ * (σ ^ 2 *
    (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) / (2 * matrixMeasure A)) =
    (n : ℝ) * σ ^ 2 * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) /
      (2 * matrixMeasure A * δ) by ring] using h

/-- Degenerate-rate `\mu(A) = 0` companion to `\eqref{eq:bound1}`. -/
theorem prob_lti_markov_bound_of_matrixMeasure_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} (hμ : matrixMeasure A = 0)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ Real.sqrt ((n : ℝ) / δ * (σ ^ 2 * (t : ℝ)))} ≥ 1 - δ := by
  have h := prob_norm_sub_le_sqrt_markov hW (hasBoundedSystemRates_lti A B σ Set.univ)
    (fun _ ↦ Set.mem_univ _) hx hX hδ t
  rwa [hμ, varianceFactor_zero_const] at h

/-- Exact LTI state covariance matrix `\Sigma(t)` from `\eqref{eq: cov(X_t)}`. -/
def ltiCovMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (t : ℝ≥0) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..(t : ℝ), σ ^ 2 *
    (NormedSpace.exp (((t : ℝ) - τ) • A) * (NormedSpace.exp (((t : ℝ) - τ) • A))ᵀ) i j

/-- Definitional unfolding of `ltiCovMatrix`. -/
theorem ltiCovMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (t : ℝ≥0) :
    ltiCovMatrix A σ t = Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..(t : ℝ), σ ^ 2 *
      (NormedSpace.exp (((t : ℝ) - τ) • A) * (NormedSpace.exp (((t : ℝ) - τ) • A))ᵀ) i j := by rfl

/-- Entrywise formula for `ltiCovMatrix`. -/
theorem ltiCovMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (t : ℝ≥0) (i j : Fin n) :
    ltiCovMatrix A σ t i j = ∫ τ in (0 : ℝ)..(t : ℝ), σ ^ 2 *
      (NormedSpace.exp (((t : ℝ) - τ) • A) * (NormedSpace.exp (((t : ℝ) - τ) • A))ᵀ) i j := by rfl

@[simp, grind =] theorem ltiCovMatrix_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    ltiCovMatrix A σ 0 = 0 := by ext i j; simp [ltiCovMatrix_apply]

/-- Symmetry of `ltiCovMatrix A σ t`. -/
theorem isSymm_ltiCovMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (t : ℝ≥0) :
    (ltiCovMatrix A σ t).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, ltiCovMatrix_apply]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma toLpCLM_exp {n : ℕ} (A : Mat n) :
    Matrix.toLpCLM 2 (NormedSpace.exp A) = NormedSpace.exp (Matrix.toLpCLM 2 A) := by
  open scoped Matrix.Norms.Operator in
  have := Matrix.linftyOpCompleteSpace (R := ℝ) (p := Fin n) (q := Fin n)
  let φ : Mat n →+* (Euc n →L[ℝ] Euc n) :=
    { toFun := Matrix.toLpCLM 2, map_one' := Matrix.toLpCLM_one 2,
      map_mul' := Matrix.toLpCLM_mul 2, map_zero' := Matrix.toLpCLM_zero 2,
      map_add' := Matrix.toLpCLM_add 2 }
  exact NormedSpace.map_exp φ (Matrix.continuous_toLpCLM 2) A

/-- Coppel–Lozinskii matrix-measure operator-norm bound on `e^{r A}` for `r ≥ 0`. -/
theorem norm_toLpCLM_two_exp_smul_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Matrix.toLpCLM 2 (NormedSpace.exp (r • A))‖ ≤ Real.exp (r * matrixMeasure A) := by
  rw [toLpCLM_exp, Matrix.toLpCLM_smul, ← sub_zero r,
    ← ODE.l1LinearPropagator_const (Matrix.toLpCLM 2 A) r 0]
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← Matrix.lpLogNorm_def,
    ← matrixMeasure_def] using ODE.norm_l1LinearPropagator_le_exp_logNorm
    (A := fun _ ↦ Matrix.toLpCLM 2 A) hr aestronglyMeasurable_const
    (integrableOn_const (hs := measure_Icc_lt_top.ne))

private lemma hasDerivAt_exp_smul_apply {n : ℕ} (A : Mat n) (u : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) ((NormedSpace.exp (u • A) * A) i j) u := by
  let ev : (Euc n →L[ℝ] Euc n) →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (Euc n) (EuclideanSpace.single j 1))
  have hev (M : Mat n) : ev (Matrix.toLpCLM 2 M) = M i j := by
    simp [ev, Matrix.toLpCLM_apply, EuclideanSpace.single]
  have hcomp := ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const (Matrix.toLpCLM 2 A) u)
  rwa [show (ev ∘ fun s : ℝ ↦ NormedSpace.exp (s • Matrix.toLpCLM 2 A)) = fun s ↦
      NormedSpace.exp (s • A) i j from funext fun s ↦ by
    rw [Function.comp_apply, ← Matrix.toLpCLM_smul, ← toLpCLM_exp, hev],
    show ev (NormedSpace.exp (u • Matrix.toLpCLM 2 A) * Matrix.toLpCLM 2 A) =
      (NormedSpace.exp (u • A) * A) i j from by
    rw [← Matrix.toLpCLM_smul, ← toLpCLM_exp, ContinuousLinearMap.mul_def,
      ← Matrix.toLpCLM_mul, hev]] at hcomp

private lemma cont_exp_sub {n : ℕ} (A : Mat n) (t : ℝ) (i j : Fin n) :
    Continuous (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • A) i j) :=
  (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_apply A s i j).continuousAt).comp
    (continuous_const.sub continuous_id)

private lemma dotProduct_ltiCov_mulVec {n : ℕ} (A : Mat n) (σ : ℝ) (t : ℝ≥0) (v : Fin n → ℝ) :
    v ⬝ᵥ (ltiCovMatrix A σ t *ᵥ v) = ∫ τ in (0 : ℝ)..(t : ℝ),
      σ ^ 2 * ‖WithLp.toLp 2 ((NormedSpace.exp (((t : ℝ) - τ) • A))ᵀ *ᵥ v)‖ ^ 2 := by
  let K (τ : ℝ) (i j : Fin n) : ℝ := v i * (σ ^ 2 *
    (NormedSpace.exp (((t : ℝ) - τ) • A) * (NormedSpace.exp (((t : ℝ) - τ) • A))ᵀ) i j * v j)
  have hc (i j : Fin n) : Continuous (fun τ ↦ K τ i j) := by
    simp_rw [K, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_const.mul ((continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      (cont_exp_sub A t i k).mul (cont_exp_sub A t j k))).mul continuous_const)
  have h1 (i : Fin n) : (∑ j : Fin n, v i * ((ltiCovMatrix A σ t i j) * v j)) =
      ∫ τ in (0 : ℝ)..(t : ℝ), ∑ j : Fin n, K τ i j := by
    rw [intervalIntegral.integral_finsetSum (μ := volume) fun j _ ↦ (hc i j).intervalIntegrable 0 t]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [K]; rw [ltiCovMatrix_apply, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_const_mul]
  have hsum_int : (∑ i : Fin n, ∫ τ in (0 : ℝ)..(t : ℝ), ∑ j : Fin n, K τ i j) =
      ∫ τ in (0 : ℝ)..(t : ℝ), ∑ i : Fin n, ∑ j : Fin n, K τ i j := by
    have h := (intervalIntegral.integral_finsetSum (μ := volume)
      (f := fun i τ ↦ ∑ j : Fin n, K τ i j) (s := Finset.univ) fun i _ ↦
      (continuous_finsetSum Finset.univ fun j _ ↦ hc i j).intervalIntegrable 0 (t : ℝ)).symm
    simpa only [Finset.sum_apply] using h
  calc v ⬝ᵥ (ltiCovMatrix A σ t *ᵥ v)
    _ = ∑ i : Fin n, ∑ j : Fin n, v i * ((ltiCovMatrix A σ t i j) * v j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ i : Fin n, ∫ τ in (0 : ℝ)..(t : ℝ), ∑ j : Fin n, K τ i j :=
        Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = ∫ τ in (0 : ℝ)..(t : ℝ), ∑ i : Fin n, ∑ j : Fin n, K τ i j := hsum_int
    _ = ∫ τ in (0 : ℝ)..(t : ℝ),
          σ ^ 2 * ‖WithLp.toLp 2 ((NormedSpace.exp (((t : ℝ) - τ) • A))ᵀ *ᵥ v)‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]; simp only [K, Real.norm_eq_abs, sq_abs, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
        have hrew : (∑ i : Fin n, ∑ x : Fin n, v i * (σ ^ 2 * (∑ k : Fin n,
              NormedSpace.exp (((t : ℝ) - τ) • A) i k *
                NormedSpace.exp (((t : ℝ) - τ) • A) x k) * v x)) =
            ∑ k : Fin n, ∑ i : Fin n, ∑ x : Fin n, σ ^ 2 *
              ((NormedSpace.exp (((t : ℝ) - τ) • A) i k * v i) *
                (NormedSpace.exp (((t : ℝ) - τ) • A) x k * v x)) := by
          trans ∑ i : Fin n, ∑ k : Fin n, ∑ x : Fin n, σ ^ 2 *
            ((NormedSpace.exp (((t : ℝ) - τ) • A) i k * v i) *
              (NormedSpace.exp (((t : ℝ) - τ) • A) x k * v x))
          · refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun x _ ↦ ?_).trans
              Finset.sum_comm
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          · exact Finset.sum_comm
        rw [hrew, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsq : σ ^ 2 * (∑ i : Fin n, NormedSpace.exp (((t : ℝ) - τ) • A) i k * v i) ^ 2 =
            ∑ i : Fin n, ∑ x : Fin n, σ ^ 2 * ((NormedSpace.exp (((t : ℝ) - τ) • A) i k * v i) *
              (NormedSpace.exp (((t : ℝ) - τ) • A) x k * v x)) := by
          rw [sq (∑ i : Fin n, NormedSpace.exp (((t : ℝ) - τ) • A) i k * v i),
            Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        exact hsq.symm

/-- Positive semidefiniteness of `ltiCovMatrix A σ t`. -/
theorem posSemidef_ltiCovMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (t : ℝ≥0) :
    (ltiCovMatrix A σ t).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isSymm_ltiCovMatrix A σ t, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct_ltiCov_mulVec]
  exact intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ by positivity

private lemma bi_cont_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {h : ℝ≥0 → ℝ} (hh : Continuous h) :
    BrownianIntegrable ℱ P (fun s _ ↦ h s) := by
  have hpred := isPred_det (Ω := Ω) (ℱ := ℱ) h hh; refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (IocVol T) := ⟨by simp [IocVol, nnvolume_Ioc]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.continuousOn (s := Set.Icc 0 T))
  have hm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦ h q.1) ((IocVol T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr <|
    (integrable_const ((max M 0) ^ 2)).mono' (hm.pow 2) ?_
  filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Ioc)] with ⟨s, _⟩ hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle : |h s| ≤ max M 0 :=
    (by simpa [Real.norm_eq_abs] using hM s ⟨zero_le, hs.2⟩ : |h s| ≤ M).trans (le_max_left M 0)
  exact sq_le_sq' (by linarith [abs_le.mp hle]) (abs_le.mp hle).2

/-- Variation-of-constants representation of `X_t - x_t`. -/
theorem lti_sub_det_eq_multiLocalItoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ k : Fin n, (X t ω - x t).ofLp k = multiLocalItoIntegral hW
      (fun j s _ ↦ σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j) t ω := by
  have := hW.isProbabilityMeasure
  have hZ_pred := isPred_sub_det hX.isStronglyPredictable hx.continuous
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω - x s) :=
    hX.ae_continuous.mono fun _ h ↦ h.sub hx.continuous
  have hprod_rule (k i : Fin n) : ∀ᵐ ω ∂P,
      NormedSpace.exp (((t : ℝ) - (t : ℝ)) • A) k i * (X t ω - x t).ofLp i =
        multiLocalItoIntegral hW (fun j s _ ↦ NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i *
          (if i = j then σ else 0)) t ω +
        ∫ s in Set.Iic t, (-((NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) * A) k i) *
            (X s ω - x s).ofLp i + NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i *
            (A *ᵥ (X s ω - x s).ofLp) i) ∂nnvolume := by
    let α : ℝ≥0 → ℝ := fun s ↦ NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i
    let α' : ℝ≥0 → ℝ := fun s ↦ -((NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) * A) k i)
    let bi : ℝ≥0 → Ω → ℝ := fun s ω ↦ (A *ᵥ (X s ω - x s).ofLp) i
    let proj : StrongDual ℝ (Euc n) := EuclideanSpace.proj (𝕜 := ℝ) i
    have hα_c : Continuous α := (cont_exp_sub A t k i).comp NNReal.continuous_coe
    have hα'_c : Continuous (fun r : ℝ ↦ -((NormedSpace.exp (((t : ℝ) - r) • A) * A) k i)) := by
      simp_rw [Matrix.mul_apply]; exact continuous_neg.comp (continuous_finsetSum Finset.univ
        fun r _ ↦ (cont_exp_sub A t k r).mul continuous_const)
    have hα_ac : ∀ s ≤ t, α s = α 0 + ∫ τ in Set.Iic s, α' τ ∂nnvolume := fun s _ ↦ by
      rw [setIntegral_Iic_nnvolume_eq_intervalIntegral]
      have hd (r : ℝ) : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (((t : ℝ) - x) • A) k i)
          (-((NormedSpace.exp (((t : ℝ) - r) • A) * A) k i)) r :=
        ((hasDerivAt_exp_smul_apply A ((t : ℝ) - r) k i).comp r
          ((hasDerivAt_const r (t : ℝ)).sub (hasDerivAt_id r))).congr_deriv (by simp)
      have hint_eq : ∫ τ in (0 : ℝ)..(s : ℝ), α' τ.toNNReal =
          ∫ τ in (0 : ℝ)..(s : ℝ), -((NormedSpace.exp (((t : ℝ) - τ) • A) * A) k i) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
          rw [uIoc_of_le s.coe_nonneg] at hτ; simp [α', Real.coe_toNNReal τ hτ.1.le])
      rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
        (hα'_c.intervalIntegrable 0 (s : ℝ))]; dsimp only [α]; simp
    have hZi_sde : ∀ᵐ ω ∂P, ∀ s ≤ t, (X s ω - x s).ofLp i = (X 0 ω - x 0).ofLp i +
        multiLocalItoIntegral hW (fun j v ω' ↦ ltiDiffusion n σ v (X v ω') i j) s ω +
        ∫ v in Set.Iic s, bi v ω ∂nnvolume := by
      filter_upwards [coord_sub_sde_ae hx hX i] with ω hω s _
      have hb_eq : (fun a ↦ (ltiDrift A B (X a ω) (u a) a - ltiDrift A B (x a) (u a) a).ofLp i) =
          fun a ↦ bi a ω := by
        ext a; simp only [bi, ltiDrift_apply, Matrix.mulVec, dotProduct, PiLp.sub_apply]
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simpa only [hb_eq] using hω s
    have hbi_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bi s ω) (Set.Iic t) nnvolume := by
      filter_upwards [hZ_cont] with ω hcZ
      rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
      exact (continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hcZ)).continuousOn.integrableOn_compact
        isCompact_Icc
    have hmul := hW.mul_ac_semimartingale hX.continuous_driver hα_c
      (by rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
          exact (hα'_c.comp NNReal.continuous_coe).continuousOn.integrableOn_compact isCompact_Icc)
      hα_ac (fun s ↦ ((isPred_clm hZ_pred proj).stronglyAdapted s).measurable)
      (hZ_cont.mono fun _ h ↦ proj.continuous.comp h)
      (fun j ↦ hX.locallyBrownianIntegrable_diffusion i j) hbi_int hZi_sde
    filter_upwards [hmul, hX.X_zero_ae_eq] with ω hω h0
    have ht := hω t le_rfl; simp only [proj, EuclideanSpace.coe_proj] at ht
    rw [show (X 0 ω - x 0).ofLp i = 0 by simp [h0, hx.init_eq]] at ht
    simpa [α, α', bi, ltiDiffusion_apply] using ht
  have hsum_ito (k : Fin n) := multiLocalIto_finset_sum hW hX.continuous_driver Finset.univ
    (H := fun (i j : Fin n) s _ ↦
      NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i * (if i = j then σ else 0))
    (fun i _ j ↦ (bi_cont_det (((cont_exp_sub A t k i).comp NNReal.continuous_coe).mul
      continuous_const)).locallyBrownianIntegrable)
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hprod_rule k), ae_all_iff.mpr hsum_ito,
    hZ_cont] with ω hprod hsum hcZ k
  have hsum_prod := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hprod k i
  have hLHS : ∑ i : Fin n, NormedSpace.exp (((t : ℝ) - (t : ℝ)) • A) k i * (X t ω - x t).ofLp i =
      (X t ω - x t).ofLp k := by simp [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
  have hint_zero : (∑ i : Fin n, ∫ s : ℝ≥0 in Set.Iic t, (-((NormedSpace.exp (((t : ℝ) - (s : ℝ)) •
        A) * A) k i) * (X s ω - x s).ofLp i + NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i *
        (A *ᵥ (X s ω - x s).ofLp) i) ∂nnvolume) = 0 := by
    have hi_int (i : Fin n) : IntegrableOn (fun s : ℝ≥0 ↦ -((NormedSpace.exp (((t : ℝ) - (s : ℝ)) •
        A) * A) k i) * (X s ω - x s).ofLp i + NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i *
        (A *ᵥ (X s ω - x s).ofLp) i) (Set.Iic t) nnvolume := by
      have hce (a b : Fin n) := (cont_exp_sub A t a b).comp NNReal.continuous_coe
      have hc1 : Continuous (fun s : ℝ≥0 ↦ -((NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) * A) k i) *
          (X s ω - x s).ofLp i + NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i *
          (A *ᵥ (X s ω - x s).ofLp) i) := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        exact ((continuous_neg.comp (continuous_finsetSum Finset.univ fun r _ ↦ (hce k r).mul
          continuous_const)).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hcZ)).add
          ((hce k i).mul (continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hcZ)))
      rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
      exact hc1.continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (hi_int i).integrable]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i r ↦ NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k r * A r i *
      (X s ω - x s).ofLp i), show (∑ i : Fin n, ∑ r : Fin n,
        NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i * (A i r * (X s ω - x s).ofLp r)) =
      ∑ r : Fin n, ∑ i : Fin n, NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k r * A r i *
        (X s ω - x s).ofLp i from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, neg_add_cancel]
  have hM_rew : (∑ i : Fin n, multiLocalItoIntegral hW (fun j s _ ↦
        NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k i * (if i = j then σ else 0)) t ω) =
      multiLocalItoIntegral hW
        (fun j s _ ↦ σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j) t ω := by
    rw [← hsum k t]; exact congrArg (fun H ↦ multiLocalItoIntegral hW H t ω)
      (by ext j s _; simp [mul_comm])
  rw [hLHS, Finset.sum_add_distrib, hint_zero, add_zero, hM_rew] at hsum_prod; exact hsum_prod

private lemma lti_coord_eq_indepMultiIto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Mat n} {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ}
    {u : ℝ≥0 → Euc p} {x₀ : Euc n} {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) (k : Fin n) :
    (∀ j, BrownianIntegrable ℱ P (fun s _ ↦ σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j)) ∧
      (fun ω ↦ (X t ω - x t).ofLp k) =ᵐ[P] indepMultiIto hW
        (fun j s _ ↦ σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j) t := by
  have := hW.isProbabilityMeasure
  have hbi : ∀ j, BrownianIntegrable ℱ P
      (fun s _ ↦ σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j) :=
    fun j ↦ bi_cont_det (continuous_const.mul ((cont_exp_sub A t k j).comp NNReal.continuous_coe))
  refine ⟨hbi, ?_⟩
  filter_upwards [lti_sub_det_eq_multiLocalItoIntegral hW hx hX t,
    (hW.multiLocalItoIntegral_eq_indepMultiIto_indist hX.continuous_driver hbi).ae_eq_eval t]
    with ω h1 h2; exact (h1 k).trans h2

private lemma lti_inner_sub_det_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Mat n} {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ}
    {u : ℝ≥0 → Euc p} {x₀ : Euc n} {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) (v : Euc n) :
    let h : Fin n → ℝ≥0 → ℝ :=
      fun j s ↦ ∑ k : Fin n, v.ofLp k * (σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j)
    (∀ j, LocallyBrownianIntegrable ℱ P (fun s (_ : Ω) ↦ h j s)) ∧
    ((fun ω ↦ ⟪v, X t ω - x t⟫_ℝ) =ᵐ[P] multiLocalItoIntegral hW (fun j s _ ↦ h j s) t) ∧
    (∀ ω, multiItoQuadVar (fun j s (_ : Ω) ↦ h j s) t ω =
      v.ofLp ⬝ᵥ (ltiCovMatrix A σ t *ᵥ v.ofLp)) := by
  have := hW.isProbabilityMeasure
  let h : Fin n → ℝ≥0 → ℝ :=
    fun j s ↦ ∑ k : Fin n, v.ofLp k * (σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j)
  have hcont (j : Fin n) : Continuous (h j) := continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul (continuous_const.mul ((cont_exp_sub A t k j).comp NNReal.continuous_coe))
  refine ⟨fun j ↦ (bi_cont_det (hcont j)).locallyBrownianIntegrable, ?_, fun ω ↦ ?_⟩
  · have hsum := multiLocalIto_finset_sum hW hX.continuous_driver Finset.univ
      (H := fun (k j : Fin n) s _ ↦ v.ofLp k * (σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j))
      (fun k _ j ↦ (bi_cont_det (continuous_const.mul (continuous_const.mul
        ((cont_exp_sub A t k j).comp NNReal.continuous_coe)))).locallyBrownianIntegrable)
    have hmul (k : Fin n) := hW.multiLocalItoIntegral_const_mul_indist
      hX.continuous_driver (v.ofLp k)
      (H := fun j s _ ↦ σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j)
      (fun j ↦ (bi_cont_det (continuous_const.mul ((cont_exp_sub A t k j).comp
        NNReal.continuous_coe))).locallyBrownianIntegrable)
    filter_upwards [lti_sub_det_eq_multiLocalItoIntegral hW hx hX t, ae_all_iff.mpr hmul, hsum]
      with ω hlti hm hsm
    rw [real_inner_comm, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    calc ∑ k : Fin n, v.ofLp k * (X t ω - x t).ofLp k
      _ = ∑ k : Fin n, v.ofLp k * multiLocalItoIntegral hW
            (fun j s _ ↦ σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j) t ω :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hlti k]
      _ = ∑ k : Fin n, multiLocalItoIntegral hW
            (fun j s _ ↦ v.ofLp k * (σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j)) t ω :=
          Finset.sum_congr rfl fun k _ ↦ (hm k t).symm
      _ = multiLocalItoIntegral hW (fun j s _ ↦ h j s) t ω := (hsm t).symm
  · rw [dotProduct_ltiCov_mulVec]
    simp only [multiItoQuadVar_apply, itoQuadVar_apply, ← nnvolume_restrict_Iic_eq_Ioc,
      setIntegral_Iic_nnvolume_eq_intervalIntegral]
    rw [(intervalIntegral.integral_finsetSum (μ := volume)
      (f := fun j (r : ℝ) ↦ (h j r.toNNReal) ^ 2) fun j _ ↦
        ((hcont j).comp continuous_real_toNNReal |>.pow 2).intervalIntegrable 0 (t : ℝ)).symm]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le t.coe_nonneg] at hτ; rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Real.coe_toNNReal τ hτ.1.le, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∑ k : Fin n, v.ofLp k * (σ * NormedSpace.exp (((t : ℝ) - τ) • A) k j)) =
      σ * ∑ k : Fin n, NormedSpace.exp (((t : ℝ) - τ) • A) k j * v.ofLp k from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, mul_pow]

/-- Integrability of the LTI state `X t` (`Integrable (X t) P`). -/
theorem integrable_lti_traj {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) :
    Integrable (X t) P := by
  have := hW.isProbabilityMeasure
  have hmem : MemLp (fun ω ↦ X t ω - x t) 2 P := memLp_two_euclidean_iff.mpr fun k ↦ by
    obtain ⟨hbi, hae⟩ := lti_coord_eq_indepMultiIto hW hx hX t k
    exact (hW.memLp_indepMultiIto hX.continuous_driver hbi t).ae_eq hae.symm
  exact ((hmem.integrable one_le_two).add (integrable_const (x t))).congr
    (Eventually.of_forall fun ω ↦ by simp)

/-- Exact mean `\mathbb{E}[X_t] = x_t` of the LTI system `\eqref{eq:LS}`. -/
theorem integral_lti_eq_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P = x t := by
  have := hW.isProbabilityMeasure
  have hsub : Integrable (fun ω ↦ X t ω - x t) P :=
    (integrable_lti_traj hW hx hX t).sub (integrable_const _)
  have hint_sub : ∫ ω, (X t ω - x t) ∂P = 0 := by
    ext k; obtain ⟨hbi, hae⟩ := lti_coord_eq_indepMultiIto hW hx hX t k
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hsub
    simp only [EuclideanSpace.coe_proj] at hcomp; change (∫ ω, (X t ω - x t) ∂P).ofLp k = 0
    rw [← hcomp]
    exact (integral_congr_ae hae).trans
      (hW.integral_indepMultiIto_eq_zero hX.continuous_driver hbi t)
  rw [show (fun ω ↦ X t ω) = fun ω ↦ (X t ω - x t) + x t by ext ω i; simp,
    integral_add hsub (integrable_const (x t)), hint_sub, zero_add, integral_const, probReal_univ,
    one_smul]

/-- Equation `\eqref{eq: cov(X_t)}`: exact covariance matrix `ltiCovMatrix A σ t` of `X_t - x_t`. -/
theorem vecCrossMoment_lti_sub_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) :
    vecCrossMoment P (fun ω ↦ X t ω - x t) (fun ω ↦ X t ω - x t) = ltiCovMatrix A σ t := by
  have := hW.isProbabilityMeasure; ext k l; rw [vecCrossMoment_apply, ltiCovMatrix_apply]
  let h : Fin n → Fin n → ℝ≥0 → ℝ := fun a j s ↦ σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) a j
  have hc (a j : Fin n) : Continuous (h a j) :=
    continuous_const.mul ((cont_exp_sub A t a j).comp NNReal.continuous_coe)
  have hb (a j : Fin n) : BrownianIntegrable ℱ P (fun s _ ↦ h a j s) := bi_cont_det (hc a j)
  have hb12 (j : Fin n) : BrownianIntegrable ℱ P (fun s _ ↦ h k j s + h l j s) :=
    bi_cont_det ((hc k j).add (hc l j))
  let M₁ := indepMultiIto hW (fun j s _ ↦ h k j s) t
  let M₂ := indepMultiIto hW (fun j s _ ↦ h l j s) t
  let M12 := indepMultiIto hW (fun j s _ ↦ h k j s + h l j s) t
  have hadd : multiLocalItoIntegral hW (fun j s _ ↦ h k j s + h l j s) ≡ᵐ[P]
      fun s ω ↦ multiLocalItoIntegral hW (fun j u _ ↦ h k j u) s ω +
        multiLocalItoIntegral hW (fun j u _ ↦ h l j u) s ω := by
    filter_upwards [ae_all_iff.mpr fun j ↦
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_add_indist (hX.continuous_driver j)
        (hb k j).locallyBrownianIntegrable (hb l j).locallyBrownianIntegrable] with ω hω s
    simp only [multiLocalItoIntegral_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hω j s
  have hM12 : M12 =ᵐ[P] fun ω ↦ M₁ ω + M₂ ω := by
    filter_upwards [(hW.multiLocalItoIntegral_eq_indepMultiIto_indist hX.continuous_driver
        (hb k)).ae_eq_eval t,
      (hW.multiLocalItoIntegral_eq_indepMultiIto_indist hX.continuous_driver (hb l)).ae_eq_eval t,
      (hW.multiLocalItoIntegral_eq_indepMultiIto_indist hX.continuous_driver hb12).ae_eq_eval t,
      hadd.ae_eq_eval t] with ω e1 e2 e12 eadd
    exact e12.symm.trans (eadd.trans (congrArg₂ (· + ·) e1 e2))
  have hm₁ := hW.memLp_indepMultiIto hX.continuous_driver (hb k) t
  have hm₂ := hW.memLp_indepMultiIto hX.continuous_driver (hb l) t
  have hm12 := hW.memLp_indepMultiIto hX.continuous_driver hb12 t
  have heq : ∫ ω, (X t ω - x t).ofLp k * (X t ω - x t).ofLp l ∂P = ∫ ω, M₁ ω * M₂ ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(lti_coord_eq_indepMultiIto hW hx hX t k).2,
      (lti_coord_eq_indepMultiIto hW hx hX t l).2] with ω e1 e2
    dsimp only [M₁, M₂]; rw [e1, e2]
  have hqv (q : Fin n → ℝ≥0 → ℝ) (hq : ∀ j, Continuous (q j))
      (hbq : ∀ j, BrownianIntegrable ℱ P (fun s _ ↦ q j s)) :
      ∫ ω, indepMultiIto hW (fun j s _ ↦ q j s) t ω ^ 2 ∂P =
        ∫ τ in (0 : ℝ)..(t : ℝ), ∑ j : Fin n, (q j τ.toNNReal) ^ 2 := by
    rw [hW.integral_sq_indepMultiIto hX.continuous_driver hbq t]
    have hcst (ω : Ω) : multiItoQuadVar (fun j s _ ↦ q j s) t ω =
        ∫ τ in (0 : ℝ)..(t : ℝ), ∑ j : Fin n, (q j τ.toNNReal) ^ 2 := by
      simp only [multiItoQuadVar_apply, itoQuadVar_apply, ← nnvolume_restrict_Iic_eq_Ioc,
        setIntegral_Iic_nnvolume_eq_intervalIntegral]
      exact (intervalIntegral.integral_finsetSum (μ := volume) fun j _ ↦
        ((hq j).comp continuous_real_toNNReal |>.pow 2).intervalIntegrable 0 (t : ℝ)).symm
    simp_rw [hcst]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hpol : ∫ ω, M₁ ω * M₂ ω ∂P =
      (∫ ω, M12 ω ^ 2 ∂P - ∫ ω, M₁ ω ^ 2 ∂P - ∫ ω, M₂ ω ^ 2 ∂P) / 2 := by
    have hmul_eq : (fun ω ↦ M₁ ω * M₂ ω) =ᵐ[P] fun ω ↦ (M12 ω ^ 2 - M₁ ω ^ 2 - M₂ ω ^ 2) / 2 :=
      hM12.mono fun ω hω ↦ by dsimp only; rw [hω]; ring
    have h1 := integral_sub hm12.integrable_sq hm₁.integrable_sq
    have h2 := integral_sub (hm12.integrable_sq.sub hm₁.integrable_sq) hm₂.integrable_sq
    rw [integral_congr_ae hmul_eq, integral_div]
    change (∫ ω, ((fun x ↦ M12 x ^ 2) - fun x ↦ M₁ x ^ 2) ω - M₂ ω ^ 2 ∂P) / 2 = _
    rw [h2]; change (∫ ω, (M12 ω ^ 2 - M₁ ω ^ 2) ∂P - ∫ ω, M₂ ω ^ 2 ∂P) / 2 = _; rw [h1]
  have hi (q : Fin n → ℝ≥0 → ℝ) (hq : ∀ j, Continuous (q j)) :
      IntervalIntegrable (fun τ : ℝ ↦ ∑ j : Fin n, (q j τ.toNNReal) ^ 2) volume 0 (t : ℝ) :=
    (continuous_finsetSum Finset.univ fun j _ ↦
      ((hq j).comp continuous_real_toNNReal).pow 2).intervalIntegrable 0 (t : ℝ)
  have hI12 := hi (fun j s ↦ h k j s + h l j s) fun j ↦ (hc k j).add (hc l j)
  rw [heq, hpol]; dsimp only [M₁, M₂, M12]
  rw [hqv (fun j s ↦ h k j s + h l j s) (fun j ↦ (hc k j).add (hc l j)) hb12,
    hqv (h k) (hc k) (hb k), hqv (h l) (hc l) (hb l),
    ← intervalIntegral.integral_sub hI12 (hi _ (hc k)),
    ← intervalIntegral.integral_sub (hI12.sub (hi _ (hc k))) (hi _ (hc l)),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le t.coe_nonneg] at hτ
  simp only [← Finset.sum_sub_distrib, Finset.sum_div, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, h, Real.coe_toNNReal τ hτ.1.le]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma cont_toLpCLM_exp_sub {n : ℕ} (A : Mat n) (t : ℝ) :
    Continuous (fun τ : ℝ ↦ Matrix.toLpCLM 2 (NormedSpace.exp ((t - τ) • A))) :=
  (Matrix.continuous_toLpCLM 2).comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦ cont_exp_sub A t i j)

/-- Integral operator-norm Loewner bound on `ltiCovMatrix A σ t`. -/
theorem ltiCovMatrix_le_integral_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (t : ℝ≥0) :
    ltiCovMatrix A σ t ≤ (∫ τ in (0 : ℝ)..(t : ℝ),
      σ ^ 2 * ‖Matrix.toLpCLM 2 (NormedSpace.exp (((t : ℝ) - τ) • A))‖ ^ 2) •
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff]
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(isSymm_one.smul _).sub (isSymm_ltiCovMatrix A σ t), fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_ltiCov_mulVec]
  have h1 : IntervalIntegrable (fun τ : ℝ ↦ σ ^ 2 *
      ‖WithLp.toLp 2 ((NormedSpace.exp (((t : ℝ) - τ) • A))ᵀ *ᵥ v)‖ ^ 2) volume 0 (t : ℝ) := by
    have hc : Continuous (fun τ : ℝ ↦
        ‖WithLp.toLp 2 ((NormedSpace.exp (((t : ℝ) - τ) • A))ᵀ *ᵥ v)‖ ^ 2) := by
      simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_finsetSum Finset.univ fun j _ ↦
        (cont_exp_sub A (t : ℝ) j i).mul continuous_const).pow 2
    exact (continuous_const.mul hc).intervalIntegrable 0 (t : ℝ)
  have h2 : IntervalIntegrable (fun τ : ℝ ↦ (σ ^ 2 *
      ‖Matrix.toLpCLM 2 (NormedSpace.exp (((t : ℝ) - τ) • A))‖ ^ 2) * (v ⬝ᵥ v)) volume 0 (t : ℝ) :=
    ((continuous_const.mul ((cont_toLpCLM_exp_sub A (t : ℝ)).norm.pow 2)).mul
      continuous_const).intervalIntegrable 0 (t : ℝ)
  rw [← intervalIntegral.integral_mul_const]
  have hmono := intervalIntegral.integral_mono_on t.coe_nonneg h1 h2 fun τ _ ↦ by
    let M := NormedSpace.exp (((t : ℝ) - τ) • A); let x : Euc n := WithLp.toLp 2 v
    have hnorm_x : ‖x‖ ^ 2 = v ⬝ᵥ v := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, x, sq]
    have htr : open scoped Matrix.Norms.L2Operator in
        ‖Matrix.toLpCLM 2 Mᵀ‖ = ‖Matrix.toLpCLM 2 M‖ := by
      open scoped Matrix.Norms.L2Operator in
      rw [Matrix.norm_toLpCLM_two, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_transpose,
        ← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.norm_toLpCLM_two]
    have hle := ((Matrix.toLpCLM 2 Mᵀ).le_opNorm x).trans_eq (by rw [htr])
    have hstep : ‖Matrix.toLpCLM 2 Mᵀ x‖ ^ 2 ≤ ‖Matrix.toLpCLM 2 M‖ ^ 2 * (v ⬝ᵥ v) := by
      have hsq := sq_le_sq' (by linarith [norm_nonneg (Matrix.toLpCLM 2 Mᵀ x)]) hle
      rwa [mul_pow, hnorm_x] at hsq
    rw [show WithLp.toLp 2 (Mᵀ *ᵥ v) = Matrix.toLpCLM 2 Mᵀ x from by
      ext i; simp [Matrix.toLpCLM_apply, x]]
    exact (mul_le_mul_of_nonneg_left hstep (sq_nonneg σ)).trans_eq (by ring)
  linarith

/-- Equation `\eqref{eq: bound cov(X_t)}`: Loewner covariance bound when `\mu(A) ≠ 0`. -/
theorem ltiCovMatrix_le_exp_of_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (hμ : matrixMeasure A ≠ 0) (t : ℝ≥0) :
    ltiCovMatrix A σ t ≤
      (σ ^ 2 / (2 * matrixMeasure A) * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1)) •
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hI1 : IntervalIntegrable (fun τ : ℝ ↦ σ ^ 2 *
      ‖Matrix.toLpCLM 2 (NormedSpace.exp (((t : ℝ) - τ) • A))‖ ^ 2) volume 0 (t : ℝ) :=
    (continuous_const.mul ((cont_toLpCLM_exp_sub A (t : ℝ)).norm.pow 2)).intervalIntegrable
      0 (t : ℝ)
  have hI2 : IntervalIntegrable (fun τ : ℝ ↦ σ ^ 2 * Real.exp (2 * ((t : ℝ) - τ) * matrixMeasure A))
      volume 0 (t : ℝ) := (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul
    (continuous_const.sub continuous_id)).mul continuous_const))).intervalIntegrable 0 (t : ℝ)
  have hmono := intervalIntegral.integral_mono_on t.coe_nonneg hI1 hI2 fun τ hτ ↦ by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mpr
      (norm_toLpCLM_two_exp_smul_le A (sub_nonneg.mpr hτ.2)); rw [← Real.exp_nat_mul] at hsq
    exact mul_le_mul_of_nonneg_left (hsq.trans_eq (congrArg Real.exp (by push_cast; ring)))
      (sq_nonneg σ)
  let F : ℝ → ℝ :=
    fun τ ↦ -(σ ^ 2 * Real.exp (2 * ((t : ℝ) - τ) * matrixMeasure A)) / (2 * matrixMeasure A)
  have h2μ : 2 * matrixMeasure A ≠ 0 := mul_ne_zero two_ne_zero hμ
  have hd (τ : ℝ) : HasDerivAt F (σ ^ 2 * Real.exp (2 * ((t : ℝ) - τ) * matrixMeasure A)) τ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * ((t : ℝ) - x) * matrixMeasure A)
        (-2 * matrixMeasure A) τ := by
      simpa using ((hasDerivAt_const τ (t : ℝ)).sub (hasDerivAt_id τ)).const_mul 2
        |>.mul_const (matrixMeasure A)
    have h0 := (hlin.exp.const_mul (-(σ ^ 2))).div_const (2 * matrixMeasure A)
    have hF : (fun x : ℝ ↦ -(σ ^ 2) * Real.exp (2 * ((t : ℝ) - x) * matrixMeasure A) /
        (2 * matrixMeasure A)) = F := by ext x; dsimp only [F]; ring
    rw [hF] at h0
    exact h0.congr_deriv (by field_simp [h2μ])
  have hbound : (∫ τ in (0 : ℝ)..(t : ℝ),
      σ ^ 2 * ‖Matrix.toLpCLM 2 (NormedSpace.exp (((t : ℝ) - τ) • A))‖ ^ 2) ≤
      σ ^ 2 / (2 * matrixMeasure A) * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) := by
    refine hmono.trans_eq ((intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hd τ) hI2).trans ?_)
    dsimp only [F]; simp only [sub_self, mul_zero, zero_mul, Real.exp_zero, mul_one, sub_zero]
    field_simp [h2μ]; ring
  refine (ltiCovMatrix_le_integral_opNorm A σ t).trans ?_
  rw [Matrix.le_iff, ← sub_smul]; exact (Matrix.PosSemidef.one).smul (sub_nonneg.mpr hbound)

/-- Degenerate-rate `\mu(A) = 0` Loewner bound on `ltiCovMatrix`. -/
theorem ltiCovMatrix_le_of_matrixMeasure_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (hμ : matrixMeasure A = 0) (t : ℝ≥0) :
    ltiCovMatrix A σ t ≤ (σ ^ 2 * (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hI1 : IntervalIntegrable (fun τ : ℝ ↦ σ ^ 2 *
      ‖Matrix.toLpCLM 2 (NormedSpace.exp (((t : ℝ) - τ) • A))‖ ^ 2) volume 0 (t : ℝ) :=
    (continuous_const.mul ((cont_toLpCLM_exp_sub A (t : ℝ)).norm.pow 2)).intervalIntegrable
      0 (t : ℝ)
  have hmono : (∫ τ in (0 : ℝ)..(t : ℝ),
      σ ^ 2 * ‖Matrix.toLpCLM 2 (NormedSpace.exp (((t : ℝ) - τ) • A))‖ ^ 2) ≤ σ ^ 2 * (t : ℝ) :=
    (intervalIntegral.integral_mono_on t.coe_nonneg hI1 (continuous_const.intervalIntegrable 0 _)
      fun τ hτ ↦ by
        have hle := norm_toLpCLM_two_exp_smul_le A (sub_nonneg.mpr hτ.2)
        rw [hμ, mul_zero, Real.exp_zero] at hle
        have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hle; rw [one_pow] at hsq
        exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg σ)).trans_eq (mul_one _)).trans_eq
      (by simp [mul_comm])
  refine (ltiCovMatrix_le_integral_opNorm A σ t).trans ?_
  rw [Matrix.le_iff, ← sub_smul]; exact (Matrix.PosSemidef.one).smul (sub_nonneg.mpr hmono)

/-- Gaussianity of the centered LTI deviation `X_t - x_t` under `P`. -/
theorem isGaussian_map_lti_sub_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) :
    IsGaussian (P.map (fun ω ↦ X t ω - x t)) := by
  have := hW.isProbabilityMeasure
  let f₀ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ := (innerSL ℝ).bilinearComp
    (ContinuousLinearMap.id ℝ (Euc n)) (Matrix.toLpCLM 2 (ltiCovMatrix A σ t))
  refine isGaussian_iff_gaussian_charFun.mpr ⟨0, f₀, ⟨⟨fun u w ↦ ?_⟩, ⟨fun u ↦ ?_⟩⟩, fun v ↦ ?_⟩
  · simp only [f₀, ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.inner_apply, Matrix.toLpCLM_apply,
      RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← (isSymm_ltiCovMatrix A σ t).apply j i]; ring
  · simp only [f₀, ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.inner_apply, Matrix.toLpCLM_apply,
      RCLike.inner_apply, conj_trivial]
    simpa [dotProduct, mul_comm] using (posSemidef_ltiCovMatrix A σ t).re_dotProduct_nonneg u.ofLp
  · obtain ⟨hloc, hae, hq_const⟩ := lti_inner_sub_det_eq hW hx hX t v
    let h : Fin n → ℝ≥0 → ℝ :=
      fun j s ↦ ∑ k : Fin n, v.ofLp k * (σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j)
    let Q : ℝ := v.ofLp ⬝ᵥ (ltiCovMatrix A σ t *ᵥ v.ofLp)
    obtain ⟨_, hcexp⟩ := hW.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one
      hX.continuous_driver hloc t (Eventually.of_forall fun ω ↦ (hq_const ω).le) 1
    have hX_m : Measurable (fun ω ↦ X t ω - x t) :=
      ((hX.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable.sub_const _
    rw [charFun_map_eq_charFun_map_inner_one hX_m.aemeasurable v, charFun_apply_real,
      show (fun ω ↦ ⟪X t ω - x t, v⟫_ℝ) = (innerSL ℝ v) ∘ (fun ω ↦ X t ω - x t) from by
        ext ω; simp [real_inner_comm],
      integral_map ((innerSL ℝ v).continuous.measurable.comp hX_m).aemeasurable (by fun_prop)]
    simp only [Function.comp_apply, Complex.ofReal_one, one_mul, innerSL_apply_apply]
    have hae' : ∀ᵐ ω ∂P, ⟪v, X t ω - x t⟫_ℝ = multiLocalItoIntegral hW (fun j s _ ↦ h j s) t ω :=
      hae
    have hint_eq : (∫ ω, Complex.exp (↑⟪v, X t ω - x t⟫_ℝ * Complex.I) ∂P) =
        ∫ ω, Complex.exp (-(Q : ℂ) / 2) * Complex.exp
          (Complex.I * ((1 : ℝ) : ℂ) * (multiLocalItoIntegral hW (fun j s _ ↦ h j s) t ω : ℂ) +
            (((1 : ℝ) : ℂ) ^ 2 / 2) * (multiItoQuadVar (fun j s _ ↦ h j s) t ω : ℂ)) ∂P :=
      integral_congr_ae (hae'.mono fun ω hω ↦ by
        dsimp only; rw [hω, hq_const ω, ← Complex.exp_add]; congr 1; simp; ring)
    rw [hint_eq, integral_const_mul, hcexp, mul_one]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, f₀,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      PiLp.inner_apply, Matrix.toLpCLM_apply, RCLike.inner_apply, conj_trivial, neg_div]
    rw [show Q = ∑ i : Fin n, (ltiCovMatrix A σ t *ᵥ v.ofLp) i * v.ofLp i by
      simp [Q, dotProduct, mul_comm]]

/-- Gaussianity of the LTI state `X_t` under `P`. -/
theorem isGaussian_map_lti {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) :
    IsGaussian (P.map (fun ω ↦ X t ω)) := by
  have := hW.isProbabilityMeasure
  have hX_m : Measurable (fun ω ↦ X t ω - x t) :=
    ((hX.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable.sub_const _
  have hmap_eq : P.map (fun ω ↦ X t ω) = (P.map (fun ω ↦ X t ω - x t)).map (x t + ·) := by
    rw [Measure.map_map (measurable_const_add (x t)) hX_m]; congr 1; ext ω; simp
  obtain ⟨m, f, hf, hcf⟩ :=
    isGaussian_iff_gaussian_charFun.mp (isGaussian_map_lti_sub_det hW hx hX t)
  rw [hmap_eq]; refine isGaussian_iff_gaussian_charFun.mpr ⟨x t + m, f, hf, fun v ↦ ?_⟩
  rw [charFun_map_const_add, hcf v, ← Complex.exp_add]
  congr 1; simp [inner_add_right, real_inner_comm (x t) v, Complex.ofReal_add]; ring

/-- Sub-Gaussian vector property of `X_t - x_t` with proxy `‖toLpCLM 2 (ltiCovMatrix A σ t)‖₊`. -/
theorem isSubgaussianVec_lti_sub_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) (t : ℝ≥0) :
    IsSubgaussianVec (fun ω ↦ X t ω - x t) ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖₊ P := by
  have := hW.isProbabilityMeasure; rw [isSubgaussianVec_iff]; intro v
  obtain ⟨hloc, hae, hq_const⟩ := lti_inner_sub_det_eq hW hx hX t v
  let h : Fin n → ℝ≥0 → ℝ :=
    fun j s ↦ ∑ k : Fin n, v.ofLp k * (σ * NormedSpace.exp (((t : ℝ) - (s : ℝ)) • A) k j)
  let Q : ℝ := v.ofLp ⬝ᵥ (ltiCovMatrix A σ t *ᵥ v.ofLp)
  have hQ_le : Q ≤ ((‖v‖₊ ^ 2 * ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖₊ : ℝ≥0) : ℝ) := by
    rw [show Q = ⟪v, Matrix.toLpCLM 2 (ltiCovMatrix A σ t) v⟫_ℝ by
      rw [PiLp.inner_apply]
      simp only [Q, Matrix.toLpCLM_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    calc ⟪v, Matrix.toLpCLM 2 (ltiCovMatrix A σ t) v⟫_ℝ
      _ ≤ ‖v‖ * ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t) v‖ :=
          (abs_le.mp (abs_real_inner_le_norm _ _)).2
      _ ≤ ‖v‖ * (‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toLpCLM 2 (ltiCovMatrix A σ t)).le_opNorm v)
            (norm_nonneg v)
      _ = ((‖v‖₊ ^ 2 * ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖₊ : ℝ≥0) : ℝ) := by
          push_cast [coe_nnNorm]; ring
  have hmgf (r : ℝ) : Integrable (fun ω ↦ Real.exp (r * ⟪v, X t ω - x t⟫_ℝ)) P ∧
      ∫ ω, Real.exp (r * ⟪v, X t ω - x t⟫_ℝ) ∂P ≤ Real.exp
        ((((‖v‖₊ ^ 2 * ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖₊ : ℝ≥0) : ℝ)) * r ^ 2 / 2) := by
    obtain ⟨hint, hle⟩ :=
      hW.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hX.continuous_driver hloc r t
    have hae' : ∀ᵐ ω ∂P, ⟪v, X t ω - x t⟫_ℝ = multiLocalItoIntegral hW (fun j s _ ↦ h j s) t ω :=
      hae
    have hae_eq : (fun ω ↦ Real.exp (r * ⟪v, X t ω - x t⟫_ℝ)) =ᵐ[P] fun ω ↦
        Real.exp (r ^ 2 / 2 * Q) * Real.exp (r * multiLocalItoIntegral hW (fun j s _ ↦ h j s) t ω -
          r ^ 2 / 2 * multiItoQuadVar (fun j s _ ↦ h j s) t ω) :=
      hae'.mono fun ω hω ↦ by dsimp only; rw [hω, hq_const ω, ← Real.exp_add]; congr 1; ring
    refine ⟨(hint.const_mul _).congr hae_eq.symm, ?_⟩
    rw [integral_congr_ae hae_eq, integral_const_mul]
    calc Real.exp (r ^ 2 / 2 * Q) * ∫ ω, Real.exp (r *
          multiLocalItoIntegral hW (fun j s _ ↦ h j s) t ω -
            r ^ 2 / 2 * multiItoQuadVar (fun j s _ ↦ h j s) t ω) ∂P
      _ ≤ Real.exp (r ^ 2 / 2 * Q) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ ≤ Real.exp ((((‖v‖₊ ^ 2 * ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖₊ : ℝ≥0) : ℝ)) *
            r ^ 2 / 2) := by
          rw [mul_one]
          exact Real.exp_le_exp.mpr (by rw [mul_comm (r ^ 2 / 2)]; nlinarith [sq_nonneg r])
  exact ⟨fun r ↦ (hmgf r).1, fun r ↦ (hmgf r).2⟩

/-- Equation `\eqref{eq: Gaussian tail}`: covariance tail bound for `X_t - x_t`. -/
theorem prob_lti_cov_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ Real.sqrt ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖ *
      (4 * Real.sqrt n + 2 * Real.sqrt (2 * Real.log (1 / δ)))} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  have hX_m : Measurable (X t) :=
    ((hX.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable
  let c₀ : ℝ≥0 := ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖₊
  let r : ℝ := Real.sqrt (c₀ : ℝ) * (4 * Real.sqrt n + 2 * Real.sqrt (2 * Real.log (1 / δ)))
  let S : Set Ω := {ω | r < ‖X t ω - x t‖}
  have hS_m : MeasurableSet S := measurableSet_lt measurable_const (hX_m.sub_const (x t)).norm
  change P.real {ω | ‖X t ω - x t‖ ≤ r} ≥ 1 - δ
  rw [show {ω | ‖X t ω - x t‖ ≤ r} = Sᶜ by ext ω; simp [S], measureReal_compl hS_m, probReal_univ]
  have hsubG := isSubgaussianVec_lti_sub_det hW hx hX t
  rcases eq_or_lt_of_le c₀.coe_nonneg with hc0 | hc_pos
  · have hcoord0 (i : Fin n) : (fun ω ↦ (X t ω - x t).ofLp i) =ᵐ[P] 0 := by
      have hmgf := hsubG.hasSubgaussianMGF_coord_euclideanSpace i
      change HasSubgaussianMGF (fun ω ↦ (X t ω - x t).ofLp i) c₀ P at hmgf
      rw [show c₀ = 0 from NNReal.eq hc0.symm] at hmgf
      exact hmgf.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae0 : ∀ᵐ ω ∂P, X t ω - x t = 0 :=
      (ae_all_iff.mpr hcoord0).mono fun ω hω ↦ by ext i; exact hω i
    have hP0 : P S = 0 := measure_mono_null (fun ω (hω : ω ∈ S) ↦ by
      intro (h0 : X t ω - x t = 0); simp only [S, Set.mem_ofPred_eq] at hω; rw [h0, norm_zero] at hω
      linarith [show 0 ≤ r by positivity]) (ae_iff.mp hae0)
    simp [Measure.real, hP0]; linarith [hδ.1]
  · have htail := hsubG.measure_norm_ge_le_five_pow_mul_exp hc_pos (by positivity : 0 ≤ r)
    have hsub_le : P.real S ≤ P.real {ω | r ≤ ‖X t ω - x t‖} := measureReal_mono
      (fun ω (hω : ω ∈ S) ↦ (show r < ‖X t ω - x t‖ from hω).le) (measure_ne_top P _)
    have hlog5 : Real.log 5 ≤ 2 := Real.log_five_lt_d9.le.trans (by norm_num)
    have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ.1 hδ.2.le)
    have hr_sq : 8 * (c₀ : ℝ) * ((n : ℝ) * Real.log 5 + Real.log (1 / δ)) ≤ r ^ 2 := by
      have h1 : 16 * (n : ℝ) + 8 * Real.log (1 / δ) ≤
          (4 * Real.sqrt n + 2 * Real.sqrt (2 * Real.log (1 / δ))) ^ 2 := by
        have h2 : (4 * Real.sqrt n) ^ 2 = 16 * (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
        have h3 : (2 * Real.sqrt (2 * Real.log (1 / δ))) ^ 2 = 8 * Real.log (1 / δ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        nlinarith [Real.sqrt_nonneg n, Real.sqrt_nonneg (2 * Real.log (1 / δ)), h2, h3]
      calc 8 * (c₀ : ℝ) * ((n : ℝ) * Real.log 5 + Real.log (1 / δ))
        _ ≤ (c₀ : ℝ) * (16 * (n : ℝ) + 8 * Real.log (1 / δ)) := by
            nlinarith [mul_le_mul_of_nonneg_left hlog5 (Nat.cast_nonneg n), c₀.coe_nonneg]
        _ ≤ (c₀ : ℝ) * (4 * Real.sqrt n + 2 * Real.sqrt (2 * Real.log (1 / δ))) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 c₀.coe_nonneg
        _ = r ^ 2 := by dsimp only [r]; rw [mul_pow, Real.sq_sqrt c₀.coe_nonneg]
    have hexp_le : (5 : ℝ) ^ n * Real.exp (-r ^ 2 / (8 * c₀)) ≤ δ := by
      have hpow : (5 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 5) := by
        rw [← Real.log_pow 5 n, Real.exp_log (pow_pos (by norm_num) n)]
      have hdiv : -r ^ 2 / (8 * (c₀ : ℝ)) ≤ -((n : ℝ) * Real.log 5 + Real.log (1 / δ)) := by
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith [hr_sq]
      calc (5 : ℝ) ^ n * Real.exp (-r ^ 2 / (8 * c₀))
        _ = Real.exp ((n : ℝ) * Real.log 5 + (-r ^ 2 / (8 * c₀))) := by rw [hpow, Real.exp_add]
        _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ.1]
    linarith [hsub_le.trans (htail.trans hexp_le)]

private lemma prob_lti_gaussian_of_cov_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Mat n} {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ}
    {u : ℝ≥0 → Euc p} {x₀ : Euc n} {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (hα : 0 ≤ α) (t : ℝ≥0) (hle : ltiCovMatrix A σ t ≤ α • (1 : Mat n)) :
    P.real {ω | ‖X t ω - x t‖ ≤
      Real.sqrt α * (4 * Real.sqrt n + 2 * Real.sqrt (2 * Real.log (1 / δ)))} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  have hnorm_le : ‖Matrix.toLpCLM 2 (ltiCovMatrix A σ t)‖ ≤ α := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.norm_toLpCLM_two, Matrix.l2_opNorm_toEuclideanCLM]
    by_cases hn : n = 0
    · subst hn; rw [Subsingleton.elim (ltiCovMatrix A σ t) 0, norm_zero]; exact hα
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hpsd := posSemidef_ltiCovMatrix A σ t; rw [hpsd.l2_opNorm_eq_maxEigenvalue]
      obtain ⟨i, hi⟩ := hpsd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      rw [← hi]; let v : Euc n := hpsd.isHermitian.eigenvectorBasis i
      have hdot_v : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have h := congrArg (· ^ 2) (hpsd.isHermitian.eigenvectorBasis.norm_eq_one i)
        rw [one_pow, EuclideanSpace.norm_sq_eq] at h; simpa [dotProduct, sq] using h
      have hsub := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v.ofLp
      simp only [star_trivial, RCLike.re_to_real, Matrix.sub_mulVec, dotProduct_sub,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot_v,
        mul_one] at hsub
      rw [hpsd.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hdot_v,
        mul_one] at hsub
      linarith
  exact (prob_lti_cov_tail_bound hW hx hX hδ t).trans (measureReal_mono (fun ω hω ↦ hω.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnorm_le) (by positivity))) (measure_ne_top P _))

/-- Gaussian-concentration LTI deviation radius `r_{\delta, t}^{(2)}` from `\eqref{eq:bound2}`. -/
def ltiGaussianRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ δ : ℝ) (t : ℝ≥0) : ℝ :=
  Real.sqrt (σ ^ 2 / (2 * matrixMeasure A) * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1)) *
    (4 * Real.sqrt n + 2 * Real.sqrt (2 * Real.log (1 / δ)))

/-- Definitional unfolding of `ltiGaussianRadius`. -/
theorem ltiGaussianRadius_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ δ : ℝ) (t : ℝ≥0) :
    ltiGaussianRadius A σ δ t = Real.sqrt (σ ^ 2 / (2 * matrixMeasure A) *
      (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1)) *
      (4 * Real.sqrt n + 2 * Real.sqrt (2 * Real.log (1 / δ))) := by rfl

/-- Equation `\eqref{eq:bound2}`: Gaussian-concentration LTI bound when `\mu(A) ≠ 0`. -/
theorem prob_lti_gaussian_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} (hμ : matrixMeasure A ≠ 0)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ ltiGaussianRadius A σ δ t} ≥ 1 - δ := by
  have hα : 0 ≤ σ ^ 2 / (2 * matrixMeasure A) * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) := by
    have hvf := varianceFactor_nonneg (fun _ ↦ matrixMeasure A) (fun _ ↦ σ) t
    rw [varianceFactor_const_of_ne_zero hμ σ t] at hvf; exact hvf.trans_eq (by ring)
  exact prob_lti_gaussian_of_cov_le hW hx hX hδ hα t (ltiCovMatrix_le_exp_of_ne_zero A σ hμ t)

/-- Degenerate-rate `\mu(A) = 0` companion to `\eqref{eq:bound2}`. -/
theorem prob_lti_gaussian_bound_of_matrixMeasure_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} (hμ : matrixMeasure A = 0)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ Real.sqrt (σ ^ 2 * (t : ℝ)) *
      (4 * Real.sqrt n + 2 * Real.sqrt (2 * Real.log (1 / δ)))} ≥ 1 - δ :=
  prob_lti_gaussian_of_cov_le hW hx hX hδ (by positivity) t
    (ltiCovMatrix_le_of_matrixMeasure_eq_zero A σ hμ t)

end Papers.arxiv_2407_12225
end
