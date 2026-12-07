module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v3),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import PaperLib.Statistics.Bayesian.GibbsPosterior

/-!
# Loss Functions, Generalized Posteriors, and MCMC Kernels for SPH Regression

This module defines the core loss functions, scale-mixture error distributions, generalized
Bayesian posteriors, and slice-within-Gibbs full-conditional kernels for `arXiv:2412.05673v3`:

1. **Loss functions and GIG scale-mixture error model**: the Huber loss `huberLoss`, unscaled
   pseudo-Huber loss `pseudoHuberLoss`, scaled pseudo-Huber (SPH) loss `sphLoss` with first and
   second derivatives `sphLossDeriv` and `sphLossSecondDeriv`, normalizing constants
   `sphJointNormConst` and `sphNormConst`, marginalized density `sphErrorPDFReal`, and
   hierarchical Gaussian–GIG mixture measure `sphErrorMeasure`.
2. **Generalized likelihood, ridge model, and spike-and-slab model**: empirical SPH loss
   `sphEmpiricalLoss`, generalized likelihood `sphGenLikelihood`, scaled ridge objective
   `ridgeObjective`, posterior mode `ridgePosteriorMode`, generalized posterior measure
   `ridgePosterior` (via `ProbabilityTheory.gibbsPosterior`), coordinate restriction/extension
   maps `subVec`, `fillVec`, `subMatrix`, restricted objective and mode
   `restrictedRidgeObjective` and `restrictedPosteriorMode`, realistic sparsity family
   `realisticPatterns`, and spike-and-slab posterior pattern weights/probabilities
   `spikeSlabPatternWeight`, `unrestrictedSpikeSlabProb`, `realisticSpikeSlabProb`, and
   `realisticSpikeSlabPosterior`.
3. **Slice-within-Gibbs full conditional distributions**: conjugate precision matrices, latent
   scale GIG measures, $\alpha^2$ marginal conditional likelihood kernel, and rank-one
   partial-residual log-likelihood ratios from Section 2.2 and Supplement Section S.2.

High-dimensional regularity assumptions (`AssumptionA1`–`AssumptionA5`,
`ErrorUniformNonDegenerate`, and `AssumptionB1`–`AssumptionB4`) live in
`Papers.arxiv_2412_05673.Assumptions`.

## Main declarations

* `Papers.arxiv_2412_05673.sphLoss`, `Papers.arxiv_2412_05673.sphErrorPDFReal`,
  `Papers.arxiv_2412_05673.sphErrorMeasure`
* `Papers.arxiv_2412_05673.sphEmpiricalLoss`, `Papers.arxiv_2412_05673.ridgeObjective`,
  `Papers.arxiv_2412_05673.ridgePosteriorMode`, `Papers.arxiv_2412_05673.ridgePosterior`
* `Papers.arxiv_2412_05673.subVec`, `Papers.arxiv_2412_05673.fillVec`,
  `Papers.arxiv_2412_05673.subMatrix`, `Papers.arxiv_2412_05673.restrictedRidgeObjective`,
  `Papers.arxiv_2412_05673.restrictedPosteriorMode`,
  `Papers.arxiv_2412_05673.realisticPatterns`,
  `Papers.arxiv_2412_05673.spikeSlabPatternWeight`,
  `Papers.arxiv_2412_05673.realisticSpikeSlabProb`,
  `Papers.arxiv_2412_05673.realisticSpikeSlabPosterior`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v3`):
  `\label{eq:stoch-regression}`, and `\label{algo:mcmc-sampler-ss}` (lines 160–370,
  490–550, 791–1057).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Loss functions and scale-mixture error model -/

/-- Piecewise quadratic-linear Huber loss function with threshold parameter `α`. -/
def huberLoss (α t : ℝ) : ℝ :=
  if α⁻¹ < |t| then 2 * α⁻¹ * |t| - α ^ 2 else t ^ 2

theorem huberLoss_def (α t : ℝ) :
    huberLoss α t = if α⁻¹ < |t| then 2 * α⁻¹ * |t| - α ^ 2 else t ^ 2 := by rfl

/-- Unscaled pseudo-Huber loss $\alpha^2(\sqrt{1 + (t/\alpha)^2} - 1)$. -/
def pseudoHuberLoss (α t : ℝ) : ℝ :=
  α ^ 2 * (Real.sqrt (1 + (t / α) ^ 2) - 1)

theorem pseudoHuberLoss_def (α t : ℝ) :
    pseudoHuberLoss α t = α ^ 2 * (Real.sqrt (1 + (t / α) ^ 2) - 1) := by rfl

@[simp, grind =]
theorem pseudoHuberLoss_zero_right (α : ℝ) : pseudoHuberLoss α 0 = 0 := by
  simp [pseudoHuberLoss]

/-- Scaled pseudo-Huber (SPH) loss
$\ell_{\mathrm{SPH},\alpha}(t) = \alpha\sqrt{\alpha^2 + 1}(\sqrt{1 + (t/\alpha)^2} - 1)$. -/
def sphLoss (α t : ℝ) : ℝ :=
  α * Real.sqrt (α ^ 2 + 1) * (Real.sqrt (1 + (t / α) ^ 2) - 1)

theorem sphLoss_def (α t : ℝ) :
    sphLoss α t = α * Real.sqrt (α ^ 2 + 1) * (Real.sqrt (1 + (t / α) ^ 2) - 1) := by rfl

@[simp, grind =]
theorem sphLoss_zero_right (α : ℝ) : sphLoss α 0 = 0 := by
  simp [sphLoss]

@[simp, grind =]
theorem sphLoss_neg (α t : ℝ) : sphLoss α (-t) = sphLoss α t := by
  simp [sphLoss, neg_div]

/-- First derivative $\sqrt{1 + \alpha^{-2}}\,t / \sqrt{1 + (t/\alpha)^2}$ of `sphLoss α` for
`0 < α`. -/
def sphLossDeriv (α t : ℝ) : ℝ :=
  Real.sqrt (1 + α⁻¹ ^ 2) * t / Real.sqrt (1 + (t / α) ^ 2)

theorem sphLossDeriv_def (α t : ℝ) :
    sphLossDeriv α t = Real.sqrt (1 + α⁻¹ ^ 2) * t / Real.sqrt (1 + (t / α) ^ 2) := by rfl

@[simp, grind =]
theorem sphLossDeriv_zero_right (α : ℝ) : sphLossDeriv α 0 = 0 := by
  simp [sphLossDeriv]

@[simp, grind =]
theorem sphLossDeriv_neg (α t : ℝ) : sphLossDeriv α (-t) = -sphLossDeriv α t := by
  simp [sphLossDeriv, neg_div]

/-- Second derivative $\sqrt{1 + \alpha^{-2}}(1 + (t/\alpha)^2)^{-3/2}$ of `sphLoss α` for
`0 < α`. -/
def sphLossSecondDeriv (α t : ℝ) : ℝ :=
  Real.sqrt (1 + α⁻¹ ^ 2) * (1 + (t / α) ^ 2) ^ (-(3 / 2 : ℝ))

theorem sphLossSecondDeriv_def (α t : ℝ) :
    sphLossSecondDeriv α t =
      Real.sqrt (1 + α⁻¹ ^ 2) * (1 + (t / α) ^ 2) ^ (-(3 / 2 : ℝ)) := by rfl

@[simp, grind =]
theorem sphLossSecondDeriv_neg (α t : ℝ) :
    sphLossSecondDeriv α (-t) = sphLossSecondDeriv α t := by
  simp [sphLossSecondDeriv, neg_div]

/-- Joint Gaussian–GIG normalizing prefactor
$C_1(\alpha) = \sqrt{1 + \alpha^2} / (2\sqrt{2\pi}\,\alpha\,K_1(\alpha\sqrt{1 + \alpha^2}))$. -/
def sphJointNormConst (α : ℝ) : ℝ :=
  Real.sqrt (1 + α ^ 2) /
    (2 * Real.sqrt (2 * Real.pi) * α * Real.besselK 1 (α * Real.sqrt (1 + α ^ 2)))

theorem sphJointNormConst_def (α : ℝ) :
    sphJointNormConst α =
      Real.sqrt (1 + α ^ 2) /
        (2 * Real.sqrt (2 * Real.pi) * α * Real.besselK 1 (α * Real.sqrt (1 + α ^ 2))) := by rfl

/-- Marginalized SPH error normalizing constant
$C_2(\alpha) = \exp(-\alpha\sqrt{1 + \alpha^2}) / (2\alpha K_1(\alpha\sqrt{1 + \alpha^2}))$. -/
def sphNormConst (α : ℝ) : ℝ :=
  Real.exp (-α * Real.sqrt (1 + α ^ 2)) /
    (2 * α * Real.besselK 1 (α * Real.sqrt (1 + α ^ 2)))

theorem sphNormConst_def (α : ℝ) :
    sphNormConst α =
      Real.exp (-α * Real.sqrt (1 + α ^ 2)) /
        (2 * α * Real.besselK 1 (α * Real.sqrt (1 + α ^ 2))) := by rfl

/-- Real-valued marginalized SPH error density $f_\varepsilon(\varepsilon \mid \alpha)$,
guarded to vanish when $\alpha \le 0$. -/
def sphErrorPDFReal (α ε : ℝ) : ℝ :=
  if 0 < α then sphNormConst α * Real.exp (-sphLoss α ε) else 0

theorem sphErrorPDFReal_def (α ε : ℝ) :
    sphErrorPDFReal α ε = if 0 < α then sphNormConst α * Real.exp (-sphLoss α ε) else 0 := by rfl

@[simp, grind =]
theorem sphErrorPDFReal_of_pos {α : ℝ} (hα : 0 < α) (ε : ℝ) :
    sphErrorPDFReal α ε = sphNormConst α * Real.exp (-sphLoss α ε) := by
  simp [sphErrorPDFReal, hα]

@[simp, grind =]
theorem sphErrorPDFReal_of_nonpos {α : ℝ} (hα : α ≤ 0) (ε : ℝ) :
    sphErrorPDFReal α ε = 0 := by
  simp [sphErrorPDFReal, not_lt.mpr hα]

/-- Hierarchical Gaussian scale-mixture measure on `ℝ` drawing
$\lambda \sim \mathrm{GIG}(1, 1 + \alpha^2, \alpha^2)$ and $\varepsilon \mid \lambda \sim
\mathcal{N}(0, \lambda)$, guarded to `0` when $\alpha \le 0$. -/
def sphErrorMeasure (α : ℝ) : Measure ℝ :=
  if 0 < α then
    (ProbabilityTheory.gigMeasure 1 (1 + α ^ 2) (α ^ 2)).bind
      (fun lam ↦ ProbabilityTheory.gaussianReal 0 lam.toNNReal)
  else 0

theorem sphErrorMeasure_def (α : ℝ) :
    sphErrorMeasure α =
      if 0 < α then
        (ProbabilityTheory.gigMeasure 1 (1 + α ^ 2) (α ^ 2)).bind
          (fun lam ↦ ProbabilityTheory.gaussianReal 0 lam.toNNReal)
      else 0 := by rfl

@[simp]
theorem sphErrorMeasure_of_pos {α : ℝ} (hα : 0 < α) :
    sphErrorMeasure α =
      (ProbabilityTheory.gigMeasure 1 (1 + α ^ 2) (α ^ 2)).bind
        (fun lam ↦ ProbabilityTheory.gaussianReal 0 lam.toNNReal) := by
  simp [sphErrorMeasure, hα]

/-! ### 2. Generalized likelihood, ridge objective, mode, and posterior -/

/-- Sample average SPH loss
$H_\alpha(\beta) = n^{-1} \sum_{i=1}^n \ell_{\mathrm{SPH},\alpha}(Y_i - \langle x_i, \beta\rangle)$
for observations $(X, Y)$. -/
def sphEmpiricalLoss {n p : ℕ} (α : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, sphLoss α (Y i - ⟪X i, β⟫)

theorem sphEmpiricalLoss_def {n p : ℕ} (α : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    sphEmpiricalLoss α X Y β = (n : ℝ)⁻¹ * ∑ i : Fin n, sphLoss α (Y i - ⟪X i, β⟫) := by rfl

/-- Generalized likelihood $\mathcal{L}(\beta) = \exp(-n H_\alpha(\beta))$. -/
def sphGenLikelihood {n p : ℕ} (α : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.exp (-(n : ℝ) * sphEmpiricalLoss α X Y β)

theorem sphGenLikelihood_def {n p : ℕ} (α : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    sphGenLikelihood α X Y β = Real.exp (-(n : ℝ) * sphEmpiricalLoss α X Y β) := by rfl

/-- Scaled ridge negative log-posterior objective
$Q_\alpha(\beta) = \alpha^{-1} H_\alpha(\beta) + \frac{\tau^2}{n\alpha}\|\beta\|^2$. -/
def ridgeObjective {n p : ℕ} (α τ_sq : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  α⁻¹ * sphEmpiricalLoss α X Y β + (τ_sq / ((n : ℝ) * α)) * ‖β‖ ^ 2

theorem ridgeObjective_def {n p : ℕ} (α τ_sq : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    ridgeObjective α τ_sq X Y β =
      α⁻¹ * sphEmpiricalLoss α X Y β + (τ_sq / ((n : ℝ) * α)) * ‖β‖ ^ 2 := by rfl

/-- Unique global minimizer $\hat{\beta}_{\mathrm{pm},\mathrm{ridge}}$ of
`ridgeObjective α τ_sq X Y` when a unique global minimizer exists, and `0` otherwise. -/
def ridgePosteriorMode {n p : ℕ} (α τ_sq : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) : EuclideanSpace ℝ (Fin p) :=
  @dite _ (∃! β : EuclideanSpace ℝ (Fin p), IsMinOn (ridgeObjective α τ_sq X Y) Set.univ β)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem ridgePosteriorMode_def {n p : ℕ} (α τ_sq : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) :
    ridgePosteriorMode α τ_sq X Y =
      @dite _ (∃! β : EuclideanSpace ℝ (Fin p), IsMinOn (ridgeObjective α τ_sq X Y) Set.univ β)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Generalized Bayesian posterior measure $\Pi_{\mathrm{ridge}}(\cdot \mid Y)$ on
$\mathbb{R}^p$ with unnormalized Lebesgue density $\exp(-n H_\alpha(\beta) - \tau^2 \|\beta\|^2)$,
defined via `ProbabilityTheory.gibbsPosterior`. -/
def ridgePosterior {n p : ℕ} (α τ_sq : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) : Measure (EuclideanSpace ℝ (Fin p)) :=
  ProbabilityTheory.gibbsPosterior MeasureTheory.volume
    (fun β ↦ (n : ℝ) * sphEmpiricalLoss α X Y β + τ_sq * ‖β‖ ^ 2)

theorem ridgePosterior_def {n p : ℕ} (α τ_sq : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) :
    ridgePosterior α τ_sq X Y =
      ProbabilityTheory.gibbsPosterior MeasureTheory.volume
        (fun β ↦ (n : ℝ) * sphEmpiricalLoss α X Y β + τ_sq * ‖β‖ ^ 2) := by rfl

/-! ### 3. Sparsity patterns, coordinate embeddings, and spike-and-slab posterior -/

/-- Equivalence between boolean sparsity bit-vectors in $\{0, 1\}^p$ and active index sets
`Finset (Fin p)`. -/
def sparsityPatternEquiv (p : ℕ) : (Fin p → Bool) ≃ Finset (Fin p) where
  toFun s := Finset.univ.filter (fun j ↦ s j = true)
  invFun S j := decide (j ∈ S)
  left_inv s := by
    ext j
    simp
  right_inv S := by
    ext j
    simp

@[simp]
theorem mem_sparsityPatternEquiv_iff {p : ℕ} (s : Fin p → Bool) (j : Fin p) :
    j ∈ sparsityPatternEquiv p s ↔ s j = true := by
  simp [sparsityPatternEquiv]

/-- Active support $\{j : \beta_{0,j} \neq 0\}$ of a regression parameter vector
$\beta_0 \in \mathbb{R}^p$. -/
def trueSupport {p : ℕ} (β₀ : EuclideanSpace ℝ (Fin p)) : Finset (Fin p) :=
  @Finset.filter _ (fun j : Fin p ↦ β₀ j ≠ 0) (Classical.decPred _) Finset.univ

theorem trueSupport_def {p : ℕ} (β₀ : EuclideanSpace ℝ (Fin p)) :
    trueSupport β₀ =
      @Finset.filter _ (fun j : Fin p ↦ β₀ j ≠ 0) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_trueSupport_iff {p : ℕ} (β₀ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    j ∈ trueSupport β₀ ↔ β₀ j ≠ 0 := by
  simp [trueSupport]

/-- Hamming disagreement count $|s \setminus s_0| + |s_0 \setminus s|$ between two sparsity
patterns. -/
def patternDisagreement {p : ℕ} (s s₀ : Finset (Fin p)) : ℕ :=
  (s \ s₀).card + (s₀ \ s).card

theorem patternDisagreement_def {p : ℕ} (s s₀ : Finset (Fin p)) :
    patternDisagreement s s₀ = (s \ s₀).card + (s₀ \ s).card := by rfl

@[simp, grind =]
theorem patternDisagreement_self {p : ℕ} (s : Finset (Fin p)) :
    patternDisagreement s s = 0 := by
  simp [patternDisagreement]

theorem patternDisagreement_comm {p : ℕ} (s s₀ : Finset (Fin p)) :
    patternDisagreement s s₀ = patternDisagreement s₀ s := by
  simp [patternDisagreement, add_comm]

/-- Coordinate restriction $a_s \in \mathbb{R}^{|s|}$ of $a \in \mathbb{R}^p$ to an active
index set $s$. -/
def subVec {p : ℕ} (s : Finset (Fin p)) (a : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 (fun j : s ↦ a j.1)

theorem subVec_def {p : ℕ} (s : Finset (Fin p)) (a : EuclideanSpace ℝ (Fin p)) :
    subVec s a = WithLp.toLp 2 (fun j : s ↦ a j.1) := by rfl

@[simp, grind =]
theorem subVec_apply {p : ℕ} (s : Finset (Fin p)) (a : EuclideanSpace ℝ (Fin p)) (j : s) :
    subVec s a j = a j.1 := by rfl

/-- Zero-filled coordinate embedding $b_{\mathrm{fill}, s} \in \mathbb{R}^p$ of a subvector
$b \in \mathbb{R}^{|s|}$. -/
def fillVec {p : ℕ} (s : Finset (Fin p)) (b : EuclideanSpace ℝ s) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j : Fin p ↦ if hj : j ∈ s then b ⟨j, hj⟩ else 0)

theorem fillVec_def {p : ℕ} (s : Finset (Fin p)) (b : EuclideanSpace ℝ s) :
    fillVec s b = WithLp.toLp 2 (fun j : Fin p ↦ if hj : j ∈ s then b ⟨j, hj⟩ else 0) := by rfl

@[simp, grind =]
theorem fillVec_apply_of_mem {p : ℕ} {s : Finset (Fin p)} (b : EuclideanSpace ℝ s) {j : Fin p}
    (hj : j ∈ s) :
    fillVec s b j = b ⟨j, hj⟩ := by
  simp [fillVec, hj]

@[simp, grind =]
theorem fillVec_apply_of_notMem {p : ℕ} {s : Finset (Fin p)} (b : EuclideanSpace ℝ s)
    {j : Fin p} (hj : j ∉ s) :
    fillVec s b j = 0 := by
  simp [fillVec, hj]

@[simp, grind =]
theorem subVec_fillVec {p : ℕ} (s : Finset (Fin p)) (b : EuclideanSpace ℝ s) :
    subVec s (fillVec s b) = b := by
  ext ⟨j, hj⟩
  simp [hj]

/-- Principal submatrix $A_s = (A_{jk})_{j,k \in s}$ indexed by $s \subseteq \mathrm{Fin}\,p$. -/
def subMatrix {p : ℕ} (s : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) : Matrix s s ℝ :=
  A.submatrix Subtype.val Subtype.val

theorem subMatrix_def {p : ℕ} (s : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) :
    subMatrix s A = A.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
theorem subMatrix_apply {p : ℕ} (s : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) (j k : s) :
    subMatrix s A j k = A j.1 k.1 := by rfl

/-- Restricted objective $Q_\alpha(b) := Q_\alpha(b_{\mathrm{fill}, s})$ on
$\mathbb{R}^{|s|}$. -/
def restrictedRidgeObjective {n p : ℕ} (α τ_sq : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (s : Finset (Fin p)) (b : EuclideanSpace ℝ s) : ℝ :=
  ridgeObjective α τ_sq X Y (fillVec s b)

theorem restrictedRidgeObjective_def {n p : ℕ} (α τ_sq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    (b : EuclideanSpace ℝ s) :
    restrictedRidgeObjective α τ_sq X Y s b = ridgeObjective α τ_sq X Y (fillVec s b) := by rfl

/-- Restricted posterior mode $\hat{\beta}_{\mathrm{pm}, s} \in \mathbb{R}^{|s|}$ minimizing
`restrictedRidgeObjective α τ_sq X Y s` when unique, and `0` otherwise. -/
def restrictedPosteriorMode {n p : ℕ} (α τ_sq : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (s : Finset (Fin p)) : EuclideanSpace ℝ s :=
  @dite _
    (∃! b : EuclideanSpace ℝ s, IsMinOn (restrictedRidgeObjective α τ_sq X Y s) Set.univ b)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem restrictedPosteriorMode_def {n p : ℕ} (α τ_sq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    restrictedPosteriorMode α τ_sq X Y s =
      @dite _
        (∃! b : EuclideanSpace ℝ s, IsMinOn (restrictedRidgeObjective α τ_sq X Y s) Set.univ b)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Family of realistic sparsity patterns with
$|s| \le n / (\log(\max(n, p)))^{1 + \delta}$. -/
def realisticPatterns (n p : ℕ) (δ : ℝ) : Finset (Finset (Fin p)) :=
  @Finset.filter _
    (fun s : Finset (Fin p) ↦
      (s.card : ℝ) ≤ (n : ℝ) / (Real.log (max (n : ℝ) (p : ℝ))) ^ (1 + δ))
    (Classical.decPred _) Finset.univ

theorem realisticPatterns_def (n p : ℕ) (δ : ℝ) :
    realisticPatterns n p δ =
      @Finset.filter _
        (fun s : Finset (Fin p) ↦
          (s.card : ℝ) ≤ (n : ℝ) / (Real.log (max (n : ℝ) (p : ℝ))) ^ (1 + δ))
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_realisticPatterns_iff {n p : ℕ} {δ : ℝ} {s : Finset (Fin p)} :
    s ∈ realisticPatterns n p δ ↔
      (s.card : ℝ) ≤ (n : ℝ) / (Real.log (max (n : ℝ) (p : ℝ))) ^ (1 + δ) := by
  simp [realisticPatterns]

/-- Family of sparsity patterns of cardinality at most `m`. -/
def boundedPatterns (p m : ℕ) : Finset (Finset (Fin p)) :=
  Finset.univ.filter fun s : Finset (Fin p) ↦ s.card ≤ m

theorem boundedPatterns_def (p m : ℕ) :
    boundedPatterns p m = Finset.univ.filter fun s : Finset (Fin p) ↦ s.card ≤ m := by rfl

@[simp, grind =]
theorem mem_boundedPatterns_iff {p m : ℕ} {s : Finset (Fin p)} :
    s ∈ boundedPatterns p m ↔ s.card ≤ m := by
  simp [boundedPatterns]

/-- Unnormalized spike-and-slab marginal weight
$(q\tau / ((1-q)\sqrt{2\pi}))^{|s|} \int \exp(-n\alpha Q_\alpha(\beta_s))\,d\beta_s$ assigned to
sparsity pattern `s`. -/
def spikeSlabPatternWeight {n p : ℕ} (α τ q : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (s : Finset (Fin p)) : ℝ :=
  (q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ s.card *
    ∫ b : EuclideanSpace ℝ s,
      Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s b)

theorem spikeSlabPatternWeight_def {n p : ℕ} (α τ q : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    spikeSlabPatternWeight α τ q X Y s =
      (q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ s.card *
        ∫ b : EuclideanSpace ℝ s,
          Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s b) := by rfl

/-- Normalized posterior probability mass assigned to `s` over an admissible pattern family
`𝒜`. -/
def spikeSlabProbOn {n p : ℕ} (𝒜 : Finset (Finset (Fin p))) (α τ q : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) : ℝ :=
  if s ∈ 𝒜 then
    spikeSlabPatternWeight α τ q X Y s / ∑ s' ∈ 𝒜, spikeSlabPatternWeight α τ q X Y s'
  else 0

theorem spikeSlabProbOn_def {n p : ℕ} (𝒜 : Finset (Finset (Fin p))) (α τ q : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    spikeSlabProbOn 𝒜 α τ q X Y s =
      if s ∈ 𝒜 then
        spikeSlabPatternWeight α τ q X Y s / ∑ s' ∈ 𝒜, spikeSlabPatternWeight α τ q X Y s'
      else 0 := by rfl

/-- Unrestricted spike-and-slab posterior probability $\Pi_{\mathrm{SS}}(s \mid Y)$ over all
$s \subseteq \mathrm{Fin}\,p$. -/
def unrestrictedSpikeSlabProb {n p : ℕ} (α τ q : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (s : Finset (Fin p)) : ℝ :=
  spikeSlabProbOn Finset.univ α τ q X Y s

theorem unrestrictedSpikeSlabProb_def {n p : ℕ} (α τ q : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    unrestrictedSpikeSlabProb α τ q X Y s = spikeSlabProbOn Finset.univ α τ q X Y s := by rfl

/-- Spike-and-slab posterior probability $\Pi_{\mathrm{SS}}(s \mid Y)$ restricted to realistic
sparsity patterns `realisticPatterns n p δ`. -/
def realisticSpikeSlabProb {n p : ℕ} (α τ q δ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (s : Finset (Fin p)) : ℝ :=
  spikeSlabProbOn (realisticPatterns n p δ) α τ q X Y s

theorem realisticSpikeSlabProb_def {n p : ℕ} (α τ q δ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    realisticSpikeSlabProb α τ q δ X Y s =
      spikeSlabProbOn (realisticPatterns n p δ) α τ q X Y s := by rfl

/-- Discrete posterior measure on `Finset (Fin p)` induced by `spikeSlabProbOn 𝒜`. -/
def spikeSlabPosteriorOn {n p : ℕ} (𝒜 : Finset (Finset (Fin p))) (α τ q : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) : Measure (Finset (Fin p)) :=
  ∑ s ∈ 𝒜, ENNReal.ofReal (spikeSlabProbOn 𝒜 α τ q X Y s) • Measure.dirac s

theorem spikeSlabPosteriorOn_def {n p : ℕ} (𝒜 : Finset (Finset (Fin p))) (α τ q : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    spikeSlabPosteriorOn 𝒜 α τ q X Y =
      ∑ s ∈ 𝒜, ENNReal.ofReal (spikeSlabProbOn 𝒜 α τ q X Y s) • Measure.dirac s := by rfl

/-- Discrete posterior measure on `Finset (Fin p)` restricted to `realisticPatterns n p δ`. -/
def realisticSpikeSlabPosterior {n p : ℕ} (α τ q δ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) : Measure (Finset (Fin p)) :=
  spikeSlabPosteriorOn (realisticPatterns n p δ) α τ q X Y

theorem realisticSpikeSlabPosterior_def {n p : ℕ} (α τ q δ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    realisticSpikeSlabPosterior α τ q δ X Y =
      spikeSlabPosteriorOn (realisticPatterns n p δ) α τ q X Y := by rfl

/-! ### 4. MCMC full conditional parameters -/

/-- Weighted design precision matrix $X^\top \Lambda^{-1} X + Q$ for latent scales `lam` and
prior precision `Q`. -/
def ridgeCondPrecision {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Xᵀ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * X + Q

theorem ridgeCondPrecision_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) :
    ridgeCondPrecision X lam Q = Xᵀ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * X + Q := by rfl

/-- Conditional GIG law $\mathrm{GIG}(1/2, 1 + \alpha^2, \alpha^2 + r^2 / \sigma^2)$ of an
individualized latent scale parameter given residual `resid`. -/
def latentScaleCondMeasure (α σ resid : ℝ) : Measure ℝ :=
  ProbabilityTheory.gigMeasure (1 / 2) (1 + α ^ 2) (α ^ 2 + resid ^ 2 / σ ^ 2)

theorem latentScaleCondMeasure_def (α σ resid : ℝ) :
    latentScaleCondMeasure α σ resid =
      ProbabilityTheory.gigMeasure (1 / 2) (1 + α ^ 2) (α ^ 2 + resid ^ 2 / σ ^ 2) := by rfl

/-- Unnormalized marginal conditional likelihood kernel for $\alpha^2 > 0$ given scaled
residuals. -/
def alphaSqCondKernel {n : ℕ} (α_sq : ℝ) (scaledResid : Fin n → ℝ) : ℝ :=
  if 0 < α_sq then
    (1 / (Real.sqrt α_sq * Real.besselK 1 (Real.sqrt (α_sq * (1 + α_sq))))) ^ n *
      Real.exp (-Real.sqrt (1 + α_sq) * ∑ i : Fin n, Real.sqrt (α_sq + (scaledResid i) ^ 2))
  else 0

theorem alphaSqCondKernel_def {n : ℕ} (α_sq : ℝ) (scaledResid : Fin n → ℝ) :
    alphaSqCondKernel α_sq scaledResid =
      if 0 < α_sq then
        (1 / (Real.sqrt α_sq * Real.besselK 1 (Real.sqrt (α_sq * (1 + α_sq))))) ^ n *
          Real.exp
            (-Real.sqrt (1 + α_sq) * ∑ i : Fin n, Real.sqrt (α_sq + (scaledResid i) ^ 2))
      else 0 := by rfl

/-- Spike-and-slab coordinate log marginal likelihood ratio
$-(1/2)\log(1 + \tau^2 t_j / \sigma^2) + \tau^2 s_j^2 / (2\sigma^2(\sigma^2 + \tau^2 t_j))$
for Gaussian slab variance `τ_sq`. -/
def spikeSlabCoordLogLR (σ_sq τ_sq t_j s_j : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 + τ_sq * t_j / σ_sq) +
    (1 / 2 : ℝ) * (τ_sq * s_j ^ 2) / (σ_sq * (σ_sq + τ_sq * t_j))

theorem spikeSlabCoordLogLR_def (σ_sq τ_sq t_j s_j : ℝ) :
    spikeSlabCoordLogLR σ_sq τ_sq t_j s_j =
      -(1 / 2 : ℝ) * Real.log (1 + τ_sq * t_j / σ_sq) +
        (1 / 2 : ℝ) * (τ_sq * s_j ^ 2) / (σ_sq * (σ_sq + τ_sq * t_j)) := by rfl

/-- Posterior coordinate activation probability
$q \exp(\mathrm{logLR}) / (q \exp(\mathrm{logLR}) + (1 - q))$. -/
def spikeSlabInclusionProb (q logLR : ℝ) : ℝ :=
  q * Real.exp logLR / (q * Real.exp logLR + (1 - q))

theorem spikeSlabInclusionProb_def (q logLR : ℝ) :
    spikeSlabInclusionProb q logLR =
      q * Real.exp logLR / (q * Real.exp logLR + (1 - q)) := by rfl

/-- Conditional slab variance $\sigma^2 / (t_j + \sigma^2 / \tau^2)$ for an active
coordinate. -/
def spikeSlabCoordVar (σ_sq τ_sq t_j : ℝ) : ℝ :=
  σ_sq / (t_j + σ_sq / τ_sq)

theorem spikeSlabCoordVar_def (σ_sq τ_sq t_j : ℝ) :
    spikeSlabCoordVar σ_sq τ_sq t_j = σ_sq / (t_j + σ_sq / τ_sq) := by rfl

/-- Conditional slab mean $(V_j / \sigma^2) s_j$ for an active coordinate. -/
def spikeSlabCoordMean (σ_sq τ_sq t_j s_j : ℝ) : ℝ :=
  (spikeSlabCoordVar σ_sq τ_sq t_j / σ_sq) * s_j

theorem spikeSlabCoordMean_def (σ_sq τ_sq t_j s_j : ℝ) :
    spikeSlabCoordMean σ_sq τ_sq t_j s_j =
      (spikeSlabCoordVar σ_sq τ_sq t_j / σ_sq) * s_j := by rfl

/-- Conjugate Beta full-conditional measure $\mathrm{Beta}(a_q + p_1, b_q + (p - p_1))$ for the
prior inclusion proportion $q$. -/
def spikeSlabQCondMeasure (a_q b_q : ℝ) (p p₁ : ℕ) : Measure ℝ :=
  ProbabilityTheory.betaMeasure (a_q + p₁) (b_q + (p - p₁ : ℕ))

theorem spikeSlabQCondMeasure_def (a_q b_q : ℝ) (p p₁ : ℕ) :
    spikeSlabQCondMeasure a_q b_q p p₁ =
      ProbabilityTheory.betaMeasure (a_q + p₁) (b_q + (p - p₁ : ℕ)) := by rfl

end Papers.arxiv_2412_05673
