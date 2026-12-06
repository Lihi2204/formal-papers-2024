module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg A. Gottwald, Sebastian Reich,
   "Localized Schr\"odinger Bridge Sampler", arXiv:2409.07968 (v1),
   https://arxiv.org/abs/2409.07968v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.LinearAlgebra.Matrix.SymmetricSinkhorn
public import PaperLib.Statistics.Bayesian.TweedieFreeEnergy
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unlocalized Schrödinger Bridge Sampler and Kernel Denoising

Formalizes Section 2 of Gottwald and Reich (`arXiv:2409.07968v1`):
1. **Schrödinger bridge sampler**: the symmetric unnormalized
   transition matrix $T_{jk} = \exp(-\|x^{(k)} - x^{(j)}\|^2 / (4\epsilon))$,
   existence of strictly positive Sinkhorn diagonal scaling weights $v$ such that
   $P = D(v) T D(v)$ preserves the uniform distribution $w^\ast = (1/M, \dots, 1/M)^\top$,
   extension of the transition probabilities
   $w(x) = D(v) t(x) / (v^\top t(x))$ to $\mathbb{R}^d$, sample-site interpolation
   $w^{(j)}(x^{(k)}) = P_{jk}$,
   convex-hull confinement of the conditional mean estimator $m(x; \epsilon) = \mathcal{X}
   w(x)$, and positive semidefiniteness of the data-aware covariance matrix
   $S(x; \epsilon) = \mathcal{X} D(w(x)) \mathcal{X}^\top - m(x; \epsilon) m(x; \epsilon)^\top$.
2. **Self-attention and log-shift equivalence**: algebraic
   equivalence of the Euclidean-distance kernel with the inner-product kernel
   $\exp(\langle x^{(k)}, x^{(j)}\rangle / (2\epsilon))$ under the rescaled Sinkhorn weights
   $\tilde{v}^{(j)} = v^{(j)} \exp(-\|x^{(j)}\|^2 / (4\epsilon))$ and log-shifted softmax weights.
3. **Gradient structure**: exact gradient identity
   $\nabla \log p_\epsilon(x) = \epsilon^{-1}(m(x; \epsilon) - x)$ for the unnormalized density
   $p_\epsilon(x) = (v^\top t(x))^2$.
4. **Kernel denoising and Tweedie's formula**: $d$-dimensional Tweedie's formula
   $\nabla \log \pi_\gamma(x) = -\gamma^{-1}(x - \mathbb{E}[x' \mid x])$ for general Borel
   probability priors $\pi$ on $\mathbb{R}^d$ (`hasGradientAt_log_gaussianKernelMarginal`),
   bridge to one-dimensional Tweedie's score formula via
   `ProbabilityTheory.deriv_gaussianSmoothedPDF_div_eq`, and gradient structure of the empirical
   Gaussian kernel density estimator $\tilde{\pi}_\gamma(x)$.

## Main declarations

* `Papers.arxiv_2409_07968.transitionMatrix`, `sinkhornMarkovMatrix`, `exists_sinkhornWeights`:
  unnormalized Gaussian transition matrix and Sinkhorn uniform-invariant scaling.
* `Papers.arxiv_2409_07968.kernelVec`, `sbWeights`, `sbWeights_sample_eq`: continuous
  transition probability vector $w(x)$ and sample interpolation.
* `Papers.arxiv_2409_07968.sbCondMean`, `sbCondMean_mem_convexHull`: conditional mean estimator
  and convex-hull confinement.
* `Papers.arxiv_2409_07968.sbCondCov`, `sbCondCov_eq_sum_outer`, `sbCondCov_posSemidef`:
  data-aware empirical covariance matrix and positive semidefiniteness.
* `Papers.arxiv_2409_07968.innerProductKernelMatrix`, `innerProductSinkhornWeights`,
  `sinkhornMarkovMatrix_innerProduct_eq`, `logShiftedKernelVec`,
  `logShiftedWeights_eq_sbWeights`: inner-product and log-shift softmax equivalence.
* `Papers.arxiv_2409_07968.unnormBridgeDensity`, `hasGradientAt_log_unnormBridgeDensity`:
  gradient representation of the denoising drift.
* `Papers.arxiv_2409_07968.empiricalKDE`, `kdeWeights`, `kdeDenoiser`,
  `hasGradientAt_log_empiricalKDE`, `gaussianKernelMarginal`, `gaussianKernelPosteriorMean`,
  `hasGradientAt_log_gaussianKernelMarginal`, `tweedie_formula_oneDim`: empirical Gaussian KDE
  score and $d$-dimensional and one-dimensional Tweedie's formulas.

## Source correspondence

* Equations `(146)`--`(308)` in `main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_07968

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

public section

/-! ### 1. Transition matrix and Sinkhorn diagonal scaling -/

/-- Unnormalized symmetric transition matrix $T \in \mathbb{R}^{M \times M}$ with entries
$T_{jk} = \exp(-\|x^{(k)} - x^{(j)}\|^2 / (4\epsilon))$. -/
@[nolint defsWithUnderscore]
def transitionMatrix {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun j k ↦ Real.exp (-(1 / (4 * ε)) * ‖X k - X j‖ ^ 2)

/-- Entrywise formula for `transitionMatrix`. -/
@[simp]
theorem transitionMatrix_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (j k : Fin M) :
    transitionMatrix X ε j k = Real.exp (-(1 / (4 * ε)) * ‖X k - X j‖ ^ 2) := by
  simp [transitionMatrix]

/-- The unnormalized transition matrix `transitionMatrix X ε` is symmetric (`Tᵀ = T`). -/
theorem transitionMatrix_transpose {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    (transitionMatrix X ε)ᵀ = transitionMatrix X ε := by
  ext j k
  simp only [Matrix.transpose_apply, transitionMatrix_apply, norm_sub_rev]

/-- Every entry of `transitionMatrix X ε` is strictly positive. -/
theorem transitionMatrix_pos {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (j k : Fin M) :
    0 < transitionMatrix X ε j k := by
  rw [transitionMatrix_apply]
  exact Real.exp_pos _

/-- Uniform probability vector $w^\ast = (1/M, \dots, 1/M)^\top \in \mathbb{R}^M$ over $M$
training samples. -/
@[nolint defsWithUnderscore]
def uniformWeights (M : ℕ) : Fin M → ℝ :=
  fun _ ↦ (M : ℝ)⁻¹

/-- Entrywise formula for `uniformWeights`. -/
@[simp]
theorem uniformWeights_apply (M : ℕ) (j : Fin M) :
    uniformWeights M j = (M : ℝ)⁻¹ := by
  simp [uniformWeights]

/-- For `M ≥ 1`, the uniform weights sum to `1`. -/
theorem sum_uniformWeights (M : ℕ) [NeZero M] :
    ∑ j : Fin M, uniformWeights M j = 1 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp [uniformWeights, mul_inv_cancel₀ hM]

/-- Symmetric Sinkhorn Markov matrix $P = D(v) T D(v) \in \mathbb{R}^{M \times M}$. -/
@[nolint defsWithUnderscore]
def sinkhornMarkovMatrix {M : ℕ} (T : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal v * T * Matrix.diagonal v

/-- Definitional formula for `sinkhornMarkovMatrix`. -/
theorem sinkhornMarkovMatrix_def {M : ℕ} (T : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ) :
    sinkhornMarkovMatrix T v = Matrix.diagonal v * T * Matrix.diagonal v := by
  simp [sinkhornMarkovMatrix]

/-- Entrywise formula for `sinkhornMarkovMatrix`. -/
@[simp]
theorem sinkhornMarkovMatrix_apply {M : ℕ} (T : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ)
    (j k : Fin M) :
    sinkhornMarkovMatrix T v j k = v j * T j k * v k := by
  simp [sinkhornMarkovMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Symmetry of `sinkhornMarkovMatrix T v` whenever `T` is symmetric. -/
theorem sinkhornMarkovMatrix_transpose {M : ℕ} {T : Matrix (Fin M) (Fin M) ℝ} (hT : Tᵀ = T)
    (v : Fin M → ℝ) :
    (sinkhornMarkovMatrix T v)ᵀ = sinkhornMarkovMatrix T v := by
  ext j k
  have hTjk : T k j = T j k := by
    have h := congrFun (congrFun hT j) k
    simpa only [Matrix.transpose_apply] using h
  simp only [Matrix.transpose_apply, sinkhornMarkovMatrix_apply, hTjk]
  ring

/-- For `M ≥ 1`, leaving `uniformWeights M` invariant under left multiplication by `P` is
equivalent to row-stochasticity `P *ᵥ (fun _ ↦ 1) = fun _ ↦ 1`. -/
theorem sinkhornMarkovMatrix_mulVec_uniformWeights_iff {M : ℕ} [NeZero M]
    (P : Matrix (Fin M) (Fin M) ℝ) :
    P *ᵥ uniformWeights M = uniformWeights M ↔ P *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  have hM : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))
  constructor
  · intro h
    ext j
    have hj : (∑ k : Fin M, P j k) * (M : ℝ)⁻¹ = 1 * (M : ℝ)⁻¹ := by
      simpa [mulVec, dotProduct, uniformWeights, Finset.sum_mul] using congrFun h j
    simpa [mulVec, dotProduct] using mul_right_cancel₀ hM hj
  · intro h
    ext j
    have hj : ∑ k : Fin M, P j k = 1 := by
      simpa [mulVec, dotProduct] using congrFun h j
    simp [mulVec, dotProduct, uniformWeights, ← Finset.sum_mul, hj]

/-- Existence of strictly positive Sinkhorn weights $v \in \mathbb{R}_{>0}^M$ such that
$P = D(v) T D(v)$ is a symmetric diagonal scaling of $T$ leaving $w^\ast$ invariant. -/
theorem exists_sinkhornWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    ∃ v : Fin M → ℝ, (∀ j, 0 < v j) ∧
      Matrix.IsSymmetricDiagonalScaling
        (sinkhornMarkovMatrix (transitionMatrix X ε) v) (transitionMatrix X ε) v ∧
      sinkhornMarkovMatrix (transitionMatrix X ε) v *ᵥ uniformWeights M =
        uniformWeights M := by
  obtain ⟨v, hv, hscale, hinv⟩ :=
    Matrix.exists_symmetric_uniform_invariant_scaling
      (transitionMatrix_transpose X ε) (transitionMatrix_pos X ε)
  refine ⟨v, hv, ?_, ?_⟩
  · simpa only [sinkhornMarkovMatrix_def] using hscale
  · have hinv' : sinkhornMarkovMatrix (transitionMatrix X ε) v *ᵥ
        (fun _ : Fin M ↦ (M : ℝ)⁻¹) = fun _ : Fin M ↦ (M : ℝ)⁻¹ := by
      simpa only [sinkhornMarkovMatrix_def, Fintype.card_fin] using hinv
    have hunif : (fun _ : Fin M ↦ (M : ℝ)⁻¹) = uniformWeights M :=
      funext fun j ↦ (uniformWeights_apply M j).symm
    rwa [hunif] at hinv'

/-! ### 2. Continuous Sinkhorn weights, conditional mean, and covariance -/

/-- Unnormalized kernel vector $t(x) \in \mathbb{R}^M$ with entries
$t^{(j)}(x) = \exp(-\|x - x^{(j)}\|^2 / (4\epsilon))$. -/
@[nolint defsWithUnderscore]
def kernelVec {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun j ↦ Real.exp (-(1 / (4 * ε)) * ‖x - X j‖ ^ 2)

/-- Entrywise formula for `kernelVec`. -/
@[simp]
theorem kernelVec_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    kernelVec X ε x j = Real.exp (-(1 / (4 * ε)) * ‖x - X j‖ ^ 2) := by
  simp [kernelVec]

/-- Every entry of `kernelVec X ε x` is strictly positive. -/
theorem kernelVec_pos {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    0 < kernelVec X ε x j := by
  rw [kernelVec_apply]
  exact Real.exp_pos _

/-- Evaluating `kernelVec X ε` at sample point `X k` recovers the `k`-th column of
`transitionMatrix X ε`. -/
theorem kernelVec_sample_eq {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (k j : Fin M) :
    kernelVec X ε (X k) j = transitionMatrix X ε j k := by
  simp [kernelVec_apply, transitionMatrix_apply]

/-- Normalized Sinkhorn transition probability vector $w(x) = D(v) t(x) / (v^\top t(x))$. -/
@[nolint defsWithUnderscore]
def sbWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun j ↦ (v j * kernelVec X ε x j) / (∑ l : Fin M, v l * kernelVec X ε x l)

/-- Entrywise formula for `sbWeights`. -/
@[simp]
theorem sbWeights_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    sbWeights X ε v x j =
      (v j * kernelVec X ε x j) / (∑ l : Fin M, v l * kernelVec X ε x l) := by
  simp [sbWeights]

/-- Strict positivity of the normalizing denominator $v^\top t(x)$ when $M \ge 1$ and $v > 0$. -/
theorem sum_mul_kernelVec_pos {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (v : Fin M → ℝ) (hv : ∀ j, 0 < v j) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ l : Fin M, v l * kernelVec X ε x l :=
  Finset.sum_pos (fun l _ ↦ mul_pos (hv l) (kernelVec_pos X ε x l)) Finset.univ_nonempty

/-- Strict positivity of `sbWeights X ε v x j` when $M \ge 1$ and $v > 0$. -/
theorem sbWeights_pos {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) (hv : ∀ j, 0 < v j) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    0 < sbWeights X ε v x j :=
  div_pos (mul_pos (hv j) (kernelVec_pos X ε x j)) (sum_mul_kernelVec_pos X ε v hv x)

/-- Nonnegativity of `sbWeights X ε v x j` when $M \ge 1$ and $v > 0$. -/
theorem sbWeights_nonneg {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) (hv : ∀ j, 0 < v j) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    0 ≤ sbWeights X ε v x j :=
  (sbWeights_pos X ε v hv x j).le

/-- The Sinkhorn weights `sbWeights X ε v x` sum to `1` for every $x \in \mathbb{R}^d$. -/
theorem sum_sbWeights {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) (hv : ∀ j, 0 < v j) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin M, sbWeights X ε v x j = 1 := by
  simp only [sbWeights_apply, ← Finset.sum_div]
  exact div_self (sum_mul_kernelVec_pos X ε v hv x).ne'

/-- **Sample-site interpolation property**: when $P = D(v) T D(v)$ is row-stochastic with
$v > 0$, evaluating the continuous weight vector $w(x)$ at a training sample $x = x^{(k)}$
recovers the $k$-th column of $P$, i.e. $w^{(j)}(x^{(k)}) = P_{jk}$. -/
theorem sbWeights_sample_eq {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    {v : Fin M → ℝ} (hv : ∀ j, 0 < v j)
    (hrow : sinkhornMarkovMatrix (transitionMatrix X ε) v *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (j k : Fin M) :
    sbWeights X ε v (X k) j = sinkhornMarkovMatrix (transitionMatrix X ε) v j k := by
  have hk_sum : v k * (∑ l : Fin M, v l * kernelVec X ε (X k) l) = 1 := by
    have h := congrFun hrow k
    simp only [mulVec, dotProduct, sinkhornMarkovMatrix_apply, mul_one] at h
    have hsymm : ∀ l : Fin M, v k * transitionMatrix X ε k l * v l =
        v k * (v l * kernelVec X ε (X k) l) := by
      intro l
      have hT : transitionMatrix X ε k l = transitionMatrix X ε l k := by
        have ht := congrFun (congrFun (transitionMatrix_transpose X ε) l) k
        simpa only [Matrix.transpose_apply] using ht
      rw [hT, kernelVec_sample_eq]
      ring
    simp_rw [hsymm] at h
    rwa [← Finset.mul_sum] at h
  have hdenom : ∑ l : Fin M, v l * kernelVec X ε (X k) l = (v k)⁻¹ := by
    refine mul_left_cancel₀ (hv k).ne' ?_
    rw [hk_sum, mul_inv_cancel₀ (hv k).ne']
  rw [sbWeights_apply, hdenom, div_inv_eq_mul, kernelVec_sample_eq, sinkhornMarkovMatrix_apply]

/-- Conditional mean estimator
$m(x; \epsilon) := \mathcal{X} w(x) = \sum_{j=1}^M w^{(j)}(x) x^{(j)}$. -/
@[nolint defsWithUnderscore]
def sbCondMean {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin M, sbWeights X ε v x j • X j

/-- Definitional formula for `sbCondMean`. -/
theorem sbCondMean_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sbCondMean X ε v x = ∑ j : Fin M, sbWeights X ε v x j • X j := by
  simp [sbCondMean]

/-- Coordinate formula for `sbCondMean`. -/
theorem sbCondMean_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    sbCondMean X ε v x α = ∑ j : Fin M, sbWeights X ε v x j * X j α := by
  simp [sbCondMean_def]

/-- **Convex-hull confinement**: for every $x \in \mathbb{R}^d$, the conditional mean estimator
$m(x; \epsilon)$ lies in the convex hull of the training samples $\{x^{(1)}, \dots, x^{(M)}\}$. -/
theorem sbCondMean_mem_convexHull {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (v : Fin M → ℝ) (hv : ∀ j, 0 < v j) (x : EuclideanSpace ℝ (Fin d)) :
    sbCondMean X ε v x ∈ convexHull ℝ (Set.range X) := by
  have hsum : ∑ j : Fin M, sbWeights X ε v x j = 1 := sum_sbWeights X ε v hv x
  have hmem := Finset.centerMass_mem_convexHull Finset.univ
    (w := sbWeights X ε v x) (z := X)
    (fun j _ ↦ sbWeights_nonneg X ε v hv x j)
    (by rw [hsum]; exact zero_lt_one)
    (fun j _ ↦ Set.mem_range_self j)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hmem

/-- Data-aware empirical covariance matrix
$S(x; \epsilon) = \mathcal{X} D(w(x)) \mathcal{X}^\top - m(x; \epsilon) m(x; \epsilon)^\top \in
\mathbb{R}^{d \times d}$. -/
@[nolint defsWithUnderscore]
def sbCondCov {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦
    (∑ j : Fin M, sbWeights X ε v x j * X j α * X j β) -
      sbCondMean X ε v x α * sbCondMean X ε v x β

/-- Entrywise formula for `sbCondCov`. -/
@[simp]
theorem sbCondCov_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    sbCondCov X ε v x α β =
      (∑ j : Fin M, sbWeights X ε v x j * X j α * X j β) -
        sbCondMean X ε v x α * sbCondMean X ε v x β := by
  simp [sbCondCov]

/-- Centered outer-product representation of the conditional covariance matrix when the weights
sum to `1`: $S_{\alpha\beta}(x; \epsilon) = \sum_{j=1}^M w^{(j)}(x) (x^{(j)}_\alpha -
m_\alpha(x; \epsilon)) (x^{(j)}_\beta - m_\beta(x; \epsilon))$. -/
theorem sbCondCov_eq_sum_outer {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hsum : ∑ j : Fin M, sbWeights X ε v x j = 1) (α β : Fin d) :
    sbCondCov X ε v x α β =
      ∑ j : Fin M, sbWeights X ε v x j *
        (X j α - sbCondMean X ε v x α) * (X j β - sbCondMean X ε v x β) := by
  have hexpand : ∀ j : Fin M,
      sbWeights X ε v x j * (X j α - sbCondMean X ε v x α) * (X j β - sbCondMean X ε v x β) =
        sbWeights X ε v x j * X j α * X j β -
          (sbWeights X ε v x j * X j α) * sbCondMean X ε v x β -
          sbCondMean X ε v x α * (sbWeights X ε v x j * X j β) +
          sbWeights X ε v x j * (sbCondMean X ε v x α * sbCondMean X ε v x β) := by
    intro j; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← sbCondMean_apply, hsum, one_mul]
  rw [sbCondCov_apply]
  ring

/-- Symmetry of the conditional covariance matrix `sbCondCov X ε v x`. -/
theorem sbCondCov_transpose {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (sbCondCov X ε v x)ᵀ = sbCondCov X ε v x := by
  ext α β
  simp only [Matrix.transpose_apply, sbCondCov_apply]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · ring

/-- **Positive semidefiniteness of `sbCondCov`**: for $M \ge 1$ and $v > 0$, the data-aware
conditional covariance matrix $S(x; \epsilon)$ is symmetric positive semidefinite for every
$x \in \mathbb{R}^d$. -/
theorem sbCondCov_posSemidef {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (v : Fin M → ℝ) (hv : ∀ j, 0 < v j) (x : EuclideanSpace ℝ (Fin d)) :
    (sbCondCov X ε v x).PosSemidef := by
  have hsum : ∑ j : Fin M, sbWeights X ε v x j = 1 := sum_sbWeights X ε v hv x
  have hherm : (sbCondCov X ε v x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact sbCondCov_transpose X ε v x
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun (u : Fin d → ℝ) ↦ ?_
  simp only [star_trivial, dotProduct, mulVec, sbCondCov_eq_sum_outer X ε v x hsum]
  have hquad : ∑ α : Fin d, u α *
      ∑ β : Fin d, (∑ j : Fin M, sbWeights X ε v x j *
        (X j α - sbCondMean X ε v x α) * (X j β - sbCondMean X ε v x β)) * u β =
      ∑ j : Fin M, sbWeights X ε v x j *
        (∑ α : Fin d, u α * (X j α - sbCondMean X ε v x α)) ^ 2 := by
    calc ∑ α : Fin d, u α *
            ∑ β : Fin d, (∑ j : Fin M, sbWeights X ε v x j *
              (X j α - sbCondMean X ε v x α) * (X j β - sbCondMean X ε v x β)) * u β
        = ∑ α : Fin d, ∑ β : Fin d, ∑ j : Fin M,
            sbWeights X ε v x j * (u α * (X j α - sbCondMean X ε v x α)) *
              (u β * (X j β - sbCondMean X ε v x β)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ α : Fin d, ∑ j : Fin M, ∑ β : Fin d,
            sbWeights X ε v x j * (u α * (X j α - sbCondMean X ε v x α)) *
              (u β * (X j β - sbCondMean X ε v x β)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin M, ∑ α : Fin d, ∑ β : Fin d,
            sbWeights X ε v x j * (u α * (X j α - sbCondMean X ε v x α)) *
              (u β * (X j β - sbCondMean X ε v x β)) :=
          Finset.sum_comm
      _ = ∑ j : Fin M, sbWeights X ε v x j *
            (∑ α : Fin d, u α * (X j α - sbCondMean X ε v x α)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hquad]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sbWeights_nonneg X ε v hv x j) (sq_nonneg _)

/-! ### 3. Self-attention and log-shift equivalence -/

/-- Inner-product kernel matrix $T^{\mathrm{ip}}_{jk} = \exp(\langle x^{(k)}, x^{(j)}\rangle /
(2\epsilon))$. -/
@[nolint defsWithUnderscore]
def innerProductKernelMatrix {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun j k ↦ Real.exp (inner ℝ (X k) (X j) / (2 * ε))

/-- Entrywise formula for `innerProductKernelMatrix`. -/
@[simp]
theorem innerProductKernelMatrix_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (j k : Fin M) :
    innerProductKernelMatrix X ε j k = Real.exp (inner ℝ (X k) (X j) / (2 * ε)) := by
  simp [innerProductKernelMatrix]

/-- Rescaled Sinkhorn weights $\tilde{v}^{(j)} = v^{(j)} \exp(-\|x^{(j)}\|^2 / (4\epsilon))$
relating the Euclidean-distance kernel to the inner-product kernel. -/
@[nolint defsWithUnderscore]
def innerProductSinkhornWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) : Fin M → ℝ :=
  fun j ↦ v j * Real.exp (-(1 / (4 * ε)) * ‖X j‖ ^ 2)

/-- Entrywise formula for `innerProductSinkhornWeights`. -/
@[simp]
theorem innerProductSinkhornWeights_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) (j : Fin M) :
    innerProductSinkhornWeights X ε v j = v j * Real.exp (-(1 / (4 * ε)) * ‖X j‖ ^ 2) := by
  simp [innerProductSinkhornWeights]

/-- **Remark 2 (Inner-product Sinkhorn equivalence)**: for $\epsilon \ne 0$, replacing the
Euclidean-distance transition matrix `transitionMatrix X ε` by `innerProductKernelMatrix X ε` and
rescaling $v$ to `innerProductSinkhornWeights X ε v` produces the exact same Markov matrix $P$. -/
theorem sinkhornMarkovMatrix_innerProduct_eq {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : ε ≠ 0) (v : Fin M → ℝ) :
    sinkhornMarkovMatrix (innerProductKernelMatrix X ε) (innerProductSinkhornWeights X ε v) =
      sinkhornMarkovMatrix (transitionMatrix X ε) v := by
  ext j k
  simp only [sinkhornMarkovMatrix_apply, innerProductKernelMatrix_apply,
    innerProductSinkhornWeights_apply, transitionMatrix_apply]
  have hexp :
      Real.exp (-(1 / (4 * ε)) * ‖X j‖ ^ 2) * Real.exp (inner ℝ (X k) (X j) / (2 * ε)) *
          Real.exp (-(1 / (4 * ε)) * ‖X k‖ ^ 2) =
        Real.exp (-(1 / (4 * ε)) * ‖X k - X j‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
    congr 1
    field_simp [hε]
    ring
  calc v j * Real.exp (-(1 / (4 * ε)) * ‖X j‖ ^ 2) *
          Real.exp (inner ℝ (X k) (X j) / (2 * ε)) *
          (v k * Real.exp (-(1 / (4 * ε)) * ‖X k‖ ^ 2))
      = v j * (Real.exp (-(1 / (4 * ε)) * ‖X j‖ ^ 2) *
          Real.exp (inner ℝ (X k) (X j) / (2 * ε)) *
          Real.exp (-(1 / (4 * ε)) * ‖X k‖ ^ 2)) * v k := by ring
    _ = v j * Real.exp (-(1 / (4 * ε)) * ‖X k - X j‖ ^ 2) * v k := by rw [hexp]

/-- Log-shifted inner-product kernel vector
$\hat{t}^{(j)}(x) = \exp(\langle x, x^{(j)}\rangle / (2\epsilon) + \log \tilde{v}^{(j)})$. -/
@[nolint defsWithUnderscore]
def logShiftedKernelVec {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (vTilde : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun j ↦ Real.exp (inner ℝ x (X j) / (2 * ε) + Real.log (vTilde j))

/-- Entrywise formula for `logShiftedKernelVec`. -/
@[simp]
theorem logShiftedKernelVec_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (vTilde : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    logShiftedKernelVec X ε vTilde x j =
      Real.exp (inner ℝ x (X j) / (2 * ε) + Real.log (vTilde j)) := by
  simp [logShiftedKernelVec]

/-- Multiplicative form $\hat{t}^{(j)}(x) = \tilde{v}^{(j)} \exp(\langle x, x^{(j)}\rangle /
(2\epsilon))$ of eq. `(22)` when $\tilde{v}^{(j)} > 0$. -/
theorem logShiftedKernelVec_eq_mul_exp {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    {vTilde : Fin M → ℝ} {j : Fin M} (hvTilde : 0 < vTilde j)
    (x : EuclideanSpace ℝ (Fin d)) :
    logShiftedKernelVec X ε vTilde x j = vTilde j * Real.exp (inner ℝ x (X j) / (2 * ε)) := by
  rw [logShiftedKernelVec_apply, Real.exp_add, Real.exp_log hvTilde, mul_comm]

/-- Normalized log-shifted softmax weights
$\hat{w}^{(j)}(x) = \hat{t}^{(j)}(x) / \sum_{l=1}^M \hat{t}^{(l)}(x)$. -/
@[nolint defsWithUnderscore]
def logShiftedWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (vTilde : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun j ↦ logShiftedKernelVec X ε vTilde x j / ∑ l : Fin M, logShiftedKernelVec X ε vTilde x l

/-- Entrywise formula for `logShiftedWeights`. -/
@[simp]
theorem logShiftedWeights_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (vTilde : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    logShiftedWeights X ε vTilde x j =
      logShiftedKernelVec X ε vTilde x j / ∑ l : Fin M, logShiftedKernelVec X ε vTilde x l := by
  simp [logShiftedWeights]

/-- **Remark 2 (Log-shifted softmax equivalence)**: for $\epsilon \ne 0$ and $v > 0$, the
normalized log-shifted inner-product weights with $\tilde{v} = \mathrm{innerProductSinkhornWeights}$
agree identically with `sbWeights X ε v x` for every $x \in \mathbb{R}^d$. -/
theorem logShiftedWeights_eq_sbWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : ε ≠ 0) {v : Fin M → ℝ} (hv : ∀ j, 0 < v j)
    (x : EuclideanSpace ℝ (Fin d)) :
    logShiftedWeights X ε (innerProductSinkhornWeights X ε v) x = sbWeights X ε v x := by
  have hterm : ∀ j : Fin M,
      logShiftedKernelVec X ε (innerProductSinkhornWeights X ε v) x j =
        Real.exp ((1 / (4 * ε)) * ‖x‖ ^ 2) * (v j * kernelVec X ε x j) := by
    intro j
    have hvj : 0 < innerProductSinkhornWeights X ε v j :=
      mul_pos (hv j) (Real.exp_pos _)
    rw [logShiftedKernelVec_eq_mul_exp X ε hvj x, innerProductSinkhornWeights_apply,
      kernelVec_apply]
    have hexp :
        Real.exp (-(1 / (4 * ε)) * ‖X j‖ ^ 2) * Real.exp (inner ℝ x (X j) / (2 * ε)) =
          Real.exp ((1 / (4 * ε)) * ‖x‖ ^ 2) * Real.exp (-(1 / (4 * ε)) * ‖x - X j‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
      congr 1
      field_simp [hε]
      ring
    calc v j * Real.exp (-(1 / (4 * ε)) * ‖X j‖ ^ 2) * Real.exp (inner ℝ x (X j) / (2 * ε))
        = v j * (Real.exp (-(1 / (4 * ε)) * ‖X j‖ ^ 2) *
            Real.exp (inner ℝ x (X j) / (2 * ε))) := by ring
      _ = Real.exp ((1 / (4 * ε)) * ‖x‖ ^ 2) *
            (v j * Real.exp (-(1 / (4 * ε)) * ‖x - X j‖ ^ 2)) := by rw [hexp]; ring
  ext j
  simp only [logShiftedWeights_apply, sbWeights_apply, hterm, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-! ### 4. Gradient structure of the bridge denoiser -/

private lemma hasGradientAt_comp_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' v : E} {x : E} {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : HasGradientAt f f' x) (hv : g' • f' = v) :
    HasGradientAt (fun y ↦ g (f y)) v x := by
  rw [← hv, hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hg.comp_hasFDerivAt x hf.hasFDerivAt

private lemma hasGradientAt_norm_sub_sq {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id x).sub_const c).norm_sq.congr_fderiv ?_
  ext v
  simp

private lemma hasGradientAt_gaussianRBF {d : ℕ} (a : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖y - c‖ ^ 2))
      ((-2 * a * Real.exp (-a * ‖x - c‖ ^ 2)) • (x - c)) x := by
  have hg : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (-a * Real.exp (-a * ‖x - c‖ ^ 2))
      (‖x - c‖ ^ 2) := by
    simpa [mul_comm] using
      ((hasDerivAt_id (‖x - c‖ ^ 2)).const_mul (-a)).exp
  refine hasGradientAt_comp_real (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2)
    hg (hasGradientAt_norm_sub_sq c x) ?_
  rw [smul_smul]
  congr 1
  ring

private lemma hasGradientAt_weightedGaussianSum {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (a : ℝ) (w : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin M, w j * Real.exp (-a * ‖y - X j‖ ^ 2))
      (∑ j : Fin M, (-2 * a * w j * Real.exp (-a * ‖x - X j‖ ^ 2)) • (x - X j)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  have hsum : HasFDerivAt
      (∑ j : Fin M, fun y : EuclideanSpace ℝ (Fin d) ↦ w j * Real.exp (-a * ‖y - X j‖ ^ 2))
      (∑ j : Fin M, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-2 * a * w j * Real.exp (-a * ‖x - X j‖ ^ 2)) • (x - X j))) x := by
    refine HasFDerivAt.sum fun j _ ↦ ?_
    have hj := ((hasGradientAt_gaussianRBF a (X j) x).hasFDerivAt).const_mul (w j)
    have hcongr : w j • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-2 * a * Real.exp (-a * ‖x - X j‖ ^ 2)) • (x - X j)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((-2 * a * w j * Real.exp (-a * ‖x - X j‖ ^ 2)) • (x - X j)) := by
      rw [← map_smul, smul_smul]
      congr 2
      ring
    rwa [hcongr] at hj
  convert hsum using 1
  ext y
  simp

/-- Unnormalized Schrödinger bridge density $p_\epsilon(x) = (v^\top t(x))^2$. -/
@[nolint defsWithUnderscore]
def unnormBridgeDensity {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin M, v j * kernelVec X ε x j) ^ 2

/-- Entrywise formula for `unnormBridgeDensity`. -/
@[simp]
theorem unnormBridgeDensity_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    unnormBridgeDensity X ε v x = (∑ j : Fin M, v j * kernelVec X ε x j) ^ 2 := by
  simp [unnormBridgeDensity]

/-- Strict positivity of `unnormBridgeDensity X ε v x` when $M \ge 1$ and $v > 0$. -/
theorem unnormBridgeDensity_pos {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (v : Fin M → ℝ) (hv : ∀ j, 0 < v j) (x : EuclideanSpace ℝ (Fin d)) :
    0 < unnormBridgeDensity X ε v x := by
  rw [unnormBridgeDensity_apply]
  exact sq_pos_of_pos (sum_mul_kernelVec_pos X ε v hv x)

/-- **Gradient of the log unnormalized bridge density**: for $M \ge 1$, $\epsilon \ne 0$, and
$v > 0$, $\nabla \log p_\epsilon(x) = \epsilon^{-1}(m(x; \epsilon) - x)$. -/
theorem hasGradientAt_log_unnormBridgeDensity {d M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ≠ 0) {v : Fin M → ℝ}
    (hv : ∀ j, 0 < v j) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ Real.log (unnormBridgeDensity X ε v y))
      ((1 / ε) • (sbCondMean X ε v x - x)) x := by
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ j : Fin M, v j * kernelVec X ε y j
  have hZ_pos : 0 < Z x := sum_mul_kernelVec_pos X ε v hv x
  have hZ_grad : HasGradientAt Z
      (∑ j : Fin M, (-2 * (1 / (4 * ε)) * v j * kernelVec X ε x j) • (x - X j)) x := by
    simpa [Z, kernelVec_apply] using hasGradientAt_weightedGaussianSum X (1 / (4 * ε)) v x
  have hp_grad : HasGradientAt (unnormBridgeDensity X ε v)
      ((2 * Z x) •
        (∑ j : Fin M, (-2 * (1 / (4 * ε)) * v j * kernelVec X ε x j) • (x - X j))) x := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * Z x) (Z x) := by
      simpa using hasDerivAt_pow 2 (Z x)
    exact hasGradientAt_comp_real (f := Z) hsq hZ_grad rfl
  have hlog : HasDerivAt Real.log (unnormBridgeDensity X ε v x)⁻¹ (unnormBridgeDensity X ε v x) :=
    Real.hasDerivAt_log (unnormBridgeDensity_pos X ε v hv x).ne'
  refine hasGradientAt_comp_real (f := unnormBridgeDensity X ε v) hlog hp_grad ?_
  have hsum_w : ∑ j : Fin M, sbWeights X ε v x j = 1 := sum_sbWeights X ε v hv x
  rw [smul_smul, Finset.smul_sum]
  have hterm : ∀ j : Fin M,
      ((unnormBridgeDensity X ε v x)⁻¹ * (2 * Z x)) •
          ((-2 * (1 / (4 * ε)) * v j * kernelVec X ε x j) • (x - X j)) =
        (1 / ε) • (sbWeights X ε v x j • X j - sbWeights X ε v x j • x) := by
    intro j
    rw [smul_smul, ← smul_sub, smul_smul, unnormBridgeDensity_apply, sbWeights_apply]
    have hcoeff :
        ((Z x ^ 2)⁻¹ * (2 * Z x)) * (-2 * (1 / (4 * ε)) * v j * kernelVec X ε x j) =
          -((1 / ε) * ((v j * kernelVec X ε x j) / Z x)) := by
      have hZx : Z x ≠ 0 := hZ_pos.ne'
      field_simp [hε, hZx]
      ring
    change ((Z x ^ 2)⁻¹ * (2 * Z x) * (-2 * (1 / (4 * ε)) * v j * kernelVec X ε x j)) •
        (x - X j) =
      ((1 / ε) * ((v j * kernelVec X ε x j) / Z x)) • (X j - x)
    rw [hcoeff, neg_smul, ← smul_neg, neg_sub]
  simp_rw [hterm]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul,
    ← sbCondMean_def]

/-- **Gradient-ascent form of the Schrödinger bridge denoising step**:
$m(x; \epsilon) = x + \epsilon \nabla \log p_\epsilon(x)$. -/
theorem sbCondMean_eq_add_smul_grad_log_unnormBridgeDensity {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ≠ 0) (v : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x + ε • ((1 / ε) • (sbCondMean X ε v x - x)) = sbCondMean X ε v x := by
  rw [smul_smul, mul_one_div_cancel hε, one_smul, add_sub_cancel]

/-! ### 5. Empirical Gaussian KDE denoising and Tweedie's formula -/

/-- Unnormalized empirical Gaussian kernel density estimator
$\tilde{\pi}_\gamma(x) = \sum_{j=1}^M \exp(-\|x - x^{(j)}\|^2 / (2\gamma))$. -/
@[nolint defsWithUnderscore]
def empiricalKDE {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin M, Real.exp (-(1 / (2 * γ)) * ‖x - X j‖ ^ 2)

/-- Entrywise formula for `empiricalKDE`. -/
@[simp]
theorem empiricalKDE_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalKDE X γ x = ∑ j : Fin M, Real.exp (-(1 / (2 * γ)) * ‖x - X j‖ ^ 2) := by
  simp [empiricalKDE]

/-- Strict positivity of `empiricalKDE X γ x` when $M \ge 1$. -/
theorem empiricalKDE_pos {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < empiricalKDE X γ x := by
  rw [empiricalKDE_apply]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Normalized Gaussian KDE weights
$\tilde{w}^{(j)}(x) = \exp(-\|x - x^{(j)}\|^2 / (2\gamma)) / \tilde{\pi}_\gamma(x)$. -/
@[nolint defsWithUnderscore]
def kdeWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun j ↦ Real.exp (-(1 / (2 * γ)) * ‖x - X j‖ ^ 2) / empiricalKDE X γ x

/-- Entrywise formula for `kdeWeights`. -/
@[simp]
theorem kdeWeights_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    kdeWeights X γ x j = Real.exp (-(1 / (2 * γ)) * ‖x - X j‖ ^ 2) / empiricalKDE X γ x := by
  simp [kdeWeights]

/-- The Gaussian KDE weights `kdeWeights X γ x` sum to `1` when $M \ge 1$. -/
theorem sum_kdeWeights {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin M, kdeWeights X γ x j = 1 := by
  simp only [kdeWeights_apply, ← Finset.sum_div, ← empiricalKDE_apply]
  exact div_self (empiricalKDE_pos X γ x).ne'

/-- Empirical Gaussian KDE denoiser $D(x; \gamma) = \sum_{j=1}^M \tilde{w}^{(j)}(x) x^{(j)}$. -/
@[nolint defsWithUnderscore]
def kdeDenoiser {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin M, kdeWeights X γ x j • X j

/-- Definitional formula for `kdeDenoiser`. -/
theorem kdeDenoiser_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kdeDenoiser X γ x = ∑ j : Fin M, kdeWeights X γ x j • X j := by
  simp [kdeDenoiser]

/-- Comparison between `kdeDenoiser` at bandwidth $\epsilon$ and `sbCondMean` with unit weights
$v \equiv 1$ at rescaled parameter $\epsilon / 2$. -/
theorem kdeDenoiser_eq_sbCondMean_half {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kdeDenoiser X ε x = sbCondMean X (ε / 2) (fun _ ↦ 1) x := by
  have hw : kdeWeights X ε x = sbWeights X (ε / 2) (fun _ ↦ 1) x := by
    ext j
    simp only [kdeWeights_apply, sbWeights_apply, empiricalKDE_apply, kernelVec_apply, one_mul]
    congr 1
    · congr 2; ring
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 2; ring
  simp only [kdeDenoiser_def, sbCondMean_def, hw]

/-- **Score of the empirical Gaussian KDE**: for $M \ge 1$ and $\gamma \ne 0$,
$s(x; \gamma) = \nabla \log \tilde{\pi}_\gamma(x) = -\gamma^{-1}(x - D(x; \gamma))$. -/
theorem hasGradientAt_log_empiricalKDE {d M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : γ ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ Real.log (empiricalKDE X γ y))
      (-(1 / γ) • (x - kdeDenoiser X γ x)) x := by
  have hkde_grad : HasGradientAt (empiricalKDE X γ)
      (∑ j : Fin M, (-2 * (1 / (2 * γ)) * 1 * Real.exp (-(1 / (2 * γ)) * ‖x - X j‖ ^ 2)) •
        (x - X j)) x := by
    have h := hasGradientAt_weightedGaussianSum X (1 / (2 * γ)) (fun _ ↦ 1) x
    convert h using 2
    simp [empiricalKDE_apply]
  have hlog : HasDerivAt Real.log (empiricalKDE X γ x)⁻¹ (empiricalKDE X γ x) :=
    Real.hasDerivAt_log (empiricalKDE_pos X γ x).ne'
  refine hasGradientAt_comp_real (f := empiricalKDE X γ) hlog hkde_grad ?_
  have hsum_w : ∑ j : Fin M, kdeWeights X γ x j = 1 := sum_kdeWeights X γ x
  rw [Finset.smul_sum]
  have hterm : ∀ j : Fin M,
      (empiricalKDE X γ x)⁻¹ •
          ((-2 * (1 / (2 * γ)) * 1 * Real.exp (-(1 / (2 * γ)) * ‖x - X j‖ ^ 2)) • (x - X j)) =
        (-(1 / γ)) • (kdeWeights X γ x j • x - kdeWeights X γ x j • X j) := by
    intro j
    rw [smul_smul, ← smul_sub, smul_smul, kdeWeights_apply]
    have hcoeff :
        (empiricalKDE X γ x)⁻¹ *
            (-2 * (1 / (2 * γ)) * 1 * Real.exp (-(1 / (2 * γ)) * ‖x - X j‖ ^ 2)) =
          -(1 / γ) * (Real.exp (-(1 / (2 * γ)) * ‖x - X j‖ ^ 2) / empiricalKDE X γ x) := by
      field_simp [hγ]
    rw [hcoeff]
  simp_rw [hterm]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul,
    ← kdeDenoiser_def]

/-- **Tweedie denoising step**:
$D(x; \epsilon) = x + \epsilon \nabla \log \tilde{\pi}_\epsilon(x)$. -/
theorem kdeDenoiser_eq_add_smul_grad_log_empiricalKDE {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    x + ε • (-(1 / ε) • (x - kdeDenoiser X ε x)) = kdeDenoiser X ε x := by
  rw [smul_smul, mul_neg, mul_one_div_cancel hε, neg_one_smul, neg_sub, add_sub_cancel]

/-- **One-dimensional Tweedie's formula**: for any Borel probability
measure $\pi$ on $\mathbb{R}$ and variance $\gamma > 0$, the logarithmic derivative of the
Gaussian-smoothed marginal density $q_\gamma = \phi_\gamma * \pi$ satisfies
$q_\gamma'(x) / q_\gamma(x) = -\gamma^{-1}(x - \mathbb{E}[x' \mid x])$, where
$\mathbb{E}[x' \mid x] = \mathrm{tiltedPosteriorMean}\;\pi\;\gamma^{-1}\;(x / \gamma)$. -/
theorem tweedie_formula_oneDim (π : Measure ℝ) [IsProbabilityMeasure π] {γ : ℝ} (hγ : 0 < γ)
    (x : ℝ) :
    deriv (gaussianSmoothedPDF π γ) x / gaussianSmoothedPDF π γ x =
      -(1 / γ) * (x - tiltedPosteriorMean π γ⁻¹ (x / γ)) := by
  rw [ProbabilityTheory.deriv_gaussianSmoothedPDF_div_eq π hγ x]
  ring

/-- Derivative of $\log q_\gamma(x)$ in one dimension via Tweedie's formula. -/
theorem tweedie_hasDerivAt_log_oneDim (π : Measure ℝ) [IsProbabilityMeasure π] {γ : ℝ}
    (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (gaussianSmoothedPDF π γ y))
      (-(1 / γ) * (x - tiltedPosteriorMean π γ⁻¹ (x / γ))) x := by
  have hq_pos := ProbabilityTheory.gaussianSmoothedPDF_pos π hγ x
  have hq_deriv := (ProbabilityTheory.hasDerivAt_gaussianSmoothedPDF π hγ x).congr_deriv
    (ProbabilityTheory.deriv_gaussianSmoothedPDF π hγ x).symm
  refine (hq_deriv.log hq_pos.ne').congr_deriv ?_
  rw [← tweedie_formula_oneDim π hγ x, div_eq_inv_mul]

/-- Unnormalized Gaussian-kernel marginal density (`main.tex:265`):
$\pi_\gamma(x) = \int_{\mathbb{R}^d} \exp\bigl(-\frac{1}{2\gamma}\|x - x'\|^2\bigr)\,
\mathrm{d}\pi(x')$. -/
@[nolint defsWithUnderscore]
def gaussianKernelMarginal {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x', Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) ∂π

/-- Posterior conditional expectation (`main.tex:273`):
$\mathbb{E}[x' \mid x] = \frac{\int_{\mathbb{R}^d} x' \exp(-\|x - x'\|^2 / (2\gamma))\,
\mathrm{d}\pi(x')}{\pi_\gamma(x)}$. -/
@[nolint defsWithUnderscore]
def gaussianKernelPosteriorMean {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (gaussianKernelMarginal π γ x)⁻¹ •
    ∫ x', Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) • x' ∂π

private lemma integrable_gaussianKernel {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x' ↦ Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2)) π := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x' ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ (1 / (2 * γ)) * ‖x - x'‖ ^ 2 := by positivity
  linarith

private lemma norm_mul_gaussianKernel_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (y x' : EuclideanSpace ℝ (Fin d)) :
    ‖y - x'‖ * Real.exp (-(1 / (2 * γ)) * ‖y - x'‖ ^ 2) ≤ Real.sqrt (2 * γ) := by
  let u : ℝ := ‖y - x'‖ / Real.sqrt (2 * γ)
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hu_le : u ≤ Real.exp (u ^ 2) := by
    have h1 : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
    exact h1.trans (by linarith [Real.add_one_le_exp (u ^ 2)])
  have hmul : u * Real.exp (-(u ^ 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hu_le
  have hnorm : ‖y - x'‖ = Real.sqrt (2 * γ) * u := by
    dsimp [u]
    field_simp [hsq.ne']
  have hexp_eq : -(1 / (2 * γ)) * ‖y - x'‖ ^ 2 = -(u ^ 2) := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hγ.ne']
  rw [hexp_eq, hnorm, mul_assoc]
  simpa using mul_le_mul_of_nonneg_left hmul hsq.le

private lemma integrable_gaussianKernel_smul {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x' ↦ Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) • x') π := by
  refine Integrable.of_bound (by fun_prop) (Real.sqrt (2 * γ) + ‖x‖)
    (Filter.Eventually.of_forall fun x' ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have htri : ‖x'‖ ≤ ‖x - x'‖ + ‖x‖ := by
    have h := norm_sub_le x (x - x')
    simp only [sub_sub_cancel] at h
    linarith
  calc
    Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) * ‖x'‖
      ≤ Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) * (‖x - x'‖ + ‖x‖) :=
        mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = ‖x - x'‖ * Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) +
          Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) * ‖x‖ := by ring
    _ ≤ Real.sqrt (2 * γ) + 1 * ‖x‖ := by
        refine add_le_add (norm_mul_gaussianKernel_le hγ x x') ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (1 / (2 * γ)) * ‖x - x'‖ ^ 2 := by positivity
        linarith
    _ = Real.sqrt (2 * γ) + ‖x‖ := by rw [one_mul]

/-- Strict positivity of the Gaussian-smoothed marginal $\pi_\gamma(x)$ for any probability
measure $\pi$ on $\mathbb{R}^d$ and $\gamma > 0$. -/
theorem gaussianKernelMarginal_pos {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianKernelMarginal π γ x := by
  rw [gaussianKernelMarginal,
    MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun x' ↦ (Real.exp_pos _).le) (integrable_gaussianKernel π hγ x)]
  have hsupp : Function.support (fun x' ↦ Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x' ↦ (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- **Gradient of the Gaussian-smoothed marginal $\pi_\gamma(x)$**:
$\nabla \pi_\gamma(x) = -\frac{1}{\gamma} \int (x - x') \exp\bigl(-\frac{1}{2\gamma}
\|x - x'\|^2\bigr)\,\mathrm{d}\pi(x')$. -/
theorem hasGradientAt_gaussianKernelMarginal {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (gaussianKernelMarginal π γ)
      (-(1 / γ) • (gaussianKernelMarginal π γ x • x -
        ∫ x', Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) • x' ∂π)) x := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y x' ↦ Real.exp (-(1 / (2 * γ)) * ‖y - x'‖ ^ 2)
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y x' ↦ (-(1 / γ) * Real.exp (-(1 / (2 * γ)) * ‖y - x'‖ ^ 2)) • (y - x')
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun y x' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (g y x')
  have hdiff : ∀ x' : EuclideanSpace ℝ (Fin d), ∀ y ∈ (Set.univ : Set _),
      HasFDerivAt (F · x') (F' y x') y := by
    intro x' y _
    have hg : HasFDerivAt (F · x') _ y := hasGradientAt_gaussianRBF (1 / (2 * γ)) x' y
    refine hg.congr_fderiv ?_
    ext v
    simp only [F', g, InnerProductSpace.toDual_apply_apply]
    have hcoeff : -2 * (1 / (2 * γ)) * Real.exp (-(1 / (2 * γ)) * ‖y - x'‖ ^ 2) =
        -(1 / γ) * Real.exp (-(1 / (2 * γ)) * ‖y - x'‖ ^ 2) := by
      field_simp [hγ.ne']
    rw [hcoeff]
  have hbound : ∀ x' : EuclideanSpace ℝ (Fin d), ∀ y ∈ (Set.univ : Set _),
      ‖F' y x'‖ ≤ (1 / γ) * Real.sqrt (2 * γ) := by
    intro x' y _
    dsimp [F', g]
    rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_neg,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_assoc, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (norm_mul_gaussianKernel_le hγ y x') (by positivity)
  have hF_deriv :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') (x₀ := x)
      (bound := fun _ ↦ (1 / γ) * Real.sqrt (2 * γ)) Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦ (integrable_gaussianKernel π hγ y).aestronglyMeasurable)
      (integrable_gaussianKernel π hγ x)
      (by
        refine Continuous.aestronglyMeasurable ?_
        have hg_cont : Continuous (g x) := by
          dsimp [g]
          fun_prop
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp hg_cont)
      (Filter.Eventually.of_forall hbound)
      (integrable_const _)
      (Filter.Eventually.of_forall hdiff)
  have hg_int : Integrable (g x) π := by
    refine Integrable.of_bound (by dsimp [g]; fun_prop) ((1 / γ) * Real.sqrt (2 * γ))
      (Filter.Eventually.of_forall fun x' ↦ ?_)
    have hnb := hbound x' x trivial
    simpa [F'] using hnb
  have hF'_int : ∫ x', F' x x' ∂π =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (∫ x', g x x' ∂π) := by
    let φ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
    simpa [F', φ] using (φ.integral_comp_comm hg_int)
  have hg_eval : ∫ x', g x x' ∂π =
      -(1 / γ) • (gaussianKernelMarginal π γ x • x -
        ∫ x', Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) • x' ∂π) := by
    have hsplit : ∀ x', g x x' = -(1 / γ) •
        (Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) • x -
          Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) • x') := by
      intro x'
      simp only [g, smul_sub, smul_smul]
    simp_rw [hsplit, integral_smul]
    congr 1
    have h_int1 : Integrable (fun x' ↦ Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) • x) π :=
      (integrable_gaussianKernel π hγ x).smul_const x
    have h_int2 : Integrable (fun x' ↦ Real.exp (-(1 / (2 * γ)) * ‖x - x'‖ ^ 2) • x') π :=
      integrable_gaussianKernel_smul π hγ x
    rw [integral_sub h_int1 h_int2, integral_smul_const]
    rfl
  rw [HasGradientAt]
  rwa [hF'_int, hg_eval] at hF_deriv

/-- **Tweedie's formula in $\mathbb{R}^d$ (eq. `(31)`, `main.tex:268`)**: for any Borel
probability measure $\pi$ on $\mathbb{R}^d$ and scale parameter $\gamma > 0$,
$\nabla \log \pi_\gamma(x) = -\frac{1}{\gamma}\bigl(x - \mathbb{E}[x' \mid x]\bigr)$. -/
theorem hasGradientAt_log_gaussianKernelMarginal {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ Real.log (gaussianKernelMarginal π γ y))
      (-(1 / γ) • (x - gaussianKernelPosteriorMean π γ x)) x := by
  have hpos := gaussianKernelMarginal_pos π hγ x
  have hmarg := hasGradientAt_gaussianKernelMarginal π hγ x
  refine hasGradientAt_comp_real (Real.hasDerivAt_log hpos.ne') hmarg ?_
  dsimp [gaussianKernelPosteriorMean]
  simp only [smul_sub, smul_smul]
  rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one, mul_comm (gaussianKernelMarginal π γ x)⁻¹]

end

end

end Papers.arxiv_2409_07968
