module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg A. Gottwald, Sebastian Reich,
   "Localized Schr\"odinger Bridge Sampler", arXiv:2409.07968 (v3),
   https://arxiv.org/abs/2409.07968v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.LinearAlgebra.Matrix.SymmetricSinkhorn
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized Schrödinger Bridge Sampler and Localized KDE Denoiser

Formalizes Sections 3.2 and 3.4 of Gottwald and
Reich (`arXiv:2409.07968v3`):
1. **Localization neighborhoods and coordinate restriction**: neighborhood families
   $\Lambda(\alpha) \subseteq \{1, \dots, d\}$ (`LocalizationFamily`) and restriction maps
   $x \mapsto x_{[\alpha]} \in \mathbb{R}^{d_\alpha}$ (`restrictCoord`, `restrictSamples`).
2. **Localized transition matrices, Sinkhorn scaling, and conditional moments**: localized
   heat-kernel matrices $T_\alpha \in \mathbb{R}^{M \times M}$ (`localTransitionMatrix`),
   symmetric Sinkhorn scaling $P_\alpha = D(v_\alpha) T_\alpha D(v_\alpha)$
   (`localMarkovMatrix`, `exists_localSinkhornWeights`), localized probability weights
   $w_\alpha(x_{[\alpha]})$ (`localWeights`), the sample interpolation
   identity $w_\alpha^{(j)}(x_{[\alpha]}^{(k)}) = (P_\alpha)_{jk}$ (`localWeights_sample_eq`),
   the localized conditional mean $m_\alpha(x_{[\alpha]}; \epsilon)$ and drift vector
   $m_{\mathrm{loc}}(x; \epsilon)$ (`localCondMean`, `localDrift`), and the
   positive semidefinite localized conditional covariance $S_\alpha(x_{[\alpha]}; \epsilon)$
   (`localCondCov`).
3. **Conditional independence and detailed balance**: reweighted marginal integral identity
   $\int x'_\alpha \, p_\alpha(x'_{[\alpha]} \mid x_{[\alpha]}) \, \mathrm{d}\mu(x'_{[\alpha]}) =
   \int x'_\alpha \, \rho_\alpha(x'_{[\alpha]} \mid x_{[\alpha]}) \pi_\alpha(x'_{[\alpha]}) \,
   \mathrm{d}\mu(x'_{[\alpha]})$ (`condMean_eq_reweighted_marginal`).
4. **Algorithm 1 split-step sampler and localized KDE denoiser**: the split-step propagator
   (`lsbsSplitStep`, `lsbsChain`), constant-
   diffusion EM propagator (`lsbsEMStep`), and localized
   kernel-denoising weights and denoiser (`localKDEWeights`, `localKDEDenoiser`).

## Main declarations

* `Papers.arxiv_2409_07968.LocalizationFamily`, `restrictCoord`, `restrictSamples`: coordinate
  localization neighborhoods and restriction operators.
* `Papers.arxiv_2409_07968.localTransitionMatrix`, `localMarkovMatrix`,
  `exists_localSinkhornWeights`: localized Gaussian kernel matrices and symmetric Sinkhorn-Knopp
  bistochastic scaling.
* `Papers.arxiv_2409_07968.localKernelVec`, `localWeights`, `sum_localWeights`,
  `localWeights_sample_eq`: localized query kernel, normalized probability weights, and exact
  interpolation at training samples.
* `Papers.arxiv_2409_07968.localCondMean`, `localDrift`, `localDrift_depends_only_on_local`,
  `localCondCov`, `localCondCov_posSemidef`: localized conditional expectation, coordinate
  locality, and positive semidefiniteness of the localized data-aware covariance.
* `Papers.arxiv_2409_07968.condMean_eq_reweighted_marginal`: detailed-balance reweighting
  identity for dimension-reduced transition kernels.
* `Papers.arxiv_2409_07968.lsbsSplitStep`, `lsbsChain`, `lsbsEMStep`, `localKDEWeights`,
  `localKDEDenoiser`: Algorithm 1 split-step Markov chain and Section 3.4 localized KDE denoiser.

## Source correspondence

* Equations `(412)`--`(483)` and `(554)`--`(746)` in `main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_07968

open Matrix
open scoped BigOperators

noncomputable section

public section

/-! ### Localization Neighborhoods and Coordinate Restriction -/

/-- Family of localization neighborhoods $\Lambda(\alpha) \subseteq \mathrm{Fin}\,d$ indexed by
state coordinate $\alpha \in \mathrm{Fin}\,d$. -/
@[nolint defsWithUnderscore]
abbrev LocalizationFamily (d : ℕ) := Fin d → Finset (Fin d)

/-- Coordinate restriction $x \mapsto x_{[\alpha]} \in \mathbb{R}^{d_\alpha}$ onto a subset
$\Lambda \subseteq \mathrm{Fin}\,d$. -/
@[nolint defsWithUnderscore]
def restrictCoord {d : ℕ} (Λ : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ Λ :=
  WithLp.toLp 2 fun i : Λ ↦ x i.1

/-- Definitional formula for `restrictCoord`. -/
theorem restrictCoord_def {d : ℕ} (Λ : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    restrictCoord Λ x = WithLp.toLp 2 fun i : Λ ↦ x i.1 := by
  simp [restrictCoord]

/-- Coordinate evaluation of `restrictCoord`. -/
@[simp]
theorem restrictCoord_apply {d : ℕ} (Λ : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (i : Λ) :
    restrictCoord Λ x i = x i.1 := by
  simp [restrictCoord]

/-- Coordinate restriction is additive: `(x + y)_{[Λ]} = x_{[Λ]} + y_{[Λ]}`. -/
theorem restrictCoord_add {d : ℕ} (Λ : Finset (Fin d)) (x y : EuclideanSpace ℝ (Fin d)) :
    restrictCoord Λ (x + y) = restrictCoord Λ x + restrictCoord Λ y := by
  ext i
  simp [restrictCoord_apply]

/-- Coordinate restriction preserves differences: `(x - y)_{[Λ]} = x_{[Λ]} - y_{[Λ]}`. -/
theorem restrictCoord_sub {d : ℕ} (Λ : Finset (Fin d)) (x y : EuclideanSpace ℝ (Fin d)) :
    restrictCoord Λ (x - y) = restrictCoord Λ x - restrictCoord Λ y := by
  ext i
  simp [restrictCoord_apply]

/-- Coordinate restriction commutes with scalar multiplication: `(c • x)_{[Λ]} = c • x_{[Λ]}`. -/
theorem restrictCoord_smul {d : ℕ} (Λ : Finset (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    restrictCoord Λ (c • x) = c • restrictCoord Λ x := by
  ext i
  simp [restrictCoord_apply]

/-- Restriction of an ensemble of $M$ samples $X = (x^{(1)}, \dots, x^{(M)})$ onto $\Lambda$. -/
@[nolint defsWithUnderscore]
def restrictSamples {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : Finset (Fin d)) :
    Fin M → EuclideanSpace ℝ Λ :=
  fun j ↦ restrictCoord Λ (X j)

/-- Sample evaluation of `restrictSamples`. -/
@[simp]
theorem restrictSamples_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : Finset (Fin d)) (j : Fin M) :
    restrictSamples X Λ j = restrictCoord Λ (X j) := by
  simp only [restrictSamples]

/-- Definitional formula for `restrictSamples`. -/
theorem restrictSamples_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : Finset (Fin d)) :
    restrictSamples X Λ = fun j ↦ restrictCoord Λ (X j) := by
  ext j
  simp only [restrictSamples_apply]

/-! ### Localized Transition Matrices and Symmetric Sinkhorn Scaling -/

/-- Localized Gaussian transition kernel matrix $T_\alpha \in \mathbb{R}^{M \times M}$ with
entries $(T_\alpha)_{jk} = \exp\bigl(-\frac{1}{4\epsilon}\|x_{[\alpha]}^{(j)} -
x_{[\alpha]}^{(k)}\|^2\bigr)$. -/
@[nolint defsWithUnderscore]
def localTransitionMatrix {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun j k ↦
    Real.exp (-(1 / (4 * ε)) * ‖restrictCoord (Λ α) (X j) - restrictCoord (Λ α) (X k)‖ ^ 2)

/-- Definitional formula for `localTransitionMatrix`. -/
theorem localTransitionMatrix_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) :
    localTransitionMatrix X Λ ε α = Matrix.of fun j k ↦
      Real.exp (-(1 / (4 * ε)) *
        ‖restrictCoord (Λ α) (X j) - restrictCoord (Λ α) (X k)‖ ^ 2) := by
  simp [localTransitionMatrix]

/-- Entry formula for `localTransitionMatrix`. -/
@[simp]
theorem localTransitionMatrix_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (j k : Fin M) :
    localTransitionMatrix X Λ ε α j k =
      Real.exp (-(1 / (4 * ε)) *
        ‖restrictCoord (Λ α) (X j) - restrictCoord (Λ α) (X k)‖ ^ 2) := by
  simp [localTransitionMatrix]

/-- Every localized kernel matrix `localTransitionMatrix X Λ ε α` is symmetric (`T_αᵀ = T_α`). -/
theorem localTransitionMatrix_transpose {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) :
    (localTransitionMatrix X Λ ε α)ᵀ = localTransitionMatrix X Λ ε α := by
  ext j k
  simp only [Matrix.transpose_apply, localTransitionMatrix_apply, norm_sub_rev]

/-- Every entry of `localTransitionMatrix X Λ ε α` is strictly positive. -/
theorem localTransitionMatrix_pos {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (j k : Fin M) :
    0 < localTransitionMatrix X Λ ε α j k := by
  rw [localTransitionMatrix_apply]
  exact Real.exp_pos _

/-- Every diagonal entry of `localTransitionMatrix X Λ ε α` equals `1`. -/
theorem localTransitionMatrix_diag {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (j : Fin M) :
    localTransitionMatrix X Λ ε α j j = 1 := by
  simp [localTransitionMatrix_apply]

/-- Symmetrically scaled localized Markov matrix $P_\alpha = D(v_\alpha) T_\alpha D(v_\alpha)$. -/
@[nolint defsWithUnderscore]
def localMarkovMatrix {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (v α) * localTransitionMatrix X Λ ε α * Matrix.diagonal (v α)

/-- Definitional formula for `localMarkovMatrix`. -/
theorem localMarkovMatrix_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d) :
    localMarkovMatrix X Λ ε v α =
      Matrix.diagonal (v α) * localTransitionMatrix X Λ ε α * Matrix.diagonal (v α) := by
  simp [localMarkovMatrix]

/-- Entry formula for `localMarkovMatrix`. -/
@[simp]
theorem localMarkovMatrix_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d) (j k : Fin M) :
    localMarkovMatrix X Λ ε v α j k =
      v α j * localTransitionMatrix X Λ ε α j k * v α k := by
  simp [localMarkovMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Every `localMarkovMatrix X Λ ε v α` is symmetric (`P_αᵀ = P_α`). -/
theorem localMarkovMatrix_transpose {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d) :
    (localMarkovMatrix X Λ ε v α)ᵀ = localMarkovMatrix X Λ ε v α := by
  ext j k
  have hT := congrFun (congrFun (localTransitionMatrix_transpose X Λ ε α) j) k
  simp only [Matrix.transpose_apply] at hT
  simp only [Matrix.transpose_apply, localMarkovMatrix_apply, hT]
  ring

/-- `localMarkovMatrix X Λ ε v α` is a symmetric diagonal scaling of `localTransitionMatrix`. -/
theorem localMarkovMatrix_isSymmetricDiagonalScaling {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ)
    (v : Fin d → Fin M → ℝ) (α : Fin d) :
    Matrix.IsSymmetricDiagonalScaling
      (localMarkovMatrix X Λ ε v α) (localTransitionMatrix X Λ ε α) (v α) := by
  rw [localMarkovMatrix_def]
  exact Matrix.isSymmetricDiagonalScaling_diagonal_mul_mul_diagonal _ _

/-- **Existence of localized Sinkhorn weights**: for every ensemble $X$, localization family
$\Lambda$, and bandwidth $\epsilon \in \mathbb{R}$, there exists a family of strictly positive
scaling vectors $v_\alpha \in \mathbb{R}_{>0}^M$ ($\alpha \in \mathrm{Fin}\,d$) such that each
$P_\alpha = D(v_\alpha) T_\alpha D(v_\alpha)$ is a symmetric bistochastic scaling of $T_\alpha$
(`eq. (47)`, Step 1 of Algorithm 1). -/
theorem exists_localSinkhornWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) :
    ∃ v : Fin d → Fin M → ℝ,
      (∀ α j, 0 < v α j) ∧
      (∀ α, Matrix.IsSymmetricDiagonalScaling
        (localMarkovMatrix X Λ ε v α) (localTransitionMatrix X Λ ε α) (v α)) ∧
      (∀ α, localMarkovMatrix X Λ ε v α *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) := by
  have hex : ∀ α : Fin d, ∃ vα : Fin M → ℝ,
      (∀ j, 0 < vα j) ∧
      Matrix.IsSymmetricDiagonalScaling
        (Matrix.diagonal vα * localTransitionMatrix X Λ ε α * Matrix.diagonal vα)
        (localTransitionMatrix X Λ ε α) vα ∧
      (Matrix.diagonal vα * localTransitionMatrix X Λ ε α * Matrix.diagonal vα) *ᵥ
        (fun _ ↦ 1) = fun _ ↦ 1 := by
    intro α
    obtain ⟨vα, hvα, hscale, hrow, _⟩ :=
      Matrix.exists_symmetric_bistochastic_scaling
        (localTransitionMatrix_transpose X Λ ε α) (localTransitionMatrix_pos X Λ ε α)
    exact ⟨vα, hvα, hscale, hrow⟩
  choose v hv_pos hv_scale hv_row using hex
  exact ⟨v, hv_pos, fun α ↦ by rw [localMarkovMatrix_def]; exact hv_scale α,
    fun α ↦ by rw [localMarkovMatrix_def]; exact hv_row α⟩

/-! ### Localized Probability Weights, Conditional Mean, and Conditional Covariance -/

/-- Localized query kernel vector $t_\alpha(x_{[\alpha]}) \in \mathbb{R}^M$ with components
$t_\alpha^{(j)}(x_{[\alpha]}) = \exp\bigl(-\frac{1}{4\epsilon}\|x_{[\alpha]}^{(j)} -
x_{[\alpha]}\|^2\bigr)$. -/
@[nolint defsWithUnderscore]
def localKernelVec {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    Fin M → ℝ :=
  fun j ↦
    Real.exp (-(1 / (4 * ε)) * ‖restrictCoord (Λ α) (X j) - restrictCoord (Λ α) x‖ ^ 2)

/-- Entry formula for `localKernelVec`. -/
@[simp]
theorem localKernelVec_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    localKernelVec X Λ ε α x j =
      Real.exp (-(1 / (4 * ε)) *
        ‖restrictCoord (Λ α) (X j) - restrictCoord (Λ α) x‖ ^ 2) := by
  simp only [localKernelVec]

/-- Definitional formula for `localKernelVec`. -/
theorem localKernelVec_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    localKernelVec X Λ ε α x = fun j ↦
      Real.exp (-(1 / (4 * ε)) *
        ‖restrictCoord (Λ α) (X j) - restrictCoord (Λ α) x‖ ^ 2) := by
  ext j
  simp only [localKernelVec_apply]

/-- Every entry of `localKernelVec X Λ ε α x` is strictly positive. -/
theorem localKernelVec_pos {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    0 < localKernelVec X Λ ε α x j := by
  rw [localKernelVec_apply]
  exact Real.exp_pos _

/-- Evaluating `localKernelVec` at the $k$-th training sample yields the $k$-th column of
`localTransitionMatrix`. -/
theorem localKernelVec_sample_eq {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (k j : Fin M) :
    localKernelVec X Λ ε α (X k) j = localTransitionMatrix X Λ ε α j k := by
  simp [localKernelVec_apply, localTransitionMatrix_apply]

/-- `localKernelVec X Λ ε α x` depends on `x` only through `restrictCoord (Λ α) x`. -/
theorem localKernelVec_depends_only_on_local {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : restrictCoord (Λ α) x = restrictCoord (Λ α) y) :
    localKernelVec X Λ ε α x = localKernelVec X Λ ε α y := by
  ext j
  simp only [localKernelVec_apply, hxy]

/-- Localized probability weight vector $w_\alpha(x_{[\alpha]}) =
\frac{D(v_\alpha) t_\alpha(x_{[\alpha]})}{v_\alpha^\top t_\alpha(x_{[\alpha]})} \in
\mathbb{R}^M$. -/
@[nolint defsWithUnderscore]
def localWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun j ↦
    (v α j * localKernelVec X Λ ε α x j) /
      (∑ l : Fin M, v α l * localKernelVec X Λ ε α x l)

/-- Entry formula for `localWeights`. -/
@[simp]
theorem localWeights_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    localWeights X Λ ε v α x j =
      (v α j * localKernelVec X Λ ε α x j) /
        (∑ l : Fin M, v α l * localKernelVec X Λ ε α x l) := by
  simp only [localWeights]

/-- Definitional formula for `localWeights`. -/
theorem localWeights_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    localWeights X Λ ε v α x = fun j ↦
      (v α j * localKernelVec X Λ ε α x j) /
        (∑ l : Fin M, v α l * localKernelVec X Λ ε α x l) := by
  ext j
  simp only [localWeights_apply]

/-- For `M ≥ 1` and strictly positive Sinkhorn weights `v`, the normalization denominator of
`localWeights` is strictly positive. -/
theorem localWeights_denom_pos {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j)
    (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ l : Fin M, v α l * localKernelVec X Λ ε α x l :=
  Finset.sum_pos (fun l _ ↦ mul_pos (hv α l) (localKernelVec_pos X Λ ε α x l))
    Finset.univ_nonempty

/-- For `M ≥ 1` and strictly positive Sinkhorn weights `v`, every localized probability weight is
strictly positive. -/
theorem localWeights_pos {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j)
    (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    0 < localWeights X Λ ε v α x j :=
  div_pos (mul_pos (hv α j) (localKernelVec_pos X Λ ε α x j))
    (localWeights_denom_pos X Λ ε hv α x)

/-- Every localized probability weight is nonnegative whenever `v` is nonnegative. -/
theorem localWeights_nonneg {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 ≤ v α j)
    (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    0 ≤ localWeights X Λ ε v α x j := by
  simp only [localWeights_apply]
  refine div_nonneg (mul_nonneg (hv α j) (localKernelVec_pos X Λ ε α x j).le) ?_
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hv α l) (localKernelVec_pos X Λ ε α x l).le

/-- For `M ≥ 1` and strictly positive Sinkhorn weights `v`, the localized weights sum to `1`. -/
theorem sum_localWeights {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j)
    (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin M, localWeights X Λ ε v α x j = 1 := by
  simp only [localWeights_apply, ← Finset.sum_div]
  exact div_self (localWeights_denom_pos X Λ ε hv α x).ne'

/-- `localWeights X Λ ε v α x` depends on `x` only through `restrictCoord (Λ α) x`. -/
theorem localWeights_depends_only_on_local {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : restrictCoord (Λ α) x = restrictCoord (Λ α) y) :
    localWeights X Λ ε v α x = localWeights X Λ ε v α y := by
  simp only [localWeights_def, localKernelVec_depends_only_on_local X Λ ε α hxy]

/-- **Sample interpolation property (`eq. (435)`)**: when `v` renders `P_α = localMarkovMatrix`
bistochastic (`P_α *ᵥ 1 = 1`) and `v α j > 0`, evaluating `localWeights` at the $k$-th sample
$x^{(k)}$ recovers the $(j, k)$ entry of $P_\alpha$:
$w_\alpha^{(j)}(x_{[\alpha]}^{(k)}) = (P_\alpha)_{jk}$. -/
theorem localWeights_sample_eq {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) {v : Fin d → Fin M → ℝ} (α : Fin d)
    (hv : ∀ j, 0 < v α j)
    (hrow : localMarkovMatrix X Λ ε v α *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (j k : Fin M) :
    localWeights X Λ ε v α (X k) j = localMarkovMatrix X Λ ε v α j k := by
  have hvk : v α k ≠ 0 := (hv k).ne'
  have hsum : ∑ l : Fin M, v α l * localTransitionMatrix X Λ ε α l k * v α k = 1 := by
    have hk := congrFun hrow k
    simp only [Matrix.mulVec, dotProduct, mul_one, localMarkovMatrix_apply] at hk
    have hT := localTransitionMatrix_transpose X Λ ε α
    have hsymm : ∀ l : Fin M,
        v α l * localTransitionMatrix X Λ ε α l k * v α k =
          v α k * localTransitionMatrix X Λ ε α k l * v α l := by
      intro l
      have hTlk : localTransitionMatrix X Λ ε α l k = localTransitionMatrix X Λ ε α k l := by
        have h := congrFun (congrFun hT k) l
        simpa only [Matrix.transpose_apply] using h
      rw [hTlk]
      ring
    simp_rw [hsymm]
    exact hk
  simp only [localWeights_apply, localKernelVec_sample_eq]
  calc
    (v α j * localTransitionMatrix X Λ ε α j k) /
        (∑ l : Fin M, v α l * localTransitionMatrix X Λ ε α l k)
      = ((v α j * localTransitionMatrix X Λ ε α j k) * v α k) /
          ((∑ l : Fin M, v α l * localTransitionMatrix X Λ ε α l k) * v α k) := by
          rw [mul_div_mul_right _ _ hvk]
    _ = (v α j * localTransitionMatrix X Λ ε α j k * v α k) /
          (∑ l : Fin M, v α l * localTransitionMatrix X Λ ε α l k * v α k) := by
          rw [Finset.sum_mul]
    _ = localMarkovMatrix X Λ ε v α j k / 1 := by
          rw [localMarkovMatrix_apply, hsum]
    _ = localMarkovMatrix X Λ ε v α j k := div_one _

/-- Componentwise localized conditional expectation
$m_\alpha(x_{[\alpha]}; \epsilon) = \mathcal{X}_\alpha w_\alpha(x_{[\alpha]}) =
\sum_{j=1}^M w_\alpha^{(j)}(x_{[\alpha]}) x_\alpha^{(j)}$. -/
@[nolint defsWithUnderscore]
def localCondMean {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin M, localWeights X Λ ε v α x j * X j α

/-- Definitional formula for `localCondMean`. -/
theorem localCondMean_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    localCondMean X Λ ε v α x = ∑ j : Fin M, localWeights X Λ ε v α x j * X j α := by
  simp [localCondMean]

/-- `localCondMean X Λ ε v α x` depends on `x` only through `restrictCoord (Λ α) x`. -/
theorem localCondMean_depends_only_on_local {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : restrictCoord (Λ α) x = restrictCoord (Λ α) y) :
    localCondMean X Λ ε v α x = localCondMean X Λ ε v α y := by
  simp only [localCondMean_def, localWeights_depends_only_on_local X Λ ε v α hxy]

/-- Full localized conditional expectation vector $m_{\mathrm{loc}}(x; \epsilon) \in \mathbb{R}^d$
with components $(m_{\mathrm{loc}}(x; \epsilon))_\alpha = m_\alpha(x_{[\alpha]}; \epsilon)$. -/
@[nolint defsWithUnderscore]
def localDrift {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun α : Fin d ↦ localCondMean X Λ ε v α x

/-- Definitional formula for `localDrift`. -/
theorem localDrift_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localDrift X Λ ε v x = WithLp.toLp 2 fun α : Fin d ↦ localCondMean X Λ ε v α x := by
  simp [localDrift]

/-- Coordinate evaluation of `localDrift`. -/
@[simp]
theorem localDrift_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    localDrift X Λ ε v x α = localCondMean X Λ ε v α x := by
  simp [localDrift]

/-- **Coordinate locality of `localDrift`**: the $\alpha$-th component of $m_{\mathrm{loc}}(x;
\epsilon)$ depends on $x$ solely through its restriction $x_{[\alpha]}$ onto $\Lambda(\alpha)$. -/
theorem localDrift_depends_only_on_local {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : restrictCoord (Λ α) x = restrictCoord (Λ α) y) :
    localDrift X Λ ε v x α = localDrift X Λ ε v y α :=
  localCondMean_depends_only_on_local X Λ ε v α hxy

/-- Localized data-aware covariance matrix $S_\alpha(x_{[\alpha]}; \epsilon) \in
\mathbb{R}^{d_\alpha \times d_\alpha}$:
$S_\alpha = \mathcal{X}_{[\alpha]} D(w_\alpha) \mathcal{X}_{[\alpha]}^\top -
\mathcal{X}_{[\alpha]} w_\alpha w_\alpha^\top \mathcal{X}_{[\alpha]}^\top$. -/
@[nolint defsWithUnderscore]
def localCondCov {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Λ α) (Λ α) ℝ :=
  Matrix.of fun i k ↦
    (∑ j : Fin M, localWeights X Λ ε v α x j * X j i.1 * X j k.1) -
      (∑ j : Fin M, localWeights X Λ ε v α x j * X j i.1) *
        (∑ j : Fin M, localWeights X Λ ε v α x j * X j k.1)

/-- Definitional formula for `localCondCov`. -/
theorem localCondCov_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    localCondCov X Λ ε v α x = Matrix.of fun i k ↦
      (∑ j : Fin M, localWeights X Λ ε v α x j * X j i.1 * X j k.1) -
        (∑ j : Fin M, localWeights X Λ ε v α x j * X j i.1) *
          (∑ j : Fin M, localWeights X Λ ε v α x j * X j k.1) := by
  simp [localCondCov]

/-- Entry formula for `localCondCov`. -/
@[simp]
theorem localCondCov_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (i k : Λ α) :
    localCondCov X Λ ε v α x i k =
      (∑ j : Fin M, localWeights X Λ ε v α x j * X j i.1 * X j k.1) -
        (∑ j : Fin M, localWeights X Λ ε v α x j * X j i.1) *
          (∑ j : Fin M, localWeights X Λ ε v α x j * X j k.1) := by
  simp [localCondCov]

/-- `localCondCov X Λ ε v α x` is symmetric (`S_αᵀ = S_α`). -/
theorem localCondCov_transpose {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (localCondCov X Λ ε v α x)ᵀ = localCondCov X Λ ε v α x := by
  ext i k
  simp only [Matrix.transpose_apply, localCondCov_apply]
  have hsum : ∑ j : Fin M, localWeights X Λ ε v α x j * X j k.1 * X j i.1 =
      ∑ j : Fin M, localWeights X Λ ε v α x j * X j i.1 * X j k.1 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- Quadratic form identity for `localCondCov`: for any probability weights summing to `1`,
`zᵀ S_α z` equals the weighted variance `∑ j, w_j (zᵀ x_{[α]}^{(j)} - zᵀ μ_α)^2`. -/
theorem localCondCov_quadratic_eq {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j)
    (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) (z : Λ α → ℝ) :
    star z ⬝ᵥ (localCondCov X Λ ε v α x *ᵥ z) =
      ∑ j : Fin M, localWeights X Λ ε v α x j *
        ((∑ i : Λ α, z i * X j i.1) -
          (∑ i : Λ α, z i * (∑ l : Fin M, localWeights X Λ ε v α x l * X l i.1))) ^ 2 := by
  set w : Fin M → ℝ := localWeights X Λ ε v α x
  set μ : Λ α → ℝ := fun i ↦ ∑ l : Fin M, w l * X l i.1
  set u : Fin M → ℝ := fun j ↦ ∑ i : Λ α, z i * X j i.1
  set ubar : ℝ := ∑ i : Λ α, z i * μ i
  have hw_sum : ∑ j : Fin M, w j = 1 := sum_localWeights X Λ ε hv α x
  have hu_mean : ∑ j : Fin M, w j * u j = ubar := by
    simp only [u, ubar, μ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : ∑ j : Fin M, w j * (u j - ubar) ^ 2 = (∑ j : Fin M, w j * u j ^ 2) - ubar ^ 2 := by
    have hterm : ∀ j : Fin M,
        w j * (u j - ubar) ^ 2 = w j * u j ^ 2 - 2 * ubar * (w j * u j) + ubar ^ 2 * w j :=
      fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_mean,
      hw_sum]
    ring
  have hquad1 : ∑ j : Fin M, w j * u j ^ 2 =
      ∑ i : Λ α, ∑ k : Λ α, z i * z k * (∑ j : Fin M, w j * X j i.1 * X j k.1) := by
    have hsq : ∀ j : Fin M,
        w j * u j ^ 2 = ∑ i : Λ α, ∑ k : Λ α, z i * z k * (w j * X j i.1 * X j k.1) := by
      intro j
      simp only [u, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  have hquad2 : ubar ^ 2 = ∑ i : Λ α, ∑ k : Λ α, z i * z k * (μ i * μ k) := by
    simp only [ubar, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hlhs : star z ⬝ᵥ (localCondCov X Λ ε v α x *ᵥ z) =
      ∑ i : Λ α, ∑ k : Λ α,
        z i * z k * ((∑ j : Fin M, w j * X j i.1 * X j k.1) - μ i * μ k) := by
    simp only [dotProduct, Matrix.mulVec, localCondCov_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w, μ]
    ring
  rw [hrhs, hquad1, hquad2, hlhs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Positive semidefiniteness of `localCondCov`**: for `M ≥ 1`
and strictly positive Sinkhorn weights `v`, `localCondCov X Λ ε v α x` is positive semidefinite. -/
theorem localCondCov_posSemidef {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j)
    (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (localCondCov X Λ ε v α x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · exact localCondCov_transpose X Λ ε v α x
  · rw [localCondCov_quadratic_eq X Λ ε hv α x z]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (localWeights_nonneg X Λ ε (fun a b ↦ (hv a b).le) α x j) (sq_nonneg _)

/-! ### Conditional Independence and Detailed Balance Identity -/

/-- Reweighted transition density $\rho_\alpha(x'_{[\alpha]} \mid x_{[\alpha]}) :=
\frac{p_\alpha(x_{[\alpha]} \mid x'_{[\alpha]})}{\pi_\alpha(x_{[\alpha]})}$ with respect to
the marginal density $\pi_\alpha$. -/
@[nolint defsWithUnderscore]
def localReweightedDensity {d : ℕ} {Λ : LocalizationFamily d} {α : Fin d}
    (pLoc : EuclideanSpace ℝ (Λ α) → EuclideanSpace ℝ (Λ α) → ℝ)
    (πLoc : EuclideanSpace ℝ (Λ α) → ℝ)
    (x' x : EuclideanSpace ℝ (Λ α)) : ℝ :=
  pLoc x x' / πLoc x

/-- Definitional formula for `localReweightedDensity`. -/
theorem localReweightedDensity_def {d : ℕ} {Λ : LocalizationFamily d} {α : Fin d}
    (pLoc : EuclideanSpace ℝ (Λ α) → EuclideanSpace ℝ (Λ α) → ℝ)
    (πLoc : EuclideanSpace ℝ (Λ α) → ℝ)
    (x' x : EuclideanSpace ℝ (Λ α)) :
    localReweightedDensity pLoc πLoc x' x = pLoc x x' / πLoc x := by
  simp [localReweightedDensity]

/-- Application formula for `localReweightedDensity`. -/
@[simp]
theorem localReweightedDensity_apply {d : ℕ} {Λ : LocalizationFamily d} {α : Fin d}
    (pLoc : EuclideanSpace ℝ (Λ α) → EuclideanSpace ℝ (Λ α) → ℝ)
    (πLoc : EuclideanSpace ℝ (Λ α) → ℝ)
    (x' x : EuclideanSpace ℝ (Λ α)) :
    localReweightedDensity pLoc πLoc x' x = pLoc x x' / πLoc x := by
  simp [localReweightedDensity]

/-- **Detailed balance reweighting identity**: under detailed
balance $p_\alpha(x'_{[\alpha]} \mid x_{[\alpha]}) \pi_\alpha(x_{[\alpha]}) =
p_\alpha(x_{[\alpha]} \mid x'_{[\alpha]}) \pi_\alpha(x'_{[\alpha]})$ and $\pi_\alpha(x) \ne 0$,
the conditional expectation of any local coordinate $x'_i$ against $p_\alpha(\cdot \mid x)$
equals the $\pi_\alpha$-weighted integral against $\rho_\alpha(\cdot \mid x) :=
p_\alpha(x \mid \cdot) / \pi_\alpha(x)$. -/
theorem condMean_eq_reweighted_marginal {d : ℕ} {Λ : LocalizationFamily d} {α : Fin d}
    [MeasurableSpace (EuclideanSpace ℝ (Λ α))]
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Λ α)))
    (pLoc : EuclideanSpace ℝ (Λ α) → EuclideanSpace ℝ (Λ α) → ℝ)
    (πLoc : EuclideanSpace ℝ (Λ α) → ℝ)
    (x : EuclideanSpace ℝ (Λ α)) (i : Λ α)
    (hπ : πLoc x ≠ 0)
    (hdb : ∀ x', pLoc x' x * πLoc x = pLoc x x' * πLoc x') :
    ∫ x', x' i * pLoc x' x ∂μ =
      ∫ x', x' i * localReweightedDensity pLoc πLoc x' x * πLoc x' ∂μ := by
  congr 1
  ext x'
  simp only [localReweightedDensity_apply]
  calc
    x' i * pLoc x' x = x' i * ((pLoc x' x * πLoc x) / πLoc x) := by
        rw [mul_div_cancel_right₀ _ hπ]
    _ = x' i * ((pLoc x x' * πLoc x') / πLoc x) := by
        rw [hdb x']
    _ = x' i * (pLoc x x' / πLoc x) * πLoc x' := by
        ring

/-- **Normalization identity for `localReweightedDensity`**: under
detailed balance and $\pi_\alpha(x) \ne 0$, integrating $\rho_\alpha(x' \mid x)\,\pi_\alpha(x')$
matches integrating the transition kernel $p_\alpha(x' \mid x)$. -/
theorem integral_reweighted_marginal_eq {d : ℕ} {Λ : LocalizationFamily d} {α : Fin d}
    [MeasurableSpace (EuclideanSpace ℝ (Λ α))]
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Λ α)))
    (pLoc : EuclideanSpace ℝ (Λ α) → EuclideanSpace ℝ (Λ α) → ℝ)
    (πLoc : EuclideanSpace ℝ (Λ α) → ℝ)
    (x : EuclideanSpace ℝ (Λ α))
    (hπ : πLoc x ≠ 0)
    (hdb : ∀ x', pLoc x' x * πLoc x = pLoc x x' * πLoc x') :
    ∫ x', localReweightedDensity pLoc πLoc x' x * πLoc x' ∂μ =
      ∫ x', pLoc x' x ∂μ := by
  congr 1
  ext x'
  simp only [localReweightedDensity_apply]
  calc
    pLoc x x' / πLoc x * πLoc x' = (pLoc x x' * πLoc x') / πLoc x := by ring
    _ = (pLoc x' x * πLoc x) / πLoc x := by rw [hdb x']
    _ = pLoc x' x := mul_div_cancel_right₀ _ hπ

/-! ### Algorithm 1 Split-Step Sampler and Section 3.4 Localized KDE Denoiser -/

/-- One split-step update of Algorithm 1:
first perturb $x \mapsto x + \sqrt{2\epsilon}\,\xi$ (noising step), then project componentwise via
$m_{\mathrm{loc}}(\cdot; \epsilon)$ (projection step). -/
@[nolint defsWithUnderscore]
def lsbsSplitStep {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  localDrift X Λ ε v (x + Real.sqrt (2 * ε) • ξ)

/-- Definitional formula for `lsbsSplitStep`. -/
theorem lsbsSplitStep_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    lsbsSplitStep X Λ ε v x ξ = localDrift X Λ ε v (x + Real.sqrt (2 * ε) • ξ) := by
  simp [lsbsSplitStep]

/-- Coordinate evaluation of `lsbsSplitStep`. -/
@[simp]
theorem lsbsSplitStep_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    lsbsSplitStep X Λ ε v x ξ α = localCondMean X Λ ε v α (x + Real.sqrt (2 * ε) • ξ) := by
  simp [lsbsSplitStep]

/-- The $\alpha$-th coordinate of `lsbsSplitStep X Λ ε v x ξ` depends on `(x, ξ)` only through
the restricted vectors `(restrictCoord (Λ α) x, restrictCoord (Λ α) ξ)`. -/
theorem lsbsSplitStep_coord_depends_only_on_local {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ)
    (v : Fin d → Fin M → ℝ) (α : Fin d) {x y ξ η : EuclideanSpace ℝ (Fin d)}
    (hxy : restrictCoord (Λ α) x = restrictCoord (Λ α) y)
    (hξη : restrictCoord (Λ α) ξ = restrictCoord (Λ α) η) :
    lsbsSplitStep X Λ ε v x ξ α = lsbsSplitStep X Λ ε v y η α := by
  simp only [lsbsSplitStep_def]
  apply localDrift_depends_only_on_local
  simp only [restrictCoord_add, restrictCoord_smul, hxy, hξη]

/-- Multi-step Markov chain trajectory $X(0), X(1), \dots, X(n_c)$ generated by iterating
`lsbsSplitStep` along noise sequence $\xi : \mathbb{N} \to \mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def lsbsChain {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 => lsbsSplitStep X Λ ε v (lsbsChain X Λ ε v x₀ ξ n) (ξ n)

/-- Initial state of `lsbsChain`. -/
@[simp]
theorem lsbsChain_zero {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    lsbsChain X Λ ε v x₀ ξ 0 = x₀ := by
  simp [lsbsChain]

/-- Step recurrence of `lsbsChain`. -/
@[simp]
theorem lsbsChain_succ {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    lsbsChain X Λ ε v x₀ ξ (n + 1) =
      lsbsSplitStep X Λ ε v (lsbsChain X Λ ε v x₀ ξ n) (ξ n) := by
  simp [lsbsChain]

/-- Constant-diffusion localized Euler-Maruyama propagator:
$X(n+1) = m_{\mathrm{loc}}(X(n); \epsilon) + \sqrt{2\epsilon}\,\Xi(n)$. -/
@[nolint defsWithUnderscore]
def lsbsEMStep {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  localDrift X Λ ε v x + Real.sqrt (2 * ε) • ξ

/-- Definitional formula for `lsbsEMStep`. -/
theorem lsbsEMStep_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    lsbsEMStep X Λ ε v x ξ = localDrift X Λ ε v x + Real.sqrt (2 * ε) • ξ := by
  simp [lsbsEMStep]

/-- Coordinate evaluation of `lsbsEMStep`. -/
@[simp]
theorem lsbsEMStep_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    lsbsEMStep X Λ ε v x ξ α = localCondMean X Λ ε v α x + Real.sqrt (2 * ε) * ξ α := by
  simp [lsbsEMStep]

/-- Localized kernel density estimation (KDE) weights $\tilde{w}_\alpha^{(j)}(x_{[\alpha]})$
with bandwidth $\epsilon$. -/
@[nolint defsWithUnderscore]
def localKDEWeights {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    Fin M → ℝ :=
  fun j ↦
    Real.exp (-(1 / (2 * ε)) * ‖restrictCoord (Λ α) x - restrictCoord (Λ α) (X j)‖ ^ 2) /
      (∑ l : Fin M,
        Real.exp (-(1 / (2 * ε)) * ‖restrictCoord (Λ α) x - restrictCoord (Λ α) (X l)‖ ^ 2))

/-- Entry formula for `localKDEWeights`. -/
@[simp]
theorem localKDEWeights_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    localKDEWeights X Λ ε α x j =
      Real.exp (-(1 / (2 * ε)) * ‖restrictCoord (Λ α) x - restrictCoord (Λ α) (X j)‖ ^ 2) /
        (∑ l : Fin M,
          Real.exp (-(1 / (2 * ε)) *
            ‖restrictCoord (Λ α) x - restrictCoord (Λ α) (X l)‖ ^ 2)) := by
  simp only [localKDEWeights]

/-- Definitional formula for `localKDEWeights`. -/
theorem localKDEWeights_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    localKDEWeights X Λ ε α x = fun j ↦
      Real.exp (-(1 / (2 * ε)) * ‖restrictCoord (Λ α) x - restrictCoord (Λ α) (X j)‖ ^ 2) /
        (∑ l : Fin M,
          Real.exp (-(1 / (2 * ε)) *
            ‖restrictCoord (Λ α) x - restrictCoord (Λ α) (X l)‖ ^ 2)) := by
  ext j
  simp only [localKDEWeights_apply]

/-- For `M ≥ 1`, every localized KDE weight is strictly positive. -/
theorem localKDEWeights_pos {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    0 < localKDEWeights X Λ ε α x j := by
  rw [localKDEWeights_apply]
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Every localized KDE weight is nonnegative. -/
theorem localKDEWeights_nonneg {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    0 ≤ localKDEWeights X Λ ε α x j := by
  rw [localKDEWeights_apply]
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- For `M ≥ 1`, the localized KDE weights sum to `1`. -/
theorem sum_localKDEWeights {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin M, localKDEWeights X Λ ε α x j = 1 := by
  simp only [localKDEWeights_apply, ← Finset.sum_div]
  exact div_self
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- `localKDEWeights X Λ ε α x` depends on `x` only through `restrictCoord (Λ α) x`. -/
theorem localKDEWeights_depends_only_on_local {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : restrictCoord (Λ α) x = restrictCoord (Λ α) y) :
    localKDEWeights X Λ ε α x = localKDEWeights X Λ ε α y := by
  ext j
  simp only [localKDEWeights_apply, hxy]

/-- Localized KDE denoiser $D_{\mathrm{loc}}(x; \epsilon) \in \mathbb{R}^d$ with components
$D_\alpha(x; \epsilon) = \mathcal{X}_\alpha \tilde{w}_\alpha(x_{[\alpha]})$. -/
@[nolint defsWithUnderscore]
def localKDEDenoiser {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun α : Fin d ↦ ∑ j : Fin M, localKDEWeights X Λ ε α x j * X j α

/-- Definitional formula for `localKDEDenoiser`. -/
theorem localKDEDenoiser_def {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localKDEDenoiser X Λ ε x =
      WithLp.toLp 2 fun α : Fin d ↦ ∑ j : Fin M, localKDEWeights X Λ ε α x j * X j α := by
  simp [localKDEDenoiser]

/-- Coordinate evaluation of `localKDEDenoiser`. -/
@[simp]
theorem localKDEDenoiser_apply {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    localKDEDenoiser X Λ ε x α = ∑ j : Fin M, localKDEWeights X Λ ε α x j * X j α := by
  simp [localKDEDenoiser]

/-- **Coordinate locality of `localKDEDenoiser`**: the $\alpha$-th component of the localized KDE
denoiser depends on $x$ solely through its restriction $x_{[\alpha]}$ onto $\Lambda(\alpha)$. -/
theorem localKDEDenoiser_depends_only_on_local {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : restrictCoord (Λ α) x = restrictCoord (Λ α) y) :
    localKDEDenoiser X Λ ε x α = localKDEDenoiser X Λ ε y α := by
  simp only [localKDEDenoiser_apply, localKDEWeights_depends_only_on_local X Λ ε α hxy]

/-- The localized KDE weights at bandwidth `ε` coincide with the unscaled localized kernel weights
(`v = 1`) at half-bandwidth `ε / 2`. -/
theorem localKDEWeights_eq_localWeights_uniform {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    localKDEWeights X Λ ε α x = localWeights X Λ (ε / 2) (fun _ _ ↦ 1) α x := by
  ext j
  have hexp : ∀ l : Fin M,
      Real.exp (-(1 / (2 * ε)) * ‖restrictCoord (Λ α) x - restrictCoord (Λ α) (X l)‖ ^ 2) =
        1 * localKernelVec X Λ (ε / 2) α x l := by
    intro l
    simp only [localKernelVec_apply, one_mul, norm_sub_rev]
    congr 1
    ring
  simp only [localKDEWeights_apply, localWeights_apply, hexp]

/-- The localized KDE denoiser at bandwidth `ε` coincides with the unscaled localized drift
(`v = 1`) at half-bandwidth `ε / 2`. -/
theorem localKDEDenoiser_eq_localDrift_uniform {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localKDEDenoiser X Λ ε x = localDrift X Λ (ε / 2) (fun _ _ ↦ 1) x := by
  ext α
  simp only [localKDEDenoiser_apply, localDrift_apply, localCondMean_def,
    localKDEWeights_eq_localWeights_uniform]

end

end

end Papers.arxiv_2409_07968
