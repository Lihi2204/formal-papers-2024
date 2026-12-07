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

public import Papers.arxiv_2409_07968.SchrodingerBridge
public import Papers.arxiv_2409_07968.LocalizedSampler
public import PaperLib.Probability.Coupling.DriftDoeblinErgodicity
public import TauCeti.Probability.Distributions.Gaussian.Density
import PaperLib.Statistics.Bayesian.NormalInverseGamma
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability and Geometric Ergodicity of the Localized Sampler

Formalizes Section 3.3 of Gottwald and Reich (`arXiv:2409.07968v3`):
1. **Confinement in $\mathcal{C}_M$**: for every
   $\epsilon > 0$ and every $x \in \mathbb{R}^d$, the localized conditional mean vector
   $m_{\mathrm{loc}}(x; \epsilon)$ belongs to the coordinatewise sample hyperrectangle
   $\mathcal{C}_M = \{y \in \mathbb{R}^d : |y_\alpha| \le |\mathcal{X}_\alpha|_\infty\}$.
2. **Non-containment in the sample linear span (`Remark 5`, `line 706`)**: whereas the
   unlocalized conditional mean $m(x; \epsilon)$ always lies in
   $\mathrm{span}\{x^{(1)}, \dots, x^{(M)}\}$, we construct an explicit instance with
   $M = 2 < d = 3$ where $m_{\mathrm{loc}}(x; \epsilon)$ escapes the linear span of the training
   samples.
3. **Unique invariant measure and geometric ergodicity**: when the
   data-generating distribution has compact support, the localized Euler--Maruyama Markov chain
   $X(n+1) = m_{\mathrm{loc}}(X(n); \epsilon) + \sqrt{2\epsilon}\,\Xi(n)$ satisfies a quadratic
   Lyapunov drift condition
   $V(x) = \|x\|^2$ (`eq. (697)`) and small-set Doeblin minorization on closed balls
   $\mathcal{B}_R$ (`eq. (701)`), yielding a unique invariant probability measure and geometric
   convergence in total variation (`ProbabilityTheory.exists_unique_invariant_of_drift_smallSet`).

## Main declarations

* `Papers.arxiv_2409_07968.sampleBox`: coordinatewise bounding hyperrectangle $\mathcal{C}_M$.
* `Papers.arxiv_2409_07968.localDrift_mem_sampleBox`: **Lemma 1**, confinement of
  $m_{\mathrm{loc}}(x; \epsilon)$ inside $\mathcal{C}_M$ for all $\epsilon > 0$ and $x$.
* `Papers.arxiv_2409_07968.exists_norm_localDrift_le_of_isCompact`: sample-size-independent
  uniform Euclidean bound $\|m_{\mathrm{loc}}(x; \epsilon)\| \le R_0$ under compact support.
* `Papers.arxiv_2409_07968.sbCondMean_mem_span`, `exists_localDrift_notMem_span`: span
  containment for $m(x;\epsilon)$ versus span escape for $m_{\mathrm{loc}}(x;\epsilon)$ when
  $M < d$.
* `Papers.arxiv_2409_07968.localEMKernel`: Markov transition kernel of the localized
  Euler--Maruyama dynamics.
* `Papers.arxiv_2409_07968.lintegral_norm_sq_localEMKernel_le`,
  `lyapunov_contraction_outside_ball`: quadratic Lyapunov drift bounds (`eq. (697)`).
* `Papers.arxiv_2409_07968.isSmallSetDoeblinMinorized_localEMKernel`: small-set Doeblin
  minorization on closed balls $\mathcal{B}_R$ (`eq. (701)`).
* `Papers.arxiv_2409_07968.exists_unique_invariant_and_geometric_ergodic_localEMKernel`:
  **Lemma 2**, existence and uniqueness of the invariant probability measure and geometric
  ergodicity in total variation.

## Source correspondence

* Lemma 1, Remark 5 (`line 706`), and Lemma 2 in `main.tex`
  (lines `656`--`708`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_07968

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

public section

/-- Coordinatewise supremum $|\mathcal{X}_\alpha|_\infty = \max_{1 \le j \le M} |x_\alpha^{(j)}|$
of the $\alpha$-th entry across the $M$ training samples. -/
@[nolint defsWithUnderscore]
def sampleCoordBound {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (α : Fin d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦ |X j α|

/-- Nonnegativity of `sampleCoordBound`. -/
theorem sampleCoordBound_nonneg {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (α : Fin d) :
    0 ≤ sampleCoordBound X α :=
  le_trans (abs_nonneg (X 0 α))
    (Finset.le_sup' (fun j : Fin M ↦ |X j α|) (Finset.mem_univ (0 : Fin M)))

/-- Individual sample coordinates are bounded by `sampleCoordBound`. -/
theorem abs_sample_le_sampleCoordBound {d M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (j : Fin M) (α : Fin d) :
    |X j α| ≤ sampleCoordBound X α :=
  Finset.le_sup' (fun k : Fin M ↦ |X k α|) (Finset.mem_univ j)

/-- Sample bounding hyperrectangle
$\mathcal{C}_M = \{x \in \mathbb{R}^d : \forall \alpha,\ |x_\alpha| \le
|\mathcal{X}_\alpha|_\infty\}$. -/
@[nolint defsWithUnderscore]
def sampleBox {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ α : Fin d, |x α| ≤ sampleCoordBound X α}

/-- Membership characterization for `sampleBox`. -/
@[simp, grind =]
theorem mem_sampleBox_iff {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ sampleBox X ↔ ∀ α : Fin d, |x α| ≤ sampleCoordBound X α := Iff.rfl

/-- Every training sample `X j` lies in `sampleBox X`. -/
theorem sample_mem_sampleBox {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d))
    (j : Fin M) :
    X j ∈ sampleBox X :=
  fun α ↦ abs_sample_le_sampleCoordBound X j α

/-- `sampleBox X` is convex. -/
theorem convex_sampleBox {d M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (sampleBox X) := by
  intro x hx y hy a b ha hb hab α
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    |a * x α + b * y α| ≤ |a * x α| + |b * y α| := abs_add_le _ _
    _ = a * |x α| + b * |y α| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * sampleCoordBound X α + b * sampleCoordBound X α := by
        gcongr
        · exact hx α
        · exact hy α
    _ = (a + b) * sampleCoordBound X α := by ring
    _ = sampleCoordBound X α := by rw [hab, one_mul]

/-- Any point `x ∈ sampleBox X` has Euclidean norm bounded by
`√(∑ α, sampleCoordBound X α ^ 2)`. -/
theorem norm_le_of_mem_sampleBox {d M : ℕ} [NeZero M]
    {X : Fin M → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ sampleBox X) :
    ‖x‖ ≤ Real.sqrt (∑ α : Fin d, sampleCoordBound X α ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (sampleCoordBound_nonneg X α)]
    exact hx α)

/-- **Lemma 1**: for every bandwidth $\epsilon > 0$,
every positive local weight family `v`, and every state $x \in \mathbb{R}^d$, the localized
conditional mean vector $m_{\mathrm{loc}}(x; \epsilon)$ belongs to $\mathcal{C}_M$. -/
theorem localDrift_mem_sampleBox {d M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ)
    {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j) (x : EuclideanSpace ℝ (Fin d)) :
    localDrift X Λ ε v x ∈ sampleBox X := by
  intro α
  rw [localDrift_apply, localCondMean_def]
  calc
    |∑ j : Fin M, localWeights X Λ ε v α x j * X j α|
      ≤ ∑ j : Fin M, |localWeights X Λ ε v α x j * X j α| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin M, localWeights X Λ ε v α x j * |X j α| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_pos (localWeights_pos X Λ ε hv α x j)]
    _ ≤ ∑ j : Fin M, localWeights X Λ ε v α x j * sampleCoordBound X α := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (abs_sample_le_sampleCoordBound X j α)
          (localWeights_nonneg X Λ ε (fun a k ↦ (hv a k).le) α x j)
    _ = (∑ j : Fin M, localWeights X Λ ε v α x j) * sampleCoordBound X α := by
        rw [← Finset.sum_mul]
    _ = sampleCoordBound X α := by
        rw [sum_localWeights X Λ ε hv α x, one_mul]

/-- Every split-step update `lsbsSplitStep X Λ ε v x ξ` lies in
$\mathcal{C}_M$ (`line 652`). -/
theorem lsbsSplitStep_mem_sampleBox {d M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ)
    {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j) (x ξ : EuclideanSpace ℝ (Fin d)) :
    lsbsSplitStep X Λ ε v x ξ ∈ sampleBox X := by
  rw [lsbsSplitStep_def]
  exact localDrift_mem_sampleBox X Λ ε hv _

/-- Every positive-step iterate `lsbsChain X Λ ε v x₀ ξ (n + 1)` of Algorithm 1
remains inside $\mathcal{C}_M$. -/
theorem lsbsChain_succ_mem_sampleBox {d M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ)
    {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    lsbsChain X Λ ε v x₀ ξ (n + 1) ∈ sampleBox X := by
  rw [lsbsChain_succ]
  exact lsbsSplitStep_mem_sampleBox X Λ ε hv _ _

/-- The localized Gaussian kernel denoiser `localKDEDenoiser X Λ ε x` also lies in
$\mathcal{C}_M$. -/
theorem localKDEDenoiser_mem_sampleBox {d M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localKDEDenoiser X Λ ε x ∈ sampleBox X := by
  rw [localKDEDenoiser_eq_localDrift_uniform]
  exact localDrift_mem_sampleBox X Λ (ε / 2) (fun _ _ ↦ zero_lt_one) x

/-- **Sample-size-independent uniform norm bound (`line 695`)**: if the data-generating
distribution has compact support $K \subseteq \mathbb{R}^d$, then there exists a radius $R_0 \ge 0$
depending only on $K$ and $d$ (independent of $M$, the samples $X$, $\Lambda$, $\epsilon$, and $v$)
such that $\|m_{\mathrm{loc}}(x; \epsilon)\| \le R_0$ for every $x \in \mathbb{R}^d$. -/
theorem exists_norm_localDrift_le_of_isCompact {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ {M : ℕ} [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin d)),
      (∀ j, X j ∈ K) → ∀ (Λ : LocalizationFamily d) (ε : ℝ) {v : Fin d → Fin M → ℝ},
        (∀ α j, 0 < v α j) → ∀ x : EuclideanSpace ℝ (Fin d),
          ‖localDrift X Λ ε v x‖ ≤ R₀ := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨Real.sqrt d * max B 0, by positivity, ?_⟩
  intro M _ X hXK Λ ε v hv x
  have hcoord : ∀ α : Fin d, sampleCoordBound X α ≤ max B 0 := by
    intro α
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hjB : ‖X j‖ ≤ B := by
      have hmem := hB (hXK j)
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    calc
      |X j α| ≤ ‖X j‖ := PiLp.norm_apply_le (X j) α
      _ ≤ B := hjB
      _ ≤ max B 0 := le_max_left B 0
  calc
    ‖localDrift X Λ ε v x‖
      ≤ Real.sqrt (∑ α : Fin d, sampleCoordBound X α ^ 2) :=
        norm_le_of_mem_sampleBox (localDrift_mem_sampleBox X Λ ε hv x)
    _ ≤ Real.sqrt (∑ _α : Fin d, (max B 0) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ ↦ ?_)
        gcongr
        · exact sampleCoordBound_nonneg X α
        · exact hcoord α
    _ = Real.sqrt (d * (max B 0) ^ 2) := by simp
    _ = Real.sqrt d * max B 0 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (le_max_right B 0)]

/-- **Remark 5 (`line 706`, unlocalized span containment)**: the unlocalized conditional mean
$m(x; \epsilon)$ always belongs to the linear span of the training samples
$\{x^{(1)}, \dots, x^{(M)}\}$. -/
theorem sbCondMean_mem_span {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbCondMean X ε v x ∈ Submodule.span ℝ (Set.range X) := by
  rw [sbCondMean_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Remark 5 (`line 706`, localized span escape)**: when $M < d$ (explicitly $M = 2 < d = 3$),
the localized conditional mean $m_{\mathrm{loc}}(x; \epsilon)$ with exact Sinkhorn bistochastic
weights $v$ is not confined to the linear subspace spanned by the training samples. -/
theorem exists_localDrift_notMem_span :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 3)) (Λ : LocalizationFamily 3)
      (v : Fin 3 → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      (∀ α j, 0 < v α j) ∧
      (∀ α, Matrix.IsSymmetricDiagonalScaling
        (localMarkovMatrix X Λ 1 v α) (localTransitionMatrix X Λ 1 α) (v α)) ∧
      (∀ α, localMarkovMatrix X Λ 1 v α *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) ∧
      localDrift X Λ 1 v x ∉ Submodule.span ℝ (Set.range X) := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
  let X : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![x₀, x₁]
  let Λ : LocalizationFamily 3 := fun α ↦ {α}
  let s : Fin 3 → ℝ := fun α ↦ 1 + localTransitionMatrix X Λ 1 α 0 1
  have hs_pos : ∀ α, 0 < s α := fun α ↦ by
    have hT := localTransitionMatrix_pos X Λ 1 α 0 1
    dsimp [s]
    linarith
  let v : Fin 3 → Fin 2 → ℝ := fun α _ ↦ (Real.sqrt (s α))⁻¹
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  have hv_pos : ∀ α j, 0 < v α j := fun α _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hs_pos α))
  have hv_sym : ∀ α, Matrix.IsSymmetricDiagonalScaling
      (localMarkovMatrix X Λ 1 v α) (localTransitionMatrix X Λ 1 α) (v α) :=
    fun α ↦ localMarkovMatrix_isSymmetricDiagonalScaling X Λ 1 v α
  have hv_bistoch : ∀ α, localMarkovMatrix X Λ 1 v α *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    intro α
    ext i
    simp only [Matrix.mulVec, dotProduct, localMarkovMatrix_apply, mul_one, Fin.sum_univ_two]
    have hsq : (Real.sqrt (s α))⁻¹ * (Real.sqrt (s α))⁻¹ = (s α)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (hs_pos α).le]
    have hdiag0 : localTransitionMatrix X Λ 1 α 0 0 = 1 :=
      localTransitionMatrix_diag X Λ 1 α 0
    have hdiag1 : localTransitionMatrix X Λ 1 α 1 1 = 1 :=
      localTransitionMatrix_diag X Λ 1 α 1
    have hsym10 : localTransitionMatrix X Λ 1 α 1 0 = localTransitionMatrix X Λ 1 α 0 1 := by
      have ht := congr_fun (congr_fun (localTransitionMatrix_transpose X Λ 1 α) 1) 0
      simpa using ht.symm
    fin_cases i
    · calc
        v α 0 * localTransitionMatrix X Λ 1 α 0 0 * v α 0 +
            v α 0 * localTransitionMatrix X Λ 1 α 0 1 * v α 1
          = ((Real.sqrt (s α))⁻¹ * (Real.sqrt (s α))⁻¹) *
              (1 + localTransitionMatrix X Λ 1 α 0 1) := by
              dsimp [v]; rw [hdiag0]; ring
        _ = (s α)⁻¹ * s α := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ (hs_pos α).ne'
    · calc
        v α 1 * localTransitionMatrix X Λ 1 α 1 0 * v α 0 +
            v α 1 * localTransitionMatrix X Λ 1 α 1 1 * v α 1
          = ((Real.sqrt (s α))⁻¹ * (Real.sqrt (s α))⁻¹) *
              (1 + localTransitionMatrix X Λ 1 α 0 1) := by
              dsimp [v]; rw [hsym10, hdiag1]; ring
        _ = (s α)⁻¹ * s α := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ (hs_pos α).ne'
  refine ⟨X, Λ, v, x, hv_pos, hv_sym, hv_bistoch, ?_⟩
  intro hmem
  have hspan_eq : ∀ y ∈ Submodule.span ℝ (Set.range X), y 1 = y 2 := by
    intro y hy
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun a u _ hu ↦ by simp [hu]) hy
    rcases hz with ⟨j, rfl⟩
    fin_cases j <;> simp [X, x₀, x₁]
  have heq12 := hspan_eq _ hmem
  have hw_const : ∀ α j, localWeights X Λ 1 v α x j = localWeights X Λ 1 (fun _ _ ↦ 1) α x j := by
    intro α j
    have hc_ne : (Real.sqrt (s α))⁻¹ ≠ 0 := (hv_pos α 0).ne'
    simp only [localWeights_apply, v, ← Finset.mul_sum, one_mul]
    rw [mul_div_mul_left _ _ hc_ne]
  have hd1 : ‖restrictCoord (Λ 1) (X 0) - restrictCoord (Λ 1) x‖ ^ 2 = 0 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Λ, X, x₀, x]
  have hd1' : ‖restrictCoord (Λ 1) (X 1) - restrictCoord (Λ 1) x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Λ, X, x₁, x]
  have hd2 : ‖restrictCoord (Λ 2) (X 0) - restrictCoord (Λ 2) x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Λ, X, x₀, x]
  have hd2' : ‖restrictCoord (Λ 2) (X 1) - restrictCoord (Λ 2) x‖ ^ 2 = 0 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Λ, X, x₁, x]
  have hw1 : localWeights X Λ 1 v 1 x 1 =
      Real.exp (-(1 / 4 : ℝ)) / (1 + Real.exp (-(1 / 4 : ℝ))) := by
    rw [hw_const]
    simp only [localWeights_apply, Fin.sum_univ_two, localKernelVec_apply, hd1, hd1', one_mul]
    norm_num
  have hw2 : localWeights X Λ 1 v 2 x 1 =
      1 / (Real.exp (-(1 / 4 : ℝ)) + 1) := by
    rw [hw_const]
    simp only [localWeights_apply, Fin.sum_univ_two, localKernelVec_apply, hd2, hd2', one_mul]
    norm_num
  have hm1 : localDrift X Λ 1 v x 1 = localWeights X Λ 1 v 1 x 1 := by
    rw [localDrift_apply, localCondMean_def, Fin.sum_univ_two]
    simp [X, x₀, x₁]
  have hm2 : localDrift X Λ 1 v x 2 = localWeights X Λ 1 v 2 x 1 := by
    rw [localDrift_apply, localCondMean_def, Fin.sum_univ_two]
    simp [X, x₀, x₁]
  rw [hm1, hm2, hw1, hw2, add_comm (1 : ℝ)] at heq12
  have hpos_den : 0 < Real.exp (-(1 / 4 : ℝ)) + 1 := by positivity
  have hexp_eq : Real.exp (-(1 / 4 : ℝ)) = 1 :=
    (div_left_inj₀ hpos_den.ne').mp heq12
  have hexp_lt : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private lemma measurable_restrictCoord {d : ℕ} (S : Finset (Fin d)) :
    Measurable (restrictCoord S) := by
  have htoLp : Measurable (WithLp.toLp (p := 2) : (S → ℝ) → EuclideanSpace ℝ S) :=
    (PiLp.continuous_toLp 2 _).measurable
  have heval : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ fun i : S ↦ x i.1) :=
    Measurable.of_eval fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i.1).measurable
  have heq : restrictCoord S =
      (WithLp.toLp (p := 2) : (S → ℝ) → EuclideanSpace ℝ S) ∘
        fun x : EuclideanSpace ℝ (Fin d) ↦ fun i : S ↦ x i.1 := by
    ext x i
    simp [restrictCoord_apply]
  rw [heq]
  exact htoLp.comp heval

private lemma measurable_localDrift {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) :
    Measurable (localDrift X Λ ε v) := by
  have htoLp : Measurable (WithLp.toLp (p := 2) : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ fun α : Fin d ↦
      localCondMean X Λ ε v α x) := by
    refine Measurable.of_eval fun α ↦ ?_
    simp only [localCondMean_def, localWeights_apply, localKernelVec_apply]
    refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
    refine Measurable.mul ?_ measurable_const
    refine Measurable.div ?_ ?_
    · refine measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul ?_))
      exact ((measurable_const.sub (measurable_restrictCoord (Λ α))).norm).pow_const 2
    · refine Finset.measurable_fun_sum _ fun l _ ↦ ?_
      refine measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul ?_))
      exact ((measurable_const.sub (measurable_restrictCoord (Λ α))).norm).pow_const 2
  have heq : localDrift X Λ ε v =
      (WithLp.toLp (p := 2) : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
        fun x : EuclideanSpace ℝ (Fin d) ↦ fun α : Fin d ↦ localCondMean X Λ ε v α x := by
    ext x α
    simp [localDrift_apply]
  rw [heq]
  exact htoLp.comp hcoord

/-- Markov transition kernel of the localized Euler--Maruyama scheme
$X(n+1) = m_{\mathrm{loc}}(X(n); \epsilon) + \sqrt{2\epsilon}\,\Xi(n)$ with
$\Xi(n) \sim \mathrm{N}(0, I_d)$. -/
@[nolint defsWithUnderscore]
def localEMKernel {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := multivariateGaussian (localDrift X Λ ε v x)
    ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := measurable_multivariateGaussian.comp
    ((measurable_localDrift X Λ ε v).prodMk measurable_const)

/-- Pointwise evaluation of `localEMKernel` equals the multivariate Gaussian law
$\mathrm{N}(m_{\mathrm{loc}}(x; \epsilon), 2\epsilon I_d)$. -/
theorem localEMKernel_apply_eq_multivariateGaussian {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) (ε : ℝ)
    (v : Fin d → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localEMKernel X Λ ε v x =
      multivariateGaussian (localDrift X Λ ε v x)
        ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  simp only [localEMKernel]
  rfl

/-- `localEMKernel` is a Markov kernel (`IsMarkovKernel`). -/
instance isMarkovKernel_localEMKernel {d M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : LocalizationFamily d) (ε : ℝ) (v : Fin d → Fin M → ℝ) :
    IsMarkovKernel (localEMKernel X Λ ε v) where
  isProbabilityMeasure x := by
    rw [localEMKernel_apply_eq_multivariateGaussian]
    infer_instance

/-- When `0 ≤ ε`, `localEMKernel X Λ ε v x` equals the pushforward of `stdGaussian` under
`ξ ↦ localDrift X Λ ε v x + Real.sqrt (2 * ε) • ξ`. -/
theorem localEMKernel_apply_eq_map_stdGaussian {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) {ε : ℝ} (hε : 0 ≤ ε)
    (v : Fin d → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localEMKernel X Λ ε v x =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        fun ξ ↦ localDrift X Λ ε v x + Real.sqrt (2 * ε) • ξ := by
  rw [localEMKernel_apply_eq_multivariateGaussian, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one
      (localDrift X Λ ε v x) (Real.sqrt (2 * ε)),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * ε), smul_zero, add_zero]

private lemma stdGaussian_integral_coord_sq {d : ℕ} (α : Fin d) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), (ξ α) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
  rw [← map_pi_eq_stdGaussian,
    integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable (by fun_prop)]
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) α
  have hind : (∫ x : Fin d → ℝ, (x α) ^ 2 ∂Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1) := by
    conv_rhs => rw [← hmp.map_eq]
    symm
    exact integral_map (measurable_pi_apply α).aemeasurable (by fun_prop)
  rw [hind, TauCeti.Probability.integral_sq_gaussianReal]
  simp

private lemma stdGaussian_integral_coord {d : ℕ} (α : Fin d) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ξ α ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [← map_pi_eq_stdGaussian,
    integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable (by fun_prop)]
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) α
  have hind : (∫ x : Fin d → ℝ, x α ∂Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      (∫ t : ℝ, t ∂gaussianReal 0 1) := by
    conv_rhs => rw [← hmp.map_eq]
    symm
    exact integral_map (measurable_pi_apply α).aemeasurable (by fun_prop)
  rw [hind, integral_id_gaussianReal]

private lemma stdGaussian_integrable_coord_sq {d : ℕ} (α : Fin d) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ α) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [← map_pi_eq_stdGaussian,
    integrable_map_measure (by fun_prop) (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) α
  have hint1 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
    have h : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 1
    by_contra hnot
    rw [integral_undef hnot] at h
    norm_num at h
  exact hmp.integrable_comp_of_integrable hint1

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **Quadratic Lyapunov one-step drift bound (`eq. (697)`)**: if $\|m_{\mathrm{loc}}(x; \epsilon)\|
\le R_0$ and $\epsilon \ge 0$, then for $V(x) = \|x\|^2$,
$\int \|y\|^2\,\kappa(x, \mathrm{d}y) \le R_0^2 + 2\epsilon d$ uniformly in $x \in \mathbb{R}^d$. -/
theorem lintegral_norm_sq_localEMKernel_le {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) {ε R₀ : ℝ}
    (hε : 0 ≤ ε) (hR₀ : 0 ≤ R₀) (v : Fin d → Fin M → ℝ)
    (hm : ∀ x : EuclideanSpace ℝ (Fin d), ‖localDrift X Λ ε v x‖ ≤ R₀)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(localEMKernel X Λ ε v x) ≤
      ENNReal.ofReal (R₀ ^ 2 + 2 * ε * d) := by
  let m := localDrift X Λ ε v x
  let σ := Real.sqrt (2 * ε)
  have hmeas_shift : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ m + σ • ξ) :=
    measurable_const.add (measurable_id.const_smul σ)
  have h_int_coord : ∀ α : Fin d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ α)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun α ↦ by
    have hsq := stdGaussian_integrable_coord_sq α
    refine Integrable.mono' (hsq.add (integrable_const 1)) (by fun_prop)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hle : |ξ α| ≤ (ξ α) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|ξ α| - 1), sq_abs (ξ α)]
    simpa [Real.norm_eq_abs] using hle
  have h_int_term : ∀ α : Fin d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        m α ^ 2 + (2 * m α * σ) * ξ α + σ ^ 2 * (ξ α) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun α ↦
    ((integrable_const _).add ((h_int_coord α).const_mul _)).add
      ((stdGaussian_integrable_coord_sq α).const_mul _)
  have h_int_norm : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖m + σ • ξ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖m + σ • ξ‖ ^ 2) =
        fun ξ ↦ ∑ α : Fin d, (m α ^ 2 + (2 * m α * σ) * ξ α + σ ^ 2 * (ξ α) ^ 2) := by
      ext ξ
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    rw [heq]
    exact integrable_finset_sum' _ fun α _ ↦ h_int_term α
  have h_eval : ∫ ξ : EuclideanSpace ℝ (Fin d), ‖m + σ • ξ‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = ‖m‖ ^ 2 + 2 * ε * d := by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖m + σ • ξ‖ ^ 2) =
        fun ξ ↦ ∑ α : Fin d, (m α ^ 2 + (2 * m α * σ) * ξ α + σ ^ 2 * (ξ α) ^ 2) := by
      ext ξ
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    rw [heq, integral_finset_sum' (f := fun α : Fin d ↦ fun ξ : EuclideanSpace ℝ (Fin d) ↦
      m α ^ 2 + (2 * m α * σ) * ξ α + σ ^ 2 * (ξ α) ^ 2) _ fun α _ ↦ h_int_term α]
    have hterm_int : ∀ α : Fin d,
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          (m α ^ 2 + (2 * m α * σ) * ξ α + σ ^ 2 * (ξ α) ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = m α ^ 2 + σ ^ 2 := by
      intro α
      have ha : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ m α ^ 2)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := integrable_const _
      have hb : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * m α * σ) * ξ α)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := (h_int_coord α).const_mul _
      have hc : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ σ ^ 2 * (ξ α) ^ 2)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        (stdGaussian_integrable_coord_sq α).const_mul _
      calc
        ∫ ξ : EuclideanSpace ℝ (Fin d),
            (m α ^ 2 + (2 * m α * σ) * ξ α + σ ^ 2 * (ξ α) ^ 2)
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))
          = (∫ ξ : EuclideanSpace ℝ (Fin d),
              (m α ^ 2 + (2 * m α * σ) * ξ α) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
            (∫ ξ : EuclideanSpace ℝ (Fin d),
              (σ ^ 2 * (ξ α) ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) :=
              integral_add (ha.add hb) hc
        _ = (∫ _ : EuclideanSpace ℝ (Fin d), m α ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
            (∫ ξ : EuclideanSpace ℝ (Fin d),
              (2 * m α * σ) * ξ α ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
            (∫ ξ : EuclideanSpace ℝ (Fin d),
              (σ ^ 2 * (ξ α) ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
              rw [integral_add ha hb]
        _ = m α ^ 2 + σ ^ 2 := by
              rw [integral_const, integral_const_mul, integral_const_mul,
                stdGaussian_integral_coord α, stdGaussian_integral_coord_sq α]
              simp [Measure.real]
    simp_rw [hterm_int, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [EuclideanSpace.norm_sq_eq]
    have hmnorm : ∑ α : Fin d, m α ^ 2 = ∑ α : Fin d, ‖m α‖ ^ 2 := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [← hmnorm]
    have hσsq : σ ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
    rw [hσsq]
    ring
  have h_lint : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(localEMKernel X Λ ε v x) =
      ENNReal.ofReal (‖m‖ ^ 2 + 2 * ε * d) := by
    rw [localEMKernel_apply_eq_map_stdGaussian X Λ hε v x,
      lintegral_map (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖y‖ ^ 2))
        (by fun_prop) hmeas_shift,
      ← ofReal_integral_eq_lintegral_ofReal h_int_norm
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), h_eval]
  rw [h_lint]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm_sq : ‖m‖ ^ 2 ≤ R₀ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg m), abs_of_nonneg hR₀]
    exact hm x)
  linarith

/-- **Foster--Lyapunov exterior ball contraction (`eq. (697)`)**: for any $\lambda \in (0, 1)$, if
$(R_0^2 + 2\epsilon d) / \lambda \le R^2$ (`0 < R`), then for all $x \notin \mathcal{B}_R$,
$\int \|y\|^2\,\kappa(x, \mathrm{d}y) \le \lambda \|x\|^2$. -/
theorem lyapunov_contraction_outside_ball {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) {ε R₀ lam R : ℝ}
    (hε : 0 ≤ ε) (hR₀ : 0 ≤ R₀) (hlam : 0 < lam) (hR : 0 < R)
    (hthresh : (R₀ ^ 2 + 2 * ε * d) / lam ≤ R ^ 2)
    (v : Fin d → Fin M → ℝ) (hm : ∀ x, ‖localDrift X Λ ε v x‖ ≤ R₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.closedBall 0 R) :
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(localEMKernel X Λ ε v x) ≤
      ENNReal.ofReal (lam * ‖x‖ ^ 2) := by
  refine (lintegral_norm_sq_localEMKernel_le X Λ hε hR₀ v hm x).trans (ENNReal.ofReal_le_ofReal ?_)
  have hxR : R < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hRsq : R ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hR.le, abs_of_nonneg (norm_nonneg x)]
    exact hxR.le)
  have h1 : R₀ ^ 2 + 2 * ε * d ≤ lam * R ^ 2 := (div_le_iff₀' hlam).mp hthresh
  nlinarith

/-- **Small-set Doeblin minorization on closed balls (`eq. (701)`)**: when `0 < ε`,
`0 < R`, and $\|m_{\mathrm{loc}}(x; \epsilon)\| \le R_0$, `localEMKernel` satisfies small-set
Doeblin minorization on `Metric.closedBall 0 R` with an explicit strictly positive constant
$\eta > 0$ and normalized Lebesgue reference measure on $\mathcal{B}_R$. -/
theorem isSmallSetDoeblinMinorized_localEMKernel {d M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : LocalizationFamily d) {ε R₀ R : ℝ}
    (hε : 0 < ε) (hR₀ : 0 ≤ R₀) (hR : 0 < R) (v : Fin d → Fin M → ℝ)
    (hm : ∀ x, ‖localDrift X Λ ε v x‖ ≤ R₀) :
    ∃ (η : ℝ) (ν₀ : Measure (EuclideanSpace ℝ (Fin d))),
      0 < η ∧ IsSmallSetDoeblinMinorized (localEMKernel X Λ ε v) (Metric.closedBall 0 R) η ν₀ := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_pos : 0 < volume B := Metric.measure_closedBall_pos volume 0 hR
  have hB_lt_top : volume B < ⊤ := measure_closedBall_lt_top
  let ν₀ : Measure (EuclideanSpace ℝ (Fin d)) := (volume B)⁻¹ • volume.restrict B
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    simp [ν₀, ENNReal.inv_mul_cancel hB_pos.ne' hB_lt_top.ne]
  let δ : ℝ := (2 * Real.pi * (2 * ε)) ^ (-(d : ℝ) / 2) *
    Real.exp (-(R + R₀) ^ 2 / (2 * (2 * ε)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  let η : ℝ := δ * volume.real B
  have hη_pos : 0 < η := mul_pos hδ_pos (ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne)
  refine ⟨η, ν₀, hη_pos, isSmallSetDoeblinMinorized_iff.mpr ⟨hη_pos.le, hν₀_prob, ?_⟩⟩
  intro x hx A hA
  have hS : ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  rw [localEMKernel_apply_eq_multivariateGaussian X Λ ε v x,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS,
    withDensity_apply _ hA]
  have hdens_ge : ∀ y ∈ B,
      ENNReal.ofReal δ ≤
        TauCeti.Probability.multivariateGaussianPDF (localDrift X Λ ε v x)
          ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) y := by
    intro y hy
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one _ (by positivity : 0 < 2 * ε),
      Fintype.card_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [δ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg (by positivity) _)
    have hyR : ‖y‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
    have hdiff : ‖y - localDrift X Λ ε v x‖ ≤ R + R₀ :=
      (norm_sub_le y _).trans (add_le_add hyR (hm x))
    have hdiff_sq : ‖y - localDrift X Λ ε v x‖ ^ 2 ≤ (R + R₀) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact hdiff)
    have hden_pos : 0 < 2 * (2 * ε) := by positivity
    exact div_le_div_of_nonneg_right (neg_le_neg hdiff_sq) hden_pos.le
  calc
    ENNReal.ofReal η * ν₀ A
      = ENNReal.ofReal δ * ENNReal.ofReal (volume B).toReal *
          ((volume B)⁻¹ * volume (A ∩ B)) := by
          simp [η, ν₀, Measure.real_def, Measure.restrict_apply hA, ENNReal.ofReal_mul hδ_pos.le]
    _ = ENNReal.ofReal δ * volume (A ∩ B) := by
          rw [ENNReal.ofReal_toReal hB_lt_top.ne, mul_assoc, ← mul_assoc (volume B),
            ENNReal.mul_inv_cancel hB_pos.ne' hB_lt_top.ne, one_mul]
    _ = ∫⁻ _ in A ∩ B, ENNReal.ofReal δ ∂volume := by
          rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in A ∩ B,
          TauCeti.Probability.multivariateGaussianPDF (localDrift X Λ ε v x)
            ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) y ∂volume :=
          setLIntegral_mono' (hA.inter hB_meas) fun y hy ↦ hdens_ge y hy.2
    _ ≤ ∫⁻ y in A,
          TauCeti.Probability.multivariateGaussianPDF (localDrift X Λ ε v x)
            ((2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) y ∂volume :=
          lintegral_mono_set Set.inter_subset_left

/-- **Lemma 2**: assuming `[NeZero M]`, compact support $K$ of
the data-generating distribution (`IsCompact K`, `∀ j, X j ∈ K`), bandwidth $\epsilon > 0$, and
positive local Sinkhorn weights `v`, the localized Euler--Maruyama Markov chain
$X(n+1) = m_{\mathrm{loc}}(X(n); \epsilon) + \sqrt{2\epsilon}\,\Xi(n)$ possesses a **unique**
invariant probability measure $\mu^*$ and
converges **geometrically** in total variation from every initial probability measure $\mu$:
there exists $\alpha \in (0, 1]$ such that
$\mathrm{tvDist}((\kappa^n) \circ_m \mu, \mu^*) \le 2(1 - \alpha)^{\lfloor n / 2 \rfloor}$
for all $n \in \mathbb{N}$. -/
theorem exists_unique_invariant_and_geometric_ergodic_localEMKernel {d M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hXK : ∀ j, X j ∈ K) (Λ : LocalizationFamily d)
    {ε : ℝ} (hε : 0 < ε) {v : Fin d → Fin M → ℝ} (hv : ∀ α j, 0 < v α j) :
    (∃! μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧ (localEMKernel X Λ ε v).Invariant μ) ∧
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ (μ μ_inv : Measure (EuclideanSpace ℝ (Fin d)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_inv],
        (localEMKernel X Λ ε v).Invariant μ_inv → ∀ n : ℕ,
          tvDist (((localEMKernel X Λ ε v) ^ n :
            Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) ∘ₘ μ) μ_inv ≤
              2 * (1 - α) ^ (n / 2) := by
  obtain ⟨R₀, hR₀, hR₀_bound⟩ := exists_norm_localDrift_le_of_isCompact hK
  have hm : ∀ x : EuclideanSpace ℝ (Fin d), ‖localDrift X Λ ε v x‖ ≤ R₀ :=
    fun x ↦ hR₀_bound X hXK Λ ε hv x
  let Cdrift : ℝ := R₀ ^ 2 + 2 * ε * d
  have hCdrift : 0 ≤ Cdrift := by dsimp [Cdrift]; positivity
  let R : ℝ := Real.sqrt (2 * Cdrift + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = 2 * Cdrift + 1 := Real.sq_sqrt (by linarith)
  have hC_lt_Rsq : Cdrift < R ^ 2 := by linarith
  obtain ⟨η, ν₀, hη_pos, h_small⟩ :=
    isSmallSetDoeblinMinorized_localEMKernel X Λ hε hR₀ hR_pos v hm
  have hV_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by fun_prop
  have h_sublevel : {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ^ 2 ≤ R ^ 2} = Metric.closedBall 0 R := by
    ext y
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hy
      nlinarith [norm_nonneg y]
    · intro hy
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg y), abs_of_nonneg hR_pos.le]
        exact hy)
  have h_small' : IsSmallSetDoeblinMinorized (localEMKernel X Λ ε v)
      {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ^ 2 ≤ R ^ 2} η ν₀ := by
    rwa [h_sublevel]
  have h_drift : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(localEMKernel X Λ ε v x) ≤ ENNReal.ofReal Cdrift :=
    fun x ↦ lintegral_norm_sq_localEMKernel_le X Λ hε.le hR₀ v hm x
  have h_pow2 : IsDoeblinMinorized ((localEMKernel X Λ ε v) ^ 2) ((1 - Cdrift / R ^ 2) * η) ν₀ :=
    isDoeblinMinorized_pow_two_of_drift_smallSet hV_meas hCdrift hC_lt_Rsq hη_pos h_drift h_small'
  have hα_pos : 0 < (1 - Cdrift / R ^ 2) * η := by
    have h1 : Cdrift / R ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hR_pos)).mpr hC_lt_Rsq
    exact mul_pos (sub_pos.mpr h1) hη_pos
  have hα_le_one : (1 - Cdrift / R ^ 2) * η ≤ 1 := h_pow2.eps_le_one
  refine ⟨exists_unique_invariant_of_pow_two_isDoeblinMinorized h_pow2 hα_pos,
    (1 - Cdrift / R ^ 2) * η, hα_pos, hα_le_one, ?_⟩
  intro μ μ_inv _ _ hinv n
  exact tvDist_pow_comp_invariant_le_of_pow_two_isDoeblinMinorized h_pow2 hinv n

end

end

end Papers.arxiv_2409_07968
