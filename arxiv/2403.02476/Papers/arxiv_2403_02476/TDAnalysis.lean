module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Mitra,
   "A Simple Finite-Time Analysis of TD Learning with Linear Function Approximation",
   arXiv:2403.02476 (v2), https://arxiv.org/abs/2403.02476. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02476.MixingTime

/-!
# Structural Operator Properties and the Main TD(0) Mean-Square Recursion

This module formalizes the structural bounds and mean-square error recursion in Section 3
(`\label{sec:analysis}`) and Appendix A of Aritra Mitra, *"A Simple Finite-Time Analysis of TD
Learning with Linear Function Approximation"* (`arXiv:2403.02476v2`):

1. **Contraction, strong monotonicity, Lipschitz continuity, and linear growth**:
   - Lemma `\ref{lemma:roytsit}` (`dNormSq_mulVec_le`, `sqrt_dNormSq_mulVec_le`): $D$-norm
     non-expansiveness $\|P_\mu x\|_D \le \|x\|_D$ for a $\pi$-stationary policy matrix.
   - Lemma `\ref{lemma:convex}` (`inner_sub_steadyTdDirection_ge`): strong monotonicity
     $\langle \theta^* - \theta, \bar{g}(\theta) \rangle \ge
     \omega(1-\gamma)\|\theta^* - \theta\|^2$.
   - Global $2$-Lipschitz continuity (`\eqref{eqn:Lipschitz}`,
     `max_norm_steadyTdDirection_tdDirection_sub_le`).
   - Linear growth bounds (`\eqref{eqn:nrm}`–`\eqref{eqn:nrmbnd2}`,
     `norm_tdDirection_le_of_abs_le`, `norm_tdDirection_le_sub_sigma`,
     `norm_steadyTdDirection_le`) under the two-sided reward bound
     $\forall s \in \mathcal{S},\; |R_\mu(s)| \le \bar{r}$ (see `README.md#formalization-notes`).
2. **TD(0) recursion and mean-square error decomposition**:
   - Unprojected constant-step-size recursion `tdIterate` (`\eqref{eqn:TD(0)update}`),
     mean-squared error `tdSqErr`, Markov disturbance `tdDisturbance` (`\eqref{eqn:disturbance}`),
     and the key recursion `tdSqErr_succ_le` (`\eqref{eqn:main_recursion}`).

## Main declarations

- `Papers.«arxiv-2403.02476».dNormSq_mulVec_le`,
  `Papers.«arxiv-2403.02476».sqrt_dNormSq_mulVec_le`,
  `Papers.«arxiv-2403.02476».inner_sub_steadyTdDirection_sub_le`,
  `Papers.«arxiv-2403.02476».inner_sub_steadyTdDirection_ge`,
  `Papers.«arxiv-2403.02476».max_norm_steadyTdDirection_tdDirection_sub_le`,
  `Papers.«arxiv-2403.02476».tdSigma`, `Papers.«arxiv-2403.02476».tdBound`,
  `Papers.«arxiv-2403.02476».norm_tdDirection_le_of_abs_le`,
  `Papers.«arxiv-2403.02476».norm_tdDirection_le_sub_sigma`,
  `Papers.«arxiv-2403.02476».norm_steadyTdDirection_le`.
- `Papers.«arxiv-2403.02476».tdIterate`, `Papers.«arxiv-2403.02476».factorsThroughPrefix_tdIterate`,
  `Papers.«arxiv-2403.02476».tdSqErr`, `Papers.«arxiv-2403.02476».tdDisturbance`,
  `Papers.«arxiv-2403.02476».tdSqErr_succ_le`.

## Source correspondence

- `main.tex` (Section 3, lines 130--185; Appendix A,
  lines 458--490).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2403_02476

/-! ### 1. Contraction, Strong Monotonicity, Lipschitz, and Norm Bounds -/

section OperatorProperties

variable {S A : Type*} [Fintype S] [Fintype A]
  (M : FiniteMDP S A) (μ : S → A) {K : ℕ} (F : LinearFeatureMap S K)

/-- **Lemma `\ref{lemma:roytsit}` (Tsitsiklis & Van Roy $D$-norm non-expansiveness, squared form):**
for any stationary distribution $\pi$ of $P_\mu$, $\|P_\mu x\|_D^2 \le \|x\|_D^2$. -/
theorem dNormSq_mulVec_le {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) (x : S → ℝ) :
    LinearFeatureMap.dNormSq π (M.policyMatrix μ *ᵥ x) ≤ LinearFeatureMap.dNormSq π x := by
  have hcontract : weightedLpNorm π (M.policyMatrix μ *ᵥ x) 2 ≤ weightedLpNorm π x 2 :=
    (M.isStochasticMatrix_policyMatrix μ).weightedLpNorm_mulVec_le hstat hπ x (by norm_num)
  rw [LinearFeatureMap.dNormSq_eq_weightedLpNorm_sq hπ,
    LinearFeatureMap.dNormSq_eq_weightedLpNorm_sq hπ]
  exact pow_le_pow_left₀ (weightedLpNorm_nonneg hπ _ 2) hcontract 2

/-- **Lemma `\ref{lemma:roytsit}` ($D$-norm form):**
$\|P_\mu x\|_D \le \|x\|_D$ where $\|x\|_D = \sqrt{x^\top D x}$. -/
theorem sqrt_dNormSq_mulVec_le {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) (x : S → ℝ) :
    √(LinearFeatureMap.dNormSq π (M.policyMatrix μ *ᵥ x)) ≤
      √(LinearFeatureMap.dNormSq π x) :=
  Real.sqrt_le_sqrt (dNormSq_mulVec_le M μ hπ hstat x)

/-- Inner-product form of Lemma `\ref{lemma:convex}`:
$\langle \theta - \theta^*, \bar{g}(\theta) \rangle \le -\omega(1-\gamma)\|\theta - \theta^*\|^2$.
-/
theorem inner_sub_steadyTdDirection_sub_le [DecidableEq S] {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    (θ : EuclideanSpace ℝ (Fin K)) :
    ⟪θ - θStar, steadyTdDirection M μ F π θ⟫ ≤
      -F.minEig π * (1 - M.discount) * ‖θ - θStar‖ ^ 2 := by
  have hsub : steadyTdDirection M μ F π θ = steadyTdLinearMap M μ F π (θ - θStar) := by
    have h1 := steadyTdDirection_eq_affine M μ F π θ
    have h2 := steadyTdDirection_eq_affine M μ F π θStar
    rw [hStar] at h2
    have hb : (- ∑ s : S, (π s * M.policyReward μ s) • F.phi s) =
        steadyTdLinearMap M μ F π θStar := (sub_eq_zero.mp h2.symm).symm
    rw [h1, hb, ← map_sub]
  rw [hsub]
  have hneg := inner_self_steadyTdLinearMap_le M μ F hπ hstat (θ - θStar)
  have heig := F.minEig_mul_norm_sq_le_dNormSq π (θ - θStar)
  have hdisc : 0 ≤ 1 - M.discount := sub_nonneg.mpr M.discount_lt_one.le
  nlinarith

/-- **Lemma `\ref{lemma:convex}`:**
for any solution $\theta^*$ of $\bar{g}(\theta^*) = 0$ and all $\theta \in \mathbb{R}^K$,
$$\langle \theta^* - \theta, \bar{g}(\theta) \rangle \ge
\omega (1 - \gamma) \|\theta^* - \theta\|^2,$$
where $\omega = \lambda_{\min}(\Sigma)$ is `F.minEig π`. -/
theorem inner_sub_steadyTdDirection_ge [DecidableEq S] {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    (θ : EuclideanSpace ℝ (Fin K)) :
    F.minEig π * (1 - M.discount) * ‖θStar - θ‖ ^ 2 ≤
      ⟪θStar - θ, steadyTdDirection M μ F π θ⟫ := by
  have h := inner_sub_steadyTdDirection_sub_le M μ F hπ hstat hStar θ
  have hneg : θStar - θ = -(θ - θStar) := (neg_sub θ θStar).symm
  rw [hneg, inner_neg_left, norm_neg]
  linarith

/-- Pointwise $2$-Lipschitz bound for the sample TD(0) update direction (`\eqref{eqn:Lipschitz}`):
$\|g(\theta_1; s, s') - g(\theta_2; s, s')\| \le 2 \|\theta_1 - \theta_2\|$. -/
theorem norm_tdDirection_sub_le (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) (s s' : S) :
    ‖tdDirection M μ F θ₁ s s' - tdDirection M μ F θ₂ s s'‖ ≤ 2 * ‖θ₁ - θ₂‖ := by
  simp only [tdDirection_def, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hscalar :
      |(M.policyReward μ s + M.discount * ⟪F.phi s', θ₁⟫ - ⟪F.phi s, θ₁⟫) -
        (M.policyReward μ s + M.discount * ⟪F.phi s', θ₂⟫ - ⟪F.phi s, θ₂⟫)| ≤
        2 * ‖θ₁ - θ₂‖ := by
    have hrew :
        (M.policyReward μ s + M.discount * ⟪F.phi s', θ₁⟫ - ⟪F.phi s, θ₁⟫) -
          (M.policyReward μ s + M.discount * ⟪F.phi s', θ₂⟫ - ⟪F.phi s, θ₂⟫) =
          M.discount * ⟪F.phi s', θ₁ - θ₂⟫ - ⟪F.phi s, θ₁ - θ₂⟫ := by
      rw [inner_sub_right, inner_sub_right]
      ring
    rw [hrew]
    have hs' : |⟪F.phi s', θ₁ - θ₂⟫| ≤ ‖θ₁ - θ₂‖ :=
      (abs_real_inner_le_norm (F.phi s') (θ₁ - θ₂)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (F.norm_phi_le_one s'))
    have hs : |⟪F.phi s, θ₁ - θ₂⟫| ≤ ‖θ₁ - θ₂‖ :=
      (abs_real_inner_le_norm (F.phi s) (θ₁ - θ₂)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (F.norm_phi_le_one s))
    have hdisc : |M.discount * ⟪F.phi s', θ₁ - θ₂⟫| ≤ ‖θ₁ - θ₂‖ := by
      rw [abs_mul, abs_of_nonneg M.discount_pos.le]
      exact (mul_le_of_le_one_left (abs_nonneg _) M.discount_lt_one.le).trans hs'
    calc |M.discount * ⟪F.phi s', θ₁ - θ₂⟫ - ⟪F.phi s, θ₁ - θ₂⟫|
        ≤ |M.discount * ⟪F.phi s', θ₁ - θ₂⟫| + |⟪F.phi s, θ₁ - θ₂⟫| := abs_sub _ _
      _ ≤ ‖θ₁ - θ₂‖ + ‖θ₁ - θ₂‖ := add_le_add hdisc hs
      _ = 2 * ‖θ₁ - θ₂‖ := by ring
  calc |(M.policyReward μ s + M.discount * ⟪F.phi s', θ₁⟫ - ⟪F.phi s, θ₁⟫) -
          (M.policyReward μ s + M.discount * ⟪F.phi s', θ₂⟫ - ⟪F.phi s, θ₂⟫)| * ‖F.phi s‖
      ≤ (2 * ‖θ₁ - θ₂‖) * 1 :=
        mul_le_mul hscalar (F.norm_phi_le_one s) (norm_nonneg _) (by positivity)
    _ = 2 * ‖θ₁ - θ₂‖ := mul_one _

/-- Statewise $2$-Lipschitz bound:
$\|g_{\mathrm{state}}(\theta_1; s) - g_{\mathrm{state}}(\theta_2; s)\| \le
2 \|\theta_1 - \theta_2\|$. -/
theorem norm_stateTdDirection_sub_le (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) (s : S) :
    ‖stateTdDirection M μ F θ₁ s - stateTdDirection M μ F θ₂ s‖ ≤ 2 * ‖θ₁ - θ₂‖ := by
  have hP := M.isStochasticMatrix_policyMatrix μ
  simp only [stateTdDirection_def, ← Finset.sum_sub_distrib, ← smul_sub]
  calc ‖∑ s' : S, M.policyMatrix μ s s' •
          (tdDirection M μ F θ₁ s s' - tdDirection M μ F θ₂ s s')‖
      ≤ ∑ s' : S, ‖M.policyMatrix μ s s' •
          (tdDirection M μ F θ₁ s s' - tdDirection M μ F θ₂ s s')‖ := norm_sum_le _ _
    _ = ∑ s' : S, M.policyMatrix μ s s' *
          ‖tdDirection M μ F θ₁ s s' - tdDirection M μ F θ₂ s s'‖ :=
        Finset.sum_congr rfl fun s' _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.nonneg s s')]
    _ ≤ ∑ s' : S, M.policyMatrix μ s s' * (2 * ‖θ₁ - θ₂‖) :=
        Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (norm_tdDirection_sub_le M μ F θ₁ θ₂ s s') (hP.nonneg s s')
    _ = 2 * ‖θ₁ - θ₂‖ := by rw [← Finset.sum_mul, hP.row_sum s, one_mul]

/-- Steady-state $2$-Lipschitz bound (`\eqref{eqn:Lipschitz}`):
$\|\bar{g}(\theta_1) - \bar{g}(\theta_2)\| \le 2 \|\theta_1 - \theta_2\|$. -/
theorem norm_steadyTdDirection_sub_le {π : S → ℝ} (hπ : IsProbDist π)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) :
    ‖steadyTdDirection M μ F π θ₁ - steadyTdDirection M μ F π θ₂‖ ≤ 2 * ‖θ₁ - θ₂‖ := by
  simp only [steadyTdDirection_def, ← Finset.sum_sub_distrib, ← smul_sub]
  calc ‖∑ s : S, π s • (stateTdDirection M μ F θ₁ s - stateTdDirection M μ F θ₂ s)‖
      ≤ ∑ s : S, ‖π s • (stateTdDirection M μ F θ₁ s - stateTdDirection M μ F θ₂ s)‖ :=
        norm_sum_le _ _
    _ = ∑ s : S, π s * ‖stateTdDirection M μ F θ₁ s - stateTdDirection M μ F θ₂ s‖ :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hπ.nonneg s)]
    _ ≤ ∑ s : S, π s * (2 * ‖θ₁ - θ₂‖) :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (norm_stateTdDirection_sub_le M μ F θ₁ θ₂ s) (hπ.nonneg s)
    _ = 2 * ‖θ₁ - θ₂‖ := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

/-- Combined $2$-Lipschitz bound (`\eqref{eqn:Lipschitz}`):
$\max\{\|\bar{g}(\theta_1) - \bar{g}(\theta_2)\|, \|g(\theta_1; s, s') - g(\theta_2; s, s')\|\}
\le 2 \|\theta_1 - \theta_2\|$. -/
theorem max_norm_steadyTdDirection_tdDirection_sub_le {π : S → ℝ} (hπ : IsProbDist π)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) (s s' : S) :
    max ‖steadyTdDirection M μ F π θ₁ - steadyTdDirection M μ F π θ₂‖
      ‖tdDirection M μ F θ₁ s s' - tdDirection M μ F θ₂ s s'‖ ≤ 2 * ‖θ₁ - θ₂‖ :=
  max_le (norm_steadyTdDirection_sub_le M μ F hπ θ₁ θ₂)
    (norm_tdDirection_sub_le M μ F θ₁ θ₂ s s')

/-- Noise-and-parameter scale constant $\sigma \triangleq \max\{1, \bar{r}, \|\theta^*\|\}$
from `\eqref{eqn:nrm}` (line 152). -/
noncomputable def tdSigma {K : ℕ} (rBar : ℝ) (θStar : EuclideanSpace ℝ (Fin K)) : ℝ :=
  max 1 (max rBar ‖θStar‖)

/-- Definitional equality for `tdSigma`. -/
lemma tdSigma_def {K : ℕ} (rBar : ℝ) (θStar : EuclideanSpace ℝ (Fin K)) :
    tdSigma rBar θStar = max 1 (max rBar ‖θStar‖) := rfl

lemma one_le_tdSigma {K : ℕ} (rBar : ℝ) (θStar : EuclideanSpace ℝ (Fin K)) :
    1 ≤ tdSigma rBar θStar :=
  le_max_left 1 _

lemma rBar_le_tdSigma {K : ℕ} (rBar : ℝ) (θStar : EuclideanSpace ℝ (Fin K)) :
    rBar ≤ tdSigma rBar θStar :=
  (le_max_left rBar ‖θStar‖).trans (le_max_right 1 _)

lemma norm_le_tdSigma {K : ℕ} (rBar : ℝ) (θStar : EuclideanSpace ℝ (Fin K)) :
    ‖θStar‖ ≤ tdSigma rBar θStar :=
  (le_max_right rBar ‖θStar‖).trans (le_max_right 1 _)

/-- Uniform iterate bound constant $B \triangleq 10 \max\{\|\theta_0 - \theta^*\|^2, \sigma^2\}$
from Lemma `\ref{lemma:base}` (line 192). -/
noncomputable def tdBound {K : ℕ} (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (rBar : ℝ) : ℝ :=
  10 * max (‖θ₀ - θStar‖ ^ 2) (tdSigma rBar θStar ^ 2)

/-- Definitional equality for `tdBound`. -/
lemma tdBound_def {K : ℕ} (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (rBar : ℝ) :
    tdBound θ₀ θStar rBar = 10 * max (‖θ₀ - θStar‖ ^ 2) (tdSigma rBar θStar ^ 2) := rfl

lemma tdSigma_sq_le_tdBound {K : ℕ} (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (rBar : ℝ) :
    tdSigma rBar θStar ^ 2 ≤ tdBound θ₀ θStar rBar := by
  rw [tdBound_def]
  have h0 : 0 ≤ tdSigma rBar θStar ^ 2 := sq_nonneg _
  linarith [le_max_right (‖θ₀ - θStar‖ ^ 2) (tdSigma rBar θStar ^ 2)]

lemma norm_sub_sq_le_tdBound {K : ℕ} (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (rBar : ℝ) :
    ‖θ₀ - θStar‖ ^ 2 ≤ tdBound θ₀ θStar rBar := by
  rw [tdBound_def]
  have h0 : 0 ≤ ‖θ₀ - θStar‖ ^ 2 := sq_nonneg _
  linarith [le_max_left (‖θ₀ - θStar‖ ^ 2) (tdSigma rBar θStar ^ 2)]

lemma tdBound_pos {K : ℕ} (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (rBar : ℝ) :
    0 < tdBound θ₀ θStar rBar := by
  have h1 : (1 : ℝ) ≤ tdSigma rBar θStar ^ 2 := by
    nlinarith [one_le_tdSigma rBar θStar]
  linarith [tdSigma_sq_le_tdBound θ₀ θStar rBar]

/-- **Repaired `\eqref{eqn:nrm}` (under two-sided reward bound
$\forall u,\; |R_\mu(u)| \le \bar{r}$):**
$\|g(\theta; s, s')\| \le 2 \|\theta\| + \bar{r} \le 2 \|\theta\| + 2 \bar{r}$. -/
theorem norm_tdDirection_le_of_abs_le {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    (θ : EuclideanSpace ℝ (Fin K)) (s s' : S) :
    ‖tdDirection M μ F θ s s'‖ ≤ 2 * ‖θ‖ + 2 * rBar := by
  have hr_nn : 0 ≤ rBar := (abs_nonneg (M.policyReward μ s)).trans (hR s)
  rw [tdDirection_def, norm_smul, Real.norm_eq_abs]
  have hs' : |⟪F.phi s', θ⟫| ≤ ‖θ‖ :=
    (abs_real_inner_le_norm (F.phi s') θ).trans
      (mul_le_of_le_one_left (norm_nonneg θ) (F.norm_phi_le_one s'))
  have hs : |⟪F.phi s, θ⟫| ≤ ‖θ‖ :=
    (abs_real_inner_le_norm (F.phi s) θ).trans
      (mul_le_of_le_one_left (norm_nonneg θ) (F.norm_phi_le_one s))
  have hdisc : |M.discount * ⟪F.phi s', θ⟫| ≤ ‖θ‖ := by
    rw [abs_mul, abs_of_nonneg M.discount_pos.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) M.discount_lt_one.le).trans hs'
  have hscalar : |M.policyReward μ s + M.discount * ⟪F.phi s', θ⟫ - ⟪F.phi s, θ⟫| ≤
      2 * ‖θ‖ + rBar := by
    calc |M.policyReward μ s + M.discount * ⟪F.phi s', θ⟫ - ⟪F.phi s, θ⟫|
        = |M.policyReward μ s + (M.discount * ⟪F.phi s', θ⟫ - ⟪F.phi s, θ⟫)| := by ring_nf
      _ ≤ |M.policyReward μ s| + |M.discount * ⟪F.phi s', θ⟫ - ⟪F.phi s, θ⟫| :=
          abs_add_le _ _
      _ ≤ rBar + (|M.discount * ⟪F.phi s', θ⟫| + |⟪F.phi s, θ⟫|) :=
          add_le_add (hR s) (abs_sub _ _)
      _ ≤ rBar + (‖θ‖ + ‖θ‖) := add_le_add le_rfl (add_le_add hdisc hs)
      _ = 2 * ‖θ‖ + rBar := by ring
  calc |M.policyReward μ s + M.discount * ⟪F.phi s', θ⟫ - ⟪F.phi s, θ⟫| * ‖F.phi s‖
      ≤ (2 * ‖θ‖ + rBar) * 1 :=
        mul_le_mul hscalar (F.norm_phi_le_one s) (norm_nonneg _) (by positivity)
    _ ≤ 2 * ‖θ‖ + 2 * rBar := by linarith

/-- Second inequality of `\eqref{eqn:nrm}`:
$\|g(\theta; s, s')\| \le 2 \|\theta\| + 2 \sigma$. -/
theorem norm_tdDirection_le_sigma {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    (θStar θ : EuclideanSpace ℝ (Fin K)) (s s' : S) :
    ‖tdDirection M μ F θ s s'‖ ≤ 2 * ‖θ‖ + 2 * tdSigma rBar θStar :=
  (norm_tdDirection_le_of_abs_le M μ F hR θ s s').trans
    (by linarith [rBar_le_tdSigma rBar θStar])

/-- Centered norm bound `\eqref{eqn:nrmbnd}`:
$\|g(\theta; s, s')\| \le 2 \|\theta - \theta^*\| + 4 \sigma$. -/
theorem norm_tdDirection_le_sub_sigma {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    (θStar θ : EuclideanSpace ℝ (Fin K)) (s s' : S) :
    ‖tdDirection M μ F θ s s'‖ ≤ 2 * ‖θ - θStar‖ + 4 * tdSigma rBar θStar := by
  have h1 := norm_tdDirection_le_sigma M μ F hR θStar θ s s'
  have htri : ‖θ‖ ≤ ‖θ - θStar‖ + ‖θStar‖ := by
    calc ‖θ‖ = ‖(θ - θStar) + θStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖θ - θStar‖ + ‖θStar‖ := norm_add_le _ _
  linarith [norm_le_tdSigma rBar θStar]

/-- Centered steady-state norm bound `\eqref{eqn:nrmbnd2}`:
$\|\bar{g}(\theta)\| \le 2 \|\theta - \theta^*\|$. -/
theorem norm_steadyTdDirection_le {π : S → ℝ} (hπ : IsProbDist π)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    (θ : EuclideanSpace ℝ (Fin K)) :
    ‖steadyTdDirection M μ F π θ‖ ≤ 2 * ‖θ - θStar‖ := by
  simpa [hStar] using norm_steadyTdDirection_sub_le M μ F hπ θ θStar

end OperatorProperties

/-! ### 2. TD(0) Iterate Recursion, Disturbance, and Main Mean-Square Recursion -/

section TDRecursion

variable {S A : Type*} [Fintype S] [Fintype A]
  (M : FiniteMDP S A) (μ : S → A) {K : ℕ} (F : LinearFeatureMap S K)

/-- Unprojected constant-step-size TD(0) iterate sequence (`\eqref{eqn:TD(0)update}`):
$\theta_{t+1}(\omega) = \theta_t(\omega) + \alpha g(\theta_t(\omega); \omega_t, \omega_{t+1})$. -/
noncomputable def tdIterate (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) :
    ℕ → (ℕ → S) → EuclideanSpace ℝ (Fin K)
  | 0, _ => θ₀
  | t + 1, ω => tdIterate α θ₀ t ω + α • tdDirection M μ F (tdIterate α θ₀ t ω) (ω t) (ω (t + 1))

@[simp]
lemma tdIterate_zero (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) (ω : ℕ → S) :
    tdIterate M μ F α θ₀ 0 ω = θ₀ := rfl

@[simp]
lemma tdIterate_succ (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) (ω : ℕ → S) :
    tdIterate M μ F α θ₀ (t + 1) ω =
      tdIterate M μ F α θ₀ t ω +
        α • tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) :=
  rfl

/-- `tdIterate M μ F α θ₀ t` depends only on the trajectory prefix `ω 0, …, ω t`. -/
lemma factorsThroughPrefix_tdIterate (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    FactorsThroughPrefix t (tdIterate M μ F α θ₀ t) := by
  induction t with
  | zero => exact factorsThroughPrefix_const 0 θ₀
  | succ t ih =>
    intro ω₁ ω₂ h
    dsimp only [tdIterate]
    rw [ih ω₁ ω₂ fun i ↦ h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ (t + 1))⟩,
      h ⟨t, Nat.lt_succ_of_le (Nat.le_succ t)⟩, h ⟨t + 1, Nat.lt_succ_self (t + 1)⟩]

/-- Mean-squared parameter error $d_t \triangleq \mathbb{E}[\|\theta_t - \theta^*\|^2]$
(`\eqref{eqn:disturbance}`). -/
noncomputable def tdSqErr [MeasurableSpace S] (P_path : Measure (ℕ → S))
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) : ℝ :=
  ∫ ω : ℕ → S, ‖tdIterate M μ F α θ₀ t ω - θStar‖ ^ 2 ∂P_path

/-- Definitional equality for `tdSqErr`. -/
lemma tdSqErr_def [MeasurableSpace S] (P_path : Measure (ℕ → S))
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    tdSqErr M μ F P_path α θ₀ θStar t =
      ∫ ω : ℕ → S, ‖tdIterate M μ F α θ₀ t ω - θStar‖ ^ 2 ∂P_path := rfl

lemma tdSqErr_nonneg [MeasurableSpace S] (P_path : Measure (ℕ → S))
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    0 ≤ tdSqErr M μ F P_path α θ₀ θStar t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Markov sampling disturbance $e_t \triangleq \mathbb{E}[\langle \theta_t - \theta^*,
g_t(\theta_t) - \bar{g}(\theta_t) \rangle]$ (`\eqref{eqn:disturbance}`). -/
noncomputable def tdDisturbance [MeasurableSpace S] (P_path : Measure (ℕ → S))
    (π : S → ℝ) (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) : ℝ :=
  ∫ ω : ℕ → S,
    ⟪tdIterate M μ F α θ₀ t ω - θStar,
      tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) -
        steadyTdDirection M μ F π (tdIterate M μ F α θ₀ t ω)⟫ ∂P_path

/-- Definitional equality for `tdDisturbance`. -/
lemma tdDisturbance_def [MeasurableSpace S] (P_path : Measure (ℕ → S))
    (π : S → ℝ) (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    tdDisturbance M μ F P_path π α θ₀ θStar t =
      ∫ ω : ℕ → S,
        ⟪tdIterate M μ F α θ₀ t ω - θStar,
          tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) -
            steadyTdDirection M μ F π (tdIterate M μ F α θ₀ t ω)⟫ ∂P_path := rfl

/-- Pointwise one-step squared-error inequality before taking expectation (`main.tex` lines
171--179). -/
lemma norm_tdIterate_succ_sub_sq_le [DecidableEq S] {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 ≤ α) (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) (ω : ℕ → S) :
    ‖tdIterate M μ F α θ₀ (t + 1) ω - θStar‖ ^ 2 ≤
      (1 - 2 * α * F.minEig π * (1 - M.discount) + 8 * α ^ 2) *
          ‖tdIterate M μ F α θ₀ t ω - θStar‖ ^ 2 +
        32 * α ^ 2 * tdSigma rBar θStar ^ 2 +
        2 * α * ⟪tdIterate M μ F α θ₀ t ω - θStar,
          tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) -
            steadyTdDirection M μ F π (tdIterate M μ F α θ₀ t ω)⟫ := by
  set θ := tdIterate M μ F α θ₀ t ω
  set g := tdDirection M μ F θ (ω t) (ω (t + 1))
  set gBar := steadyTdDirection M μ F π θ
  have hexp : ‖tdIterate M μ F α θ₀ (t + 1) ω - θStar‖ ^ 2 =
      ‖θ - θStar‖ ^ 2 + 2 * α * ⟪θ - θStar, gBar⟫ + α ^ 2 * ‖g‖ ^ 2 +
        2 * α * ⟪θ - θStar, g - gBar⟫ := by
    have hsub : tdIterate M μ F α θ₀ (t + 1) ω - θStar = (θ - θStar) + α • g := by
      simp [tdIterate_succ, θ, g]; module
    rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, inner_sub_right]
    ring
  have hconv := inner_sub_steadyTdDirection_sub_le M μ F hπ hstat hStar θ
  have h2conv : 2 * α * ⟪θ - θStar, gBar⟫ ≤
      -2 * α * F.minEig π * (1 - M.discount) * ‖θ - θStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hconv (by linarith : 0 ≤ 2 * α)
    linarith
  have hnrm := norm_tdDirection_le_sub_sigma M μ F hR θStar θ (ω t) (ω (t + 1))
  have hgnorm_sq : ‖g‖ ^ 2 ≤ 8 * ‖θ - θStar‖ ^ 2 + 32 * tdSigma rBar θStar ^ 2 := by
    have h1 : ‖g‖ ^ 2 ≤ (2 * ‖θ - θStar‖ + 4 * tdSigma rBar θStar) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg g) hnrm 2
    have h2 : (2 * ‖θ - θStar‖ + 4 * tdSigma rBar θStar) ^ 2 ≤
        8 * ‖θ - θStar‖ ^ 2 + 32 * tdSigma rBar θStar ^ 2 := by
      nlinarith [sq_nonneg (2 * ‖θ - θStar‖ - 4 * tdSigma rBar θStar)]
    exact h1.trans h2
  have hagnorm_sq : α ^ 2 * ‖g‖ ^ 2 ≤
      8 * α ^ 2 * ‖θ - θStar‖ ^ 2 + 32 * α ^ 2 * tdSigma rBar θStar ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgnorm_sq (sq_nonneg α)
    linarith
  linarith

/-- **Key mean-square recursion (`\eqref{eqn:main_recursion}`):**
$$d_{t+1} \le \big(1 - 2\alpha \omega(1 - \gamma) + 8\alpha^2\big) d_t + 32 \alpha^2 \sigma^2
+ 2 \alpha e_t.$$ -/
theorem tdSqErr_succ_le [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 ≤ α) (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar (t + 1) ≤
      (1 - 2 * α * F.minEig π * (1 - M.discount) + 8 * α ^ 2) *
          tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar t +
        32 * α ^ 2 * tdSigma rBar θStar ^ 2 +
        2 * α * tdDisturbance M μ F (markovChainLaw ν (M.policyKernel μ)) π α θ₀ θStar t := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set c₁ : ℝ := 1 - 2 * α * F.minEig π * (1 - M.discount) + 8 * α ^ 2
  set c₂ : ℝ := 32 * α ^ 2 * tdSigma rBar θStar ^ 2
  let f_lhs : (ℕ → S) → ℝ := fun ω ↦ ‖tdIterate M μ F α θ₀ (t + 1) ω - θStar‖ ^ 2
  let f_sq : (ℕ → S) → ℝ := fun ω ↦ ‖tdIterate M μ F α θ₀ t ω - θStar‖ ^ 2
  let f_dist : (ℕ → S) → ℝ := fun ω ↦
    ⟪tdIterate M μ F α θ₀ t ω - θStar,
      tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) -
        steadyTdDirection M μ F π (tdIterate M μ F α θ₀ t ω)⟫
  have hf_lhs_int : Integrable f_lhs P_path :=
    (factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ (t + 1))
      fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
  have hf_sq_int : Integrable f_sq P_path :=
    (factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ t)
      fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
  have hf_dist_int : Integrable f_dist P_path := by
    have hfac : FactorsThroughPrefix (t + 1) f_dist :=
      factorsThroughPrefix_comp3
        (factorsThroughPrefix_mono (Nat.le_succ t) (factorsThroughPrefix_tdIterate M μ F α θ₀ t))
        (factorsThroughPrefix_eval (Nat.le_succ t))
        (factorsThroughPrefix_eval le_rfl)
        fun θ s s' ↦ ⟪θ - θStar, tdDirection M μ F θ s s' - steadyTdDirection M μ F π θ⟫
    exact hfac.integrable
  have hrhs_int : Integrable (fun ω ↦ c₁ * f_sq ω + c₂ + 2 * α * f_dist ω) P_path :=
    ((hf_sq_int.const_mul c₁).add (integrable_const c₂)).add (hf_dist_int.const_mul (2 * α))
  have hmono : ∫ ω, f_lhs ω ∂P_path ≤ ∫ ω, (c₁ * f_sq ω + c₂ + 2 * α * f_dist ω) ∂P_path :=
    integral_mono hf_lhs_int hrhs_int fun ω ↦
      norm_tdIterate_succ_sub_sq_le M μ F hπ hstat hR hStar hα θ₀ t ω
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have h1 := integral_add ((hf_sq_int.const_mul c₁).add (integrable_const c₂))
    (hf_dist_int.const_mul (2 * α))
  have h2 := integral_add (hf_sq_int.const_mul c₁) (integrable_const c₂)
  simp only [Pi.add_apply, integral_const_mul, integral_const, smul_eq_mul, hprob, one_mul]
    at h1 h2
  change ∫ ω, f_lhs ω ∂P_path ≤
    c₁ * (∫ ω, f_sq ω ∂P_path) + c₂ + 2 * α * (∫ ω, f_dist ω ∂P_path)
  linarith

end TDRecursion

end Papers.arxiv_2403_02476
