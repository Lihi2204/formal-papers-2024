module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, Sara Pollock, Leo G. Rebholz,
   "Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
   to Fluid Problems", arXiv:2402.09295, https://arxiv.org/abs/2402.09295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09295.Defs

/-!
# Algebraic Properties of $\gamma$-Safeguarding, Optimization Gains, and Adaptive Criteria

This module establishes the core algebraic and analytic inequalities governing fixed-parameter
and adaptive $\gamma$-safeguarding, Anderson optimization gains, depth-$1$ Newton-Anderson
equivalence, and Criteria 3.1 in *Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm
of Depth One with Applications to Fluid Problems* (`arXiv:2402.09295`), proved under standard
Lean axioms.

## Main declarations

- `gammaSafeguardFactor_mem_Icc`, `gammaSafeguardFactor_mul_lt_one`,
  `abs_gammaSafeguardFactor_mul_le`: unified bounds $0 \le \lambda \le 1$, $\lambda \gamma < 1$,
  and $|\lambda \gamma| \le (1 - \lambda \gamma) r \eta$ for fixed-parameter
  $\gamma$-safeguarding (`\label{alg:gsg-og}`).
- `adaptiveGammaSafeguardFactor_mem_Icc`, `adaptiveGammaSafeguardFactor_mul_lt_one`,
  `abs_adaptiveGammaSafeguardFactor_mul_le`: corresponding bounds for adaptive
  $\gamma$-safeguarding (`\label{alg:adapgsg}`).
- `lemma_gamma_bound_of_eq_one`, `lemma_gamma_bound_of_lt_one`, `lemma_gamma_bound_le`:
  Lemma 3.1 (`\label{lem:gammabound}`), bounding $|\lambda^a \gamma|$ in terms of
  $\beta = r_{k+1} \eta_{k+1}$ when $\eta_{k+1} < 1$.
- `optGain_na1Gamma_le_one`, `dampedOptGain_le_one_of_mem_Icc`,
  `dampedOptGain_gammaSafeguardFactor_le_one`, `dampedOptGain_adaptiveGammaSafeguardFactor_le_one`:
  optimization gain bounds $\theta_{k+1} \le 1$ and $\theta_{k+1}^\lambda \le 1$
  (`\label{eq:opgain}`).
- `isNA1Seq_imp_isNADepthSeq_one`, `isNADepthSeq_one_iff_isNA1Seq`: equivalence between
  depth-$m$ Newton-Anderson (`\label{alg:nam}`) at $m = 1$ and depth-$1$ Newton-Anderson
  (`\label{alg:na1}`).
- `adaptiveTol_satisfiesAdaptiveCriteria`: verification of Criteria 3.1 (`\label{criteria}`)
  for $r_{k+1} = \min\{\eta_{k+1}, \hat{r}\}$.

## Source correspondence

- Equation (`\label{eq:opgain}`, `DaPoRe24_ACSE.tex:394-396`): `optGain_na1Gamma_le_one`,
  `dampedOptGain_le_one_of_mem_Icc`.
- Algorithm 2 vs. Algorithm 3 (`\label{alg:na1}`, `\label{alg:nam}`, `DaPoRe24_ACSE.tex:250-279`):
  `isNA1Seq_imp_isNADepthSeq_one`, `isNADepthSeq_one_iff_isNA1Seq`.
- Algorithm 4 (`\label{alg:gsg-og}`, `DaPoRe24_ACSE.tex:404-416`):
  `gammaSafeguardFactor_mem_Icc`, `gammaSafeguardFactor_mul_lt_one`,
  `abs_gammaSafeguardFactor_mul_le`.
- Criteria 3.1 (`\label{criteria}`, `DaPoRe24_ACSE.tex:615-625`):
  `adaptiveTol_satisfiesAdaptiveCriteria`.
- Algorithm 6 (`\label{alg:adapgsg}`, `DaPoRe24_ACSE.tex:657-670`):
  `adaptiveGammaSafeguardFactor_mem_Icc`, `adaptiveGammaSafeguardFactor_mul_lt_one`,
  `abs_adaptiveGammaSafeguardFactor_mul_le`.
- Lemma 3.1 (`\label{lem:gammabound}`, `DaPoRe24_ACSE.tex:776-795`):
  `lemma_gamma_bound_of_eq_one`, `lemma_gamma_bound_of_lt_one`, `lemma_gamma_bound_le`.
-/

public section

namespace Papers.arxiv_2402_09295

section AdaptiveToleranceBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- The step-norm ratio $\eta_{k+1} = \|w_{k+1}\| / \|w_k\|$ is nonnegative. -/
lemma stepNormRatio_nonneg (w₂ w₁ : E) : 0 ≤ stepNormRatio w₂ w₁ :=
  div_nonneg (norm_nonneg w₂) (norm_nonneg w₁)

/-- When $0 \le \hat{r}$, the adaptive safeguarding tolerance
$r_{k+1} = \min\{\eta_{k+1}, \hat{r}\}$ is nonnegative. -/
lemma adaptiveTol_nonneg {rHat : ℝ} (hr : 0 ≤ rHat) (w₂ w₁ : E) :
    0 ≤ adaptiveTol rHat w₂ w₁ :=
  le_min (stepNormRatio_nonneg w₂ w₁) hr

/-- The adaptive safeguarding tolerance satisfies $r_{k+1} \le \hat{r}$. -/
lemma adaptiveTol_le_rHat (rHat : ℝ) (w₂ w₁ : E) :
    adaptiveTol rHat w₂ w₁ ≤ rHat :=
  min_le_right _ _

/-- The adaptive safeguarding tolerance satisfies $r_{k+1} \le \eta_{k+1}$. -/
lemma adaptiveTol_le_stepNormRatio (rHat : ℝ) (w₂ w₁ : E) :
    adaptiveTol rHat w₂ w₁ ≤ stepNormRatio w₂ w₁ :=
  min_le_left _ _

/-- When $\eta_{k+1} \le \hat{r}$, the adaptive safeguarding tolerance equals $\eta_{k+1}$. -/
lemma adaptiveTol_eq_of_le {rHat : ℝ} {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ ≤ rHat) :
    adaptiveTol rHat w₂ w₁ = stepNormRatio w₂ w₁ :=
  min_eq_left hη

/-- When $0 \le \hat{r}$, the adaptive threshold $\beta_{k+1} = r_{k+1} \eta_{k+1}$ is
nonnegative. -/
lemma adaptiveBeta_nonneg {rHat : ℝ} (hr : 0 ≤ rHat) (w₂ w₁ : E) :
    0 ≤ adaptiveBeta rHat w₂ w₁ :=
  mul_nonneg (adaptiveTol_nonneg hr w₂ w₁) (stepNormRatio_nonneg w₂ w₁)

/-- The adaptive threshold satisfies $\beta_{k+1} \le \hat{r} \eta_{k+1}$. -/
lemma adaptiveBeta_le_mul (rHat : ℝ) (w₂ w₁ : E) :
    adaptiveBeta rHat w₂ w₁ ≤ rHat * stepNormRatio w₂ w₁ :=
  mul_le_mul_of_nonneg_right (adaptiveTol_le_rHat rHat w₂ w₁) (stepNormRatio_nonneg w₂ w₁)

/-- The adaptive threshold satisfies $\beta_{k+1} \le \eta_{k+1}^2$. -/
lemma adaptiveBeta_le_sq (rHat : ℝ) (w₂ w₁ : E) :
    adaptiveBeta rHat w₂ w₁ ≤ (stepNormRatio w₂ w₁) ^ 2 := by
  rw [adaptiveBeta_apply, sq]
  exact mul_le_mul_of_nonneg_right (adaptiveTol_le_stepNormRatio rHat w₂ w₁)
    (stepNormRatio_nonneg w₂ w₁)

/-- When $\eta_{k+1} \le \hat{r}$, the adaptive threshold equals $\eta_{k+1}^2$. -/
lemma adaptiveBeta_eq_sq_of_le {rHat : ℝ} {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ ≤ rHat) :
    adaptiveBeta rHat w₂ w₁ = (stepNormRatio w₂ w₁) ^ 2 := by
  rw [adaptiveBeta_apply, adaptiveTol_eq_of_le hη, sq]

/-- When $\hat{r} < 1$ and $\eta_{k+1} < 1$, the adaptive threshold satisfies
$\beta_{k+1} < 1$. -/
lemma adaptiveBeta_lt_one {rHat : ℝ} (hr1 : rHat < 1) {w₂ w₁ : E}
    (hη : stepNormRatio w₂ w₁ < 1) :
    adaptiveBeta rHat w₂ w₁ < 1 := by
  have htol1 : adaptiveTol rHat w₂ w₁ < 1 :=
    lt_of_le_of_lt (adaptiveTol_le_rHat rHat w₂ w₁) hr1
  have hη0 : 0 ≤ stepNormRatio w₂ w₁ := stepNormRatio_nonneg w₂ w₁
  calc
    adaptiveBeta rHat w₂ w₁ = adaptiveTol rHat w₂ w₁ * stepNormRatio w₂ w₁ :=
      adaptiveBeta_apply rHat w₂ w₁
    _ ≤ 1 * stepNormRatio w₂ w₁ := mul_le_mul_of_nonneg_right htol1.le hη0
    _ = stepNormRatio w₂ w₁ := one_mul _
    _ < 1 := hη

/-- When $0 \le \hat{r} < 1$ and $\eta_{k+1} \le \hat{r}$, the fraction
$\beta_{k+1} / (1 - \beta_{k+1})$ is bounded above by $\eta_{k+1}^2 / (1 - \hat{r}^2)$. -/
lemma adaptiveBeta_div_one_sub_le_of_le {rHat : ℝ} (hr0 : 0 ≤ rHat) (hr1 : rHat < 1)
    {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ ≤ rHat) :
    adaptiveBeta rHat w₂ w₁ / (1 - adaptiveBeta rHat w₂ w₁) ≤
      (stepNormRatio w₂ w₁) ^ 2 / (1 - rHat ^ 2) := by
  have hβ : adaptiveBeta rHat w₂ w₁ = (stepNormRatio w₂ w₁) ^ 2 :=
    adaptiveBeta_eq_sq_of_le hη
  have hsq_le : (stepNormRatio w₂ w₁) ^ 2 ≤ rHat ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (stepNormRatio_nonneg w₂ w₁), abs_of_nonneg hr0]; exact hη)
  have hr_sq : rHat ^ 2 < 1 := by nlinarith
  have hden1 : 0 < 1 - rHat ^ 2 := sub_pos.mpr hr_sq
  rw [hβ]
  have hden2 : 1 - rHat ^ 2 ≤ 1 - (stepNormRatio w₂ w₁) ^ 2 := by linarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden1 hden2

end AdaptiveToleranceBounds

section UnifiedSafeguardingBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- When $\gamma = 0$ or $\gamma \ge 1$, the fixed-parameter safeguarding factor vanishes. -/
lemma gammaSafeguardFactor_eq_zero_of_zero_or_ge_one (r : ℝ) (w₂ w₁ : E) {γ : ℝ}
    (hγ : γ = 0 ∨ 1 ≤ γ) :
    gammaSafeguardFactor r w₂ w₁ γ = 0 := by
  simp [gammaSafeguardFactor_apply, hγ]

/-- When $\gamma \ne 0$, $\gamma < 1$, and $|\gamma| / |1 - \gamma| \le r \eta$, the
fixed-parameter safeguarding factor equals $1$. -/
lemma gammaSafeguardFactor_eq_one_of_le (r : ℝ) (w₂ w₁ : E) {γ : ℝ}
    (hγ0 : γ ≠ 0) (hγ1 : γ < 1)
    (hle : |γ| / |1 - γ| ≤ r * stepNormRatio w₂ w₁) :
    gammaSafeguardFactor r w₂ w₁ γ = 1 := by
  have hnot1 : ¬ (γ = 0 ∨ 1 ≤ γ) := by push Not; exact ⟨hγ0, hγ1⟩
  have hnot2 : ¬ (r * (‖w₂‖ / ‖w₁‖) < |γ| / |1 - γ|) := not_lt.mpr hle
  rw [gammaSafeguardFactor_apply]
  dsimp only
  rw [ite_eq_right hnot1, ite_eq_right hnot2]

/-- In the active safeguarding branch $\gamma \ne 0$, $\gamma < 1$, and
$r \eta < |\gamma| / |1 - \gamma|$ with $0 \le r$, the scaled factor $\lambda \gamma$ satisfies
$0 \le \lambda \le 1$, $\lambda \gamma < 1$, and
$|\lambda \gamma| = (1 - \lambda \gamma) (r \eta)$. -/
private lemma active_branch_bounds {β γ : ℝ} (hβ : 0 ≤ β) (hγ0 : γ ≠ 0) (hγ1 : γ < 1)
    (hact : β < |γ| / |1 - γ|) :
    let lam := β / (γ * (β + realSign γ))
    (0 ≤ lam ∧ lam ≤ 1) ∧ lam * γ < 1 ∧ |lam * γ| = (1 - lam * γ) * β := by
  dsimp only
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have habs1γ : |1 - γ| = 1 - γ := abs_of_pos h1γ
  rw [habs1γ, lt_div_iff₀ h1γ] at hact
  have hprod : β / (γ * (β + realSign γ)) * γ = β / (β + realSign γ) := by
    rw [div_mul_eq_mul_div, mul_comm β γ, mul_div_mul_left _ _ hγ0]
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · -- Case γ < 0
    have hsgn : realSign γ = -1 := realSign_of_neg hneg
    have habsγ : |γ| = -γ := abs_of_neg hneg
    rw [habsγ] at hact
    have hβ_lt_one : β < 1 := by nlinarith
    have hden_pos : 0 < γ * (β + realSign γ) := by
      rw [hsgn]
      nlinarith
    have hlam0 : 0 ≤ β / (γ * (β + realSign γ)) := div_nonneg hβ hden_pos.le
    have hlam1 : β / (γ * (β + realSign γ)) ≤ 1 := by
      rw [div_le_one hden_pos, hsgn]
      linarith
    have hmul_eq : β / (γ * (β + realSign γ)) * γ = β / (β - 1) := by
      rw [hprod, hsgn]; ring
    have hβ1_neg : β - 1 < 0 := sub_neg.mpr hβ_lt_one
    have hmul_nonpos : β / (γ * (β + realSign γ)) * γ ≤ 0 := by
      rw [hmul_eq]
      exact div_nonpos_of_nonneg_of_nonpos hβ hβ1_neg.le
    refine ⟨⟨hlam0, hlam1⟩, lt_of_le_of_lt hmul_nonpos zero_lt_one, ?_⟩
    rw [abs_of_nonpos hmul_nonpos, hmul_eq]
    field_simp [hβ1_neg.ne]
    ring
  · exact absurd rfl hγ0
  · -- Case 0 < γ
    have hsgn : realSign γ = 1 := realSign_of_pos hpos
    have habsγ : |γ| = γ := abs_of_pos hpos
    rw [habsγ] at hact
    have hden_pos : 0 < γ * (β + realSign γ) := by
      rw [hsgn]
      positivity
    have hlam0 : 0 ≤ β / (γ * (β + realSign γ)) := div_nonneg hβ hden_pos.le
    have hlam1 : β / (γ * (β + realSign γ)) ≤ 1 := by
      rw [div_le_one hden_pos, hsgn]
      linarith
    have hmul_eq : β / (γ * (β + realSign γ)) * γ = β / (β + 1) := by
      rw [hprod, hsgn]
    have hβ1_pos : 0 < β + 1 := by linarith
    have hmul_nonneg : 0 ≤ β / (γ * (β + realSign γ)) * γ := by
      rw [hmul_eq]
      exact div_nonneg hβ hβ1_pos.le
    have hmul_lt_one : β / (γ * (β + realSign γ)) * γ < 1 := by
      rw [hmul_eq, div_lt_one hβ1_pos]
      linarith
    refine ⟨⟨hlam0, hlam1⟩, hmul_lt_one, ?_⟩
    rw [abs_of_nonneg hmul_nonneg, hmul_eq]
    field_simp [hβ1_pos.ne']
    ring

/-- For any $r \ge 0$, the fixed-parameter safeguarding factor satisfies
$0 \le \lambda \le 1$ (Algorithm 4, `\label{alg:gsg-og}`). -/
theorem gammaSafeguardFactor_mem_Icc {r : ℝ} (hr : 0 ≤ r) (w₂ w₁ : E) (γ : ℝ) :
    0 ≤ gammaSafeguardFactor r w₂ w₁ γ ∧ gammaSafeguardFactor r w₂ w₁ γ ≤ 1 := by
  set β := r * (‖w₂‖ / ‖w₁‖)
  have hβ : 0 ≤ β := mul_nonneg hr (div_nonneg (norm_nonneg w₂) (norm_nonneg w₁))
  rw [gammaSafeguardFactor_apply]
  dsimp only
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    exact (active_branch_bounds hβ h1.1 h1.2 h2).1
  · exact ⟨zero_le_one, le_rfl⟩

/-- For any $r \ge 0$, the safeguarded extrapolation weight satisfies
$\lambda \gamma < 1$. -/
theorem gammaSafeguardFactor_mul_lt_one {r : ℝ} (hr : 0 ≤ r) (w₂ w₁ : E) (γ : ℝ) :
    gammaSafeguardFactor r w₂ w₁ γ * γ < 1 := by
  set β := r * (‖w₂‖ / ‖w₁‖)
  have hβ : 0 ≤ β := mul_nonneg hr (div_nonneg (norm_nonneg w₂) (norm_nonneg w₁))
  rw [gammaSafeguardFactor_apply]
  dsimp only
  split_ifs with h1 h2
  · simp
  · push Not at h1
    exact (active_branch_bounds hβ h1.1 h1.2 h2).2.1
  · push Not at h1
    simpa using h1.2

/-- Unified safeguarding inequality for Algorithm 4 (`\label{alg:gsg-og}`): for any $r \ge 0$,
$|\lambda \gamma| \le (1 - \lambda \gamma) (r \|w_{k+1}\| / \|w_k\|)$. -/
theorem abs_gammaSafeguardFactor_mul_le {r : ℝ} (hr : 0 ≤ r) (w₂ w₁ : E) (γ : ℝ) :
    |gammaSafeguardFactor r w₂ w₁ γ * γ| ≤
      (1 - gammaSafeguardFactor r w₂ w₁ γ * γ) * (r * stepNormRatio w₂ w₁) := by
  set β := r * (‖w₂‖ / ‖w₁‖)
  have hβ : 0 ≤ β := mul_nonneg hr (div_nonneg (norm_nonneg w₂) (norm_nonneg w₁))
  rw [gammaSafeguardFactor_apply, stepNormRatio_apply]
  dsimp only
  split_ifs with h1 h2
  · simp only [zero_mul, abs_zero, sub_zero, one_mul]
    exact hβ
  · push Not at h1
    exact (active_branch_bounds hβ h1.1 h1.2 h2).2.2.le
  · push Not at h1 h2
    have h1γ : 0 < 1 - γ := sub_pos.mpr h1.2
    rw [abs_of_pos h1γ, div_le_iff₀ h1γ] at h2
    simpa [mul_comm] using h2

/-- For $\hat{r} > 0$, the adaptive safeguarding factor satisfies
$0 \le \lambda^a \le 1$ (Algorithm 6, `\label{alg:adapgsg}`). -/
theorem adaptiveGammaSafeguardFactor_mem_Icc {rHat : ℝ} (hr : 0 < rHat) (w₂ w₁ : E) (γ : ℝ) :
    0 ≤ adaptiveGammaSafeguardFactor rHat w₂ w₁ γ ∧
      adaptiveGammaSafeguardFactor rHat w₂ w₁ γ ≤ 1 :=
  gammaSafeguardFactor_mem_Icc (adaptiveTol_nonneg hr.le w₂ w₁) w₂ w₁ γ

/-- For $\hat{r} > 0$, the adaptive safeguarded weight satisfies
$\lambda^a \gamma < 1$. -/
theorem adaptiveGammaSafeguardFactor_mul_lt_one {rHat : ℝ} (hr : 0 < rHat) (w₂ w₁ : E) (γ : ℝ) :
    adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ < 1 :=
  gammaSafeguardFactor_mul_lt_one (adaptiveTol_nonneg hr.le w₂ w₁) w₂ w₁ γ

/-- Unified safeguarding inequality for Algorithm 6 (`\label{alg:adapgsg}`): for $\hat{r} > 0$,
$|\lambda^a \gamma| \le (1 - \lambda^a \gamma) \beta_{k+1}$. -/
theorem abs_adaptiveGammaSafeguardFactor_mul_le {rHat : ℝ} (hr : 0 < rHat) (w₂ w₁ : E) (γ : ℝ) :
    |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| ≤
      (1 - adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ) * adaptiveBeta rHat w₂ w₁ :=
  abs_gammaSafeguardFactor_mul_le (adaptiveTol_nonneg hr.le w₂ w₁) w₂ w₁ γ

/-- Norm of the difference between the adaptive $\gamma$-safeguarded step and the pure Newton
step $x_1 + w_2$. -/
lemma norm_adaptiveGammaSafeguardStep_sub [NormedSpace ℝ E] (rHat : ℝ) (x₁ x₀ w₂ w₁ : E)
    (γ : ℝ) :
    ‖adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ - (x₁ + w₂)‖ =
      |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| * ‖x₁ - x₀ + w₂ - w₁‖ := by
  rw [adaptiveGammaSafeguardStep_apply, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]

end UnifiedSafeguardingBounds

section LemmaThreeOne

variable {E : Type*} [NormedAddCommGroup E]

/-- Lemma 3.1 (`\label{lem:gammabound}`, case $\lambda_{k+1} = 1$, Equation
`\label{eq:gammabound1}`): when $\hat{r} \in (0, 1)$, $\eta_{k+1} < 1$, and
$\lambda_{k+1} = 1$, we have $|\lambda_{k+1} \gamma_{k+1}| \le \beta_{k+1} / (1 - \beta_{k+1})$. -/
theorem lemma_gamma_bound_of_eq_one {rHat : ℝ} (hr0 : 0 < rHat) (hr1 : rHat < 1) {w₂ w₁ : E}
    (hη : stepNormRatio w₂ w₁ < 1) {γ : ℝ}
    (hlam : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ = 1) :
    |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| ≤
      adaptiveBeta rHat w₂ w₁ / (1 - adaptiveBeta rHat w₂ w₁) := by
  set β := adaptiveBeta rHat w₂ w₁
  have hβ0 : 0 ≤ β := adaptiveBeta_nonneg hr0.le w₂ w₁
  have hβ1 : β < 1 := adaptiveBeta_lt_one hr1 hη
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hfac : gammaSafeguardFactor (adaptiveTol rHat w₂ w₁) w₂ w₁ γ = 1 := hlam
  rw [gammaSafeguardFactor_apply] at hfac
  dsimp only at hfac
  have hβ_eq : adaptiveTol rHat w₂ w₁ * (‖w₂‖ / ‖w₁‖) = β := rfl
  rw [hβ_eq] at hfac
  split_ifs at hfac with h1 h2
  · norm_num at hfac
  · push Not at h1
    exfalso
    have h1γ : 0 < 1 - γ := sub_pos.mpr h1.2
    have heq := (active_branch_bounds hβ0 h1.1 h1.2 h2).2.2
    rw [hfac, one_mul] at heq
    rw [abs_of_pos h1γ, lt_div_iff₀ h1γ] at h2
    linarith
  · push Not at h1 h2
    have h1γ : 0 < 1 - γ := sub_pos.mpr h1.2
    rw [abs_of_pos h1γ, div_le_iff₀ h1γ] at h2
    have habs_sub : 1 - γ ≤ 1 + |γ| := by linarith [neg_le_abs γ]
    have hγ_le : |γ| ≤ β * (1 + |γ|) := h2.trans (mul_le_mul_of_nonneg_left habs_sub hβ0)
    have hlin : (1 - β) * |γ| ≤ β := by linarith
    rw [hlam, one_mul, le_div_iff₀ h1β, mul_comm]
    exact hlin

/-- Lemma 3.1 (`\label{lem:gammabound}`, case $\lambda_{k+1} < 1$, Equation
`\label{eq:gammabound2}`): when $\hat{r} \in (0, 1)$, $\eta_{k+1} < 1$, $\gamma_{k+1} \ne 0$,
$\gamma_{k+1} < 1$, and $\lambda_{k+1} < 1$, we have
$|\lambda_{k+1} \gamma_{k+1}| = \beta_{k+1} / (1 + \mathrm{sign}(\gamma_{k+1}) \beta_{k+1})$. -/
theorem lemma_gamma_bound_of_lt_one {rHat : ℝ} (hr0 : 0 < rHat) (hr1 : rHat < 1) {w₂ w₁ : E}
    (hη : stepNormRatio w₂ w₁ < 1) {γ : ℝ} (hγ : γ ≠ 0 ∧ γ < 1)
    (hlam : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ < 1) :
    |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| =
      adaptiveBeta rHat w₂ w₁ / (1 + realSign γ * adaptiveBeta rHat w₂ w₁) := by
  set β := adaptiveBeta rHat w₂ w₁
  have hβ0 : 0 ≤ β := adaptiveBeta_nonneg hr0.le w₂ w₁
  have hβ1 : β < 1 := adaptiveBeta_lt_one hr1 hη
  have hnot1 : ¬ (γ = 0 ∨ 1 ≤ γ) := by push Not; exact hγ
  have hfac_eq : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ =
      if β < |γ| / |1 - γ| then β / (γ * (β + realSign γ)) else 1 := by
    rw [adaptiveGammaSafeguardFactor_apply, gammaSafeguardFactor_apply]
    dsimp only
    rw [ite_eq_right hnot1]
    rfl
  have hact : β < |γ| / |1 - γ| := by
    by_contra hnot2
    rw [hfac_eq, ite_eq_right hnot2] at hlam
    exact lt_irrefl 1 hlam
  have hmul : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ = β / (β + realSign γ) := by
    rw [hfac_eq, ite_eq_left hact, div_mul_eq_mul_div, mul_comm β γ, mul_div_mul_left _ _ hγ.1]
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · have hsgn : realSign γ = -1 := realSign_of_neg hneg
    have hden1 : β - 1 < 0 := sub_neg.mpr hβ1
    have hden2 : 0 < 1 - β := sub_pos.mpr hβ1
    rw [hmul, hsgn, show β + (-1 : ℝ) = β - 1 by ring,
      abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos hβ0 hden1.le),
      show 1 + (-1 : ℝ) * β = 1 - β by ring]
    field_simp [hden1.ne, hden2.ne']
    ring
  · exact absurd rfl hγ.1
  · have hsgn : realSign γ = 1 := realSign_of_pos hpos
    have hden : 0 < β + 1 := by linarith
    rw [hmul, hsgn, abs_of_nonneg (div_nonneg hβ0 hden.le)]
    ring

/-- Unconditional upper bound combining both cases of Lemma 3.1 (`\label{lem:gammabound}`):
for every $\gamma \in \mathbb{R}$, when $\hat{r} \in (0, 1)$ and $\eta_{k+1} < 1$,
$|\lambda_{k+1} \gamma| \le \beta_{k+1} / (1 - \beta_{k+1})$. -/
theorem lemma_gamma_bound_le {rHat : ℝ} (hr0 : 0 < rHat) (hr1 : rHat < 1) {w₂ w₁ : E}
    (hη : stepNormRatio w₂ w₁ < 1) (γ : ℝ) :
    |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| ≤
      adaptiveBeta rHat w₂ w₁ / (1 - adaptiveBeta rHat w₂ w₁) := by
  set β := adaptiveBeta rHat w₂ w₁
  have hβ0 : 0 ≤ β := adaptiveBeta_nonneg hr0.le w₂ w₁
  have hβ1 : β < 1 := adaptiveBeta_lt_one hr1 hη
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  by_cases hγ1 : γ = 0 ∨ 1 ≤ γ
  · have hzero : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ = 0 :=
      gammaSafeguardFactor_eq_zero_of_zero_or_ge_one (adaptiveTol rHat w₂ w₁) w₂ w₁ hγ1
    rw [hzero, zero_mul, abs_zero]
    exact div_nonneg hβ0 h1β.le
  · push Not at hγ1
    rcases lt_or_eq_of_le (adaptiveGammaSafeguardFactor_mem_Icc hr0 w₂ w₁ γ).2 with hlt | heq
    · rw [lemma_gamma_bound_of_lt_one hr0 hr1 hη hγ1 hlt]
      rcases lt_trichotomy γ 0 with hneg | rfl | hpos
      · rw [realSign_of_neg hneg]
        ring_nf
        exact le_rfl
      · exact absurd rfl hγ1.1
      · rw [realSign_of_pos hpos, one_mul]
        exact div_le_div_of_nonneg_left hβ0 h1β (by linarith)
    · exact lemma_gamma_bound_of_eq_one hr0 hr1 hη heq

end LemmaThreeOne

section OptimizationGainBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `optGain` coincides with `andersonGain (innerₗ E)` on the two-step residual pair
`![w₂, w₁]` with affine weights `![1 - γ, γ]`. -/
lemma optGain_eq_andersonGain (w₂ w₁ : E) (γ : ℝ) :
    optGain w₂ w₁ γ = andersonGain (innerₗ E) ![w₂, w₁] ![1 - γ, γ] := by
  have hw : IsAffineWeight ![1 - γ, γ] := by
    simp [isAffineWeight_iff, Fin.sum_univ_two]
  have hcomb : affineComb ![w₂, w₁] ![1 - γ, γ] = w₂ - γ • (w₂ - w₁) := by
    simpa using affineComb_eq_sub_sum_sub ![w₂, w₁] hw
  rw [optGain_apply, andersonGain_def, hcomb, formNorm_innerₗ, formNorm_innerₗ]
  rfl

/-- The unconstrained depth-$1$ Anderson optimization gain satisfies $\theta_{k+1} \le 1$
(`\label{eq:opgain}`). -/
theorem optGain_na1Gamma_le_one (w₂ w₁ : E) :
    optGain w₂ w₁ (na1Gamma w₂ w₁) ≤ 1 := by
  rw [optGain_eq_andersonGain, na1Gamma_eq_andersonOneWeight]
  exact (isAndersonMinimizer_andersonOneWeight
    (isInnerProductForm_innerₗ E) w₂ w₁).andersonGain_le_one

/-- Damped optimization gain bound: for every $\lambda \in [0, 1]$,
$\theta_{k+1}^\lambda = \|w_{k+1} - \lambda \gamma_{k+1}(w_{k+1} - w_k)\| / \|w_{k+1}\| \le 1$. -/
theorem dampedOptGain_le_one_of_mem_Icc (w₂ w₁ : E) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    dampedOptGain w₂ w₁ lam (na1Gamma w₂ w₁) ≤ 1 := by
  by_cases hw₂ : w₂ = 0
  · simp [dampedOptGain_apply, hw₂]
  · have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂
    set γ := na1Gamma w₂ w₁
    have hopt : ‖w₂ - γ • (w₂ - w₁)‖ ≤ ‖w₂‖ := by
      have h := optGain_na1Gamma_le_one w₂ w₁
      rw [optGain_apply, div_le_one hw₂_pos] at h
      exact h
    have hdecomp : w₂ - (lam * γ) • (w₂ - w₁) =
        (1 - lam) • w₂ + lam • (w₂ - γ • (w₂ - w₁)) := by
      module
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    have hnorm : ‖w₂ - (lam * γ) • (w₂ - w₁)‖ ≤ ‖w₂‖ := by
      calc
        ‖w₂ - (lam * γ) • (w₂ - w₁)‖ = ‖(1 - lam) • w₂ + lam • (w₂ - γ • (w₂ - w₁))‖ := by
          rw [hdecomp]
        _ ≤ ‖(1 - lam) • w₂‖ + ‖lam • (w₂ - γ • (w₂ - w₁))‖ := norm_add_le _ _
        _ = (1 - lam) * ‖w₂‖ + lam * ‖w₂ - γ • (w₂ - w₁)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1lam, Real.norm_of_nonneg hlam0]
        _ ≤ (1 - lam) * ‖w₂‖ + lam * ‖w₂‖ := by
          gcongr
        _ = ‖w₂‖ := by ring
    rw [dampedOptGain_apply, div_le_one hw₂_pos]
    exact hnorm

/-- Fixed-parameter $\gamma$-safeguarding preserves $\theta_{k+1}^\lambda \le 1$ whenever
$r \ge 0$. -/
theorem dampedOptGain_gammaSafeguardFactor_le_one {r : ℝ} (hr : 0 ≤ r) (w₂ w₁ : E) :
    dampedOptGain w₂ w₁ (gammaSafeguardFactor r w₂ w₁ (na1Gamma w₂ w₁)) (na1Gamma w₂ w₁) ≤ 1 :=
  let h := gammaSafeguardFactor_mem_Icc hr w₂ w₁ (na1Gamma w₂ w₁)
  dampedOptGain_le_one_of_mem_Icc w₂ w₁ h.1 h.2

/-- Adaptive $\gamma$-safeguarding preserves $\theta_{k+1}^\lambda \le 1$ whenever
$\hat{r} > 0$. -/
theorem dampedOptGain_adaptiveGammaSafeguardFactor_le_one {rHat : ℝ} (hr : 0 < rHat)
    (w₂ w₁ : E) :
    dampedOptGain w₂ w₁ (adaptiveGammaSafeguardFactor rHat w₂ w₁ (na1Gamma w₂ w₁))
      (na1Gamma w₂ w₁) ≤ 1 :=
  let h := adaptiveGammaSafeguardFactor_mem_Icc hr w₂ w₁ (na1Gamma w₂ w₁)
  dampedOptGain_le_one_of_mem_Icc w₂ w₁ h.1 h.2

end OptimizationGainBounds

section DepthOneEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of `naDepthDiffSum` at depth $m = 1$ for $k \ge 1$. -/
private lemma naDepthDiffSum_one_apply (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k)
    (γ : Fin (min k 1) → ℝ) :
    naDepthDiffSum 1 x k γ = γ ⟨0, by omega⟩ • (x k - x (k - 1)) := by
  have hmin : min k 1 = 1 := Nat.min_eq_right hk
  rw [naDepthDiffSum_apply]
  have huniv : (Finset.univ : Finset (Fin (min k 1))) = {⟨0, by omega⟩} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext
    omega
  rw [huniv, Finset.sum_singleton]
  simp

/-- Evaluation of `naDepthStepDiffSum` at depth $m = 1$ for $k \ge 1$. -/
private lemma naDepthStepDiffSum_one_apply (f : E → E) (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k)
    (γ : Fin (min k 1) → ℝ) :
    naDepthStepDiffSum f 1 x k γ =
      γ ⟨0, by omega⟩ • (newtonStep f (x k) - newtonStep f (x (k - 1))) := by
  have hmin : min k 1 = 1 := Nat.min_eq_right hk
  rw [naDepthStepDiffSum_apply]
  have huniv : (Finset.univ : Finset (Fin (min k 1))) = {⟨0, by omega⟩} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext
    omega
  rw [huniv, Finset.sum_singleton]
  simp

/-- Characterization of `IsNADepthMinimizer` at depth $m = 1$ in terms of
`IsAndersonMinimizer (innerₗ E)`. -/
private lemma isNADepthMinimizer_one_iff_isAndersonMinimizer (f : E → E) (x : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) (γ : Fin (min k 1) → ℝ) :
    IsNADepthMinimizer f 1 x k γ ↔
      IsAndersonMinimizer (innerₗ E)
        ![newtonStep f (x k), newtonStep f (x (k - 1))]
        ![1 - γ ⟨0, by omega⟩, γ ⟨0, by omega⟩] := by
  set w₂ := newtonStep f (x k)
  set w₁ := newtonStep f (x (k - 1))
  set c := γ ⟨0, by omega⟩
  have hw : IsAffineWeight ![1 - c, c] := by
    simp [isAffineWeight_iff, Fin.sum_univ_two]
  have hcomb : affineComb ![w₂, w₁] ![1 - c, c] = w₂ - c • (w₂ - w₁) := by
    simpa using affineComb_eq_sub_sum_sub ![w₂, w₁] hw
  rw [isNADepthMinimizer_iff, isAndersonMinimizer_iff]
  simp only [naDepthStepDiffSum_one_apply f x hk, formNorm_innerₗ]
  refine ⟨fun hmin ↦ ⟨hw, fun α' hα' ↦ ?_⟩, fun ⟨_, hmin⟩ γ' ↦ ?_⟩
  · have hcomb' : affineComb ![w₂, w₁] α' = w₂ - (α' 1) • (w₂ - w₁) := by
      simpa using affineComb_eq_sub_sum_sub ![w₂, w₁] hα'
    rw [hcomb, hcomb']
    exact hmin (fun _ ↦ α' 1)
  · set α' : Fin 2 → ℝ := ![1 - γ' ⟨0, by omega⟩, γ' ⟨0, by omega⟩]
    have hα' : IsAffineWeight α' := by
      simp [α', isAffineWeight_iff, Fin.sum_univ_two]
    have hcomb' : affineComb ![w₂, w₁] α' = w₂ - (γ' ⟨0, by omega⟩) • (w₂ - w₁) := by
      simpa [α'] using affineComb_eq_sub_sum_sub ![w₂, w₁] hα'
    have h := hmin α' hα'
    rw [hcomb, hcomb'] at h
    exact h

/-- Every depth-$1$ Newton-Anderson sequence (`\label{alg:na1}`) is a depth-$m$ Newton-Anderson
sequence (`\label{alg:nam}`) at $m = 1$. -/
theorem isNA1Seq_imp_isNADepthSeq_one {f : E → E} {x : ℕ → E} (h : IsNA1Seq f x) :
    IsNADepthSeq f 1 x := by
  rcases h with ⟨hu0, hx1, hstep⟩
  refine ⟨hu0, hx1, fun k hk ↦ ?_⟩
  rcases hstep k hk with ⟨huk, hxk⟩
  set w₂ := newtonStep f (x k)
  set w₁ := newtonStep f (x (k - 1))
  refine ⟨fun _ ↦ na1Gamma w₂ w₁, huk, ?_, ?_⟩
  · rw [isNADepthMinimizer_one_iff_isAndersonMinimizer f x hk, na1Gamma_eq_andersonOneWeight]
    exact isAndersonMinimizer_andersonOneWeight (isInnerProductForm_innerₗ E) w₂ w₁
  · rw [naDepthDiffSum_one_apply x hk, naDepthStepDiffSum_one_apply f x hk, hxk, na1Step_apply,
      newtonNext_apply, ← smul_add]
    congr 1; congr 1; abel

/-- Equivalence between depth-$m$ Newton-Anderson (`\label{alg:nam}`) at $m = 1$ and depth-$1$
Newton-Anderson (`\label{alg:na1}`) whenever consecutive Newton steps are distinct
($w_{k+1} \ne w_k$). -/
theorem isNADepthSeq_one_iff_isNA1Seq {f : E → E} {x : ℕ → E}
    (hne : ∀ k : ℕ, 1 ≤ k → newtonStep f (x k) ≠ newtonStep f (x (k - 1))) :
    IsNADepthSeq f 1 x ↔ IsNA1Seq f x := by
  refine ⟨fun h ↦ ?_, isNA1Seq_imp_isNADepthSeq_one⟩
  rcases h with ⟨hu0, hx1, hstep⟩
  refine ⟨hu0, hx1, fun k hk ↦ ?_⟩
  rcases hstep k hk with ⟨γ, huk, hmin, hxk⟩
  rw [isNADepthMinimizer_one_iff_isAndersonMinimizer f x hk] at hmin
  have hγ_eq : γ ⟨0, by omega⟩ = na1Gamma (newtonStep f (x k)) (newtonStep f (x (k - 1))) := by
    rw [na1Gamma_eq_andersonOneWeight]
    exact eq_andersonOneWeight_of_isAndersonMinimizer (isInnerProductForm_innerₗ E)
      (hne k hk) hmin
  refine ⟨huk, ?_⟩
  rw [naDepthDiffSum_one_apply x hk, naDepthStepDiffSum_one_apply f x hk, hγ_eq] at hxk
  rw [hxk, na1Step_apply, newtonNext_apply, ← smul_add]
  congr 1; congr 1; abel

end DepthOneEquivalence

section AdaptiveCriteria

variable {E : Type*} [NormedAddCommGroup E]

/-- Verification of Criteria 3.1 (`\label{criteria}`): for $\hat{r} > 0$, the adaptive
safeguarding tolerance $r_{k+1} = \min\{\eta_{k+1}, \hat{r}\}$ satisfies all three design
requirements. -/
theorem adaptiveTol_satisfiesAdaptiveCriteria {rHat : ℝ} (hr0 : 0 < rHat) :
    SatisfiesAdaptiveCriteria (E := E) rHat (adaptiveTol rHat) := by
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun w₂ w₁ _ hlt ↦ ?_⟩, fun w₂ w₁ hge ↦ ?_, fun w htend ↦ ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) hlt
  · exact min_eq_right hge
  · have hev : ∀ᶠ k : ℕ in Filter.atTop, ‖w (k + 1)‖ / ‖w k‖ ≤ rHat :=
      htend.eventually (ge_mem_nhds hr0)
    refine htend.congr' ?_
    filter_upwards [hev] with k hk
    exact (min_eq_left hk).symm

end AdaptiveCriteria

end Papers.arxiv_2402_09295
