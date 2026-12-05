module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15603.NonPrivateFairness

/-!
# Pointwise Fairness, Utility, and Measurability Bounds for Algorithm 2

Formalizes the pointwise perturbation analysis from Appendix A of Hrad Ghoukasian and Shahab
Asoodeh, *Differentially Private Fair Binary Classifications* (`arXiv:2402.15603v2`), together with
parameter-and-noise measurability lemmas needed for the joint expectation and high-probability
theorems:

1. **Pointwise bounds for `postProcessFair` and `privateFairClassifier`**:
   - Perturbation bounds on statistical parity and disagreement
     (`randStatParityGap_postProcessFair_le`,
     `randTotalDisagreeProb_postProcessFair_le`,
     `randTotalDisagreeProb_sub_errStar_postProcessFair_le`).
   - **Appendix A Equation (4)** (`\label{eq:statistical_parity_upper_bound}`, lines 1057–1065,
     1189; derivation lines 1036–1066):
     $\Delta_{SP}(h^*_{\varepsilon', \delta', \mathrm{Fair}}) \le |e_0| + |e_1| + |d_0| + |d_1| \le
     |e_0| + |e_1| + |l_0| + |l_1|$
     (`randStatParityGap_privateFairClassifier_le_abs_err_add_shift`,
     `randStatParityGap_privateFairClassifier_le_abs_err_add_noise`).
   - **Appendix A utility gap inequality** (lines 1123–1171, 1194–1195):
     $\mathrm{totalDisagreeProb} - \mathrm{err}^* \le \frac{5}{2}(|e_0| + |e_1| + |d_0| + |d_1|) \le
     \frac{5}{2}(|e_0| + |e_1| + |l_0| + |l_1|)$ (`randTotalDisagreeProb_sub_alg2ErrStar_le_shift`,
     `randTotalDisagreeProb_sub_alg2ErrStar_le_noise`).
2. **Monotonicity, boundedness, and joint parameter-noise measurability**:
   - Monotonicity and boundedness of `errStar` (`errStar_anti_of_nonneg`,
     `errStar_mem_Icc_of_nonneg`) and unit-interval difference bound (`abs_sub_le_one_of_Icc`).
   - Measurability of `subPosProb`, `randStatParityGap`, `randTotalDisagreeProb`, `alg2ErrStar`,
     and empirical estimation error sums (`measurable_estErrSum`) both in Laplace noise $l \in
     \mathbb{R} \times \mathbb{R}$ and jointly in parameter-noise pairs $((\theta_0, \theta_1),
     (l_0, l_1))$.

## Main declarations

- `Papers.arxiv_2402_15603.randStatParityGap_postProcessFair_le`,
  `Papers.arxiv_2402_15603.randTotalDisagreeProb_postProcessFair_le`,
  `Papers.arxiv_2402_15603.randTotalDisagreeProb_sub_errStar_postProcessFair_le`: general
  perturbation bounds for `postProcessFair`.
- `Papers.arxiv_2402_15603.randStatParityGap_privateFairClassifier_le_abs_err_add_shift`,
  `Papers.arxiv_2402_15603.randStatParityGap_privateFairClassifier_le_abs_err_add_noise`,
  `Papers.arxiv_2402_15603.randTotalDisagreeProb_sub_alg2ErrStar_le_shift`,
  `Papers.arxiv_2402_15603.randTotalDisagreeProb_sub_alg2ErrStar_le_noise`: Appendix A Equation
  (4) and pointwise utility gap bounds.
- `Papers.arxiv_2402_15603.measurable_subPosProb_of_joint`,
  `Papers.arxiv_2402_15603.measurable_estErrSum`,
  `Papers.arxiv_2402_15603.measurable_randStatParityGap_privateFairClassifier`,
  `Papers.arxiv_2402_15603.measurable_randTotalDisagreeProb_privateFairClassifier`,
  `Papers.arxiv_2402_15603.measurable_alg2ErrStar`,
  `Papers.arxiv_2402_15603.measurable_randStatParityGap_privateFairClassifier_joint`,
  `Papers.arxiv_2402_15603.measurable_randTotalDisagreeProb_privateFairClassifier_joint`,
  `Papers.arxiv_2402_15603.measurable_alg2ErrStar_joint`: noise and joint parameter-noise
  measurability.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Appendix A, Equation (4) (`\label{eq:statistical_parity_upper_bound}`, lines 1057–1065;
    derivation lines 1036–1066), pointwise utility gap derivation (lines 1123–1171), and
    Proposition 4 pointwise bounds (lines 1189, 1194–1195).

## Formalization Notes

None in this module (all pointwise inequalities include the exact empirical estimation error terms
$e_0 = \bar{\alpha} - \alpha$ and $e_1 = \bar{\beta} - \beta$ as introduced in Appendix A lines
1056 and 1128).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_15603

/-! ### Pointwise statistical parity and utility bounds for Algorithm 2 (Appendix A) -/

section PointwiseBounds

private lemma abs_posProb_diff_of_le {α β αTilde βTilde : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hβ0 : 0 ≤ βTilde) (hβα : βTilde ≤ αTilde) (hα1 : αTilde ≤ 1) :
    |α * ((αTilde + βTilde) / (2 * αTilde)) -
        (β + (1 - β) * ((αTilde - βTilde) / (2 * (1 - βTilde))))| ≤
      |αTilde - α| + |βTilde - β| := by
  rcases hα with ⟨hα0, _⟩
  rcases hβ with ⟨hβ_ge0, _⟩
  rcases eq_or_lt_of_le (hβ0.trans hβα) with hαT0 | hαTpos
  · have hβT0 : βTilde = 0 := le_antisymm (hβα.trans hαT0.symm.le) hβ0
    subst hαT0; subst hβT0
    simp only [add_zero, mul_zero, div_zero, sub_self, zero_div, zero_sub, abs_neg]
    rw [abs_of_nonneg hα0, abs_of_nonneg hβ_ge0]
    linarith
  · rcases eq_or_lt_of_le (hβα.trans hα1) with hβT1 | hβTlt1
    · have hαT1 : αTilde = 1 := le_antisymm hα1 (hβT1.symm.le.trans hβα)
      subst hβT1; subst hαT1
      have h1 : α * ((1 + 1 : ℝ) / (2 * 1)) - (β + (1 - β) * ((1 - 1) / (2 * (1 - 1)))) =
          (1 - β) - (1 - α) := by ring
      rw [h1]
      refine (abs_sub (1 - β) (1 - α)).trans ?_
      linarith [le_abs_self (1 - α), le_abs_self (1 - β)]
    · let p₀ := (αTilde + βTilde) / (2 * αTilde)
      let p₁ := (αTilde - βTilde) / (2 * (1 - βTilde))
      have hp₀ : p₀ ∈ Set.Icc 0 1 := div_two_mul_left_mem_Icc hβ0 hβα
      have hp₁ : p₁ ∈ Set.Icc 0 1 := sub_div_two_mul_one_sub_mem_Icc_unit hβα hα1
      have hαp₀ : αTilde * p₀ = (αTilde + βTilde) / 2 := by
        dsimp [p₀]; field_simp [hαTpos.ne']
      have hβp₁ : βTilde + (1 - βTilde) * p₁ = (αTilde + βTilde) / 2 := by
        have hne : 1 - βTilde ≠ 0 := sub_ne_zero.mpr hβTlt1.ne'
        dsimp [p₁]; field_simp [hne]; ring
      have hid : α * p₀ - (β + (1 - β) * p₁) =
          (βTilde - β) * (1 - p₁) - (αTilde - α) * p₀ := by
        calc
          α * p₀ - (β + (1 - β) * p₁)
              = (αTilde * p₀ - (αTilde - α) * p₀) -
                  ((βTilde + (1 - βTilde) * p₁) - (βTilde - β) * (1 - p₁)) := by ring
          _ = (βTilde - β) * (1 - p₁) - (αTilde - α) * p₀ := by
            rw [hαp₀, hβp₁]; ring
      change |α * p₀ - (β + (1 - β) * p₁)| ≤ |αTilde - α| + |βTilde - β|
      rw [hid]
      calc
        |(βTilde - β) * (1 - p₁) - (αTilde - α) * p₀|
            ≤ |(βTilde - β) * (1 - p₁)| + |(αTilde - α) * p₀| := abs_sub _ _
        _ = |βTilde - β| * |1 - p₁| + |αTilde - α| * |p₀| := by rw [abs_mul, abs_mul]
        _ ≤ |βTilde - β| * 1 + |αTilde - α| * 1 := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          · rw [abs_of_nonneg (sub_nonneg.mpr hp₁.2)]; linarith [hp₁.1]
          · rw [abs_of_nonneg hp₀.1]; exact hp₀.2
        _ = |αTilde - α| + |βTilde - β| := by ring

private lemma disagree_sum_le_of_le {α β αTilde βTilde : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hβ0 : 0 ≤ βTilde) (hβα : βTilde ≤ αTilde) (hα1 : αTilde ≤ 1) :
    α * (1 - (αTilde + βTilde) / (2 * αTilde)) +
        (1 - β) * ((αTilde - βTilde) / (2 * (1 - βTilde))) ≤
      |α - β| + (3 / 2 : ℝ) * (|αTilde - α| + |βTilde - β|) := by
  rcases hα with ⟨hα0, _⟩
  rcases hβ with ⟨_, _⟩
  rcases eq_or_lt_of_le (hβ0.trans hβα) with hαT0 | hαTpos
  · have hβT0 : βTilde = 0 := le_antisymm (hβα.trans hαT0.symm.le) hβ0
    subst hαT0; subst hβT0
    simp only [add_zero, mul_zero, div_zero, sub_zero, mul_one, sub_self, zero_div, zero_sub,
      abs_neg]
    rw [abs_of_nonneg hα0]
    linarith [abs_nonneg (α - β), abs_nonneg β]
  · rcases eq_or_lt_of_le (hβα.trans hα1) with hβT1 | hβTlt1
    · have hαT1 : αTilde = 1 := le_antisymm hα1 (hβT1.symm.le.trans hβα)
      subst hβT1; subst hαT1
      have h0 : α * (1 - (1 + 1 : ℝ) / (2 * 1)) + (1 - β) * ((1 - 1) / (2 * (1 - 1))) = 0 := by
        norm_num
      rw [h0]
      positivity
    · let q₀ := (αTilde - βTilde) / (2 * αTilde)
      let p₁ := (αTilde - βTilde) / (2 * (1 - βTilde))
      have hq₀_eq : 1 - (αTilde + βTilde) / (2 * αTilde) = q₀ := by
        dsimp [q₀]; field_simp [hαTpos.ne']; ring
      have hq₀ : q₀ ∈ Set.Icc 0 (1 / 2) := by
        refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hp₁ : p₁ ∈ Set.Icc 0 (1 / 2) := sub_div_two_mul_one_sub_mem_Icc hβα hα1
      have hαq₀ : αTilde * q₀ = (αTilde - βTilde) / 2 := by
        dsimp [q₀]; field_simp [hαTpos.ne']
      have hβp₁ : (1 - βTilde) * p₁ = (αTilde - βTilde) / 2 := by
        have hne : 1 - βTilde ≠ 0 := sub_ne_zero.mpr hβTlt1.ne'
        dsimp [p₁]; field_simp [hne]
      have hid : α * q₀ + (1 - β) * p₁ =
          (αTilde - βTilde) + (βTilde - β) * p₁ - (αTilde - α) * q₀ := by
        calc
          α * q₀ + (1 - β) * p₁
              = (αTilde * q₀ - (αTilde - α) * q₀) +
                  ((1 - βTilde) * p₁ + (βTilde - β) * p₁) := by ring
          _ = (αTilde - βTilde) + (βTilde - β) * p₁ - (αTilde - α) * q₀ := by
            rw [hαq₀, hβp₁]; ring
      have hdiff : αTilde - βTilde ≤ |α - β| + |αTilde - α| + |βTilde - β| := by
        have h1 : αTilde - βTilde = (α - β) + (αTilde - α) - (βTilde - β) := by ring
        linarith [le_abs_self (α - β), le_abs_self (αTilde - α), neg_le_abs (βTilde - β)]
      have hq₀_term : -(αTilde - α) * q₀ ≤ (1 / 2 : ℝ) * |αTilde - α| := by
        calc
          -(αTilde - α) * q₀ ≤ |αTilde - α| * q₀ :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) hq₀.1
          _ ≤ |αTilde - α| * (1 / 2) :=
            mul_le_mul_of_nonneg_left hq₀.2 (abs_nonneg _)
          _ = (1 / 2 : ℝ) * |αTilde - α| := by ring
      have hp₁_term : (βTilde - β) * p₁ ≤ (1 / 2 : ℝ) * |βTilde - β| := by
        calc
          (βTilde - β) * p₁ ≤ |βTilde - β| * p₁ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hp₁.1
          _ ≤ |βTilde - β| * (1 / 2) :=
            mul_le_mul_of_nonneg_left hp₁.2 (abs_nonneg _)
          _ = (1 / 2 : ℝ) * |βTilde - β| := by ring
      rw [hq₀_eq, hid]
      linarith

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise statistical parity bound for `postProcessFair` (Appendix A, Equation (4)
`\label{eq:statistical_parity_upper_bound}`, lines 1057–1065; derivation lines 1036–1066): for any
$\tilde{\alpha}, \tilde{\beta} \in [0, 1]$,
$$\Delta_{SP}(\mathrm{postProcessFair}\,h_0\,h_1\,\tilde{\alpha}\,\tilde{\beta}) \le
  |\tilde{\alpha} - \alpha| + |\tilde{\beta} - \beta|.$$ -/
theorem randStatParityGap_postProcessFair_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {αTilde βTilde : ℝ} (hαT : αTilde ∈ Set.Icc 0 1) (hβT : βTilde ∈ Set.Icc 0 1) :
    randStatParityGap μ₀ μ₁ (postProcessFair h₀ h₁ αTilde βTilde) ≤
      |αTilde - subPosProb μ₀ h₀| + |βTilde - subPosProb μ₁ h₁| := by
  have hα := subPosProb_mem_Icc μ₀ h₀
  have hβ := subPosProb_mem_Icc μ₁ h₁
  rw [randStatParityGap_def]
  rcases le_or_gt βTilde αTilde with hβα | hαβ
  · rw [randGroupPosProb_postProcessFair_false_of_le μ₀ h₀ h₁ hβT.1 hβα,
      randGroupPosProb_postProcessFair_true_of_le μ₁ h₀ h₁ hh₁ hβα hαT.2]
    exact abs_posProb_diff_of_le hα hβ hβT.1 hβα hαT.2
  · rw [randGroupPosProb_postProcessFair_false_of_lt μ₀ h₀ h₁ hh₀ hαβ hβT.2,
      randGroupPosProb_postProcessFair_true_of_lt μ₁ h₀ h₁ hαT.1 hαβ,
      abs_sub_comm, add_comm αTilde βTilde,
      add_comm |αTilde - subPosProb μ₀ h₀| |βTilde - subPosProb μ₁ h₁|]
    exact abs_posProb_diff_of_le hβ hα hαT.1 hαβ.le hβT.2

/-- Pointwise total disagreement bound for `postProcessFair` (Appendix A, lines 1125–1130 and
1164–1170): for any $\tilde{\alpha}, \tilde{\beta} \in [0, 1]$,
$$\mathbb{P}_{\mu^X_0}(h_{\mathrm{Fair}}(X, 0) \neq h_0(X)) +
  \mathbb{P}_{\mu^X_1}(h_{\mathrm{Fair}}(X, 1) \neq h_1(X)) \le
  |\alpha - \beta| + \frac{3}{2}\bigl(|\tilde{\alpha} - \alpha| +
    |\tilde{\beta} - \beta|\bigr).$$ -/
theorem randTotalDisagreeProb_postProcessFair_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {αTilde βTilde : ℝ} (hαT : αTilde ∈ Set.Icc 0 1) (hβT : βTilde ∈ Set.Icc 0 1) :
    randTotalDisagreeProb μ₀ μ₁ (postProcessFair h₀ h₁ αTilde βTilde) h₀ h₁ ≤
      |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| +
        (3 / 2 : ℝ) * (|αTilde - subPosProb μ₀ h₀| + |βTilde - subPosProb μ₁ h₁|) := by
  have hα := subPosProb_mem_Icc μ₀ h₀
  have hβ := subPosProb_mem_Icc μ₁ h₁
  rw [randTotalDisagreeProb_def]
  rcases le_or_gt βTilde αTilde with hβα | hαβ
  · rw [randSubDisagreeProb_postProcessFair_false_of_le μ₀ h₀ h₁ hβT.1 hβα,
      randSubDisagreeProb_postProcessFair_true_of_le μ₁ h₀ h₁ hh₁ hβα hαT.2]
    exact disagree_sum_le_of_le hα hβ hβT.1 hβα hαT.2
  · rw [randSubDisagreeProb_postProcessFair_false_of_lt μ₀ h₀ h₁ hh₀ hαβ hβT.2,
      randSubDisagreeProb_postProcessFair_true_of_lt μ₁ h₀ h₁ hαT.1 hαβ,
      add_comm ((1 - subPosProb μ₀ h₀) * _), add_comm αTilde βTilde,
      abs_sub_comm (subPosProb μ₀ h₀) (subPosProb μ₁ h₁),
      add_comm |αTilde - subPosProb μ₀ h₀| |βTilde - subPosProb μ₁ h₁|]
    exact disagree_sum_le_of_le hβ hα hαT.1 hαβ.le hβT.2

/-- Pointwise utility gap bound for `postProcessFair` relative to $\mathrm{err}^*$: for any
$\tilde{\alpha}, \tilde{\beta} \in [0, 1]$,
$$\text{disagreement}(\mathrm{postProcessFair}\,h_0\,h_1\,\tilde{\alpha}\,\tilde{\beta}) -
  \mathrm{err}^*\bigl(h_0, h_1,
    \Delta_{SP}(\mathrm{postProcessFair}\,h_0\,h_1\,\tilde{\alpha}\,\tilde{\beta})\bigr) \le
  \frac{5}{2}\bigl(|\tilde{\alpha} - \alpha| + |\tilde{\beta} - \beta|\bigr).$$ -/
theorem randTotalDisagreeProb_sub_errStar_postProcessFair_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {αTilde βTilde : ℝ} (hαT : αTilde ∈ Set.Icc 0 1) (hβT : βTilde ∈ Set.Icc 0 1) :
    randTotalDisagreeProb μ₀ μ₁ (postProcessFair h₀ h₁ αTilde βTilde) h₀ h₁ -
        errStar μ₀ μ₁ h₀ h₁
          (randStatParityGap μ₀ μ₁ (postProcessFair h₀ h₁ αTilde βTilde)) ≤
      (5 / 2 : ℝ) * (|αTilde - subPosProb μ₀ h₀| + |βTilde - subPosProb μ₁ h₁|) := by
  have hSP := randStatParityGap_postProcessFair_le μ₀ μ₁ h₀ h₁ hh₀ hh₁ hαT hβT
  have hDis := randTotalDisagreeProb_postProcessFair_le μ₀ μ₁ h₀ h₁ hh₀ hh₁ hαT hβT
  have herr := sub_le_errStar μ₀ μ₁ h₀ h₁
    (randStatParityGap_nonneg μ₀ μ₁ (postProcessFair h₀ h₁ αTilde βTilde))
  linarith

/-- **Appendix A, Equation (4)** (`\label{eq:statistical_parity_upper_bound}`, lines 1057–1065;
derivation lines 1036–1066): for every realization $l = (l_0, l_1)$ of the Laplace noise in
Algorithm 2, with empirical estimation errors $e_0 = \bar{\alpha} - \alpha$ and
$e_1 = \bar{\beta} - \beta$ (line 1056) and projected noise shifts
$d_0 = \tilde{\alpha} - \bar{\alpha}$ and $d_1 = \tilde{\beta} - \bar{\beta}$,
$$\Delta_{SP}(h^*_{\varepsilon', \delta', \mathrm{Fair}}) \le |e_0| + |e_1| + |d_0| + |d_1|.$$ -/
theorem randStatParityGap_privateFairClassifier_le_abs_err_add_shift
    {n₀ n₁ : ℕ} (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (h₀ h₁ : X → Bool)
    (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) (l : ℝ × ℝ) :
    randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) ≤
      |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| +
        |noisyPosRate D₀ h₀ l.1 - empiricalPosRate D₀ h₀| +
        |noisyPosRate D₁ h₁ l.2 - empiricalPosRate D₁ h₁| := by
  rw [privateFairClassifier_def]
  have hSP := randStatParityGap_postProcessFair_le μ₀ μ₁ h₀ h₁ hh₀ hh₁
    (noisyPosRate_mem_Icc D₀ h₀ l.1) (noisyPosRate_mem_Icc D₁ h₁ l.2)
  have htri₀ := abs_sub_le (noisyPosRate D₀ h₀ l.1) (empiricalPosRate D₀ h₀) (subPosProb μ₀ h₀)
  have htri₁ := abs_sub_le (noisyPosRate D₁ h₁ l.2) (empiricalPosRate D₁ h₁) (subPosProb μ₁ h₁)
  linarith

/-- **Appendix A, Equation (4) with projection contraction**
(`\label{eq:statistical_parity_upper_bound}`, lines 1057–1065, 1094, and Proposition 4 proof line
1189): since $|d_0| \le |l_0|$ and $|d_1| \le |l_1|$ after $[0, 1]$-projection, for every noise
realization $l = (l_0, l_1)$,
$$\Delta_{SP}(h^*_{\varepsilon', \delta', \mathrm{Fair}}) \le
  |e_0| + |e_1| + |l_0| + |l_1|.$$ -/
theorem randStatParityGap_privateFairClassifier_le_abs_err_add_noise
    {n₀ n₁ : ℕ} (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (h₀ h₁ : X → Bool)
    (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) (l : ℝ × ℝ) :
    randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) ≤
      |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| + |l.1| + |l.2| := by
  have hshift :=
    randStatParityGap_privateFairClassifier_le_abs_err_add_shift μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ l
  have hd₀ : |noisyPosRate D₀ h₀ l.1 - empiricalPosRate D₀ h₀| ≤ |l.1| := by
    rw [noisyPosRate_def]
    exact abs_projUnit_add_sub_le (empiricalPosRate_mem_Icc D₀ h₀) l.1
  have hd₁ : |noisyPosRate D₁ h₁ l.2 - empiricalPosRate D₁ h₁| ≤ |l.2| := by
    rw [noisyPosRate_def]
    exact abs_projUnit_add_sub_le (empiricalPosRate_mem_Icc D₁ h₁) l.2
  linarith

/-- **Appendix A, pointwise utility gap bound in terms of $(e_0, e_1, d_0, d_1)$** (lines
1123–1171, with substitution at line 1128): for every noise realization $l = (l_0, l_1)$ in
Algorithm 2 (with input classifiers $h^*_{\varepsilon, \delta, 0}$ and
$h^*_{\varepsilon, \delta, 1}$),
$$\mathbb{P}_{\mu^X_0}({h^*_{\varepsilon', \delta', \mathrm{Fair}}}_0(X) \neq
    h^*_{\varepsilon, \delta, 0}(X)) +
  \mathbb{P}_{\mu^X_1}({h^*_{\varepsilon', \delta', \mathrm{Fair}}}_1(X) \neq
    h^*_{\varepsilon, \delta, 1}(X)) -
  \mathrm{err}^*(h^*_{\varepsilon, \delta, 0}, h^*_{\varepsilon, \delta, 1}) \le
  \frac{5}{2}\bigl(|e_0| + |e_1| + |d_0| + |d_1|\bigr).$$ -/
theorem randTotalDisagreeProb_sub_alg2ErrStar_le_shift
    {n₀ n₁ : ℕ} (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (h₀ h₁ : X → Bool)
    (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) (l : ℝ × ℝ) :
    randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁ -
        alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l ≤
      (5 / 2 : ℝ) * (|empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| +
        |noisyPosRate D₀ h₀ l.1 - empiricalPosRate D₀ h₀| +
        |noisyPosRate D₁ h₁ l.2 - empiricalPosRate D₁ h₁|) := by
  rw [alg2ErrStar_def, privateFairClassifier_def]
  have hU := randTotalDisagreeProb_sub_errStar_postProcessFair_le μ₀ μ₁ h₀ h₁ hh₀ hh₁
    (noisyPosRate_mem_Icc D₀ h₀ l.1) (noisyPosRate_mem_Icc D₁ h₁ l.2)
  have htri₀ := abs_sub_le (noisyPosRate D₀ h₀ l.1) (empiricalPosRate D₀ h₀) (subPosProb μ₀ h₀)
  have htri₁ := abs_sub_le (noisyPosRate D₁ h₁ l.2) (empiricalPosRate D₁ h₁) (subPosProb μ₁ h₁)
  linarith

/-- **Appendix A, pointwise utility gap bound in terms of $(e_0, e_1, l_0, l_1)$** (lines
1094, 1123–1171, and Proposition 4 proof lines 1194–1195): for every noise realization
$l = (l_0, l_1)$ in Algorithm 2 (with input classifiers $h^*_{\varepsilon, \delta, 0}$ and
$h^*_{\varepsilon, \delta, 1}$),
$$\mathbb{P}_{\mu^X_0}({h^*_{\varepsilon', \delta', \mathrm{Fair}}}_0(X) \neq
    h^*_{\varepsilon, \delta, 0}(X)) +
  \mathbb{P}_{\mu^X_1}({h^*_{\varepsilon', \delta', \mathrm{Fair}}}_1(X) \neq
    h^*_{\varepsilon, \delta, 1}(X)) -
  \mathrm{err}^*(h^*_{\varepsilon, \delta, 0}, h^*_{\varepsilon, \delta, 1}) \le
  \frac{5}{2}\bigl(|e_0| + |e_1| + |l_0| + |l_1|\bigr).$$ -/
theorem randTotalDisagreeProb_sub_alg2ErrStar_le_noise
    {n₀ n₁ : ℕ} (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (h₀ h₁ : X → Bool)
    (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) (l : ℝ × ℝ) :
    randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁ -
        alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l ≤
      (5 / 2 : ℝ) * (|empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| + |l.1| + |l.2|) := by
  have hshift :=
    randTotalDisagreeProb_sub_alg2ErrStar_le_shift μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ l
  have hd₀ : |noisyPosRate D₀ h₀ l.1 - empiricalPosRate D₀ h₀| ≤ |l.1| := by
    rw [noisyPosRate_def]
    exact abs_projUnit_add_sub_le (empiricalPosRate_mem_Icc D₀ h₀) l.1
  have hd₁ : |noisyPosRate D₁ h₁ l.2 - empiricalPosRate D₁ h₁| ≤ |l.2| := by
    rw [noisyPosRate_def]
    exact abs_projUnit_add_sub_le (empiricalPosRate_mem_Icc D₁ h₁) l.2
  linarith

end PointwiseBounds

/-! ### Boundedness of `errStar` and joint parameter-noise measurability -/

section MeasurabilityAndErrStarBounds

variable {X : Type*} [MeasurableSpace X]

/-- For $a, b \in [0, 1]$, their absolute difference $|a - b|$ is at most $1$. -/
lemma abs_sub_le_one_of_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    |a - b| ≤ 1 := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩

/-- For $\gamma_1 \le \gamma_2$ with $0 \le \gamma_1$, expanding the fairness tolerance from
$\gamma_1$ to $\gamma_2$ can only decrease $\mathrm{err}^*(\mu_0, \mu_1, h_0, h_1, \gamma)$. -/
theorem errStar_anti_of_nonneg (μ₀ μ₁ : Measure X)
    (h₀ h₁ : X → Bool) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (h12 : γ₁ ≤ γ₂) :
    errStar μ₀ μ₁ h₀ h₁ γ₂ ≤ errStar μ₀ μ₁ h₀ h₁ γ₁ := by
  rw [errStar_def, errStar_def]
  refine csInf_le_csInf (bddBelow_image_isRandStatParity μ₀ μ₁ h₀ h₁ γ₂)
    ((nonempty_isRandStatParity μ₀ μ₁ hγ₁).image _) ?_
  refine Set.image_mono ?_
  intro h hh
  exact (isRandStatParity_iff μ₀ μ₁ h γ₂).mpr (((isRandStatParity_iff μ₀ μ₁ h γ₁).mp hh).trans h12)

/-- Nonnegativity and upper bound $\mathrm{err}^*(\mu_0, \mu_1, h_0, h_1, \gamma) \in [0, 2]$ for
every $\gamma \ge 0$. -/
theorem errStar_mem_Icc_of_nonneg (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) {γ : ℝ} (hγ : 0 ≤ γ) :
    errStar μ₀ μ₁ h₀ h₁ γ ∈ Set.Icc 0 2 := by
  refine ⟨errStar_nonneg μ₀ μ₁ h₀ h₁ γ, ?_⟩
  have hFair : IsRandStatParity μ₀ μ₁ (fun _ _ ↦ false) γ := by
    rw [isRandStatParity_iff, randStatParityGap_const_false]
    exact hγ
  have hle := errStar_le_of_isRandStatParity μ₀ μ₁ h₀ h₁ hFair
  refine hle.trans ?_
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [randTotalDisagreeProb_def, randSubDisagreeProb_def, randSubDisagreeProb_def]
  have h0 :
      (μ₀.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : X × ℝ | (false : Bool) ≠ h₀ p.1} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h1 :
      (μ₁.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : X × ℝ | (false : Bool) ≠ h₁ p.1} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  linarith

/-- Measurability of `θ ↦ subPosProb μa (eval θ)` for a jointly measurable parametric classifier
family `eval : Θ → X → Bool`. -/
theorem measurable_subPosProb_of_joint {Θ : Type*} [MeasurableSpace Θ]
    (μa : Measure X) [SFinite μa] {eval : Θ → X → Bool}
    (heval : Measurable (fun p : Θ × X ↦ eval p.1 p.2)) :
    Measurable (fun θ : Θ ↦ subPosProb μa (eval θ)) := by
  have hS : MeasurableSet {p : Θ × X | eval p.1 p.2 = true} :=
    heval (MeasurableSet.singleton true)
  have hm : Measurable (fun θ : Θ ↦ μa {x : X | eval θ x = true}) :=
    measurable_measure_prodMk_left hS
  simp_rw [subPosProb_def, MeasureTheory.measureReal_def]
  exact ENNReal.measurable_toReal.comp hm

/-- Joint parameter measurability of the empirical estimation error sum $|e_0(\theta_0)| +
|e_1(\theta_1)|$ for jointly measurable classifier families `eval₀, eval₁`. -/
theorem measurable_estErrSum {Θ₀ Θ₁ : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (μ₀ μ₁ : Measure X) [SFinite μ₀] [SFinite μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    {eval₀ : Θ₀ → X → Bool} {eval₁ : Θ₁ → X → Bool}
    (heval₀ : Measurable (fun p : Θ₀ × X ↦ eval₀ p.1 p.2))
    (heval₁ : Measurable (fun p : Θ₁ × X ↦ eval₁ p.1 p.2)) :
    Measurable (fun θ : Θ₀ × Θ₁ ↦
      |empiricalPosRate D₀ (eval₀ θ.1) - subPosProb μ₀ (eval₀ θ.1)| +
        |empiricalPosRate D₁ (eval₁ θ.2) - subPosProb μ₁ (eval₁ θ.2)|) := by
  have he₀ : ∀ i : Fin n₀, Measurable (fun θ₀ ↦ eval₀ θ₀ (D₀ i)) :=
    fun i ↦ heval₀.comp (measurable_id.prodMk measurable_const)
  have he₁ : ∀ i : Fin n₁, Measurable (fun θ₁ ↦ eval₁ θ₁ (D₁ i)) :=
    fun i ↦ heval₁.comp (measurable_id.prodMk measurable_const)
  have hm₀ : Measurable (fun θ : Θ₀ × Θ₁ ↦
      |empiricalPosRate D₀ (eval₀ θ.1) - subPosProb μ₀ (eval₀ θ.1)|) :=
    (((measurable_empiricalPosRate D₀ he₀).comp measurable_fst).sub
      ((measurable_subPosProb_of_joint μ₀ heval₀).comp measurable_fst)).norm
  have hm₁ : Measurable (fun θ : Θ₀ × Θ₁ ↦
      |empiricalPosRate D₁ (eval₁ θ.2) - subPosProb μ₁ (eval₁ θ.2)|) :=
    (((measurable_empiricalPosRate D₁ he₁).comp measurable_snd).sub
      ((measurable_subPosProb_of_joint μ₁ heval₁).comp measurable_snd)).norm
  exact hm₀.add hm₁

/-- Parameter-and-noise measurability of `q ↦ randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁
(eval₀ q.1.1) (eval₁ q.1.2) q.2)` for jointly measurable parametric families `eval₀, eval₁`. -/
theorem measurable_randStatParityGap_privateFairClassifier_joint {Θ₀ Θ₁ : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    {eval₀ : Θ₀ → X → Bool} {eval₁ : Θ₁ → X → Bool}
    (heval₀ : Measurable (fun p : Θ₀ × X ↦ eval₀ p.1 p.2))
    (heval₁ : Measurable (fun p : Θ₁ × X ↦ eval₁ p.1 p.2)) :
    Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
      randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2)) := by
  let α : (Θ₀ × Θ₁) × (ℝ × ℝ) → ℝ := fun q ↦ subPosProb μ₀ (eval₀ q.1.1)
  let β : (Θ₀ × Θ₁) × (ℝ × ℝ) → ℝ := fun q ↦ subPosProb μ₁ (eval₁ q.1.2)
  let αT : (Θ₀ × Θ₁) × (ℝ × ℝ) → ℝ := fun q ↦ noisyPosRate D₀ (eval₀ q.1.1) q.2.1
  let βT : (Θ₀ × Θ₁) × (ℝ × ℝ) → ℝ := fun q ↦ noisyPosRate D₁ (eval₁ q.1.2) q.2.2
  have hα : Measurable α :=
    (measurable_subPosProb_of_joint μ₀ heval₀).comp (measurable_fst.comp measurable_fst)
  have hβ : Measurable β :=
    (measurable_subPosProb_of_joint μ₁ heval₁).comp (measurable_snd.comp measurable_fst)
  have he₀ : ∀ i : Fin n₀, Measurable (fun θ₀ ↦ eval₀ θ₀ (D₀ i)) :=
    fun i ↦ heval₀.comp (measurable_id.prodMk measurable_const)
  have he₁ : ∀ i : Fin n₁, Measurable (fun θ₁ ↦ eval₁ θ₁ (D₁ i)) :=
    fun i ↦ heval₁.comp (measurable_id.prodMk measurable_const)
  have hαT : Measurable αT :=
    (measurable_noisyPosRate D₀ he₀).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hβT : Measurable βT :=
    (measurable_noisyPosRate D₁ he₁).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hS : MeasurableSet {q : (Θ₀ × Θ₁) × (ℝ × ℝ) | βT q ≤ αT q} := measurableSet_le hβT hαT
  have hEq :
      (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
        randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2)) =
        fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
          |(if βT q ≤ αT q then
              α q * ((αT q + βT q) / (2 * αT q))
            else
              α q + (1 - α q) * ((βT q - αT q) / (2 * (1 - αT q)))) -
           (if βT q ≤ αT q then
              β q + (1 - β q) * ((αT q - βT q) / (2 * (1 - βT q)))
            else
              β q * ((αT q + βT q) / (2 * βT q)))| := by
    ext q
    have hh₀ : Measurable (eval₀ q.1.1) := heval₀.comp measurable_prodMk_left
    have hh₁ : Measurable (eval₁ q.1.2) := heval₁.comp measurable_prodMk_left
    rw [randStatParityGap_def, privateFairClassifier_def,
      randGroupPosProb_postProcessFair_false_eq μ₀ (eval₀ q.1.1) (eval₁ q.1.2) hh₀
        (noisyPosRate_mem_Icc D₁ (eval₁ q.1.2) q.2.2),
      randGroupPosProb_postProcessFair_true_eq μ₁ (eval₀ q.1.1) (eval₁ q.1.2) hh₁
        (noisyPosRate_mem_Icc D₀ (eval₀ q.1.1) q.2.1)]
  rw [hEq]
  have hm₀ :
      Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
        if βT q ≤ αT q then
          α q * ((αT q + βT q) / (2 * αT q))
        else
          α q + (1 - α q) * ((βT q - αT q) / (2 * (1 - αT q)))) :=
    Measurable.ite hS
      (hα.mul ((hαT.add hβT).div (measurable_const.mul hαT)))
      (hα.add ((measurable_const.sub hα).mul
        ((hβT.sub hαT).div (measurable_const.mul (measurable_const.sub hαT)))))
  have hm₁ :
      Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
        if βT q ≤ αT q then
          β q + (1 - β q) * ((αT q - βT q) / (2 * (1 - βT q)))
        else
          β q * ((αT q + βT q) / (2 * βT q))) :=
    Measurable.ite hS
      (hβ.add ((measurable_const.sub hβ).mul
        ((hαT.sub hβT).div (measurable_const.mul (measurable_const.sub hβT)))))
      (hβ.mul ((hαT.add hβT).div (measurable_const.mul hβT)))
  exact (hm₀.sub hm₁).norm

/-- Parameter-and-noise measurability of `q ↦ randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier
D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2) (eval₀ q.1.1) (eval₁ q.1.2)` for jointly measurable
parametric families `eval₀, eval₁`. -/
theorem measurable_randTotalDisagreeProb_privateFairClassifier_joint {Θ₀ Θ₁ : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    {eval₀ : Θ₀ → X → Bool} {eval₁ : Θ₁ → X → Bool}
    (heval₀ : Measurable (fun p : Θ₀ × X ↦ eval₀ p.1 p.2))
    (heval₁ : Measurable (fun p : Θ₁ × X ↦ eval₁ p.1 p.2)) :
    Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
      randTotalDisagreeProb μ₀ μ₁
        (privateFairClassifier D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2)
        (eval₀ q.1.1) (eval₁ q.1.2)) := by
  let α : (Θ₀ × Θ₁) × (ℝ × ℝ) → ℝ := fun q ↦ subPosProb μ₀ (eval₀ q.1.1)
  let β : (Θ₀ × Θ₁) × (ℝ × ℝ) → ℝ := fun q ↦ subPosProb μ₁ (eval₁ q.1.2)
  let αT : (Θ₀ × Θ₁) × (ℝ × ℝ) → ℝ := fun q ↦ noisyPosRate D₀ (eval₀ q.1.1) q.2.1
  let βT : (Θ₀ × Θ₁) × (ℝ × ℝ) → ℝ := fun q ↦ noisyPosRate D₁ (eval₁ q.1.2) q.2.2
  have hα : Measurable α :=
    (measurable_subPosProb_of_joint μ₀ heval₀).comp (measurable_fst.comp measurable_fst)
  have hβ : Measurable β :=
    (measurable_subPosProb_of_joint μ₁ heval₁).comp (measurable_snd.comp measurable_fst)
  have he₀ : ∀ i : Fin n₀, Measurable (fun θ₀ ↦ eval₀ θ₀ (D₀ i)) :=
    fun i ↦ heval₀.comp (measurable_id.prodMk measurable_const)
  have he₁ : ∀ i : Fin n₁, Measurable (fun θ₁ ↦ eval₁ θ₁ (D₁ i)) :=
    fun i ↦ heval₁.comp (measurable_id.prodMk measurable_const)
  have hαT : Measurable αT :=
    (measurable_noisyPosRate D₀ he₀).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hβT : Measurable βT :=
    (measurable_noisyPosRate D₁ he₁).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hS : MeasurableSet {q : (Θ₀ × Θ₁) × (ℝ × ℝ) | βT q ≤ αT q} := measurableSet_le hβT hαT
  have hEq :
      (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
        randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2)
          (eval₀ q.1.1) (eval₁ q.1.2)) =
        fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
          (if βT q ≤ αT q then
              α q * (1 - (αT q + βT q) / (2 * αT q))
            else
              (1 - α q) * ((βT q - αT q) / (2 * (1 - αT q)))) +
           (if βT q ≤ αT q then
              (1 - β q) * ((αT q - βT q) / (2 * (1 - βT q)))
            else
              β q * (1 - (αT q + βT q) / (2 * βT q))) := by
    ext q
    have hh₀ : Measurable (eval₀ q.1.1) := heval₀.comp measurable_prodMk_left
    have hh₁ : Measurable (eval₁ q.1.2) := heval₁.comp measurable_prodMk_left
    rw [randTotalDisagreeProb_def, privateFairClassifier_def,
      randSubDisagreeProb_postProcessFair_false_eq μ₀ (eval₀ q.1.1) (eval₁ q.1.2) hh₀
        (noisyPosRate_mem_Icc D₁ (eval₁ q.1.2) q.2.2),
      randSubDisagreeProb_postProcessFair_true_eq μ₁ (eval₀ q.1.1) (eval₁ q.1.2) hh₁
        (noisyPosRate_mem_Icc D₀ (eval₀ q.1.1) q.2.1)]
  rw [hEq]
  have hm₀ :
      Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
        if βT q ≤ αT q then
          α q * (1 - (αT q + βT q) / (2 * αT q))
        else
          (1 - α q) * ((βT q - αT q) / (2 * (1 - αT q)))) :=
    Measurable.ite hS
      (hα.mul (measurable_const.sub ((hαT.add hβT).div (measurable_const.mul hαT))))
      ((measurable_const.sub hα).mul
        ((hβT.sub hαT).div (measurable_const.mul (measurable_const.sub hαT))))
  have hm₁ :
      Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
        if βT q ≤ αT q then
          (1 - β q) * ((αT q - βT q) / (2 * (1 - βT q)))
        else
          β q * (1 - (αT q + βT q) / (2 * βT q))) :=
    Measurable.ite hS
      ((measurable_const.sub hβ).mul
        ((hαT.sub hβT).div (measurable_const.mul (measurable_const.sub hβT))))
      (hβ.mul (measurable_const.sub ((hαT.add hβT).div (measurable_const.mul hβT))))
  exact hm₀.add hm₁

/-- Parameter-and-noise measurability of `alg2ErrStar` for jointly measurable parametric families
`eval₀, eval₁`. -/
theorem measurable_alg2ErrStar_joint {Θ₀ Θ₁ : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    {eval₀ : Θ₀ → X → Bool} {eval₁ : Θ₁ → X → Bool}
    (heval₀ : Measurable (fun p : Θ₀ × X ↦ eval₀ p.1 p.2))
    (heval₁ : Measurable (fun p : Θ₁ × X ↦ eval₁ p.1 p.2)) :
    Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
      alg2ErrStar μ₀ μ₁ D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2) := by
  have hα : Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦ subPosProb μ₀ (eval₀ q.1.1)) :=
    (measurable_subPosProb_of_joint μ₀ heval₀).comp (measurable_fst.comp measurable_fst)
  have hβ : Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦ subPosProb μ₁ (eval₁ q.1.2)) :=
    (measurable_subPosProb_of_joint μ₁ heval₁).comp (measurable_snd.comp measurable_fst)
  have hγ : Measurable (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
      randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2)) :=
    measurable_randStatParityGap_privateFairClassifier_joint μ₀ μ₁ D₀ D₁ heval₀ heval₁
  have hEq :
      (fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
          alg2ErrStar μ₀ μ₁ D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2) =
        fun q : (Θ₀ × Θ₁) × (ℝ × ℝ) ↦
          max 0 (|subPosProb μ₀ (eval₀ q.1.1) - subPosProb μ₁ (eval₁ q.1.2)| -
            randStatParityGap μ₀ μ₁
              (privateFairClassifier D₀ D₁ (eval₀ q.1.1) (eval₁ q.1.2) q.2)) := by
    ext q
    have hh₀ : Measurable (eval₀ q.1.1) := heval₀.comp measurable_prodMk_left
    have hh₁ : Measurable (eval₁ q.1.2) := heval₁.comp measurable_prodMk_left
    rw [alg2ErrStar_def]
    exact errStar_eq_max_zero_sub μ₀ μ₁ (eval₀ q.1.1) (eval₁ q.1.2) hh₀ hh₁
      (randStatParityGap_nonneg μ₀ μ₁ _)
  rw [hEq]
  exact measurable_const.max ((hα.sub hβ).norm.sub hγ)

/-- Measurability of $(l_0, l_1) \mapsto \Delta_{SP}(h^*_{\varepsilon', \delta', \mathrm{Fair}})$
for fixed classifiers $h_0, h_1$. -/
theorem measurable_randStatParityGap_privateFairClassifier (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    Measurable (fun l : ℝ × ℝ ↦
      randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l)) := by
  let eval₀ : PUnit.{1} → X → Bool := fun _ ↦ h₀
  let eval₁ : PUnit.{1} → X → Bool := fun _ ↦ h₁
  have he₀ : Measurable (fun p : PUnit.{1} × X ↦ eval₀ p.1 p.2) := hh₀.comp measurable_snd
  have he₁ : Measurable (fun p : PUnit.{1} × X ↦ eval₁ p.1 p.2) := hh₁.comp measurable_snd
  have hm := measurable_randStatParityGap_privateFairClassifier_joint μ₀ μ₁ D₀ D₁ he₀ he₁
  exact hm.comp ((measurable_const (a := (PUnit.unit, PUnit.unit))).prodMk measurable_id)

/-- Measurability of $(l_0, l_1) \mapsto \mathrm{randTotalDisagreeProb}\,\mu_0\,\mu_1\,
(h^*_{\varepsilon', \delta', \mathrm{Fair}})\,h_0\,h_1$ for fixed classifiers $h_0, h_1$. -/
theorem measurable_randTotalDisagreeProb_privateFairClassifier (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    Measurable (fun l : ℝ × ℝ ↦
      randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁) := by
  let eval₀ : PUnit.{1} → X → Bool := fun _ ↦ h₀
  let eval₁ : PUnit.{1} → X → Bool := fun _ ↦ h₁
  have he₀ : Measurable (fun p : PUnit.{1} × X ↦ eval₀ p.1 p.2) := hh₀.comp measurable_snd
  have he₁ : Measurable (fun p : PUnit.{1} × X ↦ eval₁ p.1 p.2) := hh₁.comp measurable_snd
  have hm := measurable_randTotalDisagreeProb_privateFairClassifier_joint μ₀ μ₁ D₀ D₁ he₀ he₁
  exact hm.comp ((measurable_const (a := (PUnit.unit, PUnit.unit))).prodMk measurable_id)

/-- Measurability of $(l_0, l_1) \mapsto \mathrm{alg2ErrStar}\,\mu_0\,\mu_1\,D_0\,D_1\,h_0\,h_1\,
l$ for fixed classifiers $h_0, h_1$. -/
theorem measurable_alg2ErrStar (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    Measurable (fun l : ℝ × ℝ ↦ alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l) := by
  let eval₀ : PUnit.{1} → X → Bool := fun _ ↦ h₀
  let eval₁ : PUnit.{1} → X → Bool := fun _ ↦ h₁
  have he₀ : Measurable (fun p : PUnit.{1} × X ↦ eval₀ p.1 p.2) := hh₀.comp measurable_snd
  have he₁ : Measurable (fun p : PUnit.{1} × X ↦ eval₁ p.1 p.2) := hh₁.comp measurable_snd
  have hm := measurable_alg2ErrStar_joint μ₀ μ₁ D₀ D₁ he₀ he₁
  exact hm.comp ((measurable_const (a := (PUnit.unit, PUnit.unit))).prodMk measurable_id)

end MeasurabilityAndErrStarBounds

end Papers.arxiv_2402_15603
