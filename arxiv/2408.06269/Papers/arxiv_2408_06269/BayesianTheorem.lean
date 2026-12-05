module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.MissAsymptotics
public import Papers.arxiv_2408_06269.FalseAlarmLimits
public import PaperLib.Probability.Decision.NeymanPearson

import TauCeti.Probability.Density

/-!
# Bayesian Detection Optimality and Theorem 1 Asymptotics

This module proves the combined Regime `(R-i)` asymptotics of Lemma 1 (`\label{lem:asymptotics}`),
the Bayesian MAP risk optimality of the likelihood-ratio detector at threshold
$\tilde{\eta} = (1 - \pi_G)/\pi_G$ over all randomized tests, the repaired Bayesian error
asymptotics of Theorem 1 (`\label{th:cherinfo}`, Eq. `\eqref{eq:cherinfo}`) with exact scale
constant $C = (\xi / (2\tilde{\eta}) \exp(1/\xi^2))^2$, the $\Theta(\sqrt{\ln n / n})$ rate
bounds, and the formal refutation of the misstated constant in the source text using standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2408.06269».lemma1_asymptotics`: combined Lemma 1 (`\label{lem:asymptotics}`).
* `Papers.«arxiv-2408.06269».tildeEta`, `Papers.«arxiv-2408.06269».bayesTestRisk`,
  `Papers.«arxiv-2408.06269».bayesTestRisk_lrtReject_eq`,
  `Papers.«arxiv-2408.06269».bayesTestRisk_lrt_le_of_isRandomizedTest`,
  `Papers.«arxiv-2408.06269».bayesError_tildeEta_le_of_measurableSet`: MAP risk optimality.
* `Papers.«arxiv-2408.06269».bayesScaleConst`,
  `Papers.«arxiv-2408.06269».tendsto_pMiss_bayes`,
  `Papers.«arxiv-2408.06269».tendsto_pFalseAlarm_bayes`,
  `Papers.«arxiv-2408.06269».tendsto_bayesError_bayes`,
  `Papers.«arxiv-2408.06269».theorem1_bayes_asymptotics`,
  `Papers.«arxiv-2408.06269».exists_bounds_bayesError_bayes`: repaired Theorem 1 and $\Theta$-rate.
* `Papers.«arxiv-2408.06269».paperBayesConst`,
  `Papers.«arxiv-2408.06269».tendsto_pMiss_div_paperBayesExpr`,
  `Papers.«arxiv-2408.06269».tendsto_pFalseAlarm_div_paperBayesExpr`,
  `Papers.«arxiv-2408.06269».tendsto_bayesError_div_paperBayesExpr`,
  `Papers.«arxiv-2408.06269».not_forall_theorem1_paperBayesConst`,
  `Papers.«arxiv-2408.06269».not_forall_theorem1_pFalseAlarm_paperBayesConst`,
  `Papers.«arxiv-2408.06269».not_forall_theorem1_bayesError_paperBayesConst`: scale-constant
  refutations (see `README.md#formalization-notes`).

## Source correspondence

* `Arxiv.tex`:
  - Section 2 (`\label{sec:PF}`), lines 222–225: MAP detector and $P_e = \Theta(\sqrt{\ln n / n})$.
  - Section 3 (`\label{th:cherinfo}`), lines 275–285, Eq. `\eqref{eq:cherinfo}`.
  - Section 4.3 (`\label{lem:asymptotics}` and Theorem 1 proof), lines 619–628 and 709–713.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2408_06269

/-! ### Combined Lemma 1 -/

/-- Combined asymptotic equivalences of Lemma 1 under Regime `(R-i)`: both missed-detection and
false-alarm ratios converge to `1`. -/
theorem lemma1_asymptotics {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n (xiParam σ γ))
    (hreg : Tendsto (fun n : ℕ ↦
        (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (η n) /
      ((2 / Real.sqrt Real.pi) * Real.sqrt (Real.log (etaMax n (xiParam σ γ) / η n)) /
        etaMax n (xiParam σ γ))) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ pFalseAlarm n σ γ (η n) /
      (2 * gaussianQ (Real.sqrt (2 * Real.log (etaMax n (xiParam σ γ) / η n)))))
      atTop (𝓝 1) :=
  ⟨tendsto_pMiss_div_regime1 hσ hγ hη hreg, tendsto_pFalseAlarm_div_regime1 hσ hγ hη hreg⟩

/-! ### MAP Bayes Risk Optimality -/

/-- MAP likelihood-ratio threshold `tildeEta πG = (1 - πG) / πG`. -/
def tildeEta (πG : ℝ) : ℝ :=
  (1 - πG) / πG

/-- Unfolding lemma for `tildeEta`. -/
theorem tildeEta_def :
    tildeEta = fun πG : ℝ ↦ (1 - πG) / πG := by rfl

/-- Evaluation lemma for `tildeEta`. -/
@[simp]
theorem tildeEta_apply (πG : ℝ) : tildeEta πG = (1 - πG) / πG := by rfl

/-- Positivity of `tildeEta πG` for `πG ∈ (0, 1)`. -/
theorem tildeEta_pos {πG : ℝ} (hπ : πG ∈ Ioo (0 : ℝ) 1) : 0 < tildeEta πG := by
  rw [tildeEta_apply]
  exact div_pos (sub_pos.mpr hπ.2) hπ.1

/-- Algebraic identity `(1 - πG) / tildeEta πG = πG` for `πG ∈ (0, 1)`. -/
theorem one_sub_div_tildeEta {πG : ℝ} (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    (1 - πG) / tildeEta πG = πG := by
  rw [tildeEta_apply]
  have h1 : 1 - πG ≠ 0 := (sub_pos.mpr hπ.2).ne'
  have h0 : πG ≠ 0 := hπ.1.ne'
  field_simp [h1, h0]

/-- Bayesian probability of error for a randomized rejection test `φ` (where `φ y` is the
probability of deciding Cauchy `H_C`) with Gaussian prior `πG`. -/
def bayesTestRisk (n : ℕ) (σ γ πG : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  πG * testPower φ (gaussianLaw n σ) + (1 - πG) * (1 - testPower φ (cauchyLaw n γ))

/-- Unfolding lemma for `bayesTestRisk`. -/
theorem bayesTestRisk_def (n : ℕ) (σ γ πG : ℝ) :
    bayesTestRisk n σ γ πG = fun φ ↦
      πG * testPower φ (gaussianLaw n σ) + (1 - πG) * (1 - testPower φ (cauchyLaw n γ)) := by rfl

/-- Evaluation lemma for `bayesTestRisk`. -/
@[simp]
theorem bayesTestRisk_apply (n : ℕ) (σ γ πG : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    bayesTestRisk n σ γ πG φ =
      πG * testPower φ (gaussianLaw n σ) + (1 - πG) * (1 - testPower φ (cauchyLaw n γ)) := by rfl

/-- The Bayes risk of the nonrandomized LRT rejection indicator `(lrtAcceptGaussian n σ γ η)ᶜ`
equals `bayesError n σ γ πG η`. -/
theorem bayesTestRisk_lrtReject_eq (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (σ πG η : ℝ) :
    bayesTestRisk n σ γ πG ((lrtAcceptGaussian n σ γ η)ᶜ.indicator 1) =
      bayesError n σ γ πG η := by
  have := isProbabilityMeasure_cauchyLaw n hγ
  have hmeas := measurableSet_lrtAcceptGaussian n σ γ η
  rw [bayesTestRisk_apply, bayesError_def, testPower_indicator_one hmeas.compl,
    testPower_indicator_one hmeas.compl, pFalseAlarm_def, pMiss_def,
    measureReal_compl (μ := cauchyLaw n γ) hmeas, probReal_univ (μ := cauchyLaw n γ),
    sub_sub_cancel]

/-- **MAP Bayes Risk Optimality**: for any prior `πG ∈ (0, 1)`, the LRT at threshold
`tildeEta πG = (1 - πG) / πG` achieves minimum Bayesian risk over all randomized tests. -/
theorem bayesTestRisk_lrt_le_of_isRandomizedTest (n : ℕ) {σ γ πG : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hπ : πG ∈ Ioo (0 : ℝ) 1) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsRandomizedTest φ) :
    bayesError n σ γ πG (tildeEta πG) ≤ bayesTestRisk n σ γ πG φ := by
  have hprobG := isProbabilityMeasure_gaussianLaw n σ
  have hprobC := isProbabilityMeasure_cauchyLaw n hγ
  let A : Set (EuclideanSpace ℝ (Fin n)) := lrtAcceptGaussian n σ γ (tildeEta πG)
  have hA : MeasurableSet A := measurableSet_lrtAcceptGaussian n σ γ (tildeEta πG)
  let φStar : EuclideanSpace ℝ (Fin n) → ℝ := Aᶜ.indicator 1
  have hφStar : IsRandomizedTest φStar := isRandomizedTest_indicator_one hA.compl
  have hrisk_star : bayesTestRisk n σ γ πG φStar = bayesError n σ γ πG (tildeEta πG) :=
    bayesTestRisk_lrtReject_eq n hγ σ πG (tildeEta πG)
  let pG : EuclideanSpace ℝ (Fin n) → ℝ := gaussianPDF n σ
  let pC : EuclideanSpace ℝ (Fin n) → ℝ := cauchyPDF n γ
  have hpowG : ∀ ψ, testPower ψ (gaussianLaw n σ) = ∫ y, ψ y * pG y := fun ψ ↦ by
    rw [gaussianLaw_eq_withDensity n hσ]
    exact testPower_withDensity_ofReal volume (measurable_gaussianPDF n σ)
      (gaussianPDF_nonneg n σ) ψ
  have hpowC : ∀ ψ, testPower ψ (cauchyLaw n γ) = ∫ y, ψ y * pC y := fun ψ ↦ by
    rw [cauchyLaw_eq_withDensity n hγ]
    exact testPower_withDensity_ofReal volume (measurable_cauchyPDF n γ)
      (cauchyPDF_nonneg n γ) ψ
  have hintG : ∀ {ψ}, IsRandomizedTest ψ → Integrable (fun y ↦ ψ y * pG y) volume :=
    fun {ψ} hψ ↦ by
      have hi : Integrable ψ (gaussianLaw n σ) := hψ.integrable (gaussianLaw n σ)
      rw [gaussianLaw_eq_withDensity n hσ,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (measurable_gaussianPDF n σ).aemeasurable (ae_of_all _ (gaussianPDF_nonneg n σ))] at hi
      exact hi.congr (ae_of_all _ fun y ↦ by dsimp [pG]; rw [mul_comm])
  have hintC : ∀ {ψ}, IsRandomizedTest ψ → Integrable (fun y ↦ ψ y * pC y) volume :=
    fun {ψ} hψ ↦ by
      have hi : Integrable ψ (cauchyLaw n γ) := hψ.integrable (cauchyLaw n γ)
      rw [cauchyLaw_eq_withDensity n hγ,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (measurable_cauchyPDF n γ).aemeasurable (ae_of_all _ (cauchyPDF_nonneg n γ))] at hi
      exact hi.congr (ae_of_all _ fun y ↦ by dsimp [pC]; rw [mul_comm])
  have hG_sub :
      testPower φ (gaussianLaw n σ) - testPower φStar (gaussianLaw n σ) =
        ∫ y, (φ y * pG y - φStar y * pG y) := by
    rw [hpowG φ, hpowG φStar, integral_sub (hintG hφ) (hintG hφStar)]
  have hC_sub :
      testPower φ (cauchyLaw n γ) - testPower φStar (cauchyLaw n γ) =
        ∫ y, (φ y * pC y - φStar y * pC y) := by
    rw [hpowC φ, hpowC φStar, integral_sub (hintC hφ) (hintC hφStar)]
  have hdiff_eq :
      bayesTestRisk n σ γ πG φ - bayesTestRisk n σ γ πG φStar =
        ∫ y, (φ y - φStar y) * (πG * pG y - (1 - πG) * pC y) := by
    have h1 : Integrable (fun y ↦ πG * (φ y * pG y - φStar y * pG y)) volume :=
      ((hintG hφ).sub (hintG hφStar)).const_mul πG
    have h2 : Integrable (fun y ↦ (1 - πG) * (φ y * pC y - φStar y * pC y)) volume :=
      ((hintC hφ).sub (hintC hφStar)).const_mul (1 - πG)
    calc
      bayesTestRisk n σ γ πG φ - bayesTestRisk n σ γ πG φStar
        = πG * (testPower φ (gaussianLaw n σ) - testPower φStar (gaussianLaw n σ)) -
            (1 - πG) * (testPower φ (cauchyLaw n γ) - testPower φStar (cauchyLaw n γ)) := by
          rw [bayesTestRisk_apply, bayesTestRisk_apply]; ring
      _ = (∫ y, πG * (φ y * pG y - φStar y * pG y)) -
            ∫ y, (1 - πG) * (φ y * pC y - φStar y * pC y) := by
          rw [hG_sub, hC_sub, integral_const_mul, integral_const_mul]
      _ = ∫ y, (πG * (φ y * pG y - φStar y * pG y) -
            (1 - πG) * (φ y * pC y - φStar y * pC y)) := (integral_sub h1 h2).symm
      _ = ∫ y, (φ y - φStar y) * (πG * pG y - (1 - πG) * pC y) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          ring
  have hpt : ∀ y, 0 ≤ (φ y - φStar y) * (πG * pG y - (1 - πG) * pC y) := by
    intro y
    by_cases hy : y ∈ A
    · have hnot : y ∉ Aᶜ := by simpa using hy
      have hstar0 : φStar y = 0 := indicator_of_notMem hnot _
      have hle : (1 - πG) * pC y ≤ πG * pG y := by
        have hmem : tildeEta πG * cauchyPDF n γ y ≤ gaussianPDF n σ y :=
          (mem_lrtAcceptGaussian_iff n σ γ (tildeEta πG) y).mp hy
        rw [tildeEta_apply] at hmem
        have hmul := mul_le_mul_of_nonneg_left hmem hπ.1.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hπ.1.ne'] at hmul
      rw [hstar0, sub_zero]
      exact mul_nonneg (hφ.nonneg y) (sub_nonneg.mpr hle)
    · have hmemc : y ∈ Aᶜ := hy
      have hstar1 : φStar y = 1 := by simp [φStar, hmemc]
      have hlt : πG * pG y < (1 - πG) * pC y := by
        have hnot : ¬ (tildeEta πG * cauchyPDF n γ y ≤ gaussianPDF n σ y) := by
          simpa [A, mem_lrtAcceptGaussian_iff] using hy
        push Not at hnot
        rw [tildeEta_apply] at hnot
        have hmul := mul_lt_mul_of_pos_left hnot hπ.1
        rwa [← mul_assoc, mul_div_cancel₀ _ hπ.1.ne'] at hmul
      rw [hstar1]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hφ.le_one y))
        (sub_nonpos.mpr hlt.le)
  have hint_nn : 0 ≤ bayesTestRisk n σ γ πG φ - bayesTestRisk n σ γ πG φStar := by
    rw [hdiff_eq]
    exact integral_nonneg hpt
  linarith [hrisk_star]

/-- Specialization of MAP optimality to any nonrandomized acceptance set `A`: the LRT at
`tildeEta πG` minimizes `πG * (gaussianLaw n σ).real Aᶜ + (1 - πG) * (cauchyLaw n γ).real A`. -/
theorem bayesError_tildeEta_le_of_measurableSet (n : ℕ) {σ γ πG : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hπ : πG ∈ Ioo (0 : ℝ) 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) :
    bayesError n σ γ πG (tildeEta πG) ≤
      πG * (gaussianLaw n σ).real Aᶜ + (1 - πG) * (cauchyLaw n γ).real A := by
  have := isProbabilityMeasure_cauchyLaw n hγ
  have hle := bayesTestRisk_lrt_le_of_isRandomizedTest n hσ hγ hπ
    (isRandomizedTest_indicator_one hA.compl)
  rw [bayesTestRisk_apply, testPower_indicator_one hA.compl, testPower_indicator_one hA.compl,
    measureReal_compl (μ := cauchyLaw n γ) hA, probReal_univ (μ := cauchyLaw n γ),
    sub_sub_cancel] at hle
  exact hle

/-! ### Repaired Theorem 1 and Rate Bounds -/

/-- Corrected scale constant `C = ((ξ / (2 * tildeEta πG)) * exp(1 / ξ²))²` in Theorem 1. -/
def bayesScaleConst (σ γ πG : ℝ) : ℝ :=
  (xiParam σ γ / (2 * tildeEta πG) * Real.exp (1 / xiParam σ γ ^ 2)) ^ 2

/-- Unfolding lemma for `bayesScaleConst`. -/
theorem bayesScaleConst_def (σ γ : ℝ) :
    bayesScaleConst σ γ = fun πG : ℝ ↦
      (xiParam σ γ / (2 * tildeEta πG) * Real.exp (1 / xiParam σ γ ^ 2)) ^ 2 := by rfl

/-- Evaluation lemma for `bayesScaleConst`. -/
@[simp]
theorem bayesScaleConst_apply (σ γ πG : ℝ) :
    bayesScaleConst σ γ πG =
      (xiParam σ γ / (2 * tildeEta πG) * Real.exp (1 / xiParam σ γ ^ 2)) ^ 2 := by rfl

/-- Positivity of `bayesScaleConst` for `σ, γ > 0` and `πG ∈ (0, 1)`. -/
theorem bayesScaleConst_pos {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) : 0 < bayesScaleConst σ γ πG := by
  have hξ := xiParam_pos hσ hγ
  have hη := tildeEta_pos hπ
  rw [bayesScaleConst_apply]
  positivity

private lemma tendsto_const_rpow_div_add_one {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
  have hq : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow ha.ne').tendsto.comp hq

private lemma tendsto_log_mul_div_log_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (c * (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlogn : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop hlogn).add tendsto_const_nhds
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.log_mul hc.ne' hn_pos.ne', add_div, div_self hln_pos.ne']

private lemma tendsto_log_mul_div_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ Real.log (a * (n : ℝ)) / Real.log (b * (n : ℝ))) atTop (𝓝 1) := by
  have hdiv := (tendsto_log_mul_div_log_nat ha).div (tendsto_log_mul_div_log_nat hb) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact div_div_div_cancel_right₀ hln_pos.ne' _ _

private lemma tendsto_log_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (c * (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

private lemma tendsto_sqrt_log_div_ratio {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (Real.log (C₁ * (n : ℝ)) / (C₁ * (n : ℝ))) /
        Real.sqrt (Real.log (C₂ * (n : ℝ)) / (C₂ * (n : ℝ))))
      atTop (𝓝 (Real.sqrt (C₂ / C₁))) := by
  have hrad : Tendsto (fun n : ℕ ↦
      (Real.log (C₁ * (n : ℝ)) / Real.log (C₂ * (n : ℝ))) * (C₂ / C₁))
      atTop (𝓝 (C₂ / C₁)) := by
    simpa only [one_mul] using
      (tendsto_log_mul_div_log hC₁ hC₂).mul (tendsto_const_nhds (x := C₂ / C₁))
  have hsqrt : Tendsto (fun n : ℕ ↦
      Real.sqrt ((Real.log (C₁ * (n : ℝ)) / Real.log (C₂ * (n : ℝ))) * (C₂ / C₁)))
      atTop (𝓝 (Real.sqrt (C₂ / C₁))) :=
    (Real.continuous_sqrt.tendsto (C₂ / C₁)).comp hrad
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC₁).eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC₂).eventually_gt_atTop 1] with n hn h1 h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog1 : 0 < Real.log (C₁ * (n : ℝ)) := Real.log_pos h1
  have hlog2 : 0 < Real.log (C₂ * (n : ℝ)) := Real.log_pos h2
  rw [← Real.sqrt_div (div_nonneg hlog1.le (by positivity))]
  congr 1
  field_simp [hC₁.ne', hC₂.ne', hn_pos.ne', hlog2.ne']

private lemma tendsto_inv_sqrt_mul_log_ratio {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt ((C₂ * (n : ℝ)) * Real.log (C₂ * (n : ℝ))) /
        Real.sqrt ((C₁ * (n : ℝ)) * Real.log (C₁ * (n : ℝ))))
      atTop (𝓝 (Real.sqrt (C₂ / C₁))) := by
  have hrad : Tendsto (fun n : ℕ ↦
      (C₂ / C₁) * (Real.log (C₂ * (n : ℝ)) / Real.log (C₁ * (n : ℝ))))
      atTop (𝓝 (C₂ / C₁)) := by
    simpa only [mul_one] using
      (tendsto_const_nhds (x := C₂ / C₁)).mul (tendsto_log_mul_div_log hC₂ hC₁)
  have hsqrt : Tendsto (fun n : ℕ ↦
      Real.sqrt ((C₂ / C₁) * (Real.log (C₂ * (n : ℝ)) / Real.log (C₁ * (n : ℝ)))))
      atTop (𝓝 (Real.sqrt (C₂ / C₁))) :=
    (Real.continuous_sqrt.tendsto (C₂ / C₁)).comp hrad
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC₁).eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC₂).eventually_gt_atTop 1] with n hn h1 h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog1 : 0 < Real.log (C₁ * (n : ℝ)) := Real.log_pos h1
  have hlog2 : 0 < Real.log (C₂ * (n : ℝ)) := Real.log_pos h2
  rw [← Real.sqrt_div (mul_nonneg (by positivity) hlog2.le)]
  congr 1
  field_simp [hC₁.ne', hC₂.ne', hn_pos.ne', hlog1.ne']

private lemma tildeEta_mul_sqrt_bayesScaleConst {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    tildeEta πG * Real.sqrt (bayesScaleConst σ γ πG * (n : ℝ)) =
      Real.exp (1 / xiParam σ γ ^ 2) * (xiParam σ γ / 2) * Real.sqrt (n : ℝ) := by
  have hξ := xiParam_pos hσ hγ
  have hη := tildeEta_pos hπ
  have hnn : 0 ≤ xiParam σ γ / (2 * tildeEta πG) * Real.exp (1 / xiParam σ γ ^ 2) := by
    positivity
  rw [bayesScaleConst_apply, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
  field_simp [hη.ne']

/-- The fixed MAP threshold `tildeEta πG` satisfies Regime `(R-i)`. -/
theorem tendsto_tildeEta_regime1 {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    (∀ᶠ n : ℕ in atTop, 0 < tildeEta πG ∧ tildeEta πG < etaMax n (xiParam σ γ)) ∧
      Tendsto (fun n : ℕ ↦
        (tildeEta πG / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
  have hξ := xiParam_pos hσ hγ
  have hη := tildeEta_pos hπ
  refine ⟨?_, ?_⟩
  · filter_upwards [(tendsto_etaMax_atTop hξ).eventually_gt_atTop (tildeEta πG)] with n hn
    exact ⟨hη, hn⟩
  · have hdiv := (tendsto_const_rpow_div_add_one hη).div (tendsto_etaMax_rpow hξ) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun n ↦ ?_
    exact (Real.div_rpow hη.le (etaMax_pos n hξ).le _).symm

/-- Asymptotic equivalence `etaMax n ξ / (tildeEta πG * √(bayesScaleConst * n)) → 1`. -/
theorem tendsto_etaMax_div_bayesScale {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      etaMax n (xiParam σ γ) /
        (tildeEta πG * Real.sqrt (bayesScaleConst σ γ πG * (n : ℝ)))) atTop (𝓝 1) := by
  refine (tendsto_etaMax_div_sqrt (xiParam_pos hσ hγ)).congr fun n ↦ ?_
  rw [tildeEta_mul_sqrt_bayesScaleConst hσ hγ hπ n]

/-- Logarithmic asymptotic equivalence
`ln(etaMax n ξ / tildeEta πG) / ((1 / 2) * ln(bayesScaleConst * n)) → 1`. -/
theorem tendsto_log_etaMax_div_tildeEta {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      Real.log (etaMax n (xiParam σ γ) / tildeEta πG) /
        ((1 / 2 : ℝ) * Real.log (bayesScaleConst σ γ πG * (n : ℝ)))) atTop (𝓝 1) := by
  let ξ := xiParam σ γ
  let η := tildeEta πG
  let C := bayesScaleConst σ γ πG
  have hξ := xiParam_pos hσ hγ
  have hη := tildeEta_pos hπ
  have hC := bayesScaleConst_pos hσ hγ hπ
  let r : ℕ → ℝ := fun n ↦ etaMax n ξ / (η * Real.sqrt (C * (n : ℝ)))
  have hr : Tendsto r atTop (𝓝 1) := tendsto_etaMax_div_bayesScale hσ hγ hπ
  have hlogr : Tendsto (fun n ↦ Real.log (r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  have hden : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (C * (n : ℝ))) atTop atTop :=
    (tendsto_log_mul_atTop hC).const_mul_atTop (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦
      Real.log (r n) / ((1 / 2 : ℝ) * Real.log (C * (n : ℝ))) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using (hlogr.div_atTop hden).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC).eventually_gt_atTop 1] with n hn hCn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (C * (n : ℝ)) := Real.log_pos hCn
  have hsqrt_pos : 0 < Real.sqrt (C * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hm_pos : 0 < etaMax n ξ := etaMax_pos n hξ
  have hdiv : etaMax n ξ / η = r n * Real.sqrt (C * (n : ℝ)) := by
    dsimp [r]; field_simp [hη.ne', hsqrt_pos.ne']
  have hr_pos : 0 < r n := div_pos hm_pos (mul_pos hη hsqrt_pos)
  rw [hdiv, Real.log_mul hr_pos.ne' hsqrt_pos.ne', Real.log_sqrt (by positivity)]
  have hid : Real.log (C * (n : ℝ)) / 2 = (1 / 2 : ℝ) * Real.log (C * (n : ℝ)) := by ring
  rw [hid, add_div, div_self (by positivity)]

private lemma two_div_sqrt_pi_mul_sqrt_half :
    (2 / Real.sqrt Real.pi) * Real.sqrt (1 / 2) = Real.sqrt (2 / Real.pi) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 / Real.sqrt Real.pi) * Real.sqrt (1 / 2))]
  congr 1
  rw [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num)]
  ring

private lemma two_div_sqrt_two_pi :
    2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / Real.sqrt (2 * Real.pi))]
  congr 1
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_pos.ne']

private lemma tendsto_sqrt_log_etaMax_div_tildeEta {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (Real.log (etaMax n (xiParam σ γ) / tildeEta πG) /
        ((1 / 2 : ℝ) * Real.log (bayesScaleConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.sqrt_one] using
    (Real.continuous_sqrt.tendsto 1).comp (tendsto_log_etaMax_div_tildeEta hσ hγ hπ)

/-- Repaired Theorem 1 (`1 - P_D` part): for the MAP detector at `tildeEta πG`,
`1 - P_D ~ √(2 / π) / tildeEta πG * √(ln (C n) / (C n))` where `C = bayesScaleConst σ γ πG`. -/
theorem tendsto_pMiss_bayes {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) / tildeEta πG *
        Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ)) /
          (bayesScaleConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) := by
  have hξ := xiParam_pos hσ hγ
  have hη := tildeEta_pos hπ
  have hC := bayesScaleConst_pos hσ hγ hπ
  obtain ⟨hη_ev, hreg⟩ := tendsto_tildeEta_regime1 hσ hγ hπ
  have hL1 := tendsto_pMiss_div_regime1 hσ hγ hη_ev hreg
  have hcomb := (hL1.mul (tendsto_sqrt_log_etaMax_div_tildeEta hσ hγ hπ)).div
    (tendsto_etaMax_div_bayesScale hσ hγ hπ) one_ne_zero
  rw [one_mul, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hη_ev, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC).eventually_gt_atTop 1] with
      n ⟨_, hnm⟩ hn hCn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_m : 0 < Real.log (etaMax n (xiParam σ γ) / tildeEta πG) :=
    Real.log_pos ((one_lt_div hη).mpr hnm)
  have hsq_half : Real.sqrt (Real.log (etaMax n (xiParam σ γ) / tildeEta πG) /
      ((1 / 2 : ℝ) * Real.log (bayesScaleConst σ γ πG * (n : ℝ)))) =
      Real.sqrt (Real.log (etaMax n (xiParam σ γ) / tildeEta πG)) /
        (Real.sqrt (1 / 2) * Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ)))) := by
    rw [Real.sqrt_div hlog_m.le, Real.sqrt_mul (by norm_num)]
  have hlog_c : 0 < Real.log (bayesScaleConst σ γ πG * (n : ℝ)) := Real.log_pos hCn
  have hsq_cn : Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ)) /
      (bayesScaleConst σ γ πG * (n : ℝ))) =
      Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ))) /
        Real.sqrt (bayesScaleConst σ γ πG * (n : ℝ)) :=
    Real.sqrt_div hlog_c.le _
  change (pMiss n σ γ (tildeEta πG) /
      ((2 / Real.sqrt Real.pi) * Real.sqrt (Real.log (etaMax n (xiParam σ γ) / tildeEta πG)) /
        etaMax n (xiParam σ γ))) *
    Real.sqrt (Real.log (etaMax n (xiParam σ γ) / tildeEta πG) /
      ((1 / 2 : ℝ) * Real.log (bayesScaleConst σ γ πG * (n : ℝ)))) /
    (etaMax n (xiParam σ γ) / (tildeEta πG * Real.sqrt (bayesScaleConst σ γ πG * (n : ℝ)))) = _
  rw [hsq_half, hsq_cn, ← two_div_sqrt_pi_mul_sqrt_half]
  field_simp [hη.ne', (etaMax_pos n hξ).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr hlog_m).ne', (Real.sqrt_pos.mpr hlog_c).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < bayesScaleConst σ γ πG * (n : ℝ))).ne']

/-- Repaired Theorem 1 (`P_F` part): for the MAP detector at `tildeEta πG`,
`P_F ~ √(2 / π) / √((C n) * ln (C n))` where `C = bayesScaleConst σ γ πG`. -/
theorem tendsto_pFalseAlarm_bayes {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ pFalseAlarm n σ γ (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) /
        Real.sqrt ((bayesScaleConst σ γ πG * (n : ℝ)) *
          Real.log (bayesScaleConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) := by
  have hξ := xiParam_pos hσ hγ
  have hη := tildeEta_pos hπ
  have hC := bayesScaleConst_pos hσ hγ hπ
  obtain ⟨hη_ev, hreg⟩ := tendsto_tildeEta_regime1 hσ hγ hπ
  have hL1 := tendsto_pFalseAlarm_div_regime1 hσ hγ hη_ev hreg
  let x : ℕ → ℝ := fun n ↦ Real.sqrt (2 * Real.log (etaMax n (xiParam σ γ) / tildeEta πG))
  have hx_top : Tendsto x atTop atTop := by
    have hq : Tendsto (fun n : ℕ ↦ etaMax n (xiParam σ γ) / tildeEta πG) atTop atTop :=
      (tendsto_etaMax_atTop hξ).atTop_div_const hη
    exact Real.tendsto_sqrt_atTop.comp
      ((Real.tendsto_log_atTop.comp hq).const_mul_atTop zero_lt_two)
  have hmills := tendsto_gaussianQ_div_mills_atTop.comp hx_top
  have hcomb := ((hL1.mul hmills).div (tendsto_etaMax_div_bayesScale hσ hγ hπ) one_ne_zero).div
    (tendsto_sqrt_log_etaMax_div_tildeEta hσ hγ hπ) one_ne_zero
  rw [one_mul, div_one, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hC).eventually_gt_atTop 1,
    hη_ev, eventually_ge_atTop 1] with n hCn ⟨_, hnm⟩ hn
  have hm_pos : 0 < etaMax n (xiParam σ γ) := etaMax_pos n hξ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_m : 0 < Real.log (etaMax n (xiParam σ γ) / tildeEta πG) :=
    Real.log_pos ((one_lt_div hη).mpr hnm)
  have hlog_c : 0 < Real.log (bayesScaleConst σ γ πG * (n : ℝ)) := Real.log_pos hCn
  have hx_sq : Real.exp (-x n ^ 2 / 2) = tildeEta πG / etaMax n (xiParam σ γ) := by
    dsimp [x]
    have hhalf : -(2 * Real.log (etaMax n (xiParam σ γ) / tildeEta πG)) / 2 =
        -Real.log (etaMax n (xiParam σ γ) / tildeEta πG) := by ring
    rw [Real.sq_sqrt (by positivity), hhalf, Real.exp_neg,
      Real.exp_log (div_pos hm_pos hη), inv_div]
  have hsq_q : Real.sqrt (Real.log (etaMax n (xiParam σ γ) / tildeEta πG) /
      ((1 / 2 : ℝ) * Real.log (bayesScaleConst σ γ πG * (n : ℝ)))) =
      x n / Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ))) := by
    have heq : Real.log (etaMax n (xiParam σ γ) / tildeEta πG) /
        ((1 / 2 : ℝ) * Real.log (bayesScaleConst σ γ πG * (n : ℝ))) =
        (2 * Real.log (etaMax n (xiParam σ γ) / tildeEta πG)) /
          Real.log (bayesScaleConst σ γ πG * (n : ℝ)) := by ring
    rw [heq, Real.sqrt_div (by positivity)]
  have hsq_cn : Real.sqrt ((bayesScaleConst σ γ πG * (n : ℝ)) *
      Real.log (bayesScaleConst σ γ πG * (n : ℝ))) =
      Real.sqrt (bayesScaleConst σ γ πG * (n : ℝ)) *
        Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ))) :=
    Real.sqrt_mul (by positivity) _
  simp only [Pi.div_apply, Function.comp_def]
  rw [hx_sq, hsq_q, hsq_cn, ← two_div_sqrt_two_pi]
  have hx_pos : 0 < x n := Real.sqrt_pos.mpr (by positivity)
  have hq_pos : 0 < gaussianQ (x n) := ProbabilityTheory.gaussianQ_pos (x n)
  dsimp only [x] at hx_pos hq_pos ⊢
  field_simp [hη.ne', hm_pos.ne', hq_pos.ne', hx_pos.ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr hlog_c).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < bayesScaleConst σ γ πG * (n : ℝ))).ne']

/-- Repaired Theorem 1 (`P_e` part): for the MAP detector at `tildeEta πG`,
`P_e ~ √(2 / π) * ((1 - πG) / tildeEta πG) * √(ln (C n) / (C n))`. -/
theorem tendsto_bayesError_bayes {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ bayesError n σ γ πG (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) *
        Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ)) /
          (bayesScaleConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) := by
  let C := bayesScaleConst σ γ πG
  have hC := bayesScaleConst_pos hσ hγ hπ
  have hpi_eta := one_sub_div_tildeEta hπ
  have hmiss := tendsto_pMiss_bayes hσ hγ hπ
  have hpf := tendsto_pFalseAlarm_bayes hσ hγ hπ
  have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log (C * (n : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_log_mul_atTop hC)
  have hterm1 : Tendsto (fun n : ℕ ↦
      (πG * pFalseAlarm n σ γ (tildeEta πG)) /
        (Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) *
          Real.sqrt (Real.log (C * (n : ℝ)) / (C * (n : ℝ))))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦
        (pFalseAlarm n σ γ (tildeEta πG) /
          (Real.sqrt (2 / Real.pi) / Real.sqrt ((C * (n : ℝ)) * Real.log (C * (n : ℝ))))) *
          (Real.log (C * (n : ℝ)))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpf.mul hinv_log
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop.const_mul_atTop hC).eventually_gt_atTop 1] with n hn hCn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_c : 0 < Real.log (C * (n : ℝ)) := Real.log_pos hCn
    have hsq_mul : Real.sqrt ((C * (n : ℝ)) * Real.log (C * (n : ℝ))) =
        Real.sqrt (C * (n : ℝ)) * Real.sqrt (Real.log (C * (n : ℝ))) :=
      Real.sqrt_mul (by positivity) _
    have hsq_div : Real.sqrt (Real.log (C * (n : ℝ)) / (C * (n : ℝ))) =
        Real.sqrt (Real.log (C * (n : ℝ))) / Real.sqrt (C * (n : ℝ)) :=
      Real.sqrt_div hlog_c.le _
    rw [hpi_eta, hsq_mul, hsq_div]
    have hsp : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsc : Real.sqrt (C * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsl : Real.sqrt (Real.log (C * (n : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hlog_c).ne'
    field_simp [hπ.1.ne', hsp, hsc, hsl, hlog_c.ne']
    rw [Real.sq_sqrt hlog_c.le]
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((1 - πG) * pMiss n σ γ (tildeEta πG)) /
        (Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) *
          Real.sqrt (Real.log (C * (n : ℝ)) / (C * (n : ℝ))))) atTop (𝓝 1) := by
    refine hmiss.congr fun n ↦ ?_
    have h1π : 1 - πG ≠ 0 := (sub_pos.mpr hπ.2).ne'
    dsimp only [C]
    field_simp [h1π, (tildeEta_pos hπ).ne']
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [bayesError_def, add_div]

/-- **Repaired Theorem 1**: bundled asymptotic equivalences for `1 - P_D`, `P_F`, and `P_e` of
the MAP detector at `tildeEta πG`. -/
theorem theorem1_bayes_asymptotics {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) / tildeEta πG *
        Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ)) /
          (bayesScaleConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ pFalseAlarm n σ γ (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) /
        Real.sqrt ((bayesScaleConst σ γ πG * (n : ℝ)) *
          Real.log (bayesScaleConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ bayesError n σ γ πG (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) *
        Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ)) /
          (bayesScaleConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) :=
  ⟨tendsto_pMiss_bayes hσ hγ hπ, tendsto_pFalseAlarm_bayes hσ hγ hπ,
    tendsto_bayesError_bayes hσ hγ hπ⟩

/-- Exact order-of-magnitude bounds `P_e = Θ(√(ln n / n))` for the MAP detector. -/
theorem exists_bounds_bayesError_bayes {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ n : ℕ in atTop,
        c₁ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ bayesError n σ γ πG (tildeEta πG) ∧
          bayesError n σ γ πG (tildeEta πG) ≤ c₂ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
  let C := bayesScaleConst σ γ πG
  have hC := bayesScaleConst_pos hσ hγ hπ
  have hratio := tendsto_sqrt_log_div_ratio hC zero_lt_one
  have hmul : Tendsto (fun n : ℕ ↦
      bayesError n σ γ πG (tildeEta πG) /
        (Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) *
          Real.sqrt (Real.log (n : ℝ) / (n : ℝ))))
      atTop (𝓝 (Real.sqrt (1 / C))) := by
    have hprod := (tendsto_bayesError_bayes hσ hγ hπ).mul hratio
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop.const_mul_atTop hC).eventually_gt_atTop 1] with n hn hCn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_c : 0 < Real.log (C * (n : ℝ)) := Real.log_pos hCn
    have h1π : 0 < (1 - πG) / tildeEta πG := by rw [one_sub_div_tildeEta hπ]; exact hπ.1
    rw [one_mul]
    have hsp : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsn : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hlog_n hn_pos)).ne'
    have hsc : Real.sqrt (Real.log (bayesScaleConst σ γ πG * (n : ℝ)) /
        (bayesScaleConst σ γ πG * (n : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hlog_c (by positivity))).ne'
    have h1π_sub : 1 - πG ≠ 0 := (sub_pos.mpr hπ.2).ne'
    field_simp [h1π.ne', h1π_sub, hsp, hsn, hsc]
  let L : ℝ := Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) * Real.sqrt (1 / C)
  have hL_pos : 0 < L := by
    have h1π : 0 < (1 - πG) / tildeEta πG := by rw [one_sub_div_tildeEta hπ]; exact hπ.1
    dsimp [L]
    positivity
  have hlim_L : Tendsto (fun n : ℕ ↦
      bayesError n σ γ πG (tildeEta πG) / Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 L) := by
    have hmulL := (tendsto_const_nhds
      (x := Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG))).mul hmul
    refine hmulL.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1π : (1 - πG) / tildeEta πG ≠ 0 := by rw [one_sub_div_tildeEta hπ]; exact hπ.1.ne'
    have hsp : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [← mul_div_assoc, mul_div_mul_left _ _ (mul_ne_zero hsp h1π)]
  refine ⟨L / 2, 2 * L, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    hlim_L.eventually (Ioo_mem_nhds (half_lt_self hL_pos) (lt_two_mul_self hL_pos))] with
      n hn ⟨hlo, hhi⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsn : 0 < Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hlog_n hn_pos)
  exact ⟨(le_div_iff₀ hsn).mp hlo.le, (div_le_iff₀ hsn).mp hhi.le⟩

/-! ### Theorem 1 Scale Constant Refutation -/

/-- Misstated constant `C = √((1 / tildeEta) * (ξ / 2)) * exp(1 / (2 ξ²))` from Theorem 1 of the
source paper. -/
def paperBayesConst (σ γ πG : ℝ) : ℝ :=
  Real.sqrt (1 / tildeEta πG * (xiParam σ γ / 2)) * Real.exp (1 / (2 * xiParam σ γ ^ 2))

/-- Unfolding lemma for `paperBayesConst`. -/
theorem paperBayesConst_def (σ γ : ℝ) :
    paperBayesConst σ γ = fun πG : ℝ ↦
      Real.sqrt (1 / tildeEta πG * (xiParam σ γ / 2)) *
        Real.exp (1 / (2 * xiParam σ γ ^ 2)) := by rfl

/-- Evaluation lemma for `paperBayesConst`. -/
@[simp]
theorem paperBayesConst_apply (σ γ πG : ℝ) :
    paperBayesConst σ γ πG =
      Real.sqrt (1 / tildeEta πG * (xiParam σ γ / 2)) *
        Real.exp (1 / (2 * xiParam σ γ ^ 2)) := by rfl

/-- Positivity of `paperBayesConst` for `σ, γ > 0` and `πG ∈ (0, 1)`. -/
theorem paperBayesConst_pos {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) : 0 < paperBayesConst σ γ πG := by
  have hξ := xiParam_pos hσ hγ
  have hη := tildeEta_pos hπ
  rw [paperBayesConst_apply]
  positivity

/-- Exact fourth-power relation `paperBayesConst ^ 4 = bayesScaleConst`. -/
theorem paperBayesConst_pow_four_eq {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    paperBayesConst σ γ πG ^ 4 = bayesScaleConst σ γ πG := by
  have hξ := xiParam_pos hσ hγ
  have hη := tildeEta_pos hπ
  have hsq : paperBayesConst σ γ πG ^ 2 =
      xiParam σ γ / (2 * tildeEta πG) * Real.exp (1 / xiParam σ γ ^ 2) := by
    rw [paperBayesConst_apply, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have hexp : (2 : ℝ) * (1 / (2 * xiParam σ γ ^ 2)) = 1 / xiParam σ γ ^ 2 := by
      field_simp [hξ.ne']
    rw [Nat.cast_ofNat, hexp]
    ring
  calc
    paperBayesConst σ γ πG ^ 4 = (paperBayesConst σ γ πG ^ 2) ^ 2 := by ring
    _ = bayesScaleConst σ γ πG := by rw [hsq, bayesScaleConst_apply]

private lemma tendsto_div_mul_of_ratio {f a b : ℕ → ℝ} {k L : ℝ}
    (hf : Tendsto (fun n ↦ f n / (k * a n)) atTop (𝓝 1))
    (hab : Tendsto (fun n ↦ a n / b n) atTop (𝓝 L))
    (hk : k ≠ 0) (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    Tendsto (fun n ↦ f n / (k * b n)) atTop (𝓝 L) := by
  have hprod := hf.mul hab
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [ha] with n han
  rw [← mul_div_mul_left (a n) (b n) hk]
  exact div_mul_div_cancel₀ (mul_ne_zero hk han)

private lemma eventually_sqrt_log_div_ne_zero {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (Real.log (C * (n : ℝ)) / (C * (n : ℝ))) ≠ 0 := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hC).eventually_gt_atTop 1] with
    n hCn
  exact (Real.sqrt_pos.mpr (div_pos (Real.log_pos hCn) (lt_trans zero_lt_one hCn))).ne'

/-- With the paper's constant `paperBayesConst`, the missed-detection ratio converges to
`√(paperBayesConst / bayesScaleConst)`. -/
theorem tendsto_pMiss_div_paperBayesExpr {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) / tildeEta πG *
        Real.sqrt (Real.log (paperBayesConst σ γ πG * (n : ℝ)) /
          (paperBayesConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 (Real.sqrt (paperBayesConst σ γ πG / bayesScaleConst σ γ πG))) := by
  have hC := bayesScaleConst_pos hσ hγ hπ
  have hP := paperBayesConst_pos hσ hγ hπ
  have hk : Real.sqrt (2 / Real.pi) / tildeEta πG ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (tildeEta_pos hπ).ne'
  exact tendsto_div_mul_of_ratio (tendsto_pMiss_bayes hσ hγ hπ)
    (tendsto_sqrt_log_div_ratio hC hP) hk (eventually_sqrt_log_div_ne_zero hC)

/-- With the paper's constant `paperBayesConst`, the false-alarm ratio converges to
`√(paperBayesConst / bayesScaleConst)`. -/
theorem tendsto_pFalseAlarm_div_paperBayesExpr {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ pFalseAlarm n σ γ (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) /
        Real.sqrt ((paperBayesConst σ γ πG * (n : ℝ)) *
          Real.log (paperBayesConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 (Real.sqrt (paperBayesConst σ γ πG / bayesScaleConst σ γ πG))) := by
  have hC := bayesScaleConst_pos hσ hγ hπ
  have hP := paperBayesConst_pos hσ hγ hπ
  have hprod := (tendsto_pFalseAlarm_bayes hσ hγ hπ).mul (tendsto_inv_sqrt_mul_log_ratio hC hP)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hC).eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hP).eventually_gt_atTop 1] with n hCn hPn
  have hlogC : 0 < Real.log (bayesScaleConst σ γ πG * (n : ℝ)) := Real.log_pos hCn
  have hlogP : 0 < Real.log (paperBayesConst σ γ πG * (n : ℝ)) := Real.log_pos hPn
  have hsp : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsC : Real.sqrt ((bayesScaleConst σ γ πG * (n : ℝ)) *
      Real.log (bayesScaleConst σ γ πG * (n : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (lt_trans zero_lt_one hCn) hlogC)).ne'
  have hsP : Real.sqrt ((paperBayesConst σ γ πG * (n : ℝ)) *
      Real.log (paperBayesConst σ γ πG * (n : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (lt_trans zero_lt_one hPn) hlogP)).ne'
  field_simp [hsp, hsC, hsP]

/-- With the paper's constant `paperBayesConst`, the Bayes-error ratio converges to
`√(paperBayesConst / bayesScaleConst)`. -/
theorem tendsto_bayesError_div_paperBayesExpr {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ bayesError n σ γ πG (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) *
        Real.sqrt (Real.log (paperBayesConst σ γ πG * (n : ℝ)) /
          (paperBayesConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 (Real.sqrt (paperBayesConst σ γ πG / bayesScaleConst σ γ πG))) := by
  have hC := bayesScaleConst_pos hσ hγ hπ
  have hP := paperBayesConst_pos hσ hγ hπ
  have h1π : (1 - πG) / tildeEta πG ≠ 0 := by rw [one_sub_div_tildeEta hπ]; exact hπ.1.ne'
  have hk : Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' h1π
  exact tendsto_div_mul_of_ratio (tendsto_bayesError_bayes hσ hγ hπ)
    (tendsto_sqrt_log_div_ratio hC hP) hk (eventually_sqrt_log_div_ne_zero hC)

private lemma sqrt_div_ne_one_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Real.sqrt (a / b) ≠ 1 := by
  intro hsq
  have h1 : a / b = 1 := by
    have := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (div_nonneg ha.le hb.le), one_pow] at this
    exact this
  exact hne ((div_eq_one_iff_eq hb.ne').mp h1)

/-- Whenever `paperBayesConst ≠ bayesScaleConst`, the `1 - P_D` ratio with `paperBayesConst`
does not converge to `1`. -/
theorem not_tendsto_pMiss_div_paperBayesExpr_of_ne {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) (hne : paperBayesConst σ γ πG ≠ bayesScaleConst σ γ πG) :
    ¬ Tendsto (fun n : ℕ ↦ pMiss n σ γ (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) / tildeEta πG *
        Real.sqrt (Real.log (paperBayesConst σ γ πG * (n : ℝ)) /
          (paperBayesConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) := by
  intro h1
  have hlim := tendsto_nhds_unique (tendsto_pMiss_div_paperBayesExpr hσ hγ hπ) h1
  exact sqrt_div_ne_one_of_ne (paperBayesConst_pos hσ hγ hπ)
    (bayesScaleConst_pos hσ hγ hπ) hne hlim

/-- Whenever `paperBayesConst ≠ bayesScaleConst`, the `P_F` ratio with `paperBayesConst` does
not converge to `1`. -/
theorem not_tendsto_pFalseAlarm_div_paperBayesExpr_of_ne {σ γ πG : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hπ : πG ∈ Ioo (0 : ℝ) 1)
    (hne : paperBayesConst σ γ πG ≠ bayesScaleConst σ γ πG) :
    ¬ Tendsto (fun n : ℕ ↦ pFalseAlarm n σ γ (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) /
        Real.sqrt ((paperBayesConst σ γ πG * (n : ℝ)) *
          Real.log (paperBayesConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) := by
  intro h1
  have hlim := tendsto_nhds_unique (tendsto_pFalseAlarm_div_paperBayesExpr hσ hγ hπ) h1
  exact sqrt_div_ne_one_of_ne (paperBayesConst_pos hσ hγ hπ)
    (bayesScaleConst_pos hσ hγ hπ) hne hlim

/-- Whenever `paperBayesConst ≠ bayesScaleConst`, the `P_e` ratio with `paperBayesConst` does
not converge to `1`. -/
theorem not_tendsto_bayesError_div_paperBayesExpr_of_ne {σ γ πG : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hπ : πG ∈ Ioo (0 : ℝ) 1) (hne : paperBayesConst σ γ πG ≠ bayesScaleConst σ γ πG) :
    ¬ Tendsto (fun n : ℕ ↦ bayesError n σ γ πG (tildeEta πG) /
      (Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) *
        Real.sqrt (Real.log (paperBayesConst σ γ πG * (n : ℝ)) /
          (paperBayesConst σ γ πG * (n : ℝ)))))
      atTop (𝓝 1) := by
  intro h1
  have hlim := tendsto_nhds_unique (tendsto_bayesError_div_paperBayesExpr hσ hγ hπ) h1
  exact sqrt_div_ne_one_of_ne (paperBayesConst_pos hσ hγ hπ)
    (bayesScaleConst_pos hσ hγ hπ) hne hlim

private lemma witness_paperBayesConst_ne :
    paperBayesConst 1 (Real.sqrt 2) (1 / 2) ≠ bayesScaleConst 1 (Real.sqrt 2) (1 / 2) := by
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hγ : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hπ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hξ : xiParam 1 (Real.sqrt 2) = 1 := by
    rw [xiParam_apply, mul_one, div_self hγ.ne']
  have hη : tildeEta (1 / 2) = 1 := by
    rw [tildeEta_apply]; norm_num
  have hC : bayesScaleConst 1 (Real.sqrt 2) (1 / 2) = (Real.exp 1 / 2) ^ 2 := by
    rw [bayesScaleConst_apply, hξ, hη]
    ring_nf
  have hexp : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hC_gt : 1 < bayesScaleConst 1 (Real.sqrt 2) (1 / 2) := by
    rw [hC]
    nlinarith
  have hP_pos := paperBayesConst_pos hσ hγ hπ
  have hpow4 := paperBayesConst_pow_four_eq hσ hγ hπ
  have hP_gt : 1 < paperBayesConst 1 (Real.sqrt 2) (1 / 2) := by
    by_contra hle
    push Not at hle
    have h4 : paperBayesConst 1 (Real.sqrt 2) (1 / 2) ^ 4 ≤ 1 :=
      pow_le_one₀ hP_pos.le hle
    linarith [hpow4, hC_gt]
  intro heq
  have hp3 : 1 < paperBayesConst 1 (Real.sqrt 2) (1 / 2) ^ 3 :=
    one_lt_pow₀ hP_gt (by norm_num)
  have hlt : paperBayesConst 1 (Real.sqrt 2) (1 / 2) <
      paperBayesConst 1 (Real.sqrt 2) (1 / 2) ^ 4 := by
    calc
      paperBayesConst 1 (Real.sqrt 2) (1 / 2)
        = paperBayesConst 1 (Real.sqrt 2) (1 / 2) * 1 := (mul_one _).symm
      _ < paperBayesConst 1 (Real.sqrt 2) (1 / 2) *
          paperBayesConst 1 (Real.sqrt 2) (1 / 2) ^ 3 :=
        mul_lt_mul_of_pos_left hp3 hP_pos
      _ = paperBayesConst 1 (Real.sqrt 2) (1 / 2) ^ 4 := by ring
  linarith [hpow4, heq]

/-- Refutation of the misstated `1 - P_D` claim in Theorem 1 using `paperBayesConst`. -/
theorem not_forall_theorem1_paperBayesConst :
    ¬ (∀ σ γ πG : ℝ, 0 < σ → 0 < γ → πG ∈ Ioo 0 1 →
      Tendsto (fun n : ℕ ↦ pMiss n σ γ (tildeEta πG) /
        (Real.sqrt (2 / Real.pi) / tildeEta πG *
          Real.sqrt (Real.log (paperBayesConst σ γ πG * (n : ℝ)) /
            (paperBayesConst σ γ πG * (n : ℝ)))))
        atTop (𝓝 1)) := by
  intro hall
  exact not_tendsto_pMiss_div_paperBayesExpr_of_ne zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
    ⟨by norm_num, by norm_num⟩ witness_paperBayesConst_ne
    (hall 1 (Real.sqrt 2) (1 / 2) zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
      ⟨by norm_num, by norm_num⟩)

/-- Refutation of the misstated `P_F` claim in Theorem 1 using `paperBayesConst`. -/
theorem not_forall_theorem1_pFalseAlarm_paperBayesConst :
    ¬ (∀ σ γ πG : ℝ, 0 < σ → 0 < γ → πG ∈ Ioo 0 1 →
      Tendsto (fun n : ℕ ↦ pFalseAlarm n σ γ (tildeEta πG) /
        (Real.sqrt (2 / Real.pi) /
          Real.sqrt ((paperBayesConst σ γ πG * (n : ℝ)) *
            Real.log (paperBayesConst σ γ πG * (n : ℝ)))))
        atTop (𝓝 1)) := by
  intro hall
  exact not_tendsto_pFalseAlarm_div_paperBayesExpr_of_ne zero_lt_one
    (Real.sqrt_pos.mpr zero_lt_two) ⟨by norm_num, by norm_num⟩ witness_paperBayesConst_ne
    (hall 1 (Real.sqrt 2) (1 / 2) zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
      ⟨by norm_num, by norm_num⟩)

/-- Refutation of the misstated `P_e` claim in Theorem 1 using `paperBayesConst`. -/
theorem not_forall_theorem1_bayesError_paperBayesConst :
    ¬ (∀ σ γ πG : ℝ, 0 < σ → 0 < γ → πG ∈ Ioo 0 1 →
      Tendsto (fun n : ℕ ↦ bayesError n σ γ πG (tildeEta πG) /
        (Real.sqrt (2 / Real.pi) * ((1 - πG) / tildeEta πG) *
          Real.sqrt (Real.log (paperBayesConst σ γ πG * (n : ℝ)) /
            (paperBayesConst σ γ πG * (n : ℝ)))))
        atTop (𝓝 1)) := by
  intro hall
  exact not_tendsto_bayesError_div_paperBayesExpr_of_ne zero_lt_one
    (Real.sqrt_pos.mpr zero_lt_two) ⟨by norm_num, by norm_num⟩ witness_paperBayesConst_ne
    (hall 1 (Real.sqrt 2) (1 / 2) zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
      ⟨by norm_num, by norm_num⟩)

end Papers.arxiv_2408_06269
