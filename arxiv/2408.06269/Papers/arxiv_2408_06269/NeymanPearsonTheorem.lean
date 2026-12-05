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
# Neyman-Pearson Optimality, Operating Regime Selection, and Theorem 2

This module completes the Neyman-Pearson hypothesis testing analysis of Fahs, Abou-Faycal, and
Issa (`arXiv:2408.06269v1`) under standard Lean axioms, establishing:

1. **Neyman-Pearson LRT optimality** (`Arxiv.tex:215–220, 293`): monotonicity of `pDetect`,
   optimality (`ProbabilityTheory.IsMostPowerfulTest`) of the likelihood-ratio test
   `lrtAcceptGaussian` against all randomized tests, and dominance over all measurable acceptance
   regions.
2. **Canonical threshold selectors**: `npThresholdFalseAlarm` and `npThresholdMiss` inverting
   $P_F(\eta) = \varepsilon$ and $(1 - P_D(\eta)) = \varepsilon$ for $\varepsilon \in (0, 1)$,
   together with exact calibration and Neyman-Pearson optimality.
3. **Lemma 2 (`\label{lem:regime}`, `Arxiv.tex:792–827`)**: fixed false-alarm probability
   $P_F = \varepsilon \in (0, 1)$ forces Regime `(R-i)`, whereas fixed missed-detection
   probability $(1 - P_D) = \varepsilon \in (0, 1)$ forces Regime `(R-ii)`.
4. **Theorem 2 (`\label{th:error}`, `Arxiv.tex:289–302`)**: asymptotic equivalence
   $1 - P_D \sim \kappa_0(\varepsilon) / \sqrt{n}$ in Case 1 and two-sided exponential decay
   bounds $\kappa_1 e^{-\kappa_2 n} / \sqrt{n} \le P_F \le \kappa_3 e^{-\kappa_4 n} / \sqrt{n}$
   in Case 2.

## Main declarations

* `Papers.«arxiv-2408.06269».pDetect_mono`,
  `Papers.«arxiv-2408.06269».isMostPowerfulTest_lrt`,
  `Papers.«arxiv-2408.06269».testPower_cauchyLaw_le_pDetect`,
  `Papers.«arxiv-2408.06269».pMiss_le_of_measurableSet`: Neyman-Pearson LRT optimality.
* `Papers.«arxiv-2408.06269».npThresholdFalseAlarm`,
  `Papers.«arxiv-2408.06269».npThresholdMiss`: canonical optimal NP threshold selectors.
* `Papers.«arxiv-2408.06269».lemma2_regime_pFalseAlarm`,
  `Papers.«arxiv-2408.06269».lemma2_regime_pMiss`: Lemma 2 operating regime characterization.
* `Papers.«arxiv-2408.06269».kappa0`,
  `Papers.«arxiv-2408.06269».tendsto_pMiss_np_case1`,
  `Papers.«arxiv-2408.06269».exists_bounds_pMiss_np_case1`,
  `Papers.«arxiv-2408.06269».tendsto_pMiss_npThresholdFalseAlarm`,
  `Papers.«arxiv-2408.06269».exists_bounds_pFalseAlarm_np_case2`,
  `Papers.«arxiv-2408.06269».exists_bounds_pFalseAlarm_npThresholdMiss`,
  `Papers.«arxiv-2408.06269».theorem2_neymanPearson`: Theorem 2 and asymptotic corollaries.

## Source correspondence

* `Arxiv.tex`:
  - Section 2 (`\label{sec:PF}`), lines 215–238, Eq. `\eqref{NPdet}`.
  - Section 3 (`\label{sec:main}`), lines 289–302 (`\label{th:error}`).
  - Section 4.3 (`\label{lem:regime}`), lines 792–880.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2408_06269

/-! ### Neyman-Pearson LRT optimality -/

private lemma integrable_mul_gaussianPDF (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsRandomizedTest φ) :
    Integrable (fun y ↦ φ y * gaussianPDF n σ y) volume := by
  have hprob := isProbabilityMeasure_gaussianLaw n σ
  have hi : Integrable φ (gaussianLaw n σ) := hφ.integrable (gaussianLaw n σ)
  rw [gaussianLaw_eq_withDensity n hσ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_gaussianPDF n σ).aemeasurable
      (ae_of_all _ (gaussianPDF_nonneg n σ))] at hi
  exact hi.congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma integrable_mul_cauchyPDF (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsRandomizedTest φ) :
    Integrable (fun y ↦ φ y * cauchyPDF n γ y) volume := by
  have hprob := isProbabilityMeasure_cauchyLaw n hγ
  have hi : Integrable φ (cauchyLaw n γ) := hφ.integrable (cauchyLaw n γ)
  rw [cauchyLaw_eq_withDensity n hγ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_cauchyPDF n γ).aemeasurable
      (ae_of_all _ (cauchyPDF_nonneg n γ))] at hi
  exact hi.congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma testPower_gaussianLaw_eq (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    testPower φ (gaussianLaw n σ) = ∫ y, φ y * gaussianPDF n σ y := by
  rw [gaussianLaw_eq_withDensity n hσ]
  exact testPower_withDensity_ofReal volume (measurable_gaussianPDF n σ)
    (gaussianPDF_nonneg n σ) φ

private lemma testPower_cauchyLaw_eq (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    testPower φ (cauchyLaw n γ) = ∫ y, φ y * cauchyPDF n γ y := by
  rw [cauchyLaw_eq_withDensity n hγ]
  exact testPower_withDensity_ofReal volume (measurable_cauchyPDF n γ)
    (cauchyPDF_nonneg n γ) φ

/-- Detection probability `pDetect n σ γ` is monotone nondecreasing in the threshold `η`. -/
theorem pDetect_mono (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) : Monotone (pDetect n σ γ) := by
  intro η₁ η₂ hle
  rw [pDetect_def, pDetect_def]
  exact sub_le_sub_left (pMiss_anti n hγ σ hle) 1

/-- Neyman-Pearson optimality of the likelihood-ratio test rejecting on
`(lrtAcceptGaussian n σ γ η)ᶜ` at threshold `η ≥ 0`. -/
theorem isMostPowerfulTest_lrt (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {η : ℝ} (hη : 0 ≤ η) :
    IsMostPowerfulTest (gaussianLaw n σ) (cauchyLaw n γ) (pFalseAlarm n σ γ η)
      ((lrtAcceptGaussian n σ γ η)ᶜ.indicator 1) := by
  let φStar : EuclideanSpace ℝ (Fin n) → ℝ := (lrtAcceptGaussian n σ γ η)ᶜ.indicator 1
  have hφStar : IsRandomizedTest φStar :=
    isRandomizedTest_indicator_one (measurableSet_lrtAcceptGaussian n σ γ η).compl
  have hpfStar : testPower φStar (gaussianLaw n σ) = pFalseAlarm n σ γ η := by
    rw [testPower_indicator_one (measurableSet_lrtAcceptGaussian n σ γ η).compl, pFalseAlarm_def]
  rw [isMostPowerfulTest_iff]
  refine ⟨hφStar, hpfStar.le, fun φ hφ hpf ↦ ?_⟩
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · have hpf0 : pFalseAlarm n σ γ 0 = 0 := pFalseAlarm_of_nonpos n σ γ le_rfl
    rw [hpf0] at hpf
    have hφ_g0 : testPower φ (gaussianLaw n σ) = 0 :=
      le_antisymm hpf (hφ.testPower_nonneg (gaussianLaw n σ))
    rw [testPower_gaussianLaw_eq n hσ] at hφ_g0
    have hae_mul0 : (fun y ↦ φ y * gaussianPDF n σ y) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun y ↦ mul_nonneg (hφ.nonneg y) (gaussianPDF_nonneg n σ y))
        (integrable_mul_gaussianPDF n hσ hφ)).1 hφ_g0
    have hae_φ0 : ∀ᵐ y ∂volume, φ y = 0 := by
      filter_upwards [hae_mul0] with y hy
      exact (mul_eq_zero.mp hy).resolve_right (gaussianPDF_pos n hσ y).ne'
    have hφ_c0 : testPower φ (cauchyLaw n γ) = 0 := by
      rw [testPower_cauchyLaw_eq n hγ]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_φ0] with y hy
      simp [hy]
    rw [hφ_c0]
    exact hφStar.testPower_nonneg (cauchyLaw n γ)
  · have hpt : ∀ y,
        0 ≤ (φStar y - φ y) * (η * cauchyPDF n γ y - gaussianPDF n σ y) := by
      intro y
      by_cases hy : y ∈ lrtAcceptGaussian n σ γ η
      · have hle : η * cauchyPDF n γ y ≤ gaussianPDF n σ y :=
          (mem_lrtAcceptGaussian_iff n σ γ η y).mp hy
        have h0 : φStar y = 0 := indicator_of_notMem (notMem_compl_iff.mpr hy) _
        rw [h0, zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hφ.nonneg y)) (sub_nonpos.mpr hle)
      · have hlt : gaussianPDF n σ y < η * cauchyPDF n γ y :=
          lt_of_not_ge (mt (mem_lrtAcceptGaussian_iff n σ γ η y).mpr hy)
        have h1 : φStar y = 1 := indicator_of_mem (mem_compl hy) _
        rw [h1]
        exact mul_nonneg (sub_nonneg.mpr (hφ.le_one y)) (sub_nonneg.mpr hlt.le)
    have hc_star := integrable_mul_cauchyPDF n hγ hφStar
    have hc_φ := integrable_mul_cauchyPDF n hγ hφ
    have hg_star := integrable_mul_gaussianPDF n hσ hφStar
    have hg_φ := integrable_mul_gaussianPDF n hσ hφ
    have hint_eq :
        ∫ y, (φStar y - φ y) * (η * cauchyPDF n γ y - gaussianPDF n σ y) =
          η * (testPower φStar (cauchyLaw n γ) - testPower φ (cauchyLaw n γ)) -
            (testPower φStar (gaussianLaw n σ) - testPower φ (gaussianLaw n σ)) := by
      calc
        ∫ y, (φStar y - φ y) * (η * cauchyPDF n γ y - gaussianPDF n σ y)
          = ∫ y, (η * (φStar y * cauchyPDF n γ y - φ y * cauchyPDF n γ y) -
              (φStar y * gaussianPDF n σ y - φ y * gaussianPDF n σ y)) := by
            congr 1 with y
            ring
        _ = (∫ y, η * (φStar y * cauchyPDF n γ y - φ y * cauchyPDF n γ y)) -
              ∫ y, (φStar y * gaussianPDF n σ y - φ y * gaussianPDF n σ y) :=
            integral_sub ((hc_star.sub hc_φ).const_mul η) (hg_star.sub hg_φ)
        _ = η * (testPower φStar (cauchyLaw n γ) - testPower φ (cauchyLaw n γ)) -
              (testPower φStar (gaussianLaw n σ) - testPower φ (gaussianLaw n σ)) := by
            rw [integral_const_mul, integral_sub hc_star hc_φ, integral_sub hg_star hg_φ,
              ← testPower_cauchyLaw_eq n hγ, ← testPower_cauchyLaw_eq n hγ,
              ← testPower_gaussianLaw_eq n hσ, ← testPower_gaussianLaw_eq n hσ]
    have hnn : 0 ≤ ∫ y, (φStar y - φ y) * (η * cauchyPDF n γ y - gaussianPDF n σ y) :=
      integral_nonneg hpt
    rw [hint_eq, hpfStar] at hnn
    have hmul_nn : 0 ≤ η * (testPower φStar (cauchyLaw n γ) - testPower φ (cauchyLaw n γ)) := by
      linarith
    have hdiff_nn : 0 ≤ testPower φStar (cauchyLaw n γ) - testPower φ (cauchyLaw n γ) :=
      nonneg_of_mul_nonneg_right hmul_nn hη_pos
    linarith

/-- Any randomized test with false-alarm probability at most `pFalseAlarm n σ γ η` has
detection power at most `pDetect n σ γ η` (for `η ≥ 0`). -/
theorem testPower_cauchyLaw_le_pDetect (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {η : ℝ} (hη : 0 ≤ η) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsRandomizedTest φ)
    (hpf : testPower φ (gaussianLaw n σ) ≤ pFalseAlarm n σ γ η) :
    testPower φ (cauchyLaw n γ) ≤ pDetect n σ γ η := by
  have hprob := isProbabilityMeasure_cauchyLaw n hγ
  have hle := (isMostPowerfulTest_iff.mp (isMostPowerfulTest_lrt n hσ hγ hη)).2.2 φ hφ hpf
  have hlrt : testPower ((lrtAcceptGaussian n σ γ η)ᶜ.indicator 1) (cauchyLaw n γ) =
      pDetect n σ γ η := by
    rw [testPower_indicator_one (measurableSet_lrtAcceptGaussian n σ γ η).compl,
      measureReal_compl (measurableSet_lrtAcceptGaussian n σ γ η), probReal_univ, ← pMiss_def,
      pDetect_def]
  exact hle.trans_eq hlrt

/-- Any measurable Gaussian-acceptance region `A` with false-alarm probability at most
`pFalseAlarm n σ γ η` has missed-detection probability at least `pMiss n σ γ η`. -/
theorem pMiss_le_of_measurableSet (n : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {η : ℝ} (hη : 0 ≤ η) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hpf : (gaussianLaw n σ).real Aᶜ ≤ pFalseAlarm n σ γ η) :
    pMiss n σ γ η ≤ (cauchyLaw n γ).real A := by
  have hprob := isProbabilityMeasure_cauchyLaw n hγ
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := Aᶜ.indicator 1
  have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one hA.compl
  have hpf' : testPower φ (gaussianLaw n σ) ≤ pFalseAlarm n σ γ η := by
    simpa [φ, testPower_indicator_one hA.compl] using hpf
  have hpow := testPower_cauchyLaw_le_pDetect n hσ hγ hη hφ hpf'
  rw [testPower_indicator_one hA.compl, measureReal_compl hA, probReal_univ, pDetect_def] at hpow
  linarith

/-! ### Canonical optimal Neyman-Pearson threshold selectors -/

/-- Canonical Neyman-Pearson threshold achieving false-alarm probability `ε ∈ (0, 1)` when
`1 ≤ n`, `σ > 0`, `γ > 0`, and defaulting to `0` outside the valid domain. -/
def npThresholdFalseAlarm (n : ℕ) (σ γ ε : ℝ) : ℝ :=
  if h : 1 ≤ n ∧ 0 < σ ∧ 0 < γ ∧ ε ∈ Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_threshold_pFalseAlarm h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Unfolding lemma for `npThresholdFalseAlarm`. -/
theorem npThresholdFalseAlarm_def (n : ℕ) (σ γ ε : ℝ) :
    npThresholdFalseAlarm n σ γ ε =
      if h : 1 ≤ n ∧ 0 < σ ∧ 0 < γ ∧ ε ∈ Ioo (0 : ℝ) 1 then
        Classical.choose (existsUnique_threshold_pFalseAlarm h.1 h.2.1 h.2.2.1 h.2.2.2)
      else 0 := by rfl

/-- Evaluation lemma for `npThresholdFalseAlarm`. -/
@[simp]
theorem npThresholdFalseAlarm_apply (n : ℕ) (σ γ ε : ℝ) :
    npThresholdFalseAlarm n σ γ ε =
      if h : 1 ≤ n ∧ 0 < σ ∧ 0 < γ ∧ ε ∈ Ioo (0 : ℝ) 1 then
        Classical.choose (existsUnique_threshold_pFalseAlarm h.1 h.2.1 h.2.2.1 h.2.2.2)
      else 0 := by rfl

/-- Exact false-alarm calibration `pFalseAlarm n σ γ (npThresholdFalseAlarm n σ γ ε) = ε`. -/
theorem pFalseAlarm_npThresholdFalseAlarm {n : ℕ} (hn : 1 ≤ n) {σ γ ε : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    pFalseAlarm n σ γ (npThresholdFalseAlarm n σ γ ε) = ε := by
  rw [npThresholdFalseAlarm_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_threshold_pFalseAlarm h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · exfalso; exact h ⟨hn, hσ, hγ, hε⟩

/-- Uniqueness characterization of `npThresholdFalseAlarm`. -/
theorem npThresholdFalseAlarm_eq {n : ℕ} (hn : 1 ≤ n) {σ γ η ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hpf : pFalseAlarm n σ γ η = ε) :
    npThresholdFalseAlarm n σ γ ε = η := by
  rw [npThresholdFalseAlarm_def]
  split_ifs with h
  · exact ((Classical.choose_spec
      (existsUnique_threshold_pFalseAlarm h.1 h.2.1 h.2.2.1 h.2.2.2)).2 η hpf).symm
  · exfalso; exact h ⟨hn, hσ, hγ, hε⟩

/-- The threshold `npThresholdFalseAlarm n σ γ ε` lies strictly in `(0, etaPeak n ξ)`. -/
theorem npThresholdFalseAlarm_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {σ γ ε : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    npThresholdFalseAlarm n σ γ ε ∈ Ioo 0 (etaPeak n (xiParam σ γ)) :=
  threshold_mem_Ioo_of_pFalseAlarm_eq hn hσ hγ hε
    (pFalseAlarm_npThresholdFalseAlarm hn hσ hγ hε)

/-- The LRT at threshold `npThresholdFalseAlarm n σ γ ε` is most powerful at level `ε`. -/
theorem isMostPowerfulTest_npThresholdFalseAlarm {n : ℕ} (hn : 1 ≤ n) {σ γ ε : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IsMostPowerfulTest (gaussianLaw n σ) (cauchyLaw n γ) ε
      ((lrtAcceptGaussian n σ γ (npThresholdFalseAlarm n σ γ ε))ᶜ.indicator 1) := by
  have hη : 0 ≤ npThresholdFalseAlarm n σ γ ε :=
    (npThresholdFalseAlarm_mem_Ioo hn hσ hγ hε).1.le
  have hmp := isMostPowerfulTest_lrt n hσ hγ hη
  rwa [pFalseAlarm_npThresholdFalseAlarm hn hσ hγ hε] at hmp

/-- Canonical Neyman-Pearson threshold achieving missed-detection probability `ε ∈ (0, 1)` when
`1 ≤ n`, `σ > 0`, `γ > 0`, and defaulting to `0` outside the valid domain. -/
def npThresholdMiss (n : ℕ) (σ γ ε : ℝ) : ℝ :=
  if h : 1 ≤ n ∧ 0 < σ ∧ 0 < γ ∧ ε ∈ Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_threshold_pMiss h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Unfolding lemma for `npThresholdMiss`. -/
theorem npThresholdMiss_def (n : ℕ) (σ γ ε : ℝ) :
    npThresholdMiss n σ γ ε =
      if h : 1 ≤ n ∧ 0 < σ ∧ 0 < γ ∧ ε ∈ Ioo (0 : ℝ) 1 then
        Classical.choose (existsUnique_threshold_pMiss h.1 h.2.1 h.2.2.1 h.2.2.2)
      else 0 := by rfl

/-- Evaluation lemma for `npThresholdMiss`. -/
@[simp]
theorem npThresholdMiss_apply (n : ℕ) (σ γ ε : ℝ) :
    npThresholdMiss n σ γ ε =
      if h : 1 ≤ n ∧ 0 < σ ∧ 0 < γ ∧ ε ∈ Ioo (0 : ℝ) 1 then
        Classical.choose (existsUnique_threshold_pMiss h.1 h.2.1 h.2.2.1 h.2.2.2)
      else 0 := by rfl

/-- Exact missed-detection calibration `pMiss n σ γ (npThresholdMiss n σ γ ε) = ε`. -/
theorem pMiss_npThresholdMiss {n : ℕ} (hn : 1 ≤ n) {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    pMiss n σ γ (npThresholdMiss n σ γ ε) = ε := by
  rw [npThresholdMiss_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_threshold_pMiss h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · exfalso; exact h ⟨hn, hσ, hγ, hε⟩

/-- Uniqueness characterization of `npThresholdMiss`. -/
theorem npThresholdMiss_eq {n : ℕ} (hn : 1 ≤ n) {σ γ η ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hpm : pMiss n σ γ η = ε) :
    npThresholdMiss n σ γ ε = η := by
  rw [npThresholdMiss_def]
  split_ifs with h
  · exact ((Classical.choose_spec
      (existsUnique_threshold_pMiss h.1 h.2.1 h.2.2.1 h.2.2.2)).2 η hpm).symm
  · exfalso; exact h ⟨hn, hσ, hγ, hε⟩

/-- The threshold `npThresholdMiss n σ γ ε` lies strictly in `(0, etaPeak n ξ)`. -/
theorem npThresholdMiss_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    npThresholdMiss n σ γ ε ∈ Ioo 0 (etaPeak n (xiParam σ γ)) :=
  threshold_mem_Ioo_of_pMiss_eq hn hσ hγ hε (pMiss_npThresholdMiss hn hσ hγ hε)

/-- The LRT at threshold `npThresholdMiss n σ γ ε` is most powerful at its false-alarm level. -/
theorem isMostPowerfulTest_npThresholdMiss {n : ℕ} (hn : 1 ≤ n) {σ γ ε : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IsMostPowerfulTest (gaussianLaw n σ) (cauchyLaw n γ)
      (pFalseAlarm n σ γ (npThresholdMiss n σ γ ε))
      ((lrtAcceptGaussian n σ γ (npThresholdMiss n σ γ ε))ᶜ.indicator 1) :=
  isMostPowerfulTest_lrt n hσ hγ (npThresholdMiss_mem_Ioo hn hσ hγ hε).1.le

/-! ### Lemma 2: operating regime selection under fixed error probabilities -/

/-- Lemma 2 (`\label{lem:regime}`, Case 1): whenever `pFalseAlarm n σ γ (η n) = ε` eventually for
`ε ∈ (0, 1)`, the detector operates under Regime `(R-i)`, i.e., `(η / η_max)^{2 / (n + 1)} → 1`. -/
theorem lemma2_regime_pFalseAlarm {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) {η : ℕ → ℝ}
    (heq : ∀ᶠ n in atTop, pFalseAlarm n σ γ (η n) = ε) :
    Tendsto (fun n : ℕ ↦ (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let κ : ℝ := (max 0 a + 1) / 2
    have hκ_gt_a : a < κ := by dsimp [κ]; linarith [le_max_right 0 a, ha]
    have hκ : κ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by dsimp [κ]; linarith [le_max_left 0 a], ?_⟩
      dsimp [κ]
      linarith [max_lt zero_lt_one ha]
    let η₁ : ℕ → ℝ := fun n ↦ etaMax n ξ * κ ^ (((n : ℝ) + 1) / 2)
    have hη₁ : ∀ᶠ n in atTop, 0 < η₁ n := by
      filter_upwards with n
      exact mul_pos (etaMax_pos n hξ) (Real.rpow_pos_of_pos hκ.1 _)
    have hreg₁ : Tendsto (fun n : ℕ ↦ (η₁ n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 κ) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      dsimp [η₁]
      rw [mul_div_cancel_left₀ _ (etaMax_pos n hξ).ne', ← Real.rpow_mul hκ.1.le,
        show (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 by field_simp, Real.rpow_one]
    have hpf₁ := tendsto_pFalseAlarm_regime2 hσ hγ hκ hη₁ hreg₁
    filter_upwards [eventually_ge_atTop 1, heq, hpf₁.eventually (Iio_mem_nhds hε.1)] with
        n hn hpf_eq hpf₁_lt
    have hmem := threshold_mem_Ioo_of_pFalseAlarm_eq hn hσ hγ hε hpf_eq
    have hη_lt : η₁ n < η n := by
      by_contra hle
      push Not at hle
      have hmono := pFalseAlarm_mono n σ γ hle
      rw [hpf_eq] at hmono
      linarith
    have hm_pos : 0 < etaMax n ξ := etaMax_pos n hξ
    have hr₁ : (η₁ n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) = κ := by
      dsimp [η₁]
      rw [mul_div_cancel_left₀ _ hm_pos.ne', ← Real.rpow_mul hκ.1.le,
        show (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 by field_simp, Real.rpow_one]
    have hpow_lt : κ < (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
      rw [← hr₁]
      exact Real.rpow_lt_rpow (div_nonneg (mul_pos hm_pos (Real.rpow_pos_of_pos hκ.1 _)).le
        hm_pos.le) (div_lt_div_of_pos_right hη_lt hm_pos) (by positivity)
    exact hκ_gt_a.trans hpow_lt
  · filter_upwards [eventually_ge_atTop 1, heq] with n hn hpf_eq
    have hmem := threshold_mem_Ioo_of_pFalseAlarm_eq hn hσ hγ hε hpf_eq
    have hlt_max : η n < etaMax n ξ := lt_of_lt_of_le hmem.2 (etaPeak_le_etaMax n hξ)
    have hm_pos : 0 < etaMax n ξ := etaMax_pos n hξ
    have hpow_lt : (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) < 1 :=
      Real.rpow_lt_one (div_nonneg hmem.1.le hm_pos.le) ((div_lt_one hm_pos).mpr hlt_max)
        (by positivity)
    exact hpow_lt.trans hb

/-- Lemma 2 (`\label{lem:regime}`, Case 2): whenever `pMiss n σ γ (η n) = ε` eventually for
`ε ∈ (0, 1)`, there exists a unique `κ ∈ (0, 1)` solving `missRegime2Limit ξ κ = ε`, and the
detector operates under Regime `(R-ii)` with `(η / η_max)^{2 / (n + 1)} → κ`. -/
theorem lemma2_regime_pMiss {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) {η : ℕ → ℝ}
    (heq : ∀ᶠ n in atTop, pMiss n σ γ (η n) = ε) :
    ∃! κ ∈ Ioo (0 : ℝ) 1, missRegime2Limit (xiParam σ γ) κ = ε ∧
      Tendsto (fun n : ℕ ↦ (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 κ) := by
  obtain ⟨κ, ⟨hκ_mem, hκ_eq⟩, hκ_uniq⟩ :=
    existsUnique_kappa_of_mem_Ioo (xiParam_pos hσ hγ) hε
  refine ⟨κ, ⟨hκ_mem, hκ_eq, tendsto_div_etaMax_rpow_of_pMiss_eq hσ hγ hε hκ_mem hκ_eq heq⟩,
    fun κ' ⟨hκ'_mem, hκ'_eq, _⟩ ↦ hκ_uniq κ' ⟨hκ'_mem, hκ'_eq⟩⟩

/-! ### Theorem 2: Neyman-Pearson error asymptotics -/

/-- Constant `κ₀(ε) = √(2 / π) * (2 / ξ) * exp(-1 / ξ²) * Q⁻¹(ε / 2)` from Theorem 2, Case 1. -/
def kappa0 (ε ξ : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * (2 / ξ) * Real.exp (-1 / ξ ^ 2) * invGaussianQ (ε / 2)

/-- Unfolding lemma for `kappa0`. -/
theorem kappa0_def (ε ξ : ℝ) :
    kappa0 ε ξ =
      Real.sqrt (2 / Real.pi) * (2 / ξ) * Real.exp (-1 / ξ ^ 2) * invGaussianQ (ε / 2) := by
  rfl

/-- Evaluation lemma for `kappa0`. -/
@[simp]
theorem kappa0_apply (ε ξ : ℝ) :
    kappa0 ε ξ =
      Real.sqrt (2 / Real.pi) * (2 / ξ) * Real.exp (-1 / ξ ^ 2) * invGaussianQ (ε / 2) := by
  rfl

/-- Positivity of `kappa0 ε ξ` for `ε ∈ (0, 1)` and `ξ > 0`. -/
theorem kappa0_pos {ε ξ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hξ : 0 < ξ) : 0 < kappa0 ε ξ := by
  have hinv : 0 < invGaussianQ (ε / 2) :=
    invGaussianQ_pos ⟨by linarith [hε.1], by linarith [hε.2]⟩
  rw [kappa0_apply]
  positivity

/-- Theorem 2 (`\label{th:error}`, Case 1): whenever `pFalseAlarm n σ γ (η n) = ε` eventually for
`ε ∈ (0, 1)`, we have `(1 - P_D) ~ κ₀(ε) / √n`. -/
theorem tendsto_pMiss_np_case1 {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) {η : ℕ → ℝ}
    (heq : ∀ᶠ n in atTop, pFalseAlarm n σ γ (η n) = ε) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (η n) / (kappa0 ε (xiParam σ γ) / Real.sqrt (n : ℝ)))
      atTop (𝓝 1) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hη_bounds : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ := by
    filter_upwards [eventually_ge_atTop 1, heq] with n hn hpf_eq
    have hmem := threshold_mem_Ioo_of_pFalseAlarm_eq hn hσ hγ hε hpf_eq
    exact ⟨hmem.1, lt_of_lt_of_le hmem.2 (etaPeak_le_etaMax n hξ)⟩
  have hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1) :=
    lemma2_regime_pFalseAlarm hσ hγ hε heq
  have hpf_div := tendsto_pFalseAlarm_div_regime1 hσ hγ hη_bounds hreg
  have hq_lim : Tendsto (fun n : ℕ ↦
      gaussianQ (Real.sqrt (2 * Real.log (etaMax n ξ / η n)))) atTop (𝓝 (ε / 2)) := by
    have hdiv := (tendsto_const_nhds (x := ε / 2)).div hpf_div one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [heq] with n hpf_eq
    have hq_ne : gaussianQ (Real.sqrt (2 * Real.log (etaMax n ξ / η n))) ≠ 0 :=
      (ProbabilityTheory.gaussianQ_pos _).ne'
    dsimp only [Pi.div_def]
    dsimp only [ξ] at hq_ne ⊢
    rw [hpf_eq]
    field_simp [hε.1.ne', hq_ne]
  have hε2_mem : ε / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hinv_pos : 0 < invGaussianQ (ε / 2) :=
    invGaussianQ_pos ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hv_lim := tendsto_of_tendsto_gaussianQ hε2_mem hq_lim
  have hsqrt_log : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (etaMax n ξ / η n)))
      atTop (𝓝 (invGaussianQ (ε / 2) / Real.sqrt 2)) := by
    have hdiv := hv_lim.div_const (Real.sqrt 2)
    refine hdiv.congr fun n ↦ ?_
    rw [Real.sqrt_mul zero_le_two, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hlog_ratio : Tendsto (fun n : ℕ ↦
      Real.sqrt (Real.log (etaMax n ξ / η n)) / (invGaussianQ (ε / 2) / Real.sqrt 2))
      atTop (𝓝 1) := by
    have hc_ne : invGaussianQ (ε / 2) / Real.sqrt 2 ≠ 0 := by positivity
    simpa only [div_self hc_ne] using hsqrt_log.div_const (invGaussianQ (ε / 2) / Real.sqrt 2)
  have heta_inv : Tendsto (fun n : ℕ ↦
      (Real.exp (1 / ξ ^ 2) * (ξ / 2) * Real.sqrt (n : ℝ)) / etaMax n ξ) atTop (𝓝 1) := by
    simpa only [inv_one] using
      ((tendsto_etaMax_div_sqrt hξ).inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
  have hmiss := tendsto_pMiss_div_regime1 hσ hγ hη_bounds hreg
  have hprod := (hmiss.mul hlog_ratio).mul heta_inv
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hη_bounds] with n hn ⟨hn₀, hnm⟩
  dsimp only [ξ] at hn₀ hnm ⊢
  have hξ' : 0 < xiParam σ γ := hξ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : 0 < etaMax n (xiParam σ γ) := etaMax_pos n hξ'
  have hlog_pos : 0 < Real.log (etaMax n (xiParam σ γ) / η n) :=
    Real.log_pos ((one_lt_div hn₀).mpr hnm)
  have hsq_log : Real.sqrt (Real.log (etaMax n (xiParam σ γ) / η n)) ≠ 0 :=
    (Real.sqrt_pos.mpr hlog_pos).ne'
  have hsq_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq_2pi : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
    Real.sqrt_div zero_le_two Real.pi
  have hexp_neg : Real.exp (-1 / xiParam σ γ ^ 2) = (Real.exp (1 / xiParam σ γ ^ 2))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [kappa0_apply, hsq_2pi, hexp_neg]
  field_simp [hξ'.ne', hinv_pos.ne', hsq_log, hsq_n, hsq_pi, hsq_2, hm_pos.ne',
    Real.exp_ne_zero _]
  rw [Real.sq_sqrt zero_le_two]

/-- Two-sided `Θ(1 / √n)` bounds (`Arxiv.tex:229`) for `pMiss` in Theorem 2, Case 1. -/
theorem exists_bounds_pMiss_np_case1 {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) {η : ℕ → ℝ}
    (heq : ∀ᶠ n in atTop, pFalseAlarm n σ γ (η n) = ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ n : ℕ in atTop,
        c₁ / Real.sqrt (n : ℝ) ≤ pMiss n σ γ (η n) ∧
        pMiss n σ γ (η n) ≤ c₂ / Real.sqrt (n : ℝ) := by
  let κ₀ := kappa0 ε (xiParam σ γ)
  have hκ₀ : 0 < κ₀ := kappa0_pos hε (xiParam_pos hσ hγ)
  have hlim := tendsto_pMiss_np_case1 hσ hγ hε heq
  refine ⟨κ₀ / 2, (3 / 2) * κ₀, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 3 / 2))] with n hn hmem
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < κ₀ / Real.sqrt (n : ℝ) := div_pos hκ₀ (Real.sqrt_pos.mpr hn_pos)
  have hlo : (1 / 2) * (κ₀ / Real.sqrt (n : ℝ)) < pMiss n σ γ (η n) :=
    (lt_div_iff₀ hden).mp hmem.1
  have hhi : pMiss n σ γ (η n) < (3 / 2) * (κ₀ / Real.sqrt (n : ℝ)) :=
    (div_lt_iff₀ hden).mp hmem.2
  refine ⟨le_trans (le_of_eq ?_) hlo.le, hhi.le.trans (le_of_eq ?_)⟩ <;> ring

/-- Case 1 of Theorem 2 instantiated at the canonical threshold `npThresholdFalseAlarm`. -/
theorem tendsto_pMiss_npThresholdFalseAlarm {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      pMiss n σ γ (npThresholdFalseAlarm n σ γ ε) /
        (kappa0 ε (xiParam σ γ) / Real.sqrt (n : ℝ))) atTop (𝓝 1) :=
  tendsto_pMiss_np_case1 hσ hγ hε
    ((eventually_ge_atTop 1).mono fun _ hn ↦ pFalseAlarm_npThresholdFalseAlarm hn hσ hγ hε)

/-- Theorem 2 (`\label{th:error}`, Case 2): whenever `pMiss n σ γ (η n) = ε` eventually for
`ε ∈ (0, 1)`, there exist `κ₁, κ₂, κ₃, κ₄ > 0` such that eventually
`κ₁ * exp(-κ₂ * n) / √n ≤ P_F ≤ κ₃ * exp(-κ₄ * n) / √n`. -/
theorem exists_bounds_pFalseAlarm_np_case2 {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) {η : ℕ → ℝ}
    (heq : ∀ᶠ n in atTop, pMiss n σ γ (η n) = ε) :
    ∃ κ₁ κ₂ κ₃ κ₄ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ 0 < κ₄ ∧
      ∀ᶠ n : ℕ in atTop,
        κ₁ * Real.exp (-κ₂ * (n : ℝ)) / Real.sqrt (n : ℝ) ≤ pFalseAlarm n σ γ (η n) ∧
        pFalseAlarm n σ γ (η n) ≤ κ₃ * Real.exp (-κ₄ * (n : ℝ)) / Real.sqrt (n : ℝ) := by
  obtain ⟨κ, ⟨hκ_mem, _, hreg⟩, _⟩ := lemma2_regime_pMiss hσ hγ hε heq
  have hη : ∀ᶠ n in atTop, 0 < η n := by
    filter_upwards [eventually_ge_atTop 1, heq] with n hn hpm_eq
    exact (threshold_mem_Ioo_of_pMiss_eq hn hσ hγ hε hpm_eq).1
  exact exists_bounds_pFalseAlarm_regime2 hσ hγ hκ_mem hη hreg

/-- Case 2 of Theorem 2 instantiated at the canonical threshold `npThresholdMiss`. -/
theorem exists_bounds_pFalseAlarm_npThresholdMiss {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ κ₁ κ₂ κ₃ κ₄ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ 0 < κ₄ ∧
      ∀ᶠ n : ℕ in atTop,
        κ₁ * Real.exp (-κ₂ * (n : ℝ)) / Real.sqrt (n : ℝ) ≤
          pFalseAlarm n σ γ (npThresholdMiss n σ γ ε) ∧
        pFalseAlarm n σ γ (npThresholdMiss n σ γ ε) ≤
          κ₃ * Real.exp (-κ₄ * (n : ℝ)) / Real.sqrt (n : ℝ) :=
  exists_bounds_pFalseAlarm_np_case2 hσ hγ hε
    ((eventually_ge_atTop 1).mono fun _ hn ↦ pMiss_npThresholdMiss hn hσ hγ hε)

/-- **Theorem 2 (`\label{th:error}`)** of Fahs, Abou-Faycal, and Issa: bundles Neyman-Pearson
optimality (`IsMostPowerfulTest`), exact error calibration, Case 1 `(1 - P_D) ~ κ₀(ε) / √n`, and
Case 2 two-sided exponential bounds for the canonical optimal detectors `npThresholdFalseAlarm`
and `npThresholdMiss`. -/
theorem theorem2_neymanPearson {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (∀ n : ℕ, 1 ≤ n →
      IsMostPowerfulTest (gaussianLaw n σ) (cauchyLaw n γ) ε
        ((lrtAcceptGaussian n σ γ (npThresholdFalseAlarm n σ γ ε))ᶜ.indicator 1) ∧
      pFalseAlarm n σ γ (npThresholdFalseAlarm n σ γ ε) = ε) ∧
    Tendsto (fun n : ℕ ↦
      pMiss n σ γ (npThresholdFalseAlarm n σ γ ε) /
        (kappa0 ε (xiParam σ γ) / Real.sqrt (n : ℝ))) atTop (𝓝 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      IsMostPowerfulTest (gaussianLaw n σ) (cauchyLaw n γ)
        (pFalseAlarm n σ γ (npThresholdMiss n σ γ ε))
        ((lrtAcceptGaussian n σ γ (npThresholdMiss n σ γ ε))ᶜ.indicator 1) ∧
      pMiss n σ γ (npThresholdMiss n σ γ ε) = ε) ∧
    (∃ κ₁ κ₂ κ₃ κ₄ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ 0 < κ₄ ∧
      ∀ᶠ n : ℕ in atTop,
        κ₁ * Real.exp (-κ₂ * (n : ℝ)) / Real.sqrt (n : ℝ) ≤
          pFalseAlarm n σ γ (npThresholdMiss n σ γ ε) ∧
        pFalseAlarm n σ γ (npThresholdMiss n σ γ ε) ≤
          κ₃ * Real.exp (-κ₄ * (n : ℝ)) / Real.sqrt (n : ℝ)) :=
  ⟨fun _ hn ↦ ⟨isMostPowerfulTest_npThresholdFalseAlarm hn hσ hγ hε,
      pFalseAlarm_npThresholdFalseAlarm hn hσ hγ hε⟩,
    tendsto_pMiss_npThresholdFalseAlarm hσ hγ hε,
    fun _ hn ↦ ⟨isMostPowerfulTest_npThresholdMiss hn hσ hγ hε,
      pMiss_npThresholdMiss hn hσ hγ hε⟩,
    exists_bounds_pFalseAlarm_npThresholdMiss hσ hγ hε⟩

end Papers.arxiv_2408_06269
