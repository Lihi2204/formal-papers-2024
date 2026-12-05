module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09638.AlignmentAndLogNormal
public import Papers.arxiv_2410_09638.Model
public import Papers.arxiv_2410_09638.Normal
public import Papers.arxiv_2410_09638.ParetoIntegrals
public import Papers.arxiv_2410_09638.PowerPower
public import Papers.arxiv_2410_09638.UniformExp
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Pareto.Support

/-!
# Compiled-Source Discrepancy Counterexamples and Repaired Results for `arXiv:2410.09638v1`

This module formalizes compiling Lean 4 counterexamples and repaired identities on genuine
measure-theoretic carriers for the mathematical discrepancies in the compiled LaTeX source of
El-Mahdi El-Mhamdi and Lê-Nguyên Hoang, *"On Goodhart's law, with an application to value
alignment"* (`arXiv:2410.09638v1`), documented in `README.md#formalization-notes`.

## Summary of formalized counterexamples and repairs

1. **Uniform-exponential variance and rate (`results.tex`, Section 3.1, line 6)**:
   `erratum1_uniformExp_variance_and_rate` and `erratum1_uniformExp_counterexample_at_one` show
   that on `canonicalModelMeasure (uniformMeasure 0 1) (expMeasure (1 / (ε * √12)))`,
   $\mathrm{Var}(G) = 1/12 \neq 1$ and $\mathrm{Var}(\xi)/\mathrm{Var}(G) = 144\varepsilon^2 \neq
   \varepsilon^2$.
2. **Normal Lemma 8 coefficient (`appendix.tex`, Lemma 8, line 255)**:
   `erratum_normal_lemma8_counterexample` specializes `not_lemma_alpha_normal_typo` to
   `canonicalModelMeasure (gaussianReal 0 1) (gaussianReal 0 ⟨3, ...⟩)` ($\sigma = 2 \neq 1$).
3. **Uniform-power and log-normal variance calibration (`results.tex`, lines 64 and 164)**:
   `erratum2_uniformPower_calibration`, `erratum2_uniformPower_counterexample_at_five_one`,
   `erratum2b_logNormal_calibration`, and `erratum2b_logNormal_counterexample_at_one` verify the
   $144\varepsilon^2$ and $12\varepsilon^2$ discrepancies under `uniformMeasure 0 1`
   ($\mathrm{Var}(G) = 1/12$) and establish exact calibration.
4. **Uniform-power turning-point quantile rate (`results.tex`, Theorem 4, line 79)**:
   `erratum3_uniformPower_threshold_tail_eq` and `erratum3_uniformPower_threshold_tendsto` prove
   that for $m = 1 + \eta$ with $\eta = (\beta - 2)\sqrt{(\beta - 3)/(\beta - 1)}\,\varepsilon$,
   $\alpha(\varepsilon) \sim \sqrt{(\beta - 3)/(\beta - 1)}\,\varepsilon$ rather than
   $\sqrt{(\beta - 1)/(\beta - 3)}\,\varepsilon$ (ratio $1/2 \neq 1$ at $\beta = 5$).
5. **Power-power calibration, Lemma 30, and Theorem 5 (`results.tex`, lines 119–138;
   `appendix.tex`, lines 792, 908, 945, 955, 977–980)**:
   `erratum4a_paperPowerPowerC_neg_at_half`, `erratum4a_paperPowerPowerC_zero_at_one`,
   `erratum4b_paperPowerPowerD_ne`, `erratum4c_lemma30_counterexample`, and
   `erratum4d_powerPower_scaleRatio_ne` witness the scale inversion, sign reversal/vanishing of
   $C$, discrepancy in $D$, and failure of Lemma 30 at $\kappa = \nu = 0$.
   `theorem_power_power_mid_calibrated` and `theorem_power_power_gt_calibrated` supply the
   variance-calibrated Theorem 5 asymptotics (yielding $D_{\mathrm{cal}} = (\beta - 2)^{-1}$).
6. **Worst-case conditional mixture normalization and atom location (`appendix.tex`, Appendix F,
   lines 1029–1034)**:
   `erratum5_unnormalized_mixture_total_mass` and `erratum5_paper_atom_nonzero_mean` show that
   $\frac{1}{2}\delta_{x_g} + p^\xi_2(\cdot \mid g)$ has total mass $3/2 \neq 1$ and that
   $x_g^{\mathrm{paper}} = -2(\beta_g - 1)\eta_g / (\beta_g - 2)$ gives conditional mean
   $-(\beta_g - 1)\eta_g / (2(\beta_g - 2)) \neq 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Interval ENNReal NNReal unitInterval

namespace Papers.arxiv_2410_09638

/-! ### 1. Uniform-Exponential Variance & Rate (`results.tex`, Section 3.1, line 6) -/

section Erratum1

/-- On the canonical product space for $G \sim \mathrm{Unif}[0, 1]$ and
$\xi \sim \mathrm{Exp}(1 / (\varepsilon \sqrt{12}))$ ($\varepsilon > 0$), $\mathrm{Var}(G) = 1/12$
and the squared noise-to-signal ratio equals $144 \varepsilon^2 \neq \varepsilon^2$. -/
theorem erratum1_uniformExp_variance_and_rate {ε : ℝ} (hε : 0 < ε) :
    let P : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (ProbabilityTheory.expMeasure (1 / (ε * √12)))
    Var[canonicalGoal; P] = 1 / 12 ∧
      Var[canonicalNoise; P] = 12 * ε ^ 2 ∧
      noiseToSignalSq canonicalGoal canonicalNoise P = 144 * ε ^ 2 ∧
      noiseToSignalSq canonicalGoal canonicalNoise P ≠ ε ^ 2 := by
  intro P
  have hr : 0 < 1 / (ε * √12) := by positivity
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / (ε * √12))) :=
    isProbabilityMeasure_expMeasure hr
  have hG : HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P :=
    hasLaw_canonicalGoal _ _
  have hξ : HasLaw canonicalNoise (ProbabilityTheory.expMeasure (1 / (ε * √12))) P :=
    hasLaw_canonicalNoise _ _
  have hvarG := uniformExp_variance_goal hG
  have hrate := uniformExp_noiseToSignalSq_of_paper_rate hε rfl hG hξ
  refine ⟨hvarG, hrate.1, hrate.2, ?_⟩
  rw [hrate.2]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  linarith

/-- Concrete witness at $\varepsilon = 1$: $\mathrm{Var}(G) = 1/12 \neq 1$ and
$\mathrm{noiseToSignalSq} = 144 \neq 1^2$. -/
theorem erratum1_uniformExp_counterexample_at_one :
    let P : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (ProbabilityTheory.expMeasure (1 / ((1 : ℝ) * √12)))
    Var[canonicalGoal; P] ≠ 1 ∧
      noiseToSignalSq canonicalGoal canonicalNoise P ≠ (1 : ℝ) ^ 2 := by
  have h := erratum1_uniformExp_variance_and_rate zero_lt_one
  dsimp only at h ⊢
  exact ⟨by linarith [h.1], h.2.2.2⟩

end Erratum1

/-! ### 2. Uniform-Power Calibration (`results.tex`, Section 3.3, lines 64 & 67) -/

section Erratum2

/-- On the canonical product space for $G \sim \mathrm{Unif}[0, 1]$ and
$\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$ with $\eta > 0$ and $\beta > 3$, the squared
noise-to-signal ratio equals $12 \frac{\beta - 1}{(\beta - 2)^2 (\beta - 3)} \eta^2$. -/
theorem uniformPower_canonical_noiseToSignalSq {η β : ℝ} (hη : 0 < η) (hβ : 3 < β) :
    let P : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1) (paretoMeasure η (β - 1))
    noiseToSignalSq canonicalGoal canonicalNoise P =
      12 * ((β - 1) * η ^ 2 / ((β - 2) ^ 2 * (β - 3))) := by
  intro P
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη hβ₁
  have hG : HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P :=
    hasLaw_canonicalGoal _ _
  have hξ : HasLaw canonicalNoise (paretoMeasure η (β - 1)) P :=
    hasLaw_canonicalNoise _ _
  have hvarG : Var[canonicalGoal; P] = 1 / 12 := by
    rw [hG.variance_eq, TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]
    norm_num
  have hvarξ : Var[canonicalNoise; P] = (β - 1) * η ^ 2 / ((β - 2) ^ 2 * (β - 3)) := by
    rw [hξ.variance_eq, TauCeti.Probability.variance_id_paretoMeasure hη (by linarith)]
    have hsub1 : β - 1 - 1 = β - 2 := by ring
    have hsub2 : β - 1 - 2 = β - 3 := by ring
    rw [hsub1, hsub2]
  rw [noiseToSignalSq_def, hvarξ, hvarG]
  ring

/-- With the scale $\eta_{\mathrm{paper}} = (\beta - 2)\sqrt{\frac{\beta - 3}{\beta - 1}}\,
\varepsilon\sqrt{12}$ from `results.tex` line 64, the squared noise-to-signal ratio is
$144 \varepsilon^2 \neq \varepsilon^2$, whereas true calibration $\mathrm{noiseToSignalSq} =
\varepsilon^2$ holds iff $\eta = (\beta - 2)\sqrt{\frac{\beta - 3}{\beta - 1}}\,
\frac{\varepsilon}{\sqrt{12}}$. -/
theorem erratum2_uniformPower_calibration {ε β : ℝ} (hε : 0 < ε) (hβ : 3 < β) :
    let ηPaper : ℝ := (β - 2) * √((β - 3) / (β - 1)) * (ε * √12)
    let ηCal : ℝ := (β - 2) * √((β - 3) / (β - 1)) * (ε / √12)
    let P_paper : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (paretoMeasure ηPaper (β - 1))
    let P_cal : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (paretoMeasure ηCal (β - 1))
    noiseToSignalSq canonicalGoal canonicalNoise P_paper = 144 * ε ^ 2 ∧
      noiseToSignalSq canonicalGoal canonicalNoise P_paper ≠ ε ^ 2 ∧
      noiseToSignalSq canonicalGoal canonicalNoise P_cal = ε ^ 2 := by
  intro ηPaper ηCal P_paper P_cal
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have h12 : (0 : ℝ) < √12 := Real.sqrt_pos.2 (by norm_num)
  have hsq12 : √12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hsqβ : √((β - 3) / (β - 1)) ^ 2 = (β - 3) / (β - 1) :=
    Real.sq_sqrt (div_nonneg hβ₃.le hβ₁.le)
  have hηPaper_pos : 0 < ηPaper := by positivity
  have hηCal_pos : 0 < ηCal := by positivity
  have hp1 : noiseToSignalSq canonicalGoal canonicalNoise P_paper = 144 * ε ^ 2 := by
    rw [uniformPower_canonical_noiseToSignalSq hηPaper_pos hβ]
    dsimp only [ηPaper]
    rw [mul_pow, mul_pow, mul_pow, hsqβ, hsq12]
    field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne']
    ring
  have hp2 : noiseToSignalSq canonicalGoal canonicalNoise P_paper ≠ ε ^ 2 := by
    rw [hp1]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    linarith
  have hp3 : noiseToSignalSq canonicalGoal canonicalNoise P_cal = ε ^ 2 := by
    rw [uniformPower_canonical_noiseToSignalSq hηCal_pos hβ]
    dsimp only [ηCal]
    rw [mul_pow, mul_pow, div_pow, hsqβ, hsq12]
    field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne']
  exact ⟨hp1, hp2, hp3⟩

/-- Concrete witness at $\beta = 5, \varepsilon = 1$: $\mathrm{noiseToSignalSq} = 144 \neq 1^2$. -/
theorem erratum2_uniformPower_counterexample_at_five_one :
    let ηPaper : ℝ := ((5 : ℝ) - 2) * √(((5 : ℝ) - 3) / ((5 : ℝ) - 1)) * ((1 : ℝ) * √12)
    let P_paper : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (paretoMeasure ηPaper ((5 : ℝ) - 1))
    noiseToSignalSq canonicalGoal canonicalNoise P_paper ≠ (1 : ℝ) ^ 2 :=
  (erratum2_uniformPower_calibration zero_lt_one (by norm_num)).2.1

/-- On the canonical product space for $G \sim \mathrm{Unif}[0, 1]$ and
$\xi \sim \mathrm{LogNormal}(0, \eta^2)$, choosing $\eta_{\mathrm{paper}}^2 =
\ln((1 + \sqrt{1 + 4\varepsilon^2}) / 2)$ from `results.tex` line 164 gives
$\mathrm{noiseToSignalSq} = 12\varepsilon^2 \neq \varepsilon^2$, whereas exact calibration
$\mathrm{noiseToSignalSq} = \varepsilon^2$ holds iff $\eta^2 =
\ln((1 + \sqrt{1 + \varepsilon^2 / 3}) / 2)$. -/
theorem erratum2b_logNormal_calibration {ε : ℝ} (hε : 0 < ε) :
    let ηPaper : ℝ := √(Real.log ((1 + √(1 + 4 * ε ^ 2)) / 2))
    let ηCal : ℝ := √(Real.log ((1 + √(1 + ε ^ 2 / 3)) / 2))
    let P_paper : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.logNormalMeasure 0 ⟨ηPaper ^ 2, sq_nonneg ηPaper⟩)
    let P_cal : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.logNormalMeasure 0 ⟨ηCal ^ 2, sq_nonneg ηCal⟩)
    noiseToSignalSq canonicalGoal canonicalNoise P_paper = 12 * ε ^ 2 ∧
      noiseToSignalSq canonicalGoal canonicalNoise P_paper ≠ ε ^ 2 ∧
      noiseToSignalSq canonicalGoal canonicalNoise P_cal = ε ^ 2 := by
  intro ηPaper ηCal P_paper P_cal
  have hlogP : 0 < Real.log ((1 + √(1 + 4 * ε ^ 2)) / 2) :=
    log_half_one_add_sqrt_pos hε
  have hlogC : 0 < Real.log ((1 + √(1 + ε ^ 2 / 3)) / 2) := by
    have hε' : 0 < ε / √12 := by positivity
    have heq : 4 * (ε / √12) ^ 2 = ε ^ 2 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      ring
    simpa only [heq] using log_half_one_add_sqrt_pos hε'
  have hηP_pos : 0 < ηPaper := Real.sqrt_pos.mpr hlogP
  have hηC_pos : 0 < ηCal := Real.sqrt_pos.mpr hlogC
  have hηP_sq : ηPaper ^ 2 = Real.log ((1 + √(1 + 4 * ε ^ 2)) / 2) := Real.sq_sqrt hlogP.le
  have hηC_sq : ηCal ^ 2 = Real.log ((1 + √(1 + ε ^ 2 / 3)) / 2) := Real.sq_sqrt hlogC.le
  have : IsProbabilityMeasure
      (TauCeti.Probability.logNormalMeasure 0 ⟨ηPaper ^ 2, sq_nonneg ηPaper⟩) :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMeasure _ _
  have : IsProbabilityMeasure
      (TauCeti.Probability.logNormalMeasure 0 ⟨ηCal ^ 2, sq_nonneg ηCal⟩) :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMeasure _ _
  have hG_P : HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P_paper :=
    hasLaw_canonicalGoal _ _
  have hξ_P : HasLaw canonicalNoise
      (TauCeti.Probability.logNormalMeasure 0 ⟨ηPaper ^ 2, sq_nonneg ηPaper⟩) P_paper :=
    hasLaw_canonicalNoise _ _
  have hG_C : HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P_cal :=
    hasLaw_canonicalGoal _ _
  have hξ_C : HasLaw canonicalNoise
      (TauCeti.Probability.logNormalMeasure 0 ⟨ηCal ^ 2, sq_nonneg ηCal⟩) P_cal :=
    hasLaw_canonicalNoise _ _
  have hp := (uniform_logNormal_noiseToSignalSq_of_paper_eq hηP_pos hε hηP_sq hG_P hξ_P).2
  have hne : noiseToSignalSq canonicalGoal canonicalNoise P_paper ≠ ε ^ 2 := by
    rw [hp]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    linarith
  have hc : noiseToSignalSq canonicalGoal canonicalNoise P_cal = ε ^ 2 :=
    (uniform_logNormal_noiseToSignalSq_eq_iff hηC_pos hε hG_C hξ_C).mpr hηC_sq
  exact ⟨hp, hne, hc⟩

/-- Concrete Section 3.5 witness at $\varepsilon = 1$: `noiseToSignalSq = 12 ≠ 1 ^ 2`. -/
theorem erratum2b_logNormal_counterexample_at_one :
    let ηPaper : ℝ := √(Real.log ((1 + √(1 + 4 * (1 : ℝ) ^ 2)) / 2))
    let P_paper : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.logNormalMeasure 0 ⟨ηPaper ^ 2, sq_nonneg ηPaper⟩)
    noiseToSignalSq canonicalGoal canonicalNoise P_paper ≠ (1 : ℝ) ^ 2 :=
  (erratum2b_logNormal_calibration zero_lt_one).2.1

/-- Canonical product-space witness for Normal Lemma 8 (`appendix.tex`, line 255): on
`canonicalModelMeasure (gaussianReal 0 1) (gaussianReal 0 ⟨√3 ^ 2, sq_nonneg (√3)⟩)`, the sum
$M = G + \xi \sim \mathcal{N}(0, 2^2)$ satisfies `not_lemma_alpha_normal_typo`. -/
theorem erratum_normal_lemma8_counterexample :
    let P : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (gaussianReal 0 1)
        (gaussianReal 0 ⟨√3 ^ 2, sq_nonneg (√3)⟩)
    let M : ℝ × ℝ → ℝ := fun z ↦ canonicalGoal z + canonicalNoise z
    ¬ ((fun m : ℝ ↦ P.real {ω | m ≤ M ω} -
        (2 * Real.exp (-m ^ 2 / (2 * 2 ^ 2)) / (m * √(2 * Real.pi))) *
          (1 - 2 ^ 2 / m ^ 2 + 3 * 2 ^ 2 / m ^ 4))
        =O[atTop] (fun m : ℝ ↦ (1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * 2 ^ 2)))) := by
  intro P M
  have : IsProbabilityMeasure (gaussianReal 0 ⟨√3 ^ 2, sq_nonneg (√3)⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hIndep := indepFun_canonicalGoal_canonicalNoise
    (gaussianReal 0 1) (gaussianReal 0 ⟨√3 ^ 2, sq_nonneg (√3)⟩)
  have hG := hasLaw_canonicalGoal (gaussianReal 0 1) (gaussianReal 0 ⟨√3 ^ 2, sq_nonneg (√3)⟩)
  have hξ := hasLaw_canonicalNoise (gaussianReal 0 1) (gaussianReal 0 ⟨√3 ^ 2, sq_nonneg (√3)⟩)
  have hM0 := hasLaw_add_unit_gaussianReal hIndep hG hξ
  have hM : HasLaw M (gaussianReal 0 ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩) P := by
    have hvar : (⟨√(1 + √3 ^ 2) ^ 2, sq_nonneg _⟩ : ℝ≥0) = ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩ := by
      ext
      simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + √3 ^ 2)]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    change HasLaw M (gaussianReal 0 ⟨√(1 + √3 ^ 2) ^ 2, sq_nonneg _⟩) P at hM0
    rwa [hvar] at hM0
  exact not_lemma_alpha_normal_typo hM

end Erratum2

/-! ### 3. Uniform-Power Turning-Point Quantile Rate (`results.tex`, Theorem 4, line 79) -/

section Erratum3

/-- Exact upper-tail probability at the turning-point threshold $m = 1 + \eta$ for
$G \sim \mathrm{Unif}[0, 1]$ and $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$
($\eta > 0, \beta > 3$):
$P(G + \xi \ge 1 + \eta) = \frac{\eta}{\beta - 2}\left(1 - \left(\frac{\eta}{1 + \eta}
\right)^{\beta - 2}\right)$. -/
theorem erratum3_uniformPower_threshold_tail_eq {η β : ℝ} (hη : 0 < η) (hβ : 3 < β) :
    let P : Measure (ℝ × ℝ) :=
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1) (paretoMeasure η (β - 1))
    P.real (topQuantileEvent (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) (1 + η)) =
      (η / (β - 2)) * (1 - (η / (1 + η)) ^ (β - 2)) := by
  intro P
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη hβ₁
  have hG : HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P :=
    hasLaw_canonicalGoal _ _
  have hξ : HasLaw canonicalNoise (paretoMeasure η (β - 1)) P :=
    hasLaw_canonicalNoise _ _
  have hIndep : IndepFun canonicalGoal canonicalNoise P :=
    indepFun_canonicalGoal_canonicalNoise _ _
  have hG_dens : HasLaw canonicalGoal
      (volume.withDensity
        (fun g ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 g))) P := by
    have heq : TauCeti.Probability.uniformMeasure 0 1 =
        volume.withDensity (fun g ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 g)) := by
      rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
      congr 1 with g
      exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal g
    rwa [← heq]
  have hξ_dens : HasLaw canonicalNoise
      (volume.withDensity (fun x ↦ ENNReal.ofReal (paretoPDFReal η (β - 1) x))) P := hξ
  have hpG : Measurable (TauCeti.Probability.uniformPDFReal 0 1) :=
    TauCeti.Probability.measurable_uniformPDFReal
  have hpξ : Measurable (paretoPDFReal η (β - 1)) := measurable_paretoPDFReal η (β - 1)
  have hpG_nn : ∀ g, 0 ≤ TauCeti.Probability.uniformPDFReal 0 1 g := by
    intro g
    by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
    · simp [TauCeti.Probability.uniformPDFReal_of_mem hg]
    · simp [TauCeti.Probability.uniformPDFReal_of_notMem hg]
  have hpξ_nn : ∀ x, 0 ≤ paretoPDFReal η (β - 1) x :=
    paretoPDFReal_nonneg hη.le hβ₁.le
  have hrep :
      P.real (topQuantileEvent (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) (1 + η)) =
        ∫ g, (∫ x in Set.Ici (1 + η - g), paretoPDFReal η (β - 1) x) *
          TauCeti.Probability.uniformPDFReal 0 1 g :=
    isTopQuantileThreshold_eq_integral_tail hIndep hG_dens hξ_dens hpG hpξ
      hpG_nn hpξ_nn (1 + η)
  have hfun : (fun g : ℝ ↦ (∫ x in Set.Ici (1 + η - g), paretoPDFReal η (β - 1) x) *
      TauCeti.Probability.uniformPDFReal 0 1 g) =
      (Set.Ioc (0 : ℝ) 1).indicator (fun g : ℝ ↦ η ^ (β - 1) * (1 + η - g) ^ (1 - β)) := by
    ext g
    by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hg, Set.indicator_of_mem hg]
      simp only [sub_zero, inv_one, mul_one]
      have hge : η ≤ 1 + η - g := by linarith [hg.2]
      have htail := pareto_tail_pow_integral (η := η) (β := β) (a := 1 + η - g) (n := 0)
        hη (by linarith) (by simpa using hβ₁) hge
      simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, zero_add] at htail
      rw [htail, div_self hβ₁.ne', one_mul]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hg, Set.indicator_of_notMem hg, mul_zero]
  rw [hrep, hfun, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ g ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ η ^ (β - 1) * ((1 + η - t) ^ (2 - β) / (β - 2)))
        (η ^ (β - 1) * (1 + η - g) ^ (1 - β)) g := by
    intro g hg
    rw [Set.uIcc_of_le zero_le_one] at hg
    have hpos : 0 < 1 + η - g := by linarith [hg.2]
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + η - t) (-1) g := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id g).neg.const_add (1 + η)
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + η - t) ^ (2 - β))
        ((-1) * (2 - β) * (1 + η - g) ^ ((2 - β) - 1)) g :=
      hinner.rpow_const (Or.inl hpos.ne')
    have hdiv := (hrpow.div_const (β - 2)).const_mul (η ^ (β - 1))
    convert hdiv using 1
    have hexp : 2 - β - 1 = 1 - β := by ring
    rw [hexp]
    field_simp [hβ₂.ne']
    ring
  have hint_deriv : IntervalIntegrable
      (fun g : ℝ ↦ η ^ (β - 1) * (1 + η - g) ^ (1 - β)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ (fun g hg ↦ Or.inl ?_))
    · exact (continuous_const.sub continuous_id).continuousOn
    · rw [Set.uIcc_of_le zero_le_one] at hg
      linarith [hg.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv]
  have h1 : (1 + η - 1) ^ (2 - β) = η ^ (2 - β) := by ring_nf
  have h0 : (1 + η - 0) ^ (2 - β) = (1 + η) ^ (2 - β) := by ring_nf
  rw [h1, h0]
  have hpow1 : η ^ (β - 1) * η ^ (2 - β) = η := by
    rw [← Real.rpow_add hη]
    have : β - 1 + (2 - β) = 1 := by ring
    rw [this, Real.rpow_one]
  have hpow2 : η ^ (β - 1) * (1 + η) ^ (2 - β) = η * (η / (1 + η)) ^ (β - 2) := by
    have h1η : 0 < 1 + η := by linarith
    rw [Real.div_rpow hη.le h1η.le, show (2 - β) = -(β - 2) by ring, Real.rpow_neg h1η.le]
    have hsplit : η ^ (β - 1) = η * η ^ (β - 2) := by
      conv_lhs => rw [show β - 1 = 1 + (β - 2) by ring, Real.rpow_add hη, Real.rpow_one]
    rw [hsplit]
    ring
  calc
    η ^ (β - 1) * (η ^ (2 - β) / (β - 2)) - η ^ (β - 1) * ((1 + η) ^ (2 - β) / (β - 2))
        = (η ^ (β - 1) * η ^ (2 - β) - η ^ (β - 1) * (1 + η) ^ (2 - β)) / (β - 2) := by ring
    _ = (η - η * (η / (1 + η)) ^ (β - 2)) / (β - 2) := by rw [hpow1, hpow2]
    _ = (η / (β - 2)) * (1 - (η / (1 + η)) ^ (β - 2)) := by ring

/-- For $\eta(\varepsilon) = (\beta - 2)\sqrt{\frac{\beta - 3}{\beta - 1}}\,\varepsilon$
(`results.tex` line 78), the top-quantile level $\alpha(\varepsilon) = P(G + \xi \ge 1 +
\eta(\varepsilon))$ satisfies $\alpha(\varepsilon) / (\sqrt{(\beta - 1)/(\beta - 3)}\,\varepsilon)
\to \frac{\beta - 3}{\beta - 1} \neq 1$ as $\varepsilon \to 0^+$, refuting Theorem 4's
claim $\alpha \sim \sqrt{(\beta - 1)/(\beta - 3)}\,\varepsilon$ (`results.tex` line 79). -/
theorem erratum3_uniformPower_threshold_tendsto {β : ℝ} (hβ : 3 < β) :
    let c : ℝ := (β - 2) * √((β - 3) / (β - 1))
    let α : ℝ → ℝ := fun ε ↦
      (canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (paretoMeasure (c * ε) (β - 1))).real
        (topQuantileEvent (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) (1 + c * ε))
    Tendsto (fun ε : ℝ ↦ α ε / (√((β - 1) / (β - 3)) * ε)) (𝓝[>] (0 : ℝ))
      (𝓝 ((β - 3) / (β - 1))) ∧ (β - 3) / (β - 1) ≠ 1 := by
  intro c α
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hc_pos : 0 < c := by positivity
  have hsqrt_pos : 0 < √((β - 1) / (β - 3)) := by positivity
  have hrew : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      α ε / (√((β - 1) / (β - 3)) * ε) =
        ((β - 3) / (β - 1)) * (1 - (c * ε / (1 + c * ε)) ^ (β - 2)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := Set.mem_Ioi.1 hε
    have hη_pos : 0 < c * ε := mul_pos hc_pos hε_pos
    have htail := erratum3_uniformPower_threshold_tail_eq hη_pos hβ
    dsimp only [α]
    rw [htail]
    have hrat : (c * ε / (β - 2)) / (√((β - 1) / (β - 3)) * ε) = (β - 3) / (β - 1) := by
      dsimp only [c]
      rw [Real.sqrt_div hβ₃.le, Real.sqrt_div hβ₁.le]
      have hs1 : √(β - 1) ≠ 0 := (Real.sqrt_pos.2 hβ₁).ne'
      have hs3 : √(β - 3) ≠ 0 := (Real.sqrt_pos.2 hβ₃).ne'
      have hsq3 : √(β - 3) ^ 2 = β - 3 := Real.sq_sqrt hβ₃.le
      have hsq1 : √(β - 1) ^ 2 = β - 1 := Real.sq_sqrt hβ₁.le
      field_simp [hε_pos.ne', hβ₂.ne', hs1, hs3]
      nlinarith
    calc
      ((c * ε) / (β - 2)) * (1 - (c * ε / (1 + c * ε)) ^ (β - 2)) /
          (√((β - 1) / (β - 3)) * ε)
          = ((c * ε / (β - 2)) / (√((β - 1) / (β - 3)) * ε)) *
              (1 - (c * ε / (1 + c * ε)) ^ (β - 2)) := by ring
      _ = ((β - 3) / (β - 1)) * (1 - (c * ε / (1 + c * ε)) ^ (β - 2)) := by rw [hrat]
  have ht_zero : Tendsto (fun ε : ℝ ↦ c * ε / (1 + c * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : ContinuousWithinAt (fun ε : ℝ ↦ c * ε) (Set.Ioi 0) 0 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      simpa using h0.tendsto
    have hden : Tendsto (fun ε : ℝ ↦ 1 + c * ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : ContinuousWithinAt (fun ε : ℝ ↦ 1 + c * ε) (Set.Ioi 0) 0 :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt
      simpa using h1.tendsto
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  have hpow : Tendsto (fun ε : ℝ ↦ (c * ε / (1 + c * ε)) ^ (β - 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Tendsto (fun y : ℝ ↦ y ^ (β - 2)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (β - 2))) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (β - 2) (Or.inr hβ₂.le)).tendsto
    rw [Real.zero_rpow hβ₂.ne'] at hcont
    exact hcont.comp ht_zero
  have hlim : Tendsto
      (fun ε : ℝ ↦ ((β - 3) / (β - 1)) * (1 - (c * ε / (1 + c * ε)) ^ (β - 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((β - 3) / (β - 1))) := by
    have hsub : Tendsto (fun ε : ℝ ↦ 1 - (c * ε / (1 + c * ε)) ^ (β - 2))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    simpa using (tendsto_const_nhds (x := (β - 3) / (β - 1))).mul hsub
  refine ⟨hlim.congr' (hrew.mono fun _ h ↦ h.symm), ?_⟩
  rw [ne_eq, div_eq_one_iff_eq hβ₁.ne']
  linarith

end Erratum3

/-! ### 4. Power-Power Constants & Lemma 30 (`results.tex`, lines 125–138; `appendix.tex`, 792) -/

section Erratum4

/-- Verbatim constant $C(\beta, \gamma)$ from `results.tex` line 136 and `appendix.tex` line 977. -/
def paperPowerPowerC (β γ : ℝ) : ℝ :=
  (β - 2) * (((γ - 1) / (γ - 2)) * ((β - 1) / (β - 2)) - (γ - 1) / (γ - 3)) *
    √(((γ - 3) * (β - 3)) / ((γ - 1) * (β - 1)))

/-- Verbatim constant $D(\beta, \gamma)$ from `results.tex` line 137 and `appendix.tex` line 978. -/
def paperPowerPowerD (β γ : ℝ) : ℝ :=
  ((1 + (β - 1) * (γ + β - 3)) / (γ - 2)) *
    √(((γ - 1) * (β - 3)) / ((γ - 3) * (β - 1)))

/-- Exact factorization of `paperPowerPowerC`: for $\beta > 3$ and $\gamma > 3$,
$C(\beta, \gamma) = -\frac{(\gamma - 1)(1 - (\gamma - \beta))}{(\gamma - 3)(\gamma - 2)}
\sqrt{\frac{(\gamma - 3)(\beta - 3)}{(\gamma - 1)(\beta - 1)}}$, which is negative whenever
$0 < \gamma - \beta < 1$ and zero when $\gamma - \beta = 1$. -/
theorem erratum4a_paperPowerPowerC_eq {β γ : ℝ} (hβ : 3 < β) (hγ : 3 < γ) :
    paperPowerPowerC β γ =
      -(((γ - 1) * (1 - (γ - β))) / ((γ - 3) * (γ - 2))) *
        √(((γ - 3) * (β - 3)) / ((γ - 1) * (β - 1))) := by
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hγ₂ : γ - 2 ≠ 0 := by linarith
  have hγ₃ : γ - 3 ≠ 0 := by linarith
  unfold paperPowerPowerC
  congr 1
  field_simp [hβ₂, hγ₂, hγ₃]
  ring

/-- Counterexample in the regime $\gamma - \beta \in (0, 2)$: at $\beta = 4, \gamma = 9/2$
($\gamma - \beta = 1/2 \in (0, 2)$), `paperPowerPowerC 4 (9 / 2) < 0`, refuting the paper's claim
$C > 0$ on $\gamma - \beta \in (0, 2)$ (`results.tex` line 136). -/
theorem erratum4a_paperPowerPowerC_neg_at_half :
    paperPowerPowerC 4 (9 / 2) < 0 := by
  rw [erratum4a_paperPowerPowerC_eq (by norm_num) (by norm_num)]
  have hsqrt : 0 < √((((9 : ℝ) / 2 - 3) * (4 - 3)) / (((9 : ℝ) / 2 - 1) * (4 - 1))) := by
    positivity
  have hpref :
      -((((9 : ℝ) / 2 - 1) * (1 - (9 / 2 - 4))) / (((9 : ℝ) / 2 - 3) * (9 / 2 - 2))) < 0 := by
    norm_num
  exact mul_neg_of_neg_of_pos hpref hsqrt

/-- Counterexample at $\gamma - \beta = 1 \in (0, 2)$: at $\beta = 4, \gamma = 5$,
`paperPowerPowerC 4 5 = 0`, refuting $C > 0$. -/
theorem erratum4a_paperPowerPowerC_zero_at_one :
    paperPowerPowerC 4 5 = 0 := by
  rw [erratum4a_paperPowerPowerC_eq (by norm_num) (by norm_num)]
  norm_num

/-- Counterexample in the regime $\gamma - \beta > 2$: at $\beta = 4, \gamma = 7$
($\gamma - \beta = 3 > 2$), the paper's constant `paperPowerPowerD 4 7` equals
$5\sqrt{1/2} \neq 1 / 2 = 1 / (\beta - 2)$ (and likewise differs from
`powerPowerConstDRepaired 4 7`, see `powerPowerConstD_four_seven_ne_repaired`). -/
theorem erratum4b_paperPowerPowerD_ne :
    paperPowerPowerD 4 7 ≠ 1 / ((4 : ℝ) - 2) := by
  unfold paperPowerPowerD
  intro h
  have h1 : ((1 + ((4 : ℝ) - 1) * (7 + 4 - 3)) / (7 - 2)) *
      √(((7 - 1) * (4 - 3)) / ((7 - 3) * (4 - 1))) = 5 * √(1 / 2) := by
    norm_num
  rw [h1] at h
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample to Appendix E Lemma 30 (`appendix.tex`, line 792) at $\kappa = 0, \nu = 0
\notin \{1, 2\}$: the $O(m^{-\kappa - 2} + m^{-\nu - 2})$ remainder fails because
$I(m, 0, 0) = m - 2$ while the four-term expansion equals $-2$. -/
theorem erratum4c_lemma30_counterexample :
    ¬ ((fun m : ℝ ↦ paretoConvIntegral 1 m 0 0 -
        (m ^ (-(0 : ℝ)) / ((0 : ℝ) - 1) + 0 * m ^ (-(0 : ℝ) - 1) / ((0 : ℝ) - 2) +
          (1 : ℝ) ^ (1 - (0 : ℝ)) * m ^ (-(0 : ℝ)) / ((0 : ℝ) - 1) +
          0 * (1 : ℝ) ^ (2 - (0 : ℝ)) * m ^ (-(0 : ℝ) - 1) / ((0 : ℝ) - 2)))
      =O[atTop] (fun m : ℝ ↦ m ^ (-(0 : ℝ) - 2) + m ^ (-(0 : ℝ) - 2))) :=
  paretoConvIntegral_zero_zero_not_isBigO

private lemma powerPowerScaleRatio_mul_calibrated {β γ : ℝ} (hβ : 3 < β) (hγ : 3 < γ) :
    powerPowerScaleRatio β γ * powerPowerCalibratedScaleRatio β γ = 1 := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hγ₁ : 0 < γ - 1 := by linarith
  have hγ₂ : 0 < γ - 2 := by linarith
  have hγ₃ : 0 < γ - 3 := by linarith
  rw [powerPowerScaleRatio_def, powerPowerCalibratedScaleRatio_def]
  have hrad :
      √(((β - 1) * (γ - 3)) / ((γ - 1) * (β - 3))) *
        √(((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3))) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (((β - 1) * (γ - 3)) / ((γ - 1) * (β - 3))) *
        (((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3))) = 1 by
        field_simp [hβ₁.ne', hβ₃.ne', hγ₁.ne', hγ₃.ne'], Real.sqrt_one]
  calc
    (((γ - 2) / (β - 2)) * √(((β - 1) * (γ - 3)) / ((γ - 1) * (β - 3)))) *
        (((β - 2) / (γ - 2)) * √(((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3))))
        = (((γ - 2) / (β - 2)) * ((β - 2) / (γ - 2))) *
            (√(((β - 1) * (γ - 3)) / ((γ - 1) * (β - 3))) *
              √(((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3)))) := by ring
    _ = 1 := by
          rw [hrad, mul_one]
          field_simp [hβ₂.ne', hγ₂.ne']

/-- Counterexample for the inverted scale formula in `results.tex` line 119 at $\beta = 4$,
$\gamma = 7$, $\varepsilon = 1$: using `powerPowerScaleRatio 4 7` yields
$\mathrm{noiseToSignalSq} = (25/4)^2 \neq 1^2$, whereas `powerPowerCalibratedScaleRatio 4 7` yields
$\mathrm{noiseToSignalSq} = 1^2$. -/
theorem erratum4d_powerPower_scaleRatio_ne :
    let P_paper := canonicalPowerPowerMeasure (powerPowerScaleRatio 4 7 * 1) 4 7
    let P_cal := canonicalPowerPowerMeasure (powerPowerCalibratedScaleRatio 4 7 * 1) 4 7
    noiseToSignalSq canonicalGoal canonicalNoise P_paper ≠ (1 : ℝ) ^ 2 ∧
      noiseToSignalSq canonicalGoal canonicalNoise P_cal = (1 : ℝ) ^ 2 := by
  intro P_paper P_cal
  have hηP : 0 < powerPowerScaleRatio 4 7 * 1 :=
    mul_pos (powerPowerScaleRatio_pos (by norm_num) (by norm_num)) one_pos
  have hηC : 0 < powerPowerCalibratedScaleRatio 4 7 * 1 :=
    mul_pos (powerPowerCalibratedScaleRatio_pos (by norm_num) (by norm_num)) one_pos
  have : IsProbabilityMeasure (paretoMeasure (1 : ℝ) ((7 : ℝ) - 1)) :=
    isProbabilityMeasure_paretoMeasure one_pos (by norm_num)
  have : IsProbabilityMeasure (paretoMeasure (powerPowerScaleRatio 4 7 * 1) ((4 : ℝ) - 1)) :=
    isProbabilityMeasure_paretoMeasure hηP (by norm_num)
  have : IsProbabilityMeasure
      (paretoMeasure (powerPowerCalibratedScaleRatio 4 7 * 1) ((4 : ℝ) - 1)) :=
    isProbabilityMeasure_paretoMeasure hηC (by norm_num)
  have hP := powerPower_noiseToSignalSq_of_paper_ratio (G := canonicalGoal) (ξ := canonicalNoise)
    (P := P_paper) one_pos (by norm_num : (3 : ℝ) < 4) (by norm_num : (3 : ℝ) < 7) rfl
    (hasLaw_canonicalGoal _ _) (hasLaw_canonicalNoise _ _)
  have hC := powerPower_noiseToSignalSq_eq_sq (G := canonicalGoal) (ξ := canonicalNoise)
    (P := P_cal) one_pos (by norm_num : (3 : ℝ) < 4) (by norm_num : (3 : ℝ) < 7) rfl
    (hasLaw_canonicalGoal _ _) (hasLaw_canonicalNoise _ _)
  refine ⟨?_, hC⟩
  rw [hP]
  norm_num

/-- Variance-calibrated intermediate-regime prefactor for Theorem 5 ($0 < \gamma - \beta < 2$):
$C_{\mathrm{cal}}(\beta, \gamma) = C(\beta, \gamma) R_{\mathrm{cal}}(\beta, \gamma)^{-(\gamma -
1)/2}$. -/
def powerPowerConstCCalibrated (β γ : ℝ) : ℝ :=
  powerPowerConstC β γ * powerPowerCalibratedScaleRatio β γ ^ (-((γ - 1) / 2))

/-- **Variance-calibrated Theorem 5, Intermediate Regime ($0 < \gamma - \beta < 2$)**: when
$\eta = \mathrm{powerPowerCalibratedScaleRatio}\,\beta\,\gamma \cdot \varepsilon$ so that
$\mathrm{noiseToSignalSq}(G, \xi, P) = \varepsilon^2$,
$$\frac{\rho_\alpha}{\varepsilon^{-(\gamma - 1)/2} \alpha^{(\gamma - \beta)/(2(\beta - 1))}}
\longrightarrow -C_{\mathrm{cal}}(\beta, \gamma) \qquad (\alpha \to 0^+).$$ -/
theorem theorem_power_power_mid_calibrated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G ξ M : Ω → ℝ} {η ε β γ : ℝ} (hε : 0 < ε) (hβ : 3 < β) (hβγ : β < γ)
    (hγβ : γ < β + 2) (hη : η = powerPowerCalibratedScaleRatio β γ * ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦
        condCorrAbove G M P (m α) /
          (ε ^ (-((γ - 1) / 2)) * α ^ ((γ - β) / (2 * (β - 1)))))
      (𝓝[>] 0) (𝓝 (-powerPowerConstCCalibrated β γ)) ∧
      (γ - β ≠ 1 →
        Tendsto (fun α : ℝ ↦
            condCorrAbove G M P (m α) /
              (-powerPowerConstCCalibrated β γ * ε ^ (-((γ - 1) / 2)) *
                α ^ ((γ - β) / (2 * (β - 1)))))
          (𝓝[>] 0) (𝓝 1)) := by
  have hγ : 3 < γ := hβ.trans hβγ
  have hRp : 0 < powerPowerScaleRatio β γ := powerPowerScaleRatio_pos hβ hγ
  have hRc : 0 < powerPowerCalibratedScaleRatio β γ :=
    powerPowerCalibratedScaleRatio_pos hβ hγ
  let r : ℝ := powerPowerCalibratedScaleRatio β γ / powerPowerScaleRatio β γ
  have hr_pos : 0 < r := div_pos hRc hRp
  let ε' : ℝ := r * ε
  have hε' : 0 < ε' := mul_pos hr_pos hε
  have hη' : η = powerPowerScaleRatio β γ * ε' := by
    dsimp only [ε', r]
    rw [hη]
    field_simp [hRp.ne']
  obtain ⟨hmid, hne1⟩ := theorem_power_power_mid hε' hβ hβγ hγβ hη' hIndep hG hξ hM hm
  have hconst_mul :
      (-powerPowerConstCRepaired β γ) * r ^ (-((γ - 1) / 2)) =
        -powerPowerConstCCalibrated β γ := by
    rw [powerPowerConstCRepaired_def, powerPowerConstCCalibrated]
    have hpow : powerPowerScaleRatio β γ ^ (-((γ - 1) / 2)) * r ^ (-((γ - 1) / 2)) =
        powerPowerCalibratedScaleRatio β γ ^ (-((γ - 1) / 2)) := by
      rw [← Real.mul_rpow hRp.le hr_pos.le]
      dsimp only [r]
      rw [mul_div_cancel₀ _ hRp.ne']
    calc
      -(powerPowerConstC β γ * powerPowerScaleRatio β γ ^ (-((γ - 1) / 2))) *
          r ^ (-((γ - 1) / 2))
          = -(powerPowerConstC β γ *
              (powerPowerScaleRatio β γ ^ (-((γ - 1) / 2)) * r ^ (-((γ - 1) / 2)))) := by ring
      _ = -(powerPowerConstC β γ * powerPowerCalibratedScaleRatio β γ ^ (-((γ - 1) / 2))) := by
            rw [hpow]
  have hpart1 :
      Tendsto (fun α : ℝ ↦
          condCorrAbove G M P (m α) /
            (ε ^ (-((γ - 1) / 2)) * α ^ ((γ - β) / (2 * (β - 1)))))
        (𝓝[>] 0) (𝓝 (-powerPowerConstCCalibrated β γ)) := by
    have hmul := hmid.mul_const (r ^ (-((γ - 1) / 2)))
    rw [hconst_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hε'_eq : ε' ^ (-((γ - 1) / 2)) = r ^ (-((γ - 1) / 2)) * ε ^ (-((γ - 1) / 2)) := by
      dsimp only [ε']
      exact Real.mul_rpow hr_pos.le hε.le
    have hr_ne : r ^ (-((γ - 1) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    have hε_ne : ε ^ (-((γ - 1) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have hα_ne : α ^ ((γ - β) / (2 * (β - 1))) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    rw [hε'_eq]
    field_simp [hr_ne, hε_ne, hα_ne]
  refine ⟨hpart1, fun hne ↦ (hne1 hne).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hε'_eq : ε' ^ (-((γ - 1) / 2)) = r ^ (-((γ - 1) / 2)) * ε ^ (-((γ - 1) / 2)) := by
    dsimp only [ε']
    exact Real.mul_rpow hr_pos.le hε.le
  have hc_eq : -powerPowerConstCRepaired β γ * ε' ^ (-((γ - 1) / 2)) =
      -powerPowerConstCCalibrated β γ * ε ^ (-((γ - 1) / 2)) := by
    rw [hε'_eq, ← mul_assoc, hconst_mul]
  rw [hc_eq]

/-- **Variance-calibrated Theorem 5, Heavy-Discrepancy Regime ($\gamma - \beta > 2$)**: when
$\eta = \mathrm{powerPowerCalibratedScaleRatio}\,\beta\,\gamma \cdot \varepsilon$ so that
$\mathrm{noiseToSignalSq}(G, \xi, P) = \varepsilon^2$, all $\gamma$-dependence cancels and
$$\frac{\rho_\alpha}{-\frac{1}{\beta - 2}\frac{\alpha^{1/(\beta - 1)}}{\varepsilon}}
\longrightarrow 1 \qquad (\alpha \to 0^+).$$ -/
theorem theorem_power_power_gt_calibrated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G ξ M : Ω → ℝ} {η ε β γ : ℝ} (hε : 0 < ε) (hβ : 3 < β) (hβγ : β + 2 < γ)
    (hη : η = powerPowerCalibratedScaleRatio β γ * ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦
        condCorrAbove G M P (m α) /
          (-(1 / (β - 2)) * α ^ (1 / (β - 1)) / ε))
      (𝓝[>] 0) (𝓝 1) := by
  have hγ : 3 < γ := by linarith
  have hRp : 0 < powerPowerScaleRatio β γ := powerPowerScaleRatio_pos hβ hγ
  have hRc : 0 < powerPowerCalibratedScaleRatio β γ :=
    powerPowerCalibratedScaleRatio_pos hβ hγ
  let r : ℝ := powerPowerCalibratedScaleRatio β γ / powerPowerScaleRatio β γ
  have hr_pos : 0 < r := div_pos hRc hRp
  let ε' : ℝ := r * ε
  have hε' : 0 < ε' := mul_pos hr_pos hε
  have hη' : η = powerPowerScaleRatio β γ * ε' := by
    dsimp only [ε', r]
    rw [hη]
    field_simp [hRp.ne']
  have hmul_eq := powerPowerScaleRatio_mul_calibrated hβ hγ
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hγ₁ : 0 < γ - 1 := by linarith
  have hγ₂ : 0 < γ - 2 := by linarith
  have hγ₃ : 0 < γ - 3 := by linarith
  have hr_sq : r = powerPowerCalibratedScaleRatio β γ ^ 2 := by
    dsimp only [r]
    apply mul_right_cancel₀ hRp.ne'
    calc
      (powerPowerCalibratedScaleRatio β γ / powerPowerScaleRatio β γ) *
          powerPowerScaleRatio β γ
          = powerPowerCalibratedScaleRatio β γ := div_mul_cancel₀ _ hRp.ne'
      _ = powerPowerCalibratedScaleRatio β γ *
            (powerPowerScaleRatio β γ * powerPowerCalibratedScaleRatio β γ) := by
            rw [hmul_eq, mul_one]
      _ = powerPowerCalibratedScaleRatio β γ ^ 2 * powerPowerScaleRatio β γ := by ring
  have hRc_sq : powerPowerCalibratedScaleRatio β γ ^ 2 =
      ((β - 2) / (γ - 2)) ^ 2 * (((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3))) := by
    rw [powerPowerCalibratedScaleRatio_def, mul_pow, Real.sq_sqrt (by positivity)]
  have hD_eq : powerPowerConstDRepaired β γ = (1 / (β - 2)) * r := by
    rw [hr_sq, hRc_sq, powerPowerConstDRepaired_def]
    field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne', hγ₁.ne', hγ₂.ne', hγ₃.ne']
  refine (theorem_power_power_gt hε' hβ hβγ hη' hIndep hG hξ hM hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  have hdenom : -powerPowerConstDRepaired β γ * α ^ (1 / (β - 1)) / ε' =
      -(1 / (β - 2)) * α ^ (1 / (β - 1)) / ε := by
    dsimp only [ε']
    rw [hD_eq]
    field_simp [hr_pos.ne', hε.ne', hβ₂.ne']
  rw [hdenom]

end Erratum4

/-! ### 5. Worst-Case Conditional Mixture & Atom Location (`appendix.tex`, lines 1029–1034) -/

section Erratum5

/-- In `appendix.tex` line 1029, writing $p^\xi(x \mid g) = \frac{1}{2} \delta_{x_g} +
p^\xi_2(x \mid g)$ without the $1/2$ weight on the Pareto density produces a measure of total
mass $3/2 \neq 1$, which is not a probability measure. -/
theorem erratum5_unnormalized_mixture_total_mass {η r x₀ : ℝ} (hη : 0 < η) (hr : 0 < r) :
    let μ_raw : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 : ℝ≥0∞) • paretoMeasure η r
    μ_raw.real Set.univ = 3 / 2 ∧ ¬ IsProbabilityMeasure μ_raw := by
  intro μ_raw
  have : IsProbabilityMeasure (paretoMeasure η r) := isProbabilityMeasure_paretoMeasure hη hr
  have hreal : μ_raw.real Set.univ = 3 / 2 := by
    dsimp only [μ_raw]
    rw [measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_one]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    rw [hhalf]
    norm_num
  refine ⟨hreal, fun hprob ↦ ?_⟩
  have h1 : μ_raw.real Set.univ = 1 := probReal_univ
  linarith

/-- Even after assigning weight $1/2$ to both components, the paper's atom location
$x_g^{\mathrm{paper}} = -\frac{2(\beta - 1)\eta}{\beta - 2}$ (`appendix.tex`, line 1033) yields
strictly negative conditional expectation $-\frac{(\beta - 1)\eta}{2(\beta - 2)} \neq 0$, whereas
the repaired atom location $x_g = -\frac{(\beta - 1)\eta}{\beta - 2}$ centers the mean at $0$. -/
theorem erratum5_paper_atom_nonzero_mean {η β : ℝ} (hη : 0 < η) (hβ : 3 < β) :
    let w : unitInterval := ⟨1 / 2, by norm_num⟩
    let xPaper : ℝ := -(2 * (β - 1) * η / (β - 2))
    let xRepaired : ℝ := -((β - 1) * η / (β - 2))
    let μPaper : Measure ℝ := (paretoMeasure η (β - 1)).atomMixture xPaper w
    let μRepaired : Measure ℝ := (paretoMeasure η (β - 1)).atomMixture xRepaired w
    (∫ x, x ∂μPaper = -((β - 1) * η / (2 * (β - 2))) ∧ ∫ x, x ∂μPaper ≠ 0) ∧
      ∫ x, x ∂μRepaired = 0 := by
  intro w xPaper xRepaired μPaper μRepaired
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hr : 1 < β - 1 := by linarith
  have hint : Integrable id (paretoMeasure η (β - 1)) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff hη hβ₁).2 hr
  have hw : (w : ℝ) = 1 / 2 := rfl
  have hsub : β - 1 - 1 = β - 2 := by ring
  have hmean_paper : ∫ x, x ∂μPaper = -((β - 1) * η / (2 * (β - 2))) := by
    dsimp only [μPaper]
    rw [Measure.integral_id_atomMixture _ _ _ hint,
      TauCeti.Probability.integral_id_paretoMeasure hη hr, hw, hsub]
    dsimp only [xPaper]
    field_simp [hβ₂.ne']
    ring
  have hmean_ne : ∫ x, x ∂μPaper ≠ 0 := by
    rw [hmean_paper]
    have hpos : 0 < (β - 1) * η / (2 * (β - 2)) := by positivity
    linarith
  have hmean_rep : ∫ x, x ∂μRepaired = 0 := by
    dsimp only [μRepaired]
    rw [Measure.integral_id_atomMixture _ _ _ hint,
      TauCeti.Probability.integral_id_paretoMeasure hη hr, hw, hsub]
    dsimp only [xRepaired]
    field_simp [hβ₂.ne']
    ring
  exact ⟨⟨hmean_paper, hmean_ne⟩, hmean_rep⟩

end Erratum5

end Papers.arxiv_2410_09638
