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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2410_09638.Model
public import Papers.arxiv_2410_09638.ParetoIntegrals
public import Papers.arxiv_2410_09638.PowerPowerMoments
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power-Law Goal and Power-Law Discrepancy in Goodhart's Law

This module formalizes Section 3.4 (`results.tex`, lines 115–144, `\label{th:power_power}`) and
Appendix E (`appendix.tex`, lines 756–981, `\label{app:power}`, Lemmas 31–32 and proof of
Theorem 5) of El-Mahdi El-Mhamdi and Lê-Nguyên Hoang, *"On Goodhart's law, with an application to
value alignment"* (`arXiv:2410.09638v1`), re-exporting calibration, convolution asymptotics,
exact tail moments, and threshold scaling from `Papers.«arxiv-2410.09638».PowerPowerMoments`,
under standard Lean axioms.

We analyze $M = G + \xi$ where $G \sim \mathrm{Pareto}(1, \gamma - 1)$ ($\gamma > 3$) and
independent $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$ ($\beta > 3$, $\eta > 0$).

## Main declarations

* `Papers.«arxiv-2410.09638».powerPowerScaleRatio`,
  `Papers.«arxiv-2410.09638».powerPower_variance_goal`,
  `Papers.«arxiv-2410.09638».powerPower_variance_noise`,
  `Papers.«arxiv-2410.09638».powerPower_noiseToSignalSq_eq`,
  `Papers.«arxiv-2410.09638».powerPower_noiseToSignalSq_eq_iff`,
  `Papers.«arxiv-2410.09638».powerPower_noiseToSignalSq_eq_sq`: variance and noise-to-signal
  calibration $\eta = R(\beta, \gamma)\varepsilon$.
* `Papers.«arxiv-2410.09638».tendsto_rpow_mul_paretoConvIntegral_left`,
  `Papers.«arxiv-2410.09638».tendsto_rpow_mul_paretoConvIntegral_right`,
  `Papers.«arxiv-2410.09638».exists_bound_paretoConvIntegral_right`,
  `Papers.«arxiv-2410.09638».paretoConvIntegral_left_asymptotic`: DCT and Taylor convolution
  asymptotics valid for all $\beta, \gamma > 3$ without integer-exponent exclusions.
* `Papers.«arxiv-2410.09638».powerPower_tail_rpow_moment`,
  `Papers.«arxiv-2410.09638».powerPower_tail_prob`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_powerPower`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_powerPower`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_sq_powerPower`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_sq_powerPower`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_mul_noise_powerPower`: exact tail probability and
  conditioned raw/cross moments for $m \ge 1 + \eta$.
* `Papers.«arxiv-2410.09638».powerPower_moment_asymptotic`: general asymptotic equivalence for
  $\mathbb{E}_\alpha[G^c \xi^b]$ as $m \to +\infty$.
* `Papers.«arxiv-2410.09638».exists_powerPower_threshold`,
  `Papers.«arxiv-2410.09638».tendsto_powerPower_threshold`: existence, divergence, and leading
  power-law scaling of top-$\alpha$ thresholds $m_\alpha$ as $\alpha \to 0^+$.
* `Papers.«arxiv-2410.09638».powerPowerConstC`,
  `Papers.«arxiv-2410.09638».powerPowerConstCRepaired`,
  `Papers.«arxiv-2410.09638».powerPowerConstD`,
  `Papers.«arxiv-2410.09638».powerPowerConstDRepaired`,
  `Papers.«arxiv-2410.09638».theorem_power_power_lt`,
  `Papers.«arxiv-2410.09638».theorem_power_power_mid`,
  `Papers.«arxiv-2410.09638».theorem_power_power_mid_of_ne_one`,
  `Papers.«arxiv-2410.09638».theorem_power_power_gt`: repaired small-$\alpha$ correlation
  asymptotics across $\gamma < \beta$, $0 < \gamma - \beta < 2$, and $\gamma - \beta > 2$.
* `Papers.«arxiv-2410.09638».canonicalPowerPowerMeasure`,
  `Papers.«arxiv-2410.09638».canonicalPowerPowerThreshold`,
  `Papers.«arxiv-2410.09638».theorem_power_power_canonical_lt`,
  `Papers.«arxiv-2410.09638».theorem_power_power_canonical_mid`,
  `Papers.«arxiv-2410.09638».theorem_power_power_canonical_gt`: canonical product-measure
  instantiations witnessing joint non-vacuity.

## Source correspondence

* Section 3.4 (`results.tex`, lines 115–144, `\label{th:power_power}`): calibration and
  `theorem_power_power_lt`, `theorem_power_power_mid`, `theorem_power_power_gt`.
* Appendix E (`appendix.tex`, lines 756–981, `\label{app:power}`): Lemma 31
  (`powerPower_tail_rpow_moment`), Lemma 32 (`powerPower_moment_asymptotic`), and proof of
  Theorem 5 (`tendsto_powerPower_threshold` and `theorem_power_power_*`).

## Formalization notes

* **Sign of $C$ in $0 < \gamma - \beta < 2$ (`results.tex`, lines 128, 136; `appendix.tex`,
  lines 954, 970, 977, 980, `arXiv:2410.09638v1`)**: $C(\beta, \gamma) =
  \frac{(\gamma - 1)(\gamma - \beta - 1)}{(\gamma - 2)(\gamma - 3)}
  \sqrt{\frac{(\gamma - 3)(\beta - 3)}{(\gamma - 1)(\beta - 1)}}$ has the sign of
  $\gamma - \beta - 1$: negative (so $\rho_\alpha > 0$) for $\gamma - \beta \in (0, 1)$, zero
  at $\gamma - \beta = 1$, and positive (so $\rho_\alpha < 0$) only for $\gamma - \beta \in (1, 2)$
  (`powerPowerConstC_neg_of_lt_one`, `powerPowerConstC_eq_zero_of_eq_one`,
  `powerPowerConstC_pos_of_gt_one`).
* **Scale-ratio prefactors in $C$ and $D$ (`results.tex`, lines 128–129, 136–137; `appendix.tex`,
  line 980, `arXiv:2410.09638v1`)**: substituting $m_\alpha \sim \eta \alpha^{-1/(\beta - 1)}$
  and $\eta = R(\beta, \gamma)\varepsilon$ introduces $R(\beta, \gamma)^{-(\gamma - 1)/2}$ in $C$
  and $R(\beta, \gamma)^{-1}$ in $D$.
* **Constant term of $\mathbb{E}_\alpha[G\xi]$ and prefactor $D$ in $\gamma - \beta > 2$
  (`results.tex`, lines 129, 137; `appendix.tex`, lines 908, 945, 955, 978,
  `arXiv:2410.09638v1`)**: $\mathbb{E}_\alpha[G\xi]$ has constant term
  $\frac{(\gamma - 1)(\beta - 1)((\beta - 1) - (\gamma - 2)^2)}{(\gamma - 2)^2(\gamma - 3)
  (\beta - 2)}$ (not line 908) and $\mathrm{Cov}_\alpha(G, \xi) \to
  -\frac{(\gamma - 1)(\beta - 1)}{(\gamma - 2)^2(\gamma - 3)(\beta - 2)} \neq 0$ (not line 945),
  giving $\mathrm{Cov}_\alpha(G, M) \to -\frac{\gamma - 1}{(\gamma - 2)^2(\gamma - 3)
  (\beta - 2)}$ and $D_{\mathrm{rep}} = \frac{(\beta - 2)(\gamma - 1)(\beta - 3)}
  {(\gamma - 2)^2(\gamma - 3)(\beta - 1)}$ (`powerPowerConstD_four_seven_ne_repaired`).
* **Minor typographical slips (`results.tex`, line 119; `appendix.tex`, line 911,
  `arXiv:2410.09638v1`)**: line 119 writes $\mathbb{E}[G]$ for $\mathbb{E}[G^2] =
  \frac{\gamma - 1}{\gamma - 3}$, and line 911 writes exponent $3 - (\gamma - \beta)$ for
  $1 - (\gamma - \beta)$ in the $o(m^{-1})$ term of $\mathbb{E}_\alpha[G]$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2410_09638


private lemma rpow_isLittleO_of_lt_left {a b : ℝ} (hab : a < b) :
    (fun m : ℝ ↦ m ^ a) =o[atTop] (fun m : ℝ ↦ m ^ b) := by
  rw [isLittleO_iff_tendsto' ?_]
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [neg_sub, ← Real.rpow_sub hm]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm hz
    exact absurd hz (Real.rpow_pos_of_pos hm _).ne'

/-! ### 5. Conditioned Correlation Asymptotics Across Tail-Index Regimes (Theorem 5) -/

section TheoremFive

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G ξ : Ω → ℝ} {η β γ : ℝ}

/-- The intermediate-regime prefactor
$C(\beta, \gamma) = (\beta - 2) \left(\frac{\gamma - 1}{\gamma - 2}\frac{\beta - 1}{\beta - 2} -
\frac{\gamma - 1}{\gamma - 3}\right)\sqrt{\frac{(\gamma - 3)(\beta - 3)}{(\gamma - 1)
(\beta - 1)}}$. -/
def powerPowerConstC (β γ : ℝ) : ℝ :=
  (β - 2) * (((γ - 1) / (γ - 2)) * ((β - 1) / (β - 2)) - (γ - 1) / (γ - 3)) *
    √(((γ - 3) * (β - 3)) / ((γ - 1) * (β - 1)))

/-- Definitional unfolding of `powerPowerConstC`. -/
theorem powerPowerConstC_def (β γ : ℝ) :
    powerPowerConstC β γ =
      (β - 2) * (((γ - 1) / (γ - 2)) * ((β - 1) / (β - 2)) - (γ - 1) / (γ - 3)) *
        √(((γ - 3) * (β - 3)) / ((γ - 1) * (β - 1))) := rfl

/-- Repaired intermediate-regime prefactor incorporating the variance calibration scale ratio
$R(\beta, \gamma) = \mathrm{powerPowerScaleRatio}\,\beta\,\gamma$:
$C_{\mathrm{rep}}(\beta, \gamma) = C(\beta, \gamma) R(\beta, \gamma)^{-(\gamma - 1)/2}$. -/
def powerPowerConstCRepaired (β γ : ℝ) : ℝ :=
  powerPowerConstC β γ * powerPowerScaleRatio β γ ^ (-((γ - 1) / 2))

/-- Definitional unfolding of `powerPowerConstCRepaired`. -/
theorem powerPowerConstCRepaired_def (β γ : ℝ) :
    powerPowerConstCRepaired β γ =
      powerPowerConstC β γ * powerPowerScaleRatio β γ ^ (-((γ - 1) / 2)) := rfl

/-- The heavy-discrepancy prefactor
$D(\beta, \gamma) = \frac{1 + (\beta - 1)(\gamma + \beta - 3)}{\gamma - 2}
\sqrt{\frac{(\gamma - 1)(\beta - 3)}{(\gamma - 3)(\beta - 1)}}$. -/
def powerPowerConstD (β γ : ℝ) : ℝ :=
  ((1 + (β - 1) * (γ + β - 3)) / (γ - 2)) *
    √(((γ - 1) * (β - 3)) / ((γ - 3) * (β - 1)))

/-- Definitional unfolding of `powerPowerConstD`. -/
theorem powerPowerConstD_def (β γ : ℝ) :
    powerPowerConstD β γ =
      ((1 + (β - 1) * (γ + β - 3)) / (γ - 2)) *
        √(((γ - 1) * (β - 3)) / ((γ - 3) * (β - 1))) := rfl

/-- Repaired heavy-discrepancy prefactor for $\gamma - \beta > 2$:
$D_{\mathrm{rep}}(\beta, \gamma) = \frac{(\beta - 2)(\gamma - 1)(\beta - 3)}{(\gamma - 2)^2
(\gamma - 3)(\beta - 1)}$. -/
def powerPowerConstDRepaired (β γ : ℝ) : ℝ :=
  ((β - 2) * (γ - 1) * (β - 3)) / ((γ - 2) ^ 2 * (γ - 3) * (β - 1))

/-- Definitional unfolding of `powerPowerConstDRepaired`. -/
theorem powerPowerConstDRepaired_def (β γ : ℝ) :
    powerPowerConstDRepaired β γ =
      ((β - 2) * (γ - 1) * (β - 3)) / ((γ - 2) ^ 2 * (γ - 3) * (β - 1)) := rfl

private lemma powerPowerConstC_factor (hβ : 3 < β) (hγ : 3 < γ) :
    powerPowerConstC β γ =
      ((γ - 1) * (γ - β - 1) / ((γ - 2) * (γ - 3))) *
        √(((γ - 3) * (β - 3)) / ((γ - 1) * (β - 1))) := by
  rw [powerPowerConstC_def]; congr 1
  field_simp [show β - 2 ≠ 0 by linarith, show γ - 2 ≠ 0 by linarith, show γ - 3 ≠ 0 by linarith]
  ring

/-- When $3 < \beta < \gamma < \beta + 1$, `powerPowerConstC β γ` is strictly negative. -/
theorem powerPowerConstC_neg_of_lt_one {β γ : ℝ} (hβ : 3 < β) (h1 : β < γ) (h2 : γ < β + 1) :
    powerPowerConstC β γ < 0 := by
  rw [powerPowerConstC_factor hβ (by linarith)]
  have hγ₁ : 0 < γ - 1 := by linarith
  have hγ₂ : 0 < γ - 2 := by linarith
  have hγ₃ : 0 < γ - 3 := by linarith
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hγ₁ (by linarith)) (mul_pos hγ₂ hγ₃)) (by positivity)

/-- At $\gamma = \beta + 1$ ($\beta > 3$), `powerPowerConstC β γ` vanishes. -/
theorem powerPowerConstC_eq_zero_of_eq_one {β γ : ℝ} (hβ : 3 < β) (h : γ = β + 1) :
    powerPowerConstC β γ = 0 := by
  rw [powerPowerConstC_factor hβ (by linarith), h]; simp

/-- When $3 < \beta$ and $\beta + 1 < \gamma$, `powerPowerConstC β γ` is strictly positive. -/
theorem powerPowerConstC_pos_of_gt_one {β γ : ℝ} (hβ : 3 < β) (h1 : β + 1 < γ) :
    0 < powerPowerConstC β γ := by
  rw [powerPowerConstC_factor hβ (by linarith)]
  have hγ₁ : 0 < γ - 1 := by linarith
  have hγ₂ : 0 < γ - 2 := by linarith
  have hγ₃ : 0 < γ - 3 := by linarith
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hsub : 0 < γ - β - 1 := by linarith
  positivity

/-- Concrete witness at $\beta = 4, \gamma = 7$ showing that `powerPowerConstD 4 7` differs from
the repaired constant `powerPowerConstDRepaired 4 7`. -/
theorem powerPowerConstD_four_seven_ne_repaired :
    powerPowerConstD 4 7 ≠ powerPowerConstDRepaired 4 7 := by
  intro heq
  rw [powerPowerConstD_def, powerPowerConstDRepaired_def] at heq
  have h1 : ((1 + ((4 : ℝ) - 1) * (7 + 4 - 3)) / (7 - 2)) *
      √(((7 - 1) * (4 - 3)) / ((7 - 3) * (4 - 1))) = 5 * √(1 / 2) := by norm_num
  have h2 : (((4 : ℝ) - 2) * (7 - 1) * (4 - 3)) / ((7 - 2) ^ 2 * (7 - 3) * (4 - 1)) = 1 / 25 := by
    norm_num
  rw [h1, h2] at heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

private lemma condExpAbove_rpow_prod_eq_of_ge {m b c : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hm : 1 + η ≤ m) (hb : b < β - 1) (hc : c < γ - 1)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω ^ c * ξ ω ^ b) (fun ω ↦ G ω + ξ ω) P m =
      ((γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1) *
          paretoConvIntegral η m (β - 1 - b) (γ - c) +
        ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) *
          η ^ b * (m - η) ^ (1 + c - γ)) / P.real {ω | m ≤ G ω + ξ ω} := by
  rw [condExpAbove_eq_div, powerPower_tail_rpow_moment hη hβ hγ hm hb hc hG hξ hIndep]

private lemma tendsto_tail_prob_pos_eventually (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    ∀ᶠ m : ℝ in atTop, 0 < P.real {ω | m ≤ G ω + ξ ω} := by
  filter_upwards [eventually_ge_atTop (1 + η)] with m hm
  rw [powerPower_tail_prob hη hβ hγ hm hG hξ hIndep]
  have hint_nonneg : 0 ≤ paretoConvIntegral η m (β - 1) γ := by
    rw [paretoConvIntegral_def]
    refine intervalIntegral.integral_nonneg (by linarith) fun g hg ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hg.2]) _)
        (Real.rpow_nonneg (by linarith [hg.1]) _)
  have h1 : 0 ≤ (γ - 1) * η ^ (β - 1) * paretoConvIntegral η m (β - 1) γ := by
    have : 0 ≤ γ - 1 := by linarith
    positivity
  have h2 : 0 < (m - η) ^ (1 - γ) := Real.rpow_pos_of_pos (by linarith) (1 - γ)
  linarith

private lemma measure_topQuantile_ne_zero {m : ℝ} (h : 0 < P.real {ω | m ≤ G ω + ξ ω}) :
    P {ω | m ≤ G ω + ξ ω} ≠ 0 := by
  intro h0; simp [Measure.real, h0] at h

private lemma tendsto_rpow_mul_sub_rpow_one (η a b : ℝ) (hab : a + b = 0) :
    Tendsto (fun m : ℝ ↦ m ^ a * (m - η) ^ b) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℝ ↦ 1 - η / m) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h0
  have hdiv : Tendsto (fun m : ℝ ↦ (1 - η / m) ^ b) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 b (Or.inl one_ne_zero)).tendsto.comp h0
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (2 * η))] with m hm
  have hm0 : 0 < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hsub0 : 0 < 1 - η / m := by
    have : η / m < 1 / 2 := by
      rw [div_lt_div_iff₀ hm0 zero_lt_two]; linarith [lt_of_le_of_lt (le_max_right _ _) hm]
    linarith
  have hmη : m - η = m * (1 - η / m) := by field_simp [hm0.ne']
  rw [hmη, Real.mul_rpow hm0.le hsub0.le, ← mul_assoc, ← Real.rpow_add hm0,
    hab, Real.rpow_zero, one_mul]

private lemma tendsto_rpow_mul_sub_rpow_zero (η a b : ℝ) (hab : a + b < 0) :
    Tendsto (fun m : ℝ ↦ m ^ a * (m - η) ^ b) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℝ ↦ m ^ (a + b)) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (neg_pos.mpr hab)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _; congr 1; ring
  have hmul := h0.mul (tendsto_rpow_mul_sub_rpow_one η (-b) b (neg_add_cancel b))
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
  rw [← mul_assoc, ← Real.rpow_add hm0]; congr 2; ring

private lemma tendsto_rpow_mul_tail_moment {b c q p L : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hb : b < β - 1) (hc : c < γ - 1)
    (hp₁ : p + q ≤ β - 1 - b) (hp₂ : p + q < γ - c) (hp₃ : p + q ≤ γ - 1 - c)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P)
    (hT : Tendsto (fun m : ℝ ↦ m ^ q * P.real {ω | m ≤ G ω + ξ ω}) atTop (𝓝 L)) (hL : L ≠ 0) :
    Tendsto (fun m : ℝ ↦
      m ^ p * condExpAbove (fun ω ↦ G ω ^ c * ξ ω ^ b) (fun ω ↦ G ω + ξ ω) P m) atTop
      (𝓝 (((if p + q = β - 1 - b then
          ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1) else 0) +
        (if p + q = γ - 1 - c then
          ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) * η ^ b else 0)) / L)) := by
  let K : ℝ := ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b))
  have hconv : Tendsto (fun m : ℝ ↦ m ^ (p + q) * paretoConvIntegral η m (β - 1 - b) (γ - c))
      atTop (𝓝 (if p + q = β - 1 - b then 1 / (γ - c - 1) else 0)) := by
    rcases eq_or_lt_of_le hp₁ with heq | hlt
    · rw [ite_eq_left heq, heq]
      exact tendsto_rpow_mul_paretoConvIntegral_of_lt hη (sub_pos.mpr hb) (by linarith)
        (by linarith [heq ▸ hp₂])
    · rw [ite_eq_right hlt.ne]
      exact tendsto_rpow_mul_paretoConvIntegral_zero hη (sub_pos.mpr hb) (by linarith) hlt hp₂
  have ht2 : Tendsto (fun m : ℝ ↦ m ^ (p + q) * (m - η) ^ (1 + c - γ)) atTop
      (𝓝 (if p + q = γ - 1 - c then 1 else 0)) := by
    rcases eq_or_lt_of_le hp₃ with heq | hlt
    · rw [ite_eq_left heq]
      exact tendsto_rpow_mul_sub_rpow_one η (p + q) (1 + c - γ) (by linarith)
    · rw [ite_eq_right hlt.ne]
      exact tendsto_rpow_mul_sub_rpow_zero η (p + q) (1 + c - γ) (by linarith)
  have hnum := (hconv.const_mul ((γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1))).add
    (ht2.const_mul (K * η ^ b))
  have hlim : (γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1) *
        (if p + q = β - 1 - b then 1 / (γ - c - 1) else 0) +
      K * η ^ b * (if p + q = γ - 1 - c then 1 else 0) =
      (if p + q = β - 1 - b then K * η ^ (β - 1) else 0) +
      (if p + q = γ - 1 - c then K * η ^ b else 0) := by
    have hγc : γ - c - 1 = γ - 1 - c := by ring
    have hγne : γ - 1 - c ≠ 0 := by linarith
    have hβne : β - 1 - b ≠ 0 := by linarith
    dsimp only [K]; split_ifs with h1 h2
    · rw [hγc]; field_simp [hγne, hβne]
    · rw [hγc]; field_simp [hγne, hβne]; ring
    · simp
    · simp
  rw [hlim] at hnum
  refine (hnum.div hT hL).congr' ?_
  filter_upwards [eventually_ge_atTop (max (1 + η) (2 * η)),
    tendsto_tail_prob_pos_eventually hη hβ hγ hG hξ hIndep] with m hm hTpos
  have hmη : 1 + η ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := by linarith
  rw [condExpAbove_rpow_prod_eq_of_ge hη hβ hγ hmη hb hc hG hξ hIndep]
  dsimp only [Pi.div_apply, K]
  have hpq : m ^ (p + q) = m ^ p * m ^ q := Real.rpow_add hm0 p q
  rw [hpq]
  have hmq : m ^ q ≠ 0 := (Real.rpow_pos_of_pos hm0 q).ne'
  field_simp [hmq, hTpos.ne']

private lemma tendsto_rpow_mul_tail_moment_sub_of_gt {b : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hβγ : β < γ) (hb : b < β - 2) (_hγ4 : 4 < γ) (hgap : β + 2 < γ + b)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    Tendsto (fun m : ℝ ↦
      m ^ (1 - b) * (condExpAbove (fun ω ↦ G ω ^ (1 : ℝ) * ξ ω ^ b) (fun ω ↦ G ω + ξ ω) P m -
        ((γ - 1) / (γ - 2)) *
          condExpAbove (fun ω ↦ G ω ^ (0 : ℝ) * ξ ω ^ b) (fun ω ↦ G ω + ξ ω) P m))
      atTop (𝓝 (((γ - 1) * (β - 1)) / ((γ - 2) ^ 2 * (γ - 3)))) := by
  let κ : ℝ := β - 1 - b
  have hκ : 1 < κ := by dsimp only [κ]; linarith
  have hκ_ne : κ ≠ 0 := by linarith
  have hT := tendsto_tail_prob_mul_rpow_gt hη hβ hγ hβγ hG hξ hIndep
  have hη_pow_ne : η ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hη (β - 1)).ne'
  let L_lim : ℝ := κ * ((γ - 1) / ((γ - 2) ^ 2 * (γ - 3)))
  have hLeft_diff : Tendsto (fun m : ℝ ↦
      m ^ (κ + 1) * ((γ - 1) * (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-κ) * g ^ (-(γ - 1))) -
        ((γ - 1) / (γ - 2)) * (γ - 1) * (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-κ) * g ^ (-γ))))
      atTop (𝓝 L_lim) := by
    have hO1 :=
      (paretoConvIntegral_left_asymptotic κ (by linarith : 3 < γ - 1)).const_mul_left (γ - 1)
    have hO0 := (paretoConvIntegral_left_asymptotic κ (by linarith : 3 < γ)).const_mul_left
      (((γ - 1) / (γ - 2)) * (γ - 1))
    have hO_sub := (isBigO_refl (fun m : ℝ ↦ m ^ (κ + 1)) atTop).mul (hO1.sub hO0)
    have hpow_zero : Tendsto (fun m : ℝ ↦ m ^ (κ + 1) * m ^ (-κ - 2)) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      rw [← Real.rpow_add hm, show κ + 1 + (-κ - 2) = -1 by ring, Real.rpow_neg_one]
    have h0 : Tendsto (fun m : ℝ ↦
        m ^ (κ + 1) * ((γ - 1) * (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-κ) * g ^ (-(γ - 1))) -
          ((γ - 1) / (γ - 2)) * (γ - 1) *
            (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-κ) * g ^ (-γ))) - L_lim) atTop (𝓝 0) := by
      refine (hO_sub.trans_tendsto hpow_zero).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      have halg :
          (γ - 1) * (m ^ (-κ) / (γ - 1 - 1) + κ * m ^ (-κ - 1) / (γ - 1 - 2)) -
            ((γ - 1) / (γ - 2)) * (γ - 1) * (m ^ (-κ) / (γ - 1) + κ * m ^ (-κ - 1) / (γ - 2)) =
          L_lim * m ^ (-κ - 1) := by
        dsimp only [L_lim]; rw [show γ - 1 - 1 = γ - 2 by ring, show γ - 1 - 2 = γ - 3 by ring]
        field_simp [show γ - 1 ≠ 0 by linarith, show γ - 2 ≠ 0 by linarith,
          show γ - 3 ≠ 0 by linarith]; ring
      have hpow : m ^ (κ + 1) * m ^ (-κ - 1) = 1 := by
        rw [← Real.rpow_add hm, show κ + 1 + (-κ - 1) = 0 by ring, Real.rpow_zero]
      have hmul_lim : L_lim = m ^ (κ + 1) * (L_lim * m ^ (-κ - 1)) := by
        rw [mul_left_comm, hpow, mul_one]
      rw [hmul_lim, ← mul_sub]; congr 1; linear_combination -halg
    simpa using h0.add_const L_lim
  have hR1 : Tendsto (fun m : ℝ ↦
      m ^ (κ + 1) * ∫ g in (m / 2)..(m - η), (m - g) ^ (-κ) * g ^ (-(γ - 1))) atTop (𝓝 0) := by
    have hmul := (tendsto_rpow_neg_atTop (by dsimp only [κ]; linarith : 0 < γ - 2 - κ)).mul
      (tendsto_rpow_mul_paretoConvIntegral_right (η := η) (κ := κ) (ν := γ - 1) hη hκ)
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [← mul_assoc, ← Real.rpow_add hm]; congr 2; ring
  have hR0 : Tendsto (fun m : ℝ ↦
      m ^ (κ + 1) * ∫ g in (m / 2)..(m - η), (m - g) ^ (-κ) * g ^ (-γ)) atTop (𝓝 0) := by
    have hmul := (tendsto_rpow_neg_atTop (by dsimp only [κ]; linarith : 0 < γ - 1 - κ)).mul
      (tendsto_rpow_mul_paretoConvIntegral_right (η := η) (κ := κ) (ν := γ) hη hκ)
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [← mul_assoc, ← Real.rpow_add hm]; congr 2; ring
  have hT2 : ∀ c : ℝ, c ≤ 1 →
      Tendsto (fun m : ℝ ↦ m ^ (κ + 1) * (m - η) ^ (1 + c - γ)) atTop (𝓝 0) := fun c hc ↦
    tendsto_rpow_mul_sub_rpow_zero η (κ + 1) (1 + c - γ) (by dsimp only [κ]; linarith)
  let Kb : ℝ := (β - 1) / κ
  have hnum := (((hLeft_diff.add
    ((hR1.const_mul (γ - 1)).sub (hR0.const_mul (((γ - 1) / (γ - 2)) * (γ - 1))))).const_mul
    (Kb * η ^ (β - 1))).add
    (((hT2 1 le_rfl).const_mul (((γ - 1) / (γ - 2)) * Kb * η ^ b)).sub
      ((hT2 0 zero_le_one).const_mul (((γ - 1) / (γ - 2)) * Kb * η ^ b))))
  have hlim_num :
      Kb * η ^ (β - 1) * (L_lim + ((γ - 1) * 0 - (γ - 1) / (γ - 2) * (γ - 1) * 0)) +
        ((γ - 1) / (γ - 2) * Kb * η ^ b * 0 - (γ - 1) / (γ - 2) * Kb * η ^ b * 0) =
      ((γ - 1) * (β - 1) / ((γ - 2) ^ 2 * (γ - 3))) * η ^ (β - 1) := by
    dsimp only [Kb, L_lim]; field_simp [hκ_ne]; ring
  rw [hlim_num] at hnum
  have hquot := hnum.div hT hη_pow_ne
  rw [mul_div_cancel_right₀ _ hη_pow_ne] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 * η)),
    tendsto_tail_prob_pos_eventually hη hβ hγ hG hξ hIndep] with m hm hpos
  have hm₁ : 2 ≤ m := (le_max_left _ _).trans hm
  have hm₂ : 2 * η ≤ m := (le_max_right _ _).trans hm
  have hm0 : 0 < m := by linarith
  have hmη_ge : 1 + η ≤ m := by linarith
  rw [condExpAbove_rpow_prod_eq_of_ge hη hβ hγ hmη_ge (by linarith) (by linarith) hG hξ hIndep,
    condExpAbove_rpow_prod_eq_of_ge hη hβ hγ hmη_ge (by linarith) (by linarith) hG hξ hIndep,
    paretoConvIntegral_split_half hη hm₁ hm₂, paretoConvIntegral_split_half hη hm₁ hm₂]
  have hpow : m ^ (1 - b) = m ^ (β - 1 - b + 1) * (m ^ (β - 1))⁻¹ := by
    rw [← Real.rpow_neg hm0.le, ← Real.rpow_add hm0]; congr 1; ring
  have hT_ne : P.real {ω | m ≤ G ω + ξ ω} ≠ 0 := hpos.ne'
  have hmq : m ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
  dsimp only [Pi.div_apply, Kb, κ]
  rw [show 1 + (1 : ℝ) - γ = 2 - γ by ring, show 1 + (0 : ℝ) - γ = 1 - γ by ring,
    show γ - (1 : ℝ) - 1 = γ - 2 by ring, show γ - (1 : ℝ) = γ - 1 by ring,
    show γ - (0 : ℝ) = γ by ring, show γ - 1 - (0 : ℝ) = γ - 1 by ring,
    div_self (by linarith : γ - 1 ≠ 0), hpow]
  field_simp [hmq, hT_ne]; ring

private lemma tendsto_rpow_mul_condCorrAbove {a b c L_VG L_Den L_Num : ℝ}
    (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hGLp : MemLp G 2 P) (hξLp : MemLp ξ 2 P)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P)
    (hVG : Tendsto (fun m : ℝ ↦ m ^ a * condVarAbove G (fun ω ↦ G ω + ξ ω) P m) atTop (𝓝 L_VG))
    (hDen : Tendsto (fun m : ℝ ↦ m ^ b *
      (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condVarAbove ξ (fun ω ↦ G ω + ξ ω) P m +
        2 * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)) atTop (𝓝 L_Den))
    (hNum : Tendsto (fun m : ℝ ↦ m ^ c *
      (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m))
      atTop (𝓝 L_Num))
    (hL_VG : 0 < L_VG) (hL_Den : 0 < L_Den) :
    Tendsto (fun m : ℝ ↦ m ^ (c - (a + b) / 2) * condCorrAbove G (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 (L_Num / (√L_VG * √L_Den))) := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hden_ne : √L_VG * √L_Den ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hL_VG).ne'
    (Real.sqrt_pos.mpr hL_Den).ne'
  refine (hNum.div (hVG.sqrt.mul hDen.sqrt) hden_ne).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_tail_prob_pos_eventually hη hβ hγ hG hξ hIndep] with m hm0 hpos
  have ha_pos : 0 < m ^ a := Real.rpow_pos_of_pos hm0 a
  have hb_pos : 0 < m ^ b := Real.rpow_pos_of_pos hm0 b
  have hsqrt_pow : √(m ^ a) * √(m ^ b) = m ^ ((a + b) / 2) := by
    rw [← Real.sqrt_mul ha_pos.le, ← Real.rpow_add hm0, Real.sqrt_eq_rpow, ← Real.rpow_mul hm0.le]
    congr 1; ring
  have hpow_c : m ^ c = m ^ (c - (a + b) / 2) * m ^ ((a + b) / 2) := by
    rw [← Real.rpow_add hm0]; congr 1; ring
  dsimp only [Pi.div_apply]
  rw [condCorrAbove_eq_decomp rfl (measure_topQuantile_ne_zero hpos) hGLp hξLp,
    Real.sqrt_mul ha_pos.le, Real.sqrt_mul hb_pos.le, hpow_c]
  have hsq_ne : m ^ ((a + b) / 2) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
  calc
    m ^ (c - (a + b) / 2) * m ^ ((a + b) / 2) *
        (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m) /
        (√(m ^ a) * √(condVarAbove G (fun ω ↦ G ω + ξ ω) P m) *
          (√(m ^ b) * √(condVarAbove G (fun ω ↦ G ω + ξ ω) P m +
            condVarAbove ξ (fun ω ↦ G ω + ξ ω) P m +
            2 * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)))
        = m ^ (c - (a + b) / 2) * (m ^ ((a + b) / 2) *
            (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)) /
            ((√(m ^ a) * √(m ^ b)) * (√(condVarAbove G (fun ω ↦ G ω + ξ ω) P m) *
              √(condVarAbove G (fun ω ↦ G ω + ξ ω) P m +
                condVarAbove ξ (fun ω ↦ G ω + ξ ω) P m +
                2 * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m))) := by ring
    _ = _ := by rw [hsqrt_pow]; field_simp [hsq_ne]

/-- **Theorem 5, Light-Discrepancy Regime ($\gamma < \beta$)**: when $G \sim \mathrm{Pareto}(1,
\gamma - 1)$ and independent $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$ satisfy $3 < \gamma <
\beta$ and $\eta > 0$, $\mathrm{Corr}_\alpha(G, G + \xi) \to 1$ as $\alpha \to 0^+$. -/
theorem theorem_power_power_lt {M : Ω → ℝ} (hη : 0 < η) (hγ : 3 < γ) (hγβ : γ < β)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦ condCorrAbove G M P (m α)) (𝓝[>] 0) (𝓝 1) := by
  subst hM
  have hβ : 3 < β := hγ.trans hγβ
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hGLp : MemLp G 2 P := memLp_two_of_pareto_law zero_lt_one (by linarith) hG
  have hξLp : MemLp ξ 2 P := memLp_two_of_pareto_law hη (by linarith) hξ
  have hT := tendsto_tail_prob_mul_rpow_lt hη hβ hγ hγβ hG hξ hIndep
  have hEG : Tendsto (fun m : ℝ ↦ m ^ (-1 : ℝ) *
      condExpAbove (fun ω ↦ G ω ^ (1 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 ((γ - 1) / (γ - 2))) := by
    have h := tendsto_rpow_mul_tail_moment (b := 0) (c := 1) (q := γ - 1) (p := -1)
      hη hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT one_ne_zero
    have hlim : (((if -1 + (γ - 1) = β - 1 - 0 then
          (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 0)) * η ^ (β - 1) else 0) +
        (if -1 + (γ - 1) = γ - 1 - 1 then
          (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 0)) * η ^ (0 : ℝ) else 0)) / 1) =
        (γ - 1) / (γ - 2) := by
      rw [ite_eq_right (by linarith), ite_eq_left (by ring), zero_add, div_one, sub_zero,
        div_self (by linarith : β - 1 ≠ 0), mul_one, Real.rpow_zero, mul_one,
        show γ - 1 - 1 = γ - 2 by ring]
    rwa [hlim] at h
  have hEG2 : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) *
      condExpAbove (fun ω ↦ G ω ^ (2 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 ((γ - 1) / (γ - 3))) := by
    have h := tendsto_rpow_mul_tail_moment (b := 0) (c := 2) (q := γ - 1) (p := -2)
      hη hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT one_ne_zero
    have hlim : (((if -2 + (γ - 1) = β - 1 - 0 then
          (γ - 1) / (γ - 1 - 2) * ((β - 1) / (β - 1 - 0)) * η ^ (β - 1) else 0) +
        (if -2 + (γ - 1) = γ - 1 - 2 then
          (γ - 1) / (γ - 1 - 2) * ((β - 1) / (β - 1 - 0)) * η ^ (0 : ℝ) else 0)) / 1) =
        (γ - 1) / (γ - 3) := by
      rw [ite_eq_right (by linarith), ite_eq_left (by ring), zero_add, div_one, sub_zero,
        div_self (by linarith : β - 1 ≠ 0), mul_one, Real.rpow_zero, mul_one,
        show γ - 1 - 2 = γ - 3 by ring]
    rwa [hlim] at h
  have hEξ : Tendsto (fun m : ℝ ↦ m ^ (-1 : ℝ) *
      condExpAbove (fun ω ↦ G ω ^ (0 : ℝ) * ξ ω ^ (1 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_tail_moment (b := 1) (c := 0) (q := γ - 1) (p := -1)
      hη hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT one_ne_zero
    have hlim : (((if -1 + (γ - 1) = β - 1 - 1 then
          (γ - 1) / (γ - 1 - 0) * ((β - 1) / (β - 1 - 1)) * η ^ (β - 1) else 0) +
        (if -1 + (γ - 1) = γ - 1 - 0 then
          (γ - 1) / (γ - 1 - 0) * ((β - 1) / (β - 1 - 1)) * η ^ (1 : ℝ) else 0)) / 1) = 0 := by
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; norm_num
    rwa [hlim] at h
  have hEξ2 : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) *
      condExpAbove (fun ω ↦ G ω ^ (0 : ℝ) * ξ ω ^ (2 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_tail_moment (b := 2) (c := 0) (q := γ - 1) (p := -2)
      hη hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT one_ne_zero
    have hlim : (((if -2 + (γ - 1) = β - 1 - 2 then
          (γ - 1) / (γ - 1 - 0) * ((β - 1) / (β - 1 - 2)) * η ^ (β - 1) else 0) +
        (if -2 + (γ - 1) = γ - 1 - 0 then
          (γ - 1) / (γ - 1 - 0) * ((β - 1) / (β - 1 - 2)) * η ^ (2 : ℝ) else 0)) / 1) = 0 := by
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; norm_num
    rwa [hlim] at h
  have hEGξ : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) *
      condExpAbove (fun ω ↦ G ω ^ (1 : ℝ) * ξ ω ^ (1 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_tail_moment (b := 1) (c := 1) (q := γ - 1) (p := -2)
      hη hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT one_ne_zero
    have hlim : (((if -2 + (γ - 1) = β - 1 - 1 then
          (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 1)) * η ^ (β - 1) else 0) +
        (if -2 + (γ - 1) = γ - 1 - 1 then
          (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 1)) * η ^ (1 : ℝ) else 0)) / 1) = 0 := by
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; norm_num
    rwa [hlim] at h
  let cG : ℝ := (γ - 1) / ((γ - 2) ^ 2 * (γ - 3))
  have hcG_pos : 0 < cG :=
    div_pos (by linarith) (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
  have hVG : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) * condVarAbove G (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 cG) := by
    have hsub := hEG2.sub (hEG.mul hEG)
    have hcG_eq : (γ - 1) / (γ - 3) - (γ - 1) / (γ - 2) * ((γ - 1) / (γ - 2)) = cG := by
      dsimp only [cG]; field_simp [show γ - 2 ≠ 0 by linarith, show γ - 3 ≠ 0 by linarith]; ring
    rw [hcG_eq] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_tail_prob_pos_eventually hη hβ hγ hG hξ hIndep] with m hm0 hpos
    rw [condVarAbove_eq_sub (measure_topQuantile_ne_zero hpos) hGLp]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two, mul_one]
    have hpow : m ^ (-2 : ℝ) = (m ^ (-1 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (m ^ (-1 : ℝ)), ← Real.rpow_mul hm0.le]; norm_num
    rw [hpow]; ring
  have hVξ : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) * condVarAbove ξ (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 0) := by
    have hsub := hEξ2.sub (hEξ.mul hEξ); rw [mul_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_tail_prob_pos_eventually hη hβ hγ hG hξ hIndep] with m hm0 hpos
    rw [condVarAbove_eq_sub (measure_topQuantile_ne_zero hpos) hξLp]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two, one_mul]
    have hpow : m ^ (-2 : ℝ) = (m ^ (-1 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (m ^ (-1 : ℝ)), ← Real.rpow_mul hm0.le]; norm_num
    rw [hpow]; ring
  have hCov : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 0) := by
    have hsub := hEGξ.sub (hEG.mul hEξ); rw [mul_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_tail_prob_pos_eventually hη hβ hγ hG hξ hIndep] with m hm0 hpos
    rw [condCovAbove_eq_sub (measure_topQuantile_ne_zero hpos) hGLp hξLp]
    simp only [Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
    have hpow : m ^ (-2 : ℝ) = m ^ (-1 : ℝ) * m ^ (-1 : ℝ) := by rw [← Real.rpow_add hm0]; norm_num
    rw [hpow]; ring
  have hNum : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) *
      (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m))
      atTop (𝓝 cG) := by
    simpa [mul_add] using hVG.add hCov
  have hDen : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) *
      (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condVarAbove ξ (fun ω ↦ G ω + ξ ω) P m +
        2 * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)) atTop (𝓝 cG) := by
    simpa [mul_add, mul_left_comm] using (hVG.add hVξ).add (hCov.const_mul 2)
  have hcorr_m := tendsto_rpow_mul_condCorrAbove hη hβ hγ hGLp hξLp hG hξ hIndep
    hVG hDen hNum hcG_pos hcG_pos
  rw [Real.mul_self_sqrt hcG_pos.le, div_self hcG_pos.ne'] at hcorr_m
  have hcorr_m' : Tendsto (fun m : ℝ ↦ condCorrAbove G (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 1) := by
    refine hcorr_m.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only; rw [show (-2 : ℝ) - (-2 + -2) / 2 = 0 by norm_num, Real.rpow_zero, one_mul]
  exact hcorr_m'.comp (tendsto_powerPower_threshold hη hβ hγ hG hξ hIndep hm).1

private lemma tendsto_inv_mul_noise_gt (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ) (hβγ : β < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    Tendsto (fun m : ℝ ↦ m ^ (-1 : ℝ) *
      condExpAbove (fun ω ↦ G ω ^ (0 : ℝ) * ξ ω ^ (1 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 ((β - 1) / (β - 2))) := by
  have hT := tendsto_tail_prob_mul_rpow_gt hη hβ hγ hβγ hG hξ hIndep
  have hη_pow_ne : η ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hη (β - 1)).ne'
  have h := tendsto_rpow_mul_tail_moment (b := 1) (c := 0) (q := β - 1) (p := -1)
    hη hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    hG hξ hIndep hT hη_pow_ne
  have hlim : (((if -1 + (β - 1) = β - 1 - 1 then
        (γ - 1) / (γ - 1 - 0) * ((β - 1) / (β - 1 - 1)) * η ^ (β - 1) else 0) +
      (if -1 + (β - 1) = γ - 1 - 0 then
        (γ - 1) / (γ - 1 - 0) * ((β - 1) / (β - 1 - 1)) * η ^ (1 : ℝ) else 0)) /
      η ^ (β - 1)) = (β - 1) / (β - 2) := by
    rw [ite_eq_left (by ring), ite_eq_right (by linarith), add_zero, sub_zero,
      div_self (by linarith : γ - 1 ≠ 0), one_mul, mul_div_cancel_right₀ _ hη_pow_ne,
      show β - 1 - 1 = β - 2 by ring]
  rwa [hlim] at h

private lemma tendsto_var_noise_div_sq_gt (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ) (hβγ : β < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) * condVarAbove ξ (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 ((β - 1) / ((β - 2) ^ 2 * (β - 3)))) := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hξLp : MemLp ξ 2 P := memLp_two_of_pareto_law hη (by linarith) hξ
  have hT := tendsto_tail_prob_mul_rpow_gt hη hβ hγ hβγ hG hξ hIndep
  have hη_pow_ne : η ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hη (β - 1)).ne'
  have hEξ := tendsto_inv_mul_noise_gt hη hβ hγ hβγ hG hξ hIndep
  have hEξ2 : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) *
      condExpAbove (fun ω ↦ G ω ^ (0 : ℝ) * ξ ω ^ (2 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 ((β - 1) / (β - 3))) := by
    have h := tendsto_rpow_mul_tail_moment (b := 2) (c := 0) (q := β - 1) (p := -2)
      hη hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT hη_pow_ne
    have hlim : (((if -2 + (β - 1) = β - 1 - 2 then
          (γ - 1) / (γ - 1 - 0) * ((β - 1) / (β - 1 - 2)) * η ^ (β - 1) else 0) +
        (if -2 + (β - 1) = γ - 1 - 0 then
          (γ - 1) / (γ - 1 - 0) * ((β - 1) / (β - 1 - 2)) * η ^ (2 : ℝ) else 0)) /
        η ^ (β - 1)) = (β - 1) / (β - 3) := by
      rw [ite_eq_left (by ring), ite_eq_right (by linarith), add_zero, sub_zero,
        div_self (by linarith : γ - 1 ≠ 0), one_mul, mul_div_cancel_right₀ _ hη_pow_ne,
        show β - 1 - 2 = β - 3 by ring]
    rwa [hlim] at h
  have hsub := hEξ2.sub (hEξ.mul hEξ)
  have hlim2 : (β - 1) / (β - 3) - (β - 1) / (β - 2) * ((β - 1) / (β - 2)) =
      (β - 1) / ((β - 2) ^ 2 * (β - 3)) := by
    field_simp [show β - 2 ≠ 0 by linarith, show β - 3 ≠ 0 by linarith]; ring
  rw [hlim2] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_tail_prob_pos_eventually hη hβ hγ hG hξ hIndep] with m hm0 hpos
  rw [condVarAbove_eq_sub (measure_topQuantile_ne_zero hpos) hξLp]
  simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two, one_mul]
  have hpow : m ^ (-2 : ℝ) = (m ^ (-1 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (m ^ (-1 : ℝ)), ← Real.rpow_mul hm0.le]; norm_num
  rw [hpow]; ring

/-- **Theorem 5, Heavy-Discrepancy Regime ($\gamma - \beta > 2$)**: when $G \sim \mathrm{Pareto}(1,
\gamma - 1)$ and independent $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$ satisfy $3 < \beta$,
$\beta + 2 < \gamma$, and $\eta = \mathrm{powerPowerScaleRatio}\,\beta\,\gamma \cdot \varepsilon$
with $\varepsilon > 0$,
$$\frac{\rho_\alpha}{-D_{\mathrm{rep}}(\beta, \gamma) \alpha^{1/(\beta - 1)} / \varepsilon}
\longrightarrow 1 \qquad (\alpha \to 0^+).$$ -/
theorem theorem_power_power_gt {M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β) (hβγ : β + 2 < γ)
    (hη : η = powerPowerScaleRatio β γ * ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦
        condCorrAbove G M P (m α) /
          (-powerPowerConstDRepaired β γ * α ^ (1 / (β - 1)) / ε))
      (𝓝[>] 0) (𝓝 1) := by
  subst hM
  have hγ : 3 < γ := by linarith
  have hη_pos : 0 < η := hη ▸ mul_pos (powerPowerScaleRatio_pos hβ hγ) hε
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη_pos (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hGLp : MemLp G 2 P := memLp_two_of_pareto_law zero_lt_one (by linarith) hG
  have hξLp : MemLp ξ 2 P := memLp_two_of_pareto_law hη_pos (by linarith) hξ
  have hT := tendsto_tail_prob_mul_rpow_gt hη_pos hβ hγ (by linarith) hG hξ hIndep
  have hη_pow_ne : η ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hη_pos (β - 1)).ne'
  have hEG : Tendsto (fun m : ℝ ↦
      condExpAbove (fun ω ↦ G ω ^ (1 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 ((γ - 1) / (γ - 2))) := by
    have h := tendsto_rpow_mul_tail_moment (b := 0) (c := 1) (q := β - 1) (p := 0)
      hη_pos hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT hη_pow_ne
    have hlim : (((if 0 + (β - 1) = β - 1 - 0 then
          (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 0)) * η ^ (β - 1) else 0) +
        (if 0 + (β - 1) = γ - 1 - 1 then
          (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 0)) * η ^ (0 : ℝ) else 0)) /
        η ^ (β - 1)) = (γ - 1) / (γ - 2) := by
      rw [ite_eq_left (by ring), ite_eq_right (by linarith), add_zero, sub_zero,
        div_self (by linarith : β - 1 ≠ 0), mul_one, mul_div_cancel_right₀ _ hη_pow_ne,
        show γ - 1 - 1 = γ - 2 by ring]
    rw [hlim] at h
    refine h.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only; rw [Real.rpow_zero, one_mul]
  have hEG2 : Tendsto (fun m : ℝ ↦
      condExpAbove (fun ω ↦ G ω ^ (2 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 ((γ - 1) / (γ - 3))) := by
    have h := tendsto_rpow_mul_tail_moment (b := 0) (c := 2) (q := β - 1) (p := 0)
      hη_pos hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT hη_pow_ne
    have hlim : (((if 0 + (β - 1) = β - 1 - 0 then
          (γ - 1) / (γ - 1 - 2) * ((β - 1) / (β - 1 - 0)) * η ^ (β - 1) else 0) +
        (if 0 + (β - 1) = γ - 1 - 2 then
          (γ - 1) / (γ - 1 - 2) * ((β - 1) / (β - 1 - 0)) * η ^ (0 : ℝ) else 0)) /
        η ^ (β - 1)) = (γ - 1) / (γ - 3) := by
      rw [ite_eq_left (by ring), ite_eq_right (by linarith), add_zero, sub_zero,
        div_self (by linarith : β - 1 ≠ 0), mul_one, mul_div_cancel_right₀ _ hη_pow_ne,
        show γ - 1 - 2 = γ - 3 by ring]
    rw [hlim] at h
    refine h.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only; rw [Real.rpow_zero, one_mul]
  have hEξ := tendsto_inv_mul_noise_gt hη_pos hβ hγ (by linarith) hG hξ hIndep
  let cG : ℝ := (γ - 1) / ((γ - 2) ^ 2 * (γ - 3))
  have hcG_pos : 0 < cG :=
    div_pos (by linarith) (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
  have hVG : Tendsto (fun m : ℝ ↦ m ^ (0 : ℝ) * condVarAbove G (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 cG) := by
    have hsub := hEG2.sub (hEG.mul hEG)
    have hcG_eq : (γ - 1) / (γ - 3) - (γ - 1) / (γ - 2) * ((γ - 1) / (γ - 2)) = cG := by
      dsimp only [cG]; field_simp [show γ - 2 ≠ 0 by linarith, show γ - 3 ≠ 0 by linarith]; ring
    rw [hcG_eq] at hsub
    refine hsub.congr' ?_
    filter_upwards [tendsto_tail_prob_pos_eventually hη_pos hβ hγ hG hξ hIndep] with m hpos
    rw [Real.rpow_zero, one_mul, condVarAbove_eq_sub (measure_topQuantile_ne_zero hpos) hGLp]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two, mul_one]; ring
  have hsub0 := tendsto_rpow_mul_tail_moment_sub_of_gt (b := 0) hη_pos hβ hγ (by linarith)
    (by linarith) (by linarith) (by linarith) hG hξ hIndep
  have hsub1 := tendsto_rpow_mul_tail_moment_sub_of_gt (b := 1) hη_pos hβ hγ (by linarith)
    (by linarith) (by linarith) (by linarith) hG hξ hIndep
  let L_cov : ℝ := -((γ - 1) * (β - 1)) / ((γ - 2) ^ 2 * (γ - 3) * (β - 2))
  have hCov : Tendsto (fun m : ℝ ↦ condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m) atTop (𝓝 L_cov) := by
    have hcomb := hsub1.sub (hsub0.mul hEξ)
    have hlim_cov : ((γ - 1) * (β - 1)) / ((γ - 2) ^ 2 * (γ - 3)) -
        ((γ - 1) * (β - 1)) / ((γ - 2) ^ 2 * (γ - 3)) * ((β - 1) / (β - 2)) = L_cov := by
      dsimp only [L_cov]; field_simp [show γ - 2 ≠ 0 by linarith, show γ - 3 ≠ 0 by linarith,
        show β - 2 ≠ 0 by linarith]; ring
    rw [hlim_cov] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_tail_prob_pos_eventually hη_pos hβ hγ hG hξ hIndep] with m hm0 hpos
    rw [condCovAbove_eq_sub (measure_topQuantile_ne_zero hpos) hGLp hξLp]
    simp only [sub_zero, Real.rpow_one, sub_self, Real.rpow_zero, one_mul, mul_one]
    have hE1 : condExpAbove (fun _ : Ω ↦ (1 : ℝ)) (fun ω ↦ G ω + ξ ω) P m = 1 := by
      rw [condExpAbove_eq_div]
      simp only [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
      exact div_self hpos.ne'
    rw [hE1, mul_one]
    have hinv : m * (m ^ (-1 : ℝ)) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hm0.ne']
    calc
      condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P m -
          (γ - 1) / (γ - 2) * condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m -
          m * (condExpAbove G (fun ω ↦ G ω + ξ ω) P m - (γ - 1) / (γ - 2)) *
            (m ^ (-1 : ℝ) * condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m)
          = condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P m -
              (γ - 1) / (γ - 2) * condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m -
              (m * m ^ (-1 : ℝ)) * (condExpAbove G (fun ω ↦ G ω + ξ ω) P m - (γ - 1) / (γ - 2)) *
                condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m := by ring
      _ = _ := by rw [hinv]; ring
  let L_CGM : ℝ := -(γ - 1) / ((γ - 2) ^ 2 * (γ - 3) * (β - 2))
  have hNum : Tendsto (fun m : ℝ ↦ m ^ (0 : ℝ) *
      (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m))
      atTop (𝓝 L_CGM) := by
    have hadd := hVG.add hCov
    have hlim_cgm : cG + L_cov = L_CGM := by
      dsimp only [cG, L_cov, L_CGM]
      field_simp [show γ - 2 ≠ 0 by linarith, show γ - 3 ≠ 0 by linarith,
        show β - 2 ≠ 0 by linarith]; ring
    rw [hlim_cgm] at hadd
    refine hadd.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Pi.add_apply]; simp only [Real.rpow_zero, one_mul]
  let cξ : ℝ := (β - 1) / ((β - 2) ^ 2 * (β - 3))
  have hcξ_pos : 0 < cξ :=
    div_pos (by linarith) (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
  have hVξ := tendsto_var_noise_div_sq_gt hη_pos hβ hγ (by linarith) hG hξ hIndep
  have hDen : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) *
      (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condVarAbove ξ (fun ω ↦ G ω + ξ ω) P m +
        2 * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)) atTop (𝓝 cξ) := by
    have hVG0 : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) * condVarAbove G (fun ω ↦ G ω + ξ ω) P m)
        atTop (𝓝 0) := by
      have hmul := (tendsto_rpow_neg_atTop (zero_lt_two' ℝ)).mul hVG; rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards with m; rw [Real.rpow_zero, one_mul]
    have hCov0 : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (zero_lt_two' ℝ)).mul hCov
    have hsum := ((hVG0.add hVξ).add (hCov0.const_mul 2))
    rw [zero_add, mul_zero, add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have hcorr_m := tendsto_rpow_mul_condCorrAbove hη_pos hβ hγ hGLp hξLp hG hξ hIndep
    hVG hDen hNum hcG_pos hcξ_pos
  have hcorr_m' : Tendsto (fun m : ℝ ↦ m * condCorrAbove G (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 (L_CGM / (√cG * √cξ))) := by
    refine hcorr_m.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only; rw [show (0 : ℝ) - (0 + -2) / 2 = 1 by norm_num, Real.rpow_one]
  have hthresh :=
    (tendsto_powerPower_threshold_gt hη_pos hβ hγ (by linarith) hG hξ hIndep hm).const_mul η
  have hthresh' : Tendsto (fun α : ℝ ↦ m α * α ^ (1 / (β - 1))) (𝓝[>] 0) (𝓝 η) := by
    rw [mul_one] at hthresh
    refine hthresh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [Real.rpow_neg hα.le]; field_simp [hη_pos.ne']
  have hm_top := (tendsto_powerPower_threshold hη_pos hβ hγ hG hξ hIndep hm).1
  have hcomp := (hcorr_m'.comp hm_top).div hthresh' hη_pos.ne'
  have hD_pos : 0 < powerPowerConstDRepaired β γ := by
    rw [powerPowerConstDRepaired_def]
    have : 0 < β - 2 := by linarith
    have : 0 < β - 3 := by linarith
    have : 0 < β - 1 := by linarith
    have : 0 < γ - 1 := by linarith
    have : 0 < γ - 2 := by linarith
    have : 0 < γ - 3 := by linarith
    positivity
  have hD_ne : -powerPowerConstDRepaired β γ ≠ 0 := by linarith
  have hfinal := hcomp.mul_const (ε / (-powerPowerConstDRepaired β γ))
  have hlim_final :
      (L_CGM / (√cG * √cξ) / η) * (ε / (-powerPowerConstDRepaired β γ)) = 1 := by
    have hγ₁ : 0 < γ - 1 := by linarith
    have hγ₂ : 0 < γ - 2 := by linarith
    have hγ₃ : 0 < γ - 3 := by linarith
    have hβ₁ : 0 < β - 1 := by linarith
    have hβ₂ : 0 < β - 2 := by linarith
    have hβ₃ : 0 < β - 3 := by linarith
    have hsqrt_cG : √cG = √((γ - 1) / (γ - 3)) / (γ - 2) := by
      dsimp only [cG]; rw [show (γ - 1) / ((γ - 2) ^ 2 * (γ - 3)) =
        ((γ - 1) / (γ - 3)) * ((γ - 2)⁻¹) ^ 2 by field_simp [hγ₂.ne', hγ₃.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hγ₂.le), ← div_eq_mul_inv]
    have hsqrt_cξ : √cξ = √((β - 1) / (β - 3)) / (β - 2) := by
      dsimp only [cξ]; rw [show (β - 1) / ((β - 2) ^ 2 * (β - 3)) =
        ((β - 1) / (β - 3)) * ((β - 2)⁻¹) ^ 2 by field_simp [hβ₂.ne', hβ₃.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hβ₂.le), ← div_eq_mul_inv]
    let s₁ : ℝ := √(((γ - 1) * (β - 1)) / ((γ - 3) * (β - 3)))
    let s₂ : ℝ := √(((β - 1) * (γ - 3)) / ((γ - 1) * (β - 3)))
    have hs₁_eq : √((γ - 1) / (γ - 3)) * √((β - 1) / (β - 3)) = s₁ := by
      dsimp only [s₁]; rw [← Real.sqrt_mul (by positivity), div_mul_div_comm]
    have hs_prod : s₁ * s₂ = (β - 1) / (β - 3) := by
      dsimp only [s₁, s₂]
      rw [← Real.sqrt_mul (by positivity),
        show ((γ - 1) * (β - 1)) / ((γ - 3) * (β - 3)) *
          (((β - 1) * (γ - 3)) / ((γ - 1) * (β - 3))) = ((β - 1) / (β - 3)) ^ 2 by
          field_simp [hγ₁.ne', hγ₃.ne', hβ₁.ne', hβ₃.ne'],
        Real.sqrt_sq (by positivity)]
    have hη_eq : η = ((γ - 2) / (β - 2)) * s₂ * ε := by rw [hη, powerPowerScaleRatio_def]
    have hden_eq : √cG * √cξ * η = ((β - 1) / ((β - 2) ^ 2 * (β - 3))) * ε := by
      rw [hsqrt_cG, hsqrt_cξ, div_mul_div_comm, hs₁_eq, hη_eq]
      calc
        s₁ / ((γ - 2) * (β - 2)) * (((γ - 2) / (β - 2)) * s₂ * ε)
            = (s₁ * s₂) / (β - 2) ^ 2 * ε := by field_simp [hγ₂.ne', hβ₂.ne']
        _ = ((β - 1) / ((β - 2) ^ 2 * (β - 3))) * ε := by
              rw [hs_prod]; field_simp [hβ₂.ne', hβ₃.ne']
    rw [div_div, hden_eq]
    dsimp only [L_CGM]; rw [powerPowerConstDRepaired_def]
    field_simp [hε.ne', hγ₁.ne', hγ₂.ne', hγ₃.ne', hβ₁.ne', hβ₂.ne', hβ₃.ne']
  rw [hlim_final] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hm_top.eventually_gt_atTop 0] with α (hα : 0 < α) hm0
  dsimp only [Pi.div_apply, Function.comp_apply]
  have hα_pow : 0 < α ^ (1 / (β - 1)) := Real.rpow_pos_of_pos hα _
  field_simp [hm0.ne', hα_pow.ne', hε.ne', hD_ne]

/-- **Theorem 5, Intermediate Regime ($0 < \gamma - \beta < 2$)**: when $G \sim \mathrm{Pareto}(1,
\gamma - 1)$ and independent $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$ satisfy $3 < \beta <
\gamma < \beta + 2$ and $\eta = \mathrm{powerPowerScaleRatio}\,\beta\,\gamma \cdot \varepsilon$
with $\varepsilon > 0$,
$$\frac{\rho_\alpha}{\varepsilon^{-(\gamma - 1)/2} \alpha^{(\gamma - \beta)/(2(\beta - 1))}}
\longrightarrow -C_{\mathrm{rep}}(\beta, \gamma) \qquad (\alpha \to 0^+),$$
and when $\gamma - \beta \neq 1$, dividing by $-C_{\mathrm{rep}}(\beta, \gamma)$ yields limit $1$.
-/
theorem theorem_power_power_mid {M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β)
    (hβγ : β < γ) (hγβ : γ < β + 2)
    (hη : η = powerPowerScaleRatio β γ * ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦
        condCorrAbove G M P (m α) /
          (ε ^ (-((γ - 1) / 2)) * α ^ ((γ - β) / (2 * (β - 1)))))
      (𝓝[>] 0) (𝓝 (-powerPowerConstCRepaired β γ)) ∧
      (γ - β ≠ 1 →
        Tendsto (fun α : ℝ ↦
            condCorrAbove G M P (m α) /
              (-powerPowerConstCRepaired β γ * ε ^ (-((γ - 1) / 2)) *
                α ^ ((γ - β) / (2 * (β - 1)))))
          (𝓝[>] 0) (𝓝 1)) := by
  subst hM
  have hγ : 3 < γ := hβ.trans hβγ
  have hR_pos : 0 < powerPowerScaleRatio β γ := powerPowerScaleRatio_pos hβ hγ
  have hη_pos : 0 < η := hη ▸ mul_pos hR_pos hε
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη_pos (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hGLp : MemLp G 2 P := memLp_two_of_pareto_law zero_lt_one (by linarith) hG
  have hξLp : MemLp ξ 2 P := memLp_two_of_pareto_law hη_pos (by linarith) hξ
  have hT := tendsto_tail_prob_mul_rpow_gt hη_pos hβ hγ hβγ hG hξ hIndep
  have hη_pow_ne : η ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hη_pos (β - 1)).ne'
  have hEG2 : Tendsto (fun m : ℝ ↦ m ^ (γ - β - 2) *
      condExpAbove (fun ω ↦ G ω ^ (2 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 (((γ - 1) / (γ - 3)) * η ^ (1 - β))) := by
    have h := tendsto_rpow_mul_tail_moment (b := 0) (c := 2) (q := β - 1) (p := γ - β - 2)
      hη_pos hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (le_of_eq (by ring))
      hG hξ hIndep hT hη_pow_ne
    have hlim : (((if γ - β - 2 + (β - 1) = β - 1 - 0 then
          (γ - 1) / (γ - 1 - 2) * ((β - 1) / (β - 1 - 0)) * η ^ (β - 1) else 0) +
        (if γ - β - 2 + (β - 1) = γ - 1 - 2 then
          (γ - 1) / (γ - 1 - 2) * ((β - 1) / (β - 1 - 0)) * η ^ (0 : ℝ) else 0)) /
        η ^ (β - 1)) = ((γ - 1) / (γ - 3)) * η ^ (1 - β) := by
      rw [ite_eq_right (by linarith), ite_eq_left (by ring), zero_add, sub_zero,
        div_self (by linarith : β - 1 ≠ 0), mul_one, Real.rpow_zero, mul_one,
        show γ - 1 - 2 = γ - 3 by ring, div_eq_mul_inv, ← Real.rpow_neg hη_pos.le, neg_sub]
    rwa [hlim] at h
  have hEG_half : Tendsto (fun m : ℝ ↦ m ^ ((γ - β - 2) / 2) *
      condExpAbove (fun ω ↦ G ω ^ (1 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_tail_moment (b := 0) (c := 1) (q := β - 1) (p := (γ - β - 2) / 2)
      hη_pos hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG hξ hIndep hT hη_pow_ne
    have hlim : (((if (γ - β - 2) / 2 + (β - 1) = β - 1 - 0 then
          (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 0)) * η ^ (β - 1) else 0) +
        (if (γ - β - 2) / 2 + (β - 1) = γ - 1 - 1 then
          (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 0)) * η ^ (0 : ℝ) else 0)) /
        η ^ (β - 1)) = 0 := by
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; norm_num
    rwa [hlim] at h
  let L_VG : ℝ := ((γ - 1) / (γ - 3)) * η ^ (1 - β)
  have hL_VG : 0 < L_VG := mul_pos (div_pos (by linarith) (by linarith))
    (Real.rpow_pos_of_pos hη_pos _)
  have hVG : Tendsto (fun m : ℝ ↦ m ^ (γ - β - 2) * condVarAbove G (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 L_VG) := by
    have hsub := hEG2.sub (hEG_half.mul hEG_half); rw [mul_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_tail_prob_pos_eventually hη_pos hβ hγ hG hξ hIndep] with m hm0 hpos
    rw [condVarAbove_eq_sub (measure_topQuantile_ne_zero hpos) hGLp]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two, mul_one]
    have hpow : m ^ (γ - β - 2) = m ^ ((γ - β - 2) / 2) * m ^ ((γ - β - 2) / 2) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    rw [hpow]; ring
  have hEξ := tendsto_inv_mul_noise_gt hη_pos hβ hγ hβγ hG hξ hIndep
  let L_cov : ℝ := -(((γ - 1) / (γ - 2)) * ((β - 1) / (β - 2))) * η ^ (1 - β)
  have hCov : Tendsto (fun m : ℝ ↦ m ^ (γ - β - 2) * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)
      atTop (𝓝 L_cov) := by
    rcases le_or_gt (γ - β) 1 with hle1 | hgt1
    · have hEGξ := tendsto_rpow_mul_tail_moment (b := 1) (c := 1) (q := β - 1) (p := γ - β - 2)
        hη_pos hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        hG hξ hIndep hT hη_pow_ne
      have hEG1 := tendsto_rpow_mul_tail_moment (b := 0) (c := 1) (q := β - 1) (p := γ - β - 1)
        hη_pos hβ hγ (by linarith) (by linarith) (by linarith) (by linarith) (le_of_eq (by ring))
        hG hξ hIndep hT hη_pow_ne
      have hsub := hEGξ.sub (hEG1.mul hEξ)
      have hlim_le :
          ((if γ - β - 2 + (β - 1) = β - 1 - 1 then
              (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 1)) * η ^ (β - 1) else 0) +
            (if γ - β - 2 + (β - 1) = γ - 1 - 1 then
              (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 1)) * η ^ (1 : ℝ) else 0)) /
            η ^ (β - 1) -
          ((if γ - β - 1 + (β - 1) = β - 1 - 0 then
              (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 0)) * η ^ (β - 1) else 0) +
            (if γ - β - 1 + (β - 1) = γ - 1 - 1 then
              (γ - 1) / (γ - 1 - 1) * ((β - 1) / (β - 1 - 0)) * η ^ (0 : ℝ) else 0)) /
            η ^ (β - 1) * ((β - 1) / (β - 2)) = L_cov := by
        have h1 : γ - β - 2 + (β - 1) = γ - 3 := by ring
        have h2 : γ - β - 1 + (β - 1) = γ - 2 := by ring
        have h3 : γ - 1 - 1 = γ - 2 := by ring
        have h4 : β - 1 - 1 = β - 2 := by ring
        have h5 : β - 1 - 0 = β - 1 := by ring
        have hne_γ : ¬ (γ - 3 = γ - 2) := by linarith
        rw [h1, h2, h3, h4, h5, ite_eq_right hne_γ, ite_eq_left rfl,
          div_self (by linarith : β - 1 ≠ 0), mul_one, Real.rpow_zero, mul_one, add_zero]
        have hη_inv' : η ^ (1 - β) = (η ^ (β - 1))⁻¹ := by
          rw [← Real.rpow_neg hη_pos.le, neg_sub]
        have hγ₂ : γ - 2 ≠ 0 := by linarith
        have hβ₂ : β - 2 ≠ 0 := by linarith
        by_cases heq1 : γ - β = 1
        · have heq_a : γ - 3 = β - 2 := by linarith
          have heq_b : γ - 2 = β - 1 := by linarith
          rw [ite_eq_left heq_a, ite_eq_left heq_b]
          have hT1 : (γ - 1) / (γ - 2) * ((β - 1) / (β - 2)) * η ^ (β - 1) / η ^ (β - 1) =
              (γ - 1) / (γ - 2) * ((β - 1) / (β - 2)) :=
            mul_div_cancel_right₀ _ hη_pow_ne
          have hT2 : ((γ - 1) / (γ - 2) * η ^ (β - 1) + (γ - 1) / (γ - 2)) / η ^ (β - 1) =
              (γ - 1) / (γ - 2) + (γ - 1) / (γ - 2) * η ^ (1 - β) := by
            rw [hη_inv']; field_simp [hη_pow_ne, hγ₂]
          rw [hT1, hT2]
          dsimp only [L_cov]; ring
        · have hne_a : ¬ (γ - 3 = β - 2) := fun h ↦ heq1 (by linarith)
          have hne_b : ¬ (γ - 2 = β - 1) := fun h ↦ heq1 (by linarith)
          rw [ite_eq_right hne_a, ite_eq_right hne_b]
          dsimp only [L_cov]; rw [hη_inv']; field_simp [hη_pow_ne, hγ₂, hβ₂]; ring
      rw [hlim_le] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        tendsto_tail_prob_pos_eventually hη_pos hβ hγ hG hξ hIndep] with m hm0 hpos
      rw [condCovAbove_eq_sub (measure_topQuantile_ne_zero hpos) hGLp hξLp]
      simp only [Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
      have hpow : m ^ (γ - β - 2) = m ^ (γ - β - 1) * m ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hm0]; congr 1; ring
      rw [hpow]; ring
    · have hsub1 := tendsto_rpow_mul_tail_moment_sub_of_gt (b := 1) hη_pos hβ hγ hβγ
        (by linarith) (by linarith) (by linarith) hG hξ hIndep
      have hterm1 : Tendsto (fun m : ℝ ↦ m ^ (γ - β - 2) *
          (condExpAbove (fun ω ↦ G ω ^ (1 : ℝ) * ξ ω ^ (1 : ℝ)) (fun ω ↦ G ω + ξ ω) P m -
            ((γ - 1) / (γ - 2)) *
              condExpAbove (fun ω ↦ G ω ^ (0 : ℝ) * ξ ω ^ (1 : ℝ)) (fun ω ↦ G ω + ξ ω) P m))
          atTop (𝓝 0) := by
        have hmul := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 + β - γ)).mul hsub1
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
        rw [← mul_assoc, ← Real.rpow_add hm0]; congr 2; ring
      have hLeft_zero : Tendsto (fun m : ℝ ↦ m ^ (γ - 2) *
          ((γ - 1) * (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-(β - 1)) * g ^ (-(γ - 1))) -
          ((γ - 1) / (γ - 2)) * (γ - 1) *
            (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-(β - 1)) * g ^ (-γ)))) atTop (𝓝 0) := by
        let c_sub : ℝ := (γ - 1) * (β - 1) / ((γ - 2) ^ 2 * (γ - 3))
        have hO1 := (paretoConvIntegral_left_asymptotic (β - 1)
          (by linarith : 3 < γ - 1)).const_mul_left (γ - 1)
        have hO0 := (paretoConvIntegral_left_asymptotic (β - 1)
          (by linarith : 3 < γ)).const_mul_left (((γ - 1) / (γ - 2)) * (γ - 1))
        have hrem_tend : Tendsto (fun m : ℝ ↦ m ^ (γ - 2) *
            ((γ - 1) * (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-(β - 1)) * g ^ (-(γ - 1))) -
              ((γ - 1) / (γ - 2)) * (γ - 1) *
                (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-(β - 1)) * g ^ (-γ)) -
              c_sub * m ^ (-β))) atTop (𝓝 0) := by
          have hO := (isBigO_refl (fun m : ℝ ↦ m ^ (γ - 2)) atTop).mul (hO1.sub hO0)
          have hpow_z : Tendsto (fun m : ℝ ↦ m ^ (γ - 2) * m ^ (-(β - 1) - 2)) atTop (𝓝 0) := by
            refine (tendsto_rpow_neg_atTop (by linarith : 0 < β + 3 - γ)).congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
            rw [← Real.rpow_add hm0]; congr 1; ring
          refine (hO.trans_tendsto hpow_z).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
          have halg :
              (γ - 1) *
                  (m ^ (-(β - 1)) / (γ - 1 - 1) + (β - 1) * m ^ (-(β - 1) - 1) / (γ - 1 - 2)) -
                ((γ - 1) / (γ - 2)) * (γ - 1) *
                  (m ^ (-(β - 1)) / (γ - 1) + (β - 1) * m ^ (-(β - 1) - 1) / (γ - 2)) =
              c_sub * m ^ (-β) := by
            dsimp only [c_sub]; rw [show γ - 1 - 1 = γ - 2 by ring, show γ - 1 - 2 = γ - 3 by ring,
              show -(β - 1) - 1 = -β by ring]
            field_simp [show γ - 1 ≠ 0 by linarith, show γ - 2 ≠ 0 by linarith,
              show γ - 3 ≠ 0 by linarith]; ring
          congr 1; linear_combination -halg
        have hmain_tend : Tendsto (fun m : ℝ ↦ c_sub * m ^ (γ - β - 2)) atTop (𝓝 0) := by
          simpa [Real.rpow_neg] using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 + β - γ)).congr'
            (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
                rw [show -(2 + β - γ) = γ - β - 2 by ring])).const_mul c_sub
        have hadd := hrem_tend.add hmain_tend; rw [zero_add] at hadd
        refine hadd.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
        have hpow : m ^ (γ - 2) * (c_sub * m ^ (-β)) = c_sub * m ^ (γ - β - 2) := by
          rw [mul_left_comm, ← Real.rpow_add hm0]; congr 2; ring
        rw [← hpow]; ring
      have hR1 : Tendsto (fun m : ℝ ↦ m ^ (γ - 2) *
          ∫ g in (m / 2)..(m - η), (m - g) ^ (-(β - 1)) * g ^ (-(γ - 1))) atTop (𝓝 0) := by
        have hmul := (tendsto_rpow_neg_atTop (zero_lt_one' ℝ)).mul
          (tendsto_rpow_mul_paretoConvIntegral_right (η := η) (κ := β - 1) (ν := γ - 1)
            hη_pos (by linarith))
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
        rw [← mul_assoc, ← Real.rpow_add hm0]; congr 2; ring
      have hR0 : Tendsto (fun m : ℝ ↦ m ^ (γ - 2) *
          ∫ g in (m / 2)..(m - η), (m - g) ^ (-(β - 1)) * g ^ (-γ)) atTop (𝓝 0) := by
        have hmul := (tendsto_rpow_neg_atTop (zero_lt_two' ℝ)).mul
          (tendsto_rpow_mul_paretoConvIntegral_right (η := η) (κ := β - 1) (ν := γ)
            hη_pos (by linarith))
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
        rw [← mul_assoc, ← Real.rpow_add hm0]; congr 2; ring
      have hT2_1 : Tendsto (fun m : ℝ ↦ m ^ (γ - 2) * (m - η) ^ (2 - γ)) atTop (𝓝 1) :=
        tendsto_rpow_mul_sub_rpow_one η (γ - 2) (2 - γ) (by ring)
      have hT2_0 : Tendsto (fun m : ℝ ↦ m ^ (γ - 2) * (m - η) ^ (1 - γ)) atTop (𝓝 0) :=
        tendsto_rpow_mul_sub_rpow_zero η (γ - 2) (1 - γ) (by norm_num)
      have hEG_diff : Tendsto (fun m : ℝ ↦ m ^ (γ - β - 1) *
          (condExpAbove (fun ω ↦ G ω ^ (1 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m -
            ((γ - 1) / (γ - 2)) *
              condExpAbove (fun ω ↦ G ω ^ (0 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m))
          atTop (𝓝 (((γ - 1) / (γ - 2)) * η ^ (1 - β))) := by
        have hnum := ((hLeft_zero.add ((hR1.const_mul (γ - 1)).sub
          (hR0.const_mul (((γ - 1) / (γ - 2)) * (γ - 1))))).const_mul (η ^ (β - 1))).add
          ((hT2_1.sub hT2_0).const_mul ((γ - 1) / (γ - 2)))
        have hlim_n : η ^ (β - 1) * (0 + ((γ - 1) * 0 - (γ - 1) / (γ - 2) * (γ - 1) * 0)) +
            (γ - 1) / (γ - 2) * (1 - 0) = (γ - 1) / (γ - 2) := by ring
        rw [hlim_n] at hnum
        have hquot := hnum.div hT hη_pow_ne
        have hlim_q : ((γ - 1) / (γ - 2)) / η ^ (β - 1) = ((γ - 1) / (γ - 2)) * η ^ (1 - β) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hη_pos.le, neg_sub]
        rw [hlim_q] at hquot
        refine hquot.congr' ?_
        filter_upwards [eventually_ge_atTop (max 2 (2 * η)),
          tendsto_tail_prob_pos_eventually hη_pos hβ hγ hG hξ hIndep] with m hm hpos
        have hm₁ : 2 ≤ m := (le_max_left _ _).trans hm
        have hm₂ : 2 * η ≤ m := (le_max_right _ _).trans hm
        have hm0 : 0 < m := by linarith
        have hmη_ge : 1 + η ≤ m := by linarith
        rw [condExpAbove_rpow_prod_eq_of_ge hη_pos hβ hγ hmη_ge (by linarith) (by linarith)
            hG hξ hIndep,
          condExpAbove_rpow_prod_eq_of_ge hη_pos hβ hγ hmη_ge (by linarith) (by linarith)
            hG hξ hIndep,
          paretoConvIntegral_split_half hη_pos hm₁ hm₂,
          paretoConvIntegral_split_half hη_pos hm₁ hm₂]
        have hpow : m ^ (γ - β - 1) = m ^ (γ - 2) * (m ^ (β - 1))⁻¹ := by
          rw [← Real.rpow_neg hm0.le, ← Real.rpow_add hm0]; congr 1; ring
        have hT_ne : P.real {ω | m ≤ G ω + ξ ω} ≠ 0 := hpos.ne'
        have hmq : m ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
        dsimp only [Pi.div_apply]
        rw [show 1 + (1 : ℝ) - γ = 2 - γ by ring, show 1 + (0 : ℝ) - γ = 1 - γ by ring,
          show γ - 1 - 1 = γ - 2 by ring, show γ - 1 - 0 = γ - 1 by ring,
          show γ - (0 : ℝ) = γ by ring, show β - 1 - 0 = β - 1 by ring,
          div_self (by linarith : β - 1 ≠ 0), div_self (by linarith : γ - 1 ≠ 0),
          mul_one, mul_one, mul_one, Real.rpow_zero, mul_one, hpow]
        field_simp [hmq, hT_ne]; ring
      have hcomb := hterm1.sub (hEG_diff.mul hEξ)
      have hlim_c : 0 - ((γ - 1) / (γ - 2)) * η ^ (1 - β) * ((β - 1) / (β - 2)) = L_cov := by
        dsimp only [L_cov]; ring
      rw [hlim_c] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        tendsto_tail_prob_pos_eventually hη_pos hβ hγ hG hξ hIndep] with m hm0 hpos
      have hPne := measure_topQuantile_ne_zero hpos
      rw [condCovAbove_eq_sub hPne hGLp hξLp]
      have hE1 :
          condExpAbove (fun ω ↦ G ω ^ (0 : ℝ) * ξ ω ^ (0 : ℝ)) (fun ω ↦ G ω + ξ ω) P m = 1 := by
        rw [condExpAbove_eq_div]
        simp only [Real.rpow_zero, mul_one, setIntegral_const, Measure.real, smul_eq_mul]
        exact div_self hpos.ne'
      rw [hE1, mul_one]
      simp only [Real.rpow_one, Real.rpow_zero, mul_one, one_mul]
      have hpow : m ^ (γ - β - 2) = m ^ (γ - β - 1) * m ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hm0]; congr 1; ring
      rw [hpow]; ring
  let L_CGM : ℝ := (((γ - 1) / (γ - 3)) - ((γ - 1) / (γ - 2)) * ((β - 1) / (β - 2))) * η ^ (1 - β)
  have hNum : Tendsto (fun m : ℝ ↦ m ^ (γ - β - 2) *
      (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m))
      atTop (𝓝 L_CGM) := by
    have hadd := hVG.add hCov
    have hlim_cgm : L_VG + L_cov = L_CGM := by dsimp only [L_VG, L_cov, L_CGM]; ring
    rw [hlim_cgm] at hadd
    refine hadd.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Pi.add_apply]; rw [mul_add]
  let cξ : ℝ := (β - 1) / ((β - 2) ^ 2 * (β - 3))
  have hcξ_pos : 0 < cξ :=
    div_pos (by linarith) (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
  have hVξ := tendsto_var_noise_div_sq_gt hη_pos hβ hγ hβγ hG hξ hIndep
  have hDen : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) *
      (condVarAbove G (fun ω ↦ G ω + ξ ω) P m + condVarAbove ξ (fun ω ↦ G ω + ξ ω) P m +
        2 * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)) atTop (𝓝 cξ) := by
    have hVG0 : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) * condVarAbove G (fun ω ↦ G ω + ξ ω) P m)
        atTop (𝓝 0) := by
      have hmul := (tendsto_rpow_neg_atTop (sub_pos.mpr hβγ)).mul hVG; rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
      rw [← mul_assoc, ← Real.rpow_add hm0]; congr 2; ring
    have hCov0 : Tendsto (fun m : ℝ ↦ m ^ (-2 : ℝ) * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P m)
        atTop (𝓝 0) := by
      have hmul := (tendsto_rpow_neg_atTop (sub_pos.mpr hβγ)).mul hCov; rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
      rw [← mul_assoc, ← Real.rpow_add hm0]; congr 2; ring
    have hsum := ((hVG0.add hVξ).add (hCov0.const_mul 2))
    rw [zero_add, mul_zero, add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have hcorr_m := tendsto_rpow_mul_condCorrAbove hη_pos hβ hγ hGLp hξLp hG hξ hIndep
    hVG hDen hNum hL_VG hcξ_pos
  have hexp_m : γ - β - 2 - (γ - β - 2 + -2) / 2 = (γ - β) / 2 := by ring
  rw [hexp_m] at hcorr_m
  have hthresh := (tendsto_powerPower_threshold_gt hη_pos hβ hγ hβγ hG hξ hIndep hm).const_mul η
  have hthresh' : Tendsto (fun α : ℝ ↦ m α * α ^ (1 / (β - 1))) (𝓝[>] 0) (𝓝 η) := by
    rw [mul_one] at hthresh
    refine hthresh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [Real.rpow_neg hα.le]; field_simp [hη_pos.ne']
  have hthresh_pow : Tendsto (fun α : ℝ ↦ (m α * α ^ (1 / (β - 1))) ^ (-((γ - β) / 2)))
      (𝓝[>] 0) (𝓝 (η ^ (-((γ - β) / 2)))) :=
    (Real.continuousAt_rpow_const η (-((γ - β) / 2)) (Or.inl hη_pos.ne')).tendsto.comp hthresh'
  have hm_top := (tendsto_powerPower_threshold hη_pos hβ hγ hG hξ hIndep hm).1
  have hprod := (hcorr_m.comp hm_top).mul hthresh_pow
  have hdiv_eps := hprod.div_const (ε ^ (-((γ - 1) / 2)))
  have hlim_mid :
      (L_CGM / (√L_VG * √cξ) * η ^ (-((γ - β) / 2))) / ε ^ (-((γ - 1) / 2)) =
        -powerPowerConstCRepaired β γ := by
    have hγ₁ : 0 < γ - 1 := by linarith
    have hγ₂ : 0 < γ - 2 := by linarith
    have hγ₃ : 0 < γ - 3 := by linarith
    have hβ₁ : 0 < β - 1 := by linarith
    have hβ₂ : 0 < β - 2 := by linarith
    have hβ₃ : 0 < β - 3 := by linarith
    have hη_half_pos : 0 < η ^ ((1 - β) / 2) := Real.rpow_pos_of_pos hη_pos _
    have hsqrt_LVG : √L_VG = √((γ - 1) / (γ - 3)) * η ^ ((1 - β) / 2) := by
      dsimp only [L_VG]
      have hsq : η ^ (1 - β) = (η ^ ((1 - β) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast (η ^ ((1 - β) / 2)), ← Real.rpow_mul hη_pos.le]; congr 1; ring
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hη_half_pos.le]
    have hsqrt_cξ : √cξ = √((β - 1) / (β - 3)) / (β - 2) := by
      dsimp only [cξ]; rw [show (β - 1) / ((β - 2) ^ 2 * (β - 3)) =
        ((β - 1) / (β - 3)) * ((β - 2)⁻¹) ^ 2 by field_simp [hβ₂.ne', hβ₃.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hβ₂.le), ← div_eq_mul_inv]
    let s₁ : ℝ := √(((γ - 1) * (β - 1)) / ((γ - 3) * (β - 3)))
    let s₁_inv : ℝ := √(((γ - 3) * (β - 3)) / ((γ - 1) * (β - 1)))
    have hs₁_eq : √((γ - 1) / (γ - 3)) * √((β - 1) / (β - 3)) = s₁ := by
      dsimp only [s₁]; rw [← Real.sqrt_mul (by positivity), div_mul_div_comm]
    have hs₁_ne : s₁ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs₁_mul_inv : s₁ * s₁_inv = 1 := by
      dsimp only [s₁, s₁_inv]
      rw [← Real.sqrt_mul (by positivity),
        show ((γ - 1) * (β - 1)) / ((γ - 3) * (β - 3)) *
          (((γ - 3) * (β - 3)) / ((γ - 1) * (β - 1))) = 1 by
          field_simp [hγ₁.ne', hγ₃.ne', hβ₁.ne', hβ₃.ne'], Real.sqrt_one]
    have hs₁_inv_eq : s₁⁻¹ = s₁_inv := by
      apply mul_left_cancel₀ hs₁_ne; rw [mul_inv_cancel₀ hs₁_ne, hs₁_mul_inv]
    have hη_pow_comb : η ^ (1 - β) / η ^ ((1 - β) / 2) * η ^ (-((γ - β) / 2)) =
        η ^ (-((γ - 1) / 2)) := by
      rw [← Real.rpow_sub hη_pos, ← Real.rpow_add hη_pos]; congr 1; ring
    have hη_eps : η ^ (-((γ - 1) / 2)) / ε ^ (-((γ - 1) / 2)) =
        powerPowerScaleRatio β γ ^ (-((γ - 1) / 2)) := by
      rw [hη, Real.mul_rpow hR_pos.le hε.le,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hε _).ne']
    rw [hsqrt_LVG, hsqrt_cξ]
    calc
      (L_CGM / (√((γ - 1) / (γ - 3)) * η ^ ((1 - β) / 2) * (√((β - 1) / (β - 3)) / (β - 2))) *
          η ^ (-((γ - β) / 2))) / ε ^ (-((γ - 1) / 2))
          = ((β - 2) * ((γ - 1) / (γ - 3) - (γ - 1) / (γ - 2) * ((β - 1) / (β - 2))) * s₁⁻¹) *
              (η ^ (1 - β) / η ^ ((1 - β) / 2) * η ^ (-((γ - β) / 2))) / ε ^ (-((γ - 1) / 2)) := by
                dsimp only [L_CGM]; rw [← hs₁_eq]
                field_simp [hs₁_ne, hη_half_pos.ne', hβ₂.ne']
      _ = -(powerPowerConstC β γ) * (η ^ (-((γ - 1) / 2)) / ε ^ (-((γ - 1) / 2))) := by
            rw [hs₁_inv_eq, hη_pow_comb, powerPowerConstC_def]; ring
      _ = -powerPowerConstCRepaired β γ := by
            rw [hη_eps, powerPowerConstCRepaired_def]; ring
  rw [hlim_mid] at hdiv_eps
  have hpart1 : Tendsto (fun α : ℝ ↦
      condCorrAbove G (fun ω ↦ G ω + ξ ω) P (m α) /
        (ε ^ (-((γ - 1) / 2)) * α ^ ((γ - β) / (2 * (β - 1)))))
      (𝓝[>] 0) (𝓝 (-powerPowerConstCRepaired β γ)) := by
    refine hdiv_eps.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hm_top.eventually_gt_atTop 0] with α (hα : 0 < α) hm0
    dsimp only [Function.comp_apply]
    rw [Real.mul_rpow hm0.le (Real.rpow_nonneg hα.le _), ← Real.rpow_mul hα.le]
    have hcancel : m α ^ ((γ - β) / 2) * m α ^ (-((γ - β) / 2)) = 1 := by
      rw [← Real.rpow_add hm0, add_neg_cancel, Real.rpow_zero]
    have hexp_a : 1 / (β - 1) * -((γ - β) / 2) = -((γ - β) / (2 * (β - 1))) := by
      field_simp [show β - 1 ≠ 0 by linarith]
    rw [hexp_a, Real.rpow_neg hα.le]
    have hα_ne : α ^ ((γ - β) / (2 * (β - 1))) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have hε_ne : ε ^ (-((γ - 1) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    calc
      m α ^ ((γ - β) / 2) * condCorrAbove G (fun ω ↦ G ω + ξ ω) P (m α) *
          (m α ^ (-((γ - β) / 2)) * (α ^ ((γ - β) / (2 * (β - 1))))⁻¹) / ε ^ (-((γ - 1) / 2))
          = (m α ^ ((γ - β) / 2) * m α ^ (-((γ - β) / 2))) *
              condCorrAbove G (fun ω ↦ G ω + ξ ω) P (m α) /
              (ε ^ (-((γ - 1) / 2)) * α ^ ((γ - β) / (2 * (β - 1)))) := by
                field_simp [hα_ne, hε_ne]
      _ = _ := by rw [hcancel, one_mul]
  refine ⟨hpart1, fun hne ↦ ?_⟩
  have hC_ne : -powerPowerConstCRepaired β γ ≠ 0 := by
    rw [powerPowerConstCRepaired_def]
    have hR_pow_ne : powerPowerScaleRatio β γ ^ (-((γ - 1) / 2)) ≠ 0 :=
      (Real.rpow_pos_of_pos hR_pos _).ne'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact neg_ne_zero.mpr (mul_ne_zero
        (powerPowerConstC_neg_of_lt_one hβ hβγ (by linarith)).ne hR_pow_ne)
    · exact neg_ne_zero.mpr (mul_ne_zero
        (powerPowerConstC_pos_of_gt_one hβ (by linarith)).ne' hR_pow_ne)
  have hdivC := hpart1.div_const (-powerPowerConstCRepaired β γ)
  rw [div_self hC_ne] at hdivC
  refine hdivC.congr' (Eventually.of_forall fun α ↦ ?_)
  ring

/-- Divided form of `theorem_power_power_mid` when $\gamma - \beta \neq 1$. -/
theorem theorem_power_power_mid_of_ne_one {M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β)
    (hβγ : β < γ) (hγβ : γ < β + 2) (hne : γ - β ≠ 1)
    (hη : η = powerPowerScaleRatio β γ * ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦
        condCorrAbove G M P (m α) /
          (-powerPowerConstCRepaired β γ * ε ^ (-((γ - 1) / 2)) *
            α ^ ((γ - β) / (2 * (β - 1)))))
      (𝓝[>] 0) (𝓝 1) :=
  (theorem_power_power_mid hε hβ hβγ hγβ hη hIndep hG hξ hM hm).2 hne

end TheoremFive

/-! ### 6. Canonical Product-Space Instantiation (Joint Non-Vacuity) -/

section CanonicalInstantiation

/-- Canonical product probability measure on $\mathbb{R} \times \mathbb{R}$ for the power-power
model with goal tail exponent $\gamma - 1$ and discrepancy scale $\eta$, tail exponent
$\beta - 1$. -/
def canonicalPowerPowerMeasure (η β γ : ℝ) : Measure (ℝ × ℝ) :=
  canonicalModelMeasure (paretoMeasure 1 (γ - 1)) (paretoMeasure η (β - 1))

/-- Definitional unfolding of `canonicalPowerPowerMeasure`. -/
theorem canonicalPowerPowerMeasure_def (η β γ : ℝ) :
    canonicalPowerPowerMeasure η β γ =
      canonicalModelMeasure (paretoMeasure 1 (γ - 1)) (paretoMeasure η (β - 1)) := rfl

/-- Canonical top-$\alpha$ quantile threshold selector for $G + \xi$ on
`canonicalPowerPowerMeasure η β γ`, equal to a genuine threshold $m_\alpha \ge 1 + \eta$ for
$\alpha \in (0, 1)$ and $1 + \eta$ otherwise. -/
def canonicalPowerPowerThreshold (η β γ α : ℝ) : ℝ :=
  if h : 0 < η ∧ 3 < β ∧ 3 < γ ∧ 0 < α ∧ α < 1 then
    have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
      isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith [h.2.2.1])
    have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
      isProbabilityMeasure_paretoMeasure h.1 (by linarith [h.2.1])
    Classical.choose (exists_powerPower_threshold h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      (hasLaw_canonicalGoal (paretoMeasure 1 (γ - 1)) (paretoMeasure η (β - 1)))
      (hasLaw_canonicalNoise (paretoMeasure 1 (γ - 1)) (paretoMeasure η (β - 1)))
      (indepFun_canonicalGoal_canonicalNoise (paretoMeasure 1 (γ - 1)) (paretoMeasure η (β - 1))))
  else 1 + η

/-- For $\eta > 0$, $\beta > 3$, $\gamma > 3$, and $\alpha \in (0, 1)$,
`canonicalPowerPowerThreshold η β γ α` satisfies `IsTopQuantileThreshold` for
`fun z ↦ canonicalGoal z + canonicalNoise z` under `canonicalPowerPowerMeasure η β γ`. -/
theorem isTopQuantileThreshold_canonicalPowerPowerThreshold {η β γ α : ℝ}
    (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ) (hα_pos : 0 < α) (hα_lt : α < 1) :
    IsTopQuantileThreshold (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
      (canonicalPowerPowerMeasure η β γ) α (canonicalPowerPowerThreshold η β γ α) := by
  have hcond : 0 < η ∧ 3 < β ∧ 3 < γ ∧ 0 < α ∧ α < 1 := ⟨hη, hβ, hγ, hα_pos, hα_lt⟩
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  rw [canonicalPowerPowerThreshold, dite_eq_left hcond, canonicalPowerPowerMeasure_def]
  exact (Classical.choose_spec (exists_powerPower_threshold hη hβ hγ hα_pos hα_lt
    (hasLaw_canonicalGoal (paretoMeasure 1 (γ - 1)) (paretoMeasure η (β - 1)))
    (hasLaw_canonicalNoise (paretoMeasure 1 (γ - 1)) (paretoMeasure η (β - 1)))
    (indepFun_canonicalGoal_canonicalNoise (paretoMeasure 1 (γ - 1)) (paretoMeasure η (β - 1))))).2

/-- Canonical product-measure instantiation of `theorem_power_power_lt` ($3 < \gamma < \beta$). -/
theorem theorem_power_power_canonical_lt {η β γ : ℝ} (hη : 0 < η) (hγ : 3 < γ) (hγβ : γ < β) :
    Tendsto (fun α : ℝ ↦
        condCorrAbove canonicalGoal (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
          (canonicalPowerPowerMeasure η β γ) (canonicalPowerPowerThreshold η β γ α))
      (𝓝[>] 0) (𝓝 1) := by
  have hβ : 3 < β := hγ.trans hγβ
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  refine theorem_power_power_lt hη hγ hγβ
    (indepFun_canonicalGoal_canonicalNoise _ _)
    (hasLaw_canonicalGoal _ _) (hasLaw_canonicalNoise _ _) rfl ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  exact isTopQuantileThreshold_canonicalPowerPowerThreshold hη hβ hγ hα.1 hα.2

/-- Canonical product-measure instantiation of `theorem_power_power_mid`
($3 < \beta < \gamma < \beta + 2$). -/
theorem theorem_power_power_canonical_mid {ε β γ : ℝ} (hε : 0 < ε) (hβ : 3 < β)
    (hβγ : β < γ) (hγβ : γ < β + 2) :
    let η := powerPowerScaleRatio β γ * ε
    Tendsto (fun α : ℝ ↦
        condCorrAbove canonicalGoal (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
          (canonicalPowerPowerMeasure η β γ) (canonicalPowerPowerThreshold η β γ α) /
          (ε ^ (-((γ - 1) / 2)) * α ^ ((γ - β) / (2 * (β - 1)))))
      (𝓝[>] 0) (𝓝 (-powerPowerConstCRepaired β γ)) := by
  intro η
  have hγ : 3 < γ := hβ.trans hβγ
  have hη : 0 < η := mul_pos (powerPowerScaleRatio_pos hβ hγ) hε
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  refine (theorem_power_power_mid hε hβ hβγ hγβ rfl
    (indepFun_canonicalGoal_canonicalNoise _ _)
    (hasLaw_canonicalGoal _ _) (hasLaw_canonicalNoise _ _) rfl ?_).1
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  exact isTopQuantileThreshold_canonicalPowerPowerThreshold hη hβ hγ hα.1 hα.2

/-- Canonical product-measure instantiation of `theorem_power_power_gt`
($3 < \beta$, $\beta + 2 < \gamma$). -/
theorem theorem_power_power_canonical_gt {ε β γ : ℝ} (hε : 0 < ε) (hβ : 3 < β)
    (hβγ : β + 2 < γ) :
    let η := powerPowerScaleRatio β γ * ε
    Tendsto (fun α : ℝ ↦
        condCorrAbove canonicalGoal (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
          (canonicalPowerPowerMeasure η β γ) (canonicalPowerPowerThreshold η β γ α) /
          (-powerPowerConstDRepaired β γ * α ^ (1 / (β - 1)) / ε))
      (𝓝[>] 0) (𝓝 1) := by
  intro η
  have hγ : 3 < γ := by linarith
  have hη : 0 < η := mul_pos (powerPowerScaleRatio_pos hβ hγ) hε
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  refine theorem_power_power_gt hε hβ hβγ rfl
    (indepFun_canonicalGoal_canonicalNoise _ _)
    (hasLaw_canonicalGoal _ _) (hasLaw_canonicalNoise _ _) rfl ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  exact isTopQuantileThreshold_canonicalPowerPowerThreshold hη hβ hγ hα.1 hα.2

end CanonicalInstantiation

end Papers.arxiv_2410_09638
