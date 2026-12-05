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

public import Papers.arxiv_2410_09638.Model
public import Papers.arxiv_2410_09638.ParetoIntegrals
public import Papers.arxiv_2410_09638.UniformPowerAsymptotics
public import Papers.arxiv_2410_09638.UniformPowerMoments
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bounded Goal and Power-Law Discrepancy in Goodhart's Law

This module formalizes Section 3.3 (`results.tex`, lines 58–113) and Appendix D (`appendix.tex`,
lines 335–753, `\label{app:uniform_power}`) of El-Mahdi El-Mhamdi and Lê-Nguyên Hoang, *"On
Goodhart's law, with an application to value alignment"* (`arXiv:2410.09638v1`).

Calibration and exact regime formulas (Lemmas 15–18) live in
`Papers.«arxiv-2410.09638».UniformPowerMoments`, and small-quantile asymptotics (Lemmas 20–22 and
Theorem 3, `\label{th:uniform_power}`) live in `Papers.«arxiv-2410.09638».UniformPowerAsymptotics`;
both are publicly re-exported here alongside the turning-threshold regime $m_{\alpha(\varepsilon)}
= 1 + \eta(\varepsilon)$ (Lemmas 23–28 and Theorem 4, `\label{th:alpha_epsilon_uniform_power}`),
canonical product-space realizations, threshold existence, and explicit errata counterexamples.

## Main declarations

* `Papers.«arxiv-2410.09638».uniformPower_tail_one_add_eta`,
  `Papers.«arxiv-2410.09638».isTopQuantileThreshold_one_add_eta_iff`: upper-tail probability at the
  turning threshold $m = 1 + \eta$ (Lemma 23).
* `Papers.«arxiv-2410.09638».tendsto_uniformPower_alpha_one_add_eta`: asymptotic quantile mass
  $\alpha(\eta) / (\eta / (\beta - 2)) \to 1$ as $\eta \to 0^+$ (Lemma 24).
* `Papers.«arxiv-2410.09638».condExpAbove_uniformPower_one_add_eta`,
  `Papers.«arxiv-2410.09638».condExpAbove_uniformPower_one_add_eta_eq`: exact conditioned moments
  at $m = 1 + \eta$ (Lemmas 25–26).
* `Papers.«arxiv-2410.09638».uniformPower_one_add_eta_gt_four_asymptotic`,
  `Papers.«arxiv-2410.09638».uniformPower_one_add_eta_lt_four_asymptotic`: conditioned variance,
  covariance, and correlation limits for $\beta > 4$ and $3 < \beta < 4$ (Lemmas 27–28).
* `Papers.«arxiv-2410.09638».theorem_alpha_epsilon_uniform_power_general`,
  `Papers.«arxiv-2410.09638».theorem_alpha_epsilon_uniform_power_repaired`,
  `Papers.«arxiv-2410.09638».theorem_alpha_epsilon_uniform_power_calibrated`: small-noise
  ($\varepsilon \to 0^+$) scaling of $\alpha(\varepsilon)$ and limiting correlation
  $\rho_{\alpha(\varepsilon)}$ (Theorem 4, `\label{th:alpha_epsilon_uniform_power}`).
* `Papers.«arxiv-2410.09638».canonicalUniformPowerMeasure`,
  `Papers.«arxiv-2410.09638».exists_topQuantileThreshold_uniformPower`,
  `Papers.«arxiv-2410.09638».theorem_alpha_epsilon_uniformPower_canonical`: canonical product-space
  realization, threshold existence for all $\alpha \in (0, 1)$, and joint non-vacuity of Theorem 4.
* `Papers.«arxiv-2410.09638».uniformPower_line64_noiseToSignalSq_ne`,
  `Papers.«arxiv-2410.09638».uniformPower_alpha_epsilon_line79_ne`,
  `Papers.«arxiv-2410.09638».uniformPower_appendix_line539_bound_false`: explicit counterexamples
  on the canonical product model witnessing the compiled-source discrepancies.

## Source correspondence

* Section 3.3 (`results.tex`, lines 58–113):
  - Variance and scale calibration (lines 60–64): `UniformPowerMoments`.
  - `\label{th:uniform_power}` (lines 66–69): `UniformPowerAsymptotics`.
  - `\label{th:alpha_epsilon_uniform_power}` (lines 77–81):
    `theorem_alpha_epsilon_uniform_power_general`, `theorem_alpha_epsilon_uniform_power_repaired`,
    `theorem_alpha_epsilon_uniform_power_calibrated`.
* Appendix D (`appendix.tex`, `\label{app:uniform_power}`, lines
  335–753):
  - Lemmas 15–18 (lines 405–459): `UniformPowerMoments`.
  - Lemmas 20–22 (lines 533–656): `UniformPowerAsymptotics`.
  - Lemma 23 (line 661): `uniformPower_tail_one_add_eta`.
  - Lemma 24 (line 669): `tendsto_uniformPower_alpha_one_add_eta`.
  - Lemma 25 (lines 679–683): `condExpAbove_uniformPower_one_add_eta`.
  - Lemma 26 (lines 690–696): `condExpAbove_uniformPower_one_add_eta_eq`.
  - Lemma 27 (lines 703, 715–719): `uniformPower_one_add_eta_gt_four_asymptotic`.
  - Lemma 28 (lines 725, 740–744): `uniformPower_one_add_eta_lt_four_asymptotic` (noting that the
    cancelling intermediate slips on lines 733 and 736 do not affect the Lemma 28 limits).

## Formalization notes

* **Scale calibration factor in Section 3.3 (`results.tex`, line 64, `arXiv:2410.09638v1`)**:
  Line 64 writes $\eta = (\beta - 2) \sqrt{\frac{\beta - 3}{\beta - 1}} \varepsilon \sqrt{12}$
  instead of dividing by $\sqrt{12}$, yielding $\mathrm{noiseToSignalSq}(G, \xi, P) = 144
  \varepsilon^2 \neq \varepsilon^2$ (verified at $\beta = 5, \varepsilon = 1$ in
  `uniformPower_line64_noiseToSignalSq_ne`).
* **Inverted ratio in Theorem 4 (`results.tex`, line 79, `arXiv:2410.09638v1`)**:
  Line 79 states $\alpha \sim \sqrt{\frac{\beta - 1}{\beta - 3}} \varepsilon$, inverting the ratio
  $\sqrt{\frac{\beta - 3}{\beta - 1}}$ derived in Appendix D (`appendix.tex`, line 669) for
  $\eta = (\beta - 2) \sqrt{\frac{\beta - 3}{\beta - 1}} \varepsilon$ (verified at $\beta = 5$
  in `uniformPower_alpha_epsilon_line79_ne`; repaired in
  `theorem_alpha_epsilon_uniform_power_repaired`).
* **Exponent typo in Appendix D (`appendix.tex`, line 539, `arXiv:2410.09638v1`)**:
  The intermediate upper bound $b = 1 + (\eta^{\beta - 1} / ((\beta - 1)\alpha))^{1 / (\beta - 2)}$
  writes $(\beta - 2)^{-1}$ instead of $(\beta - 1)^{-1}$, for which $\mathbb{P}[G + \xi \ge b]
  < \alpha$ can occur (verified at $\beta = 5, \eta = 1, \alpha = 1/2048$ in
  `uniformPower_appendix_line539_bound_false`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2410_09638


/-! ### 5. Turning Threshold $m_{\alpha(\varepsilon)} = 1 + \eta(\varepsilon)$ (Lemmas 23–28 &
Theorem 4) -/

section TurningThreshold

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma rpow_sub_one_mul_rpow_k_sub {η β : ℝ} (hη : 0 < η) (k : ℝ) :
    η ^ (β - 1) * η ^ (k - β) = η ^ (k - 1) := by
  rw [← Real.rpow_add hη]
  congr 1
  ring

private lemma eta_pow_sub_two_mul_one_add_lt_one {η β : ℝ} (hη : 0 < η) (hβ : 2 < β) :
    η ^ (β - 2) * (1 + η) ^ (2 - β) < 1 := by
  have h1 : (1 + η) ^ (2 - β) = (1 + η)⁻¹ ^ (β - 2) := by
    rw [show 2 - β = -(β - 2) by ring, Real.rpow_neg (by linarith), Real.inv_rpow (by linarith)]
  rw [h1, ← Real.mul_rpow hη.le (inv_nonneg.mpr (by linarith)), ← div_eq_mul_inv]
  exact Real.rpow_lt_one (div_nonneg hη.le (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith)) (by linarith)

/-- **Upper-tail probability at the turning threshold $m = 1 + \eta$ (Lemma 23)**:
$\mathbb{P}[G + \xi \ge 1 + \eta] = \frac{\eta}{\beta - 2}
(1 - \eta^{\beta - 2} (1 + \eta)^{2 - \beta})$. -/
theorem uniformPower_tail_one_add_eta {P : Measure Ω} {G ξ : Ω → ℝ} {η β : ℝ}
    (hη : 0 < η) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    P.real {ω | 1 + η ≤ G ω + ξ ω} =
      η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) / (β - 2) := by
  rw [uniformPower_tail_ge_eq hη hβ le_rfl hG hξ hIndep]
  have h1 : (1 + η) - 1 = η := by ring
  have h2 : η ^ (β - 1) * η ^ (2 - β) = η := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      rpow_sub_one_mul_rpow_k_sub hη (β := β) 2
  have h3 : η ^ (β - 1) = η * η ^ (β - 2) := by
    conv_lhs => rw [show β - 1 = 1 + (β - 2) by ring, Real.rpow_add hη, Real.rpow_one]
  rw [h1, mul_sub, h2, h3]
  ring

/-- Characterization of `IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (1 + η)`. -/
theorem isTopQuantileThreshold_one_add_eta_iff {P : Measure Ω} {G ξ : Ω → ℝ} {η β α : ℝ}
    (hη : 0 < η) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (1 + η) ↔
      α = η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) / (β - 2) := by
  rw [isTopQuantileThreshold_iff, uniformPower_tail_one_add_eta hη hβ hG hξ hIndep, eq_comm]

private lemma tendsto_eta_pow_mul_one_add_zero {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun η : ℝ ↦ η ^ (β - 2) * (1 + η) ^ (2 - β)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ ↦ η ^ (β - 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (β - 2) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun η : ℝ ↦ (1 + η) ^ (2 - β)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (2 - β)) (1 + 0) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))
    have hadd : ContinuousAt (fun η : ℝ ↦ (1 : ℝ) + η) 0 :=
      continuousAt_const.add continuousAt_id
    have h : Tendsto (fun η : ℝ ↦ (1 + η) ^ (2 - β)) (𝓝[>] 0) (𝓝 ((1 + 0) ^ (2 - β))) :=
      (hc.comp hadd).tendsto.mono_left nhdsWithin_le_nhds
    rw [add_zero, Real.one_rpow] at h
    exact h
  have h := h1.mul h2
  rw [zero_mul] at h
  exact h

/-- **Asymptotic quantile mass $\alpha(\eta)$ at $m = 1 + \eta$ (Lemma 24)**:
as $\eta \to 0^+$, $\alpha(\eta) / (\eta / (\beta - 2)) \to 1$. -/
theorem tendsto_uniformPower_alpha_one_add_eta {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {α : ℝ → ℝ} {β : ℝ} (hβ : 3 < β)
    (hG : ∀ᶠ η in 𝓝[>] 0, HasLaw (G η) (TauCeti.Probability.uniformMeasure 0 1) (P η))
    (hξ : ∀ᶠ η in 𝓝[>] 0, HasLaw (ξ η) (paretoMeasure η (β - 1)) (P η))
    (hIndep : ∀ᶠ η in 𝓝[>] 0, IndepFun (G η) (ξ η) (P η))
    (hα : ∀ᶠ η in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G η ω + ξ η ω) (P η) (α η) (1 + η)) :
    Tendsto (fun η : ℝ ↦ α η / (η / (β - 2))) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun η : ℝ ↦ 1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_eta_pow_mul_one_add_zero (by linarith : 2 < β))
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hG, hξ, hIndep, hα]
    with η (hη : 0 < η) hGη hξη hIndη hαη
  rw [(isTopQuantileThreshold_one_add_eta_iff hη hβ hGη hξη hIndη).mp hαη]
  have hβ₂ : β - 2 ≠ 0 := by linarith
  field_simp [hη.ne', hβ₂]

/-- **Conditioned moments at $m = 1 + \eta$ in terms of $\alpha$ (Lemma 25)**:
exact expressions for the five conditioned moments when $m = 1 + \eta$. -/
theorem condExpAbove_uniformPower_one_add_eta {P : Measure Ω} {G ξ : Ω → ℝ} {η β α : ℝ}
    (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (1 + η))
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    let M : Ω → ℝ := fun ω ↦ G ω + ξ ω
    condExpAbove ξ M P (1 + η) =
        (η ^ 2 / α) * ((β - 1) / (β - 2)) * ((1 - η ^ (β - 3) * (1 + η) ^ (3 - β)) / (β - 3)) ∧
      condExpAbove (fun ω ↦ ξ ω ^ 2) M P (1 + η) =
        (η ^ 3 / α) * ((β - 1) / (β - 3)) * ((1 - η ^ (β - 4) * (1 + η) ^ (4 - β)) / (β - 4)) ∧
      condExpAbove G M P (1 + η) =
        (η ^ (β - 1) / (α * (β - 2))) *
          (η ^ (2 - β) - (η ^ (3 - β) - (1 + η) ^ (3 - β)) / (β - 3)) ∧
      condExpAbove (fun ω ↦ G ω ^ 2) M P (1 + η) =
        (η ^ (β - 1) / (α * (β - 2))) *
          (η ^ (2 - β) - 2 * η ^ (3 - β) / (β - 3) +
            2 * (η ^ (4 - β) - (1 + η) ^ (4 - β)) / ((β - 3) * (β - 4))) ∧
      condExpAbove (fun ω ↦ G ω * ξ ω) M P (1 + η) =
        (η ^ (β - 1) / α) * ((β - 1) / ((β - 2) * (β - 3))) *
          (η ^ (3 - β) - (η ^ (4 - β) - (1 + η) ^ (4 - β)) / (β - 4)) := by
  obtain ⟨hξ1, hξ2, hG1, hG2, hGξ⟩ :=
    condExpAbove_uniformPower_ge hη hβ hβ4 le_rfl hα_pos hα hG hξ hIndep
  have h1 : (1 + η) - 1 = η := by ring
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hξ1, h1]
    have hp1 : η ^ (β - 1) * η ^ (3 - β) = η ^ 2 := by
      simpa only [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] using
        rpow_sub_one_mul_rpow_k_sub hη (β := β) 3
    have hp2 : η ^ (β - 1) = η ^ 2 * η ^ (β - 3) := by
      conv_lhs => rw [show β - 1 = (2 : ℕ) + (β - 3) by ring, Real.rpow_add hη, Real.rpow_natCast]
    calc
      η ^ (β - 1) / α * ((β - 1) / ((β - 2) * (β - 3))) * (η ^ (3 - β) - (1 + η) ^ (3 - β))
          = ((β - 1) / ((β - 2) * (β - 3) * α)) *
              (η ^ (β - 1) * η ^ (3 - β) - η ^ (β - 1) * (1 + η) ^ (3 - β)) := by
            field_simp [hα_pos.ne', hβ₂, hβ₃]
      _ = ((β - 1) / ((β - 2) * (β - 3) * α)) *
            (η ^ 2 - η ^ 2 * η ^ (β - 3) * (1 + η) ^ (3 - β)) := by rw [hp1, hp2]
      _ = (η ^ 2 / α) * ((β - 1) / (β - 2)) *
            ((1 - η ^ (β - 3) * (1 + η) ^ (3 - β)) / (β - 3)) := by
            field_simp [hα_pos.ne', hβ₂, hβ₃]
  · rw [hξ2, h1]
    have hp1 : η ^ (β - 1) * η ^ (4 - β) = η ^ 3 := by
      simpa only [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] using
        rpow_sub_one_mul_rpow_k_sub hη (β := β) 4
    have hp2 : η ^ (β - 1) = η ^ 3 * η ^ (β - 4) := by
      conv_lhs => rw [show β - 1 = (3 : ℕ) + (β - 4) by ring, Real.rpow_add hη, Real.rpow_natCast]
    calc
      η ^ (β - 1) / α * ((β - 1) / ((β - 3) * (β - 4))) * (η ^ (4 - β) - (1 + η) ^ (4 - β))
          = ((β - 1) / ((β - 3) * (β - 4) * α)) *
              (η ^ (β - 1) * η ^ (4 - β) - η ^ (β - 1) * (1 + η) ^ (4 - β)) := by
            field_simp [hα_pos.ne', hβ₃, hβ₄]
      _ = ((β - 1) / ((β - 3) * (β - 4) * α)) *
            (η ^ 3 - η ^ 3 * η ^ (β - 4) * (1 + η) ^ (4 - β)) := by rw [hp1, hp2]
      _ = (η ^ 3 / α) * ((β - 1) / (β - 3)) *
            ((1 - η ^ (β - 4) * (1 + η) ^ (4 - β)) / (β - 4)) := by
            field_simp [hα_pos.ne', hβ₃, hβ₄]
  · rw [hG1, h1]
  · rw [hG2, h1]
  · rw [hGξ, h1]

/-- **Simplified conditioned moments at $m = 1 + \eta$ (Lemma 26 & exact $(η, A)$ forms)**:
with $A = \eta^{\beta - 2} (1 + \eta)^{2 - \beta}$ and $Y = \eta - (1 + \eta) A$, gives the exact
closed-form moments (`appendix.tex`, lines 690–696) and polynomial variance/covariance identities.
-/
theorem condExpAbove_uniformPower_one_add_eta_eq {P : Measure Ω} {G ξ : Ω → ℝ} {η β α : ℝ}
    (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (1 + η))
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    let M : Ω → ℝ := fun ω ↦ G ω + ξ ω
    let A : ℝ := η ^ (β - 2) * (1 + η) ^ (2 - β)
    let Y : ℝ := η - (1 + η) * A
    condExpAbove ξ M P (1 + η) = ((β - 1) / (β - 3)) * (Y / (1 - A)) ∧
      condExpAbove (fun ω ↦ ξ ω ^ 2) M P (1 + η) =
        ((β - 1) * (β - 2) / ((β - 3) * (β - 4))) * ((η ^ 2 - (1 + η) ^ 2 * A) / (1 - A)) ∧
      condExpAbove G M P (1 + η) = (1 - η / (β - 3) + ((1 + η) / (β - 3)) * A) / (1 - A) ∧
      condExpAbove (fun ω ↦ G ω ^ 2) M P (1 + η) =
        (1 - 2 * η / (β - 3) + 2 * (η ^ 2 - (1 + η) ^ 2 * A) / ((β - 3) * (β - 4))) / (1 - A) ∧
      condExpAbove (fun ω ↦ G ω * ξ ω) M P (1 + η) =
        ((β - 1) / (β - 3)) * ((η - (η ^ 2 - (1 + η) ^ 2 * A) / (β - 4)) / (1 - A)) := by
  obtain ⟨hξ1, hξ2, hG1, hG2, hGξ⟩ :=
    condExpAbove_uniformPower_one_add_eta hη hβ hβ4 hα_pos hα hG hξ hIndep
  have hα_eq := (isTopQuantileThreshold_one_add_eta_iff hη hβ hG hξ hIndep).mp hα
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  have h1A : 1 - η ^ (β - 2) * (1 + η) ^ (2 - β) ≠ 0 :=
    sub_ne_zero.mpr (eta_pow_sub_two_mul_one_add_lt_one hη (by linarith)).ne'
  have hp2 : η ^ (β - 1) * η ^ (2 - β) = η := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      rpow_sub_one_mul_rpow_k_sub hη (β := β) 2
  have hp3 : η ^ (β - 1) * η ^ (3 - β) = η ^ 2 := by
    simpa only [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] using
      rpow_sub_one_mul_rpow_k_sub hη (β := β) 3
  have hp4 : η ^ (β - 1) * η ^ (4 - β) = η ^ 3 := by
    simpa only [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] using
      rpow_sub_one_mul_rpow_k_sub hη (β := β) 4
  have ha3 : η ^ (β - 3) * (1 + η) ^ (3 - β) * η =
      (1 + η) * (η ^ (β - 2) * (1 + η) ^ (2 - β)) := by
    have hη3 : η ^ (β - 3) * η = η ^ (β - 2) := by
      conv_rhs => rw [show β - 2 = (β - 3) + 1 by ring, Real.rpow_add hη, Real.rpow_one]
    have h1η3 : (1 + η) ^ (3 - β) = (1 + η) ^ (2 - β) * (1 + η) := by
      conv_lhs => rw [show 3 - β = (2 - β) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
    calc
      η ^ (β - 3) * (1 + η) ^ (3 - β) * η = (η ^ (β - 3) * η) * (1 + η) ^ (3 - β) := by ring
      _ = η ^ (β - 2) * ((1 + η) ^ (2 - β) * (1 + η)) := by rw [hη3, h1η3]
      _ = (1 + η) * (η ^ (β - 2) * (1 + η) ^ (2 - β)) := by ring
  have ha4 : η ^ (β - 4) * (1 + η) ^ (4 - β) * η ^ 2 =
      (1 + η) ^ 2 * (η ^ (β - 2) * (1 + η) ^ (2 - β)) := by
    have hη4 : η ^ (β - 4) * η ^ 2 = η ^ (β - 2) := by
      conv_rhs => rw [show β - 2 = (β - 4) + (2 : ℕ) by ring, Real.rpow_add hη, Real.rpow_natCast]
    have h1η4 : (1 + η) ^ (4 - β) = (1 + η) ^ (2 - β) * (1 + η) ^ 2 := by
      conv_lhs => rw [show 4 - β = (2 - β) + (2 : ℕ) by ring, Real.rpow_add (by linarith),
        Real.rpow_natCast]
    calc
      η ^ (β - 4) * (1 + η) ^ (4 - β) * η ^ 2 = (η ^ (β - 4) * η ^ 2) * (1 + η) ^ (4 - β) := by
        ring
      _ = η ^ (β - 2) * ((1 + η) ^ (2 - β) * (1 + η) ^ 2) := by rw [hη4, h1η4]
      _ = (1 + η) ^ 2 * (η ^ (β - 2) * (1 + η) ^ (2 - β)) := by ring
  have hb3 : η ^ (β - 1) * (1 + η) ^ (3 - β) =
      η * (1 + η) * (η ^ (β - 2) * (1 + η) ^ (2 - β)) := by
    have hη1 : η ^ (β - 1) = η * η ^ (β - 2) := by
      conv_lhs => rw [show β - 1 = 1 + (β - 2) by ring, Real.rpow_add hη, Real.rpow_one]
    have h1η3 : (1 + η) ^ (3 - β) = (1 + η) ^ (2 - β) * (1 + η) := by
      conv_lhs => rw [show 3 - β = (2 - β) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
    rw [hη1, h1η3]; ring
  have hb4 : η ^ (β - 1) * (1 + η) ^ (4 - β) =
      η * (1 + η) ^ 2 * (η ^ (β - 2) * (1 + η) ^ (2 - β)) := by
    have hη1 : η ^ (β - 1) = η * η ^ (β - 2) := by
      conv_lhs => rw [show β - 1 = 1 + (β - 2) by ring, Real.rpow_add hη, Real.rpow_one]
    have h1η4 : (1 + η) ^ (4 - β) = (1 + η) ^ (2 - β) * (1 + η) ^ 2 := by
      conv_lhs => rw [show 4 - β = (2 - β) + (2 : ℕ) by ring, Real.rpow_add (by linarith),
        Real.rpow_natCast]
    rw [hη1, h1η4]; ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hξ1, hα_eq]
    have hnum : η ^ 2 * (1 - η ^ (β - 3) * (1 + η) ^ (3 - β)) =
        η * (η - (1 + η) * (η ^ (β - 2) * (1 + η) ^ (2 - β))) := by
      linear_combination -η * ha3
    rw [show (η ^ 2 / (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) / (β - 2))) *
        ((β - 1) / (β - 2)) * ((1 - η ^ (β - 3) * (1 + η) ^ (3 - β)) / (β - 3)) =
        ((β - 1) / ((β - 3) * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)))) *
          (η ^ 2 * (1 - η ^ (β - 3) * (1 + η) ^ (3 - β)) / η) by field_simp [hη.ne', hβ₂, hβ₃, h1A],
      hnum]
    field_simp [hη.ne', hβ₃, h1A]
  · rw [hξ2, hα_eq]
    have hnum : η ^ 3 * (1 - η ^ (β - 4) * (1 + η) ^ (4 - β)) =
        η * (η ^ 2 - (1 + η) ^ 2 * (η ^ (β - 2) * (1 + η) ^ (2 - β))) := by
      linear_combination -η * ha4
    rw [show (η ^ 3 / (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) / (β - 2))) *
        ((β - 1) / (β - 3)) * ((1 - η ^ (β - 4) * (1 + η) ^ (4 - β)) / (β - 4)) =
        ((β - 1) * (β - 2) / ((β - 3) * (β - 4) * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)))) *
          (η ^ 3 * (1 - η ^ (β - 4) * (1 + η) ^ (4 - β)) / η) by
          field_simp [hη.ne', hβ₂, hβ₃, hβ₄, h1A],
      hnum]
    field_simp [hη.ne', hβ₃, hβ₄, h1A]
  · rw [hG1, hα_eq]
    calc
      η ^ (β - 1) / (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) / (β - 2) * (β - 2)) *
          (η ^ (2 - β) - (η ^ (3 - β) - (1 + η) ^ (3 - β)) / (β - 3))
          = (η ^ (β - 1) * η ^ (2 - β) -
              (η ^ (β - 1) * η ^ (3 - β) - η ^ (β - 1) * (1 + η) ^ (3 - β)) / (β - 3)) /
              (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β))) := by
            field_simp [hη.ne', hβ₂, hβ₃, h1A]
      _ = (η - (η ^ 2 - η * (1 + η) * (η ^ (β - 2) * (1 + η) ^ (2 - β))) / (β - 3)) /
            (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β))) := by rw [hp2, hp3, hb3]
      _ = (1 - η / (β - 3) + (1 + η) / (β - 3) * (η ^ (β - 2) * (1 + η) ^ (2 - β))) /
            (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) := by
            field_simp [hη.ne', hβ₃, h1A]; ring
  · rw [hG2, hα_eq]
    calc
      η ^ (β - 1) / (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) / (β - 2) * (β - 2)) *
          (η ^ (2 - β) - 2 * η ^ (3 - β) / (β - 3) +
            2 * (η ^ (4 - β) - (1 + η) ^ (4 - β)) / ((β - 3) * (β - 4)))
          = (η ^ (β - 1) * η ^ (2 - β) - 2 * (η ^ (β - 1) * η ^ (3 - β)) / (β - 3) +
              2 * (η ^ (β - 1) * η ^ (4 - β) - η ^ (β - 1) * (1 + η) ^ (4 - β)) /
                ((β - 3) * (β - 4))) /
              (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β))) := by
            field_simp [hη.ne', hβ₂, hβ₃, hβ₄, h1A]
      _ = (η - 2 * η ^ 2 / (β - 3) +
            2 * (η ^ 3 - η * (1 + η) ^ 2 * (η ^ (β - 2) * (1 + η) ^ (2 - β))) /
              ((β - 3) * (β - 4))) /
            (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β))) := by rw [hp2, hp3, hp4, hb4]
      _ = (1 - 2 * η / (β - 3) +
            2 * (η ^ 2 - (1 + η) ^ 2 * (η ^ (β - 2) * (1 + η) ^ (2 - β))) /
              ((β - 3) * (β - 4))) /
            (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) := by
            field_simp [hη.ne', hβ₃, hβ₄, h1A]
  · rw [hGξ, hα_eq]
    calc
      η ^ (β - 1) / (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)) / (β - 2)) *
          ((β - 1) / ((β - 2) * (β - 3))) *
          (η ^ (3 - β) - (η ^ (4 - β) - (1 + η) ^ (4 - β)) / (β - 4))
          = ((β - 1) / (β - 3)) *
              ((η ^ (β - 1) * η ^ (3 - β) -
                  (η ^ (β - 1) * η ^ (4 - β) - η ^ (β - 1) * (1 + η) ^ (4 - β)) / (β - 4)) /
                (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)))) := by
            field_simp [hη.ne', hβ₂, hβ₃, hβ₄, h1A]
      _ = ((β - 1) / (β - 3)) *
            ((η ^ 2 -
                (η ^ 3 - η * (1 + η) ^ 2 * (η ^ (β - 2) * (1 + η) ^ (2 - β))) / (β - 4)) /
              (η * (1 - η ^ (β - 2) * (1 + η) ^ (2 - β)))) := by rw [hp3, hp4, hb4]
      _ = (β - 1) / (β - 3) *
            ((η - (η ^ 2 - (1 + η) ^ 2 * (η ^ (β - 2) * (1 + η) ^ (2 - β))) / (β - 4)) /
              (1 - η ^ (β - 2) * (1 + η) ^ (2 - β))) := by
            field_simp [hη.ne', hβ₃, hβ₄, h1A]

private def oneAddEtaA (β η : ℝ) : ℝ := η ^ (β - 2) * (1 + η) ^ (2 - β)

private def oneAddEtaY (β η : ℝ) : ℝ := η - (1 + η) * oneAddEtaA β η

private def oneAddEtaD (β η : ℝ) : ℝ := (β - 3) ^ 2 * (β - 4) * (1 - oneAddEtaA β η) ^ 2

private lemma uniformPower_var_cov_one_add_eta_identities {P : Measure Ω} {G ξ : Ω → ℝ}
    {η β α : ℝ} (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (1 + η))
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    let M : Ω → ℝ := fun ω ↦ G ω + ξ ω
    condVarAbove G M P (1 + η) =
        (β - 2) * (oneAddEtaY β η ^ 2 - (β - 3) ^ 2 * oneAddEtaA β η) / oneAddEtaD β η ∧
      condVarAbove ξ M P (1 + η) =
        (β - 1) * (2 * oneAddEtaY β η ^ 2 - (β - 2) * (β - 3) * oneAddEtaA β η) /
          oneAddEtaD β η ∧
      condCovAbove G ξ M P (1 + η) =
        -(β - 1) * (oneAddEtaY β η ^ 2 - (β - 3) ^ 2 * oneAddEtaA β η) / oneAddEtaD β η ∧
      condCovAbove G M M P (1 + η) =
        -(oneAddEtaY β η ^ 2 - (β - 3) ^ 2 * oneAddEtaA β η) / oneAddEtaD β η ∧
      condVarAbove M M P (1 + η) =
        ((β - 2) * oneAddEtaY β η ^ 2 - 2 * (β - 3) * oneAddEtaA β η) / oneAddEtaD β η := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hG_mem : MemLp G 2 P := memLp_two_of_hasLaw_uniformMeasure hG
  have hξ_mem : MemLp ξ 2 P := memLp_two_of_hasLaw_paretoMeasure hη hβ hξ
  obtain ⟨hξ1, hξ2, hG1, hG2, hGξ⟩ :=
    condExpAbove_uniformPower_one_add_eta_eq hη hβ hβ4 hα_pos hα hG hξ hIndep
  change condExpAbove ξ (fun ω ↦ G ω + ξ ω) P (1 + η) =
      ((β - 1) / (β - 3)) * (oneAddEtaY β η / (1 - oneAddEtaA β η)) at hξ1
  change condExpAbove (fun ω ↦ ξ ω ^ 2) (fun ω ↦ G ω + ξ ω) P (1 + η) =
      ((β - 1) * (β - 2) / ((β - 3) * (β - 4))) *
        ((η ^ 2 - (1 + η) ^ 2 * oneAddEtaA β η) / (1 - oneAddEtaA β η)) at hξ2
  change condExpAbove G (fun ω ↦ G ω + ξ ω) P (1 + η) =
      (1 - η / (β - 3) + ((1 + η) / (β - 3)) * oneAddEtaA β η) / (1 - oneAddEtaA β η) at hG1
  change condExpAbove (fun ω ↦ G ω ^ 2) (fun ω ↦ G ω + ξ ω) P (1 + η) =
      (1 - 2 * η / (β - 3) +
        2 * (η ^ 2 - (1 + η) ^ 2 * oneAddEtaA β η) / ((β - 3) * (β - 4))) /
        (1 - oneAddEtaA β η) at hG2
  change condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P (1 + η) =
      ((β - 1) / (β - 3)) *
        ((η - (η ^ 2 - (1 + η) ^ 2 * oneAddEtaA β η) / (β - 4)) / (1 - oneAddEtaA β η)) at hGξ
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  have h1A : 1 - oneAddEtaA β η ≠ 0 :=
    sub_ne_zero.mpr (eta_pow_sub_two_mul_one_add_lt_one hη (by linarith)).ne'
  have hc : P {ω | 1 + η ≤ G ω + ξ ω} ≠ 0 := hα.measure_ne_zero hα_pos
  have hvG : condVarAbove G (fun ω ↦ G ω + ξ ω) P (1 + η) =
      (β - 2) * (oneAddEtaY β η ^ 2 - (β - 3) ^ 2 * oneAddEtaA β η) / oneAddEtaD β η := by
    rw [condVarAbove_eq_sub hc hG_mem, hG2, hG1]
    unfold oneAddEtaY oneAddEtaD
    field_simp [hβ₃, hβ₄, h1A]; ring
  have hvξ : condVarAbove ξ (fun ω ↦ G ω + ξ ω) P (1 + η) =
      (β - 1) * (2 * oneAddEtaY β η ^ 2 - (β - 2) * (β - 3) * oneAddEtaA β η) /
        oneAddEtaD β η := by
    rw [condVarAbove_eq_sub hc hξ_mem, hξ2, hξ1]
    unfold oneAddEtaY oneAddEtaD
    field_simp [hβ₃, hβ₄, h1A]; ring
  have hcGξ : condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P (1 + η) =
      -(β - 1) * (oneAddEtaY β η ^ 2 - (β - 3) ^ 2 * oneAddEtaA β η) / oneAddEtaD β η := by
    rw [condCovAbove_eq_sub hc hG_mem hξ_mem, hGξ, hG1, hξ1]
    unfold oneAddEtaY oneAddEtaD
    field_simp [hβ₃, hβ₄, h1A]; ring
  have _ : IsProbabilityMeasure (condMeasureAbove (fun ω ↦ G ω + ξ ω) P (1 + η)) :=
    isProbabilityMeasure_condMeasureAbove_of_threshold hα_pos hα
  have hGα := memLp_condMeasureAbove (M := fun ω ↦ G ω + ξ ω) (m := 1 + η) hG_mem
  have hξα := memLp_condMeasureAbove (M := fun ω ↦ G ω + ξ ω) (m := 1 + η) hξ_mem
  have hcGM : condCovAbove G (fun ω ↦ G ω + ξ ω) (fun ω ↦ G ω + ξ ω) P (1 + η) =
      condVarAbove G (fun ω ↦ G ω + ξ ω) P (1 + η) +
        condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P (1 + η) := by
    rw [condVarAbove_def, condCovAbove_def, condCovAbove_def]
    change cov[G, G + ξ; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (1 + η)] =
      Var[G; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (1 + η)] +
        cov[G, ξ; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (1 + η)]
    rw [covariance_add_right hGα hGα hξα, covariance_self hGα.aemeasurable]
  have hvM : condVarAbove (fun ω ↦ G ω + ξ ω) (fun ω ↦ G ω + ξ ω) P (1 + η) =
      condVarAbove G (fun ω ↦ G ω + ξ ω) P (1 + η) +
        condVarAbove ξ (fun ω ↦ G ω + ξ ω) P (1 + η) +
        2 * condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P (1 + η) := by
    rw [condVarAbove_def, condVarAbove_def, condVarAbove_def, condCovAbove_def]
    change Var[G + ξ; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (1 + η)] = _
    rw [variance_add hGα hξα]; ring
  refine ⟨hvG, hvξ, hcGξ, ?_, ?_⟩
  · rw [hcGM, hvG, hcGξ]; unfold oneAddEtaD; field_simp [hβ₃, hβ₄, h1A]; ring
  · rw [hvM, hvG, hvξ, hcGξ]; unfold oneAddEtaD; field_simp [hβ₃, hβ₄, h1A]; ring

private lemma tendsto_condCorrAbove_of_scaled {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {η s : ℝ → ℝ} {c_GM c_GG c_MM : ℝ}
    (hs_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < s ε) (hc_GG : 0 < c_GG) (hc_MM : 0 < c_MM)
    (hGM : Tendsto (fun ε ↦ condCovAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω)
      (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) / s ε) (𝓝[>] 0) (𝓝 c_GM))
    (hGG : Tendsto (fun ε ↦ condVarAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) / s ε)
      (𝓝[>] 0) (𝓝 c_GG))
    (hMM : Tendsto (fun ε ↦ condVarAbove (fun ω ↦ G ε ω + ξ ε ω)
      (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) / s ε) (𝓝[>] 0) (𝓝 c_MM)) :
    Tendsto (fun ε ↦ condCorrAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε))
      (𝓝[>] 0) (𝓝 (c_GM / (√c_GG * √c_MM))) := by
  have hdenom : 0 < √c_GG * √c_MM :=
    mul_pos (Real.sqrt_pos.mpr hc_GG) (Real.sqrt_pos.mpr hc_MM)
  have hdiv := hGM.div ((Real.continuous_sqrt.tendsto c_GG).comp hGG |>.mul
    ((Real.continuous_sqrt.tendsto c_MM).comp hMM)) hdenom.ne'
  refine hdiv.congr' ?_
  filter_upwards [hs_pos] with ε hs
  simp only [Pi.div_apply, Function.comp_apply, condCorrAbove_eq, condVarAbove_def,
    Real.sqrt_div (variance_nonneg _ _)]
  rw [div_mul_div_comm, Real.mul_self_sqrt hs.le, div_div_div_cancel_right₀ hs.ne']

private lemma tendsto_rpow_zero_of_pos {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦ x ^ γ) (𝓝[>] 0) (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto
  rw [Real.zero_rpow hγ.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_add_rpow_one (γ : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 + x) ^ γ) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ γ) (1 + 0) :=
    Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))
  have hadd : ContinuousAt (fun x : ℝ ↦ (1 : ℝ) + x) 0 :=
    continuousAt_const.add continuousAt_id
  have h : Tendsto (fun x : ℝ ↦ (1 + x) ^ γ) (𝓝[>] 0) (𝓝 ((1 + 0) ^ γ)) :=
    (hc.comp hadd).tendsto.mono_left nhdsWithin_le_nhds
  rw [add_zero, Real.one_rpow] at h
  exact h

private lemma tendsto_oneAddEtaA_zero {β : ℝ} (hβ : 2 < β) :
    Tendsto (oneAddEtaA β) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_zero_of_pos (by linarith : 0 < β - 2)).mul
    (tendsto_one_add_rpow_one (2 - β))
  rw [zero_mul] at h
  exact h

private lemma tendsto_oneAddEtaY_div_one {β : ℝ} (hβ : 3 < β) :
    Tendsto (fun x : ℝ ↦ oneAddEtaY β x / x) (𝓝[>] 0) (𝓝 1) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_rpow_zero_of_pos (by linarith : 0 < β - 3)).mul (tendsto_one_add_rpow_one (3 - β)))
  simpa only [mul_one, sub_zero] using hsub.congr' (by
    filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
    unfold oneAddEtaY oneAddEtaA
    have hp : x ^ (β - 2) = x * x ^ (β - 3) := by
      conv_lhs => rw [show β - 2 = 1 + (β - 3) by ring, Real.rpow_add hx, Real.rpow_one]
    have h1x : (1 + x) ^ (3 - β) = (1 + x) * (1 + x) ^ (2 - β) := by
      conv_lhs => rw [show 3 - β = 1 + (2 - β) by ring, Real.rpow_add (by linarith), Real.rpow_one]
    rw [hp, h1x]; field_simp [hx.ne'])

private lemma oneAddEta_gt_four_limits {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {η α : ℝ → ℝ} {β : ℝ} (hβ : 4 < β)
    (hη_within : Tendsto η (𝓝[>] 0) (𝓝[>] 0))
    (hG : ∀ᶠ ε in 𝓝[>] 0, HasLaw (G ε) (TauCeti.Probability.uniformMeasure 0 1) (P ε))
    (hξ : ∀ᶠ ε in 𝓝[>] 0, HasLaw (ξ ε) (paretoMeasure (η ε) (β - 1)) (P ε))
    (hIndep : ∀ᶠ ε in 𝓝[>] 0, IndepFun (G ε) (ξ ε) (P ε))
    (hα_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < α ε)
    (hα : ∀ᶠ ε in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ε ω + ξ ε ω) (P ε) (α ε) (1 + η ε)) :
    let M : ℝ → Ω → ℝ := fun ε ω ↦ G ε ω + ξ ε ω
    Tendsto (fun ε ↦ condVarAbove (ξ ε) (M ε) (P ε) (1 + η ε) / η ε ^ 2)
        (𝓝[>] 0) (𝓝 (2 * (β - 1) / ((β - 3) ^ 2 * (β - 4)))) ∧
      Tendsto (fun ε ↦ condVarAbove (G ε) (M ε) (P ε) (1 + η ε) / η ε ^ 2)
        (𝓝[>] 0) (𝓝 ((β - 2) / ((β - 3) ^ 2 * (β - 4)))) ∧
      Tendsto (fun ε ↦ condCovAbove (G ε) (ξ ε) (M ε) (P ε) (1 + η ε) / η ε ^ 2)
        (𝓝[>] 0) (𝓝 (-((β - 1) / ((β - 3) ^ 2 * (β - 4))))) ∧
      Tendsto (fun ε ↦ condCovAbove (G ε) (M ε) (M ε) (P ε) (1 + η ε) / η ε ^ 2)
        (𝓝[>] 0) (𝓝 (-(1 / ((β - 3) ^ 2 * (β - 4))))) ∧
      Tendsto (fun ε ↦ condVarAbove (M ε) (M ε) (P ε) (1 + η ε) / η ε ^ 2)
        (𝓝[>] 0) (𝓝 ((β - 2) / ((β - 3) ^ 2 * (β - 4)))) ∧
      Tendsto (fun ε ↦ condCorrAbove (G ε) (M ε) (P ε) (1 + η ε))
        (𝓝[>] 0) (𝓝 (-(1 / (β - 2)))) := by
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hβ₄ : 0 < β - 4 := by linarith
  have hA_div2 : Tendsto (fun ε ↦ oneAddEtaA β (η ε) / η ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ oneAddEtaA β x / x ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using ((tendsto_rpow_zero_of_pos hβ₄).mul
        (tendsto_one_add_rpow_one (2 - β))).congr' (by
          filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
          unfold oneAddEtaA
          have hp : x ^ (β - 2) = x ^ (β - 4) * x ^ 2 := by
            conv_lhs => rw [show β - 2 = (β - 4) + (2 : ℕ) by ring, Real.rpow_add hx,
              Real.rpow_natCast]
          rw [hp]; field_simp [hx.ne'])
    exact h0.comp hη_within
  have hY2_div : Tendsto (fun ε ↦ oneAddEtaY β (η ε) ^ 2 / η ε ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h := ((tendsto_oneAddEtaY_div_one (by linarith)).pow 2).comp hη_within
    simp only [div_pow, one_pow] at h
    exact h
  have hD_lim : Tendsto (fun ε ↦ oneAddEtaD β (η ε)) (𝓝[>] 0) (𝓝 ((β - 3) ^ 2 * (β - 4))) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_oneAddEtaA_zero (by linarith)).comp hη_within)).pow 2).const_mul
      ((β - 3) ^ 2 * (β - 4))
    rw [sub_zero, one_pow, mul_one] at h
    exact h
  have hD_ne : (β - 3) ^ 2 * (β - 4) ≠ 0 := by positivity
  have hQ1 : Tendsto (fun ε ↦
      (oneAddEtaY β (η ε) ^ 2 - (β - 3) ^ 2 * oneAddEtaA β (η ε)) / η ε ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_zero, sub_zero, sub_div, mul_div_assoc] using
      hY2_div.sub (hA_div2.const_mul ((β - 3) ^ 2))
  have hev : ∀ᶠ ε in 𝓝[>] 0,
      condVarAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        (β - 2) * (oneAddEtaY β (η ε) ^ 2 - (β - 3) ^ 2 * oneAddEtaA β (η ε)) /
          oneAddEtaD β (η ε) ∧
      condVarAbove (ξ ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        (β - 1) * (2 * oneAddEtaY β (η ε) ^ 2 - (β - 2) * (β - 3) * oneAddEtaA β (η ε)) /
          oneAddEtaD β (η ε) ∧
      condCovAbove (G ε) (ξ ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        -(β - 1) * (oneAddEtaY β (η ε) ^ 2 - (β - 3) ^ 2 * oneAddEtaA β (η ε)) /
          oneAddEtaD β (η ε) ∧
      condCovAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        -(oneAddEtaY β (η ε) ^ 2 - (β - 3) ^ 2 * oneAddEtaA β (η ε)) / oneAddEtaD β (η ε) ∧
      condVarAbove (fun ω ↦ G ε ω + ξ ε ω) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        ((β - 2) * oneAddEtaY β (η ε) ^ 2 - 2 * (β - 3) * oneAddEtaA β (η ε)) /
          oneAddEtaD β (η ε) := by
    filter_upwards [hη_within.eventually eventually_mem_nhdsWithin, hG, hξ, hIndep, hα_pos, hα]
      with ε (hηε : 0 < η ε) hGε hξε hIndε hαp hαε
    exact uniformPower_var_cov_one_add_eta_identities hηε (by linarith) hβ.ne' hαp hαε
      hGε hξε hIndε
  have hvarξ : Tendsto (fun ε ↦ condVarAbove (ξ ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) /
      η ε ^ 2) (𝓝[>] 0) (𝓝 (2 * (β - 1) / ((β - 3) ^ 2 * (β - 4)))) := by
    have h := (((hY2_div.const_mul 2).sub
      (hA_div2.const_mul ((β - 2) * (β - 3)))).const_mul (β - 1)).div hD_lim hD_ne
    have hval : (β - 1) * (2 * 1 - (β - 2) * (β - 3) * 0) / ((β - 3) ^ 2 * (β - 4)) =
        2 * (β - 1) / ((β - 3) ^ 2 * (β - 4)) := by ring
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.2.1]; ring)
  have hvarG : Tendsto (fun ε ↦ condVarAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) /
      η ε ^ 2) (𝓝[>] 0) (𝓝 ((β - 2) / ((β - 3) ^ 2 * (β - 4)))) := by
    have h := (hQ1.const_mul (β - 2)).div hD_lim hD_ne
    rw [mul_one] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.1]; ring)
  have hcovGξ : Tendsto (fun ε ↦ condCovAbove (G ε) (ξ ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) /
      η ε ^ 2) (𝓝[>] 0) (𝓝 (-((β - 1) / ((β - 3) ^ 2 * (β - 4))))) := by
    have h := (hQ1.const_mul (-(β - 1))).div hD_lim hD_ne
    have hval : -(β - 1) * 1 / ((β - 3) ^ 2 * (β - 4)) =
        -((β - 1) / ((β - 3) ^ 2 * (β - 4))) := by ring
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.2.2.1]; ring)
  have hcovGM : Tendsto (fun ε ↦ condCovAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω)
      (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) / η ε ^ 2)
      (𝓝[>] 0) (𝓝 (-(1 / ((β - 3) ^ 2 * (β - 4))))) := by
    have h := hQ1.neg.div hD_lim hD_ne
    have hval : -(1 : ℝ) / ((β - 3) ^ 2 * (β - 4)) = -(1 / ((β - 3) ^ 2 * (β - 4))) := by ring
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.2.2.2.1]; ring)
  have hvarM : Tendsto (fun ε ↦ condVarAbove (fun ω ↦ G ε ω + ξ ε ω)
      (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) / η ε ^ 2)
      (𝓝[>] 0) (𝓝 ((β - 2) / ((β - 3) ^ 2 * (β - 4)))) := by
    have h := ((hY2_div.const_mul (β - 2)).sub (hA_div2.const_mul (2 * (β - 3)))).div hD_lim hD_ne
    have hval : ((β - 2) * 1 - 2 * (β - 3) * 0) / ((β - 3) ^ 2 * (β - 4)) =
        (β - 2) / ((β - 3) ^ 2 * (β - 4)) := by ring
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.2.2.2.2]; ring)
  have hcorr := tendsto_condCorrAbove_of_scaled (s := fun ε ↦ η ε ^ 2)
    (hη_within.eventually eventually_mem_nhdsWithin |>.mono fun _ h ↦ sq_pos_of_pos h)
    (by positivity) (by positivity) hcovGM hvarG hvarM
  have hval : -(1 / ((β - 3) ^ 2 * (β - 4))) /
      (√((β - 2) / ((β - 3) ^ 2 * (β - 4))) * √((β - 2) / ((β - 3) ^ 2 * (β - 4)))) =
      -(1 / (β - 2)) := by
    rw [Real.mul_self_sqrt (by positivity)]; field_simp [hβ₂.ne', hβ₃.ne', hβ₄.ne']
  rw [hval] at hcorr
  exact ⟨hvarξ, hvarG, hcovGξ, hcovGM, hvarM, hcorr⟩

private lemma oneAddEta_lt_four_limits {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {η α : ℝ → ℝ} {β : ℝ} (hβ₃ : 3 < β) (hβ₄ : β < 4)
    (hη_within : Tendsto η (𝓝[>] 0) (𝓝[>] 0))
    (hG : ∀ᶠ ε in 𝓝[>] 0, HasLaw (G ε) (TauCeti.Probability.uniformMeasure 0 1) (P ε))
    (hξ : ∀ᶠ ε in 𝓝[>] 0, HasLaw (ξ ε) (paretoMeasure (η ε) (β - 1)) (P ε))
    (hIndep : ∀ᶠ ε in 𝓝[>] 0, IndepFun (G ε) (ξ ε) (P ε))
    (hα_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < α ε)
    (hα : ∀ᶠ ε in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ε ω + ξ ε ω) (P ε) (α ε) (1 + η ε)) :
    let M : ℝ → Ω → ℝ := fun ε ω ↦ G ε ω + ξ ε ω
    Tendsto (fun ε ↦ condVarAbove (ξ ε) (M ε) (P ε) (1 + η ε) / η ε ^ (β - 2))
        (𝓝[>] 0) (𝓝 ((β - 1) * (β - 2) / ((β - 3) * (4 - β)))) ∧
      Tendsto (fun ε ↦ condVarAbove (G ε) (M ε) (P ε) (1 + η ε) / η ε ^ (β - 2))
        (𝓝[>] 0) (𝓝 ((β - 2) / (4 - β))) ∧
      Tendsto (fun ε ↦ condCovAbove (G ε) (ξ ε) (M ε) (P ε) (1 + η ε) / η ε ^ (β - 2))
        (𝓝[>] 0) (𝓝 (-((β - 1) / (4 - β)))) ∧
      Tendsto (fun ε ↦ condCovAbove (G ε) (M ε) (M ε) (P ε) (1 + η ε) / η ε ^ (β - 2))
        (𝓝[>] 0) (𝓝 (-(1 / (4 - β)))) ∧
      Tendsto (fun ε ↦ condVarAbove (M ε) (M ε) (P ε) (1 + η ε) / η ε ^ (β - 2))
        (𝓝[>] 0) (𝓝 (2 / ((β - 3) * (4 - β)))) ∧
      Tendsto (fun ε ↦ condCorrAbove (G ε) (M ε) (P ε) (1 + η ε))
        (𝓝[>] 0) (𝓝 (-√((β - 3) / (2 * (β - 2))))) := by
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃' : 0 < β - 3 := by linarith
  have h4β : 0 < 4 - β := by linarith
  have hA_div : Tendsto (fun ε ↦ oneAddEtaA β (η ε) / η ε ^ (β - 2)) (𝓝[>] 0) (𝓝 1) := by
    refine ((tendsto_one_add_rpow_one (2 - β)).comp hη_within).congr' ?_
    filter_upwards [hη_within.eventually eventually_mem_nhdsWithin] with ε (hηε : 0 < η ε)
    unfold oneAddEtaA
    exact (mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hηε _).ne').symm
  have hY2_div : Tendsto (fun ε ↦ oneAddEtaY β (η ε) ^ 2 / η ε ^ (β - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ oneAddEtaY β x ^ 2 / x ^ (β - 2)) (𝓝[>] 0) (𝓝 0) := by
      have hm := (tendsto_rpow_zero_of_pos h4β).mul ((tendsto_oneAddEtaY_div_one hβ₃).pow 2)
      rw [one_pow, zero_mul] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
      have hp : x ^ (β - 2) = x ^ (β - 4) * x ^ 2 := by
        conv_lhs => rw [show β - 2 = (β - 4) + (2 : ℕ) by ring, Real.rpow_add hx,
          Real.rpow_natCast]
      have hne1 : x ^ (β - 4) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      have hinv : x ^ (4 - β) = (x ^ (β - 4))⁻¹ := by
        rw [show 4 - β = -(β - 4) by ring, Real.rpow_neg hx.le]
      rw [hp, hinv, div_pow]
      field_simp [hx.ne', hne1]
    exact h0.comp hη_within
  have hD_lim : Tendsto (fun ε ↦ -oneAddEtaD β (η ε)) (𝓝[>] 0) (𝓝 ((β - 3) ^ 2 * (4 - β))) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_oneAddEtaA_zero (by linarith)).comp hη_within)).pow 2).const_mul
      ((β - 3) ^ 2 * (4 - β))
    have h' : Tendsto (fun ε ↦ -oneAddEtaD β (η ε)) (𝓝[>] 0)
        (𝓝 (((β - 3) ^ 2 * (4 - β)) * (1 - 0) ^ 2)) :=
      h.congr' (by filter_upwards with ε; dsimp only [Function.comp_apply]; unfold oneAddEtaD; ring)
    rw [sub_zero, one_pow, mul_one] at h'
    exact h'
  have hD_ne : (β - 3) ^ 2 * (4 - β) ≠ 0 := by positivity
  have hQ1 : Tendsto (fun ε ↦
      ((β - 3) ^ 2 * oneAddEtaA β (η ε) - oneAddEtaY β (η ε) ^ 2) / η ε ^ (β - 2))
      (𝓝[>] 0) (𝓝 ((β - 3) ^ 2)) := by
    simpa only [mul_one, sub_zero, sub_div, mul_div_assoc] using
      (hA_div.const_mul ((β - 3) ^ 2)).sub hY2_div
  have hev : ∀ᶠ ε in 𝓝[>] 0,
      condVarAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        (β - 2) * ((β - 3) ^ 2 * oneAddEtaA β (η ε) - oneAddEtaY β (η ε) ^ 2) /
          (-oneAddEtaD β (η ε)) ∧
      condVarAbove (ξ ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        (β - 1) * ((β - 2) * (β - 3) * oneAddEtaA β (η ε) - 2 * oneAddEtaY β (η ε) ^ 2) /
          (-oneAddEtaD β (η ε)) ∧
      condCovAbove (G ε) (ξ ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        -(β - 1) * ((β - 3) ^ 2 * oneAddEtaA β (η ε) - oneAddEtaY β (η ε) ^ 2) /
          (-oneAddEtaD β (η ε)) ∧
      condCovAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        -((β - 3) ^ 2 * oneAddEtaA β (η ε) - oneAddEtaY β (η ε) ^ 2) / (-oneAddEtaD β (η ε)) ∧
      condVarAbove (fun ω ↦ G ε ω + ξ ε ω) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) =
        (2 * (β - 3) * oneAddEtaA β (η ε) - (β - 2) * oneAddEtaY β (η ε) ^ 2) /
          (-oneAddEtaD β (η ε)) := by
    filter_upwards [hη_within.eventually eventually_mem_nhdsWithin, hG, hξ, hIndep, hα_pos, hα]
      with ε (hηε : 0 < η ε) hGε hξε hIndε hαp hαε
    obtain ⟨h1, h2, h3, h4, h5⟩ := uniformPower_var_cov_one_add_eta_identities hηε (by linarith)
      hβ₄.ne hαp hαε hGε hξε hIndε
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h1, div_neg, ← neg_div]; congr 1; ring
    · rw [h2, div_neg, ← neg_div]; congr 1; ring
    · rw [h3, div_neg, ← neg_div]; congr 1; ring
    · rw [h4, div_neg, ← neg_div]; congr 1; ring
    · rw [h5, div_neg, ← neg_div]; congr 1; ring
  have hvarξ : Tendsto (fun ε ↦ condVarAbove (ξ ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) /
      η ε ^ (β - 2)) (𝓝[>] 0) (𝓝 ((β - 1) * (β - 2) / ((β - 3) * (4 - β)))) := by
    have h := (((hA_div.const_mul ((β - 2) * (β - 3))).sub
      (hY2_div.const_mul 2)).const_mul (β - 1)).div hD_lim hD_ne
    have hval : (β - 1) * ((β - 2) * (β - 3) * 1 - 2 * 0) / ((β - 3) ^ 2 * (4 - β)) =
        (β - 1) * (β - 2) / ((β - 3) * (4 - β)) := by field_simp [hβ₃'.ne', h4β.ne]; ring
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.2.1]; ring)
  have hvarG : Tendsto (fun ε ↦ condVarAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) /
      η ε ^ (β - 2)) (𝓝[>] 0) (𝓝 ((β - 2) / (4 - β))) := by
    have h := (hQ1.const_mul (β - 2)).div hD_lim hD_ne
    have hval : (β - 2) * (β - 3) ^ 2 / ((β - 3) ^ 2 * (4 - β)) = (β - 2) / (4 - β) := by
      field_simp [hβ₃'.ne', h4β.ne]
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.1]; ring)
  have hcovGξ : Tendsto (fun ε ↦ condCovAbove (G ε) (ξ ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) /
      η ε ^ (β - 2)) (𝓝[>] 0) (𝓝 (-((β - 1) / (4 - β)))) := by
    have h := (hQ1.const_mul (-(β - 1))).div hD_lim hD_ne
    have hval : -(β - 1) * (β - 3) ^ 2 / ((β - 3) ^ 2 * (4 - β)) = -((β - 1) / (4 - β)) := by
      field_simp [hβ₃'.ne', h4β.ne]
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.2.2.1]; ring)
  have hcovGM : Tendsto (fun ε ↦ condCovAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω)
      (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) / η ε ^ (β - 2))
      (𝓝[>] 0) (𝓝 (-(1 / (4 - β)))) := by
    have h := hQ1.neg.div hD_lim hD_ne
    have hval : -((β - 3) ^ 2) / ((β - 3) ^ 2 * (4 - β)) = -(1 / (4 - β)) := by
      field_simp [hβ₃'.ne', h4β.ne]
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.2.2.2.1]; ring)
  have hvarM : Tendsto (fun ε ↦ condVarAbove (fun ω ↦ G ε ω + ξ ε ω)
      (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε) / η ε ^ (β - 2))
      (𝓝[>] 0) (𝓝 (2 / ((β - 3) * (4 - β)))) := by
    have h := ((hA_div.const_mul (2 * (β - 3))).sub (hY2_div.const_mul (β - 2))).div hD_lim hD_ne
    have hval : (2 * (β - 3) * 1 - (β - 2) * 0) / ((β - 3) ^ 2 * (4 - β)) =
        2 / ((β - 3) * (4 - β)) := by field_simp [hβ₃'.ne', h4β.ne]; ring
    rw [hval] at h
    exact h.congr' (hev.mono fun ε hε ↦ by dsimp only [Pi.div_apply]; rw [hε.2.2.2.2]; ring)
  have hcorr := tendsto_condCorrAbove_of_scaled (s := fun ε ↦ η ε ^ (β - 2))
    (hη_within.eventually eventually_mem_nhdsWithin |>.mono fun _ h ↦ Real.rpow_pos_of_pos h _)
    (by positivity) (by positivity) hcovGM hvarG hvarM
  have hval : -(1 / (4 - β)) /
      (√((β - 2) / (4 - β)) * √(2 / ((β - 3) * (4 - β)))) =
      -√((β - 3) / (2 * (β - 2))) := by
    rw [Real.sqrt_div hβ₂.le, Real.sqrt_div (by norm_num), Real.sqrt_mul hβ₃'.le,
      Real.sqrt_div hβ₃'.le, Real.sqrt_mul (by norm_num)]
    have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2β : √(β - 2) ≠ 0 := (Real.sqrt_pos.mpr hβ₂).ne'
    have h3β : √(β - 3) ≠ 0 := (Real.sqrt_pos.mpr hβ₃').ne'
    have h4 : √(4 - β) ≠ 0 := (Real.sqrt_pos.mpr h4β).ne'
    field_simp [h4β.ne', h2, h2β, h3β, h4]
    rw [Real.sq_sqrt h4β.le]
  rw [hval] at hcorr
  exact ⟨hvarξ, hvarG, hcovGξ, hcovGM, hvarM, hcorr⟩

/-- **Asymptotics at $m = 1 + \eta$ for $\beta > 4$ (Lemma 27)**:
as $\eta \to 0^+$, the scaled conditioned variances and covariances converge to the exact
$\beta > 4$ limits and $\rho_{\alpha(\eta)} \to -\frac{1}{\beta - 2}$. -/
theorem uniformPower_one_add_eta_gt_four_asymptotic {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {α : ℝ → ℝ} {β : ℝ} (hβ : 4 < β)
    (hG : ∀ᶠ η in 𝓝[>] 0, HasLaw (G η) (TauCeti.Probability.uniformMeasure 0 1) (P η))
    (hξ : ∀ᶠ η in 𝓝[>] 0, HasLaw (ξ η) (paretoMeasure η (β - 1)) (P η))
    (hIndep : ∀ᶠ η in 𝓝[>] 0, IndepFun (G η) (ξ η) (P η))
    (hα_pos : ∀ᶠ η in 𝓝[>] 0, 0 < α η)
    (hα : ∀ᶠ η in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G η ω + ξ η ω) (P η) (α η) (1 + η)) :
    let M : ℝ → Ω → ℝ := fun η ω ↦ G η ω + ξ η ω
    Tendsto (fun η ↦ condVarAbove (ξ η) (M η) (P η) (1 + η) / η ^ 2)
        (𝓝[>] 0) (𝓝 (2 * (β - 1) / ((β - 3) ^ 2 * (β - 4)))) ∧
      Tendsto (fun η ↦ condVarAbove (G η) (M η) (P η) (1 + η) / η ^ 2)
        (𝓝[>] 0) (𝓝 ((β - 2) / ((β - 3) ^ 2 * (β - 4)))) ∧
      Tendsto (fun η ↦ condCovAbove (G η) (ξ η) (M η) (P η) (1 + η) / η ^ 2)
        (𝓝[>] 0) (𝓝 (-((β - 1) / ((β - 3) ^ 2 * (β - 4))))) ∧
      Tendsto (fun η ↦ condCovAbove (G η) (M η) (M η) (P η) (1 + η) / η ^ 2)
        (𝓝[>] 0) (𝓝 (-(1 / ((β - 3) ^ 2 * (β - 4))))) ∧
      Tendsto (fun η ↦ condVarAbove (M η) (M η) (P η) (1 + η) / η ^ 2)
        (𝓝[>] 0) (𝓝 ((β - 2) / ((β - 3) ^ 2 * (β - 4)))) ∧
      Tendsto (fun η ↦ condCorrAbove (G η) (M η) (P η) (1 + η))
        (𝓝[>] 0) (𝓝 (-(1 / (β - 2)))) :=
  oneAddEta_gt_four_limits hβ tendsto_id hG hξ hIndep hα_pos hα

/-- **Asymptotics at $m = 1 + \eta$ for $3 < \beta < 4$ (Lemma 28)**:
as $\eta \to 0^+$, the scaled conditioned variances and covariances converge to the exact
$3 < \beta < 4$ limits and $\rho_{\alpha(\eta)} \to -\sqrt{\frac{\beta - 3}{2(\beta - 2)}}$. -/
theorem uniformPower_one_add_eta_lt_four_asymptotic {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {α : ℝ → ℝ} {β : ℝ} (hβ₃ : 3 < β) (hβ₄ : β < 4)
    (hG : ∀ᶠ η in 𝓝[>] 0, HasLaw (G η) (TauCeti.Probability.uniformMeasure 0 1) (P η))
    (hξ : ∀ᶠ η in 𝓝[>] 0, HasLaw (ξ η) (paretoMeasure η (β - 1)) (P η))
    (hIndep : ∀ᶠ η in 𝓝[>] 0, IndepFun (G η) (ξ η) (P η))
    (hα_pos : ∀ᶠ η in 𝓝[>] 0, 0 < α η)
    (hα : ∀ᶠ η in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G η ω + ξ η ω) (P η) (α η) (1 + η)) :
    let M : ℝ → Ω → ℝ := fun η ω ↦ G η ω + ξ η ω
    Tendsto (fun η ↦ condVarAbove (ξ η) (M η) (P η) (1 + η) / η ^ (β - 2))
        (𝓝[>] 0) (𝓝 ((β - 1) * (β - 2) / ((β - 3) * (4 - β)))) ∧
      Tendsto (fun η ↦ condVarAbove (G η) (M η) (P η) (1 + η) / η ^ (β - 2))
        (𝓝[>] 0) (𝓝 ((β - 2) / (4 - β))) ∧
      Tendsto (fun η ↦ condCovAbove (G η) (ξ η) (M η) (P η) (1 + η) / η ^ (β - 2))
        (𝓝[>] 0) (𝓝 (-((β - 1) / (4 - β)))) ∧
      Tendsto (fun η ↦ condCovAbove (G η) (M η) (M η) (P η) (1 + η) / η ^ (β - 2))
        (𝓝[>] 0) (𝓝 (-(1 / (4 - β)))) ∧
      Tendsto (fun η ↦ condVarAbove (M η) (M η) (P η) (1 + η) / η ^ (β - 2))
        (𝓝[>] 0) (𝓝 (2 / ((β - 3) * (4 - β)))) ∧
      Tendsto (fun η ↦ condCorrAbove (G η) (M η) (P η) (1 + η))
        (𝓝[>] 0) (𝓝 (-√((β - 3) / (2 * (β - 2))))) :=
  oneAddEta_lt_four_limits hβ₃ hβ₄ tendsto_id hG hξ hIndep hα_pos hα

/-- **Theorem 4 (general scale $\eta(\varepsilon) \to 0^+$)**:
for any positive scale schedule $\eta(\varepsilon) \to 0^+$ with $m_{\alpha(\varepsilon)} =
1 + \eta(\varepsilon)$ ($\beta > 3$, $\beta \neq 4$), $\alpha(\varepsilon) / (\eta(\varepsilon) /
(\beta - 2)) \to 1$ and $\rho_{\alpha(\varepsilon)} \to \max\big(-\sqrt{\frac{\beta - 3}
{2(\beta - 2)}}, -\frac{1}{\beta - 2}\big)$ as $\varepsilon \to 0^+$. -/
theorem theorem_alpha_epsilon_uniform_power_general {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {η α : ℝ → ℝ} {β : ℝ} (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hη_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < η ε) (hη_lim : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hG : ∀ᶠ ε in 𝓝[>] 0, HasLaw (G ε) (TauCeti.Probability.uniformMeasure 0 1) (P ε))
    (hξ : ∀ᶠ ε in 𝓝[>] 0, HasLaw (ξ ε) (paretoMeasure (η ε) (β - 1)) (P ε))
    (hIndep : ∀ᶠ ε in 𝓝[>] 0, IndepFun (G ε) (ξ ε) (P ε))
    (hα : ∀ᶠ ε in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ε ω + ξ ε ω) (P ε) (α ε) (1 + η ε)) :
    Tendsto (fun ε : ℝ ↦ α ε / (η ε / (β - 2))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ ↦ condCorrAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (1 + η ε))
        (𝓝[>] 0) (𝓝 (max (-√((β - 3) / (2 * (β - 2)))) (-(1 / (β - 2))))) := by
  have hη_within : Tendsto η (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_lim hη_pos
  have hα_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < α ε := by
    filter_upwards [hη_pos, hG, hξ, hIndep, hα] with ε hηε hGε hξε hIndε hαε
    rw [(isTopQuantileThreshold_one_add_eta_iff hηε hβ hGε hξε hIndε).mp hαε]
    have hlt := eta_pow_sub_two_mul_one_add_lt_one hηε (by linarith : 2 < β)
    exact div_pos (mul_pos hηε (sub_pos.mpr hlt)) (by linarith)
  have hα_lim : Tendsto (fun ε : ℝ ↦ α ε / (η ε / (β - 2))) (𝓝[>] 0) (𝓝 1) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_oneAddEtaA_zero (by linarith : 2 < β))).comp hη_within
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hη_pos, hG, hξ, hIndep, hα] with ε hηε hGε hξε hIndε hαε
    dsimp only [Function.comp_apply, oneAddEtaA]
    rw [(isTopQuantileThreshold_one_add_eta_iff hηε hβ hGε hξε hIndε).mp hαε]
    have hβ₂ : β - 2 ≠ 0 := by linarith
    field_simp [hηε.ne', hβ₂]
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  refine ⟨hα_lim, ?_⟩
  rcases lt_or_gt_of_ne hβ4 with hβ_lt | hβ_gt
  · have hmax : max (-√((β - 3) / (2 * (β - 2)))) (-(1 / (β - 2))) =
        -√((β - 3) / (2 * (β - 2))) := by
      refine max_eq_left (neg_le_neg ?_)
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hdiff : (1 / (β - 2)) ^ 2 - (β - 3) / (2 * (β - 2)) =
          (β - 1) * (4 - β) / (2 * (β - 2) ^ 2) := by
        field_simp [hβ₂.ne']; ring
      have hpos : 0 < (β - 1) * (4 - β) / (2 * (β - 2) ^ 2) := by
        have : 0 < 4 - β := by linarith
        positivity
      linarith
    rw [hmax]
    exact (oneAddEta_lt_four_limits hβ hβ_lt hη_within hG hξ hIndep hα_pos hα).2.2.2.2.2
  · have hmax : max (-√((β - 3) / (2 * (β - 2)))) (-(1 / (β - 2))) = -(1 / (β - 2)) := by
      refine max_eq_right (neg_le_neg ?_)
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff : (β - 3) / (2 * (β - 2)) - (1 / (β - 2)) ^ 2 =
          (β - 1) * (β - 4) / (2 * (β - 2) ^ 2) := by
        field_simp [hβ₂.ne']; ring
      have hpos : 0 < (β - 1) * (β - 4) / (2 * (β - 2) ^ 2) := by
        have : 0 < β - 4 := by linarith
        positivity
      linarith
    rw [hmax]
    exact (oneAddEta_gt_four_limits hβ_gt hη_within hG hξ hIndep hα_pos hα).2.2.2.2.2

/-- **Theorem 4 (`\label{th:alpha_epsilon_uniform_power}`, `results.tex`, lines 77–81, repaired
$\alpha(\varepsilon)$ ratio)**: for $\eta(\varepsilon) = (\beta - 2) \sqrt{\frac{\beta - 3}
{\beta - 1}} \varepsilon$ and $m_{\alpha(\varepsilon)} = 1 + \eta(\varepsilon)$ ($\beta > 3$,
$\beta \neq 4$), $\alpha(\varepsilon) / \big(\sqrt{\frac{\beta - 3}{\beta - 1}} \varepsilon\big)
\to 1$ and $\rho_{\alpha(\varepsilon)} \to \max\big(-\sqrt{\frac{\beta - 3}{2(\beta - 2)}},
-\frac{1}{\beta - 2}\big)$ as $\varepsilon \to 0^+$. -/
theorem theorem_alpha_epsilon_uniform_power_repaired {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {α : ℝ → ℝ} {β : ℝ} (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hG : ∀ᶠ ε in 𝓝[>] 0, HasLaw (G ε) (TauCeti.Probability.uniformMeasure 0 1) (P ε))
    (hξ : ∀ᶠ ε in 𝓝[>] 0,
      HasLaw (ξ ε) (paretoMeasure ((β - 2) * √((β - 3) / (β - 1)) * ε) (β - 1)) (P ε))
    (hIndep : ∀ᶠ ε in 𝓝[>] 0, IndepFun (G ε) (ξ ε) (P ε))
    (hα : ∀ᶠ ε in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ε ω + ξ ε ω) (P ε) (α ε)
      (1 + (β - 2) * √((β - 3) / (β - 1)) * ε)) :
    Tendsto (fun ε : ℝ ↦ α ε / (√((β - 3) / (β - 1)) * ε)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ ↦ condCorrAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε)
        (1 + (β - 2) * √((β - 3) / (β - 1)) * ε))
        (𝓝[>] 0) (𝓝 (max (-√((β - 3) / (2 * (β - 2)))) (-(1 / (β - 2))))) := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  let η : ℝ → ℝ := fun ε ↦ (β - 2) * √((β - 3) / (β - 1)) * ε
  have hη_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < η ε :=
    eventually_mem_nhdsWithin.mono fun _ (hε : 0 < _) ↦ by dsimp only [η]; positivity
  have hη_lim : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := hid.const_mul ((β - 2) * √((β - 3) / (β - 1)))
    rw [mul_zero] at h
    exact h
  obtain ⟨h1, h2⟩ := theorem_alpha_epsilon_uniform_power_general hβ hβ4 hη_pos hη_lim hG hξ
    hIndep hα
  refine ⟨h1.congr' ?_, h2⟩
  filter_upwards with ε
  dsimp only [η]
  congr 1
  field_simp [hβ₂.ne']

/-- **Theorem 4 under exact variance calibration** ($\eta(\varepsilon) = (\beta - 2)
\sqrt{\frac{\beta - 3}{\beta - 1}} \frac{\varepsilon}{\sqrt{12}}$):
$\alpha(\varepsilon) / \big(\sqrt{\frac{\beta - 3}{12(\beta - 1)}} \varepsilon\big) \to 1$ and
$\rho_{\alpha(\varepsilon)} \to \max\big(-\sqrt{\frac{\beta - 3}{2(\beta - 2)}},
-\frac{1}{\beta - 2}\big)$ as $\varepsilon \to 0^+$. -/
theorem theorem_alpha_epsilon_uniform_power_calibrated {P : ℝ → Measure Ω} {G ξ : ℝ → Ω → ℝ}
    {α : ℝ → ℝ} {β : ℝ} (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hG : ∀ᶠ ε in 𝓝[>] 0, HasLaw (G ε) (TauCeti.Probability.uniformMeasure 0 1) (P ε))
    (hξ : ∀ᶠ ε in 𝓝[>] 0,
      HasLaw (ξ ε) (paretoMeasure ((β - 2) * √((β - 3) / (β - 1)) * (ε / √12)) (β - 1)) (P ε))
    (hIndep : ∀ᶠ ε in 𝓝[>] 0, IndepFun (G ε) (ξ ε) (P ε))
    (hα : ∀ᶠ ε in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ε ω + ξ ε ω) (P ε) (α ε)
      (1 + (β - 2) * √((β - 3) / (β - 1)) * (ε / √12))) :
    Tendsto (fun ε : ℝ ↦ α ε / (√((β - 3) / (12 * (β - 1))) * ε)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ ↦ condCorrAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε)
        (1 + (β - 2) * √((β - 3) / (β - 1)) * (ε / √12)))
        (𝓝[>] 0) (𝓝 (max (-√((β - 3) / (2 * (β - 2)))) (-(1 / (β - 2))))) := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  let η : ℝ → ℝ := fun ε ↦ (β - 2) * √((β - 3) / (β - 1)) * (ε / √12)
  have hη_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < η ε :=
    eventually_mem_nhdsWithin.mono fun _ (hε : 0 < _) ↦ by dsimp only [η]; positivity
  have hη_lim : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun ε : ℝ ↦ ε / √12) (𝓝[>] 0) (𝓝 0) := by
      have h := hid.div_const √12
      rw [zero_div] at h
      exact h
    have h := h0.const_mul ((β - 2) * √((β - 3) / (β - 1)))
    rw [mul_zero] at h
    exact h
  obtain ⟨h1, h2⟩ := theorem_alpha_epsilon_uniform_power_general hβ hβ4 hη_pos hη_lim hG hξ
    hIndep hα
  refine ⟨h1.congr' ?_, h2⟩
  filter_upwards with ε
  dsimp only [η]
  congr 1
  have h12 : √12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs1 : √(β - 1) ≠ 0 := (Real.sqrt_pos.mpr hβ₁).ne'
  rw [Real.sqrt_div hβ₃.le (β - 1), Real.sqrt_div hβ₃.le (12 * (β - 1)),
    Real.sqrt_mul (by norm_num)]
  field_simp [hβ₂.ne', h12, hs1]

end TurningThreshold

/-! ### 6. Canonical Product Realization, Threshold Existence, and Errata Counterexamples -/

section CanonicalRealizationAndErrata

/-- Canonical product probability measure $\mathrm{Uniform}(0, 1) \otimes \mathrm{Pareto}(\eta,
\beta - 1)$ on $\mathbb{R} \times \mathbb{R}$. -/
def canonicalUniformPowerMeasure (η β : ℝ) : Measure (ℝ × ℝ) :=
  canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1) (paretoMeasure η (β - 1))

/-- Definitional unfolding of `canonicalUniformPowerMeasure`. -/
theorem canonicalUniformPowerMeasure_def (η β : ℝ) :
    canonicalUniformPowerMeasure η β =
      canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1) (paretoMeasure η (β - 1)) :=
  rfl

/-- `canonicalUniformPowerMeasure η β` is a probability measure whenever `0 < η` and `1 < β`. -/
instance instIsProbabilityMeasureCanonicalUniformPowerMeasure (η β : ℝ)
    [Fact (0 < η)] [Fact (1 < β)] :
    IsProbabilityMeasure (canonicalUniformPowerMeasure η β) := by
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure Fact.out (by linarith [Fact.out (p := 1 < β)])
  exact inferInstanceAs (IsProbabilityMeasure (canonicalModelMeasure _ _))

/-- Under `canonicalUniformPowerMeasure η β`, `canonicalGoal` has law `uniformMeasure 0 1`. -/
theorem hasLaw_canonicalGoal_uniformPower {η β : ℝ} (hη : 0 < η) (hβ : 1 < β) :
    HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1)
      (canonicalUniformPowerMeasure η β) := by
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  exact hasLaw_canonicalGoal _ _

/-- Under `canonicalUniformPowerMeasure η β`, `canonicalNoise` has law `paretoMeasure η (β - 1)`. -/
theorem hasLaw_canonicalNoise_uniformPower {η β : ℝ} (hη : 0 < η) (hβ : 1 < β) :
    HasLaw canonicalNoise (paretoMeasure η (β - 1))
      (canonicalUniformPowerMeasure η β) := by
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  exact hasLaw_canonicalNoise _ _

/-- Under `canonicalUniformPowerMeasure η β`, `canonicalGoal` and `canonicalNoise` are
independent. -/
theorem indepFun_canonical_uniformPower {η β : ℝ} (hη : 0 < η) (hβ : 1 < β) :
    IndepFun canonicalGoal canonicalNoise (canonicalUniformPowerMeasure η β) := by
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  exact indepFun_canonicalGoal_canonicalNoise _ _

/-- **Existence of top-$\alpha$ quantile thresholds**: for every $\alpha \in (0, 1)$, $\eta > 0$,
and $\beta > 3$, there exists a threshold $m \ge \eta$ with
`IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m`. -/
theorem exists_topQuantileThreshold_uniformPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G ξ : Ω → ℝ} {η β α : ℝ} (hη : 0 < η) (hβ : 3 < β)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    ∃ m : ℝ, η ≤ m ∧ IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m := by
  let T : ℝ → ℝ := fun m ↦ P.real {ω | m ≤ G ω + ξ ω}
  have hT_eta : T η = 1 := by
    dsimp only [T]
    rw [uniformPower_tail_mid hη hβ le_rfl (by linarith) hG hξ hIndep]
    have hpow : η ^ (β - 1) * η ^ (2 - β) = η := by
      rw [← Real.rpow_add hη, show β - 1 + (2 - β) = (1 : ℝ) by ring, Real.rpow_one]
    rw [hpow]
    ring
  have hcont_mid : ContinuousOn T (Set.Icc η (1 + η)) := by
    let f₁ : ℝ → ℝ := fun m ↦ 1 - (m - η) + (η - η ^ (β - 1) * m ^ (2 - β)) / (β - 2)
    have hf₁ : ContinuousOn f₁ (Set.Icc η (1 + η)) := by
      refine ((continuousOn_const.sub (continuousOn_id.sub continuousOn_const)).add ?_)
      refine ((continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_id.rpow_const fun m hm ↦ Or.inl (by dsimp; linarith [hm.1])))).div_const _)
    exact hf₁.congr fun m hm ↦ uniformPower_tail_mid hη hβ hm.1 hm.2 hG hξ hIndep
  have hcont_ge : ContinuousOn T (Set.Ici (1 + η)) := by
    let f₂ : ℝ → ℝ := fun m ↦ η ^ (β - 1) * ((m - 1) ^ (2 - β) - m ^ (2 - β)) / (β - 2)
    have hf₂ : ContinuousOn f₂ (Set.Ici (1 + η)) := by
      refine (continuousOn_const.mul ?_).div_const _
      exact ((continuousOn_id.sub continuousOn_const).rpow_const
        fun m hm ↦ Or.inl (by dsimp; linarith [Set.mem_Ici.mp hm])).sub
        (continuousOn_id.rpow_const fun m hm ↦ Or.inl (by dsimp; linarith [Set.mem_Ici.mp hm]))
    exact hf₂.congr fun m hm ↦ uniformPower_tail_ge_eq hη hβ hm hG hξ hIndep
  have hcont_Ici : ContinuousOn T (Set.Ici η) := by
    rw [← Set.Icc_union_Ici_eq_Ici (by linarith : η ≤ 1 + η)]
    exact hcont_mid.union_of_isClosed hcont_ge isClosed_Icc isClosed_Ici
  have hT_lim : Tendsto T atTop (𝓝 0) := by
    have hβ₂ : 0 < β - 2 := by linarith
    have h1 : Tendsto (fun m : ℝ ↦ (m - 1) ^ (2 - β)) atTop (𝓝 0) := by
      have hc : (fun m : ℝ ↦ (m - 1) ^ (2 - β)) = (fun m : ℝ ↦ (m - 1) ^ (-(β - 2))) := by
        ext m; congr 1; ring
      rw [hc]
      exact (tendsto_rpow_neg_atTop hβ₂).comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have h2 : Tendsto (fun m : ℝ ↦ m ^ (2 - β)) atTop (𝓝 0) := by
      have hc : (fun m : ℝ ↦ m ^ (2 - β)) = (fun m : ℝ ↦ m ^ (-(β - 2))) := by
        ext m; congr 1; ring
      rw [hc]
      exact tendsto_rpow_neg_atTop hβ₂
    have hlim : Tendsto (fun m : ℝ ↦ η ^ (β - 1) * ((m - 1) ^ (2 - β) - m ^ (2 - β)) / (β - 2))
        atTop (𝓝 0) := by
      simpa only [sub_zero, mul_zero, zero_div] using
        ((h1.sub h2).const_mul (η ^ (β - 1))).div_const (β - 2)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 + η)] with m hm
    exact (uniformPower_tail_ge_eq hη hβ hm hG hξ hIndep).symm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hT_lim).2 α hα₀)
  let M₀ : ℝ := max N (η + 1)
  have hM₀_gt : η < M₀ := by linarith [le_max_right N (η + 1)]
  have hM₀_lt : T M₀ < α := hN M₀ (le_max_left N (η + 1))
  have hmem : α ∈ Set.Icc (T M₀) (T η) := ⟨hM₀_lt.le, by rw [hT_eta]; exact hα₁.le⟩
  obtain ⟨m, hm_Icc, hm_eq⟩ := intermediate_value_Icc' hM₀_gt.le
    (hcont_Ici.mono (Set.Icc_subset_Ici_self)) hmem
  exact ⟨m, hm_Icc.1, hm_eq⟩

/-- **Joint intended-domain inhabitation of Theorem 4 on the canonical product model**:
for any $\beta > 3$ ($\beta \neq 4$), setting $\eta(\varepsilon) = (\beta - 2)
\sqrt{\frac{\beta - 3}{\beta - 1}} \varepsilon$ on `canonicalUniformPowerMeasure (η ε) β` with
$\alpha(\varepsilon) = \mathbb{P}_{\eta(\varepsilon)}[G + \xi \ge 1 + \eta(\varepsilon)]$
satisfies `IsTopQuantileThreshold` for every $\varepsilon > 0$ and achieves both limits of
Theorem 4 unconditionally. -/
theorem theorem_alpha_epsilon_uniformPower_canonical {β : ℝ} (hβ : 3 < β) (hβ4 : β ≠ 4) :
    let η : ℝ → ℝ := fun ε ↦ (β - 2) * √((β - 3) / (β - 1)) * ε
    let P : ℝ → Measure (ℝ × ℝ) := fun ε ↦ canonicalUniformPowerMeasure (η ε) β
    let α : ℝ → ℝ := fun ε ↦
      (P ε).real {ω | 1 + η ε ≤ canonicalGoal ω + canonicalNoise ω}
    (∀ ε : ℝ, 0 < ε →
      IsTopQuantileThreshold (fun ω ↦ canonicalGoal ω + canonicalNoise ω) (P ε) (α ε) (1 + η ε)) ∧
      Tendsto (fun ε : ℝ ↦ α ε / (√((β - 3) / (β - 1)) * ε)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ ↦ condCorrAbove canonicalGoal
        (fun ω ↦ canonicalGoal ω + canonicalNoise ω) (P ε) (1 + η ε))
        (𝓝[>] 0) (𝓝 (max (-√((β - 3) / (2 * (β - 2)))) (-(1 / (β - 2))))) := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  let η : ℝ → ℝ := fun ε ↦ (β - 2) * √((β - 3) / (β - 1)) * ε
  have hη_pos : ∀ ε : ℝ, 0 < ε → 0 < η ε := fun ε hε ↦ by dsimp only [η]; positivity
  have hG : ∀ᶠ ε in 𝓝[>] 0,
      HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1)
        (canonicalUniformPowerMeasure (η ε) β) :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      hasLaw_canonicalGoal_uniformPower (hη_pos ε hε) (by linarith)
  have hξ : ∀ᶠ ε in 𝓝[>] 0,
      HasLaw canonicalNoise (paretoMeasure (η ε) (β - 1))
        (canonicalUniformPowerMeasure (η ε) β) :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      hasLaw_canonicalNoise_uniformPower (hη_pos ε hε) (by linarith)
  have hInd : ∀ᶠ ε in 𝓝[>] 0,
      IndepFun canonicalGoal canonicalNoise (canonicalUniformPowerMeasure (η ε) β) :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      indepFun_canonical_uniformPower (hη_pos ε hε) (by linarith)
  have hα : ∀ᶠ ε in 𝓝[>] 0,
      IsTopQuantileThreshold (fun ω ↦ canonicalGoal ω + canonicalNoise ω)
        (canonicalUniformPowerMeasure (η ε) β)
        ((canonicalUniformPowerMeasure (η ε) β).real
          {ω | 1 + η ε ≤ canonicalGoal ω + canonicalNoise ω}) (1 + η ε) :=
    Eventually.of_forall fun _ ↦ rfl
  obtain ⟨h1, h2⟩ := theorem_alpha_epsilon_uniform_power_repaired hβ hβ4 hG hξ hInd hα
  exact ⟨fun _ _ ↦ rfl, h1, h2⟩

/-- **Erratum 1a counterexample (`results.tex`, line 64)**: at $\beta = 5$ and $\varepsilon = 1$,
the scale $\eta = (5 - 2)\sqrt{(5 - 3)/(5 - 1)} \cdot 1 = 3 / \sqrt{2}$ yields
$\mathrm{noiseToSignalSq}(G, \xi, P) = 12 \neq 1^2$ (and $\eta = (5 - 2)\sqrt{(5 - 3)/(5 - 1)}
\sqrt{12} = 3\sqrt{6}$ yields $144 \neq 1^2$). -/
theorem uniformPower_line64_noiseToSignalSq_ne :
    let η : ℝ := (5 - 2) * √((5 - 3) / (5 - 1)) * 1
    noiseToSignalSq canonicalGoal canonicalNoise (canonicalUniformPowerMeasure η 5) ≠ 1 ^ 2 := by
  dsimp only
  have hη : 0 < (5 - 2) * √((5 - 3) / (5 - 1)) * 1 := by positivity
  have hG := hasLaw_canonicalGoal_uniformPower hη (by norm_num : (1 : ℝ) < 5)
  have hξ := hasLaw_canonicalNoise_uniformPower hη (by norm_num : (1 : ℝ) < 5)
  have hvar := (uniformPower_variance_noise_eq (ε := 1) zero_lt_one (by norm_num : (3 : ℝ) < 5)
    hG hξ).2
  rw [hvar]
  norm_num

/-- **Erratum 1b counterexample (`results.tex`, line 79)**: at $\beta = 5$ with $\eta(\varepsilon) =
3\sqrt{2/4}\,\varepsilon$ and $\alpha(\varepsilon) = \mathbb{P}_{\eta(\varepsilon)}[G + \xi \ge
1 + \eta(\varepsilon)]$, the ratio $\alpha(\varepsilon) / (\sqrt{(5 - 1)/(5 - 3)}\,\varepsilon) =
\alpha(\varepsilon) / (\sqrt{2}\,\varepsilon)$ converges to $1 / 2 \neq 1$ as $\varepsilon \to 0^+$.
-/
theorem uniformPower_alpha_epsilon_line79_ne :
    let β : ℝ := 5
    let η : ℝ → ℝ := fun ε ↦ (β - 2) * √((β - 3) / (β - 1)) * ε
    let P : ℝ → Measure (ℝ × ℝ) := fun ε ↦ canonicalUniformPowerMeasure (η ε) β
    let α : ℝ → ℝ := fun ε ↦
      (P ε).real {ω | 1 + η ε ≤ canonicalGoal ω + canonicalNoise ω}
    Tendsto (fun ε : ℝ ↦ α ε / (√((β - 1) / (β - 3)) * ε)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hrep := (theorem_alpha_epsilon_uniformPower_canonical (by norm_num : (3 : ℝ) < 5)
    (by norm_num : (5 : ℝ) ≠ 4)).2.1
  have hmul := hrep.const_mul (1 / 2 : ℝ)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs4 : √4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show ((5 : ℝ) - 3) / (5 - 1) = 2 / 4 by norm_num,
    show ((5 : ℝ) - 1) / (5 - 3) = 2 by norm_num,
    Real.sqrt_div (by norm_num), hs4]
  field_simp [hε.ne', h2ne]

/-- **Erratum 1c counterexample (`appendix.tex`, line 539)**: at $\beta = 5$, $\eta = 1$, and
$\alpha = 1 / 2048$, the intermediate bound $b = 1 + (\eta^{\beta - 1} / ((\beta - 1)\alpha))^{1 /
(\beta - 2)}$ equals $9$, and $\mathbb{P}[G + \xi \ge 9] = \frac{1}{3}(8^{-3} - 9^{-3}) =
\frac{217}{1119744} < \frac{1}{2048} = \alpha$, falsifying the claimed inequality
$\mathbb{P}[G + \xi \ge b] \ge \alpha$ when $(\beta - 2)^{-1}$ is written in place of
$(\beta - 1)^{-1}$. -/
theorem uniformPower_appendix_line539_bound_false :
    let β : ℝ := 5
    let η : ℝ := 1
    let α : ℝ := 1 / 2048
    let b : ℝ := 1 + (η ^ (β - 1) / ((β - 1) * α)) ^ (1 / (β - 2))
    (canonicalUniformPowerMeasure η β).real
      {ω | b ≤ canonicalGoal ω + canonicalNoise ω} < α := by
  dsimp only
  have hb_eq :
      1 + ((1 : ℝ) ^ ((5 : ℝ) - 1) / ((5 - 1) * (1 / 2048))) ^ (1 / ((5 : ℝ) - 2)) = 9 := by
    have h512 : (1 : ℝ) ^ ((5 : ℝ) - 1) / ((5 - 1) * (1 / 2048)) = (8 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h512, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (↑(3 : ℕ) : ℝ) * (1 / ((5 : ℝ) - 2)) = 1 by norm_num, Real.rpow_one]
    norm_num
  rw [hb_eq]
  have hG := hasLaw_canonicalGoal_uniformPower zero_lt_one (by norm_num : (1 : ℝ) < 5)
  have hξ := hasLaw_canonicalNoise_uniformPower zero_lt_one (by norm_num : (1 : ℝ) < 5)
  have hInd := indepFun_canonical_uniformPower zero_lt_one (by norm_num : (1 : ℝ) < 5)
  rw [uniformPower_tail_ge_eq zero_lt_one (by norm_num : (3 : ℝ) < 5) (by norm_num) hG hξ hInd]
  have h8 : ((9 : ℝ) - 1) ^ ((2 : ℝ) - 5) = ((8 : ℝ) ^ (3 : ℕ))⁻¹ := by
    rw [show (9 : ℝ) - 1 = 8 by norm_num, show (2 : ℝ) - 5 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have h9 : (9 : ℝ) ^ ((2 : ℝ) - 5) = ((9 : ℝ) ^ (3 : ℕ))⁻¹ := by
    rw [show (2 : ℝ) - 5 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
  rw [h8, h9]
  norm_num

end CanonicalRealizationAndErrata

end Papers.arxiv_2410_09638
