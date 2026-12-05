module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_00852.Defs
public import Papers.arxiv_2406_00852.TikhonovRates
public import Papers.arxiv_2406_00852.TimeRescaling

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inverse-Linear Time-Rescaled Tikhonov Schedules and Anchored Monotone Operator Flows

Sharp repaired convergence rates and strong convergence for the inverse-linear regularization
$\delta(s) = \alpha / s$ with general $\beta(s)$ and specialization $\beta(s) = s^p$ ($p > -1$),
counterexamples refuting the unmultiplied velocity rates and $\alpha - 2$ threshold slip in
`main.tex` (Section 2.2 `\label{thm:beta:alpha:small}`),
and full transfer of strong convergence and sharp rates to the anchored Tikhonov dynamical system
$$\dot{y}(s) + \beta(s) M(y(s)) + \delta(s)(y(s) - v) = 0, \qquad y(s_0) = y_0,$$
including the arbitrary-Hilbert-space generalization of the Suh–Park–Ryu Halpern continuous flow
(`arXiv:2406.00852`, `main.tex`, Sections 2.2–2.3).

## Main declarations

- **Inverse-linear regularization $\delta(s) = \alpha / s$ and elasticity index transfer**:
  `isRescaledTikhonovReg_alpha_div_s`, `deltaRatio_alpha_div_s_eq`,
  `one_lt_deltaInfIndex_alpha_div_s_iff`, `deltaIndex_alpha_div_s_eq_one_iff`,
  `deltaIndex_alpha_div_s_between_neg_one_and_one_iff`,
  `rescaledTikhonov_alpha_div_s_rates_and_tendsto`,
  `betaIndex_rpow`, `rescaledTikhonov_rpow_beta_alpha_div_s_rates_and_tendsto`.
- **Counterexamples for the inverse-linear corollary**:
  `rescaledTikhonov_alpha_div_s_supercritical_vel_counterexample`,
  `rescaledTikhonov_alpha_div_s_subcritical_vel_counterexample`,
  `rescaledTikhonov_alpha_div_s_threshold_vel_counterexample`.
- **Anchored Tikhonov monotone operator flow and Suh–Park–Ryu specialization**:
  `anchoredTikhonov_tendsto_zero_and_nearestPointProj`,
  `anchoredTikhonov_rates_and_tendsto_of_deltaIndex`,
  `anchoredTikhonov_alpha_div_s_rates_and_tendsto`,
  `anchoredTikhonov_suh_park_ryu_alpha_div_t`,
  `anchoredTikhonov_suh_park_ryu_alpha_div_rpow`,
  `anchoredTikhonov_lp_nat_two_nonvacuity_witness`.

## Source correspondence

Anchored to `main.tex`:

- `\label{beta:alpha:small:der}`, `\label{thm:beta:alpha:small}`, and $\beta(s) = s^p$
  (lines 1159–1216): `deltaRatio_alpha_div_s_eq`, index equivalences,
  `isRescaledTikhonovReg_alpha_div_s`, `rescaledTikhonov_alpha_div_s_rates_and_tendsto`,
  `betaIndex_rpow`, and `rescaledTikhonov_rpow_beta_alpha_div_s_rates_and_tendsto`.
- `\label{sec:anchor}`, `\label{Halpern:x=y-v}`, `\label{Halpern:ds}`, `\label{Halpern:Au}`,
  `\label{paper:ryu}` (lines 1218–1255):
  `anchoredTikhonov_tendsto_zero_and_nearestPointProj`,
  `anchoredTikhonov_rates_and_tendsto_of_deltaIndex`,
  `anchoredTikhonov_alpha_div_s_rates_and_tendsto`,
  `anchoredTikhonov_suh_park_ryu_alpha_div_t`, and
  `anchoredTikhonov_suh_park_ryu_alpha_div_rpow`.

See `README.md#formalization-notes` for notes on Corollary 2.16
(`rescaledTikhonov_alpha_div_s_rates_and_tendsto`,
`rescaledTikhonov_rpow_beta_alpha_div_s_rates_and_tendsto`, and the accompanying counterexamples).
-/

public section

namespace Papers.arxiv_2406_00852

open Asymptotics Filter MeasureTheory MonotoneEquation Set
open scoped Topology InnerProductSpace NNReal ENNReal

/-! ### Section 1: Inverse-Linear Schedule $\delta(s) = \alpha / s$ and Elasticity Indices -/

section AlphaDivSSchedule

/-- Regularity verification `IsRescaledTikhonovReg s₀ β (fun s ↦ α / s)` under $s_0 > 0$,
$\alpha > 0$, $\beta \in C^1([s_0, +\infty); \mathbb{R}_{++})$, $\frac{1}{s\beta(s)} \to 0$, and
$\int_{s_0}^{+\infty} \beta(s)\,ds = +\infty$. -/
theorem isRescaledTikhonovReg_alpha_div_s {s₀ α : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀))
    (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hlim_sβ : Tendsto (fun s ↦ 1 / (s * β s)) atTop (𝓝 0))
    (hdiv_β : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    IsRescaledTikhonovReg s₀ β (fun s ↦ α / s) := by
  obtain ⟨hδ_reg, _, _, _⟩ := isTikhonovReg_alpha_div_t hs₀ hα
  obtain ⟨hδ_cd, hδ_pos, _, hδ_div⟩ := isTikhonovReg_iff.mp hδ_reg
  have hzero_ratio : Tendsto (fun s ↦ (α / s) / β s) atTop (𝓝 0) := by
    have hmul : Tendsto (fun s ↦ α * (1 / (s * β s))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim_sβ.const_mul α
    exact hmul.congr fun s ↦ by ring
  exact isRescaledTikhonovReg_iff.mpr
    ⟨hβ_cd, hδ_cd, hβ_pos, hδ_pos, hzero_ratio, hδ_div, hdiv_β⟩

/-- Pointwise logarithmic-derivative identity for $\delta(s) = \alpha / s$:
$\frac{1}{\delta(s)}\bigl(\frac{\dot{\beta}(s)}{\beta(s)} - \frac{\dot{\delta}(s)}{\delta(s)}\bigr)
= \frac{1}{\alpha}\bigl(\frac{s\dot{\beta}(s)}{\beta(s)} + 1\bigr)$ for every $s \ge s_0$. -/
theorem deltaRatio_alpha_div_s_eq {s₀ α : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hβ_pos : ∀ s ≥ s₀, 0 < β s) {s : ℝ} (hs : s₀ ≤ s) :
    (derivWithin β (Set.Ici s₀) s / β s -
        derivWithin (fun u ↦ α / u) (Set.Ici s₀) s / (α / s)) / (α / s) =
      (s * derivWithin β (Set.Ici s₀) s / β s + 1) / α := by
  have hs_pos : 0 < s := hs₀.trans_le hs
  have hd_δ : derivWithin (fun u ↦ α / u) (Set.Ici s₀) s = -α / s ^ 2 := by
    have hd : HasDerivWithinAt (fun u ↦ α / u) (-α / s ^ 2) (Set.Ici s₀) s :=
      (((hasDerivAt_const s α).div (hasDerivAt_id s) hs_pos.ne').congr_deriv
        (by simp)).hasDerivWithinAt
    exact hd.derivWithin (uniqueDiffOn_Ici s₀ s hs)
  rw [hd_δ]
  field_simp [hs_pos.ne', hα.ne', (hβ_pos s hs).ne']
  ring

private lemma deltaInfIndex_alpha_div_s_eq_sInf {s₀ α : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hβ_pos : ∀ s ≥ s₀, 0 < β s) :
    deltaInfIndex s₀ β (fun s ↦ α / s) =
      sInf ((fun s ↦ (((s * derivWithin β (Set.Ici s₀) s / β s + 1) / α : ℝ) : EReal)) ''
        Set.Ici s₀) := by
  rw [deltaInfIndex_def]
  congr 1
  exact Set.image_congr fun s hs ↦
    congrArg (fun r : ℝ ↦ (r : EReal)) (deltaRatio_alpha_div_s_eq hs₀ hα hβ_pos hs)

private lemma deltaSupIndex_alpha_div_s_eq_sSup {s₀ α : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hβ_pos : ∀ s ≥ s₀, 0 < β s) :
    deltaSupIndex s₀ β (fun s ↦ α / s) =
      sSup ((fun s ↦ (((s * derivWithin β (Set.Ici s₀) s / β s + 1) / α : ℝ) : EReal)) ''
        Set.Ici s₀) := by
  rw [deltaSupIndex_def]
  congr 1
  exact Set.image_congr fun s hs ↦
    congrArg (fun r : ℝ ↦ (r : EReal)) (deltaRatio_alpha_div_s_eq hs₀ hα hβ_pos hs)

/-- Exact threshold equivalence $1 < \delta_i \iff \alpha - 1 < \beta_i$ for $\delta(s) =
\alpha / s$. -/
theorem one_lt_deltaInfIndex_alpha_div_s_iff {s₀ α : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hβ_pos : ∀ s ≥ s₀, 0 < β s) :
    (1 : EReal) < deltaInfIndex s₀ β (fun s ↦ α / s) ↔
      ((α - 1 : ℝ) : EReal) < betaInfIndex s₀ β := by
  rw [deltaInfIndex_alpha_div_s_eq_sInf hs₀ hα hβ_pos, betaInfIndex_def]
  constructor
  · intro h
    obtain ⟨r, hr, hle⟩ := exists_gt_forall_ge_of_coe_lt_sInf_Ici (c := 1) (by simpa using h)
    have hcoe_lt : ((α - 1 : ℝ) : EReal) < ((α * r - 1 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by nlinarith)
    refine hcoe_lt.trans_le (le_sInf ?_)
    rintro _ ⟨s, hs, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hs_le := hle s hs
    have hr1 : α * r ≤ s * derivWithin β (Set.Ici s₀) s / β s + 1 := by
      rw [le_div_iff₀ hα] at hs_le; linarith
    linarith
  · intro h
    obtain ⟨r, hr, hle⟩ := exists_gt_forall_ge_of_coe_lt_sInf_Ici h
    have hcoe_lt : (1 : EReal) < (((r + 1) / α : ℝ) : EReal) := by
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff, lt_div_iff₀ hα]; linarith
    refine hcoe_lt.trans_le (le_sInf ?_)
    rintro _ ⟨s, hs, rfl⟩
    rw [EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right (by linarith [hle s hs]) hα.le

/-- Exact threshold equivalence $\delta_i = \delta_s = 1 \iff \beta_i = \beta_s = \alpha - 1$ for
$\delta(s) = \alpha / s$. -/
theorem deltaIndex_alpha_div_s_eq_one_iff {s₀ α : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hβ_pos : ∀ s ≥ s₀, 0 < β s) :
    (deltaInfIndex s₀ β (fun s ↦ α / s) = (1 : EReal) ∧
        deltaSupIndex s₀ β (fun s ↦ α / s) = (1 : EReal)) ↔
      (betaInfIndex s₀ β = ((α - 1 : ℝ) : EReal) ∧
        betaSupIndex s₀ β = ((α - 1 : ℝ) : EReal)) := by
  rw [deltaInfIndex_alpha_div_s_eq_sInf hs₀ hα hβ_pos,
    deltaSupIndex_alpha_div_s_eq_sSup hs₀ hα hβ_pos, betaInfIndex_def, betaSupIndex_def,
    ← EReal.coe_one, sInf_eq_coe_and_sSup_eq_coe_Ici_iff, sInf_eq_coe_and_sSup_eq_coe_Ici_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [div_eq_one_iff_eq hα.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact threshold equivalence $-1 < \delta_i \wedge \delta_s < 1 \iff -1 - \alpha < \beta_i
\wedge \beta_s < \alpha - 1$ for $\delta(s) = \alpha / s$. -/
theorem deltaIndex_alpha_div_s_between_neg_one_and_one_iff {s₀ α : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hβ_pos : ∀ s ≥ s₀, 0 < β s) :
    ((-1 : EReal) < deltaInfIndex s₀ β (fun s ↦ α / s) ∧
        deltaSupIndex s₀ β (fun s ↦ α / s) < (1 : EReal)) ↔
      (((-1 - α : ℝ) : EReal) < betaInfIndex s₀ β ∧
        betaSupIndex s₀ β < ((α - 1 : ℝ) : EReal)) := by
  rw [deltaInfIndex_alpha_div_s_eq_sInf hs₀ hα hβ_pos,
    deltaSupIndex_alpha_div_s_eq_sSup hs₀ hα hβ_pos, betaInfIndex_def, betaSupIndex_def]
  constructor
  · rintro ⟨hlow, hhigh⟩
    obtain ⟨r₁, hr₁, hle₁⟩ := exists_gt_forall_ge_of_coe_lt_sInf_Ici (c := -1) (by simpa using hlow)
    obtain ⟨r₂, hr₂, hle₂⟩ := exists_lt_forall_le_of_sSup_Ici_lt_coe (c := 1) (by simpa using hhigh)
    refine ⟨?_, ?_⟩
    · have hcoe_lt : ((-1 - α : ℝ) : EReal) < ((α * r₁ - 1 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by nlinarith)
      refine hcoe_lt.trans_le (le_sInf ?_)
      rintro _ ⟨s, hs, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have hs_le := hle₁ s hs
      rw [le_div_iff₀ hα] at hs_le
      linarith
    · have hcoe_lt : ((α * r₂ - 1 : ℝ) : EReal) < ((α - 1 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by nlinarith)
      refine (sSup_le ?_).trans_lt hcoe_lt
      rintro _ ⟨s, hs, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have hs_le := hle₂ s hs
      rw [div_le_iff₀ hα] at hs_le
      linarith
  · rintro ⟨hlow, hhigh⟩
    obtain ⟨r₁, hr₁, hle₁⟩ := exists_gt_forall_ge_of_coe_lt_sInf_Ici hlow
    obtain ⟨r₂, hr₂, hle₂⟩ := exists_lt_forall_le_of_sSup_Ici_lt_coe hhigh
    refine ⟨?_, ?_⟩
    · have hcoe_lt : (-1 : EReal) < (((r₁ + 1) / α : ℝ) : EReal) := by
        rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff, lt_div_iff₀ hα]
        linarith
      refine hcoe_lt.trans_le (le_sInf ?_)
      rintro _ ⟨s, hs, rfl⟩
      rw [EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right (by linarith [hle₁ s hs]) hα.le
    · have hcoe_lt : (((r₂ + 1) / α : ℝ) : EReal) < (1 : EReal) := by
        rw [← EReal.coe_one, EReal.coe_lt_coe_iff, div_lt_one hα]
        linarith
      refine (sSup_le ?_).trans_lt hcoe_lt
      rintro _ ⟨s, hs, rfl⟩
      rw [EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right (by linarith [hle₂ s hs]) hα.le

/-- **Sharp repaired inverse-linear rescaled rates**: for $s_0 > 0$, $\alpha > 0$, $\beta \in C^1$
strictly positive on $[s_0, +\infty)$ satisfying $1 / (s \beta(s)) \to 0$ and
$\int_{s_0}^{+\infty} \beta = +\infty$, and any solution $z$ of
$\dot{z}(s) + \beta(s) M(z(s)) + \frac{\alpha}{s} z(s) = 0$:
1. if $\alpha - 1 < \beta_i$ or $\beta_i = \beta_s = \alpha - 1$, then
   $\|\dot{z}(s)\| = \mathcal{O}(\beta(s) / s^\alpha)$ and
   $\|M(z(s))\| = \mathcal{O}(1 / s^\alpha)$;
2. if $-1 - \alpha < \beta_i \le \beta_s < \alpha - 1$, then
   $\|\dot{z}(s)\| = \mathcal{O}(1 / s)$ and $\|M(z(s))\| = \mathcal{O}(1 / (s \beta(s)))$;
3. $z(s) \to \pi_{\mathrm{zer}\,M}(0)$ strongly as $s \to +\infty$. -/
theorem rescaledTikhonov_alpha_div_s_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β : ℝ → ℝ} {s₀ α : ℝ} {z₀ : H} {z : ℝ → H}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hlim_sβ : Tendsto (fun s ↦ 1 / (s * β s)) atTop (𝓝 0))
    (hdiv_β : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop)
    (hz : IsRescaledTikhonovSol M β (fun s ↦ α / s) s₀ z₀ z)
    (hidx : ((α - 1 : ℝ) : EReal) < betaInfIndex s₀ β ∨
      (((-1 - α : ℝ) : EReal) < betaInfIndex s₀ β ∧
        betaSupIndex s₀ β < ((α - 1 : ℝ) : EReal)) ∨
      (betaInfIndex s₀ β = ((α - 1 : ℝ) : EReal) ∧
        betaSupIndex s₀ β = ((α - 1 : ℝ) : EReal))) :
    ((((α - 1 : ℝ) : EReal) < betaInfIndex s₀ β ∨
        (betaInfIndex s₀ β = ((α - 1 : ℝ) : EReal) ∧
          betaSupIndex s₀ β = ((α - 1 : ℝ) : EReal))) →
      (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ β s / s ^ α) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ 1 / s ^ α)) ∧
    ((((-1 - α : ℝ) : EReal) < betaInfIndex s₀ β ∧
        betaSupIndex s₀ β < ((α - 1 : ℝ) : EReal)) →
      (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ 1 / (s * β s))) ∧
    Tendsto z atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  have hreg := isRescaledTikhonovReg_alpha_div_s hs₀ hα hβ_cd hβ_pos hlim_sβ hdiv_β
  obtain ⟨_, hγ_eq, _, _⟩ := isTikhonovReg_alpha_div_t hs₀ hα
  have h1_iff := one_lt_deltaInfIndex_alpha_div_s_iff hs₀ hα hβ_pos
  have heq_iff := deltaIndex_alpha_div_s_eq_one_iff hs₀ hα hβ_pos
  have hbet_iff := deltaIndex_alpha_div_s_between_neg_one_and_one_iff hs₀ hα hβ_pos
  have hidx_δ : (1 : EReal) < deltaInfIndex s₀ β (fun s ↦ α / s) ∨
      ((-1 : EReal) < deltaInfIndex s₀ β (fun s ↦ α / s) ∧
        deltaSupIndex s₀ β (fun s ↦ α / s) < (1 : EReal)) ∨
      (deltaInfIndex s₀ β (fun s ↦ α / s) = (1 : EReal) ∧
        deltaSupIndex s₀ β (fun s ↦ α / s) = (1 : EReal)) := by
    rcases hidx with h | h | h
    · exact Or.inl (h1_iff.mpr h)
    · exact Or.inr (Or.inl (hbet_iff.mpr h))
    · exact Or.inr (Or.inr (heq_iff.mpr h))
  obtain ⟨h1, h2, htend⟩ :=
    rescaledTikhonov_rates_and_tendsto_of_deltaIndex hM hcont hne hreg hz hidx_δ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, htend⟩
  · have h' : (1 : EReal) < deltaInfIndex s₀ β (fun s ↦ α / s) ∨
        (deltaInfIndex s₀ β (fun s ↦ α / s) = (1 : EReal) ∧
          deltaSupIndex s₀ β (fun s ↦ α / s) = (1 : EReal)) := by
      rcases h with h | h
      · exact Or.inl (h1_iff.mpr h)
      · exact Or.inr (heq_iff.mpr h)
    obtain ⟨hv, hm⟩ := h1 h'
    have hγ_inv : (fun s ↦ (tikhonovGamma s₀ (fun u ↦ α / u) s)⁻¹) =O[atTop]
        (fun s ↦ 1 / s ^ α) := by
      refine IsBigO.of_bound (s₀ ^ α) ?_
      filter_upwards [eventually_ge_atTop s₀] with s hs
      have hs_pos : 0 < s := hs₀.trans_le hs
      rw [hγ_eq s hs, Real.div_rpow hs_pos.le hs₀.le, inv_div]
      rw [Real.norm_of_nonneg
          (div_nonneg (Real.rpow_nonneg hs₀.le _) (Real.rpow_nonneg hs_pos.le _)),
        Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg hs_pos.le _))]
      exact le_of_eq (by ring)
    have hβγ : (fun s ↦ β s / tikhonovGamma s₀ (fun u ↦ α / u) s) =O[atTop]
        (fun s ↦ β s / s ^ α) := by
      refine IsBigO.of_bound (s₀ ^ α) ?_
      filter_upwards [eventually_ge_atTop s₀] with s hs
      have hs_pos : 0 < s := hs₀.trans_le hs
      rw [hγ_eq s hs, Real.div_rpow hs_pos.le hs₀.le, div_div_eq_mul_div]
      rw [Real.norm_of_nonneg
          (div_nonneg (mul_nonneg (hβ_pos s hs).le (Real.rpow_nonneg hs₀.le _))
            (Real.rpow_nonneg hs_pos.le _)),
        Real.norm_of_nonneg (div_nonneg (hβ_pos s hs).le (Real.rpow_nonneg hs_pos.le _))]
      exact le_of_eq (by ring)
    exact ⟨hv.trans hβγ, hm.trans hγ_inv⟩
  · obtain ⟨hv, hm⟩ := h2 (hbet_iff.mpr h)
    have hδ_O : (fun s ↦ α / s) =O[atTop] (fun s ↦ 1 / s) := by
      refine IsBigO.of_bound α ?_
      filter_upwards [eventually_ge_atTop s₀] with s hs
      have hs_pos : 0 < s := hs₀.trans_le hs
      rw [Real.norm_of_nonneg (div_nonneg hα.le hs_pos.le),
        Real.norm_of_nonneg (div_nonneg zero_le_one hs_pos.le)]
      exact le_of_eq (by ring)
    have hδβ_O : (fun s ↦ (α / s) / β s) =O[atTop] (fun s ↦ 1 / (s * β s)) := by
      refine IsBigO.of_bound α ?_
      filter_upwards [eventually_ge_atTop s₀] with s hs
      have hs_pos : 0 < s := hs₀.trans_le hs
      rw [Real.norm_of_nonneg (div_nonneg (div_nonneg hα.le hs_pos.le) (hβ_pos s hs).le),
        Real.norm_of_nonneg (div_nonneg zero_le_one (mul_pos hs_pos (hβ_pos s hs)).le)]
      exact le_of_eq (by ring)
    exact ⟨hv.trans hδ_O, hm.trans hδβ_O⟩

/-- Exact elasticity indices $\beta_i = \beta_s = p$ for $\beta(s) = s^p$ on $[s_0, +\infty)$
with $s_0 > 0$. -/
theorem betaIndex_rpow {s₀ p : ℝ} (hs₀ : 0 < s₀) :
    betaInfIndex s₀ (fun s ↦ s ^ p) = (p : EReal) ∧
      betaSupIndex s₀ (fun s ↦ s ^ p) = (p : EReal) := by
  have hpt : ∀ s ≥ s₀, s * derivWithin (fun u ↦ u ^ p) (Set.Ici s₀) s / s ^ p = p := by
    intro s hs
    have hs_pos : 0 < s := hs₀.trans_le hs
    have hd : derivWithin (fun u ↦ u ^ p) (Set.Ici s₀) s = p * s ^ (p - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici s₀ s hs)
    rw [hd, Real.rpow_sub hs_pos, Real.rpow_one]
    field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hs_pos p).ne']
  obtain ⟨hinf, hsup⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hpt
  exact ⟨by simpa only [betaInfIndex_def] using hinf, by simpa only [betaSupIndex_def] using hsup⟩

/-- **Sharp power-law specialization $\beta(s) = s^p$ ($p > -1$)** for $\delta(s) = \alpha / s$:
for $s_0 > 0$, $\alpha > 0$, and $p > -1$, any solution $z$ of
$\dot{z}(s) + s^p M(z(s)) + \frac{\alpha}{s} z(s) = 0$ satisfies
$\|\dot{z}(s)\| = \mathcal{O}(1 / s^{\min\{\alpha - p, 1\}})$,
$\|M(z(s))\| = \mathcal{O}(1 / s^{\min\{\alpha, p + 1\}})$, and
$z(s) \to \pi_{\mathrm{zer}\,M}(0)$ strongly as $s \to +\infty$. -/
theorem rescaledTikhonov_rpow_beta_alpha_div_s_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {s₀ α p : ℝ} {z₀ : H} {z : ℝ → H}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hp : -1 < p)
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hz : IsRescaledTikhonovSol M (fun s ↦ s ^ p) (fun s ↦ α / s) s₀ z₀ z) :
    (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s ^ min (α - p) 1) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ 1 / s ^ min α (p + 1)) ∧
      Tendsto z atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  have hp1_pos : 0 < p + 1 := by linarith
  have hβ_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ p) (Set.Ici s₀) :=
    contDiffOn_id.rpow_const_of_ne fun s hs ↦ (hs₀.trans_le hs).ne'
  have hβ_pos : ∀ s ≥ s₀, 0 < s ^ p := fun s hs ↦ Real.rpow_pos_of_pos (hs₀.trans_le hs) p
  have hlim_sβ : Tendsto (fun s : ℝ ↦ 1 / (s * s ^ p)) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop hp1_pos).congr' ?_
    filter_upwards [eventually_ge_atTop s₀] with s hs
    have hs_pos : 0 < s := hs₀.trans_le hs
    rw [Real.rpow_neg hs_pos.le, Real.rpow_add hs_pos, Real.rpow_one, one_div, mul_comm]
  have hdiv_β : Tendsto (fun s ↦ ∫ u in s₀..s, u ^ p) atTop atTop := by
    have hev : (fun s ↦ ∫ u in s₀..s, u ^ p) =ᶠ[atTop]
        fun s ↦ (s ^ (p + 1) - s₀ ^ (p + 1)) / (p + 1) := by
      filter_upwards [eventually_ge_atTop s₀] with s hs
      have hcont_pow : ContinuousOn (fun u : ℝ ↦ u ^ (p + 1) / (p + 1)) (uIcc s₀ s) := by
        rw [uIcc_of_le hs]
        refine (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ ?_).div_const _
        exact Or.inl (hs₀.trans_le hu.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_pow (fun u hu ↦ ?_)
        ((hβ_cd.continuousOn.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)
          ).intervalIntegrable)]
      · ring
      · rw [min_eq_left hs] at hu
        have hu_pos : 0 < u := hs₀.trans_le hu.1.le
        have hd : HasDerivAt (fun r : ℝ ↦ r ^ (p + 1)) ((p + 1) * u ^ (p + 1 - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
        refine ((hd.div_const (p + 1)).congr_deriv ?_).hasDerivWithinAt
        have hsub : p + 1 - 1 = p := by ring
        rw [hsub, mul_div_cancel_left₀ _ hp1_pos.ne']
    rw [tendsto_congr' hev]
    exact (((tendsto_rpow_atTop hp1_pos).atTop_add
      (tendsto_const_nhds (x := -(s₀ ^ (p + 1))))).atTop_mul_const
      (inv_pos.mpr hp1_pos)).congr fun s ↦ by ring
  obtain ⟨hinf, hsup⟩ := betaIndex_rpow (p := p) hs₀
  have hlow : ((-1 - α : ℝ) : EReal) < betaInfIndex s₀ (fun s ↦ s ^ p) := by
    rw [hinf, EReal.coe_lt_coe_iff]; linarith
  have hidx : ((α - 1 : ℝ) : EReal) < betaInfIndex s₀ (fun s ↦ s ^ p) ∨
      (((-1 - α : ℝ) : EReal) < betaInfIndex s₀ (fun s ↦ s ^ p) ∧
        betaSupIndex s₀ (fun s ↦ s ^ p) < ((α - 1 : ℝ) : EReal)) ∨
      (betaInfIndex s₀ (fun s ↦ s ^ p) = ((α - 1 : ℝ) : EReal) ∧
        betaSupIndex s₀ (fun s ↦ s ^ p) = ((α - 1 : ℝ) : EReal)) := by
    rcases lt_trichotomy (α - 1) p with hlt | heq | hgt
    · exact Or.inl (by rw [hinf, EReal.coe_lt_coe_iff]; exact hlt)
    · exact Or.inr (Or.inr ⟨by rw [hinf, heq], by rw [hsup, heq]⟩)
    · exact Or.inr (Or.inl ⟨hlow, by rw [hsup, EReal.coe_lt_coe_iff]; exact hgt⟩)
  obtain ⟨h1, h2, htend⟩ := rescaledTikhonov_alpha_div_s_rates_and_tendsto hs₀ hα hM hcont hne
    hβ_cd hβ_pos hlim_sβ hdiv_β hz hidx
  rcases le_or_gt (α - 1) p with hle | hgt
  · have hmin_v : min (α - p) 1 = α - p := min_eq_left (by linarith)
    have hmin_m : min α (p + 1) = α := min_eq_left (by linarith)
    have hcond : ((α - 1 : ℝ) : EReal) < betaInfIndex s₀ (fun s ↦ s ^ p) ∨
        (betaInfIndex s₀ (fun s ↦ s ^ p) = ((α - 1 : ℝ) : EReal) ∧
          betaSupIndex s₀ (fun s ↦ s ^ p) = ((α - 1 : ℝ) : EReal)) := by
      rcases hle.eq_or_lt with heq | hlt
      · exact Or.inr ⟨by rw [hinf, heq], by rw [hsup, heq]⟩
      · exact Or.inl (by rw [hinf, EReal.coe_lt_coe_iff]; exact hlt)
    obtain ⟨hv, hm⟩ := h1 hcond
    have hv_eq : (fun s : ℝ ↦ s ^ p / s ^ α) =ᶠ[atTop] fun s ↦ 1 / s ^ min (α - p) 1 := by
      filter_upwards [eventually_ge_atTop s₀] with s hs
      have hs_pos : 0 < s := hs₀.trans_le hs
      rw [hmin_v, Real.rpow_sub hs_pos, one_div_div]
    exact ⟨hv.congr' EventuallyEq.rfl hv_eq, by simpa only [hmin_m] using hm, htend⟩
  · have hmin_v : min (α - p) 1 = 1 := min_eq_right (by linarith)
    have hmin_m : min α (p + 1) = p + 1 := min_eq_right (by linarith)
    obtain ⟨hv, hm⟩ := h2 ⟨hlow, by rw [hsup, EReal.coe_lt_coe_iff]; exact hgt⟩
    have hm_eq : (fun s : ℝ ↦ 1 / (s * s ^ p)) =ᶠ[atTop] fun s ↦ 1 / s ^ min α (p + 1) := by
      filter_upwards [eventually_ge_atTop s₀] with s hs
      have hs_pos : 0 < s := hs₀.trans_le hs
      rw [hmin_m, Real.rpow_add hs_pos, Real.rpow_one, mul_comm]
    refine ⟨by simpa only [hmin_v, Real.rpow_one] using hv, hm.congr' EventuallyEq.rfl hm_eq, htend⟩

end AlphaDivSSchedule

/-! ### Section 2: Counterexamples for the Inverse-Linear Corollary -/

section AlphaDivSCounterexamples

private lemma isRescaledTikhonovSol_of_hasDerivAt_Ici_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : ℝ≥0} {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ} {z₀ : H} {z : ℝ → H}
    (hM_lip : LipschitzWith K M) (hβ_cont : ContinuousOn β (Set.Ici s₀))
    (hδ_cont : ContinuousOn δ (Set.Ici s₀)) (hz0 : z s₀ = z₀)
    (hderiv : ∀ s ≥ s₀, HasDerivAt z (-(β s • M (z s) + δ s • z s)) s) :
    IsRescaledTikhonovSol M β δ s₀ z₀ z := by
  have hz_cont : ContinuousOn z (Set.Ici s₀) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (fun s ↦ -(β s • M (z s) + δ s • z s)) (Set.Ici s₀) :=
    ((hβ_cont.smul (hM_lip.continuous.comp_continuousOn hz_cont)).add
      (hδ_cont.smul hz_cont)).neg
  have hz_ac : ∀ S ≥ s₀, AbsolutelyContinuousOnInterval z s₀ S := fun S hS ↦ by
    refine (MonotoneEquation.absolutelyContinuousOnInterval_iff_exists_integral_eq hS).mpr
      ⟨_, (hF_cont.mono (by rw [uIcc_of_le hS]; exact Icc_subset_Ici_self)).intervalIntegrable,
        fun s hs ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by rw [uIcc_of_le hs.1]; exact hz_cont.mono Icc_subset_Ici_self)
      (fun u hu ↦ (hderiv u (by rw [min_eq_left hs.1] at hu; exact hu.1.le)).hasDerivWithinAt)
      ((hF_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ici_self)).intervalIntegrable)
    rw [hftc, add_sub_cancel]
  refine ⟨hz0, hz_ac, fun S hS ↦ hM_lip.comp_absolutelyContinuousOnInterval (hz_ac S hS), ?_⟩
  rw [← restrict_Ioi_eq_restrict_Ici, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun s (hs : s₀ < s) ↦ by rw [(hderiv s hs.le).deriv]; abel

private lemma planarRot_natPow_alpha_div_s_sol {α : ℝ} (hα : 0 < α) (p : ℕ) :
    let H := EuclideanSpace ℝ (Fin 2)
    let β : ℝ → ℝ := fun s ↦ s ^ p
    let δ : ℝ → ℝ := fun s ↦ α / s
    let z : ℝ → H := fun s ↦
      WithLp.toLp 2
        ![s ^ (-α) * Real.cos ((s ^ (p + 1) - 1) / ((p : ℝ) + 1)),
          -(s ^ (-α) * Real.sin ((s ^ (p + 1) - 1) / ((p : ℝ) + 1)))]
    IsRescaledTikhonovReg 1 β δ ∧
      betaInfIndex 1 β = ((p : ℝ) : EReal) ∧
      betaSupIndex 1 β = ((p : ℝ) : EReal) ∧
      IsRescaledTikhonovSol planarRot β δ 1 (WithLp.toLp 2 ![1, 0]) z ∧
      (∀ s ≥ 1, s ^ (p : ℝ) * s ^ (-α) ≤ ‖derivWithin z (Set.Ici 1) s‖) := by
  intro H β δ z
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hβ_cd : ContDiffOn ℝ 1 β (Set.Ici 1) := contDiffOn_id.pow p
  have hβ_pos : ∀ s ≥ 1, 0 < β s := fun s hs ↦ pow_pos (lt_of_lt_of_le zero_lt_one hs) p
  have hlim_sβ : Tendsto (fun s ↦ 1 / (s * β s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun s : ℝ ↦ (s ^ (p + 1))⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (Nat.succ_ne_zero p)).inv_tendsto_atTop
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le zero_lt_one hs).ne'
    dsimp only [β]
    rw [pow_succ', one_div]
  have hdiv_β : Tendsto (fun s ↦ ∫ u in (1 : ℝ)..s, β u) atTop atTop := by
    have hev : (fun s ↦ ∫ u in (1 : ℝ)..s, β u) =ᶠ[atTop]
        fun s ↦ (s ^ (p + 1) - 1) / ((p : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hcont_p : ContinuousOn (fun u : ℝ ↦ (u ^ (p + 1) - 1) / ((p : ℝ) + 1))
          (uIcc 1 s) :=
        (((continuous_id.pow (p + 1)).sub continuous_const).div_const _).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_p
        (fun u _ ↦ (((hasDerivAt_pow (p + 1) u).sub_const 1).div_const ((p : ℝ) + 1) |>.congr_deriv
          (by dsimp only [β]; push_cast; field_simp [hp1_pos.ne'])).hasDerivWithinAt)
        ((hβ_cd.continuousOn.mono
          (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable)]
      norm_num
    rw [tendsto_congr' hev]
    exact (((tendsto_pow_atTop (Nat.succ_ne_zero p)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const
      (inv_pos.mpr hp1_pos)).congr fun s ↦ by rw [pow_succ']; ring
  have hreg := isRescaledTikhonovReg_alpha_div_s zero_lt_one hα hβ_cd hβ_pos hlim_sβ hdiv_β
  have hβ_eq : β = fun s : ℝ ↦ s ^ (p : ℝ) := funext fun s ↦ (Real.rpow_natCast s p).symm
  obtain ⟨hinf, hsup⟩ := hβ_eq ▸ betaIndex_rpow (p := (p : ℝ)) zero_lt_one
  let e₀ : H := WithLp.toLp 2 ![1, 0]
  let e₁ : H := WithLp.toLp 2 ![0, 1]
  have hz_basis : z = fun s ↦
      (s ^ (-α) * Real.cos ((s ^ (p + 1) - 1) / ((p : ℝ) + 1))) • e₀ +
        (-(s ^ (-α) * Real.sin ((s ^ (p + 1) - 1) / ((p : ℝ) + 1)))) • e₁ := by
    funext s; ext i
    fin_cases i <;> simp [H, z, e₀, e₁]
  have hz_deriv : ∀ s ≥ (1 : ℝ), HasDerivAt z (-(β s • planarRot (z s) + δ s • z s)) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd_θ : HasDerivAt (fun u : ℝ ↦ (u ^ (p + 1) - 1) / ((p : ℝ) + 1)) (s ^ p) s := by
      refine (((hasDerivAt_pow (p + 1) s).sub_const 1).div_const ((p : ℝ) + 1)).congr_deriv ?_
      push_cast; field_simp [hp1_pos.ne']
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (-α)) (-α * s ^ (-α - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    have hd_c₀ := hd_pow.mul ((Real.hasDerivAt_cos _).comp s hd_θ)
    have hd_c₁ := (hd_pow.mul ((Real.hasDerivAt_sin _).comp s hd_θ)).neg
    have hd_z : HasDerivAt z
        ((-α * s ^ (-α - 1) * Real.cos ((s ^ (p + 1) - 1) / ((p : ℝ) + 1)) +
            s ^ (-α) * (-Real.sin ((s ^ (p + 1) - 1) / ((p : ℝ) + 1)) * s ^ p)) • e₀ +
          -(-α * s ^ (-α - 1) * Real.sin ((s ^ (p + 1) - 1) / ((p : ℝ) + 1)) +
            s ^ (-α) * (Real.cos ((s ^ (p + 1) - 1) / ((p : ℝ) + 1)) * s ^ p)) • e₁) s := by
      rw [hz_basis]; exact (hd_c₀.smul_const e₀).add (hd_c₁.smul_const e₁)
    refine hd_z.congr_deriv ?_
    have hrpow_sub : s ^ (-α - 1) = s ^ (-α) / s := by
      rw [Real.rpow_sub hs_pos, Real.rpow_one]
    ext i
    fin_cases i
    · simp [H, z, e₀, e₁, planarRot_apply, β, δ, hrpow_sub]
      field_simp [hs_pos.ne']
    · simp [H, z, e₀, e₁, planarRot_apply, β, δ, hrpow_sub]
      field_simp [hs_pos.ne']; ring
  have hz_sol : IsRescaledTikhonovSol planarRot β δ 1 e₀ z :=
    isRescaledTikhonovSol_of_hasDerivAt_Ici_local lipschitzWith_planarRot hβ_cd.continuousOn
      ((isRescaledTikhonovReg_iff.mp hreg).2.1.continuousOn)
      (by ext i; fin_cases i <;> simp [z, e₀]) hz_deriv
  have hnorm_z : ∀ s ≥ (1 : ℝ), ‖z s‖ = s ^ (-α) := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hsq : ‖z s‖ ^ 2 = (s ^ (-α)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, neg_sq]
      nlinarith [Real.cos_sq_add_sin_sq ((s ^ (p + 1) - 1) / ((p : ℝ) + 1))]
    nlinarith [norm_nonneg (z s), Real.rpow_pos_of_pos hs_pos (-α)]
  have hvel_lb : ∀ s ≥ (1 : ℝ), s ^ (p : ℝ) * s ^ (-α) ≤ ‖derivWithin z (Set.Ici 1) s‖ := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hδ_cont := (isRescaledTikhonovReg_iff.mp hreg).2.1.continuousOn
    rw [hz_sol.derivWithin_Ici hβ_cd.continuousOn hδ_cont hs, norm_neg]
    have horth : ⟪β s • planarRot (z s), δ s • z s⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_planarRot_self, mul_zero, mul_zero]
    have hpyth : ‖β s • planarRot (z s) + δ s • z s‖ ^ 2 =
        ‖β s • planarRot (z s)‖ ^ 2 + ‖δ s • z s‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; ring
    have h1_norm : ‖β s • planarRot (z s)‖ = s ^ (p : ℝ) * s ^ (-α) := by
      rw [norm_smul, norm_planarRot, hnorm_z s hs, Real.norm_of_nonneg (hβ_pos s hs).le,
        hβ_eq]
    have hge_sq : (s ^ (p : ℝ) * s ^ (-α)) ^ 2 ≤ ‖β s • planarRot (z s) + δ s • z s‖ ^ 2 := by
      rw [hpyth, h1_norm]; nlinarith [sq_nonneg ‖δ s • z s‖]
    nlinarith [norm_nonneg (β s • planarRot (z s) + δ s • z s),
      mul_nonneg (Real.rpow_nonneg hs_pos.le (p : ℝ)) (Real.rpow_nonneg hs_pos.le (-α))]
  exact ⟨hreg, hinf, hsup, hz_sol, hvel_lb⟩

/-- **Inverse-linear supercritical velocity counterexample**: on `EuclideanSpace ℝ (Fin 2)` with
$M = \mathrm{planarRot}$, $s_0 = 1$, $\alpha = 2$, $\beta(s) = s^2$, and $\delta(s) = 2 / s$, all
standing hypotheses hold with $\beta_i = \beta_s = 2 > 0 = \alpha - 2$ (and $> 1 = \alpha - 1$),
yet $\|\dot{z}(s)\| \ge 1$ for all $s \ge 1$, refuting the unmultiplied rate
$\|\dot{z}(s)\| = \mathcal{O}(1 / s^{\alpha - 1})$. -/
theorem rescaledTikhonov_alpha_div_s_supercritical_vel_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let β : ℝ → ℝ := fun s ↦ s ^ 2
    let z : ℝ → H := fun s ↦
      WithLp.toLp 2 ![s⁻¹ ^ 2 * Real.cos ((s ^ 3 - 1) / 3),
        -(s⁻¹ ^ 2 * Real.sin ((s ^ 3 - 1) / 3))]
    IsMonotoneOperator planarRot ∧
      Continuous planarRot ∧
      (MonotoneEquation.zeroSet planarRot).Nonempty ∧
      Tendsto (fun s ↦ 1 / (s * β s)) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ ∫ u in (1 : ℝ)..s, β u) atTop atTop ∧
      betaInfIndex 1 β = ((2 : ℝ) : EReal) ∧
      betaSupIndex 1 β = ((2 : ℝ) : EReal) ∧
      ((2 - 2 : ℝ) : EReal) < betaInfIndex 1 β ∧
      IsRescaledTikhonovSol planarRot β (fun s ↦ 2 / s) 1 (WithLp.toLp 2 ![1, 0]) z ∧
      ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop] (fun s ↦ 1 / s ^ (2 - 1 : ℝ))) := by
  intro H β z
  obtain ⟨hM, hcont, hne, hreg, _, _, _, hz_sol, hvel, _⟩ :=
    rescaledTikhonov_supercritical_vel_counterexample
  have hβ_div : Tendsto (fun s ↦ ∫ u in (1 : ℝ)..s, β u) atTop atTop :=
    (isRescaledTikhonovReg_iff.mp hreg).2.2.2.2.2.2
  have hlim_sβ : Tendsto (fun s ↦ 1 / (s * β s)) atTop (𝓝 0) := by
    have h0 := (isRescaledTikhonovReg_iff.mp hreg).2.2.2.2.1
    simpa only [mul_zero] using (h0.const_mul (1 / 2 : ℝ)).congr fun s ↦ by
      dsimp only [β]; ring
  have hβ_eq : β = fun s : ℝ ↦ s ^ (2 : ℝ) := funext fun s ↦ (Real.rpow_two s).symm
  obtain ⟨hinf, hsup⟩ := hβ_eq ▸ betaIndex_rpow (p := (2 : ℝ)) zero_lt_one
  have hlt : ((2 - 2 : ℝ) : EReal) < betaInfIndex 1 β := by
    rw [hinf, EReal.coe_lt_coe_iff]; norm_num
  have hnot : ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop]
      (fun s ↦ 1 / s ^ (2 - 1 : ℝ))) := by
    intro hO
    have hlim0 : Tendsto (fun s : ℝ ↦ 1 / s ^ (2 - 1 : ℝ)) atTop (𝓝 0) := by
      simpa only [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, one_div] using
        tendsto_inv_atTop_zero
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto (hO.trans_tendsto hlim0)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs using hvel s hs)
    linarith
  exact ⟨hM, hcont, hne, hlim_sβ, hβ_div, hinf, hsup, hlt, hz_sol, hnot⟩

/-- **Inverse-linear subcritical velocity counterexample**: on `EuclideanSpace ℝ (Fin 2)` with
$M = \mathrm{planarRot}$, $s_0 = 1$, $\alpha = 6$, $\beta(s) = s^3$, and $\delta(s) = 6 / s$, all
standing hypotheses hold with $-1 - \alpha = -7 < \beta_i = \beta_s = 3 < 4 = \alpha - 2$, yet
$\|\dot{z}(s)\| \ge s^{-3}$ while $1 / (s \beta(s)) = s^{-4}$, refuting the printed subcritical
velocity bound $\|\dot{z}(s)\| = \mathcal{O}(1 / (s \beta(s)))$. -/
theorem rescaledTikhonov_alpha_div_s_subcritical_vel_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let β : ℝ → ℝ := fun s ↦ s ^ 3
    let z : ℝ → H := fun s ↦
      WithLp.toLp 2 ![s ^ (-6 : ℝ) * Real.cos ((s ^ 4 - 1) / 4),
        -(s ^ (-6 : ℝ) * Real.sin ((s ^ 4 - 1) / 4))]
    IsMonotoneOperator planarRot ∧
      Continuous planarRot ∧
      (MonotoneEquation.zeroSet planarRot).Nonempty ∧
      IsRescaledTikhonovReg 1 β (fun s ↦ 6 / s) ∧
      betaInfIndex 1 β = ((3 : ℝ) : EReal) ∧
      betaSupIndex 1 β = ((3 : ℝ) : EReal) ∧
      (((-1 - 6 : ℝ) : EReal) < betaInfIndex 1 β ∧
        betaSupIndex 1 β < ((6 - 2 : ℝ) : EReal)) ∧
      IsRescaledTikhonovSol planarRot β (fun s ↦ 6 / s) 1 (WithLp.toLp 2 ![1, 0]) z ∧
      ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop] (fun s ↦ 1 / (s * β s))) := by
  intro H β z
  obtain ⟨hreg, hinf, hsup, hz_sol, hvel⟩ :=
    planarRot_natPow_alpha_div_s_sol (α := 6) (by norm_num) 3
  have hz_eq : (fun s ↦ WithLp.toLp 2
        ![s ^ (-(6 : ℝ)) * Real.cos ((s ^ (3 + 1) - 1) / ((3 : ℕ) + 1)),
          -(s ^ (-(6 : ℝ)) * Real.sin ((s ^ (3 + 1) - 1) / ((3 : ℕ) + 1)))]) = z := by
    funext s; dsimp only [z]; norm_num
  have hinf' : betaInfIndex 1 β = ((3 : ℝ) : EReal) := by
    simpa only [Nat.cast_ofNat] using hinf
  have hsup' : betaSupIndex 1 β = ((3 : ℝ) : EReal) := by
    simpa only [Nat.cast_ofNat] using hsup
  have hbet : ((-1 - 6 : ℝ) : EReal) < betaInfIndex 1 β ∧
      betaSupIndex 1 β < ((6 - 2 : ℝ) : EReal) := by
    rw [hinf', hsup', EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]; norm_num
  have hz_sol' : IsRescaledTikhonovSol planarRot β (fun s ↦ 6 / s) 1 (WithLp.toLp 2 ![1, 0]) z := by
    rwa [hz_eq] at hz_sol
  have hnot : ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop]
      (fun s ↦ 1 / (s * β s))) := by
    intro hO
    obtain ⟨C, hC⟩ := isBigO_iff.mp hO
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hC
    let s : ℝ := max (max 1 S₀) (C + 1)
    have hs1 : (1 : ℝ) ≤ s := (le_max_left 1 S₀).trans (le_max_left _ _)
    have hsS₀ : S₀ ≤ s := (le_max_right 1 S₀).trans (le_max_left _ _)
    have hsC : C + 1 ≤ s := le_max_right _ _
    have hs_pos : 0 < s := by linarith
    have hbd := hS₀ s hsS₀
    have h1 : (s ^ ((3 : ℕ) : ℝ) * s ^ (-(6 : ℝ))) = s ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hs_pos]; norm_num
    have h2 : 1 / (s * β s) = s ^ (-4 : ℝ) := by
      dsimp only [β]
      rw [show s * s ^ 3 = s ^ (4 : ℕ) by ring, ← Real.rpow_natCast s 4, Real.rpow_neg hs_pos.le,
        one_div]; norm_num
    have hvel_s : s ^ (-3 : ℝ) ≤ ‖derivWithin z (Set.Ici 1) s‖ := by
      simpa only [hz_eq, h1] using hvel s hs1
    rw [h2, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)] at hbd
    have hmul := le_trans hvel_s hbd
    have hpow : s ^ (-3 : ℝ) = s * s ^ (-4 : ℝ) := by
      calc s ^ (-3 : ℝ) = s ^ (1 + (-4 : ℝ)) := by norm_num
        _ = s ^ (1 : ℝ) * s ^ (-4 : ℝ) := Real.rpow_add hs_pos _ _
        _ = s * s ^ (-4 : ℝ) := by rw [Real.rpow_one]
    have hpos4 : 0 < s ^ (-4 : ℝ) := Real.rpow_pos_of_pos hs_pos _
    rw [hpow] at hmul
    linarith [le_of_mul_le_mul_right hmul hpos4]
  exact ⟨isMonotoneOperator_planarRot, lipschitzWith_planarRot.continuous,
    ⟨0, by simp [MonotoneEquation.mem_zeroSet_iff, planarRot_apply]⟩,
    hreg, hinf', hsup', hbet, hz_sol', hnot⟩

/-- **Threshold-shift counterexample ($\alpha - 2$ vs. $\alpha - 1$)**: on
`EuclideanSpace ℝ (Fin 2)` with $M = \mathrm{planarRot}$, $s_0 = 1$, $\alpha = 4$, $\beta(s) = s^2$,
and $\delta(s) = 4 / s$, all standing hypotheses hold with $\beta_i = \beta_s = 2 = \alpha - 2 <
3 = \alpha - 1$, yet $\|\dot{z}(s)\| \ge s^{-2}$ while $1 / s^{\alpha - 1} = s^{-3}$, directly
refuting the printed $\beta_i = \beta_s = \alpha - 2$ branch. -/
theorem rescaledTikhonov_alpha_div_s_threshold_vel_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let β : ℝ → ℝ := fun s ↦ s ^ 2
    let z : ℝ → H := fun s ↦
      WithLp.toLp 2 ![s ^ (-4 : ℝ) * Real.cos ((s ^ 3 - 1) / 3),
        -(s ^ (-4 : ℝ) * Real.sin ((s ^ 3 - 1) / 3))]
    IsMonotoneOperator planarRot ∧
      Continuous planarRot ∧
      (MonotoneEquation.zeroSet planarRot).Nonempty ∧
      IsRescaledTikhonovReg 1 β (fun s ↦ 4 / s) ∧
      betaInfIndex 1 β = ((4 - 2 : ℝ) : EReal) ∧
      betaSupIndex 1 β = ((4 - 2 : ℝ) : EReal) ∧
      IsRescaledTikhonovSol planarRot β (fun s ↦ 4 / s) 1 (WithLp.toLp 2 ![1, 0]) z ∧
      ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop] (fun s ↦ 1 / s ^ (4 - 1 : ℝ))) := by
  intro H β z
  obtain ⟨hreg, hinf, hsup, hz_sol, hvel⟩ :=
    planarRot_natPow_alpha_div_s_sol (α := 4) (by norm_num) 2
  have hz_eq : (fun s ↦ WithLp.toLp 2
        ![s ^ (-(4 : ℝ)) * Real.cos ((s ^ (2 + 1) - 1) / ((2 : ℕ) + 1)),
          -(s ^ (-(4 : ℝ)) * Real.sin ((s ^ (2 + 1) - 1) / ((2 : ℕ) + 1)))]) = z := by
    funext s; dsimp only [z]; norm_num
  have hinf' : betaInfIndex 1 β = ((4 - 2 : ℝ) : EReal) := by
    rw [hinf]; norm_num
  have hsup' : betaSupIndex 1 β = ((4 - 2 : ℝ) : EReal) := by
    rw [hsup]; norm_num
  have hz_sol' : IsRescaledTikhonovSol planarRot β (fun s ↦ 4 / s) 1 (WithLp.toLp 2 ![1, 0]) z := by
    rwa [hz_eq] at hz_sol
  have hnot : ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop]
      (fun s ↦ 1 / s ^ (4 - 1 : ℝ))) := by
    intro hO
    obtain ⟨C, hC⟩ := isBigO_iff.mp hO
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hC
    let s : ℝ := max (max 1 S₀) (C + 1)
    have hs1 : (1 : ℝ) ≤ s := (le_max_left 1 S₀).trans (le_max_left _ _)
    have hsS₀ : S₀ ≤ s := (le_max_right 1 S₀).trans (le_max_left _ _)
    have hsC : C + 1 ≤ s := le_max_right _ _
    have hs_pos : 0 < s := by linarith
    have hbd := hS₀ s hsS₀
    have h1 : (s ^ ((2 : ℕ) : ℝ) * s ^ (-(4 : ℝ))) = s ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hs_pos]; norm_num
    have h2 : 1 / s ^ (4 - 1 : ℝ) = s ^ (-3 : ℝ) := by
      rw [show (4 - 1 : ℝ) = 3 by norm_num, Real.rpow_neg hs_pos.le, one_div]
    have hvel_s : s ^ (-2 : ℝ) ≤ ‖derivWithin z (Set.Ici 1) s‖ := by
      simpa only [hz_eq, h1] using hvel s hs1
    rw [h2, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)] at hbd
    have hmul := le_trans hvel_s hbd
    have hpow : s ^ (-2 : ℝ) = s * s ^ (-3 : ℝ) := by
      calc s ^ (-2 : ℝ) = s ^ (1 + (-3 : ℝ)) := by norm_num
        _ = s ^ (1 : ℝ) * s ^ (-3 : ℝ) := Real.rpow_add hs_pos _ _
        _ = s * s ^ (-3 : ℝ) := by rw [Real.rpow_one]
    have hpos3 : 0 < s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hs_pos _
    rw [hpow] at hmul
    linarith [le_of_mul_le_mul_right hmul hpos3]
  exact ⟨isMonotoneOperator_planarRot, lipschitzWith_planarRot.continuous,
    ⟨0, by simp [MonotoneEquation.mem_zeroSet_iff, planarRot_apply]⟩,
    hreg, hinf', hsup', hz_sol', hnot⟩

end AlphaDivSCounterexamples

/-! ### Section 3: Anchored Tikhonov Flow and Suh–Park–Ryu Specialization -/

section AnchoredTikhonovFlow

private lemma derivWithin_sub_const_of_isAnchoredTikhonovSol
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H} {y : ℝ → H}
    (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y)
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hδ_cont : ContinuousOn δ (Set.Ici s₀))
    {s : ℝ} (hs : s₀ ≤ s) :
    derivWithin (fun u ↦ y u - v) (Set.Ici s₀) s = derivWithin y (Set.Ici s₀) s := by
  have hd := (hy.hasDerivWithinAt_Ici hβ_cont hδ_cont hs).sub_const v
  rw [hd.derivWithin (uniqueDiffOn_Ici s₀ s hs), hy.derivWithin_Ici hβ_cont hδ_cont hs]

private lemma anchoredTikhonov_transfer_conclusion
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H} {y : ℝ → H}
    {f₁ f₂ : ℝ → ℝ}
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hδ_cont : ContinuousOn δ (Set.Ici s₀))
    (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y)
    (hv : (fun s ↦ ‖derivWithin (fun u ↦ y u - v) (Set.Ici s₀) s‖) =O[atTop] f₁)
    (hm : (fun s ↦ ‖shiftedOp M v (y s - v)‖) =O[atTop] f₂)
    (hz_proj : Tendsto (fun s ↦ y s - v) atTop
      (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet (shiftedOp M v)) 0))) :
    (fun s ↦ ‖derivWithin y (Set.Ici s₀) s‖) =O[atTop] f₁ ∧
      (fun s ↦ ‖M (y s)‖) =O[atTop] f₂ ∧
      Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
  have hdv_eq : (fun s ↦ ‖derivWithin y (Set.Ici s₀) s‖) =ᶠ[atTop]
      fun s ↦ ‖derivWithin (fun u ↦ y u - v) (Set.Ici s₀) s‖ := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    rw [derivWithin_sub_const_of_isAnchoredTikhonovSol hy hβ_cont hδ_cont hs]
  have hM_eq : (fun s ↦ ‖M (y s)‖) = fun s ↦ ‖shiftedOp M v (y s - v)‖ := by
    funext s; simp only [shiftedOp_apply, sub_add_cancel]
  have hy_proj : Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
    rw [nearestPointProj_zeroSet_shiftedOp_zero hM hcont hne v] at hz_proj
    simpa only [sub_add_cancel] using hz_proj.add_const v
  exact ⟨hv.congr' hdv_eq.symm EventuallyEq.rfl, by simpa only [← hM_eq] using hm, hy_proj⟩

/-- **Strong convergence of the anchored Tikhonov flow**: under `IsRescaledTikhonovReg s₀ β δ`
and either bounded variation or logarithmic-derivative decay of $\delta / \beta$, every solution $y$
of $\dot{y}(s) + \beta(s) M(y(s)) + \delta(s)(y(s) - v) = 0$ satisfies $\|M(y(s))\| \to 0$ and
$y(s) \to \pi_{\mathrm{zer}\,M}(v)$ strongly as $s \to +\infty$. -/
theorem anchoredTikhonov_tendsto_zero_and_nearestPointProj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H} {y : ℝ → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hreg : IsRescaledTikhonovReg s₀ β δ) (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y)
    (hcond : IntegrableOn (fun s ↦ |derivWithin (fun u ↦ δ u / β u) (Set.Ici s₀) s|)
        (Set.Ici s₀) volume ∨
      Tendsto (fun s ↦ (1 / β s) *
        |derivWithin δ (Set.Ici s₀) s / δ s - derivWithin β (Set.Ici s₀) s / β s|)
        atTop (𝓝 0)) :
    Tendsto (fun s ↦ ‖M (y s)‖) atTop (𝓝 0) ∧
      Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
  have hz : IsRescaledTikhonovSol (shiftedOp M v) β δ s₀ (y₀ - v) (fun s ↦ y s - v) :=
    isAnchoredTikhonovSol_iff_isRescaledTikhonovSol_shiftedOp.mp hy
  obtain ⟨hMz, hz_proj⟩ := rescaledTikhonov_tendsto_zero_and_nearestPointProj
    (isMonotoneOperator_shiftedOp hM v) (continuous_shiftedOp hcont v)
    (nonempty_zeroSet_shiftedOp_iff.mpr hne) hreg hz hcond
  have hMy : Tendsto (fun s ↦ ‖M (y s)‖) atTop (𝓝 0) := by
    simpa only [shiftedOp_apply, sub_add_cancel] using hMz
  have hy_proj : Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
    rw [nearestPointProj_zeroSet_shiftedOp_zero hM hcont hne v] at hz_proj
    simpa only [sub_add_cancel] using hz_proj.add_const v
  exact ⟨hMy, hy_proj⟩

/-- **Sharp asymptotic convergence rates and strong convergence for the anchored Tikhonov flow**
under the extended-real index regimes $1 < \delta_i$, $-1 < \delta_i \le \delta_s < 1$, or
$\delta_i = \delta_s = 1$. -/
theorem anchoredTikhonov_rates_and_tendsto_of_deltaIndex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H} {y : ℝ → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hreg : IsRescaledTikhonovReg s₀ β δ) (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y)
    (hidx : (1 : EReal) < deltaInfIndex s₀ β δ ∨
      ((-1 : EReal) < deltaInfIndex s₀ β δ ∧ deltaSupIndex s₀ β δ < (1 : EReal)) ∨
      (deltaInfIndex s₀ β δ = (1 : EReal) ∧ deltaSupIndex s₀ β δ = (1 : EReal))) :
    (((1 : EReal) < deltaInfIndex s₀ β δ ∨
        (deltaInfIndex s₀ β δ = (1 : EReal) ∧ deltaSupIndex s₀ β δ = (1 : EReal))) →
      (fun s ↦ ‖derivWithin y (Set.Ici s₀) s‖) =O[atTop]
        (fun s ↦ β s / tikhonovGamma s₀ δ s) ∧
      (fun s ↦ ‖M (y s)‖) =O[atTop] (fun s ↦ (tikhonovGamma s₀ δ s)⁻¹)) ∧
    (((-1 : EReal) < deltaInfIndex s₀ β δ ∧ deltaSupIndex s₀ β δ < (1 : EReal)) →
      (fun s ↦ ‖derivWithin y (Set.Ici s₀) s‖) =O[atTop] δ ∧
      (fun s ↦ ‖M (y s)‖) =O[atTop] (fun s ↦ δ s / β s)) ∧
    Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
  have hz : IsRescaledTikhonovSol (shiftedOp M v) β δ s₀ (y₀ - v) (fun s ↦ y s - v) :=
    isAnchoredTikhonovSol_iff_isRescaledTikhonovSol_shiftedOp.mp hy
  obtain ⟨h1, h2, hz_proj⟩ := rescaledTikhonov_rates_and_tendsto_of_deltaIndex
    (isMonotoneOperator_shiftedOp hM v) (continuous_shiftedOp hcont v)
    (nonempty_zeroSet_shiftedOp_iff.mpr hne) hreg hz hidx
  have hβ_cont := (isRescaledTikhonovReg_iff.mp hreg).1.continuousOn
  have hδ_cont := (isRescaledTikhonovReg_iff.mp hreg).2.1.continuousOn
  have hy_proj : Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
    rw [nearestPointProj_zeroSet_shiftedOp_zero hM hcont hne v] at hz_proj
    simpa only [sub_add_cancel] using hz_proj.add_const v
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, hy_proj⟩
  · obtain ⟨hv, hm⟩ := h1 h
    exact ⟨(anchoredTikhonov_transfer_conclusion hM hcont hne hβ_cont hδ_cont hy hv hm hz_proj).1,
      (anchoredTikhonov_transfer_conclusion hM hcont hne hβ_cont hδ_cont hy hv hm hz_proj).2.1⟩
  · obtain ⟨hv, hm⟩ := h2 h
    exact ⟨(anchoredTikhonov_transfer_conclusion hM hcont hne hβ_cont hδ_cont hy hv hm hz_proj).1,
      (anchoredTikhonov_transfer_conclusion hM hcont hne hβ_cont hδ_cont hy hv hm hz_proj).2.1⟩

/-- **Sharp inverse-linear convergence rates and strong convergence for the anchored Tikhonov
flow**: for $s_0 > 0$, $\alpha > 0$, $\beta \in C^1([s_0, +\infty); \mathbb{R}_{++})$ with
$1 / (s \beta(s)) \to 0$ and $\int_{s_0}^{+\infty} \beta = +\infty$, and any solution $y$ of
$\dot{y}(s) + \beta(s) M(y(s)) + \frac{\alpha}{s} (y(s) - v) = 0$:
1. if $\alpha - 1 < \beta_i$ or $\beta_i = \beta_s = \alpha - 1$, then
   $\|\dot{y}(s)\| = \mathcal{O}(\beta(s) / s^\alpha)$ and
   $\|M(y(s))\| = \mathcal{O}(1 / s^\alpha)$;
2. if $-1 - \alpha < \beta_i \le \beta_s < \alpha - 1$, then
   $\|\dot{y}(s)\| = \mathcal{O}(1 / s)$ and $\|M(y(s))\| = \mathcal{O}(1 / (s \beta(s)))$;
3. $y(s) \to \pi_{\mathrm{zer}\,M}(v)$ strongly as $s \to +\infty$. -/
theorem anchoredTikhonov_alpha_div_s_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β : ℝ → ℝ} {v : H} {s₀ α : ℝ} {y₀ : H} {y : ℝ → H}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hlim_sβ : Tendsto (fun s ↦ 1 / (s * β s)) atTop (𝓝 0))
    (hdiv_β : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop)
    (hy : IsAnchoredTikhonovSol M β (fun s ↦ α / s) v s₀ y₀ y)
    (hidx : ((α - 1 : ℝ) : EReal) < betaInfIndex s₀ β ∨
      (((-1 - α : ℝ) : EReal) < betaInfIndex s₀ β ∧
        betaSupIndex s₀ β < ((α - 1 : ℝ) : EReal)) ∨
      (betaInfIndex s₀ β = ((α - 1 : ℝ) : EReal) ∧
        betaSupIndex s₀ β = ((α - 1 : ℝ) : EReal))) :
    ((((α - 1 : ℝ) : EReal) < betaInfIndex s₀ β ∨
        (betaInfIndex s₀ β = ((α - 1 : ℝ) : EReal) ∧
          betaSupIndex s₀ β = ((α - 1 : ℝ) : EReal))) →
      (fun s ↦ ‖derivWithin y (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ β s / s ^ α) ∧
      (fun s ↦ ‖M (y s)‖) =O[atTop] (fun s ↦ 1 / s ^ α)) ∧
    ((((-1 - α : ℝ) : EReal) < betaInfIndex s₀ β ∧
        betaSupIndex s₀ β < ((α - 1 : ℝ) : EReal)) →
      (fun s ↦ ‖derivWithin y (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s) ∧
      (fun s ↦ ‖M (y s)‖) =O[atTop] (fun s ↦ 1 / (s * β s))) ∧
    Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
  have hz : IsRescaledTikhonovSol (shiftedOp M v) β (fun s ↦ α / s) s₀ (y₀ - v)
      (fun s ↦ y s - v) :=
    isAnchoredTikhonovSol_iff_isRescaledTikhonovSol_shiftedOp.mp hy
  obtain ⟨h1, h2, hz_proj⟩ := rescaledTikhonov_alpha_div_s_rates_and_tendsto hs₀ hα
    (isMonotoneOperator_shiftedOp hM v) (continuous_shiftedOp hcont v)
    (nonempty_zeroSet_shiftedOp_iff.mpr hne) hβ_cd hβ_pos hlim_sβ hdiv_β hz hidx
  have hδ_cont : ContinuousOn (fun s ↦ α / s) (Set.Ici s₀) :=
    continuousOn_const.div continuousOn_id fun s hs ↦ (hs₀.trans_le hs).ne'
  have hy_proj : Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
    rw [nearestPointProj_zeroSet_shiftedOp_zero hM hcont hne v] at hz_proj
    simpa only [sub_add_cancel] using hz_proj.add_const v
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, hy_proj⟩
  · obtain ⟨hv, hm⟩ := h1 h
    exact ⟨(anchoredTikhonov_transfer_conclusion hM hcont hne hβ_cd.continuousOn hδ_cont hy hv hm
        hz_proj).1,
      (anchoredTikhonov_transfer_conclusion hM hcont hne hβ_cd.continuousOn hδ_cont hy hv hm
        hz_proj).2.1⟩
  · obtain ⟨hv, hm⟩ := h2 h
    exact ⟨(anchoredTikhonov_transfer_conclusion hM hcont hne hβ_cd.continuousOn hδ_cont hy hv hm
        hz_proj).1,
      (anchoredTikhonov_transfer_conclusion hM hcont hne hβ_cd.continuousOn hδ_cont hy hv hm
        hz_proj).2.1⟩

/-- **Suh–Park–Ryu inverse-linear anchored Halpern flow** on an arbitrary real Hilbert space: for
$\beta \equiv 1$ and $\delta(s) = \alpha / s$ ($s_0 > 0$, $\alpha > 0$),
$\|\dot{y}(s)\| = \mathcal{O}(s^{-\min\{\alpha, 1\}})$,
$\|M(y(s))\| = \mathcal{O}(s^{-\min\{\alpha, 1\}})$, and $y(s) \to \pi_{\mathrm{zer}\,M}(v)$
strongly as $s \to +\infty$. -/
theorem anchoredTikhonov_suh_park_ryu_alpha_div_t
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {v : H} {s₀ α : ℝ} {y₀ : H} {y : ℝ → H}
    (hs₀ : 0 < s₀) (hα : 0 < α) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hy : IsAnchoredTikhonovSol M (fun _ ↦ 1) (fun s ↦ α / s) v s₀ y₀ y) :
    (fun s ↦ ‖derivWithin y (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s ^ min α 1) ∧
      (fun s ↦ ‖M (y s)‖) =O[atTop] (fun s ↦ 1 / s ^ min α 1) ∧
      Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
  have hx : IsTikhonovFlowSol (shiftedOp M v) (fun s ↦ α / s) s₀ (y₀ - v) (fun s ↦ y s - v) :=
    isTikhonovFlowSol_iff_isRescaledTikhonovSol.mpr
      (isAnchoredTikhonovSol_iff_isRescaledTikhonovSol_shiftedOp.mp hy)
  obtain ⟨hv, hm, hz_proj⟩ := tikhonov_alpha_div_t_rates_and_tendsto hs₀ hα
    (isMonotoneOperator_shiftedOp hM v) (continuous_shiftedOp hcont v)
    (nonempty_zeroSet_shiftedOp_iff.mpr hne) hx
  have hδ_cont : ContinuousOn (fun s ↦ α / s) (Set.Ici s₀) :=
    continuousOn_const.div continuousOn_id fun s hs ↦ (hs₀.trans_le hs).ne'
  exact anchoredTikhonov_transfer_conclusion hM hcont hne continuousOn_const hδ_cont hy hv hm
    hz_proj

/-- **Suh–Park–Ryu sublinear anchored Halpern flow** on an arbitrary real Hilbert space: for
$\beta \equiv 1$ and $\delta(s) = \alpha / s^q$ ($s_0 > 0$, $0 < q < 1$, $\alpha > 0$,
$q < \alpha s_0^{1-q}$), $\|\dot{y}(s)\| = \mathcal{O}(s^{-q})$,
$\|M(y(s))\| = \mathcal{O}(s^{-q})$, and $y(s) \to \pi_{\mathrm{zer}\,M}(v)$ strongly as
$s \to +\infty$. -/
theorem anchoredTikhonov_suh_park_ryu_alpha_div_rpow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {v : H} {s₀ α q : ℝ} {y₀ : H} {y : ℝ → H}
    (hs₀ : 0 < s₀) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α)
    (hcond : q < α * s₀ ^ (1 - q))
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hy : IsAnchoredTikhonovSol M (fun _ ↦ 1) (fun s ↦ α / s ^ q) v s₀ y₀ y) :
    (fun s ↦ ‖derivWithin y (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s ^ q) ∧
      (fun s ↦ ‖M (y s)‖) =O[atTop] (fun s ↦ 1 / s ^ q) ∧
      Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v)) := by
  have hx : IsTikhonovFlowSol (shiftedOp M v) (fun s ↦ α / s ^ q) s₀ (y₀ - v)
      (fun s ↦ y s - v) :=
    isTikhonovFlowSol_iff_isRescaledTikhonovSol.mpr
      (isAnchoredTikhonovSol_iff_isRescaledTikhonovSol_shiftedOp.mp hy)
  obtain ⟨hv, hm, hz_proj⟩ := tikhonov_alpha_div_rpow_rates_and_tendsto hs₀ hq0 hq1 hα hcond
    (isMonotoneOperator_shiftedOp hM v) (continuous_shiftedOp hcont v)
    (nonempty_zeroSet_shiftedOp_iff.mpr hne) hx
  have hδ_cont : ContinuousOn (fun s ↦ α / s ^ q) (Set.Ici s₀) :=
    continuousOn_const.div (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl (hs₀.trans_le hs).ne') fun s hs ↦
      (Real.rpow_pos_of_pos (hs₀.trans_le hs) q).ne'
  exact anchoredTikhonov_transfer_conclusion hM hcont hne continuousOn_const hδ_cont hy hv hm
    hz_proj

/-- Non-vacuity witness on the infinite-dimensional real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`:
with shifted $2\times 2$ block rotation `M = skewShiftedLp a`, nontrivial anchor $v \ne 0$,
$\beta(s) = s$, and $\delta(s) = 3 / s$, all hypotheses of
`anchoredTikhonov_alpha_div_s_rates_and_tendsto` hold jointly with
$-4 < \beta_i = \beta_s = 1 < 2$, yielding $\|\dot{y}(s)\| = \mathcal{O}(1 / s)$,
$\|M(y(s))\| = \mathcal{O}(1 / s^2)$, and $y(s) \to a$. -/
theorem anchoredTikhonov_lp_nat_two_nonvacuity_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (a v : lp (fun _ : ℕ ↦ ℝ) 2) (y : ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
        a ≠ 0 ∧ v ≠ 0 ∧
        IsAnchoredTikhonovSol (skewShiftedLp a) id (fun s ↦ 3 / s) v 1 0 y ∧
        (fun s ↦ ‖derivWithin y (Set.Ici 1) s‖) =O[atTop] (fun s ↦ 1 / s) ∧
        (fun s ↦ ‖skewShiftedLp a (y s)‖) =O[atTop] (fun s ↦ 1 / s ^ (2 : ℝ)) ∧
        Tendsto y atTop (𝓝 a) := by
  refine ⟨MonotoneEquation.not_finiteDimensional_lp_nat_two, ?_⟩
  let a : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have hcoord : (a : ℕ → ℝ) 0 = 1 := by simp [a, lp.single_apply]
    have hcoord0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 := rfl
    rw [h0] at hcoord; linarith
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hcoord : (v : ℕ → ℝ) 1 = 1 := by simp [v, lp.single_apply]
    have hcoord0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 = 0 := rfl
    rw [h0] at hcoord; linarith
  have hM := isMonotoneOperator_skewShiftedLp a
  have hlip := lipschitzWith_skewShiftedLp a
  have hcont : Continuous (skewShiftedLp a) := hlip.continuous
  have hzero_set := zeroSet_skewShiftedLp a
  have hne : (MonotoneEquation.zeroSet (skewShiftedLp a)).Nonempty :=
    ⟨a, hzero_set ▸ Set.mem_singleton a⟩
  have hproj : Metric.nearestPointProj (MonotoneEquation.zeroSet (skewShiftedLp a)) v = a := by
    have hmem :
        Metric.nearestPointProj (MonotoneEquation.zeroSet (skewShiftedLp a)) v ∈ ({a} : Set _) := by
      simpa only [hzero_set] using nearestPointProj_zeroSet_mem hM hcont hne v
    exact Set.mem_singleton_iff.mp hmem
  have hδ_cont : ContinuousOn (fun s : ℝ ↦ 3 / s) (Set.Ici 1) :=
    continuousOn_const.div continuousOn_id fun s hs ↦ (lt_of_lt_of_le zero_lt_one hs).ne'
  obtain ⟨y, hy, -⟩ := existsUnique_isAnchoredTikhonovSol_of_lipschitzWith hlip
    (continuousOn_id (s := Set.Ici (1 : ℝ))) hδ_cont v (0 : lp _ 2)
  have hidx_pt : ∀ s ≥ (1 : ℝ), s * derivWithin id (Set.Ici 1) s / id s = 1 := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd : derivWithin id (Set.Ici 1) s = 1 :=
      (hasDerivAt_id s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 s hs)
    rw [hd, id_eq, mul_one, div_self hs_pos.ne']
  obtain ⟨hinf_raw, hsup_raw⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hidx_pt
  have hinf : betaInfIndex 1 id = ((1 : ℝ) : EReal) := by
    simpa only [betaInfIndex_def] using hinf_raw
  have hsup : betaSupIndex 1 id = ((1 : ℝ) : EReal) := by
    simpa only [betaSupIndex_def] using hsup_raw
  have hbet : ((-1 - 3 : ℝ) : EReal) < betaInfIndex 1 id ∧
      betaSupIndex 1 id < ((3 - 1 : ℝ) : EReal) := by
    rw [hinf, hsup, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]; norm_num
  have hlim_sβ : Tendsto (fun s : ℝ ↦ 1 / (s * id s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
    exact hpow.congr fun s ↦ by rw [id_eq, one_div, sq]
  have hdiv_β : Tendsto (fun s ↦ ∫ u in (1 : ℝ)..s, id u) atTop atTop := by
    have hev : (fun s ↦ ∫ u in (1 : ℝ)..s, id u) = fun s ↦ (s ^ 2 - 1) / 2 := funext fun s ↦ by
      simpa only [id_eq, one_pow] using integral_id (a := (1 : ℝ)) (b := s)
    rw [hev]
    exact (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const
      (by positivity : (0 : ℝ) < 2⁻¹)).congr fun s ↦ by ring
  obtain ⟨_, h2, htend⟩ := anchoredTikhonov_alpha_div_s_rates_and_tendsto zero_lt_one
    (by norm_num : (0 : ℝ) < 3) hM hcont hne (contDiffOn_id)
    (fun s hs ↦ lt_of_lt_of_le zero_lt_one hs) hlim_sβ hdiv_β hy (Or.inr (Or.inl hbet))
  obtain ⟨hv, hm⟩ := h2 hbet
  have hm_eq : (fun s : ℝ ↦ 1 / (s * id s)) =ᶠ[atTop] fun s ↦ 1 / s ^ (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [id_eq, Real.rpow_two, sq]
  exact ⟨a, v, y, ha_ne, hv_ne, hy, hv, hm.congr' EventuallyEq.rfl hm_eq,
    by simpa only [hproj] using htend⟩

end AnchoredTikhonovFlow

end Papers.arxiv_2406_00852
