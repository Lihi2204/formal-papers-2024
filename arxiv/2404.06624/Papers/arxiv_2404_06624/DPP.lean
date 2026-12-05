module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Maggi, Alois Herzog, Azra
   Zejnilagic, Christophe Grangeat, "Smooth Actual EIRP Control for EMF Compliance with Minimum
   Traffic Guarantees", arXiv:2404.06624 (v1), https://arxiv.org/abs/2404.06624. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06624.BudgetAlgorithms
public import PaperLib.Probability.Control.DriftPlusPenalty

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Basic

/-!
# Drift-Plus-Penalty Preliminaries, Surrogate Minimization, and Periodic Queue Emptying

This module formalizes Sections IV-A and IV-B (Equations (16)--(20), Proposition 4, and Appendix G)
of Lorenzo Maggi, Aloïs Herzog, Azra Zejnilagic, and Christophe Grangeat, *Smooth Actual EIRP
Control for EMF Compliance with Minimum Traffic Guarantees* (`arXiv:2404.06624v1`).

## Main declarations

- `Papers.«arxiv-2404.06624».virtualQueue`, `Papers.«arxiv-2404.06624».lyapunovDrift`,
  `Papers.«arxiv-2404.06624».lim_avg_nonpos_of_meanRateStable`,
  `Papers.«arxiv-2404.06624».half_lyapunovDrift_add_penalty_le`,
  `Papers.«arxiv-2404.06624».stochasticVirtualQueue`,
  `Papers.«arxiv-2404.06624».lim_expected_avg_nonpos_of_meanRateStable`,
  `Papers.«arxiv-2404.06624».expected_half_lyapunovDrift_add_penalty_le`,
  `Papers.«arxiv-2404.06624».expected_dpp_argmin_le`:
  Section IV-A Drift-Plus-Penalty virtual queue $Q_{t+1} = [Q_t + Y_t]^+$, time-average
  constraint bounds, mean-rate stability limits, and quadratic Lyapunov drift-plus-penalty bounds
  instantiated from `PaperLib.Probability.Control.DriftPlusPenalty`.
- `Papers.«arxiv-2404.06624».eirpQueue`:
  The EIRP virtual queue $\overline{Q}_{t+1} = [\overline{Q}_t + c_t - \overline{C}]^+$ with
  $\overline{Q}_0 = 0$.
- `Papers.«arxiv-2404.06624».dppIdealObj`, `Papers.«arxiv-2404.06624».dppSurrogateObj`,
  `Papers.«arxiv-2404.06624».dppIdealObj_le_dppSurrogateObj`:
  The ideal per-period DPP objective $\overline{Q}_t c_t(\gamma) - V f^{(\alpha)}(\gamma)$ and its
  tractable upper bound $\overline{Q}_t \gamma - V f^{(\alpha)}(\gamma)$.
- `Papers.«arxiv-2404.06624».dppControlPaper`, `Papers.«arxiv-2404.06624».dppControlExact`,
  `Papers.«arxiv-2404.06624».dppSurrogateObj_dppControlExact_le`,
  `Papers.«arxiv-2404.06624».tendsto_dppControlExact_nhdsWithin_zero`,
  `Papers.«arxiv-2404.06624».dppSurrogateObj_dppControlExact_le_of_zero_minService`,
  `Papers.«arxiv-2404.06624».dppSurrogateObj_zero_alpha_min`:
  The paper's closed-form DPP control rule (Eq. (20)), the exact surrogate minimizer
  $\min(\max((V / \overline{Q}_t)^{1/\alpha}, \rho \overline{C}), \Gamma_t)$, global optimality on
  $[\rho \overline{C}, \Gamma_t]$, right-hand limit at $\overline{Q}_t \to 0^+$, and boundary
  cases $\rho \overline{C} = 0$ and $\alpha = 0$.
- `Papers.«arxiv-2404.06624».errata_eq20_counterexample`,
  `Papers.«arxiv-2404.06624».errata_eq20_trajectory_witness`:
  Counterexample (realized on an explicit feasible trajectory) showing that for $\alpha \ne 1$ and
  $V \ne 1$, Eq. (20) omits the exponent $1/\alpha$ on $V$.
- `Papers.«arxiv-2404.06624».prop4_exists_eirpQueue_eq_zero`,
  `Papers.«arxiv-2404.06624».prop4_dppControl_peaks_at_budget`:
  Proposition 4 proving that under the sliding-window EMF constraint, the virtual queue
  $\overline{Q}_t$ empties at least once in every window of $W$ consecutive periods, causing the
  uninflated DPP control to peak at $\Gamma_t$ at least once every $W$ periods.

## Source correspondence

- Equations (`eq:lyap`)--(`eq:alpha_dpp`) (`EIRP_control_arxiv.tex:340-350`):
  `virtualQueue`, `avg_le_virtualQueue_div`, `lim_avg_nonpos_of_meanRateStable`, `lyapunovDrift`,
  `half_lyapunovDrift_add_penalty_le`, `stochasticVirtualQueue`,
  `expected_avg_le_expected_virtualQueue_div`, `lim_expected_avg_nonpos_of_meanRateStable`,
  `expected_half_lyapunovDrift_add_penalty_le`, `dpp_argmin_pointwise_le`, `expected_dpp_argmin_le`
- Equations (`eq:gamma_dpp1`)--(`eq:gamma_dpp_expl`) (`EIRP_control_arxiv.tex:359-370`):
  `eirpQueue`, `dppIdealObj`, `dppSurrogateObj`, `dppIdealObj_le_dppSurrogateObj`,
  `dppControlPaper`, `dppControlExact`, `dppSurrogateObj_dppControlExact_le`,
  `tendsto_dppControlExact_nhdsWithin_zero`,
  `dppSurrogateObj_dppControlExact_le_of_zero_minService`, `dppSurrogateObj_zero_alpha_min`
- Proposition 4 (`\label{prop:Q0}`, `EIRP_control_arxiv.tex:376-378, 388, 541-551`):
  `prop4_exists_eirpQueue_eq_zero`, `prop4_dppControl_peaks_at_budget`
-/

public section

namespace Papers.arxiv_2404_06624

open Finset Filter MeasureTheory Real

/-! ### Section IV-A: Preliminaries on Drift-Plus-Penalty (DPP) -/

/-- General Drift-Plus-Penalty virtual queue $Q_{t+1} = [Q_t + Y_t]^+$ initialized at $Q_0 = 0$,
recalled from `PaperLib.Probability.Control.DriftPlusPenalty`. -/
public abbrev virtualQueue := ProbabilityTheory.virtualQueue

lemma virtualQueue_zero (Y : ℕ → ℝ) :
    virtualQueue Y 0 = 0 :=
  ProbabilityTheory.virtualQueue_zero Y

lemma virtualQueue_succ (Y : ℕ → ℝ) (t : ℕ) :
    virtualQueue Y (t + 1) = (virtualQueue Y t + Y t)⁺ :=
  ProbabilityTheory.virtualQueue_succ Y t

lemma virtualQueue_nonneg (Y : ℕ → ℝ) (t : ℕ) :
    0 ≤ virtualQueue Y t :=
  ProbabilityTheory.virtualQueue_nonneg Y t

lemma virtualQueue_add_le_succ (Y : ℕ → ℝ) (t : ℕ) :
    virtualQueue Y t + Y t ≤ virtualQueue Y (t + 1) :=
  ProbabilityTheory.virtualQueue_add_le_succ Y t

/-- Telescoping bound $\sum_{t=0}^{T-1} Y_t \le Q_T$ connecting the virtual queue to cumulative
constraint excess. -/
theorem sum_le_virtualQueue (Y : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, Y t ≤ virtualQueue Y T :=
  ProbabilityTheory.sum_le_virtualQueue Y T

/-- Time-averaged constraint bound $\frac{1}{T} \sum_{t=0}^{T-1} Y_t \le Q_T / T$, showing that
mean-rate stability ($Q_T / T \to 0$) implies satisfaction of the time-average constraint. -/
theorem avg_le_virtualQueue_div (Y : ℕ → ℝ) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, Y t) / (T : ℝ) ≤ virtualQueue Y T / (T : ℝ) := by
  have _ := hT
  exact ProbabilityTheory.avg_le_virtualQueue_div Y T

/-- Mean-rate stability limit: if $Q_T / T \to 0$ as $T \to \infty$ and the time average
$\frac{1}{T} \sum_{t=0}^{T-1} Y_t$ converges to $L$, then $L \le 0$. -/
theorem lim_avg_nonpos_of_meanRateStable {Y : ℕ → ℝ} {L : ℝ}
    (h_mrs : Tendsto (fun T : ℕ ↦ virtualQueue Y T / (T : ℝ)) atTop (nhds 0))
    (h_avg : Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, Y t) / (T : ℝ)) atTop (nhds L)) :
    L ≤ 0 :=
  ProbabilityTheory.lim_avg_nonpos_of_meanRateStable h_mrs h_avg

/-- For every real number $x$, $([x]^+)^2 \le x^2$. -/
theorem posPart_sq_le_sq (x : ℝ) : (x⁺) ^ 2 ≤ x ^ 2 := by
  rcases le_total x 0 with hx | hx
  · rw [posPart_eq_zero.mpr hx]
    nlinarith [sq_nonneg x]
  · rw [posPart_eq_self.mpr hx]

/-- One-step quadratic Lyapunov drift $Q_{t+1}^2 - Q_t^2$ for the zero-initialized virtual queue
with increments `Y`. -/
def lyapunovDrift (Y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ProbabilityTheory.lyapunovDrift (virtualQueue Y) t

lemma lyapunovDrift_def (Y : ℕ → ℝ) (t : ℕ) :
    lyapunovDrift Y t = (virtualQueue Y (t + 1)) ^ 2 - (virtualQueue Y t) ^ 2 :=
  ProbabilityTheory.lyapunovDrift_def (virtualQueue Y) t

/-- Standard quadratic Lyapunov drift inequality $Q_{t+1}^2 - Q_t^2 \le Y_t^2 + 2 Q_t Y_t$. -/
theorem lyapunovDrift_le (Y : ℕ → ℝ) (t : ℕ) :
    lyapunovDrift Y t ≤ (Y t) ^ 2 + 2 * virtualQueue Y t * Y t :=
  ProbabilityTheory.lyapunovDrift_virtualQueue_le Y t

/-- One-step Drift-Plus-Penalty upper bound
$\frac{1}{2}(Q_{t+1}^2 - Q_t^2) + V P_t \le \frac{1}{2} Y_t^2 + (Q_t Y_t + V P_t)$,
motivating the per-slot minimization of $Q_t Y(x, \omega_t) + V P(x, \omega_t)$. -/
theorem half_lyapunovDrift_add_penalty_le (Y P : ℕ → ℝ) (V : ℝ) (t : ℕ) :
    lyapunovDrift Y t / 2 + V * P t ≤
      (Y t) ^ 2 / 2 + (virtualQueue Y t * Y t + V * P t) := by
  have h := ProbabilityTheory.half_lyapunovDrift_add_penalty_le 0 Y P V t
  simpa only [lyapunovDrift, ProbabilityTheory.virtualQueue_def] using h

/-- Sample-path virtual queue process on a measure space `Ω`, recalled from
`PaperLib.Probability.Control.DriftPlusPenalty`. -/
public abbrev stochasticVirtualQueue {Ω : Type*} :=
  @ProbabilityTheory.stochasticVirtualQueue Ω

/-- Expected time-average of constraint increments over `T` slots is bounded above by
`𝔼[Q(T)] / T` when `Q(0) = 0`. -/
theorem expected_avg_le_expected_virtualQueue_div
    {Ω : Type*} [MeasureSpace Ω] {Y : ℕ → Ω → ℝ} {T : ℕ}
    (hY : ∀ t ∈ Finset.range T, Integrable (Y t))
    (hQT : Integrable (stochasticVirtualQueue 0 Y T)) :
    (∑ t ∈ Finset.range T, ∫ ω, Y t ω) / (T : ℝ) ≤
      (∫ ω, stochasticVirtualQueue 0 Y T ω) / (T : ℝ) :=
  ProbabilityTheory.expected_avg_le_expected_virtualQueue_div hY hQT

/-- If a zero-initialized stochastic virtual queue is mean-rate stable (`𝔼[Q(T)] / T → 0`),
then any limit `L` of the expected time-average constraint process satisfies `L ≤ 0`. -/
theorem lim_expected_avg_nonpos_of_meanRateStable
    {Ω : Type*} [MeasureSpace Ω] {Y : ℕ → Ω → ℝ} {L : ℝ}
    (hY : ∀ t, Integrable (Y t))
    (hQ : ∀ T, Integrable (stochasticVirtualQueue 0 Y T))
    (hstab : Tendsto (fun T : ℕ ↦ (∫ ω, stochasticVirtualQueue 0 Y T ω) / (T : ℝ))
      atTop (nhds 0))
    (hlim : Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, ∫ ω, Y t ω) / (T : ℝ))
      atTop (nhds L)) :
    L ≤ 0 :=
  ProbabilityTheory.lim_expected_avg_nonpos_of_meanRateStable hY hQ hstab hlim

/-- Expected half-quadratic drift-plus-penalty bound on a measure space `Ω`. -/
theorem expected_half_lyapunovDrift_add_penalty_le
    {Ω : Type*} [MeasureSpace Ω] {Q₀ : Ω → ℝ} {Y P : ℕ → Ω → ℝ}
    {V : ℝ} {t : ℕ}
    (hdrift : Integrable
      (fun ω ↦ ProbabilityTheory.lyapunovDrift (fun s ↦ stochasticVirtualQueue Q₀ Y s ω) t))
    (hP : Integrable (P t))
    (hYsq : Integrable (fun ω ↦ (Y t ω) ^ 2))
    (hrhs : Integrable
      (fun ω ↦ stochasticVirtualQueue Q₀ Y t ω * Y t ω + V * P t ω)) :
    (∫ ω, ProbabilityTheory.lyapunovDrift (fun s ↦ stochasticVirtualQueue Q₀ Y s ω) t) / 2 +
        V * ∫ ω, P t ω ≤
      (∫ ω, (Y t ω) ^ 2) / 2 +
        ∫ ω, (stochasticVirtualQueue Q₀ Y t ω * Y t ω + V * P t ω) :=
  ProbabilityTheory.expected_half_lyapunovDrift_add_penalty_le hdrift hP hYsq hrhs

/-- Pointwise optimality of a state-dependent drift-plus-penalty minimizer `xStar ω ∈ S ω`
against any feasible policy `x ω ∈ S ω`. -/
theorem dpp_argmin_pointwise_le
    {Ω α : Type*} {S : Ω → Set α} {Q : Ω → ℝ} {Y P : α → Ω → ℝ} {V : ℝ}
    {xStar x : Ω → α}
    (hmin : ∀ ω, ∀ a ∈ S ω,
      Q ω * Y (xStar ω) ω + V * P (xStar ω) ω ≤ Q ω * Y a ω + V * P a ω)
    (hx : ∀ ω, x ω ∈ S ω) (ω : Ω) :
    Q ω * Y (xStar ω) ω + V * P (xStar ω) ω ≤ Q ω * Y (x ω) ω + V * P (x ω) ω :=
  ProbabilityTheory.dpp_argmin_pointwise_le hmin hx ω

/-- Expected optimality of a state-dependent drift-plus-penalty minimizer `xStar` against any
integrable feasible policy `x`. -/
theorem expected_dpp_argmin_le
    {Ω α : Type*} [MeasureSpace Ω] {S : Ω → Set α} {Q : Ω → ℝ}
    {Y P : α → Ω → ℝ} {V : ℝ} {xStar x : Ω → α}
    (hmin : ∀ ω, ∀ a ∈ S ω,
      Q ω * Y (xStar ω) ω + V * P (xStar ω) ω ≤ Q ω * Y a ω + V * P a ω)
    (hx : ∀ ω, x ω ∈ S ω)
    (hintStar : Integrable
      (fun ω ↦ Q ω * Y (xStar ω) ω + V * P (xStar ω) ω))
    (hint : Integrable (fun ω ↦ Q ω * Y (x ω) ω + V * P (x ω) ω)) :
    ∫ ω, (Q ω * Y (xStar ω) ω + V * P (xStar ω) ω) ≤
      ∫ ω, (Q ω * Y (x ω) ω + V * P (x ω) ω) :=
  ProbabilityTheory.expected_dpp_argmin_le hmin hx hintStar hint

/-! ### Section IV-B: EIRP Virtual Queue, DPP Surrogate Objective, and Minimization -/

/-- The EIRP virtual queue $\overline{Q}_{t+1} = [\overline{Q}_t + c_t - \overline{C}]^+$ with
$\overline{Q}_0 = 0$. -/
def eirpQueue (c : ℕ → ℝ) (C_bar : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (eirpQueue c C_bar t + c t - C_bar)⁺

@[simp]
lemma eirpQueue_zero (c : ℕ → ℝ) (C_bar : ℝ) :
    eirpQueue c C_bar 0 = 0 := by rfl

@[simp]
lemma eirpQueue_succ (c : ℕ → ℝ) (C_bar : ℝ) (t : ℕ) :
    eirpQueue c C_bar (t + 1) = (eirpQueue c C_bar t + c t - C_bar)⁺ := by rfl

theorem eirpQueue_eq_virtualQueue (c : ℕ → ℝ) (C_bar : ℝ) (t : ℕ) :
    eirpQueue c C_bar t = virtualQueue (fun s ↦ c s - C_bar) t := by
  induction t with
  | zero => rw [eirpQueue_zero, virtualQueue_zero]
  | succ t ih =>
    simp only [eirpQueue_succ, virtualQueue_succ, ih]
    congr 1
    ring

lemma eirpQueue_nonneg (c : ℕ → ℝ) (C_bar : ℝ) (t : ℕ) :
    0 ≤ eirpQueue c C_bar t := by
  rw [eirpQueue_eq_virtualQueue]
  exact virtualQueue_nonneg _ t

/-- The ideal per-period DPP objective $\overline{Q}_t c_t(\gamma) - V f^{(\alpha)}(\gamma)$. -/
noncomputable def dppIdealObj (α V Q : ℝ) (cAt : ℝ → ℝ) (γ : ℝ) : ℝ :=
  Q * cAt γ - V * Optimization.alphaUtilityReal α γ

lemma dppIdealObj_def (α V Q : ℝ) (cAt : ℝ → ℝ) (γ : ℝ) :
    dppIdealObj α V Q cAt γ = Q * cAt γ - V * Optimization.alphaUtilityReal α γ := by rfl

/-- The tractable upper-bound surrogate DPP objective
$\overline{Q}_t \gamma - V f^{(\alpha)}(\gamma)$ obtained by bounding $c_t(\gamma) \le \gamma$. -/
noncomputable def dppSurrogateObj (α V Q : ℝ) (γ : ℝ) : ℝ :=
  Q * γ - V * Optimization.alphaUtilityReal α γ

lemma dppSurrogateObj_def (α V Q : ℝ) (γ : ℝ) :
    dppSurrogateObj α V Q γ = Q * γ - V * Optimization.alphaUtilityReal α γ := by rfl

/-- Because $\overline{Q}_t \ge 0$ and $c_t(\gamma) \le \gamma$, the surrogate objective
$\overline{Q}_t \gamma - V f^{(\alpha)}(\gamma)$ upper-bounds the ideal objective. -/
theorem dppIdealObj_le_dppSurrogateObj (α V : ℝ) {Q : ℝ} {cAt : ℝ → ℝ} {γ : ℝ}
    (hQ : 0 ≤ Q) (h_cap : cAt γ ≤ γ) :
    dppIdealObj α V Q cAt γ ≤ dppSurrogateObj α V Q γ := by
  rw [dppIdealObj_def, dppSurrogateObj_def]
  linarith [mul_le_mul_of_nonneg_left h_cap hQ]

/-- The paper's closed-form DPP control rule
$\gamma_t^* = \min(\max(V / \overline{Q}_t^{1/\alpha}, \rho \overline{C}), \Gamma_t)$,
guarded at $\overline{Q}_t \le 0$ to evaluate to the upper budget $\Gamma_t$ when the virtual
queue is empty. -/
noncomputable def dppControlPaper (α V ρ C_bar Q Γ : ℝ) : ℝ :=
  if Q ≤ 0 then Γ else min (max (V / Q ^ (1 / α)) (ρ * C_bar)) Γ

lemma dppControlPaper_def (α V ρ C_bar Q Γ : ℝ) :
    dppControlPaper α V ρ C_bar Q Γ =
      if Q ≤ 0 then Γ else min (max (V / Q ^ (1 / α)) (ρ * C_bar)) Γ := by rfl

/-- The exact minimizer $\min(\max((V / \overline{Q}_t)^{1/\alpha}, \rho \overline{C}), \Gamma_t)$
of the surrogate DPP objective $\overline{Q}_t \gamma - V f^{(\alpha)}(\gamma)$ over
$\gamma \in [\rho \overline{C}, \Gamma_t]$. -/
noncomputable def dppControlExact (α V ρ C_bar Q Γ : ℝ) : ℝ :=
  if Q ≤ 0 then Γ else min (max ((V / Q) ^ (1 / α)) (ρ * C_bar)) Γ

lemma dppControlExact_def (α V ρ C_bar Q Γ : ℝ) :
    dppControlExact α V ρ C_bar Q Γ =
      if Q ≤ 0 then Γ else min (max ((V / Q) ^ (1 / α)) (ρ * C_bar)) Γ := by rfl

@[simp]
lemma dppControlPaper_of_nonpos (α V ρ C_bar : ℝ) {Q : ℝ} (hQ : Q ≤ 0) (Γ : ℝ) :
    dppControlPaper α V ρ C_bar Q Γ = Γ := by
  simp [dppControlPaper_def, hQ]

@[simp]
lemma dppControlExact_of_nonpos (α V ρ C_bar : ℝ) {Q : ℝ} (hQ : Q ≤ 0) (Γ : ℝ) :
    dppControlExact α V ρ C_bar Q Γ = Γ := by
  simp [dppControlExact_def, hQ]

lemma dppControlPaper_le_budget (α V ρ C_bar Q Γ : ℝ) :
    dppControlPaper α V ρ C_bar Q Γ ≤ Γ := by
  rw [dppControlPaper_def]
  split_ifs
  · exact le_refl Γ
  · exact min_le_right _ Γ

lemma dppControlExact_le_budget (α V ρ C_bar Q Γ : ℝ) :
    dppControlExact α V ρ C_bar Q Γ ≤ Γ := by
  rw [dppControlExact_def]
  split_ifs
  · exact le_refl Γ
  · exact min_le_right _ Γ

lemma dppControlPaper_mem_Icc (α V : ℝ) {ρ C_bar : ℝ} (Q : ℝ) {Γ : ℝ}
    (h_le : ρ * C_bar ≤ Γ) :
    dppControlPaper α V ρ C_bar Q Γ ∈ Set.Icc (ρ * C_bar) Γ := by
  rw [dppControlPaper_def]
  split_ifs
  · exact ⟨h_le, le_refl Γ⟩
  · refine ⟨?_, min_le_right _ Γ⟩
    exact le_min (le_max_right _ _) h_le

lemma dppControlExact_mem_Icc (α V : ℝ) {ρ C_bar : ℝ} (Q : ℝ) {Γ : ℝ}
    (h_le : ρ * C_bar ≤ Γ) :
    dppControlExact α V ρ C_bar Q Γ ∈ Set.Icc (ρ * C_bar) Γ := by
  rw [dppControlExact_def]
  split_ifs
  · exact ⟨h_le, le_refl Γ⟩
  · refine ⟨?_, min_le_right _ Γ⟩
    exact le_min (le_max_right _ _) h_le

/-- Under proportional fairness ($\alpha = 1$), `dppControlPaper` and `dppControlExact` are
identical. -/
theorem dppControlPaper_eq_dppControlExact_of_alpha_eq_one (V ρ C_bar Q Γ : ℝ) :
    dppControlPaper 1 V ρ C_bar Q Γ = dppControlExact 1 V ρ C_bar Q Γ := by
  rw [dppControlPaper_def, dppControlExact_def]
  split_ifs with hQ
  · rfl
  · rw [div_one, Real.rpow_one, Real.rpow_one]

/-- For any $\alpha > 0$ and $V \ge 0$, `dppControlPaper` with parameter $V$ coincides with
`dppControlExact` under the rescaled weight $V^\alpha$. -/
theorem dppControlPaper_eq_dppControlExact_rpow {α V : ℝ} (hα : 0 < α) (hV : 0 ≤ V)
    (ρ C_bar Q Γ : ℝ) :
    dppControlPaper α V ρ C_bar Q Γ = dppControlExact α (V ^ α) ρ C_bar Q Γ := by
  rw [dppControlPaper_def, dppControlExact_def]
  split_ifs with hQ
  · rfl
  · push Not at hQ
    have h1 : (V ^ α / Q) ^ (1 / α) = V / Q ^ (1 / α) := by
      rw [Real.div_rpow (Real.rpow_nonneg hV α) (le_of_lt hQ) (1 / α),
        ← Real.rpow_mul hV, mul_one_div_cancel (ne_of_gt hα), Real.rpow_one]
    rw [h1]

/-- Derivative of the surrogate DPP objective $\phi(\gamma) = Q \gamma - V f^{(\alpha)}(\gamma)$
for $\gamma > 0$: $\phi'(\gamma) = Q - V \gamma^{-\alpha}$. -/
theorem hasDerivAt_dppSurrogateObj (α V Q : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (dppSurrogateObj α V Q) (Q - V * γ ^ (-α)) γ := by
  have h_eq : dppSurrogateObj α V Q =
      fun x : ℝ ↦ Q * x - V * Optimization.alphaUtilityReal α x := by
    ext x
    exact dppSurrogateObj_def α V Q x
  rw [h_eq]
  have h1 : HasDerivAt (fun x : ℝ ↦ Q * x) (Q * 1) γ := (hasDerivAt_id γ).const_mul Q
  rw [mul_one] at h1
  have h2 : HasDerivAt (fun x : ℝ ↦ V * Optimization.alphaUtilityReal α x) (V * γ ^ (-α)) γ :=
    (Optimization.hasDerivAt_alphaUtilityReal α hγ).const_mul V
  exact h1.sub h2

/-- When $Q \le 0$ and $V > 0$, the surrogate objective $Q \gamma - V f^{(\alpha)}(\gamma)$ is
strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_dppSurrogateObj_of_nonpos (α : ℝ) {V Q : ℝ} (hV : 0 < V) (hQ : Q ≤ 0) :
    StrictAntiOn (dppSurrogateObj α V Q) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · intro x hx
    exact (hasDerivAt_dppSurrogateObj α V Q hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_dppSurrogateObj α V Q hx).deriv]
    have h_pos : 0 < V * x ^ (-α) := mul_pos hV (Real.rpow_pos_of_pos hx (-α))
    linarith

/-- When $Q > 0$, $V > 0$, and $\alpha > 0$, the surrogate objective
$Q \gamma - V f^{(\alpha)}(\gamma)$ is strictly decreasing on $(0, (V / Q)^{1/\alpha}]$. -/
theorem strictAntiOn_dppSurrogateObj_Ioc {α V Q : ℝ}
    (hα : 0 < α) (hV : 0 < V) (hQ : 0 < Q) :
    StrictAntiOn (dppSurrogateObj α V Q) (Set.Ioc 0 ((V / Q) ^ (1 / α))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 ((V / Q) ^ (1 / α)))
  · intro x hx
    exact (hasDerivAt_dppSurrogateObj α V Q hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_dppSurrogateObj α V Q hx.1).deriv]
    have hx_pow : x ^ α < V / Q := by
      calc x ^ α < ((V / Q) ^ (1 / α)) ^ α :=
            Real.rpow_lt_rpow (le_of_lt hx.1) hx.2 hα
        _ = V / Q := by
            rw [← Real.rpow_mul (le_of_lt (div_pos hV hQ)),
              one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
    have h_lt : Q * x ^ α < V := (lt_div_iff₀' hQ).mp hx_pow
    have hx_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx.1 α
    have h_div : Q < V / x ^ α := (lt_div_iff₀ hx_pos).mpr h_lt
    rw [Real.rpow_neg (le_of_lt hx.1), ← div_eq_mul_inv]
    linarith

/-- When $Q > 0$, $V > 0$, and $\alpha > 0$, the surrogate objective
$Q \gamma - V f^{(\alpha)}(\gamma)$ is strictly increasing on $[(V / Q)^{1/\alpha}, \infty)$. -/
theorem strictMonoOn_dppSurrogateObj_Ici {α V Q : ℝ}
    (hα : 0 < α) (hV : 0 < V) (hQ : 0 < Q) :
    StrictMonoOn (dppSurrogateObj α V Q) (Set.Ici ((V / Q) ^ (1 / α))) := by
  have h_root_pos : 0 < (V / Q) ^ (1 / α) :=
    Real.rpow_pos_of_pos (div_pos hV hQ) (1 / α)
  apply strictMonoOn_of_deriv_pos (convex_Ici ((V / Q) ^ (1 / α)))
  · intro x hx
    rw [Set.mem_Ici] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le h_root_pos hx
    exact (hasDerivAt_dppSurrogateObj α V Q hx_pos).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx_pos : 0 < x := lt_trans h_root_pos hx
    rw [(hasDerivAt_dppSurrogateObj α V Q hx_pos).deriv]
    have hx_pow : V / Q < x ^ α := by
      calc V / Q = ((V / Q) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (le_of_lt (div_pos hV hQ)),
              one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
        _ < x ^ α := Real.rpow_lt_rpow (le_of_lt h_root_pos) hx hα
    have h_gt : V < Q * x ^ α := (div_lt_iff₀' hQ).mp hx_pow
    have hx_pow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
    have h_div : V / x ^ α < Q := (div_lt_iff₀ hx_pow_pos).mpr h_gt
    rw [Real.rpow_neg (le_of_lt hx_pos), ← div_eq_mul_inv]
    linarith

/-- Global optimality of `dppControlExact` on the feasible budget interval
$[\rho \overline{C}, \Gamma_t]$: for $\alpha > 0$, $V > 0$, $Q \in \mathbb{R}$, and
$0 < \rho \overline{C} \le \Gamma_t$, `dppControlExact α V ρ C_bar Q Γ` minimizes the surrogate DPP
objective $\overline{Q}_t \gamma - V f^{(\alpha)}(\gamma)$ over all
$\gamma \in [\rho \overline{C}, \Gamma_t]$. -/
theorem dppSurrogateObj_dppControlExact_le {α V ρ C_bar Q Γ : ℝ}
    (hα : 0 < α) (hV : 0 < V) (hρC : 0 < ρ * C_bar) (h_le : ρ * C_bar ≤ Γ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (ρ * C_bar) Γ) :
    dppSurrogateObj α V Q (dppControlExact α V ρ C_bar Q Γ) ≤ dppSurrogateObj α V Q γ := by
  rw [dppControlExact_def]
  split_ifs with hQ
  · exact (strictAntiOn_dppSurrogateObj_of_nonpos α hV hQ).antitoneOn
      (lt_of_lt_of_le hρC hγ.1) (lt_of_lt_of_le hρC h_le) hγ.2
  · push Not at hQ
    set γ₀ := (V / Q) ^ (1 / α)
    have hγ₀_pos : 0 < γ₀ := Real.rpow_pos_of_pos (div_pos hV hQ) (1 / α)
    have h_anti := (strictAntiOn_dppSurrogateObj_Ioc hα hV hQ).antitoneOn
    have h_mono := (strictMonoOn_dppSurrogateObj_Ici hα hV hQ).monotoneOn
    rcases le_total γ₀ (ρ * C_bar) with h_low | h_mid
    · have h_min_eq : min (max γ₀ (ρ * C_bar)) Γ = ρ * C_bar := by
        rw [max_eq_right h_low, min_eq_left h_le]
      rw [h_min_eq]
      exact h_mono h_low (le_trans h_low hγ.1) hγ.1
    · rcases le_total γ₀ Γ with h_in | h_high
      · have h_min_eq : min (max γ₀ (ρ * C_bar)) Γ = γ₀ := by
          rw [max_eq_left h_mid, min_eq_left h_in]
        rw [h_min_eq]
        rcases le_total γ γ₀ with hγ_le | hγ_ge
        · exact h_anti ⟨lt_of_lt_of_le hρC hγ.1, hγ_le⟩ ⟨hγ₀_pos, le_refl γ₀⟩ hγ_le
        · exact h_mono (le_refl γ₀) hγ_ge hγ_ge
      · have h_min_eq : min (max γ₀ (ρ * C_bar)) Γ = Γ := by
          rw [max_eq_left h_mid, min_eq_right h_high]
        rw [h_min_eq]
        exact h_anti ⟨lt_of_lt_of_le hρC hγ.1, le_trans hγ.2 h_high⟩
          ⟨lt_of_lt_of_le hρC h_le, h_high⟩ hγ.2

/-- Corollary for $\alpha = 1$: the paper's formula `dppControlPaper 1 V ρ C_bar Q Γ` is the exact
global minimizer of the proportional-fairness DPP surrogate objective on
$[\rho \overline{C}, \Gamma_t]$. -/
theorem dppSurrogateObj_dppControlPaper_one_le {V ρ C_bar Q Γ : ℝ}
    (hV : 0 < V) (hρC : 0 < ρ * C_bar) (h_le : ρ * C_bar ≤ Γ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (ρ * C_bar) Γ) :
    dppSurrogateObj 1 V Q (dppControlPaper 1 V ρ C_bar Q Γ) ≤ dppSurrogateObj 1 V Q γ := by
  rw [dppControlPaper_eq_dppControlExact_of_alpha_eq_one]
  exact dppSurrogateObj_dppControlExact_le zero_lt_one hV hρC h_le hγ

/-- Right-hand limit of `dppControlExact` as $Q \to 0^+$: whenever $\alpha > 0$, $V > 0$, and
$\rho \overline{C} \le \Gamma$, the exact DPP control approaches the upper budget $\Gamma$,
justifying the boundary value at $Q = 0$. -/
theorem tendsto_dppControlExact_nhdsWithin_zero {α V ρ C_bar Γ : ℝ}
    (hα : 0 < α) (hV : 0 < V) (h_le : ρ * C_bar ≤ Γ) :
    Tendsto (fun Q : ℝ ↦ dppControlExact α V ρ C_bar Q Γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Γ) := by
  set M : ℝ := max Γ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right Γ 1)
  have hΓ_le_M : Γ ≤ M := le_max_left Γ 1
  have hM_pow_pos : 0 < M ^ α := Real.rpow_pos_of_pos hM_pos α
  set Q₀ : ℝ := V / M ^ α
  have hQ₀ : 0 < Q₀ := div_pos hV hM_pow_pos
  have hev : ∀ᶠ Q : ℝ in nhdsWithin 0 (Set.Ioi 0),
      dppControlExact α V ρ C_bar Q Γ = Γ := by
    filter_upwards [Ioo_mem_nhdsGT hQ₀] with Q hQ
    have hQ_pos : 0 < Q := hQ.1
    have hQ_not_nonpos : ¬ (Q ≤ 0) := not_le.mpr hQ_pos
    have h_lt : Q * M ^ α < V := (lt_div_iff₀ hM_pow_pos).mp hQ.2
    have h_div : M ^ α < V / Q := (lt_div_iff₀' hQ_pos).mpr h_lt
    have h_rpow : M ≤ (V / Q) ^ (1 / α) := by
      calc M = (M ^ α) ^ (1 / α) := by
            rw [← Real.rpow_mul (le_of_lt hM_pos), mul_one_div_cancel (ne_of_gt hα), Real.rpow_one]
        _ ≤ (V / Q) ^ (1 / α) :=
            Real.rpow_le_rpow (le_of_lt hM_pow_pos) (le_of_lt h_div) (le_of_lt (one_div_pos.mpr hα))
    have h_ge_Γ : Γ ≤ (V / Q) ^ (1 / α) := le_trans hΓ_le_M h_rpow
    rw [dppControlExact_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hQ_not_nonpos h)),
      max_eq_left (le_trans h_le h_ge_Γ), min_eq_right h_ge_Γ]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Boundary-case surrogate optimality when $\rho \overline{C} = 0$ (e.g., $\rho = 0$): for
$\alpha > 0$, $V > 0$, and $\Gamma > 0$, `dppControlExact α V ρ C_bar Q Γ` minimizes the surrogate
DPP objective over all strictly positive controls $\gamma \in (0, \Gamma]$. -/
theorem dppSurrogateObj_dppControlExact_le_of_zero_minService {α V ρ C_bar Q Γ : ℝ}
    (hα : 0 < α) (hV : 0 < V) (h_zero : ρ * C_bar = 0) (hΓ : 0 < Γ)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ Γ) :
    dppSurrogateObj α V Q (dppControlExact α V ρ C_bar Q Γ) ≤ dppSurrogateObj α V Q γ := by
  rw [dppControlExact_def]
  split_ifs with hQ
  · exact (strictAntiOn_dppSurrogateObj_of_nonpos α hV hQ).antitoneOn hγ_pos hΓ hγ_le
  · push Not at hQ
    set γ₀ := (V / Q) ^ (1 / α)
    have hγ₀_pos : 0 < γ₀ := Real.rpow_pos_of_pos (div_pos hV hQ) (1 / α)
    have h_anti := (strictAntiOn_dppSurrogateObj_Ioc hα hV hQ).antitoneOn
    have h_mono := (strictMonoOn_dppSurrogateObj_Ici hα hV hQ).monotoneOn
    rw [h_zero, max_eq_left (le_of_lt hγ₀_pos)]
    rcases le_total γ₀ Γ with h_in | h_high
    · rw [min_eq_left h_in]
      rcases le_total γ γ₀ with hγ_le₀ | hγ_ge₀
      · exact h_anti ⟨hγ_pos, hγ_le₀⟩ ⟨hγ₀_pos, le_refl γ₀⟩ hγ_le₀
      · exact h_mono (le_refl γ₀) hγ_ge₀ hγ_ge₀
    · rw [min_eq_right h_high]
      exact h_anti ⟨hγ_pos, le_trans hγ_le h_high⟩ ⟨hΓ, h_high⟩ hγ_le

/-- Boundary-case surrogate minimization at $\alpha = 0$, where $f^{(0)}(\gamma) = \gamma$ and
`dppSurrogateObj 0 V Q γ = (Q - V) * γ` attains its minimum over $[\rho \overline{C}, \Gamma]$
at $\Gamma$ when $Q < V$ and at $\rho \overline{C}$ otherwise. -/
theorem dppSurrogateObj_zero_alpha_min (V ρ C_bar Q Γ : ℝ) (h_le : ρ * C_bar ≤ Γ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (ρ * C_bar) Γ) :
    let γ₀ := if Q < V then Γ else ρ * C_bar
    γ₀ ∈ Set.Icc (ρ * C_bar) Γ ∧ dppSurrogateObj 0 V Q γ₀ ≤ dppSurrogateObj 0 V Q γ := by
  dsimp only
  constructor
  · split_ifs
    · exact ⟨h_le, le_refl Γ⟩
    · exact ⟨le_refl (ρ * C_bar), h_le⟩
  · rw [dppSurrogateObj_def, dppSurrogateObj_def,
      Optimization.alphaUtilityReal_zero_param, Optimization.alphaUtilityReal_zero_param]
    rcases hγ with ⟨hγ_lo, hγ_hi⟩
    split_ifs with hQV <;> nlinarith

/-- Counterexample for $\alpha \ne 1$ in the paper's formula: for $\alpha = 2$, $V = 4$,
$\overline{Q}_t = 1$, $\rho = 1/2$, $\overline{C} = 2$, and $\Gamma_t = 10$ (satisfying all
standing assumptions $\alpha \ge 0$, $V > 0$, $\overline{Q}_t \ge 0$, $\rho \in [0, 1]$,
$\overline{C} > 0$, and $\rho \overline{C} = 1 \le 10 = \Gamma_t$), the exact minimizer of
$\overline{Q}_t \gamma - V f^{(\alpha)}(\gamma) = \gamma + 4 / \gamma$ on $[1, 10]$ is
$\gamma = (V / \overline{Q}_t)^{1/\alpha} = 2$ with objective value $4$, whereas the paper's
formula evaluates $V / \overline{Q}_t^{1/\alpha} = 4$ with strictly larger objective value
$5 > 4$. -/
theorem errata_eq20_counterexample :
    dppControlExact 2 4 (1 / 2) 2 1 10 ∈ Set.Icc ((1 / 2 : ℝ) * 2) 10 ∧
      dppControlExact 2 4 (1 / 2) 2 1 10 = 2 ∧
      dppControlPaper 2 4 (1 / 2) 2 1 10 = 4 ∧
      dppSurrogateObj 2 4 1 (dppControlExact 2 4 (1 / 2) 2 1 10) = 4 ∧
      dppSurrogateObj 2 4 1 (dppControlPaper 2 4 (1 / 2) 2 1 10) = 5 ∧
      dppSurrogateObj 2 4 1 (dppControlExact 2 4 (1 / 2) 2 1 10) <
        dppSurrogateObj 2 4 1 (dppControlPaper 2 4 (1 / 2) 2 1 10) := by
  have h_four_sqrt : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h_one_sqrt : (1 : ℝ) ^ (1 / (2 : ℝ)) = 1 := Real.one_rpow (1 / 2)
  have h1_not_nonpos : ¬ ((1 : ℝ) ≤ 0) := by norm_num
  have h2_ne_one : ((2 : ℝ) ≠ 1) := by norm_num
  have h_exact : dppControlExact 2 4 (1 / 2) 2 1 10 = 2 := by
    rw [dppControlExact_def]
    simp only [h1_not_nonpos, ↓reduceIte, div_one, h_four_sqrt]
    norm_num
  have h_paper : dppControlPaper 2 4 (1 / 2) 2 1 10 = 4 := by
    rw [dppControlPaper_def]
    simp only [h1_not_nonpos, ↓reduceIte, h_one_sqrt, div_one]
    norm_num
  have h_obj_2 : dppSurrogateObj 2 4 1 2 = 4 := by
    rw [dppSurrogateObj_def, Optimization.alphaUtilityReal_ne_one h2_ne_one]
    have h_pow : (2 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 2 := by
      have h_sub : (1 : ℝ) - 2 = -1 := by norm_num
      rw [h_sub, Real.rpow_neg_one]
      norm_num
    rw [h_pow]
    norm_num
  have h_obj_4 : dppSurrogateObj 2 4 1 4 = 5 := by
    rw [dppSurrogateObj_def, Optimization.alphaUtilityReal_ne_one h2_ne_one]
    have h_pow : (4 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 4 := by
      have h_sub : (1 : ℝ) - 2 = -1 := by norm_num
      rw [h_sub, Real.rpow_neg_one]
      norm_num
    rw [h_pow]
    norm_num
  refine ⟨?_, h_exact, h_paper, ?_, ?_, ?_⟩
  · rw [h_exact]
    constructor <;> norm_num
  · rw [h_exact, h_obj_2]
  · rw [h_paper, h_obj_4]
  · rw [h_exact, h_paper, h_obj_2, h_obj_4]
    norm_num

/-- Non-vacuity realization of `errata_eq20_counterexample`: the counterexample state
$(\overline{Q}_1 = 1, \Gamma_1 = 10)$ arises at period $t = 1$ of an explicit feasible trajectory
$(c, \gamma)$ with window length $W = 11$, threshold $\overline{C} = 2$, and $\rho = 1/2$. -/
theorem errata_eq20_trajectory_witness :
    ∃ (c γ : ℕ → ℝ),
      IsFeasibleTrajectory c γ (1 / 2) 2 11 ∧
      eirpQueue c 2 1 = 1 ∧
      budget c (1 / 2) 2 11 1 = 10 ∧
      dppSurrogateObj 2 4 (eirpQueue c 2 1)
          (dppControlExact 2 4 (1 / 2) 2 (eirpQueue c 2 1) (budget c (1 / 2) 2 11 1)) <
        dppSurrogateObj 2 4 (eirpQueue c 2 1)
          (dppControlPaper 2 4 (1 / 2) 2 (eirpQueue c 2 1) (budget c (1 / 2) 2 11 1)) := by
  let c : ℕ → ℝ := fun s ↦ if s = 0 then 3 else 1
  let γ : ℕ → ℝ := fun s ↦ if s = 0 then 3 else 2
  have hQ1 : eirpQueue c 2 1 = 1 := by
    rw [eirpQueue_succ, eirpQueue_zero]
    simp only [c, ↓reduceIte]
    rw [posPart_eq_self.mpr (by norm_num)]
    norm_num
  have hB1 : budget c (1 / 2) 2 11 1 = 10 := by
    have h_om : omega c (1 / 2) 2 11 1 = 2 := by
      rw [omega_def]
      have hmin : min 1 (11 - 1) = 1 := by decide
      rw [hmin]
      apply le_antisymm
      · rw [omegaN_le_iff]
        intro k hk
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · rw [excessSum_zero]; norm_num
        · rw [excessSum_def]
          simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, c, ↓reduceIte]
          norm_num
      · calc (2 : ℝ) = excessSum c (1 / 2) 2 1 1 := by
              rw [excessSum_def]
              simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, c, ↓reduceIte]
              norm_num
          _ ≤ omegaN c (1 / 2) 2 1 1 := excessSum_le_omegaN c (1 / 2) 2 1 (le_refl 1)
    rw [budget_def, h_om]
    norm_num
  refine ⟨c, γ, ?_, hQ1, hB1, ?_⟩
  · rw [isFeasibleTrajectory_iff, satisfiesEmf_iff, satisfiesCap_iff, satisfiesMinService_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [satisfiesEmfAt_iff_windowSum_le (by norm_num : 0 < 11), windowSum_def]
      have h_decomp : ∑ i ∈ Finset.Icc (s - min s (11 - 1)) s, c i =
          (∑ _i ∈ Finset.Icc (s - min s (11 - 1)) s, (1 : ℝ)) +
            ∑ i ∈ Finset.Icc (s - min s (11 - 1)) s, (if i = 0 then (2 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        dsimp only [c]
        split_ifs <;> norm_num
      rw [h_decomp, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
      have h_card : (Finset.Icc (s - min s (11 - 1)) s).card ≤ 11 := by
        rw [Nat.card_Icc]
        omega
      have h_cast : ((Finset.Icc (s - min s (11 - 1)) s).card : ℝ) ≤ 11 := by
        exact_mod_cast h_card
      push_cast
      split_ifs <;> linarith
    · intro s
      rw [satisfiesCapAt_iff]
      dsimp only [c, γ]
      split_ifs <;> constructor <;> norm_num
    · intro s
      rw [satisfiesMinServiceAt_iff]
      dsimp only [γ]
      split_ifs <;> norm_num
  · rw [hQ1, hB1]
    exact errata_eq20_counterexample.2.2.2.2.2

/-! ### Proposition 4: Periodic Emptying of the Uninflated Virtual Queue $\overline{Q}_t$ -/

/-- Under the actual EIRP constraint `SatisfiesEmf c C_bar W` with $W > 0$, the cumulative drift
$\sum_{j=0}^{W-1} (c_{t_0 + j} - \overline{C})$ over any $W$ consecutive periods starting at $t_0$
is nonpositive. -/
theorem sum_drift_window_nonpos {c : ℕ → ℝ} {C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (h_emf : SatisfiesEmf c C_bar W) (t₀ : ℕ) :
    ∑ j ∈ Finset.Iic (W - 1), (c (t₀ + j) - C_bar) ≤ 0 := by
  have h_at := (satisfiesEmfAt_iff_windowSum_le hW).mp
    ((satisfiesEmf_iff c C_bar W).mp h_emf (t₀ + (W - 1)))
  rw [windowSum_def] at h_at
  have h_min : min (t₀ + (W - 1)) (W - 1) = W - 1 :=
    Nat.min_eq_right (Nat.le_add_left (W - 1) t₀)
  have h_sub : t₀ + (W - 1) - min (t₀ + (W - 1)) (W - 1) = t₀ := by omega
  rw [h_sub] at h_at
  have h_reindex : ∑ j ∈ Finset.Iic (W - 1), c (t₀ + j) =
      ∑ i ∈ Finset.Icc t₀ (t₀ + (W - 1)), c i := by
    refine Finset.sum_bij (fun j _ ↦ t₀ + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Iic] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h_eq
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨i - t₀, ?_, by omega⟩
      rw [Finset.mem_Iic]
      omega
    · intros
      rfl
  rw [Finset.sum_sub_distrib, h_reindex, Finset.sum_const, Nat.card_Iic]
  have h_card : W - 1 + 1 = W := Nat.sub_add_cancel hW
  rw [h_card, nsmul_eq_mul]
  linarith

/-- Consequently, from any period $t_0 \ge 0$, there exists an offset $\delta < W$ such that
$\sum_{j=0}^\delta (c_{t_0 + j} - \overline{C}) \le 0$. -/
theorem exists_delta_lt_window_sum_nonpos {c : ℕ → ℝ} {C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (h_emf : SatisfiesEmf c C_bar W) (t₀ : ℕ) :
    ∃ δ : ℕ, δ < W ∧ ∑ j ∈ Finset.Iic δ, (c (t₀ + j) - C_bar) ≤ 0 := by
  refine ⟨W - 1, Nat.sub_lt hW zero_lt_one, sum_drift_window_nonpos hW h_emf t₀⟩

/-- If $\overline{Q}_{t_0} = 0$ and all partial sums $\sum_{j=0}^m (c_{t_0 + j} - \overline{C})$
for $m < k$ are positive, then
$\overline{Q}_{t_0 + k} = \sum_{j=0}^{k-1} (c_{t_0 + j} - \overline{C})$. -/
theorem eirpQueue_add_eq_sum_of_partial_pos (c : ℕ → ℝ) (C_bar : ℝ) (t₀ : ℕ)
    (hQ₀ : eirpQueue c C_bar t₀ = 0) :
    ∀ k : ℕ, (∀ m < k, 0 < ∑ j ∈ Finset.Iic m, (c (t₀ + j) - C_bar)) →
      eirpQueue c C_bar (t₀ + k) = ∑ j ∈ Finset.range k, (c (t₀ + j) - C_bar)
  | 0, _ => by simp [hQ₀]
  | k + 1, h_pos => by
    have ih := eirpQueue_add_eq_sum_of_partial_pos c C_bar t₀ hQ₀ k
      (fun m hm ↦ h_pos m (Nat.lt_succ_of_lt hm))
    rw [← Nat.add_assoc, eirpQueue_succ, ih]
    have h_range_eq : (∑ j ∈ Finset.range k, (c (t₀ + j) - C_bar)) + c (t₀ + k) - C_bar =
        ∑ j ∈ Finset.Iic k, (c (t₀ + j) - C_bar) := by
      have h_Iic : Finset.Iic k = Finset.range (k + 1) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_range]
        omega
      rw [h_Iic, Finset.sum_range_succ]
      ring
    rw [h_range_eq, posPart_eq_self.mpr (le_of_lt (h_pos k (Nat.lt_succ_self k)))]
    rw [← h_range_eq, Finset.sum_range_succ]
    ring

/-- Key queue-emptying step: if $\overline{Q}_{t_0} = 0$ and `SatisfiesEmf c C_bar W` holds with
$W > 0$, then there exists a step $d \in \{1, \dots, W\}$ such that $\overline{Q}_{t_0 + d} = 0$. -/
theorem exists_next_eirpQueue_zero_le_W {c : ℕ → ℝ} {C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (h_emf : SatisfiesEmf c C_bar W) {t₀ : ℕ}
    (hQ₀ : eirpQueue c C_bar t₀ = 0) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ W ∧ eirpQueue c C_bar (t₀ + d) = 0 := by
  classical
  have h_ex : ∃ δ : ℕ, ∑ j ∈ Finset.Iic δ, (c (t₀ + j) - C_bar) ≤ 0 := by
    rcases exists_delta_lt_window_sum_nonpos hW h_emf t₀ with ⟨δ, _, hδ⟩
    exact ⟨δ, hδ⟩
  set Δ := Nat.find h_ex
  have hΔ_spec : ∑ j ∈ Finset.Iic Δ, (c (t₀ + j) - C_bar) ≤ 0 := Nat.find_spec h_ex
  have hΔ_lt : Δ < W := by
    have h_le : Δ ≤ W - 1 := Nat.find_min' h_ex (sum_drift_window_nonpos hW h_emf t₀)
    omega
  have hΔ_min : ∀ m < Δ, 0 < ∑ j ∈ Finset.Iic m, (c (t₀ + j) - C_bar) := by
    intro m hm
    have h_not := Nat.find_min h_ex hm
    linarith
  refine ⟨Δ + 1, Nat.succ_pos Δ, hΔ_lt, ?_⟩
  rw [← Nat.add_assoc, eirpQueue_succ,
    eirpQueue_add_eq_sum_of_partial_pos c C_bar t₀ hQ₀ Δ hΔ_min]
  have h_sum_eq : (∑ j ∈ Finset.range Δ, (c (t₀ + j) - C_bar)) + c (t₀ + Δ) - C_bar =
      ∑ j ∈ Finset.Iic Δ, (c (t₀ + j) - C_bar) := by
    have h_Iic : Finset.Iic Δ = Finset.range (Δ + 1) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_range]
      omega
    rw [h_Iic, Finset.sum_range_succ]
    ring
  rw [h_sum_eq]
  exact posPart_eq_zero.mpr hΔ_spec

/-- Periodic emptying of the uninflated virtual queue: under the sliding-window EMF compliance
constraint `SatisfiesEmf c C_bar W` with $W > 0$, for any window $[t', \dots, t' + W - 1]$ of $W$
successive periods, there exists a period $t$ in the window where $\overline{Q}_t = 0$. -/
theorem prop4_exists_eirpQueue_eq_zero {c : ℕ → ℝ} {C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (h_emf : SatisfiesEmf c C_bar W) (t' : ℕ) :
    ∃ t ∈ Finset.Icc t' (t' + W - 1), eirpQueue c C_bar t = 0 := by
  induction t' using Nat.strong_induction_on with
  | ind t' ih =>
    by_cases ht'0 : eirpQueue c C_bar t' = 0
    · refine ⟨t', ?_, ht'0⟩
      rw [Finset.mem_Icc]
      omega
    · have ht'_pos : 0 < t' := by
        rcases t' with _ | n
        · exfalso
          exact ht'0 (eirpQueue_zero c C_bar)
        · exact Nat.succ_pos n
      rcases ih (t' - 1) (Nat.sub_lt ht'_pos zero_lt_one) with ⟨t₀, ht₀_mem, hQ₀⟩
      rw [Finset.mem_Icc] at ht₀_mem
      rcases lt_or_eq_of_le ht₀_mem.1 with ht₀_gt | ht₀_eq
      · refine ⟨t₀, ?_, hQ₀⟩
        rw [Finset.mem_Icc]
        omega
      · rcases exists_next_eirpQueue_zero_le_W hW h_emf hQ₀ with ⟨d, hd1, hdW, hQd⟩
        refine ⟨t₀ + d, ?_, hQd⟩
        rw [Finset.mem_Icc]
        omega

/-- Consequence of periodic virtual-queue emptying: as $\overline{Q}_t$ empties at least once in
every window of $W$ successive periods, the uninflated DPP control $\gamma_t^*$ peaks at the
budget $\Gamma_t$ at least once in every window $[t', \dots, t' + W - 1]$. -/
theorem prop4_dppControl_peaks_at_budget {c : ℕ → ℝ} {α V ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (h_emf : SatisfiesEmf c C_bar W) (t' : ℕ) :
    ∃ t ∈ Finset.Icc t' (t' + W - 1),
      dppControlPaper α V ρ C_bar (eirpQueue c C_bar t) (budget c ρ C_bar W t) =
        budget c ρ C_bar W t ∧
      dppControlExact α V ρ C_bar (eirpQueue c C_bar t) (budget c ρ C_bar W t) =
        budget c ρ C_bar W t := by
  rcases prop4_exists_eirpQueue_eq_zero hW h_emf t' with ⟨t, ht_mem, hQt⟩
  refine ⟨t, ht_mem, ?_, ?_⟩
  · simp [hQt]
  · simp [hQt]

end Papers.arxiv_2404_06624

end
