module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Maggi, Alois Herzog, Azra
   Zejnilagic, Christophe Grangeat, "Smooth Actual EIRP Control for EMF Compliance with Minimum
   Traffic Guarantees", arXiv:2404.06624 (v5), https://arxiv.org/abs/2404.06624. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06624.DPP

/-!
# Inflated Virtual Queue and Algorithm 4 Closed-Loop Smooth EIRP Control

This module formalizes Section IV-C (Equation (21) and Algorithm 4) of Lorenzo Maggi, Aloïs Herzog,
Azra Zejnilagic, and Christophe Grangeat, *Smooth Actual EIRP Control for EMF Compliance with
Minimum Traffic Guarantees* (`arXiv:2404.06624v5`), while re-exporting Sections IV-A--IV-B and
Appendix G from `Papers.«arxiv-2404.06624».DPP`.

## Main declarations

- `Papers.«arxiv-2404.06624».eirpQueueBeta`, `Papers.«arxiv-2404.06624».eirpQueueBeta_anti_beta`,
  `Papers.«arxiv-2404.06624».eirpQueue_le_eirpQueueBeta`,
  `Papers.«arxiv-2404.06624».eirpQueueBeta_ge_of_ge_threshold`,
  `Papers.«arxiv-2404.06624».eirpQueueBeta_pos_of_ge_threshold`:
  The $\beta$-inflated virtual queue $\overline{Q}^\beta_{t+1} = [\overline{Q}^\beta_t + c_t -
  \beta \overline{C}]^+$ ($0 \le \beta < 1$) and proof that decreasing $\beta$ inflates the queue
  and prevents periodic queue emptying under sustained load $c_t \ge \overline{C}$.
- `Papers.«arxiv-2404.06624».dppControlPaper_mono_V`,
  `Papers.«arxiv-2404.06624».dppControlPaper_anti_Q`,
  `Papers.«arxiv-2404.06624».dppControlExact_mono_V`,
  `Papers.«arxiv-2404.06624».dppControlExact_anti_Q`:
  Monotonicity in the smoothness weight $V$ and antitonicity in the virtual queue backlog $Q$ for
  both the paper's DPP control rule and the exact surrogate minimizer.
- `Papers.«arxiv-2404.06624».alg4Control`, `Papers.«arxiv-2404.06624».alg4ControlExact`,
  `Papers.«arxiv-2404.06624».alg4Control_mono_beta`,
  `Papers.«arxiv-2404.06624».alg4ControlExact_mono_beta`,
  `Papers.«arxiv-2404.06624».alg4Control_mono_V`,
  `Papers.«arxiv-2404.06624».alg4ControlExact_mono_V`:
  Algorithm 4 period-$t$ control policies combining Algorithm 2's budget $\Gamma_t$ with the
  $\beta$-inflated queue $\overline{Q}^\beta_t$, together with monotonicity in $\beta$ and $V$.
- `Papers.«arxiv-2404.06624».alg4_isFeasibleTrajectory`,
  `Papers.«arxiv-2404.06624».alg4Exact_isFeasibleTrajectory`,
  `Papers.«arxiv-2404.06624».alg4_closedLoop_nonvacuous`:
  Closed-loop EMF compliance and minimum traffic guarantee theorems for Algorithm 4 given any
  cap-respecting consumption history, plus an explicit non-vacuity witness.
- `Papers.«arxiv-2404.06624».alg4ClosedLoopPrefix`,
  `Papers.«arxiv-2404.06624».alg4ClosedLoop_c`, `Papers.«arxiv-2404.06624».alg4ClosedLoop_gamma`,
  `Papers.«arxiv-2404.06624».alg4ClosedLoop_c_eq`,
  `Papers.«arxiv-2404.06624».alg4ClosedLoop_gamma_eq`,
  `Papers.«arxiv-2404.06624».alg4ClosedLoop_isFeasibleTrajectory`,
  `Papers.«arxiv-2404.06624».alg4ExactClosedLoopPrefix`,
  `Papers.«arxiv-2404.06624».alg4ExactClosedLoop_c`,
  `Papers.«arxiv-2404.06624».alg4ExactClosedLoop_gamma`,
  `Papers.«arxiv-2404.06624».alg4ExactClosedLoop_c_eq`,
  `Papers.«arxiv-2404.06624».alg4ExactClosedLoop_gamma_eq`,
  `Papers.«arxiv-2404.06624».alg4ExactClosedLoop_isFeasibleTrajectory`,
  `Papers.«arxiv-2404.06624».alg4ClosedLoop_demand_witness`:
  Causal response-driven closed-loop execution of Algorithm 4 via finite-prefix recursion for
  any cap-respecting consumption response $c_t(\gamma_t) \in [0, \gamma_t]$, proving
  full trajectory feasibility and instantiating a non-constant demand-capped trajectory.

## Source correspondence

- Equation (`eq:barQ_mod`) (`EIRP_control_arxiv.tex:391-394`):
  `eirpQueueBeta`, `eirpQueueBeta_zero`, `eirpQueueBeta_succ`, `eirpQueueBeta_one`,
  `eirpQueueBeta_nonneg`, `eirpQueueBeta_anti_beta`, `eirpQueue_le_eirpQueueBeta`,
  `eirpQueueBeta_ge_of_ge_threshold`, `eirpQueueBeta_pos_of_ge_threshold`
- Algorithm 4 (`\label{alg:DPP}`, `EIRP_control_arxiv.tex:398-407, 420`):
  `dppControlPaper_mono_V`, `dppControlPaper_anti_Q`, `dppControlExact_mono_V`,
  `dppControlExact_anti_Q`, `alg4Control`, `alg4ControlExact`, `alg4Control_mono_beta`,
  `alg4ControlExact_mono_beta`, `alg4Control_mono_V`, `alg4ControlExact_mono_V`,
  `alg4_isFeasibleTrajectory`, `alg4Exact_isFeasibleTrajectory`, `alg4_closedLoop_nonvacuous`,
  `alg4ClosedLoopPrefix`, `alg4ClosedLoop_c`, `alg4ClosedLoop_gamma`,
  `alg4ClosedLoop_c_eq`, `alg4ClosedLoop_gamma_eq`, `alg4ClosedLoop_isFeasibleTrajectory`,
  `alg4ExactClosedLoopPrefix`, `alg4ExactClosedLoop_c`, `alg4ExactClosedLoop_gamma`,
  `alg4ExactClosedLoop_c_eq`, `alg4ExactClosedLoop_gamma_eq`,
  `alg4ExactClosedLoop_isFeasibleTrajectory`, `alg4ClosedLoop_demand_witness`
-/

public section

namespace Papers.arxiv_2404_06624

open Finset Filter Real

/-! ### Inflated Virtual Queue $\overline{Q}^\beta_t$, Monotonicity, and Algorithm 4 -/

/-- The $\beta$-inflated virtual queue
$\overline{Q}^\beta_{t+1} = [\overline{Q}^\beta_t + c_t - \beta \overline{C}]^+$ with
$\overline{Q}^\beta_0 = 0$ and $0 \le \beta < 1$ (`EIRP_control_arxiv.tex:392`, Eq. (21)). -/
def eirpQueueBeta (c : ℕ → ℝ) (β C_bar : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (eirpQueueBeta c β C_bar t + c t - β * C_bar)⁺

@[simp]
lemma eirpQueueBeta_zero (c : ℕ → ℝ) (β C_bar : ℝ) :
    eirpQueueBeta c β C_bar 0 = 0 := by rfl

@[simp]
lemma eirpQueueBeta_succ (c : ℕ → ℝ) (β C_bar : ℝ) (t : ℕ) :
    eirpQueueBeta c β C_bar (t + 1) = (eirpQueueBeta c β C_bar t + c t - β * C_bar)⁺ := by rfl

@[simp]
lemma eirpQueueBeta_one (c : ℕ → ℝ) (C_bar : ℝ) (t : ℕ) :
    eirpQueueBeta c 1 C_bar t = eirpQueue c C_bar t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

lemma eirpQueueBeta_nonneg (c : ℕ → ℝ) (β C_bar : ℝ) (t : ℕ) :
    0 ≤ eirpQueueBeta c β C_bar t := by
  induction t with
  | zero => simp
  | succ t _ => exact posPart_nonneg _

/-- Decreasing $\beta$ inflates the virtual queue $\overline{Q}^\beta_t$
(`EIRP_control_arxiv.tex:394, 420`). -/
theorem eirpQueueBeta_anti_beta (c : ℕ → ℝ) {β₁ β₂ C_bar : ℝ}
    (hβ : β₁ ≤ β₂) (hC : 0 ≤ C_bar) (t : ℕ) :
    eirpQueueBeta c β₂ C_bar t ≤ eirpQueueBeta c β₁ C_bar t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [eirpQueueBeta_succ]
    apply posPart_mono
    nlinarith

/-- For $\beta \in [0, 1)$, the inflated virtual queue dominates the uninflated queue:
$\overline{Q}_t \le \overline{Q}^\beta_t$ for all $t \ge 0$ (`EIRP_control_arxiv.tex:392-394`). -/
theorem eirpQueue_le_eirpQueueBeta (c : ℕ → ℝ) {β C_bar : ℝ}
    (hβ : β ≤ 1) (hC : 0 ≤ C_bar) (t : ℕ) :
    eirpQueue c C_bar t ≤ eirpQueueBeta c β C_bar t := by
  rw [← eirpQueueBeta_one c C_bar t]
  exact eirpQueueBeta_anti_beta c hβ hC t

/-- Under sustained load $c_s \ge \overline{C}$, the $\beta$-inflated virtual queue satisfies
$\overline{Q}^\beta_t \ge t (1 - \beta) \overline{C}$ for all $t \ge 0$
(`EIRP_control_arxiv.tex:391-394`). -/
theorem eirpQueueBeta_ge_of_ge_threshold (c : ℕ → ℝ) (β C_bar : ℝ) (t : ℕ)
    (hc : ∀ s < t, C_bar ≤ c s) :
    (t : ℝ) * (1 - β) * C_bar ≤ eirpQueueBeta c β C_bar t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h_ih := ih (fun s hs ↦ hc s (Nat.lt_succ_of_lt hs))
    have h_ct := hc t (Nat.lt_succ_self t)
    rw [eirpQueueBeta_succ]
    refine le_trans ?_ (le_posPart _)
    push_cast
    nlinarith

/-- When $\beta < 1$, $\overline{C} > 0$, and $c_s \ge \overline{C}$ for all $s < t$ with $t \ge 1$,
$\overline{Q}^\beta_t > 0$, preventing the periodic queue emptying of Proposition 4
(`EIRP_control_arxiv.tex:391-394`). -/
theorem eirpQueueBeta_pos_of_ge_threshold (c : ℕ → ℝ) {β C_bar : ℝ}
    (hβ : β < 1) (hC : 0 < C_bar) {t : ℕ} (ht : 0 < t)
    (hc : ∀ s < t, C_bar ≤ c s) :
    0 < eirpQueueBeta c β C_bar t := by
  have h_ge := eirpQueueBeta_ge_of_ge_threshold c β C_bar t hc
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h1 : 0 < 1 - β := sub_pos.mpr hβ
  have h_prod : 0 < (t : ℝ) * (1 - β) * C_bar := mul_pos (mul_pos ht_pos h1) hC
  exact lt_of_lt_of_le h_prod h_ge

/-- Monotonicity of `dppControlPaper` in $V$ (`EIRP_control_arxiv.tex:420`). -/
theorem dppControlPaper_mono_V {α V₁ V₂ ρ C_bar Q Γ : ℝ}
    (hV : V₁ ≤ V₂) :
    dppControlPaper α V₁ ρ C_bar Q Γ ≤ dppControlPaper α V₂ ρ C_bar Q Γ := by
  rw [dppControlPaper_def, dppControlPaper_def]
  split_ifs with hQ
  · exact le_refl Γ
  · push Not at hQ
    have hQ_pow : 0 ≤ Q ^ (1 / α) := Real.rpow_nonneg (le_of_lt hQ) (1 / α)
    exact min_le_min_right Γ (max_le_max_right (ρ * C_bar) (div_le_div_of_nonneg_right hV hQ_pow))

/-- Antitonicity of `dppControlPaper` in queue backlog $Q$ (`EIRP_control_arxiv.tex:373, 420`). -/
theorem dppControlPaper_anti_Q {α V ρ C_bar Q₁ Q₂ Γ : ℝ}
    (hα : 0 < α) (hV : 0 ≤ V) (hQ : Q₁ ≤ Q₂) :
    dppControlPaper α V ρ C_bar Q₂ Γ ≤ dppControlPaper α V ρ C_bar Q₁ Γ := by
  rw [dppControlPaper_def, dppControlPaper_def]
  split_ifs with h1 h2 h2
  · exact le_refl Γ
  · linarith
  · exact min_le_right _ Γ
  · push Not at h1 h2
    refine min_le_min_right Γ (max_le_max_right (ρ * C_bar) ?_)
    have h_pow_pos : 0 < Q₁ ^ (1 / α) := Real.rpow_pos_of_pos h2 (1 / α)
    have h_pow_le : Q₁ ^ (1 / α) ≤ Q₂ ^ (1 / α) :=
      Real.rpow_le_rpow (le_of_lt h2) hQ (le_of_lt (one_div_pos.mpr hα))
    exact div_le_div_of_nonneg_left hV h_pow_pos h_pow_le

/-- Monotonicity of `dppControlExact` in $V$ (`EIRP_control_arxiv.tex:420`). -/
theorem dppControlExact_mono_V {α V₁ V₂ ρ C_bar Q Γ : ℝ}
    (hα : 0 < α) (hV₁ : 0 ≤ V₁) (hV : V₁ ≤ V₂) :
    dppControlExact α V₁ ρ C_bar Q Γ ≤ dppControlExact α V₂ ρ C_bar Q Γ := by
  rw [dppControlExact_def, dppControlExact_def]
  split_ifs with hQ
  · exact le_refl Γ
  · push Not at hQ
    refine min_le_min_right Γ (max_le_max_right (ρ * C_bar) ?_)
    exact Real.rpow_le_rpow (div_nonneg hV₁ (le_of_lt hQ))
      (div_le_div_of_nonneg_right hV (le_of_lt hQ)) (le_of_lt (one_div_pos.mpr hα))

/-- Antitonicity of `dppControlExact` in queue backlog $Q$ (`EIRP_control_arxiv.tex:373, 420`). -/
theorem dppControlExact_anti_Q {α V ρ C_bar Q₁ Q₂ Γ : ℝ}
    (hα : 0 < α) (hV : 0 ≤ V) (hQ : Q₁ ≤ Q₂) :
    dppControlExact α V ρ C_bar Q₂ Γ ≤ dppControlExact α V ρ C_bar Q₁ Γ := by
  rw [dppControlExact_def, dppControlExact_def]
  split_ifs with h1 h2 h2
  · exact le_refl Γ
  · linarith
  · exact min_le_right _ Γ
  · push Not at h1 h2
    refine min_le_min_right Γ (max_le_max_right (ρ * C_bar) ?_)
    have hQ₂_pos : 0 < Q₂ := lt_of_lt_of_le h2 hQ
    exact Real.rpow_le_rpow (div_nonneg hV (le_of_lt hQ₂_pos))
      (div_le_div_of_nonneg_left hV h2 hQ) (le_of_lt (one_div_pos.mpr hα))

/-- Algorithm 4 period-$t$ DPP control ${\gamma_t^\beta}^* =
\min(\max(V / (\overline{Q}^\beta_t)^{1/\alpha}, \rho \overline{C}), \Gamma_t)$ using the budget
$\Gamma_t$ from Algorithm 2 and the $\beta$-inflated virtual queue $\overline{Q}^\beta_t$
(`\label{alg:DPP}`, `EIRP_control_arxiv.tex:398-407`). -/
noncomputable def alg4Control (c : ℕ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  dppControlPaper α V ρ C_bar (eirpQueueBeta c β C_bar t) (alg2Budget c ρ C_bar W t)

lemma alg4Control_def (c : ℕ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    alg4Control c α V β ρ C_bar W t =
      dppControlPaper α V ρ C_bar (eirpQueueBeta c β C_bar t) (alg2Budget c ρ C_bar W t) := by rfl

/-- Algorithm 4 with the exact surrogate minimizer $(V / \overline{Q}^\beta_t)^{1/\alpha}$
(`EIRP_control_arxiv.tex:368-370, 398-407`). -/
noncomputable def alg4ControlExact (c : ℕ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  dppControlExact α V ρ C_bar (eirpQueueBeta c β C_bar t) (alg2Budget c ρ C_bar W t)

lemma alg4ControlExact_def (c : ℕ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    alg4ControlExact c α V β ρ C_bar W t =
      dppControlExact α V ρ C_bar (eirpQueueBeta c β C_bar t) (alg2Budget c ρ C_bar W t) := by rfl

/-- Decreasing $\beta$ makes Algorithm 4 more conservative (`EIRP_control_arxiv.tex:420`):
for a fixed consumption history $c$, $\beta_1 \le \beta_2$ implies
$\gamma_t^{\beta_1,*} \le \gamma_t^{\beta_2,*}$. -/
theorem alg4Control_mono_beta (c : ℕ → ℝ) {α V β₁ β₂ ρ C_bar : ℝ}
    (hα : 0 < α) (hV : 0 ≤ V) (hC : 0 ≤ C_bar) (hβ : β₁ ≤ β₂) (W t : ℕ) :
    alg4Control c α V β₁ ρ C_bar W t ≤ alg4Control c α V β₂ ρ C_bar W t := by
  rw [alg4Control_def, alg4Control_def]
  exact dppControlPaper_anti_Q hα hV (eirpQueueBeta_anti_beta c hβ hC t)

/-- Decreasing $\beta$ likewise makes `alg4ControlExact` more conservative
(`EIRP_control_arxiv.tex:420`). -/
theorem alg4ControlExact_mono_beta (c : ℕ → ℝ) {α V β₁ β₂ ρ C_bar : ℝ}
    (hα : 0 < α) (hV : 0 ≤ V) (hC : 0 ≤ C_bar) (hβ : β₁ ≤ β₂) (W t : ℕ) :
    alg4ControlExact c α V β₁ ρ C_bar W t ≤ alg4ControlExact c α V β₂ ρ C_bar W t := by
  rw [alg4ControlExact_def, alg4ControlExact_def]
  exact dppControlExact_anti_Q hα hV (eirpQueueBeta_anti_beta c hβ hC t)

/-- Increasing the smoothness weight $V$ increases `alg4Control` for a fixed consumption history
(`EIRP_control_arxiv.tex:420`). -/
theorem alg4Control_mono_V (c : ℕ → ℝ) {α V₁ V₂ β ρ C_bar : ℝ}
    (hV : V₁ ≤ V₂) (W t : ℕ) :
    alg4Control c α V₁ β ρ C_bar W t ≤ alg4Control c α V₂ β ρ C_bar W t := by
  rw [alg4Control_def, alg4Control_def]
  exact dppControlPaper_mono_V hV

/-- Increasing the smoothness weight $V$ likewise increases `alg4ControlExact` for a fixed
consumption history (`EIRP_control_arxiv.tex:420`). -/
theorem alg4ControlExact_mono_V (c : ℕ → ℝ) {α V₁ V₂ β ρ C_bar : ℝ}
    (hα : 0 < α) (hV₁ : 0 ≤ V₁) (hV : V₁ ≤ V₂) (W t : ℕ) :
    alg4ControlExact c α V₁ β ρ C_bar W t ≤ alg4ControlExact c α V₂ β ρ C_bar W t := by
  rw [alg4ControlExact_def, alg4ControlExact_def]
  exact dppControlExact_mono_V hα hV₁ hV

/-- Closed-loop EMF compliance and minimum traffic guarantee theorem for Algorithm 4
(`EIRP_control_arxiv.tex:65-66, 398-407`):
Under the standing assumptions $W > 0$, $\overline{C} \ge 0$, and $\rho \in [0, 1]$, whenever
consumption $c_t$ respects the DPP control cap $0 \le c_t \le {\gamma_t^\beta}^*$, the exact
budget automatically stays above $\rho \overline{C}$ at every period $t \ge 0$, and Algorithm 4
guarantees both the minimum EIRP service level ${\gamma_t^\beta}^* \ge \rho \overline{C}$ and the
sliding-window actual EIRP EMF compliance bound at all times $t \ge 0$. -/
theorem alg4_isFeasibleTrajectory (c : ℕ → ℝ) {α V β ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hC : 0 ≤ C_bar) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h_cap : SatisfiesCap c (alg4Control c α V β ρ C_bar W)) :
    IsFeasibleTrajectory c (alg4Control c α V β ρ C_bar W) ρ C_bar W := by
  have hρC : 0 ≤ ρ * C_bar := mul_nonneg hρ0 hC
  have h_le_budget : ∀ s : ℕ, c s ≤ budget c ρ C_bar W s := by
    intro s
    calc c s ≤ alg4Control c α V β ρ C_bar W s :=
          ((satisfiesCapAt_iff _ _ s).mp ((satisfiesCap_iff _ _).mp h_cap s)).2
      _ ≤ alg2Budget c ρ C_bar W s := by
          rw [alg4Control_def]
          exact dppControlPaper_le_budget _ _ _ _ _ _
      _ = budget c ρ C_bar W s := alg2Budget_eq_budget c hW hρC s
  have h_budget_ge : ∀ t : ℕ, ρ * C_bar ≤ budget c ρ C_bar W t :=
    fun t ↦ budget_ge_minService_of_le_budget c hC hρ1 t (fun s _ ↦ h_le_budget s)
  have h_mem : ∀ t : ℕ,
      alg4Control c α V β ρ C_bar W t ∈ Set.Icc (ρ * C_bar) (budget c ρ C_bar W t) := by
    intro t
    rw [alg4Control_def, alg2Budget_eq_budget c hW hρC t]
    exact dppControlPaper_mem_Icc α V (eirpQueueBeta c β C_bar t) (h_budget_ge t)
  exact prop1_isFeasibleTrajectory_of_le_budget c (alg4Control c α V β ρ C_bar W) hW hρC
    h_cap ((satisfiesMinService_iff _ _ _).mpr fun t ↦
      (satisfiesMinServiceAt_iff _ _ _ t).mpr (h_mem t).1) (fun t ↦ (h_mem t).2)

/-- Closed-loop feasibility theorem for `alg4ControlExact` under the paper's standing assumptions
$W > 0$, $\overline{C} \ge 0$, $\rho \in [0, 1]$, and $0 \le c_t \le \gamma_t$. -/
theorem alg4Exact_isFeasibleTrajectory (c : ℕ → ℝ) {α V β ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hC : 0 ≤ C_bar) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h_cap : SatisfiesCap c (alg4ControlExact c α V β ρ C_bar W)) :
    IsFeasibleTrajectory c (alg4ControlExact c α V β ρ C_bar W) ρ C_bar W := by
  have hρC : 0 ≤ ρ * C_bar := mul_nonneg hρ0 hC
  have h_le_budget : ∀ s : ℕ, c s ≤ budget c ρ C_bar W s := by
    intro s
    calc c s ≤ alg4ControlExact c α V β ρ C_bar W s :=
          ((satisfiesCapAt_iff _ _ s).mp ((satisfiesCap_iff _ _).mp h_cap s)).2
      _ ≤ alg2Budget c ρ C_bar W s := by
          rw [alg4ControlExact_def]
          exact dppControlExact_le_budget _ _ _ _ _ _
      _ = budget c ρ C_bar W s := alg2Budget_eq_budget c hW hρC s
  have h_budget_ge : ∀ t : ℕ, ρ * C_bar ≤ budget c ρ C_bar W t :=
    fun t ↦ budget_ge_minService_of_le_budget c hC hρ1 t (fun s _ ↦ h_le_budget s)
  have h_mem : ∀ t : ℕ,
      alg4ControlExact c α V β ρ C_bar W t ∈ Set.Icc (ρ * C_bar) (budget c ρ C_bar W t) := by
    intro t
    rw [alg4ControlExact_def, alg2Budget_eq_budget c hW hρC t]
    exact dppControlExact_mem_Icc α V (eirpQueueBeta c β C_bar t) (h_budget_ge t)
  exact prop1_isFeasibleTrajectory_of_le_budget c (alg4ControlExact c α V β ρ C_bar W) hW hρC
    h_cap ((satisfiesMinService_iff _ _ _).mpr fun t ↦
      (satisfiesMinServiceAt_iff _ _ _ t).mpr (h_mem t).1) (fun t ↦ (h_mem t).2)

/-- Intended-domain non-vacuity witness for `alg4_isFeasibleTrajectory` and
`alg4Exact_isFeasibleTrajectory`: with $W = 4$, $\overline{C} = 2$, $\rho = 1/2$, $\alpha = 1$,
$V = 4$, $\beta = 1/2$, the non-constant consumption profile $c_0 = 3$, $c_t = 1$ ($t \ge 1$)
satisfies all hypotheses jointly and yields a feasible closed-loop trajectory. -/
theorem alg4_closedLoop_nonvacuous :
    ∃ c : ℕ → ℝ,
      c 0 ≠ c 1 ∧
      SatisfiesCap c (alg4Control c 1 4 (1 / 2) (1 / 2) 2 4) ∧
      IsFeasibleTrajectory c (alg4Control c 1 4 (1 / 2) (1 / 2) 2 4) (1 / 2) 2 4 := by
  let c : ℕ → ℝ := fun t ↦ if t = 0 then 3 else 1
  have h_cap : SatisfiesCap c (alg4Control c 1 4 (1 / 2) (1 / 2) 2 4) := by
    rw [satisfiesCap_iff]
    intro t
    rw [satisfiesCapAt_iff]
    refine ⟨by dsimp only [c]; split_ifs <;> norm_num, ?_⟩
    rw [alg4Control_def, alg2Budget_eq_budget c (by norm_num : 0 < 4) (by norm_num)]
    have h_om_le : omega c (1 / 2) 2 4 t ≤ 2 := by
      rw [omega_def, omegaN_le_iff]
      intro k hk
      rw [excessSum_def]
      calc ∑ i ∈ Finset.Icc 1 k, (c (t - i) - 1 / 2 * 2)
          ≤ ∑ i ∈ Finset.Icc 1 k, (if t - i = 0 then (2 : ℝ) else 0) := by
            refine Finset.sum_le_sum (fun i _ ↦ ?_)
            dsimp only [c]
            split_ifs <;> norm_num
        _ ≤ 2 := by
            by_cases h_mem : t ∈ Finset.Icc 1 k
            · have h_eq : ∑ i ∈ Finset.Icc 1 k, (if t - i = 0 then (2 : ℝ) else 0) =
                  ∑ i ∈ Finset.Icc 1 k, (if i = t then (2 : ℝ) else 0) := by
                refine Finset.sum_congr rfl (fun i hi ↦ ?_)
                rw [Finset.mem_Icc] at hi
                have h_iff : t - i = 0 ↔ i = t := by omega
                simp [h_iff]
              rw [h_eq, Finset.sum_ite_eq' (Finset.Icc 1 k) t (fun _ ↦ (2 : ℝ))]
              simp [h_mem]
            · have h_zero : ∀ i ∈ Finset.Icc 1 k, (if t - i = 0 then (2 : ℝ) else 0) = 0 := by
                intro i hi
                rw [Finset.mem_Icc] at hi h_mem
                have hne : t - i ≠ 0 := by omega
                simp [hne]
              rw [Finset.sum_eq_zero h_zero]
              norm_num
    have hB_ge : (3 : ℝ) ≤ budget c (1 / 2) 2 4 t := by
      rw [budget_def]
      linarith
    rcases t with _ | t'
    · rw [eirpQueueBeta_zero, dppControlPaper_of_nonpos _ _ _ _ (le_refl 0)]
      simpa [c] using hB_ge
    · have h_mem := dppControlPaper_mem_Icc (1 : ℝ) 4 (eirpQueueBeta c (1 / 2) 2 (t' + 1))
        (by linarith : (1 / 2 : ℝ) * 2 ≤ budget c (1 / 2) 2 4 (t' + 1))
      have h_ge_one : (1 : ℝ) ≤ dppControlPaper 1 4 (1 / 2) 2
          (eirpQueueBeta c (1 / 2) 2 (t' + 1)) (budget c (1 / 2) 2 4 (t' + 1)) := by
        linarith [h_mem.1]
      simpa [c] using h_ge_one
  refine ⟨c, by norm_num [c], h_cap, ?_⟩
  exact alg4_isFeasibleTrajectory c (by norm_num : 0 < 4) (by norm_num) (by norm_num)
    (by norm_num) h_cap

/-! ### Causal Response-Driven Closed-Loop Execution of Algorithm 4 -/

private lemma eirpQueueBeta_congr_lt {c₁ c₂ : ℕ → ℝ} (β C_bar : ℝ) {t : ℕ}
    (hc : ∀ s < t, c₁ s = c₂ s) :
    eirpQueueBeta c₁ β C_bar t = eirpQueueBeta c₂ β C_bar t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [eirpQueueBeta_succ]
    rw [ih (fun s hs ↦ hc s (Nat.lt_succ_of_lt hs)), hc t (Nat.lt_succ_self t)]

private lemma budget_congr_lt {c₁ c₂ : ℕ → ℝ} (ρ C_bar : ℝ) (W : ℕ) {t : ℕ}
    (hc : ∀ s < t, c₁ s = c₂ s) :
    budget c₁ ρ C_bar W t = budget c₂ ρ C_bar W t := by
  rcases t with _ | t
  · simp
  · have h_ex : ∀ k, excessSum c₁ ρ C_bar (t + 1) k = excessSum c₂ ρ C_bar (t + 1) k := by
      intro k
      rw [excessSum_def, excessSum_def]
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      rw [Finset.mem_Icc] at hi
      rw [hc (t + 1 - i) (by omega)]
    rw [budget_def, budget_def, omega_def, omega_def]
    congr 1
    apply le_antisymm <;> rw [omegaN_le_iff] <;> intro k hk
    · rw [h_ex k]
      exact excessSum_le_omegaN c₂ ρ C_bar (t + 1) hk
    · rw [← h_ex k]
      exact excessSum_le_omegaN c₁ ρ C_bar (t + 1) hk

private lemma alg4Control_congr_lt {c₁ c₂ : ℕ → ℝ} (α V β ρ C_bar : ℝ) {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) {t : ℕ} (hc : ∀ s < t, c₁ s = c₂ s) :
    alg4Control c₁ α V β ρ C_bar W t = alg4Control c₂ α V β ρ C_bar W t := by
  rw [alg4Control_def, alg4Control_def, eirpQueueBeta_congr_lt β C_bar hc,
    alg2Budget_eq_budget c₁ hW hρC t, alg2Budget_eq_budget c₂ hW hρC t,
    budget_congr_lt ρ C_bar W hc]

private lemma alg4ControlExact_congr_lt {c₁ c₂ : ℕ → ℝ} (α V β ρ C_bar : ℝ) {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) {t : ℕ} (hc : ∀ s < t, c₁ s = c₂ s) :
    alg4ControlExact c₁ α V β ρ C_bar W t = alg4ControlExact c₂ α V β ρ C_bar W t := by
  rw [alg4ControlExact_def, alg4ControlExact_def, eirpQueueBeta_congr_lt β C_bar hc,
    alg2Budget_eq_budget c₁ hW hρC t, alg2Budget_eq_budget c₂ hW hρC t,
    budget_congr_lt ρ C_bar W hc]

/-- Finite-prefix consumption trajectory generated inductively over $n$ steps by pairing
Algorithm 4 (`alg4Control`) with a per-period response map `cResp : ℕ → ℝ → ℝ`
(`EIRP_control_arxiv.tex:398-407`, Eq. (5)). -/
noncomputable def alg4ClosedLoopPrefix (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W : ℕ) :
    ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev := alg4ClosedLoopPrefix cResp α V β ρ C_bar W n
    fun s ↦ if s = n then cResp n (alg4Control prev α V β ρ C_bar W n) else prev s

@[simp]
lemma alg4ClosedLoopPrefix_zero (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W s : ℕ) :
    alg4ClosedLoopPrefix cResp α V β ρ C_bar W 0 s = 0 := by rfl

@[simp]
lemma alg4ClosedLoopPrefix_succ (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W n s : ℕ) :
    alg4ClosedLoopPrefix cResp α V β ρ C_bar W (n + 1) s =
      if s = n then
        cResp n (alg4Control (alg4ClosedLoopPrefix cResp α V β ρ C_bar W n) α V β ρ C_bar W n)
      else
        alg4ClosedLoopPrefix cResp α V β ρ C_bar W n s := by rfl

private lemma alg4ClosedLoopPrefix_eq_of_lt_le (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W : ℕ)
    {s n m : ℕ} (hsn : s < n) (hnm : n ≤ m) :
    alg4ClosedLoopPrefix cResp α V β ρ C_bar W m s =
      alg4ClosedLoopPrefix cResp α V β ρ C_bar W n s := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [alg4ClosedLoopPrefix_succ, ite_eq_right_iff.mpr (by intro h; omega), ih]

/-- Closed-loop EIRP control sequence ${\gamma_t^\beta}^*$ produced by Algorithm 4 under the
causal consumption response `cResp` (`EIRP_control_arxiv.tex:398-407`). -/
noncomputable def alg4ClosedLoop_gamma (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  alg4Control (alg4ClosedLoopPrefix cResp α V β ρ C_bar W t) α V β ρ C_bar W t

lemma alg4ClosedLoop_gamma_def (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    alg4ClosedLoop_gamma cResp α V β ρ C_bar W t =
      alg4Control (alg4ClosedLoopPrefix cResp α V β ρ C_bar W t) α V β ρ C_bar W t := by rfl

/-- Closed-loop EIRP consumption sequence $c_t = c_t({\gamma_t^\beta}^*)$ realized under the
causal response `cResp` (`EIRP_control_arxiv.tex:113, 398-407`). -/
noncomputable def alg4ClosedLoop_c (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  alg4ClosedLoopPrefix cResp α V β ρ C_bar W (t + 1) t

lemma alg4ClosedLoop_c_def (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    alg4ClosedLoop_c cResp α V β ρ C_bar W t =
      alg4ClosedLoopPrefix cResp α V β ρ C_bar W (t + 1) t := by rfl

/-- At every period $t \ge 0$, the closed-loop consumption equals the response to the period-$t$
Algorithm 4 control: $c_t = c_t(\gamma_t)$. -/
theorem alg4ClosedLoop_c_eq (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    alg4ClosedLoop_c cResp α V β ρ C_bar W t =
      cResp t (alg4ClosedLoop_gamma cResp α V β ρ C_bar W t) := by
  simp [alg4ClosedLoop_c_def, alg4ClosedLoop_gamma_def]

/-- At every period $t \ge 0$, the closed-loop control equals Algorithm 4 evaluated on the
realized closed-loop consumption trajectory: $\gamma_t = {\gamma_t^\beta}^*(c)$. -/
theorem alg4ClosedLoop_gamma_eq (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (t : ℕ) :
    alg4ClosedLoop_gamma cResp α V β ρ C_bar W t =
      alg4Control (alg4ClosedLoop_c cResp α V β ρ C_bar W) α V β ρ C_bar W t := by
  rw [alg4ClosedLoop_gamma_def]
  refine alg4Control_congr_lt α V β ρ C_bar hW hρC (fun s hs ↦ ?_)
  rw [alg4ClosedLoop_c_def]
  exact alg4ClosedLoopPrefix_eq_of_lt_le cResp α V β ρ C_bar W (Nat.lt_succ_self s)
    (Nat.succ_le_of_lt hs)

/-- End-to-end closed-loop feasibility of Algorithm 4 (`EIRP_control_arxiv.tex:65-66, 398-407`):
for any causal consumption response satisfying Eq. (5) ($0 \le c_t(\gamma) \le \gamma$ whenever
$\gamma \ge 0$) and standing parameters $W > 0$, $\overline{C} \ge 0$, $\rho \in [0, 1]$, the
closed-loop trajectory `(alg4ClosedLoop_c, alg4ClosedLoop_gamma)` satisfies EMF compliance, the
control cap, and the minimum service guarantee at all periods $t \ge 0$. -/
theorem alg4ClosedLoop_isFeasibleTrajectory (cResp : ℕ → ℝ → ℝ)
    {α V β ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hC : 0 ≤ C_bar) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h_resp : ∀ (t : ℕ) (γ : ℝ), 0 ≤ γ → 0 ≤ cResp t γ ∧ cResp t γ ≤ γ) :
    IsFeasibleTrajectory
      (alg4ClosedLoop_c cResp α V β ρ C_bar W)
      (alg4ClosedLoop_gamma cResp α V β ρ C_bar W) ρ C_bar W := by
  set c := alg4ClosedLoop_c cResp α V β ρ C_bar W
  set γ := alg4ClosedLoop_gamma cResp α V β ρ C_bar W
  have hρC : 0 ≤ ρ * C_bar := mul_nonneg hρ0 hC
  have h_gamma_eq : γ = alg4Control c α V β ρ C_bar W := by
    funext t
    exact alg4ClosedLoop_gamma_eq cResp α V β ρ C_bar hW hρC t
  have h_cap : SatisfiesCap c (alg4Control c α V β ρ C_bar W) := by
    rw [satisfiesCap_iff]
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have h_le_budget : ∀ s < t, c s ≤ budget c ρ C_bar W s := by
        intro s hs
        have h_cs : c s ≤ alg4Control c α V β ρ C_bar W s :=
          ((satisfiesCapAt_iff _ _ s).mp (ih s hs)).2
        calc c s ≤ alg4Control c α V β ρ C_bar W s := h_cs
          _ ≤ alg2Budget c ρ C_bar W s := by
              rw [alg4Control_def]
              exact dppControlPaper_le_budget _ _ _ _ _ _
          _ = budget c ρ C_bar W s := alg2Budget_eq_budget c hW hρC s
      have h_budget_ge : ρ * C_bar ≤ budget c ρ C_bar W t :=
        budget_ge_minService_of_le_budget c hC hρ1 t h_le_budget
      have h_mem :
          alg4Control c α V β ρ C_bar W t ∈ Set.Icc (ρ * C_bar) (budget c ρ C_bar W t) := by
        rw [alg4Control_def, alg2Budget_eq_budget c hW hρC t]
        exact dppControlPaper_mem_Icc α V (eirpQueueBeta c β C_bar t) h_budget_ge
      have h_gamma_nonneg : 0 ≤ alg4Control c α V β ρ C_bar W t := le_trans hρC h_mem.1
      have h_ct : c t = cResp t (alg4Control c α V β ρ C_bar W t) := by
        have h1 : c t = cResp t (γ t) := alg4ClosedLoop_c_eq cResp α V β ρ C_bar W t
        rw [h1, h_gamma_eq]
      rw [satisfiesCapAt_iff, h_ct]
      exact h_resp t (alg4Control c α V β ρ C_bar W t) h_gamma_nonneg
  have h_feas := alg4_isFeasibleTrajectory c hW hC hρ0 hρ1 h_cap
  rwa [← h_gamma_eq] at h_feas

/-- Finite-prefix consumption trajectory generated inductively over $n$ steps by pairing
`alg4ControlExact` with a per-period response map `cResp : ℕ → ℝ → ℝ`. -/
noncomputable def alg4ExactClosedLoopPrefix (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W : ℕ) :
    ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev := alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W n
    fun s ↦ if s = n then cResp n (alg4ControlExact prev α V β ρ C_bar W n) else prev s

@[simp]
lemma alg4ExactClosedLoopPrefix_zero (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W s : ℕ) :
    alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W 0 s = 0 := by rfl

@[simp]
lemma alg4ExactClosedLoopPrefix_succ (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W n s : ℕ) :
    alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W (n + 1) s =
      if s = n then
        cResp n (alg4ControlExact (alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W n)
          α V β ρ C_bar W n)
      else
        alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W n s := by rfl

private lemma alg4ExactClosedLoopPrefix_eq_of_lt_le (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ)
    (W : ℕ) {s n m : ℕ} (hsn : s < n) (hnm : n ≤ m) :
    alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W m s =
      alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W n s := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [alg4ExactClosedLoopPrefix_succ, ite_eq_right_iff.mpr (by intro h; omega), ih]

/-- Closed-loop EIRP control sequence produced by `alg4ControlExact` under `cResp`. -/
noncomputable def alg4ExactClosedLoop_gamma (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    ℝ :=
  alg4ControlExact (alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W t) α V β ρ C_bar W t

lemma alg4ExactClosedLoop_gamma_def (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    alg4ExactClosedLoop_gamma cResp α V β ρ C_bar W t =
      alg4ControlExact (alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W t) α V β ρ C_bar W t := by
  rfl

/-- Closed-loop EIRP consumption sequence realized by `alg4ControlExact` under `cResp`. -/
noncomputable def alg4ExactClosedLoop_c (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W (t + 1) t

lemma alg4ExactClosedLoop_c_def (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    alg4ExactClosedLoop_c cResp α V β ρ C_bar W t =
      alg4ExactClosedLoopPrefix cResp α V β ρ C_bar W (t + 1) t := by rfl

/-- At every period $t \ge 0$, the closed-loop consumption under `alg4ControlExact` equals the
response to the period-$t$ control: $c_t = c_t(\gamma_t)$. -/
theorem alg4ExactClosedLoop_c_eq (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) (W t : ℕ) :
    alg4ExactClosedLoop_c cResp α V β ρ C_bar W t =
      cResp t (alg4ExactClosedLoop_gamma cResp α V β ρ C_bar W t) := by
  simp [alg4ExactClosedLoop_c_def, alg4ExactClosedLoop_gamma_def]

/-- At every period $t \ge 0$, the closed-loop control equals `alg4ControlExact` evaluated on the
realized closed-loop consumption trajectory. -/
theorem alg4ExactClosedLoop_gamma_eq (cResp : ℕ → ℝ → ℝ) (α V β ρ C_bar : ℝ) {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (t : ℕ) :
    alg4ExactClosedLoop_gamma cResp α V β ρ C_bar W t =
      alg4ControlExact (alg4ExactClosedLoop_c cResp α V β ρ C_bar W) α V β ρ C_bar W t := by
  rw [alg4ExactClosedLoop_gamma_def]
  refine alg4ControlExact_congr_lt α V β ρ C_bar hW hρC (fun s hs ↦ ?_)
  rw [alg4ExactClosedLoop_c_def]
  exact alg4ExactClosedLoopPrefix_eq_of_lt_le cResp α V β ρ C_bar W (Nat.lt_succ_self s)
    (Nat.succ_le_of_lt hs)

/-- End-to-end closed-loop feasibility of `alg4ControlExact` for any causal consumption response
satisfying $0 \le c_t(\gamma) \le \gamma$ whenever $\gamma \ge 0$ under $W > 0$,
$\overline{C} \ge 0$, and $\rho \in [0, 1]$. -/
theorem alg4ExactClosedLoop_isFeasibleTrajectory (cResp : ℕ → ℝ → ℝ)
    {α V β ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hC : 0 ≤ C_bar) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h_resp : ∀ (t : ℕ) (γ : ℝ), 0 ≤ γ → 0 ≤ cResp t γ ∧ cResp t γ ≤ γ) :
    IsFeasibleTrajectory
      (alg4ExactClosedLoop_c cResp α V β ρ C_bar W)
      (alg4ExactClosedLoop_gamma cResp α V β ρ C_bar W) ρ C_bar W := by
  set c := alg4ExactClosedLoop_c cResp α V β ρ C_bar W
  set γ := alg4ExactClosedLoop_gamma cResp α V β ρ C_bar W
  have hρC : 0 ≤ ρ * C_bar := mul_nonneg hρ0 hC
  have h_gamma_eq : γ = alg4ControlExact c α V β ρ C_bar W := by
    funext t
    exact alg4ExactClosedLoop_gamma_eq cResp α V β ρ C_bar hW hρC t
  have h_cap : SatisfiesCap c (alg4ControlExact c α V β ρ C_bar W) := by
    rw [satisfiesCap_iff]
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have h_le_budget : ∀ s < t, c s ≤ budget c ρ C_bar W s := by
        intro s hs
        have h_cs : c s ≤ alg4ControlExact c α V β ρ C_bar W s :=
          ((satisfiesCapAt_iff _ _ s).mp (ih s hs)).2
        calc c s ≤ alg4ControlExact c α V β ρ C_bar W s := h_cs
          _ ≤ alg2Budget c ρ C_bar W s := by
              rw [alg4ControlExact_def]
              exact dppControlExact_le_budget _ _ _ _ _ _
          _ = budget c ρ C_bar W s := alg2Budget_eq_budget c hW hρC s
      have h_budget_ge : ρ * C_bar ≤ budget c ρ C_bar W t :=
        budget_ge_minService_of_le_budget c hC hρ1 t h_le_budget
      have h_mem :
          alg4ControlExact c α V β ρ C_bar W t ∈ Set.Icc (ρ * C_bar) (budget c ρ C_bar W t) := by
        rw [alg4ControlExact_def, alg2Budget_eq_budget c hW hρC t]
        exact dppControlExact_mem_Icc α V (eirpQueueBeta c β C_bar t) h_budget_ge
      have h_gamma_nonneg : 0 ≤ alg4ControlExact c α V β ρ C_bar W t := le_trans hρC h_mem.1
      have h_ct : c t = cResp t (alg4ControlExact c α V β ρ C_bar W t) := by
        have h1 : c t = cResp t (γ t) := alg4ExactClosedLoop_c_eq cResp α V β ρ C_bar W t
        rw [h1, h_gamma_eq]
      rw [satisfiesCapAt_iff, h_ct]
      exact h_resp t (alg4ControlExact c α V β ρ C_bar W t) h_gamma_nonneg
  have h_feas := alg4Exact_isFeasibleTrajectory c hW hC hρ0 hρ1 h_cap
  rwa [← h_gamma_eq] at h_feas

/-- Concrete closed-loop instantiation of Algorithm 4 on a non-constant demand-capped response
$c_t(\gamma) = \min(d_t, \gamma)$ with alternating demand $d_t = 3$ for even $t$ and $d_t = 1$
for odd $t$, parameters $W = 4$, $\overline{C} = 2$, $\rho = 1/2$, $\alpha = 1$, $V = 4$,
$\beta = 1/2$, proving full trajectory feasibility and non-constant realized consumption
$c_0 \ne c_1$. -/
theorem alg4ClosedLoop_demand_witness :
    let cResp : ℕ → ℝ → ℝ := fun t γ ↦ min (if t % 2 = 0 then 3 else 1) γ
    IsFeasibleTrajectory
      (alg4ClosedLoop_c cResp 1 4 (1 / 2) (1 / 2) 2 4)
      (alg4ClosedLoop_gamma cResp 1 4 (1 / 2) (1 / 2) 2 4) (1 / 2) 2 4 ∧
    alg4ClosedLoop_c cResp 1 4 (1 / 2) (1 / 2) 2 4 0 ≠
      alg4ClosedLoop_c cResp 1 4 (1 / 2) (1 / 2) 2 4 1 := by
  intro cResp
  have h_resp : ∀ (t : ℕ) (γ : ℝ), 0 ≤ γ → 0 ≤ cResp t γ ∧ cResp t γ ≤ γ := by
    intro t γ hγ
    refine ⟨le_min ?_ hγ, min_le_right _ γ⟩
    change 0 ≤ if t % 2 = 0 then (3 : ℝ) else 1
    split_ifs <;> norm_num
  have h_feas :
      IsFeasibleTrajectory
        (alg4ClosedLoop_c cResp 1 4 (1 / 2) (1 / 2) 2 4)
        (alg4ClosedLoop_gamma cResp 1 4 (1 / 2) (1 / 2) 2 4) (1 / 2) 2 4 :=
    alg4ClosedLoop_isFeasibleTrajectory cResp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h_resp
  refine ⟨h_feas, ?_⟩
  have hc0 : alg4ClosedLoop_c cResp 1 4 (1 / 2) (1 / 2) 2 4 0 = 3 := by
    rw [alg4ClosedLoop_c_eq]
    have hγ0 : alg4ClosedLoop_gamma cResp 1 4 (1 / 2) (1 / 2) 2 4 0 = 5 := by
      rw [alg4ClosedLoop_gamma_def, alg4Control_def, eirpQueueBeta_zero,
        dppControlPaper_of_nonpos _ _ _ _ (le_refl 0),
        alg2Budget_eq_budget _ (by norm_num : 0 < 4) (by norm_num), budget_zero_time]
      norm_num
    rw [hγ0]
    change min (if 0 % 2 = 0 then (3 : ℝ) else 1) 5 = 3
    norm_num
  have hc1 : alg4ClosedLoop_c cResp 1 4 (1 / 2) (1 / 2) 2 4 1 = 1 := by
    rw [alg4ClosedLoop_c_eq]
    have hγ1 : (1 : ℝ) ≤ alg4ClosedLoop_gamma cResp 1 4 (1 / 2) (1 / 2) 2 4 1 := by
      rw [isFeasibleTrajectory_iff] at h_feas
      have h_min := ((satisfiesMinService_iff _ _ _).mp h_feas.2.2) 1
      rw [satisfiesMinServiceAt_iff] at h_min
      linarith
    change min (if 1 % 2 = 0 then (3 : ℝ) else 1)
      (alg4ClosedLoop_gamma cResp 1 4 (1 / 2) (1 / 2) 2 4 1) = 1
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte]
    exact min_eq_left hγ1
  rw [hc0, hc1]
  norm_num

end Papers.arxiv_2404_06624
