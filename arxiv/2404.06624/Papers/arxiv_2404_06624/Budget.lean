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

public import Papers.arxiv_2404_06624.Formulation

import Mathlib.Topology.Order.Basic

/-!
# EIRP Budget: Feasibility Characterization, Recursive Excess, and Algorithm 1

This module formalizes Section III (introduction and Section III-A) and Appendices A--B of
Lorenzo Maggi, Aloïs Herzog, Azra Zejnilagic, and Christophe Grangeat, *Smooth Actual EIRP Control
for EMF Compliance with Minimum Traffic Guarantees* (`arXiv:2404.06624v5`).

The positive part operator $[x]^+ = \max(x, 0)$ is represented by Mathlib's canonical
`PosPart.posPart` (`x⁺`).

## Main declarations

- `Papers.«arxiv-2404.06624».excessSum`: Cumulative excess consumption
  $a_{t,k} := \sum_{i=1}^k (c_{t-i} - \rho \overline{C})$.
- `Papers.«arxiv-2404.06624».omegaN`, `Papers.«arxiv-2404.06624».omega`:
  Auxiliary and sliding-window maximum excess $\Omega_t^n$ and $\Omega_t$.
- `Papers.«arxiv-2404.06624».budget`: Exact EIRP budget
  $\Gamma_t := \rho \overline{C} + \overline{C}(1 - \rho) W - \Omega_t$.
- `Papers.«arxiv-2404.06624».budget_eq_inf_windowSlack`,
  `Papers.«arxiv-2404.06624».prop1_feasible_sufficiency`,
  `Papers.«arxiv-2404.06624».prop1_budget_tightness`,
  `Papers.«arxiv-2404.06624».prop1_mem_feasibleSet_iff`,
  `Papers.«arxiv-2404.06624».prop1_mem_feasibleSet_iff_all_windows`,
  `Papers.«arxiv-2404.06624».prop1_exists_feasibleTrajectory_iff`:
  Proposition 1 characterizing the feasible EIRP control interval $[\rho \overline{C}, \Gamma_t]$
  both across all sliding windows containing period $t$ and as full-trajectory extensibility.
- `Papers.«arxiv-2404.06624».prop2_omegaN_succ_succ`,
  `Papers.«arxiv-2404.06624».budget_ge_minService_of_le_budget`,
  `Papers.«arxiv-2404.06624».budget_le_threshold_add_slack`,
  `Papers.«arxiv-2404.06624».tendsto_budget_nhdsWithin_one_of_le_budget`:
  Proposition 2 establishing $\Omega_{t+1}^{n+1} = [\Omega_t^n + c_t - \rho \overline{C}]^+$,
  the closed-loop invariance $\Gamma_t \ge \rho \overline{C}$ whenever $c_s \le \Gamma_s$ for
  $s < t$, and the closed-loop convergence $\Gamma_t(\rho) \to \overline{C}$ as $\rho \to 1^-$.
- `Papers.«arxiv-2404.06624».omegaFromScratch`, `Papers.«arxiv-2404.06624».budgetFromScratch`,
  `Papers.«arxiv-2404.06624».alg1_budgetFromScratch_eq_budget`:
  Algorithm 1 and proof that it computes the exact EIRP budget $\Gamma_t$ in $O(W)$ steps.

## Source correspondence

- Proposition 1 (`\label{thm:feasible}`, `EIRP_control_arxiv.tex:159-168, 459-468`):
  `omega`, `budget`, `budget_eq_inf_windowSlack`, `prop1_feasible_sufficiency`,
  `prop1_budget_tightness`, `prop1_mem_feasibleSet_iff`,
  `prop1_mem_feasibleSet_iff_all_windows`, `prop1_exists_feasibleTrajectory_iff`,
  `prop1_isFeasibleTrajectory_of_le_budget`
- Limit as $\rho \to 1$ (`EIRP_control_arxiv.tex:131`):
  `budget_eq_threshold_of_rho_eq_one`, `tendsto_budget_of_rho_nhds_one`,
  `budget_le_threshold_add_slack`, `tendsto_budget_nhdsWithin_one_of_le_budget`
- Equation (`eq:Omega_tn`) (`EIRP_control_arxiv.tex:181`): `omegaN`
- Proposition 2 (`\label{prop:recursive_Omega}`, `EIRP_control_arxiv.tex:189-194, 472-482`):
  `prop2_omegaN_succ_succ`
- Algorithm 1 (`\label{alg:omega_t_scratch}`, `EIRP_control_arxiv.tex:209-219`):
  `omegaFromScratch`, `budgetFromScratch`, `alg1_omegaFromScratch_eq_omega`,
  `alg1_budgetFromScratch_eq_budget`
-/

public section

namespace Papers.arxiv_2404_06624

open Finset Filter

/-! ### Cumulative Excess Consumption, $\Omega_t^n$, $\Omega_t$, and Budget $\Gamma_t$ -/

/-- The $k$-step cumulative excess consumption
$a_{t,k} := \sum_{i=1}^k (c_{t-i} - \rho \overline{C})$ prior to period $t$
(`EIRP_control_arxiv.tex:162, 475`). -/
def excessSum (c : ℕ → ℝ) (ρ C_bar : ℝ) (t k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, (c (t - i) - ρ * C_bar)

lemma excessSum_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (t k : ℕ) :
    excessSum c ρ C_bar t k = ∑ i ∈ Finset.Icc 1 k, (c (t - i) - ρ * C_bar) := by rfl

@[simp]
lemma excessSum_zero (c : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) :
    excessSum c ρ C_bar t 0 = 0 := by
  simp [excessSum]

/-- Expanding `excessSum` as $\sum_{i=1}^k c_{t-i} - k \rho \overline{C}$. -/
theorem excessSum_eq_sum_sub_mul (c : ℕ → ℝ) (ρ C_bar : ℝ) (t k : ℕ) :
    excessSum c ρ C_bar t k =
      (∑ i ∈ Finset.Icc 1 k, c (t - i)) - (k : ℝ) * (ρ * C_bar) := by
  rw [excessSum_def, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]

/-- The shift identity $a_{t+1, k+1} = a_{t,k} + c_t - \rho \overline{C}$ used in the proof of
Proposition 2 (`EIRP_control_arxiv.tex:476`). -/
theorem excessSum_succ_succ (c : ℕ → ℝ) (ρ C_bar : ℝ) (t k : ℕ) :
    excessSum c ρ C_bar (t + 1) (k + 1) =
      excessSum c ρ C_bar t k + c t - ρ * C_bar := by
  rw [excessSum_def, excessSum_def]
  have h_split : Finset.Icc 1 (k + 1) = ({1} : Finset ℕ) ∪ Finset.Icc 2 (k + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have h_disj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 (k + 1)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_Icc]
    omega
  rw [h_split, Finset.sum_union h_disj, Finset.sum_singleton, Nat.add_sub_cancel]
  have h_reindex : ∑ i ∈ Finset.Icc 2 (k + 1), (c (t + 1 - i) - ρ * C_bar) =
      ∑ j ∈ Finset.Icc 1 k, (c (t - j) - ρ * C_bar) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ h_eq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j + 1, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have h_sub : t + 1 - i = t - (i - 1) := by omega
      rw [h_sub]
  rw [h_reindex]
  ring

/-- Auxiliary maximum excess
$\Omega_t^n := \max_{0 \le k \le n} \sum_{i=1}^k (c_{t-i} - \rho \overline{C})$ over lookback
horizons $0 \le k \le n$ (`EIRP_control_arxiv.tex:181`, Eq. (11)). -/
def omegaN (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) : ℝ :=
  (Finset.Iic n).sup' Finset.nonempty_Iic (fun k ↦ excessSum c ρ C_bar t k)

lemma omegaN_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) :
    omegaN c ρ C_bar t n =
      (Finset.Iic n).sup' Finset.nonempty_Iic (fun k ↦ excessSum c ρ C_bar t k) := by rfl

lemma excessSum_le_omegaN (c : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) {k n : ℕ} (hk : k ≤ n) :
    excessSum c ρ C_bar t k ≤ omegaN c ρ C_bar t n := by
  rw [omegaN_def]
  exact Finset.le_sup' (fun j ↦ excessSum c ρ C_bar t j) (Finset.mem_Iic.mpr hk)

lemma omegaN_nonneg (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) :
    0 ≤ omegaN c ρ C_bar t n := by
  have h0 := excessSum_le_omegaN c ρ C_bar t (Nat.zero_le n)
  rwa [excessSum_zero] at h0

lemma omegaN_le_iff (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) (M : ℝ) :
    omegaN c ρ C_bar t n ≤ M ↔ ∀ k ≤ n, excessSum c ρ C_bar t k ≤ M := by
  rw [omegaN_def, Finset.sup'_le_iff]
  simp only [Finset.mem_Iic]

@[simp]
lemma omegaN_zero (c : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) :
    omegaN c ρ C_bar t 0 = 0 := by
  apply le_antisymm _ (omegaN_nonneg c ρ C_bar t 0)
  rw [omegaN_le_iff]
  intro k hk
  rw [Nat.le_zero.mp hk, excessSum_zero]

lemma omegaN_mono_right (c : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    omegaN c ρ C_bar t m ≤ omegaN c ρ C_bar t n := by
  rw [omegaN_le_iff]
  intro k hk
  exact excessSum_le_omegaN c ρ C_bar t (le_trans hk hmn)

lemma exists_le_excessSum_eq_omegaN (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) :
    ∃ k ≤ n, excessSum c ρ C_bar t k = omegaN c ρ C_bar t n := by
  rw [omegaN_def]
  rcases Finset.exists_mem_eq_sup' Finset.nonempty_Iic (fun k ↦ excessSum c ρ C_bar t k) with
    ⟨k, hk, h_eq⟩
  exact ⟨k, Finset.mem_Iic.mp hk, h_eq.symm⟩

/-- Sliding-window maximum excess
$\Omega_t := \max_{0 \le k \le \min(t, W-1)} \sum_{i=1}^k (c_{t-i} - \rho \overline{C})$
(`EIRP_control_arxiv.tex:162, 185`, Eq. (9)). -/
def omega (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  omegaN c ρ C_bar t (min t (W - 1))

lemma omega_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    omega c ρ C_bar W t = omegaN c ρ C_bar t (min t (W - 1)) := by rfl

@[simp]
lemma omega_zero_time (c : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) :
    omega c ρ C_bar W 0 = 0 := by
  simp [omega]

lemma omega_nonneg (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    0 ≤ omega c ρ C_bar W t :=
  omegaN_nonneg c ρ C_bar t (min t (W - 1))

/-- The exact EIRP budget $\Gamma_t := \rho \overline{C} + \overline{C}(1 - \rho) W - \Omega_t$
(`EIRP_control_arxiv.tex:166`, Eq. (10)). -/
def budget (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - omega c ρ C_bar W t

lemma budget_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    budget c ρ C_bar W t = ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - omega c ρ C_bar W t := by rfl

@[simp]
lemma budget_zero_time (c : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) :
    budget c ρ C_bar W 0 = ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) := by
  simp [budget]

/-! ### Proposition 1: Characterization of the Feasible EIRP Control Set -/

/-- For every lookback length $k \le W - 1$ (with $W > 0$ and $\rho \overline{C} \ge 0$), the exact
budget $\Gamma_t$ satisfies the window decomposition bound
$\Gamma_t \le W \overline{C} - \sum_{i=1}^{\min(t,k)} c_{t-i} - (W - 1 - k) \rho \overline{C}$
from Appendix A (`EIRP_control_arxiv.tex:463`). -/
theorem budget_le_windowSlack (c : ℕ → ℝ) (t : ℕ) {ρ C_bar : ℝ} {W k : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (hk : k ≤ W - 1) :
    budget c ρ C_bar W t ≤
      (W : ℝ) * C_bar - (∑ i ∈ Finset.Icc 1 (min t k), c (t - i)) -
        ((W - 1 - k : ℕ) : ℝ) * (ρ * C_bar) := by
  rw [budget_def, omega_def]
  have hmk : min t k ≤ min t (W - 1) := min_le_min_left t hk
  have h_ex := excessSum_le_omegaN c ρ C_bar t hmk
  rw [excessSum_eq_sum_sub_mul] at h_ex
  have h_k_ge : ((min t k : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.min_le_right t k)
  have h_cast : ((W - 1 - k : ℕ) : ℝ) = (W : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_sub hW, Nat.cast_one]
  rw [h_cast]
  nlinarith

/-- Exact minimum representation of the EIRP budget from Appendix A
(`EIRP_control_arxiv.tex:463`):
$\Gamma_t = \min_{0 \le k \le W - 1} \bigl(W \overline{C} - \sum_{i=1}^{\min(t, k)} c_{t-i} -
(W - 1 - k) \rho \overline{C}\bigr)$ whenever $W > 0$ and $\rho \overline{C} \ge 0$. -/
theorem budget_eq_inf_windowSlack (c : ℕ → ℝ) (t : ℕ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) :
    budget c ρ C_bar W t =
      (Finset.Iic (W - 1)).inf' Finset.nonempty_Iic
        (fun k ↦ (W : ℝ) * C_bar - (∑ i ∈ Finset.Icc 1 (min t k), c (t - i)) -
          ((W - 1 - k : ℕ) : ℝ) * (ρ * C_bar)) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro k hk
    exact budget_le_windowSlack c t hW hρC (Finset.mem_Iic.mp hk)
  · rcases exists_le_excessSum_eq_omegaN c ρ C_bar t (min t (W - 1)) with ⟨k, hk, hk_eq⟩
    have hkW : k ≤ W - 1 := le_trans hk (Nat.min_le_right t (W - 1))
    have hkt : k ≤ t := le_trans hk (Nat.min_le_left t (W - 1))
    refine le_trans (Finset.inf'_le _ (Finset.mem_Iic.mpr hkW)) ?_
    rw [budget_def, omega_def, ← hk_eq, excessSum_eq_sum_sub_mul, Nat.min_eq_right hkt]
    have h_cast : ((W - 1 - k : ℕ) : ℝ) = (W : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub hkW, Nat.cast_sub hW, Nat.cast_one]
    rw [h_cast]
    linarith

/-- Proposition 1 (sufficiency direction, `EIRP_control_arxiv.tex:159-168, 462-466`):
If $\rho \overline{C} \le \gamma_t \le \Gamma_t$, $c_t \le \gamma_t$, and future periods $t' > t$
are assigned the minimum guaranteed control $\gamma_{t'} = \rho \overline{C}$ with
$c_{t'} \le \gamma_{t'}$, then every sliding-window EMF constraint (4) containing period $t$
(periods $s = t + (W - 1 - k)$ for $0 \le k \le W - 1$) is satisfied. -/
theorem prop1_feasible_sufficiency (c γ : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar)
    (h_cap_t : c t ≤ γ t) (h_budget_t : γ t ≤ budget c ρ C_bar W t)
    (h_future : ∀ i ∈ Finset.Icc 1 (W - 1), c (t + i) ≤ ρ * C_bar) :
    ∀ k ≤ W - 1, SatisfiesEmfAt c C_bar W (t + (W - 1 - k)) := by
  intro k hk
  rw [satisfiesEmfAt_iff_windowSum_le hW, windowSum_future_decomp c hW hk]
  have h_b := budget_le_windowSlack c t hW hρC hk
  have h_fut_sum : ∑ i ∈ Finset.Icc 1 (W - 1 - k), c (t + i) ≤
      ((W - 1 - k : ℕ) : ℝ) * (ρ * C_bar) := by
    calc ∑ i ∈ Finset.Icc 1 (W - 1 - k), c (t + i)
        ≤ ∑ _i ∈ Finset.Icc 1 (W - 1 - k), (ρ * C_bar) := by
          refine Finset.sum_le_sum (fun i hi ↦ h_future i ?_)
          rw [Finset.mem_Icc] at hi ⊢
          omega
      _ = ((W - 1 - k : ℕ) : ℝ) * (ρ * C_bar) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  linarith

/-- In particular, at $k = W - 1$, $c_t \le \gamma_t \le \Gamma_t$ immediately guarantees the
current-period actual EIRP constraint `SatisfiesEmfAt c C_bar W t`
(`EIRP_control_arxiv.tex:164-167`). -/
theorem satisfiesEmfAt_of_le_budget (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (hc : c t ≤ budget c ρ C_bar W t) :
    SatisfiesEmfAt c C_bar W t := by
  rw [satisfiesEmfAt_iff_windowSum_le hW, windowSum_eq_add_sum_Icc_sub]
  have h_b := budget_le_windowSlack c t hW hρC (le_refl (W - 1))
  rw [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero] at h_b
  linarith

/-- All-time trajectory feasibility corollary of Proposition 1: any control policy satisfying
$\rho \overline{C} \le \gamma_t \le \Gamma_t$ and $0 \le c_t \le \gamma_t$ for all $t \ge 0$
produces a feasible trajectory (`IsFeasibleTrajectory c γ ρ C_bar W`). -/
theorem prop1_isFeasibleTrajectory_of_le_budget (c γ : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar)
    (h_cap : SatisfiesCap c γ)
    (h_min : SatisfiesMinService γ ρ C_bar)
    (h_budget : ∀ t : ℕ, γ t ≤ budget c ρ C_bar W t) :
    IsFeasibleTrajectory c γ ρ C_bar W := by
  rw [isFeasibleTrajectory_iff, satisfiesEmf_iff]
  refine ⟨fun t ↦ ?_, h_cap, h_min⟩
  have h_cap_t : c t ≤ γ t := ((satisfiesCapAt_iff c γ t).mp ((satisfiesCap_iff c γ).mp h_cap t)).2
  exact satisfiesEmfAt_of_le_budget c hW hρC (le_trans h_cap_t (h_budget t))

/-- Proposition 1 (tightness / necessity direction, `EIRP_control_arxiv.tex:467-468`):
If $\gamma_t > \Gamma_t$ and consumption matches the control ceiling $c_{t'} = \gamma_{t'}$ for all
$t' \ge t$, then either the actual EIRP constraint (4) is violated at some period
$s = t + (W - 1 - k)$ ($0 \le k \le \min(t, W-1)$) containing period $t$, or the minimum service
constraint (6) is violated ($\gamma_{t'} < \rho \overline{C}$) at some future period
$t < t' \le t + W - 1$. -/
theorem prop1_budget_tightness (c γ : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hW : 0 < W) (h_gt : budget c ρ C_bar W t < γ t)
    (h_tight : ∀ s ≥ t, c s = γ s) :
    ∃ k ≤ min t (W - 1),
      ¬ SatisfiesEmfAt c C_bar W (t + (W - 1 - k)) ∨
        ∃ i ∈ Finset.Icc 1 (W - 1 - k), γ (t + i) < ρ * C_bar := by
  rcases exists_le_excessSum_eq_omegaN c ρ C_bar t (min t (W - 1)) with ⟨k, hk, hk_eq⟩
  refine ⟨k, hk, ?_⟩
  by_cases h_min_fut : ∃ i ∈ Finset.Icc 1 (W - 1 - k), γ (t + i) < ρ * C_bar
  · exact Or.inr h_min_fut
  · push Not at h_min_fut
    refine Or.inl ?_
    rw [satisfiesEmfAt_iff_windowSum_le hW]
    have hkW : k ≤ W - 1 := le_trans hk (Nat.min_le_right t (W - 1))
    have hkt : k ≤ t := le_trans hk (Nat.min_le_left t (W - 1))
    rw [windowSum_future_decomp c hW hkW, Nat.min_eq_right hkt]
    have h_ct : c t = γ t := h_tight t (le_refl t)
    have h_fut_ge : ((W - 1 - k : ℕ) : ℝ) * (ρ * C_bar) ≤
        ∑ i ∈ Finset.Icc 1 (W - 1 - k), c (t + i) := by
      calc ((W - 1 - k : ℕ) : ℝ) * (ρ * C_bar)
          = ∑ _i ∈ Finset.Icc 1 (W - 1 - k), (ρ * C_bar) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Icc 1 (W - 1 - k), c (t + i) := by
            refine Finset.sum_le_sum (fun i hi ↦ ?_)
            rw [h_tight (t + i) (Nat.le_add_right t i)]
            exact h_min_fut i hi
    have h_om : omega c ρ C_bar W t =
        (∑ i ∈ Finset.Icc 1 k, c (t - i)) - (k : ℝ) * (ρ * C_bar) := by
      rw [omega_def, ← hk_eq, excessSum_eq_sum_sub_mul]
    have h_cast : ((W - 1 - k : ℕ) : ℝ) = (W : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub hkW, Nat.cast_sub hW, Nat.cast_one]
    rw [budget_def, h_om] at h_gt
    rw [h_cast] at h_fut_ge
    linarith

/-- Full equivalence form of Proposition 1 (`\label{thm:feasible}`,
`EIRP_control_arxiv.tex:159-168`):
For $W > 0$ and $\rho \overline{C} \ge 0$, a period-$t$ control value $\gamma_t$ belongs to the
feasible interval $[\rho \overline{C}, \Gamma_t]$ if and only if $\gamma_t \ge \rho \overline{C}$
and there exist valid future controls $\gamma_{t'} \ge \rho \overline{C}$ ($t' > t$) such that the
worst-case consumption extension ($c_t = \gamma_t$ and $c_{t'} = \gamma_{t'}$ for $t' > t$)
satisfies every sliding-window EMF constraint (4) containing period $t$. -/
theorem prop1_mem_feasibleSet_iff (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (γ_t : ℝ) :
    (ρ * C_bar ≤ γ_t ∧ γ_t ≤ budget c ρ C_bar W t) ↔
      (ρ * C_bar ≤ γ_t ∧
        ∃ γ_fut : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 (W - 1), ρ * C_bar ≤ γ_fut i) ∧
          let c_ext : ℕ → ℝ := fun s ↦ if s < t then c s else if s = t then γ_t else γ_fut (s - t)
          ∀ k ≤ W - 1, SatisfiesEmfAt c_ext C_bar W (t + (W - 1 - k))) := by
  constructor
  · rintro ⟨h_low, h_high⟩
    refine ⟨h_low, fun _ ↦ ρ * C_bar, fun _ _ ↦ le_refl _, ?_⟩
    intro c_ext
    have h_omega_eq : omega c_ext ρ C_bar W t = omega c ρ C_bar W t := by
      rw [omega_def, omega_def, omegaN_def, omegaN_def]
      refine Finset.sup'_congr Finset.nonempty_Iic rfl (fun k hk ↦ ?_)
      rw [Finset.mem_Iic] at hk
      rw [excessSum_def, excessSum_def]
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      rw [Finset.mem_Icc] at hi
      have h_lt : t - i < t := by omega
      simp [c_ext, h_lt]
    have h_budget_eq : budget c_ext ρ C_bar W t = budget c ρ C_bar W t := by
      rw [budget_def, budget_def, h_omega_eq]
    apply prop1_feasible_sufficiency c_ext c_ext hW hρC (le_refl _)
    · simp only [c_ext, lt_irrefl, ↓reduceIte, h_budget_eq]
      exact h_high
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have h1 : ¬ (t + i < t) := by omega
      have hi_ne : i ≠ 0 := by omega
      simp [c_ext, h1, hi_ne]
  · rintro ⟨h_low, γ_fut, h_fut_min, h_emf⟩
    refine ⟨h_low, ?_⟩
    by_contra h_not_le
    push Not at h_not_le
    set c_ext : ℕ → ℝ := fun s ↦ if s < t then c s else if s = t then γ_t else γ_fut (s - t)
    have h_omega_eq : omega c_ext ρ C_bar W t = omega c ρ C_bar W t := by
      rw [omega_def, omega_def, omegaN_def, omegaN_def]
      refine Finset.sup'_congr Finset.nonempty_Iic rfl (fun k hk ↦ ?_)
      rw [Finset.mem_Iic] at hk
      rw [excessSum_def, excessSum_def]
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      rw [Finset.mem_Icc] at hi
      have h_lt : t - i < t := by omega
      simp [c_ext, h_lt]
    have h_budget_lt : budget c_ext ρ C_bar W t < c_ext t := by
      rw [budget_def, h_omega_eq]
      simp only [c_ext, lt_irrefl, ↓reduceIte]
      rwa [← budget_def]
    rcases prop1_budget_tightness c_ext c_ext hW h_budget_lt (fun _ _ ↦ rfl) with
      ⟨k, hk, h_viol | ⟨i, hi, h_lt_min⟩⟩
    · exact h_viol (h_emf k (le_trans hk (Nat.min_le_right t (W - 1))))
    · rw [Finset.mem_Icc] at hi
      have h_i_mem : i ∈ Finset.Icc 1 (W - 1) := by
        rw [Finset.mem_Icc]
        omega
      have h_c_ext_i : c_ext (t + i) = γ_fut i := by
        have h1 : ¬ (t + i < t) := by omega
        have hi_ne : i ≠ 0 := by omega
        simp [c_ext, h1, hi_ne]
      rw [h_c_ext_i] at h_lt_min
      linarith [h_fut_min i h_i_mem]

/-- All-windows characterization of Proposition 1 (`\label{thm:feasible}`,
`EIRP_control_arxiv.tex:159-168, 459-468`):
For $W > 0$ and $\rho \overline{C} \ge 0$, $\gamma_t \in [\rho \overline{C}, \Gamma_t]$ holds if and
only if $\gamma_t \ge \rho \overline{C}$ and there exist valid future controls
$\gamma_{t'} \ge \rho \overline{C}$ ($t' > t$) such that the worst-case consumption extension
satisfies the actual EIRP constraint (4) at every period $s$ whose sliding window
$\{s - \min(s, W-1), \dots, s\}$ contains period $t$. -/
theorem prop1_mem_feasibleSet_iff_all_windows (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (γ_t : ℝ) :
    (ρ * C_bar ≤ γ_t ∧ γ_t ≤ budget c ρ C_bar W t) ↔
      (ρ * C_bar ≤ γ_t ∧
        ∃ γ_fut : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 (W - 1), ρ * C_bar ≤ γ_fut i) ∧
          let c_ext : ℕ → ℝ :=
            fun s ↦ if s < t then c s else if s = t then γ_t else γ_fut (s - t)
          ∀ s : ℕ, t ∈ Finset.Icc (s - min s (W - 1)) s → SatisfiesEmfAt c_ext C_bar W s) := by
  rw [prop1_mem_feasibleSet_iff c hW hρC γ_t]
  refine and_congr_right (fun _ ↦ exists_congr (fun γ_fut ↦ and_congr_right (fun _ ↦ ?_)))
  dsimp only
  constructor
  · intro h s hs
    rcases (mem_window_iff_exists_sub hW t s).mp hs with ⟨k, hk, rfl⟩
    exact h k hk
  · intro h k hk
    exact h (t + (W - 1 - k))
      ((mem_window_iff_exists_sub hW t (t + (W - 1 - k))).mpr ⟨k, hk, rfl⟩)

/-- Full-trajectory extensibility characterization of Proposition 1 (`\label{thm:feasible}`,
`EIRP_control_arxiv.tex:159-168, 459-468`):
Given a feasible history $(c_s)_{s < t}$ with $0 \le c_s$ and sliding-window EMF compliance at all
prior periods $s < t$ (with $W > 0$, $\overline{C} \ge 0$, and $0 \le \rho \le 1$), a period-$t$
control value $\gamma_t$ satisfies $\rho \overline{C} \le \gamma_t \le \Gamma_t$ if and only if
there exists a future continuation $(\gamma_{t'})_{t' > t}$ extending $(c, \gamma)$ to a complete
jointly feasible trajectory (`IsFeasibleTrajectory`) under worst-case future consumption
$c_s = \gamma_s$ for $s \ge t$. -/
theorem prop1_exists_feasibleTrajectory_iff (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hW : 0 < W) (hC : 0 ≤ C_bar) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h_past_nonneg : ∀ s < t, 0 ≤ c s)
    (h_past_emf : ∀ s < t, SatisfiesEmfAt c C_bar W s) (γ_t : ℝ) :
    (ρ * C_bar ≤ γ_t ∧ γ_t ≤ budget c ρ C_bar W t) ↔
      ∃ γ_fut : ℕ → ℝ,
        let γ_ext : ℕ → ℝ :=
          fun s ↦ if s < t then max (c s) (ρ * C_bar) else if s = t then γ_t else γ_fut (s - t)
        let c_ext : ℕ → ℝ :=
          fun s ↦ if s < t then c s else if s = t then γ_t else γ_fut (s - t)
        γ_ext t = γ_t ∧ IsFeasibleTrajectory c_ext γ_ext ρ C_bar W := by
  have hρC : 0 ≤ ρ * C_bar := mul_nonneg hρ0 hC
  constructor
  · rintro ⟨h_low, h_high⟩
    refine ⟨fun _ ↦ ρ * C_bar, ?_⟩
    dsimp only
    set γ_ext : ℕ → ℝ :=
      fun s ↦ if s < t then max (c s) (ρ * C_bar) else if s = t then γ_t else ρ * C_bar
    set c_ext : ℕ → ℝ :=
      fun s ↦ if s < t then c s else if s = t then γ_t else ρ * C_bar
    refine ⟨by simp, ?_⟩
    rw [isFeasibleTrajectory_iff, satisfiesEmf_iff, satisfiesCap_iff, satisfiesMinService_iff]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · by_cases hs : s < t
      · have h_win : windowSum c_ext W s = windowSum c W s := by
          rw [windowSum_def, windowSum_def]
          refine Finset.sum_congr rfl (fun i hi ↦ ?_)
          have hi_lt : i < t := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hs
          simp [c_ext, hi_lt]
        have h_past := h_past_emf s hs
        rw [satisfiesEmfAt_iff, actualEirp_def] at h_past ⊢
        rwa [h_win]
      · by_cases ht_mem : t ∈ Finset.Icc (s - min s (W - 1)) s
        · rcases (mem_window_iff_exists_sub hW t s).mp ht_mem with ⟨k, hk, rfl⟩
          have h_omega_eq : omega c_ext ρ C_bar W t = omega c ρ C_bar W t := by
            rw [omega_def, omega_def, omegaN_def, omegaN_def]
            refine Finset.sup'_congr Finset.nonempty_Iic rfl (fun j hj ↦ ?_)
            rw [Finset.mem_Iic] at hj
            rw [excessSum_def, excessSum_def]
            refine Finset.sum_congr rfl (fun i hi ↦ ?_)
            rw [Finset.mem_Icc] at hi
            have h_lt : t - i < t := by omega
            simp [c_ext, h_lt]
          have h_budget_eq : budget c_ext ρ C_bar W t = budget c ρ C_bar W t := by
            rw [budget_def, budget_def, h_omega_eq]
          refine prop1_feasible_sufficiency c_ext c_ext hW hρC (le_refl _) ?_ ?_ k hk
          · simp only [c_ext, lt_irrefl, ↓reduceIte, h_budget_eq]
            exact h_high
          · intro i hi
            rw [Finset.mem_Icc] at hi
            have h1 : ¬ (t + i < t) := by omega
            have hi_ne : i ≠ 0 := by omega
            simp [c_ext, h1, hi_ne]
        · rw [satisfiesEmfAt_iff_windowSum_le hW, windowSum_def]
          rw [Finset.mem_Icc] at ht_mem
          have h_card : (Finset.Icc (s - min s (W - 1)) s).card ≤ W := by
            rw [Nat.card_Icc]
            omega
          have hρC_le : ρ * C_bar ≤ C_bar := by nlinarith
          calc ∑ i ∈ Finset.Icc (s - min s (W - 1)) s, c_ext i
              ≤ ∑ _i ∈ Finset.Icc (s - min s (W - 1)) s, C_bar := by
                refine Finset.sum_le_sum (fun i hi ↦ ?_)
                rw [Finset.mem_Icc] at hi
                have h1 : ¬ (i < t) := by omega
                have h2 : i ≠ t := by omega
                simp only [c_ext, h1, ↓reduceIte, h2]
                exact hρC_le
            _ = ((Finset.Icc (s - min s (W - 1)) s).card : ℝ) * C_bar := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (W : ℝ) * C_bar :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_card) hC
    · rw [satisfiesCapAt_iff]
      by_cases hs_lt : s < t
      · simp only [c_ext, γ_ext, hs_lt, ↓reduceIte]
        exact ⟨h_past_nonneg s hs_lt, le_max_left _ _⟩
      · by_cases hs_eq : s = t
        · simp only [c_ext, γ_ext, hs_eq, lt_irrefl, ↓reduceIte]
          exact ⟨le_trans hρC h_low, le_refl _⟩
        · simp only [c_ext, γ_ext, hs_lt, ↓reduceIte, hs_eq]
          exact ⟨hρC, le_refl _⟩
    · rw [satisfiesMinServiceAt_iff]
      by_cases hs_lt : s < t
      · simp only [γ_ext, hs_lt, ↓reduceIte]
        exact le_max_right _ _
      · by_cases hs_eq : s = t
        · simp only [γ_ext, hs_eq, lt_irrefl, ↓reduceIte]
          exact h_low
        · simp only [γ_ext, hs_lt, ↓reduceIte, hs_eq]
          exact le_refl _
  · rintro ⟨γ_fut, _, h_traj⟩
    rw [isFeasibleTrajectory_iff, satisfiesEmf_iff, satisfiesCap_iff,
      satisfiesMinService_iff] at h_traj
    rcases h_traj with ⟨h_emf, _, h_min⟩
    have h_low : ρ * C_bar ≤ γ_t := by
      have ht := h_min t
      rw [satisfiesMinServiceAt_iff] at ht
      simpa using ht
    refine ⟨h_low, ?_⟩
    refine ((prop1_mem_feasibleSet_iff_all_windows c hW hρC γ_t).mpr ⟨h_low, γ_fut, ?_, ?_⟩).2
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have h_min_ti := h_min (t + i)
      rw [satisfiesMinServiceAt_iff] at h_min_ti
      have h1 : ¬ (t + i < t) := by omega
      have h2 : t + i ≠ t := by omega
      simp only [h1, ↓reduceIte, h2, Nat.add_sub_cancel_left] at h_min_ti
      exact h_min_ti
    · intro c_ext s _
      exact h_emf s

/-- At $\rho = 1$, whenever past consumptions in the active window satisfy
$c_{t-i} \le \overline{C}$, the excess $\Omega_t$ vanishes and the budget $\Gamma_t$ equals the
threshold $\overline{C}$ (`EIRP_control_arxiv.tex:131`). -/
theorem budget_eq_threshold_of_rho_eq_one (c : ℕ → ℝ) {C_bar : ℝ} (W t : ℕ)
    (hc : ∀ i ∈ Finset.Icc 1 (min t (W - 1)), c (t - i) ≤ C_bar) :
    budget c 1 C_bar W t = C_bar := by
  have h_om : omega c 1 C_bar W t = 0 := by
    apply le_antisymm _ (omega_nonneg c 1 C_bar W t)
    rw [omega_def, omegaN_le_iff]
    intro k hk
    rw [excessSum_def]
    refine Finset.sum_nonpos (fun i hi ↦ ?_)
    rw [one_mul, sub_nonpos]
    refine hc i ?_
    rw [Finset.mem_Icc] at hi ⊢
    exact ⟨hi.1, le_trans hi.2 hk⟩
  rw [budget_def, h_om]
  ring

/-- Continuity of the exact EIRP budget $\Gamma_t(\rho)$ as a function of $\rho$, so that as
$\rho \to 1$ under $c_{t-i} \le \overline{C}$, $\Gamma_t(\rho) \to \overline{C}$
(`EIRP_control_arxiv.tex:131`: "when $\rho$ approaches $1$, the budget $\Gamma_t$ tends to the
actual EIRP threshold $\overline{C}$"). -/
theorem tendsto_budget_of_rho_nhds_one (c : ℕ → ℝ) {C_bar : ℝ} (W t : ℕ)
    (hc : ∀ i ∈ Finset.Icc 1 (min t (W - 1)), c (t - i) ≤ C_bar) :
    Tendsto (fun ρ : ℝ ↦ budget c ρ C_bar W t) (nhds 1) (nhds C_bar) := by
  have h_cont_ex : ∀ k : ℕ, Continuous (fun ρ : ℝ ↦ excessSum c ρ C_bar t k) := by
    intro k
    have h_eq : (fun ρ : ℝ ↦ excessSum c ρ C_bar t k) =
        fun ρ : ℝ ↦ (∑ i ∈ Finset.Icc 1 k, c (t - i)) - (k : ℝ) * (ρ * C_bar) := by
      ext ρ
      exact excessSum_eq_sum_sub_mul c ρ C_bar t k
    rw [h_eq]
    fun_prop
  have h_cont_om : Continuous (fun ρ : ℝ ↦ omega c ρ C_bar W t) := by
    have h_sup : Continuous ((Finset.Iic (min t (W - 1))).sup' Finset.nonempty_Iic
        (fun k (ρ : ℝ) ↦ excessSum c ρ C_bar t k)) :=
      Continuous.finset_sup' Finset.nonempty_Iic (fun k _ ↦ h_cont_ex k)
    have h_eq : ((Finset.Iic (min t (W - 1))).sup' Finset.nonempty_Iic
        (fun k (ρ : ℝ) ↦ excessSum c ρ C_bar t k)) =
        fun ρ : ℝ ↦ omega c ρ C_bar W t := by
      ext ρ
      rw [Finset.sup'_apply, omega_def, omegaN_def]
    rwa [h_eq] at h_sup
  have h_cont_b : Continuous (fun ρ : ℝ ↦ budget c ρ C_bar W t) := by
    have h_eq : (fun ρ : ℝ ↦ budget c ρ C_bar W t) =
        fun ρ : ℝ ↦ ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - omega c ρ C_bar W t := by
      ext ρ
      exact budget_def c ρ C_bar W t
    rw [h_eq]
    exact (((continuous_id.mul continuous_const).add
      ((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const)).sub
      h_cont_om)
  have h_t := h_cont_b.tendsto 1
  rwa [budget_eq_threshold_of_rho_eq_one c W t hc] at h_t

/-! ### Proposition 2, Closed-Loop Budget Invariance, and Algorithm 1 -/

/-- Proposition 2 (`\label{prop:recursive_Omega}`, `EIRP_control_arxiv.tex:189-194, 472-482`):
For all $t \ge 0$ and $n \ge 0$ (in particular $n \le t$), the auxiliary variables $\Omega_t^n$
satisfy the recursive relation $\Omega_{t+1}^{n+1} = [\Omega_t^n + c_t - \rho \overline{C}]^+$. -/
theorem prop2_omegaN_succ_succ (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) :
    omegaN c ρ C_bar (t + 1) (n + 1) =
      (omegaN c ρ C_bar t n + c t - ρ * C_bar)⁺ := by
  apply le_antisymm
  · rw [omegaN_le_iff]
    intro k hk
    rcases k with _ | k'
    · rw [excessSum_zero]
      exact posPart_nonneg _
    · rw [excessSum_succ_succ]
      refine le_trans ?_ (le_posPart _)
      have hk' : k' ≤ n := Nat.le_of_succ_le_succ hk
      linarith [excessSum_le_omegaN c ρ C_bar t hk']
  · rw [posPart_def, sup_le_iff]
    refine ⟨?_, omegaN_nonneg c ρ C_bar (t + 1) (n + 1)⟩
    rcases exists_le_excessSum_eq_omegaN c ρ C_bar t n with ⟨k, hk, hk_eq⟩
    rw [← hk_eq, ← excessSum_succ_succ]
    exact excessSum_le_omegaN c ρ C_bar (t + 1) (Nat.succ_le_succ hk)

/-- One-step upper bound on the sliding-window excess $\Omega_{t+1}$:
$\Omega_{t+1} \le [\Omega_t + c_t - \rho \overline{C}]^+$ for all $t, W \in \mathbb{N}$. -/
theorem omega_succ_le_posPart (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    omega c ρ C_bar W (t + 1) ≤ (omega c ρ C_bar W t + c t - ρ * C_bar)⁺ := by
  rw [omega_def, omega_def, ← prop2_omegaN_succ_succ]
  exact omegaN_mono_right c ρ C_bar (t + 1) (by omega)

/-- Closed-loop budget lower-bound invariance: when $\overline{C} \ge 0$ and $\rho \le 1$, any
consumption sequence respecting the exact budget $c_s \le \Gamma_s$ for all prior periods $s < t$
automatically maintains a nonempty feasible interval $\rho \overline{C} \le \Gamma_t$. -/
theorem budget_ge_minService_of_le_budget (c : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hC : 0 ≤ C_bar) (hρ : ρ ≤ 1) :
    ∀ t : ℕ, (∀ s < t, c s ≤ budget c ρ C_bar W s) → ρ * C_bar ≤ budget c ρ C_bar W t
  | 0, _ => by
    rw [budget_zero_time]
    have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
    have h_prod : 0 ≤ C_bar * (1 - ρ) * (W : ℝ) := by positivity
    linarith
  | t + 1, hc => by
    have h_ct : c t ≤ budget c ρ C_bar W t := hc t (Nat.lt_succ_self t)
    rw [budget_def] at h_ct ⊢
    have h_step := omega_succ_le_posPart c ρ C_bar W t
    have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
    have h_slack_nonneg : 0 ≤ C_bar * (1 - ρ) * (W : ℝ) := by positivity
    have h_le : (omega c ρ C_bar W t + c t - ρ * C_bar)⁺ ≤ C_bar * (1 - ρ) * (W : ℝ) := by
      rw [posPart_def, sup_le_iff]
      exact ⟨by linarith, h_slack_nonneg⟩
    linarith

/-- Upper bound on the exact EIRP budget
$\Gamma_t \le \rho \overline{C} + \overline{C}(1 - \rho) W$, immediate from nonnegativity
$\Omega_t \ge 0$ (`EIRP_control_arxiv.tex:131, 166`, Eq. (10)). -/
theorem budget_le_threshold_add_slack (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    budget c ρ C_bar W t ≤ ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) := by
  rw [budget_def]
  linarith [omega_nonneg c ρ C_bar W t]

/-- Closed-loop limit of the EIRP budget as $\rho \to 1^-$ (`EIRP_control_arxiv.tex:131`:
"when $\rho$ approaches $1$, the budget $\Gamma_t$ tends to the actual EIRP threshold
$\overline{C}$"):
for any family of closed-loop trajectories $(c(\rho))_{\rho \le 1}$ respecting the budget
$c(\rho)_s \le \Gamma_s(\rho)$ for all $s < t$ (with $\overline{C} \ge 0$), the sandwich
$\rho \overline{C} \le \Gamma_t(\rho) \le \rho \overline{C} + \overline{C}(1 - \rho) W$ forces
$\Gamma_t(\rho) \to \overline{C}$ as $\rho \to 1$ from below. -/
theorem tendsto_budget_nhdsWithin_one_of_le_budget (c : ℝ → ℕ → ℝ) {C_bar : ℝ}
    (hC : 0 ≤ C_bar) (W t : ℕ)
    (hc : ∀ ρ ∈ Set.Iic (1 : ℝ), ∀ s < t, c ρ s ≤ budget (c ρ) ρ C_bar W s) :
    Tendsto (fun ρ : ℝ ↦ budget (c ρ) ρ C_bar W t)
      (nhdsWithin 1 (Set.Iic 1)) (nhds C_bar) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun ρ : ℝ ↦ ρ * C_bar)
    (h := fun ρ : ℝ ↦ ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ)) ?_ ?_ ?_ ?_
  · have h_cont : Continuous (fun ρ : ℝ ↦ ρ * C_bar) := continuous_id.mul continuous_const
    have h_lim := (h_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iic (1 : ℝ)))
    rwa [one_mul] at h_lim
  · have h_cont : Continuous (fun ρ : ℝ ↦ ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ)) :=
      (continuous_id.mul continuous_const).add
        ((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const)
    have h_lim := (h_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iic (1 : ℝ)))
    have h_val : (1 : ℝ) * C_bar + C_bar * (1 - 1) * (W : ℝ) = C_bar := by ring
    rwa [h_val] at h_lim
  · refine eventually_nhdsWithin_of_forall (fun ρ hρ ↦ ?_)
    exact budget_ge_minService_of_le_budget (c ρ) hC (Set.mem_Iic.mp hρ) t (hc ρ hρ)
  · exact Filter.Eventually.of_forall (fun ρ ↦ budget_le_threshold_add_slack (c ρ) ρ C_bar W t)

/-- Auxiliary loop for Algorithm 1 (`\label{alg:omega_t_scratch}`,
`EIRP_control_arxiv.tex:213-216`): starting at period `t₀` with accumulator `0`, iterates `r`
steps forward applying $\Omega \leftarrow [\Omega + c_{t_0 + j} - \rho \overline{C}]^+$. -/
def omegaScratchLoop (c : ℕ → ℝ) (ρ C_bar : ℝ) (t₀ : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => (omegaScratchLoop c ρ C_bar t₀ r + c (t₀ + r) - ρ * C_bar)⁺

@[simp]
lemma omegaScratchLoop_zero (c : ℕ → ℝ) (ρ C_bar : ℝ) (t₀ : ℕ) :
    omegaScratchLoop c ρ C_bar t₀ 0 = 0 := by rfl

@[simp]
lemma omegaScratchLoop_succ (c : ℕ → ℝ) (ρ C_bar : ℝ) (t₀ r : ℕ) :
    omegaScratchLoop c ρ C_bar t₀ (r + 1) =
      (omegaScratchLoop c ρ C_bar t₀ r + c (t₀ + r) - ρ * C_bar)⁺ := by rfl

/-- At step `r`, the loop accumulator `omegaScratchLoop c ρ C_bar t₀ r` equals
$\Omega_{t_0 + r}^r$. -/
theorem omegaScratchLoop_eq_omegaN (c : ℕ → ℝ) (ρ C_bar : ℝ) (t₀ r : ℕ) :
    omegaScratchLoop c ρ C_bar t₀ r = omegaN c ρ C_bar (t₀ + r) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [omegaScratchLoop_succ, ih, ← Nat.add_assoc, prop2_omegaN_succ_succ]

/-- Algorithm 1 computation of $\Omega_t$ from scratch over the last $\min(t, W-1)$ samples
$i = \min(t, W-1), \dots, 1$ (`EIRP_control_arxiv.tex:209-219`). -/
def omegaFromScratch (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  omegaScratchLoop c ρ C_bar (t - min t (W - 1)) (min t (W - 1))

lemma omegaFromScratch_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    omegaFromScratch c ρ C_bar W t =
      omegaScratchLoop c ρ C_bar (t - min t (W - 1)) (min t (W - 1)) := by rfl

/-- Algorithm 1 computation of the exact budget $\Gamma_t$ from scratch
(`EIRP_control_arxiv.tex:209-219`, `\label{alg:omega_t_scratch}`). -/
def budgetFromScratch (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - omegaFromScratch c ρ C_bar W t

lemma budgetFromScratch_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    budgetFromScratch c ρ C_bar W t =
      ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - omegaFromScratch c ρ C_bar W t := by rfl

/-- Algorithm 1 computes the exact window excess $\Omega_t$
(`EIRP_control_arxiv.tex:196, 209-219`). -/
theorem alg1_omegaFromScratch_eq_omega (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    omegaFromScratch c ρ C_bar W t = omega c ρ C_bar W t := by
  rw [omegaFromScratch_def, omega_def, omegaScratchLoop_eq_omegaN]
  have h_add : t - min t (W - 1) + min t (W - 1) = t :=
    Nat.sub_add_cancel (Nat.min_le_left t (W - 1))
  rw [h_add]

/-- Algorithm 1 returns the exact EIRP budget $\Gamma_t$ (`EIRP_control_arxiv.tex:209-219`). -/
theorem alg1_budgetFromScratch_eq_budget (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    budgetFromScratch c ρ C_bar W t = budget c ρ C_bar W t := by
  rw [budgetFromScratch_def, budget_def, alg1_omegaFromScratch_eq_omega]

/-- Greedy budget depletion under high load (`EIRP_control_arxiv.tex:130, 327`):
if at period $t < W - 1$ the greedy policy sets $\gamma_t = \Gamma_t$ and traffic consumes the full
budget $c_t = \Gamma_t$ (with $\overline{C} \ge 0$, $\rho \le 1$), then at the next period $t + 1$
the budget depletes to its minimum guaranteed level $\Gamma_{t+1} = \rho \overline{C}$. -/
theorem greedy_budget_depletion_at_succ (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hC : 0 ≤ C_bar) (hρ : ρ ≤ 1) (ht : t < W - 1)
    (hc_greedy : c t = budget c ρ C_bar W t) :
    budget c ρ C_bar W (t + 1) = ρ * C_bar := by
  have hmin_t : min t (W - 1) = t := Nat.min_eq_left (le_of_lt ht)
  have hmin_succ : min (t + 1) (W - 1) = t + 1 := Nat.min_eq_left ht
  rw [budget_def, omega_def, hmin_t] at hc_greedy
  rw [budget_def, omega_def, hmin_succ, prop2_omegaN_succ_succ]
  have h_sum : omegaN c ρ C_bar t t + c t - ρ * C_bar = C_bar * (1 - ρ) * (W : ℝ) := by
    linarith
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have h_nonneg : 0 ≤ C_bar * (1 - ρ) * (W : ℝ) := by positivity
  rw [h_sum, posPart_eq_self.mpr h_nonneg]
  ring

end Papers.arxiv_2404_06624
