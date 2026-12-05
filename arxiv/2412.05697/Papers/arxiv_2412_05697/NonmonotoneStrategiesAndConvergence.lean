module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Boris S. Mordukhovich,
   Wilkreffy M. S. Santos, João Carlos O. Souza, "An Inexact Boosted Difference of Convex
   Algorithm for Nondifferentiable Functions", arXiv:2412.05697,
   https://arxiv.org/abs/2412.05697. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05697.DCProblemAndAlgorithm

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Sequences

/-!
# Nonmonotonicity Strategies and Subsequential Convergence Analysis

Formalization of Sections 5 and 6 of *An Inexact Boosted
Difference of Convex Algorithm for Nondifferentiable Functions* (`arXiv:2412.05697`).

## Main declarations

- Strategies `(A1)`, `(A2)`, `(A3)` and potential-descent bridge: `StrategyA1`, `StrategyA2`,
  `StrategyA3`, `strategyA1_potential_ineq`, `strategyA2_of_strategyA1`.
- Concrete nonmonotonicity constructions (Section 5 Examples 1–4): `example1_strategyA1_and_A2`,
  `zhangHager_desc_of_inmBDCA_eps_le`, `zhangHager_desc_of_inmBDCA`, `zhangHager_strategyA1_and_A2`,
  `zhangHager_example2_eps_pos_disproof`, `gll_strategyA1`, `example4_strategyA3`,
  `example4_nat_strategyA3`.
- Convergence theorems (Section 6): `isCritical_of_clusterPt_of_tendsto_zero`,
  `isCritical_of_clusterPt_strategyA2`, `isCritical_of_clusterPt_strategyA3`,
  `monotone_eventually_of_eps_le_of_strategyA3`, `isCritical_of_clusterPt_strategyA1_pos`,
  `exact_strategyA1_monotone_and_critical`.

## Source correspondence

- `\textbf{(A1)}`, `\textbf{(A2)}`, `\textbf{(A3)}`, and `\eqref{S1}`: `StrategyA1`, `StrategyA2`,
  `StrategyA3`.
- `\label{re:equi}` and `\eqref{desDelta}`: `strategyA1_potential_ineq`, `strategyA2_of_strategyA1`.
- Section 5 Examples 1–4 (`\eqref{desv_k}`): `example1_strategyA1_and_A2`,
  `zhangHager_desc_of_inmBDCA_eps_le`, `zhangHager_desc_of_inmBDCA`, `zhangHager_strategyA1_and_A2`,
  `zhangHager_example2_eps_pos_disproof`, `gll_strategyA1`, `example4_strategyA3`,
  `example4_nat_strategyA3`.
- `\label{subseqconv}`: `isCritical_of_clusterPt_of_tendsto_zero`.
- `\label{teoS2}`: `isCritical_of_clusterPt_strategyA2`.
- `\label{teoS3}` and `\eqref{EQteoS3}`: `isCritical_of_clusterPt_strategyA3`.
- Section 6 unlabelled remark: `monotone_eventually_of_eps_le_of_strategyA3`.
- Section 6 unlabelled theorem on `(A1)` with $\Delta_{\min} > 0$:
  `isCritical_of_clusterPt_strategyA1_pos`.
- Section 6 unlabelled theorem on exact $\varepsilon_k = 0$ with `(A1)`:
  `exact_strategyA1_monotone_and_critical`.

## Formalization notes

- Section 5 Example 2 (Zhang–Hager, `Inexact_BDCA_arxiv.tex`, lines 533–542): the source omits
  both $\phi(x^{k+1}) \leq C_k$ (which holds automatically when $\varepsilon_k = 0$ or
  $\varepsilon_k \leq (\sigma/2 - \theta + \rho\lambda_k^2)\|d^k\|^2$ by Proposition
  `\label{descent1}`, as proved in `zhangHager_desc_of_inmBDCA_eps_le`, but can fail for general
  $\varepsilon_k > 0$, making $\nu_1 = C_1 - \phi(x^1) < 0$ as shown in
  `zhangHager_example2_eps_pos_disproof`) and $\eta_{\max} > 0$ (required for
  $\Delta_{\min} = 1 - \eta_{\max} < 1$ in `(A1)`). See `Papers/arxiv_2412_05697/README.md`
  (`## Formalization Notes`).
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2412_05697

section Strategies

/-- **Strategy `(A1)`** (`\eqref{S1}`): recursive nonmonotonicity sequence $(\nu_k)$ controlled
by $\Delta_{k+1} \in [\Delta_{\min}, 1]$ with $\Delta_{\min} \in [0, 1)$. -/
structure StrategyA1 {E : Type*} (g h : E → ℝ) (x : ℕ → E) (ε ν Δ : ℕ → ℝ) (Δ_min : ℝ) : Prop where
  /-- Nonnegativity of $\Delta_{\min} \geq 0$. -/
  delta_min_nonneg : 0 ≤ Δ_min
  /-- Upper bound $\Delta_{\min} < 1$. -/
  delta_min_lt_one : Δ_min < 1
  /-- Nonnegativity of $\nu_0 \geq 0$. -/
  nu_zero_nonneg : 0 ≤ ν 0
  /-- Bounds $\Delta_{\min} \leq \Delta_{k+1} \leq 1$ for all $k \in \mathbb{N}$. -/
  delta_mem : ∀ k, Δ_min ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ 1
  /-- Recursive inequality
  $0 \leq \nu_{k+1} \leq (1 - \Delta_{k+1})(\phi(x^k) - \phi(x^{k+1}) + \nu_k + \varepsilon_k)$. -/
  nu_succ : ∀ k, 0 ≤ ν (k + 1) ∧
    ν (k + 1) ≤ (1 - Δ (k + 1)) * (dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k)

/-- **Strategy `(A2)`**: summability $\sum_{k=0}^\infty \nu_k < \infty$ of the nonmonotonicity
sequence $(\nu_k)_{k \in \mathbb{N}}$. -/
@[expose] def StrategyA2 (ν : ℕ → ℝ) : Prop :=
  Summable ν

/-- Definitional unfolding of `StrategyA2`. -/
theorem strategyA2_def (ν : ℕ → ℝ) : StrategyA2 ν = Summable ν := rfl

/-- Characterization of `StrategyA2`. -/
@[simp]
theorem strategyA2_iff {ν : ℕ → ℝ} : StrategyA2 ν ↔ Summable ν := Iff.rfl

/-- **Strategy `(A3)`**: asymptotic domination $\nu_k \leq \delta \|d^k\|^2$ for every
$\delta > 0$ and all sufficiently large $k \in \mathbb{N}$. -/
@[expose] def StrategyA3 {E : Type*} [NormedAddCommGroup E] (x y : ℕ → E) (ν : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k ≥ k₀, ν k ≤ δ * ‖y k - x k‖ ^ 2

/-- Definitional unfolding of `StrategyA3`. -/
theorem strategyA3_def {E : Type*} [NormedAddCommGroup E] (x y : ℕ → E) (ν : ℕ → ℝ) :
    StrategyA3 x y ν =
      ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k ≥ k₀, ν k ≤ δ * ‖y k - x k‖ ^ 2 := rfl

/-- Characterization of `StrategyA3`. -/
@[simp]
theorem strategyA3_iff {E : Type*} [NormedAddCommGroup E] {x y : ℕ → E} {ν : ℕ → ℝ} :
    StrategyA3 x y ν ↔
      ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k ≥ k₀, ν k ≤ δ * ‖y k - x k‖ ^ 2 := Iff.rfl

/-- **Potential-descent inequality for Strategy `(A1)`** (Remark `\label{re:equi}`,
`\eqref{desDelta}`): for all $k \in \mathbb{N}$,
$0 \leq \Delta_{k+1}(\phi(x^k) - \phi(x^{k+1}) + \nu_k + \varepsilon_k) \leq
(\phi(x^k) + \nu_k) - (\phi(x^{k+1}) + \nu_{k+1}) + \varepsilon_k$. -/
theorem strategyA1_potential_ineq {E : Type*} {g h : E → ℝ} {x : ℕ → E} {ε ν Δ : ℕ → ℝ}
    {Δ_min : ℝ} (hA1 : StrategyA1 g h x ε ν Δ Δ_min)
    (hnonneg : ∀ k, 0 ≤ dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k) (k : ℕ) :
    0 ≤ Δ (k + 1) * (dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k) ∧
      Δ (k + 1) * (dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k) ≤
        (dcObj g h (x k) + ν k) - (dcObj g h (x (k + 1)) + ν (k + 1)) + ε k := by
  have hΔ := le_trans hA1.delta_min_nonneg (hA1.delta_mem k).1
  have hnu := (hA1.nu_succ k).2
  refine ⟨mul_nonneg hΔ (hnonneg k), ?_⟩
  linarith

/-- **Strategy `(A1)` with $\Delta_{\min} > 0$ implies Strategy `(A2)`**
(Remark `\label{re:equi}`). -/
theorem strategyA2_of_strategyA1 {E : Type*} {g h : E → ℝ} {x : ℕ → E} {ε ν Δ : ℕ → ℝ}
    {Δ_min : ℝ} (hA1 : StrategyA1 g h x ε ν Δ Δ_min) (hΔpos : 0 < Δ_min)
    (hbdd : BddBelow (range (dcObj g h))) (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hnonneg : ∀ k, 0 ≤ dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k) :
    StrategyA2 ν := by
  let φBar : ℝ := sInf (range (dcObj g h))
  have hφBar : ∀ z : E, φBar ≤ dcObj g h z := fun z ↦ csInf_le hbdd ⟨z, rfl⟩
  let S : ℕ → ℝ := fun k ↦ dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k
  have hS_nonneg : ∀ k, 0 ≤ S k := hnonneg
  have hsum_S : ∀ N : ℕ, Δ_min * ∑ k ∈ range N, S k ≤
      dcObj g h (x 0) + ν 0 - φBar + ∑' k, ε k := by
    intro N
    have hstep : ∀ k, Δ_min * S k ≤
        (dcObj g h (x k) + ν k) - (dcObj g h (x (k + 1)) + ν (k + 1)) + ε k := by
      intro k
      have h1 : Δ_min * S k ≤ Δ (k + 1) * S k :=
        mul_le_mul_of_nonneg_right (hA1.delta_mem k).1 (hS_nonneg k)
      have h2 := (strategyA1_potential_ineq hA1 hnonneg k).2
      linarith
    have htele : ∑ k ∈ range N,
        ((dcObj g h (x k) + ν k) - (dcObj g h (x (k + 1)) + ν (k + 1))) =
        (dcObj g h (x 0) + ν 0) - (dcObj g h (x N) + ν N) :=
      sum_range_sub' (fun k ↦ dcObj g h (x k) + ν k) N
    have hnuN : 0 ≤ ν N := by
      cases N with
      | zero => exact hA1.nu_zero_nonneg
      | succ m => exact (hA1.nu_succ m).1
    have hε_part : ∑ k ∈ range N, ε k ≤ ∑' k, ε k :=
      hε_sum.sum_le_tsum (range N) (fun k _ ↦ hε_nonneg k)
    have hsum_le : ∑ k ∈ range N, (Δ_min * S k) ≤
        ∑ k ∈ range N,
          ((dcObj g h (x k) + ν k) - (dcObj g h (x (k + 1)) + ν (k + 1)) + ε k) :=
      sum_le_sum fun k _ ↦ hstep k
    have hrhs : ∑ k ∈ range N,
        ((dcObj g h (x k) + ν k) - (dcObj g h (x (k + 1)) + ν (k + 1)) + ε k) =
        (dcObj g h (x 0) + ν 0) - (dcObj g h (x N) + ν N) + ∑ k ∈ range N, ε k := by
      rw [sum_add_distrib, htele]
    rw [← mul_sum] at hsum_le
    linarith [hφBar (x N), hrhs, hsum_le]
  have hnu_nonneg : ∀ k, 0 ≤ ν k := fun k ↦ by
    cases k with
    | zero => exact hA1.nu_zero_nonneg
    | succ m => exact (hA1.nu_succ m).1
  have hnu_bound : ∀ N : ℕ, ∑ k ∈ range N, ν k ≤
      ν 0 + (1 - Δ_min) / Δ_min * (dcObj g h (x 0) + ν 0 - φBar + ∑' k, ε k) := by
    intro N
    cases N with
    | zero =>
      simp only [Finset.range_zero, sum_empty]
      have h1 : 0 ≤ (1 - Δ_min) / Δ_min :=
        div_nonneg (sub_nonneg.mpr hA1.delta_min_lt_one.le) hΔpos.le
      have h2 : 0 ≤ dcObj g h (x 0) + ν 0 - φBar + ∑' k, ε k := by
        have hsum0 := hsum_S 0
        simp only [Finset.range_zero, sum_empty, mul_zero] at hsum0
        exact hsum0
      nlinarith [hA1.nu_zero_nonneg]
    | succ M =>
      rw [sum_range_succ']
      have htail : ∑ k ∈ range M, ν (k + 1) ≤ (1 - Δ_min) * ∑ k ∈ range M, S k := by
        rw [mul_sum]
        refine sum_le_sum fun k _ ↦ ?_
        have h1 := (hA1.nu_succ k).2
        have h2 : (1 - Δ (k + 1)) * S k ≤ (1 - Δ_min) * S k :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left (hA1.delta_mem k).1 1) (hS_nonneg k)
        exact h1.trans h2
      have hS_div : ∑ k ∈ range M, S k ≤
          (dcObj g h (x 0) + ν 0 - φBar + ∑' k, ε k) / Δ_min :=
        (le_div_iff₀' hΔpos).mpr (hsum_S M)
      have h1md : 0 ≤ 1 - Δ_min := sub_nonneg.mpr hA1.delta_min_lt_one.le
      have hmul : (1 - Δ_min) * ∑ k ∈ range M, S k ≤
          (1 - Δ_min) / Δ_min * (dcObj g h (x 0) + ν 0 - φBar + ∑' k, ε k) := by
        calc (1 - Δ_min) * ∑ k ∈ range M, S k
            ≤ (1 - Δ_min) * ((dcObj g h (x 0) + ν 0 - φBar + ∑' k, ε k) / Δ_min) :=
              mul_le_mul_of_nonneg_left hS_div h1md
          _ = (1 - Δ_min) / Δ_min * (dcObj g h (x 0) + ν 0 - φBar + ∑' k, ε k) := by ring
      linarith
  exact summable_of_sum_range_le hnu_nonneg hnu_bound

/-- **Section 5 Example 2 (Zhang–Hager nonmonotone cost update)**:
$Q_0 = 1$, $Q_{k+1} = \eta_k Q_k + 1$, $C_{k+1} = (\eta_k Q_k C_k + \phi(x^{k+1})) / Q_{k+1}$,
$\nu_k = C_k - \phi(x^k)$, and $\Delta_{k+1} = 1 / Q_{k+1}$ satisfy Strategy `(A1)` with
$\Delta_{\min} = 1 - \eta_{\max} > 0$, and hence also Strategy `(A2)` whenever $\phi$ is
bounded below and $\sum \varepsilon_k < \infty$. -/
theorem zhangHager_strategyA1_and_A2 {E : Type*} {g h : E → ℝ} {x : ℕ → E}
    {ε η Q C ν Δ : ℕ → ℝ}
    {η_min η_max : ℝ} (hη_min : 0 ≤ η_min) (hη_pos : 0 < η_max) (hη_max : η_max < 1)
    (hη_mem : ∀ k, η_min ≤ η k ∧ η k ≤ η_max)
    (hQ0 : Q 0 = 1) (hQ_succ : ∀ k, Q (k + 1) = η k * Q k + 1)
    (hC0 : dcObj g h (x 0) ≤ C 0)
    (hC_succ : ∀ k, C (k + 1) = (η k * Q k * C k + dcObj g h (x (k + 1))) / Q (k + 1))
    (hν_def : ∀ k, ν k = C k - dcObj g h (x k))
    (hΔ_def : ∀ k, Δ (k + 1) = 1 / Q (k + 1))
    (hdesc : ∀ k, dcObj g h (x (k + 1)) ≤ C k)
    (hε_nonneg : ∀ k, 0 ≤ ε k) :
    StrategyA1 g h x ε ν Δ (1 - η_max) ∧
      (BddBelow (range (dcObj g h)) → Summable ε → StrategyA2 ν) := by
  have hQ_bounds : ∀ k, 1 ≤ Q k ∧ Q k ≤ 1 / (1 - η_max) := by
    intro k
    induction k with
    | zero =>
      rw [hQ0]
      refine ⟨le_rfl, ?_⟩
      rw [le_div_iff₀ (sub_pos.mpr hη_max)]
      linarith
    | succ m ihm =>
      rw [hQ_succ m]
      have hηm_nonneg : 0 ≤ η m := hη_min.trans (hη_mem m).1
      refine ⟨by nlinarith [ihm.1], ?_⟩
      calc η m * Q m + 1 ≤ η_max * (1 / (1 - η_max)) + 1 := by
            nlinarith [(hη_mem m).2, ihm.2, ihm.1]
        _ = 1 / (1 - η_max) := by
            field_simp [(sub_pos.mpr hη_max).ne']; ring
  have hQ_pos : ∀ k, 0 < Q k := fun k ↦ lt_of_lt_of_le zero_lt_one (hQ_bounds k).1
  have hA1 : StrategyA1 g h x ε ν Δ (1 - η_max) := by
    refine ⟨sub_nonneg.mpr hη_max.le, ?_, ?_, ?_, ?_⟩
    · linarith
    · rw [hν_def 0]; linarith
    · intro k
      rw [hΔ_def k]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ (hQ_pos (k + 1))]
        have h1 := (le_div_iff₀ (sub_pos.mpr hη_max)).mp (hQ_bounds (k + 1)).2
        linarith
      · exact div_le_one_of_le₀ (hQ_bounds (k + 1)).1 (hQ_pos (k + 1)).le
    · intro k
      have hQk1 : Q (k + 1) ≠ 0 := (hQ_pos (k + 1)).ne'
      have hnu_eq : ν (k + 1) =
          (1 - Δ (k + 1)) * (dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k) := by
        rw [hν_def (k + 1), hν_def k, hΔ_def k, hC_succ k, hQ_succ k]
        have hQ_succ_ne : η k * Q k + 1 ≠ 0 := by
          rw [← hQ_succ k]; exact hQk1
        field_simp [hQ_succ_ne]
        ring
      have hS0 : 0 ≤ dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k := by
        rw [hν_def k]; linarith [hdesc k]
      have h1Δ : 0 ≤ 1 - Δ (k + 1) := by
        rw [hΔ_def k]
        have h1 : 1 / Q (k + 1) ≤ 1 :=
          div_le_one_of_le₀ (hQ_bounds (k + 1)).1 (hQ_pos (k + 1)).le
        linarith
      refine ⟨?_, ?_⟩
      · rw [hnu_eq]; exact mul_nonneg h1Δ hS0
      · rw [hnu_eq]
        have hε : 0 ≤ (1 - Δ (k + 1)) * ε k := mul_nonneg h1Δ (hε_nonneg k)
        linarith
  refine ⟨hA1, fun hbdd hε_sum ↦ ?_⟩
  have hnonneg : ∀ k, 0 ≤ dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k := fun k ↦ by
    have h1 := hdesc k
    have h2 := hν_def k
    have h3 := hε_nonneg k
    linarith
  exact strategyA2_of_strategyA1 hA1 (sub_pos.mpr hη_max) hbdd hε_nonneg hε_sum hnonneg

/-- **Section 5 Example 3 (Grippo–Lampariello–Lucidi nonmonotone scheme)**:
for $M > 0$, $m_0 = 0$, $0 \leq m_{k+1} \leq \min\{m_k + 1, M\}$, sliding-window maximizer
$l(k) \in \{k - m_k, \dots, k\}$ with $\phi(x^{l(k)}) = \max_{0 \leq j \leq m_k} \phi(x^{k - j})$,
and $\nu_k = \phi(x^{l(k)}) - \phi(x^k)$, any $\Delta_{k+1} \in [0, 1]$ satisfying
$\Delta_{k+1} (\phi(x^{l(k)}) - \phi(x^{k+1})) \leq \phi(x^{l(k)}) - \phi(x^{l(k+1)})$
satisfies Strategy `(A1)` with $\Delta_{\min} = 0$. -/
theorem gll_strategyA1 {E : Type*} {g h : E → ℝ} {x : ℕ → E} {ε ν Δ : ℕ → ℝ}
    {m l : ℕ → ℕ} {M : ℕ} (_hM : 0 < M)
    (hm0 : m 0 = 0) (_hm_succ : ∀ k, m (k + 1) ≤ min (m k + 1) M)
    (hl_mem : ∀ k, l k ∈ Finset.Icc (k - m k) k)
    (hl_max : ∀ k, ∀ j ≤ m k, dcObj g h (x (k - j)) ≤ dcObj g h (x (l k)))
    (hν_def : ∀ k, ν k = dcObj g h (x (l k)) - dcObj g h (x k))
    (hΔ_nonneg : ∀ k, 0 ≤ Δ (k + 1)) (hΔ_le_one : ∀ k, Δ (k + 1) ≤ 1)
    (hΔ_gll : ∀ k, Δ (k + 1) * (dcObj g h (x (l k)) - dcObj g h (x (k + 1))) ≤
      dcObj g h (x (l k)) - dcObj g h (x (l (k + 1))))
    (hε_nonneg : ∀ k, 0 ≤ ε k) :
    StrategyA1 g h x ε ν Δ 0 := by
  refine ⟨le_rfl, zero_lt_one, ?_, fun k ↦ ⟨hΔ_nonneg k, hΔ_le_one k⟩, fun k ↦ ?_⟩
  · rw [hν_def 0]
    have hl0 : l 0 = 0 := by
      have h0 := hl_mem 0
      rw [hm0, Nat.sub_zero, Finset.mem_Icc] at h0
      exact Nat.le_antisymm h0.2 h0.1
    simp [hl0]
  · refine ⟨?_, ?_⟩
    · rw [hν_def (k + 1)]
      have h0 := hl_max (k + 1) 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at h0
      linarith
    · rw [hν_def (k + 1), hν_def k]
      have h1Δ : 0 ≤ 1 - Δ (k + 1) := sub_nonneg.mpr (hΔ_le_one k)
      have hε : 0 ≤ (1 - Δ (k + 1)) * ε k := mul_nonneg h1Δ (hε_nonneg k)
      have hgll := hΔ_gll k
      linarith

/-- **Section 5 Example 4**: if $\omega > 0$, $u_k > 0$ with $\lim_{k \to \infty} u_k = \infty$,
and $\nu_k = \frac{\omega}{u_k} \|d^k\|^2$, then $\nu_k > 0$ whenever $d^k \neq 0$, $\nu_k \geq 0$
for all $k$, and $(\nu_k)$ satisfies Strategy `(A3)`. -/
theorem example4_strategyA3 {E : Type*} [NormedAddCommGroup E] {x y : ℕ → E} {ν u : ℕ → ℝ}
    {ω : ℝ} (hω : 0 < ω) (hu_pos : ∀ k, 0 < u k) (hu_tendsto : Tendsto u atTop atTop)
    (hν_def : ∀ k, ν k = ω / u k * ‖y k - x k‖ ^ 2) :
    (∀ k, y k - x k ≠ 0 → 0 < ν k) ∧ (∀ k, 0 ≤ ν k) ∧ StrategyA3 x y ν := by
  refine ⟨fun k hdk ↦ ?_, fun k ↦ ?_, fun δ hδ ↦ ?_⟩
  · rw [hν_def k]
    have hnorm : 0 < ‖y k - x k‖ := norm_pos_iff.mpr hdk
    exact mul_pos (div_pos hω (hu_pos k)) (sq_pos_of_pos hnorm)
  · rw [hν_def k]
    exact mul_nonneg (div_pos hω (hu_pos k)).le (sq_nonneg _)
  · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hu_tendsto.eventually_ge_atTop (ω / δ))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    rw [hν_def k]
    have hdiv : ω / u k ≤ δ := by
      rw [div_le_iff₀ (hu_pos k)]
      have h1 := (div_le_iff₀ hδ).mp (hk₀ k hk)
      linarith
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)

/-- **Section 5 Example 4 (`u_k = k + 1` specialization)**: $\nu_k = \frac{\omega}{k + 1} \|d^k\|^2$
with $\omega > 0$ is positive when $d^k \neq 0$ and satisfies Strategy `(A3)`. -/
theorem example4_nat_strategyA3 {E : Type*} [NormedAddCommGroup E] {x y : ℕ → E} {ν : ℕ → ℝ}
    {ω : ℝ} (hω : 0 < ω)
    (hν_def : ∀ k, ν k = ω / ((k : ℝ) + 1) * ‖y k - x k‖ ^ 2) :
    (∀ k, y k - x k ≠ 0 → 0 < ν k) ∧ (∀ k, 0 ≤ ν k) ∧ StrategyA3 x y ν :=
  example4_strategyA3 hω (fun k ↦ by positivity)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) hν_def

end Strategies

section FiniteDimConvergence

variable {n : ℕ}

/-- **Section 5 Example 1**: $\nu_0 > 0$, $0 < \Delta_{\min} \leq \Delta_{k+1} < 1$, and
$\nu_{k+1} = (1 - \Delta_{k+1})(\sigma/2 - \theta + \rho \lambda_k^2)\|d^k\|^2$ satisfy
Strategy `(A1)` (and Strategy `(A2)` whenever $\phi$ is bounded below and
$\sum \varepsilon_k < \infty$). -/
theorem example1_strategyA1_and_A2 {g h : EuclideanSpace ℝ (Fin n) → ℝ} {σ ρ θ β : ℝ}
    {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam Δ : ℕ → ℝ} {Δ_min : ℝ}
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hg : StrongConvexOn univ σ g) (hdk : ∀ k, y k - x k ≠ 0)
    (hν0 : 0 < ν 0) (hΔmin : 0 < Δ_min)
    (hΔmem : ∀ k, Δ_min ≤ Δ (k + 1) ∧ Δ (k + 1) < 1)
    (hν_def : ∀ k, ν (k + 1) =
      (1 - Δ (k + 1)) * (σ / 2 - θ + ρ * (lam k) ^ 2) * ‖y k - x k‖ ^ 2) :
    StrategyA1 g h x ε ν Δ Δ_min ∧
      (BddBelow (range (dcObj g h)) → Summable ε → StrategyA2 ν) := by
  have hΔlt1 : Δ_min < 1 := lt_of_le_of_lt (hΔmem 0).1 (hΔmem 0).2
  have hA1 : StrategyA1 g h x ε ν Δ Δ_min := by
    refine ⟨hΔmin.le, hΔlt1, hν0.le, fun k ↦ ⟨(hΔmem k).1, (hΔmem k).2.le⟩, fun k ↦ ?_⟩
    have h1Δ : 0 ≤ 1 - Δ (k + 1) := sub_nonneg.mpr (hΔmem k).2.le
    have hcoeff : 0 ≤ σ / 2 - θ + ρ * (lam k) ^ 2 := by
      have h1 := halg.theta_lt
      have h2 := halg.rho_pos.le
      positivity
    refine ⟨?_, ?_⟩
    · rw [hν_def k]
      exact mul_nonneg (mul_nonneg h1Δ hcoeff) (sq_nonneg _)
    · rw [hν_def k, mul_assoc]
      have hsucc := halg.dcObj_succ_le hg (hdk k)
      refine mul_le_mul_of_nonneg_left ?_ h1Δ
      linarith
  refine ⟨hA1, fun hbdd hε_sum ↦ ?_⟩
  have hnonneg : ∀ k, 0 ≤ dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k := fun k ↦ by
    have h1 := halg.step_sq_le_dcObj_sub hg (hdk k)
    have h2 : 0 ≤ (σ / 2 - θ) * ‖y k - x k‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr halg.theta_lt.le) (sq_nonneg _)
    linarith
  exact strategyA2_of_strategyA1 hA1 hΔmin hbdd halg.eps_nonneg hε_sum hnonneg

/-- For Zhang–Hager updates generated alongside `InmBDCAIterates`, Proposition `\label{descent1}`
guarantees $\phi(x^{k+1}) \leq C_k$ whenever
$\varepsilon_k \leq (\sigma/2 - \theta + \rho\lambda_k^2)\|d^k\|^2$ (and in particular whenever
$\varepsilon_k = 0$). More generally, `zhangHager_strategyA1_and_A2` assumes
$\phi(x^{k+1}) \leq C_k$ directly, which is necessary when $\varepsilon_k$ is unconstrained
(`zhangHager_example2_eps_pos_disproof`). -/
theorem zhangHager_desc_of_inmBDCA_eps_le {g h : EuclideanSpace ℝ (Fin n) → ℝ} {σ ρ θ β : ℝ}
    {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam C : ℕ → ℝ}
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hg : StrongConvexOn univ σ g) (hdk : ∀ k, y k - x k ≠ 0)
    (hε_le : ∀ k, ε k ≤ (σ / 2 - θ + ρ * (lam k) ^ 2) * ‖y k - x k‖ ^ 2)
    (hν_def : ∀ k, ν k = C k - dcObj g h (x k)) (k : ℕ) :
    dcObj g h (x (k + 1)) ≤ C k := by
  have hsucc := halg.dcObj_succ_le hg (hdk k)
  have hk := hε_le k
  rw [hν_def k] at hsucc
  linarith

/-- Specialization of `zhangHager_desc_of_inmBDCA_eps_le` to exact subgradients
($\varepsilon_k = 0$). -/
theorem zhangHager_desc_of_inmBDCA {g h : EuclideanSpace ℝ (Fin n) → ℝ} {σ ρ θ β : ℝ}
    {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam C : ℕ → ℝ}
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hg : StrongConvexOn univ σ g) (hdk : ∀ k, y k - x k ≠ 0)
    (hε_zero : ∀ k, ε k = 0) (hν_def : ∀ k, ν k = C k - dcObj g h (x k)) (k : ℕ) :
    dcObj g h (x (k + 1)) ≤ C k :=
  zhangHager_desc_of_inmBDCA_eps_le halg hg hdk
    (fun m ↦ by
      rw [hε_zero m]
      have h1 := halg.theta_lt.le
      have h2 := halg.rho_pos.le
      positivity)
    hν_def k

/-- **Disproof showing Section 5 Example 2 requires an explicit bound on $\varepsilon_k$ (or
$\phi(x^{k+1}) \leq C_k$)**: there exist $2$-strongly convex quadratic functions
$g, h : \mathbb{R} \to \mathbb{R}$ satisfying `(H1)`–`(H2)`, a full non-degenerate `InmBDCA`
sequence ($\sigma = 2$, $\rho = 1$, $\theta = 0$, $\beta = 1/2$, $d^k \neq 0$ for all $k$,
deterministic Armijo backtracking exit $j = 3$ at step $0$), and Zhang–Hager updates with
$0 < \eta_{\min} \leq \eta_{\max} < 1$, $Q_0 = 1$, $C_0 > \phi(x^0)$, and
$\nu_0 = C_0 - \phi(x^0) > 0$ such that $C_1 - \phi(x^1) < 0$ (precluding $\nu_1 \geq 0$ in
Strategy `(A1)` and Algorithm 2). -/
theorem zhangHager_example2_eps_pos_disproof :
    ∃ (g h : EuclideanSpace ℝ (Fin 1) → ℝ) (σ ρ θ β η_min η_max : ℝ)
      (x y w ξ : ℕ → EuclideanSpace ℝ (Fin 1)) (ε ν lamBar lam η Q C : ℕ → ℝ),
      DCStandingAssumptions g h σ ∧
      InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam ∧
      (∀ k, y k - x k ≠ 0) ∧
      0 < η_min ∧ η_min ≤ η_max ∧ η_max < 1 ∧
      (∀ k, η_min ≤ η k ∧ η k ≤ η_max) ∧
      Q 0 = 1 ∧ (∀ k, Q (k + 1) = η k * Q k + 1) ∧
      dcObj g h (x 0) < C 0 ∧
      (∀ k, C (k + 1) = (η k * Q k * C k + dcObj g h (x (k + 1))) / Q (k + 1)) ∧
      ν 0 = C 0 - dcObj g h (x 0) ∧
      (∀ i < 3, dcObj g h (y 0 + (β ^ i * lamBar 0) • (y 0 - x 0)) >
        dcObj g h (y 0) - ρ * (β ^ i * lamBar 0) ^ 2 * ‖y 0 - x 0‖ ^ 2 + ν 0) ∧
      lam 0 = β ^ 3 * lamBar 0 ∧
      C 1 - dcObj g h (x 1) < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 2 * (z 0) ^ 2
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (z 0) ^ 2
  have hnorm_sq1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  have hsc_g : StrongConvexOn univ (2 : ℝ) g := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ g z - 2 / 2 * ‖z‖ ^ 2) =
        fun z ↦ (z 0) ^ 2 := by
      ext z; rw [hnorm_sq1]; dsimp only [g]; ring
    rw [heq]
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid : (u * a 0 + v * b 0) ^ 2 =
        u * (a 0) ^ 2 + v * (b 0) ^ 2 - u * v * (a 0 - b 0) ^ 2 := by
      linear_combination ((a 0) ^ 2) * (by nlinarith [huv] : u * (u + v) - u = 0) +
        ((b 0) ^ 2) * (by nlinarith [huv] : v * (u + v) - v = 0)
    nlinarith [sq_nonneg (a 0 - b 0), mul_nonneg hu hv]
  have hsc_h : StrongConvexOn univ (2 : ℝ) h := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ h z - 2 / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 := by
      ext z; rw [hnorm_sq1]; dsimp only [h]; ring
    rw [heq]
    exact convexOn_const 0 convex_univ
  have hphi_eq : ∀ z : EuclideanSpace ℝ (Fin 1), dcObj g h z = (z 0) ^ 2 := fun z ↦ by
    simp only [dcObj_apply, g, h]; ring
  have hAssump : DCStandingAssumptions g h 2 :=
    ⟨by norm_num, hsc_g, hsc_h, ⟨0, by rintro _ ⟨z, rfl⟩; rw [hphi_eq]; exact sq_nonneg _⟩⟩
  let c : ℕ → ℝ
    | 0 => 0
    | m + 1 => (9 / 16 : ℝ) * (1 / 4 : ℝ) ^ m
  let cy : ℕ → ℝ
    | 0 => 1 / 2
    | m + 1 => (1 / 2 : ℝ) * c (m + 1)
  let cw : ℕ → ℝ
    | 0 => 2
    | m + 1 => 2 * c (m + 1)
  let ceps : ℕ → ℝ
    | 0 => 1
    | _ + 1 => 0
  let cnu : ℕ → ℝ
    | 0 => 1 / 10
    | _ + 1 => 0
  let clamBar : ℕ → ℝ
    | 0 => 1
    | _ + 1 => 1 / 2
  let clam : ℕ → ℝ
    | 0 => 1 / 8
    | _ + 1 => 1 / 2
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ c k • e₀
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ cy k • e₀
  let w : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ cw k • e₀
  let ξ : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ cw k • e₀
  let ε : ℕ → ℝ := ceps
  let ν : ℕ → ℝ := cnu
  let lamBar : ℕ → ℝ := clamBar
  let lam : ℕ → ℝ := clam
  let η : ℕ → ℝ := fun _ ↦ 1 / 2
  let Q : ℕ → ℝ := Nat.rec 1 (fun k q ↦ η k * q + 1)
  let C : ℕ → ℝ := Nat.rec (1 / 10)
    (fun k ck ↦ (η k * Q k * ck + dcObj g h (x (k + 1))) / Q (k + 1))
  have hdk_eq : ∀ k, y k - x k = (cy k - c k) • e₀ := fun k ↦ by simp [y, x, sub_smul]
  have hdk_norm : ∀ k, ‖y k - x k‖ = |cy k - c k| := fun k ↦ by
    rw [hdk_eq k, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have hdk_ne : ∀ k, y k - x k ≠ 0 := by
    intro k h0
    have hcomp := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) h0
    simp only [hdk_eq k, PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one, PiLp.zero_apply] at hcomp
    cases k with
    | zero => dsimp only [cy, c] at hcomp; norm_num at hcomp
    | succ m =>
      dsimp only [cy, c] at hcomp
      have hpow : (0 : ℝ) < (1 / 4 : ℝ) ^ m := by positivity
      linarith
  have hstep_succ : ∀ k, y k - x k ≠ 0 → x (k + 1) = y k + lam k • (y k - x k) := by
    intro k _
    simp only [x, y, lam, smul_smul, ← add_smul, ← sub_smul]
    congr 1
    cases k with
    | zero => dsimp only [c, cy, clam]; norm_num
    | succ m => dsimp only [c, cy, clam, pow_succ']; ring
  have hw_mem : ∀ k, w k ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun z ↦ (h z : EReal)) (ε k) (x k) := by
    intro k
    rw [mem_epsSubdifferential_inner_coe_iff]
    intro z
    have hinner : ⟪w k, z - x k⟫_ℝ = cw k * (z 0 - c k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, w, x, he₀_0]; ring
    have hxk : h (x k) = (c k) ^ 2 := by simp [h, x, he₀_0]
    rw [hinner, hxk]
    dsimp only [h]
    cases k with
    | zero =>
      dsimp only [cw, c, ε, ceps]
      nlinarith [sq_nonneg (z 0 - 1)]
    | succ m =>
      dsimp only [cw, ε, ceps]
      nlinarith [sq_nonneg (z 0 - c (m + 1))]
  have hxi_mem : ∀ k, ξ k ∈ Optimization.hilbertSubdiff g (y k) := by
    intro k
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro z
    have hinner : ⟪ξ k, z - y k⟫_ℝ = cw k * (z 0 - cy k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, ξ, y, he₀_0]; ring
    have hyk : g (y k) = 2 * (cy k) ^ 2 := by simp [g, y, he₀_0]
    rw [hinner, hyk]
    dsimp only [g]
    cases k with
    | zero =>
      dsimp only [cw, cy]
      nlinarith [sq_nonneg (z 0 - 1 / 2)]
    | succ m =>
      have hcw_eq : cw (m + 1) = 4 * cy (m + 1) := by dsimp only [cw, cy]; ring
      rw [hcw_eq]
      nlinarith [sq_nonneg (z 0 - cy (m + 1))]
  have harm : ∀ k, y k - x k ≠ 0 →
      dcObj g h (y k + lam k • (y k - x k)) ≤
        dcObj g h (y k) - 1 * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 + ν k := by
    intro k hne
    rw [← hstep_succ k hne, hphi_eq, hphi_eq, hdk_norm, sq_abs]
    simp only [x, y, PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one]
    cases k with
    | zero => dsimp only [c, cy, lam, clam, ν, cnu]; norm_num
    | succ m =>
      dsimp only [c, cy, lam, clam, ν, cnu]
      have hpow : (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ m * (1 / 4) := pow_succ (1 / 4 : ℝ) m
      rw [hpow]
      nlinarith [sq_nonneg ((1 / 4 : ℝ) ^ m)]
  let halg : InmBDCAIterates g h 2 1 0 (1 / 2) x y w ξ ε ν lamBar lam :=
    { sigma_pos := by norm_num
      rho_pos := one_pos
      theta_nonneg := le_rfl
      theta_lt := by norm_num
      beta_pos := by norm_num
      beta_lt_one := by norm_num
      eps_nonneg := fun k ↦ by cases k <;> dsimp [ε, ceps] <;> norm_num
      nu_nonneg := fun k ↦ by cases k <;> dsimp [ν, cnu] <;> norm_num
      lamBar_nonneg := fun k ↦ by cases k <;> dsimp [lamBar, clamBar] <;> norm_num
      w_mem := hw_mem
      xi_mem := hxi_mem
      inexact_tol := fun _ ↦ by simp [w, ξ]
      backtrack := fun k _ ↦ by
        cases k with
        | zero => exact ⟨3, by dsimp [lam, lamBar, clam, clamBar]; norm_num⟩
        | succ m => exact ⟨0, by dsimp [lam, lamBar, clam, clamBar]; norm_num⟩
      armijo := harm
      step_succ := hstep_succ }
  refine ⟨g, h, 2, 1, 0, 1 / 2, 1 / 2, 1 / 2, x, y, w, ξ, ε, ν, lamBar, lam, η, Q, C,
    hAssump, halg, hdk_ne, by norm_num, le_rfl, by norm_num, fun _ ↦ ⟨le_rfl, le_rfl⟩, rfl,
    fun _ ↦ rfl, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · rw [hphi_eq]
    simp [x, c, C]
  · rw [hphi_eq]
    simp [ν, cnu, C, x, c]
  · intro i hi
    have hy0_eq : dcObj g h (y 0) = 1 / 4 := by rw [hphi_eq]; simp [y, cy, he₀_0]; norm_num
    have hd0_sq : ‖y 0 - x 0‖ ^ 2 = 1 / 4 := by
      rw [hdk_norm 0, sq_abs]; dsimp [cy, c]; norm_num
    have hpt : ∀ t : ℝ, dcObj g h (y 0 + t • (y 0 - x 0)) = (1 / 2 + t * (1 / 2)) ^ 2 := by
      intro t
      rw [hphi_eq]
      simp [x, y, c, cy, he₀_0]
    rw [hpt, hy0_eq, hd0_sq]
    dsimp [lamBar, clamBar, ν, cnu]
    interval_cases i <;> norm_num
  · dsimp [lam, lamBar, clam, clamBar]; norm_num
  · have hx1 : dcObj g h (x 1) = 81 / 256 := by
      rw [hphi_eq]; simp [x, c, he₀_0]; norm_num
    have hQ1 : Q 1 = 3 / 2 := by simp [Q, η]; norm_num
    have hC1 : C 1 = 469 / 1920 := by
      change (η 0 * Q 0 * C 0 + dcObj g h (x 1)) / Q 1 = 469 / 1920
      rw [hx1, hQ1]
      dsimp only [C, η, Q]
      norm_num
    rw [hC1, hx1]
    norm_num


/-- **Subsequential convergence under vanishing step norms and tolerances**
(Proposition `\label{subseqconv}`): if $\lim_{k \to \infty} \|d^k\| = 0$ and
$\lim_{k \to \infty} \varepsilon_k = 0$ in InmBDCA, then every accumulation point of $(x^k)$ is
critical for $\phi = g - h$. -/
theorem isCritical_of_clusterPt_of_tendsto_zero {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hg : StrongConvexOn univ σ g) (hh : StrongConvexOn univ σ h)
    (hd_tendsto : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0))
    (hε_tendsto : Tendsto ε atTop (𝓝 0))
    {xBar : EuclideanSpace ℝ (Fin n)} (hcluster : MapClusterPt xBar atTop x) :
    IsCritical g h xBar := by
  have hσ := halg.sigma_pos
  have hgconv : ConvexOn ℝ univ g := hg.convexOn (fun _ ↦ by positivity)
  have hhconv : ConvexOn ℝ univ h := hh.convexOn (fun _ ↦ by positivity)
  have hhcont : Continuous h := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hhconv)
  obtain ⟨φ, hφmono, hφx⟩ := subseq_tendsto_of_neBot hcluster
  have hφd : Tendsto (fun j ↦ y (φ j) - x (φ j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hd_tendsto.comp hφmono.tendsto_atTop)
  have hφy : Tendsto (y ∘ φ) atTop (𝓝 xBar) := by
    have heq : (y ∘ φ) = fun j ↦ x (φ j) + (y (φ j) - x (φ j)) := by
      ext j; simp
    rw [heq]
    simpa using hφx.add hφd
  obtain ⟨hbd_ξ, hcl_ξ⟩ :=
    hilbertSubdiff_seq_bounded_and_cluster hgconv hφy (fun j ↦ halg.xi_mem (φ j))
  obtain ⟨ξBar, _, ψ, hψmono, hψξ⟩ :=
    hbd_ξ.isCompact_closure.tendsto_subseq fun j ↦ subset_closure ⟨j, rfl⟩
  let η : ℕ → ℕ := φ ∘ ψ
  have hηmono : StrictMono η := hφmono.comp hψmono
  have hξBar_g : ξBar ∈ Optimization.hilbertSubdiff g xBar := by
    refine hcl_ξ ξBar ?_
    rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hψξ.eventually hs)
    refine Filter.frequently_atTop.mpr fun M ↦ ?_
    refine ⟨ψ (max M N), le_trans (le_max_left M N) (hψmono.id_le _), ?_⟩
    exact hN (max M N) (le_max_right M N)
  have hη_tol : Tendsto (fun j ↦ w (η j) - ξ (η j)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ halg.inexact_tol (η j)) ?_
    simpa using (hd_tendsto.comp hηmono.tendsto_atTop).const_mul θ
  have hηw : Tendsto (w ∘ η) atTop (𝓝 ξBar) := by
    have hsum_lim : Tendsto (fun j ↦ (w (η j) - ξ (η j)) + ξ (η j)) atTop (𝓝 (0 + ξBar)) :=
      hη_tol.add hψξ
    simpa [Function.comp_def, η] using hsum_lim
  have hηx : Tendsto (x ∘ η) atTop (𝓝 xBar) := hφx.comp hψmono.tendsto_atTop
  have hηε : Tendsto (ε ∘ η) atTop (𝓝 0) := hε_tendsto.comp hηmono.tendsto_atTop
  have hξBar_h : ξBar ∈ Optimization.hilbertSubdiff h xBar := by
    rw [Optimization.hilbertSubdiff_def,
      ← TauCeti.epsSubdifferential_zero (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (h z : EReal))]
    exact mem_epsSubdifferential_inner_of_tendsto hhcont hηx hηε hηw (fun j ↦ halg.w_mem (η j))
  exact ⟨ξBar, hξBar_g, hξBar_h⟩

/-- **Global subsequential convergence under Strategy `(A2)`** (Theorem `\label{teoS2}`):
if $(\nu_k)$ satisfies Strategy `(A2)` ($\sum_{k=0}^\infty \nu_k < \infty$) and
$\sum_{k=0}^\infty \varepsilon_k < \infty$, then $\sum_{k=0}^\infty \|d^k\|^2 < \infty$ and every
accumulation point of $(x^k)$ is critical for $\phi = g - h$. -/
theorem isCritical_of_clusterPt_strategyA2 {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0)
    (hA2 : StrategyA2 ν) (hε_sum : Summable ε) :
    Summable (fun k ↦ ‖y k - x k‖ ^ 2) ∧
      ∀ xBar, MapClusterPt xBar atTop x → IsCritical g h xBar := by
  have hcpos : 0 < σ / 2 - θ := sub_pos.mpr halg.theta_lt
  have hpart : ∀ N : ℕ, (σ / 2 - θ) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 ≤
      dcObj g h (x 0) - hAssump.optVal + ∑' k, ν k + ∑' k, ε k := by
    intro N
    have hstep : ∀ k, (σ / 2 - θ) * ‖y k - x k‖ ^ 2 ≤
        (dcObj g h (x k) - dcObj g h (x (k + 1))) + ν k + ε k := by
      intro k
      linarith [halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk k)]
    have hsum := sum_le_sum fun k (_ : k ∈ range N) ↦ hstep k
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_range_sub' (fun k ↦ dcObj g h (x k)) N]
      at hsum
    have hν_le : ∑ k ∈ range N, ν k ≤ ∑' k, ν k :=
      hA2.sum_le_tsum (range N) (fun k _ ↦ halg.nu_nonneg k)
    have hε_le : ∑ k ∈ range N, ε k ≤ ∑' k, ε k :=
      hε_sum.sum_le_tsum (range N) (fun k _ ↦ halg.eps_nonneg k)
    linarith [hAssump.optVal_le (x N)]
  have hsum_d2 : Summable (fun k ↦ ‖y k - x k‖ ^ 2) := by
    refine summable_of_sum_range_le
      (c := (dcObj g h (x 0) - hAssump.optVal + ∑' k, ν k + ∑' k, ε k) / (σ / 2 - θ))
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    exact (le_div_iff₀' hcpos).mpr (hpart N)
  have hd_tendsto : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    have h0 := hsum_d2.tendsto_atTop_zero
    have hsq : Tendsto (fun k ↦ Real.sqrt (‖y k - x k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h0
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq
  refine ⟨hsum_d2, fun xBar hcl ↦ ?_⟩
  exact isCritical_of_clusterPt_of_tendsto_zero halg hAssump.strongConvex_g
    hAssump.strongConvex_h hd_tendsto hε_sum.tendsto_atTop_zero hcl

/-- **Global subsequential convergence under Strategy `(A3)`** (Theorem `\label{teoS3}`):
if $(\nu_k)$ satisfies Strategy `(A3)` and $\sum_{k=0}^\infty \varepsilon_k < \infty$, then
$\sum_{k=0}^\infty \|d^k\|^2 < \infty$ and every accumulation point of $(x^k)$ is critical for
$\phi = g - h$. -/
theorem isCritical_of_clusterPt_strategyA3 {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0)
    (hA3 : StrategyA3 x y ν) (hε_sum : Summable ε) :
    Summable (fun k ↦ ‖y k - x k‖ ^ 2) ∧
      ∀ xBar, MapClusterPt xBar atTop x → IsCritical g h xBar := by
  let δ : ℝ := (1 / 2) * (σ / 2 - θ)
  have hδpos : 0 < δ := by
    have := sub_pos.mpr halg.theta_lt
    positivity
  obtain ⟨k₀, hk₀⟩ := hA3 δ hδpos
  have htail_step : ∀ k ≥ k₀, δ * ‖y k - x k‖ ^ 2 ≤
      (dcObj g h (x k) - dcObj g h (x (k + 1))) + ε k := by
    intro k hk
    have h1 := halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk k)
    have h2 := hk₀ k hk
    dsimp only [δ] at h2 ⊢
    linarith
  have htail_sum : Summable (fun k ↦ ‖y (k + k₀) - x (k + k₀)‖ ^ 2) := by
    have hε_shift : Summable (fun k ↦ ε (k + k₀)) :=
      (summable_nat_add_iff k₀).mpr hε_sum
    refine summable_of_sum_range_le
      (c := (dcObj g h (x k₀) - hAssump.optVal + ∑' k, ε (k + k₀)) / δ)
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    have hsum := sum_le_sum fun k (_ : k ∈ range N) ↦ htail_step (k + k₀) (Nat.le_add_left k₀ k)
    have htele : ∑ i ∈ range N, (dcObj g h (x (i + k₀)) - dcObj g h (x (i + k₀ + 1))) =
        dcObj g h (x k₀) - dcObj g h (x (N + k₀)) := by
      have hsub := sum_range_sub' (fun k ↦ dcObj g h (x (k + k₀))) N
      simp only [zero_add] at hsub
      convert hsub using 1
      refine sum_congr rfl fun i _ ↦ ?_
      ring_nf
    rw [← mul_sum, sum_add_distrib, htele] at hsum
    have hε_le : ∑ k ∈ range N, ε (k + k₀) ≤ ∑' k, ε (k + k₀) :=
      hε_shift.sum_le_tsum (range N) (fun k _ ↦ halg.eps_nonneg (k + k₀))
    have hbd : δ * ∑ k ∈ range N, ‖y (k + k₀) - x (k + k₀)‖ ^ 2 ≤
        dcObj g h (x k₀) - hAssump.optVal + ∑' k, ε (k + k₀) := by
      linarith [hAssump.optVal_le (x (N + k₀))]
    exact (le_div_iff₀' hδpos).mpr hbd
  have hsum_d2 : Summable (fun k ↦ ‖y k - x k‖ ^ 2) :=
    (summable_nat_add_iff k₀).mp htail_sum
  have hd_tendsto : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    have h0 := hsum_d2.tendsto_atTop_zero
    have hsq : Tendsto (fun k ↦ Real.sqrt (‖y k - x k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h0
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq
  refine ⟨hsum_d2, fun xBar hcl ↦ ?_⟩
  exact isCritical_of_clusterPt_of_tendsto_zero halg hAssump.strongConvex_g
    hAssump.strongConvex_h hd_tendsto hε_sum.tendsto_atTop_zero hcl

/-- **Eventual monotonicity and convergence under relative error control** (Section 6 remark):
if $\nu_k \leq \delta \|d^k\|^2$ and $\varepsilon_k \leq \delta \|d^k\|^2$ for $k \geq k_0$ with
$\delta = \frac{1}{2}(\sigma / 2 - \theta)$, then $\phi(x^{k+1}) \leq \phi(x^k)$ for $k \geq k_0$
and $\lim_{k \to \infty} \varepsilon_k = 0$ suffices for $\lim_{k \to \infty} \|d^k\| = 0$ and
criticality of accumulation points. -/
theorem monotone_eventually_of_eps_le_of_strategyA3 {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0)
    (hA3 : StrategyA3 x y ν) {k₀ : ℕ}
    (hε_dom : ∀ k ≥ k₀, ε k ≤ ((1 / 2) * (σ / 2 - θ)) * ‖y k - x k‖ ^ 2)
    (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    (∃ k₁ : ℕ, ∀ k ≥ k₁, dcObj g h (x (k + 1)) ≤ dcObj g h (x k)) ∧
      Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) ∧
      ∀ xBar, MapClusterPt xBar atTop x → IsCritical g h xBar := by
  let δ : ℝ := (1 / 2) * (σ / 2 - θ)
  have hδpos : 0 < δ := by
    have := sub_pos.mpr halg.theta_lt
    positivity
  obtain ⟨kν, hkν⟩ := hA3 δ hδpos
  let k₁ : ℕ := max k₀ kν
  have hmono : ∀ k ≥ k₁, dcObj g h (x (k + 1)) ≤ dcObj g h (x k) := by
    intro k hk
    have h1 := halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk k)
    have h2 := hkν k ((le_max_right k₀ kν).trans hk)
    have h3 := hε_dom k ((le_max_left k₀ kν).trans hk)
    dsimp only [δ] at h2 h3
    linarith
  have hd_tendsto : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    have hanti : Antitone (fun m : ℕ ↦ dcObj g h (x (m + k₁))) :=
      antitone_nat_of_succ_le fun m ↦ by
        simpa [Nat.add_right_comm] using hmono (m + k₁) (Nat.le_add_left k₁ m)
    have hbdd : BddBelow (range (fun m : ℕ ↦ dcObj g h (x (m + k₁)))) := by
      refine ⟨hAssump.optVal, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact hAssump.optVal_le _
    have hL := tendsto_atTop_ciInf hanti hbdd
    have hdiff_lim : Tendsto (fun m : ℕ ↦ dcObj g h (x (m + k₁)) - dcObj g h (x (m + 1 + k₁)))
        atTop (𝓝 0) := by
      have hL1 : Tendsto (fun m : ℕ ↦ dcObj g h (x (m + 1 + k₁))) atTop
          (𝓝 (⨅ i, dcObj g h (x (i + k₁)))) := by
        convert hL.comp (tendsto_add_atTop_nat 1) using 1
        rfl
      simpa using hL.sub hL1
    have hsq_lim : Tendsto (fun m : ℕ ↦ ‖y (m + k₁) - x (m + k₁)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun m ↦ (dcObj g h (x (m + k₁)) - dcObj g h (x (m + 1 + k₁)) + ε (m + k₁)) / δ)
        (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) ?_
      · have h1 := halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk (m + k₁))
        have h2 := hkν (m + k₁) ((le_max_right k₀ kν).trans (Nat.le_add_left k₁ m))
        dsimp only [δ] at h2
        have h3 : δ * ‖y (m + k₁) - x (m + k₁)‖ ^ 2 ≤
            dcObj g h (x (m + k₁)) - dcObj g h (x (m + k₁ + 1)) + ε (m + k₁) := by
          dsimp only [δ]; linarith
        have h4 : m + k₁ + 1 = m + 1 + k₁ := by omega
        rw [h4] at h3
        exact (le_div_iff₀' hδpos).mpr h3
      · have hε_shift : Tendsto (fun m : ℕ ↦ ε (m + k₁)) atTop (𝓝 0) :=
          hε_tendsto.comp (tendsto_add_atTop_nat k₁)
        simpa using (hdiff_lim.add hε_shift).div_const δ
    have hnorm_shift : Tendsto (fun m : ℕ ↦ ‖y (m + k₁) - x (m + k₁)‖) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (‖y (m + k₁) - x (m + k₁)‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact (tendsto_add_atTop_iff_nat k₁).mp hnorm_shift
  refine ⟨⟨k₁, hmono⟩, hd_tendsto, fun xBar hcl ↦ ?_⟩
  exact isCritical_of_clusterPt_of_tendsto_zero halg hAssump.strongConvex_g
    hAssump.strongConvex_h hd_tendsto hε_tendsto hcl

/-- **Global subsequential convergence under Strategy `(A1)` with $\Delta_{\min} > 0$**
(Section 6 unlabelled theorem). -/
theorem isCritical_of_clusterPt_strategyA1_pos {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam Δ : ℕ → ℝ}
    {Δ_min : ℝ} (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0)
    (hA1 : StrategyA1 g h x ε ν Δ Δ_min) (hΔpos : 0 < Δ_min) (hε_sum : Summable ε) :
    ∀ xBar, MapClusterPt xBar atTop x → IsCritical g h xBar := by
  have hnonneg : ∀ k, 0 ≤ dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k := by
    intro k
    have h1 := halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk k)
    have h2 : 0 ≤ (σ / 2 - θ) * ‖y k - x k‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr halg.theta_lt.le) (sq_nonneg _)
    linarith
  have hA2 := strategyA2_of_strategyA1 hA1 hΔpos hAssump.bddBelow_obj halg.eps_nonneg hε_sum hnonneg
  exact (isCritical_of_clusterPt_strategyA2 hAssump halg hdk hA2 hε_sum).2

/-- **Monotone potential convergence and criticality for exact subproblems ($\varepsilon_k = 0$)
under Strategy `(A1)`** (Section 6 unlabelled theorem). -/
theorem exact_strategyA1_monotone_and_critical {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam Δ : ℕ → ℝ}
    {Δ_min : ℝ} (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0) (hε_zero : ∀ k, ε k = 0)
    (hA1 : StrategyA1 g h x ε ν Δ Δ_min) :
    (Antitone (fun k ↦ dcObj g h (x k) + ν k) ∧
        ∃ L : ℝ, Tendsto (fun k ↦ dcObj g h (x k) + ν k) atTop (𝓝 L)) ∧
      (Tendsto ν atTop (𝓝 0) →
        ∀ xBar, MapClusterPt xBar atTop x → IsCritical g h xBar) := by
  have hnonneg : ∀ k, 0 ≤ dcObj g h (x k) - dcObj g h (x (k + 1)) + ν k + ε k := by
    intro k
    have h1 := halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk k)
    have h2 : 0 ≤ (σ / 2 - θ) * ‖y k - x k‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr halg.theta_lt.le) (sq_nonneg _)
    linarith
  have hanti : Antitone (fun k ↦ dcObj g h (x k) + ν k) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hpot := strategyA1_potential_ineq hA1 hnonneg k
    rw [hε_zero k] at hpot
    linarith [hpot.1, hpot.2]
  have hnu_nonneg : ∀ k, 0 ≤ ν k := fun k ↦ by
    cases k with
    | zero => exact hA1.nu_zero_nonneg
    | succ m => exact (hA1.nu_succ m).1
  have hbdd : BddBelow (range (fun k ↦ dcObj g h (x k) + ν k)) := by
    refine ⟨hAssump.optVal, ?_⟩
    rintro _ ⟨k, rfl⟩
    linarith [hAssump.optVal_le (x k), hnu_nonneg k]
  have hL := tendsto_atTop_ciInf hanti hbdd
  refine ⟨⟨hanti, ⨅ k, dcObj g h (x k) + ν k, hL⟩, fun hν_tendsto xBar hcl ↦ ?_⟩
  have hcpos : 0 < σ / 2 - θ := sub_pos.mpr halg.theta_lt
  have hL1 : Tendsto (fun k ↦ dcObj g h (x (k + 1)) + ν (k + 1)) atTop
      (𝓝 (⨅ k, dcObj g h (x k) + ν k)) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hdiff_lim : Tendsto (fun k ↦ (dcObj g h (x k) + ν k) - (dcObj g h (x (k + 1)) + ν (k + 1)))
      atTop (𝓝 0) := by
    simpa using hL.sub hL1
  have hν1 : Tendsto (fun k ↦ ν (k + 1)) atTop (𝓝 0) :=
    hν_tendsto.comp (tendsto_add_atTop_nat 1)
  have hd2_lim : Tendsto (fun k ↦ ‖y k - x k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun k ↦
        (((dcObj g h (x k) + ν k) - (dcObj g h (x (k + 1)) + ν (k + 1))) + ν (k + 1)) /
          (σ / 2 - θ))
      (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ?_
    · have h1 := halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk k)
      rw [hε_zero k] at h1
      have h2 : (σ / 2 - θ) * ‖y k - x k‖ ^ 2 ≤
          ((dcObj g h (x k) + ν k) - (dcObj g h (x (k + 1)) + ν (k + 1))) + ν (k + 1) := by
        linarith
      exact (le_div_iff₀' hcpos).mpr h2
    · simpa using (hdiff_lim.add hν1).div_const (σ / 2 - θ)
  have hd_tendsto : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖y k - x k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hd2_lim
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have heq : ε = fun _ ↦ (0 : ℝ) := funext hε_zero
    rw [heq]
    exact tendsto_const_nhds
  exact isCritical_of_clusterPt_of_tendsto_zero halg hAssump.strongConvex_g
    hAssump.strongConvex_h hd_tendsto hε_tendsto hcl

end FiniteDimConvergence

end Papers.arxiv_2412_05697
