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

public import Papers.arxiv_2412_05697.NonmonotoneStrategiesAndConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Iteration-Complexity Bounds (Section 7)

Formalization of Section 7 of *An Inexact Boosted Difference of Convex Algorithm
for Nondifferentiable Functions* (`arXiv:2412.05697`), including a counterexample to both
displayed `(1 - \xi)` bounds in the second theorem of Section 7 and their sharp `(1 - 2\xi)`
form matching `\eqref{complexity2}`.

## Main declarations

- Minimum step norm and complexity bounds (Section 7): `minStepNorm`,
  `complexity_bound_strategyA2`, `complexity_iter_strategyA2`, `complexity_bound_strategyA3`,
  `complexity_iter_strategyA3`, `liminf_dir_norm_eq_zero`.
- Counterexample for the printed `(1 - \xi)` denominator in Section 7:
  `printed_strategyA3_bound_false`.

## Source correspondence

- `\eqref{complexity}`, `\eqref{complexity1}`, and Section 7 first theorem: `minStepNorm`,
  `complexity_bound_strategyA2`, `complexity_iter_strategyA2`.
- `\eqref{complexity2}` and Section 7 second theorem (with `(1 - 2\xi)` denominator):
  `complexity_bound_strategyA3`, `complexity_iter_strategyA3`, `printed_strategyA3_bound_false`.
- `\eqref{complexity3}` and Section 7 third theorem: `liminf_dir_norm_eq_zero`.

## Formalization notes

- Section 7, second theorem (`Inexact_BDCA_arxiv.tex`, lines 691–701): both displayed complexity
  bounds print `(1 - \xi)` in the denominator (and `\rho / 2 - \theta` in the hypotheses)
  instead of `(1 - 2\xi)` (and `\sigma / 2 - \theta`) derived in `\eqref{complexity2}`.
  We formalize the sharp `(1 - 2\xi)` bounds in `complexity_bound_strategyA3` and
  `complexity_iter_strategyA3`, together with a counterexample to both printed `(1 - \xi)`
  inequalities in `printed_strategyA3_bound_false`. (In the proof of Section 7, third theorem,
  lines 748, 754, and 758 also print `\rho / 2 - \theta` in place of `\sigma / 2 - \theta`
  without affecting the theorem statement.)
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2412_05697

section Complexity

variable {E : Type*} [NormedAddCommGroup E]

/-- Minimum direction norm $\min\{\|y^k - x^k\| : k = 0, \dots, N - 1\}$ over the first
`N > 0` iterations. -/
@[expose] noncomputable def minStepNorm (x y : ℕ → E) (N : ℕ) (hN : 0 < N) : ℝ :=
  (range N).inf' (nonempty_range_iff.mpr hN.ne') fun k ↦ ‖y k - x k‖

/-- Definitional unfolding of `minStepNorm`. -/
theorem minStepNorm_def (x y : ℕ → E) (N : ℕ) (hN : 0 < N) :
    minStepNorm x y N hN =
      (range N).inf' (nonempty_range_iff.mpr hN.ne') fun k ↦ ‖y k - x k‖ := rfl

/-- `minStepNorm` is bounded above by `‖y k - x k‖` for every `k < N`. -/
theorem minStepNorm_le (x y : ℕ → E) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) :
    minStepNorm x y N hN ≤ ‖y k - x k‖ :=
  inf'_le _ (mem_range.mpr hk)

/-- `minStepNorm` is nonnegative. -/
theorem minStepNorm_nonneg (x y : ℕ → E) (N : ℕ) (hN : 0 < N) :
    0 ≤ minStepNorm x y N hN := by
  rw [minStepNorm_def, le_inf'_iff]
  intro k _
  exact norm_nonneg _

/-- Squaring `minStepNorm` bounds `(min_{k < N} ‖d^k‖) ^ 2` by `(1 / N) * ∑_{k < N} ‖d^k‖ ^ 2`. -/
theorem natCast_mul_minStepNorm_sq_le_sum (x y : ℕ → E) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * (minStepNorm x y N hN) ^ 2 ≤ ∑ k ∈ range N, ‖y k - x k‖ ^ 2 := by
  have hterm : ∀ k ∈ range N, (minStepNorm x y N hN) ^ 2 ≤ ‖y k - x k‖ ^ 2 := by
    intro k hk
    have h1 := minStepNorm_le x y hN (mem_range.mp hk)
    have h2 := minStepNorm_nonneg x y N hN
    nlinarith
  have hsum := sum_le_sum hterm
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  exact hsum

end Complexity

section FiniteDimComplexity

variable {n : ℕ}

/-- **Iteration-complexity rate under Strategy `(A2)`** (Section 7 first theorem,
`\eqref{complexity1}`): if $(\nu_k)$ satisfies Strategy `(A2)` ($\sum_{k=0}^\infty \nu_k < \infty$)
and $\sum_{k=0}^\infty \varepsilon_k < \infty$, then for every $N > 0$,
$\min_{k < N} \|d^k\| \leq \frac{\sqrt{\phi(x^0) - \bar{\phi} + \sum_{k=0}^\infty \nu_k +
\sum_{k=0}^\infty \varepsilon_k}}{\sqrt{\sigma / 2 - \theta}} \frac{1}{\sqrt{N}}$. -/
theorem complexity_bound_strategyA2 {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0) (hA2 : StrategyA2 ν) (hε_sum : Summable ε)
    {N : ℕ} (hN : 0 < N) :
    minStepNorm x y N hN ≤
      Real.sqrt (dcObj g h (x 0) - hAssump.optVal + ∑' k, ν k + ∑' k, ε k) /
        Real.sqrt (σ / 2 - θ) * (1 / Real.sqrt (N : ℝ)) := by
  have hcpos : 0 < σ / 2 - θ := sub_pos.mpr halg.theta_lt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let M : ℝ := dcObj g h (x 0) - hAssump.optVal + ∑' k, ν k + ∑' k, ε k
  have hsum_d2 : ∑ k ∈ range N, ‖y k - x k‖ ^ 2 ≤ M / (σ / 2 - θ) := by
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
    have hbd : (σ / 2 - θ) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 ≤ M := by
      dsimp only [M]; linarith [hAssump.optVal_le (x N)]
    exact (le_div_iff₀' hcpos).mpr hbd
  have hmin_sq : (minStepNorm x y N hN) ^ 2 ≤ M / ((σ / 2 - θ) * (N : ℝ)) := by
    have h1 := (natCast_mul_minStepNorm_sq_le_sum x y hN).trans hsum_d2
    rw [mul_comm] at h1
    calc (minStepNorm x y N hN) ^ 2 ≤ M / (σ / 2 - θ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr h1
      _ = M / ((σ / 2 - θ) * (N : ℝ)) := by rw [div_div]
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ (minStepNorm x y N hN) ^ 2 := sq_nonneg _
    have hpos : 0 < (σ / 2 - θ) * (N : ℝ) := mul_pos hcpos hNpos
    exact (div_nonneg_iff.mp (h0.trans hmin_sq)).resolve_right
      (fun h ↦ not_lt_of_ge h.2 hpos) |>.1
  have hsqrt := Real.sqrt_le_sqrt hmin_sq
  rw [Real.sqrt_sq (minStepNorm_nonneg x y N hN),
    Real.sqrt_div hM_nonneg, Real.sqrt_mul hcpos.le] at hsqrt
  refine hsqrt.trans_eq ?_
  rw [← div_div, div_eq_mul_one_div]

/-- **$\varepsilon$-accuracy iteration bound under Strategy `(A2)`** (Section 7 first theorem):
for any target accuracy $\varepsilon > 0$ and $N > 0$ with
$N \geq \frac{\phi(x^0) - \bar{\phi} + \sum_{k=0}^\infty \nu_k +
\sum_{k=0}^\infty \varepsilon_k}{(\sigma / 2 - \theta)\varepsilon^2}$, we have
$\min_{k < N} \|d^k\| \leq \varepsilon$. -/
theorem complexity_iter_strategyA2 {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0) (hA2 : StrategyA2 ν) (hε_sum : Summable ε)
    {acc : ℝ} (hacc : 0 < acc) {N : ℕ} (hN : 0 < N)
    (hN_ge : (dcObj g h (x 0) - hAssump.optVal + ∑' k, ν k + ∑' k, ε k) /
      ((σ / 2 - θ) * acc ^ 2) ≤ (N : ℝ)) :
    minStepNorm x y N hN ≤ acc := by
  have hcpos : 0 < σ / 2 - θ := sub_pos.mpr halg.theta_lt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdenom_pos : 0 < (σ / 2 - θ) * acc ^ 2 := by positivity
  have hM_le : dcObj g h (x 0) - hAssump.optVal + ∑' k, ν k + ∑' k, ε k ≤
      (N : ℝ) * (σ / 2 - θ) * acc ^ 2 := by
    have h1 := (div_le_iff₀ hdenom_pos).mp hN_ge
    linarith
  have hbound := complexity_bound_strategyA2 hAssump halg hdk hA2 hε_sum hN
  refine hbound.trans ?_
  have hsqrt_le :
      Real.sqrt (dcObj g h (x 0) - hAssump.optVal + ∑' k, ν k + ∑' k, ε k) ≤
        Real.sqrt ((N : ℝ) * (σ / 2 - θ) * acc ^ 2) :=
    Real.sqrt_le_sqrt hM_le
  have hsqrt_eval :
      Real.sqrt ((N : ℝ) * (σ / 2 - θ) * acc ^ 2) =
        Real.sqrt (N : ℝ) * Real.sqrt (σ / 2 - θ) * acc := by
    rw [Real.sqrt_mul (mul_nonneg hNpos.le hcpos.le), Real.sqrt_mul hNpos.le,
      Real.sqrt_sq hacc.le]
  rw [hsqrt_eval] at hsqrt_le
  have hc_sqrt : 0 < Real.sqrt (σ / 2 - θ) := Real.sqrt_pos.mpr hcpos
  have hN_sqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  calc Real.sqrt (dcObj g h (x 0) - hAssump.optVal + ∑' k, ν k + ∑' k, ε k) /
        Real.sqrt (σ / 2 - θ) * (1 / Real.sqrt (N : ℝ))
      ≤ (Real.sqrt (N : ℝ) * Real.sqrt (σ / 2 - θ) * acc) /
          Real.sqrt (σ / 2 - θ) * (1 / Real.sqrt (N : ℝ)) := by gcongr
    _ = (Real.sqrt (σ / 2 - θ) / Real.sqrt (σ / 2 - θ)) *
          (Real.sqrt (N : ℝ) / Real.sqrt (N : ℝ)) * acc := by ring
    _ = acc := by rw [div_self hc_sqrt.ne', div_self hN_sqrt.ne']; ring

private theorem complexity_bound_strategyA3_of_le {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β ξ : ℝ} {x y w ξv : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    {k₀ : ℕ} (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξv ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0)
    (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1 / 2)
    (hε_dom : ∀ k, ε k ≤ ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2)
    (hν_dom : ∀ k ≥ k₀, ν k ≤ ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2)
    {N : ℕ} (hN : 0 < N) (hkN : k₀ ≤ N) :
    minStepNorm x y N hN ≤
      Real.sqrt (dcObj g h (x 0) - hAssump.optVal +
        ∑ k ∈ range k₀, ν k + ∑ k ∈ range k₀, ε k) /
        Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ)) * (1 / Real.sqrt (N : ℝ)) := by
  have hcpos : 0 < σ / 2 - θ := sub_pos.mpr halg.theta_lt
  have h1m2ξ : 0 < 1 - 2 * ξ := by linarith
  have hcoeff_pos : 0 < (1 - 2 * ξ) * (σ / 2 - θ) := mul_pos h1m2ξ hcpos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let M : ℝ := dcObj g h (x 0) - hAssump.optVal + ∑ k ∈ range k₀, ν k + ∑ k ∈ range k₀, ε k
  have hstep : ∀ k, (σ / 2 - θ) * ‖y k - x k‖ ^ 2 ≤
      (dcObj g h (x k) - dcObj g h (x (k + 1))) + ν k + ε k := fun k ↦ by
    linarith [halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk k)]
  have hsum := sum_le_sum fun k (_ : k ∈ range N) ↦ hstep k
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_range_sub' (fun k ↦ dcObj g h (x k)) N]
    at hsum
  have hsplit_ν : ∑ k ∈ range N, ν k =
      ∑ k ∈ range k₀, ν k + ∑ k ∈ Finset.Ico k₀ N, ν k :=
    (sum_range_add_sum_Ico ν hkN).symm
  have hsplit_ε : ∑ k ∈ range N, ε k =
      ∑ k ∈ range k₀, ε k + ∑ k ∈ Finset.Ico k₀ N, ε k :=
    (sum_range_add_sum_Ico ε hkN).symm
  have htail_ν : ∑ k ∈ Finset.Ico k₀ N, ν k ≤
      ξ * (σ / 2 - θ) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 := by
    calc ∑ k ∈ Finset.Ico k₀ N, ν k
        ≤ ∑ k ∈ Finset.Ico k₀ N, ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2 :=
          sum_le_sum fun k hk ↦ hν_dom k (Finset.mem_Ico.mp hk).1
      _ = ξ * (σ / 2 - θ) * ∑ k ∈ Finset.Ico k₀ N, ‖y k - x k‖ ^ 2 := by rw [← mul_sum]
      _ ≤ ξ * (σ / 2 - θ) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg
            (fun _ hk ↦ mem_range.mpr (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ sq_nonneg _
  have htail_ε : ∑ k ∈ Finset.Ico k₀ N, ε k ≤
      ξ * (σ / 2 - θ) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 := by
    calc ∑ k ∈ Finset.Ico k₀ N, ε k
        ≤ ∑ k ∈ Finset.Ico k₀ N, ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2 :=
          sum_le_sum fun k _ ↦ hε_dom k
      _ = ξ * (σ / 2 - θ) * ∑ k ∈ Finset.Ico k₀ N, ‖y k - x k‖ ^ 2 := by rw [← mul_sum]
      _ ≤ ξ * (σ / 2 - θ) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg
            (fun _ hk ↦ mem_range.mpr (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ sq_nonneg _
  have hbd : (1 - 2 * ξ) * (σ / 2 - θ) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 ≤ M := by
    dsimp only [M]
    have hopt := hAssump.optVal_le (x N)
    nlinarith [hξ_pos]
  have hsum_d2 : ∑ k ∈ range N, ‖y k - x k‖ ^ 2 ≤ M / ((1 - 2 * ξ) * (σ / 2 - θ)) :=
    (le_div_iff₀' hcoeff_pos).mpr hbd
  have hmin_sq : (minStepNorm x y N hN) ^ 2 ≤ M / (((1 - 2 * ξ) * (σ / 2 - θ)) * (N : ℝ)) := by
    have h1 := (natCast_mul_minStepNorm_sq_le_sum x y hN).trans hsum_d2
    rw [mul_comm] at h1
    calc (minStepNorm x y N hN) ^ 2 ≤ M / ((1 - 2 * ξ) * (σ / 2 - θ)) / (N : ℝ) :=
        (le_div_iff₀ hNpos).mpr h1
      _ = M / (((1 - 2 * ξ) * (σ / 2 - θ)) * (N : ℝ)) := by rw [div_div]
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ (minStepNorm x y N hN) ^ 2 := sq_nonneg _
    have hpos : 0 < ((1 - 2 * ξ) * (σ / 2 - θ)) * (N : ℝ) := mul_pos hcoeff_pos hNpos
    exact (div_nonneg_iff.mp (h0.trans hmin_sq)).resolve_right
      (fun h ↦ not_lt_of_ge h.2 hpos) |>.1
  have hsqrt := Real.sqrt_le_sqrt hmin_sq
  rw [Real.sqrt_sq (minStepNorm_nonneg x y N hN),
    Real.sqrt_div hM_nonneg, Real.sqrt_mul hcoeff_pos.le] at hsqrt
  refine hsqrt.trans_eq ?_
  rw [← div_div, div_eq_mul_one_div]

/-- **Iteration-complexity rate under Strategy `(A3)`** (Section 7 second theorem, repaired
with the sharp `(1 - 2\xi)(\sigma / 2 - \theta)` denominator derived in `\eqref{complexity2}`):
for $0 < \xi < 1/2$, $\varepsilon_k \leq \xi(\sigma / 2 - \theta)\|d^k\|^2$ for all $k$, and
$\nu_k \leq \xi(\sigma / 2 - \theta)\|d^k\|^2$ for all $k \geq k_0$, every $N > k_0$ satisfies
$\min_{k < N} \|d^k\| \leq \frac{\sqrt{\phi(x^0) - \bar{\phi} + \sum_{k=0}^{k_0 - 1}\nu_k +
\sum_{k=0}^{k_0 - 1}\varepsilon_k}}{\sqrt{(1 - 2\xi)(\sigma / 2 - \theta)}} \frac{1}{\sqrt{N}}$. -/
theorem complexity_bound_strategyA3 {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β ξ : ℝ} {x y w ξv : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    {k₀ : ℕ} (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξv ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0)
    (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1 / 2)
    (hε_dom : ∀ k, ε k ≤ ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2)
    (hν_dom : ∀ k ≥ k₀, ν k ≤ ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2)
    {N : ℕ} (hN_gt : k₀ < N) :
    minStepNorm x y N (Nat.zero_lt_of_lt hN_gt) ≤
      Real.sqrt (dcObj g h (x 0) - hAssump.optVal +
        ∑ k ∈ range k₀, ν k + ∑ k ∈ range k₀, ε k) /
        Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ)) * (1 / Real.sqrt (N : ℝ)) :=
  complexity_bound_strategyA3_of_le hAssump halg hdk hξ_pos hξ_lt hε_dom hν_dom
    (Nat.zero_lt_of_lt hN_gt) hN_gt.le

/-- **$\varepsilon$-accuracy iteration bound under Strategy `(A3)`** (Section 7 second theorem,
repaired with `(1 - 2\xi)`). -/
theorem complexity_iter_strategyA3 {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β ξ : ℝ} {x y w ξv : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    {k₀ : ℕ} (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξv ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0)
    (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1 / 2)
    (hε_dom : ∀ k, ε k ≤ ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2)
    (hν_dom : ∀ k ≥ k₀, ν k ≤ ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2)
    {acc : ℝ} (hacc : 0 < acc) {N : ℕ} (hN : 0 < N)
    (hN_ge : max (k₀ : ℝ) ((dcObj g h (x 0) - hAssump.optVal +
      ∑ k ∈ range k₀, ν k + ∑ k ∈ range k₀, ε k) /
      ((σ / 2 - θ) * (1 - 2 * ξ) * acc ^ 2)) ≤ (N : ℝ)) :
    minStepNorm x y N hN ≤ acc := by
  have hcpos : 0 < σ / 2 - θ := sub_pos.mpr halg.theta_lt
  have h1m2ξ : 0 < 1 - 2 * ξ := by linarith
  have hkN : k₀ ≤ N := Nat.cast_le.mp (le_trans (le_max_left _ _) hN_ge)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdenom_pos : 0 < (σ / 2 - θ) * (1 - 2 * ξ) * acc ^ 2 := by positivity
  have hM_le : dcObj g h (x 0) - hAssump.optVal +
      ∑ k ∈ range k₀, ν k + ∑ k ∈ range k₀, ε k ≤
      (N : ℝ) * ((1 - 2 * ξ) * (σ / 2 - θ)) * acc ^ 2 := by
    have h1 := (div_le_iff₀ hdenom_pos).mp (le_trans (le_max_right _ _) hN_ge)
    linarith
  have hbound :=
    complexity_bound_strategyA3_of_le hAssump halg hdk hξ_pos hξ_lt hε_dom hν_dom hN hkN
  refine hbound.trans ?_
  have hsqrt_le :
      Real.sqrt (dcObj g h (x 0) - hAssump.optVal +
        ∑ k ∈ range k₀, ν k + ∑ k ∈ range k₀, ε k) ≤
        Real.sqrt ((N : ℝ) * ((1 - 2 * ξ) * (σ / 2 - θ)) * acc ^ 2) :=
    Real.sqrt_le_sqrt hM_le
  have hsqrt_eval :
      Real.sqrt ((N : ℝ) * ((1 - 2 * ξ) * (σ / 2 - θ)) * acc ^ 2) =
        Real.sqrt (N : ℝ) * Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ)) * acc := by
    rw [Real.sqrt_mul (mul_nonneg hNpos.le (mul_nonneg h1m2ξ.le hcpos.le)),
      Real.sqrt_mul hNpos.le, Real.sqrt_sq hacc.le]
  rw [hsqrt_eval] at hsqrt_le
  have hc_sqrt : 0 < Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ)) :=
    Real.sqrt_pos.mpr (mul_pos h1m2ξ hcpos)
  have hN_sqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  calc Real.sqrt (dcObj g h (x 0) - hAssump.optVal +
          ∑ k ∈ range k₀, ν k + ∑ k ∈ range k₀, ε k) /
        Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ)) * (1 / Real.sqrt (N : ℝ))
      ≤ (Real.sqrt (N : ℝ) * Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ)) * acc) /
          Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ)) * (1 / Real.sqrt (N : ℝ)) := by gcongr
    _ = (Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ)) / Real.sqrt ((1 - 2 * ξ) * (σ / 2 - θ))) *
          (Real.sqrt (N : ℝ) / Real.sqrt (N : ℝ)) * acc := by ring
    _ = acc := by rw [div_self hc_sqrt.ne', div_self hN_sqrt.ne']; ring

/-- **Cesàro vanishing of nonmonotonicity and tolerances implies $\liminf \|d^k\| = 0$**
(Section 7 third theorem, `\eqref{complexity3}`). -/
theorem liminf_dir_norm_eq_zero {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ ρ θ β : ℝ} {x y w ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ε ν lamBar lam : ℕ → ℝ}
    (hAssump : DCStandingAssumptions g h σ)
    (halg : InmBDCAIterates g h σ ρ θ β x y w ξ ε ν lamBar lam)
    (hdk : ∀ k, y k - x k ≠ 0)
    (hν_cesaro : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, ν k) / (N : ℝ)) atTop (𝓝 0))
    (hε_cesaro : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, ε k) / (N : ℝ)) atTop (𝓝 0)) :
    Filter.liminf (fun k ↦ (‖y k - x k‖ : EReal)) atTop = 0 := by
  have hcpos : 0 < σ / 2 - θ := sub_pos.mpr halg.theta_lt
  have hcesaro_rhs : Tendsto (fun N : ℕ ↦
      (dcObj g h (x 0) - hAssump.optVal + ∑ k ∈ range N, ν k + ∑ k ∈ range N, ε k) /
        ((σ / 2 - θ) * (N : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (dcObj g h (x 0) - hAssump.optVal) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum := (h0.add hν_cesaro).add hε_cesaro
    have hdiv : Tendsto (fun N : ℕ ↦
        ((dcObj g h (x 0) - hAssump.optVal) / (N : ℝ) +
          (∑ k ∈ range N, ν k) / (N : ℝ) + (∑ k ∈ range N, ε k) / (N : ℝ)) /
          (σ / 2 - θ)) atTop (𝓝 0) := by
      simpa using hsum.div_const (σ / 2 - θ)
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hcne : σ / 2 - θ ≠ 0 := hcpos.ne'
    field_simp [hNne, hcne]
  have hfreq_sq_lt : ∀ δ : ℝ, 0 < δ → ∃ᶠ k in atTop, ‖y k - x k‖ ^ 2 < δ := by
    intro δ hδ
    rw [frequently_atTop]
    intro K
    by_contra hall
    push Not at hall
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp (hcesaro_rhs.eventually (gt_mem_nhds (half_pos hδ)))
    let N' : ℕ := max (2 * K + 1) N₁
    have hN'_gt : K < N' := by omega
    have hN'_pos : 0 < N' := Nat.zero_lt_of_lt hN'_gt
    have hN'_rhs :
        (dcObj g h (x 0) - hAssump.optVal + ∑ k ∈ range N', ν k + ∑ k ∈ range N', ε k) /
          ((σ / 2 - θ) * (N' : ℝ)) < δ / 2 := hN₁ N' (le_max_right _ _)
    have hstep : ∀ k, (σ / 2 - θ) * ‖y k - x k‖ ^ 2 ≤
        (dcObj g h (x k) - dcObj g h (x (k + 1))) + ν k + ε k := fun k ↦ by
      linarith [halg.step_sq_le_dcObj_sub hAssump.strongConvex_g (hdk k)]
    have hsum' := sum_le_sum fun k (_ : k ∈ range N') ↦ hstep k
    rw [← mul_sum, sum_add_distrib, sum_add_distrib,
      sum_range_sub' (fun k ↦ dcObj g h (x k)) N'] at hsum'
    have hbd' : (σ / 2 - θ) * ∑ k ∈ range N', ‖y k - x k‖ ^ 2 ≤
        dcObj g h (x 0) - hAssump.optVal + ∑ k ∈ range N', ν k + ∑ k ∈ range N', ε k := by
      linarith [hAssump.optVal_le (x N')]
    have hsum_d2' : ∑ k ∈ range N', ‖y k - x k‖ ^ 2 ≤
        (dcObj g h (x 0) - hAssump.optVal + ∑ k ∈ range N', ν k + ∑ k ∈ range N', ε k) /
          (σ / 2 - θ) := (le_div_iff₀' hcpos).mpr hbd'
    have hN'real : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
    have htot' : ∑ k ∈ range N', ‖y k - x k‖ ^ 2 < (δ / 2) * (N' : ℝ) := by
      have h1 := (div_lt_iff₀ (mul_pos hcpos hN'real)).mp hN'_rhs
      have h3 :
          (dcObj g h (x 0) - hAssump.optVal + ∑ k ∈ range N', ν k + ∑ k ∈ range N', ε k) /
            (σ / 2 - θ) < (δ / 2 * ((σ / 2 - θ) * (N' : ℝ))) / (σ / 2 - θ) :=
        (div_lt_div_iff_of_pos_right hcpos).mpr h1
      have h4 : (δ / 2 * ((σ / 2 - θ) * (N' : ℝ))) / (σ / 2 - θ) = (δ / 2) * (N' : ℝ) := by
        rw [mul_comm (δ / 2), mul_assoc, mul_div_cancel_left₀ _ hcpos.ne', mul_comm]
      linarith
    have hsub_sum' : ∑ k ∈ Finset.Ico K N', ‖y k - x k‖ ^ 2 ≤ ∑ k ∈ range N', ‖y k - x k‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg
        (fun _ hk ↦ mem_range.mpr (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ sq_nonneg _
    have hall'' : ∀ k ∈ Finset.Ico K N', δ ≤ ‖y k - x k‖ ^ 2 :=
      fun k hk ↦ hall k (Finset.mem_Ico.mp hk).1
    have hsum_ico' : ((N' - K : ℕ) : ℝ) * δ ≤ ∑ k ∈ Finset.Ico K N', ‖y k - x k‖ ^ 2 := by
      have h1 := sum_le_sum hall''
      simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      exact h1
    have h2K : (N' : ℝ) ≤ 2 * ((N' - K : ℕ) : ℝ) := by
      have hnat : N' ≤ 2 * (N' - K) := by
        have : 2 * K + 1 ≤ N' := le_max_left _ _
        omega
      exact_mod_cast hnat
    nlinarith
  have hge : (0 : EReal) ≤ Filter.liminf (fun k ↦ (‖y k - x k‖ : EReal)) atTop :=
    le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun k ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
  have hle_pos : ∀ δ : ℝ, 0 < δ →
      Filter.liminf (fun k ↦ (‖y k - x k‖ : EReal)) atTop ≤ (δ : EReal) := by
    intro δ hδ
    refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
    exact (hfreq_sq_lt (δ ^ 2) (sq_pos_of_pos hδ)).mono fun k hk ↦
      EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg (y k - x k)])
  refine le_antisymm ?_ hge
  suffices h : ∀ L : EReal, (∀ δ : ℝ, 0 < δ → L ≤ (δ : EReal)) → L ≤ 0 from h _ hle_pos
  intro L hL
  cases L with
  | bot => exact bot_le
  | top => exact (not_le_of_gt (EReal.coe_lt_top 1) (hL 1 zero_lt_one)).elim
  | coe r =>
    exact EReal.coe_nonpos.mpr (le_of_forall_pos_le_add fun δ hδ ↦ by
      rw [zero_add]
      exact EReal.coe_le_coe_iff.mp (hL δ hδ))

private theorem convexOn_max_zero_sq : ConvexOn ℝ univ (fun t : ℝ ↦ (max t 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
    refine max_le ?_ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb)
  have hsq1 : (max (a * x + b * y) 0) ^ 2 ≤ (a * max x 0 + b * max y 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have hid : (a * max x 0 + b * max y 0) ^ 2 =
      a * (max x 0) ^ 2 + b * (max y 0) ^ 2 - a * b * (max x 0 - max y 0) ^ 2 := by
    linear_combination ((max x 0) ^ 2) * (by nlinarith [hab] : a * (a + b) - a = 0) +
      ((max y 0) ^ 2) * (by nlinarith [hab] : b * (a + b) - b = 0)
  nlinarith [sq_nonneg (max x 0 - max y 0), mul_nonneg ha hb]

private theorem convexOn_max_sub_const (c : ℝ) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ max (z 0 - c) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have heq : a * x 0 + b * y 0 - c = a * (x 0 - c) + b * (y 0 - c) := by
    calc a * x 0 + b * y 0 - c = a * x 0 + b * y 0 - (a + b) * c := by rw [hab, one_mul]
      _ = a * (x 0 - c) + b * (y 0 - c) := by ring
  rw [heq]
  refine max_le ?_ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ 0) hb)

/-- **Disproof of both literal printed `(1 - \xi)` bounds in Section 7, second theorem**:
there exist `2`-strongly convex functions $g, h : \mathbb{R} \to \mathbb{R}$ satisfying all
standing assumptions `(H1)`–`(H2)`, a valid InmBDCA sequence with $\sigma = 2$, $\rho = 2$,
$\theta = 0$, $\beta = 1/2$, $\xi = 4/9 \in (0, 1/2)$, $k_0 = 0$, $N = 2 > k_0$, and target
accuracy $\mathrm{acc} = 19/20 > 0$ satisfying `(A3)` and all hypotheses of Section 7's second
theorem (under both $\sigma/2 - \theta = 1$ and the printed $\rho/2 - \theta = 1$), for which
**both** printed `(1 - \xi)` complexity bounds fail strictly:
$\min_{k < 2} \|d^k\| = 47/48 > \sqrt{129/160}$ and $2 \geq \max\{0, (43/48)/((5/9)(19/20)^2)\}$
while $\min_{k < 2} \|d^k\| = 47/48 > 19/20$. -/
theorem printed_strategyA3_bound_false :
    ∃ (g h : EuclideanSpace ℝ (Fin 1) → ℝ) (σ ρ θ β ξ acc : ℝ)
      (x y w ξv : ℕ → EuclideanSpace ℝ (Fin 1)) (ε ν lamBar lam : ℕ → ℝ)
      (hAssump : DCStandingAssumptions g h σ),
      InmBDCAIterates g h σ ρ θ β x y w ξv ε ν lamBar lam ∧
      (∀ k, y k - x k ≠ 0) ∧
      StrategyA3 x y ν ∧
      0 < ξ ∧ ξ < 1 / 2 ∧
      (∀ k, ε k ≤ ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2) ∧
      (∀ k ≥ 0, ν k ≤ ξ * (σ / 2 - θ) * ‖y k - x k‖ ^ 2) ∧
      0 < acc ∧
      Real.sqrt (dcObj g h (x 0) - hAssump.optVal +
        ∑ k ∈ range 0, ν k + ∑ k ∈ range 0, ε k) /
        Real.sqrt ((1 - ξ) * (σ / 2 - θ)) * (1 / Real.sqrt (2 : ℝ)) <
        minStepNorm x y 2 (by norm_num) ∧
      max (0 : ℝ) ((dcObj g h (x 0) - hAssump.optVal +
        ∑ k ∈ range 0, ν k + ∑ k ∈ range 0, ε k) /
        ((σ / 2 - θ) * (1 - ξ) * acc ^ 2)) ≤ (2 : ℝ) ∧
      acc < minStepNorm x y 2 (by norm_num) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
    (z 0) ^ 2 + 20 * (max (-z 0) 0) ^ 2 + (2 / 3 : ℝ) * max (z 0) 0 + 21 * max (z 0 - 1) 0
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
    (z 0) ^ 2 + 21 * max (z 0 - 47 / 48) 0
  have hnorm_sq1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  have hsc_g : StrongConvexOn univ (2 : ℝ) g := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ g z - 2 / 2 * ‖z‖ ^ 2) =
        fun z ↦ 20 * (max (-z 0) 0) ^ 2 + (2 / 3 : ℝ) * max (z 0) 0 + 21 * max (z 0 - 1) 0 := by
      ext z; rw [hnorm_sq1]; dsimp only [g]; ring
    rw [heq]
    have hc1 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ 20 * (max (-z 0) 0) ^ 2) := by
      refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hneg : -(u * a 0 + v * b 0) = u * (-a 0) + v * (-b 0) := by ring
      rw [hneg]
      have h := convexOn_max_zero_sq.2 (mem_univ (-a 0)) (mem_univ (-b 0)) hu hv huv
      simp only [smul_eq_mul] at h
      nlinarith
    have hc2 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (2 / 3 : ℝ) * max (z 0) 0) := by
      simpa using (convexOn_max_sub_const 0).smul (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hc3 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ 21 * max (z 0 - 1) 0) :=
      (convexOn_max_sub_const 1).smul (by norm_num : (0 : ℝ) ≤ 21)
    exact (hc1.add hc2).add hc3
  have hsc_h : StrongConvexOn univ (2 : ℝ) h := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ h z - 2 / 2 * ‖z‖ ^ 2) =
        fun z ↦ 21 * max (z 0 - 47 / 48) 0 := by
      ext z; rw [hnorm_sq1]; dsimp only [h]; ring
    rw [heq]
    exact (convexOn_max_sub_const (47 / 48)).smul (by norm_num : (0 : ℝ) ≤ 21)
  have hphi_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
      dcObj g h z =
        20 * (max (-z 0) 0) ^ 2 + (2 / 3 : ℝ) * max (z 0) 0 +
          21 * max (z 0 - 1) 0 - 21 * max (z 0 - 47 / 48) 0 := fun z ↦ by
    simp only [dcObj_apply, g, h]; ring
  have hphi_nonneg : ∀ z : EuclideanSpace ℝ (Fin 1), 0 ≤ dcObj g h z := by
    intro z
    rw [hphi_eq z]
    rcases le_total (z 0) 0 with ht0 | ht0
    · rw [max_eq_right ht0, max_eq_right (by linarith : z 0 - 1 ≤ 0),
        max_eq_right (by linarith : z 0 - 47 / 48 ≤ 0)]
      simp only [mul_zero, add_zero, sub_zero]; positivity
    · rw [max_eq_right (by linarith : -z 0 ≤ 0), max_eq_left ht0]
      rcases le_total (z 0) (47 / 48) with ht47 | ht47
      · rw [max_eq_right (by linarith : z 0 - 1 ≤ 0),
          max_eq_right (by linarith : z 0 - 47 / 48 ≤ 0)]
        simp only [mul_zero, add_zero, sub_zero]; positivity
      · rw [max_eq_left (by linarith : 0 ≤ z 0 - 47 / 48)]
        rcases le_total (z 0) 1 with ht1 | ht1
        · rw [max_eq_right (by linarith : z 0 - 1 ≤ 0)]
          linarith
        · rw [max_eq_left (by linarith : 0 ≤ z 0 - 1)]
          linarith
  let hAssump : DCStandingAssumptions g h 2 :=
    ⟨by norm_num, hsc_g, hsc_h, ⟨0, by rintro _ ⟨z, rfl⟩; exact hphi_nonneg z⟩⟩
  have hopt_val : hAssump.optVal = 0 := by
    have hphi0 : dcObj g h 0 = 0 := by rw [hphi_eq 0]; norm_num
    refine le_antisymm ?_ ?_
    · have h0 := hAssump.optVal_le 0
      rwa [hphi0] at h0
    · refine le_csInf ⟨0, ⟨0, hphi0⟩⟩ ?_
      rintro _ ⟨z, rfl⟩
      exact hphi_nonneg z
  let c : ℕ → ℝ
    | 0 => 2
    | 1 => 47 / 48
    | m + 2 => (-47 / 480 : ℝ) * (1 / 42 : ℝ) ^ m
  let cy : ℕ → ℝ
    | 0 => 1
    | 1 => 0
    | m + 2 => (-47 / 10080 : ℝ) * (1 / 42 : ℝ) ^ m
  let cw : ℕ → ℝ
    | 0 => 71 / 3
    | 1 => 2 / 3
    | m + 2 => 2 * c (m + 2)
  let ceps : ℕ → ℝ
    | 0 => 4 / 9
    | 1 => (4 / 9 : ℝ) * (47 / 48) ^ 2
    | _ + 2 => 0
  let clam : ℕ → ℝ
    | 0 => 1 / 48
    | 1 => 1 / 10
    | _ + 2 => 1 / 40
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ c k • e₀
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ cy k • e₀
  let w : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ cw k • e₀
  let ξv : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ cw k • e₀
  let ε : ℕ → ℝ := ceps
  let ν : ℕ → ℝ := fun k ↦ min (4 / 9 : ℝ) (1 / ((k : ℝ) + 1)) * ‖y k - x k‖ ^ 2
  let lamBar : ℕ → ℝ := clam
  let lam : ℕ → ℝ := clam
  have hdk_eq : ∀ k, y k - x k = (cy k - c k) • e₀ := fun k ↦ by
    simp [y, x, sub_smul]
  have hdk_norm : ∀ k, ‖y k - x k‖ = |cy k - c k| := fun k ↦ by
    rw [hdk_eq k, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have hc_tail_neg : ∀ m : ℕ, c (m + 2) < 0 := fun m ↦
    mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hdk_ne : ∀ k, y k - x k ≠ 0 := by
    intro k h0
    have hcomp := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) h0
    simp only [hdk_eq k, PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one, PiLp.zero_apply] at hcomp
    cases k with
    | zero => dsimp only [cy, c] at hcomp; norm_num at hcomp
    | succ k' =>
      cases k' with
      | zero => dsimp only [cy, c] at hcomp; norm_num at hcomp
      | succ m =>
        dsimp only [cy, c] at hcomp
        have hpow : (0 : ℝ) < (1 / 42 : ℝ) ^ m := by positivity
        linarith
  have hstep_succ : ∀ k, y k - x k ≠ 0 → x (k + 1) = y k + lam k • (y k - x k) := by
    intro k _
    simp only [x, y, lam, smul_smul, ← add_smul, ← sub_smul]
    congr 1
    cases k with
    | zero => dsimp only [c, cy, clam]; norm_num
    | succ k' =>
      cases k' with
      | zero => dsimp only [c, cy, clam]; norm_num
      | succ m =>
        dsimp only [c, cy, clam, pow_succ']
        ring
  have hw_mem : ∀ k, w k ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun z ↦ (h z : EReal)) (ε k) (x k) := by
    intro k
    rw [mem_epsSubdifferential_inner_coe_iff]
    intro z
    have hinner : ⟪w k, z - x k⟫_ℝ = cw k * (z 0 - c k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, w, x, he₀_0]; ring
    rw [hinner]
    cases k with
    | zero =>
      have hx0 : h (x 0) = 407 / 16 := by
        have hx0_0 : x 0 0 = 2 := by simp [x, c, he₀_0]
        dsimp only [h]; rw [hx0_0, max_eq_left (by norm_num : (0 : ℝ) ≤ 2 - 47 / 48)]
        norm_num
      rw [hx0]
      dsimp only [h, cw, c, ε, ceps]
      rcases le_total (z 0) (47 / 48) with hz | hz
      · rw [max_eq_right (by linarith : z 0 - 47 / 48 ≤ 0), mul_zero, add_zero]
        nlinarith [sq_nonneg (z 0 - 47 / 48), show z 0 - 1089 / 48 < 0 by linarith]
      · rw [max_eq_left (by linarith : 0 ≤ z 0 - 47 / 48)]
        nlinarith [sq_nonneg (z 0 - 4 / 3)]
    | succ k' =>
      cases k' with
      | zero =>
        have hx1 : h (x 1) = (47 / 48 : ℝ) ^ 2 := by
          have hx1_0 : x 1 0 = 47 / 48 := by simp [x, c, he₀_0]
          dsimp only [h]; rw [hx1_0, max_eq_right (by norm_num : (47 / 48 : ℝ) - 47 / 48 ≤ 0)]
          norm_num
        rw [hx1]
        dsimp only [h, cw, c, ε, ceps]
        have hm : 0 ≤ 21 * max (z 0 - 47 / 48) 0 := by positivity
        have hsq : 0 ≤ z 0 ^ 2 - 2 / 3 * z 0 + 1 / 9 := by
          nlinarith [sq_nonneg (z 0 - 1 / 3)]
        linarith
      | succ m =>
        have hxm_0 : x (m + 2) 0 = c (m + 2) := by simp [x, he₀_0]
        have hxm_neg : c (m + 2) < 0 := hc_tail_neg m
        have hxm : h (x (m + 2)) = (c (m + 2)) ^ 2 := by
          dsimp only [h]; rw [hxm_0, max_eq_right (by linarith : c (m + 2) - 47 / 48 ≤ 0)]
          ring
        rw [hxm]
        dsimp only [h, cw, ε, ceps]
        have hm : 0 ≤ 21 * max (z 0 - 47 / 48) 0 := by positivity
        nlinarith [sq_nonneg (z 0 - c (m + 2))]
  have hxi_mem : ∀ k, ξv k ∈ Optimization.hilbertSubdiff g (y k) := by
    intro k
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro z
    have hinner : ⟪ξv k, z - y k⟫_ℝ = cw k * (z 0 - cy k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, ξv, y, he₀_0]; ring
    rw [hinner]
    cases k with
    | zero =>
      have hy0 : g (y 0) = 5 / 3 := by
        have hy0_0 : y 0 0 = 1 := by simp [y, cy, he₀_0]
        dsimp only [g]; rw [hy0_0, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
          max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num : (1 : ℝ) - 1 ≤ 0)]
        norm_num
      rw [hy0]
      dsimp only [g, cw, cy]
      rcases le_total (z 0) 0 with hz0 | hz0
      · rw [max_eq_left (by linarith : 0 ≤ -z 0), max_eq_right hz0,
          max_eq_right (by linarith : z 0 - 1 ≤ 0)]
        nlinarith [sq_nonneg (z 0 + 1)]
      · rw [max_eq_right (by linarith : -z 0 ≤ 0), max_eq_left hz0]
        rcases le_total (z 0) 1 with hz1 | hz1
        · rw [max_eq_right (by linarith : z 0 - 1 ≤ 0)]
          nlinarith [show (z 0 - 1) * (z 0 - 22) ≥ 0 by nlinarith]
        · rw [max_eq_left (by linarith : 0 ≤ z 0 - 1)]
          nlinarith [sq_nonneg (z 0 - 1)]
    | succ k' =>
      cases k' with
      | zero =>
        have hy1 : g (y 1) = 0 := by
          have hy1_0 : y 1 0 = 0 := by simp [y, cy]
          dsimp only [g]; rw [hy1_0]; norm_num
        rw [hy1]
        dsimp only [g, cw, cy]
        have hm1 : 0 ≤ 20 * (max (-z 0) 0) ^ 2 := by positivity
        have hm2 : z 0 ≤ max (z 0) 0 := le_max_left _ 0
        have hm3 : 0 ≤ 21 * max (z 0 - 1) 0 := by positivity
        nlinarith [sq_nonneg (z 0)]
      | succ m =>
        have hym_0 : y (m + 2) 0 = cy (m + 2) := by simp [y, he₀_0]
        have hcm_neg : c (m + 2) < 0 := hc_tail_neg m
        have hym_eq : cy (m + 2) = (1 / 21 : ℝ) * c (m + 2) := by
          dsimp only [cy, c]; ring
        have hym_neg : cy (m + 2) < 0 := by linarith
        have hym : g (y (m + 2)) = 21 * (cy (m + 2)) ^ 2 := by
          dsimp only [g]; rw [hym_0, max_eq_left (by linarith : 0 ≤ -cy (m + 2)),
            max_eq_right hym_neg.le, max_eq_right (by linarith : cy (m + 2) - 1 ≤ 0)]
          ring
        rw [hym]
        dsimp only [g, cw]
        have hcw_eq : 2 * c (m + 2) = 42 * cy (m + 2) := by linarith
        rw [hcw_eq]
        have hm2 : 0 ≤ (2 / 3 : ℝ) * max (z 0) 0 := by positivity
        have hm3 : 0 ≤ 21 * max (z 0 - 1) 0 := by positivity
        rcases le_total (z 0) 0 with hz0 | hz0
        · rw [max_eq_left (by linarith : 0 ≤ -z 0)]
          nlinarith [sq_nonneg (z 0 - cy (m + 2))]
        · have hm1 : 0 ≤ 20 * (max (-z 0) 0) ^ 2 := by positivity
          nlinarith [sq_nonneg (z 0), mul_nonpos_of_nonpos_of_nonneg hym_neg.le hz0]
  have harm : ∀ k, y k - x k ≠ 0 →
      dcObj g h (y k + lam k • (y k - x k)) ≤
        dcObj g h (y k) - 2 * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 + ν k := by
    intro k hne
    rw [← hstep_succ k hne]
    cases k with
    | zero =>
      have hx1 : dcObj g h (x 1) = 47 / 72 := by
        have hx1_0 : x 1 0 = 47 / 48 := by simp [x, c, he₀_0]
        rw [hphi_eq (x 1), hx1_0, max_eq_right (by norm_num : -(47 / 48 : ℝ) ≤ 0),
          max_eq_left (by norm_num : (0 : ℝ) ≤ 47 / 48),
          max_eq_right (by norm_num : (47 / 48 : ℝ) - 1 ≤ 0),
          max_eq_right (by norm_num : (47 / 48 : ℝ) - 47 / 48 ≤ 0)]
        norm_num
      have hy0 : dcObj g h (y 0) = 11 / 48 := by
        have hy0_0 : y 0 0 = 1 := by simp [y, cy, he₀_0]
        rw [hphi_eq (y 0), hy0_0, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
          max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num : (1 : ℝ) - 1 ≤ 0),
          max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 47 / 48)]
        norm_num
      have hd0 : ‖y 0 - x 0‖ = 1 := by
        rw [hdk_norm 0]; dsimp only [cy, c]; norm_num
      have hν0 : ν 0 = 4 / 9 := by
        dsimp only [ν]; rw [hd0]; norm_num
      rw [hx1, hy0, hd0, hν0]
      dsimp only [lam, clam]
      norm_num
    | succ k' =>
      cases k' with
      | zero =>
        have hx2 : dcObj g h (x 2) = (1 / 5 : ℝ) * (47 / 48) ^ 2 := by
          have hx2_0 : x 2 0 = -47 / 480 := by simp [x, c, he₀_0]
          rw [hphi_eq (x 2), hx2_0, max_eq_left (by norm_num : (0 : ℝ) ≤ -(-47 / 480)),
            max_eq_right (by norm_num : (-47 / 480 : ℝ) ≤ 0),
            max_eq_right (by norm_num : (-47 / 480 : ℝ) - 1 ≤ 0),
            max_eq_right (by norm_num : (-47 / 480 : ℝ) - 47 / 48 ≤ 0)]
          norm_num
        have hy1 : dcObj g h (y 1) = 0 := by
          have hy1_0 : y 1 0 = 0 := by simp [y, cy]
          rw [hphi_eq (y 1), hy1_0]; norm_num
        have hd1 : ‖y 1 - x 1‖ = 47 / 48 := by
          rw [hdk_norm 1]; dsimp only [cy, c]; norm_num
        have hν1 : ν 1 = (4 / 9 : ℝ) * (47 / 48) ^ 2 := by
          dsimp only [ν]; rw [hd1]; norm_num
        rw [hx2, hy1, hd1, hν1]
        dsimp only [lam, clam]
        norm_num
      | succ m =>
        have hcm_neg : c (m + 2) < 0 := hc_tail_neg m
        have hx3_0 : x (m + 3) 0 = (1 / 42 : ℝ) * c (m + 2) := by
          simp only [x, c, PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one, pow_succ']; ring
        have hy2_0 : y (m + 2) 0 = (1 / 21 : ℝ) * c (m + 2) := by
          simp only [y, cy, c, PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one]; ring
        have hx3 : dcObj g h (x (m + 3)) = 20 * ((1 / 42 : ℝ) * c (m + 2)) ^ 2 := by
          rw [hphi_eq (x (m + 3)), hx3_0,
            max_eq_left (by linarith : 0 ≤ -((1 / 42 : ℝ) * c (m + 2))),
            max_eq_right (by linarith : (1 / 42 : ℝ) * c (m + 2) ≤ 0),
            max_eq_right (by linarith : (1 / 42 : ℝ) * c (m + 2) - 1 ≤ 0),
            max_eq_right (by linarith : (1 / 42 : ℝ) * c (m + 2) - 47 / 48 ≤ 0)]
          ring
        have hy2 : dcObj g h (y (m + 2)) = 20 * ((1 / 21 : ℝ) * c (m + 2)) ^ 2 := by
          rw [hphi_eq (y (m + 2)), hy2_0,
            max_eq_left (by linarith : 0 ≤ -((1 / 21 : ℝ) * c (m + 2))),
            max_eq_right (by linarith : (1 / 21 : ℝ) * c (m + 2) ≤ 0),
            max_eq_right (by linarith : (1 / 21 : ℝ) * c (m + 2) - 1 ≤ 0),
            max_eq_right (by linarith : (1 / 21 : ℝ) * c (m + 2) - 47 / 48 ≤ 0)]
          ring
        have hd2_sq : ‖y (m + 2) - x (m + 2)‖ ^ 2 = ((20 / 21 : ℝ) * c (m + 2)) ^ 2 := by
          rw [hdk_norm (m + 2), sq_abs]
          dsimp only [cy, c]; ring
        have hν_nn : 0 ≤ ν (m + 2) := by
          dsimp only [ν]; exact mul_nonneg (le_min (by norm_num) (by positivity)) (sq_nonneg _)
        rw [hx3, hy2, hd2_sq]
        dsimp only [lam, clam]
        nlinarith [sq_nonneg (c (m + 2))]
  let halg : InmBDCAIterates g h 2 2 0 (1 / 2) x y w ξv ε ν lamBar lam :=
    { sigma_pos := by norm_num
      rho_pos := by norm_num
      theta_nonneg := le_rfl
      theta_lt := by norm_num
      beta_pos := by norm_num
      beta_lt_one := by norm_num
      eps_nonneg := fun k ↦ by
        dsimp only [ε]
        cases k with
        | zero => dsimp only [ceps]; norm_num
        | succ k' =>
          cases k' with
          | zero => dsimp only [ceps]; norm_num
          | succ _ => dsimp only [ceps]; exact le_rfl
      nu_nonneg := fun k ↦ by
        dsimp only [ν]
        exact mul_nonneg (le_min (by norm_num) (by positivity)) (sq_nonneg _)
      lamBar_nonneg := fun k ↦ by
        dsimp only [lamBar]
        cases k with
        | zero => dsimp only [clam]; norm_num
        | succ k' =>
          cases k' with
          | zero => dsimp only [clam]; norm_num
          | succ _ => dsimp only [clam]; norm_num
      w_mem := hw_mem
      xi_mem := hxi_mem
      inexact_tol := fun _ ↦ by simp [w, ξv]
      backtrack := fun _ _ ↦ ⟨0, by simp [lam, lamBar]⟩
      armijo := harm
      step_succ := hstep_succ }
  have hA3 : StrategyA3 x y ν := by
    intro δ hδ
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
    refine ⟨k₀, fun k hk ↦ ?_⟩
    dsimp only [ν]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (min_le_right _ _).trans ?_
    have hk_cast : (k₀ : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    exact (one_div_le_one_div_of_le (by positivity) hk_cast).trans hk₀.le
  have hmin2 : minStepNorm x y 2 (by norm_num) = 47 / 48 := by
    have hd0 : ‖y 0 - x 0‖ = 1 := by rw [hdk_norm 0]; dsimp only [cy, c]; norm_num
    have hd1 : ‖y 1 - x 1‖ = 47 / 48 := by rw [hdk_norm 1]; dsimp only [cy, c]; norm_num
    simp [minStepNorm_def, Finset.range_add_one, hd0, hd1]
    norm_num
  have hx0_val : dcObj g h (x 0) = 43 / 48 := by
    have hx0_0 : x 0 0 = 2 := by simp [x, c, he₀_0]
    rw [hphi_eq (x 0), hx0_0, max_eq_right (by norm_num : (-2 : ℝ) ≤ 0),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 2), max_eq_left (by norm_num : (0 : ℝ) ≤ 2 - 1),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 2 - 47 / 48)]
    norm_num
  refine ⟨g, h, 2, 2, 0, 1 / 2, 4 / 9, 19 / 20, x, y, w, ξv, ε, ν, lamBar, lam, hAssump,
    halg, hdk_ne, hA3, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro k
    have hd0 : ‖y 0 - x 0‖ = 1 := by rw [hdk_norm 0]; dsimp only [cy, c]; norm_num
    have hd1 : ‖y 1 - x 1‖ = 47 / 48 := by rw [hdk_norm 1]; dsimp only [cy, c]; norm_num
    cases k with
    | zero => dsimp only [ε, ceps]; rw [hd0]; norm_num
    | succ k' =>
      cases k' with
      | zero => dsimp only [ε, ceps]; rw [hd1]; norm_num
      | succ _ => dsimp only [ε, ceps]; positivity
  · intro k _
    dsimp only [ν]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (min_le_left _ _).trans (by norm_num)
  · rw [hmin2, hx0_val, hopt_val]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, sub_zero]
    rw [← Real.sqrt_div (by positivity), one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have hlt : (43 / 48 : ℝ) / ((1 - 4 / 9) * (2 / 2)) * (2 : ℝ)⁻¹ < (47 / 48 : ℝ) ^ 2 := by
      norm_num
    have hsqrt_lt := Real.sqrt_lt_sqrt (by positivity) hlt
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 48)] at hsqrt_lt
  · rw [hx0_val, hopt_val]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, sub_zero]
    norm_num
  · rw [hmin2]
    norm_num

end FiniteDimComplexity

end Papers.arxiv_2412_05697
