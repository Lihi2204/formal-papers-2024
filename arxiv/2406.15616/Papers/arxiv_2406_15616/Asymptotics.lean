module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "An Optimal Selection
   Problem Associated with the Poisson Process", arXiv:2406.15616,
   https://arxiv.org/abs/2406.15616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15616.PoissonPrior
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamDeriv
public import PaperLib.Probability.ConvexOrder.EdmundsonMadansky

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.StochasticOrder
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Asymptotics and Probabilistic Bounds for Karamata–Stirling Critical Roots

This module formalizes Section 6 ("Asymptotics and Bounds", `CZ_20240918v1.tex` lines 428–688)
of Zakaria Derbazi, *An Optimal Selection Problem Associated with the Poisson Process*
(`arXiv:2406.15616v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_15616.pochhammerRatio`, `Papers.arxiv_2406_15616.digammaIncrement`:
  the Pochhammer ratio `\phi(n, k, \theta) = (k)_n / (k + \theta)_n` and digamma increment
  `\varphi(x, k) = \psi(x + k) - \psi(k)` (`\eqref{def.varphi}`).
* `Papers.arxiv_2406_15616.antitone_pochhammerRatio`,
  `Papers.arxiv_2406_15616.strictAnti_pochhammerRatio`,
  `Papers.arxiv_2406_15616.pochhammerRatio_sq_le`,
  `Papers.arxiv_2406_15616.pochhammerRatio_sq_lt`,
  `Papers.arxiv_2406_15616.strictConcaveOn_digammaIncrement`,
  `Papers.arxiv_2406_15616.concaveOn_digammaIncrement`,
  `Papers.arxiv_2406_15616.strictMonoOn_digammaIncrement`,
  `Papers.arxiv_2406_15616.monotoneOn_digammaIncrement`:
  Lemma `\label{lem.convex.concave.varphi}`, establishing antitonicity and log-convexity of
  `\phi(\cdot, k, \theta)` and strict concavity and strict monotonicity of `\varphi(\cdot, k)`.
* `Papers.arxiv_2406_15616.log_sub_inv_lt_digammaIncrement`,
  `Papers.arxiv_2406_15616.digammaIncrement_lt_log`,
  `Papers.arxiv_2406_15616.log_lt_digammaIncrement_nat`,
  `Papers.arxiv_2406_15616.digammaIncrement_nat_lt_log`:
  Lemma `\label{lem.bounds.varphi}` (`\eqref{varphi.ineq}`) and the integer harmonicRemark.
* `Papers.arxiv_2406_15616.edmundson_madansky_concave`,
  `Papers.arxiv_2406_15616.integral_digammaIncrement_poisson_le`,
  `Papers.arxiv_2406_15616.poisson_digammaIncrement_binomial_lower`,
  `Papers.arxiv_2406_15616.poisson_digammaIncrement_truncated_lower`:
  Theorem `\label{thm.EM}` and Theorem `\label{lem.upperbound.concave}`
  (`\eqref{exp.varphi.ineq1}`, `\eqref{exp.varphi.ineq2}`).
* `Papers.arxiv_2406_15616.chebyshev_covariance_antitone`,
  `Papers.arxiv_2406_15616.chebyshev_stochasticOrder_left`,
  `Papers.arxiv_2406_15616.chebyshev_stochasticOrder_product_bound`,
  `Papers.arxiv_2406_15616.erratum_chebyshev_stochasticOrder_counterexample`,
  `Papers.arxiv_2406_15616.erratum_chebyshev_stochasticOrder_part_iii_counterexample`:
  Assertion `\label{lem.expectation}` (Chebyshev's other inequality, stochastic-order extensions,
  and counterexamples).
* `Papers.arxiv_2406_15616.kummerRootEquation_eq_integral_poisson`,
  `Papers.arxiv_2406_15616.integral_pochhammerRatio_mul_digammaIncrement_at_root`,
  `Papers.arxiv_2406_15616.inv_le_integral_digammaIncrement_poisson`,
  `Papers.arxiv_2406_15616.kummerCriticalRoot_lower_bound`,
  `Papers.arxiv_2406_15616.erratum_poisson_root_lower_bound_counterexample`,
  `Papers.arxiv_2406_15616.kummerCriticalRoot_upper_bound_eventually`,
  `Papers.arxiv_2406_15616.tendsto_kummerCriticalRoot_div_natCast`:
  Main Theorem `\label{thm.bounds.roots}` (`\eqref{poisson.root.bounds}`), establishing the
  Poisson digamma expectation lower bound `1/\theta \le \mathbb{E}[\varphi(\xi_{\gamma_k}, k)]`,
  sharp non-asymptotic lower bound, and `\lim_{k \to \infty} \gamma_k / k = e^{1/\theta} - 1`.

## Source correspondence

* `CZ_20240918v1.tex` (`arXiv:2406.15616v1`, lines 428–688):
  - `\eqref{def.varphi}`: `pochhammerRatio`, `digammaIncrement`.
  - `\label{lem.convex.concave.varphi}`: `antitone_pochhammerRatio`,
    `strictAnti_pochhammerRatio`, `pochhammerRatio_sq_le`, `pochhammerRatio_sq_lt`,
    `strictConcaveOn_digammaIncrement`, `strictMonoOn_digammaIncrement`.
  - `\label{lem.bounds.varphi}` (`\eqref{varphi.ineq}`) & Remark: `log_sub_inv_lt_digammaIncrement`,
    `digammaIncrement_lt_log`, `log_lt_digammaIncrement_nat`, `digammaIncrement_nat_lt_log`.
  - `\label{thm.EM}` & `\label{lem.upperbound.concave}` (`\eqref{exp.varphi.ineq1}`,
    `\eqref{exp.varphi.ineq2}`): `edmundson_madansky_concave`,
    `integral_digammaIncrement_poisson_le`, `poisson_digammaIncrement_binomial_lower`,
    `poisson_digammaIncrement_truncated_lower`.
  - `\label{lem.expectation}`: `chebyshev_covariance_antitone`,
    `chebyshev_stochasticOrder_left`, `chebyshev_stochasticOrder_product_bound`.
  - Main Theorem `\label{thm.bounds.roots}` (`\eqref{poisson.root.bounds}`):
    `inv_le_integral_digammaIncrement_poisson`, `kummerCriticalRoot_lower_bound`,
    `kummerCriticalRoot_upper_bound_eventually`, `tendsto_kummerCriticalRoot_div_natCast`.

## Formalization Notes

* In `\label{thm.bounds.roots}` (`arXiv:2406.15616v1`, `CZ_20240918v1.tex` line 447 and line 673),
  the stated lower bound `(e^{1/\theta + 1/(2(k-1))} - 1)(k - 1) \le \gamma_k` arises from
  substituting the lower bound of `\eqref{varphi.ineq}` in the opposite direction into
  `1/\theta \le \varphi(\gamma_k, k)`. At `(k, \theta) = (2, 100)`,
  `erratum_poisson_root_lower_bound_counterexample` proves `\gamma_2 < 1/2 < e^{51/100} - 1`.
  Theorem `kummerCriticalRoot_lower_bound` proves the valid lower bound
  `(e^{1/\theta} - 1)(k - 1) - 1 < \gamma_k` for all `k \ge 2` and `\theta > 0`.
* In Assertion `\label{lem.expectation}` (`CZ_20240918v1.tex` lines 604–608):
  - Part (ii) requires `0 \le \mathbb{E}[g(X)]` (`erratum_chebyshev_stochasticOrder_counterexample`
    exhibits `X = 0, Y = 1, f(x) = x, g(x) = -1`).
  - Part (iii) states `\mathbb{E}[f(Y)g(Y)] \ge \mathbb{E}[f(X)]\mathbb{E}[g(Y)]` for `f`
    nondecreasing and `g` nonincreasing, which fails even for `X = Y` by part (i)
    (`erratum_chebyshev_stochasticOrder_part_iii_counterexample` exhibits
    `X = Y \sim \mathrm{Bern}(1/2)`, `f(x) = x`, `g(x) = 1 - x`, where
    `\mathbb{E}[f(Y)g(Y)] = 0 < 1/4 = \mathbb{E}[f(X)]\mathbb{E}[g(Y)]`);
    `chebyshev_stochasticOrder_product_bound` proves the valid product bound
    `\mathbb{E}[f(X)]\mathbb{E}[g(Y)] \le \mathbb{E}[f(Y)]\mathbb{E}[g(Y)]`.
  - In the proof of `\label{thm.bounds.roots}` (lines 658–666), applying part (iii) yields the
    reversed inequality `\mathbb{E}[\varphi(\xi_{\gamma_k}, k)] \le 1/\theta` (whereas part (i)
    gives the true inequality `1/\theta \le \mathbb{E}[\varphi(\xi_{\gamma_k}, k)]` proved in
    `inv_le_integral_digammaIncrement_poisson`). Theorem `tendsto_kummerCriticalRoot_div_natCast`
    establishes `\lim_{k \to \infty} \gamma_k / k = e^{1/\theta} - 1` unconditionally via direct
    concentration of `\phi(\xi_x, k, \theta)(\theta \varphi(\xi_x, k) - 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_15616

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

/-! ### Pochhammer Ratio `\phi(n, k, \theta)` and Digamma Increment `\varphi(x, k)` -/

/-- The Pochhammer ratio `\phi(n, k, \theta) = (k)_n / (k + \theta)_n` (`\eqref{def.varphi}`). -/
@[expose] def pochhammerRatio (n k : ℕ) (theta : ℝ) : ℝ :=
  (ascPochhammer ℝ n).eval (k : ℝ) / (ascPochhammer ℝ n).eval ((k : ℝ) + theta)

/-- Unfolding lemma for `pochhammerRatio`. -/
theorem pochhammerRatio_def (n k : ℕ) (theta : ℝ) :
    pochhammerRatio n k theta =
      (ascPochhammer ℝ n).eval (k : ℝ) / (ascPochhammer ℝ n).eval ((k : ℝ) + theta) := rfl

/-- At `n = 0`, `pochhammerRatio 0 k theta = 1`. -/
@[simp] theorem pochhammerRatio_zero (k : ℕ) (theta : ℝ) :
    pochhammerRatio 0 k theta = 1 := by
  simp [pochhammerRatio]

/-- Step recurrence for `pochhammerRatio`. -/
theorem pochhammerRatio_succ (n k : ℕ) (theta : ℝ) :
    pochhammerRatio (n + 1) k theta =
      pochhammerRatio n k theta * (((k : ℝ) + n) / ((k : ℝ) + theta + n)) := by
  dsimp [pochhammerRatio]
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, div_mul_div_comm]

/-- Strict positivity of `pochhammerRatio n k theta` for `1 ≤ k` and `0 < theta`. -/
theorem pochhammerRatio_pos {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) (n : ℕ) :
    0 < pochhammerRatio n k theta := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact div_pos (ascPochhammer_pos n (k : ℝ) hk_pos)
    (ascPochhammer_pos n ((k : ℝ) + theta) (by linarith))

/-- Nonnegativity of `pochhammerRatio n k theta` for all `k : ℕ` and `0 < theta`. -/
theorem pochhammerRatio_nonneg (k : ℕ) {theta : ℝ} (htheta : 0 < theta) (n : ℕ) :
    0 ≤ pochhammerRatio n k theta := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases n with
    | zero => simp
    | succ n =>
      rw [pochhammerRatio_def, ascPochhammer_succ_left]
      simp
  · exact (pochhammerRatio_pos hk htheta n).le

/-- Upper bound `pochhammerRatio n k theta ≤ 1` for `0 < theta`. -/
theorem pochhammerRatio_le_one (k : ℕ) {theta : ℝ} (htheta : 0 < theta) (n : ℕ) :
    pochhammerRatio n k theta ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammerRatio_succ]
    have hd : 0 < (k : ℝ) + theta + (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
    have hstep : ((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ)) ≤ 1 := by
      rw [div_le_one hd]
      linarith
    calc pochhammerRatio n k theta * (((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ)))
        ≤ 1 * 1 := mul_le_mul ih hstep
          (div_nonneg (by positivity) hd.le) zero_le_one
      _ = 1 := one_mul 1

/-- The digamma increment `\varphi(x, k) = \psi(x + k) - \psi(k)` (`\eqref{def.varphi}`). -/
@[expose] def digammaIncrement (x : ℝ) (k : ℕ) : ℝ :=
  Real.digamma (x + (k : ℝ)) - Real.digamma (k : ℝ)

/-- Unfolding lemma for `digammaIncrement`. -/
theorem digammaIncrement_def (x : ℝ) (k : ℕ) :
    digammaIncrement x k = Real.digamma (x + (k : ℝ)) - Real.digamma (k : ℝ) := rfl

/-- At `x = 0`, `digammaIncrement 0 k = 0`. -/
@[simp] theorem digammaIncrement_zero (k : ℕ) :
    digammaIncrement 0 k = 0 := by
  simp [digammaIncrement]

/-- At integer arguments `n : ℕ`, `digammaIncrement (n : ℝ) k` equals the partial harmonic sum
`\sum_{j=0}^{n-1} (k + j)^{-1}` (`1 ≤ k`). -/
theorem digammaIncrement_natCast_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    digammaIncrement (n : ℝ) k = ∑ j ∈ Finset.range n, ((k : ℝ) + j)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [digammaIncrement_def, add_comm, Real.sum_inv_add_eq_digamma_sub hk_pos n]

/-! ### Convexity, Concavity, and Monotonicity -/

/-- Lemma `\label{lem.convex.concave.varphi}` part (i), monotonicity:
`n ↦ pochhammerRatio n k theta` is antitone for `0 < theta`. -/
theorem antitone_pochhammerRatio (k : ℕ) {theta : ℝ} (htheta : 0 < theta) :
    Antitone (fun n : ℕ ↦ pochhammerRatio n k theta) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [pochhammerRatio_succ]
  have hd : 0 < (k : ℝ) + theta + (n : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hstep : ((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ)) ≤ 1 := by
    rw [div_le_one hd]
    linarith
  exact mul_le_of_le_one_right (pochhammerRatio_nonneg k htheta n) hstep

/-- Lemma `\label{lem.convex.concave.varphi}` part (i), strict monotonicity: for `1 ≤ k` and
`0 < theta`, `n ↦ pochhammerRatio n k theta` is strictly antitone. -/
theorem strictAnti_pochhammerRatio {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) :
    StrictAnti (fun n : ℕ ↦ pochhammerRatio n k theta) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [pochhammerRatio_succ]
  have hd : 0 < (k : ℝ) + theta + (n : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hstep : ((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ)) < 1 := by
    rw [div_lt_one hd]
    linarith
  exact mul_lt_of_lt_one_right (pochhammerRatio_pos hk htheta n) hstep

/-- Lemma `\label{lem.convex.concave.varphi}` part (i), strict log-convexity for `1 ≤ k`,
`0 < theta`: `\phi(n + 1)^2 < \phi(n) \phi(n + 2)`. -/
theorem pochhammerRatio_sq_lt {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) (n : ℕ) :
    pochhammerRatio (n + 1) k theta ^ 2 <
      pochhammerRatio n k theta * pochhammerRatio (n + 2) k theta := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd1 : 0 < (k : ℝ) + theta + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd2 : 0 < (k : ℝ) + theta + ((n + 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hratio_lt :
      ((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ)) <
        ((k : ℝ) + ((n + 1 : ℕ) : ℝ)) / ((k : ℝ) + theta + ((n + 1 : ℕ) : ℝ)) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    push_cast
    nlinarith
  have h1 := pochhammerRatio_succ n k theta
  have h2 := pochhammerRatio_succ (n + 1) k theta
  rw [h2, h1]
  have hphi_pos : 0 < pochhammerRatio n k theta := pochhammerRatio_pos hk htheta n
  have hterm_pos : 0 < ((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ)) :=
    div_pos (by positivity) hd1
  calc (pochhammerRatio n k theta * (((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ)))) ^ 2
      = (pochhammerRatio n k theta * pochhammerRatio n k theta) *
          ((((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ))) *
            (((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ)))) := by ring
    _ < (pochhammerRatio n k theta * pochhammerRatio n k theta) *
          ((((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ))) *
            (((k : ℝ) + ((n + 1 : ℕ) : ℝ)) / ((k : ℝ) + theta + ((n + 1 : ℕ) : ℝ)))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hratio_lt hterm_pos)
          (mul_pos hphi_pos hphi_pos)
    _ = pochhammerRatio n k theta *
          (pochhammerRatio n k theta * (((k : ℝ) + (n : ℝ)) / ((k : ℝ) + theta + (n : ℝ))) *
            (((k : ℝ) + ((n + 1 : ℕ) : ℝ)) / ((k : ℝ) + theta + ((n + 1 : ℕ) : ℝ)))) := by ring

/-- Lemma `\label{lem.convex.concave.varphi}` part (i), log-convexity for all `k : ℕ`,
`0 < theta`: `\phi(n + 1)^2 \le \phi(n) \phi(n + 2)`. -/
theorem pochhammerRatio_sq_le (k : ℕ) {theta : ℝ} (htheta : 0 < theta) (n : ℕ) :
    pochhammerRatio (n + 1) k theta ^ 2 ≤
      pochhammerRatio n k theta * pochhammerRatio (n + 2) k theta := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∀ m : ℕ, pochhammerRatio (m + 1) 0 theta = 0 := by
      intro m
      induction m with
      | zero => simp [pochhammerRatio_succ]
      | succ m ih => rw [pochhammerRatio_succ, ih, zero_mul]
    rw [h0 n, h0 (n + 1)]
    simp
  · exact (pochhammerRatio_sq_lt hk htheta n).le

/-- Lemma `\label{lem.convex.concave.varphi}` part (ii): `x ↦ digammaIncrement x k` is strictly
concave on `[0, \infty)` for `1 ≤ k`. -/
theorem strictConcaveOn_digammaIncrement {k : ℕ} (hk : 1 ≤ k) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ digammaIncrement x k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hxk : x + (k : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hx]
  have hyk : y + (k : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hy]
  have hne : x + (k : ℝ) ≠ y + (k : ℝ) := fun h ↦ hxy (add_right_cancel h)
  have hsc := Real.strictConcaveOn_digamma_Ioi.2 hxk hyk hne ha hb hab
  have harg : a • (x + (k : ℝ)) + b • (y + (k : ℝ)) = (a • x + b • y) + (k : ℝ) := by
    simp only [smul_eq_mul]
    calc a * (x + (k : ℝ)) + b * (y + (k : ℝ))
        = (a * x + b * y) + (a + b) * (k : ℝ) := by ring
      _ = (a * x + b * y) + (k : ℝ) := by rw [hab, one_mul]
  rw [harg] at hsc
  simp only [digammaIncrement_def, smul_eq_mul] at hsc ⊢
  calc a * (Real.digamma (x + (k : ℝ)) - Real.digamma (k : ℝ)) +
        b * (Real.digamma (y + (k : ℝ)) - Real.digamma (k : ℝ))
      = (a * Real.digamma (x + (k : ℝ)) + b * Real.digamma (y + (k : ℝ))) -
          (a + b) * Real.digamma (k : ℝ) := by ring
    _ = (a * Real.digamma (x + (k : ℝ)) + b * Real.digamma (y + (k : ℝ))) -
          Real.digamma (k : ℝ) := by rw [hab, one_mul]
    _ < Real.digamma ((a * x + b * y) + (k : ℝ)) - Real.digamma (k : ℝ) :=
        sub_lt_sub_right hsc _

/-- Lemma `\label{lem.convex.concave.varphi}` part (ii): `x ↦ digammaIncrement x k` is concave on
`[0, \infty)` for `1 ≤ k`. -/
theorem concaveOn_digammaIncrement {k : ℕ} (hk : 1 ≤ k) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ digammaIncrement x k) :=
  (strictConcaveOn_digammaIncrement hk).concaveOn

/-- Lemma `\label{lem.convex.concave.varphi}` part (ii): `x ↦ digammaIncrement x k` is strictly
increasing on `[0, \infty)` for `1 ≤ k`. -/
theorem strictMonoOn_digammaIncrement {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun x ↦ digammaIncrement x k) (Set.Ici (0 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  intro x hx y hy hxy
  have hxk : x + (k : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hx]
  have hyk : y + (k : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hy]
  exact sub_lt_sub_right (Real.strictMonoOn_digamma_Ioi hxk hyk (by linarith)) _

/-- Lemma `\label{lem.convex.concave.varphi}` part (ii): `x ↦ digammaIncrement x k` is monotone
increasing on `[0, \infty)` for `1 ≤ k`. -/
theorem monotoneOn_digammaIncrement {k : ℕ} (hk : 1 ≤ k) :
    MonotoneOn (fun x ↦ digammaIncrement x k) (Set.Ici (0 : ℝ)) :=
  (strictMonoOn_digammaIncrement hk).monotoneOn

/-- Strict positivity `0 < digammaIncrement x k` for `1 ≤ k` and `0 < x`. -/
theorem digammaIncrement_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    0 < digammaIncrement x k := by
  rw [← digammaIncrement_zero k]
  exact strictMonoOn_digammaIncrement hk (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx

/-- Nonnegativity `0 ≤ digammaIncrement x k` for `1 ≤ k` and `0 ≤ x`. -/
theorem digammaIncrement_nonneg {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ digammaIncrement x k := by
  rw [← digammaIncrement_zero k]
  exact monotoneOn_digammaIncrement hk (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

/-! ### Logarithmic Bounds for `\varphi(x, k)` -/

private lemma digamma_eq_digamma_sub_one_add {y : ℝ} (hy : 0 < y - 1) :
    Real.digamma y = Real.digamma (y - 1) + (y - 1)⁻¹ := by
  have h := Real.sum_inv_add_eq_digamma_sub hy 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, Nat.cast_one] at h
  have harg : y - 1 + 1 = y := by ring
  rw [harg] at h
  linarith

/-- Lemma `\label{lem.bounds.varphi}` (`\eqref{varphi.ineq}`), lower bound: for `2 ≤ k` and
`0 ≤ x`, `\log((x + k - 1)/(k - 1)) - 1/(2(k - 1)) < \varphi(x, k)`. -/
theorem log_sub_inv_lt_digammaIncrement {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    Real.log ((x + (k : ℝ) - 1) / ((k : ℝ) - 1)) - (2 * ((k : ℝ) - 1))⁻¹ <
      digammaIncrement x k := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hxkm1_pos : (0 : ℝ) < x + (k : ℝ) - 1 := by linarith
  have h_rec_x : Real.digamma (x + (k : ℝ)) =
      Real.digamma (x + (k : ℝ) - 1) + (x + (k : ℝ) - 1)⁻¹ :=
    digamma_eq_digamma_sub_one_add hxkm1_pos
  have h_rec_k : Real.digamma (k : ℝ) = Real.digamma ((k : ℝ) - 1) + ((k : ℝ) - 1)⁻¹ :=
    digamma_eq_digamma_sub_one_add hkm1_pos
  have h_lo := Real.log_sub_inv_lt_digamma hxkm1_pos
  have h_hi := Real.digamma_lt_log_sub_inv_two_mul hkm1_pos
  have h_half_k : ((k : ℝ) - 1)⁻¹ = 2 * (2 * ((k : ℝ) - 1))⁻¹ := by
    field_simp [hkm1_pos.ne']
  rw [Real.log_div hxkm1_pos.ne' hkm1_pos.ne', digammaIncrement_def, h_rec_x, h_rec_k]
  linarith

/-- Lemma `\label{lem.bounds.varphi}` (`\eqref{varphi.ineq}`), upper bound: for `2 ≤ k` and
`0 ≤ x`, `\varphi(x, k) < \log((x + k)/(k - 1))`. -/
theorem digammaIncrement_lt_log {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    digammaIncrement x k < Real.log ((x + (k : ℝ)) / ((k : ℝ) - 1)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hxk_pos : (0 : ℝ) < x + (k : ℝ) := by linarith
  have h_rec_k : Real.digamma (k : ℝ) = Real.digamma ((k : ℝ) - 1) + ((k : ℝ) - 1)⁻¹ :=
    digamma_eq_digamma_sub_one_add hkm1_pos
  have h_hi := Real.digamma_lt_log_sub_inv_two_mul hxk_pos
  have h_lo := Real.log_sub_inv_lt_digamma hkm1_pos
  have h_inv_pos : (0 : ℝ) < (2 * (x + (k : ℝ)))⁻¹ := by positivity
  rw [Real.log_div hxk_pos.ne' hkm1_pos.ne', digammaIncrement_def, h_rec_k]
  linarith

/-- Remark after Lemma `\label{lem.bounds.varphi}` (line 537), lower bound: for `2 ≤ k` and
`1 ≤ m`, `\log((m + k)/k) < \varphi(m, k)`. -/
theorem log_lt_digammaIncrement_nat {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    Real.log (((m : ℝ) + (k : ℝ)) / (k : ℝ)) < digammaIncrement (m : ℝ) k := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [digammaIncrement_natCast_eq_sum hk1]
  have h_step : ∀ j : ℕ,
      Real.log (((k : ℝ) + (j + 1 : ℕ)) / ((k : ℝ) + (j : ℝ))) < ((k : ℝ) + (j : ℝ))⁻¹ := by
    intro j
    have hkj_pos : (0 : ℝ) < (k : ℝ) + (j : ℝ) := by positivity
    have hkj1_pos : (0 : ℝ) < (k : ℝ) + ((j + 1 : ℕ) : ℝ) := by positivity
    have h_lt := Real.log_lt_sub_one_of_pos (div_pos hkj1_pos hkj_pos) (by
      rw [ne_eq, div_eq_one_iff_eq hkj_pos.ne']
      push_cast
      linarith)
    have h_eq : ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) / ((k : ℝ) + (j : ℝ)) - 1 =
        ((k : ℝ) + (j : ℝ))⁻¹ := by
      push_cast
      field_simp [hkj_pos.ne']
      ring
    rwa [h_eq] at h_lt
  have h_tele : ∑ j ∈ Finset.range m,
      Real.log (((k : ℝ) + (j + 1 : ℕ)) / ((k : ℝ) + (j : ℝ))) =
        Real.log (((m : ℝ) + (k : ℝ)) / (k : ℝ)) := by
    induction m with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [add_comm]
      · rw [Finset.sum_range_succ, ih hr, add_comm (r : ℝ) (k : ℝ)]
        have hkr_pos : (0 : ℝ) < (k : ℝ) + (r : ℝ) := by positivity
        have hkr1_pos : (0 : ℝ) < (k : ℝ) + ((r + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_mul (div_pos hkr_pos hk_pos).ne' (div_pos hkr1_pos hkr_pos).ne']
        congr 1
        push_cast
        field_simp [hk_pos.ne', hkr_pos.ne']
        ring
  rw [← h_tele]
  exact Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun j _ ↦ h_step j

/-- Remark after Lemma `\label{lem.bounds.varphi}` (line 537), upper bound: for `2 ≤ k` and
`1 ≤ m`, `\varphi(m, k) < \log((m + k - 1)/(k - 1))`. -/
theorem digammaIncrement_nat_lt_log {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    digammaIncrement (m : ℝ) k < Real.log (((m : ℝ) + (k : ℝ) - 1) / ((k : ℝ) - 1)) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [digammaIncrement_natCast_eq_sum hk1]
  have h_step : ∀ j : ℕ,
      ((k : ℝ) + (j : ℝ))⁻¹ < Real.log (((k : ℝ) + (j : ℝ)) / ((k : ℝ) + (j : ℝ) - 1)) := by
    intro j
    have hkj_pos : (0 : ℝ) < (k : ℝ) + (j : ℝ) := by positivity
    have hkjm1_pos : (0 : ℝ) < (k : ℝ) + (j : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h_lt := Real.log_lt_sub_one_of_pos (div_pos hkjm1_pos hkj_pos) (by
      rw [ne_eq, div_eq_one_iff_eq hkj_pos.ne']
      linarith)
    have h_neg : Real.log (((k : ℝ) + (j : ℝ) - 1) / ((k : ℝ) + (j : ℝ))) =
        -Real.log (((k : ℝ) + (j : ℝ)) / ((k : ℝ) + (j : ℝ) - 1)) := by
      rw [← Real.log_inv, inv_div]
    have h_eq : ((k : ℝ) + (j : ℝ) - 1) / ((k : ℝ) + (j : ℝ)) - 1 = -((k : ℝ) + (j : ℝ))⁻¹ := by
      field_simp [hkj_pos.ne']
      ring
    linarith
  have h_tele : ∑ j ∈ Finset.range m,
      Real.log (((k : ℝ) + (j : ℝ)) / ((k : ℝ) + (j : ℝ) - 1)) =
        Real.log (((m : ℝ) + (k : ℝ) - 1) / ((k : ℝ) - 1)) := by
    induction m with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [add_comm]
      · rw [Finset.sum_range_succ, ih hr, add_comm (r : ℝ) (k : ℝ)]
        have hkr_pos : (0 : ℝ) < (k : ℝ) + (r : ℝ) := by positivity
        have hkrm1_pos : (0 : ℝ) < (k : ℝ) + (r : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
        rw [← Real.log_mul (div_pos hkrm1_pos hkm1_pos).ne' (div_pos hkr_pos hkrm1_pos).ne']
        congr 1
        push_cast
        field_simp [hkm1_pos.ne', hkrm1_pos.ne']
        ring
  rw [← h_tele]
  exact Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun j _ ↦ h_step j

/-! ### Edmundson–Madansky and Chebyshev Inequalities -/

/-- Theorem `\label{thm.EM}` (Edmundson–Madansky inequality): for an integrable random variable `X`
supported a.s. in `[a, b]` (`a < b`) and a function `f` concave on `[a, b]` with `f ∘ X` integrable,
`\mathbb{E}[f(X)] - f(a) \ge (\mathbb{E}[X] - a)(f(b) - f(a))/(b - a)`. -/
theorem edmundson_madansky_concave {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hXm : AEStronglyMeasurable X P)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc a b) f) (hfX : Integrable (f ∘ X) P) :
    (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a)) ≤ ∫ ω, f (X ω) ∂P - f a :=
  ProbabilityTheory.edmundson_madansky_concaveOn_sub hab hX_supp hXm hf_conc hfX

/-- Integrability of `n ↦ digammaIncrement (n : ℝ) k` under `ProbabilityTheory.poissonMeasure r`
for `1 ≤ k`. -/
theorem integrable_digammaIncrement_poissonMeasure {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ digammaIncrement (n : ℝ) k) (ProbabilityTheory.poissonMeasure r) :=
  ProbabilityTheory.integrable_natCast_poissonMeasure_of_concaveOn
    (concaveOn_digammaIncrement hk) (monotoneOn_digammaIncrement hk) (digammaIncrement_zero k) r

private lemma continuousOn_digammaIncrement {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (fun x ↦ digammaIncrement x k) (Set.Ici (0 : ℝ)) := by
  have hcont0 : ContinuousOn Real.digamma (Set.Ioi (0 : ℝ)) := by
    simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact (hcont0.comp (continuous_id.add continuous_const).continuousOn fun x hx ↦ by
    rw [Set.mem_Ioi]
    change x + (k : ℝ) > 0
    linarith [Set.mem_Ici.mp hx]).sub continuousOn_const

/-- Theorem `\label{lem.upperbound.concave}` (`\eqref{exp.varphi.ineq1}`), Jensen upper bound:
for `1 ≤ k` and `0 ≤ \gamma`, `\mathbb{E}[\varphi(\xi_\gamma, k)] \le \varphi(\gamma, k)`. -/
theorem integral_digammaIncrement_poisson_le {k : ℕ} (hk : 1 ≤ k) {gamma : ℝ}
    (hgamma : 0 ≤ gamma) :
    ∫ n : ℕ, digammaIncrement (n : ℝ) k ∂ProbabilityTheory.poissonMeasure gamma.toNNReal ≤
      digammaIncrement gamma k := by
  have h_jensen := (concaveOn_digammaIncrement hk).le_map_integral
    (continuousOn_digammaIncrement hk) isClosed_Ici
    (ae_of_all _ fun n : ℕ ↦ Set.mem_Ici.mpr (Nat.cast_nonneg n))
    (by
      simpa only [Real.rpow_one] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure gamma.toNNReal zero_le_one)
    (integrable_digammaIncrement_poissonMeasure hk gamma.toNNReal)
  rw [TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal gamma hgamma] at h_jensen
  exact h_jensen

/-- Theorem `\label{lem.upperbound.concave}` (`\eqref{exp.varphi.ineq1}`), binomial-coupling lower
bound: for `1 ≤ k`, `1 ≤ m`, and `m < \gamma \le m + 1`,
`(1 - e^{-1})\varphi(\gamma - 1, k) \le \mathbb{E}[\varphi(\xi_\gamma, k)]`. -/
theorem poisson_digammaIncrement_binomial_lower {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m)
    {gamma : ℝ} (hmgamma : (m : ℝ) < gamma) (hgammam : gamma ≤ (m : ℝ) + 1) :
    (1 - Real.exp (-1)) * digammaIncrement (gamma - 1) k ≤
      ∫ n : ℕ, digammaIncrement (n : ℝ) k ∂ProbabilityTheory.poissonMeasure gamma.toNNReal :=
  ProbabilityTheory.poisson_edmundson_madansky_binomial
    (concaveOn_digammaIncrement hk) (monotoneOn_digammaIncrement hk) (digammaIncrement_zero k)
    hm hmgamma hgammam

/-- Theorem `\label{lem.upperbound.concave}` (`\eqref{exp.varphi.ineq2}`), truncated-Poisson
lower bound: for `1 ≤ k`, `0 < \gamma`, and `m \le \gamma \le m + 1`,
`(\mathbb{E}[Y_{\gamma, m}] / (\gamma + 1))\varphi(\gamma, k) \le
\mathbb{E}[\varphi(\xi_\gamma, k)]`. -/
theorem poisson_digammaIncrement_truncated_lower {k : ℕ} (hk : 1 ≤ k) {gamma : ℝ}
    (hgamma : 0 < gamma) {m : ℕ} (hmgamma : (m : ℝ) ≤ gamma) (hgammam : gamma ≤ (m : ℝ) + 1) :
    ((∫ n : ℕ, (n : ℝ) ∂(ProbabilityTheory.truncatedPoissonMeasure gamma.toNNReal m)) /
        (gamma + 1)) * digammaIncrement gamma k ≤
      ∫ n : ℕ, digammaIncrement (n : ℝ) k ∂ProbabilityTheory.poissonMeasure gamma.toNNReal :=
  ProbabilityTheory.poisson_edmundson_madansky_truncated
    (concaveOn_digammaIncrement hk) (monotoneOn_digammaIncrement hk) (digammaIncrement_zero k)
    hgamma hmgamma hgammam

/-- Assertion `\label{lem.expectation}` part (i) (Chebyshev's covariance inequality): for a
monotone function `f` and an antitone function `g` on `J` supporting `X` a.s.,
`\mathbb{E}[f(X)g(X)] \le \mathbb{E}[f(X)]\mathbb{E}[g(X)]`. -/
theorem chebyshev_covariance_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {J : Set ℝ} (hX : ∀ᵐ ω ∂P, X ω ∈ J)
    {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg : AntitoneOn g J)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P) :
    ∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω, f (X ω) ∂P) * (∫ ω, g (X ω) ∂P) :=
  ProbabilityTheory.integral_mul_le_mul_integral_of_monotoneOn_antitoneOn
    hX hf hg hfX hgX hfgX

/-- Assertion `\label{lem.expectation}` part (ii): when `X \preceq_{\mathrm{st}} Y`, `f` is
monotone, `g` is antitone with `0 \le \mathbb{E}[g(X)]`,
`\mathbb{E}[f(X)g(X)] \le \mathbb{E}[f(Y)]\mathbb{E}[g(X)]`. -/
theorem chebyshev_stochasticOrder_left {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hXm : AEMeasurable X P) (hYm : AEMeasurable Y Q)
    (hst : ProbabilityTheory.IsStochasticallyDominated (P.map X) (Q.map Y))
    {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hYJ : ∀ᵐ ω' ∂Q, Y ω' ∈ J)
    {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg : AntitoneOn g J)
    (hg_nonneg : 0 ≤ ∫ ω, g (X ω) ∂P)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P) (hfY : Integrable (f ∘ Y) Q) :
    ∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω', f (Y ω') ∂Q) * (∫ ω, g (X ω) ∂P) :=
  ProbabilityTheory.integral_mul_le_mul_integral_of_isStochasticallyDominated
    hXm hYm hst hXJ hYJ hf hg hfX hgX hfgX hfY hg_nonneg

/-- Repaired product bound for Assertion `\label{lem.expectation}` part (iii): when
`X \preceq_{\mathrm{st}} Y`, `f` is monotone on `J`, and `0 \le \mathbb{E}[g(Y)]`,
`\mathbb{E}[f(X)]\mathbb{E}[g(Y)] \le \mathbb{E}[f(Y)]\mathbb{E}[g(Y)]`. -/
theorem chebyshev_stochasticOrder_product_bound {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hXm : AEMeasurable X P)
    (hYm : AEMeasurable Y Q)
    (hst : ProbabilityTheory.IsStochasticallyDominated (P.map X) (Q.map Y))
    {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hYJ : ∀ᵐ ω' ∂Q, Y ω' ∈ J)
    {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg_nonneg : 0 ≤ ∫ ω', g (Y ω') ∂Q)
    (hfX : Integrable (f ∘ X) P) (hfY : Integrable (f ∘ Y) Q) :
    (∫ ω, f (X ω) ∂P) * (∫ ω', g (Y ω') ∂Q) ≤ (∫ ω', f (Y ω') ∂Q) * (∫ ω', g (Y ω') ∂Q) :=
  mul_le_mul_of_nonneg_right
    (ProbabilityTheory.integral_le_of_monotoneOn_of_isStochasticallyDominated
      hXm hYm hst hXJ hYJ hf hfX hfY) hg_nonneg

/-- Counterexample showing that Assertion `\label{lem.expectation}` part (ii) requires
nonnegativity of `\mathbb{E}[g(X)]`: for `X = 0`, `Y = 1`, `f(x) = x`, and `g(x) = -1`,
`\mathbb{E}[f(Y)]\mathbb{E}[g(X)] = -1 < 0 = \mathbb{E}[f(X)g(X)]`. -/
theorem erratum_chebyshev_stochasticOrder_counterexample :
    ∃ (P Q : Measure ℝ) (J : Set ℝ) (f g : ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ProbabilityTheory.IsStochasticallyDominated P Q ∧
      (∀ᵐ x ∂P, x ∈ J) ∧ (∀ᵐ y ∂Q, y ∈ J) ∧ MonotoneOn f J ∧ AntitoneOn g J ∧
      Integrable f P ∧ Integrable g P ∧ Integrable (fun x ↦ f x * g x) P ∧ Integrable f Q ∧
      (∫ y, f y ∂Q) * (∫ x, g x ∂P) < ∫ x, f x * g x ∂P :=
  ProbabilityTheory.exists_isStochasticallyDominated_integral_mul_gt_of_neg

/-- Counterexample showing that Assertion `\label{lem.expectation}` part (iii)
(`\mathbb{E}[f(Y)g(Y)] \ge \mathbb{E}[f(X)]\mathbb{E}[g(Y)]` for `f` nondecreasing, `g`
nonincreasing, and `X \preceq_{\mathrm{st}} Y`) does not hold in general even when `X = Y`:
for `X = Y \sim \mathrm{Bern}(1/2)`, `f(x) = x`, and `g(x) = 1 - x`,
`\mathbb{E}[f(Y)g(Y)] = 0 < 1/4 = \mathbb{E}[f(X)]\mathbb{E}[g(Y)]`. -/
theorem erratum_chebyshev_stochasticOrder_part_iii_counterexample :
    ∃ (P : Measure ℝ) (J : Set ℝ) (f g : ℝ → ℝ),
      IsProbabilityMeasure P ∧ ProbabilityTheory.IsStochasticallyDominated P P ∧
      (∀ᵐ x ∂P, x ∈ J) ∧ MonotoneOn f J ∧ AntitoneOn g J ∧
      0 ≤ ∫ x, g x ∂P ∧ Integrable f P ∧ Integrable g P ∧
      Integrable (fun x ↦ f x * g x) P ∧
      ∫ x, f x * g x ∂P < (∫ x, f x ∂P) * (∫ x, g x ∂P) := by
  have hP : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← two_mul]
    exact ENNReal.mul_div_cancel' (by norm_num) (by norm_num)
  have hint_all : ∀ h : ℝ → ℝ, Integrable h
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) := fun h ↦
    integrable_add_measure.mpr
      ⟨(integrable_dirac (by simp)).smul_measure (by norm_num),
       (integrable_dirac (by simp)).smul_measure (by norm_num)⟩
  have h_int_formula : ∀ h : ℝ → ℝ,
      ∫ x, h x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) =
        (1 / 2 : ℝ) * h 0 + (1 / 2 : ℝ) * h 1 := by
    intro h
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  refine ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1,
    Set.Icc 0 1, fun x ↦ x, fun x ↦ 1 - x, hP,
    (ProbabilityTheory.isStochasticallyDominated_iff_cdf_le _ _).mpr fun _ ↦ le_rfl, ?_,
    fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ sub_le_sub_left h 1, ?_,
    hint_all _, hint_all _, hint_all _, ?_⟩
  · rw [ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · rw [ae_iff, smul_apply, smul_eq_mul]
      change (1 / 2 : ℝ≥0∞) * (Measure.dirac (0 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0
      rw [Measure.dirac_apply' (0 : ℝ) measurableSet_Icc.compl,
        Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ), mul_zero]
    · rw [ae_iff, smul_apply, smul_eq_mul]
      change (1 / 2 : ℝ≥0∞) * (Measure.dirac (1 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0
      rw [Measure.dirac_apply' (1 : ℝ) measurableSet_Icc.compl,
        Set.indicator_of_notMem (by simp : (1 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ), mul_zero]
  · rw [h_int_formula]
    norm_num
  · rw [h_int_formula, h_int_formula, h_int_formula]
    norm_num

/-! ### Poisson Expectation Identity, Bounds, and Asymptotics -/

private lemma integral_poissonMeasure_eq_tsum {r : ℝ≥0} {f : ℕ → ℝ}
    (hf : Integrable f (ProbabilityTheory.poissonMeasure r)) :
    ∫ n : ℕ, f n ∂ProbabilityTheory.poissonMeasure r =
      ∑' n : ℕ, (ProbabilityTheory.poissonMeasure r).real {n} * f n := by
  have h2 : Integrable f
      (Measure.sum fun n : ℕ ↦ (ProbabilityTheory.poissonMeasure r) {n} • Measure.dirac n) := by
    rwa [Measure.sum_smul_dirac]
  conv_lhs => rw [← Measure.sum_smul_dirac (ProbabilityTheory.poissonMeasure r)]
  rw [integral_sum_measure h2]
  refine tsum_congr fun n ↦ ?_
  rw [integral_smul_measure, integral_dirac, measureReal_def, smul_eq_mul]

private lemma integrable_pochhammerRatio_poissonMeasure (k : ℕ) {theta : ℝ} (htheta : 0 < theta)
    (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ pochhammerRatio n k theta) (ProbabilityTheory.poissonMeasure r) := by
  refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun n ↦ ?_)
  rw [Real.norm_of_nonneg (pochhammerRatio_nonneg k htheta n)]
  exact pochhammerRatio_le_one k htheta n

private lemma integrable_pochhammerRatio_mul_digammaIncrement_poissonMeasure {k : ℕ}
    (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ pochhammerRatio n k theta * digammaIncrement (n : ℝ) k)
      (ProbabilityTheory.poissonMeasure r) := by
  refine (integrable_digammaIncrement_poissonMeasure hk r).mono'
    Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
  have hphi_nn := pochhammerRatio_nonneg k htheta n
  have hpsi_nn := digammaIncrement_nonneg hk (Nat.cast_nonneg n)
  rw [Real.norm_of_nonneg (mul_nonneg hphi_nn hpsi_nn)]
  exact mul_le_of_le_one_left hpsi_nn (pochhammerRatio_le_one k htheta n)

private lemma kummerRootEquation_lhs_eq_integral_poisson {k : ℕ} (hk : 1 ≤ k) {theta x : ℝ}
    (htheta : 0 < theta) (hx : 0 ≤ x) :
    theta * deriv (fun u : ℝ ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) -
        Real.kummerM (k : ℝ) (theta + (k : ℝ)) x =
      Real.exp x * ∫ n : ℕ,
        pochhammerRatio n k theta * (theta * digammaIncrement (n : ℝ) k - 1)
          ∂ProbabilityTheory.poissonMeasure x.toNNReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc_pos : 0 < theta + (k : ℝ) := by linarith
  have h_deriv :
      deriv (fun u : ℝ ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) =
        ∑' n : ℕ, pochhammerRatio n k theta * digammaIncrement (n : ℝ) k *
          (x ^ n / (n ! : ℝ)) := by
    rw [Real.deriv_kummerM_fst_eq_tsum_digamma hk_pos hc_pos x]
    refine tsum_congr fun n ↦ ?_
    have hkc : theta + (k : ℝ) = (k : ℝ) + theta := add_comm _ _
    simp only [pochhammerRatio_def, digammaIncrement_def, hkc, add_comm (n : ℝ) (k : ℝ)]
    ring
  have h_val :
      Real.kummerM (k : ℝ) (theta + (k : ℝ)) x =
        ∑' n : ℕ, pochhammerRatio n k theta * (x ^ n / (n ! : ℝ)) := by
    rw [kummerM_eq_tsum_pochhammer (k : ℝ) hc_pos x]
    refine tsum_congr fun n ↦ ?_
    have hkc : theta + (k : ℝ) = (k : ℝ) + theta := add_comm _ _
    simp only [pochhammerRatio_def, hkc]
  have hint_prod :=
    integrable_pochhammerRatio_mul_digammaIncrement_poissonMeasure hk htheta x.toNNReal
  have hint_phi := integrable_pochhammerRatio_poissonMeasure k htheta x.toNNReal
  have h_int_sub :
      ∫ n : ℕ, pochhammerRatio n k theta * (theta * digammaIncrement (n : ℝ) k - 1)
        ∂ProbabilityTheory.poissonMeasure x.toNNReal =
      theta * (∫ n : ℕ, pochhammerRatio n k theta * digammaIncrement (n : ℝ) k
          ∂ProbabilityTheory.poissonMeasure x.toNNReal) -
        (∫ n : ℕ, pochhammerRatio n k theta ∂ProbabilityTheory.poissonMeasure x.toNNReal) := by
    have hfun :
        (fun n : ℕ ↦ pochhammerRatio n k theta * (theta * digammaIncrement (n : ℝ) k - 1)) =
          fun n : ℕ ↦ theta * (pochhammerRatio n k theta * digammaIncrement (n : ℝ) k) -
            pochhammerRatio n k theta := by
      ext n; ring
    rw [hfun, integral_sub (hint_prod.const_mul theta) hint_phi, integral_const_mul]
  have h_sum1 :
      ∫ n : ℕ, pochhammerRatio n k theta * digammaIncrement (n : ℝ) k
        ∂ProbabilityTheory.poissonMeasure x.toNNReal =
      Real.exp (-x) * deriv (fun u : ℝ ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) := by
    rw [integral_poissonMeasure_eq_tsum hint_prod, h_deriv, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal x hx]
    ring
  have h_sum0 :
      ∫ n : ℕ, pochhammerRatio n k theta ∂ProbabilityTheory.poissonMeasure x.toNNReal =
        Real.exp (-x) * Real.kummerM (k : ℝ) (theta + (k : ℝ)) x := by
    rw [integral_poissonMeasure_eq_tsum hint_phi, h_val, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal x hx]
    ring
  rw [h_int_sub, h_sum1, h_sum0]
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc theta * deriv (fun u : ℝ ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) -
        Real.kummerM (k : ℝ) (theta + (k : ℝ)) x
      = (Real.exp x * Real.exp (-x)) *
          (theta * deriv (fun u : ℝ ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) -
            Real.kummerM (k : ℝ) (theta + (k : ℝ)) x) := by rw [hexp, one_mul]
    _ = Real.exp x * (theta * (Real.exp (-x) *
          deriv (fun u : ℝ ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ)) -
          Real.exp (-x) * Real.kummerM (k : ℝ) (theta + (k : ℝ)) x) := by ring

/-- Representation `\eqref{h.eqn2}` of the critical-root equation as a Poisson expectation: for
`1 ≤ k`, `0 < theta`, and `0 ≤ x`,
`kummerRootEquation k theta x ↔
e^x \mathbb{E}[\phi(\xi_x, k, \theta)(\theta \varphi(\xi_x, k) - 1)] = 0`. -/
theorem kummerRootEquation_eq_integral_poisson {k : ℕ} (hk : 1 ≤ k) {theta x : ℝ}
    (htheta : 0 < theta) (hx : 0 ≤ x) :
    kummerRootEquation k theta x ↔
      Real.exp x * (∫ n : ℕ,
        pochhammerRatio n k theta * (theta * digammaIncrement (n : ℝ) k - 1)
          ∂ProbabilityTheory.poissonMeasure x.toNNReal) = 0 := by
  rw [kummerRootEquation_def, kummerRootEquation_lhs_eq_integral_poisson hk htheta hx]

/-- Equation `\eqref{h.eqn2}` evaluated at the critical root `\gamma_k`:
`(1 / \theta) \mathbb{E}[\phi(\xi_{\gamma_k}, k, \theta)] =
\mathbb{E}[\phi(\xi_{\gamma_k}, k, \theta)\varphi(\xi_{\gamma_k}, k)]`. -/
theorem integral_pochhammerRatio_mul_digammaIncrement_at_root {k : ℕ} (hk : 1 ≤ k)
    {theta : ℝ} (htheta : 0 < theta) :
    (1 / theta) *
        ∫ n : ℕ, pochhammerRatio n k theta
          ∂ProbabilityTheory.poissonMeasure (kummerCriticalRoot k theta).toNNReal =
      ∫ n : ℕ, pochhammerRatio n k theta * digammaIncrement (n : ℝ) k
        ∂ProbabilityTheory.poissonMeasure (kummerCriticalRoot k theta).toNNReal := by
  have hgamma_pos := kummerCriticalRoot_pos hk htheta
  have heq := kummerCriticalRoot_spec hk htheta
  rw [kummerRootEquation_eq_integral_poisson hk htheta hgamma_pos.le,
    mul_eq_zero] at heq
  rcases heq with hexp | hint
  · exact absurd hexp (Real.exp_pos _).ne'
  · have hint_prod := integrable_pochhammerRatio_mul_digammaIncrement_poissonMeasure
      hk htheta (kummerCriticalRoot k theta).toNNReal
    have hint_phi := integrable_pochhammerRatio_poissonMeasure
      k htheta (kummerCriticalRoot k theta).toNNReal
    have hfun :
        (fun n : ℕ ↦ pochhammerRatio n k theta * (theta * digammaIncrement (n : ℝ) k - 1)) =
          fun n : ℕ ↦ theta * (pochhammerRatio n k theta * digammaIncrement (n : ℝ) k) -
            pochhammerRatio n k theta := by
      ext n; ring
    rw [hfun, integral_sub (hint_prod.const_mul theta) hint_phi, integral_const_mul,
      sub_eq_zero] at hint
    have h1 := congrArg (fun v ↦ theta⁻¹ * v) hint
    rw [← mul_assoc, inv_mul_cancel₀ htheta.ne', one_mul, ← one_div] at h1
    exact h1.symm

/-- Key expectation lower bound in the proof of Main Theorem `\label{thm.bounds.roots}` (line 666):
for `1 ≤ k` and `0 < theta`, `1 / \theta \le \mathbb{E}[\varphi(\xi_{\gamma_k}, k)]` (derived
directly from Chebyshev's covariance inequality `\label{lem.expectation}` part (i)). -/
theorem inv_le_integral_digammaIncrement_poisson {k : ℕ} (hk : 1 ≤ k) {theta : ℝ}
    (htheta : 0 < theta) :
    1 / theta ≤
      ∫ n : ℕ, digammaIncrement (n : ℝ) k
        ∂ProbabilityTheory.poissonMeasure (kummerCriticalRoot k theta).toNNReal := by
  let g : ℝ := kummerCriticalRoot k theta
  have hg_pos : 0 < g := kummerCriticalRoot_pos hk htheta
  have hphi_int_pos :
      0 < ∫ n : ℕ, pochhammerRatio n k theta ∂ProbabilityTheory.poissonMeasure g.toNNReal := by
    rw [integral_poissonMeasure_eq_tsum
      (integrable_pochhammerRatio_poissonMeasure k htheta g.toNNReal)]
    have h0 :
        0 < (ProbabilityTheory.poissonMeasure g.toNNReal).real {0} * pochhammerRatio 0 k theta := by
      rw [pochhammerRatio_zero, mul_one, ProbabilityTheory.poissonMeasure_real_singleton]
      positivity
    have h_int := integrable_pochhammerRatio_poissonMeasure k htheta g.toNNReal
    rw [← Measure.sum_smul_dirac (ProbabilityTheory.poissonMeasure g.toNNReal)] at h_int
    have h_summ := (integrable_sum_measure_iff.mp h_int).2
    have h_summ' : Summable (fun n : ℕ ↦
        (ProbabilityTheory.poissonMeasure g.toNNReal).real {n} * pochhammerRatio n k theta) := by
      refine h_summ.congr fun n ↦ ?_
      simp only [integral_smul_measure, integral_dirac, measureReal_def, smul_eq_mul,
        Real.norm_of_nonneg (pochhammerRatio_nonneg k htheta n)]
    exact lt_of_lt_of_le h0 (h_summ'.le_tsum 0 fun n _ ↦
      mul_nonneg measureReal_nonneg (pochhammerRatio_nonneg k htheta n))
  let phiReal : ℝ → ℝ := fun x ↦ pochhammerRatio ⌊x⌋₊ k theta
  have hphi_anti : AntitoneOn phiReal (Set.Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    exact antitone_pochhammerRatio k htheta (Nat.floor_mono hxy)
  have hphi_eq : ∀ n : ℕ, phiReal (n : ℝ) = pochhammerRatio n k theta := fun n ↦ by
    simp [phiReal]
  have hfg_int :
      Integrable (fun n : ℕ ↦ digammaIncrement (n : ℝ) k * phiReal (n : ℝ))
        (ProbabilityTheory.poissonMeasure g.toNNReal) := by
    refine (integrable_pochhammerRatio_mul_digammaIncrement_poissonMeasure
      hk htheta g.toNNReal).congr (ae_of_all _ fun n ↦ ?_)
    dsimp only
    rw [hphi_eq n, mul_comm]
  have hcheb := chebyshev_covariance_antitone
    (ae_of_all _ fun n : ℕ ↦ Set.mem_Ici.mpr (Nat.cast_nonneg n))
    (monotoneOn_digammaIncrement hk) hphi_anti
    (integrable_digammaIncrement_poissonMeasure hk g.toNNReal)
    ((integrable_pochhammerRatio_poissonMeasure k htheta g.toNNReal).congr
      (ae_of_all _ fun n ↦ (hphi_eq n).symm))
    hfg_int
  have h_lhs :
      ∫ n : ℕ, digammaIncrement (n : ℝ) k * phiReal (n : ℝ)
        ∂ProbabilityTheory.poissonMeasure g.toNNReal =
      ∫ n : ℕ, pochhammerRatio n k theta * digammaIncrement (n : ℝ) k
        ∂ProbabilityTheory.poissonMeasure g.toNNReal := by
    refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
    simp only [hphi_eq n, mul_comm]
  have h_rhs :
      ∫ n : ℕ, phiReal (n : ℝ) ∂ProbabilityTheory.poissonMeasure g.toNNReal =
        ∫ n : ℕ, pochhammerRatio n k theta ∂ProbabilityTheory.poissonMeasure g.toNNReal := by
    refine integral_congr_ae (ae_of_all _ fun n ↦ hphi_eq n)
  rw [h_lhs, h_rhs, ← integral_pochhammerRatio_mul_digammaIncrement_at_root hk htheta] at hcheb
  exact le_of_mul_le_mul_right hcheb hphi_int_pos

/-- Main Theorem `\label{thm.bounds.roots}`, sharp lower bound: for `2 ≤ k` and `0 < theta`,
`(e^{1/\theta} - 1)(k - 1) - 1 < \gamma_k`. -/
theorem kummerCriticalRoot_lower_bound {k : ℕ} (hk : 2 ≤ k) {theta : ℝ} (htheta : 0 < theta) :
    (Real.exp (1 / theta) - 1) * ((k : ℝ) - 1) - 1 < kummerCriticalRoot k theta := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hgamma_pos := kummerCriticalRoot_pos hk1 htheta
  have h_lo := inv_le_integral_digammaIncrement_poisson hk1 htheta
  have h_jen := integral_digammaIncrement_poisson_le hk1 hgamma_pos.le
  have h_log := digammaIncrement_lt_log hk hgamma_pos.le
  have h_lt : 1 / theta < Real.log ((kummerCriticalRoot k theta + (k : ℝ)) / ((k : ℝ) - 1)) := by
    linarith
  have h_exp := Real.exp_lt_exp.mpr h_lt
  rw [Real.exp_log (div_pos (by linarith) hkm1_pos), lt_div_iff₀ hkm1_pos] at h_exp
  linarith

private lemma pochhammerRatio_eq_prod (n k : ℕ) (theta : ℝ) :
    pochhammerRatio n k theta =
      ∏ j ∈ Finset.range n, (((k : ℝ) + (j : ℝ)) / ((k : ℝ) + theta + (j : ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammerRatio_succ, Finset.prod_range_succ, ih]

/-- Counterexample showing that the lower bound
`(e^{1/\theta + 1/(2(k-1))} - 1)(k - 1) \le \gamma_k` stated in `\eqref{poisson.root.bounds}`
(`CZ_20240918v1.tex` line 447) does not hold for all `k \ge 2` and `\theta > 0`: at
`(k, \theta) = (2, 1/2)`, `\gamma_2 < 11 < e^{5/2} - 1`. -/
theorem erratum_poisson_root_lower_bound_counterexample :
    ∃ (k : ℕ) (theta : ℝ), 2 ≤ k ∧ 0 < theta ∧
      kummerCriticalRoot k theta <
        (Real.exp (1 / theta + 1 / (2 * ((k : ℝ) - 1))) - 1) * ((k : ℝ) - 1) := by
  refine ⟨2, 1 / 2, le_rfl, by norm_num, ?_⟩
  have h2_cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  have h_lt_11 : kummerCriticalRoot 2 (1 / 2) < 11 := by
    let term : ℕ → ℝ := fun n ↦
      pochhammerRatio n 2 (1 / 2) * ((1 / 2 : ℝ) * digammaIncrement (n : ℝ) 2 - 1) *
        ((11 : ℝ) ^ n / (n ! : ℝ))
    have h_term_eq : ∀ n : ℕ,
        pochhammerRatio n 2 (1 / 2) * ((1 / 2 : ℝ) * digammaIncrement (n : ℝ) 2 - 1) *
          ((11 : ℝ) ^ n / (n ! : ℝ)) =
        (ProbabilityTheory.poissonMeasure (11 : ℝ).toNNReal).real {n} * Real.exp 11 *
          (pochhammerRatio n 2 (1 / 2) * ((1 / 2 : ℝ) * digammaIncrement (n : ℝ) 2 - 1)) := by
      intro n
      rw [ProbabilityTheory.poissonMeasure_real_singleton,
        Real.coe_toNNReal 11 (by norm_num)]
      have hexp : Real.exp (-11) * Real.exp 11 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc pochhammerRatio n 2 (1 / 2) * ((1 / 2 : ℝ) * digammaIncrement (n : ℝ) 2 - 1) *
            ((11 : ℝ) ^ n / (n ! : ℝ))
          = (Real.exp (-11) * Real.exp 11) *
              (pochhammerRatio n 2 (1 / 2) * ((1 / 2 : ℝ) * digammaIncrement (n : ℝ) 2 - 1) *
                ((11 : ℝ) ^ n / (n ! : ℝ))) := by rw [hexp, one_mul]
        _ = _ := by ring
    have h_summ : Summable term := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 12 * ((22 : ℝ) ^ n / (n ! : ℝ)))
        ((Real.summable_pow_div_factorial 22).mul_left 12) fun n ↦ ?_
      dsimp [term]
      rw [abs_mul, abs_mul,
        abs_of_nonneg (pochhammerRatio_nonneg 2 (by norm_num : (0 : ℝ) < 1 / 2) n),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (11 : ℝ) ^ n / (n ! : ℝ))]
      have hphi_le1 := pochhammerRatio_le_one 2 (by norm_num : (0 : ℝ) < 1 / 2) n
      have hpsi_nn := digammaIncrement_nonneg (by omega : 1 ≤ 2) (Nat.cast_nonneg n)
      have hpsi_le : digammaIncrement (n : ℝ) 2 ≤ (n : ℝ) := by
        rw [digammaIncrement_natCast_eq_sum (by omega : 1 ≤ 2)]
        calc ∑ j ∈ Finset.range n, ((2 : ℝ) + (j : ℝ))⁻¹
            ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have h1j : (1 : ℝ) ≤ (2 : ℝ) + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
              exact inv_le_one_of_one_le₀ h1j
          _ = (n : ℝ) := by simp
      have habs_mid : |(1 / 2 : ℝ) * digammaIncrement (n : ℝ) 2 - 1| ≤ (n : ℝ) + 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hn1_le : (n : ℝ) + 1 ≤ 12 * (2 : ℝ) ^ n := by
        have h2n : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
        push_cast at h2n
        rw [pow_succ] at h2n
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
      have hpow_eq : (22 : ℝ) ^ n = (2 : ℝ) ^ n * (11 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      calc pochhammerRatio n 2 (1 / 2) * |(1 / 2 : ℝ) * digammaIncrement (n : ℝ) 2 - 1| *
            ((11 : ℝ) ^ n / (n ! : ℝ))
          ≤ 1 * ((n : ℝ) + 1) * ((11 : ℝ) ^ n / (n ! : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul hphi_le1 habs_mid (abs_nonneg _)
              zero_le_one) (by positivity)
        _ ≤ 1 * (12 * (2 : ℝ) ^ n) * ((11 : ℝ) ^ n / (n ! : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
        _ = 12 * ((22 : ℝ) ^ n / (n ! : ℝ)) := by
            rw [hpow_eq]; ring
    have h_phi_11 : (2 : ℝ) < digammaIncrement (11 : ℝ) 2 := by
      have h11_cast : ((11 : ℕ) : ℝ) = (11 : ℝ) := by norm_num
      rw [← h11_cast, digammaIncrement_natCast_eq_sum (by omega : 1 ≤ 2)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    have h_term_pos : ∀ n : ℕ, 11 ≤ n → 0 < term n := by
      intro n hn
      have hpsi_ge : (2 : ℝ) < digammaIncrement (n : ℝ) 2 :=
        h_phi_11.trans_le ((monotoneOn_digammaIncrement (by omega : 1 ≤ 2))
          (by norm_num : (0 : ℝ) ≤ 11) (Nat.cast_nonneg n) (by exact_mod_cast hn))
      have hphi_pos : 0 < pochhammerRatio n 2 (1 / 2) := by
        rw [pochhammerRatio_eq_prod]
        exact Finset.prod_pos fun j _ ↦ by positivity
      dsimp [term]
      have h1 : 0 < (1 / 2 : ℝ) * digammaIncrement (n : ℝ) 2 - 1 := by linarith
      positivity
    have h_part_pos : 0 < ∑ n ∈ Finset.range 25, term n := by
      have h_eval : ∀ n : ℕ,
          pochhammerRatio n 2 (1 / 2) =
            (∏ j ∈ Finset.range n, (((2 : ℝ) + (j : ℝ)) / ((2 : ℝ) + (1 / 2 : ℝ) + (j : ℝ)))) :=
        fun n ↦ pochhammerRatio_eq_prod n 2 (1 / 2)
      have h_eval2 : ∀ n : ℕ,
          digammaIncrement (n : ℝ) 2 = ∑ j ∈ Finset.range n, ((2 : ℝ) + (j : ℝ))⁻¹ :=
        fun n ↦ digammaIncrement_natCast_eq_sum (by omega : 1 ≤ 2) n
      simp only [term, h_eval, h_eval2, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, Finset.prod_range_succ, Finset.prod_empty, Nat.factorial]
      norm_num
    have h_tsum_pos : 0 < ∑' n : ℕ, term n :=
      h_part_pos.trans_le (h_summ.sum_le_tsum (Finset.range 25)
        fun n hn ↦ (h_term_pos n (by simp only [Finset.mem_range, not_lt] at hn; omega)).le)
    have h_lhs_eq :
        (1 / 2 : ℝ) * deriv (fun u : ℝ ↦ Real.kummerM u ((1 / 2 : ℝ) + (2 : ℝ)) 11) (2 : ℝ) -
          Real.kummerM (2 : ℝ) ((1 / 2 : ℝ) + (2 : ℝ)) 11 =
        ∑' n : ℕ, term n := by
      have h_eq_k := kummerRootEquation_lhs_eq_integral_poisson (k := 2) (theta := 1 / 2) (x := 11)
        (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 11)
      rw [h2_cast] at h_eq_k
      rw [h_eq_k, integral_poissonMeasure_eq_tsum]
      · rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        dsimp [term]
        rw [h_term_eq n]
        ring
      · have hint_prod :=
          integrable_pochhammerRatio_mul_digammaIncrement_poissonMeasure
            (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) (11 : ℝ).toNNReal
        have hint_phi :=
          integrable_pochhammerRatio_poissonMeasure 2 (by norm_num : (0 : ℝ) < 1 / 2)
            (11 : ℝ).toNNReal
        exact ((hint_prod.const_mul (1 / 2 : ℝ)).sub hint_phi).congr
          (ae_of_all _ fun n ↦ by dsimp; ring)
    have h_ratio_gt : 1 / (1 / 2 : ℝ) < kummerLogDerivRatio 2 (1 / 2) 11 := by
      have hMx_pos : 0 < Real.kummerM (2 : ℝ) ((1 / 2 : ℝ) + (2 : ℝ)) 11 :=
        Real.kummerM_pos_of_nonneg (by norm_num) (by norm_num) (by norm_num)
      rw [kummerLogDerivRatio_def, h2_cast, lt_div_iff₀ hMx_pos]
      linarith
    by_contra h_ge
    push Not at h_ge
    have h_mono := (strictMonoOn_kummerLogDerivRatio (by omega : 1 ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2)).monotoneOn
      (by norm_num : (0 : ℝ) ≤ 11)
      (kummerCriticalRoot_pos (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)).le h_ge
    rw [kummerLogDerivRatio_kummerCriticalRoot (by omega : 1 ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2)] at h_mono
    linarith
  have h_rhs_gt : 11 <
      (Real.exp (1 / (1 / 2 : ℝ) + 1 / (2 * ((2 : ℝ) - 1))) - 1) * ((2 : ℝ) - 1) := by
    have h_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h_sum
    norm_num at h_sum
    have h_arg : 1 / (1 / 2 : ℝ) + 1 / (2 * ((2 : ℝ) - 1)) = 5 / 2 := by norm_num
    rw [h_arg]
    linarith
  exact h_lt_11.trans h_rhs_gt

private lemma prod_pochhammer_swap (N M : ℕ) {k : ℝ} (hk : 0 < k) :
    (∏ j ∈ Finset.range N, ((k + (j : ℝ)) / (k + (M : ℝ) + (j : ℝ)))) =
      ∏ i ∈ Finset.range M, ((k + (i : ℝ)) / (k + (N : ℝ) + (i : ℝ))) := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.prod_range_zero]
    exact Finset.prod_eq_one fun j _ ↦ div_self (by positivity)
  | succ M ih =>
    have htele :
        (∏ j ∈ Finset.range N, ((k + (M : ℝ) + (j : ℝ)) / (k + ((M + 1 : ℕ) : ℝ) + (j : ℝ)))) =
          (k + (M : ℝ)) / (k + (N : ℝ) + (M : ℝ)) := by
      clear ih
      induction N with
      | zero =>
        simp only [Finset.prod_range_zero, Nat.cast_zero, add_zero]
        rw [div_self (by positivity)]
      | succ r ihr =>
        rw [Finset.prod_range_succ, ihr]
        have h1 : k + (M : ℝ) + (r : ℝ) = k + (r : ℝ) + (M : ℝ) := by ring
        have h2 : k + ((M + 1 : ℕ) : ℝ) + (r : ℝ) = k + ((r + 1 : ℕ) : ℝ) + (M : ℝ) := by
          push_cast; ring
        have hden1 : k + (r : ℝ) + (M : ℝ) ≠ 0 := by positivity
        have hden2 : k + ((r + 1 : ℕ) : ℝ) + (M : ℝ) ≠ 0 := by positivity
        rw [h1, h2]
        field_simp [hden1, hden2]
    rw [Finset.prod_range_succ, ← ih, ← htele, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hden : k + (M : ℝ) + (j : ℝ) ≠ 0 := by positivity
    field_simp [hden]

private lemma pochhammerRatio_ge_pow_of_le {k N M n : ℕ} (hk : 1 ≤ k) {theta : ℝ}
    (htheta : 0 < theta) (hthetaM : theta ≤ (M : ℝ)) (hnN : n ≤ N) :
    ((k : ℝ) / ((k : ℝ) + (N : ℝ) + (M : ℝ))) ^ M ≤ pochhammerRatio n k theta := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : pochhammerRatio N k theta ≤ pochhammerRatio n k theta :=
    antitone_pochhammerRatio k htheta hnN
  have h2 : pochhammerRatio N k (M : ℝ) ≤ pochhammerRatio N k theta := by
    rw [pochhammerRatio_eq_prod, pochhammerRatio_eq_prod]
    clear h1 hnN
    induction N with
    | zero => simp
    | succ r ihr =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ihr
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
        (by positivity) (Finset.prod_nonneg fun j _ ↦ by positivity)
  have h3 : ((k : ℝ) / ((k : ℝ) + (N : ℝ) + (M : ℝ))) ^ M ≤ pochhammerRatio N k (M : ℝ) := by
    rw [pochhammerRatio_eq_prod, prod_pochhammer_swap N M hk_pos]
    set c : ℝ := (k : ℝ) / ((k : ℝ) + (N : ℝ) + (M : ℝ))
    have hc_nn : 0 ≤ c := by dsimp [c]; positivity
    have h_gen : ∀ R : ℕ, R ≤ M →
        c ^ R ≤ ∏ i ∈ Finset.range R, (((k : ℝ) + (i : ℝ)) / ((k : ℝ) + (N : ℝ) + (i : ℝ))) := by
      intro R hRM
      induction R with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ, Finset.prod_range_succ]
        refine mul_le_mul (ihr (Nat.le_of_succ_le hRM)) ?_ hc_nn
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
        have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hRM).le
        dsimp [c]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) r]
    exact h_gen M le_rfl
  exact h3.trans (h2.trans h1)

/-- Main Theorem `\label{thm.bounds.roots}`, asymptotic limit: for every `0 < theta`,
`\lim_{k \to \infty} \gamma_k / k = e^{1/\theta} - 1`. -/
theorem tendsto_kummerCriticalRoot_div_natCast {theta : ℝ} (htheta : 0 < theta) :
    Tendsto (fun k : ℕ ↦ kummerCriticalRoot k theta / (k : ℝ)) atTop
      (𝓝 (Real.exp (1 / theta) - 1)) := by
  let L : ℝ := Real.exp (1 / theta) - 1
  have hL_pos : 0 < L := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have h1L_pos : 0 < 1 + L := by linarith
  have h_lower_ev : ∀ᶠ k : ℕ in atTop,
      L * (((k : ℝ) - 1) / (k : ℝ)) - 1 / (k : ℝ) ≤ kummerCriticalRoot k theta / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlo := kummerCriticalRoot_lower_bound hk htheta
    rw [le_div_iff₀ hk_pos]
    have hmul : (L * (((k : ℝ) - 1) / (k : ℝ)) - 1 / (k : ℝ)) * (k : ℝ) =
        L * ((k : ℝ) - 1) - 1 := by
      field_simp [hk_pos.ne']
    rw [hmul]
    exact hlo.le
  have h_lower_lim :
      Tendsto (fun k : ℕ ↦ L * (((k : ℝ) - 1) / (k : ℝ)) - 1 / (k : ℝ)) atTop (𝓝 L) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) - 1) / (k : ℝ)) atTop (𝓝 1) := by
      have h_eq : (fun k : ℕ ↦ ((k : ℝ) - 1) / (k : ℝ)) =ᶠ[atTop]
          fun k : ℕ ↦ 1 - 1 / (k : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp [hk_ne]
      rw [tendsto_congr' h_eq]
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_one, sub_zero] using (tendsto_const_nhds.mul h1).sub h2
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [h_lower_ev, h_lower_lim.eventually (lt_mem_nhds ha)] with k hle hlt
    exact hlt.trans_le hle
  · let c : ℝ := (L + b) / 2
    have hLc : L < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hc_pos : 0 < c := hL_pos.trans hLc
    have h1c_pos : 0 < 1 + c := by linarith
    have hlog_c : 1 / theta < Real.log (1 + c) := by
      have h1 : Real.log (1 + L) < Real.log (1 + c) := Real.log_lt_log h1L_pos (by linarith)
      have h1L : 1 + L = Real.exp (1 / theta) := by dsimp [L]; ring
      rwa [h1L, Real.log_exp] at h1
    let delta : ℝ := min (1 / 2) ((1 + c - Real.exp (1 / theta)) / (2 * c))
    have hdelta_pos : 0 < delta := by
      dsimp [delta]
      have hnum : 0 < 1 + c - Real.exp (1 / theta) := by
        have h1L : 1 + L = Real.exp (1 / theta) := by dsimp [L]; ring
        linarith
      exact lt_min (by norm_num) (by positivity)
    have hdelta_le_half : delta ≤ 1 / 2 := min_le_left _ _
    have h1md_pos : 0 < 1 - delta := by linarith
    have h_eta_pos : 0 < theta * Real.log (1 + (1 - delta) * c) - 1 := by
      have h_sub : delta ≤ (1 + c - Real.exp (1 / theta)) / (2 * c) := min_le_right _ _
      have h_dc : delta * c ≤ (1 + c - Real.exp (1 / theta)) / 2 := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * c)).mp h_sub
        linarith
      have h_gt : Real.exp (1 / theta) < 1 + (1 - delta) * c := by
        have h1L : 1 + L = Real.exp (1 / theta) := by dsimp [L]; ring
        nlinarith
      have h_log : 1 / theta < Real.log (1 + (1 - delta) * c) := by
        have h1 := Real.log_lt_log (Real.exp_pos _) h_gt
        rwa [Real.log_exp] at h1
      have h1 := (div_lt_iff₀ htheta).mp h_log
      linarith
    let eta : ℝ := theta * Real.log (1 + (1 - delta) * c) - 1
    let M : ℕ := ⌈theta⌉₊
    have hthetaM : theta ≤ (M : ℝ) := Nat.le_ceil theta
    let c₀ : ℝ := (1 / (1 + 2 * c + (M : ℝ))) ^ M
    have hc₀_pos : 0 < c₀ := by positivity
    let B : ℝ := (1 + c₀ * eta) / (delta ^ 2 * c * c₀ * eta)
    have h_ev_B : ∀ᶠ k : ℕ in atTop, B < (k : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop B
    filter_upwards [eventually_ge_atTop 2, h_ev_B] with k hk hkB
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let x : ℝ := c * (k : ℝ)
    have hx_pos : 0 < x := mul_pos hc_pos hk_pos
    let μ : Measure ℕ := ProbabilityTheory.poissonMeasure x.toNNReal
    let m₁ : ℕ := ⌊(1 - delta) * x⌋₊
    let m₂ : ℕ := ⌊2 * x⌋₊
    let S₁ : Set ℕ := Set.Iic m₁
    let S₂ : Set ℕ := Set.Ioc m₁ m₂
    let S₃ : Set ℕ := Set.Ioi m₂
    have hm₁_le : (m₁ : ℝ) ≤ (1 - delta) * x := Nat.floor_le (by positivity)
    have hm₂_le : (m₂ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
    have hm₁_le_m₂ : m₁ ≤ m₂ := Nat.floor_mono (by nlinarith [hx_pos, hdelta_pos])
    have h_cheb_tail : μ.real {n : ℕ | delta * x ≤ |(n : ℝ) - x|} ≤ 1 / (delta ^ 2 * x) := by
      have hmem2 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ := by
        rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
        simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
          x.toNNReal (by norm_num : (0 : ℝ) ≤ 2)
      have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem2 (c := delta * x)
        (by positivity)
      rw [TauCeti.Probability.integral_natCast_poissonMeasure,
        TauCeti.Probability.variance_natCast_poissonMeasure,
        Real.coe_toNNReal x hx_pos.le] at hcheb
      have h_real : μ.real {n : ℕ | delta * x ≤ |(n : ℝ) - x|} ≤ x / (delta * x) ^ 2 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have h_alg : x / (delta * x) ^ 2 = 1 / (delta ^ 2 * x) := by
        field_simp [hx_pos.ne', hdelta_pos.ne']
      rwa [h_alg] at h_real
    have h_sub_compl : S₂ᶜ ⊆ {n : ℕ | delta * x ≤ |(n : ℝ) - x|} := by
      intro n hn
      simp only [S₂, Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le,
        Set.mem_ofPred_eq] at hn ⊢
      rcases hn with hle | hgt
      · have hn_le : (n : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hle
        have hdiff : delta * x ≤ x - (n : ℝ) := by linarith
        exact hdiff.trans (by simpa [neg_sub] using neg_le_abs ((n : ℝ) - x))
      · have hm2_lt : (m₂ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
        have hlt2 : 2 * x < (m₂ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hdiff : delta * x ≤ (n : ℝ) - x := by nlinarith
        exact hdiff.trans (le_abs_self _)
    have h_S₂c_le : μ.real S₂ᶜ ≤ 1 / (delta ^ 2 * x) :=
      (measureReal_mono h_sub_compl).trans h_cheb_tail
    have h_S₁_le : μ.real S₁ ≤ 1 / (delta ^ 2 * x) := by
      have hsub1 : S₁ ⊆ S₂ᶜ := fun n hn ↦ by
        simp only [S₁, S₂, Set.mem_Iic, Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt] at hn ⊢
        exact Or.inl hn
      exact (measureReal_mono hsub1).trans h_S₂c_le
    have h_S₂_ge : 1 - 1 / (delta ^ 2 * x) ≤ μ.real S₂ := by
      have hcompl : μ.real S₂ = 1 - μ.real S₂ᶜ := by
        rw [probReal_compl_eq_one_sub .of_discrete]
        ring
      linarith
    let f : ℕ → ℝ := fun n ↦ pochhammerRatio n k theta * (theta * digammaIncrement (n : ℝ) k - 1)
    have hf_int : Integrable f μ :=
      ((integrable_pochhammerRatio_mul_digammaIncrement_poissonMeasure hk1 htheta
        x.toNNReal).const_mul theta).sub
        (integrable_pochhammerRatio_poissonMeasure k htheta x.toNNReal) |>.congr
        (ae_of_all _ fun n ↦ by dsimp [f]; ring)
    have h_above_m₁ : ∀ n : ℕ, m₁ < n → eta ≤ theta * digammaIncrement (n : ℝ) k - 1 := by
      intro n hn
      have hn1 : 1 ≤ n := by omega
      have hn_gt : (1 - delta) * x < (n : ℝ) := by
        have hlt1 : (1 - delta) * x < (m₁ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm1_le_n : (m₁ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h_log_gt : Real.log (1 + (1 - delta) * c) <
          Real.log (((n : ℝ) + (k : ℝ)) / (k : ℝ)) := by
        refine Real.log_lt_log (by positivity) ?_
        rw [lt_div_iff₀ hk_pos]
        dsimp [x] at hn_gt
        nlinarith
      have h_phi := log_lt_digammaIncrement_nat hk hn1
      have h1 : Real.log (1 + (1 - delta) * c) < digammaIncrement (n : ℝ) k := h_log_gt.trans h_phi
      have h2 := mul_lt_mul_of_pos_left h1 htheta
      dsimp [eta]
      linarith
    have h_S₂_bound : ∀ n ∈ S₂, c₀ * eta ≤ f n := by
      intro n hn
      simp only [S₂, Set.mem_Ioc] at hn
      have h_eta_n : eta ≤ theta * digammaIncrement (n : ℝ) k - 1 := h_above_m₁ n hn.1
      have h_phi_n : c₀ ≤ pochhammerRatio n k theta := by
        have hpow := pochhammerRatio_ge_pow_of_le hk1 htheta hthetaM hn.2
        have hbase : 1 / (1 + 2 * c + (M : ℝ)) ≤ (k : ℝ) / ((k : ℝ) + (m₂ : ℝ) + (M : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          dsimp [x] at hm₂_le
          nlinarith [mul_nonneg (sub_nonneg.mpr hk1_real) (Nat.cast_nonneg (α := ℝ) M)]
        exact (pow_le_pow_left₀ (by positivity) hbase M).trans hpow
      dsimp [f]
      exact mul_le_mul h_phi_n h_eta_n h_eta_pos.le (pochhammerRatio_nonneg k htheta n)
    have h_S₁_bound : ∀ n ∈ S₁, -1 ≤ f n := by
      intro n _
      dsimp [f]
      have hphi_nn := pochhammerRatio_nonneg k htheta n
      have hphi_le1 := pochhammerRatio_le_one k htheta n
      have hpsi_nn := digammaIncrement_nonneg hk1 (Nat.cast_nonneg n)
      nlinarith [mul_nonneg htheta.le hpsi_nn]
    have h_S₃_bound : ∀ n ∈ S₃, 0 ≤ f n := by
      intro n hn
      simp only [S₃, Set.mem_Ioi] at hn
      have h_eta_n := h_above_m₁ n (by omega : m₁ < n)
      dsimp [f]
      exact mul_nonneg (pochhammerRatio_nonneg k htheta n) (h_eta_pos.le.trans h_eta_n)
    have h_split1 : ∫ n, f n ∂μ = (∫ n in S₁, f n ∂μ) + ∫ n in S₁ᶜ, f n ∂μ :=
      (integral_add_compl .of_discrete hf_int).symm
    have h_split2 : ∫ n in S₁ᶜ, f n ∂μ =
        (∫ n in S₂, f n ∂μ) + ∫ n in S₃, f n ∂μ := by
      have h_disj : Disjoint S₂ S₃ := Set.Ioc_disjoint_Ioi le_rfl
      have h_union : S₂ ∪ S₃ = S₁ᶜ := by
        ext n
        simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_Ioc, Set.mem_Ioi, Set.mem_compl_iff,
          Set.mem_Iic, not_le]
        omega
      rw [← h_union]
      exact setIntegral_union h_disj MeasurableSet.of_discrete
        hf_int.integrableOn hf_int.integrableOn
    have h_int_S₁ : -μ.real S₁ ≤ ∫ n in S₁, f n ∂μ := by
      have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ S₁))
        hf_int.integrableOn MeasurableSet.of_discrete h_S₁_bound
      rw [setIntegral_const, smul_eq_mul, mul_neg_one] at h1
      exact h1
    have h_int_S₂ : c₀ * eta * μ.real S₂ ≤ ∫ n in S₂, f n ∂μ := by
      have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ S₂))
        hf_int.integrableOn MeasurableSet.of_discrete h_S₂_bound
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1
    have h_int_S₃ : 0 ≤ ∫ n in S₃, f n ∂μ :=
      setIntegral_nonneg .of_discrete h_S₃_bound
    have h_int_pos : 0 < ∫ n, f n ∂μ := by
      have h1 : c₀ * eta * (1 - 1 / (delta ^ 2 * x)) ≤ c₀ * eta * μ.real S₂ :=
        mul_le_mul_of_nonneg_left h_S₂_ge (by positivity)
      have h2 : -(1 / (delta ^ 2 * x)) ≤ -μ.real S₁ := neg_le_neg h_S₁_le
      have h_tot : c₀ * eta * (1 - 1 / (delta ^ 2 * x)) - 1 / (delta ^ 2 * x) ≤
          ∫ n, f n ∂μ := by
        calc c₀ * eta * (1 - 1 / (delta ^ 2 * x)) - 1 / (delta ^ 2 * x)
            ≤ c₀ * eta * μ.real S₂ + (-μ.real S₁) + 0 := by linarith only [h1, h2]
          _ ≤ (∫ n in S₂, f n ∂μ) + (∫ n in S₁, f n ∂μ) + (∫ n in S₃, f n ∂μ) :=
              add_le_add (add_le_add h_int_S₂ h_int_S₁) h_int_S₃
          _ = ∫ n, f n ∂μ := by rw [h_split1, h_split2]; ring
      have h_pos_num : 0 < c₀ * eta * (1 - 1 / (delta ^ 2 * x)) - 1 / (delta ^ 2 * x) := by
        rw [sub_pos, div_lt_iff₀ (by positivity)]
        have h_eq :
            c₀ * eta * (1 - 1 / (delta ^ 2 * x)) * (delta ^ 2 * x) =
              c₀ * eta * (delta ^ 2 * x - 1) := by
          field_simp [hx_pos.ne', hdelta_pos.ne']
        rw [h_eq]
        have hk_gt : B < (k : ℝ) := hkB
        have h3 := (div_lt_iff₀ (by positivity : 0 < delta ^ 2 * c * c₀ * eta)).mp hk_gt
        have hring : (k : ℝ) * (delta ^ 2 * c * c₀ * eta) - (1 + c₀ * eta) =
            c₀ * eta * (delta ^ 2 * (c * (k : ℝ)) - 1) - 1 := by ring
        dsimp [x]
        linarith only [h3, hring]
      exact h_pos_num.trans_le h_tot
    have h_root_pos :
        0 < theta * deriv (fun u : ℝ ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) -
          Real.kummerM (k : ℝ) (theta + (k : ℝ)) x := by
      rw [kummerRootEquation_lhs_eq_integral_poisson hk1 htheta hx_pos.le]
      exact mul_pos (Real.exp_pos _) h_int_pos
    have h_ratio_gt : 1 / theta < kummerLogDerivRatio k theta x := by
      have hMx_pos : 0 < Real.kummerM (k : ℝ) (theta + (k : ℝ)) x :=
        Real.kummerM_pos_of_nonneg hk_pos.le (by linarith only [htheta, hk_pos]) hx_pos.le
      rw [kummerLogDerivRatio_def, lt_div_iff₀ hMx_pos, div_mul_eq_mul_div, div_lt_iff₀ htheta]
      linarith only [h_root_pos]
    have h_gamma_lt : kummerCriticalRoot k theta < x := by
      by_contra h_ge
      push Not at h_ge
      have h_mono := (strictMonoOn_kummerLogDerivRatio hk1 htheta).monotoneOn
        hx_pos.le (kummerCriticalRoot_pos hk1 htheta).le h_ge
      rw [kummerLogDerivRatio_kummerCriticalRoot hk1 htheta] at h_mono
      exact absurd h_mono (not_le_of_gt h_ratio_gt)
    rw [div_lt_iff₀ hk_pos]
    exact h_gamma_lt.trans (mul_lt_mul_of_pos_right hcb hk_pos)

/-- Main Theorem `\label{thm.bounds.roots}`, eventual upper bound `\eqref{poisson.root.bounds}`:
for every `0 < theta`, eventually as `k \to \infty`,
`\gamma_k \le (e^{1/\theta + 1/((e - 1)\theta)} - 1)(k - 1)`. -/
theorem kummerCriticalRoot_upper_bound_eventually {theta : ℝ} (htheta : 0 < theta) :
    ∀ᶠ k : ℕ in atTop,
      kummerCriticalRoot k theta ≤
        (Real.exp (1 / theta + 1 / ((Real.exp 1 - 1) * theta)) - 1) * ((k : ℝ) - 1) := by
  let U : ℝ := Real.exp (1 / theta + 1 / ((Real.exp 1 - 1) * theta)) - 1
  let L : ℝ := Real.exp (1 / theta) - 1
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hLU : L < U := by
    dsimp [L, U]
    refine sub_lt_sub_right (Real.exp_lt_exp.mpr ?_) 1
    have : 0 < 1 / ((Real.exp 1 - 1) * theta) := by positivity
    linarith
  have h_rhs_tend :
      Tendsto (fun k : ℕ ↦ (U * ((k : ℝ) - 1)) / (k : ℝ)) atTop (𝓝 U) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) - 1) / (k : ℝ)) atTop (𝓝 1) := by
      have h_eq : (fun k : ℕ ↦ ((k : ℝ) - 1) / (k : ℝ)) =ᶠ[atTop]
          fun k : ℕ ↦ 1 - 1 / (k : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp [hk_ne]
      rw [tendsto_congr' h_eq]
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h_eq2 : (fun k : ℕ ↦ (U * ((k : ℝ) - 1)) / (k : ℝ)) =
        fun k : ℕ ↦ U * (((k : ℝ) - 1) / (k : ℝ)) := by
      ext k; ring
    rw [h_eq2]
    simpa only [mul_one] using tendsto_const_nhds.mul h1
  have h_ev := (tendsto_kummerCriticalRoot_div_natCast htheta).eventually_lt h_rhs_tend hLU
  filter_upwards [eventually_ge_atTop 1, h_ev] with k hk hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact ((div_lt_div_iff_of_pos_right hk_pos).mp hlt).le

end Papers.arxiv_2406_15616

end
end
