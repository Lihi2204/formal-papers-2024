module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18573.TreeError
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Optimization of Tree Branching Factors and Privacy Budgets

This module formalizes Section IV.2 (`l2-opt.tex:124-231`) and
Appendix A (`app-convex.tex:1-22`) of Rameshwar, Tandon, and
Sharma (`arXiv:2409.18573`) under standard Lean axioms: alternating budget/branching
optimization, the upper-approximation $\overline{E}_2$ sandwich and uniform minimum, the $2
\times 2$ Hessian and joint convexity of $\phi$ and $\Phi$, and fixed-height joint optimality
for $n_i \ge 3$.

## Main declarations

- `Papers.arxiv_2409_18573.optimalBudgetsGivenBranching`,
  `Papers.arxiv_2409_18573.treeSqL2Formula_optimalBudgetsGivenBranching`,
  `Papers.arxiv_2409_18573.treeSqL2Formula_optimalBudgetsGivenBranching_le`,
  `Papers.arxiv_2409_18573.optimalBranchingGivenBudgets`,
  `Papers.arxiv_2409_18573.treeSqL2Formula_optimalBranchingGivenBudgets_le`:
  alternating optimal privacy budgets and branching factors.
- `Papers.arxiv_2409_18573.treeSqL2UpperApprox`,
  `Papers.arxiv_2409_18573.treeSqL2UpperApprox_sandwich`,
  `Papers.arxiv_2409_18573.treeSqL2UpperApprox_min_uniform`:
  upper-approximation $\overline{E}_2$, sandwich bound, and uniform minimum.
- `Papers.arxiv_2409_18573.logTreeTermObj`, `Papers.arxiv_2409_18573.logTreeSumObj`,
  `Papers.arxiv_2409_18573.logTreeTermHessian`,
  `Papers.arxiv_2409_18573.logTreeTermHessian_trace_pos`,
  `Papers.arxiv_2409_18573.logTreeTermHessian_det_nonneg`,
  `Papers.arxiv_2409_18573.convexOn_logTreeTermObj`,
  `Papers.arxiv_2409_18573.convexOn_logTreeSumObj`:
  Hessian analysis and joint convexity of $\phi$ and $\Phi$.
- `Papers.arxiv_2409_18573.fixedHeightOptTreeSqL2`,
  `Papers.arxiv_2409_18573.fixedHeightOptTreeSqL2_eq_log_form`,
  `Papers.arxiv_2409_18573.treeSqL2Formula_min_ge_three`:
  fixed-height optimal error $E_2^{\mathrm{OPT}}$ and uniform optimality for $n_i \ge 3$.

## Source correspondence

- `\label{thm:e2treeopt1}` (`l2-opt.tex:124-163`): `optimalBudgetsGivenBranching`,
  `treeSqL2Formula_optimalBudgetsGivenBranching_le`, `optimalBranchingGivenBudgets`,
  `treeSqL2Formula_optimalBranchingGivenBudgets_le`.
- `l2-opt.tex:165-172` & `\label{lem:e2treeoptapprox}` (`l2-opt.tex:174-191`):
  `treeSqL2UpperApprox`, `treeSqL2UpperApprox_sandwich`, `sqL2Error_treeCDFMechanism_sandwich`,
  `treeSqL2UpperApprox_min_uniform`.
- `\label{sec:app-convex}` (`app-convex.tex:1-22`): `logTreeTermObj`, `logTreeSumObj`,
  `logTreeTermHessian`, `logTreeTermHessian_trace_pos`, `logTreeTermHessian_det_nonneg`,
  `logTreeTermHessian_quadForm_nonneg`, `convexOn_logTreeTermObj`, `convexOn_logTreeSumObj`.
- `\label{thm:e2treeopt2}` (`l2-opt.tex:201-231`): `fixedHeightOptTreeSqL2`,
  `logTreeTermObj_ge_linear`, `fixedHeightOptTreeSqL2_eq_log_form`,
  `treeSqL2Formula_min_ge_three`.

## Formalization Notes

1. In `\label{thm:e2treeopt1}` (`l2-opt.tex:126-133`), positivity and well-definedness of
   $\varepsilon_i^\star$ and $n_i^\star$ require $\overline{n}_i > 1$ (e.g. $\overline{n}_i \ge 2$
   for integers) and $\overline{\varepsilon}_i > 0$ rather than $\ge 0$.
2. In `l2-opt.tex:172` and `\label{lem:e2treeoptapprox}` (`l2-opt.tex:176-180`), finiteness and
   positivity of $\varepsilon_i^{-2}$ and $\beta = K^{1/(m-1)}$ require $\varepsilon_i > 0$ and
   $K > 0$.
3. In Appendix A (`app-convex.tex:12,21`), $\phi(r, \varepsilon) = (e^r - 1)/\varepsilon^2$
   requires $\varepsilon > 0$ rather than $\varepsilon \ge 0$, and at $r = \log 3$ the determinant
   $\det(H) = 2 e^r (e^r - 3)/\varepsilon^6$ equals $0$, so $H$ is positive semidefinite on
   $\{r \ge \log 3, \varepsilon > 0\}$ and strictly positive definite on $\{r > \log 3\}$.
4. In `\label{thm:e2treeopt2}` (`l2-opt.tex:203-211`), feasibility of $n_i \ge 3$ with
   $\prod_{i=1}^{m-1} n_i = K$ requires $K \ge 3^{m-1}$ (so $\beta \ge 3$ and $\log \beta > 0$).
-/

@[expose] public section

namespace Papers.arxiv_2409_18573

open scoped BigOperators

section Helpers

private lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {h : ℕ} (hh : 0 < h) :
    (x ^ ((1 : ℝ) / (h : ℝ))) ^ h = x := by
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hh0, Real.rpow_one]

private lemma pow_rpow_inv_nat {x : ℝ} (hx : 0 ≤ x) {h : ℕ} (hh : 0 < h) :
    (x ^ h) ^ ((1 : ℝ) / (h : ℝ)) = x := by
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  rw [← Real.rpow_natCast x h, ← Real.rpow_mul hx, mul_one_div_cancel hh0, Real.rpow_one]

private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]; norm_num

private lemma exp_sub_one_sub_nonneg (u : ℝ) : 0 ≤ Real.exp u - 1 - u := by
  linarith [Real.add_one_le_exp u]

private lemma exp_sub_one_sub_eq_zero_iff (u : ℝ) :
    Real.exp u - 1 - u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by by_contra hu; linarith [Real.add_one_lt_exp hu], fun h ↦ by subst h; simp⟩

private lemma cube_div_optBudget_sq {S εTotal a c : ℝ} (hS : S ≠ 0) (hε0 : εTotal ≠ 0)
    (hc : c ≠ 0) (ha : a = c ^ 3) :
    a / (εTotal * c / S) ^ 2 = S ^ 2 / εTotal ^ 2 * c := by
  subst ha; field_simp [hS, hε0, hc]

private lemma cube_div_optBudget_cube {S εTotal a c : ℝ} (hS : S ≠ 0) (hε0 : εTotal ≠ 0)
    (hc : c ≠ 0) (ha : a = c ^ 3) :
    a / (εTotal * c / S) ^ 3 = S ^ 3 / εTotal ^ 3 := by
  subst ha; field_simp [hS, hε0, hc]

end Helpers

/-! ### Alternating Optimization of Privacy Budgets and Branching Factors -/

section AlternatingOptimization

/-- Optimal level privacy budget allocation given branching factors `n` (`l2-opt.tex:128`):
$\varepsilon_r^\star = \varepsilon_{\mathrm{Total}} (n_r - 1)^{1/3} / \sum_s (n_s - 1)^{1/3}$. -/
noncomputable def optimalBudgetsGivenBranching (εTotal : ℝ) {h : ℕ}
    (n : Fin h → ℝ) : Fin h → ℝ :=
  fun r ↦ εTotal * (n r - 1) ^ ((1 : ℝ) / 3) / ∑ s : Fin h, (n s - 1) ^ ((1 : ℝ) / 3)

/-- Unfolding formula for `optimalBudgetsGivenBranching`. -/
lemma optimalBudgetsGivenBranching_def (εTotal : ℝ) {h : ℕ} (n : Fin h → ℝ) :
    optimalBudgetsGivenBranching εTotal n =
      fun r ↦ εTotal * (n r - 1) ^ ((1 : ℝ) / 3) / ∑ s : Fin h, (n s - 1) ^ ((1 : ℝ) / 3) :=
  rfl

@[simp] lemma optimalBudgetsGivenBranching_apply (εTotal : ℝ) {h : ℕ} (n : Fin h → ℝ)
    (r : Fin h) :
    optimalBudgetsGivenBranching εTotal n r =
      εTotal * (n r - 1) ^ ((1 : ℝ) / 3) / ∑ s : Fin h, (n s - 1) ^ ((1 : ℝ) / 3) :=
  rfl

private lemma sum_sub_one_rpow_one_third_pos {h : ℕ} (hh : 0 < h) {n : Fin h → ℝ}
    (hn : ∀ r : Fin h, 1 < n r) :
    0 < ∑ s : Fin h, (n s - 1) ^ ((1 : ℝ) / 3) := by
  have _ : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  exact Finset.sum_pos (fun s _ ↦ Real.rpow_pos_of_pos (sub_pos.mpr (hn s)) _)
    Finset.univ_nonempty

/-- Strict positivity of `optimalBudgetsGivenBranching` when $h > 0$,
$\varepsilon_{\mathrm{Total}} > 0$, and $n_r > 1$. -/
theorem optimalBudgetsGivenBranching_pos {h : ℕ} (hh : 0 < h) {εTotal : ℝ}
    (hεTotal : 0 < εTotal) {n : Fin h → ℝ} (hn : ∀ r : Fin h, 1 < n r) (r : Fin h) :
    0 < optimalBudgetsGivenBranching εTotal n r := by
  rw [optimalBudgetsGivenBranching_apply]
  exact div_pos (mul_pos hεTotal (Real.rpow_pos_of_pos (sub_pos.mpr (hn r)) _))
    (sum_sub_one_rpow_one_third_pos hh hn)

/-- The budgets `optimalBudgetsGivenBranching` sum to $\varepsilon_{\mathrm{Total}}$ when $h > 0$
and $n_r > 1$. -/
theorem sum_optimalBudgetsGivenBranching {h : ℕ} (hh : 0 < h) (εTotal : ℝ)
    {n : Fin h → ℝ} (hn : ∀ r : Fin h, 1 < n r) :
    ∑ r : Fin h, optimalBudgetsGivenBranching εTotal n r = εTotal := by
  have hS := (sum_sub_one_rpow_one_third_pos hh hn).ne'
  simp_rw [optimalBudgetsGivenBranching_apply, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ εTotal hS

/-- Closed-form value of `treeSqL2Formula` under `optimalBudgetsGivenBranching`:
$\frac{4K}{N^2 \varepsilon_{\mathrm{Total}}^2} (\sum_r (n_r - 1)^{1/3})^3$. -/
theorem treeSqL2Formula_optimalBudgetsGivenBranching {h : ℕ} (hh : 0 < h) (K N : ℝ)
    {εTotal : ℝ} (hεTotal : 0 < εTotal) {n : Fin h → ℝ} (hn : ∀ r : Fin h, 1 < n r) :
    treeSqL2Formula K N n (optimalBudgetsGivenBranching εTotal n) =
      4 * K / (N ^ 2 * εTotal ^ 2) * (∑ r : Fin h, (n r - 1) ^ ((1 : ℝ) / 3)) ^ 3 := by
  have hS : (∑ s : Fin h, (n s - 1) ^ ((1 : ℝ) / 3)) ≠ 0 :=
    (sum_sub_one_rpow_one_third_pos hh hn).ne'
  have hterm : ∀ r : Fin h,
      (n r - 1) / (optimalBudgetsGivenBranching εTotal n r) ^ 2 =
        (∑ s : Fin h, (n s - 1) ^ ((1 : ℝ) / 3)) ^ 2 / εTotal ^ 2 *
          (n r - 1) ^ ((1 : ℝ) / 3) := fun r ↦ by
    rw [optimalBudgetsGivenBranching_apply]
    exact cube_div_optBudget_sq hS hεTotal.ne'
      (Real.rpow_pos_of_pos (sub_pos.mpr (hn r)) _).ne'
      (rpow_one_third_cubed (sub_pos.mpr (hn r)).le).symm
  rw [treeSqL2Formula_def]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma sum_optimalBudgetsGivenBranching_gap {h : ℕ} (hh : 0 < h)
    {εTotal : ℝ} (hεTotal : 0 < εTotal) {n : Fin h → ℝ} (hn : ∀ r : Fin h, 1 < n r)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (hSum : ∑ r : Fin h, ε r = εTotal) :
    (∑ r : Fin h, (n r - 1) / (ε r) ^ 2) -
        ∑ r : Fin h, (n r - 1) / (optimalBudgetsGivenBranching εTotal n r) ^ 2 =
      ∑ r : Fin h,
        (n r - 1) * (ε r - optimalBudgetsGivenBranching εTotal n r) ^ 2 *
          (2 * ε r + optimalBudgetsGivenBranching εTotal n r) /
          ((ε r) ^ 2 * (optimalBudgetsGivenBranching εTotal n r) ^ 3) := by
  have hS : (∑ s : Fin h, (n s - 1) ^ ((1 : ℝ) / 3)) ≠ 0 :=
    (sum_sub_one_rpow_one_third_pos hh hn).ne'
  set C := (∑ s : Fin h, (n s - 1) ^ ((1 : ℝ) / 3)) ^ 3 / εTotal ^ 3
  have hpoint : ∀ r : Fin h,
      (n r - 1) * (ε r - optimalBudgetsGivenBranching εTotal n r) ^ 2 *
          (2 * ε r + optimalBudgetsGivenBranching εTotal n r) /
          ((ε r) ^ 2 * (optimalBudgetsGivenBranching εTotal n r) ^ 3) =
        (n r - 1) / (ε r) ^ 2 -
          (n r - 1) / (optimalBudgetsGivenBranching εTotal n r) ^ 2 +
          2 * C * (ε r - optimalBudgetsGivenBranching εTotal n r) := fun r ↦ by
    have hcube : (n r - 1) / (optimalBudgetsGivenBranching εTotal n r) ^ 3 = C := by
      rw [optimalBudgetsGivenBranching_apply]
      exact cube_div_optBudget_cube hS hεTotal.ne'
        (Real.rpow_pos_of_pos (sub_pos.mpr (hn r)) _).ne'
        (rpow_one_third_cubed (sub_pos.mpr (hn r)).le).symm
    have hεr : ε r ≠ 0 := (hε r).ne'
    have hOpt : optimalBudgetsGivenBranching εTotal n r ≠ 0 :=
      (optimalBudgetsGivenBranching_pos hh hεTotal hn r).ne'
    rw [← hcube]; field_simp [hεr, hOpt]; ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hSum, sum_optimalBudgetsGivenBranching hh εTotal hn, sub_self, mul_zero, add_zero]

private lemma optBudget_summand_nonneg {h : ℕ} (hh : 0 < h) {εTotal : ℝ} (hεTotal : 0 < εTotal)
    {n : Fin h → ℝ} (hn : ∀ r : Fin h, 1 < n r) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r)
    (r : Fin h) :
    0 ≤ (n r - 1) * (ε r - optimalBudgetsGivenBranching εTotal n r) ^ 2 *
        (2 * ε r + optimalBudgetsGivenBranching εTotal n r) /
        ((ε r) ^ 2 * (optimalBudgetsGivenBranching εTotal n r) ^ 3) := by
  have hn1 := sub_pos.mpr (hn r)
  have hεr := hε r
  have hOpt := optimalBudgetsGivenBranching_pos hh hεTotal hn r
  positivity

/-- Optimality of `optimalBudgetsGivenBranching` (`\label{thm:e2treeopt1}`, Part 1): for fixed
branching factors $n_r > 1$ and any budgets $\varepsilon_r > 0$ summing to
$\varepsilon_{\mathrm{Total}} > 0$, `optimalBudgetsGivenBranching` minimizes `treeSqL2Formula`. -/
theorem treeSqL2Formula_optimalBudgetsGivenBranching_le {h : ℕ} (hh : 0 < h)
    {K : ℝ} (hK : 0 ≤ K) (N : ℝ) {εTotal : ℝ} (hεTotal : 0 < εTotal)
    {n : Fin h → ℝ} (hn : ∀ r : Fin h, 1 < n r)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (hSum : ∑ r : Fin h, ε r = εTotal) :
    treeSqL2Formula K N n (optimalBudgetsGivenBranching εTotal n) ≤
      treeSqL2Formula K N n ε := by
  rw [treeSqL2Formula_def, treeSqL2Formula_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hgap := sum_optimalBudgetsGivenBranching_gap hh hεTotal hn hε hSum
  have hnn := Finset.sum_nonneg (s := Finset.univ) fun r _ ↦
    optBudget_summand_nonneg hh hεTotal hn hε r
  linarith

/-- Uniqueness of the optimal privacy budgets (`\label{thm:e2treeopt1}`, Part 1): when $K > 0$ and
$N > 0$, equality holds in `treeSqL2Formula_optimalBudgetsGivenBranching_le` if and only if
`ε = optimalBudgetsGivenBranching εTotal n`. -/
theorem treeSqL2Formula_optimalBudgetsGivenBranching_eq_iff {h : ℕ} (hh : 0 < h)
    {K N εTotal : ℝ} (hK : 0 < K) (hN : 0 < N) (hεTotal : 0 < εTotal)
    {n : Fin h → ℝ} (hn : ∀ r : Fin h, 1 < n r)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (hSum : ∑ r : Fin h, ε r = εTotal) :
    treeSqL2Formula K N n ε =
        treeSqL2Formula K N n (optimalBudgetsGivenBranching εTotal n) ↔
      ε = optimalBudgetsGivenBranching εTotal n := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [treeSqL2Formula_def, treeSqL2Formula_def] at hEq
  have hsum_eq := mul_left_cancel₀ (by positivity : (4 * K / N ^ 2) ≠ 0) hEq
  have hgap := sum_optimalBudgetsGivenBranching_gap hh hεTotal hn hε hSum
  rw [hsum_eq, sub_self] at hgap
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    optBudget_summand_nonneg hh hεTotal hn hε r).mp hgap.symm
  funext r
  have hr := hzero r (Finset.mem_univ r)
  have hn1 : 0 < n r - 1 := sub_pos.mpr (hn r)
  have hεr : 0 < ε r := hε r
  have hOpt := optimalBudgetsGivenBranching_pos hh hεTotal hn r
  have hnum := (div_eq_zero_iff.mp hr).resolve_right (by positivity)
  have hprod := (mul_eq_zero.mp hnum).resolve_right (by positivity)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left hn1.ne'))

/-- Optimal real branching factors given positive privacy budgets `ε` (`l2-opt.tex:132`):
$n_r^\star = K^{1/h} \varepsilon_r^2 / (\prod_s \varepsilon_s^2)^{1/h}$. -/
noncomputable def optimalBranchingGivenBudgets (K : ℝ) {h : ℕ}
    (ε : Fin h → ℝ) : Fin h → ℝ :=
  fun r ↦ K ^ ((1 : ℝ) / (h : ℝ)) * (ε r) ^ 2 /
    (∏ s : Fin h, (ε s) ^ 2) ^ ((1 : ℝ) / (h : ℝ))

/-- Unfolding formula for `optimalBranchingGivenBudgets`. -/
lemma optimalBranchingGivenBudgets_def (K : ℝ) {h : ℕ} (ε : Fin h → ℝ) :
    optimalBranchingGivenBudgets K ε =
      fun r ↦ K ^ ((1 : ℝ) / (h : ℝ)) * (ε r) ^ 2 /
        (∏ s : Fin h, (ε s) ^ 2) ^ ((1 : ℝ) / (h : ℝ)) :=
  rfl

@[simp] lemma optimalBranchingGivenBudgets_apply (K : ℝ) {h : ℕ} (ε : Fin h → ℝ) (r : Fin h) :
    optimalBranchingGivenBudgets K ε r =
      K ^ ((1 : ℝ) / (h : ℝ)) * (ε r) ^ 2 /
        (∏ s : Fin h, (ε s) ^ 2) ^ ((1 : ℝ) / (h : ℝ)) :=
  rfl

/-- Strict positivity of `optimalBranchingGivenBudgets` when $K > 0$ and $\varepsilon_r > 0$. -/
theorem optimalBranchingGivenBudgets_pos {h : ℕ} {K : ℝ} (hK : 0 < K)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) (r : Fin h) :
    0 < optimalBranchingGivenBudgets K ε r := by
  rw [optimalBranchingGivenBudgets_apply]
  have hP : 0 < ∏ s : Fin h, (ε s) ^ 2 := Finset.prod_pos fun s _ ↦ sq_pos_of_pos (hε s)
  have hεr := hε r
  positivity

/-- The product of `optimalBranchingGivenBudgets K ε` equals $K$ when $h > 0$, $K > 0$, and
$\varepsilon_r > 0$. -/
theorem prod_optimalBranchingGivenBudgets {h : ℕ} (hh : 0 < h) {K : ℝ} (hK : 0 < K)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r) :
    ∏ r : Fin h, optimalBranchingGivenBudgets K ε r = K := by
  have hP : 0 < ∏ s : Fin h, (ε s) ^ 2 := Finset.prod_pos fun s _ ↦ sq_pos_of_pos (hε s)
  simp_rw [optimalBranchingGivenBudgets_apply]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, rpow_inv_nat_pow hK.le hh, rpow_inv_nat_pow hP.le hh]
  exact mul_div_cancel_right₀ K hP.ne'

private lemma sum_optimalBranchingGivenBudgets_gap {h : ℕ} (hh : 0 < h) {K : ℝ} (hK : 0 < K)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r)
    {n : Fin h → ℝ} (hn : ∀ r : Fin h, 0 < n r) (hProd : ∏ r : Fin h, n r = K) :
    (∑ r : Fin h, (n r - 1) / (ε r) ^ 2) -
        ∑ r : Fin h, (optimalBranchingGivenBudgets K ε r - 1) / (ε r) ^ 2 =
      (K ^ ((1 : ℝ) / (h : ℝ)) / (∏ s : Fin h, (ε s) ^ 2) ^ ((1 : ℝ) / (h : ℝ))) *
        ∑ r : Fin h,
          (Real.exp (Real.log (n r) - Real.log (optimalBranchingGivenBudgets K ε r)) - 1 -
            (Real.log (n r) - Real.log (optimalBranchingGivenBudgets K ε r))) := by
  set nOpt := optimalBranchingGivenBudgets K ε
  set lam := K ^ ((1 : ℝ) / (h : ℝ)) / (∏ s : Fin h, (ε s) ^ 2) ^ ((1 : ℝ) / (h : ℝ))
  have hnOpt_pos : ∀ r : Fin h, 0 < nOpt r := optimalBranchingGivenBudgets_pos hK hε
  have hlog_sum : ∑ r : Fin h, (Real.log (n r) - Real.log (nOpt r)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Real.log_prod (fun r _ ↦ (hn r).ne'),
      ← Real.log_prod (fun r _ ↦ (hnOpt_pos r).ne'), hProd,
      prod_optimalBranchingGivenBudgets hh hK hε, sub_self]
  have hpoint : ∀ r : Fin h,
      (n r - 1) / (ε r) ^ 2 - (nOpt r - 1) / (ε r) ^ 2 =
        lam * (Real.exp (Real.log (n r) - Real.log (nOpt r)) - 1 -
          (Real.log (n r) - Real.log (nOpt r))) +
          lam * (Real.log (n r) - Real.log (nOpt r)) := fun r ↦ by
    have hε0 : ε r ≠ 0 := (hε r).ne'
    have hratio : nOpt r / (ε r) ^ 2 = lam := by
      simp only [nOpt, lam, optimalBranchingGivenBudgets_apply]; field_simp [hε0]
    have hexp : Real.exp (Real.log (n r) - Real.log (nOpt r)) = n r / nOpt r := by
      rw [Real.exp_sub, Real.exp_log (hn r), Real.exp_log (hnOpt_pos r)]
    rw [hexp, ← hratio]; field_simp [hε0, (hnOpt_pos r).ne']; ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlog_sum, mul_zero, add_zero]

/-- Optimality of `optimalBranchingGivenBudgets` (`\label{thm:e2treeopt1}`, Part 2): for fixed
positive budgets $\varepsilon_r > 0$ and any positive real branching factors $n_r > 0$ with
$\prod_r n_r = K > 0$, `optimalBranchingGivenBudgets` minimizes `treeSqL2Formula`. -/
theorem treeSqL2Formula_optimalBranchingGivenBudgets_le {h : ℕ} (hh : 0 < h)
    {K : ℝ} (hK : 0 < K) (N : ℝ) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r)
    {n : Fin h → ℝ} (hn : ∀ r : Fin h, 0 < n r) (hProd : ∏ r : Fin h, n r = K) :
    treeSqL2Formula K N (optimalBranchingGivenBudgets K ε) ε ≤
      treeSqL2Formula K N n ε := by
  rw [treeSqL2Formula_def, treeSqL2Formula_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hgap := sum_optimalBranchingGivenBudgets_gap hh hK hε hn hProd
  have hP : 0 < ∏ s : Fin h, (ε s) ^ 2 := Finset.prod_pos fun s _ ↦ sq_pos_of_pos (hε s)
  have hprod_nn : 0 ≤
      (K ^ ((1 : ℝ) / (h : ℝ)) / (∏ s : Fin h, (ε s) ^ 2) ^ ((1 : ℝ) / (h : ℝ))) *
        ∑ r : Fin h,
          (Real.exp (Real.log (n r) - Real.log (optimalBranchingGivenBudgets K ε r)) - 1 -
            (Real.log (n r) - Real.log (optimalBranchingGivenBudgets K ε r))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ exp_sub_one_sub_nonneg _)
  linarith

/-- Uniqueness of the optimal real branching factors (`\label{thm:e2treeopt1}`, Part 2): when
$K > 0$ and $N > 0$, equality holds in `treeSqL2Formula_optimalBranchingGivenBudgets_le` if and
only if `n = optimalBranchingGivenBudgets K ε`. -/
theorem treeSqL2Formula_optimalBranchingGivenBudgets_eq_iff {h : ℕ} (hh : 0 < h)
    {K N : ℝ} (hK : 0 < K) (hN : 0 < N) {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r)
    {n : Fin h → ℝ} (hn : ∀ r : Fin h, 0 < n r) (hProd : ∏ r : Fin h, n r = K) :
    treeSqL2Formula K N n ε =
        treeSqL2Formula K N (optimalBranchingGivenBudgets K ε) ε ↔
      n = optimalBranchingGivenBudgets K ε := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [treeSqL2Formula_def, treeSqL2Formula_def] at hEq
  have hsum_eq := mul_left_cancel₀ (by positivity : (4 * K / N ^ 2) ≠ 0) hEq
  have hgap := sum_optimalBranchingGivenBudgets_gap hh hK hε hn hProd
  rw [hsum_eq, sub_self] at hgap
  have hP : 0 < ∏ s : Fin h, (ε s) ^ 2 := Finset.prod_pos fun s _ ↦ sq_pos_of_pos (hε s)
  have hsum_zero := (mul_eq_zero.mp hgap.symm).resolve_left (by positivity)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ exp_sub_one_sub_nonneg _).mp hsum_zero
  funext r
  have hr := (exp_sub_one_sub_eq_zero_iff _).mp (hall r (Finset.mem_univ r))
  exact Real.log_injOn_pos (hn r) (optimalBranchingGivenBudgets_pos hK hε r) (sub_eq_zero.mp hr)

end AlternatingOptimization

/-! ### Upper-Approximation Objective, Sandwich Bound, and Uniform Minimum -/

section UpperApproximation

/-- Upper-approximation $\overline{E}_2$ to the tree squared $\ell_2$-error (`l2-opt.tex:166`):
$\frac{4K}{N^2} \sum_{r=0}^{h-1} \frac{n_r}{\varepsilon_r^2}$. -/
noncomputable def treeSqL2UpperApprox (K N : ℝ) {h : ℕ} (n ε : Fin h → ℝ) : ℝ :=
  4 * K / N ^ 2 * ∑ r : Fin h, n r / (ε r) ^ 2

/-- Unfolding formula for `treeSqL2UpperApprox`. -/
lemma treeSqL2UpperApprox_def (K N : ℝ) {h : ℕ} (n ε : Fin h → ℝ) :
    treeSqL2UpperApprox K N n ε = 4 * K / N ^ 2 * ∑ r : Fin h, n r / (ε r) ^ 2 :=
  rfl

@[simp] lemma treeSqL2UpperApprox_apply (K N : ℝ) {h : ℕ} (n ε : Fin h → ℝ) :
    treeSqL2UpperApprox K N n ε = 4 * K / N ^ 2 * ∑ r : Fin h, n r / (ε r) ^ 2 :=
  rfl

/-- Two-sided factor-$2$ sandwich between `treeSqL2Formula` and `treeSqL2UpperApprox` when
$n_r \ge 2$ (`l2-opt.tex:170`): $\frac{1}{2}\overline{E}_2 \le E_2 \le \overline{E}_2$. -/
theorem treeSqL2UpperApprox_sandwich {h : ℕ} {K : ℝ} (hK : 0 ≤ K) (N : ℝ)
    {n ε : Fin h → ℝ} (hn : ∀ r : Fin h, 2 ≤ n r) (hε : ∀ r : Fin h, 0 < ε r) :
    (1 / 2 : ℝ) * treeSqL2UpperApprox K N n ε ≤ treeSqL2Formula K N n ε ∧
      treeSqL2Formula K N n ε ≤ treeSqL2UpperApprox K N n ε := by
  rw [treeSqL2UpperApprox_def, treeSqL2Formula_def]
  have hcoef : 0 ≤ 4 * K / N ^ 2 := by positivity
  refine ⟨?_, mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ ↦ div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) hcoef⟩
  have hsum : (1 / 2 : ℝ) * ∑ r : Fin h, n r / (ε r) ^ 2 ≤
      ∑ r : Fin h, (n r - 1) / (ε r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [hn r]) (sq_pos_of_pos (hε r)).le
  linarith [mul_le_mul_of_nonneg_left hsum hcoef]

/-- Specialization of the $\overline{E}_2$ sandwich (`l2-opt.tex:170`) to `sqL2Error` of
`treeCDFMechanism` for integer branching factors $n_r \ge 2$. -/
theorem sqL2Error_treeCDFMechanism_sandwich {N K h : ℕ} {a b : ℝ} (hab : a < b)
    (n : Fin h → ℕ) (hn : ∀ r : Fin h, 2 ≤ n r) (hProd : ∏ r : Fin h, n r = K)
    {ε : Fin h → ℝ} (hε : ∀ r : Fin h, 0 < ε r)
    {x : Fin N → ℝ} (hx : InInterval a b x) :
    (1 / 2 : ℝ) * treeSqL2UpperApprox (K : ℝ) (N : ℝ) (fun r ↦ (n r : ℝ)) ε ≤
        sqL2Error (treeCDFMechanism a b h n hProd ε) (approxCDF a b K) x ∧
      sqL2Error (treeCDFMechanism a b h n hProd ε) (approxCDF a b K) x ≤
        treeSqL2UpperApprox (K : ℝ) (N : ℝ) (fun r ↦ (n r : ℝ)) ε := by
  have hn_pos : ∀ r : Fin h, 0 < n r := fun r ↦ lt_of_lt_of_le (by decide : 0 < 2) (hn r)
  rw [sqL2Error_treeCDFMechanism hab n hn_pos hProd hε hx, ← treeSqL2Formula_def]
  exact treeSqL2UpperApprox_sandwich (Nat.cast_nonneg K) (N : ℝ)
    (fun r ↦ by exact_mod_cast hn r) hε

/-- Uniform branching $\beta = K^{1/h}$ and uniform budgets $\widehat{\varepsilon} =
\varepsilon_{\mathrm{Total}} / h$ minimize `treeSqL2UpperApprox` (`\label{lem:e2treeoptapprox}`,
`l2-opt.tex:174-191`), with minimum value
$4 K^{(h+1)/h} h^3 / (N^2 \varepsilon_{\mathrm{Total}}^2)$ and equality iff $n_r = \beta$ and
$\varepsilon_r = \widehat{\varepsilon}$ for all $r$. -/
theorem treeSqL2UpperApprox_min_uniform {h : ℕ} (hh : 0 < h)
    {K N εTotal : ℝ} (hK : 0 < K) (hN : 0 < N) (hεTotal : 0 < εTotal)
    {n ε : Fin h → ℝ} (hn : ∀ r : Fin h, 0 < n r) (hProd : ∏ r : Fin h, n r = K)
    (hε : ∀ r : Fin h, 0 < ε r) (hSum : ∑ r : Fin h, ε r = εTotal) :
    let β := K ^ ((1 : ℝ) / (h : ℝ))
    let εHat := εTotal / (h : ℝ)
    treeSqL2UpperApprox K N (fun _ : Fin h ↦ β) (fun _ : Fin h ↦ εHat) =
        4 * K ^ (((h : ℝ) + 1) / (h : ℝ)) * (h : ℝ) ^ 3 / (N ^ 2 * εTotal ^ 2) ∧
      treeSqL2UpperApprox K N (fun _ : Fin h ↦ β) (fun _ : Fin h ↦ εHat) ≤
        treeSqL2UpperApprox K N n ε ∧
      (treeSqL2UpperApprox K N n ε =
          treeSqL2UpperApprox K N (fun _ : Fin h ↦ β) (fun _ : Fin h ↦ εHat) ↔
        (∀ r : Fin h, n r = β) ∧ (∀ r : Fin h, ε r = εHat)) := by
  dsimp only
  set β := K ^ ((1 : ℝ) / (h : ℝ))
  set εHat := εTotal / (h : ℝ)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hh0 : (h : ℝ) ≠ 0 := hh_pos.ne'
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hK _
  have hεHat_pos : 0 < εHat := div_pos hεTotal hh_pos
  have hval : treeSqL2UpperApprox K N (fun _ : Fin h ↦ β) (fun _ : Fin h ↦ εHat) =
      4 * K ^ (((h : ℝ) + 1) / (h : ℝ)) * (h : ℝ) ^ 3 / (N ^ 2 * εTotal ^ 2) := by
    rw [treeSqL2UpperApprox_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hKpow : K * β = K ^ (((h : ℝ) + 1) / (h : ℝ)) := by
      have hexp : (1 : ℝ) + (1 : ℝ) / (h : ℝ) = ((h : ℝ) + 1) / (h : ℝ) := by field_simp [hh0]
      rw [← hexp, Real.rpow_add hK, Real.rpow_one]
    calc
      4 * K / N ^ 2 * ((h : ℝ) * (β / εHat ^ 2))
          = 4 * (K * β) * (h : ℝ) ^ 3 / (N ^ 2 * εTotal ^ 2) := by
            simp only [εHat]; field_simp [hh0, hN.ne', hεTotal.ne']
      _ = 4 * K ^ (((h : ℝ) + 1) / (h : ℝ)) * (h : ℝ) ^ 3 / (N ^ 2 * εTotal ^ 2) := by
            rw [hKpow]
  let w : Fin h → ℝ := fun r ↦ Real.log (n r / β) - 2 * Real.log (ε r / εHat)
  let u : Fin h → ℝ := fun r ↦ Real.log (ε r / εHat)
  have hgap : (∑ r : Fin h, n r / (ε r) ^ 2) - ∑ _ : Fin h, β / εHat ^ 2 =
      (β / εHat ^ 2) * ∑ r : Fin h,
        ((Real.exp (w r) - 1 - w r) + 2 * (Real.exp (u r) - 1 - u r)) := by
    have hlog_n : ∑ r : Fin h, Real.log (n r / β) = 0 := by
      have hβ_prod : ∏ _ : Fin h, β = K := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact rpow_inv_nat_pow hK.le hh
      simp_rw [Real.log_div (hn _).ne' hβ_pos.ne']
      rw [Finset.sum_sub_distrib, ← Real.log_prod (fun r _ ↦ (hn r).ne'), hProd,
        ← Real.log_prod (fun _ _ ↦ hβ_pos.ne'), hβ_prod, sub_self]
    have hsum_eps : ∑ r : Fin h, (ε r / εHat - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hSum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp only [εHat]; field_simp [hh0, hεTotal.ne']; ring
    have hpoint : ∀ r : Fin h,
        n r / (ε r) ^ 2 - β / εHat ^ 2 =
          (β / εHat ^ 2) * ((Real.exp (w r) - 1 - w r) + 2 * (Real.exp (u r) - 1 - u r)) +
            (β / εHat ^ 2) * Real.log (n r / β) -
            2 * (β / εHat ^ 2) * (ε r / εHat - 1) := fun r ↦ by
      have hexp_u : Real.exp (u r) = ε r / εHat := Real.exp_log (div_pos (hε r) hεHat_pos)
      have hexp_w : Real.exp (w r) = (n r / β) / (ε r / εHat) ^ 2 := by
        simp only [w]
        rw [Real.exp_sub, Real.exp_log (div_pos (hn r) hβ_pos), mul_comm (2 : ℝ),
          Real.exp_mul, hexp_u, Real.rpow_two]
      simp only [w, u] at hexp_w hexp_u ⊢
      rw [hexp_w, hexp_u]; field_simp [hβ_pos.ne', hεHat_pos.ne', (hε r).ne']; ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hlog_n, hsum_eps, mul_zero, mul_zero, add_zero, sub_zero]
  have hterm_nn : ∀ r : Fin h,
      0 ≤ (Real.exp (w r) - 1 - w r) + 2 * (Real.exp (u r) - 1 - u r) := fun r ↦ by
    linarith [exp_sub_one_sub_nonneg (w r), exp_sub_one_sub_nonneg (u r)]
  refine ⟨hval, ?_, ?_⟩
  · rw [treeSqL2UpperApprox_def, treeSqL2UpperApprox_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_nn : 0 ≤ ∑ r : Fin h,
        ((Real.exp (w r) - 1 - w r) + 2 * (Real.exp (u r) - 1 - u r)) :=
      Finset.sum_nonneg fun r _ ↦ hterm_nn r
    linarith [mul_nonneg (by positivity : 0 ≤ β / εHat ^ 2) hsum_nn]
  · refine ⟨fun hEq ↦ ?_, fun ⟨hn_eq, hε_eq⟩ ↦ by rw [funext hn_eq, funext hε_eq]⟩
    rw [treeSqL2UpperApprox_def, treeSqL2UpperApprox_def] at hEq
    have hsum_eq := mul_left_cancel₀ (by positivity : (4 * K / N ^ 2) ≠ 0) hEq
    rw [hsum_eq, sub_self] at hgap
    have hsum_zero := (mul_eq_zero.mp hgap.symm).resolve_left (by positivity)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm_nn r).mp hsum_zero
    have hwu : ∀ r : Fin h, w r = 0 ∧ u r = 0 := fun r ↦ by
      have hr := hall r (Finset.mem_univ r)
      have hw_nn := exp_sub_one_sub_nonneg (w r)
      have hu_nn := exp_sub_one_sub_nonneg (u r)
      exact ⟨(exp_sub_one_sub_eq_zero_iff _).mp (by linarith),
        (exp_sub_one_sub_eq_zero_iff _).mp (by linarith)⟩
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · obtain ⟨hw0, hu0⟩ := hwu r
      have hlog_n0 : Real.log (n r / β) = 0 := by dsimp only [w, u] at hw0 hu0; linarith
      have hexp1 := congrArg Real.exp hlog_n0
      rw [Real.exp_log (div_pos (hn r) hβ_pos), Real.exp_zero] at hexp1
      exact (div_eq_one_iff_eq hβ_pos.ne').mp hexp1
    · have hexp1 := congrArg Real.exp (hwu r).2
      rw [Real.exp_log (div_pos (hε r) hεHat_pos), Real.exp_zero] at hexp1
      exact (div_eq_one_iff_eq hεHat_pos.ne').mp hexp1

end UpperApproximation

/-! ### Appendix A: Hessian and Joint Convexity of Log-Branching Objectives -/

section LogConvexity

/-- Per-level log-branching objective $\phi(r, \varepsilon) = \frac{e^r - 1}{\varepsilon^2}$
(`app-convex.tex:10`). -/
noncomputable def logTreeTermObj (r ε : ℝ) : ℝ :=
  (Real.exp r - 1) / ε ^ 2

/-- Unfolding formula for `logTreeTermObj`. -/
lemma logTreeTermObj_def (r ε : ℝ) : logTreeTermObj r ε = (Real.exp r - 1) / ε ^ 2 := rfl

@[simp] lemma logTreeTermObj_apply (r ε : ℝ) :
    logTreeTermObj r ε = (Real.exp r - 1) / ε ^ 2 := rfl

/-- Multi-level log-branching objective $\Phi(\mathbf{r}, \boldsymbol{\varepsilon}) =
\sum_{i=0}^{h-1} \frac{e^{r_i} - 1}{\varepsilon_i^2}$ (`l2-opt.tex:222`, `app-convex.tex:4`). -/
noncomputable def logTreeSumObj {h : ℕ} (r ε : Fin h → ℝ) : ℝ :=
  ∑ i : Fin h, logTreeTermObj (r i) (ε i)

/-- Unfolding formula for `logTreeSumObj`. -/
lemma logTreeSumObj_def {h : ℕ} (r ε : Fin h → ℝ) :
    logTreeSumObj r ε = ∑ i : Fin h, logTreeTermObj (r i) (ε i) := rfl

@[simp] lemma logTreeSumObj_apply {h : ℕ} (r ε : Fin h → ℝ) :
    logTreeSumObj r ε = ∑ i : Fin h, logTreeTermObj (r i) (ε i) := rfl

/-- Explicit $2 \times 2$ Hessian matrix of $\phi(r, \varepsilon) = \frac{e^r - 1}{\varepsilon^2}$
(`app-convex.tex:16-19`). -/
noncomputable def logTreeTermHessian (r ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.exp r / ε ^ 2, -2 * Real.exp r / ε ^ 3],
    ![-2 * Real.exp r / ε ^ 3, 6 * (Real.exp r - 1) / ε ^ 4]]

/-- Unfolding formula for `logTreeTermHessian`. -/
lemma logTreeTermHessian_def (r ε : ℝ) :
    logTreeTermHessian r ε =
      Matrix.of ![![Real.exp r / ε ^ 2, -2 * Real.exp r / ε ^ 3],
        ![-2 * Real.exp r / ε ^ 3, 6 * (Real.exp r - 1) / ε ^ 4]] := rfl

@[simp] lemma logTreeTermHessian_zero_zero (r ε : ℝ) :
    logTreeTermHessian r ε 0 0 = Real.exp r / ε ^ 2 := rfl

@[simp] lemma logTreeTermHessian_zero_one (r ε : ℝ) :
    logTreeTermHessian r ε 0 1 = -2 * Real.exp r / ε ^ 3 := rfl

@[simp] lemma logTreeTermHessian_one_zero (r ε : ℝ) :
    logTreeTermHessian r ε 1 0 = -2 * Real.exp r / ε ^ 3 := rfl

@[simp] lemma logTreeTermHessian_one_one (r ε : ℝ) :
    logTreeTermHessian r ε 1 1 = 6 * (Real.exp r - 1) / ε ^ 4 := rfl

private lemma three_le_exp_of_log_three_le {r : ℝ} (hr : Real.log 3 ≤ r) : 3 ≤ Real.exp r := by
  have h := Real.exp_le_exp.mpr hr; rwa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h

private lemma three_lt_exp_of_log_three_lt {r : ℝ} (hr : Real.log 3 < r) : 3 < Real.exp r := by
  have h := Real.exp_lt_exp.mpr hr; rwa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h

/-- Closed-form trace of `logTreeTermHessian`. -/
theorem logTreeTermHessian_trace_eq (r ε : ℝ) :
    Matrix.trace (logTreeTermHessian r ε) =
      Real.exp r / ε ^ 2 + 6 * (Real.exp r - 1) / ε ^ 4 := by
  rw [Matrix.trace_fin_two, logTreeTermHessian_zero_zero, logTreeTermHessian_one_one]

/-- Strict positivity of `Matrix.trace (logTreeTermHessian r ε)` for $r \ge \log 3$ and
$\varepsilon > 0$ (`app-convex.tex:21`). -/
theorem logTreeTermHessian_trace_pos {r ε : ℝ} (hr : Real.log 3 ≤ r) (hε : 0 < ε) :
    0 < Matrix.trace (logTreeTermHessian r ε) := by
  rw [logTreeTermHessian_trace_eq]
  have hexp1 : 0 < Real.exp r - 1 := by linarith [three_le_exp_of_log_three_le hr]
  positivity

/-- Closed-form determinant $\det H(r, \varepsilon) = 2 e^r (e^r - 3) / \varepsilon^6$. -/
theorem logTreeTermHessian_det_eq (r : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.det (logTreeTermHessian r ε) = 2 * Real.exp r * (Real.exp r - 3) / ε ^ 6 := by
  rw [Matrix.det_fin_two, logTreeTermHessian_zero_zero, logTreeTermHessian_zero_one,
    logTreeTermHessian_one_zero, logTreeTermHessian_one_one]
  field_simp [hε]; ring

/-- Nonnegativity of `Matrix.det (logTreeTermHessian r ε)` for $r \ge \log 3$ and
$\varepsilon > 0$ (`app-convex.tex:21`). -/
theorem logTreeTermHessian_det_nonneg {r ε : ℝ} (hr : Real.log 3 ≤ r) (hε : 0 < ε) :
    0 ≤ Matrix.det (logTreeTermHessian r ε) := by
  rw [logTreeTermHessian_det_eq r hε.ne']
  have hexp : 0 ≤ Real.exp r - 3 := sub_nonneg.mpr (three_le_exp_of_log_three_le hr)
  positivity

/-- At the boundary $r = \log 3$, the determinant of `logTreeTermHessian` vanishes. -/
theorem logTreeTermHessian_det_log_three (ε : ℝ) :
    Matrix.det (logTreeTermHessian (Real.log 3) ε) = 0 := by
  by_cases hε : ε = 0
  · subst hε
    simp [Matrix.det_fin_two]
  · rw [logTreeTermHessian_det_eq _ hε, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; ring

/-- Strict positivity of `Matrix.det (logTreeTermHessian r ε)` for $r > \log 3$ and
$\varepsilon > 0$. -/
theorem logTreeTermHessian_det_pos {r ε : ℝ} (hr : Real.log 3 < r) (hε : 0 < ε) :
    0 < Matrix.det (logTreeTermHessian r ε) := by
  rw [logTreeTermHessian_det_eq r hε.ne']
  have hexp : 0 < Real.exp r - 3 := sub_pos.mpr (three_lt_exp_of_log_three_lt hr)
  positivity

/-- Sum-of-squares decomposition of the quadratic form of `logTreeTermHessian`:
$v^\top H(r, \varepsilon) v = \frac{e^r}{\varepsilon^2}(v_0 - \frac{2}{\varepsilon} v_1)^2 +
\frac{2(e^r - 3)}{\varepsilon^4} v_1^2$. -/
theorem logTreeTermHessian_quadForm_eq (r : ℝ) {ε : ℝ} (hε : ε ≠ 0) (v : Fin 2 → ℝ) :
    v 0 * (logTreeTermHessian r ε 0 0 * v 0 + logTreeTermHessian r ε 0 1 * v 1) +
        v 1 * (logTreeTermHessian r ε 1 0 * v 0 + logTreeTermHessian r ε 1 1 * v 1) =
      Real.exp r / ε ^ 2 * (v 0 - 2 / ε * v 1) ^ 2 +
        2 * (Real.exp r - 3) / ε ^ 4 * (v 1) ^ 2 := by
  simp only [logTreeTermHessian_zero_zero, logTreeTermHessian_zero_one,
    logTreeTermHessian_one_zero, logTreeTermHessian_one_one]
  field_simp [hε]; ring

/-- Positive semidefiniteness of the quadratic form of `logTreeTermHessian` on
$\{r \ge \log 3, \varepsilon > 0\}$ (`app-convex.tex:21`). -/
theorem logTreeTermHessian_quadForm_nonneg {r ε : ℝ} (hr : Real.log 3 ≤ r) (hε : 0 < ε)
    (v : Fin 2 → ℝ) :
    0 ≤ v 0 * (logTreeTermHessian r ε 0 0 * v 0 + logTreeTermHessian r ε 0 1 * v 1) +
      v 1 * (logTreeTermHessian r ε 1 0 * v 0 + logTreeTermHessian r ε 1 1 * v 1) := by
  rw [logTreeTermHessian_quadForm_eq r hε.ne' v]
  have hexp : 0 ≤ Real.exp r - 3 := sub_nonneg.mpr (three_le_exp_of_log_three_le hr)
  positivity

private noncomputable def hessianQuad (r ε v₀ v₁ : ℝ) : ℝ :=
  v₀ * (logTreeTermHessian r ε 0 0 * v₀ + logTreeTermHessian r ε 0 1 * v₁) +
    v₁ * (logTreeTermHessian r ε 1 0 * v₀ + logTreeTermHessian r ε 1 1 * v₁)

private lemma hessianQuad_nonneg {r ε : ℝ} (hr : Real.log 3 ≤ r) (hε : 0 < ε) (v₀ v₁ : ℝ) :
    0 ≤ hessianQuad r ε v₀ v₁ := by
  simpa only [hessianQuad, Matrix.cons_val_zero, Matrix.cons_val_one] using
    logTreeTermHessian_quadForm_nonneg hr hε ![v₀, v₁]

private lemma hessianQuad_pos {r ε : ℝ} (hr : Real.log 3 < r) (hε : 0 < ε) {v₀ v₁ : ℝ}
    (hv : v₀ ≠ 0 ∨ v₁ ≠ 0) : 0 < hessianQuad r ε v₀ v₁ := by
  have hq := logTreeTermHessian_quadForm_eq r hε.ne' ![v₀, v₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq
  rw [hessianQuad, hq]
  have hexp : 0 < Real.exp r - 3 := sub_pos.mpr (three_lt_exp_of_log_three_lt hr)
  by_cases hv1 : v₁ = 0
  · have hv0 : v₀ ≠ 0 := hv.resolve_right (not_not.mpr hv1)
    rw [hv1]; simp only [mul_zero, sub_zero]
    have hsq : 0 < v₀ ^ 2 := sq_pos_of_ne_zero hv0
    positivity
  · have hsq1 : 0 < v₁ ^ 2 := sq_pos_of_ne_zero hv1
    linarith [show 0 < 2 * (Real.exp r - 3) / ε ^ 4 * v₁ ^ 2 by positivity,
      show 0 ≤ Real.exp r / ε ^ 2 * (v₀ - 2 / ε * v₁) ^ 2 by positivity]

private lemma seg_pos_of_pos {ε₀ ε₁ t : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 0 < ε₀ + t * (ε₁ - ε₀) := by
  have hcomb : ε₀ + t * (ε₁ - ε₀) = (1 - t) * ε₀ + t * ε₁ := by ring
  rw [hcomb]
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
  · simp [hε₀]
  · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    positivity

private lemma exists_logTreeTermObj_taylor2 (r₀ r₁ : ℝ) {ε₀ ε₁ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ d ∈ Set.Ioo (0 : ℝ) c,
      logTreeTermObj r₁ ε₁ - logTreeTermObj r₀ ε₀ -
          (Real.exp r₀ / ε₀ ^ 2 * (r₁ - r₀) -
            2 * (Real.exp r₀ - 1) / ε₀ ^ 3 * (ε₁ - ε₀)) =
        c * hessianQuad (r₀ + d * (r₁ - r₀)) (ε₀ + d * (ε₁ - ε₀)) (r₁ - r₀) (ε₁ - ε₀) := by
  let dr := r₁ - r₀
  let dε := ε₁ - ε₀
  let rSeg : ℝ → ℝ := fun t ↦ r₀ + t * dr
  let εSeg : ℝ → ℝ := fun t ↦ ε₀ + t * dε
  let g : ℝ → ℝ := fun t ↦ logTreeTermObj (rSeg t) (εSeg t)
  let g' : ℝ → ℝ := fun t ↦
    Real.exp (rSeg t) / (εSeg t) ^ 2 * dr - 2 * (Real.exp (rSeg t) - 1) / (εSeg t) ^ 3 * dε
  let g'' : ℝ → ℝ := fun t ↦ hessianQuad (rSeg t) (εSeg t) dr dε
  have hr_d : ∀ t : ℝ, HasDerivAt rSeg dr t := fun t ↦
    ((hasDerivAt_const t r₀).add ((hasDerivAt_id t).mul_const dr)).congr_deriv (by ring)
  have hε_d : ∀ t : ℝ, HasDerivAt εSeg dε t := fun t ↦
    ((hasDerivAt_const t ε₀).add ((hasDerivAt_id t).mul_const dε)).congr_deriv (by ring)
  have hden2 : ∀ t : ℝ, HasDerivAt (fun s ↦ (εSeg s) ^ 2) (dε * εSeg t + εSeg t * dε) t :=
    fun t ↦ (funext fun s ↦ sq (εSeg s)) ▸ ((hε_d t).mul (hε_d t))
  have hden3 : ∀ t : ℝ, HasDerivAt (fun s ↦ (εSeg s) ^ 3)
      ((dε * εSeg t + εSeg t * dε) * εSeg t + (εSeg t) ^ 2 * dε) t :=
    fun t ↦ (funext fun s ↦ pow_succ (εSeg s) 2) ▸ ((hden2 t).mul (hε_d t))
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hεt : εSeg t ≠ 0 := (seg_pos_of_pos hε₀ hε₁ ht.1 ht.2).ne'
    have hnum : HasDerivAt (fun s ↦ Real.exp (rSeg s) - 1) (Real.exp (rSeg t) * dr) t :=
      ((hr_d t).exp.sub (hasDerivAt_const t 1)).congr_deriv (by ring)
    refine (hnum.div (hden2 t) (pow_ne_zero 2 hεt)).congr_deriv ?_
    simp only [g']; field_simp [hεt]; ring
  have hg'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have hεt : εSeg t ≠ 0 := (seg_pos_of_pos hε₀ hε₁ ht.1 ht.2).ne'
    have hterm1 := ((hr_d t).exp.mul_const dr).div (hden2 t) (pow_ne_zero 2 hεt)
    have hexp1 : HasDerivAt (fun s ↦ Real.exp (rSeg s) - 1) (Real.exp (rSeg t) * dr) t :=
      ((hr_d t).exp.sub (hasDerivAt_const t 1)).congr_deriv (by ring)
    have hterm2 := ((hexp1.const_mul 2).mul_const dε).div (hden3 t) (pow_ne_zero 3 hεt)
    have hdiff := hterm1.sub hterm2
    have hfun_eq : (((fun y ↦ Real.exp (rSeg y) * dr) / fun s ↦ (εSeg s) ^ 2) -
        (fun y ↦ 2 * (Real.exp (rSeg y) - 1) * dε) / fun s ↦ (εSeg s) ^ 3) = g' := by
      funext s; simp only [Pi.sub_apply, Pi.div_apply, g']; ring
    rw [hfun_eq] at hdiff
    refine hdiff.congr_deriv ?_
    simp only [g'', hessianQuad, logTreeTermHessian_zero_zero, logTreeTermHessian_zero_one,
      logTreeTermHessian_one_zero, logTreeTermHessian_one_one]
    field_simp [hεt]; ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc_sub : Set.Icc (0 : ℝ) c ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hc_mem.2.le
  obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope g' g'' hc_mem.1
    (fun t ht ↦ (hg'_deriv t (hc_sub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg'_deriv t (hc_sub (Set.Ioo_subset_Icc_self ht)))
  refine ⟨c, hc_mem, d, hd_mem, ?_⟩
  have hg1 : g 1 = logTreeTermObj r₁ ε₁ := by simp only [g, rSeg, εSeg, dr, dε]; ring_nf
  have hg0 : g 0 = logTreeTermObj r₀ ε₀ := by simp only [g, rSeg, εSeg]; ring_nf
  have hg'0 : g' 0 = Real.exp r₀ / ε₀ ^ 2 * dr - 2 * (Real.exp r₀ - 1) / ε₀ ^ 3 * dε := by
    simp only [g', rSeg, εSeg, zero_mul, add_zero]
  rw [sub_zero, div_one, hg1, hg0] at hc_eq
  rw [sub_zero, eq_div_iff hc_mem.1.ne', hg'0] at hd_eq
  dsimp only [g'', rSeg, εSeg, dr, dε] at hd_eq
  linarith [hc_eq, hd_eq]

/-- First-order subgradient inequality for $\phi(r, \varepsilon) = \frac{e^r - 1}{\varepsilon^2}$
on $\{r \ge \log 3, \varepsilon > 0\}$. -/
theorem logTreeTermObj_ge_linear {r₀ ε₀ r ε : ℝ} (hr₀ : Real.log 3 ≤ r₀) (hε₀ : 0 < ε₀)
    (hr : Real.log 3 ≤ r) (hε : 0 < ε) :
    logTreeTermObj r₀ ε₀ + Real.exp r₀ / ε₀ ^ 2 * (r - r₀) -
        2 * (Real.exp r₀ - 1) / ε₀ ^ 3 * (ε - ε₀) ≤
      logTreeTermObj r ε := by
  obtain ⟨c, hc, d, hd, hrem⟩ := exists_logTreeTermObj_taylor2 r₀ r hε₀ hε
  have hd1 : d < 1 := hd.2.trans hc.2
  have hrd : Real.log 3 ≤ r₀ + d * (r - r₀) := by
    calc
      Real.log 3 = (1 - d) * Real.log 3 + d * Real.log 3 := by ring
      _ ≤ (1 - d) * r₀ + d * r :=
        add_le_add (mul_le_mul_of_nonneg_left hr₀ (sub_nonneg.mpr hd1.le))
          (mul_le_mul_of_nonneg_left hr hd.1.le)
      _ = r₀ + d * (r - r₀) := by ring
  have hq := hessianQuad_nonneg hrd (seg_pos_of_pos hε₀ hε hd.1.le hd1.le) (r - r₀) (ε - ε₀)
  linarith [mul_nonneg hc.1.le hq]

private lemma logTreeTermObj_gt_linear {r₀ ε₀ r ε : ℝ} (hr₀ : Real.log 3 < r₀) (hε₀ : 0 < ε₀)
    (hr : Real.log 3 ≤ r) (hε : 0 < ε) (hne : r ≠ r₀ ∨ ε ≠ ε₀) :
    logTreeTermObj r₀ ε₀ + Real.exp r₀ / ε₀ ^ 2 * (r - r₀) -
        2 * (Real.exp r₀ - 1) / ε₀ ^ 3 * (ε - ε₀) <
      logTreeTermObj r ε := by
  obtain ⟨c, hc, d, hd, hrem⟩ := exists_logTreeTermObj_taylor2 r₀ r hε₀ hε
  have hd1 : d < 1 := hd.2.trans hc.2
  have hrd : Real.log 3 < r₀ + d * (r - r₀) := by
    calc
      Real.log 3 = (1 - d) * Real.log 3 + d * Real.log 3 := by ring
      _ < (1 - d) * r₀ + d * r :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr₀ (sub_pos.mpr hd1))
          (mul_le_mul_of_nonneg_left hr hd.1.le)
      _ = r₀ + d * (r - r₀) := by ring
  have hv_ne : r - r₀ ≠ 0 ∨ ε - ε₀ ≠ 0 := hne.imp sub_ne_zero.mpr sub_ne_zero.mpr
  have hq := hessianQuad_pos hrd (seg_pos_of_pos hε₀ hε hd.1.le hd1.le) hv_ne
  linarith [mul_pos hc.1 hq]

/-- Joint convexity of $\phi(r, \varepsilon) = \frac{e^r - 1}{\varepsilon^2}$ on
$\{(r, \varepsilon) \in \mathbb{R}^2 : r \ge \log 3 \land \varepsilon > 0\}$
(`app-convex.tex:9-22`). -/
theorem convexOn_logTreeTermObj :
    ConvexOn ℝ {p : ℝ × ℝ | Real.log 3 ≤ p.1 ∧ 0 < p.2}
      (fun p ↦ logTreeTermObj p.1 p.2) := by
  have hconv_set : Convex ℝ {p : ℝ × ℝ | Real.log 3 ≤ p.1 ∧ 0 < p.2} := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      calc
        Real.log 3 = a * Real.log 3 + b * Real.log 3 := by linear_combination -Real.log 3 * hab
        _ ≤ a * p.1 + b * q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hq2
      · linarith [mul_pos ha_pos hp2, mul_nonneg hb hq2.le]
  refine ⟨hconv_set, ?_⟩
  rintro p hp q hq a b ha hb hab
  have hm := hconv_set hp hq ha hb hab
  have hmul_p := mul_le_mul_of_nonneg_left (logTreeTermObj_ge_linear hm.1 hm.2 hp.1 hp.2) ha
  have hmul_q := mul_le_mul_of_nonneg_left (logTreeTermObj_ge_linear hm.1 hm.2 hq.1 hq.2) hb
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hmul_p hmul_q ⊢
  set g1 := Real.exp (a * p.1 + b * q.1) / (a * p.2 + b * q.2) ^ 2
  set g2 := 2 * (Real.exp (a * p.1 + b * q.1) - 1) / (a * p.2 + b * q.2) ^ 3
  set fm := logTreeTermObj (a * p.1 + b * q.1) (a * p.2 + b * q.2)
  have hcomb :
      a * (fm + g1 * (p.1 - (a * p.1 + b * q.1)) - g2 * (p.2 - (a * p.2 + b * q.2))) +
        b * (fm + g1 * (q.1 - (a * p.1 + b * q.1)) - g2 * (q.2 - (a * p.2 + b * q.2))) = fm := by
    calc
      _ = (a + b) * fm + g1 * ((1 - (a + b)) * (a * p.1 + b * q.1)) -
            g2 * ((1 - (a + b)) * (a * p.2 + b * q.2)) := by ring
      _ = fm := by rw [hab]; ring
  linarith

/-- Joint convexity of $\Phi(\mathbf{r}, \boldsymbol{\varepsilon}) =
\sum_{i=0}^{h-1} \frac{e^{r_i} - 1}{\varepsilon_i^2}$ on
$\{(\mathbf{r}, \boldsymbol{\varepsilon}) : \forall i,\, r_i \ge \log 3 \land \varepsilon_i > 0\}$
(`app-convex.tex:3-13`). -/
theorem convexOn_logTreeSumObj (h : ℕ) :
    ConvexOn ℝ
      {p : (Fin h → ℝ) × (Fin h → ℝ) |
        (∀ i : Fin h, Real.log 3 ≤ p.1 i) ∧ (∀ i : Fin h, 0 < p.2 i)}
      (fun p ↦ logTreeSumObj p.1 p.2) := by
  have hterm := convexOn_logTreeTermObj
  refine ⟨?_, ?_⟩
  · rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    exact ⟨fun i ↦ (@hterm.1 (p.1 i, p.2 i) ⟨hp1 i, hp2 i⟩ (q.1 i, q.2 i) ⟨hq1 i, hq2 i⟩
        a b ha hb hab).1,
      fun i ↦ (@hterm.1 (p.1 i, p.2 i) ⟨hp1 i, hp2 i⟩ (q.1 i, q.2 i) ⟨hq1 i, hq2 i⟩
        a b ha hb hab).2⟩
  · rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    simp only [logTreeSumObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      @hterm.2 (p.1 i, p.2 i) ⟨hp1 i, hp2 i⟩ (q.1 i, q.2 i) ⟨hq1 i, hq2 i⟩ a b ha hb hab

end LogConvexity

/-! ### Fixed-Height Joint Optimization for Branching Factors at Least Three -/

section FixedHeightOptimization

/-- Optimal squared $\ell_2$-error $E_2^{\mathrm{OPT}}$ for a fixed tree height $h = m - 1$ over
branching factors $n_i \ge 3$ (`l2-opt.tex:209`):
$\frac{4 K h^3}{N^2 \varepsilon_{\mathrm{Total}}^2} (K^{1/h} - 1)$. -/
noncomputable def fixedHeightOptTreeSqL2 (K N εTotal : ℝ) (h : ℕ) : ℝ :=
  4 * K * (h : ℝ) ^ 3 / (N ^ 2 * εTotal ^ 2) * (K ^ ((1 : ℝ) / (h : ℝ)) - 1)

/-- Unfolding formula for `fixedHeightOptTreeSqL2`. -/
lemma fixedHeightOptTreeSqL2_def (K N εTotal : ℝ) (h : ℕ) :
    fixedHeightOptTreeSqL2 K N εTotal h =
      4 * K * (h : ℝ) ^ 3 / (N ^ 2 * εTotal ^ 2) * (K ^ ((1 : ℝ) / (h : ℝ)) - 1) := rfl

@[simp] lemma fixedHeightOptTreeSqL2_apply (K N εTotal : ℝ) (h : ℕ) :
    fixedHeightOptTreeSqL2 K N εTotal h =
      4 * K * (h : ℝ) ^ 3 / (N ^ 2 * εTotal ^ 2) * (K ^ ((1 : ℝ) / (h : ℝ)) - 1) := rfl

/-- Logarithmic reformulation of `fixedHeightOptTreeSqL2` (`l2-opt.tex:210`): for $h > 0$ and
$K > 1$ with $\beta = K^{1/h}$,
$E_2^{\mathrm{OPT}} = \frac{4 K (\log K)^3}{N^2 \varepsilon_{\mathrm{Total}}^2} \cdot
\frac{\beta - 1}{(\log \beta)^3}$. -/
theorem fixedHeightOptTreeSqL2_eq_log_form {h : ℕ} (hh : 0 < h) {K : ℝ} (hK : 1 < K)
    (N εTotal : ℝ) :
    let β := K ^ ((1 : ℝ) / (h : ℝ))
    fixedHeightOptTreeSqL2 K N εTotal h =
      4 * K * (Real.log K) ^ 3 / (N ^ 2 * εTotal ^ 2) * ((β - 1) / (Real.log β) ^ 3) := by
  dsimp only
  set β := K ^ ((1 : ℝ) / (h : ℝ))
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hlogK : Real.log K ≠ 0 := (Real.log_pos hK).ne'
  have hlogβ : Real.log β = (1 : ℝ) / (h : ℝ) * Real.log K :=
    Real.log_rpow (zero_lt_one.trans hK) _
  have hcube : (Real.log K) ^ 3 / (Real.log β) ^ 3 = (h : ℝ) ^ 3 := by
    rw [hlogβ]; field_simp [hh0, hlogK]
  rw [fixedHeightOptTreeSqL2_def, ← hcube]
  ring

/-- Fixed-height joint optimality theorem (`\label{thm:e2treeopt2}`, `l2-opt.tex:201-231`):
for $h > 0$, $N > 0$, $\varepsilon_{\mathrm{Total}} > 0$, and $K \ge 3^h$, setting
$\beta = K^{1/h}$ and $\widehat{\varepsilon} = \varepsilon_{\mathrm{Total}} / h$ yields an
admissible pair with $\beta \ge 3$ achieving `fixedHeightOptTreeSqL2 K N εTotal h` (and its
logarithmic form), and uniquely minimizes `treeSqL2Formula K N n ε` over all $(n, \varepsilon)$
satisfying $n_i \ge 3$, $\prod_i n_i = K$, $\varepsilon_i > 0$, and
$\sum_i \varepsilon_i = \varepsilon_{\mathrm{Total}}$. -/
theorem treeSqL2Formula_min_ge_three {h : ℕ} (hh : 0 < h)
    {K N εTotal : ℝ} (hK : (3 : ℝ) ^ h ≤ K) (hN : 0 < N) (hεTotal : 0 < εTotal)
    {n ε : Fin h → ℝ} (hn : ∀ i : Fin h, 3 ≤ n i) (hProd : ∏ i : Fin h, n i = K)
    (hε : ∀ i : Fin h, 0 < ε i) (hSum : ∑ i : Fin h, ε i = εTotal) :
    let β := K ^ ((1 : ℝ) / (h : ℝ))
    let εHat := εTotal / (h : ℝ)
    (3 ≤ β ∧ (∏ _ : Fin h, β) = K ∧ 0 < εHat ∧ (∑ _ : Fin h, εHat) = εTotal) ∧
      treeSqL2Formula K N (fun _ : Fin h ↦ β) (fun _ : Fin h ↦ εHat) =
        fixedHeightOptTreeSqL2 K N εTotal h ∧
      fixedHeightOptTreeSqL2 K N εTotal h ≤ treeSqL2Formula K N n ε ∧
      (treeSqL2Formula K N n ε = fixedHeightOptTreeSqL2 K N εTotal h ↔
        (∀ i : Fin h, n i = β) ∧ (∀ i : Fin h, ε i = εHat)) ∧
      fixedHeightOptTreeSqL2 K N εTotal h =
        4 * K * (Real.log K) ^ 3 / (N ^ 2 * εTotal ^ 2) * ((β - 1) / (Real.log β) ^ 3) := by
  dsimp only
  set β := K ^ ((1 : ℝ) / (h : ℝ))
  set εHat := εTotal / (h : ℝ)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hh0 : (h : ℝ) ≠ 0 := hh_pos.ne'
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ h := pow_pos (by norm_num) h
  have hK_pos : 0 < K := h3pow_pos.trans_le hK
  have hK_gt_one : 1 < K := by
    have h3_ge : (3 : ℝ) ≤ (3 : ℝ) ^ h := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_of_lt hh)
    linarith
  have hβ_ge_3 : 3 ≤ β := by
    have h1 := Real.rpow_le_rpow h3pow_pos.le hK (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (h : ℝ))
    rwa [pow_rpow_inv_nat (by norm_num : (0 : ℝ) ≤ 3) hh] at h1
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hβ_ge_3
  have hβ_prod : (∏ _ : Fin h, β) = K := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact rpow_inv_nat_pow hK_pos.le hh
  have hεHat_pos : 0 < εHat := div_pos hεTotal hh_pos
  have hεHat_sum : (∑ _ : Fin h, εHat) = εTotal := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ εTotal hh0
  have hval : treeSqL2Formula K N (fun _ : Fin h ↦ β) (fun _ : Fin h ↦ εHat) =
      fixedHeightOptTreeSqL2 K N εTotal h := by
    rw [treeSqL2Formula_def, fixedHeightOptTreeSqL2_def, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [β, εHat]; field_simp [hh0, hN.ne', hεTotal.ne']
  have hn_pos : ∀ i : Fin h, 0 < n i := fun i ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (hn i)
  have hr0 : Real.log 3 ≤ Real.log β := Real.log_le_log (by norm_num) hβ_ge_3
  have hri : ∀ i : Fin h, Real.log 3 ≤ Real.log (n i) :=
    fun i ↦ Real.log_le_log (by norm_num) (hn i)
  have hsum_r : ∑ i : Fin h, (Real.log (n i) - Real.log β) = 0 := by
    rw [Finset.sum_sub_distrib, ← Real.log_prod (fun i _ ↦ (hn_pos i).ne'), hProd,
      ← Real.log_prod (fun _ _ ↦ hβ_pos.ne'), hβ_prod, sub_self]
  have hsum_ε : ∑ i : Fin h, (ε i - εHat) = 0 := by
    rw [Finset.sum_sub_distrib, hSum, hεHat_sum, sub_self]
  have hlin_sum :
      ∑ i : Fin h,
        (logTreeTermObj (Real.log β) εHat +
          Real.exp (Real.log β) / εHat ^ 2 * (Real.log (n i) - Real.log β) -
          2 * (Real.exp (Real.log β) - 1) / εHat ^ 3 * (ε i - εHat)) =
        ∑ _ : Fin h, (β - 1) / εHat ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_r, hsum_ε, mul_zero, mul_zero, add_zero, sub_zero]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [logTreeTermObj_def, Real.exp_log hβ_pos]
  have hobj_i : ∀ i : Fin h, logTreeTermObj (Real.log (n i)) (ε i) = (n i - 1) / (ε i) ^ 2 :=
    fun i ↦ by rw [logTreeTermObj_def, Real.exp_log (hn_pos i)]
  have hle : fixedHeightOptTreeSqL2 K N εTotal h ≤ treeSqL2Formula K N n ε := by
    rw [← hval, treeSqL2Formula_def, treeSqL2Formula_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← hlin_sum]; simp_rw [← hobj_i]
    exact Finset.sum_le_sum fun i _ ↦ logTreeTermObj_ge_linear hr0 hεHat_pos (hri i) (hε i)
  have heq_iff :
      treeSqL2Formula K N n ε = fixedHeightOptTreeSqL2 K N εTotal h ↔
        (∀ i : Fin h, n i = β) ∧ (∀ i : Fin h, ε i = εHat) := by
    refine ⟨fun hEq ↦ ?_, fun ⟨hn_eq, hε_eq⟩ ↦ by rw [funext hn_eq, funext hε_eq, hval]⟩
    rcases eq_or_lt_of_le hK with hK_eq | hK_gt
    · have hβ_eq_3 : β = 3 := by
        simp only [β, ← hK_eq]; exact pow_rpow_inv_nat (by norm_num : (0 : ℝ) ≤ 3) hh
      have hn_eq_3 : ∀ i : Fin h, n i = 3 := fun i ↦ by
        by_contra hne3
        have hlog_lt := Real.log_lt_log (by norm_num) (lt_of_le_of_ne (hn i) (Ne.symm hne3))
        have hsum_pos : 0 < ∑ j : Fin h, (Real.log (n j) - Real.log β) :=
          Finset.sum_pos' (fun j _ ↦ by rw [hβ_eq_3]; linarith [hri j])
            ⟨i, Finset.mem_univ i, by rw [hβ_eq_3]; linarith⟩
        linarith [hsum_r]
      have hn_fun : n = fun _ : Fin h ↦ β := funext fun i ↦ by rw [hn_eq_3 i, hβ_eq_3]
      have hn_gt1 : ∀ _ : Fin h, 1 < β := fun _ ↦ by linarith [hβ_ge_3]
      have hOpt_unif : optimalBudgetsGivenBranching εTotal (fun _ : Fin h ↦ β) =
          fun _ : Fin h ↦ εHat := by
        funext i
        rw [optimalBudgetsGivenBranching_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hc_ne := (Real.rpow_pos_of_pos (by linarith : 0 < β - 1) ((1 : ℝ) / 3)).ne'
        simp only [εHat]; field_simp [hh0, hc_ne]
      rw [hn_fun, ← hval, ← hOpt_unif] at hEq
      have hε_fun := (treeSqL2Formula_optimalBudgetsGivenBranching_eq_iff hh hK_pos hN hεTotal
        hn_gt1 hε hSum).mp hEq
      rw [hOpt_unif] at hε_fun
      exact ⟨fun i ↦ by rw [hn_eq_3 i, hβ_eq_3], fun i ↦ congr_fun hε_fun i⟩
    · have hβ_gt_3 : 3 < β := by
        have h1 := Real.rpow_lt_rpow h3pow_pos.le hK_gt (by positivity : 0 < (1 : ℝ) / (h : ℝ))
        rwa [pow_rpow_inv_nat (by norm_num : (0 : ℝ) ≤ 3) hh] at h1
      have hr0_gt : Real.log 3 < Real.log β := Real.log_lt_log (by norm_num) hβ_gt_3
      by_contra hnot
      have hex : ∃ i : Fin h, n i ≠ β ∨ ε i ≠ εHat := by
        by_contra hall_eq; push Not at hall_eq
        exact hnot ⟨fun i ↦ (hall_eq i).1, fun i ↦ (hall_eq i).2⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hlog_ne : Real.log (n i₀) ≠ Real.log β ∨ ε i₀ ≠ εHat :=
        hi₀.imp_left fun hni hlog_eq ↦ hni (Real.log_injOn_pos (hn_pos i₀) hβ_pos hlog_eq)
      have hstrict_sum :
          ∑ _ : Fin h, (β - 1) / εHat ^ 2 < ∑ i : Fin h, (n i - 1) / (ε i) ^ 2 := by
        rw [← hlin_sum]; simp_rw [← hobj_i]
        exact Finset.sum_lt_sum
          (fun i _ ↦ logTreeTermObj_ge_linear hr0 hεHat_pos (hri i) (hε i))
          ⟨i₀, Finset.mem_univ i₀,
            logTreeTermObj_gt_linear hr0_gt hεHat_pos (hri i₀) (hε i₀) hlog_ne⟩
      have hlt_obj : fixedHeightOptTreeSqL2 K N εTotal h < treeSqL2Formula K N n ε := by
        rw [← hval, treeSqL2Formula_def, treeSqL2Formula_def]
        exact mul_lt_mul_of_pos_left hstrict_sum (by positivity)
      linarith
  exact ⟨⟨hβ_ge_3, hβ_prod, hεHat_pos, hεHat_sum⟩, hval, hle, heq_iff,
    fixedHeightOptTreeSqL2_eq_log_form hh hK_gt_one N εTotal⟩

end FixedHeightOptimization

end Papers.arxiv_2409_18573
