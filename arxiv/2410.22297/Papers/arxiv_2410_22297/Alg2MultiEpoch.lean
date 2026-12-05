/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.Alg2SemiShuffling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity

/-!
# Algorithm 2: Multi-Epoch Full-Shuffling Convergence (Section 4(b) & Supp. Doc. C.3)

Formalizes the Lyapunov descent and multi-epoch ($S \ge 1$) convergence theorems for the
**full-shuffling variant** of **Algorithm 2** (`alg:SGM2`, combining $S$-epoch lower-level
shuffling gradient ascent `\eqref{eq:SGM4lower_prob}` with upper-level shuffling gradient descent
`\eqref{eq:SGM4upper_prob}`) of Tran-Dinh, Tran, and Nguyen, *"Shuffling Gradient-Based Methods
for Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0).

## Main declarations

- **Automatic `AssumptionA4` & lower-level optimal gradient bounds**:
  `MinimaxProblem.assumptionA4_of_h_zero`, `MinimaxProblem.assumptionA4_of_lipschitz`,
  `MinimaxProblem.norm_gradUAvg_u0Star_sq_le`.
- **Geometric sum & contraction helpers**:
  `alg2CS_le_of_muH_pos`, `alg2CS_le_of_muh_pos`,
  `full_contraction_of_muH_pos`, `full_contraction_of_muh_pos`.
- **One-epoch full-shuffling Lyapunov bound (`le:SGM2_keybound_for_full_shuffling`)**:
  `MinimaxProblem.alg2Full_lyapunov_step`.
- **Strong concavity of $\mathcal{H}_i$ (`th:SGM2_full_shuffling_main_result1_supp`,
  `th:SGM2_full_shuffling_main_result1`)**:
  `MinimaxProblem.alg2Full_convergence_muH_supp`, `MinimaxProblem.alg2Full_convergence_muH`,
  `MinimaxProblem.alg2Full_convergence_muH_h_zero`, `MinimaxProblem.alg2Full_kkt_complexity_muH`.
- **Strong convexity of $h$ (`th:SGM2_full_shuffling_main_result2`)**:
  `MinimaxProblem.alg2Full_convergence_muh_supp`, `MinimaxProblem.alg2Full_convergence_muh`,
  `MinimaxProblem.alg2Full_kkt_complexity_muh`.

## Source correspondence

- `sections/SGM_main_paper_alg2.tex`: `th:SGM2_full_shuffling_main_result1`,
  `th:SGM2_full_shuffling_main_result2`, remark on `as:A4` when $h = 0$ (line 161).
- `suppdocs/SGM_supp_docs_part3.tex`: `le:SGM2_keybound_for_full_shuffling`,
  `th:SGM2_full_shuffling_main_result1_supp`, proof of `th:SGM2_full_shuffling_main_result2`.

## Formalization notes

See `Papers/arxiv_2410_22297/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2410_22297/Counterexamples.lean`:
- In `le:SGM2_keybound_for_full_shuffling`, `th:SGM2_full_shuffling_main_result1_supp`, and
  `th:SGM2_full_shuffling_main_result2`, the lower-level shuffling variance term from
  `le:SGM2_key_bounds_for_ut2` involves $\|\nabla_u \mathcal{H}(\widetilde{w}_{t-1},
  u_0^*(\widetilde{w}_{t-1}))\|^2$ rather than $\|\nabla\Phi_0(\widetilde{w}_{t-1})\|^2$. When
  $h = 0$ this gradient vanishes identically (`assumptionA4_of_h_zero`); for general nonsmooth
  $h \ne 0$, it is bounded by $\hat{\Lambda}_1$ under `AssumptionA4` (since
  $\widehat{\mathcal{G}}_{\hat{\eta}}(w, u_0^*(w)) = 0$).
- In `\eqref{eq:SGM2_full_shuffling_para_cond1_s2b}`, $\bar{\eta}$ uses $\sqrt{2\Lambda_0(3\Theta_w
  + 1)}$ (matching line 930 of the proof rather than $\sqrt{2\Lambda_0(\Theta_w + 1)}$), $S$ uses
  ceiling/lower bound $S \cdot \mu_H \hat{\eta} \ge \ln(7/2)$ (or $S \cdot \mu_h \hat{\eta} \ge
  \ln(7/2)$), and $L_u \hat{\eta} \le n$ guarantees nonnegativity of the dropped Bregman term in
  `le:SGM2_key_bounds_for_ut2`.
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

private lemma one_sub_mul_geom_sum (a : ℝ) (k : ℕ) :
    (1 - a) * ∑ j ∈ Finset.range k, a ^ j = 1 - a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Geometric sum bound for $C_S$ when $\mu_H > 0$ (`SGM_supp_docs_part3.tex` line 889):
if $0 < n$, $0 \le \mu_h$, $0 < \mu_H$, $0 < \hat{\eta}$, and $\mu_H \hat{\eta} \le n$, then
$C_S \le \frac{n}{\mu_H \hat{\eta}}$. -/
theorem alg2CS_le_of_muH_pos {n S : ℕ} {μh μH : ℝ} {ηHat : ℝ≥0}
    (hn : 0 < n) (hμh0 : 0 ≤ μh) (hμH : 0 < μH) (hηHat : 0 < ηHat)
    (hstep : μH * (ηHat : ℝ) ≤ n) :
    alg2CS n μh μH ηHat S ≤ (n : ℝ) / (μH * (ηHat : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hη_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  set d : ℝ := 1 / (1 + 2 * μh * (ηHat : ℝ))
  set a : ℝ := 1 - μH * (ηHat : ℝ) / n
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp only [d]
    rw [div_le_one (by positivity)]
    linarith [mul_nonneg hμh0 hη_pos.le]
  have ha0 : 0 ≤ a := by
    dsimp only [a]; rw [sub_nonneg, div_le_one hn_pos]; exact hstep
  have h1ma_pos : 0 < 1 - a := by
    dsimp only [a]; rw [sub_sub_cancel]; positivity
  have hj_le : ∑ j : Fin n, d * a ^ (j : ℕ) ≤ ∑ j ∈ Finset.range n, a ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ a ^ j) n]
    exact Finset.sum_le_sum fun j _ ↦
      (mul_le_mul_of_nonneg_right hd1 (pow_nonneg ha0 _)).trans_eq (one_mul _)
  have hs_le : ∑ s : Fin S, d ^ (s : ℕ) * a ^ (n * (s : ℕ)) ≤
      ∑ s ∈ Finset.range S, (a ^ n) ^ s := by
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ (a ^ n) ^ s) S]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hd0 hd1)
      (pow_nonneg (pow_nonneg ha0 n) _)).trans_eq (one_mul _)
  have hcs_le : alg2CS n μh μH ηHat S ≤
      (∑ j ∈ Finset.range n, a ^ j) * ∑ s ∈ Finset.range S, (a ^ n) ^ s := by
    rw [alg2CS_apply]
    exact mul_le_mul hj_le hs_le
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hd0 _) (pow_nonneg ha0 _))
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg ha0 _)
  have hprod_eq : (1 - a) *
      ((∑ j ∈ Finset.range n, a ^ j) * ∑ s ∈ Finset.range S, (a ^ n) ^ s) =
      1 - (a ^ n) ^ S := by
    calc (1 - a) * ((∑ j ∈ Finset.range n, a ^ j) * ∑ s ∈ Finset.range S, (a ^ n) ^ s)
        = ((1 - a) * ∑ j ∈ Finset.range n, a ^ j) * ∑ s ∈ Finset.range S, (a ^ n) ^ s := by ring
      _ = (1 - a ^ n) * ∑ s ∈ Finset.range S, (a ^ n) ^ s := by rw [one_sub_mul_geom_sum]
      _ = 1 - (a ^ n) ^ S := one_sub_mul_geom_sum (a ^ n) S
  have hprod_le : (1 - a) * alg2CS n μh μH ηHat S ≤ 1 := by
    calc (1 - a) * alg2CS n μh μH ηHat S
        ≤ (1 - a) * ((∑ j ∈ Finset.range n, a ^ j) * ∑ s ∈ Finset.range S, (a ^ n) ^ s) :=
          mul_le_mul_of_nonneg_left hcs_le h1ma_pos.le
      _ = 1 - (a ^ n) ^ S := hprod_eq
      _ ≤ 1 := sub_le_self 1 (pow_nonneg (pow_nonneg ha0 n) S)
  have hdiv := (le_div_iff₀' h1ma_pos).mpr hprod_le
  have hrhs : 1 / (1 - a) = (n : ℝ) / (μH * (ηHat : ℝ)) := by
    dsimp only [a]
    rw [sub_sub_cancel, one_div_div]
  exact hdiv.trans_eq hrhs

/-- Geometric sum bound for $C_S$ when $\mu_h > 0$ (repairing the missing factor $n$ in
`SGM_supp_docs_part3.tex` line 979 so $(L_u^3 / n) C_S \le L_u^3 / (2\mu_h \hat{\eta})$):
if $0 < \mu_h$, $0 \le \mu_H$, $0 < \hat{\eta}$, and $\mu_H \hat{\eta} \le n$, then
$C_S \le \frac{n}{2\mu_h \hat{\eta}}$. -/
theorem alg2CS_le_of_muh_pos {n S : ℕ} {μh μH : ℝ} {ηHat : ℝ≥0}
    (hμh : 0 < μh) (hμH0 : 0 ≤ μH) (hηHat : 0 < ηHat)
    (hstep : μH * (ηHat : ℝ) ≤ n) :
    alg2CS n μh μH ηHat S ≤ (n : ℝ) / (2 * μh * (ηHat : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [alg2CS_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hη_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  set d : ℝ := 1 / (1 + 2 * μh * (ηHat : ℝ))
  set a : ℝ := 1 - μH * (ηHat : ℝ) / n
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have ha0 : 0 ≤ a := by
    dsimp only [a]; rw [sub_nonneg, div_le_one hn_pos]; exact hstep
  have ha1 : a ≤ 1 := sub_le_self 1 (div_nonneg (mul_nonneg hμH0 hη_pos.le) hn_pos.le)
  have hj_le : ∑ j : Fin n, d * a ^ (j : ℕ) ≤ (n : ℝ) * d := by
    calc ∑ j : Fin n, d * a ^ (j : ℕ)
        ≤ ∑ _j : Fin n, d * 1 := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (pow_le_one₀ ha0 ha1) hd_pos.le
      _ = (n : ℝ) * d := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hs_le : ∑ s : Fin S, d ^ (s : ℕ) * a ^ (n * (s : ℕ)) ≤
      ∑ s ∈ Finset.range S, d ^ s := by
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ d ^ s) S]
    exact Finset.sum_le_sum fun s _ ↦
      (mul_le_mul_of_nonneg_left (pow_le_one₀ ha0 ha1) (pow_nonneg hd_pos.le _)).trans_eq
        (mul_one _)
  have h1md_eq : 1 - d = 2 * μh * (ηHat : ℝ) * d := by
    dsimp only [d]
    have hden_ne : 1 + 2 * μh * (ηHat : ℝ) ≠ 0 := by positivity
    field_simp [hden_ne]; ring
  have hgeom : 2 * μh * (ηHat : ℝ) * (d * ∑ s ∈ Finset.range S, d ^ s) ≤ 1 := by
    calc 2 * μh * (ηHat : ℝ) * (d * ∑ s ∈ Finset.range S, d ^ s)
        = (1 - d) * ∑ s ∈ Finset.range S, d ^ s := by rw [h1md_eq]; ring
      _ = 1 - d ^ S := one_sub_mul_geom_sum d S
      _ ≤ 1 := sub_le_self 1 (pow_nonneg hd_pos.le S)
  have hd_sum : d * ∑ s ∈ Finset.range S, d ^ s ≤ 1 / (2 * μh * (ηHat : ℝ)) :=
    (le_div_iff₀' (by positivity)).mpr hgeom
  calc alg2CS n μh μH ηHat S
      ≤ ((n : ℝ) * d) * ∑ s ∈ Finset.range S, d ^ s := by
        rw [alg2CS_apply]
        exact mul_le_mul hj_le hs_le
          (Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hd_pos.le _) (pow_nonneg ha0 _))
          (by positivity)
    _ = (n : ℝ) * (d * ∑ s ∈ Finset.range S, d ^ s) := by ring
    _ ≤ (n : ℝ) * (1 / (2 * μh * (ηHat : ℝ))) := mul_le_mul_of_nonneg_left hd_sum hn_pos.le
    _ = (n : ℝ) / (2 * μh * (ηHat : ℝ)) := by ring

/-- Lower-level shuffling contraction when $\mu_H > 0$ (`SGM_supp_docs_part3.tex` lines 914–925):
if $S \cdot \mu_H \hat{\eta} \ge \ln(7/2)$ and $K \le 7/2$, then
$\frac{1}{(1 + 2\mu_h \hat{\eta})^S}\bigl(1 - \frac{\mu_H\hat{\eta}}{n}\bigr)^{n S} K \le 1$. -/
theorem full_contraction_of_muH_pos {n S : ℕ} {μh μH K : ℝ} {ηHat : ℝ≥0}
    (hn : 0 < n) (hμh0 : 0 ≤ μh) (hstep : μH * (ηHat : ℝ) ≤ n)
    (hK0 : 0 ≤ K) (hK_ub : K ≤ 7 / 2)
    (hS : Real.log (7 / 2) ≤ (S : ℝ) * μH * (ηHat : ℝ)) :
    (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
      (1 - μH * (ηHat : ℝ) / n) ^ (n * S) * K ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set x : ℝ := μH * (ηHat : ℝ) / n
  have hx1 : 0 ≤ 1 - x := by
    dsimp only [x]; rw [sub_nonneg, div_le_one hn_pos]; exact hstep
  have hexp1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpow : (1 - x) ^ (n * S) ≤ Real.exp (-(S : ℝ) * μH * (ηHat : ℝ)) := by
    calc (1 - x) ^ (n * S)
        ≤ (Real.exp (-x)) ^ (n * S) := pow_le_pow_left₀ hx1 hexp1 (n * S)
      _ = Real.exp (((n * S : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) (n * S)).symm
      _ = Real.exp (-(S : ℝ) * μH * (ηHat : ℝ)) := by
          congr 1; dsimp only [x]; push_cast; field_simp [hn0]
  have hexp_ub : Real.exp (-(S : ℝ) * μH * (ηHat : ℝ)) ≤ 2 / 7 := by
    have hlog : -(S : ℝ) * μH * (ηHat : ℝ) ≤ Real.log (2 / 7) := by
      have hid : Real.log ((2 : ℝ) / 7) = -Real.log (7 / 2) := by
        rw [show ((2 : ℝ) / 7) = ((7 : ℝ) / 2)⁻¹ by norm_num, Real.log_inv]
      linarith
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by norm_num))
  have hd1 : (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S ≤ 1 :=
    pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [mul_nonneg hμh0 (NNReal.coe_nonneg ηHat)]))
  have ha_le : (1 - x) ^ (n * S) ≤ 2 / 7 := hpow.trans hexp_ub
  calc (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S * (1 - x) ^ (n * S) * K
      ≤ 1 * (2 / 7) * (7 / 2) := by
        refine mul_le_mul (mul_le_mul hd1 ha_le (pow_nonneg hx1 _) zero_le_one) hK_ub hK0 ?_
        norm_num
    _ = 1 := by norm_num

private lemma exp_five_quarters_le_seven_halves : Real.exp (5 / 4) ≤ 7 / 2 := by
  have h1 : (255 / 256 : ℝ) ≤ Real.exp (-(1 / 256 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 256 : ℝ))]
  have h2 : (255 / 256 : ℝ) * Real.exp (1 / 256) ≤ 1 := by
    calc (255 / 256 : ℝ) * Real.exp (1 / 256)
        ≤ Real.exp (-(1 / 256 : ℝ)) * Real.exp (1 / 256) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(1 / 256 : ℝ) + 1 / 256) := (Real.exp_add _ _).symm
      _ = 1 := by norm_num
  have h3 : Real.exp (1 / 256) ≤ 256 / 255 := by linarith
  have hp1 : (256 / 255 : ℝ) ^ 5 ≤ 258 / 253 := by norm_num
  have hp2 : (256 / 255 : ℝ) ^ 40 ≤ 69 / 59 := by
    rw [show (40 : ℕ) = 5 * 8 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) hp1 8).trans (by norm_num)
  have hp3 : (256 / 255 : ℝ) ^ 320 ≤ 7 / 2 := by
    rw [show (320 : ℕ) = 40 * 8 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) hp2 8).trans (by norm_num)
  calc Real.exp (5 / 4)
      = Real.exp ((320 : ℕ) * (1 / 256 : ℝ)) := by norm_num
    _ = (Real.exp (1 / 256)) ^ 320 := Real.exp_nat_mul (1 / 256) 320
    _ ≤ (256 / 255 : ℝ) ^ 320 := pow_le_pow_left₀ (Real.exp_pos _).le h3 320
    _ ≤ 7 / 2 := hp3

/-- Lower-level shuffling contraction when $\mu_h > 0$ (`SGM_supp_docs_part3.tex` lines 996–1000,
proved unconditionally for all $\mu_h \hat{\eta} > 0$ without requiring $\mu_h \hat{\eta} \le 1/2$):
if $S \cdot \mu_h \hat{\eta} \ge \ln(7/2)$ and $K \le 7/2$, then
$\frac{1}{(1 + 2\mu_h \hat{\eta})^S}\bigl(1 - \frac{\mu_H\hat{\eta}}{n}\bigr)^{n S} K \le 1$. -/
theorem full_contraction_of_muh_pos {n S : ℕ} {μh μH K : ℝ} {ηHat : ℝ≥0}
    (hn : 0 < n) (hμh : 0 < μh) (hμH0 : 0 ≤ μH) (hηHat : 0 < ηHat)
    (hstep : μH * (ηHat : ℝ) ≤ n)
    (hK0 : 0 ≤ K) (hK_ub : K ≤ 7 / 2)
    (hS : Real.log (7 / 2) ≤ (S : ℝ) * μh * (ηHat : ℝ)) :
    (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
      (1 - μH * (ηHat : ℝ) / n) ^ (n * S) * K ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hη_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  set x : ℝ := μh * (ηHat : ℝ)
  have hx_pos : 0 < x := mul_pos hμh hη_pos
  have hlog_pos : 0 < Real.log (7 / 2) := Real.log_pos (by norm_num)
  have hS_pos : 1 ≤ S := by
    by_contra hS0
    have h0 : S = 0 := by omega
    subst h0
    simp only [Nat.cast_zero, zero_mul] at hS
    linarith
  have hpow_lb : (7 : ℝ) / 2 ≤ (1 + 2 * x) ^ S := by
    rcases le_or_gt x (5 / 4) with hx_le | hx_gt
    · have hexp_le : Real.exp x ≤ 1 + 2 * x := by
        set θ : ℝ := (4 / 5) * x
        have hθ0 : 0 ≤ θ := by positivity
        have hθ1 : 0 ≤ 1 - θ := by dsimp only [θ]; linarith
        have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (5 / 4 : ℝ))
          hθ1 hθ0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
        have hx_eq : θ * (5 / 4 : ℝ) = x := by dsimp only [θ]; ring
        rw [hx_eq] at hconv
        have h54 := exp_five_quarters_le_seven_halves
        have hmul := mul_le_mul_of_nonneg_left h54 hθ0
        dsimp only [θ] at hconv hmul
        linarith
      calc (7 : ℝ) / 2
          = Real.exp (Real.log (7 / 2)) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((S : ℝ) * x) := Real.exp_le_exp.mpr (by dsimp only [x]; linarith)
        _ = (Real.exp x) ^ S := Real.exp_nat_mul x S
        _ ≤ (1 + 2 * x) ^ S := pow_le_pow_left₀ (Real.exp_pos x).le hexp_le S
    · calc (7 : ℝ) / 2
          ≤ (1 + 2 * x) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (1 + 2 * x) ^ S := pow_le_pow_right₀ (by linarith) hS_pos
  have hd_le : (1 / (1 + 2 * x)) ^ S ≤ 2 / 7 := by
    rw [one_div_pow, div_le_div_iff₀ (pow_pos (by positivity) S) (by norm_num)]
    linarith
  have ha0 : 0 ≤ 1 - μH * (ηHat : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn_pos]; exact hstep
  have ha1 : (1 - μH * (ηHat : ℝ) / n) ^ (n * S) ≤ 1 :=
    pow_le_one₀ ha0 (sub_le_self 1 (div_nonneg (mul_nonneg hμH0 hη_pos.le) hn_pos.le))
  have hx2 : 2 * μh * (ηHat : ℝ) = 2 * x := by dsimp only [x]; ring
  rw [hx2]
  calc (1 / (1 + 2 * x)) ^ S * (1 - μH * (ηHat : ℝ) / n) ^ (n * S) * K
      ≤ (2 / 7) * 1 * (7 / 2) := by
        refine mul_le_mul (mul_le_mul hd_le ha1 (pow_nonneg ha0 _) (by norm_num)) hK_ub hK0 ?_
        norm_num
    _ = 1 := by norm_num

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

/-- **Automatic `AssumptionA4` when $h = 0$** (`SGM_main_paper_alg2.tex` line 161):
if $h = 0$, then $\widehat{\mathcal{G}}_{\hat{\eta}}(w, u) = -\nabla_u\mathcal{H}(w, u)$ and
`AssumptionA4` holds automatically with $\hat{\Lambda}_0 = 1$ and $\hat{\Lambda}_1 = 0$. -/
theorem assumptionA4_of_h_zero (hh0 : P.h = 0)
    (gradU : Euc p → Euc q → Euc q) {ηHat : ℝ≥0} (hηHat : 0 < ηHat) :
    P.AssumptionA4 gradU ηHat 1 0 := by
  have hη_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  refine ⟨le_rfl, le_rfl, fun w u _ _ ↦ ?_⟩
  set y : Euc q := u + (ηHat : ℝ) • gradU w u
  have hprox : proximalOp P.h ηHat y = y := by
    refine ((eq_proximalOp_iff_mem_subdifferential P.hh.isProperPotential P.hh.convex_epigraph
      P.hh.lowerSemicontinuous hηHat).mpr ?_).symm
    rw [sub_self, smul_zero, zero_mem_subdifferential_iff_isMinOn (innerₗ (Euc q))
      P.hh.isProperPotential]
    intro z _
    simp [hh0]
  have hmap : P.lowerGradMapping gradU ηHat w u = -(gradU w u) := by
    rw [lowerGradMapping_apply, hprox]
    dsimp only [y]
    rw [show u - (u + (ηHat : ℝ) • gradU w u) = -((ηHat : ℝ) • gradU w u) by abel,
      smul_neg, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]
  rw [hmap, norm_neg, one_mul, add_zero]

/-- **`AssumptionA4` for real-valued $L_h$-Lipschitz $h$** (lower-level analogue of
`assumptionA3_of_lipschitz`). -/
theorem assumptionA4_of_lipschitz {hReal : Euc q → ℝ}
    (hh_eq : P.h = fun u ↦ (hReal u : EReal)) {Lh : ℝ} (hLh : 0 ≤ Lh)
    (hh_lip : ∀ u₁ u₂ : Euc q, |hReal u₁ - hReal u₂| ≤ Lh * ‖u₁ - u₂‖)
    {ν : ℝ} (hν : 0 < ν) (gradU : Euc p → Euc q → Euc q) {ηHat : ℝ≥0} (hηHat : 0 < ηHat) :
    P.AssumptionA4 gradU ηHat (1 + ν) ((1 + ν) / ν * Lh ^ 2) := by
  have hη_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  refine ⟨by linarith, by positivity, fun w u _ _ ↦ ?_⟩
  set y : Euc q := u + (ηHat : ℝ) • gradU w u
  set pu : Euc q := proximalOp P.h ηHat y
  have hmem := smul_sub_proximalOp_mem_subdifferential P.hh.isProperPotential P.hh.convex_epigraph
    P.hh.lowerSemicontinuous hηHat y
  have hsub_le : ‖(ηHat : ℝ)⁻¹ • (y - pu)‖ ≤ Lh := by
    set g := (ηHat : ℝ)⁻¹ • (y - pu)
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc q)) hmem
      (by simp [hh_eq] : P.h (pu + g) ≠ ⊤)
    rw [hh_eq, EReal.toReal_coe, EReal.toReal_coe, innerₗ_apply_apply] at h1
    change hReal (proximalOp (fun z ↦ ↑(hReal z)) ηHat y) +
        ⟪pu + g - proximalOp (fun z ↦ ↑(hReal z)) ηHat y, g⟫ ≤ hReal (pu + g) at h1
    have hpu_eq : proximalOp (fun z ↦ (hReal z : EReal)) ηHat y = pu := by simp [pu, hh_eq]
    rw [hpu_eq, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    have h2 : hReal (pu + g) - hReal pu ≤ Lh * ‖g‖ := by
      have hlip := hh_lip (pu + g) pu
      rw [add_sub_cancel_left] at hlip
      exact (le_abs_self _).trans hlip
    by_cases hg0 : ‖g‖ = 0
    · simpa [hg0] using hLh
    · exact le_of_mul_le_mul_right (by nlinarith)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0))
  have hsum_eq : gradU w u + P.lowerGradMapping gradU ηHat w u = (ηHat : ℝ)⁻¹ • (y - pu) := by
    rw [lowerGradMapping_apply]
    change gradU w u + (ηHat : ℝ)⁻¹ • (u - pu) = (ηHat : ℝ)⁻¹ • (u + (ηHat : ℝ) • gradU w u - pu)
    rw [show u + (ηHat : ℝ) • gradU w u - pu = (ηHat : ℝ) • gradU w u + (u - pu) by abel,
      smul_add, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]
  have htri : ‖gradU w u‖ ≤ ‖P.lowerGradMapping gradU ηHat w u‖ + Lh := by
    calc ‖gradU w u‖
        = ‖-P.lowerGradMapping gradU ηHat w u + (gradU w u + P.lowerGradMapping gradU ηHat w u)‖ :=
          by congr 1; abel
      _ ≤ ‖-P.lowerGradMapping gradU ηHat w u‖ +
            ‖gradU w u + P.lowerGradMapping gradU ηHat w u‖ := norm_add_le _ _
      _ ≤ ‖P.lowerGradMapping gradU ηHat w u‖ + Lh := by
          rw [norm_neg, hsum_eq]; exact add_le_add le_rfl hsub_le
  have hyoung : ∀ (a b : ℝ), (a + b) ^ 2 ≤ (1 + ν) * a ^ 2 + (1 + ν) / ν * b ^ 2 := fun a b ↦ by
    have hnn : 0 ≤ (ν * a - b) ^ 2 / ν := div_nonneg (sq_nonneg _) hν.le
    have hpoly : (1 + ν) * a ^ 2 + (1 + ν) / ν * b ^ 2 - (a + b) ^ 2 = (ν * a - b) ^ 2 / ν := by
      field_simp [hν.ne']; ring
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hyoung _ _)

/-- Under `AssumptionA4`, $\|\nabla_u \mathcal{H}(w, u_0^*(w))\|^2 \le \hat{\Lambda}_1$ at the
exact lower-level maximizer $u_0^*(w)$ since $\widehat{\mathcal{G}}_{\hat{\eta}}(w, u_0^*(w)) = 0$.
-/
theorem norm_gradUAvg_u0Star_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh ΛHat₀ ΛHat₁ : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    {ηHat : ℝ≥0} (hηHat : 0 < ηHat)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁) (w : Euc p)
    (hw : P.f w ≠ ⊤) :
    ‖gradUAvg gradU w (P.u0Star w)‖ ^ 2 ≤ ΛHat₁ := by
  have hfp := P.u0Star_eq_proximalOp hA0 hNC hμh hpos hηHat w
  have hmap0 : P.lowerGradMapping (gradUAvg gradU) ηHat w (P.u0Star w) = 0 := by
    rw [lowerGradMapping_apply, ← hfp, sub_self, smul_zero]
  have hbd := hA4.bound w (P.u0Star w) hw (P.h_u0Star_ne_top hA0 hNC hμh hpos w)
  simpa only [hmap0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] using hbd

/-- **Lemma C.7 (`le:SGM2_keybound_for_full_shuffling`, `\eqref{eq:SGM2_full_shuffling_key_bound1}`,
repaired with `AssumptionA4` for `gradUAvg` at `u0Star`)**:
One-epoch Lyapunov descent for the multi-epoch full-shuffling variant of Algorithm 2. -/
theorem alg2Full_lyapunov_step {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh ω Λ₀ Λ₁ ΛHat₀ ΛHat₁ : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    (hμLu : μH ≤ Lu)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLw_step : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hω : 0 < ω)
    (hpara1 : 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) +
      2 * ω * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    {S : ℕ}
    (hpara2 : (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
      (1 - μH * (ηHat : ℝ) / n) ^ (n * S) *
      (1 + ω + 2 * ω ^ 2 * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 * (η : ℝ) ^ 2 +
        4 * Lw ^ 2 * (η : ℝ) ^ 2) ≤ ω)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (πs : Fin S → Equiv.Perm (Fin n)) (πHat : Equiv.Perm (Fin n))
    {wPrev : Euc p} (hwPrev : P.f wPrev ≠ ⊤) (uPrev : Euc q) :
    let κ : ℝ := Lu / (μH + μh)
    let LPhi0 : ℝ := (1 + κ) * Lw
    let K : ℝ := 1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 + 4 * Lw ^ 2 * (η : ℝ) ^ 2
    let uNext : Euc q := P.alg2LowerShuffling gradU ηHat wPrev πs uPrev
    let wNext : Euc p := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    let Bt : ℝ := 1 - 2 * LPhi0 * (η : ℝ) - 2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2
    P.f wNext ≠ ⊤ ∧
      P.Phi0Real wNext + (P.f wNext).toReal +
          (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uNext - P.u0Star wNext‖ ^ 2 ≤
        P.Phi0Real wPrev + (P.f wPrev).toReal +
          (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uPrev - P.u0Star wPrev‖ ^ 2 -
          ((η : ℝ) * Bt / 2) * ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
          (3 * Lw ^ 2 * σw ^ 2 + Lw ^ 2 * (3 * Θw + 1) * Λ₁) * (η : ℝ) ^ 3 +
          (Lu ^ 3 / n) * K * (ΛHat₁ * (Θu + 1) + σu ^ 2) *
            alg2CS n μh μH ηHat S * (η : ℝ) * (ηHat : ℝ) ^ 3 := by
  intro κ LPhi0 K uNext wNext Bt
  obtain ⟨hwNext, hlyap⟩ := P.alg2UpperShufflingEpoch_lyapunov_le hA0 hNC hμh hpos hη hLw_step
    hω.le hpara1 hA3 uNext πHat hwPrev
  have hshuf := P.alg2LowerShuffling_dist_sq_le hA0 hNC hμh hμh0 hpos hμLu hηHat hLu_step
    wPrev πs uPrev
  have huStar_grad := P.norm_gradUAvg_u0Star_sq_le hA0 hNC hμh hpos hηHat hA4 wPrev hwPrev
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hcs_nn : 0 ≤ alg2CS n μh μH ηHat S := by
    rw [alg2CS_apply]
    have ha0 : 0 ≤ 1 - μH * (ηHat : ℝ) / n := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr P.hn)]
      exact (mul_le_mul_of_nonneg_right hμLu (NNReal.coe_nonneg ηHat)).trans hLu_step
    exact mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (pow_nonneg ha0 _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg ha0 _))
  have hvar_u : (Θu + 1) * ‖gradUAvg gradU wPrev (P.u0Star wPrev)‖ ^ 2 + σu ^ 2 ≤
      ΛHat₁ * (Θu + 1) + σu ^ 2 := by
    have hΘu : 0 ≤ Θu + 1 := by linarith [hNC.thetaU_nonneg]
    nlinarith
  have hshuf2 : ‖uNext - P.u0Star wPrev‖ ^ 2 ≤
      (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S * (1 - μH * (ηHat : ℝ) / n) ^ (n * S) *
          ‖uPrev - P.u0Star wPrev‖ ^ 2 +
        (2 * Lu / n) * alg2CS n μh μH ηHat S * (ηHat : ℝ) ^ 3 *
          (ΛHat₁ * (Θu + 1) + σu ^ 2) := by
    refine hshuf.trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_left hvar_u ?_
    have hLu0 := hNC.Lu_nonneg
    positivity
  have hu_mul := mul_le_mul_of_nonneg_left hshuf2
    (show 0 ≤ (Lu ^ 2 * (η : ℝ) / 2) * K by have := hNC.Lu_nonneg; positivity)
  have hcontr_mul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
        (1 - μH * (ηHat : ℝ) / n) ^ (n * S) * K ≤ ω from hpara2)
      (show 0 ≤ Lu ^ 2 * (η : ℝ) / 2 by positivity))
    (sq_nonneg ‖uPrev - P.u0Star wPrev‖)
  refine ⟨hwNext, ?_⟩
  have hu_step : (Lu ^ 2 * (η : ℝ) / 2) * K * ‖uNext - P.u0Star wPrev‖ ^ 2 ≤
      (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uPrev - P.u0Star wPrev‖ ^ 2 +
        (Lu ^ 3 / n) * K * (ΛHat₁ * (Θu + 1) + σu ^ 2) *
          alg2CS n μh μH ηHat S * (η : ℝ) * (ηHat : ℝ) ^ 3 := by
    have h1 : (Lu ^ 2 * (η : ℝ) / 2) * K * ‖uNext - P.u0Star wPrev‖ ^ 2 ≤
        (Lu ^ 2 * (η : ℝ) / 2) *
            ((1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S * (1 - μH * (ηHat : ℝ) / n) ^ (n * S) * K) *
            ‖uPrev - P.u0Star wPrev‖ ^ 2 +
          (Lu ^ 3 / n) * K * (ΛHat₁ * (Θu + 1) + σu ^ 2) *
            alg2CS n μh μH ηHat S * (η : ℝ) * (ηHat : ℝ) ^ 3 :=
      hu_mul.trans_eq (by ring)
    have h2 : (Lu ^ 2 * (η : ℝ) / 2) *
          ((1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S * (1 - μH * (ηHat : ℝ) / n) ^ (n * S) * K) *
          ‖uPrev - P.u0Star wPrev‖ ^ 2 ≤
        (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uPrev - P.u0Star wPrev‖ ^ 2 :=
      hcontr_mul.trans_eq (by ring)
    linarith
  dsimp only [wNext, uNext, LPhi0, κ, K, Bt] at hlyap hu_step ⊢
  linarith

/-- Shared telescoping convergence engine for `alg2FullTrajectory` given a contraction proof and
an upper bound `C_S ≤ (n / μDenom) * ηHat⁻¹`. -/
private theorem alg2Full_convergence_core {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star μDenom : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh) (hμLu : μH ≤ Lu)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    {S : ℕ}
    (hpara2 : ∀ K : ℝ, 0 ≤ K → K ≤ 7 / 2 →
      (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S * (1 - μH * (ηHat : ℝ) / n) ^ (n * S) * K ≤ 1)
    (hμDenom : 0 < μDenom)
    (hCS_ub : alg2CS n μh μH ηHat S ≤ (n : ℝ) / (μDenom * (ηHat : ℝ)))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    let Cw : ℝ := Lw ^ 2 * ((3 * Θw + 1) * Λ₁ + 3 * σw ^ 2)
    let Cu : ℝ := (7 * Lu ^ 3 / (2 * μDenom)) * (ΛHat₁ * (Θu + 1) + σu ^ 2)
    let V0 : ℝ := 2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
      Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2
    let traj := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      4 * V0 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * Cw * (η : ℝ) ^ 2 + 8 * Cu * (ηHat : ℝ) ^ 2 := by
  intro Cw Cu V0 traj
  set κ : ℝ := Lu / (μH + μh)
  set C₀ : ℝ := 2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)
  have hΛ₀_nn : 0 ≤ Λ₀ := by linarith [hA3.lambda0_ge_one]
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; have := hNC.thetaW_nonneg; positivity
  have hκ_nn : 0 ≤ κ := div_nonneg hNC.Lu_nonneg hpos.le
  have hLw0 := hNC.Lw_nonneg
  have hLu0 := hNC.Lu_nonneg
  obtain ⟨hLw_step, hpara1, hBt_lb⟩ := alg2_step_bounds_of_le hLw0 hLu0 hκ_nn zero_le_one
    hC₀_nn hη_C0 hη_LPhi (by simpa only [Real.sqrt_one, mul_one] using hη_κ)
  set K : ℝ := 1 + (1 : ℝ) + 2 * (1 : ℝ) ^ 2 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 +
    4 * Lw ^ 2 * (η : ℝ) ^ 2
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hK_ub : K ≤ 7 / 2 := by
    have hη0 : 0 ≤ (η : ℝ) := NNReal.coe_nonneg η
    have h4Lw : 4 * Lw * (η : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by nlinarith) hη0).trans hη_LPhi
    have hLw_sq : 4 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 / 4 := by
      have hsq := pow_le_pow_left₀ (by positivity) h4Lw 2
      linarith [show (4 * Lw * (η : ℝ)) ^ 2 = 16 * Lw ^ 2 * (η : ℝ) ^ 2 by ring]
    have hκ_sq : 2 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 ≤ 1 / 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hη_κ 2
      linarith [show (2 * Lu * κ * (η : ℝ)) ^ 2 = 4 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 by ring]
    dsimp only [K]; linarith
  have hcontr := hpara2 K hK0 hK_ub
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hηHat_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  have hηHat_ne : (ηHat : ℝ) ≠ 0 := hηHat_pos.ne'
  have hμD_ne : μDenom ≠ 0 := hμDenom.ne'
  have hCu_term : (Lu ^ 3 / n) * K * (ΛHat₁ * (Θu + 1) + σu ^ 2) *
      alg2CS n μh μH ηHat S * (η : ℝ) * (ηHat : ℝ) ^ 3 ≤ Cu * (η : ℝ) * (ηHat : ℝ) ^ 2 := by
    have hvar_nn : 0 ≤ ΛHat₁ * (Θu + 1) + σu ^ 2 := by
      have := hA4.lambda1_nonneg; have := hNC.thetaU_nonneg; positivity
    have hcs_nn : 0 ≤ alg2CS n μh μH ηHat S := by
      rw [alg2CS_apply]
      have ha0 : 0 ≤ 1 - μH * (ηHat : ℝ) / n := by
        rw [sub_nonneg, div_le_one hn_pos]
        exact (mul_le_mul_of_nonneg_right hμLu hηHat_pos.le).trans hLu_step
      exact mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (pow_nonneg ha0 _))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg ha0 _))
    have hprod_le : K * alg2CS n μh μH ηHat S ≤ (7 / 2) * ((n : ℝ) / (μDenom * (ηHat : ℝ))) :=
      mul_le_mul hK_ub hCS_ub hcs_nn (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hprod_le
      (show 0 ≤ (Lu ^ 3 / n) * (ΛHat₁ * (Θu + 1) + σu ^ 2) * (η : ℝ) * (ηHat : ℝ) ^ 3 by
        have := hNC.Lu_nonneg; positivity)
    have hL : (Lu ^ 3 / n) * (ΛHat₁ * (Θu + 1) + σu ^ 2) * (η : ℝ) * (ηHat : ℝ) ^ 3 *
        (K * alg2CS n μh μH ηHat S) =
        (Lu ^ 3 / n) * K * (ΛHat₁ * (Θu + 1) + σu ^ 2) *
          alg2CS n μh μH ηHat S * (η : ℝ) * (ηHat : ℝ) ^ 3 := by ring
    have hR : (Lu ^ 3 / n) * (ΛHat₁ * (Θu + 1) + σu ^ 2) * (η : ℝ) * (ηHat : ℝ) ^ 3 *
        ((7 / 2) * ((n : ℝ) / (μDenom * (ηHat : ℝ)))) = Cu * (η : ℝ) * (ηHat : ℝ) ^ 2 := by
      dsimp only [Cu]; field_simp [hn0, hμD_ne, hηHat_ne]
    linarith
  have hCu_term' : (Lu ^ 3 / n) *
      (1 + (1 : ℝ) + 2 * (1 : ℝ) ^ 2 * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 * (η : ℝ) ^ 2 +
        4 * Lw ^ 2 * (η : ℝ) ^ 2) *
      (ΛHat₁ * (Θu + 1) + σu ^ 2) * alg2CS n μh μH ηHat S * (η : ℝ) * (ηHat : ℝ) ^ 3 ≤
      Cu * (η : ℝ) * (ηHat : ℝ) ^ 2 := by
    dsimp only [K, κ] at hCu_term; exact hCu_term
  set V : Euc p × Euc q → ℝ := fun pt ↦
    P.Phi0Real pt.1 + (P.f pt.1).toReal +
      ((1 : ℝ) * Lu ^ 2 * (η : ℝ) / 2) * ‖pt.2 - P.u0Star pt.1‖ ^ 2
  have htele : ∀ M : ℕ,
      let trM := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats M
      P.f (trM (Fin.last M)).1 ≠ ⊤ ∧
        ((η : ℝ) / 8) * ∑ k : Fin M,
            ‖P.gradMapping (P.gradPhi0 gradW) η (trM k.castSucc).1‖ ^ 2 ≤
          V init - V (trM (Fin.last M)) +
            (M : ℝ) * (Cw * (η : ℝ) ^ 3 + Cu * (η : ℝ) * (ηHat : ℝ) ^ 2) := by
    intro M
    induction M with
    | zero =>
      simp only [alg2FullTrajectory_zero_step, Fin.sum_univ_zero, mul_zero, sub_self,
        Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hw0, le_rfl⟩
    | succ M ih =>
      obtain ⟨hfM, hsumM⟩ := ih
      set trM := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats M
      set prev := trM (Fin.last M)
      obtain ⟨hfNext, hstep⟩ := P.alg2Full_lyapunov_step hA0 hNC hμh hμh0
        hpos hμLu hη hηHat hLw_step hLu_step zero_lt_one
        (by simpa only [one_mul] using hpara1) hcontr hA3 hA4 (πLow M) (πHats M) hfM prev.2
      have hlast : P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats (M + 1)
          (Fin.last (M + 1)) =
          (P.alg2UpperShufflingEpoch gradW η
            (P.alg2LowerShuffling gradU ηHat prev.1 (πLow M) prev.2) (πHats M) prev.1,
            P.alg2LowerShuffling gradU ηHat prev.1 (πLow M) prev.2) :=
        P.alg2FullTrajectory_last_succ gradW gradU η ηHat S init πLow πHats M
      refine ⟨by rw [hlast]; exact hfNext, ?_⟩
      have hsum_eq : ∑ k : Fin (M + 1),
            ‖P.gradMapping (P.gradPhi0 gradW) η
              (P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats
                (M + 1) k.castSucc).1‖ ^ 2 =
          (∑ k : Fin M, ‖P.gradMapping (P.gradPhi0 gradW) η (trM k.castSucc).1‖ ^ 2) +
            ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [P.alg2FullTrajectory_castSucc]
        · rw [P.alg2FullTrajectory_castSucc]
      rw [hsum_eq, mul_add, hlast]
      have hBt_eq : 1 - 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) -
          2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2 =
          1 - 2 * ((1 + κ) * Lw) * (η : ℝ) - C₀ * (η : ℝ) ^ 2 := by
        dsimp only [κ, C₀]; ring
      have hg_le : ((η : ℝ) / 8) * ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 ≤
          ((η : ℝ) * (1 - 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) -
              2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2) / 2) *
            ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 := by
        rw [hBt_eq]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hmul_bt := mul_le_mul_of_nonneg_left hBt_lb
          (show 0 ≤ (η : ℝ) / 2 by positivity)
        linarith only [hmul_bt]
      have hCw_eq : (3 * Lw ^ 2 * σw ^ 2 + Lw ^ 2 * (3 * Θw + 1) * Λ₁) * (η : ℝ) ^ 3 =
          Cw * (η : ℝ) ^ 3 := by dsimp only [Cw]; ring
      dsimp only [V] at hsumM ⊢
      push_cast
      linarith only [hsumM, hstep, hg_le, hCw_eq, hCu_term']
  obtain ⟨hf_end, hsum_T1⟩ := htele (T + 1)
  set endPt := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats (T + 1) (Fin.last (T + 1))
  have hsum_cast : (∑ k : Fin (T + 1),
        ‖P.gradMapping (P.gradPhi0 gradW) η
          (P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats (T + 1) k.castSucc).1‖ ^ 2) =
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by rw [P.alg2FullTrajectory_castSucc]
  rw [hsum_cast] at hsum_T1
  have hV_lb : psi0Star ≤ V endPt := by
    have hpsi := P.psi0Star_le_Phi0Real_add_f hA0 hNC hμh hpos hPsi0_lb hf_end
    have hu_nn : 0 ≤ ((1 : ℝ) * Lu ^ 2 * (η : ℝ) / 2) * ‖endPt.2 - P.u0Star endPt.1‖ ^ 2 := by
      positivity
    dsimp only [V]; linarith only [hpsi, hu_nn]
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  have hT1_ne : ((T + 1 : ℕ) : ℝ) ≠ 0 := hT1_pos.ne'
  have hbound : ((η : ℝ) / 8) *
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      (V init - psi0Star) +
        ((T + 1 : ℕ) : ℝ) * (Cw * (η : ℝ) ^ 3 + Cu * (η : ℝ) * (ηHat : ℝ) ^ 2) := by
    linarith only [hsum_T1, hV_lb]
  have hmul := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ 8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) by positivity)
  have hL : (8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ))) *
      (((η : ℝ) / 8) * ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2) =
      ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 := by
    field_simp [hη_ne, hT1_ne]
  have hR : (8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ))) *
      ((V init - psi0Star) +
        ((T + 1 : ℕ) : ℝ) * (Cw * (η : ℝ) ^ 3 + Cu * (η : ℝ) * (ηHat : ℝ) ^ 2)) =
      4 * V0 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * Cw * (η : ℝ) ^ 2 + 8 * Cu * (ηHat : ℝ) ^ 2 := by
    dsimp only [V, V0]; field_simp [hη_ne, hT1_ne]; ring
  linarith only [hmul, hL, hR]

/-- **Theorem C.2 (`th:SGM2_full_shuffling_main_result1_supp`, strong concavity of $\mathcal{H}_i$,
$\mu_H > 0$)**:
Explicit convergence bound for the multi-epoch full-shuffling variant of Algorithm 2 when
$\mathcal{H}_i$ is $\mu_H$-strongly concave ($\mu_H > 0$) and $h$ is convex ($\mu_h \ge 0$). -/
theorem alg2Full_convergence_muH_supp {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμH : 0 < μH) (hμLu : μH ≤ Lu)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    {S : ℕ} (hS : Real.log (7 / 2) ≤ (S : ℝ) * μH * (ηHat : ℝ))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    let Cw : ℝ := Lw ^ 2 * ((3 * Θw + 1) * Λ₁ + 3 * σw ^ 2)
    let Cu : ℝ := (7 * Lu ^ 3 / (2 * μH)) * (ΛHat₁ * (Θu + 1) + σu ^ 2)
    let traj := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
          Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) + 8 * Cw * (η : ℝ) ^ 2 + 8 * Cu * (ηHat : ℝ) ^ 2 := by
  have hpos : 0 < μH + μh := by linarith [hA2.mu_nonneg]
  have hμ_step : μH * (ηHat : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right hμLu (NNReal.coe_nonneg ηHat)).trans hLu_step
  exact P.alg2Full_convergence_core hA0 hA2.strongConvex hA2.mu_nonneg hNC hpos hμLu hPsi0_lb
    hη hηHat hLu_step hA3 hA4 hη_C0 hη_LPhi hη_κ
    (fun K hK0 hK_ub ↦ full_contraction_of_muH_pos P.hn hA2.mu_nonneg hμ_step hK0 hK_ub hS)
    hμH (alg2CS_le_of_muH_pos P.hn hA2.mu_nonneg hμH hηHat hμ_step) hw0 πLow πHats T

/-- **Theorem 4.2 (`th:SGM2_full_shuffling_main_result1`, $\varepsilon$-stationarity under
$\mu_H > 0$)**:
With $\eta = O(\varepsilon)$, $\hat{\eta} = O(\varepsilon)$, $S = \lceil \frac{\ln(7/2)}{\mu_H
\hat{\eta}} \rceil = O(\varepsilon^{-1})$, and $T = O(\varepsilon^{-3})$, the full-shuffling
variant achieves $\frac{1}{T+1}\sum_{t=0}^T \|\mathcal{G}_\eta(\widetilde{w}_t)\|^2 \le
\varepsilon^2$ in $O(n\varepsilon^{-3})$ upper-level and $O(n\varepsilon^{-4})$ lower-level
gradient evaluations. -/
theorem alg2Full_convergence_muH {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star ε : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμH : 0 < μH) (hμLu : μH ≤ Lu)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat) (_hε : 0 < ε)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    (h_var : 8 * (Lw ^ 2 * ((3 * Θw + 1) * Λ₁ + 3 * σw ^ 2)) * (η : ℝ) ^ 2 +
        8 * ((7 * Lu ^ 3 / (2 * μH)) * (ΛHat₁ * (Θu + 1) + σu ^ 2)) * (ηHat : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {S T : ℕ} (hS : Real.log (7 / 2) ≤ (S : ℝ) * μH * (ηHat : ℝ))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (hT_lb : 8 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) ≤
      (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2)
    (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    let traj := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤ ε ^ 2 := by
  intro traj
  have hsupp := P.alg2Full_convergence_muH_supp hA0 hA2 hNC hμH hμLu hPsi0_lb hη hηHat hLu_step
    hA3 hA4 hη_C0 hη_LPhi hη_κ hS hw0 πLow πHats T
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hterm1 : 4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
      ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) ≤ ε ^ 2 / 2 := by
    rw [div_le_div_iff₀ (mul_pos hη_pos hT1_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith [hsupp, hterm1, h_var]

/-- **Unconstrained lower-level specialization ($h = 0$) of Theorem C.2**, requiring no external
`AssumptionA4` hypothesis (`\hat{\Lambda}_1 = 0$ automatically since $\nabla_u \mathcal{H}(w,
u_0^*(w)) = 0$). -/
theorem alg2Full_convergence_muH_h_zero {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu Λ₀ Λ₁ psi0Star : ℝ}
    (hh0 : P.h = 0)
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμH : 0 < μH) (hμLu : μH ≤ Lu)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / μH) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / μH) * (η : ℝ) ≤ 1)
    {S : ℕ} (hS : Real.log (7 / 2) ≤ (S : ℝ) * μH * (ηHat : ℝ))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    let Cw : ℝ := Lw ^ 2 * ((3 * Θw + 1) * Λ₁ + 3 * σw ^ 2)
    let Cu : ℝ := (7 * Lu ^ 3 / (2 * μH)) * σu ^ 2
    let V0 : ℝ := 2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
      Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2
    let traj := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      4 * V0 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * Cw * (η : ℝ) ^ 2 + 8 * Cu * (ηHat : ℝ) ^ 2 := by
  have hsc0 : IsStronglyConvexWith 0 P.h := isStronglyConvexWith_zero_iff.mpr P.hh.convex_epigraph
  have hA4 := P.assumptionA4_of_h_zero hh0 (gradUAvg gradU) hηHat
  have hcore := P.alg2Full_convergence_core hA0 hsc0 le_rfl hNC
    (by linarith) hμLu hPsi0_lb hη hηHat hLu_step hA3 hA4 hη_C0
    (by simpa only [add_zero] using hη_LPhi) (by simpa only [add_zero] using hη_κ)
    (fun K hK0 hK_ub ↦ full_contraction_of_muH_pos P.hn le_rfl
      ((mul_le_mul_of_nonneg_right hμLu (NNReal.coe_nonneg ηHat)).trans hLu_step) hK0 hK_ub hS)
    hμH (alg2CS_le_of_muH_pos P.hn le_rfl hμH hηHat
      ((mul_le_mul_of_nonneg_right hμLu (NNReal.coe_nonneg ηHat)).trans hLu_step))
    hw0 πLow πHats T
  simpa only [zero_mul, zero_add] using hcore

/-- **Approximate-KKT reduction for Theorem 4.2 (`th:SGM2_full_shuffling_main_result1` +
`le:kkt_point`(b))**. -/
theorem alg2Full_kkt_complexity_muH {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star ε : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμH : 0 < μH) (hμLu : μH ≤ Lu)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat) (hε : 0 < ε)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    (h_var : 8 * (Lw ^ 2 * ((3 * Θw + 1) * Λ₁ + 3 * σw ^ 2)) * (η : ℝ) ^ 2 +
        8 * ((7 * Lu ^ 3 / (2 * μH)) * (ΛHat₁ * (Θu + 1) + σu ^ 2)) * (ηHat : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {S T : ℕ} (hS : Real.log (7 / 2) ≤ (S : ℝ) * μH * (ηHat : ℝ))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (hT_lb : 8 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) ≤
      (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2)
    (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let traj := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T
    let wSeq : ℕ → Euc p := fun t ↦ if ht : t < T + 1 then (traj ⟨t, ht⟩).1 else init.1
    let wHat := approxStationaryMin P (P.gradPhi0 gradW) η wSeq T
    let wBar := proximalOp P.f η (wHat - (η : ℝ) • P.gradPhi0 gradW wHat)
    let uBar := P.u0Star wBar
    P.IsEpsKKTPoint (gradWAvg gradW) (gradUAvg gradU) ((1 + LPhi0 * (η : ℝ)) * ε) wBar uBar := by
  intro LPhi0 traj wSeq wHat wBar uBar
  have hpos : 0 < μH + μh := by linarith [hA2.mu_nonneg]
  have hconv := P.alg2Full_convergence_muH hA0 hA2 hNC hμH hμLu hPsi0_lb hη hηHat hε hLu_step
    hA3 hA4 hη_C0 hη_LPhi hη_κ h_var hS hw0 hT_lb πLow πHats
  have hmin := norm_gradMapping_approxStationaryMin_le P (P.gradPhi0 gradW) η wSeq T
  have hsum_eq : (∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (wSeq t)‖ ^ 2) =
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [wSeq]; split_ifs with ht <;> [rfl; exact absurd t.isLt ht]
  rw [hsum_eq] at hmin
  have hr : ‖P.gradMapping (P.gradPhi0 gradW) η wHat‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) hε.le).mp (hmin.trans hconv)
  exact P.isEpsKKTPoint_of_norm_gradMapping_le_NC hA0 hNC hA2.strongConvex hpos
    (P.Phi0Real_hasLipschitzGrad hA0 hNC hA2.strongConvex hpos) hη hr

/-- **Theorem 4.3 (`th:SGM2_full_shuffling_main_result2`, strong convexity of $h$, $\mu_h > 0$,
explicit bound)**:
Explicit convergence bound for the multi-epoch full-shuffling variant of Algorithm 2 when $h$ is
$\mu_h$-strongly convex ($\mu_h > 0$) and $\mathcal{H}_i$ is merely concave ($\mu_H \ge 0$,
including $\mu_H = 0$). -/
theorem alg2Full_convergence_muh_supp {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : 0 < μh) (hμLu : μH ≤ Lu)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    {S : ℕ} (hS : Real.log (7 / 2) ≤ (S : ℝ) * μh * (ηHat : ℝ))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    let Cw : ℝ := Lw ^ 2 * ((3 * Θw + 1) * Λ₁ + 3 * σw ^ 2)
    let Cu : ℝ := (7 * Lu ^ 3 / (4 * μh)) * (ΛHat₁ * (Θu + 1) + σu ^ 2)
    let traj := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
          Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) + 8 * Cw * (η : ℝ) ^ 2 + 8 * Cu * (ηHat : ℝ) ^ 2 := by
  have hpos : 0 < μH + μh := by linarith [hNC.muH_nonneg]
  have hμ_step : μH * (ηHat : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right hμLu (NNReal.coe_nonneg ηHat)).trans hLu_step
  have hcore := P.alg2Full_convergence_core (μDenom := 2 * μh) hA0 hA2.strongConvex
    hA2.mu_nonneg hNC hpos hμLu hPsi0_lb hη hηHat hLu_step hA3 hA4 hη_C0 hη_LPhi hη_κ
    (fun K hK0 hK_ub ↦
      full_contraction_of_muh_pos P.hn hμh hNC.muH_nonneg hηHat hμ_step hK0 hK_ub hS)
    (by positivity) (alg2CS_le_of_muh_pos hμh hNC.muH_nonneg hηHat hμ_step) hw0 πLow πHats T
  have hCu_eq : (7 * Lu ^ 3 / (2 * (2 * μh))) * (ΛHat₁ * (Θu + 1) + σu ^ 2) =
      (7 * Lu ^ 3 / (4 * μh)) * (ΛHat₁ * (Θu + 1) + σu ^ 2) := by ring
  simpa only [hCu_eq] using hcore

/-- **Theorem 4.3 (`th:SGM2_full_shuffling_main_result2`, $\varepsilon$-stationarity under
$\mu_h > 0$)**:
With $\mu_h > 0$, $\mu_H \ge 0$ (including $\mu_H = 0$), and
$S \cdot \mu_h \hat{\eta} \ge \ln(7/2)$, the full-shuffling variant achieves
$\frac{1}{T+1}\sum_{t=0}^T \|\mathcal{G}_\eta(\widetilde{w}_t)\|^2 \le \varepsilon^2$. -/
theorem alg2Full_convergence_muh {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star ε : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : 0 < μh) (hμLu : μH ≤ Lu)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat) (_hε : 0 < ε)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    (h_var : 8 * (Lw ^ 2 * ((3 * Θw + 1) * Λ₁ + 3 * σw ^ 2)) * (η : ℝ) ^ 2 +
        8 * ((7 * Lu ^ 3 / (4 * μh)) * (ΛHat₁ * (Θu + 1) + σu ^ 2)) * (ηHat : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {S T : ℕ} (hS : Real.log (7 / 2) ≤ (S : ℝ) * μh * (ηHat : ℝ))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (hT_lb : 8 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) ≤
      (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2)
    (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    let traj := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤ ε ^ 2 := by
  intro traj
  have hsupp := P.alg2Full_convergence_muh_supp hA0 hA2 hNC hμh hμLu hPsi0_lb hη hηHat hLu_step
    hA3 hA4 hη_C0 hη_LPhi hη_κ hS hw0 πLow πHats T
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hterm1 : 4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
      ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) ≤ ε ^ 2 / 2 := by
    rw [div_le_div_iff₀ (mul_pos hη_pos hT1_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith [hsupp, hterm1, h_var]

/-- **Approximate-KKT reduction for Theorem 4.3 (`th:SGM2_full_shuffling_main_result2` +
`le:kkt_point`(b))**. -/
theorem alg2Full_kkt_complexity_muh {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star ε : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : 0 < μh) (hμLu : μH ≤ Lu)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat) (hε : 0 < ε)
    (hLu_step : Lu * (ηHat : ℝ) ≤ n)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    (h_var : 8 * (Lw ^ 2 * ((3 * Θw + 1) * Λ₁ + 3 * σw ^ 2)) * (η : ℝ) ^ 2 +
        8 * ((7 * Lu ^ 3 / (4 * μh)) * (ΛHat₁ * (Θu + 1) + σu ^ 2)) * (ηHat : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {S T : ℕ} (hS : Real.log (7 / 2) ≤ (S : ℝ) * μh * (ηHat : ℝ))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (hT_lb : 8 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) ≤
      (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2)
    (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let traj := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T
    let wSeq : ℕ → Euc p := fun t ↦ if ht : t < T + 1 then (traj ⟨t, ht⟩).1 else init.1
    let wHat := approxStationaryMin P (P.gradPhi0 gradW) η wSeq T
    let wBar := proximalOp P.f η (wHat - (η : ℝ) • P.gradPhi0 gradW wHat)
    let uBar := P.u0Star wBar
    P.IsEpsKKTPoint (gradWAvg gradW) (gradUAvg gradU) ((1 + LPhi0 * (η : ℝ)) * ε) wBar uBar := by
  intro LPhi0 traj wSeq wHat wBar uBar
  have hpos : 0 < μH + μh := by linarith [hNC.muH_nonneg]
  have hconv := P.alg2Full_convergence_muh hA0 hA2 hNC hμh hμLu hPsi0_lb hη hηHat hε hLu_step
    hA3 hA4 hη_C0 hη_LPhi hη_κ h_var hS hw0 hT_lb πLow πHats
  have hmin := norm_gradMapping_approxStationaryMin_le P (P.gradPhi0 gradW) η wSeq T
  have hsum_eq : (∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (wSeq t)‖ ^ 2) =
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [wSeq]; split_ifs with ht <;> [rfl; exact absurd t.isLt ht]
  rw [hsum_eq] at hmin
  have hr : ‖P.gradMapping (P.gradPhi0 gradW) η wHat‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) hε.le).mp (hmin.trans hconv)
  exact P.isEpsKKTPoint_of_norm_gradMapping_le_NC hA0 hNC hA2.strongConvex hpos
    (P.Phi0Real_hasLipschitzGrad hA0 hNC hA2.strongConvex hpos) hη hr

end MinimaxProblem

end Papers.arxiv_2410_22297
