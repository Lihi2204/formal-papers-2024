module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Gattiglio, Lyudmila Grigoryeva,
   Massimiliano Tamborrino, "Nearest Neighbors GParareal: Improving Scalability of Gaussian
   Processes for Parallel-in-Time Solvers", arXiv:2405.12182, https://arxiv.org/abs/2405.12182,
   DOI: https://doi.org/10.1137/24m1663648. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2405_12182.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Computational Complexity and Parallel Speed-Up Analysis

This module formalizes the worst-case parallel runtime identities, theoretical parallel speed-up
formulas, ideal zero-overhead upper bounds, monotonicity properties, and asymptotic Big-O
scalability bounds comparing GParareal and Nearest Neighbors GParareal (`arXiv:2405.12182`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_12182.parallelRuntimeSum_eq_parallelRuntimeClosed`: exact algebraic
  equivalence between the per-iteration worst-case parallel runtime sum and its closed form.
* `Papers.arxiv_2405_12182.parallelSpeedup_closed_eq_inv`,
  `Papers.arxiv_2405_12182.parallelSpeedup_le_idealSpeedup`,
  `Papers.arxiv_2405_12182.parallelSpeedup_eq_idealSpeedup_iff`: reciprocal representation of
  parallel speed-up, ideal upper bound $S_{\mathrm{alg}} \le (K / N)^{-1}$, and zero-overhead
  equality characterization.
* `Papers.arxiv_2405_12182.parallelSpeedup_anti_coarse`,
  `Papers.arxiv_2405_12182.parallelSpeedup_anti_model`,
  `Papers.arxiv_2405_12182.parallelSpeedup_self_le_one`: anti-monotonicity in coarse-solver and
  surrogate-model costs, and sequential-limit bound at $K = N$.
* `Papers.arxiv_2405_12182.cumulativeModelCost_nngpIterModelCost`,
  `Papers.arxiv_2405_12182.nngpIterModelCost_strictAnti_of_pos`: closed-form cumulative
  nnGParareal model cost and strict per-iteration decrease in $k$.
* `Papers.arxiv_2405_12182.gpIterScalingCost`,
  `Papers.arxiv_2405_12182.cumulativeModelCost_gpIterScalingCost_le`,
  `Papers.arxiv_2405_12182.cumulativeModelCost_gpIterScalingCost_isBigO_cubed`,
  `Papers.arxiv_2405_12182.cumulativeModelCost_gpIterScalingCost_diag_isBigO_pow_seven`,
  `Papers.arxiv_2405_12182.cumulativeModelCost_gpIterScalingCost_iter_isBigO_pow_four`:
  per-iteration and cumulative GParareal scaling costs and $O(N^3)$, $O(N^7)$, and $O(k^4)$
  asymptotic bounds.
* `Papers.arxiv_2405_12182.nngpIterScalingCost`,
  `Papers.arxiv_2405_12182.cumulativeModelCost_nngpIterScalingCost_le`,
  `Papers.arxiv_2405_12182.cumulativeModelCost_nngpIterScalingCost_isBigO_mul_log`,
  `Papers.arxiv_2405_12182.tendsto_nngp_div_gp_cumulativeModelCost_zero`: per-iteration and
  cumulative nnGParareal + kd-tree scaling costs, $O(N \log N)$ bound in $N$, and asymptotic
  dominance $T_{\mathrm{nnGP}} / T_{\mathrm{GP}} \to 0$ as $N \to \infty$.

## Source correspondence

`nngpara.tex` (`arXiv:2405.12182`):
* `\label{sec:comp_complx}`, `\label{Tparallel}` (`nngpara.tex:272-281`):
  `parallelRuntimeSum_eq_parallelRuntimeClosed`.
* `\label{eq:speed}` (`nngpara.tex:282-287`, `62-63`): `parallelSpeedup_closed_eq_inv`,
  `parallelRuntimeClosed_pos`, `parallelSpeedup_le_idealSpeedup`,
  `parallelSpeedup_eq_idealSpeedup_iff`, `parallelSpeedup_anti_coarse`,
  `parallelSpeedup_anti_model`, `idealSpeedup_self`, `parallelSpeedup_self_le_one`,
  `parallelSpeedup_self_lt_one`.
* `nngpara.tex:288-298, 657`: `gpIterScalingCost`, `cumulativeModelCost_gpIterScalingCost_le`,
  `cumulativeModelCost_gpIterScalingCost_isBigO_cubed`,
  `cumulativeModelCost_gpIterScalingCost_diag_isBigO_pow_seven`,
  `cumulativeModelCost_gpIterScalingCost_iter_isBigO_pow_four`.
* `nngpara.tex:300-324`: `cumulativeModelCost_nngpIterModelCost`,
  `nngpIterModelCost_strictAnti_of_pos`, `nngpIterScalingCost`,
  `cumulativeModelCost_nngpIterScalingCost_le`,
  `cumulativeModelCost_nngpIterScalingCost_isBigO_mul_log`,
  `tendsto_nngp_div_gp_cumulativeModelCost_zero`.

## Formalization Notes

None in the computational complexity section; see `README.md#formalization-notes` for
statement discrepancies in other sections.
-/

public section

namespace Papers.arxiv_2405_12182

open Asymptotics Filter Finset

/-! ### 1. Worst-Case Parallel Runtime Identity -/

/-- Over zero iterations, the cumulative surrogate model cost vanishes. -/
@[simp, grind =]
theorem cumulativeModelCost_zero (tMdl : ℕ → ℝ) :
    cumulativeModelCost 0 tMdl = 0 := by
  rw [cumulativeModelCost_def]; simp

/-- One-step recurrence for `cumulativeModelCost` when advancing from $K$ to $K + 1$ iterations. -/
theorem cumulativeModelCost_succ (K : ℕ) (tMdl : ℕ → ℝ) :
    cumulativeModelCost (K + 1) tMdl = cumulativeModelCost K tMdl + tMdl (K + 1) := by
  rw [cumulativeModelCost_def, cumulativeModelCost_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 K)]

/-- At $K = 0$ iterations, the parallel runtime sum equals the initial sequential coarse sweep
$N T_{\mathscr{G}}$. -/
@[simp, grind =]
theorem parallelRuntimeSum_zero (N : ℕ) (tCoarse tFine : ℝ) (tMdl : ℕ → ℝ) :
    parallelRuntimeSum N 0 tCoarse tFine tMdl = (N : ℝ) * tCoarse := by
  rw [parallelRuntimeSum_def]; simp

/-- At $K = 0$ iterations, the closed-form parallel runtime equals $N T_{\mathscr{G}}$ plus any
initial model overhead. -/
@[simp, grind =]
theorem parallelRuntimeClosed_zero (N : ℕ) (tCoarse tFine tMdlTotal : ℝ) :
    parallelRuntimeClosed N 0 tCoarse tFine tMdlTotal = (N : ℝ) * tCoarse + tMdlTotal := by
  rw [parallelRuntimeClosed_def]; simp

/-- Worst-case parallel runtime identity: summing the initialization cost $N T_{\mathscr{G}}$ and
per-iteration cost $T_{\mathscr{F}} + (N - k) T_{\mathscr{G}} + T_{\mathrm{model}}(k)$ over
$k = 1, \dots, K$ yields $K T_{\mathscr{F}} + (K + 1)(N - K / 2) T_{\mathscr{G}} +
\sum_{k=1}^K T_{\mathrm{model}}(k)$. -/
theorem parallelRuntimeSum_eq_parallelRuntimeClosed (N K : ℕ) (tCoarse tFine : ℝ)
    (tMdl : ℕ → ℝ) :
    parallelRuntimeSum N K tCoarse tFine tMdl =
      parallelRuntimeClosed N K tCoarse tFine (cumulativeModelCost K tMdl) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [parallelRuntimeSum_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), ← add_assoc,
      ← parallelRuntimeSum_def, ih, cumulativeModelCost_succ, parallelRuntimeClosed_def,
      parallelRuntimeClosed_def]
    push_cast
    ring

/-! ### 2. Parallel Speed-Up Formula, Ideal Upper Bound, and Monotonicity -/

/-- Reciprocal representation of parallel speed-up dividing numerator and denominator by the
serial runtime $N T_{\mathscr{F}}$. -/
theorem parallelSpeedup_closed_eq_inv {N : ℕ} (hN : 0 < N) (K : ℕ) (tCoarse : ℝ) {tFine : ℝ}
    (htFine : tFine ≠ 0) (tMdlTotal : ℝ) :
    parallelSpeedup N tFine (parallelRuntimeClosed N K tCoarse tFine tMdlTotal) =
      ((K : ℝ) / (N : ℝ) +
        ((K : ℝ) + 1) * (1 - (K : ℝ) / (2 * (N : ℝ))) * (tCoarse / tFine) +
        tMdlTotal / ((N : ℝ) * tFine))⁻¹ := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hRatio :
      (K : ℝ) / (N : ℝ) +
          ((K : ℝ) + 1) * (1 - (K : ℝ) / (2 * (N : ℝ))) * (tCoarse / tFine) +
          tMdlTotal / ((N : ℝ) * tFine) =
        parallelRuntimeClosed N K tCoarse tFine tMdlTotal / ((N : ℝ) * tFine) := by
    rw [parallelRuntimeClosed_def]
    field_simp [hNR, htFine]
  rw [hRatio, inv_div, parallelSpeedup_def, serialRuntime_def]

private theorem coarseCoeff_pos {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    0 < ((K : ℝ) + 1) * ((N : ℝ) - (K : ℝ) / 2) := by
  have hKR : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hKNR : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hKN
  exact mul_pos (by linarith) (by linarith)

private theorem coarseCoeff_nonneg {N K : ℕ} (hKN : K ≤ N) :
    0 ≤ ((K : ℝ) + 1) * ((N : ℝ) - (K : ℝ) / 2) := by
  have hKR : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hKNR : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hKN
  exact mul_nonneg (by linarith) (by linarith)

/-- When $K \le N$ and coarse and model costs are non-negative, the parallel runtime is at least
the unavoidable fine-solver time $K T_{\mathscr{F}}$. -/
theorem parallelRuntimeClosed_ge_fine_iters {N K : ℕ} (hKN : K ≤ N) {tCoarse : ℝ}
    (htCoarse : 0 ≤ tCoarse) (tFine : ℝ) {tMdlTotal : ℝ} (htMdl : 0 ≤ tMdlTotal) :
    (K : ℝ) * tFine ≤ parallelRuntimeClosed N K tCoarse tFine tMdlTotal := by
  rw [parallelRuntimeClosed_def]
  linarith [mul_nonneg (coarseCoeff_nonneg hKN) htCoarse]

/-- Positivity of the closed-form parallel runtime whenever $1 \le K \le N$, $T_{\mathscr{F}} > 0$,
and overheads are non-negative. -/
theorem parallelRuntimeClosed_pos {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {tCoarse tFine tMdlTotal : ℝ} (htFine : 0 < tFine) (htCoarse : 0 ≤ tCoarse)
    (htMdl : 0 ≤ tMdlTotal) :
    0 < parallelRuntimeClosed N K tCoarse tFine tMdlTotal :=
  lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hK) htFine)
    (parallelRuntimeClosed_ge_fine_iters hKN htCoarse tFine htMdl)

/-- Positivity of theoretical parallel speed-up under positive fine-solver cost and non-negative
coarse and model costs. -/
theorem parallelSpeedup_pos {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {tCoarse tFine tMdlTotal : ℝ} (htFine : 0 < tFine) (htCoarse : 0 ≤ tCoarse)
    (htMdl : 0 ≤ tMdlTotal) :
    0 < parallelSpeedup N tFine (parallelRuntimeClosed N K tCoarse tFine tMdlTotal) := by
  rw [parallelSpeedup_def, serialRuntime_def]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hK hKN)) htFine)
    (parallelRuntimeClosed_pos hK hKN htFine htCoarse htMdl)

/-- Parallel speed-up is bounded above by the ideal zero-overhead speed-up
$S_{\mathrm{alg}}^* = (K / N)^{-1} = N / K$. -/
theorem parallelSpeedup_le_idealSpeedup {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {tCoarse tFine tMdlTotal : ℝ} (htFine : 0 < tFine) (htCoarse : 0 ≤ tCoarse)
    (htMdl : 0 ≤ tMdlTotal) :
    parallelSpeedup N tFine (parallelRuntimeClosed N K tCoarse tFine tMdlTotal) ≤
      idealSpeedup N K := by
  rw [parallelSpeedup_def, serialRuntime_def, idealSpeedup_eq_div]
  have hLe :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) htFine.le)
      (mul_pos (Nat.cast_pos.mpr hK) htFine)
      (parallelRuntimeClosed_ge_fine_iters hKN htCoarse tFine htMdl)
  rwa [mul_div_mul_right (N : ℝ) (K : ℝ) htFine.ne'] at hLe

/-- Parallel speed-up attains the ideal bound $S_{\mathrm{alg}}^*$ if and only if both the
coarse-solver cost $T_{\mathscr{G}}$ and cumulative model cost $T_{\mathrm{model}}$ vanish. -/
theorem parallelSpeedup_eq_idealSpeedup_iff {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {tCoarse tFine tMdlTotal : ℝ} (htFine : 0 < tFine) (htCoarse : 0 ≤ tCoarse)
    (htMdl : 0 ≤ tMdlTotal) :
    parallelSpeedup N tFine (parallelRuntimeClosed N K tCoarse tFine tMdlTotal) =
        idealSpeedup N K ↔
      tCoarse = 0 ∧ tMdlTotal = 0 := by
  constructor
  · intro hEq
    rw [parallelSpeedup_def, serialRuntime_def, idealSpeedup_eq_div] at hEq
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hK hKN)
    have hRunPos := parallelRuntimeClosed_pos hK hKN htFine htCoarse htMdl
    have hCross := (div_eq_div_iff hRunPos.ne' hKR.ne').mp hEq
    have hRunEq : parallelRuntimeClosed N K tCoarse tFine tMdlTotal = (K : ℝ) * tFine := by
      nlinarith [hNR.ne']
    rw [parallelRuntimeClosed_def] at hRunEq
    have hCoeffPos := coarseCoeff_pos hK hKN
    have hZeroProd : ((K : ℝ) + 1) * ((N : ℝ) - (K : ℝ) / 2) * tCoarse = 0 := by
      linarith [mul_nonneg hCoeffPos.le htCoarse]
    refine ⟨(mul_eq_zero.mp hZeroProd).resolve_left hCoeffPos.ne', ?_⟩
    linarith
  · rintro ⟨rfl, rfl⟩
    rw [parallelSpeedup_def, serialRuntime_def, parallelRuntimeClosed_def, idealSpeedup_eq_div]
    simp [mul_div_mul_right _ _ htFine.ne']

/-- Theoretical parallel speed-up is antitone in the coarse-solver runtime $T_{\mathscr{G}}$. -/
theorem parallelSpeedup_anti_coarse {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {tCoarse₁ tCoarse₂ tFine tMdlTotal : ℝ} (htFine : 0 < tFine) (htC₁ : 0 ≤ tCoarse₁)
    (htC : tCoarse₁ ≤ tCoarse₂) (htMdl : 0 ≤ tMdlTotal) :
    parallelSpeedup N tFine (parallelRuntimeClosed N K tCoarse₂ tFine tMdlTotal) ≤
      parallelSpeedup N tFine (parallelRuntimeClosed N K tCoarse₁ tFine tMdlTotal) := by
  rw [parallelSpeedup_def, parallelSpeedup_def, serialRuntime_def]
  refine div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) htFine.le)
    (parallelRuntimeClosed_pos hK hKN htFine htC₁ htMdl) ?_
  rw [parallelRuntimeClosed_def, parallelRuntimeClosed_def]
  linarith [mul_le_mul_of_nonneg_left htC (coarseCoeff_nonneg hKN)]

/-- Theoretical parallel speed-up is antitone in the cumulative model cost $T_{\mathrm{model}}$. -/
theorem parallelSpeedup_anti_model {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {tCoarse tFine tMdl₁ tMdl₂ : ℝ} (htFine : 0 < tFine) (htCoarse : 0 ≤ tCoarse)
    (htM₁ : 0 ≤ tMdl₁) (htM : tMdl₁ ≤ tMdl₂) :
    parallelSpeedup N tFine (parallelRuntimeClosed N K tCoarse tFine tMdl₂) ≤
      parallelSpeedup N tFine (parallelRuntimeClosed N K tCoarse tFine tMdl₁) := by
  rw [parallelSpeedup_def, parallelSpeedup_def, serialRuntime_def]
  refine div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) htFine.le)
    (parallelRuntimeClosed_pos hK hKN htFine htCoarse htM₁) ?_
  rw [parallelRuntimeClosed_def, parallelRuntimeClosed_def]
  linarith

/-- At the worst-case iteration count $K = N$, the ideal speed-up equals $1$. -/
theorem idealSpeedup_self {N : ℕ} (hN : 1 ≤ N) :
    idealSpeedup N N = 1 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [idealSpeedup_eq_div, div_self hNR]

/-- At the sequential iteration limit $K = N$, parallel speed-up never exceeds $1$. -/
theorem parallelSpeedup_self_le_one {N : ℕ} (hN : 1 ≤ N) {tCoarse tFine tMdlTotal : ℝ}
    (htFine : 0 < tFine) (htCoarse : 0 ≤ tCoarse) (htMdl : 0 ≤ tMdlTotal) :
    parallelSpeedup N tFine (parallelRuntimeClosed N N tCoarse tFine tMdlTotal) ≤ 1 := by
  rw [← idealSpeedup_self hN]
  exact parallelSpeedup_le_idealSpeedup hN le_rfl htFine htCoarse htMdl

/-- At the sequential iteration limit $K = N$, any strictly positive coarse-solver or model cost
reduces the parallel speed-up strictly below $1$. -/
theorem parallelSpeedup_self_lt_one {N : ℕ} (hN : 1 ≤ N) {tCoarse tFine tMdlTotal : ℝ}
    (htFine : 0 < tFine) (htCoarse : 0 ≤ tCoarse) (htMdl : 0 ≤ tMdlTotal)
    (hPos : 0 < tCoarse ∨ 0 < tMdlTotal) :
    parallelSpeedup N tFine (parallelRuntimeClosed N N tCoarse tFine tMdlTotal) < 1 := by
  refine lt_of_le_of_ne (parallelSpeedup_self_le_one hN htFine htCoarse htMdl) ?_
  rw [← idealSpeedup_self hN]
  intro hEq
  rcases (parallelSpeedup_eq_idealSpeedup_iff hN le_rfl htFine htCoarse htMdl).mp hEq with
    ⟨rfl, rfl⟩
  rcases hPos with h | h <;> exact lt_irrefl 0 h

/-! ### 3. GParareal vs nnGParareal Model Cost and Asymptotic Scalability -/

/-- Positivity of `nngpSinglePredCost` is equivalent to positivity of the single-$m$-point GP cost
$T_{\mathrm{GP}_m}$. -/
theorem nngpSinglePredCost_pos_iff (d nReg nStart N : ℕ) (tGPm : ℝ) :
    0 < nngpSinglePredCost d nReg nStart N tGPm ↔ 0 < tGPm := by
  rw [nngpSinglePredCost_def]
  exact mul_pos_iff_of_pos_left (lt_of_lt_of_le zero_lt_one (le_max_right _ 1))

/-- Unlike GParareal, the per-iteration nnGParareal model cost $T_{\mathrm{nnGP}}(k)$ strictly
decreases as the iteration index $k$ increases whenever $T_{\mathrm{GP}_m} > 0$. -/
theorem nngpIterModelCost_strictAnti_of_pos (d nReg nStart N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ < k₂)
    {tGPm : ℝ} (ht : 0 < tGPm) :
    nngpIterModelCost d nReg nStart N k₂ tGPm < nngpIterModelCost d nReg nStart N k₁ tGPm := by
  rw [nngpIterModelCost_def, nngpIterModelCost_def]
  have hkR : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
  exact mul_lt_mul_of_pos_right (by linarith)
    ((nngpSinglePredCost_pos_iff d nReg nStart N tGPm).mpr ht)

/-- Closed-form cumulative nnGParareal model cost across $K$ iterations:
$\sum_{k=1}^K T_{\mathrm{nnGP}}(k) = K (N - (K + 1) / 2) T_{m\text{-nnGP}}$. -/
theorem cumulativeModelCost_nngpIterModelCost (d nReg nStart N K : ℕ) (tGPm : ℝ) :
    cumulativeModelCost K (fun k ↦ nngpIterModelCost d nReg nStart N k tGPm) =
      (K : ℝ) * ((N : ℝ) - ((K : ℝ) + 1) / 2) * nngpSinglePredCost d nReg nStart N tGPm := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [cumulativeModelCost_succ, ih, nngpIterModelCost_def]
    push_cast
    ring

/-- Per-iteration GParareal covariance-assembly, matrix-inversion, and posterior-mean prediction
scaling functional $(\frac{d}{N} \vee 1)(d (N k)^2 + (N k)^3 + (N - k) d N k)$. -/
noncomputable def gpIterScalingCost (d N k : ℕ) : ℝ :=
  max ((d : ℝ) / (N : ℝ)) 1 *
    ((d : ℝ) * ((N * k : ℕ) : ℝ) ^ 2 + ((N * k : ℕ) : ℝ) ^ 3 +
      ((N : ℝ) - (k : ℝ)) * (d : ℝ) * (N : ℝ) * (k : ℝ))

theorem gpIterScalingCost_def (d N k : ℕ) :
    gpIterScalingCost d N k =
      max ((d : ℝ) / (N : ℝ)) 1 *
        ((d : ℝ) * ((N * k : ℕ) : ℝ) ^ 2 + ((N * k : ℕ) : ℝ) ^ 3 +
          ((N : ℝ) - (k : ℝ)) * (d : ℝ) * (N : ℝ) * (k : ℝ)) := by rfl

@[simp, grind =]
theorem gpIterScalingCost_apply (d N k : ℕ) :
    gpIterScalingCost d N k =
      max ((d : ℝ) / (N : ℝ)) 1 *
        ((d : ℝ) * ((N * k : ℕ) : ℝ) ^ 2 + ((N * k : ℕ) : ℝ) ^ 3 +
          ((N : ℝ) - (k : ℝ)) * (d : ℝ) * (N : ℝ) * (k : ℝ)) := by rfl

private theorem gpIterScalingCost_nonneg_of_le {d N k : ℕ} (hkN : k ≤ N) :
    0 ≤ gpIterScalingCost d N k := by
  rw [gpIterScalingCost_def]
  have hM : 0 ≤ max ((d : ℝ) / (N : ℝ)) 1 := le_trans zero_le_one (le_max_right _ 1)
  have hSub : 0 ≤ (N : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkN)
  exact mul_nonneg hM (by positivity)

/-- Explicit upper bound on the cumulative GParareal scaling cost over $K \le N$ iterations:
$\sum_{k=1}^K T_{\mathrm{GP}}(k) \le 3 (\frac{d}{N} \vee 1)(d \vee N K) K^3 N^2$. -/
theorem cumulativeModelCost_gpIterScalingCost_le {d N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    cumulativeModelCost K (gpIterScalingCost d N) ≤
      3 * max ((d : ℝ) / (N : ℝ)) 1 * max (d : ℝ) ((N * K : ℕ) : ℝ) *
        (K : ℝ) ^ 3 * (N : ℝ) ^ 2 := by
  rw [cumulativeModelCost_def]
  let M₁ : ℝ := max ((d : ℝ) / (N : ℝ)) 1
  let M₂ : ℝ := max (d : ℝ) ((N * K : ℕ) : ℝ)
  have hM₁ : 0 ≤ M₁ := le_trans zero_le_one (le_max_right _ 1)
  have hM₂ : 0 ≤ M₂ := le_trans (Nat.cast_nonneg d) (le_max_left _ _)
  have hTerm : ∀ k ∈ Finset.Icc 1 K,
      gpIterScalingCost d N k ≤ 3 * M₁ * M₂ * (K : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
    have hdM : (d : ℝ) ≤ M₂ := le_max_left _ _
    have hNKM : (N : ℝ) * (K : ℝ) ≤ M₂ := by simp [M₂, Nat.cast_mul]
    have hkKR : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
    have hK1R : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    have hkNR : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_trans hkK hKN)
    have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hkSq : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) hkKR 2
    have h1 : (d : ℝ) * ((N * k : ℕ) : ℝ) ^ 2 ≤ M₂ * (N : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
      rw [Nat.cast_mul, mul_pow]
      have := mul_le_mul hdM (mul_le_mul_of_nonneg_left hkSq (sq_nonneg (N : ℝ)))
        (by positivity) hM₂
      linarith
    have h2 : ((N * k : ℕ) : ℝ) ^ 3 ≤ M₂ * (N : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
      rw [Nat.cast_mul]
      have hNk : (N : ℝ) * (k : ℝ) ≤ M₂ := le_trans (mul_le_mul_of_nonneg_left hkKR hNR) hNKM
      have hNkSq : ((N : ℝ) * (k : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hkSq (sq_nonneg (N : ℝ))
      have := mul_le_mul hNk hNkSq (sq_nonneg _) hM₂
      linarith
    have h3 : ((N : ℝ) - (k : ℝ)) * (d : ℝ) * (N : ℝ) * (k : ℝ) ≤
        M₂ * (N : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkK2 : (k : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      have hA : ((N : ℝ) - (k : ℝ)) * (d : ℝ) ≤ (N : ℝ) * M₂ :=
        mul_le_mul (by linarith) hdM (Nat.cast_nonneg d) hNR
      have hB : (N : ℝ) * (k : ℝ) ≤ (N : ℝ) * (K : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hkK2 hNR
      have hSub0 : 0 ≤ (N : ℝ) - (k : ℝ) := by linarith
      linarith [mul_le_mul hA hB (by positivity) (mul_nonneg hNR hM₂)]
    rw [gpIterScalingCost_def]
    linarith [mul_le_mul_of_nonneg_left (show (d : ℝ) * ((N * k : ℕ) : ℝ) ^ 2 +
      ((N * k : ℕ) : ℝ) ^ 3 + ((N : ℝ) - (k : ℝ)) * (d : ℝ) * (N : ℝ) * (k : ℝ) ≤
      3 * M₂ * (K : ℝ) ^ 2 * (N : ℝ) ^ 2 by linarith) hM₁]
  refine le_trans (Finset.sum_le_sum hTerm) ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  dsimp only [M₁, M₂]; exact le_of_eq (by ring)

/-- For fixed state dimension $d$ and iteration count $K$, the cumulative GParareal model cost
grows as $O(N^3)$ as the number of processors/intervals $N \to \infty$. -/
theorem cumulativeModelCost_gpIterScalingCost_isBigO_cubed (d K : ℕ) :
    (fun N : ℕ ↦ cumulativeModelCost K (gpIterScalingCost d N)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 3) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [cumulativeModelCost_zero]
    exact Asymptotics.isBigO_zero _ _
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3 * (K : ℝ) ^ 4, Filter.eventually_atTop.mpr ⟨max (max d K) 1, fun N hN ↦ ?_⟩⟩
    have hdN : d ≤ N := le_trans (le_max_left d K) (le_trans (le_max_left _ 1) hN)
    have hKN : K ≤ N := le_trans (le_max_right d K) (le_trans (le_max_left _ 1) hN)
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ 1) hN)
    have hNonneg : 0 ≤ cumulativeModelCost K (gpIterScalingCost d N) := by
      rw [cumulativeModelCost_def]
      exact Finset.sum_nonneg fun k hk ↦
        gpIterScalingCost_nonneg_of_le (le_trans (Finset.mem_Icc.mp hk).2 hKN)
    have hMax1 : max ((d : ℝ) / (N : ℝ)) 1 = 1 :=
      max_eq_right ((div_le_one hNR_pos).mpr (Nat.cast_le.mpr hdN))
    have hMax2 : max (d : ℝ) ((N * K : ℕ) : ℝ) = ((N * K : ℕ) : ℝ) := by
      refine max_eq_right ?_
      rw [Nat.cast_mul]
      have hdNR : (d : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hdN
      have hK1R : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
      nlinarith
    have hBound := cumulativeModelCost_gpIterScalingCost_le hK hKN (d := d)
    rw [hMax1, hMax2, Nat.cast_mul] at hBound
    rw [Real.norm_of_nonneg hNonneg, Real.norm_of_nonneg (by positivity)]
    linarith [show 3 * 1 * ((N : ℝ) * (K : ℝ)) * (K : ℝ) ^ 3 * (N : ℝ) ^ 2 =
      3 * (K : ℝ) ^ 4 * (N : ℝ) ^ 3 by ring]

/-- In the worst-case sequential regime $K = N$, the cumulative GParareal scaling cost is
$O(N^7)$ as $N \to \infty$. -/
theorem cumulativeModelCost_gpIterScalingCost_diag_isBigO_pow_seven (d : ℕ) :
    (fun N : ℕ ↦ cumulativeModelCost N (gpIterScalingCost d N)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 7) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨max d 1, fun N hN ↦ ?_⟩⟩
  have hdN : d ≤ N := le_trans (le_max_left d 1) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right d 1) hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNonneg : 0 ≤ cumulativeModelCost N (gpIterScalingCost d N) := by
    rw [cumulativeModelCost_def]
    exact Finset.sum_nonneg fun k hk ↦ gpIterScalingCost_nonneg_of_le (Finset.mem_Icc.mp hk).2
  have hMax1 : max ((d : ℝ) / (N : ℝ)) 1 = 1 :=
    max_eq_right ((div_le_one hNR_pos).mpr (Nat.cast_le.mpr hdN))
  have hMax2 : max (d : ℝ) ((N * N : ℕ) : ℝ) = ((N * N : ℕ) : ℝ) := by
    refine max_eq_right ?_
    rw [Nat.cast_mul]
    have hdNR : (d : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hdN
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    nlinarith
  have hBound := cumulativeModelCost_gpIterScalingCost_le hN1 le_rfl (d := d)
  rw [hMax1, hMax2, Nat.cast_mul] at hBound
  rw [Real.norm_of_nonneg hNonneg, Real.norm_of_nonneg (by positivity)]
  linarith [show 3 * 1 * ((N : ℝ) * (N : ℝ)) * (N : ℝ) ^ 3 * (N : ℝ) ^ 2 =
    3 * (N : ℝ) ^ 7 by ring]

/-- At fixed dimension $d$ and interval count $N$, the cumulative GParareal scaling cost across $k$
iterations grows as $O(k^4)$ as $k \to \infty$. -/
theorem cumulativeModelCost_gpIterScalingCost_iter_isBigO_pow_four (d N : ℕ) :
    (fun k : ℕ ↦ cumulativeModelCost k (gpIterScalingCost d N)) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ 4) := by
  let M : ℝ := max ((d : ℝ) / (N : ℝ)) 1
  let B : ℝ := 2 * (d : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) ^ 3 + (d : ℝ) * (N : ℝ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨M * B, Filter.eventually_atTop.mpr ⟨1, fun K _hK ↦ ?_⟩⟩
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_right _ 1)
  have hTerm : ∀ j ∈ Finset.Icc 1 K, ‖gpIterScalingCost d N j‖ ≤ M * B * (K : ℝ) ^ 3 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjK⟩
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
    have hjKR : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hjK
    have hj2 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 3 := by nlinarith
    have hj13 : (j : ℝ) ≤ (j : ℝ) ^ 3 := by nlinarith
    have hj3K : (j : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg j) hjKR 3
    rw [gpIterScalingCost_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    have hSubAbs : |((N : ℝ) - (j : ℝ)) * (d : ℝ) * (N : ℝ) * (j : ℝ)| ≤
        (d : ℝ) * (N : ℝ) ^ 2 * (j : ℝ) + (d : ℝ) * (N : ℝ) * (j : ℝ) ^ 2 := by
      rw [show ((N : ℝ) - (j : ℝ)) * (d : ℝ) * (N : ℝ) * (j : ℝ) =
        (d : ℝ) * (N : ℝ) ^ 2 * (j : ℝ) - (d : ℝ) * (N : ℝ) * (j : ℝ) ^ 2 by ring]
      refine le_trans (abs_sub _ _) ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hInnerAbs :
        |(d : ℝ) * ((N * j : ℕ) : ℝ) ^ 2 + ((N * j : ℕ) : ℝ) ^ 3 +
            ((N : ℝ) - (j : ℝ)) * (d : ℝ) * (N : ℝ) * (j : ℝ)| ≤
          B * (K : ℝ) ^ 3 := by
      have hdN2 : 0 ≤ (d : ℝ) * (N : ℝ) ^ 2 := by positivity
      have hdN : 0 ≤ (d : ℝ) * (N : ℝ) := by positivity
      have hStep1 :
          |(d : ℝ) * ((N * j : ℕ) : ℝ) ^ 2 + ((N * j : ℕ) : ℝ) ^ 3 +
              ((N : ℝ) - (j : ℝ)) * (d : ℝ) * (N : ℝ) * (j : ℝ)| ≤
            B * (j : ℝ) ^ 3 := by
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_of_nonneg (by positivity), Nat.cast_mul, mul_pow, mul_pow]
        dsimp only [B]
        linarith [mul_le_mul_of_nonneg_left hj2 hdN2,
          mul_le_mul_of_nonneg_left hj13 hdN2, mul_le_mul_of_nonneg_left hj2 hdN]
      exact le_trans hStep1 (mul_le_mul_of_nonneg_left hj3K (by positivity))
    linarith [mul_le_mul_of_nonneg_left hInnerAbs hM]
  rw [cumulativeModelCost_def, Real.norm_of_nonneg (by positivity : 0 ≤ (K : ℝ) ^ 4)]
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hTerm) ?_)
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring_nf; rfl

/-- Per-iteration nnGParareal + kd-tree scaling cost functional combining $(N - k)$ local $m$-NN
GP fits/queries with $O(N \log(k N))$ kd-tree insertion updates. -/
noncomputable def nngpIterScalingCost (d m nReg nStart N k : ℕ) : ℝ :=
  ((N : ℝ) - (k : ℝ)) * max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1 *
      (max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2 + Real.log ((k * N : ℕ) : ℝ)) +
    (N : ℝ) * Real.log ((k * N : ℕ) : ℝ)

theorem nngpIterScalingCost_def (d m nReg nStart N k : ℕ) :
    nngpIterScalingCost d m nReg nStart N k =
      ((N : ℝ) - (k : ℝ)) * max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1 *
          (max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2 + Real.log ((k * N : ℕ) : ℝ)) +
        (N : ℝ) * Real.log ((k * N : ℕ) : ℝ) := by rfl

@[simp, grind =]
theorem nngpIterScalingCost_apply (d m nReg nStart N k : ℕ) :
    nngpIterScalingCost d m nReg nStart N k =
      ((N : ℝ) - (k : ℝ)) * max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1 *
          (max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2 + Real.log ((k * N : ℕ) : ℝ)) +
        (N : ℝ) * Real.log ((k * N : ℕ) : ℝ) := by rfl

private theorem nngpIterScalingCost_nonneg {d m nReg nStart N k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) : 0 ≤ nngpIterScalingCost d m nReg nStart N k := by
  rw [nngpIterScalingCost_def]
  have hLogNonneg : 0 ≤ Real.log ((k * N : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_le_mul hk1 (le_trans hk1 hkN))
  have hSubNonneg : 0 ≤ (N : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkN)
  have hM : 0 ≤ max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1 :=
    le_trans zero_le_one (le_max_right _ 1)
  have hCm : 0 ≤ max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2 :=
    mul_nonneg (le_trans (Nat.cast_nonneg d) (le_max_left _ _)) (sq_nonneg _)
  positivity

/-- Explicit upper bound on the cumulative nnGParareal + kd-tree scaling cost over $1 \le K \le N$
iterations: $\sum_{k=1}^K T_{\mathrm{nnGP}}(k) \le
2 ((d n_{\mathrm{reg}} n_{\mathrm{start}}) / N \vee 1) K N ((d \vee m) m^2 + \log(K N))$. -/
theorem cumulativeModelCost_nngpIterScalingCost_le {d m nReg nStart N K : ℕ} (hK : 1 ≤ K)
    (hKN : K ≤ N) :
    cumulativeModelCost K (nngpIterScalingCost d m nReg nStart N) ≤
      2 * max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1 * (K : ℝ) * (N : ℝ) *
        (max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2 + Real.log ((K * N : ℕ) : ℝ)) := by
  rw [cumulativeModelCost_def]
  let M : ℝ := max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1
  let Cm : ℝ := max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2
  let LK : ℝ := Real.log ((K * N : ℕ) : ℝ)
  have hN1 : 1 ≤ N := le_trans hK hKN
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hCm0 : 0 ≤ Cm := mul_nonneg (le_trans (Nat.cast_nonneg d) (le_max_left _ _)) (sq_nonneg _)
  have hTerm : ∀ k ∈ Finset.Icc 1 K,
      nngpIterScalingCost d m nReg nStart N k ≤ 2 * M * (N : ℝ) * (Cm + LK) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
    have hkN_pos : (0 : ℝ) < ((k * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hLogNonneg : 0 ≤ Real.log ((k * N : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_le_mul hk1 hN1)
    have hLogLe : Real.log ((k * N : ℕ) : ℝ) ≤ LK :=
      Real.log_le_log hkN_pos (by exact_mod_cast Nat.mul_le_mul_right N hkK)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : ((N : ℝ) - (k : ℝ)) * M * (Cm + Real.log ((k * N : ℕ) : ℝ)) ≤
        (N : ℝ) * M * (Cm + LK) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hM0) (by linarith) (by linarith)
        (mul_nonneg (Nat.cast_nonneg N) hM0)
    have hB : Real.log ((k * N : ℕ) : ℝ) ≤ M * (Cm + LK) :=
      le_trans (by linarith) (mul_le_mul_of_nonneg_right hM1 (by linarith))
    rw [nngpIterScalingCost_def]
    linarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg N)]
  refine le_trans (Finset.sum_le_sum hTerm) ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  dsimp only [M, Cm, LK]; exact le_of_eq (by ring)

private theorem cumulativeModelCost_nngp_large_N {d m nReg nStart K N : ℕ} (hK : 1 ≤ K)
    (hN : max (max K (d * nReg * nStart)) 2 ≤ N) :
    0 ≤ cumulativeModelCost K (nngpIterScalingCost d m nReg nStart N) ∧
      cumulativeModelCost K (nngpIterScalingCost d m nReg nStart N) ≤
        2 * (K : ℝ) * (N : ℝ) *
          (max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2 + 2 * Real.log (N : ℝ)) := by
  have hKN : K ≤ N := le_trans (le_max_left K _) (le_trans (le_max_left _ 2) hN)
  have hDN : d * nReg * nStart ≤ N :=
    le_trans (le_max_right K _) (le_trans (le_max_left _ 2) hN)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ 2) hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNonneg : 0 ≤ cumulativeModelCost K (nngpIterScalingCost d m nReg nStart N) := by
    rw [cumulativeModelCost_def]
    exact Finset.sum_nonneg fun k hk ↦
      nngpIterScalingCost_nonneg (Finset.mem_Icc.mp hk).1
        (le_trans (Finset.mem_Icc.mp hk).2 hKN)
  have hMax1 : max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1 = 1 :=
    max_eq_right ((div_le_one hNR_pos).mpr (Nat.cast_le.mpr hDN))
  have hLogKN : Real.log ((K * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hKN_pos : (0 : ℝ) < ((K * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK (by omega)
    have hKN_le : ((K * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [Nat.cast_mul, sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKN) hNR_pos.le
    calc
      Real.log ((K * N : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hKN_pos hKN_le
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  refine ⟨hNonneg, ?_⟩
  have hB := cumulativeModelCost_nngpIterScalingCost_le hK hKN
    (d := d) (m := m) (nReg := nReg) (nStart := nStart)
  rw [hMax1] at hB
  linarith [mul_le_mul_of_nonneg_left hLogKN (by positivity : 0 ≤ 2 * (K : ℝ) * (N : ℝ))]

/-- For fixed $d, m, n_{\mathrm{reg}}, n_{\mathrm{start}}, K$, the cumulative nnGParareal +
kd-tree cost scales as $O(N \log N)$ as the interval/processor count $N \to \infty$. -/
theorem cumulativeModelCost_nngpIterScalingCost_isBigO_mul_log (d m nReg nStart K : ℕ) :
    (fun N : ℕ ↦ cumulativeModelCost K (nngpIterScalingCost d m nReg nStart N)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [cumulativeModelCost_zero]
    exact Asymptotics.isBigO_zero _ _
  · let Cm : ℝ := max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2
    let c : ℝ := 2 * (K : ℝ) * (Cm / Real.log 2 + 2)
    rw [Asymptotics.isBigO_iff]
    refine ⟨c, Filter.eventually_atTop.mpr ⟨max (max K (d * nReg * nStart)) 2, fun N hN ↦ ?_⟩⟩
    rcases cumulativeModelCost_nngp_large_N hK hN
        (d := d) (m := m) (nReg := nReg) (nStart := nStart) with ⟨hNonneg, hBound⟩
    have hNR2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr (le_trans (le_max_right _ 2) hN)
    have hLog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hLogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two hNR2
    have hLogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hLog2_pos hLogN_ge
    have hCm0 : 0 ≤ Cm :=
      mul_nonneg (le_trans (Nat.cast_nonneg d) (le_max_left _ _)) (sq_nonneg _)
    have hCmLe : Cm ≤ Cm / Real.log 2 * Real.log (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ((one_le_div hLog2_pos).mpr hLogN_ge) hCm0
      linarith [show Cm * (Real.log (N : ℝ) / Real.log 2) =
        Cm / Real.log 2 * Real.log (N : ℝ) by ring]
    rw [Real.norm_of_nonneg hNonneg,
      Real.norm_of_nonneg (mul_nonneg (by linarith) hLogN_pos.le)]
    have hSumLe : Cm + 2 * Real.log (N : ℝ) ≤ (Cm / Real.log 2 + 2) * Real.log (N : ℝ) := by
      linarith
    linarith [le_trans hBound (mul_le_mul_of_nonneg_left hSumLe
      (by positivity : 0 ≤ 2 * (K : ℝ) * (N : ℝ))),
      show 2 * (K : ℝ) * (N : ℝ) * ((Cm / Real.log 2 + 2) * Real.log (N : ℝ)) =
        c * ((N : ℝ) * Real.log (N : ℝ)) by ring]

/-- Asymptotic dominance of nnGParareal over GParareal: for any fixed $d, m, n_{\mathrm{reg}},
n_{\mathrm{start}}$ and $K \ge 1$, the ratio of cumulative model costs
$T_{\mathrm{nnGP}} / T_{\mathrm{GP}}$ converges to $0$ as $N \to \infty$. -/
theorem tendsto_nngp_div_gp_cumulativeModelCost_zero (d m nReg nStart : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    Filter.Tendsto
      (fun N : ℕ ↦
        cumulativeModelCost K (nngpIterScalingCost d m nReg nStart N) /
          cumulativeModelCost K (gpIterScalingCost d N))
      Filter.atTop (nhds 0) := by
  let Cm : ℝ := max (d : ℝ) (m : ℝ) * (m : ℝ) ^ 2
  let C : ℝ := 2 * (K : ℝ) * (Cm + 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := C)) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨K, fun N hKN ↦ div_nonneg ?_ ?_⟩
    · rw [cumulativeModelCost_def]
      exact Finset.sum_nonneg fun k hk ↦
        nngpIterScalingCost_nonneg (Finset.mem_Icc.mp hk).1
          (le_trans (Finset.mem_Icc.mp hk).2 hKN)
    · rw [cumulativeModelCost_def]
      exact Finset.sum_nonneg fun k hk ↦
        gpIterScalingCost_nonneg_of_le (le_trans (Finset.mem_Icc.mp hk).2 hKN)
  · refine Filter.eventually_atTop.mpr ⟨max (max K (d * nReg * nStart)) 2, fun N hN ↦ ?_⟩
    rcases cumulativeModelCost_nngp_large_N hK hN
        (d := d) (m := m) (nReg := nReg) (nStart := nStart) with ⟨_, hBound⟩
    have hKN : K ≤ N := le_trans (le_max_left K _) (le_trans (le_max_left _ 2) hN)
    have hNR2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr (le_trans (le_max_right _ 2) hN)
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hCm0 : 0 ≤ Cm :=
      mul_nonneg (le_trans (Nat.cast_nonneg d) (le_max_left _ _)) (sq_nonneg _)
    have hNumBound :
        cumulativeModelCost K (nngpIterScalingCost d m nReg nStart N) ≤ C * (N : ℝ) ^ 2 := by
      have hInner : Cm + 2 * Real.log (N : ℝ) ≤ (Cm + 2) * (N : ℝ) := by
        nlinarith [Real.log_le_self hNR_pos.le]
      linarith [le_trans hBound (mul_le_mul_of_nonneg_left hInner
        (by positivity : 0 ≤ 2 * (K : ℝ) * (N : ℝ))),
        show 2 * (K : ℝ) * (N : ℝ) * ((Cm + 2) * (N : ℝ)) = C * (N : ℝ) ^ 2 by ring]
    have hDenLower : (N : ℝ) ^ 3 ≤ cumulativeModelCost K (gpIterScalingCost d N) := by
      rw [cumulativeModelCost_def]
      refine le_trans ?_ (Finset.single_le_sum
        (fun k hk ↦ gpIterScalingCost_nonneg_of_le (le_trans (Finset.mem_Icc.mp hk).2 hKN))
        (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩))
      rw [gpIterScalingCost_def]
      simp only [mul_one, Nat.cast_one]
      have hM : 1 ≤ max ((d : ℝ) / (N : ℝ)) 1 := le_max_right _ 1
      have hSub : 0 ≤ ((N : ℝ) - 1) * (d : ℝ) * (N : ℝ) :=
        mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg d)) hNR_pos.le
      have hIn : (N : ℝ) ^ 3 ≤
          (d : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) ^ 3 + ((N : ℝ) - 1) * (d : ℝ) * (N : ℝ) := by
        linarith [show 0 ≤ (d : ℝ) * (N : ℝ) ^ 2 by positivity]
      linarith [mul_le_mul hM hIn (by positivity) (le_trans zero_le_one hM)]
    have hDenPos : 0 < cumulativeModelCost K (gpIterScalingCost d N) :=
      lt_of_lt_of_le (by positivity) hDenLower
    calc
      cumulativeModelCost K (nngpIterScalingCost d m nReg nStart N) /
          cumulativeModelCost K (gpIterScalingCost d N)
        ≤ (C * (N : ℝ) ^ 2) / (N : ℝ) ^ 3 :=
          le_trans (div_le_div_of_nonneg_right hNumBound hDenPos.le)
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hDenLower)
      _ = C / (N : ℝ) := by field_simp [hNR_pos.ne']

end Papers.arxiv_2405_12182
