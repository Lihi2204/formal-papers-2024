module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.UniversalBacktrackingDefs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Universal Stepsize Backtracking for the Newton Method

Universal stepsize backtracking procedure (`UN`), inner-loop termination under local-norm Hölder
smoothness, adaptive regularization upper bounds against the universal smoothness functional,
total oracle-call complexity, and global convergence rate guarantees on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- **Universal backtracking inner loop and coupled iterate evolution**:
  - `Papers.arxiv_2405_18926.unTheta`, `Papers.arxiv_2405_18926.unTheta_def`,
    `Papers.arxiv_2405_18926.unStepsize`, `Papers.arxiv_2405_18926.unStepsize_def`,
    `Papers.arxiv_2405_18926.unCandidate`, `Papers.arxiv_2405_18926.unCandidate_def`.
  - `Papers.arxiv_2405_18926.unAccepts`, `Papers.arxiv_2405_18926.unAccepts_def`,
    `Papers.arxiv_2405_18926.unAccepts_iff`, `Papers.arxiv_2405_18926.unAccepts_iff_div_le`,
    `Papers.arxiv_2405_18926.unAccepts_of_gradient_eq_zero`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.dampedNewton_decrease_of_unAccepts`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.localDualNorm_dampedNewton_le_of_unAccepts`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.unAccepts_of_ge`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.exists_unInnerSteps`.
  - `Papers.arxiv_2405_18926.unInnerSteps`, `Papers.arxiv_2405_18926.unInnerSteps_def`,
    `Papers.arxiv_2405_18926.unInnerSteps_spec`, `Papers.arxiv_2405_18926.unInnerSteps_min`,
    `Papers.arxiv_2405_18926.unStepPair`, `Papers.arxiv_2405_18926.unRun`,
    `Papers.arxiv_2405_18926.unSeq`, `Papers.arxiv_2405_18926.unSigmaSeq`,
    `Papers.arxiv_2405_18926.unStepCount`, `Papers.arxiv_2405_18926.unTotalCalls`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.localDualNorm_unSeq_succ_le`.
- **Universal smoothness parameter, regularization bound, and oracle-call complexity**:
  - `Papers.arxiv_2405_18926.universalParamAt`, `Papers.arxiv_2405_18926.universalParam`,
    `Papers.arxiv_2405_18926.unSigmaSeq_succ_le_universalParam`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.unSigmaSeq_succ_le_universalParamAt`,
    `Papers.arxiv_2405_18926.unTotalCalls_eq_two_mul_add_log`,
    `Papers.arxiv_2405_18926.unTotalCalls_le`,
    `Papers.arxiv_2405_18926.sum_unStepCount_le`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.unTotalCalls_le`,
    `Papers.arxiv_2405_18926.exists_counterexample_lemma_seven_small_backtracking_factor`.
- **Global convergence of universal backtracking**:
  - `Papers.arxiv_2405_18926.hasOneStepDecrease_unSeq`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.hasOneStepDecrease_unSeq`,
    `Papers.arxiv_2405_18926.suboptimality_unSeq_le`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.suboptimality_unSeq_le`,
    `Papers.arxiv_2405_18926.exists_counterexample_theorem_five_large_sigma_zero`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`):
  - Algorithm 2 (`\label{alg:un}`, lines 594–616): `unTheta`, `unStepsize`, `unCandidate`,
    `unAccepts`, `unInnerSteps`, `unStepPair`, `unRun`, `unSeq`, `unSigmaSeq`, `unStepCount`,
    `unTotalCalls`, `IsLocalHolderSmoothQ.exists_unInnerSteps`.
  - Section 6 (`\label{sec:un}`, lines 622–642, proof lines 1817–1846):
    `universalParamAt`, `universalParam`, `unSigmaSeq_succ_le_universalParam`,
    `unTotalCalls_eq_two_mul_add_log`, `unTotalCalls_le`, `sum_unStepCount_le`,
    `exists_counterexample_lemma_seven_small_backtracking_factor`.
  - Section 6 (`\label{th:global_universal}`, lines 644–652, proof lines 1848–1873):
    `hasOneStepDecrease_unSeq`, `suboptimality_unSeq_le`,
    `IsLocalHolderSmoothQ.suboptimality_unSeq_le`,
    `exists_counterexample_theorem_five_large_sigma_zero`.

## Formalization notes

- **Conflation of the backtracking factor `c > 1` with the Hessian-change parameter `γ > 0` in
  `\label{alg:un}`, and `\label{th:global_universal}` (`UN.tex`, lines 597,
  640, 649, and 1830–1844, `arXiv:2405.18926v2`)**:
  The macro `\cbound` (`= γ`) denotes both the Hessian-stability lower bound `γ > 0` in
  `\label{def:cbound}` (typically `γ ∈ (0, 1]`, e.g. `γ = μ / L`) and the multiplicative
  backtracking factor `> 1` in `\label{alg:un}` (written `c` in `\log_c` at lines 640 and
  1842–1844). In the `j_k = 0` branch of `\label{le:universal}` (lines 1830–1835), preserving
  `σ_{k+1} = σ_k / c ≤ H(x^k)` from `σ_k ≤ H(x^{k-1})` and consecutive gradient growth
  `g_k / g_{k-1} ≤ 2 / √γ` requires `(max 1 (2 / √γ)) ^ β ≤ c`;
  `exists_counterexample_lemma_seven_small_backtracking_factor` exhibits a smooth strictly convex
  objective on `EuclideanSpace ℝ (Fin 1)` with `1 < c < 2 / √γ` on which `σ_2 > H(x^1)`.
  Separating `c` and `γ` and propagating `γ⁻¹` from `\label{le:one_step_to_rate}` replaces
  `4 γ^2 (q - 1)` in `\label{th:global_universal}` (line 649) by `4 c γ⁻¹ (q - 1)`.
- **Omitted initialization bound `0 < σ₀ ≤ H(x^0)` in the statement of `\label{th:global_universal}`
  (`UN.tex`, lines 644–652, `arXiv:2405.18926v2`)**:
  `\label{alg:un}` allows arbitrary `σ₀`, whereas the proof of `\label{th:global_universal}`
  (lines 1858–1862) relies on `θ_{k, j_k} ≤ c * (9 M_q)^{1/(q-1)} g_k^{(q-2)/(q-1)}`, which at
  `j_k = 0` requires the upper bound `σ_k ≤ H(x^{k-1})` from `\label{le:universal}` and hence
  `0 < σ₀ ≤ H(x^0)`. `exists_counterexample_theorem_five_large_sigma_zero` shows on
  `f(z) = (1 / 2) ‖z‖^2` that without `σ₀ ≤ H(x^0)`, a large initial `σ₀` stalls `UN` so that
  `f(x^k) - f(x_star)` strictly exceeds the rate bound.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926


section UniversalParameter

variable {d : ℕ}

private lemma unTheta_pred_lt_rnTheta_of_pos
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q β c σ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : IsLocalHolderSmoothQ f q M_q) (hc : 0 < c) (hσ : 0 < σ)
    (hg : 0 < localDualNorm f x (gradient f x)) (hj : 0 < unInnerSteps f β c σ x) :
    unTheta f β c σ x (unInnerSteps f β c σ x - 1) < rnTheta f q M_q x := by
  have hmin := unInnerSteps_min (Nat.sub_lt hj one_pos)
  have hθ_pos := unTheta_pos β hc hσ hg (unInnerSteps f β c σ x - 1)
  by_contra hge
  rw [rnTheta_def] at hge
  exact hmin (hf.unAccepts_of_ge x hθ_pos (not_lt.mp hge))

private lemma universalParamAt_prev_le_mul_of_ratio_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q β c : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hf : IsLocalHolderSmoothQ f q M_q) (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hgx : 0 < localDualNorm f x (gradient f x)) (hgy : 0 < localDualNorm f y (gradient f y))
    {R : ℝ} (hR1 : 1 ≤ R)
    (hratio : localDualNorm f y (gradient f y) ≤ R * localDualNorm f x (gradient f x))
    (hRc : R ^ β ≤ c) :
    universalParamAt f q M_q β x ≤ c * universalParamAt f q M_q β y := by
  let r : ℝ := β - (q - 2) / (q - 1)
  have hq_mem := hf.q_mem_Icc
  have hq1_pos : 0 < q - 1 := by linarith [hq_mem.1]
  have hq_frac_nn : 0 ≤ (q - 2) / (q - 1) := div_nonneg (by linarith [hq_mem.1]) hq1_pos.le
  have hq_frac_le : (q - 2) / (q - 1) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hq1_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hq_mem.2]
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith [hβ.1]
  have hr_le : r ≤ β := by dsimp [r]; linarith
  have hpow_le : (localDualNorm f y (gradient f y) / localDualNorm f x (gradient f x)) ^ r ≤ c :=
    (Real.rpow_le_rpow (div_nonneg hgy.le hgx.le) ((div_le_iff₀ hgx).mpr hratio) hr_nn).trans
      ((Real.rpow_le_rpow_of_exponent_le hR1 hr_le).trans hRc)
  have hg_rpow : localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1) - β) ≤
      c * localDualNorm f y (gradient f y) ^ ((q - 2) / (q - 1) - β) := by
    rw [show (q - 2) / (q - 1) - β = -r by dsimp [r]; ring]
    have hident : localDualNorm f x (gradient f x) ^ (-r) =
        (localDualNorm f y (gradient f y) / localDualNorm f x (gradient f x)) ^ r *
          localDualNorm f y (gradient f y) ^ (-r) := by
      rw [Real.div_rpow hgy.le hgx.le r, div_mul_eq_mul_div, Real.rpow_neg hgy.le,
        Real.rpow_neg hgx.le]
      field_simp [(Real.rpow_pos_of_pos hgy r).ne', (Real.rpow_pos_of_pos hgx r).ne']
    rw [hident]
    exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hgy (-r)).le
  rw [universalParamAt_def, universalParamAt_def, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg_rpow (Real.rpow_nonneg (by linarith [hf.nonneg]) _)

/-- Adaptive regularization upper bound along universal backtracking: if `(q i, M i)` is a
nonempty family of valid Hölder smoothness parameterizations, `β ∈ [2 / 3, 1]`,
`0 < σ₀ ≤ universalParam f q M β x₀`, `HasBoundedHessianChange` holds with parameter `γ`, `1 < c`,
and `(max 1 (2 / √γ)) ^ β ≤ c`, then whenever `0 < ‖∇f(x_t)‖_{x_t}^*` for all `t ≤ k`, we have
`σ_{k+1} ≤ universalParam f q M β x_k`. -/
theorem unSigmaSeq_succ_le_universalParam {ι : Type*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M : ι → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {β c σ₀ γ : ℝ} {k : ℕ}
    (hf : ∀ i, IsLocalHolderSmoothQ f (q i) (M i))
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParam f q M β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c)
    (hg_pos : ∀ t ≤ k,
      0 < localDualNorm f (unSeq f β c x₀ σ₀ t) (gradient f (unSeq f β c x₀ σ₀ t))) :
    unSigmaSeq f β c x₀ σ₀ (k + 1) ≤ universalParam f q M β (unSeq f β c x₀ σ₀ k) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ (hf i).nonneg
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  induction k with
  | zero =>
    rw [universalParam_def]; refine le_ciInf fun i ↦ ?_
    let j₀ := unStepCount f β c x₀ σ₀ 0
    rcases Nat.eq_zero_or_pos j₀ with hj₀ | hj₀_pos
    · rw [unSigmaSeq_succ, show unStepCount f β c x₀ σ₀ 0 = 0 from hj₀]
      simp only [CharP.cast_eq_zero, zero_sub, zpow_neg, zpow_one, unSigmaSeq_zero, unSeq_zero]
      exact (mul_le_of_le_one_left hσ₀_pos.le (inv_le_one_of_one_le₀ hc_gt.le)).trans
        (hσ₀_le.trans (universalParam_le f q hM_nn β x₀ i))
    · have hg0 : 0 < localDualNorm f x₀ (gradient f x₀) := by simpa using hg_pos 0 le_rfl
      have hj₀_inner : 0 < unInnerSteps f β c σ₀ x₀ := by
        simpa [j₀, unStepCount_def] using hj₀_pos
      have hlt := unTheta_pred_lt_rnTheta_of_pos (hf i) hc_pos hσ₀_pos hg0 hj₀_inner
      have hj_zpow : c ^ ((j₀ : ℤ) - 1) = c ^ (unInnerSteps f β c σ₀ x₀ - 1) := by
        have heq : (j₀ : ℤ) - 1 = ((unInnerSteps f β c σ₀ x₀ - 1 : ℕ) : ℤ) := by
          have : j₀ = unInnerSteps f β c σ₀ x₀ := by simp [j₀, unStepCount_def]
          omega
        rw [heq, zpow_natCast]
      rw [unSigmaSeq_succ, unSigmaSeq_zero, unSeq_zero,
        show unStepCount f β c x₀ σ₀ 0 = j₀ from rfl, hj_zpow]
      rw [← universalParamAt_mul_rpow (q i) (M i) β hg0, unTheta_def] at hlt
      exact (lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos hg0 β).le).le
  | succ m ih =>
    have ih_m := ih (fun t ht ↦ hg_pos t (Nat.le_succ_of_le ht))
    rw [universalParam_def]; refine le_ciInf fun i ↦ ?_
    let xm := unSeq f β c x₀ σ₀ m
    let xk := unSeq f β c x₀ σ₀ (m + 1)
    let σk := unSigmaSeq f β c x₀ σ₀ (m + 1)
    let jk := unStepCount f β c x₀ σ₀ (m + 1)
    have hgm : 0 < localDualNorm f xm (gradient f xm) := hg_pos m (Nat.le_succ m)
    have hgk : 0 < localDualNorm f xk (gradient f xk) := hg_pos (m + 1) le_rfl
    have hσk_pos : 0 < σk := unSigmaSeq_pos hc_pos hσ₀_pos (m + 1)
    rcases Nat.eq_zero_or_pos jk with hjk0 | hjk_pos
    · rw [unSigmaSeq_succ, show unStepCount f β c x₀ σ₀ (m + 1) = 0 from hjk0]
      simp only [CharP.cast_eq_zero, zero_sub, zpow_neg, zpow_one]
      have hσk_le := ih_m.trans (universalParam_le f q hM_nn β xm i)
      have hratio : localDualNorm f xk (gradient f xk) ≤
          max 1 (2 / Real.sqrt γ) * localDualNorm f xm (gradient f xm) :=
        ((hf i₀).localDualNorm_unSeq_succ_le hγ hc_gt hσ₀_pos m).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hgm.le)
      exact (inv_mul_le_iff₀ hc_pos).mpr (hσk_le.trans
        (universalParamAt_prev_le_mul_of_ratio_le (hf i) hβ hgm hgk (le_max_left 1 _) hratio hc_ge))
    · have hjk_inner : 0 < unInnerSteps f β c σk xk := by rwa [← unStepCount_def]
      have hlt := unTheta_pred_lt_rnTheta_of_pos (hf i) hc_pos hσk_pos hgk hjk_inner
      have hj_zpow : c ^ ((jk : ℤ) - 1) = c ^ (unInnerSteps f β c σk xk - 1) := by
        have heq : (jk : ℤ) - 1 = ((unInnerSteps f β c σk xk - 1 : ℕ) : ℤ) := by
          have : jk = unInnerSteps f β c σk xk := unStepCount_def f β c x₀ σ₀ (m + 1)
          omega
        rw [heq, zpow_natCast]
      rw [unSigmaSeq_succ, show unStepCount f β c x₀ σ₀ (m + 1) = jk from rfl, hj_zpow]
      rw [← universalParamAt_mul_rpow (q i) (M i) β hgk, unTheta_def] at hlt
      exact (lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos hgk β).le).le

/-- Single-parameter specialization of `unSigmaSeq_succ_le_universalParam`. -/
theorem IsLocalHolderSmoothQ.unSigmaSeq_succ_le_universalParamAt
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q β c σ₀ γ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c)
    (hg_pos : ∀ t ≤ k,
      0 < localDualNorm f (unSeq f β c x₀ σ₀ t) (gradient f (unSeq f β c x₀ σ₀ t))) :
    unSigmaSeq f β c x₀ σ₀ (k + 1) ≤ universalParamAt f q M_q β (unSeq f β c x₀ σ₀ k) := by
  have h := unSigmaSeq_succ_le_universalParam (ι := Unit)
    (q := fun _ ↦ q) (M := fun _ ↦ M_q) (fun _ ↦ hf) hγ hβ hσ₀_pos
    (by simpa [universalParam_def] using hσ₀_le) hc_gt hc_ge hg_pos
  simpa [universalParam_def] using h

/-- Exact telescoping identity relating cumulative evaluations `unTotalCalls` to `σ_K / σ₀`:
`(unTotalCalls f β c x₀ σ₀ K : ℝ) = 2 * K + Real.log (σ_K / σ₀) / Real.log c` for `1 < c` and
`0 < σ₀`. -/
theorem unTotalCalls_eq_two_mul_add_log
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {β c σ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hc : 1 < c) (hσ₀ : 0 < σ₀) (K : ℕ) :
    (unTotalCalls f β c x₀ σ₀ K : ℝ) =
      2 * (K : ℝ) + Real.log (unSigmaSeq f β c x₀ σ₀ K / σ₀) / Real.log c := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hlogc_ne : Real.log c ≠ 0 := (Real.log_pos hc).ne'
  induction K with
  | zero => simp [div_self hσ₀.ne']
  | succ m ih =>
    let σm := unSigmaSeq f β c x₀ σ₀ m
    let jm := unStepCount f β c x₀ σ₀ m
    have hσm_pos : 0 < σm := unSigmaSeq_pos hc_pos hσ₀ m
    have hstep_div :
        unSigmaSeq f β c x₀ σ₀ (m + 1) / σ₀ = c ^ ((jm : ℤ) - 1) * (σm / σ₀) := by
      rw [unSigmaSeq_succ]; change c ^ ((jm : ℤ) - 1) * σm / σ₀ = _; ring
    have hlog_step :
        Real.log (unSigmaSeq f β c x₀ σ₀ (m + 1) / σ₀) / Real.log c =
          ((jm : ℝ) - 1) + Real.log (σm / σ₀) / Real.log c := by
      rw [hstep_div, Real.log_mul (zpow_pos hc_pos _).ne' (div_pos hσm_pos hσ₀).ne',
        Real.log_zpow, add_div, mul_div_cancel_right₀ _ hlogc_ne]
      push_cast; rfl
    rw [unTotalCalls_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one, ih, hlog_step, Nat.cast_add,
      Nat.cast_one]
    change 2 * (m : ℝ) + Real.log (σm / σ₀) / Real.log c + (1 + (jm : ℝ)) =
      2 * ((m : ℝ) + 1) + ((jm : ℝ) - 1 + Real.log (σm / σ₀) / Real.log c)
    ring

/-- Oracle-call complexity bound for universal backtracking: after `1 ≤ K` outer iterations with
`0 < ‖∇f(x_t)‖_{x_t}^*` for all `t < K`, total inner-loop evaluations satisfy
`N_K ≤ 2 * K + Real.log (universalParam f q M β x_{K-1} / σ₀) / Real.log c`. -/
theorem unTotalCalls_le {ι : Type*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M : ι → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {β c σ₀ γ : ℝ} {K : ℕ}
    (hf : ∀ i, IsLocalHolderSmoothQ f (q i) (M i))
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParam f q M β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (hK : 1 ≤ K)
    (hg_pos : ∀ t < K,
      0 < localDualNorm f (unSeq f β c x₀ σ₀ t) (gradient f (unSeq f β c x₀ σ₀ t))) :
    (unTotalCalls f β c x₀ σ₀ K : ℝ) ≤
      2 * (K : ℝ) +
        Real.log (universalParam f q M β (unSeq f β c x₀ σ₀ (K - 1)) / σ₀) / Real.log c := by
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hσK_le : unSigmaSeq f β c x₀ σ₀ K ≤ universalParam f q M β (unSeq f β c x₀ σ₀ (K - 1)) := by
    rw [← Nat.sub_add_cancel hK]
    exact unSigmaSeq_succ_le_universalParam hf hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge
      (fun t ht ↦ hg_pos t (by omega))
  have hσK_pos : 0 < unSigmaSeq f β c x₀ σ₀ K := unSigmaSeq_pos hc_pos hσ₀_pos K
  have hlog_le := div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hσK_pos hσ₀_pos) (div_le_div_of_nonneg_right hσK_le hσ₀_pos.le))
    (Real.log_pos hc_gt).le
  rw [unTotalCalls_eq_two_mul_add_log hc_gt hσ₀_pos K]; linarith

/-- Bound on cumulative rejected backtracking steps `∑_{k=0}^{K-1} j_k` over the first `1 ≤ K`
outer iterations. -/
theorem sum_unStepCount_le {ι : Type*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M : ι → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {β c σ₀ γ : ℝ} {K : ℕ}
    (hf : ∀ i, IsLocalHolderSmoothQ f (q i) (M i))
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParam f q M β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (hK : 1 ≤ K)
    (hg_pos : ∀ t < K,
      0 < localDualNorm f (unSeq f β c x₀ σ₀ t) (gradient f (unSeq f β c x₀ σ₀ t))) :
    ((∑ k ∈ Finset.range K, unStepCount f β c x₀ σ₀ k : ℕ) : ℝ) ≤
      (K : ℝ) +
        Real.log (universalParam f q M β (unSeq f β c x₀ σ₀ (K - 1)) / σ₀) / Real.log c := by
  have htot := unTotalCalls_le hf hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge hK hg_pos
  have hsplit : unTotalCalls f β c x₀ σ₀ K =
      K + ∑ k ∈ Finset.range K, unStepCount f β c x₀ σ₀ k := by
    rw [unTotalCalls_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  rw [hsplit, Nat.cast_add] at htot; linarith

/-- Single-parameter specialization of `unTotalCalls_le`. -/
theorem IsLocalHolderSmoothQ.unTotalCalls_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q β c σ₀ γ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (hK : 1 ≤ K)
    (hg_pos : ∀ t < K,
      0 < localDualNorm f (unSeq f β c x₀ σ₀ t) (gradient f (unSeq f β c x₀ σ₀ t))) :
    (unTotalCalls f β c x₀ σ₀ K : ℝ) ≤
      2 * (K : ℝ) +
        Real.log (universalParamAt f q M_q β (unSeq f β c x₀ σ₀ (K - 1)) / σ₀) / Real.log c := by
  have h := Papers.arxiv_2405_18926.unTotalCalls_le (ι := Unit)
    (q := fun _ ↦ q) (M := fun _ ↦ M_q) (fun _ ↦ hf) hγ hβ hσ₀_pos
    (by simpa [universalParam_def] using hσ₀_le) hc_gt hc_ge hK hg_pos
  simpa [universalParam_def] using h

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that `1 < c` alone is insufficient for
`σ_{k+1} ≤ universalParamAt f q M_q β x_k` when `(max 1 (2 / √γ)) ^ β ≤ c` fails: for
`f(t) = (1 / 2) t^2 + (4 / 5) (1 - cos t)`, `q = 2`, `M_q = 9`, `γ = 1 / 9`, `β = 1`, `c = 3 / 2`,
`x₀ = (738 * π) • e₀`, and `σ₀ = universalParamAt f 2 9 1 x₀`, both `g_0 > 0` and `g_1 > 0` hold,
yet `universalParamAt f 2 9 1 (unSeq f 1 c x₀ σ₀ 1) < unSigmaSeq f 1 c x₀ σ₀ 2`. -/
theorem exists_counterexample_lemma_seven_small_backtracking_factor :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (q M_q β c σ₀ γ : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧
      HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ ∧
      β ∈ Set.Icc (2 / 3 : ℝ) 1 ∧ 1 < c ∧ 0 < σ₀ ∧
      σ₀ ≤ universalParamAt f q M_q β x₀ ∧
      (∀ t ≤ 1, 0 < localDualNorm f (unSeq f β c x₀ σ₀ t) (gradient f (unSeq f β c x₀ σ₀ t))) ∧
      universalParamAt f q M_q β (unSeq f β c x₀ σ₀ 1) < unSigmaSeq f β c x₀ σ₀ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ∀ z : EuclideanSpace ℝ (Fin 1), z = ⟪e₀, z⟫_ℝ • e₀ := by
    intro z; ext i; fin_cases i; simp [e₀, EuclideanSpace.inner_single_left]
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (4 / 5 : ℝ) * (1 - Real.cos t)
  let φ' : ℝ → ℝ := fun t ↦ t + (4 / 5 : ℝ) * Real.sin t
  let φ'' : ℝ → ℝ := fun t ↦ 1 + (4 / 5 : ℝ) * Real.cos t
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (proj z)
  have hφ_d1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).add
      ((((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv
        (by ring)).const_mul (4 / 5 : ℝ))
  have hφ_d2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦
    (hasDerivAt_id t).add ((Real.hasDerivAt_sin t).const_mul (4 / 5 : ℝ))
  have hφ''_ge : ∀ t : ℝ, 1 / 5 ≤ φ'' t := fun t ↦ by dsimp [φ'']; linarith [Real.neg_one_le_cos t]
  have hφ''_le : ∀ t : ℝ, φ'' t ≤ 9 / 5 := fun t ↦ by dsimp [φ'']; linarith [Real.cos_le_one t]
  have hφ''_pos : ∀ t : ℝ, 0 < φ'' t := fun t ↦ by linarith [hφ''_ge t]
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient f z = φ' (proj z) • e₀ := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      (((hφ_d1 (proj z)).comp_hasFDerivAt z proj.hasFDerivAt).congr_fderiv
        (by ext v; simp [proj]))).gradient
  have hf_hess : ∀ z h : EuclideanSpace ℝ (Fin 1),
      gradHessian f z h = (φ'' (proj z) * proj h) • e₀ := by
    intro z h
    have hgd : HasFDerivAt (gradient f) (((φ'' (proj z)) • proj).smulRight e₀) z := by
      rw [funext hf_grad]
      exact ((hφ_d2 (proj z)).comp_hasFDerivAt z proj.hasFDerivAt).smul_const e₀
    simpa using congr_arg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] _ ↦ L h)
      ((hasFDerivAt_gradHessian hgd.differentiableAt).unique hgd)
  have hcd : ContDiff ℝ 2 f :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add
      (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))).comp proj.contDiff
  have hpos : ∀ z : EuclideanSpace ℝ (Fin 1), IsPosDefCLM (gradHessian f z) := by
    intro z
    refine isPosDefCLM_iff.mpr ⟨isSymmetric_gradHessian hcd.contDiffAt le_rfl, fun v hv ↦ ?_⟩
    rw [hf_hess z v, inner_smul_left, conj_trivial, mul_assoc]
    have hproj_ne : proj v ≠ 0 := fun h0 ↦ hv (by
      change ⟪e₀, v⟫_ℝ = 0 at h0; rw [he₀_inner v, h0, zero_smul])
    exact mul_pos (hφ''_pos (proj z)) (mul_self_pos.mpr hproj_ne)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine (strictConvexOn_univ_of_deriv2_pos
      (Differentiable.continuous fun t ↦ (hφ_d1 t).differentiableAt) fun t ↦ ?_)
      |>.convexOn.comp_linearMap proj.toLinearMap
    rw [Function.iterate_succ_apply', Function.iterate_one, funext fun s ↦ (hφ_d1 s).deriv,
      (hφ_d2 t).deriv]
    exact hφ''_pos t
  have hf_pd : HasPosDefHessian f := hasPosDefHessian_iff.mpr ⟨hcd, hf_conv, hpos⟩
  have hnorm_eq : ∀ z v : EuclideanSpace ℝ (Fin 1),
      localNorm f z v = Real.sqrt (φ'' (proj z)) * |proj v| := by
    intro z v
    have hsq : localNorm f z v ^ 2 = (Real.sqrt (φ'' (proj z)) * |proj v|) ^ 2 := by
      rw [hf_pd.localNorm_sq z v, hf_hess z v, inner_smul_left, conj_trivial, mul_pow,
        Real.sq_sqrt (hφ''_pos (proj z)).le, sq_abs]
      change φ'' (proj z) * proj v * proj v = φ'' (proj z) * proj v ^ 2; ring
    rw [← Real.sqrt_sq (localNorm_nonneg f z v),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), hsq]
  have hproj_smul : ∀ r : ℝ, proj (r • e₀) = r := fun r ↦ by simp [proj, he₀_norm]
  have hinv_e₀ : ∀ z : EuclideanSpace ℝ (Fin 1),
      invCLM (gradHessian f z) e₀ = (φ'' (proj z))⁻¹ • e₀ := fun z ↦
    (hpos z).injective (by
      rw [(hpos z).apply_invCLM, hf_hess, map_smul, smul_eq_mul,
        show proj e₀ = 1 by simpa using hproj_smul 1, mul_one,
        mul_inv_cancel₀ (hφ''_pos (proj z)).ne', one_smul])
  have hdual_smul_e₀ : ∀ (z : EuclideanSpace ℝ (Fin 1)) (c₀ : ℝ),
      localDualNorm f z (c₀ • e₀) = |c₀| / Real.sqrt (φ'' (proj z)) := by
    intro z c₀
    have hsq : localDualNorm f z (c₀ • e₀) ^ 2 = (|c₀| / Real.sqrt (φ'' (proj z))) ^ 2 := by
      rw [hf_pd.localDualNorm_sq, map_smul, hinv_e₀, smul_smul, inner_smul_left,
        inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one,
        div_pow, sq_abs, Real.sq_sqrt (hφ''_pos (proj z)).le]; ring
    rw [← Real.sqrt_sq (localDualNorm_nonneg _ _ _),
      ← Real.sqrt_sq (div_nonneg (abs_nonneg c₀) (Real.sqrt_nonneg _)), hsq]
  have hholder : IsLocalHessianHolder f 0 9 := by
    refine isLocalHessianHolder_iff.mpr ⟨hf_pd, ⟨le_rfl, zero_le_one⟩, by norm_num, fun x y h ↦ ?_⟩
    rw [Real.rpow_zero, mul_one, hf_hess x h, hf_hess y h, ← sub_smul, hdual_smul_e₀, hnorm_eq,
      ← sub_mul, abs_mul]
    have h9 : |φ'' (proj x) - φ'' (proj y)| ≤ 9 * φ'' (proj x) := by
      have hd : |φ'' (proj x) - φ'' (proj y)| ≤ 8 / 5 :=
        abs_le.mpr ⟨by linarith [hφ''_ge (proj x), hφ''_le (proj y)],
          by linarith [hφ''_le (proj x), hφ''_ge (proj y)]⟩
      linarith [hφ''_ge (proj x)]
    have hdiv : |φ'' (proj x) - φ'' (proj y)| / Real.sqrt (φ'' (proj x)) ≤
        9 * Real.sqrt (φ'' (proj x)) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (hφ''_pos (proj x))), mul_assoc, ← sq,
        Real.sq_sqrt (hφ''_pos (proj x)).le]; exact h9
    simpa [mul_div_right_comm, mul_assoc] using mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  have hsmoothQ : IsLocalHolderSmoothQ f 2 9 := by simpa using hholder.isLocalHolderSmoothQ
  let x₀ : EuclideanSpace ℝ (Fin 1) := (738 * Real.pi) • e₀
  let σ₀ : ℝ := universalParamAt f 2 9 1 x₀
  let c : ℝ := 3 / 2
  have hγ : HasBoundedHessianChange f (unSeq f 1 c x₀ σ₀) (1 / 9) := by
    refine hasBoundedHessianChange_iff.mpr ⟨by norm_num, fun k ↦ ?_⟩
    rw [hf_grad, hdual_smul_e₀, hdual_smul_e₀, div_pow, div_pow, sq_abs,
      Real.sq_sqrt (hφ''_pos _).le, Real.sq_sqrt (hφ''_pos _).le]
    have ha := hφ''_ge (proj (unSeq f 1 c x₀ σ₀ (k + 1)))
    have hb := hφ''_le (proj (unSeq f 1 c x₀ σ₀ k))
    have hpa := hφ''_pos (proj (unSeq f 1 c x₀ σ₀ (k + 1)))
    have hpb := hφ''_pos (proj (unSeq f 1 c x₀ σ₀ k))
    rw [mul_div_assoc', div_le_div_iff₀ hpa hpb]
    nlinarith [sq_nonneg (φ' (proj (unSeq f 1 c x₀ σ₀ (k + 1))))]
  have hcos_x₀ : Real.cos (738 * Real.pi) = 1 := by
    simpa [show (738 : ℝ) * Real.pi = (369 : ℕ) * (2 * Real.pi) by push_cast; ring] using
      Real.cos_nat_mul_two_pi 369
  have hsin_x₀ : Real.sin (738 * Real.pi) = 0 := by
    rw [show (738 : ℝ) * Real.pi = (738 : ℕ) * Real.pi by push_cast; rfl]
    exact Real.sin_nat_mul_pi 738
  have hφ'_x₀ : φ' (proj x₀) = 738 * Real.pi := by dsimp [x₀, φ']; rw [hproj_smul, hsin_x₀]; ring
  have hφ''_x₀ : φ'' (proj x₀) = 9 / 5 := by dsimp [x₀, φ'']; rw [hproj_smul, hcos_x₀]; ring
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg₀_eq : localDualNorm f x₀ (gradient f x₀) = 246 * Real.sqrt 5 * Real.pi := by
    rw [hf_grad, hdual_smul_e₀, hφ'_x₀, hφ''_x₀, Real.sqrt_div (by norm_num), hsqrt9,
      abs_of_pos (by positivity : 0 < 738 * Real.pi)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']; ring
  have hg₀_pos : 0 < localDualNorm f x₀ (gradient f x₀) := by rw [hg₀_eq]; positivity
  have hH_val : ∀ z : EuclideanSpace ℝ (Fin 1),
      universalParamAt f 2 9 1 z = 81 / localDualNorm f z (gradient f z) := fun z ↦ by
    rw [universalParamAt_def, show (9 : ℝ) * 9 = 81 by norm_num,
      show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one,
      show ((2 : ℝ) - 2) / (2 - 1) - 1 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  have hσ₀_eq : σ₀ = 81 / localDualNorm f x₀ (gradient f x₀) := hH_val x₀
  have hσ₀_pos : 0 < σ₀ := by rw [hσ₀_eq]; positivity
  have hθ₀_eq : unTheta f 1 c σ₀ x₀ 0 = 81 := by
    rw [unTheta_zero, hσ₀_eq, Real.rpow_one, div_mul_cancel₀ 81 hg₀_pos.ne']
  have hj₀ : unStepCount f 1 c x₀ σ₀ 0 = 0 := by
    rw [unStepCount_def, unSigmaSeq_zero, unSeq_zero]
    exact unInnerSteps_eq_zero_of_unAccepts
      (hsmoothQ.unAccepts_of_ge x₀ (by linarith) (by rw [hθ₀_eq]; norm_num))
  have hx₁_eq : unSeq f 1 c x₀ σ₀ 1 = (733 * Real.pi) • e₀ := by
    rw [unSeq_succ, hj₀, unSigmaSeq_zero, unSeq_zero, unCandidate_def, unStepsize_def, hθ₀_eq,
      newtonDir_def, hf_grad, map_smul, hinv_e₀, hφ'_x₀, hφ''_x₀]
    dsimp [x₀]; rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  have hcos_x₁ : Real.cos (733 * Real.pi) = -1 := by
    rw [show (733 : ℝ) * Real.pi = Real.pi + (366 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hsin_x₁ : Real.sin (733 * Real.pi) = 0 := by
    rw [show (733 : ℝ) * Real.pi = (733 : ℕ) * Real.pi by push_cast; rfl]
    exact Real.sin_nat_mul_pi 733
  let x₁ := unSeq f 1 c x₀ σ₀ 1
  have hφ'_x₁ : φ' (proj x₁) = 733 * Real.pi := by
    dsimp [x₁]; rw [hx₁_eq, hproj_smul]; dsimp [φ']; rw [hsin_x₁]; ring
  have hφ''_x₁ : φ'' (proj x₁) = 1 / 5 := by
    dsimp [x₁]; rw [hx₁_eq, hproj_smul]; dsimp [φ'']; rw [hcos_x₁]; ring
  have hg₁_eq : localDualNorm f x₁ (gradient f x₁) = 733 * Real.sqrt 5 * Real.pi := by
    rw [hf_grad, hdual_smul_e₀, hφ'_x₁, hφ''_x₁, Real.sqrt_div (by norm_num), Real.sqrt_one,
      abs_of_pos (by positivity : 0 < 733 * Real.pi)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
  have hg₁_pos : 0 < localDualNorm f x₁ (gradient f x₁) := by rw [hg₁_eq]; positivity
  have hσ₁_eq : unSigmaSeq f 1 c x₀ σ₀ 1 = 54 / localDualNorm f x₀ (gradient f x₀) := by
    rw [unSigmaSeq_succ, hj₀, unSigmaSeq_zero, hσ₀_eq]; dsimp [c]; norm_num; ring
  have hθ₁_eq : unTheta f 1 c (unSigmaSeq f 1 c x₀ σ₀ 1) x₁ 0 = 6597 / 41 := by
    rw [unTheta_zero, hσ₁_eq, Real.rpow_one, hg₀_eq, hg₁_eq]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne', Real.pi_pos.ne']; ring
  have hj₁ : unStepCount f 1 c x₀ σ₀ 1 = 0 := by
    rw [unStepCount_def]
    exact unInnerSteps_eq_zero_of_unAccepts
      (hsmoothQ.unAccepts_of_ge x₁ (by rw [hθ₁_eq]; norm_num) (by rw [hθ₁_eq]; norm_num))
  have hσ₂_eq : unSigmaSeq f 1 c x₀ σ₀ 2 = 36 / localDualNorm f x₀ (gradient f x₀) := by
    rw [unSigmaSeq_succ, hj₁, hσ₁_eq]; dsimp [c]; norm_num; ring
  refine ⟨f, x₀, 2, 9, 1, c, σ₀, 1 / 9, hsmoothQ, by norm_num, hγ, ⟨by norm_num, le_rfl⟩,
    by dsimp [c]; norm_num, hσ₀_pos, le_rfl, ?_, ?_⟩
  · intro t ht; interval_cases t
    · simpa using hg₀_pos
    · exact hg₁_pos
  · rw [hH_val x₁, hσ₂_eq, hg₁_eq, hg₀_eq]
    have hs5_pos : 0 < Real.sqrt 5 * Real.pi :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hs5_pos]

end UniversalParameter

/-! ### Global convergence of universal backtracking (`th:global_universal`) -/

section GlobalConvergence

variable {d : ℕ}

private lemma M_pos_of_le_universalParam {ι : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M : ι → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {β σ₀ : ℝ}
    (hf : ∀ j, IsLocalHolderSmoothQ f (q j) (M j))
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ universalParam f q M β x₀) (i : ι) :
    0 < M i := by
  rcases eq_or_lt_of_le (hf i).nonneg with hM0 | hM_pos
  · exfalso
    have hq1_pos : 0 < q i - 1 := by linarith [(hf i).q_ge_two]
    have hH0 : universalParamAt f (q i) (M i) β x₀ = 0 := by
      rw [universalParamAt_def, ← hM0, mul_zero, Real.zero_rpow (one_div_ne_zero hq1_pos.ne'),
        zero_mul]
    linarith [hσ₀_le.trans ((universalParam_le f q (fun j ↦ (hf j).nonneg) β x₀ i).trans_eq hH0)]
  · exact hM_pos

/-- Universal backtracking satisfies infinite-horizon `HasOneStepDecrease` simultaneously for
every valid smoothness parameterization `(q i, M i)` in a nonempty family, with constant
`(1 / (2 * c)) * (1 / (9 * M i)) ^ (1 / (q i - 1))`. -/
theorem hasOneStepDecrease_unSeq {ι : Type*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M : ι → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {β c σ₀ γ : ℝ}
    (hf : ∀ j, IsLocalHolderSmoothQ f (q j) (M j))
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParam f q M β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (i : ι) :
    HasOneStepDecrease f (unSeq f β c x₀ σ₀) (q i)
      ((1 / (2 * c)) * (1 / (9 * M i)) ^ (1 / (q i - 1))) := by
  rw [hasOneStepDecrease_iff]; intro k
  let x := unSeq f β c x₀ σ₀
  let σ := unSigmaSeq f β c x₀ σ₀
  have hf_pd : HasPosDefHessian f := (hf i).hasPosDefHessian
  have hM_nn : ∀ j, 0 ≤ M j := fun j ↦ (hf j).nonneg
  have hMi_pos : 0 < M i := M_pos_of_le_universalParam hf hσ₀_pos hσ₀_le i
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  by_cases hzero : ∃ t ≤ k, localDualNorm f (x t) (gradient f (x t)) = 0
  · obtain ⟨t, htk, hgt0⟩ := hzero
    have hgrad_t : gradient f (x t) = 0 := (hf_pd.localDualNorm_eq_zero_iff (x t)).mp hgt0
    have hxk : x k = x t := unSeq_eq_of_gradient_eq_zero hgrad_t htk
    have hxk1 : x (k + 1) = x t := unSeq_eq_of_gradient_eq_zero hgrad_t (Nat.le_succ_of_le htk)
    change (1 / (2 * c)) * (1 / (9 * M i)) ^ (1 / (q i - 1)) *
        (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ ((q i - 2) / (q i - 1))) ≤
        f (x k) - f (x (k + 1))
    rw [hxk, hxk1, hgrad_t, localDualNorm_zero, zero_pow two_ne_zero, zero_div, mul_zero, sub_self]
  · push Not at hzero
    have hg_pos : ∀ t ≤ k, 0 < localDualNorm f (x t) (gradient f (x t)) := fun t ht ↦
      lt_of_le_of_ne (localDualNorm_nonneg f (x t) (gradient f (x t))) (hzero t ht).symm
    have hgk_pos : 0 < localDualNorm f (x k) (gradient f (x k)) := hg_pos k le_rfl
    have hσk_pos : 0 < σ k := unSigmaSeq_pos hc_pos hσ₀_pos k
    let jk := unStepCount f β c x₀ σ₀ k
    let θk := unTheta f β c (σ k) (x k) jk
    have hθk_pos : 0 < θk := unTheta_pos β hc_pos hσk_pos hgk_pos jk
    have hacc : unAccepts f (x k) θk := by
      dsimp only [θk, jk]
      rw [unStepCount_def]
      exact (hf i).unAccepts_unInnerSteps β hc_gt hσk_pos (x k)
    have hdec_θ : localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 / (2 * θk) ≤
        f (x k) - f (x (k + 1)) := by
      have h := hf_pd.dampedNewton_decrease_of_unAccepts hθk_pos hacc
      have hstep : x (k + 1) = x k - (1 / (1 + θk)) • newtonDir f (x k) := by
        dsimp [x, θk, jk, σ]; rw [unSeq_succ, unCandidate_def, unStepsize_def]
      rwa [← hstep] at h
    have hθk_le : θk ≤ c * rnTheta f (q i) (M i) (x k) := by
      rcases Nat.eq_zero_or_pos jk with hjk0 | hjk_pos
      · have hθ0 : θk = σ k * localDualNorm f (x k) (gradient f (x k)) ^ β := by
          dsimp [θk]; rw [hjk0, unTheta_zero]
        have hσ_bound : σ k ≤ c * universalParamAt f (q i) (M i) β (x k) := by
          cases k with
          | zero =>
            have hH := hσ₀_le.trans (universalParam_le f q hM_nn β x₀ i)
            dsimp [σ, x]; rw [unSigmaSeq_zero, unSeq_zero]
            exact hH.trans (le_mul_of_one_le_left
              (universalParamAt_nonneg f (q i) (hM_nn i) β x₀) hc_gt.le)
          | succ m =>
            have hσm1 := (unSigmaSeq_succ_le_universalParam hf hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge
              (fun t ht ↦ hg_pos t (Nat.le_succ_of_le ht))).trans
              (universalParam_le f q hM_nn β (x m) i)
            have hgm_pos := hg_pos m (Nat.le_succ m)
            have hratio : localDualNorm f (x (m + 1)) (gradient f (x (m + 1))) ≤
                max 1 (2 / Real.sqrt γ) * localDualNorm f (x m) (gradient f (x m)) :=
              ((hf i).localDualNorm_unSeq_succ_le hγ hc_gt hσ₀_pos m).trans
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hgm_pos.le)
            exact hσm1.trans (universalParamAt_prev_le_mul_of_ratio_le (hf i) hβ hgm_pos hgk_pos
              (le_max_left 1 _) hratio hc_ge)
        rw [hθ0, ← universalParamAt_mul_rpow (q i) (M i) β hgk_pos, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hσ_bound (Real.rpow_pos_of_pos hgk_pos β).le
      · have hjk_inner : 0 < unInnerSteps f β c (σ k) (x k) := by rwa [← unStepCount_def]
        have hlt := unTheta_pred_lt_rnTheta_of_pos (hf i) hc_pos hσk_pos hgk_pos hjk_inner
        have hjk_eq : unInnerSteps f β c (σ k) (x k) - 1 + 1 = jk := by
          have : jk = unInnerSteps f β c (σ k) (x k) := unStepCount_def f β c x₀ σ₀ k
          omega
        have hsucc : θk = c * unTheta f β c (σ k) (x k) (unInnerSteps f β c (σ k) (x k) - 1) := by
          dsimp [θk]; rw [← hjk_eq, unTheta_succ]
        rw [hsucc]; exact mul_le_mul_of_nonneg_left hlt.le hc_pos.le
    have hrn_pos : 0 < rnTheta f (q i) (M i) (x k) := by
      rw [rnTheta_def]
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hgk_pos _)
    have hinv_eq :
        (1 / (2 * c)) * (1 / (9 * M i)) ^ (1 / (q i - 1)) *
          (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
            localDualNorm f (x k) (gradient f (x k)) ^ ((q i - 2) / (q i - 1))) =
        localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          (2 * (c * rnTheta f (q i) (M i) (x k))) := by
      rw [one_div (9 * M i), Real.inv_rpow (by positivity), rnTheta_def]
      field_simp [hc_pos.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 9 * M i) _).ne',
        (Real.rpow_pos_of_pos hgk_pos _).ne']
    exact (hinv_eq.le.trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))).trans hdec_θ

/-- Single-parameter specialization of `hasOneStepDecrease_unSeq`. -/
theorem IsLocalHolderSmoothQ.hasOneStepDecrease_unSeq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q β c σ₀ γ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) :
    HasOneStepDecrease f (unSeq f β c x₀ σ₀) q
      ((1 / (2 * c)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) :=
  Papers.arxiv_2405_18926.hasOneStepDecrease_unSeq (ι := Unit)
    (q := fun _ ↦ q) (M := fun _ ↦ M_q) (fun _ ↦ hf) hγ hβ hσ₀_pos
    (by simpa [universalParam_def] using hσ₀_le) hc_gt hc_ge ()

/-- Global convergence rate of universal backtracking across any nonempty family `(q i, M i)` of
local-norm Hölder smoothness parameterizations: after `1 ≤ k` iterations, suboptimality is bounded
by the infimum over `i : ι` of `9 * M i * D ^ (q i) * (4 * c * γ⁻¹ * (q i - 1)) ^ (q i - 1) /
k ^ (q i - 1)` plus `‖∇f(x₀)‖_{x₀}^* * D * exp (-k / 4)`. -/
theorem suboptimality_unSeq_le {ι : Type*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M : ι → ℝ}
    {x₀ x_star : EuclideanSpace ℝ (Fin d)} {β c σ₀ D γ : ℝ} {k : ℕ}
    (hf : ∀ i, IsLocalHolderSmoothQ f (q i) (M i))
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f x₀ D)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParam f q M β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (hk : 1 ≤ k) :
    f (unSeq f β c x₀ σ₀ k) - f x_star ≤
      (⨅ i : ι, 9 * M i * D ^ (q i) * (4 * c * γ⁻¹ * (q i - 1)) ^ (q i - 1) /
          (k : ℝ) ^ (q i - 1)) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  refine sub_le_iff_le_add.mp (le_ciInf fun i ↦ sub_le_iff_le_add.mpr ?_)
  have hMi_pos : 0 < M i := M_pos_of_le_universalParam hf hσ₀_pos hσ₀_le i
  have hqi_ge : 2 ≤ q i := (hf i).q_ge_two
  have hq1_pos : 0 < q i - 1 := by linarith
  let c₅ : ℝ := (1 / (2 * c)) * (1 / (9 * M i)) ^ (1 / (q i - 1))
  have hdec := hasOneStepDecrease_unSeq hf hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge i
  have hD' : HasBoundedLevelSet f (unSeq f β c x₀ σ₀ 0) D := by simpa using hD
  have hrate := hdec.suboptimality_le (hf i).hasPosDefHessian hmin hD' hγ hk hqi_ge
    (by positivity : 0 < c₅)
  rw [unSeq_zero] at hrate
  refine hrate.trans_eq ?_; congr 1
  have hc₅_pow : c₅ ^ (q i - 1) = (1 / (2 * c)) ^ (q i - 1) * (1 / (9 * M i)) := by
    dsimp [c₅]; rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hq1_pos.ne', Real.rpow_one]
  have hratio_pow : (2 * γ⁻¹ * (q i - 1)) ^ (q i - 1) / (1 / (2 * c)) ^ (q i - 1) =
      (4 * c * γ⁻¹ * (q i - 1)) ^ (q i - 1) := by
    have hγ_pos := hγ.pos
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hc_pos.ne']; ring
  rw [hc₅_pow, ← hratio_pow]
  field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 1 / (2 * c)) (q i - 1)).ne',
    (Real.rpow_pos_of_pos hk_pos (q i - 1)).ne', (by positivity : 0 < 9 * M i).ne']

/-- Single-parameter specialization of `suboptimality_unSeq_le`. -/
theorem IsLocalHolderSmoothQ.suboptimality_unSeq_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q β c σ₀ D γ : ℝ}
    {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f x₀ D)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1) (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀)
    (hc_gt : 1 < c) (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (hk : 1 ≤ k) :
    f (unSeq f β c x₀ σ₀ k) - f x_star ≤
      9 * M_q * D ^ q * (4 * c * γ⁻¹ * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) := by
  have h := Papers.arxiv_2405_18926.suboptimality_unSeq_le (ι := Unit)
    (q := fun _ ↦ q) (M := fun _ ↦ M_q) (fun _ ↦ hf) hmin hD hγ hβ hσ₀_pos
    (by simpa [universalParam_def] using hσ₀_le) hc_gt hc_ge hk
  simpa [ciInf_const] using h

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` demonstrating that omitting
`σ₀ ≤ universalParamAt f q M_q β x₀` invalidates the global convergence rate of universal
backtracking: on `f(z) = (1 / 2) ‖z‖^2` with `x₀ = e₀`, `x_star = 0`, `D = levelSetDiam f x₀ = 2`,
`q = 2`, `M_q = 1`, `γ = 1`, `c = 2`, `β = 1`, and `σ₀ = 2 ^ 2020`, at `k = 2000` the iterate
`unSeq f 1 2 x₀ σ₀ 2000` violates the rate bound (for `4 * γ^2`, `4 * c * γ⁻¹`, and `4 * c^2`
alike). -/
theorem exists_counterexample_theorem_five_large_sigma_zero :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x₀ x_star : EuclideanSpace ℝ (Fin 1))
      (k : ℕ) (q M_q β c σ₀ D γ : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f x₀ ∧ HasBoundedLevelSet f x₀ D ∧
      HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ ∧
      β ∈ Set.Icc (2 / 3 : ℝ) 1 ∧ 0 < σ₀ ∧ 1 < c ∧
      (max 1 (2 / Real.sqrt γ)) ^ β ≤ c ∧ 1 ≤ k ∧
      9 * M_q * D ^ q * (4 * c ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) <
          f (unSeq f β c x₀ σ₀ k) - f x_star ∧
      9 * M_q * D ^ q * (4 * c * γ⁻¹ * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) <
          f (unSeq f β c x₀ σ₀ k) - f x_star ∧
      9 * M_q * D ^ q * (4 * γ ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) <
          f (unSeq f β c x₀ σ₀ k) - f x_star := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient f z = z :=
    fun z ↦ (gradHessian_half_norm_sq z).1
  have hf_hess : ∀ z : EuclideanSpace ℝ (Fin 1), gradHessian f z = ContinuousLinearMap.id ℝ _ :=
    fun z ↦ (gradHessian_half_norm_sq z).2
  have hf_localNorm : ∀ z v : EuclideanSpace ℝ (Fin 1), localNorm f z v = ‖v‖ := by
    intro z v; rw [localNorm_def, hf_hess, opNormCLM_id]
  have hf_localDualNorm : ∀ z g : EuclideanSpace ℝ (Fin 1), localDualNorm f z g = ‖g‖ := by
    intro z g; rw [localDualNorm_def, hf_hess, dualOpNormCLM_id]
  have hf_nd : ∀ z : EuclideanSpace ℝ (Fin 1), newtonDir f z = z := by
    intro z; rw [newtonDir_def, hf_grad, hf_hess, invCLM_id, ContinuousLinearMap.id_apply]
  have hholder : IsLocalHessianHolder f 0 1 := by
    refine isLocalHessianHolder_iff.mpr ⟨hasPosDefHessian_half_norm_sq, ⟨le_rfl, zero_le_one⟩,
      zero_le_one, fun u v h ↦ ?_⟩
    rw [hf_hess u, hf_hess v, sub_self, localDualNorm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (localNorm_nonneg _ _ _) _))
      (localNorm_nonneg _ _ _)
  have hsmoothQ : IsLocalHolderSmoothQ f 2 1 := by simpa using hholder.isLocalHolderSmoothQ
  have hD : HasBoundedLevelSet f e₀ 2 := by
    refine hasBoundedLevelSet_iff.mpr ⟨by norm_num, fun y hy z hz ↦ ?_⟩
    rw [mem_initialLevelSet_iff] at hy hz
    have hfe₀ : f e₀ = 1 / 2 := by simp [f, he₀_norm]
    rw [hfe₀] at hy hz
    have hy_le : ‖y‖ ≤ 1 := by dsimp only [f] at hy; nlinarith [norm_nonneg y]
    have hz_le : ‖z‖ ≤ 1 := by dsimp only [f] at hz; nlinarith [norm_nonneg z]
    rw [hf_localNorm]; linarith [norm_sub_le y z]
  have hD_eq : (2 : ℝ) = levelSetDiam f e₀ := by
    have hneg_mem : -e₀ ∈ initialLevelSet f e₀ := by rw [mem_initialLevelSet_iff]; simp [f]
    have hpair := (hasBoundedLevelSet_levelSetDiam hD.bddAbove_localLevelDiamSet).localNorm_sub_le
      (self_mem_initialLevelSet f e₀) hneg_mem
    rw [hf_localNorm, sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, he₀_norm] at hpair
    norm_num at hpair; linarith [hD.levelSetDiam_le]
  have hmin : IsMinOn f Set.univ 0 := fun y _ ↦ by
    change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
    rw [norm_zero]; nlinarith [sq_nonneg ‖y‖]
  let σ₀ : ℝ := (2 : ℝ) ^ 2020
  let x := unSeq f 1 2 e₀ σ₀
  let σ := unSigmaSeq f 1 2 e₀ σ₀
  have hγ : HasBoundedHessianChange f x 1 := by
    refine hasBoundedHessianChange_iff.mpr ⟨one_pos, fun t ↦ ?_⟩
    rw [one_mul, hf_localDualNorm, hf_localDualNorm]
  have hj_zero : ∀ t : ℕ, unStepCount f 1 2 e₀ σ₀ t = 0 := by
    intro t; rw [unStepCount_def]
    refine unInnerSteps_eq_zero_of_unAccepts ?_
    let θ := unTheta f 1 2 (σ t) (x t) 0
    have hθ : 0 ≤ θ :=
      unTheta_nonneg f 1 (by norm_num) (unSigmaSeq_nonneg (by norm_num) (by positivity) t) _ 0
    have h1θ : 0 < 1 + θ := by linarith
    have h1α : 1 - 1 / (1 + θ) = (1 / (1 + θ)) * θ := by field_simp [h1θ.ne']; ring
    rw [unAccepts_iff, hf_nd, hf_grad, hf_localDualNorm,
      show x t - (1 / (1 + θ)) • x t = (1 - 1 / (1 + θ)) • x t by rw [sub_smul, one_smul],
      h1α, norm_smul, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      Real.norm_of_nonneg (by positivity), mul_pow]
    nlinarith [sq_nonneg ((1 / (1 + θ)) * θ * ‖x t‖)]
  have hσ_eq : ∀ t ≤ 2020, σ t = (2 : ℝ) ^ (2020 - t) := by
    intro t ht; induction t with
    | zero => simp [σ, σ₀]
    | succ m ih =>
      have ihm := ih (Nat.le_of_succ_le ht)
      dsimp [σ] at ihm ⊢
      rw [unSigmaSeq_succ, hj_zero m, ihm, show 2020 - m = (2020 - (m + 1)) + 1 by omega,
        pow_succ']
      norm_num; ring
  have hnorm_step : ∀ t < 2000, ‖x t‖ - ‖x (t + 1)‖ ≤ (1 / 2 : ℝ) ^ 20 := by
    intro t ht
    have hσt_ge : (2 : ℝ) ^ 20 ≤ σ t := by
      rw [hσ_eq t (by omega)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hσt_pos : 0 < σ t := lt_of_lt_of_le (by positivity) hσt_ge
    have hx_next : x (t + 1) = x t - (1 / (1 + σ t * ‖x t‖)) • x t := by
      dsimp [x]; rw [unSeq_succ, hj_zero t, unCandidate_def, unStepsize_def, unTheta_zero,
        hf_localDualNorm, hf_grad, Real.rpow_one, hf_nd]
    have hdiff_norm : ‖x t - x (t + 1)‖ = ‖x t‖ / (1 + σ t * ‖x t‖) := by
      rw [hx_next, sub_sub_cancel, norm_smul,
        Real.norm_of_nonneg (div_nonneg zero_le_one (by positivity)), one_div_mul_eq_div]
    have hle_inv : ‖x t‖ / (1 + σ t * ‖x t‖) ≤ 1 / σ t := by
      rw [div_le_div_iff₀ (by positivity) hσt_pos]; linarith
    have hinv_20 : 1 / σ t ≤ (1 / 2 : ℝ) ^ 20 := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) hσt_ge
    exact (norm_sub_norm_le (x t) (x (t + 1))).trans (hdiff_norm.le.trans (hle_inv.trans hinv_20))
  have hnorm_2000 : (99 / 100 : ℝ) ≤ ‖x 2000‖ := by
    have htel := Finset.sum_range_sub' (fun t ↦ ‖x t‖) 2000
    have hsum_le : ∑ t ∈ Finset.range 2000, (‖x t‖ - ‖x (t + 1)‖) ≤ 2000 * (1 / 2 : ℝ) ^ 20 := by
      calc ∑ t ∈ Finset.range 2000, (‖x t‖ - ‖x (t + 1)‖)
          ≤ ∑ _t ∈ Finset.range 2000, (1 / 2 : ℝ) ^ 20 :=
            Finset.sum_le_sum fun t ht ↦ hnorm_step t (Finset.mem_range.mp ht)
        _ = 2000 * (1 / 2 : ℝ) ^ 20 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    have hx0 : ‖x 0‖ = 1 := by simp [x, he₀_norm]
    linarith [show (2000 : ℝ) * (1 / 2 : ℝ) ^ 20 ≤ 1 / 100 by norm_num]
  have hf_2000 : (9801 / 20000 : ℝ) ≤ f (x 2000) - f 0 := by
    dsimp [f]; rw [norm_zero]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 99 / 100) hnorm_2000 2]
  have hexp_le : Real.exp (-(2000 : ℝ) / 4) ≤ 1 / 501 := by
    rw [show -(2000 : ℝ) / 4 = -500 by norm_num, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (500 : ℝ)])
  have hc_ge : (max 1 (2 / Real.sqrt (1 : ℝ))) ^ (1 : ℝ) ≤ 2 := by
    rw [Real.sqrt_one, Real.rpow_one]; norm_num
  refine ⟨f, e₀, 0, 2000, 2, 1, 1, 2, σ₀, 2, 1, hsmoothQ, one_pos, hmin, hD_eq, hD, hγ,
    ⟨by norm_num, le_rfl⟩, by positivity, by norm_num, hc_ge, by decide, ?_, ?_, ?_⟩ <;>
  · rw [hf_localDualNorm, hf_grad, he₀_norm, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two,
      Real.rpow_one, Real.rpow_one]
    linarith

end GlobalConvergence

end Papers.arxiv_2405_18926
