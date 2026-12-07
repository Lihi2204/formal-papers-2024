module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucky Li, "Reinforcement Learning for a
   Discrete-Time Linear-Quadratic Control Problem with an Application", arXiv:2412.05906 (v2),
   https://arxiv.org/abs/2412.05906v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_05906.Defs
public import Papers.arxiv_2412_05906.MeanVarianceALM
public import Papers.arxiv_2412_05906.OptimalLQ
public import Papers.arxiv_2412_05906.PolicyEvaluation
public import Papers.arxiv_2412_05906.PolicyIteration

import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# Monotone Policy Improvement and Finite-Horizon Convergence

This module formalizes the monotone policy improvement property, exact dynamic-programming bridges,
finite-horizon convergence in `T - t` steps, and the Section 5 market non-vacuity check in Section
4.1 and Appendix Section F of `LQMVL20250202.tex`
(`arXiv:2412.05906v2`):

1. **Monotone policy improvement (`thm_policy_improvement`)**: proves via positive-semidefinite
   matrix differences and the logarithmic inequality `\ln r \le r - 1` that
   `J^{\pi^{j+1}}(t, x, l) \le J^{\pi^j}(t, x, l)` for every `j, t \in \mathbb{N}` and
   `(x, l) \in \mathbb{R}^2`.
2. **Exact dynamic programming bridges**: proves that `mvOptimalMatrix`, `mvOptimalConst`,
   `mvOptimalPolicy`, and `mvOptimalValue` coincide with `repairedRiccatiMatrix`,
   `optimalEntropyConstant`, `optimalFeedbackPolicy`, `optimalValueFunction`, and
   `mvStochasticValue` on the embedded 1D LQ problem `toLQControlParameters p`.
3. **Finite-horizon convergence (`thm_policy_convergence`) and Section 5 witness
   (`section5MarketMVALM_witness`)**: proves that starting from any initial Gaussian policy
   `initialKLNPolicy`, `p.T - t` policy-iteration updates recover the exact optimal feedback policy
   and optimal value function, and verifies strict one-step improvement and 12-step convergence on
   `section5MarketMVALM`.

## Main declarations

* `Papers.arxiv_2412_05906.thm_policy_improvement`: monotone value improvement
  `policyIterValue p K1 K2 L N (j + 1) t x l ≤ policyIterValue p K1 K2 L N j t x l`.
* `Papers.arxiv_2412_05906.mvOptimalMatrix`,
  `Papers.arxiv_2412_05906.mvOptimalConst`,
  `Papers.arxiv_2412_05906.mvOptimalPolicy`,
  `Papers.arxiv_2412_05906.mvOptimalValue`: optimal backward MV-ALM Riccati operators, Gaussian
  policy, and value function.
* `Papers.arxiv_2412_05906.mvOptimalMatrix_eq_repairedRiccatiMatrix`,
  `Papers.arxiv_2412_05906.mvOptimalConst_eq_optimalEntropyConstant`,
  `Papers.arxiv_2412_05906.mvOptimalPolicy_map_eq_optimalFeedbackPolicy`,
  `Papers.arxiv_2412_05906.mvOptimalValue_eq_optimalValueFunction`,
  `Papers.arxiv_2412_05906.mvOptimalValue_eq_mvStochasticValue`: exact bridges to Section 2
  dynamic programming and `mvStochasticValue`.
* `Papers.arxiv_2412_05906.thm_policy_convergence`,
  `Papers.arxiv_2412_05906.section5MarketMVALM_witness`: exact convergence in `p.T - t` steps and
  Section 5 non-vacuity witness.

## Source correspondence

* Section 4.1 (`\label{thm:update}`, finite-step convergence discussion) and Appendix Section F of
  `LQMVL20250202.tex` (`arXiv:2412.05906v2`).

## Formalization Notes

* None in this module (see `Papers.arxiv_2412_05906.PolicyIteration` for the off-diagonal gain
  sign/exponent discrepancy in `\label{thm:update}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_05906

/-! ### 1. Monotone Policy Improvement -/

private def IsSymmPSD2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M.IsSymm ∧ 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ M 0 1 ^ 2 ≤ M 0 0 * M 1 1

private lemma isSymmPSD2_quad {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsSymmPSD2 M) (x l : ℝ) :
    0 ≤ M 0 0 * x ^ 2 + 2 * M 0 1 * x * l + M 1 1 * l ^ 2 := by
  rcases hM with ⟨_, h00, h11, hdet⟩
  by_cases h0 : M 0 0 = 0
  · have h01 : M 0 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
    rw [h0, h01]; nlinarith [sq_nonneg l]
  · have hpos : 0 < M 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
    have hmul : 0 ≤ M 0 0 * (M 0 0 * x ^ 2 + 2 * M 0 1 * x * l + M 1 1 * l ^ 2) := by
      have hid : M 0 0 * (M 0 0 * x ^ 2 + 2 * M 0 1 * x * l + M 1 1 * l ^ 2) =
          (M 0 0 * x + M 0 1 * l) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * l ^ 2 := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmul hpos

private lemma isSymmPSD2_of_quad {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    (hquad : ∀ x l : ℝ, 0 ≤ M 0 0 * x ^ 2 + 2 * M 0 1 * x * l + M 1 1 * l ^ 2) :
    IsSymmPSD2 M := by
  have h00 : 0 ≤ M 0 0 := by simpa using hquad 1 0
  have h11 : 0 ≤ M 1 1 := by simpa using hquad 0 1
  refine ⟨hSymm, h00, h11, ?_⟩
  by_cases h1 : M 1 1 = 0
  · have hle : 0 ≤ -(M 0 0 + 2) * M 0 1 ^ 2 := by
      have hq := hquad (M 0 1) (-(M 0 0 + 1))
      rw [h1] at hq
      linarith
    have h01 : M 0 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
    rw [h01, h1]; norm_num
  · have hpos : 0 < M 1 1 := lt_of_le_of_ne h11 (Ne.symm h1)
    have hmul : 0 ≤ M 1 1 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by
      have hq := hquad (M 1 1) (-M 0 1)
      linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hpos)

private lemma isSymmPSD2_add {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsSymmPSD2 A) (hB : IsSymmPSD2 B) : IsSymmPSD2 (A + B) := by
  refine isSymmPSD2_of_quad (hA.1.add hB.1) fun x l ↦ ?_
  have ha := isSymmPSD2_quad hA x l
  have hb := isSymmPSD2_quad hB x l
  simp only [Matrix.add_apply]; linarith

private lemma mvQuadExpectation_nonneg_of_psd (p : MVALMParameters) (hρ : p.rho ^ 2 ≤ 1)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsSymmPSD2 M) (x l u : ℝ) :
    0 ≤ mvQuadExpectation p M x l u := by
  have h1 := isSymmPSD2_quad hM (p.A * x + p.B * u) (p.aBar * l)
  have hM2 : IsSymmPSD2 (mat2 (M 0 0) (p.rho * M 0 1) (p.rho * M 0 1) (M 1 1)) := by
    refine ⟨mat2_isSymm _ _ _, hM.2.1, hM.2.2.1, ?_⟩
    simp only [mat2_00, mat2_01, mat2_11]
    have hsq : (p.rho * M 0 1) ^ 2 = p.rho ^ 2 * M 0 1 ^ 2 := by ring
    rw [hsq]
    exact le_trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _)) (by linarith [hM.2.2.2])
  have h2 := isSymmPSD2_quad hM2 (p.D * u) (p.cBar * l)
  simp only [mat2_00, mat2_01, mat2_11] at h2
  rw [mvQuadExpectation_def]; linarith

private lemma mvEvalMatrix_sub (p : MVALMParameters) (k1 k2 : ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    mvEvalMatrix p k1 k2 A - mvEvalMatrix p k1 k2 B = mvEvalMatrix p k1 k2 (A - B) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma mvEvalMatrix_preserves_psd (p : MVALMParameters) (hρ : p.rho ^ 2 ≤ 1)
    (k1 k2 : ℝ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsSymmPSD2 M) :
    IsSymmPSD2 (mvEvalMatrix p k1 k2 M) := by
  refine isSymmPSD2_of_quad (mvEvalMatrix_isSymm p k1 k2 M) fun x l ↦ ?_
  have hnonneg := mvQuadExpectation_nonneg_of_psd p hρ hM x l (k1 * x + k2 * l)
  have hid : mvEvalMatrix p k1 k2 M 0 0 * x ^ 2 +
      2 * mvEvalMatrix p k1 k2 M 0 1 * x * l + mvEvalMatrix p k1 k2 M 1 1 * l ^ 2 =
      mvQuadExpectation p M x l (k1 * x + k2 * l) := by
    rw [mvEvalMatrix_00, mvEvalMatrix_01, mvEvalMatrix_11, mvQuadExpectation_def]
    ring
  linarith

private lemma one_step_improvement_psd (p : MVALMParameters) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) (hM00 : 0 < M 0 0) (c k1 k2 : ℝ) {v : ℝ} (hv : 0 < v) :
    IsSymmPSD2 (mvEvalMatrix p k1 k2 M - mvGreedyMatrix p M) ∧
      mvGreedyConst p M c ≤
        c + (p.B ^ 2 + p.D ^ 2) * M 0 0 * v -
          (p.lam / 2) * Real.log (2 * π * Real.exp 1 * v) := by
  refine ⟨?_, ?_⟩
  · refine isSymmPSD2_of_quad
      ((mvEvalMatrix_isSymm p k1 k2 M).sub (mvGreedyMatrix_isSymm p M)) fun x l ↦ ?_
    set g : ℝ := (p.B ^ 2 + p.D ^ 2) * M 0 0
    have hg : 0 < g := mul_pos p.bd_pos hM00
    have hid : (mvEvalMatrix p k1 k2 M - mvGreedyMatrix p M) 0 0 * x ^ 2 +
        2 * (mvEvalMatrix p k1 k2 M - mvGreedyMatrix p M) 0 1 * x * l +
        (mvEvalMatrix p k1 k2 M - mvGreedyMatrix p M) 1 1 * l ^ 2 =
        g * ((k1 - mvGreedyGainX p) * x + (k2 - mvGreedyGainL p M) * l) ^ 2 := by
      simp only [Matrix.sub_apply, mvGreedyMatrix_def, mvEvalMatrix_00, mvEvalMatrix_01,
        mvEvalMatrix_11, mvGreedyGainX_def, mvGreedyGainL_def, (hSymm.apply 1 0).symm]
      dsimp only [g]
      field_simp [p.bd_ne_zero, hM00.ne']
      ring
    rw [hid]
    exact mul_nonneg hg.le (sq_nonneg _)
  · set g : ℝ := (p.B ^ 2 + p.D ^ 2) * M 0 0
    have hg : 0 < g := mul_pos p.bd_pos hM00
    set r : ℝ := 2 * g * v / p.lam
    have hr : 0 < r := div_pos (mul_pos (mul_pos (by norm_num) hg) hv) p.hlam
    have hlog_ineq : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr
    have hq : 0 < g / (π * p.lam) := div_pos hg (mul_pos pi_pos p.hlam)
    have harg : 2 * π * Real.exp 1 * v = Real.exp 1 * r * (g / (π * p.lam))⁻¹ := by
      dsimp only [r, g]; field_simp [p.bd_ne_zero, hM00.ne', p.hlam.ne', pi_pos.ne']
    have hlog_eq : Real.log (2 * π * Real.exp 1 * v) =
        1 + Real.log r - Real.log (g / (π * p.lam)) := by
      rw [harg, Real.log_mul (mul_pos (Real.exp_pos 1) hr).ne' (inv_pos.mpr hq).ne',
        Real.log_mul (Real.exp_pos 1).ne' hr.ne', Real.log_exp, Real.log_inv]
      ring
    have hgv : g * v = (p.lam / 2) * r := by dsimp only [r]; field_simp [p.hlam.ne']
    rw [mvGreedyConst_def]
    change c + (p.lam / 2) * Real.log (g / (π * p.lam)) ≤
      c + g * v - (p.lam / 2) * Real.log (2 * π * Real.exp 1 * v)
    rw [hlog_eq, hgv]
    nlinarith [p.hlam]

private lemma policyIter_diff_psd (p : MVALMParameters) (hρ : p.rho ^ 2 ≤ 1)
    (K1 K2 L N : ℝ) (hL : 0 < L) (hN : 0 < N) :
    ∀ j t : ℕ,
      IsSymmPSD2 (policyIterMatrix p K1 K2 L N j t - policyIterMatrix p K1 K2 L N (j + 1) t) ∧
        policyIterConst p K1 K2 L N (j + 1) t ≤ policyIterConst p K1 K2 L N j t
  | 0, t => by
      rw [policyIterMatrix_zero, policyIterMatrix_succ, policyIterConst_zero, policyIterConst_succ]
      split_ifs with ht
      · rw [repairedKLNMatrix_of_le p K1 K2 ht, repairedKLNConst_of_le p K1 L N ht, sub_self]
        exact ⟨⟨Matrix.isSymm_zero, by simp, by simp, by simp⟩, le_rfl⟩
      · have hlt : t < p.T := lt_of_not_ge ht
        rw [policyIterMatrix_zero, policyIterConst_zero]
        have hv_pos : 0 < p.lam * L * N ^ (p.T - t - 1) :=
          mul_pos (mul_pos p.hlam hL) (pow_pos hN _)
        have hstep := one_step_improvement_psd p (repairedKLNMatrix_isSymm p K1 K2 (t + 1))
          (repairedKLNMatrix_00_pos p K1 K2 (t + 1)) (repairedKLNConst p K1 L N (t + 1))
          K1 K2 hv_pos
        rw [repairedKLNMatrix_00 p K1 K2 (t + 1), show p.T - (t + 1) = p.T - t - 1 by omega,
          ← repairedKLNConst_step p K1 L N hlt hL hN] at hstep
        rw [repairedKLNMatrix_step p K1 K2 hlt]
        exact hstep
  | j + 1, t => by
      rw [policyIterMatrix_succ p K1 K2 L N j t, policyIterMatrix_succ p K1 K2 L N (j + 1) t,
        policyIterConst_succ p K1 K2 L N j t, policyIterConst_succ p K1 K2 L N (j + 1) t]
      by_cases ht : p.T ≤ t
      · simp only [ht, ↓reduceIte, sub_self]
        exact ⟨⟨Matrix.isSymm_zero, by simp, by simp, by simp⟩, le_rfl⟩
      · simp only [ht, ↓reduceIte]
        obtain ⟨ihM, ihc⟩ := policyIter_diff_psd p hρ K1 K2 L N hL hN j (t + 1)
        set M0 := policyIterMatrix p K1 K2 L N j (t + 1)
        set M1 := policyIterMatrix p K1 K2 L N (j + 1) (t + 1)
        set c0 := policyIterConst p K1 K2 L N j (t + 1)
        set c1 := policyIterConst p K1 K2 L N (j + 1) (t + 1)
        set k1 := mvGreedyGainX p
        set k2 := mvGreedyGainL p M0
        have hM0_ne : M0 0 0 ≠ 0 := (policyIterMatrix_00_pos p K1 K2 L N j (t + 1)).ne'
        have hM1_symm := policyIterMatrix_isSymm p K1 K2 L N (j + 1) (t + 1)
        have hM1_00 := policyIterMatrix_00_pos p K1 K2 L N (j + 1) (t + 1)
        have hv_pos : 0 < mvGreedyVar p M0 := div_pos p.hlam
          (mul_pos (mul_pos (by norm_num) p.bd_pos) (policyIterMatrix_00_pos p K1 K2 L N j (t + 1)))
        have hgreedy := one_step_improvement_psd p hM1_symm hM1_00 c1 k1 k2 hv_pos
        have hsplitM : mvGreedyMatrix p M0 - mvGreedyMatrix p M1 =
            mvEvalMatrix p k1 k2 (M0 - M1) + (mvEvalMatrix p k1 k2 M1 - mvGreedyMatrix p M1) := by
          rw [mvGreedyMatrix_def p M0, ← mvEvalMatrix_sub]; abel
        refine ⟨hsplitM ▸ isSymmPSD2_add (mvEvalMatrix_preserves_psd p hρ k1 k2 ihM) hgreedy.1, ?_⟩
        have hM0_00 : M1 0 0 ≤ M0 0 0 := sub_nonneg.mp (by simpa using ihM.2.1)
        have hc0_eq : mvGreedyConst p M0 c0 =
            c0 + (p.B ^ 2 + p.D ^ 2) * M0 0 0 * mvGreedyVar p M0 -
              (p.lam / 2) * Real.log (2 * π * Real.exp 1 * mvGreedyVar p M0) := by
          have h00_pos := policyIterMatrix_00_pos p K1 K2 L N j (t + 1)
          set q : ℝ := (p.B ^ 2 + p.D ^ 2) * M0 0 0 / (π * p.lam)
          have hq : 0 < q := div_pos (mul_pos p.bd_pos h00_pos) (mul_pos pi_pos p.hlam)
          have harg : 2 * π * Real.exp 1 * mvGreedyVar p M0 = Real.exp 1 * q⁻¹ := by
            rw [mvGreedyVar_def]; dsimp only [q]
            field_simp [p.bd_ne_zero, hM0_ne, p.hlam.ne', pi_pos.ne']
          have hprod : (p.B ^ 2 + p.D ^ 2) * M0 0 0 * mvGreedyVar p M0 = p.lam / 2 := by
            rw [mvGreedyVar_def]; field_simp [p.bd_ne_zero, hM0_ne]
          rw [harg, Real.log_mul (Real.exp_pos 1).ne' (inv_pos.mpr hq).ne', Real.log_exp,
            Real.log_inv, hprod, mvGreedyConst_def]
          dsimp only [q]; ring
        have hmid : c1 + (p.B ^ 2 + p.D ^ 2) * M1 0 0 * mvGreedyVar p M0 ≤
            c0 + (p.B ^ 2 + p.D ^ 2) * M0 0 0 * mvGreedyVar p M0 :=
          add_le_add ihc (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM0_00 p.bd_pos.le) hv_pos.le)
        linarith [hgreedy.2, hmid, hc0_eq]

/-- Monotone policy improvement: for every iteration `j : ℕ`, time `t : ℕ`, state `(x, l) : ℝ × ℝ`,
`p.rho ^ 2 ≤ 1`, `0 < L`, and `0 < N`,
`policyIterValue p K1 K2 L N (j + 1) t x l ≤ policyIterValue p K1 K2 L N j t x l`. -/
theorem thm_policy_improvement (p : MVALMParameters) (hρ : p.rho ^ 2 ≤ 1)
    (K1 K2 L N : ℝ) (hL : 0 < L) (hN : 0 < N) (j t : ℕ) (x l : ℝ) :
    policyIterValue p K1 K2 L N (j + 1) t x l ≤ policyIterValue p K1 K2 L N j t x l := by
  rw [policyIterValue_eq_quad p K1 K2 L N hL hN (j + 1) t x l,
    policyIterValue_eq_quad p K1 K2 L N hL hN j t x l, EReal.coe_le_coe_iff]
  obtain ⟨hM, hc⟩ := policyIter_diff_psd p hρ K1 K2 L N hL hN j t
  have hquad := isSymmPSD2_quad hM x l
  have hinner : ⟪stateVec x l,
      (policyIterMatrix p K1 K2 L N j t - policyIterMatrix p K1 K2 L N (j + 1) t).toEuclideanLin
        (stateVec x l)⟫ =
      ⟪stateVec x l, (policyIterMatrix p K1 K2 L N j t).toEuclideanLin (stateVec x l)⟫ -
      ⟪stateVec x l,
        (policyIterMatrix p K1 K2 L N (j + 1) t).toEuclideanLin (stateVec x l)⟫ := by
    rw [inner_matrix_stateVec, inner_matrix_stateVec, inner_matrix_stateVec]
    simp only [Matrix.sub_apply]; ring
  have hquad_eq : ⟪stateVec x l,
      (policyIterMatrix p K1 K2 L N j t - policyIterMatrix p K1 K2 L N (j + 1) t).toEuclideanLin
        (stateVec x l)⟫ =
      (policyIterMatrix p K1 K2 L N j t - policyIterMatrix p K1 K2 L N (j + 1) t) 0 0 * x ^ 2 +
      2 * (policyIterMatrix p K1 K2 L N j t - policyIterMatrix p K1 K2 L N (j + 1) t) 0 1 * x * l +
      (policyIterMatrix p K1 K2 L N j t - policyIterMatrix p K1 K2 L N (j + 1) t) 1 1 * l ^ 2 := by
    rw [inner_matrix_stateVec, (hM.1.apply 1 0).symm]; ring
  linarith

/-! ### 2. Dynamic Programming Bridges and Finite-Horizon Convergence -/

/-- Optimal backward Riccati value matrix `P_t^*` for the 1D MV-ALM problem. -/
def mvOptimalMatrix (p : MVALMParameters) (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if p.T ≤ t then mat2 1 (-1) (-1) 1
  else mvGreedyMatrix p (mvOptimalMatrix p (t + 1))
termination_by p.T - t

/-- Optimal backward constant offset `c_t^*` for the 1D MV-ALM problem. -/
def mvOptimalConst (p : MVALMParameters) (t : ℕ) : ℝ :=
  if p.T ≤ t then 0
  else mvGreedyConst p (mvOptimalMatrix p (t + 1)) (mvOptimalConst p (t + 1))
termination_by p.T - t

/-- Optimal exploratory Gaussian feedback policy `\pi_t^*(u; x, l)` for the 1D MV-ALM problem. -/
def mvOptimalPolicy (p : MVALMParameters) (t : ℕ) (x l : ℝ) : Measure ℝ :=
  mvGreedyPolicy p (mvOptimalMatrix p (t + 1)) x l

theorem mvOptimalPolicy_def (p : MVALMParameters) (t : ℕ) (x l : ℝ) :
    mvOptimalPolicy p t x l = mvGreedyPolicy p (mvOptimalMatrix p (t + 1)) x l := rfl

/-- Optimal exploratory value function `J^*(t, x, l)` for the 1D MV-ALM problem. -/
def mvOptimalValue (p : MVALMParameters) (t : ℕ) (x l : ℝ) : EReal :=
  if p.T ≤ t then
    ((⟪stateVec x l, (mat2 1 (-1) (-1) 1).toEuclideanLin (stateVec x l)⟫ : ℝ) : EReal)
  else
    mvBellmanEval p (mvOptimalMatrix p (t + 1)) (mvOptimalConst p (t + 1))
      (mvOptimalPolicy p t) x l

@[simp] theorem mvOptimalMatrix_of_le (p : MVALMParameters) {t : ℕ} (ht : p.T ≤ t) :
    mvOptimalMatrix p t = mat2 1 (-1) (-1) 1 := by
  rw [mvOptimalMatrix]; split_ifs; rfl

theorem mvOptimalMatrix_step (p : MVALMParameters) {t : ℕ} (ht : t < p.T) :
    mvOptimalMatrix p t = mvGreedyMatrix p (mvOptimalMatrix p (t + 1)) := by
  rw [mvOptimalMatrix]
  split_ifs with h
  · exact absurd ht (not_lt_of_ge h)
  · rfl

theorem mvOptimalMatrix_isSymm (p : MVALMParameters) (t : ℕ) :
    (mvOptimalMatrix p t).IsSymm := by
  by_cases ht : p.T ≤ t
  · rw [mvOptimalMatrix_of_le p ht]; exact mat2_isSymm 1 (-1) 1
  · rw [mvOptimalMatrix_step p (lt_of_not_ge ht)]; exact mvGreedyMatrix_isSymm p _

theorem mvOptimalMatrix_00_pos (p : MVALMParameters) (t : ℕ) :
    0 < mvOptimalMatrix p t 0 0 := by
  induction hk : p.T - t generalizing t with
  | zero => simp [mvOptimalMatrix_of_le p (Nat.sub_eq_zero_iff_le.mp hk)]
  | succ k ih =>
      have ht : t < p.T := Nat.lt_of_sub_pos (hk ▸ Nat.succ_pos k)
      rw [mvOptimalMatrix_step p ht]
      exact mvGreedyMatrix_00_pos p (ih (t + 1) (by omega))

@[simp] theorem mvOptimalConst_of_le (p : MVALMParameters) {t : ℕ} (ht : p.T ≤ t) :
    mvOptimalConst p t = 0 := by
  rw [mvOptimalConst]; split_ifs; rfl

theorem mvOptimalConst_step (p : MVALMParameters) {t : ℕ} (ht : t < p.T) :
    mvOptimalConst p t =
      mvGreedyConst p (mvOptimalMatrix p (t + 1)) (mvOptimalConst p (t + 1)) := by
  rw [mvOptimalConst]
  split_ifs with h
  · exact absurd ht (not_lt_of_ge h)
  · rfl

theorem mvOptimalValue_eq_quad (p : MVALMParameters) (t : ℕ) (x l : ℝ) :
    mvOptimalValue p t x l =
      ((⟪stateVec x l, (mvOptimalMatrix p t).toEuclideanLin (stateVec x l)⟫ +
        mvOptimalConst p t : ℝ) : EReal) := by
  dsimp only [mvOptimalValue]
  split_ifs with ht
  · rw [mvOptimalMatrix_of_le p ht, mvOptimalConst_of_le p ht, add_zero]
  · have hlt : t < p.T := lt_of_not_ge ht
    have hpol_eq : mvOptimalPolicy p t = mvGreedyPolicy p (mvOptimalMatrix p (t + 1)) :=
      funext fun a ↦ funext fun b ↦ mvOptimalPolicy_def p t a b
    rw [hpol_eq, mvBellmanEval_greedy_eq p (mvOptimalMatrix_00_pos p (t + 1))
        (mvOptimalConst p (t + 1)) x l,
      ← mvOptimalMatrix_step p hlt, ← mvOptimalConst_step p hlt]

/-- `mvOptimalMatrix` coincides with `repairedRiccatiMatrix (toLQControlParameters p)` for all
`t : ℕ`. -/
theorem mvOptimalMatrix_eq_repairedRiccatiMatrix (p : MVALMParameters) (t : ℕ) :
    mvOptimalMatrix p t = repairedRiccatiMatrix (toLQControlParameters p) t := by
  induction hk : p.T - t generalizing t with
  | zero =>
      have ht : p.T ≤ t := Nat.sub_eq_zero_iff_le.mp hk
      rw [mvOptimalMatrix_of_le p ht, repairedRiccatiMatrix_of_le (toLQControlParameters p) ht,
        toLQControlParameters_QT]
  | succ k ih =>
      have ht : t < p.T := Nat.lt_of_sub_pos (hk ▸ Nat.succ_pos k)
      have hk1 : p.T - (t + 1) = k := by omega
      rw [mvOptimalMatrix_step p ht, repairedRiccatiMatrix_step (toLQControlParameters p) ht,
        ← ih (t + 1) hk1]
      set M := mvOptimalMatrix p (t + 1)
      have hM : M.IsSymm := mvOptimalMatrix_isSymm p (t + 1)
      have hM00 : 0 < M 0 0 := mvOptimalMatrix_00_pos p (t + 1)
      set G := repairedRiccatiG (toLQControlParameters p) M
      have hG00_eq : G 0 0 = (p.B ^ 2 + p.D ^ 2) * M 0 0 := by
        simp only [G, repairedRiccatiG_eq, Matrix.smul_apply, Matrix.add_apply,
          Matrix.vecMulVec_apply, toLQControlParameters_B, toLQControlParameters_D, smul_eq_mul]
        ring
      have hGinv00 : G⁻¹ 0 0 = (G 0 0)⁻¹ := by
        rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv']
      have hH0 : repairedRiccatiH (toLQControlParameters p) M 0 0 = M 0 0 * (p.A * p.B) := by
        simp [repairedRiccatiH_0]
      have hH1 : repairedRiccatiH (toLQControlParameters p) M 1 0 =
          M 0 1 * (p.aBar * p.B + p.rho * p.cBar * p.D) := by
        rw [repairedRiccatiH_1, (hM.apply 1 0).symm]
        simp only [toLQControlParameters_aBar, toLQControlParameters_B, toLQControlParameters_rho,
          toLQControlParameters_cBar, toLQControlParameters_D]
        ring
      rw [repairedRiccatiStep_def, mvGreedyMatrix_def]
      have hbd := p.bd_ne_zero
      have hm := hM00.ne'
      have h10 := (hM.apply 1 0).symm
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · rw [hGinv00, hG00_eq, mvEvalMatrix_00, mvGreedyGainX_def, repairedRiccatiF_00, hH0]
        simp only [toLQControlParameters_A, toLQControlParameters_C]
        field_simp; ring
      · rw [hGinv00, hG00_eq, mvEvalMatrix_01, mvGreedyGainX_def, mvGreedyGainL_def,
          repairedRiccatiF_01, h10, hH0, hH1]
        simp only [toLQControlParameters_A, toLQControlParameters_aBar, toLQControlParameters_rho,
          toLQControlParameters_C, toLQControlParameters_cBar]
        field_simp; ring
      · rw [hGinv00, hG00_eq, mvEvalMatrix_10, mvEvalMatrix_01, mvGreedyGainX_def,
          mvGreedyGainL_def, repairedRiccatiF_10, h10, hH0, hH1]
        simp only [toLQControlParameters_A, toLQControlParameters_aBar, toLQControlParameters_rho,
          toLQControlParameters_C, toLQControlParameters_cBar]
        field_simp; ring
      · rw [hGinv00, hG00_eq, mvEvalMatrix_11, mvGreedyGainL_def, h10, repairedRiccatiF_11, hH1]
        simp only [toLQControlParameters_aBar, toLQControlParameters_cBar]
        field_simp; ring

/-- `mvOptimalConst` coincides with `optimalEntropyConstant (toLQControlParameters p)` for all
`t : ℕ`. -/
theorem mvOptimalConst_eq_optimalEntropyConstant (p : MVALMParameters) (t : ℕ) :
    mvOptimalConst p t = optimalEntropyConstant (toLQControlParameters p) t := by
  induction hk : p.T - t generalizing t with
  | zero =>
      have ht : p.T ≤ t := Nat.sub_eq_zero_iff_le.mp hk
      rw [mvOptimalConst_of_le p ht, optimalEntropyConstant_of_le (toLQControlParameters p) ht]
  | succ k ih =>
      have ht : t < p.T := Nat.lt_of_sub_pos (hk ▸ Nat.succ_pos k)
      rw [mvOptimalConst_step p ht, ← optimalEntropyConstant_step (toLQControlParameters p) ht,
        ih (t + 1) (by omega), mvGreedyConst_def]
      have hM_eq := mvOptimalMatrix_eq_repairedRiccatiMatrix p (t + 1)
      have hM00 : 0 < mvOptimalMatrix p (t + 1) 0 0 := mvOptimalMatrix_00_pos p (t + 1)
      have hdet : (repairedRiccatiG (toLQControlParameters p)
          (repairedRiccatiMatrix (toLQControlParameters p) (t + 1))).det =
          (p.B ^ 2 + p.D ^ 2) * mvOptimalMatrix p (t + 1) 0 0 := by
        rw [← hM_eq, Matrix.det_fin_one, repairedRiccatiG_eq]
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
          toLQControlParameters_B, toLQControlParameters_D, smul_eq_mul]
        ring
      rw [hdet, toLQControlParameters_lam, Nat.cast_one, one_mul,
        show (1 : ℝ) / (π * p.lam) = (π * p.lam)⁻¹ from one_div _,
        ← Real.log_mul (inv_pos.mpr (mul_pos pi_pos p.hlam)).ne'
          (mul_pos p.bd_pos hM00).ne',
        show (π * p.lam)⁻¹ * ((p.B ^ 2 + p.D ^ 2) * mvOptimalMatrix p (t + 1) 0 0) =
          (p.B ^ 2 + p.D ^ 2) * mvOptimalMatrix p (t + 1) 0 0 / (π * p.lam) by ring]
      ring

/-- Pushing forward `mvOptimalPolicy p t x l` along `EuclideanSpace.single 0` yields the Section 2
optimal feedback policy `optimalFeedbackPolicy (toLQControlParameters p) t x l`. -/
theorem mvOptimalPolicy_map_eq_optimalFeedbackPolicy (p : MVALMParameters) (t : ℕ) (x l : ℝ) :
    (mvOptimalPolicy p t x l).map (EuclideanSpace.single 0) =
      optimalFeedbackPolicy (toLQControlParameters p) t x l := by
  rw [optimalFeedbackPolicy_def, ← mvOptimalMatrix_eq_repairedRiccatiMatrix p (t + 1),
    mvOptimalPolicy_def, mvGreedyPolicy_def]
  set M := mvOptimalMatrix p (t + 1)
  have hM : M.IsSymm := mvOptimalMatrix_isSymm p (t + 1)
  have hM00 : M 0 0 ≠ 0 := (mvOptimalMatrix_00_pos p (t + 1)).ne'
  have hbd : p.B ^ 2 + p.D ^ 2 ≠ 0 := p.bd_ne_zero
  set G := repairedRiccatiG (toLQControlParameters p) M
  have hG00 : G 0 0 = (p.B ^ 2 + p.D ^ 2) * M 0 0 := by
    simp only [G, repairedRiccatiG_eq, Matrix.smul_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, toLQControlParameters_B, toLQControlParameters_D, smul_eq_mul]
    ring
  have hGinv00 : G⁻¹ 0 0 = ((p.B ^ 2 + p.D ^ 2) * M 0 0)⁻¹ := by
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, hG00, Ring.inverse_eq_inv']
  have hH0 : repairedRiccatiH (toLQControlParameters p) M 0 0 = M 0 0 * (p.A * p.B) := by
    simp [repairedRiccatiH_0]
  have hH1 : repairedRiccatiH (toLQControlParameters p) M 1 0 =
      M 0 1 * (p.aBar * p.B + p.rho * p.cBar * p.D) := by
    rw [repairedRiccatiH_1, (hM.apply 1 0).symm]
    simp only [toLQControlParameters_aBar, toLQControlParameters_B, toLQControlParameters_rho,
      toLQControlParameters_cBar, toLQControlParameters_D]
    ring
  have hmap := EuclideanSpace.multivariateGaussian_eq_map_single
    (-G⁻¹.toEuclideanLin
      ((Matrix.transpose (repairedRiccatiH (toLQControlParameters p) M)).toEuclideanLin
        (stateVec x l)))
    (((toLQControlParameters p).lam / 2) • G⁻¹)
  have hdef : (default : Fin 1) = 0 := rfl
  rw [hdef] at hmap
  convert hmap.symm using 2
  congr 1
  · simp only [PiLp.neg_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.transpose_apply,
      stateVec_0, stateVec_1, hGinv00, hH0, hH1, mvGreedyGainX_def, mvGreedyGainL_def,
      (hM.apply 1 0).symm]
    field_simp; ring
  · congr 1
    rw [Matrix.smul_apply, smul_eq_mul, hGinv00, toLQControlParameters_lam, mvGreedyVar_def]
    field_simp

/-- `mvOptimalValue` equals the Section 2 dynamic programming value function
`optimalValueFunction (toLQControlParameters p)` for all `t ≤ p.T`. -/
theorem mvOptimalValue_eq_optimalValueFunction (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω (toLQControlParameters p).rho) {t : ℕ} (ht : t ≤ p.T)
    (x l : ℝ) :
    mvOptimalValue p t x l =
      ((optimalValueFunction (toLQControlParameters p) noise t x l : ℝ) : EReal) := by
  have hG : ∀ k ∈ Finset.Ico t p.T,
      (repairedRiccatiG (toLQControlParameters p)
        (repairedRiccatiMatrix (toLQControlParameters p) (k + 1))).PosDef :=
    fun k _ ↦ repairedRiccatiG_posDef_fin_one (toLQControlParameters p)
      (by rw [← mvOptimalMatrix_eq_repairedRiccatiMatrix]; exact mvOptimalMatrix_00_pos p (k + 1))
      (Or.inr (by simpa using p.D_ne_zero))
  rw [mvOptimalValue_eq_quad, mvOptimalMatrix_eq_repairedRiccatiMatrix,
    mvOptimalConst_eq_optimalEntropyConstant,
    (thm_general_repaired (toLQControlParameters p) noise ht hG p.hlam x l).1]

/-- `mvOptimalValue` equals the backward stochastic value `mvStochasticValue` of
`mvOptimalPolicy`. -/
theorem mvOptimalValue_eq_mvStochasticValue (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (t : ℕ) (x l : ℝ) :
    mvOptimalValue p t x l = mvStochasticValue p noise (mvOptimalPolicy p) t x l := by
  induction hk : p.T - t generalizing t x l with
  | zero =>
      have ht : p.T ≤ t := Nat.sub_eq_zero_iff_le.mp hk
      dsimp only [mvOptimalValue]
      simp only [ht, ↓reduceIte]
      exact (mvStochasticValue_of_le p noise _ ht x l).symm
  | succ k ih =>
      have ht : t < p.T := Nat.lt_of_sub_pos (hk ▸ Nat.succ_pos k)
      have hne : ¬ p.T ≤ t := not_le_of_gt ht
      have hnext : ∀ x' l' : ℝ,
          mvStochasticValue p noise (mvOptimalPolicy p) (t + 1) x' l' =
            ((⟪stateVec x' l', (mvOptimalMatrix p (t + 1)).toEuclideanLin (stateVec x' l')⟫ +
              mvOptimalConst p (t + 1) : ℝ) : EReal) :=
        fun x' l' ↦ (ih (t + 1) x' l' (by omega)).symm.trans
          (mvOptimalValue_eq_quad p (t + 1) x' l')
      have hprob : IsProbabilityMeasure (mvOptimalPolicy p t x l) := by
        rw [mvOptimalPolicy_def, mvGreedyPolicy_def]; infer_instance
      have h2 : MemLp id 2 (mvOptimalPolicy p t x l) := by
        rw [mvOptimalPolicy_def, mvGreedyPolicy_def]; exact memLp_id_gaussianReal 2
      rw [mvStochasticValue_step_of_quad p noise (mvOptimalPolicy p) ht
          (mvOptimalMatrix_isSymm p (t + 1)) (mvOptimalConst p (t + 1)) hnext x l h2]
      dsimp only [mvOptimalValue]
      simp only [hne, ↓reduceIte]

private lemma policyIter_at_horizon (p : MVALMParameters) (K1 K2 L N : ℝ) :
    ∀ k t : ℕ, p.T - t = k →
      policyIterMatrix p K1 K2 L N k t = mvOptimalMatrix p t ∧
        policyIterConst p K1 K2 L N k t = mvOptimalConst p t
  | 0, t, hk => by
      have ht : p.T ≤ t := Nat.sub_eq_zero_iff_le.mp hk
      rw [policyIterMatrix_zero, policyIterConst_zero, repairedKLNMatrix_of_le p K1 K2 ht,
        repairedKLNConst_of_le p K1 L N ht, mvOptimalMatrix_of_le p ht,
        mvOptimalConst_of_le p ht]
      exact ⟨rfl, rfl⟩
  | k + 1, t, hk => by
      have ht : t < p.T := Nat.lt_of_sub_pos (hk ▸ Nat.succ_pos k)
      have hne : ¬ p.T ≤ t := not_le_of_gt ht
      obtain ⟨ihM, ihc⟩ := policyIter_at_horizon p K1 K2 L N k (t + 1) (by omega)
      rw [policyIterMatrix_succ p K1 K2 L N k t, policyIterConst_succ p K1 K2 L N k t]
      simp only [hne, ↓reduceIte]
      rw [ihM, ihc, ← mvOptimalMatrix_step p ht, ← mvOptimalConst_step p ht]
      exact ⟨rfl, rfl⟩

/-- Finite-horizon convergence of policy iteration: starting from any initial Gaussian schedule
`initialKLNPolicy p K1 K2 L N`, policy iteration converges in `p.T - t` steps to the exact optimal
exploratory policy (`mvOptimalPolicy` and `optimalFeedbackPolicy`) and optimal value
(`mvOptimalValue` and `optimalValueFunction`) for every `t < p.T`. -/
theorem thm_policy_convergence (p : MVALMParameters) (K1 K2 L N : ℝ)
    {t : ℕ} (ht : t < p.T) (x l : ℝ) :
    policyIterPolicy p K1 K2 L N (p.T - t) t x l = mvOptimalPolicy p t x l ∧
      (policyIterPolicy p K1 K2 L N (p.T - t) t x l).map (EuclideanSpace.single 0) =
        optimalFeedbackPolicy (toLQControlParameters p) t x l ∧
      policyIterValue p K1 K2 L N (p.T - t) t x l = mvOptimalValue p t x l ∧
      ∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
        (noise : CorrelatedWhiteNoise Ω (toLQControlParameters p).rho),
        policyIterValue p K1 K2 L N (p.T - t) t x l =
          ((optimalValueFunction (toLQControlParameters p) noise t x l : ℝ) : EReal) := by
  have hne : ¬ p.T ≤ t := not_le_of_gt ht
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p.T - t = k + 1 := ⟨p.T - t - 1, by omega⟩
  obtain ⟨hM, hc⟩ := policyIter_at_horizon p K1 K2 L N k (t + 1) (by omega)
  have hp_eq : policyIterPolicy p K1 K2 L N (k + 1) t = mvOptimalPolicy p t := by
    ext a b : 2
    rw [policyIterPolicy_succ, mvOptimalPolicy_def, hM]
  have hv_eq : policyIterValue p K1 K2 L N (k + 1) t x l = mvOptimalValue p t x l := by
    rw [policyIterValue_succ]
    dsimp only [mvOptimalValue]
    simp only [hne, ↓reduceIte, hM, hc, hp_eq]
  rw [hk]
  refine ⟨congrFun (congrFun hp_eq x) l, ?_, hv_eq, fun noise ↦ ?_⟩
  · rw [congrFun (congrFun hp_eq x) l, mvOptimalPolicy_map_eq_optimalFeedbackPolicy p t x l]
  · rw [hv_eq, mvOptimalValue_eq_optimalValueFunction p noise ht.le x l]

/-! ### 3. Section 5 Market Non-Vacuity Witness -/

/-- Non-vacuity witness on `section5MarketMVALM` at `(x_0, l_0) = (1, 0.1)`: all theorem
hypotheses (`p.rho ^ 2 ≤ 1`, `0 < L`, `0 < N`, `N * mBar ≠ 1`) hold simultaneously,
`lem_KLN_repaired`, `thm_update_repaired`, `thm_policy_improvement`, and `thm_policy_convergence`
all apply, and step 0 achieves strict value improvement at `t = 11`. -/
theorem section5MarketMVALM_witness :
    ∃ hρ : section5MarketMVALM.rho ^ 2 ≤ 1,
      (1 : ℝ) * mBar section5MarketMVALM 0 ≠ 1 ∧
      mvStochasticValue section5MarketMVALM
        (correlatedWhiteNoiseStd section5MarketMVALM.rho hρ)
        (initialKLNPolicy section5MarketMVALM 0 0 1 1) 0 1 0.1 =
        ((⟪stateVec 1 0.1,
            (repairedKLNMatrix section5MarketMVALM 0 0 0).toEuclideanLin (stateVec 1 0.1)⟫ +
          repairedKLNConst section5MarketMVALM 0 1 1 0 : ℝ) : EReal) ∧
      policyIterValue section5MarketMVALM 0 0 1 1 1 11 1 0.1 <
        policyIterValue section5MarketMVALM 0 0 1 1 0 11 1 0.1 ∧
      policyIterPolicy section5MarketMVALM 0 0 1 1 12 0 1 0.1 =
        mvOptimalPolicy section5MarketMVALM 0 1 0.1 ∧
      policyIterValue section5MarketMVALM 0 0 1 1 12 0 1 0.1 =
        mvOptimalValue section5MarketMVALM 0 1 0.1 ∧
      policyIterValue section5MarketMVALM 0 0 1 1 12 0 1 0.1 =
        ((optimalValueFunction (toLQControlParameters section5MarketMVALM)
          (correlatedWhiteNoiseStd (toLQControlParameters section5MarketMVALM).rho
            (by simpa using hρ)) 0 1 0.1 : ℝ) : EReal) := by
  have hρ : section5MarketMVALM.rho ^ 2 ≤ 1 := by simp; norm_num
  have hNm : (1 : ℝ) * mBar section5MarketMVALM 0 ≠ 1 := by
    rw [mBar_def]; simp; norm_num
  have hconv := thm_policy_convergence section5MarketMVALM 0 0 1 1 (t := 0) (by simp) 1 0.1
  have h12 : section5MarketMVALM.T - 0 = 12 := by simp
  rw [h12] at hconv
  refine ⟨hρ, hNm,
    lem_KLN_repaired section5MarketMVALM (correlatedWhiteNoiseStd section5MarketMVALM.rho hρ)
      0 0 1 1 (by norm_num) (by norm_num) 0 1 0.1,
    ?_, hconv.1, hconv.2.2.1, hconv.2.2.2 _⟩
  rw [policyIterValue_eq_quad section5MarketMVALM 0 0 1 1 (by norm_num) (by norm_num) 1 11 1 0.1,
    policyIterValue_eq_quad section5MarketMVALM 0 0 1 1 (by norm_num) (by norm_num) 0 11 1 0.1,
    EReal.coe_lt_coe_iff]
  have hM12 : policyIterMatrix section5MarketMVALM 0 0 1 1 0 12 = mat2 1 (-1) (-1) 1 := by
    rw [policyIterMatrix_zero]; exact repairedKLNMatrix_of_le _ _ _ (by simp)
  have hv11 : (0 : ℝ) < section5MarketMVALM.lam * 1 * 1 ^ (12 - 11 - 1) := by
    simp; norm_num
  have hstep := one_step_improvement_psd section5MarketMVALM
    (policyIterMatrix_isSymm section5MarketMVALM 0 0 1 1 0 12)
    (policyIterMatrix_00_pos section5MarketMVALM 0 0 1 1 0 12)
    (policyIterConst section5MarketMVALM 0 0 1 1 0 12) 0 0 hv11
  have hquad : 0 ≤ ⟪stateVec 1 0.1,
      (policyIterMatrix section5MarketMVALM 0 0 1 1 0 11).toEuclideanLin (stateVec 1 0.1)⟫ -
      ⟪stateVec 1 0.1,
        (policyIterMatrix section5MarketMVALM 0 0 1 1 1 11).toEuclideanLin (stateVec 1 0.1)⟫ := by
    have hq := isSymmPSD2_quad hstep.1 1 0.1
    have hM0_11 : policyIterMatrix section5MarketMVALM 0 0 1 1 0 11 =
        mvEvalMatrix section5MarketMVALM 0 0
          (policyIterMatrix section5MarketMVALM 0 0 1 1 0 12) := by
      rw [policyIterMatrix_zero, policyIterMatrix_zero]
      exact repairedKLNMatrix_step _ 0 0 (by simp)
    have hM1_11 : policyIterMatrix section5MarketMVALM 0 0 1 1 1 11 =
        mvGreedyMatrix section5MarketMVALM
          (policyIterMatrix section5MarketMVALM 0 0 1 1 0 12) := by
      rw [policyIterMatrix_succ]; simp
    rw [hM0_11, hM1_11, inner_matrix_stateVec, inner_matrix_stateVec,
      ← (mvEvalMatrix_isSymm section5MarketMVALM 0 0 _).apply 1 0,
      ← (mvGreedyMatrix_isSymm section5MarketMVALM _).apply 1 0]
    simp only [Matrix.sub_apply] at hq
    linarith
  have hc_lt : policyIterConst section5MarketMVALM 0 0 1 1 1 11 <
      policyIterConst section5MarketMVALM 0 0 1 1 0 11 := by
    have hc1 : policyIterConst section5MarketMVALM 0 0 1 1 1 11 =
        mvGreedyConst section5MarketMVALM
          (policyIterMatrix section5MarketMVALM 0 0 1 1 0 12) 0 := by
      rw [policyIterConst_succ, policyIterConst_zero]
      simp only [section5MarketMVALM_T, show ¬ (12 ≤ 11) by decide, ↓reduceIte]
      rw [repairedKLNConst_of_le _ _ _ _ (by simp)]
    have hc0 : policyIterConst section5MarketMVALM 0 0 1 1 0 11 =
        0 + (section5MarketMVALM.B ^ 2 + section5MarketMVALM.D ^ 2) *
          (mBar section5MarketMVALM 0) ^ (12 - 11 - 1) *
          (section5MarketMVALM.lam * 1 * 1 ^ (12 - 11 - 1)) -
          (section5MarketMVALM.lam / 2) * Real.log (2 * π * Real.exp 1 *
            (section5MarketMVALM.lam * 1 * 1 ^ (12 - 11 - 1))) := by
      rw [policyIterConst_zero, repairedKLNConst_step section5MarketMVALM 0 1 1 (by simp)
        (by norm_num) (by norm_num), repairedKLNConst_of_le section5MarketMVALM 0 1 1 (by simp)]
      simp
    rw [hc1, hc0, hM12, mvGreedyConst_def, mat2_00, mBar_def]
    have hlog_lt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 0.205)
      (by norm_num : (0.205 : ℝ) ≠ 1)
    have hlog1 :
        Real.log (2 * π * Real.exp 1 * (section5MarketMVALM.lam * 1 * 1 ^ (12 - 11 - 1))) =
          1 + Real.log (0.1 * π) := by
      have harg : 2 * π * Real.exp 1 * (section5MarketMVALM.lam * 1 * 1 ^ (12 - 11 - 1)) =
          Real.exp 1 * (0.1 * π) := by
        simp; ring
      rw [harg, Real.log_mul (Real.exp_pos 1).ne' (mul_pos (by norm_num) pi_pos).ne', Real.log_exp]
    have hlog2 : Real.log ((section5MarketMVALM.B ^ 2 + section5MarketMVALM.D ^ 2) * 1 /
        (π * section5MarketMVALM.lam)) = Real.log 0.205 - Real.log (0.1 * π) := by
      have harg : (section5MarketMVALM.B ^ 2 + section5MarketMVALM.D ^ 2) * 1 /
          (π * section5MarketMVALM.lam) = 0.205 / (0.1 * π) := by
        simp; field_simp [pi_pos.ne']; norm_num
      rw [harg, Real.log_div (by norm_num) (mul_pos (by norm_num) pi_pos).ne']
    rw [hlog1, hlog2]
    simp only [section5MarketMVALM_B, section5MarketMVALM_D, section5MarketMVALM_lam]
    norm_num at *
    linarith
  linarith

end Papers.arxiv_2412_05906
