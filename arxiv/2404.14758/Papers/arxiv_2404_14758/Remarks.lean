module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.LocalConvergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytical Remarks (`arxiv-2404.14758`, Remarks 1, 3, and 4)

Formalizes the standalone quantitative claims from Remarks 1, 3, and 4 of `arXiv:2404.14758`:

1. `remark1_rate_and_passes` (Remark 1, `full_paper.tex:124-127`): under the sample-size regime of
   Theorem 5 (`\ref{final_result}`), the per-epoch contraction factor `ρ` satisfies `0 < ρ < 1 / 2`,
   while `tMax = n / b` uses `2 * b * tMax ≤ 2 * n` inner-loop gradient oracle calls (`2 * n` when
   `b ∣ n`) and at most `3 * n` total gradient oracle calls including the outer full gradient.
2. `remark3_step_size_regime` (Remark 3, `Convergence_analysis.tex:290-292`): exact equivalence
   between the optimal step size `η = b √α β / n` satisfying the Lemma 5 requirements
   `η < 1 / (4 √α)` and `η < b / (48 α^{3/2} κ)` and the threshold conditions
   `48 α² κ β < n` and `b < n / (4 α β)`.
3. `remark4_batch_bound_reduction` (Remark 4, `Convergence_analysis.tex:457-459`): setting
   `γ = 1280 β² L` reduces Lemma 8's second mini-batch cap `γ n / (96² β² L²)` to `(5 / 36) n / L`
   (`O(n / ln n)`), whereas repaired Case 2 of Theorems 4–5 sharpens this to `n / (500 L³)`
   (`O(n / ln³ n)`).
-/

public section

namespace Papers.arxiv_2404_14758

section AnalyticalRemarks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- Remark 1 (`full_paper.tex:124-127`): under Theorem 5's `ln^7` sample-size condition, the
per-epoch contraction factor `ρ = c_3 κ α² ln(n max(s, 1) / δ)^3 / n` satisfies `0 < ρ < 1 / 2`,
and `tMax = n / b` uses at most `2 * n` inner mini-batch gradient evaluations (`= 2 * n` when
`b ∣ n`) and at most `3 * n` total component gradient calls per outer epoch. -/
theorem remark1_rate_and_passes (P : FiniteSumProblem ι n)
    {b tMax s : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax_eq : tMax = n / b)
    {alpha delta : ℝ} (hα : 1 ≤ alpha) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hn_thm4 : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
      (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
        max (s : ℝ) 1 / delta)) ^ 7 < (n : ℝ)) :
    let c3 : ℝ := 6 * Real.exp 2 * 1280 * 32 ^ 2
    let rho : ℝ := c3 * P.kappa * alpha ^ 2 *
      (Real.log ((n : ℝ) * max (s : ℝ) 1 / delta)) ^ 3 / (n : ℝ)
    0 < rho ∧ rho < 1 / 2 ∧
      1 ≤ tMax ∧ n < b * (tMax + 1) ∧
      2 * b * tMax ≤ 2 * n ∧ n + 2 * b * tMax ≤ 3 * n ∧
      (b ∣ n → 2 * b * tMax = 2 * n) := by
  intro c3 rho
  set δ' : ℝ := delta / max (s : ℝ) 1
  have hmax_ge1 : (1 : ℝ) ≤ max (s : ℝ) 1 := le_max_right _ _
  have hmax_pos : (0 : ℝ) < max (s : ℝ) 1 := by linarith
  have hδ'0 : 0 < δ' := div_pos hδ0 hmax_pos
  have hδ'1 : δ' ≤ 1 := (div_le_one hmax_pos).mpr (hδ1.trans hmax_ge1)
  have hdiv_eq1 : 2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 / δ' =
      2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * max (s : ℝ) 1 / delta := by
    dsimp [δ']; field_simp [hmax_pos.ne', hδ0.ne']
  have hdiv_eq2 : (n : ℝ) / δ' = (n : ℝ) * max (s : ℝ) 1 / delta := by
    dsimp [δ']; field_simp [hmax_pos.ne', hδ0.ne']
  have hn' := hdiv_eq1.symm ▸ hn_thm4
  obtain ⟨hlog_gt20, hn_five⟩ := log_seven_implies_five P.one_le_kappa hα hδ'0 hδ'1 hn'
  rw [hdiv_eq2] at hlog_gt20 hn_five
  set L : ℝ := Real.log ((n : ℝ) * max (s : ℝ) 1 / delta)
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have hα_pos : 0 < alpha := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
  have hL_pos : 0 < L := by linarith
  have hrho_pos : 0 < rho := by
    dsimp [rho, c3]
    positivity
  have hexp2_lt : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [he2]
    nlinarith [Real.exp_pos 1]
  have hL2_gt : (400 : ℝ) < L ^ 2 := by nlinarith
  have hnum_lt : 2 * (c3 * P.kappa * alpha ^ 2 * L ^ 3) < (n : ℝ) := by
    have hc3_lt : 2 * c3 < 400 * 1280 * 32 ^ 2 := by
      dsimp [c3]
      nlinarith
    have hcoeff : 2 * c3 * P.kappa * alpha ^ 2 * L ^ 3 ≤
        400 * 1280 * 32 ^ 2 * P.kappa * alpha ^ 2 * L ^ 5 := by
      have h1 : 2 * c3 * (P.kappa * alpha ^ 2) ≤ 400 * 1280 * 32 ^ 2 * (P.kappa * alpha ^ 2) :=
        mul_le_mul_of_nonneg_right hc3_lt.le (by positivity)
      have hL3_le_L5 : L ^ 3 ≤ L ^ 5 := by
        have h1_le : (1 : ℝ) ≤ L ^ 2 := by linarith
        calc
          L ^ 3 = L ^ 3 * 1 := (mul_one _).symm
          _ ≤ L ^ 3 * L ^ 2 := mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = L ^ 5 := by ring
      calc
        2 * c3 * P.kappa * alpha ^ 2 * L ^ 3
            = (2 * c3 * (P.kappa * alpha ^ 2)) * L ^ 3 := by ring
        _ ≤ (400 * 1280 * 32 ^ 2 * (P.kappa * alpha ^ 2)) * L ^ 3 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (400 * 1280 * 32 ^ 2 * (P.kappa * alpha ^ 2)) * L ^ 5 :=
              mul_le_mul_of_nonneg_left hL3_le_L5 (by positivity)
        _ = 400 * 1280 * 32 ^ 2 * P.kappa * alpha ^ 2 * L ^ 5 := by ring
    linarith
  have hrho_lt : rho < 1 / 2 := by
    dsimp [rho]
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    linarith
  have htMax_pos : 1 ≤ tMax := by
    rw [htMax_eq]
    exact Nat.div_pos hbn hb
  have hlt_mul : n < b * (tMax + 1) := by
    rw [htMax_eq, mul_add, mul_one, mul_comm b (n / b)]
    exact Nat.lt_div_mul_add hb
  have hmul_le : b * tMax ≤ n := by
    rw [htMax_eq]
    exact Nat.mul_div_le n b
  have htwo_le : 2 * b * tMax ≤ 2 * n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hmul_le
  refine ⟨hrho_pos, hrho_lt, htMax_pos, hlt_mul, htwo_le, by omega, fun hdvd ↦ ?_⟩
  rw [htMax_eq, Nat.mul_assoc, Nat.mul_div_cancel' hdvd]

/-- Remark 3 (`Convergence_analysis.tex:290-292`): for `η = b √α β / n` (with `0 < b`, `0 < α`,
`0 < β`), the two step-size bounds required by Lemma 5 (`\ref{submartingale_prop}`) hold if and only
if `48 α² κ β < n` and `b < n / (4 α β)`, respectively. -/
theorem remark3_step_size_regime (P : FiniteSumProblem ι n)
    {b : ℕ} (hb : 0 < b) {alpha beta eta : ℝ} (hα : 0 < alpha) (hβ : 0 < beta)
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ)) :
    (48 * alpha ^ 2 * P.kappa * beta < (n : ℝ) ↔
        eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa)) ∧
      ((b : ℝ) < (n : ℝ) / (4 * alpha * beta) ↔
        eta < 1 / (4 * Real.sqrt alpha)) ∧
      ((48 * alpha ^ 2 * P.kappa * beta < (n : ℝ) ∧
          (b : ℝ) < (n : ℝ) / (4 * alpha * beta)) ↔
        eta < min (1 / (4 * Real.sqrt alpha))
          ((b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have hsα_pos : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr hα
  have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt hα.le
  have hrpow : alpha ^ ((3 : ℝ) / 2) = alpha * Real.sqrt alpha := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hα, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hiff1 : 48 * alpha ^ 2 * P.kappa * beta < (n : ℝ) ↔
      eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa) := by
    rw [hη_eq, hrpow, div_lt_div_iff₀ hn_pos (by positivity)]
    have hmul_eq : (b : ℝ) * Real.sqrt alpha * beta * (48 * (alpha * Real.sqrt alpha) * P.kappa) =
        (b : ℝ) * (48 * alpha ^ 2 * P.kappa * beta) := by
      calc
        (b : ℝ) * Real.sqrt alpha * beta * (48 * (alpha * Real.sqrt alpha) * P.kappa)
            = (b : ℝ) * (48 * alpha * (Real.sqrt alpha * Real.sqrt alpha) * P.kappa * beta) := by
              ring
        _ = (b : ℝ) * (48 * alpha ^ 2 * P.kappa * beta) := by
              rw [hsq]; ring
    rw [hmul_eq, mul_lt_mul_iff_right₀ hb_pos]
  have hiff2 : (b : ℝ) < (n : ℝ) / (4 * alpha * beta) ↔
      eta < 1 / (4 * Real.sqrt alpha) := by
    rw [hη_eq, lt_div_iff₀ (by positivity), div_lt_div_iff₀ hn_pos (by positivity), one_mul]
    have hmul_eq : (b : ℝ) * Real.sqrt alpha * beta * (4 * Real.sqrt alpha) =
        (b : ℝ) * (4 * alpha * beta) := by
      calc
        (b : ℝ) * Real.sqrt alpha * beta * (4 * Real.sqrt alpha)
            = (b : ℝ) * (4 * (Real.sqrt alpha * Real.sqrt alpha) * beta) := by ring
        _ = (b : ℝ) * (4 * alpha * beta) := by rw [hsq]
    rw [hmul_eq]
  refine ⟨hiff1, hiff2, ?_⟩
  rw [lt_min_iff, hiff1, hiff2, and_comm]

/-- Remark 4 (`Convergence_analysis.tex:457-459`): substituting `γ = 1280 β² L` into Lemma 8's
mini-batch threshold simplifies `γ n / (96² β² L²)` to `(5 / 36) n / L` (`O(n / ln n)`), whereas
Case 2 of Theorems 4–5 sharpens the `L⁴` denominator `γ n / (800² β² L⁴)` to `n / (500 L³)`. -/
theorem remark4_batch_bound_reduction {n_val b_val alpha beta gamma L : ℝ}
    (hα : 0 < alpha) (hβ : 0 < beta) (hL : 0 < L)
    (hγ : gamma = 1280 * beta ^ 2 * L) :
    gamma * n_val / (96 ^ 2 * beta ^ 2 * L ^ 2) = (5 / 36 : ℝ) * n_val / L ∧
      (b_val < min (n_val / (4 * alpha * beta))
          (gamma * n_val / (96 ^ 2 * beta ^ 2 * L ^ 2)) ↔
        b_val < min (n_val / (4 * alpha * beta)) ((5 / 36 : ℝ) * n_val / L)) ∧
      gamma * n_val / (800 ^ 2 * beta ^ 2 * L ^ 4) = n_val / (500 * L ^ 3) := by
  have hβ0 : beta ≠ 0 := hβ.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hα0 : alpha ≠ 0 := hα.ne'
  have heq1 : gamma * n_val / (96 ^ 2 * beta ^ 2 * L ^ 2) = (5 / 36 : ℝ) * n_val / L := by
    rw [hγ]
    field_simp
    ring
  have heq2 : gamma * n_val / (800 ^ 2 * beta ^ 2 * L ^ 4) = n_val / (500 * L ^ 3) := by
    rw [hγ]
    field_simp
    ring
  refine ⟨heq1, ?_, heq2⟩
  rw [heq1]

end AnalyticalRemarks

end Papers.arxiv_2404_14758
