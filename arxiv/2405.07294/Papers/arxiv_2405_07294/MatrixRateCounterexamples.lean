module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.MatrixSharpness
import Mathlib.Probability.Independence.Integration

/-!
# Counterexample to Matrix Eq. (3.10) Without $T_n^{-1/2}$ (`main.tex` lines 624--631)

This module constructs `erratum4TModel`, a causal `MatrixFactorModelSeq` with $d_{1,n} = d_{2,n}
= (n + 4)^4$, $T_n = n + 4$, $\alpha_1 = \alpha_2 = (1, 3/4)$, $C_{k,j} = 1$, $\mathbf{E}_t =
\mathbf{0}$, $\hat{\mathbf{Q}}_k = \mathbf{Q}_k$, and short-memory 2-tap MA(1) causal Rademacher
factors (`twoTapProcess rademacherArrayProd22`).

It satisfies `(M1)`--`(M5)`, `(IC)`, `HasMatrixFactorSqRate`, strict $\alpha_{k,r_k} >
\alpha_{k,1}/2$, and $c_{k,j} = o(1)$ (`erratum4TModel_assumptions`), yet $|\hat{\alpha}_{1,0} -
\alpha_{1,0}| \asymp_{\mathbb{P}} T_n^{-1/2} / \log d_{1,n} \gg m_n^{-1} / \log d_{1,n}$,
refuting the paper's eq. (3.10) (`\label{eqn:improved_rate_matrix}`, `main.tex` lines 624--631,
1252, 1299, 1344, 1354--1358) in both single-rate and `∃ U V` additive `O_P + o_P` forms
(`thm_matrix_improved_rate_without_T_sqrt_counterexample` and
`thm_matrix_improved_rate_without_T_sqrt_part2_counterexample`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».erratum4TModel`: short-memory causal `MatrixFactorModelSeq` witness
  with $d_{k,n} = (n + 4)^4$ and $T_n = n + 4$.
* `Papers.«arxiv-2405.07294».erratum4TModel_assumptions`: verifies `(M1)`--`(M5)`, `(IC)`,
  `HasMatrixFactorSqRate`, $\alpha_{k,r_k} > \alpha_{k,1}/2$, $C_{k,j} = 1$, and
  `matrixRateC{1,2} → 0`.
* `Papers.«arxiv-2405.07294».thm_matrix_improved_rate_without_T_sqrt_counterexample`,
  `Papers.«arxiv-2405.07294».thm_matrix_improved_rate_without_T_sqrt_part2_counterexample`:
  standard-Lean-axioms disproofs of eq. (3.10) without $T_n^{-1/2}$.

## Source correspondence

* Section 3.2, Theorem 3 Part 2 (`main.tex` lines 623--631, `\label{eqn:improved_rate_matrix}`)
  and Section 5 Appendix (`main.tex` lines 1252, 1299, 1344, 1354--1358).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Short-Memory Matrix Witness Model `erratum4TModel` and Its Assumptions -/

private def err4TT (n : ℕ) : ℕ := n + 4
private def err4TDim (n : ℕ) : ℕ := (err4TT n) ^ 4
private noncomputable def err4TAlpha : Fin 2 → ℝ := ![1, 3 / 4]
private def err4TC : Fin 2 → ℝ := ![1, 1]

private def err4TQ (n : ℕ) : Matrix (Fin (err4TDim n)) (Fin 2) ℝ :=
  basisMat (err4TDim n) 0 1

private noncomputable def err4TA (n : ℕ) : Matrix (Fin (err4TDim n)) (Fin 2) ℝ :=
  err4TQ n * diagSqrt (fun j ↦ err4TC j * (err4TDim n : ℝ) ^ (err4TAlpha j))

private theorem err4TT_ge_four (n : ℕ) : 4 ≤ err4TT n := by dsimp [err4TT]; omega
private theorem err4TT_pos (n : ℕ) : 0 < err4TT n := by dsimp [err4TT]; omega

private theorem err4TDim_ge_256 (n : ℕ) : 256 ≤ err4TDim n := by
  dsimp [err4TDim, err4TT]
  calc 256 = 4 ^ 4 := by norm_num
    _ ≤ (n + 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4

private theorem err4TQ_ortho (n : ℕ) : (err4TQ n)ᵀ * err4TQ n = 1 :=
  basisMat_ortho (by have := err4TDim_ge_256 n; omega)
    (by have := err4TDim_ge_256 n; omega) (by omega)

private theorem err4TM1 :
    MatrixAssumptionM1 err4TDim err4TDim err4TAlpha err4TC err4TAlpha err4TC
      err4TA err4TQ err4TA err4TQ := by
  have hV1 : VectorAssumptionV1 err4TDim err4TAlpha err4TC err4TA err4TQ :=
    { hd_gt_one := fun n ↦ by have := err4TDim_ge_256 n; omega
      hα_pos := fun j ↦ by fin_cases j <;> norm_num [err4TAlpha]
      hα_le_one := fun j ↦ by fin_cases j <;> norm_num [err4TAlpha]
      hα_antitone := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [err4TAlpha]
      hC_pos := fun j ↦ by fin_cases j <;> norm_num [err4TC]
      hQ_ortho := err4TQ_ortho
      hA_eq := fun _ ↦ rfl }
  exact ⟨hV1, hV1⟩

private theorem err4TM3 :
    MatrixAssumptionM3 (rademacherMeasure 4) err4TDim err4TDim err4TT (fun _ _ _ ↦ 0) := by
  rw [matrixAssumptionM3_iff]
  constructor <;> exact isBigOInProb_of_bdd zero_le_one (Filter.Eventually.of_forall fun _ _ ↦ by
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Finset.sum_const_zero, smul_zero,
      norm_zero, abs_zero]; positivity)

private theorem err4TT_tendsto :
    Filter.Tendsto (fun n ↦ (err4TT n : ℝ)) Filter.atTop Filter.atTop :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)).congr fun _ ↦ rfl

/-- Short-memory causal `MatrixFactorModelSeq` witness with $d_{1,n} = d_{2,n} = (n + 4)^4$,
$T_n = n + 4$, $\alpha_1 = \alpha_2 = (1, 3/4)$, $C_{k,j} = 1$, zero noise $\mathbf{E}_t = 0$,
and exact $\hat{\mathbf{Q}}_k = \mathbf{Q}_k$, refuting Theorem 3 Part 2
(`eqn:improved_rate_matrix`) without $T_n^{-1/2}$. -/
noncomputable def erratum4TModel :
    MatrixFactorModelSeq ((ℤ × Fin 4) → Bool) (rademacherMeasure 4) 2 2 :=
  MatrixFactorModelSeq.ofCausal (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    err4TT_pos err4TT_tendsto err4TM1 (fun _ ↦ isIidStdInnovation_rademacherArrayProd22)
    (fun _ ↦ isCausalLinearProcess_twoTapProcess isIidStdInnovation_rademacherArrayProd22)
    err4TM3 (fun n _ ↦ err4TQ_ortho n) (fun n _ ↦ err4TQ_ortho n)

private theorem err4TDim_rpow_three_fourths (n : ℕ) :
    (err4TDim n : ℝ) ^ (3 / 4 : ℝ) = (err4TT n : ℝ) ^ 3 := by
  rw [err4TDim, Nat.cast_pow, ← Real.rpow_natCast ((err4TT n : ℝ)) 4,
    ← Real.rpow_mul (Nat.cast_nonneg _), show (4 : ℕ) * (3 / 4 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]

private theorem err4TDim_rpow_neg_one_fourth (n : ℕ) :
    (err4TDim n : ℝ) ^ (- (1 / 4 : ℝ)) = (err4TT n : ℝ)⁻¹ := by
  rw [err4TDim, Nat.cast_pow, ← Real.rpow_natCast ((err4TT n : ℝ)) 4,
    ← Real.rpow_mul (Nat.cast_nonneg _), show (4 : ℕ) * (- (1 / 4 : ℝ)) = -1 by norm_num,
    Real.rpow_neg_one]

private theorem err4TDim_rpow_of_eq (n : ℕ) (e : ℝ) (k : ℤ) (hk : 4 * e = k) :
    (err4TDim n : ℝ) ^ e = (err4TT n : ℝ) ^ k := by
  rw [err4TDim, Nat.cast_pow, ← Real.rpow_natCast ((err4TT n : ℝ)) 4,
    ← Real.rpow_mul (Nat.cast_nonneg _), show (4 : ℕ) * e = (k : ℝ) by simpa using hk,
    Real.rpow_intCast]

private theorem err4TRateC1_le (j : Fin 2) (n : ℕ) :
    matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T erratum4TModel.α1
      erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max j n ≤
      4 * (err4TT n : ℝ)⁻¹ := by
  have hi1M : erratum4TModel.i1_max = 0 := by
    change vecStrongIdx (by norm_num : 0 < 2) = 0; rw [vecStrongIdx_def]; rfl
  have hi2M : erratum4TModel.i2_max = 0 := by
    change vecStrongIdx (by norm_num : 0 < 2) = 0; rw [vecStrongIdx_def]; rfl
  have hm_ge : (4 : ℝ) ≤ (err4TT n : ℝ) := by exact_mod_cast err4TT_ge_four n
  have hm_pos : (0 : ℝ) < (err4TT n : ℝ) := by linarith
  have h1_ratio : (err4TDim n : ℝ) / ((err4TDim n : ℝ) * (err4TT n : ℝ)) = (err4TT n : ℝ)⁻¹ := by
    have hd_pos : (0 : ℝ) < (err4TDim n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num) (err4TDim_ge_256 n)
    field_simp [hd_pos.ne', hm_pos.ne']
  have hinv_le1 : (err4TT n : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  have h_one_add_le : 1 + (err4TT n : ℝ)⁻¹ ≤ 2 := by linarith
  have h_sqrt_le : Real.sqrt (1 + (err4TT n : ℝ)⁻¹) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hα1_0 : erratum4TModel.α1 0 = 1 := rfl
  have hα1_1 : erratum4TModel.α1 1 = 3 / 4 := rfl
  have hα2_0 : erratum4TModel.α2 0 = 1 := rfl
  rw [matrixRateC1_def, hi1M, hi2M]
  change (err4TDim n : ℝ) ^ (erratum4TModel.α1 0 / 2 - erratum4TModel.α1 j) *
      (err4TDim n : ℝ) ^ ((1 - erratum4TModel.α2 0) / 2) *
      Real.sqrt (1 + (err4TDim n : ℝ) / ((err4TDim n : ℝ) * (err4TT n : ℝ))) +
    (err4TDim n : ℝ) ^ (- erratum4TModel.α1 j) * (err4TDim n : ℝ) ^ (1 - erratum4TModel.α2 0) *
      (1 + (err4TDim n : ℝ) / ((err4TDim n : ℝ) * (err4TT n : ℝ))) ≤ 4 * (err4TT n : ℝ)⁻¹
  rw [hα1_0, hα2_0, sub_self, zero_div, Real.rpow_zero, mul_one, mul_one, h1_ratio]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [hα1_0, err4TDim_rpow_of_eq n (1 / 2 - 1) (-2) (by norm_num),
      err4TDim_rpow_of_eq n (-1) (-4) (by norm_num)]
    have h_m2 : (err4TT n : ℝ) ^ (-2 : ℤ) ≤ (err4TT n : ℝ)⁻¹ := by
      rw [← _root_.zpow_neg_one (err4TT n : ℝ)]
      exact zpow_le_zpow_right₀ (by linarith) (by omega)
    have h_m4 : (err4TT n : ℝ) ^ (-4 : ℤ) ≤ (err4TT n : ℝ)⁻¹ := by
      rw [← _root_.zpow_neg_one (err4TT n : ℝ)]
      exact zpow_le_zpow_right₀ (by linarith) (by omega)
    have h1 := mul_le_mul h_m2 h_sqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul h_m4 h_one_add_le (by positivity) (by positivity)
    linarith
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hα1_1, err4TDim_rpow_of_eq n (1 / 2 - 3 / 4) (-1) (by norm_num),
      err4TDim_rpow_of_eq n (- (3 / 4)) (-3) (by norm_num), _root_.zpow_neg_one]
    have h_m3 : (err4TT n : ℝ) ^ (-3 : ℤ) ≤ (err4TT n : ℝ)⁻¹ := by
      rw [← _root_.zpow_neg_one (err4TT n : ℝ)]
      exact zpow_le_zpow_right₀ (by linarith) (by omega)
    have h1 := mul_le_mul_of_nonneg_left h_sqrt_le (by positivity : 0 ≤ (err4TT n : ℝ)⁻¹)
    have h2 := mul_le_mul h_m3 h_one_add_le (by positivity) (by positivity)
    linarith

/-- `erratum4TModel` satisfies `(M1)`--`(M5)`, `(IC)`, `HasMatrixFactorSqRate`, strict
$\alpha_{k,r_k} > \alpha_{k,1}/2$, $C_{k,j} = 1$, and vanishing $c_{k,j} = o(1)$. -/
theorem erratum4TModel_assumptions :
    HasMatrixIC erratum4TModel ∧ HasMatrixM4 erratum4TModel ∧ HasMatrixM5 erratum4TModel ∧
      HasMatrixFactorSqRate erratum4TModel ∧
      erratum4TModel.α1 erratum4TModel.i1_max / 2 < erratum4TModel.α1 erratum4TModel.i1_min ∧
      erratum4TModel.α2 erratum4TModel.i2_max / 2 < erratum4TModel.α2 erratum4TModel.i2_min ∧
      (∀ j : Fin 2, erratum4TModel.C1_const j = 1) ∧
      (∀ i : Fin 2, erratum4TModel.C2_const i = 1) ∧
      (∀ j : Fin 2, Filter.Tendsto (fun n ↦ matrixRateC1 erratum4TModel.d1 erratum4TModel.d2
        erratum4TModel.T erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max
        erratum4TModel.i2_max j n) Filter.atTop (nhds 0)) ∧
      (∀ i : Fin 2, Filter.Tendsto (fun n ↦ matrixRateC2 erratum4TModel.d1 erratum4TModel.d2
        erratum4TModel.T erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max
        erratum4TModel.i2_max i n) Filter.atTop (nhds 0)) := by
  have hi0 : vecStrongIdx (by norm_num : 0 < 2) = 0 := by rw [vecStrongIdx_def]; rfl
  have hi1 : vecWeakIdx (by norm_num : 0 < 2) = 1 := by rw [vecWeakIdx_def]; rfl
  have hIC : HasMatrixIC erratum4TModel := fun n ↦ by
    rw [holdsIdentifiabilityCondition_iff, Matrix.trace_diagonal, Matrix.trace_diagonal]; rfl
  have hM4 : HasMatrixM4 erratum4TModel := by
    refine ⟨?_, ?_⟩ <;> exact isLittleOInProb_of_tendsto_zero (rademacherMeasure 4)
      (g := fun _ ↦ 0) tendsto_const_nhds (Filter.Eventually.of_forall fun n _ ↦ by
        have h0 : err4TQ n - err4TQ n = 0 := sub_self _
        change |‖err4TQ n - err4TQ n‖| ≤ _
        rw [h0, norm_zero, abs_zero]; simp)
  have hm_inv_tend : Filter.Tendsto (fun n ↦ (err4TT n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp err4TT_tendsto
  have hm_neg3_tend : Filter.Tendsto (fun n ↦ (err4TT n : ℝ) ^ (-3 : ℤ)) Filter.atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp err4TT_tendsto).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_intCast]; congr 1; norm_num
  have hdiv_to_zero :
      Filter.Tendsto
        (fun n ↦ (err4TDim n : ℝ) / ((err4TDim n : ℝ) ^ (1 : ℝ) * (err4TT n : ℝ)))
        Filter.atTop (nhds 0) := by
    have h_eq :
        (fun n ↦ (err4TDim n : ℝ) / ((err4TDim n : ℝ) ^ (1 : ℝ) * (err4TT n : ℝ))) =
          fun n ↦ (err4TT n : ℝ)⁻¹ := by
      ext n
      have hd_pos : (0 : ℝ) < (err4TDim n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num) (err4TDim_ge_256 n)
      have hm_pos : (0 : ℝ) < (err4TT n : ℝ) := by exact_mod_cast err4TT_pos n
      rw [Real.rpow_one]; field_simp [hd_pos.ne', hm_pos.ne']
    rw [h_eq]; exact hm_inv_tend
  have hcross_to_zero :
      Filter.Tendsto
        (fun n ↦ (err4TDim n : ℝ) ^ (1 - (1 : ℝ)) / (err4TDim n : ℝ) ^ (3 / 4 : ℝ))
        Filter.atTop (nhds 0) := by
    have h_eq :
        (fun n ↦ (err4TDim n : ℝ) ^ (1 - (1 : ℝ)) / (err4TDim n : ℝ) ^ (3 / 4 : ℝ)) =
          fun n ↦ (err4TT n : ℝ) ^ (-3 : ℤ) := by
      ext n
      rw [sub_self, Real.rpow_zero, err4TDim_rpow_three_fourths, one_div,
        ← zpow_natCast (err4TT n : ℝ) 3, ← _root_.zpow_neg]
      rfl
    rw [h_eq]; exact hm_neg3_tend
  have hM5 : HasMatrixM5 erratum4TModel := by
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    have hi1M : erratum4TModel.i1_max = 0 := hi0
    have hi1m : erratum4TModel.i1_min = 1 := hi1
    have hi2M : erratum4TModel.i2_max = 0 := hi0
    have hi2m : erratum4TModel.i2_min = 1 := hi1
    have hd1 : erratum4TModel.d1 = err4TDim := rfl
    have hd2 : erratum4TModel.d2 = err4TDim := rfl
    have hT : erratum4TModel.T = err4TT := rfl
    have hα1_0 : erratum4TModel.α1 0 = 1 := rfl
    have hα1_1 : erratum4TModel.α1 1 = 3 / 4 := rfl
    have hα2_0 : erratum4TModel.α2 0 = 1 := rfl
    have hα2_1 : erratum4TModel.α2 1 = 3 / 4 := rfl
    rw [hi1M, hi1m, hi2M, hi2m, hd1, hd2, hT, hα1_0, hα1_1, hα2_0, hα2_1]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      hdiv_to_zero, hdiv_to_zero, hcross_to_zero, hcross_to_zero⟩
  have hF_rate : HasMatrixFactorSqRate erratum4TModel :=
    HasMatrixFactorSqRate.of_causal_summable_sq_autocov (by norm_num : 0 < 2)
      (by norm_num : 0 < 2) err4TT_pos err4TT_tendsto err4TM1
      (fun _ ↦ isIidStdInnovation_rademacherArrayProd22)
      (fun _ ↦ isCausalLinearProcess_twoTapProcess isIidStdInnovation_rademacherArrayProd22)
      summable_sq_linearFilterAutocov_twoTapFilter err4TM3
      (fun n _ ↦ err4TQ_ortho n) (fun n _ ↦ err4TQ_ortho n)
  have hc1_tend (j : Fin 2) :
      Filter.Tendsto (fun n ↦ matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
        erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max j n)
        Filter.atTop (nhds 0) :=
    squeeze_zero (fun n ↦ matrixRateC1_nonneg _ _ _ _ _ _ _ j n) (err4TRateC1_le j)
      (by simpa using hm_inv_tend.const_mul 4)
  have hc2_tend (i : Fin 2) :
      Filter.Tendsto (fun n ↦ matrixRateC2 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
        erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max i n)
        Filter.atTop (nhds 0) := by
    have heq : (fun n ↦ matrixRateC2 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
        erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max i n) =
        fun n ↦ matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
          erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max i n := by
      ext n; rw [matrixRateC2_def]; rfl
    rw [heq]; exact hc1_tend i
  refine ⟨hIC, hM4, hM5, hF_rate, ?_, ?_, fun j ↦ by fin_cases j <;> rfl,
      fun i ↦ by fin_cases i <;> rfl, hc1_tend, hc2_tend⟩
  · change erratum4TModel.α1 (vecStrongIdx (by norm_num : 0 < 2)) / 2 <
        erratum4TModel.α1 (vecWeakIdx (by norm_num : 0 < 2))
    rw [hi0, hi1]; change (1 : ℝ) / 2 < 3 / 4; norm_num
  · change erratum4TModel.α2 (vecStrongIdx (by norm_num : 0 < 2)) / 2 <
        erratum4TModel.α2 (vecWeakIdx (by norm_num : 0 < 2))
    rw [hi0, hi1]; change (1 : ℝ) / 2 < 3 / 4; norm_num

/-! ### Section 2: Bonami--Paley--Zygmund Lower Tail for the Sample Second Moment -/

private noncomputable def err4TW (T : ℕ) (p : Fin 2 × Fin 2)
    (ω : (ℤ × Fin 4) → Bool) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (twoTapProcess rademacherArrayProd22 (t : ℤ) p ω) ^ 2

private noncomputable def err4TZ (T : ℕ) (ω : (ℤ × Fin 4) → Bool) : ℝ :=
  ∑ t : Fin T, rademacherArray 4 (t : ℤ) (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω *
    rademacherArray 4 ((t : ℤ) - 1) (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω

private theorem err4TW_bounds (T : ℕ) (hT : 0 < T) (p : Fin 2 × Fin 2)
    (ω : (ℤ × Fin 4) → Bool) :
    (1 / 16 : ℝ) ≤ err4TW T p ω ∧ err4TW T p ω ≤ 9 / 4 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hterm (t : Fin T) :
      (1 / 16 : ℝ) ≤ (twoTapProcess rademacherArrayProd22 (t : ℤ) p ω) ^ 2 ∧
      (twoTapProcess rademacherArrayProd22 (t : ℤ) p ω) ^ 2 ≤ 9 / 4 := by
    have hb := twoTapProcess_pm_one_abs_bounds rademacherArrayProd22_pm_one (t : ℤ) p ω
    have h1 := pow_le_pow_left₀ (by norm_num) hb.1 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hb.2 2
    rw [sq_abs] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hlo : (T : ℝ) * (1 / 16 : ℝ) ≤
      ∑ t : Fin T, (twoTapProcess rademacherArrayProd22 (t : ℤ) p ω) ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ (hterm t).1
  have hhi : ∑ t : Fin T, (twoTapProcess rademacherArrayProd22 (t : ℤ) p ω) ^ 2 ≤
      (T : ℝ) * (9 / 4 : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ (hterm t).2
  dsimp [err4TW]
  refine ⟨?_, ?_⟩
  · calc (1 / 16 : ℝ) = (1 / (T : ℝ)) * ((T : ℝ) * (1 / 16 : ℝ)) := by field_simp [hT_pos.ne']
      _ ≤ (1 / (T : ℝ)) * ∑ t : Fin T, (twoTapProcess rademacherArrayProd22 (t : ℤ) p ω) ^ 2 :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
  · calc (1 / (T : ℝ)) * ∑ t : Fin T, (twoTapProcess rademacherArrayProd22 (t : ℤ) p ω) ^ 2
        ≤ (1 / (T : ℝ)) * ((T : ℝ) * (9 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = 9 / 4 := by field_simp [hT_pos.ne']

private theorem err4TW_zero_sub_one (T : ℕ) (hT : 0 < T) (ω : (ℤ × Fin 4) → Bool) :
    err4TW T (0, 0) ω - 1 = (Real.sqrt 3 / (2 * (T : ℝ))) * err4TZ T ω := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hterm (t : Fin T) :
      (twoTapProcess rademacherArrayProd22 (t : ℤ) (0, 0) ω) ^ 2 =
        1 + Real.sqrt 3 / 2 *
          (rademacherArray 4 (t : ℤ) (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω *
            rademacherArray 4 ((t : ℤ) - 1) (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω) := by
    rw [twoTapProcess_def, rademacherArrayProd22_def, rademacherArrayProd22_def]
    have hz0 := rademacherArray_sq 4 (t : ℤ) (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω
    have hz1 := rademacherArray_sq 4 ((t : ℤ) - 1) (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω
    set u := rademacherArray 4 (t : ℤ) (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω
    set v := rademacherArray 4 ((t : ℤ) - 1) (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω
    calc ((Real.sqrt 3 / 2) * u + (1 / 2) * v) ^ 2
        = (Real.sqrt 3 ^ 2 / 4) * u ^ 2 + Real.sqrt 3 / 2 * (u * v) + (1 / 4) * v ^ 2 := by ring
      _ = 1 + Real.sqrt 3 / 2 * (u * v) := by rw [hsq3, hz0, hz1]; ring
  dsimp [err4TW, err4TZ]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  field_simp [hT_pos.ne']; ring

private theorem err4TZ_eq_rademacherPoly (T : ℕ) :
    let pair : Fin T → Finset ℤ := fun t ↦ {(t : ℤ), (t : ℤ) - 1}
    let c : Finset ℤ → ℝ :=
      fun A ↦ if A ∈ (Finset.univ : Finset (Fin T)).image pair then 1 else 0
    err4TZ T = rademacherPoly (Finset.Icc (-1 : ℤ) (T : ℤ)) 2 c
      (fun u ω ↦ rademacherArray 4 u (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω) := by
  intro pair c; ext ω
  let s : Finset ℤ := Finset.Icc (-1 : ℤ) (T : ℤ)
  let z : ℤ → ((ℤ × Fin 4) → Bool) → ℝ :=
    fun u ω ↦ rademacherArray 4 u (finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)) ω
  have hinj : Function.Injective pair := by
    intro t₁ t₂ heq
    have h1 : (t₁ : ℤ) ∈ pair t₂ := heq ▸ Finset.mem_insert_self _ _
    have h2 : (t₂ : ℤ) ∈ pair t₁ := heq.symm ▸ Finset.mem_insert_self _ _
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> ext <;> omega
  have hsub : (Finset.univ : Finset (Fin T)).image pair ⊆ s.powerset.filter (·.card ≤ 2) := by
    intro A hA
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ ?_, by rw [Finset.card_pair (by omega : (t : ℤ) ≠ (t : ℤ) - 1)]⟩
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [s, Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
  rw [rademacherPoly_def, ← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun t₁ _ t₂ _ h ↦ hinj h)]
    dsimp [err4TZ]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hc : c (pair t) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_image_of_mem pair (Finset.mem_univ t)) h
    rw [hc, one_mul, Finset.prod_pair (by omega : (t : ℤ) ≠ (t : ℤ) - 1)]
  · intro A _ hA
    dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA), zero_mul]

private theorem err4TZ_sq_integral (T : ℕ) :
    ∫ ω, (err4TZ T ω) ^ 2 ∂(rademacherMeasure 4) = (T : ℝ) := by
  let μ := rademacherMeasure 4
  let coord : Fin 4 := finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)
  let z : ℤ → ((ℤ × Fin 4) → Bool) → ℝ := fun u ω ↦ rademacherArray 4 u coord ω
  have hz_meas (u : ℤ) : Measurable (z u) := by
    have heq : z u = fun ω ↦ rademacherVal (ω (u, coord)) := by
      ext ω; exact rademacherArray_def 4 u coord ω
    rw [heq]
    exact (Measurable.of_discrete : Measurable rademacherVal).comp
      (measurable_pi_apply (u, coord))
  have hz_ind : ProbabilityTheory.iIndepFun z μ :=
    (isIidStdInnovation_rademacherArray 4).indep.precomp
      (g := fun u : ℤ ↦ (u, coord)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hz_mean (u : ℤ) : ∫ ω, z u ω ∂μ = 0 :=
    (isIidStdInnovation_rademacherArray 4).mean_zero u coord
  have hz_int (u : ℤ) : Integrable (z u) μ :=
    (MemLp.of_bound (hz_meas u).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      nlinarith [rademacherArray_sq 4 u coord ω, sq_abs (z u ω), abs_nonneg (z u ω)]) :
      MemLp (z u) 2 μ).integrable one_le_two
  have hprod_int (t s : Fin T) :
      Integrable (fun ω ↦ (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) *
        (z (s : ℤ) ω * z ((s : ℤ) - 1) ω)) μ :=
    (MemLp.of_bound ((((hz_meas _).mul (hz_meas _)).mul
      ((hz_meas _).mul (hz_meas _))).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        have hsq (u : ℤ) : |z u ω| = 1 := by
          nlinarith [rademacherArray_sq 4 u coord ω, sq_abs (z u ω), abs_nonneg (z u ω)]
        simp only [z] at hsq
        rw [hsq, hsq, hsq, hsq]; norm_num) : MemLp _ 2 μ).integrable one_le_two
  have hzero (a b c d : ℤ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
      ∫ ω, z a ω * (z b ω * z c ω * z d ω) ∂μ = 0 := by
    let S : Finset ℤ := {b, c, d}
    have haS : a ∉ S := by simp [S, hab, hac, had]
    have hfin := hz_ind.indepFun_finset {a} S (Finset.disjoint_singleton_left.mpr haS) hz_meas
    let eval3 (g : ↥S → ℝ) : ℝ :=
      g ⟨b, by simp [S]⟩ * g ⟨c, by simp [S]⟩ * g ⟨d, by simp [S]⟩
    have hm3 : Measurable eval3 := by
      dsimp only [eval3]
      exact ((measurable_pi_apply (⟨b, by simp [S]⟩ : ↥S)).mul
        (measurable_pi_apply (⟨c, by simp [S]⟩ : ↥S))).mul
        (measurable_pi_apply (⟨d, by simp [S]⟩ : ↥S))
    have hind := hfin.comp (measurable_pi_apply (⟨a, by simp⟩ : ↥({a} : Finset ℤ))) hm3
    have hint3 : Integrable (fun ω ↦ z b ω * z c ω * z d ω) μ :=
      (MemLp.of_bound (((hz_meas b).mul (hz_meas c)).mul (hz_meas d)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
          have hsq (u : ℤ) : |z u ω| = 1 := by
            nlinarith [rademacherArray_sq 4 u coord ω, sq_abs (z u ω), abs_nonneg (z u ω)]
          simp only [z] at hsq
          rw [hsq, hsq, hsq]; norm_num) : MemLp _ 2 μ).integrable one_le_two
    have hm := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
      hind (hz_int a).1 hint3.1
    change ∫ ω, z a ω * (z b ω * z c ω * z d ω) ∂μ =
      (∫ ω, z a ω ∂μ) * ∫ ω, z b ω * z c ω * z d ω ∂μ at hm
    rw [hm, hz_mean a, zero_mul]
  have hterm (t s : Fin T) :
      ∫ ω, (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) * (z (s : ℤ) ω * z ((s : ℤ) - 1) ω) ∂μ =
        if t = s then 1 else 0 := by
    by_cases hts : t = s
    · subst hts; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have h1 (ω : (ℤ × Fin 4) → Bool) :
          (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) * (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) = 1 := by
        have hsq (u : ℤ) : z u ω * z u ω = 1 := by
          simpa only [← sq] using rademacherArray_sq 4 u coord ω
        calc (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) * (z (t : ℤ) ω * z ((t : ℤ) - 1) ω)
            = (z (t : ℤ) ω * z (t : ℤ) ω) * (z ((t : ℤ) - 1) ω * z ((t : ℤ) - 1) ω) := by ring
          _ = 1 * 1 := by rw [hsq, hsq]
          _ = 1 := one_mul 1
      simp_rw [h1, integral_const, smul_eq_mul, probReal_univ, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hts) with hlt | hgt
      · have heq (ω : (ℤ × Fin 4) → Bool) :
            (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) * (z (s : ℤ) ω * z ((s : ℤ) - 1) ω) =
              z (s : ℤ) ω * (z ((s : ℤ) - 1) ω * z (t : ℤ) ω * z ((t : ℤ) - 1) ω) := by ring
        simp_rw [heq]
        exact hzero (s : ℤ) ((s : ℤ) - 1) (t : ℤ) ((t : ℤ) - 1) (by omega) (by omega) (by omega)
      · have heq (ω : (ℤ × Fin 4) → Bool) :
            (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) * (z (s : ℤ) ω * z ((s : ℤ) - 1) ω) =
              z (t : ℤ) ω * (z ((t : ℤ) - 1) ω * z (s : ℤ) ω * z ((s : ℤ) - 1) ω) := by ring
        simp_rw [heq]
        exact hzero (t : ℤ) ((t : ℤ) - 1) (s : ℤ) ((s : ℤ) - 1) (by omega) (by omega) (by omega)
  have hexp (ω : (ℤ × Fin 4) → Bool) :
      (err4TZ T ω) ^ 2 = ∑ t : Fin T, ∑ s : Fin T,
        (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) * (z (s : ℤ) ω * z ((s : ℤ) - 1) ω) := by
    change (∑ t : Fin T, z (t : ℤ) ω * z ((t : ℤ) - 1) ω) ^ 2 = _
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  change ∫ ω, (err4TZ T ω) ^ 2 ∂μ = (T : ℝ)
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun t _ ↦ integrable_finsetSum Finset.univ fun s _ ↦
      hprod_int t s]
  simp_rw [show ∀ t : Fin T,
      ∫ ω, ∑ s : Fin T, (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) *
        (z (s : ℤ) ω * z ((s : ℤ) - 1) ω) ∂μ =
      ∑ s : Fin T, ∫ ω, (z (t : ℤ) ω * z ((t : ℤ) - 1) ω) *
        (z (s : ℤ) ω * z ((s : ℤ) - 1) ω) ∂μ from
    fun t ↦ integral_finsetSum Finset.univ fun s _ ↦ hprod_int t s, hterm]
  simp

private theorem err4TW_pz (T : ℕ) (hT : 0 < T) :
    (1 / 144 : ℝ) ≤ (rademacherMeasure 4).real
      {ω | (3 / 8 : ℝ) * (T : ℝ) ^ (- (1 / 2 : ℝ)) < |err4TW T (0, 0) ω - 1|} := by
  let μ := rademacherMeasure 4
  let coord : Fin 4 := finProdFinEquiv ((0, 0) : Fin 2 × Fin 2)
  let z : ℤ → ((ℤ × Fin 4) → Bool) → ℝ := fun u ω ↦ rademacherArray 4 u coord ω
  let pair : Fin T → Finset ℤ := fun t ↦ {(t : ℤ), (t : ℤ) - 1}
  let c : Finset ℤ → ℝ :=
    fun A ↦ if A ∈ (Finset.univ : Finset (Fin T)).image pair then 1 else 0
  let s : Finset ℤ := Finset.Icc (-1 : ℤ) (T : ℤ)
  have hz_meas (u : ℤ) : Measurable (z u) := by
    have heq : z u = fun ω ↦ rademacherVal (ω (u, coord)) := by
      ext ω; exact rademacherArray_def 4 u coord ω
    rw [heq]
    exact (Measurable.of_discrete : Measurable rademacherVal).comp
      (measurable_pi_apply (u, coord))
  have hz_ind : ProbabilityTheory.iIndepFun z μ :=
    (isIidStdInnovation_rademacherArray 4).indep.precomp
      (g := fun u : ℤ ↦ (u, coord)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hpoly : err4TZ T = rademacherPoly s 2 c z := err4TZ_eq_rademacherPoly T
  have hZ_L4 : MemLp (err4TZ T) 4 μ := by
    rw [hpoly]
    exact rademacherPoly_memLp hz_meas (fun u ω ↦ rademacherArray_sq 4 u coord ω) s 2 c 4
  have hbon : ∫ ω, (err4TZ T ω) ^ 4 ∂μ ≤ 81 * (∫ ω, (err4TZ T ω) ^ 2 ∂μ) ^ 2 := by
    rw [hpoly]
    simpa only [show (9 : ℝ) ^ 2 = 81 by norm_num] using
      bonami_rademacherPoly_L4_le hz_ind hz_meas
        (fun u ω ↦ rademacherArray_sq 4 u coord ω)
        (fun u ↦ (isIidStdInnovation_rademacherArray 4).mean_zero u coord) s 2 c
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hv : 0 < ∫ ω, (err4TZ T ω) ^ 2 ∂μ := by rw [err4TZ_sq_integral]; exact hT_pos
  have hpz := paley_zygmund_sq hZ_L4 (by norm_num : (0 : ℝ) < 81) hv hbon
  rw [err4TZ_sq_integral] at hpz
  have hsub : {ω | (1 / 2 : ℝ) * Real.sqrt (T : ℝ) < |err4TZ T ω|} ⊆
      {ω | (3 / 8 : ℝ) * (T : ℝ) ^ (- (1 / 2 : ℝ)) < |err4TW T (0, 0) ω - 1|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [err4TW_zero_sub_one T hT, abs_mul,
      abs_of_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity))]
    have hsqrt3 : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpow : (T : ℝ) ^ (- (1 / 2 : ℝ)) = Real.sqrt (T : ℝ) / (T : ℝ) := by
      rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      have hmul := Real.mul_self_sqrt hT_pos.le
      field_simp [hT_pos.ne']
      nlinarith
    have hlt1 : (Real.sqrt 3 / (2 * (T : ℝ))) * ((1 / 2 : ℝ) * Real.sqrt (T : ℝ)) <
        (Real.sqrt 3 / (2 * (T : ℝ))) * |err4TZ T ω| :=
      mul_lt_mul_of_pos_left hω (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity))
    have hle2 : (3 / 8 : ℝ) * (T : ℝ) ^ (- (1 / 2 : ℝ)) ≤
        (Real.sqrt 3 / (2 * (T : ℝ))) * ((1 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
      rw [hpow, show (Real.sqrt 3 / (2 * (T : ℝ))) * ((1 / 2 : ℝ) * Real.sqrt (T : ℝ)) =
          (Real.sqrt 3 / 4) * (Real.sqrt (T : ℝ) / (T : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Real.sqrt_nonneg _) hT_pos.le)
    exact hle2.trans_lt hlt1
  calc (1 / 144 : ℝ) = (9 / 16 : ℝ) / 81 := by norm_num
    _ ≤ μ.real {ω | (1 / 2 : ℝ) * Real.sqrt (T : ℝ) < |err4TZ T ω|} := hpz
    _ ≤ _ := measureReal_mono hsub

/-! ### Section 3: Exact Estimator Relations and Pointwise Lower Bound -/

private theorem abs_sub_one_le_81_mul_abs_log {u : ℝ} (hu0 : 0 < u) (hu81 : u ≤ 81) :
    |u - 1| ≤ 81 * |Real.log u| := by
  rcases le_or_gt u 1 with hle1 | hgt1
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (Real.log_nonpos hu0.le hle1)]
    have h1 := Real.log_le_sub_one_of_pos hu0
    have hlog_nn : 0 ≤ -Real.log u := by linarith [Real.log_nonpos hu0.le hle1]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg hgt1.le)]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
    rw [Real.log_inv] at hinv
    have h_div : (u - 1) / u ≤ Real.log u := by
      linarith [show u⁻¹ - 1 = -((u - 1) / u) by field_simp [hu0.ne']; ring]
    have h_mul := mul_le_mul_of_nonneg_left h_div hu0.le
    rw [mul_div_cancel₀ _ hu0.ne'] at h_mul
    exact h_mul.trans (mul_le_mul_of_nonneg_right hu81 (Real.log_nonneg hgt1.le))

private theorem erratum4TModel_projS1_eq (n : ℕ) (ω : (ℤ × Fin 4) → Bool) (j : Fin 2) :
    erratum4TModel.projS1 n ω j j =
      erratum4TModel.dDiag1 n j *
        (erratum4TModel.dDiag2 n 0 * err4TW (err4TT n) (j, 0) ω +
         erratum4TModel.dDiag2 n 1 * err4TW (err4TT n) (j, 1) ω) := by
  rw [MatrixFactorModelSeq.projS1_def,
    matrixProjectedCov1_eq_add (erratum4TModel.hQ2_orth n ω) (erratum4TModel.dDiag2_nonneg n)
      (erratum4TModel.loadingA1_def n ω) (erratum4TModel.loadingA2_def n ω)
      (erratum4TModel.obsX_def n ω),
    matrixS11_mode1_eq_add]
  have hQ : (erratum4TModel.Q1_hat n ω)ᵀ * erratum4TModel.Q1 n ω = 1 := err4TQ_ortho n
  have hE0 : erratum4TModel.E n ω = fun _ ↦ 0 := rfl
  simp only [matrixS12_mode1_def, matrixS21_mode1_def, matrixS22_mode1_def,
    matrixS11_2_mode1_def, matrixS11_3_mode1_def, matrixS11_4_mode1_def,
    hE0, hQ, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Finset.sum_const_zero, smul_zero, add_zero, sub_self, zero_mul]
  rw [matrixS11_1_mode1_diag _ _ _ j (erratum4TModel.dDiag1_nonneg n j)]
  congr 1
  rw [show (1 / (erratum4TModel.T n : ℝ)) * ∑ t : Fin (erratum4TModel.T n),
      ∑ i : Fin 2, erratum4TModel.dDiag2 n i * (erratum4TModel.F n ω t j i) ^ 2 =
      (1 / (err4TT n : ℝ)) * ∑ t : Fin (err4TT n),
      ∑ i : Fin 2, erratum4TModel.dDiag2 n i *
        (twoTapProcess rademacherArrayProd22 (t : ℤ) (j, i) ω) ^ 2 by rfl]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Fin.sum_univ_two, mul_add, ← mul_assoc]
  dsimp [err4TW]
  ring

private theorem erratum4TModel_projS2_eq (n : ℕ) (ω : (ℤ × Fin 4) → Bool) (i : Fin 2) :
    erratum4TModel.projS2 n ω i i =
      erratum4TModel.dDiag2 n i *
        (erratum4TModel.dDiag1 n 0 * err4TW (err4TT n) (0, i) ω +
         erratum4TModel.dDiag1 n 1 * err4TW (err4TT n) (1, i) ω) := by
  rw [MatrixFactorModelSeq.projS2_def, matrixProjectedCov2_eq_mode1_transpose,
    matrixProjectedCov1_eq_add (erratum4TModel.hQ1_orth n ω) (erratum4TModel.dDiag1_nonneg n)
      (erratum4TModel.loadingA2_def n ω) (erratum4TModel.loadingA1_def n ω)
      (fun t ↦ by rw [erratum4TModel.obsX_def, matrixObsAt_transpose]),
    matrixS11_mode1_eq_add]
  have hQ : (erratum4TModel.Q2_hat n ω)ᵀ * erratum4TModel.Q2 n ω = 1 := err4TQ_ortho n
  have hE0 : erratum4TModel.E n ω = fun _ ↦ 0 := rfl
  simp only [matrixS12_mode1_def, matrixS21_mode1_def, matrixS22_mode1_def,
    matrixS11_2_mode1_def, matrixS11_3_mode1_def, matrixS11_4_mode1_def,
    hE0, hQ, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Finset.sum_const_zero, smul_zero, add_zero, sub_self, zero_mul]
  rw [matrixS11_1_mode1_diag _ _ _ i (erratum4TModel.dDiag2_nonneg n i)]
  congr 1
  rw [show (1 / (erratum4TModel.T n : ℝ)) * ∑ t : Fin (erratum4TModel.T n),
      ∑ j : Fin 2, erratum4TModel.dDiag1 n j * ((erratum4TModel.F n ω t)ᵀ i j) ^ 2 =
      (1 / (err4TT n : ℝ)) * ∑ t : Fin (err4TT n),
      ∑ j : Fin 2, erratum4TModel.dDiag1 n j *
        (twoTapProcess rademacherArrayProd22 (t : ℤ) (j, i) ω) ^ 2 by rfl]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Fin.sum_univ_two, mul_add, ← mul_assoc]
  dsimp [err4TW]
  ring

private theorem erratum4TModel_estAlpha1_lower (n : ℕ) (ω : (ℤ × Fin 4) → Bool) :
    (4 / 225 : ℝ) * |err4TW (err4TT n) (0, 0) ω - 1| - (68 / 9 : ℝ) * (err4TT n : ℝ)⁻¹ ≤
      162 * Real.log (erratum4TModel.d1 n : ℝ) *
        |erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0| := by
  let m : ℝ := (err4TT n : ℝ)
  let d : ℝ := (err4TDim n : ℝ)
  have hm_ge4 : 4 ≤ m := by dsimp [m]; exact_mod_cast err4TT_ge_four n
  have hm_pos : 0 < m := by linarith
  have hd_eq : (erratum4TModel.d1 n : ℝ) = d := rfl
  have hd2_eq : (erratum4TModel.d2 n : ℝ) = d := rfl
  have hd_gt1 : 1 < d := by dsimp [d]; exact_mod_cast erratum4TModel.hd1_gt_one n
  have hlogd_pos : 0 < Real.log d := Real.log_pos hd_gt1
  have hd0 : erratum4TModel.dDiag1 n 0 = d := by
    rw [MatrixFactorModelSeq.dDiag1_def, hd_eq]
    have hC : erratum4TModel.C1_const 0 = 1 := rfl
    have hα : erratum4TModel.α1 0 = 1 := rfl
    rw [hC, hα, one_mul, Real.rpow_one]
  have hd1 : erratum4TModel.dDiag1 n 1 = m ^ 3 := by
    rw [MatrixFactorModelSeq.dDiag1_def, hd_eq]
    have hC : erratum4TModel.C1_const 1 = 1 := rfl
    have hα : erratum4TModel.α1 1 = 3 / 4 := rfl
    rw [hC, hα, one_mul, err4TDim_rpow_three_fourths]
  have hd2_0 : erratum4TModel.dDiag2 n 0 = d := hd0
  have hd2_1 : erratum4TModel.dDiag2 n 1 = m ^ 3 := hd1
  have hdm4 : d = m ^ 4 := by dsimp [d, m, err4TDim]; push_cast; rfl
  have hg2_eq : erratum4TModel.g2 n = m ^ 3 * (m + 1) := by
    rw [MatrixFactorModelSeq.g2_def, Fin.sum_univ_two, hd2_0, hd2_1, hdm4]; ring
  have hg2_pos : 0 < erratum4TModel.g2 n := erratum4TModel.g2_pos n
  let w0 : ℝ := m / (m + 1)
  let w1 : ℝ := 1 / (m + 1)
  let W00 := err4TW (err4TT n) (0, 0) ω
  let W01 := err4TW (err4TT n) (0, 1) ω
  let W10 := err4TW (err4TT n) (1, 0) ω
  let W11 := err4TW (err4TT n) (1, 1) ω
  let X : ℝ := w0 * W00 + w1 * W01
  let Y : ℝ := w0 ^ 2 * W00 + w0 * w1 * (W01 + W10) + w1 ^ 2 * W11
  have hw01 : w0 + w1 = 1 := by dsimp [w0, w1]; field_simp [(by linarith : m + 1 ≠ 0)]
  have hw0_ge : 4 / 5 ≤ w0 := by
    dsimp [w0]; rw [le_div_iff₀ (by linarith)]; linarith
  have hw0_le1 : w0 ≤ 1 := by
    dsimp [w0]; rw [div_le_one (by linarith)]; linarith
  have hw0_nn : 0 ≤ w0 := by linarith
  have hw1_nn : 0 ≤ w1 := by dsimp [w1]; positivity
  have hw1_le_inv : w1 ≤ m⁻¹ := by
    dsimp [w1]; rw [one_div]; exact inv_anti₀ hm_pos (by linarith)
  have hw1_le_fourth : w1 ≤ 1 / 4 := by
    have : m⁻¹ ≤ 1 / 4 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hm_ge4
    linarith
  have hW00 := err4TW_bounds (err4TT n) (err4TT_pos n) (0, 0) ω
  have hW01 := err4TW_bounds (err4TT n) (err4TT_pos n) (0, 1) ω
  have hW10 := err4TW_bounds (err4TT n) (err4TT_pos n) (1, 0) ω
  have hW11 := err4TW_bounds (err4TT n) (err4TT_pos n) (1, 1) ω
  have hX_lo : 1 / 16 ≤ X := by
    calc (1 / 16 : ℝ) = (w0 + w1) * (1 / 16) := by rw [hw01, one_mul]
      _ = w0 * (1 / 16) + w1 * (1 / 16) := by ring
      _ ≤ w0 * W00 + w1 * W01 := add_le_add
        (mul_le_mul_of_nonneg_left hW00.1 hw0_nn)
        (mul_le_mul_of_nonneg_left hW01.1 hw1_nn)
  have hX_hi : X ≤ 9 / 4 := by
    calc X = w0 * W00 + w1 * W01 := rfl
      _ ≤ w0 * (9 / 4) + w1 * (9 / 4) := add_le_add
        (mul_le_mul_of_nonneg_left hW00.2 hw0_nn)
        (mul_le_mul_of_nonneg_left hW01.2 hw1_nn)
      _ = (w0 + w1) * (9 / 4) := by ring
      _ = 9 / 4 := by rw [hw01, one_mul]
  have hsum_sq : w0 ^ 2 + w0 * w1 * 2 + w1 ^ 2 = 1 := by
    calc w0 ^ 2 + w0 * w1 * 2 + w1 ^ 2 = (w0 + w1) ^ 2 := by ring
      _ = 1 := by rw [hw01, one_pow]
  have hY_lo : 1 / 16 ≤ Y := by
    calc (1 / 16 : ℝ) = (w0 ^ 2 + w0 * w1 * 2 + w1 ^ 2) * (1 / 16) := by rw [hsum_sq, one_mul]
      _ = w0 ^ 2 * (1 / 16) + w0 * w1 * (1 / 16 + 1 / 16) + w1 ^ 2 * (1 / 16) := by ring
      _ ≤ w0 ^ 2 * W00 + w0 * w1 * (W01 + W10) + w1 ^ 2 * W11 := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hW00.1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (add_le_add hW01.1 hW10.1) (mul_nonneg hw0_nn hw1_nn)))
        (mul_le_mul_of_nonneg_left hW11.1 (sq_nonneg _))
  have hY_hi : Y ≤ 9 / 4 := by
    calc Y = w0 ^ 2 * W00 + w0 * w1 * (W01 + W10) + w1 ^ 2 * W11 := rfl
      _ ≤ w0 ^ 2 * (9 / 4) + w0 * w1 * (9 / 4 + 9 / 4) + w1 ^ 2 * (9 / 4) := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hW00.2 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (add_le_add hW01.2 hW10.2) (mul_nonneg hw0_nn hw1_nn)))
        (mul_le_mul_of_nonneg_left hW11.2 (sq_nonneg _))
      _ = (w0 ^ 2 + w0 * w1 * 2 + w1 ^ 2) * (9 / 4) := by ring
      _ = 9 / 4 := by rw [hsum_sq, one_mul]
  have hS1_00 : erratum4TModel.projS1 n ω 0 0 / (erratum4TModel.g2 n * d) = X := by
    rw [erratum4TModel_projS1_eq n ω 0, hd0, hd2_0, hd2_1, hg2_eq, hdm4]
    dsimp [X, w0, w1, W00, W01]
    field_simp [hm_pos.ne', (by linarith : m + 1 ≠ 0)]
  have hg2Hat_sq : (erratum4TModel.g2Hat n ω / erratum4TModel.g2 n) ^ 2 = Y := by
    have htr_eq : (erratum4TModel.projS1 n ω).trace = (erratum4TModel.projS2 n ω).trace := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two,
        erratum4TModel_projS1_eq n ω 0, erratum4TModel_projS1_eq n ω 1,
        erratum4TModel_projS2_eq n ω 0, erratum4TModel_projS2_eq n ω 1,
        hd0, hd1, hd2_0, hd2_1]
      ring
    have htr_tot : (erratum4TModel.projS1 n ω).trace = (erratum4TModel.g2 n) ^ 2 * Y := by
      rw [Matrix.trace_fin_two, erratum4TModel_projS1_eq n ω 0, erratum4TModel_projS1_eq n ω 1,
        hd0, hd1, hd2_0, hd2_1, hg2_eq, hdm4]
      dsimp [Y, w0, w1, W00, W01, W10, W11]
      field_simp [hm_pos.ne', (by linarith : m + 1 ≠ 0)]
      ring
    have hg2_hat_eq : erratum4TModel.g2Hat n ω = Real.sqrt (erratum4TModel.projS1 n ω).trace := by
      rw [MatrixFactorModelSeq.g2Hat_def, matrixTraceEst2_def, ← htr_eq, hd_eq, hd2_eq]
      have hdr : ((2 : ℕ) : ℝ) * d ≠ 0 := by positivity
      rw [div_self hdr, mul_one,
        show ((erratum4TModel.projS1 n ω).trace + (erratum4TModel.projS1 n ω).trace) / 2 =
          (erratum4TModel.projS1 n ω).trace from by ring]
    rw [div_pow, hg2_hat_eq,
      Real.sq_sqrt (by rw [htr_tot]; exact mul_nonneg (sq_nonneg _) (by linarith)), htr_tot]
    field_simp [hg2_pos.ne']
  have hlog_eq : 2 * Real.log d * (erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0) =
      Real.log (X ^ 2 / Y) := by
    have hα0 : erratum4TModel.α1 0 = 1 := rfl
    have hg2Hat_pos : 0 < erratum4TModel.g2Hat n ω := by
      have hsq : 0 < (erratum4TModel.g2Hat n ω / erratum4TModel.g2 n) ^ 2 := by
        rw [hg2Hat_sq]; linarith
      have hne : erratum4TModel.g2Hat n ω / erratum4TModel.g2 n ≠ 0 := fun h ↦ by
        rw [h, zero_pow two_ne_zero] at hsq; linarith
      have hnn : 0 ≤ erratum4TModel.g2Hat n ω := by
        rw [MatrixFactorModelSeq.g2Hat_def, matrixTraceEst2_def]; exact Real.sqrt_nonneg _
      exact lt_of_le_of_ne hnn fun h ↦ hne (by rw [← h, zero_div])
    have hratio : erratum4TModel.projS1 n ω 0 0 / (erratum4TModel.g2Hat n ω * d) =
        X / (erratum4TModel.g2Hat n ω / erratum4TModel.g2 n) := by
      have hmul : erratum4TModel.projS1 n ω 0 0 = X * (erratum4TModel.g2 n * d) := by
        rw [← hS1_00]; field_simp [hg2_pos.ne', (by linarith : d ≠ 0)]
      rw [hmul]; field_simp [hg2_pos.ne', hg2Hat_pos.ne', (by linarith : d ≠ 0)]
    have h_diff : erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0 =
        Real.log (X / (erratum4TModel.g2Hat n ω / erratum4TModel.g2 n)) / Real.log d := by
      rw [MatrixFactorModelSeq.estAlpha1_def, matrixEstStrength1_def, matrixEstDiagEntry1_def,
        ← MatrixFactorModelSeq.g2Hat_def, hα0, hd_eq,
        show erratum4TModel.projS1 n ω 0 0 / erratum4TModel.g2Hat n ω =
          (erratum4TModel.projS1 n ω 0 0 / (erratum4TModel.g2Hat n ω * d)) * d by
            field_simp [hg2Hat_pos.ne', (by linarith : d ≠ 0)],
        hratio, Real.log_mul (div_pos (by linarith) (div_pos hg2Hat_pos hg2_pos)).ne'
          (by linarith : d ≠ 0),
        add_div, div_self hlogd_pos.ne', add_sub_cancel_right]
    have hmul_eq :
        2 * Real.log d * (erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0) =
          2 * Real.log (X / (erratum4TModel.g2Hat n ω / erratum4TModel.g2 n)) := by
      rw [h_diff]; field_simp [hlogd_pos.ne']
    rw [hmul_eq, show (2 : ℝ) * Real.log (X / (erratum4TModel.g2Hat n ω / erratum4TModel.g2 n)) =
        Real.log ((X / (erratum4TModel.g2Hat n ω / erratum4TModel.g2 n)) ^ 2) by
      rw [Real.log_pow]; norm_num, div_pow, hg2Hat_sq]
  have hu_pos : 0 < X ^ 2 / Y := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hu_le81 : X ^ 2 / Y ≤ 81 := by
    rw [div_le_iff₀ (by linarith)]
    have hX2 : X ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hX_hi 2
    calc X ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := hX2
      _ = 81 * (1 / 16 : ℝ) := by norm_num
      _ ≤ 81 * Y := by linarith
  have hlog_bnd : |X ^ 2 / Y - 1| ≤
      162 * Real.log d * |erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0| := by
    have h1 := abs_sub_one_le_81_mul_abs_log hu_pos hu_le81
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    have hd_abs : |Real.log d| = Real.log d := abs_of_pos hlogd_pos
    rw [← hlog_eq, abs_mul, abs_mul, h2, hd_abs] at h1
    linarith
  let R : ℝ := w0 * w1 * (2 * W00 * W01 - W01 - W10) + w1 ^ 2 * (W01 ^ 2 - W11)
  have hX2_sub_Y : X ^ 2 - Y = w0 ^ 2 * W00 * (W00 - 1) + R := by
    dsimp [X, Y, R]; ring
  have hR_le : |R| ≤ 17 * m⁻¹ := by
    have hW001_nn : 0 ≤ W00 * W01 := mul_nonneg (by linarith) (by linarith)
    have hW001_hi : W00 * W01 ≤ (9 / 4) * (9 / 4) :=
      mul_le_mul hW00.2 hW01.2 (by linarith) (by norm_num)
    have hW01_sq : W01 ^ 2 ≤ (9 / 4) ^ 2 := pow_le_pow_left₀ (by linarith) hW01.2 2
    have hb1 : |2 * W00 * W01 - W01 - W10| ≤ 15 := by
      rw [abs_le]; constructor <;> linarith [hW00.1, hW00.2, hW01.1, hW01.2, hW10.1, hW10.2]
    have hb2 : |W01 ^ 2 - W11| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg W01, hW01_sq, hW11.1, hW11.2]
    have hm1 : |w0 * w1| * |2 * W00 * W01 - W01 - W10| ≤ 15 * m⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg hw0_nn hw1_nn)]
      calc w0 * w1 * |2 * W00 * W01 - W01 - W10|
          ≤ 1 * m⁻¹ * 15 := mul_le_mul (mul_le_mul hw0_le1 hw1_le_inv hw1_nn zero_le_one) hb1
              (abs_nonneg _) (by positivity)
        _ = 15 * m⁻¹ := by ring
    have hm2 : |w1 ^ 2| * |W01 ^ 2 - W11| ≤ 2 * m⁻¹ := by
      rw [abs_of_nonneg (sq_nonneg w1)]
      have hw12 : w1 ^ 2 ≤ (1 / 4 : ℝ) * m⁻¹ := by
        rw [sq]; exact mul_le_mul hw1_le_fourth hw1_le_inv hw1_nn (by norm_num)
      calc w1 ^ 2 * |W01 ^ 2 - W11|
          ≤ ((1 / 4 : ℝ) * m⁻¹) * 8 := mul_le_mul hw12 hb2 (abs_nonneg _) (by positivity)
        _ = 2 * m⁻¹ := by ring
    calc |R| ≤ |w0 * w1 * (2 * W00 * W01 - W01 - W10)| + |w1 ^ 2 * (W01 ^ 2 - W11)| :=
          abs_add_le _ _
      _ = |w0 * w1| * |2 * W00 * W01 - W01 - W10| + |w1 ^ 2| * |W01 ^ 2 - W11| := by
          rw [abs_mul (w0 * w1), abs_mul (w1 ^ 2)]
      _ ≤ 15 * m⁻¹ + 2 * m⁻¹ := add_le_add hm1 hm2
      _ = 17 * m⁻¹ := by ring
  have hmain_coeff : (1 / 25 : ℝ) ≤ w0 ^ 2 * W00 := by
    have hw02 : (16 / 25 : ℝ) ≤ w0 ^ 2 := by
      calc (16 / 25 : ℝ) = (4 / 5 : ℝ) ^ 2 := by norm_num
        _ ≤ w0 ^ 2 := pow_le_pow_left₀ (by norm_num) hw0_ge 2
    calc (1 / 25 : ℝ) = (16 / 25 : ℝ) * (1 / 16 : ℝ) := by norm_num
      _ ≤ w0 ^ 2 * W00 := mul_le_mul hw02 hW00.1 (by norm_num) (sq_nonneg _)
  have hdiff_lower : (1 / 25 : ℝ) * |W00 - 1| - 17 * m⁻¹ ≤ |X ^ 2 - Y| := by
    have hrev := abs_sub_abs_le_abs_add (w0 ^ 2 * W00 * (W00 - 1)) R
    rw [← hX2_sub_Y, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg w0) (by linarith))] at hrev
    have h1 : (1 / 25 : ℝ) * |W00 - 1| ≤ w0 ^ 2 * W00 * |W00 - 1| :=
      mul_le_mul_of_nonneg_right hmain_coeff (abs_nonneg _)
    linarith
  have hratio_lower : (4 / 225 : ℝ) * |W00 - 1| - (68 / 9 : ℝ) * m⁻¹ ≤ |X ^ 2 / Y - 1| := by
    have heq : |X ^ 2 / Y - 1| = |X ^ 2 - Y| / Y := by
      rw [show X ^ 2 / Y - 1 = (X ^ 2 - Y) / Y by field_simp [(by linarith : Y ≠ 0)],
        abs_div, show |Y| = Y from abs_of_pos (by linarith)]
    rw [heq, le_div_iff₀ (by linarith)]
    calc ((4 / 225 : ℝ) * |W00 - 1| - (68 / 9 : ℝ) * m⁻¹) * Y
        = ((1 / 25 : ℝ) * |W00 - 1| - 17 * m⁻¹) * ((4 / 9 : ℝ) * Y) := by ring
      _ ≤ |X ^ 2 - Y| * 1 := by
          rcases le_total ((1 / 25 : ℝ) * |W00 - 1| - 17 * m⁻¹) 0 with hle | hge
          · exact (mul_nonpos_of_nonpos_of_nonneg hle (by linarith)).trans (by positivity)
          · exact mul_le_mul hdiff_lower (by linarith) (by positivity) (abs_nonneg _)
      _ = |X ^ 2 - Y| := mul_one _
  exact hratio_lower.trans (hlog_bnd.trans_eq (by simp only [hd_eq]))

/-! ### Section 4: Refutations of Eq. (3.10) Without $T_n^{-1/2}$ -/

/-- **Erratum 4 Part B (Theorem 3 Part 2 / `eqn:improved_rate_matrix` counterexample, single-rate
form)**: `erratum4TModel` satisfies `(M1)`--`(M5)`, `(IC)`, `HasMatrixFactorSqRate`, strict
$\alpha_{k,r_k} > \alpha_{k,1}/2$, $C_{k,j} = 1$, and $c_{k,j} = o(1)$, yet refutes eq. (3.10)
(`main.tex` lines 624--631) without the omitted $T_n^{-1/2}$ term. -/
theorem thm_matrix_improved_rate_without_T_sqrt_counterexample :
    ¬ IsBigOInProb (rademacherMeasure 4)
      (fun n ω ↦ |erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0|)
      (fun n ↦ (matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
        erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n +
        (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
          erratum4TModel.α1 0)) / Real.log (erratum4TModel.d1 n : ℝ)) := by
  intro hbig
  obtain ⟨M, hM, hMe⟩ := (isBigOInProb_iff _ _ _).mp hbig (1 / 200) (by norm_num)
  have hm_rpow_tend : Filter.Tendsto (fun n ↦ (err4TT n : ℝ) ^ (- (1 / 2 : ℝ)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp err4TT_tendsto
  have h_small_tend : Filter.Tendsto
      (fun n ↦ ((810 * M + 68 / 9) * (err4TT n : ℝ) ^ (- (1 / 2 : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hm_rpow_tend.const_mul (810 * M + 68 / 9)
  have h_small : ∀ᶠ n : ℕ in Filter.atTop,
      (810 * M + 68 / 9) * (err4TT n : ℝ) ^ (- (1 / 2 : ℝ)) < 1 / 150 :=
    h_small_tend.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, hn_meas, hn_small⟩ := (hMe.and h_small).exists
  have hn_pz := err4TW_pz (err4TT n) (err4TT_pos n)
  let m : ℝ := (err4TT n : ℝ)
  have hm_ge4 : 4 ≤ m := by dsimp [m]; exact_mod_cast err4TT_ge_four n
  have hm_pos : 0 < m := by linarith
  have hlogd : 0 < Real.log (erratum4TModel.d1 n : ℝ) :=
    Real.log_pos (by exact_mod_cast erratum4TModel.hd1_gt_one n)
  have hm_inv_eq : m⁻¹ = m ^ (- (1 / 2 : ℝ)) * m ^ (- (1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hm_pos, show (- (1 / 2 : ℝ) + - (1 / 2 : ℝ)) = -1 by norm_num,
      Real.rpow_neg_one]
  have h_rate_num_le : matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
      erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n +
      (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
        erratum4TModel.α1 0) ≤ 5 * m⁻¹ := by
    have h1 := err4TRateC1_le 0 n
    have hi1m : erratum4TModel.i1_min = 1 := by
      change vecWeakIdx (by norm_num : 0 < 2) = 1; rw [vecWeakIdx_def]; rfl
    have hα0 : erratum4TModel.α1 0 = 1 := rfl
    have hα1 : erratum4TModel.α1 1 = 3 / 4 := rfl
    have hd1 : erratum4TModel.d1 n = err4TDim n := rfl
    rw [hi1m, hα0, hα1, hd1, show (3 / 4 - 1 : ℝ) = - (1 / 4 : ℝ) by norm_num,
      err4TDim_rpow_neg_one_fourth]
    linarith
  have h_sub : {ω | (3 / 8 : ℝ) * m ^ (- (1 / 2 : ℝ)) < |err4TW (err4TT n) (0, 0) ω - 1|} ⊆
      {ω | M * |(matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
        erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n +
        (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
          erratum4TModel.α1 0)) / Real.log (erratum4TModel.d1 n : ℝ)| <
        |(|erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0|)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, abs_abs] at hω ⊢
    have hnum_nn : 0 ≤ matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
        erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n +
        (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
          erratum4TModel.α1 0) :=
      add_nonneg (matrixRateC1_nonneg _ _ _ _ _ _ _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [abs_of_nonneg (div_nonneg hnum_nn hlogd.le)]
    have hm12_pos : 0 < m ^ (- (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hm_pos _
    have h_mul_small : (810 * M + 68 / 9) * m⁻¹ < (1 / 150 : ℝ) * m ^ (- (1 / 2 : ℝ)) := by
      rw [hm_inv_eq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hn_small hm12_pos
    have h_low1 : (1 / 150 : ℝ) * m ^ (- (1 / 2 : ℝ)) <
        (4 / 225 : ℝ) * |err4TW (err4TT n) (0, 0) ω - 1| := by
      have h1 : (4 / 225 : ℝ) * ((3 / 8 : ℝ) * m ^ (- (1 / 2 : ℝ))) =
          (1 / 150 : ℝ) * m ^ (- (1 / 2 : ℝ)) := by ring
      linarith [mul_lt_mul_of_pos_left hω (by norm_num : (0 : ℝ) < 4 / 225)]
    have h_low2 : 810 * M * m⁻¹ <
        162 * Real.log (erratum4TModel.d1 n : ℝ) *
          |erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0| := by
      have hpt := erratum4TModel_estAlpha1_lower n ω
      linarith
    have h_rate_mul : 162 * Real.log (erratum4TModel.d1 n : ℝ) *
        (M * ((matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
          erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n +
          (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
            erratum4TModel.α1 0)) / Real.log (erratum4TModel.d1 n : ℝ))) ≤
        810 * M * m⁻¹ := by
      have heq : 162 * Real.log (erratum4TModel.d1 n : ℝ) *
          (M * ((matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
            erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n +
            (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
              erratum4TModel.α1 0)) / Real.log (erratum4TModel.d1 n : ℝ))) =
          162 * M * (matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
            erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n +
            (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
              erratum4TModel.α1 0)) := by
        field_simp [hlogd.ne']
      rw [heq]
      calc 162 * M * _ ≤ 162 * M * (5 * m⁻¹) :=
            mul_le_mul_of_nonneg_left h_rate_num_le (by positivity)
        _ = 810 * M * m⁻¹ := by ring
    exact lt_of_mul_lt_mul_left (h_rate_mul.trans_lt h_low2) (by positivity : 0 ≤
      162 * Real.log (erratum4TModel.d1 n : ℝ))
  have hle := hn_pz.trans ((measureReal_mono h_sub).trans hn_meas)
  norm_num at hle

/-- **Erratum 4 Part B (Theorem 3 Part 2 / `eqn:improved_rate_matrix` counterexample, literal
`∃ U V` form)**: `erratum4TModel` also refutes the additive $O_{\mathbb{P}}(c_{1,0} / \log d_1)
+ o_{\mathbb{P}}(d_1^{\alpha_{1,2} - \alpha_{1,1}} / \log d_1)$ statement of eq. (3.10)
(`main.tex` lines 624--631) without $T_n^{-1/2}$. -/
theorem thm_matrix_improved_rate_without_T_sqrt_part2_counterexample :
    ¬ ∃ U V : ℕ → ((ℤ × Fin 4) → Bool) → ℝ,
      (∀ n ω, erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0 = U n ω + V n ω) ∧
      IsBigOInProb (rademacherMeasure 4) U
        (fun n ↦ matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
          erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max
          erratum4TModel.i2_max 0 n / Real.log (erratum4TModel.d1 n : ℝ)) ∧
      IsLittleOInProb (rademacherMeasure 4) V
        (fun n ↦ (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
          erratum4TModel.α1 0) / Real.log (erratum4TModel.d1 n : ℝ)) := by
  rintro ⟨U, V, h_eq, hU, hV⟩
  let r : ℕ → ℝ := fun n ↦
    (matrixRateC1 erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T erratum4TModel.α1
      erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n +
      (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
        erratum4TModel.α1 0)) / Real.log (erratum4TModel.d1 n : ℝ)
  have hU' : IsBigOInProb (rademacherMeasure 4) U r :=
    hU.mono_rate zero_le_one (Filter.Eventually.of_forall fun n ↦ by
      have hlog : 0 < Real.log (erratum4TModel.d1 n : ℝ) :=
        Real.log_pos (by exact_mod_cast erratum4TModel.hd1_gt_one n)
      have hc_nn := matrixRateC1_nonneg erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
        erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n
      have hd_nn : 0 ≤ (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
          erratum4TModel.α1 0) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [one_mul, abs_of_nonneg (div_nonneg hc_nn hlog.le),
        abs_of_nonneg (div_nonneg (add_nonneg hc_nn hd_nn) hlog.le)]
      exact div_le_div_of_nonneg_right (by linarith) hlog.le)
  have hV' : IsBigOInProb (rademacherMeasure 4) V r :=
    hV.isBigOInProb.mono_rate zero_le_one (Filter.Eventually.of_forall fun n ↦ by
      have hlog : 0 < Real.log (erratum4TModel.d1 n : ℝ) :=
        Real.log_pos (by exact_mod_cast erratum4TModel.hd1_gt_one n)
      have hc_nn := matrixRateC1_nonneg erratum4TModel.d1 erratum4TModel.d2 erratum4TModel.T
        erratum4TModel.α1 erratum4TModel.α2 erratum4TModel.i1_max erratum4TModel.i2_max 0 n
      have hd_nn : 0 ≤ (erratum4TModel.d1 n : ℝ) ^ (erratum4TModel.α1 erratum4TModel.i1_min -
          erratum4TModel.α1 0) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [one_mul, abs_of_nonneg (div_nonneg hd_nn hlog.le),
        abs_of_nonneg (div_nonneg (add_nonneg hc_nn hd_nn) hlog.le)]
      exact div_le_div_of_nonneg_right (by linarith) hlog.le)
  have hsum : IsBigOInProb (rademacherMeasure 4)
      (fun n ω ↦ |erratum4TModel.estAlpha1 n ω 0 - erratum4TModel.α1 0|) r :=
    (hU'.add hV').mono_bound (Filter.Eventually.of_forall fun n ω ↦ by rw [abs_abs, h_eq n ω])
  exact thm_matrix_improved_rate_without_T_sqrt_counterexample hsum

end Papers.arxiv_2405_07294

end
