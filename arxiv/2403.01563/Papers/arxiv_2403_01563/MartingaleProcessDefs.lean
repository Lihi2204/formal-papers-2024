module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.QuasicliqueDefs
public import Papers.arxiv_2403_01563.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2403_01563.ExtensionProperty

/-!
# Sequential Random Process Definitions and Marginals for `arXiv:2403.01563v1`

This module defines the truncated admissible tuple spaces, weights, discrete sequential random
process measure, vertex degree function, and exact prefix marginal and edge-count identities for
Section 8.2 of *The $k$-representation number of the random graph* (`arXiv:2403.01563v1`) under
standard Lean axioms:

- Asymptotic parameter inequalities (`martingale_param_bounds`) and interval ratio lemmas
  (`inPM_ratio_of_inPM`).
- Truncated admissible tuples $\overrightarrow{\mathcal{B}}_\gamma^{(i)}(U; \mathbf{j})$
  (`truncatedAdmissible`), prefix extension predicate (`prefixEq`), prefix projection
  (`prefixProj`), process weights (`seqWeight`), and discrete weighted measure
  (`seqProcessMeasure`).
- Exact prefix marginal formula (`seqProcessMeasure_real_prefixEq`), probability-measure
  verification (`isProbabilityMeasure_seqProcessMeasure`,
  `isProbabilityMeasure_seqProcessMeasure_of_extensionP`), and total-probability partitions
  (`seqProcessMeasure_real_prefixEq_inter_eq_sum_snoc`,
  `seqProcessMeasure_real_eq_sum_truncatedAdmissible`).
- Expected prefix probability (`pSeq`), vertex degree `tupleDeg` with forward-step decomposition
  (`tupleDeg_eq_sum_of_mem_admissibleTuplesFor`), and induced edge-count preservation
  (`inducedEdges_tupleFinset_eq_of_mem_admissibleTuplesFor`).

## Main declarations

- `Papers.«arxiv-2403.01563».truncatedAdmissible`, `Papers.«arxiv-2403.01563».prefixEq`,
  `Papers.«arxiv-2403.01563».prefixProj`, `Papers.«arxiv-2403.01563».seqWeight`,
  `Papers.«arxiv-2403.01563».seqProcessMeasure`,
  `Papers.«arxiv-2403.01563».seqProcessMeasure_real_prefixEq`,
  `Papers.«arxiv-2403.01563».isProbabilityMeasure_seqProcessMeasure_of_extensionP`.
- `Papers.«arxiv-2403.01563».pSeq`, `Papers.«arxiv-2403.01563».tupleDeg`,
  `Papers.«arxiv-2403.01563».tupleDeg_eq_sum_of_mem_admissibleTuplesFor`,
  `Papers.«arxiv-2403.01563».inducedEdges_tupleFinset_eq_of_mem_admissibleTuplesFor`,
  `Papers.«arxiv-2403.01563».seqProcessMeasure_real_prefixEq_pos`,
  `Papers.«arxiv-2403.01563».admissibleQuasicliquesFor`.

## Source correspondence

- `Section8.tex`: Section 8.2, lines 132–154 and 288–351.
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal NNReal

/-! ### 1. Asymptotic Parameter and Interval Algebra Helpers -/

private theorem one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < Real.log n := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log n := Real.log_lt_log (Real.exp_pos 1) hexp

private theorem eventually_log_rpow_le_rpow {k r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * (Real.log n) ^ k ≤ (n : ℝ) ^ r := by
  rcases le_or_gt M 0 with hM | hM
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn3
    have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : M * (Real.log n) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hM (Real.rpow_nonneg hlog_pos.le _)
    exact h1.trans (Real.rpow_nonneg hn_pos.le _)
  · have ho : (fun x : ℝ ↦ (Real.log x) ^ k) =o[atTop] (fun x : ℝ ↦ x ^ r) :=
      isLittleO_log_rpow_rpow_atTop k hr
    have hb := ho.bound (show (0 : ℝ) < 1 / M by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
      Filter.eventually_ge_atTop 3] with n hbn hn3
    have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbn
    have hmul := mul_le_mul_of_nonneg_left hbn hM.le
    have hid : M * (1 / M * (n : ℝ) ^ r) = (n : ℝ) ^ r := by field_simp [hM.ne']
    linarith

private theorem param_core_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ ⦃n t : ℕ⦄ ⦃α : ℝ⦄, n₁ ≤ n →
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      3 ≤ n ∧ 1 < Real.log n ∧ 0 < α ∧ 100 ≤ t ∧ t ≤ n ∧
        (t : ℝ) ≤ constC * (Real.log n) ^ 2 ∧
        12 ≤ constC * Real.log n ∧
        constC * Real.log n - 1 / 4 ≤ α ^ 2 * (t : ℝ) := by
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in atTop, 100 ≤ constC * Real.log n := by
    filter_upwards [htend_log.eventually_ge_atTop (100 / constC)] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn constC_pos.le
    have hid : constC * (100 / constC) = 100 := by field_simp [constC_pos.ne']
    linarith
  have hev_t_n : ∀ᶠ n : ℕ in atTop, constC * (Real.log n) ^ 2 ≤ (n : ℝ) := by
    have h := eventually_log_rpow_le_rpow (k := 2) (r := 1) one_pos constC
    filter_upwards [h] with n hn
    rwa [Real.rpow_two, Real.rpow_one] at hn
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 3).and (hev_log.and hev_t_n))
  refine ⟨n₁, fun n t α hn hα₁ hα₂ ht ↦ ?_⟩
  obtain ⟨hn3, hclog, ht_n⟩ := hn₁ n hn
  have hlog_gt : (1 : ℝ) < Real.log n := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith
  have hinv_pos : 0 < 1 / Real.log n := by positivity
  have hinv_le : 1 / Real.log n ≤ 1 := (div_le_one hlog_pos).mpr hlog_gt.le
  have hα_half : (1 / Real.log n) ^ (1 / 2 : ℝ) ≤ α :=
    le_trans (Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le (by linarith)) hα₁
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hinv_pos _) hα_half
  obtain ⟨_, ht_le⟩ := t_le_constC_log_sq hn3 hε hα₁ ht
  have hα_inv_sq : (4 : ℝ) ≤ α ^ (-2 : ℤ) := by
    have hsq : α ^ 2 ≤ 1 / 4 := by nlinarith
    rw [zpow_neg, zpow_two, ← sq]
    exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) (pow_pos hα_pos 2)).mpr (by norm_num; exact hsq)
  have ht_fl : constC * α ^ (-2 : ℤ) * Real.log n - 1 < (t : ℝ) := by
    rw [ht]; exact Nat.sub_one_lt_floor _
  have ht_ge_399 : (399 : ℝ) ≤ (t : ℝ) := by
    have h1 : 4 * (constC * Real.log n) ≤ constC * α ^ (-2 : ℤ) * Real.log n := by
      calc 4 * (constC * Real.log n) = constC * 4 * Real.log n := by ring
        _ ≤ constC * α ^ (-2 : ℤ) * Real.log n := by gcongr; exact constC_pos.le
    linarith
  have ht100 : 100 ≤ t := by
    have : (100 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have htn : t ≤ n := by exact_mod_cast le_trans ht_le ht_n
  have hα2t : constC * Real.log n - 1 / 4 ≤ α ^ 2 * (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left ht_fl.le (sq_nonneg α)
    have hid : α ^ 2 * (constC * α ^ (-2 : ℤ) * Real.log n - 1) =
        constC * Real.log n * (α ^ 2 * α ^ (-2 : ℤ)) - α ^ 2 := by ring
    have hinv : α ^ 2 * α ^ (-2 : ℤ) = 1 := by
      rw [zpow_neg, zpow_two, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hα_pos.ne')]
    have hsq : α ^ 2 ≤ 1 / 4 := by nlinarith
    rw [hid, hinv, mul_one] at hmul
    linarith
  exact ⟨hn3, hlog_gt, hα_pos, ht100, htn, ht_le, by linarith, hα2t⟩

/-- Standing parameter threshold and asymptotic inequalities for Section 8.2. -/
theorem martingale_param_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ ⦃n t : ℕ⦄ ⦃α : ℝ⦄, n₁ ≤ n →
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      3 ≤ n ∧ 1 < Real.log n ∧ 0 < α ∧ 100 ≤ t ∧ t ≤ n ∧
        (t : ℝ) ≤ constC * (Real.log n) ^ 2 ∧
        12 ≤ constC * Real.log n ∧
        4 * (t : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) ∧
        (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 ∧
        4 * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 7 : ℝ)) ∧
        (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2 ∧
        4 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 7 : ℝ)) ∧
        (n : ℝ) ^ (-(1 / 7 : ℝ)) ≤ (α / 10) / 2 ∧
        constC * Real.log n - 1 / 4 ≤ α ^ 2 * (t : ℝ) ∧
        2 * (t : ℝ) * (n : ℝ) ^ (-(1 / 7 : ℝ)) ≤ 1 / 5 ∧
        Real.log 2 ≤ (5 / 96 : ℝ) * ((α / 10) ^ 2 * (t : ℝ)) ∧
        (t : ℝ) * Real.exp (-((α / 10) ^ 2 / 32) * (t : ℝ)) ≤ (n : ℝ) ^ (-2 * constA) ∧
        (n : ℝ) ^ (-2 * constA) + (n : ℝ) ^ (-(1 / 7 : ℝ)) ≤ (n : ℝ) ^ (-constA) := by
  obtain ⟨n₀, hn₀⟩ := param_core_bounds hε
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log2 : ∀ᶠ n : ℕ in atTop,
      Real.log 2 ≤ (5 / 96 : ℝ) * ((constC * Real.log n - 1 / 4) / 100) := by
    filter_upwards [htend_log.eventually_ge_atTop ((2000 * Real.log 2 + 1) / constC)] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn constC_pos.le
    have hid : constC * ((2000 * Real.log 2 + 1) / constC) = 2000 * Real.log 2 + 1 := by
      field_simp [constC_pos.ne']
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hev_r130 : ∀ᶠ n : ℕ in atTop, 4 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 30 : ℝ) := by
    have h := eventually_log_rpow_le_rpow (k := 2) (r := 1 / 30) (by norm_num) (4 * constC)
    filter_upwards [h] with n hn; rwa [Real.rpow_two] at hn
  have hev_r17 : ∀ᶠ n : ℕ in atTop, 10 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 7 : ℝ) := by
    have h := eventually_log_rpow_le_rpow (k := 2) (r := 1 / 7) (by norm_num) (10 * constC)
    filter_upwards [h] with n hn; rwa [Real.rpow_two] at hn
  have hev_log_half : ∀ᶠ n : ℕ in atTop,
      20 * (Real.log n) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 7 : ℝ) :=
    eventually_log_rpow_le_rpow (k := 1 / 2) (r := 1 / 7) (by norm_num) 20
  have hev_pow142 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ (1 / 42 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hev_pow16 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hev_powA : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ constA :=
    ((tendsto_rpow_atTop constA_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hcA_gap : 0 < 1 / 7 - constA := by
    rw [constA_eq_div, constC_def]
    have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have h1 : 1 / (100 * Real.log 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hev_powA7 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 / 7 - constA) :=
    ((tendsto_rpow_atTop hcA_gap).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hev_tail : ∀ᶠ n : ℕ in atTop,
      constC * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((35 / 320000 : ℝ) * constC) := by
    have h := eventually_log_rpow_le_rpow (k := 2) (r := (35 / 320000 : ℝ) * constC)
      (mul_pos (by norm_num) constC_pos) constC
    filter_upwards [h] with n hn; rwa [Real.rpow_two] at hn
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp
    (hev_log2.and (hev_r130.and (hev_r17.and (hev_log_half.and (hev_pow142.and
      (hev_pow16.and (hev_powA.and (hev_powA7.and hev_tail))))))))
  refine ⟨max n₀ n₂, fun n t α hn hα₁ hα₂ ht ↦ ?_⟩
  obtain ⟨hn3, hlog_gt, hα_pos, ht100, htn, ht_le, hclog12, hα2t⟩ :=
    hn₀ (le_trans (le_max_left n₀ n₂) hn) hα₁ hα₂ ht
  obtain ⟨hlog2_lb, hr130, hr17, hlog_half, hp142, hp16, hpA, hpA7, htail⟩ :=
    hn₂ n (le_trans (le_max_right n₀ n₂) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log n := by linarith
  have hinv_pos : 0 < 1 / Real.log n := by positivity
  have hinv_le : 1 / Real.log n ≤ 1 := (div_le_one hlog_pos).mpr hlog_gt.le
  have hα_half : (1 / Real.log n) ^ (1 / 2 : ℝ) ≤ α :=
    le_trans (Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le (by linarith)) hα₁
  have h4t15 : 4 * (t : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have h1 : 4 * (t : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := le_trans (by linarith) hr130
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (-(1 / 5 : ℝ)))
    have hpow : (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) = (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    linarith
  have h16_le : (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hn_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    linarith
  have h416 : 4 * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
    have h2 := mul_le_mul_of_nonneg_right hp142 (Real.rpow_nonneg hn_pos.le (-(1 / 6 : ℝ)))
    have hpow : (n : ℝ) ^ (1 / 42 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) = (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    linarith
  have h15_le : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) h16_le
  have h415 : 4 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
    have h1516 : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    linarith
  have h17_γ : (n : ℝ) ^ (-(1 / 7 : ℝ)) ≤ (α / 10) / 2 := by
    have hinv_r : (1 / Real.log n) ^ (1 / 2 : ℝ) = ((Real.log n) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [one_div, Real.inv_rpow hlog_pos.le]
    have hlog_inv : ((Real.log n) ^ (1 / 2 : ℝ))⁻¹ ≤ α := hinv_r ▸ hα_half
    have hmul : 1 ≤ α * (Real.log n) ^ (1 / 2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hlog_inv (Real.rpow_nonneg hlog_pos.le (1 / 2 : ℝ))
      rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos hlog_pos _).ne'] at h
    have hαn : (20 : ℝ) ≤ α * (n : ℝ) ^ (1 / 7 : ℝ) := by
      calc (20 : ℝ) ≤ 20 * (α * (Real.log n) ^ (1 / 2 : ℝ)) := by linarith
        _ = α * (20 * (Real.log n) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ α * (n : ℝ) ^ (1 / 7 : ℝ) := mul_le_mul_of_nonneg_left hlog_half hα_pos.le
    rw [Real.rpow_neg hn_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    linarith
  have h2t17 : 2 * (t : ℝ) * (n : ℝ) ^ (-(1 / 7 : ℝ)) ≤ 1 / 5 := by
    have h1 : 10 * (t : ℝ) ≤ (n : ℝ) ^ (1 / 7 : ℝ) := le_trans (by linarith) hr17
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (-(1 / 7 : ℝ)))
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at h2
    linarith
  have hlog2_γ : Real.log 2 ≤ (5 / 96 : ℝ) * ((α / 10) ^ 2 * (t : ℝ)) := by
    have h1 : (constC * Real.log n - 1 / 4) / 100 ≤ (α / 10) ^ 2 * (t : ℝ) := by linarith
    linarith
  have hcor86_tail :
      (t : ℝ) * Real.exp (-((α / 10) ^ 2 / 32) * (t : ℝ)) ≤ (n : ℝ) ^ (-2 * constA) := by
    have ht_fl : constC * α ^ (-2 : ℤ) * Real.log n - 1 < (t : ℝ) := by
      rw [ht]; exact Nat.sub_one_lt_floor _
    have ht_frac : (99 / 100 : ℝ) * (constC * α ^ (-2 : ℤ) * Real.log n) ≤ (t : ℝ) := by
      have ht100r : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
      have hfl_le : (t : ℝ) ≤ constC * α ^ (-2 : ℤ) * Real.log n := by
        rw [ht]; exact Nat.floor_le (mul_nonneg (mul_nonneg constC_pos.le
          (zpow_nonneg hα_pos.le _)) hlog_pos.le)
      linarith
    have hexp_ge : (99 / 320000 : ℝ) * constC * Real.log n ≤ ((α / 10) ^ 2 / 32) * (t : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ht_frac (show (0 : ℝ) ≤ (α / 10) ^ 2 / 32 by positivity)
      have hid : (α / 10) ^ 2 / 32 * ((99 / 100 : ℝ) * (constC * α ^ (-2 : ℤ) * Real.log n)) =
          (99 / 320000 : ℝ) * constC * Real.log n * (α ^ 2 * α ^ (-2 : ℤ)) := by ring
      have hinv : α ^ 2 * α ^ (-2 : ℤ) = 1 := by
        rw [zpow_neg, zpow_two, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hα_pos.ne')]
      rw [hid, hinv, mul_one] at h1
      exact h1
    have hexp_le : Real.exp (-((α / 10) ^ 2 / 32) * (t : ℝ)) ≤
        (n : ℝ) ^ (-(99 / 320000 : ℝ) * constC) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsplit : (n : ℝ) ^ (-2 * constA) =
        (n : ℝ) ^ ((35 / 320000 : ℝ) * constC) * (n : ℝ) ^ (-(99 / 320000 : ℝ) * constC) := by
      rw [← Real.rpow_add hn_pos]; congr 1; rw [constA_eq_div]; ring
    calc (t : ℝ) * Real.exp (-((α / 10) ^ 2 / 32) * (t : ℝ))
        ≤ (constC * (Real.log n) ^ 2) * (n : ℝ) ^ (-(99 / 320000 : ℝ) * constC) :=
          mul_le_mul ht_le hexp_le (Real.exp_pos _).le (mul_nonneg constC_pos.le (sq_nonneg _))
      _ ≤ (n : ℝ) ^ ((35 / 320000 : ℝ) * constC) * (n : ℝ) ^ (-(99 / 320000 : ℝ) * constC) :=
          mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-2 * constA) := hsplit.symm
  have hA_sum : (n : ℝ) ^ (-2 * constA) + (n : ℝ) ^ (-(1 / 7 : ℝ)) ≤ (n : ℝ) ^ (-constA) := by
    have hsp1 : (n : ℝ) ^ (-constA) = (n : ℝ) ^ constA * (n : ℝ) ^ (-2 * constA) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hm1 := mul_le_mul_of_nonneg_right hpA (Real.rpow_nonneg hn_pos.le (-2 * constA))
    have h1 : (n : ℝ) ^ (-2 * constA) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-constA) := by
      rw [← hsp1] at hm1; linarith
    have hsp2 : (n : ℝ) ^ (-constA) =
        (n : ℝ) ^ (1 / 7 - constA) * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hm2 := mul_le_mul_of_nonneg_right hpA7 (Real.rpow_nonneg hn_pos.le (-(1 / 7 : ℝ)))
    have h2 : (n : ℝ) ^ (-(1 / 7 : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-constA) := by
      rw [← hsp2] at hm2; linarith
    linarith
  exact ⟨hn3, hlog_gt, hα_pos, ht100, htn, ht_le, hclog12, h4t15, h16_le, h416, h15_le, h415,
    h17_γ, hα2t, h2t17, hlog2_γ, hcor86_tail, hA_sum⟩

theorem one_sub_mul_le_pow_one_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * δ ≤ (1 - δ) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_mul_le_pow_one_sub hδ0 hδ1 m
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ1)
    have hsq : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
    rw [pow_succ]; push_cast; linarith

theorem pow_one_add_le_one_add_two_mul {δ : ℝ} {m : ℕ} (hδ : 0 ≤ δ)
    (hmδ : (m : ℝ) * δ ≤ 1 / 2) : (1 + δ) ^ m ≤ 1 + 2 * (m : ℝ) * δ := by
  have h1 : (1 + δ) ^ m ≤ Real.exp ((m : ℝ) * δ) := by
    calc (1 + δ) ^ m ≤ (Real.exp δ) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
      _ = Real.exp ((m : ℝ) * δ) := by rw [← Real.exp_nat_mul]
  set y : ℝ := (m : ℝ) * δ
  have hy0 : 0 ≤ y := mul_nonneg (Nat.cast_nonneg m) hδ
  have hexp_neg : 1 - y ≤ (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-y)]
  have hpos_1my : 0 < 1 - y := by linarith
  have hexp_inv : Real.exp y ≤ (1 - y)⁻¹ :=
    (le_inv_comm₀ hpos_1my (Real.exp_pos y)).mp hexp_neg
  have hinv_le : (1 - y)⁻¹ ≤ 1 + 2 * y := by
    rw [← one_div, div_le_iff₀ hpos_1my]
    nlinarith
  linarith

theorem one_sub_le_one_add_inv {δ : ℝ} (hδ : 0 ≤ δ) : 1 - δ ≤ (1 + δ)⁻¹ := by
  have hpos : 0 < 1 + δ := by linarith
  rw [← one_div, le_div_iff₀ hpos]
  nlinarith [sq_nonneg δ]

theorem one_sub_inv_le_one_add_two {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
  have hpos : 0 < 1 - δ := by linarith
  rw [← one_div, div_le_iff₀ hpos]
  nlinarith

theorem inPM_ratio_of_inPM {a b μ ω δ δ' : ℝ} (hμ : 0 < μ) (hω : 0 ≤ ω)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hδ' : 4 * δ ≤ δ')
    (ha : InPM a μ (δ * μ)) (hb : InPM b ω (δ * ω)) :
    0 < a ∧ InPM (b / a) (ω / μ) (δ' * (ω / μ)) := by
  rw [inPM_iff] at ha hb ⊢
  have ha_pos : 0 < a := by nlinarith
  have hb_nn : 0 ≤ b := by nlinarith
  have hlo : (1 - δ') * (ω / μ) ≤ b / a := by
    have h1 : (1 - δ) * ω ≤ b := by linarith
    have h2 : a ≤ (1 + δ) * μ := by linarith
    have h1p : 0 < 1 + δ := by linarith
    have hdiv : (1 - δ) / (1 + δ) * (ω / μ) ≤ b / a := by
      calc (1 - δ) / (1 + δ) * (ω / μ) = ((1 - δ) * ω) / ((1 + δ) * μ) := by
            field_simp [h1p.ne', hμ.ne']
        _ ≤ b / ((1 + δ) * μ) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ b / a := div_le_div_of_nonneg_left hb_nn ha_pos h2
    have hcoef : 1 - δ' ≤ (1 - δ) / (1 + δ) := by
      rw [le_div_iff₀ h1p]
      nlinarith [sq_nonneg δ]
    exact le_trans (mul_le_mul_of_nonneg_right hcoef (by positivity)) hdiv
  have hhi : b / a ≤ (1 + δ') * (ω / μ) := by
    have h1 : b ≤ (1 + δ) * ω := by linarith
    have h2 : (1 - δ) * μ ≤ a := by linarith
    have h1m : 0 < 1 - δ := by linarith
    have hdiv : b / a ≤ (1 + δ) / (1 - δ) * (ω / μ) := by
      calc b / a ≤ ((1 + δ) * ω) / a := div_le_div_of_nonneg_right h1 ha_pos.le
        _ ≤ ((1 + δ) * ω) / ((1 - δ) * μ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2
        _ = (1 + δ) / (1 - δ) * (ω / μ) := by field_simp [h1m.ne', hμ.ne']
    have hcoef : (1 + δ) / (1 - δ) ≤ 1 + δ' := by
      rw [div_le_iff₀ h1m]
      nlinarith [sq_nonneg δ]
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hcoef (by positivity))
  exact ⟨ha_pos, by linarith, by linarith⟩

/-! ### 2. Truncated Admissible Tuples and the Sequential Random Process -/

/-- Truncated $\gamma$-admissible tuples $\overrightarrow{\mathcal{B}}_\gamma^{(i)}(U; \mathbf{j})$
of length `i` (`Section8.tex:134`). -/
noncomputable def truncatedAdmissible {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (i : ℕ) : Finset (Fin i → V) := by
  classical
  exact Finset.univ.filter fun x ↦
    (∀ k : Fin l, ∀ h : k.1 < i, x ⟨k.1, h⟩ = u k) ∧
      ∀ s : Fin i, l ≤ s.1 → ∃ hs : s.1 < t,
        x s ∈ extNeighbors G (tuplePrefix x s.1) (j ⟨s.1, hs⟩)

lemma truncatedAdmissible_def {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (i : ℕ) :
    truncatedAdmissible G u j i = by
      classical
      exact Finset.univ.filter fun x ↦
        (∀ k : Fin l, ∀ h : k.1 < i, x ⟨k.1, h⟩ = u k) ∧
          ∀ s : Fin i, l ≤ s.1 → ∃ hs : s.1 < t,
            x s ∈ extNeighbors G (tuplePrefix x s.1) (j ⟨s.1, hs⟩) := by
  rfl

@[simp, grind =]
theorem mem_truncatedAdmissible_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {l t : ℕ}
    {u : Fin l → V} {j : Fin t → ℕ} {i : ℕ} {x : Fin i → V} :
    x ∈ truncatedAdmissible G u j i ↔
      (∀ k : Fin l, ∀ h : k.1 < i, x ⟨k.1, h⟩ = u k) ∧
        ∀ s : Fin i, l ≤ s.1 → ∃ hs : s.1 < t,
          x s ∈ extNeighbors G (tuplePrefix x s.1) (j ⟨s.1, hs⟩) := by
  classical
  rw [truncatedAdmissible_def]
  simp

theorem mem_truncatedAdmissible_iff_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} {l t i : ℕ}
    (hi : i ≤ t) {u : Fin l → V} {j : Fin t → ℕ} {x : Fin i → V} :
    x ∈ truncatedAdmissible G u j i ↔
      (∀ k : Fin l, ∀ h : k.1 < i, x ⟨k.1, h⟩ = u k) ∧
        ∀ s : Fin i, l ≤ s.1 →
          x s ∈ extNeighbors G (tuplePrefix x s.1) (j ⟨s.1, s.2.trans_le hi⟩) := by
  rw [mem_truncatedAdmissible_iff]
  constructor
  · rintro ⟨hinit, hext⟩
    exact ⟨hinit, fun s hs ↦ (hext s hs).2⟩
  · rintro ⟨hinit, hext⟩
    exact ⟨hinit, fun s hs ↦ ⟨s.2.trans_le hi, hext s hs⟩⟩

@[simp]
theorem truncatedAdmissible_t_eq {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) :
    truncatedAdmissible G u j t = admissibleTuplesFor G u j := by
  ext x
  rw [mem_truncatedAdmissible_iff_of_le le_rfl, mem_admissibleTuplesFor_iff]

theorem injective_of_mem_truncatedAdmissible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {l t i : ℕ} {u : Fin l → V} (hu : Function.Injective u) {j : Fin t → ℕ} {x : Fin i → V}
    (hx : x ∈ truncatedAdmissible G u j i) : Function.Injective x := by
  rw [mem_truncatedAdmissible_iff] at hx
  have step : ∀ ⦃a b : Fin i⦄, a.1 < b.1 → x a = x b → False := by
    intro a b hlt hab
    by_cases hb : b.1 < l
    · have ha : a.1 < l := lt_trans hlt hb
      have heq' : u ⟨a.1, ha⟩ = u ⟨b.1, hb⟩ := by
        rw [← hx.1 ⟨a.1, ha⟩ a.2, ← hx.1 ⟨b.1, hb⟩ b.2, hab]
      have hval : a.1 = b.1 := congrArg (Fin.val : Fin l → ℕ) (hu heq')
      omega
    · obtain ⟨_, hmem⟩ := hx.2 b (not_lt.mp hb)
      have hnot := (mem_extNeighbors_iff.mp hmem).1
      apply hnot
      rw [← hab]
      exact mem_tuplePrefix_iff.mpr ⟨a, hlt, rfl⟩
  intro a b hab
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact (step hlt hab).elim
  · exact Fin.ext heq
  · exact (step hgt hab.symm).elim

theorem card_tupleFinset_of_mem_truncatedAdmissible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {l t i : ℕ} {u : Fin l → V} (hu : Function.Injective u) {j : Fin t → ℕ} {x : Fin i → V}
    (hx : x ∈ truncatedAdmissible G u j i) : (tupleFinset x).card = i := by
  classical
  have himg : tupleFinset x = Finset.univ.image x := by
    ext v; simp [mem_tupleFinset_iff]
  rw [himg, Finset.card_image_of_injective _ (injective_of_mem_truncatedAdmissible hu hx),
    Finset.card_fin]

/-- Prefix matching relation: `x : Fin t → V` extends `y : Fin i → V`. -/
def prefixEq {V : Type*} {t i : ℕ} (x : Fin t → V) (y : Fin i → V) : Prop :=
  ∀ k : Fin i, ∃ hk : k.1 < t, x ⟨k.1, hk⟩ = y k

lemma prefixEq_def {V : Type*} {t i : ℕ} (x : Fin t → V) (y : Fin i → V) :
    prefixEq x y = ∀ k : Fin i, ∃ hk : k.1 < t, x ⟨k.1, hk⟩ = y k := by rfl

@[simp, grind =]
theorem prefixEq_iff {V : Type*} {t i : ℕ} {x : Fin t → V} {y : Fin i → V} :
    prefixEq x y ↔ ∀ k : Fin i, ∃ hk : k.1 < t, x ⟨k.1, hk⟩ = y k := by exact Iff.rfl

theorem prefixEq_iff_of_le {V : Type*} {t i : ℕ} (hi : i ≤ t) {x : Fin t → V} {y : Fin i → V} :
    prefixEq x y ↔ ∀ k : Fin i, x ⟨k.1, k.2.trans_le hi⟩ = y k := by
  rw [prefixEq_iff]
  exact forall_congr' fun k ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨k.2.trans_le hi, h⟩⟩

theorem prefixEq_self_iff {V : Type*} {t : ℕ} {x y : Fin t → V} :
    prefixEq x y ↔ x = y := by
  rw [prefixEq_iff_of_le le_rfl]
  exact ⟨fun h ↦ funext fun k ↦ h k, fun h k ↦ h ▸ rfl⟩

/-- Restriction of a tuple `x : Fin t → V` to its first `r ≤ t` coordinates. -/
def prefixProj {V : Type*} {t : ℕ} (r : ℕ) (hr : r ≤ t) (x : Fin t → V) : Fin r → V :=
  fun k ↦ x ⟨k.1, k.2.trans_le hr⟩

@[simp]
theorem prefixProj_apply {V : Type*} {t : ℕ} {r : ℕ} (hr : r ≤ t) (x : Fin t → V) (k : Fin r) :
    prefixProj r hr x k = x ⟨k.1, k.2.trans_le hr⟩ := by rfl

theorem prefixEq_prefixProj {V : Type*} {t r : ℕ} (hr : r ≤ t) (x : Fin t → V) :
    prefixEq x (prefixProj r hr x) :=
  (prefixEq_iff_of_le hr).mpr fun _ ↦ rfl

theorem prefixEq_iff_prefixProj_eq {V : Type*} {t r : ℕ} (hr : r ≤ t) (x : Fin t → V)
    (y : Fin r → V) : prefixEq x y ↔ prefixProj r hr x = y := by
  rw [prefixEq_iff_of_le hr, funext_iff]
  rfl

theorem tuplePrefix_prefixProj {V : Type*} {t r s : ℕ} (hr : r ≤ t) (hs : s ≤ r)
    (x : Fin t → V) : tuplePrefix (prefixProj r hr x) s = tuplePrefix x s := by
  ext v
  simp only [mem_tuplePrefix_iff, prefixProj_apply]
  constructor
  · rintro ⟨k, hks, rfl⟩
    exact ⟨⟨k.1, k.2.trans_le hr⟩, hks, rfl⟩
  · rintro ⟨k, hks, rfl⟩
    exact ⟨⟨k.1, lt_of_lt_of_le hks hs⟩, hks, rfl⟩

theorem prefixProj_mem_truncatedAdmissible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {l t r : ℕ} (hr : r ≤ t) {u : Fin l → V} {j : Fin t → ℕ} {x : Fin t → V}
    (hx : x ∈ admissibleTuplesFor G u j) :
    prefixProj r hr x ∈ truncatedAdmissible G u j r := by
  rw [mem_admissibleTuplesFor_iff] at hx
  rw [mem_truncatedAdmissible_iff_of_le hr]
  refine ⟨fun k hk ↦ hx.1 k (hk.trans_le hr), fun s hs ↦ ?_⟩
  rw [tuplePrefix_prefixProj hr s.2.le x]
  exact hx.2 ⟨s.1, s.2.trans_le hr⟩ hs

/-- Probability weight of `x` under the sequential random process (`Section8.tex:143`). -/
noncomputable def seqWeight {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (x : Fin t → V) : ℝ := by
  classical
  exact if x ∈ admissibleTuplesFor G u j then
    ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1),
      ((extNeighbors G (tuplePrefix x s.1) (j s)).card : ℝ)⁻¹
  else 0

lemma seqWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (x : Fin t → V) :
    seqWeight G u j x = by
      classical
      exact if x ∈ admissibleTuplesFor G u j then
        ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1),
          ((extNeighbors G (tuplePrefix x s.1) (j s)).card : ℝ)⁻¹
      else 0 := by rfl

theorem seqWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (x : Fin t → V) : 0 ≤ seqWeight G u j x := by
  classical
  rw [seqWeight_def]
  split_ifs
  · exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

theorem seqWeight_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {l t : ℕ}
    {u : Fin l → V} {j : Fin t → ℕ} {x : Fin t → V} (hx : x ∈ admissibleTuplesFor G u j) :
    seqWeight G u j x =
      ∏ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1),
        ((extNeighbors G (tuplePrefix x s.1) (j s)).card : ℝ)⁻¹ := by
  classical
  rw [seqWeight_def, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]

theorem seqWeight_of_notMem {V : Type*} [Fintype V] {G : SimpleGraph V} {l t : ℕ}
    {u : Fin l → V} {j : Fin t → ℕ} {x : Fin t → V} (hx : x ∉ admissibleTuplesFor G u j) :
    seqWeight G u j x = 0 := by
  classical
  rw [seqWeight_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]

/-- Discrete sequential random process measure on `(Fin t → V, ⊤)` (`Section8.tex:137-147`). -/
noncomputable def seqProcessMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) : @Measure (Fin t → V) ⊤ := by
  let _ : MeasurableSpace (Fin t → V) := ⊤
  exact ∑ x ∈ admissibleTuplesFor G u j,
    ENNReal.ofReal (seqWeight G u j x) • Measure.dirac x

lemma seqProcessMeasure_def {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) :
    seqProcessMeasure G u j =
      let _ : MeasurableSpace (Fin t → V) := ⊤
      ∑ x ∈ admissibleTuplesFor G u j,
        ENNReal.ofReal (seqWeight G u j x) • Measure.dirac x := by rfl

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] (S : Finset α)
    (w : α → ENNReal) (A : Set α) :
    (∑ x ∈ S, w x • Measure.dirac x) A = ∑ x ∈ S, w x * Measure.dirac x A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, ih, Finset.sum_insert ha]

theorem seqProcessMeasure_real_apply {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (A : Set (Fin t → V)) :
    (seqProcessMeasure G u j).real A =
      ∑ x ∈ admissibleTuplesFor G u j, A.indicator (seqWeight G u j) x := by
  classical
  let _ : MeasurableSpace (Fin t → V) := ⊤
  rw [Measure.real, seqProcessMeasure_def, finset_sum_measure_apply]
  have hne : ∀ x ∈ admissibleTuplesFor G u j,
      ENNReal.ofReal (seqWeight G u j x) * Measure.dirac x A ≠ ⊤ := fun x _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (seqWeight_nonneg G u j x),
    Measure.dirac_apply' x trivial]
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]

@[simp]
theorem seqProcessMeasure_real_singleton {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (x : Fin t → V) :
    (seqProcessMeasure G u j).real {x} = seqWeight G u j x := by
  classical
  rw [seqProcessMeasure_real_apply]
  by_cases hx : x ∈ admissibleTuplesFor G u j
  · simp [Set.indicator_apply, hx]
  · simp [Set.indicator_apply, hx, seqWeight_of_notMem hx]

theorem isFiniteMeasure_seqProcessMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) : IsFiniteMeasure (seqProcessMeasure G u j) := by
  let _ : MeasurableSpace (Fin t → V) := ⊤
  refine ⟨?_⟩
  rw [seqProcessMeasure_def, finset_sum_measure_apply]
  refine ENNReal.sum_lt_top.mpr fun x _ ↦ ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (Measure.dirac x) Set.univ)

theorem integral_seqProcessMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (f : (Fin t → V) → ℝ) :
    ∫ x, f x ∂seqProcessMeasure G u j =
      ∑ x ∈ admissibleTuplesFor G u j, seqWeight G u j x * f x := by
  classical
  let _ : MeasurableSpace (Fin t → V) := ⊤
  let _ : IsFiniteMeasure (seqProcessMeasure G u j) := isFiniteMeasure_seqProcessMeasure G u j
  rw [MeasureTheory.integral_fintype (μ := seqProcessMeasure G u j) Integrable.of_finite]
  simp_rw [seqProcessMeasure_real_singleton, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (admissibleTuplesFor G u j))]
  intro x _ hx
  simp [seqWeight_of_notMem hx]

theorem ae_of_forall_mem_admissibleTuplesFor {V : Type*} [Fintype V] (G : SimpleGraph V)
    {l t : ℕ} (u : Fin l → V) (j : Fin t → ℕ) {p : (Fin t → V) → Prop}
    (hp : ∀ x ∈ admissibleTuplesFor G u j, p x) :
    ∀ᵐ x ∂seqProcessMeasure G u j, p x := by
  let _ : MeasurableSpace (Fin t → V) := ⊤
  let _ : IsFiniteMeasure (seqProcessMeasure G u j) := isFiniteMeasure_seqProcessMeasure G u j
  rw [ae_iff]
  have hreal : (seqProcessMeasure G u j).real {x | ¬ p x} = 0 := by
    rw [seqProcessMeasure_real_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ {x | ¬ p x} := fun h ↦ h (hp x hx)
    exact Set.indicator_of_notMem hnot _
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal

private lemma fin_snoc_lt {V : Type*} {i : ℕ} (y : Fin i → V) (v : V) (k : Fin (i + 1))
    (hk : k.1 < i) : (Fin.snoc (α := fun _ ↦ V) y v) k = y ⟨k.1, hk⟩ := by
  have hk_eq : k = (⟨k.1, hk⟩ : Fin i).castSucc := Fin.ext rfl
  rw (occs := [1]) [hk_eq]
  exact Fin.snoc_castSucc (α := fun _ ↦ V) v y ⟨k.1, hk⟩

private lemma fin_snoc_mk_lt {V : Type*} {i : ℕ} (y : Fin i → V) (v : V) (k : Fin i) :
    (Fin.snoc (α := fun _ ↦ V) y v) ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = y k :=
  Fin.snoc_castSucc (α := fun _ ↦ V) v y k

private lemma fin_snoc_last' {V : Type*} {i : ℕ} (y : Fin i → V) (v : V) :
    (Fin.snoc (α := fun _ ↦ V) y v) ⟨i, Nat.lt_succ_self i⟩ = v :=
  Fin.snoc_last (α := fun _ ↦ V) v y

lemma tuplePrefix_snoc_of_le {V : Type*} {i : ℕ} (y : Fin i → V) (v : V) {s : ℕ}
    (hs : s ≤ i) : tuplePrefix (Fin.snoc (α := fun _ ↦ V) y v) s = tuplePrefix y s := by
  ext w
  simp only [mem_tuplePrefix_iff]
  constructor
  · rintro ⟨k, hks, rfl⟩
    have hki : k.1 < i := lt_of_lt_of_le hks hs
    exact ⟨⟨k.1, hki⟩, hks, (fin_snoc_lt y v k hki).symm⟩
  · rintro ⟨k, hks, rfl⟩
    exact ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, hks, fin_snoc_mk_lt y v k⟩

lemma tuplePrefix_snoc_self {V : Type*} {i : ℕ} (y : Fin i → V) (v : V) :
    tuplePrefix (Fin.snoc (α := fun _ ↦ V) y v) i = tupleFinset y := by
  ext w
  simp only [mem_tuplePrefix_iff, mem_tupleFinset_iff]
  constructor
  · rintro ⟨k, hki, rfl⟩
    exact ⟨⟨k.1, hki⟩, (fin_snoc_lt y v k hki).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, k.2, fin_snoc_mk_lt y v k⟩

lemma snoc_mem_truncatedAdmissible_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {l t i : ℕ} (hli : l ≤ i) (hit : i < t) {u : Fin l → V} {j : Fin t → ℕ}
    {y : Fin i → V} {v : V} :
    (Fin.snoc (α := fun _ ↦ V) y v) ∈ truncatedAdmissible G u j (i + 1) ↔
      y ∈ truncatedAdmissible G u j i ∧ v ∈ extNeighbors G (tupleFinset y) (j ⟨i, hit⟩) := by
  rw [mem_truncatedAdmissible_iff_of_le hit.le, mem_truncatedAdmissible_iff_of_le hit]
  constructor
  · rintro ⟨hinit, hext⟩
    refine ⟨⟨fun k hk ↦ ?_, fun s hs ↦ ?_⟩, ?_⟩
    · have hk1 : k.1 < i + 1 := Nat.lt_succ_of_lt hk
      rw [← fin_snoc_mk_lt y v ⟨k.1, hk⟩]
      exact hinit k hk1
    · have he := hext ⟨s.1, Nat.lt_succ_of_lt s.2⟩ hs
      rwa [tuplePrefix_snoc_of_le y v s.2.le, fin_snoc_mk_lt] at he
    · have h0 := hext ⟨i, Nat.lt_succ_self i⟩ hli
      rwa [tuplePrefix_snoc_self, fin_snoc_last'] at h0
  · rintro ⟨⟨hinit, hext⟩, hv⟩
    refine ⟨fun k hk ↦ ?_, fun s hs ↦ ?_⟩
    · have hki : k.1 < i := lt_of_lt_of_le k.2 hli
      rw [fin_snoc_lt y v ⟨k.1, hk⟩ hki]
      exact hinit k hki
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.2) with hsi | hsi
      · rw [tuplePrefix_snoc_of_le y v hsi.le, fin_snoc_lt y v s hsi]
        exact hext ⟨s.1, hsi⟩ hs
      · have hs_eq : s = ⟨i, Nat.lt_succ_self i⟩ := Fin.ext hsi
        subst hs_eq
        rw [tuplePrefix_snoc_self, fin_snoc_last']
        exact hv

theorem seqProcessMeasure_real_setOf {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) (p : (Fin t → V) → Prop) [DecidablePred p] :
    (seqProcessMeasure G u j).real {x | p x} =
      ∑ x ∈ (admissibleTuplesFor G u j).filter p, seqWeight G u j x := by
  rw [seqProcessMeasure_real_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p x <;> simp [hx]

theorem seqProcessMeasure_real_finset_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {l t : ℕ} {u : Fin l → V} {j : Fin t → ℕ} {S : Finset (Fin t → V)}
    (hS : S ⊆ admissibleTuplesFor G u j) :
    (seqProcessMeasure G u j).real (S : Set (Fin t → V)) = ∑ x ∈ S, seqWeight G u j x := by
  classical
  rw [seqProcessMeasure_real_apply, ← Finset.sum_subset hS]
  · refine Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem hx _
  · intro x _ hx
    exact Set.indicator_of_notMem hx _

/-- One-step conditioning partition for `{x | prefixEq x y} ∩ E` across
`v ∈ W_{tupleFinset y}^{j_r}`. -/
theorem seqProcessMeasure_real_prefixEq_inter_eq_sum_snoc {V : Type*} [Fintype V]
    (G : SimpleGraph V) {l t : ℕ} (u : Fin l → V) (j : Fin t → ℕ)
    {r : ℕ} (hlr : l ≤ r) (hrt : r < t) {y : Fin r → V}
    (_hy : y ∈ truncatedAdmissible G u j r) (E : Set (Fin t → V)) :
    (seqProcessMeasure G u j).real ({x | prefixEq x y} ∩ E) =
      ∑ v ∈ extNeighbors G (tupleFinset y) (j ⟨r, hrt⟩),
        (seqProcessMeasure G u j).real
          ({x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} ∩ E) := by
  classical
  let W := extNeighbors G (tupleFinset y) (j ⟨r, hrt⟩)
  let B := (admissibleTuplesFor G u j).filter fun x ↦ prefixEq x y ∧ x ∈ E
  have hreal_B : (seqProcessMeasure G u j).real ({x | prefixEq x y} ∩ E) =
      ∑ x ∈ B, seqWeight G u j x :=
    seqProcessMeasure_real_setOf G u j (fun x ↦ prefixEq x y ∧ x ∈ E)
  have hpart : B = W.biUnion fun v ↦
      (admissibleTuplesFor G u j).filter fun x ↦
        prefixEq x (Fin.snoc (α := fun _ ↦ V) y v) ∧ x ∈ E := by
    ext x
    dsimp only [B, W]
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hxy, hxE⟩
      have hxy' := (prefixEq_iff_of_le hrt.le).mp hxy
      have hxr_mem : x ⟨r, hrt⟩ ∈ extNeighbors G (tupleFinset y) (j ⟨r, hrt⟩) := by
        have hx_ext := (mem_admissibleTuplesFor_iff.mp hx).2 ⟨r, hrt⟩ hlr
        have hpref : tuplePrefix x r = tupleFinset y := by
          ext w
          simp only [mem_tuplePrefix_iff, mem_tupleFinset_iff]
          constructor
          · rintro ⟨k, hkr, rfl⟩
            exact ⟨⟨k.1, hkr⟩, (hxy' ⟨k.1, hkr⟩).symm⟩
          · rintro ⟨k, rfl⟩
            exact ⟨⟨k.1, k.2.trans hrt⟩, k.2, hxy' k⟩
        rwa [hpref] at hx_ext
      refine ⟨x ⟨r, hrt⟩, hxr_mem, hx, (prefixEq_iff_of_le hrt).mpr fun k ↦ ?_, hxE⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hkr | hkr
      · rw [fin_snoc_lt y _ k hkr]
        exact hxy' ⟨k.1, hkr⟩
      · have hk_eq : k = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hkr
        subst hk_eq
        rw [fin_snoc_last']
    · rintro ⟨v, _, hx, hxsnoc, hxE⟩
      have hxsnoc' := (prefixEq_iff_of_le hrt).mp hxsnoc
      refine ⟨hx, (prefixEq_iff_of_le hrt.le).mpr fun k ↦ ?_, hxE⟩
      rw [← fin_snoc_mk_lt y v k]
      exact hxsnoc' ⟨k.1, Nat.lt_succ_of_lt k.2⟩
  have hdisj : (W : Set V).PairwiseDisjoint fun v ↦
      (admissibleTuplesFor G u j).filter fun x ↦
        prefixEq x (Fin.snoc (α := fun _ ↦ V) y v) ∧ x ∈ E := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := ((prefixEq_iff_of_le hrt).mp (Finset.mem_filter.mp hx₁).2.1)
      ⟨r, Nat.lt_succ_self r⟩
    have h2 := ((prefixEq_iff_of_le hrt).mp (Finset.mem_filter.mp hx₂).2.1)
      ⟨r, Nat.lt_succ_self r⟩
    rw [fin_snoc_last'] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [hreal_B, hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact (seqProcessMeasure_real_setOf G u j
    (fun x ↦ prefixEq x (Fin.snoc (α := fun _ ↦ V) y v) ∧ x ∈ E)).symm

/-- Global partition of any event `E` across truncated admissible `r`-prefixes (`r ≤ t`). -/
theorem seqProcessMeasure_real_eq_sum_truncatedAdmissible {V : Type*} [Fintype V]
    (G : SimpleGraph V) {l t : ℕ} (u : Fin l → V) (j : Fin t → ℕ)
    {r : ℕ} (hr : r ≤ t) (E : Set (Fin t → V)) :
    (seqProcessMeasure G u j).real E =
      ∑ y ∈ truncatedAdmissible G u j r,
        (seqProcessMeasure G u j).real ({x | prefixEq x y} ∩ E) := by
  classical
  have hreal_E : (seqProcessMeasure G u j).real E =
      ∑ x ∈ (admissibleTuplesFor G u j).filter (· ∈ E), seqWeight G u j x :=
    seqProcessMeasure_real_setOf G u j (· ∈ E)
  have hpart : (admissibleTuplesFor G u j).filter (· ∈ E) =
      (truncatedAdmissible G u j r).biUnion fun y ↦
        (admissibleTuplesFor G u j).filter fun x ↦ prefixEq x y ∧ x ∈ E := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hxE⟩
      exact ⟨prefixProj r hr x, prefixProj_mem_truncatedAdmissible hr hx, hx,
        prefixEq_prefixProj hr x, hxE⟩
    · rintro ⟨y, _, hx, _, hxE⟩
      exact ⟨hx, hxE⟩
  have hdisj : (truncatedAdmissible G u j r : Set (Fin r → V)).PairwiseDisjoint fun y ↦
      (admissibleTuplesFor G u j).filter fun x ↦ prefixEq x y ∧ x ∈ E := by
    intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (prefixEq_iff_prefixProj_eq hr x y₁).mp (Finset.mem_filter.mp hx₁).2.1
    have h2 := (prefixEq_iff_prefixProj_eq hr x y₂).mp (Finset.mem_filter.mp hx₂).2.1
    exact hne (h1.symm.trans h2)
  rw [hreal_E, hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact (seqProcessMeasure_real_setOf G u j (fun x ↦ prefixEq x y ∧ x ∈ E)).symm

/-- Exact prefix marginal probability formula for `seqProcessMeasure` (`Section8.tex:143, 170`). -/
theorem seqProcessMeasure_real_prefixEq {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) :
    ∀ k : ℕ, ∀ i : ℕ, k = t - i → l ≤ i → ∀ hi : i ≤ t,
      (∀ m : ℕ, i ≤ m → ∀ hm : m < t, ∀ z ∈ truncatedAdmissible G u j m,
        0 < (extNeighbors G (tupleFinset z) (j ⟨m, hm⟩)).card) →
      ∀ y ∈ truncatedAdmissible G u j i,
        (seqProcessMeasure G u j).real {x | prefixEq x y} =
          ∏ s ∈ Finset.univ.filter (fun s : Fin i ↦ l ≤ s.1),
            ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, s.2.trans_le hi⟩)).card : ℝ)⁻¹ := by
  intro k
  induction k with
  | zero =>
    intro i hk hli hi _ y hy
    have hit : i = t := by omega
    subst hit
    rw [truncatedAdmissible_t_eq] at hy
    have hset : {x : Fin i → V | prefixEq x y} = {y} := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, prefixEq_self_iff]
    rw [hset, seqProcessMeasure_real_singleton, seqWeight_of_mem hy]
  | succ k ih =>
    intro i hk hli hi hpos y hy
    classical
    have hit : i < t := by omega
    have hk' : k = t - (i + 1) := by omega
    have hpos' : ∀ m : ℕ, i + 1 ≤ m → ∀ hm : m < t, ∀ z ∈ truncatedAdmissible G u j m,
        0 < (extNeighbors G (tupleFinset z) (j ⟨m, hm⟩)).card :=
      fun m hm1 hm z hz ↦ hpos m (Nat.le_of_succ_le hm1) hm z hz
    let W := extNeighbors G (tupleFinset y) (j ⟨i, hit⟩)
    have hsplit : (seqProcessMeasure G u j).real {x | prefixEq x y} =
        ∑ v ∈ W, (seqProcessMeasure G u j).real
          {x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} := by
      have h := seqProcessMeasure_real_prefixEq_inter_eq_sum_snoc G u j hli hit hy Set.univ
      simpa using h
    rw [hsplit]
    have hterm : ∀ v ∈ W,
        (seqProcessMeasure G u j).real {x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} =
          (∏ s ∈ Finset.univ.filter (fun s : Fin i ↦ l ≤ s.1),
            ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, s.2.trans_le hi⟩)).card : ℝ)⁻¹) *
          ((W.card : ℝ)⁻¹) := by
      intro v hv
      have hsnoc_mem :
          (Fin.snoc (α := fun _ ↦ V) y v) ∈ truncatedAdmissible G u j (i + 1) :=
        (snoc_mem_truncatedAdmissible_iff hli hit).mpr ⟨hy, hv⟩
      rw [ih (i + 1) hk' (Nat.le_succ_of_le hli) hit hpos'
        (Fin.snoc (α := fun _ ↦ V) y v) hsnoc_mem]
      have hfilt : (Finset.univ.filter fun s : Fin (i + 1) ↦ l ≤ s.1) =
          insert ⟨i, Nat.lt_succ_self i⟩
            ((Finset.univ.filter fun s : Fin i ↦ l ≤ s.1).image
              fun s ↦ ⟨s.1, Nat.lt_succ_of_lt s.2⟩) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hs
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.2) with hsi | hsi
          · right; exact ⟨⟨s.1, hsi⟩, hs, rfl⟩
          · left; exact hsi
        · rintro (hsi | ⟨s', hs', heq⟩)
          · rw [hsi]; exact hli
          · rw [← heq]; exact hs'
      have hnot : (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) ∉
          (Finset.univ.filter fun s : Fin i ↦ l ≤ s.1).image
            fun s ↦ ⟨s.1, Nat.lt_succ_of_lt s.2⟩ := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, not_exists, not_and]
        intro s _ hs
        omega
      rw [hfilt, Finset.prod_insert hnot]
      have h_img_prod :
          (∏ x ∈ (Finset.univ.filter fun s : Fin i ↦ l ≤ s.1).image
              (fun s ↦ (⟨s.1, Nat.lt_succ_of_lt s.2⟩ : Fin (i + 1))),
            ((extNeighbors G (tuplePrefix (Fin.snoc (α := fun _ ↦ V) y v) x.1)
              (j ⟨x.1, x.2.trans_le hit⟩)).card : ℝ)⁻¹) =
          ∏ s ∈ Finset.univ.filter fun s : Fin i ↦ l ≤ s.1,
            ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, s.2.trans_le hi⟩)).card : ℝ)⁻¹ := by
        rw [Finset.prod_image (by
          intro a _ b _ hab
          exact Fin.ext (congrArg (Fin.val : Fin (i + 1) → ℕ) hab))]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [tuplePrefix_snoc_of_le y v s.2.le]
      rw [h_img_prod, tuplePrefix_snoc_self, mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hW_pos : 0 < W.card := hpos i le_rfl hit y hy
    have hW_ne : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
    rw [mul_left_comm, mul_inv_cancel₀ hW_ne, mul_one]

theorem isProbabilityMeasure_seqProcessMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    {l t : ℕ} (u : Fin l → V) (j : Fin t → ℕ) (hlt : l ≤ t)
    (hpos : ∀ m : ℕ, l ≤ m → ∀ hm : m < t, ∀ z ∈ truncatedAdmissible G u j m,
      0 < (extNeighbors G (tupleFinset z) (j ⟨m, hm⟩)).card) :
    IsProbabilityMeasure (seqProcessMeasure G u j) := by
  classical
  have _ : IsFiniteMeasure (seqProcessMeasure G u j) := isFiniteMeasure_seqProcessMeasure G u j
  let y₀ : Fin l → V := u
  have hy₀ : y₀ ∈ truncatedAdmissible G u j l := by
    rw [mem_truncatedAdmissible_iff]
    exact ⟨fun k hk ↦ by simp [y₀], fun s hs ↦ (not_le.mpr s.2 hs).elim⟩
  have hmarg := seqProcessMeasure_real_prefixEq G u j (t - l) l rfl le_rfl hlt hpos y₀ hy₀
  have hfilt_empty : (Finset.univ.filter fun s : Fin l ↦ l ≤ s.1) = ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact not_le.mpr s.2
  rw [hfilt_empty, Finset.prod_empty] at hmarg
  have hreal_univ : (seqProcessMeasure G u j).real Set.univ = 1 := by
    have hsub : (seqProcessMeasure G u j).real {x | prefixEq x y₀} ≤
        (seqProcessMeasure G u j).real Set.univ :=
      measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
    have hle : (seqProcessMeasure G u j).real Set.univ ≤
        (seqProcessMeasure G u j).real {x | prefixEq x y₀} := by
      rw [seqProcessMeasure_real_apply, seqProcessMeasure_real_apply]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hpre : prefixEq x y₀ := (prefixEq_iff_of_le hlt).mpr fun k ↦
        (mem_admissibleTuplesFor_iff.mp hx).1 k (k.2.trans_le hlt)
      rw [Set.indicator_of_mem (Set.mem_univ x), Set.indicator_of_mem hpre]
    linarith
  have hmeas_univ : seqProcessMeasure G u j Set.univ = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (seqProcessMeasure G u j) Set.univ),
      ← Measure.real_def, hreal_univ, ENNReal.ofReal_one]
  exact ⟨hmeas_univ⟩

/-! ### 3. Extension Positivity, Expected Prefix Probability, Degrees, and Induced Edges -/

lemma inExtensionRange_of_mem_backwardDegreeSeqs {n t T l eU : ℕ} {α : ℝ}
    {j : Fin t → ℕ} (hj : j ∈ backwardDegreeSeqs n t T l eU α (α / 10))
    {s : ℕ} (hls : l ≤ s) (hst : s < t) :
    InExtensionRange n t α s (j ⟨s, hst⟩) := by
  rw [mem_backwardDegreeSeqs_iff] at hj
  rw [inExtensionRange_iff]
  rcases le_or_gt (s : ℝ) (constC * Real.log n) with hlow | hhi
  · exact Or.inl ⟨hlow, hj.2.1 ⟨s, hst⟩ hls⟩
  · have hpm := hj.2.2.1 ⟨s, hst⟩ hls hhi.le
    rw [inPM_iff] at hpm
    refine Or.inr ⟨hhi.le, hst, ?_, ?_⟩
    · nlinarith
    · nlinarith

lemma muExt_pos_of_lt {n s j : ℕ} (hsn : s < n) (hjs : j ≤ s) : 0 < muExt n s j := by
  rw [muExt_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hns : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - s)
  have hch : (0 : ℝ) < (s.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjs
  positivity

theorem card_extNeighbors_pos_of_mem_truncatedAdmissible {V : Type*} [Fintype V]
    {G : SimpleGraph V} {l t : ℕ} {u : Fin l → V} (hu : Function.Injective u) {α : ℝ}
    (hG : SatisfiesExtensionP G α t) {T eU : ℕ} {j : Fin t → ℕ}
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10))
    (htn : t ≤ Fintype.card V) (hn15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    {m : ℕ} (hlm : l ≤ m) (hmt : m < t) {z : Fin m → V}
    (hz : z ∈ truncatedAdmissible G u j m) :
    0 < (extNeighbors G (tupleFinset z) (j ⟨m, hmt⟩)).card := by
  have hIn := inExtensionRange_of_mem_backwardDegreeSeqs hj hlm hmt
  have hS := card_tupleFinset_of_mem_truncatedAdmissible hu hz
  have hpm := ((satisfiesExtensionP_iff.mp hG) m (j ⟨m, hmt⟩) hIn (tupleFinset z) hS).1
  have hμ := muExt_pos_of_lt (lt_of_lt_of_le hmt htn)
    ((mem_backwardDegreeSeqs_iff.mp hj).2.1 ⟨m, hmt⟩ hlm)
  rw [inPM_iff] at hpm
  have hcard_pos : (0 : ℝ) < ((extNeighbors G (tupleFinset z) (j ⟨m, hmt⟩)).card : ℝ) := by
    nlinarith
  exact_mod_cast hcard_pos

theorem isProbabilityMeasure_seqProcessMeasure_of_extensionP {V : Type*} [Fintype V]
    {G : SimpleGraph V} {l t : ℕ} {u : Fin l → V} (hu : Function.Injective u) {α : ℝ}
    (hG : SatisfiesExtensionP G α t) {T eU : ℕ} {j : Fin t → ℕ}
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10))
    (hlt : l ≤ t) (htn : t ≤ Fintype.card V)
    (hn15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2) :
    IsProbabilityMeasure (seqProcessMeasure G u j) :=
  isProbabilityMeasure_seqProcessMeasure G u j hlt fun _ hlm hmt _ hz ↦
    card_extNeighbors_pos_of_mem_truncatedAdmissible hu hG hj htn hn15 hlm hmt hz

/-- Expected probability $p_i = \prod_{s = l}^{i - 1} (\mu_s^{j_s})^{-1}$ (`Section8.tex:153`). -/
noncomputable def pSeq (n l : ℕ) {t : ℕ} (j : Fin t → ℕ) (i : ℕ) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin (min i t) ↦ l ≤ s.1),
    (muExt n s.1 (j ⟨s.1, lt_of_lt_of_le s.2 (min_le_right i t)⟩))⁻¹

lemma pSeq_def (n l : ℕ) {t : ℕ} (j : Fin t → ℕ) (i : ℕ) :
    pSeq n l j i =
      ∏ s ∈ Finset.univ.filter (fun s : Fin (min i t) ↦ l ≤ s.1),
        (muExt n s.1 (j ⟨s.1, lt_of_lt_of_le s.2 (min_le_right i t)⟩))⁻¹ := by rfl

theorem pSeq_eq_of_le {n l t i : ℕ} (hi : i ≤ t) (j : Fin t → ℕ) :
    pSeq n l j i =
      ∏ s ∈ Finset.univ.filter (fun s : Fin i ↦ l ≤ s.1),
        (muExt n s.1 (j ⟨s.1, s.2.trans_le hi⟩))⁻¹ := by
  rw [pSeq_def]
  refine Finset.prod_bij (fun s _ ↦ ⟨s.1, lt_of_lt_of_le s.2 (min_le_left i t)⟩) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs
  · intro a _ b _ hab
    exact Fin.ext (congrArg (Fin.val : Fin i → ℕ) hab)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.1, lt_min b.2 (b.2.trans_le hi)⟩, by simpa, Fin.ext rfl⟩
  · intro s _
    rfl

theorem pSeq_pos {n l t i T eU : ℕ} {α : ℝ} {j : Fin t → ℕ} (hi : i ≤ t) (htn : t ≤ n)
    (hj : j ∈ backwardDegreeSeqs n t T l eU α (α / 10)) : 0 < pSeq n l j i := by
  rw [pSeq_eq_of_le hi]
  refine Finset.prod_pos fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hst : s.1 < t := s.2.trans_le hi
  exact inv_pos.mpr (muExt_pos_of_lt (lt_of_lt_of_le hst htn)
    ((mem_backwardDegreeSeqs_iff.mp hj).2.1 ⟨s.1, hst⟩ hs))

/-- Degree $d_s(x) = |N_G(x_s) \cap \{x_0, \dots, x_{t-1}\}|$ (`Section8.tex:296`). -/
noncomputable def tupleDeg {V : Type*} (G : SimpleGraph V) {t : ℕ} (s : Fin t)
    (x : Fin t → V) : ℝ :=
  (inducedDeg G (tupleFinset x) (x s) : ℝ)

lemma tupleDeg_def {V : Type*} (G : SimpleGraph V) {t : ℕ} (s : Fin t) (x : Fin t → V) :
    tupleDeg G s x = (inducedDeg G (tupleFinset x) (x s) : ℝ) := by rfl

/-- Decomposition of `tupleDeg G s x` into fixed backward/base degree plus forward indicators
(`Section8.tex:350`). -/
theorem tupleDeg_eq_sum_of_mem_admissibleTuplesFor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l t : ℕ} {u : Fin l → V} (hu : Function.Injective u) (hlt : l ≤ t)
    {j : Fin t → ℕ} {x : Fin t → V} (hx : x ∈ admissibleTuplesFor G u j) (s : Fin t) :
    tupleDeg G s x =
      (if hs : l ≤ s.1 then (j s : ℝ)
       else (inducedDeg G (tupleFinset u) (u ⟨s.1, not_le.mp hs⟩) : ℝ)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ max (s.1 + 1) l ≤ i.1),
          if G.Adj (x s) (x i) then (1 : ℝ) else 0 := by
  classical
  let s₀ : ℕ := max (s.1 + 1) l
  have hx_tr : x ∈ truncatedAdmissible G u j t := (truncatedAdmissible_t_eq G u j).symm ▸ hx
  have hx_inj : Function.Injective x := injective_of_mem_truncatedAdmissible hu hx_tr
  have hpart : tupleFinset x = tuplePrefix x s₀ ∪
      ((Finset.univ.filter fun i : Fin t ↦ s₀ ≤ i.1).image x) := by
    ext v
    simp only [mem_tupleFinset_iff, Finset.mem_union, mem_tuplePrefix_iff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases lt_or_ge i.1 s₀ with hi | hi
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
  have hdisj : Disjoint (tuplePrefix x s₀)
      ((Finset.univ.filter fun i : Fin t ↦ s₀ ≤ i.1).image x) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_tuplePrefix_iff] at hv₁
    rw [Finset.mem_image] at hv₂
    rcases hv₁ with ⟨i₁, hi₁, rfl⟩
    rcases hv₂ with ⟨i₂, hi₂, heq⟩
    rw [Finset.mem_filter] at hi₂
    have heq' := congrArg Fin.val (hx_inj heq)
    omega
  have hdeg_split : inducedDeg G (tupleFinset x) (x s) =
      inducedDeg G (tuplePrefix x s₀) (x s) +
        inducedDeg G ((Finset.univ.filter fun i : Fin t ↦ s₀ ≤ i.1).image x) (x s) := by
    rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter, inducedDeg_eq_card_filter,
      hpart, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hfwd : (inducedDeg G ((Finset.univ.filter fun i : Fin t ↦ s₀ ≤ i.1).image x) (x s) : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ s₀ ≤ i.1),
        if G.Adj (x s) (x i) then (1 : ℝ) else 0 := by
    rw [inducedDeg_eq_card_filter, Finset.filter_image,
      Finset.card_image_of_injOn (hx_inj.injOn)]
    rw [Finset.card_filter]
    push_cast
    rfl
  have hback : (inducedDeg G (tuplePrefix x s₀) (x s) : ℝ) =
      if hs : l ≤ s.1 then (j s : ℝ)
      else (inducedDeg G (tupleFinset u) (u ⟨s.1, not_le.mp hs⟩) : ℝ) := by
    by_cases hs : l ≤ s.1
    · rw [dite_eq_left_iff.mpr (fun h ↦ (h hs).elim)]
      have hs₀_eq : s₀ = s.1 + 1 := max_eq_left (Nat.le_trans hs (Nat.le_succ s.1))
      have hxs_ext := (mem_admissibleTuplesFor_iff.mp hx).2 s hs
      have hxs_deg : inducedDeg G (tuplePrefix x s.1) (x s) = j s :=
        (mem_extNeighbors_iff.mp hxs_ext).2
      have hsame : (tuplePrefix x s₀).filter (G.Adj (x s)) =
          (tuplePrefix x s.1).filter (G.Adj (x s)) := by
        ext w
        simp only [Finset.mem_filter, mem_tuplePrefix_iff, hs₀_eq]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hadj⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk' | hk'
          · exact ⟨⟨k, hk', rfl⟩, hadj⟩
          · have hks : k = s := Fin.ext hk'
            subst hks
            exact (G.loopless.irrefl _ hadj).elim
        · rintro ⟨⟨k, hk, rfl⟩, hadj⟩
          exact ⟨⟨k, Nat.lt_succ_of_lt hk, rfl⟩, hadj⟩
      rw [inducedDeg_eq_card_filter, hsame, ← inducedDeg_eq_card_filter, hxs_deg]
    · split_ifs
      have hs₀_eq : s₀ = l := max_eq_right (Nat.succ_le_of_lt (not_le.mp hs))
      have hxs_u : x s = u ⟨s.1, not_le.mp hs⟩ :=
        (mem_admissibleTuplesFor_iff.mp hx).1 ⟨s.1, not_le.mp hs⟩
          ((not_le.mp hs).trans_le hlt)
      have hpref_u : tuplePrefix x s₀ = tupleFinset u := by
        rw [hs₀_eq]
        ext w
        simp only [mem_tuplePrefix_iff, mem_tupleFinset_iff]
        constructor
        · rintro ⟨k, hkl, rfl⟩
          exact ⟨⟨k.1, hkl⟩, ((mem_admissibleTuplesFor_iff.mp hx).1 ⟨k.1, hkl⟩ k.2).symm⟩
        · rintro ⟨k, rfl⟩
          exact ⟨⟨k.1, k.2.trans_le hlt⟩, k.2,
            (mem_admissibleTuplesFor_iff.mp hx).1 k (k.2.trans_le hlt)⟩
      rw [hpref_u, hxs_u]
  rw [tupleDeg_def, hdeg_split]
  push_cast
  rw [hback, hfwd]

theorem inducedEdges_insert_of_notMem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {v : V} (hv : v ∉ S) :
    inducedEdges G (insert v S) = inducedEdges G S + inducedDeg G S v := by
  classical
  let E := ((insert v S).powersetCard 2).filter
    fun e ↦ ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b
  have hpart : E.card = (E.filter (fun e ↦ v ∉ e)).card + (E.filter (fun e ↦ v ∈ e)).card := by
    have hdisj : Disjoint (E.filter fun e ↦ v ∉ e) (E.filter fun e ↦ v ∈ e) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun : E = E.filter (fun e ↦ v ∉ e) ∪ E.filter (fun e ↦ v ∈ e) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : v ∈ e <;> simp [h]
    conv_lhs => rw [hun, Finset.card_union_of_disjoint hdisj]
  have hleft : E.filter (fun e ↦ v ∉ e) =
      (S.powersetCard 2).filter fun e ↦ ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b := by
    ext e
    simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hsub, hc⟩, hadj⟩, hnot⟩
      refine ⟨⟨fun w hw ↦ ?_, hc⟩, hadj⟩
      rcases Finset.mem_insert.mp (hsub hw) with rfl | hwS
      · exact (hnot hw).elim
      · exact hwS
    · rintro ⟨⟨hsub, hc⟩, hadj⟩
      exact ⟨⟨⟨hsub.trans (Finset.subset_insert v S), hc⟩, hadj⟩, fun hv_e ↦ hv (hsub hv_e)⟩
  have hright : (E.filter (fun e ↦ v ∈ e)).card = (S.filter (G.Adj v)).card := by
    symm
    refine Finset.card_bij (fun w _ ↦ ({v, w} : Finset V)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hvw : v ≠ w := fun h ↦ hv (h ▸ hw.1)
      simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨?_, Finset.card_pair hvw⟩, ?_⟩, by simp⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzv | hzw
        · rw [hzv]; exact Finset.mem_insert_self v S
        · rw [hzw]; exact Finset.mem_insert_of_mem hw.1
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hw.2
        · exact hw.2.symm
        · exact (hab rfl).elim
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_filter] at hw₁ hw₂
      have hw₁_ne : w₁ ≠ v := fun h ↦ hv (h ▸ hw₁.1)
      have hmem : w₁ ∈ ({v, w₂} : Finset V) := heq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hw₁_ne
    · intro e he
      simp only [E, Finset.mem_filter, Finset.mem_powersetCard] at he
      rcases he with ⟨⟨⟨hsub, hc⟩, hadj⟩, hve⟩
      have hc1 : (e.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hve, hc]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc1
      have hw_e : w ∈ e := Finset.mem_of_mem_erase (hw_eq ▸ Finset.mem_singleton_self w)
      have hw_ne : w ≠ v := Finset.ne_of_mem_erase (hw_eq ▸ Finset.mem_singleton_self w)
      have hwS : w ∈ S := (Finset.mem_insert.mp (hsub hw_e)).resolve_left hw_ne
      refine ⟨w, Finset.mem_filter.mpr ⟨hwS, hadj v hve w hw_e hw_ne.symm⟩, ?_⟩
      ext z
      have he_ins : e = insert v (e.erase v) := (Finset.insert_erase hve).symm
      rw [he_ins, hw_eq]
  have h_lhs : inducedEdges G (insert v S) = E.card := by
    rw [inducedEdges_eq_card_filter_powersetCard]
    congr 1; ext e; simp [E]
  have h_rhs : inducedEdges G S = (E.filter (fun e ↦ v ∉ e)).card := by
    rw [inducedEdges_eq_card_filter_powersetCard, hleft]
    congr 1; ext e; simp
  rw [inducedDeg_eq_card_filter, h_lhs, h_rhs, hpart, hright]

theorem inducedEdges_tupleFinset_eq_of_mem_admissibleTuplesFor {V : Type*} [Fintype V]
    {G : SimpleGraph V} {l t : ℕ} {u : Fin l → V} (hu : Function.Injective u) (hlt : l ≤ t)
    {j : Fin t → ℕ} (hj0 : ∀ i : Fin t, i.1 < l → j i = 0) {x : Fin t → V}
    (hx : x ∈ admissibleTuplesFor G u j) :
    inducedEdges G (tupleFinset x) = inducedEdges G (tupleFinset u) + ∑ i : Fin t, j i := by
  classical
  have hx_tr : x ∈ truncatedAdmissible G u j t := (truncatedAdmissible_t_eq G u j).symm ▸ hx
  have hx_inj : Function.Injective x := injective_of_mem_truncatedAdmissible hu hx_tr
  have hind : ∀ k : ℕ, ∀ i : ℕ, k = i - l → l ≤ i → i ≤ t →
      inducedEdges G (tuplePrefix x i) = inducedEdges G (tupleFinset u) +
        ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.1 < i), j s := by
    intro k
    induction k with
    | zero =>
      intro i hk hli hit
      have hil : i = l := by omega
      subst hil
      have hpref : tuplePrefix x i = tupleFinset u := by
        ext w
        simp only [mem_tuplePrefix_iff, mem_tupleFinset_iff]
        constructor
        · rintro ⟨r, hri, rfl⟩
          exact ⟨⟨r.1, hri⟩, ((mem_admissibleTuplesFor_iff.mp hx).1 ⟨r.1, hri⟩ r.2).symm⟩
        · rintro ⟨r, rfl⟩
          exact ⟨⟨r.1, r.2.trans_le hit⟩, r.2,
            (mem_admissibleTuplesFor_iff.mp hx).1 r (r.2.trans_le hit)⟩
      have hsum0 : ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.1 < i), j s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ hj0 s (Finset.mem_filter.mp hs).2
      rw [hpref, hsum0, add_zero]
    | succ k ih =>
      intro i hk hli hit
      have hi_gt : l < i := by omega
      let m := i - 1
      have hm_eq : i = m + 1 := by omega
      have hlm : l ≤ m := by omega
      have hmt : m < t := by omega
      have ih' := ih m (by omega) hlm hmt.le
      have hnot : x ⟨m, hmt⟩ ∉ tuplePrefix x m := by
        rw [mem_tuplePrefix_iff]
        rintro ⟨r, hrm, heq⟩
        have heq' : r.1 = m := congrArg Fin.val (hx_inj heq)
        omega
      have hpref_step : tuplePrefix x i = insert (x ⟨m, hmt⟩) (tuplePrefix x m) := by
        ext w
        simp only [mem_tuplePrefix_iff, Finset.mem_insert, hm_eq]
        constructor
        · rintro ⟨r, hrm1, rfl⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrm1) with hrm | hrm
          · exact Or.inr ⟨r, hrm, rfl⟩
          · exact Or.inl (congrArg x (Fin.ext hrm))
        · rintro (rfl | ⟨r, hrm, rfl⟩)
          · exact ⟨⟨m, hmt⟩, Nat.lt_succ_self m, rfl⟩
          · exact ⟨r, Nat.lt_succ_of_lt hrm, rfl⟩
      have hdeg : inducedDeg G (tuplePrefix x m) (x ⟨m, hmt⟩) = j ⟨m, hmt⟩ :=
        (mem_extNeighbors_iff.mp ((mem_admissibleTuplesFor_iff.mp hx).2 ⟨m, hmt⟩ hlm)).2
      have hfilt : (Finset.univ.filter fun s : Fin t ↦ s.1 < i) =
          insert ⟨m, hmt⟩ (Finset.univ.filter fun s : Fin t ↦ s.1 < m) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          hm_eq]
        exact Nat.lt_succ_iff_lt_or_eq.trans or_comm
      have hnot_m : (⟨m, hmt⟩ : Fin t) ∉ Finset.univ.filter fun s : Fin t ↦ s.1 < m := by
        simp
      rw [hpref_step, inducedEdges_insert_of_notMem G hnot, hdeg, ih', hfilt,
        Finset.sum_insert hnot_m]
      ring
  have hfin := hind (t - l) t rfl hlt le_rfl
  have hfull : tuplePrefix x t = tupleFinset x := by
    ext w
    simp only [mem_tuplePrefix_iff, mem_tupleFinset_iff]
    exact ⟨fun ⟨r, _, h⟩ ↦ ⟨r, h⟩, fun ⟨r, h⟩ ↦ ⟨r, r.2, h⟩⟩
  have hfilt_univ : (Finset.univ.filter fun s : Fin t ↦ s.1 < t) = Finset.univ := by
    ext s; simp
  rwa [hfull, hfilt_univ] at hfin

theorem seqProcessMeasure_real_prefixEq_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    {l t i T eU : ℕ} {α : ℝ} {u : Fin l → V} (hu : Function.Injective u)
    (hG : SatisfiesExtensionP G α t) {j : Fin t → ℕ}
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10))
    (hli : l ≤ i) (hit : i ≤ t) (htn : t ≤ Fintype.card V)
    (hn15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    {y : Fin i → V} (hy : y ∈ truncatedAdmissible G u j i) :
    0 < (seqProcessMeasure G u j).real {x | prefixEq x y} := by
  have hpos_all : ∀ m : ℕ, i ≤ m → ∀ hm : m < t, ∀ z ∈ truncatedAdmissible G u j m,
      0 < (extNeighbors G (tupleFinset z) (j ⟨m, hm⟩)).card :=
    fun _ him hmt _ hz ↦
      card_extNeighbors_pos_of_mem_truncatedAdmissible hu hG hj htn hn15 (hli.trans him) hmt hz
  have hmarg := seqProcessMeasure_real_prefixEq G u j (t - i) i rfl hli hit hpos_all y hy
  rw [hmarg]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hlk : l ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hkt : k.1 < t := k.2.trans_le hit
  have hzk : prefixProj k.1 k.2.le y ∈ truncatedAdmissible G u j k.1 := by
    rw [mem_truncatedAdmissible_iff_of_le hkt.le]
    have hm := (mem_truncatedAdmissible_iff_of_le hit).mp hy
    refine ⟨fun a ha ↦ hm.1 a (ha.trans_le k.2.le), fun b hb ↦ ?_⟩
    rw [tuplePrefix_prefixProj k.2.le b.2.le y]
    exact hm.2 ⟨b.1, b.2.trans k.2⟩ hb
  have hpref_eq : tuplePrefix y k.1 = tupleFinset (prefixProj k.1 k.2.le y) := by
    ext v
    simp only [mem_tuplePrefix_iff, mem_tupleFinset_iff, prefixProj_apply]
    constructor
    · rintro ⟨a, hak, rfl⟩; exact ⟨⟨a.1, hak⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, a.2.trans k.2⟩, a.2, rfl⟩
  rw [hpref_eq]
  exact inv_pos.mpr (by
    exact_mod_cast card_extNeighbors_pos_of_mem_truncatedAdmissible hu hG hj htn hn15 hlk hkt hzk)

/-- Ordered quasiclique tuples $\overrightarrow{\mathcal{Q}}_\gamma(U; \mathbf{j})$ with fixed
backward degree sequence $\mathbf{j}$ (`Section8.tex:176-184`). -/
noncomputable def admissibleQuasicliquesFor {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ)
    {l t : ℕ} (u : Fin l → V) (j : Fin t → ℕ) : Finset (Fin t → V) := by
  classical
  exact (admissibleTuplesFor G u j).filter fun x ↦
    tupleFinset x ∈ quasicliquesContaining G α t (tupleFinset u)

lemma admissibleQuasicliquesFor_def {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ)
    {l t : ℕ} (u : Fin l → V) (j : Fin t → ℕ) :
    admissibleQuasicliquesFor G α u j = by
      classical
      exact (admissibleTuplesFor G u j).filter fun x ↦
        tupleFinset x ∈ quasicliquesContaining G α t (tupleFinset u) := by
  rfl

@[simp, grind =]
theorem mem_admissibleQuasicliquesFor_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {α : ℝ}
    {l t : ℕ} {u : Fin l → V} {j : Fin t → ℕ} {x : Fin t → V} :
    x ∈ admissibleQuasicliquesFor G α u j ↔
      x ∈ admissibleTuplesFor G u j ∧
        tupleFinset x ∈ quasicliquesContaining G α t (tupleFinset u) := by
  classical
  rw [admissibleQuasicliquesFor_def]
  simp

end Papers.arxiv_2403_01563
