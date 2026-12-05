module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05573.JkRankinTail

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2411_05573.PerronAk

/-!
# Master Summed Asymptotic Expansion of Discrete `J_k` Sums

This module combines the uniform partial-summation remainder bound across `1 ≤ k ≤ cutoffK1 N X`
with the Rankin tail bound from `Papers.arxiv_2411_05573.JkRankinTail` to prove the master
summed asymptotic expansion of `2 * discreteJkFrom` up to arbitrary `K₂ T ≥ cutoffK1 N (T/(2π))`
(and the infinite series `∑' k`). Each main theorem is proved both conditionally on
`(hRH : RiemannHypothesis)` (`*_of_rh`, under standard Lean axioms) and unconditionally via
`RiemannZeta.riemannHypothesis` (using `RiemannZeta.re_eq_half_of_eq_zero`).

## Main declarations

- `Papers.arxiv_2411_05573.sum_two_discreteJk_asymp_of_rh`,
  `Papers.arxiv_2411_05573.sum_two_discreteJk_asymp`,
  `Papers.arxiv_2411_05573.sum_two_discreteJkFrom_cutoff_param_atTop_of_rh`,
  `Papers.arxiv_2411_05573.sum_two_discreteJkFrom_cutoff_param_atTop`,
  `Papers.arxiv_2411_05573.sum_two_discreteJkFrom_cutoff_asymp_of_rh`,
  `Papers.arxiv_2411_05573.sum_two_discreteJkFrom_cutoff_asymp`,
  `Papers.arxiv_2411_05573.sum_two_discreteJkFrom_param_atTop_of_rh`,
  `Papers.arxiv_2411_05573.sum_two_discreteJkFrom_param_atTop`,
  `Papers.arxiv_2411_05573.sum_two_discreteJkFrom_asymp_of_rh`,
  `Papers.arxiv_2411_05573.sum_two_discreteJkFrom_asymp`,
  `Papers.arxiv_2411_05573.tsum_two_discreteJkFrom_asymp_of_rh`,
  `Papers.arxiv_2411_05573.tsum_two_discreteJkFrom_asymp`: master summed asymptotic expansions
  (`*_of_rh` under standard Lean axioms; headlines via `RiemannZeta.riemannHypothesis`).

## Source correspondence

- `main.tex`, Equation and
  Theorem: `sum_two_discreteJk_asymp_of_rh`,
  `sum_two_discreteJk_asymp`, `sum_two_discreteJkFrom_asymp_of_rh`,
  `sum_two_discreteJkFrom_asymp`, `tsum_two_discreteJkFrom_asymp_of_rh`,
  `tsum_two_discreteJkFrom_asymp`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open PaperLib
open scoped ArithmeticFunction BigOperators Real

namespace Papers.arxiv_2411_05573

private lemma exists_abs_laurentCoeff_le_one_le :
    ∃ C₀ M_c R_c : ℝ, 0 < C₀ ∧ 1 ≤ M_c ∧ 1 ≤ R_c ∧
      ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, |laurentCoeff k j| ≤ C₀ * M_c ^ k * R_c ^ j := by
  obtain ⟨C₀, M₀, r₀, hC₀, _, hr₀, hcoeff⟩ := exists_abs_laurentCoeff_le
  set M_c : ℝ := max M₀ 1
  set R_c : ℝ := max r₀⁻¹ 1
  have hM_c : 1 ≤ M_c := le_max_right _ _
  have hR_c : 1 ≤ R_c := le_max_right _ _
  refine ⟨C₀, M_c, R_c, hC₀, hM_c, hR_c, fun k hk j ↦ ?_⟩
  exact (hcoeff k hk j).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ hM_c (Nat.sub_le k 1))) hC₀.le)
    (pow_le_pow_left₀ (inv_pos.mpr hr₀).le (le_max_left _ _) _) (by positivity) (by positivity))

private lemma exists_uniform_partialSumAk_sub_mainTermAk_le (hRH : RiemannHypothesis) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C_E B_E : ℝ, 0 < C_E ∧ 1 ≤ B_E ∧
      ∀ k : ℕ, 1 ≤ k → ∀ {X : ℝ}, 4 ≤ X → ∀ x ∈ Set.Icc (2 : ℝ) X,
        |partialSumAk k x - mainTermAk k x| ≤
          C_E * (B_E * (Real.log X) ^ α) ^ k * x ^ (5 / 8 : ℝ) := by
  obtain ⟨α, hα0, hα1, C_p, B_p, hC_p, hB_p, hp_bd⟩ :=
    partialSumAk_error_quant_of_rh hRH (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨C₀, M_c, R_c, hC₀, hM_c, hR_c, hc_bd⟩ := exists_abs_laurentCoeff_le_one_le
  set C_small : ℝ := partialSumAk 1 4 + partialSumAk 2 4 + 16 * C₀ * R_c ^ 2
  set C_E : ℝ := C_p + C_small
  set B_E : ℝ := max 1 (max B_p (M_c * R_c))
  have hC_small_nn : 0 ≤ C_small :=
    add_nonneg (add_nonneg (partialSumAk_nonneg 1 4) (partialSumAk_nonneg 2 4)) (by positivity)
  have hC_E : 0 < C_E := by dsimp [C_E]; linarith
  have hB_E : 1 ≤ B_E := le_max_left _ _
  have hBp_le : B_p ≤ B_E := (le_max_left _ _).trans (le_max_right _ _)
  have hMR_le : M_c * R_c ≤ B_E := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨α, hα0, hα1, C_E, B_E, hC_E, hB_E, fun k hk {X} hX x hx ↦ ?_⟩
  have hLα : 1 ≤ (Real.log X) ^ α := Real.one_le_rpow (one_lt_log_of_four_le hX).le hα0.le
  rcases le_or_gt 4 x with hx4 | hx4
  · have hraw := hp_bd k hk x hx4
    rw [show (1 / 2 : ℝ) + 1 / 8 = 5 / 8 by norm_num] at hraw
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [hx.1])
    have hpow_nn : 0 ≤ (Real.log x) ^ α := Real.rpow_nonneg hlogx_nn α
    have hpow_le : (B_p * (Real.log x) ^ α) ^ k ≤ (B_E * (Real.log X) ^ α) ^ k :=
      pow_le_pow_left₀ (mul_nonneg hB_p.le hpow_nn)
        (mul_le_mul hBp_le (Real.rpow_le_rpow hlogx_nn (Real.log_le_log (by linarith [hx.1]) hx.2)
          hα0.le) hpow_nn (zero_lt_one.trans_le hB_E).le) k
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by dsimp [C_E]; linarith) hpow_le (by positivity) hC_E.le)
      (Real.rpow_nonneg (by linarith [hx.1]) _))
  · have hA_bd : partialSumAk k x ≤ partialSumAk 1 4 + partialSumAk 2 4 := by
      rcases lt_or_ge k 3 with hk3 | hk3
      · have hmono : ∀ j, partialSumAk j x ≤ partialSumAk j 4 := fun j ↦ by
          rw [partialSumAk_def, partialSumAk_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.floor_mono hx4.le))
            fun _ _ _ ↦ aCoeff_mul_divisorCount_nonneg j _
        interval_cases k
        · linarith [hmono 1, partialSumAk_nonneg 2 4]
        · linarith [hmono 2, partialSumAk_nonneg 1 4]
      · have hx_fl : ⌊x⌋₊ ≤ 4 :=
          Nat.le_trans (Nat.floor_mono hx4.le) (by norm_num : ⌊(4 : ℝ)⌋₊ = 4).le
        have h23 : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk3
        rw [partialSumAk_eq_zero_of_floor_lt_two_pow (by omega)]
        exact add_nonneg (partialSumAk_nonneg 1 4) (partialSumAk_nonneg 2 4)
    have hmain_bd : |mainTermAk k x| ≤ 16 * C₀ * R_c ^ 2 * (M_c * R_c) ^ k := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [hx.1])
      have hlogx_le : Real.log x ≤ Real.log 4 := Real.log_le_log (by linarith [hx.1]) hx4.le
      have hsum_exp : ∑ j ∈ Finset.range (k + 3),
          (Real.log 4) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ) ≤ 4 := by
        have hbij :
            ∑ j ∈ Finset.range (k + 3),
                (Real.log 4) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ) =
              ∑ m ∈ Finset.range (k + 3), (Real.log 4) ^ m / (m.factorial : ℝ) :=
          Finset.sum_bij (fun j _ ↦ k + 2 - j)
            (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
            (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
            (fun m hm ↦ ⟨k + 2 - m, Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega),
              by rw [Finset.mem_range] at hm; omega⟩) (fun _ _ ↦ rfl)
        have hhas : HasSum (fun m : ℕ ↦ (Real.log 4) ^ m / (m.factorial : ℝ))
            (Real.exp (Real.log 4)) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
        rw [hbij]; exact ((hhas.summable.sum_le_tsum (Finset.range (k + 3)) fun _ _ ↦
          by positivity).trans_eq hhas.tsum_eq).trans_eq (Real.exp_log (by norm_num))
      rw [mainTermAk_def, abs_mul, abs_of_pos (by linarith [hx.1])]
      have hterm_j : ∀ j ∈ Finset.range (k + 3),
          |laurentCoeff k j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)| ≤
            (C₀ * M_c ^ k * R_c ^ (k + 2)) *
              ((Real.log 4) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ)) := fun j hj ↦ by
        have hj_le : j ≤ k + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcj : |laurentCoeff k j| ≤ C₀ * M_c ^ k * R_c ^ (k + 2) :=
          (hc_bd k hk j).trans (by gcongr)
        rw [abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_of_nonneg hlogx_nn]
        calc |laurentCoeff k j| / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)
            ≤ (C₀ * M_c ^ k * R_c ^ (k + 2)) / ((k + 2 - j).factorial : ℝ) *
                (Real.log 4) ^ (k + 2 - j) := by gcongr
          _ = (C₀ * M_c ^ k * R_c ^ (k + 2)) *
                ((Real.log 4) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ)) := by ring
      calc x * |∑ j ∈ Finset.range (k + 3),
              laurentCoeff k j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)|
          ≤ 4 * ∑ j ∈ Finset.range (k + 3), (C₀ * M_c ^ k * R_c ^ (k + 2)) *
              ((Real.log 4) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ)) :=
            mul_le_mul hx4.le ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_j))
              (abs_nonneg _) (by norm_num)
        _ = 4 * (C₀ * M_c ^ k * R_c ^ (k + 2)) * ∑ j ∈ Finset.range (k + 3),
              (Real.log 4) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ 4 * (C₀ * M_c ^ k * R_c ^ (k + 2)) * 4 := by gcongr
        _ = 16 * C₀ * R_c ^ 2 * (M_c * R_c) ^ k := by rw [pow_add, mul_pow]; ring
    have hMR_pow : (M_c * R_c) ^ k ≤ (B_E * (Real.log X) ^ α) ^ k :=
      pow_le_pow_left₀ (by positivity)
        (hMR_le.trans (le_mul_of_one_le_right (by positivity) hLα)) k
    have hB_ge1 : 1 ≤ (B_E * (Real.log X) ^ α) ^ k :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB_E hLα)
    have hx_pow : 1 ≤ x ^ (5 / 8 : ℝ) := Real.one_le_rpow (by linarith [hx.1]) (by norm_num)
    calc |partialSumAk k x - mainTermAk k x|
        ≤ partialSumAk k x + |mainTermAk k x| := by
          simpa [abs_of_nonneg (partialSumAk_nonneg k x)] using
            abs_sub (partialSumAk k x) (mainTermAk k x)
      _ ≤ (partialSumAk 1 4 + partialSumAk 2 4) * (B_E * (Real.log X) ^ α) ^ k +
            16 * C₀ * R_c ^ 2 * (B_E * (Real.log X) ^ α) ^ k :=
          add_le_add (hA_bd.trans (le_mul_of_one_le_right
            (add_nonneg (partialSumAk_nonneg 1 4) (partialSumAk_nonneg 2 4)) hB_ge1))
            (hmain_bd.trans (by gcongr))
      _ = C_small * (B_E * (Real.log X) ^ α) ^ k := by dsimp [C_small]; ring
      _ ≤ C_E * (B_E * (Real.log X) ^ α) ^ k * x ^ (5 / 8 : ℝ) :=
          (mul_le_mul_of_nonneg_right (by dsimp [C_E]; linarith) (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) hx_pow)

private lemma sum_Icc_filter_div_fac_le (K₁ d r : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + d), D ^ k / ((k + d - r).factorial : ℝ) ≤
      D ^ r * Real.exp D := by
  set S : Finset ℕ := (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + d)
  have hinj : Set.InjOn (fun k : ℕ ↦ k + d - r) (S : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ h; dsimp only at h
    have h1 : r ≤ k₁ + d := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
    have h2 : r ≤ k₂ + d := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2; omega
  have hsub : S.image (fun k ↦ k + d - r) ⊆ Finset.range (K₁ + d + 1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hk_le : k ≤ K₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    exact Finset.mem_range.mpr (by omega)
  have hterm : ∀ k ∈ S, D ^ k / ((k + d - r).factorial : ℝ) ≤
      D ^ r * (D ^ (k + d - r) / ((k + d - r).factorial : ℝ)) := fun k hk ↦ by
    have hk_ge : r ≤ k + d := (Finset.mem_filter.mp hk).2
    have hpow : D ^ k ≤ D ^ ((k + d - r) + r) := pow_le_pow_right₀ hD (by omega)
    exact (div_le_div_of_nonneg_right hpow (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hhas : HasSum (fun j : ℕ ↦ D ^ j / (j.factorial : ℝ)) (Real.exp D) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp D
  calc ∑ k ∈ S, D ^ k / ((k + d - r).factorial : ℝ)
      ≤ D ^ r * ∑ k ∈ S, D ^ (k + d - r) / ((k + d - r).factorial : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ = D ^ r * ∑ j ∈ S.image (fun k ↦ k + d - r), D ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ D ^ r * Real.exp D :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          by positivity).trans ((hhas.summable.sum_le_tsum (Finset.range (K₁ + d + 1)) fun _ _ ↦
            by positivity).trans_eq hhas.tsum_eq)) (by positivity)

private lemma sum_Icc_geometric_half_le (N M : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    ∑ r ∈ Finset.Icc (N + 1) M, q ^ r ≤ 2 * q ^ (N + 1) := by
  have hgeom : HasSum (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) ((1 - (1 / 2 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hbij :
      ∑ r ∈ Finset.Icc (N + 1) M, q ^ r = q ^ (N + 1) * ∑ t ∈ Finset.range (M - N), q ^ t := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun r _ ↦ r - (N + 1))
      (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun t ht ↦ ⟨N + 1 + t, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at ht; omega),
        by omega⟩)
      fun r hr ↦ by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hr).1]
  have hsum_half : ∑ t ∈ Finset.range (M - N), q ^ t ≤ 2 :=
    (Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ hq0 hq1 t).trans
      ((hgeom.summable.sum_le_tsum (Finset.range (M - N)) fun _ _ ↦ by positivity).trans
        (by rw [hgeom.tsum_eq]; norm_num))
  rw [hbij]; exact (mul_le_mul_of_nonneg_left hsum_half (pow_nonneg hq0 _)).trans_eq (by ring)

private lemma sum_Icc_swap_le (K₁ d a b : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K₁, ∑ r ∈ Finset.Icc a (min (k + d) b), f k r = ∑ r ∈ Finset.Icc a b,
      ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + d), f k r := by
  have h1 : ∀ k ∈ Finset.Icc 1 K₁,
      ∑ r ∈ Finset.Icc a (min (k + d) b), f k r =
        ∑ r ∈ Finset.Icc a b, if r ≤ k + d then f k r else 0 := fun k _ ↦ by
    rw [show Finset.Icc a (min (k + d) b) = (Finset.Icc a b).filter (fun r ↦ r ≤ k + d) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_filter, le_min_iff]; omega, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_filter]

private lemma sum_err_B1_le {C_E B_E α X : ℝ} (K₁ : ℕ) (hC_E : 0 ≤ C_E) (hB_E : 0 ≤ B_E)
    (hα : 0 ≤ α) (hX_pos : 0 < X) (hL1 : 1 ≤ Real.log X)
    (hbd_err : (2 * (8 * B_E / Real.log 2) * (Real.log X) ^ α) ^ K₁ ≤ X ^ (1 / 8 : ℝ))
    (hD_err : 1 ≤ 8 * B_E / Real.log 2) :
    ∑ k ∈ Finset.Icc 1 K₁,
      2 * (2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) / (Real.log X) ^ k +
        (k : ℝ) * 2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) /
          ((5 / 8 : ℝ) * (Real.log 2) ^ (k + 1))) ≤
      2 * (1 + 8 / (5 * Real.log 2)) * C_E * X ^ (3 / 4 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  set D_err : ℝ := 8 * B_E / Real.log 2
  set C_err_pref : ℝ := 2 * (1 + 8 / (5 * Real.log 2)) * C_E
  have hLα : 1 ≤ (Real.log X) ^ α := Real.one_le_rpow hL1 hα
  have hterm : ∀ k ∈ Finset.Icc 1 K₁,
      2 * (2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) / (Real.log X) ^ k +
        (k : ℝ) * 2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) /
          ((5 / 8 : ℝ) * (Real.log 2) ^ (k + 1))) ≤
        C_err_pref * (D_err * (Real.log X) ^ α) ^ K₁ * X ^ (5 / 8 : ℝ) := fun k hk ↦ by
    have hkK : k ≤ K₁ := (Finset.mem_Icc.mp hk).2
    have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    have hd_ge1 : 1 ≤ D_err * (Real.log X) ^ α := one_le_mul_of_one_le_of_one_le hD_err hLα
    have h4B_le : 4 * B_E / Real.log 2 ≤ D_err :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    have h2B_le : 2 * B_E ≤ D_err := by
      calc 2 * B_E ≤ 4 * B_E / 1 := by linarith
        _ ≤ 4 * B_E / Real.log 2 := div_le_div_of_nonneg_left (by positivity) hlog2 hlog2_lt.le
        _ ≤ D_err := h4B_le
    have h1 : 2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) /
          (Real.log X) ^ k ≤ C_E * (D_err * (Real.log X) ^ α) ^ K₁ * X ^ (5 / 8 : ℝ) := by
      refine (div_le_self (by positivity) (one_le_pow₀ hL1)).trans ?_
      have hp : (2 * B_E * (Real.log X) ^ α) ^ k ≤ (D_err * (Real.log X) ^ α) ^ K₁ :=
        (pow_le_pow_left₀ (by positivity) (by gcongr) k).trans (pow_le_pow_right₀ hd_ge1 hkK)
      calc 2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ)
          = C_E * (2 * B_E * (Real.log X) ^ α) ^ k * X ^ (5 / 8 : ℝ) := by rw [mul_pow]; ring
        _ ≤ C_E * (D_err * (Real.log X) ^ α) ^ K₁ * X ^ (5 / 8 : ℝ) := by gcongr
    have h2 : (k : ℝ) * 2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) /
          ((5 / 8 : ℝ) * (Real.log 2) ^ (k + 1)) ≤
        (8 / (5 * Real.log 2)) * C_E * (D_err * (Real.log X) ^ α) ^ K₁ * X ^ (5 / 8 : ℝ) := by
      have hp : (4 * B_E / Real.log 2 * (Real.log X) ^ α) ^ k ≤ (D_err * (Real.log X) ^ α) ^ K₁ :=
        (pow_le_pow_left₀ (by positivity) (by gcongr) k).trans (pow_le_pow_right₀ hd_ge1 hkK)
      calc (k : ℝ) * 2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) /
            ((5 / 8 : ℝ) * (Real.log 2) ^ (k + 1))
          ≤ 2 ^ k * 2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) /
              ((5 / 8 : ℝ) * (Real.log 2) ^ (k + 1)) := by gcongr
        _ = (8 / (5 * Real.log 2)) * C_E *
              (4 * B_E / Real.log 2 * (Real.log X) ^ α) ^ k * X ^ (5 / 8 : ℝ) := by
            have hpow_eq : (4 * B_E / Real.log 2 * (Real.log X) ^ α) ^ k =
                2 ^ k * 2 ^ k * B_E ^ k * ((Real.log X) ^ α) ^ k / (Real.log 2) ^ k := by
              rw [mul_pow, div_pow, mul_pow, ← mul_pow (2 : ℝ) 2 k,
                show (2 : ℝ) * 2 = 4 by norm_num]; ring
            rw [pow_succ (Real.log 2) k, hpow_eq, mul_pow]; field_simp [hlog2.ne']
        _ ≤ (8 / (5 * Real.log 2)) * C_E * (D_err * (Real.log X) ^ α) ^ K₁ *
              X ^ (5 / 8 : ℝ) := by gcongr
    dsimp [C_err_pref]; linarith
  calc ∑ k ∈ Finset.Icc 1 K₁, _
      ≤ ((Finset.Icc 1 K₁).card : ℝ) *
          (C_err_pref * (D_err * (Real.log X) ^ α) ^ K₁ * X ^ (5 / 8 : ℝ)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (2 : ℝ) ^ K₁ * (C_err_pref * (D_err * (Real.log X) ^ α) ^ K₁ * X ^ (5 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right (card_Icc_one_le_two_pow K₁) (by positivity)
    _ = C_err_pref * (2 * D_err * (Real.log X) ^ α) ^ K₁ * X ^ (5 / 8 : ℝ) := by
        rw [mul_assoc 2 D_err, mul_pow (2 : ℝ) (D_err * (Real.log X) ^ α) K₁]; ring
    _ ≤ C_err_pref * X ^ (1 / 8 : ℝ) * X ^ (5 / 8 : ℝ) := by gcongr
    _ = C_err_pref * X ^ (3 / 4 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num

private lemma sum_laurent_m_tail_le {C₀ M_c R_c X : ℝ} (N K₁ : ℕ) (hC₀ : 0 ≤ C₀)
    (hM_c : 1 ≤ M_c) (hR_c : 1 ≤ R_c) (hX_pos : 0 < X) (hL0 : 0 < Real.log X)
    (hL_cut : 16 * M_c * R_c ≤ Real.log X)
    (hc_bd : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, |laurentCoeff k j| ≤ C₀ * M_c ^ k * R_c ^ j) :
    ∑ k ∈ Finset.Icc 1 K₁, 2 * (X * ∑ m ∈ Finset.Icc (N + 1) k,
        2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹) ≤
      (4 * C₀ * R_c ^ 2 * Real.exp (2 * M_c) * (2 * M_c * R_c) ^ (N + 1)) *
        (X / (Real.log X) ^ (N + 1)) := by
  have hswap :
      ∑ k ∈ Finset.Icc 1 K₁, ∑ m ∈ Finset.Icc (N + 1) k,
        2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ =
      ∑ m ∈ Finset.Icc (N + 1) K₁, ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ m ≤ k),
        2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ := by
    have hmin : ∀ k ∈ Finset.Icc 1 K₁,
        Finset.Icc (N + 1) k = Finset.Icc (N + 1) (min (k + 0) K₁) :=
      fun k hk ↦ by simp only [Nat.add_zero, min_eq_left (Finset.mem_Icc.mp hk).2]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hmin k hk], sum_Icc_swap_le K₁ 0 (N + 1) K₁]
    simp only [Nat.add_zero]
  have hm_bd : ∀ m ∈ Finset.Icc (N + 1) K₁,
      ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ m ≤ k),
        2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ ≤
      C₀ * R_c ^ 2 * Real.exp (2 * M_c) * (2 * M_c * R_c / Real.log X) ^ m := fun m _ ↦ by
    rw [← Finset.sum_mul]
    have hsum_k :
        ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ m ≤ k),
          2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ) ≤
        C₀ * R_c ^ (m + 2) * ((2 * M_c) ^ m * Real.exp (2 * M_c)) := by
      calc ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ m ≤ k), _
          ≤ C₀ * R_c ^ (m + 2) * ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ m ≤ k + 0),
              (2 * M_c) ^ k / ((k + 0 - m).factorial : ℝ) := by
            rw [Finset.mul_sum]; simp only [Nat.add_zero]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
            calc 2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ)
                ≤ 2 ^ k * (C₀ * M_c ^ k * R_c ^ (m + 2)) / ((k - m).factorial : ℝ) := by
                  gcongr; exact hc_bd k hk1 (m + 2)
              _ = C₀ * R_c ^ (m + 2) * ((2 * M_c) ^ k / ((k - m).factorial : ℝ)) := by
                  rw [mul_pow]; ring
        _ ≤ C₀ * R_c ^ (m + 2) * ((2 * M_c) ^ m * Real.exp (2 * M_c)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_filter_div_fac_le K₁ 0 m (2 * M_c) (by linarith))
              (by positivity)
    exact (mul_le_mul_of_nonneg_right hsum_k (by positivity)).trans_eq
      (by rw [pow_add R_c m 2, div_pow, mul_pow]; field_simp [hL0.ne']; ring)
  have hgeo := sum_Icc_geometric_half_le N K₁ (q := 2 * M_c * R_c / Real.log X)
    (by positivity) ((div_le_iff₀ hL0).mpr (by nlinarith))
  calc ∑ k ∈ Finset.Icc 1 K₁, _
      = 2 * X * ∑ k ∈ Finset.Icc 1 K₁, ∑ m ∈ Finset.Icc (N + 1) k,
          2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * X * (C₀ * R_c ^ 2 * Real.exp (2 * M_c) *
          ∑ m ∈ Finset.Icc (N + 1) K₁, (2 * M_c * R_c / Real.log X) ^ m) := by
        rw [hswap]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hm_bd
    _ ≤ 2 * X * (C₀ * R_c ^ 2 * Real.exp (2 * M_c) *
          (2 * (2 * M_c * R_c / Real.log X) ^ (N + 1))) := by gcongr
    _ = (4 * C₀ * R_c ^ 2 * Real.exp (2 * M_c) * (2 * M_c * R_c) ^ (N + 1)) *
          (X / (Real.log X) ^ (N + 1)) := by rw [div_pow]; ring

private lemma sum_laurent_r_tail_le {C₀ M_c R_c X : ℝ} (N K₁ : ℕ) (hC₀ : 0 ≤ C₀)
    (hM_c : 1 ≤ M_c) (hR_c : 1 ≤ R_c) (hX_pos : 0 < X) (hL0 : 0 < Real.log X)
    (hL_cut : 16 * M_c * R_c ≤ Real.log X)
    (ha_bd : ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ,
      (k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ) ≤
        C₀ * R_c * R_c ^ r * ((4 * M_c) ^ k / ((k + 1 - r).factorial : ℝ))) :
    ∑ k ∈ Finset.Icc 1 K₁, 2 * ∑ r ∈ Finset.Icc (N + 1) (k + 1),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          ((2 ^ r * X) / (Real.log X) ^ r) ≤
      (4 * C₀ * R_c * Real.exp (4 * M_c) * (8 * M_c * R_c) ^ (N + 1)) *
        (X / (Real.log X) ^ (N + 1)) := by
  have hswap :
      ∑ k ∈ Finset.Icc 1 K₁, ∑ r ∈ Finset.Icc (N + 1) (k + 1),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          (2 ^ r / (Real.log X) ^ r) =
      ∑ r ∈ Finset.Icc (N + 1) (K₁ + 1),
        ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + 1),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            (2 ^ r / (Real.log X) ^ r) := by
    have hmin : ∀ k ∈ Finset.Icc 1 K₁,
        Finset.Icc (N + 1) (k + 1) = Finset.Icc (N + 1) (min (k + 1) (K₁ + 1)) :=
      fun k hk ↦ by rw [min_eq_left (Nat.add_le_add_right (Finset.mem_Icc.mp hk).2 1)]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hmin k hk], sum_Icc_swap_le K₁ 1 (N + 1) (K₁ + 1)]
  have hr_bd : ∀ r ∈ Finset.Icc (N + 1) (K₁ + 1),
      ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + 1),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          (2 ^ r / (Real.log X) ^ r) ≤
      C₀ * R_c * Real.exp (4 * M_c) * (8 * M_c * R_c / Real.log X) ^ r := fun r _ ↦ by
    rw [← Finset.sum_mul]
    have hsum_k :
        ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + 1),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) ≤
        C₀ * R_c * R_c ^ r * ((4 * M_c) ^ r * Real.exp (4 * M_c)) := by
      calc ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + 1), _
          ≤ C₀ * R_c * R_c ^ r * ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + 1),
              (4 * M_c) ^ k / ((k + 1 - r).factorial : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
              ha_bd k (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1 r
        _ ≤ C₀ * R_c * R_c ^ r * ((4 * M_c) ^ r * Real.exp (4 * M_c)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_filter_div_fac_le K₁ 1 r (4 * M_c) (by linarith))
              (by positivity)
    exact (mul_le_mul_of_nonneg_right hsum_k (by positivity)).trans_eq
      (by rw [div_pow, show (8 * M_c * R_c : ℝ) = (4 * M_c) * (2 * R_c) by ring,
            mul_pow (4 * M_c) (2 * R_c) r, mul_pow (2 : ℝ) R_c r]; ring)
  have hgeo := sum_Icc_geometric_half_le N (K₁ + 1) (q := 8 * M_c * R_c / Real.log X)
    (by positivity) ((div_le_iff₀ hL0).mpr (by nlinarith))
  calc ∑ k ∈ Finset.Icc 1 K₁, _
      = 2 * X * ∑ k ∈ Finset.Icc 1 K₁, ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            (2 ^ r / (Real.log X) ^ r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * X * (C₀ * R_c * Real.exp (4 * M_c) *
          ∑ r ∈ Finset.Icc (N + 1) (K₁ + 1), (8 * M_c * R_c / Real.log X) ^ r) := by
        rw [hswap]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hr_bd
    _ ≤ 2 * X * (C₀ * R_c * Real.exp (4 * M_c) *
          (2 * (8 * M_c * R_c / Real.log X) ^ (N + 1))) := by gcongr
    _ = (4 * C₀ * R_c * Real.exp (4 * M_c) * (8 * M_c * R_c) ^ (N + 1)) *
          (X / (Real.log X) ^ (N + 1)) := by rw [div_pow]; ring

private lemma sum_laurent_r_sqrt_tail_le {C₀ M_c R_c X : ℝ} (N K₁ : ℕ) (hC₀ : 0 ≤ C₀)
    (hM_c : 1 ≤ M_c) (hR_c : 1 ≤ R_c) (hX_pos : 0 < X)
    (hbd_8b : (16 * M_c * R_c / Real.log 2) ^ K₁ ≤ X ^ (1 / 4 : ℝ))
    (ha_bd : ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ,
      (k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ) ≤
        C₀ * R_c * R_c ^ r * ((4 * M_c) ^ k / ((k + 1 - r).factorial : ℝ))) :
    ∑ k ∈ Finset.Icc 1 K₁, 2 * ∑ r ∈ Finset.Icc (N + 1) (k + 1),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          (Real.sqrt X / (Real.log 2) ^ r) ≤
      (2 * C₀ * R_c * (16 * M_c * R_c / Real.log 2)) * X ^ (3 / 4 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hinv_log2 : 1 ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hlog2).mpr hlog2_lt.le
  set D_8b : ℝ := 16 * M_c * R_c / Real.log 2
  have hterm_k : ∀ k ∈ Finset.Icc 1 K₁, 2 * ∑ r ∈ Finset.Icc (N + 1) (k + 1),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          (Real.sqrt X / (Real.log 2) ^ r) ≤
      2 * (2 : ℝ) ^ (K₁ + 1) *
        (C₀ * R_c * (4 * M_c * R_c / Real.log 2) ^ (K₁ + 1) * Real.sqrt X) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K₁ := (Finset.mem_Icc.mp hk).2
    have hterm_r : ∀ r ∈ Finset.Icc (N + 1) (k + 1),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          (Real.sqrt X / (Real.log 2) ^ r) ≤
        C₀ * R_c * (4 * M_c * R_c / Real.log 2) ^ (K₁ + 1) * Real.sqrt X := fun r hr ↦ by
      have hrK : r ≤ K₁ + 1 := (Finset.mem_Icc.mp hr).2.trans (by omega)
      have hfac1 : (1 : ℝ) ≤ ((k + 1 - r).factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have h1 : (k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ) ≤
          C₀ * R_c * R_c ^ r * (4 * M_c) ^ k :=
        (ha_bd k hk1 r).trans (mul_le_mul_of_nonneg_left
          (div_le_self (by positivity) hfac1) (by positivity))
      have h4Mk : (4 * M_c) ^ k ≤ (4 * M_c) ^ (K₁ + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hRr : R_c ^ r ≤ R_c ^ (K₁ + 1) := pow_le_pow_right₀ hR_c hrK
      have hL2r : (Real.log 2)⁻¹ ^ r ≤ (Real.log 2)⁻¹ ^ (K₁ + 1) :=
        pow_le_pow_right₀ hinv_log2 hrK
      calc ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            (Real.sqrt X / (Real.log 2) ^ r)
          ≤ (C₀ * R_c * R_c ^ r * (4 * M_c) ^ k) * (Real.sqrt X * (Real.log 2)⁻¹ ^ r) :=
            mul_le_mul h1 (by rw [div_eq_mul_inv, inv_pow]) (by positivity) (by positivity)
        _ = C₀ * R_c * ((4 * M_c) ^ k * R_c ^ r * (Real.log 2)⁻¹ ^ r) * Real.sqrt X := by ring
        _ ≤ C₀ * R_c * ((4 * M_c) ^ (K₁ + 1) * R_c ^ (K₁ + 1) * (Real.log 2)⁻¹ ^ (K₁ + 1)) *
              Real.sqrt X := by gcongr
        _ = C₀ * R_c * (4 * M_c * R_c / Real.log 2) ^ (K₁ + 1) * Real.sqrt X := by
            rw [div_pow, mul_pow, mul_pow, inv_pow, ← div_eq_mul_inv]; ring
    have hcard_r : ((Finset.Icc (N + 1) (k + 1)).card : ℝ) ≤ (2 : ℝ) ^ (K₁ + 1) := by
      rw [Nat.card_Icc]
      exact_mod_cast Nat.le_trans (by omega : k + 1 + 1 - (N + 1) ≤ K₁ + 1) Nat.lt_two_pow_self.le
    calc 2 * ∑ r ∈ Finset.Icc (N + 1) (k + 1), _
        ≤ 2 * (((Finset.Icc (N + 1) (k + 1)).card : ℝ) *
            (C₀ * R_c * (4 * M_c * R_c / Real.log 2) ^ (K₁ + 1) * Real.sqrt X)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_r
      _ ≤ 2 * ((2 : ℝ) ^ (K₁ + 1) *
            (C₀ * R_c * (4 * M_c * R_c / Real.log 2) ^ (K₁ + 1) * Real.sqrt X)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_r (by positivity)) zero_le_two
      _ = _ := by ring
  have hcard_K1' : ((Finset.Icc 1 K₁).card : ℝ) ≤ (2 : ℝ) ^ (K₁ + 1) :=
    (card_Icc_one_le_two_pow K₁).trans (pow_le_pow_right₀ one_le_two (Nat.le_succ K₁))
  calc ∑ k ∈ Finset.Icc 1 K₁, _
      ≤ ((Finset.Icc 1 K₁).card : ℝ) * (2 * (2 : ℝ) ^ (K₁ + 1) *
          (C₀ * R_c * (4 * M_c * R_c / Real.log 2) ^ (K₁ + 1) * Real.sqrt X)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_k
    _ ≤ (2 : ℝ) ^ (K₁ + 1) * (2 * (2 : ℝ) ^ (K₁ + 1) *
          (C₀ * R_c * (4 * M_c * R_c / Real.log 2) ^ (K₁ + 1) * Real.sqrt X)) :=
        mul_le_mul_of_nonneg_right hcard_K1' (by positivity)
    _ = 2 * C₀ * R_c * (4 * (4 * M_c * R_c / Real.log 2)) ^ (K₁ + 1) * Real.sqrt X := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]; ring
    _ = (2 * C₀ * R_c * D_8b) * D_8b ^ K₁ * Real.sqrt X := by
        have hbase : 4 * (4 * M_c * R_c / Real.log 2) = D_8b := by dsimp [D_8b]; ring
        rw [hbase, pow_succ D_8b]; ring
    _ ≤ (2 * C₀ * R_c * D_8b) * X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; gcongr
    _ = (2 * C₀ * R_c * D_8b) * X ^ (3 / 4 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num

private lemma sum_partialSummation_remainder_isBigO (hRH : RiemannHypothesis) {A : ℝ} (hA : 0 ≤ A)
    (N : ℕ) :
    (fun X : ℝ ↦
      ∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * |2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
            (aCoeff k * divisorCount) n / (Real.log n) ^ k -
          X * (betaFromCoeffs k (laurentCoeff k) (-2) * (Real.log X) ^ 2 +
            betaFromCoeffs k (laurentCoeff k) (-1) * Real.log X +
            betaFromCoeffs k (laurentCoeff k) 0 + ∑ n ∈ Finset.Icc 1 N,
              betaFromCoeffs k (laurentCoeff k) (n : ℤ) / (Real.log X) ^ n)|)
      =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
  obtain ⟨α, hα0, _, C_E, B_E, hC_E, hB_E, hE_unif⟩ :=
    exists_uniform_partialSumAk_sub_mainTermAk_le hRH
  obtain ⟨C₀, M_c, R_c, hC₀, hM_c, hR_c, hc_bd⟩ := exists_abs_laurentCoeff_le_one_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  set D_err : ℝ := 8 * B_E / Real.log 2
  have hD_err : 1 ≤ D_err := by dsimp [D_err]; rw [le_div_iff₀ hlog2]; nlinarith
  have hev_err := eventually_pow_cutoffK1Param_le_rpow (B := 2 * D_err) (α := α) (δ := 1 / 8)
    (by linarith) hα0.le (by norm_num) hA N
  set D_8b : ℝ := 16 * M_c * R_c / Real.log 2
  have hD_8b : 1 ≤ D_8b := by
    dsimp [D_8b]; rw [le_div_iff₀ hlog2]
    nlinarith [mul_le_mul hM_c hR_c zero_le_one (by positivity)]
  have hev_8b := eventually_pow_cutoffK1Param_le_rpow (B := D_8b) (α := 0) (δ := 1 / 4)
    hD_8b le_rfl (by norm_num) hA N
  have hev_sqrt := (isLittleO_rpow_div_log_pow (α := 1 / 2) (by norm_num) (N + 1)).bound one_pos
  have hev_34 := (isLittleO_rpow_div_log_pow (α := 3 / 4) (by norm_num) (N + 1)).bound one_pos
  have hev_one := (isLittleO_rpow_div_log_pow (α := 0) zero_lt_one (N + 1)).bound one_pos
  let C_err_pref : ℝ := 2 * (1 + 8 / (5 * Real.log 2)) * C_E
  let C_const_34 : ℝ := 4 * C₀ * (1 + R_c) * Real.exp (4 * M_c)
  let C_const_6 : ℝ := 4 * C₀ * R_c ^ (N + 1) * Real.exp (4 * M_c) *
    ∑ r ∈ Finset.Icc 1 N, (4 * M_c) ^ r *
      ∑ ℓ ∈ Finset.Icc r N, (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) *
        ((Real.log 2) ^ ℓ)⁻¹
  let C_pref_7 : ℝ := 2 * C₀ * R_c ^ (N + 1) * Real.exp (4 * M_c) *
    ∑ r ∈ Finset.Icc 1 N, (4 * M_c) ^ r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))
  let C_term_5 : ℝ := 4 * C₀ * R_c ^ 2 * Real.exp (2 * M_c) * (2 * M_c * R_c) ^ (N + 1)
  let C_term_8a : ℝ := 4 * C₀ * R_c * Real.exp (4 * M_c) * (8 * M_c * R_c) ^ (N + 1)
  let C_term_8b : ℝ := 2 * C₀ * R_c * D_8b
  have hC_err_nn : 0 ≤ C_err_pref := by positivity
  have hC_34_nn : 0 ≤ C_const_34 := by positivity
  have hC_6_nn : 0 ≤ C_const_6 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hC_7_nn : 0 ≤ C_pref_7 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hC_8b_nn : 0 ≤ C_term_8b := by positivity
  refine IsBigO.of_bound (C_err_pref + C_const_34 + C_const_6 +
    C_pref_7 * (2 ^ (N + 1) + 1 / (Real.log 2) ^ (N + 1)) +
    C_term_5 + C_term_8a + C_term_8b) ?_
  filter_upwards [eventually_ge_atTop (max 4 (Real.exp (16 * M_c * R_c))), hev_err, hev_8b,
    hev_sqrt, hev_34, hev_one] with X hX_cut hbd_err hbd_8b hbd_sqrt hbd_34 hbd_one
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX_cut
  have hX_pos : 0 < X := by linarith
  have hL1 : 1 < Real.log X := one_lt_log_of_four_le hX4
  have hL0 : 0 < Real.log X := zero_lt_one.trans hL1
  have hL_cut : 16 * M_c * R_c ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX_cut)
  rw [Real.rpow_zero, one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hbd_one
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _),
    Real.norm_of_nonneg (by positivity)] at hbd_sqrt hbd_34
  set K₁ : ℕ := cutoffK1Param A N X
  have ha_bd : ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ,
      (k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ) ≤
        C₀ * R_c * R_c ^ r * ((4 * M_c) ^ k / ((k + 1 - r).factorial : ℝ)) := fun k hk1 r ↦ by
    have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)
        ≤ 2 ^ k * 2 ^ k * (C₀ * M_c ^ k * R_c ^ (r + 1)) / ((k + 1 - r).factorial : ℝ) := by
          gcongr; exact hc_bd k hk1 (r + 1)
      _ = C₀ * R_c * R_c ^ r * ((4 * M_c) ^ k / ((k + 1 - r).factorial : ℝ)) := by
          rw [pow_succ R_c r, mul_pow, ← mul_pow (2 : ℝ) 2 k, show (2 : ℝ) * 2 = 4 by norm_num]
          ring
  have hB1 := sum_err_B1_le K₁ hC_E.le (zero_le_one.trans hB_E) hα0.le hX_pos
    hL1.le hbd_err hD_err
  have hB2_34 :
      ∑ k ∈ Finset.Icc 1 K₁,
        2 * (2 * ((k : ℝ) * 2 ^ k * |laurentCoeff k 0| / ((k + 2).factorial : ℝ)) +
          2 * ((k : ℝ) * 2 ^ k * |laurentCoeff k 1| / ((k + 1).factorial : ℝ))) ≤ C_const_34 := by
    have hterm : ∀ k ∈ Finset.Icc 1 K₁,
        2 * (2 * ((k : ℝ) * 2 ^ k * |laurentCoeff k 0| / ((k + 2).factorial : ℝ)) +
          2 * ((k : ℝ) * 2 ^ k * |laurentCoeff k 1| / ((k + 1).factorial : ℝ))) ≤
          4 * C₀ * (1 + R_c) * ((4 * M_c) ^ k / (k.factorial : ℝ)) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have ha : (k : ℝ) * 2 ^ k * |laurentCoeff k 0| / ((k + 2).factorial : ℝ) ≤
          C₀ * ((4 * M_c) ^ k / (k.factorial : ℝ)) := by
        have hf : k.factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
        calc (k : ℝ) * 2 ^ k * |laurentCoeff k 0| / ((k + 2).factorial : ℝ)
            ≤ (k : ℝ) * 2 ^ k * (C₀ * M_c ^ k * R_c ^ 0) / (k.factorial : ℝ) := by
              gcongr; exact hc_bd k hk1 0
          _ ≤ 2 ^ k * 2 ^ k * (C₀ * M_c ^ k * 1) / (k.factorial : ℝ) := by
              rw [pow_zero]; gcongr; exact_mod_cast Nat.lt_two_pow_self.le
          _ = C₀ * ((4 * M_c) ^ k / (k.factorial : ℝ)) := by
              rw [mul_pow, ← mul_pow (2 : ℝ) 2 k, show (2 : ℝ) * 2 = 4 by norm_num]; ring
      have hb' : (k : ℝ) * 2 ^ k * |laurentCoeff k 1| / ((k + 1).factorial : ℝ) ≤
          C₀ * R_c * ((4 * M_c) ^ k / (k.factorial : ℝ)) := by
        have hb := ha_bd k hk1 0
        simp only [Nat.sub_zero, pow_zero, mul_one] at hb
        have hf : k.factorial ≤ (k + 1).factorial := Nat.factorial_le (by omega)
        calc (k : ℝ) * 2 ^ k * |laurentCoeff k 1| / ((k + 1).factorial : ℝ)
            ≤ C₀ * R_c * ((4 * M_c) ^ k / ((k + 1).factorial : ℝ)) := hb
          _ ≤ C₀ * R_c * ((4 * M_c) ^ k / (k.factorial : ℝ)) := by gcongr
      linarith
    have hsum :
        ∑ k ∈ Finset.Icc 1 K₁, (4 * M_c) ^ k / (k.factorial : ℝ) ≤ Real.exp (4 * M_c) := by
      simpa [Nat.zero_le] using sum_Icc_filter_div_fac_le K₁ 0 0 (4 * M_c) (by linarith)
    calc ∑ k ∈ Finset.Icc 1 K₁, _
        ≤ 4 * C₀ * (1 + R_c) * ∑ k ∈ Finset.Icc 1 K₁, (4 * M_c) ^ k / (k.factorial : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ C_const_34 := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hB2_inner : ∀ w : ℕ → ℝ, (∀ r, 0 ≤ w r) →
      ∑ k ∈ Finset.Icc 1 K₁, ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) * w r ≤
      C₀ * R_c ^ (N + 1) * Real.exp (4 * M_c) *
        ∑ r ∈ Finset.Icc 1 N, (4 * M_c) ^ r * w r := fun w hw ↦ by
    have h1 : ∀ k ∈ Finset.Icc 1 K₁, ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) * w r =
        ∑ r ∈ Finset.Icc 1 N, if r ≤ k + 1 then
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) * w r
        else 0 := fun k _ ↦ by
      rw [show Finset.Icc 1 (min (k + 1) N) = (Finset.Icc 1 N).filter (fun r ↦ r ≤ k + 1) by
        ext r; simp only [Finset.mem_Icc, Finset.mem_filter, le_min_iff]; omega,
        Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_; rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hrN : r + 1 ≤ N + 1 := Nat.add_le_add_right (Finset.mem_Icc.mp hr).2 1
    have hRr : C₀ * R_c * R_c ^ r ≤ C₀ * R_c ^ (N + 1) := by
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR_c hrN) hC₀.le
    have hsum_k :
        ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + 1),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) ≤
        C₀ * R_c ^ (N + 1) * ((4 * M_c) ^ r * Real.exp (4 * M_c)) := by
      calc ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + 1), _
          ≤ C₀ * R_c ^ (N + 1) * ∑ k ∈ (Finset.Icc 1 K₁).filter (fun k ↦ r ≤ k + 1),
              (4 * M_c) ^ k / ((k + 1 - r).factorial : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
              (ha_bd k (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1 r).trans
                (mul_le_mul_of_nonneg_right hRr (by positivity))
        _ ≤ C₀ * R_c ^ (N + 1) * ((4 * M_c) ^ r * Real.exp (4 * M_c)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_filter_div_fac_le K₁ 1 r (4 * M_c) (by linarith))
              (by positivity)
    exact (mul_le_mul_of_nonneg_right hsum_k (hw r)).trans_eq (by ring)
  have hB2_6 :
      ∑ k ∈ Finset.Icc 1 K₁, 2 * (2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹) ≤
        C_const_6 := by
    have h := hB2_inner (fun r ↦ ∑ ℓ ∈ Finset.Icc r N,
      (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹)
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hrew : ∑ k ∈ Finset.Icc 1 K₁, 2 * (2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹) =
        4 * ∑ k ∈ Finset.Icc 1 K₁, ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]; exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
  have hB2_7 :
      ∑ k ∈ Finset.Icc 1 K₁, 2 * ((∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
          ((2 ^ (N + 1) * X) / (Real.log X) ^ (N + 1) +
            Real.sqrt X / (Real.log 2) ^ (N + 1))) ≤
        C_pref_7 * (2 ^ (N + 1) + 1 / (Real.log 2) ^ (N + 1)) * (X / (Real.log X) ^ (N + 1)) := by
    have hbr_le : (2 ^ (N + 1) * X) / (Real.log X) ^ (N + 1) +
        Real.sqrt X / (Real.log 2) ^ (N + 1) ≤
        (2 ^ (N + 1) + 1 / (Real.log 2) ^ (N + 1)) * (X / (Real.log X) ^ (N + 1)) := by
      rw [add_mul]; refine add_le_add (le_of_eq (by ring)) ?_
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_left hbd_sqrt (by positivity)
    have hpre :
        2 * ∑ k ∈ Finset.Icc 1 K₁, ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
            ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
              ((N.factorial : ℝ) / ((r - 1).factorial : ℝ)) ≤ C_pref_7 := by
      have hbi := hB2_inner (fun r ↦ (N.factorial : ℝ) / ((r - 1).factorial : ℝ))
        fun _ ↦ by positivity
      exact (mul_le_mul_of_nonneg_left hbi zero_le_two).trans_eq (by ring)
    have hrew : ∑ k ∈ Finset.Icc 1 K₁, 2 * ((∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
          ((2 ^ (N + 1) * X) / (Real.log X) ^ (N + 1) +
            Real.sqrt X / (Real.log 2) ^ (N + 1))) =
        (2 * ∑ k ∈ Finset.Icc 1 K₁, ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
          ((2 ^ (N + 1) * X) / (Real.log X) ^ (N + 1) +
            Real.sqrt X / (Real.log 2) ^ (N + 1)) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
    rw [hrew]; exact (mul_le_mul hpre hbr_le (by positivity) hC_7_nn).trans_eq (by ring)
  have hB3_5 := sum_laurent_m_tail_le N K₁ hC₀.le hM_c hR_c hX_pos hL0 hL_cut hc_bd
  have hB3_8a := sum_laurent_r_tail_le N K₁ hC₀.le hM_c hR_c hX_pos hL0 hL_cut ha_bd
  have hB3_8b := sum_laurent_r_sqrt_tail_le N K₁ hC₀.le hM_c hR_c hX_pos
    (by simpa [D_8b] using hbd_8b) ha_bd
  have hpointwise : ∀ k ∈ Finset.Icc 1 K₁,
      2 * |2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k -
        X * (betaFromCoeffs k (laurentCoeff k) (-2) * (Real.log X) ^ 2 +
          betaFromCoeffs k (laurentCoeff k) (-1) * Real.log X +
          betaFromCoeffs k (laurentCoeff k) 0 + ∑ n ∈ Finset.Icc 1 N,
            betaFromCoeffs k (laurentCoeff k) (n : ℤ) / (Real.log X) ^ n)| ≤
      2 * (2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) / (Real.log X) ^ k +
        (k : ℝ) * 2 ^ k * (C_E * (B_E * (Real.log X) ^ α) ^ k) * X ^ (5 / 8 : ℝ) /
          ((5 / 8 : ℝ) * (Real.log 2) ^ (k + 1))) +
      2 * (2 * ((k : ℝ) * 2 ^ k * |laurentCoeff k 0| / ((k + 2).factorial : ℝ)) +
        2 * ((k : ℝ) * 2 ^ k * |laurentCoeff k 1| / ((k + 1).factorial : ℝ))) +
      2 * (X * ∑ m ∈ Finset.Icc (N + 1) k,
        2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹) +
      2 * (2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          ∑ ℓ ∈ Finset.Icc r N,
            (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹) +
      2 * ((∑ r ∈ Finset.Icc 1 (min (k + 1) N),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
        ((2 ^ (N + 1) * X) / (Real.log X) ^ (N + 1) +
          Real.sqrt X / (Real.log 2) ^ (N + 1))) +
      (2 * ∑ r ∈ Finset.Icc (N + 1) (k + 1),
        ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
          ((2 ^ r * X) / (Real.log X) ^ r) + 2 * ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            (Real.sqrt X / (Real.log 2) ^ r)) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hraw := mul_le_mul_of_nonneg_left
      (partial_summation_asymp_expansion_bound hk1 N hX4 (by norm_num : (0 : ℝ) < 5 / 8)
        (fun n ↦ (aCoeff k * divisorCount) n) (aCoeff k * divisorCount).map_zero
        (aCoeff_mul_divisorCount_apply_one k) (laurentCoeff k) fun x hx ↦ by
          simpa only [← partialSumAk_def, ← mainTermAk_def] using hE_unif k hk1 hX4 x hx)
      zero_le_two
    have hadd8 :
        ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ((2 ^ r * X) / (Real.log X) ^ r + Real.sqrt X / (Real.log 2) ^ r) =
        ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ((2 ^ r * X) / (Real.log X) ^ r) + ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          ((k : ℝ) * 2 ^ k * |laurentCoeff k (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            (Real.sqrt X / (Real.log 2) ^ r) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
    rw [hadd8] at hraw; linarith
  have hsum_all_le :
      ∑ k ∈ Finset.Icc 1 K₁,
        2 * |2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k -
          X * (betaFromCoeffs k (laurentCoeff k) (-2) * (Real.log X) ^ 2 +
            betaFromCoeffs k (laurentCoeff k) (-1) * Real.log X +
            betaFromCoeffs k (laurentCoeff k) 0 + ∑ n ∈ Finset.Icc 1 N,
              betaFromCoeffs k (laurentCoeff k) (n : ℤ) / (Real.log X) ^ n)| ≤
      C_err_pref * X ^ (3 / 4 : ℝ) + C_const_34 + C_term_5 * (X / (Real.log X) ^ (N + 1)) +
        C_const_6 +
        C_pref_7 * (2 ^ (N + 1) + 1 / (Real.log 2) ^ (N + 1)) * (X / (Real.log X) ^ (N + 1)) +
        (C_term_8a * (X / (Real.log X) ^ (N + 1)) + C_term_8b * X ^ (3 / 4 : ℝ)) := by
    have h0 := Finset.sum_le_sum hpointwise
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h0
    exact h0.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hB1 hB2_34) hB3_5)
      hB2_6) hB2_7) (add_le_add hB3_8a hB3_8b))
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_two (abs_nonneg _)),
    Real.norm_of_nonneg (by positivity)]
  have h1 : C_err_pref * X ^ (3 / 4 : ℝ) ≤ C_err_pref * (X / (Real.log X) ^ (N + 1)) :=
    mul_le_mul_of_nonneg_left hbd_34 hC_err_nn
  have h2 : C_const_34 ≤ C_const_34 * (X / (Real.log X) ^ (N + 1)) :=
    le_mul_of_one_le_right hC_34_nn hbd_one
  have h3 : C_const_6 ≤ C_const_6 * (X / (Real.log X) ^ (N + 1)) :=
    le_mul_of_one_le_right hC_6_nn hbd_one
  have h4 : C_term_8b * X ^ (3 / 4 : ℝ) ≤ C_term_8b * (X / (Real.log X) ^ (N + 1)) :=
    mul_le_mul_of_nonneg_left hbd_34 hC_8b_nn
  linarith [hsum_all_le, h1, h2, h3, h4]

private lemma exists_two_mul_abs_betaCoeff_le (N : ℕ) :
    ∃ C_β B_β : ℝ, 0 < C_β ∧ 1 ≤ B_β ∧
      ∀ k : ℕ, max 1 N ≤ k → ∀ n ∈ Finset.Icc (-2 : ℤ) N,
        2 * |betaCoeff k n| ≤ C_β * B_β ^ k / ((k - N).factorial : ℝ) := by
  obtain ⟨C₀, M_c, R_c, hC₀, hM_c, hR_c, hc_bd⟩ := exists_abs_laurentCoeff_le_one_le
  set C_neg1 : ℝ := 4 + 4 * |Real.eulerMascheroniConstant|
  set C_0 : ℝ := 6 * C₀ * R_c ^ 2
  set C_pos : ℝ := 2 * C₀ * R_c ^ (N + 2) + 2 * (N.factorial : ℝ) * C₀ * R_c ^ 2
  set C_β : ℝ := max 2 (max C_neg1 (max C_0 C_pos))
  set B_β : ℝ := 4 * M_c * (1 + R_c)
  have hC_β : 0 < C_β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hB_β : 1 ≤ B_β := by
    have h1 : 1 ≤ 1 + R_c := by linarith
    calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
      _ ≤ 4 * M_c * (1 + R_c) := by gcongr
  refine ⟨C_β, B_β, hC_β, hB_β, fun k hk n hn ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 N).trans hk
  have hkN : N ≤ k := (le_max_right 1 N).trans hk
  have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2_le_B : 2 ≤ B_β := by
    calc (2 : ℝ) ≤ 4 * 1 * 1 := by norm_num
      _ ≤ 4 * M_c * (1 + R_c) := by gcongr; linarith
  have h2M_le_B : 2 * M_c ≤ B_β := by
    calc 2 * M_c ≤ 4 * M_c * 1 := by linarith
      _ ≤ 4 * M_c * (1 + R_c) := by gcongr; linarith
  have hfac_kN_k : (k - N).factorial ≤ k.factorial := Nat.factorial_le (Nat.sub_le k N)
  have hfac_kN_k2 : (k - N).factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
  by_cases hn2 : n = -2
  · subst hn2
    rw [betaCoeff_neg_two, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.abs_cast]
    calc 2 * (2 ^ k / ((k + 2).factorial : ℝ))
        ≤ C_β * (B_β ^ k / ((k - N).factorial : ℝ)) := by gcongr; exact le_max_left _ _
      _ = C_β * B_β ^ k / ((k - N).factorial : ℝ) := by ring
  · by_cases hn1 : n = -1
    · subst hn1
      rw [betaCoeff_neg_one, abs_mul, abs_div, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.abs_cast]
      have hk3 : ((k : ℝ) + 3) ≤ 2 * ((k : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have habs_poly : |-2 - ((k : ℝ) + 2) * ((k : ℝ) - 3) * Real.eulerMascheroniConstant| ≤
          (2 + 2 * |Real.eulerMascheroniConstant|) * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
        have htri :=
          abs_sub (-2 : ℝ) (((k : ℝ) + 2) * ((k : ℝ) - 3) * Real.eulerMascheroniConstant)
        have hprod : |((k : ℝ) + 2) * ((k : ℝ) - 3) * Real.eulerMascheroniConstant| ≤
            ((k : ℝ) + 2) * ((k : ℝ) + 3) * |Real.eulerMascheroniConstant| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith
        have h1 : (2 : ℝ) ≤ 2 * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
        have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 3) * |Real.eulerMascheroniConstant| ≤
            2 * |Real.eulerMascheroniConstant| * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
          calc ((k : ℝ) + 2) * ((k : ℝ) + 3) * |Real.eulerMascheroniConstant|
              ≤ ((k : ℝ) + 2) * (2 * ((k : ℝ) + 1)) * |Real.eulerMascheroniConstant| := by gcongr
            _ = 2 * |Real.eulerMascheroniConstant| * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by ring
        rw [abs_neg, show |(2 : ℝ)| = 2 by norm_num] at htri; linarith
      have hfac_eq :
          ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
      have hC_neg1 : C_neg1 ≤ C_β := (le_max_left _ _).trans (le_max_right _ _)
      calc 2 * (2 ^ k / ((k + 2).factorial : ℝ) *
            |-2 - ((k : ℝ) + 2) * ((k : ℝ) - 3) * Real.eulerMascheroniConstant|)
          ≤ 2 * (2 ^ k / (((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ)) *
              ((2 + 2 * |Real.eulerMascheroniConstant|) * (((k : ℝ) + 2) * ((k : ℝ) + 1)))) := by
            rw [hfac_eq]; gcongr
        _ = C_neg1 * (2 ^ k / (k.factorial : ℝ)) := by
            have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
            have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
            dsimp [C_neg1]; field_simp [h1, h2]; ring
        _ ≤ C_β * (B_β ^ k / ((k - N).factorial : ℝ)) := by gcongr
        _ = C_β * B_β ^ k / ((k - N).factorial : ℝ) := by ring
    · by_cases hn0 : n = 0
      · subst hn0
        rw [betaCoeff_zero, abs_div, abs_mul, abs_pow, abs_of_pos two_pos, Nat.abs_cast]
        have hnum :
            |((k : ℝ) + 2) * ((k : ℝ) + 1) * laurentCoeff k 2 - (k : ℝ) * laurentCoeff k 0 +
              (k : ℝ) * ((k : ℝ) + 2) * laurentCoeff k 1| ≤
            3 * C₀ * R_c ^ 2 * M_c ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
          have hc0 := (hc_bd k hk1 0).trans (by
            simpa only [pow_zero, mul_one] using
              mul_le_mul_of_nonneg_left (one_le_pow₀ hR_c (n := 2))
                (by positivity : 0 ≤ C₀ * M_c ^ k))
          have hc1 := (hc_bd k hk1 1).trans (by
            simpa only [pow_one] using
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR_c (by norm_num : 1 ≤ 2))
                (by positivity : 0 ≤ C₀ * M_c ^ k))
          have hc2 := hc_bd k hk1 2
          have htri := (abs_add_le (((k : ℝ) + 2) * ((k : ℝ) + 1) * laurentCoeff k 2 -
              (k : ℝ) * laurentCoeff k 0) ((k : ℝ) * ((k : ℝ) + 2) * laurentCoeff k 1)).trans
            (add_le_add (abs_sub (((k : ℝ) + 2) * ((k : ℝ) + 1) * laurentCoeff k 2)
              ((k : ℝ) * laurentCoeff k 0)) le_rfl)
          simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 2),
            abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1), Nat.abs_cast] at htri
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hA : ((k : ℝ) + 2) * ((k : ℝ) + 1) * |laurentCoeff k 2| ≤
              C₀ * R_c ^ 2 * M_c ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
            calc ((k : ℝ) + 2) * ((k : ℝ) + 1) * |laurentCoeff k 2|
                ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * (C₀ * M_c ^ k * R_c ^ 2) := by gcongr
              _ = _ := by ring
          have hB : (k : ℝ) * |laurentCoeff k 0| ≤
              C₀ * R_c ^ 2 * M_c ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
            calc (k : ℝ) * |laurentCoeff k 0|
                ≤ (((k : ℝ) + 2) * ((k : ℝ) + 1)) * (C₀ * M_c ^ k * R_c ^ 2) := by
                  refine mul_le_mul ?_ hc0 (abs_nonneg _) (by positivity); nlinarith
              _ = _ := by ring
          have hC : (k : ℝ) * ((k : ℝ) + 2) * |laurentCoeff k 1| ≤
              C₀ * R_c ^ 2 * M_c ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
            calc (k : ℝ) * ((k : ℝ) + 2) * |laurentCoeff k 1|
                ≤ (((k : ℝ) + 2) * ((k : ℝ) + 1)) * (C₀ * M_c ^ k * R_c ^ 2) := by
                  refine mul_le_mul ?_ hc1 (abs_nonneg _) (by positivity); nlinarith
              _ = _ := by ring
          linarith
        have hfac_eq :
            ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
        have hC_0 : C_0 ≤ C_β :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        calc 2 * (2 ^ k * |((k : ℝ) + 2) * ((k : ℝ) + 1) * laurentCoeff k 2 -
                (k : ℝ) * laurentCoeff k 0 + (k : ℝ) * ((k : ℝ) + 2) * laurentCoeff k 1| /
              ((k + 2).factorial : ℝ))
            ≤ 2 * (2 ^ k * (3 * C₀ * R_c ^ 2 * M_c ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1))) /
                (((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ))) := by
              rw [hfac_eq]; gcongr
          _ = C_0 * ((2 * M_c) ^ k / (k.factorial : ℝ)) := by
              have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
              have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
              dsimp [C_0]; rw [mul_pow]; field_simp [h1, h2]; ring
          _ ≤ C_β * (B_β ^ k / ((k - N).factorial : ℝ)) := by gcongr
          _ = C_β * B_β ^ k / ((k - N).factorial : ℝ) := by ring
      · have hn_mem := Finset.mem_Icc.mp hn
        have hn1' : 1 ≤ n := by omega
        let m : ℕ := n.toNat
        have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by omega
        have hmk : m ≤ k := hmN.trans hkN
        have hnm : n = (m : ℤ) := by omega
        rw [hnm, betaCoeff_of_le hm1 hmk]
        have h1 : 2 * (2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ)) ≤
            2 * C₀ * R_c ^ (N + 2) * (B_β ^ k / ((k - N).factorial : ℝ)) := by
          have hfac_km : (k - N).factorial ≤ (k - m).factorial := Nat.factorial_le (by omega)
          have hRm : R_c ^ (m + 2) ≤ R_c ^ (N + 2) := pow_le_pow_right₀ hR_c (by omega)
          calc 2 * (2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ))
              ≤ 2 * (2 ^ k * (C₀ * M_c ^ k * R_c ^ (N + 2)) / ((k - N).factorial : ℝ)) := by
                gcongr; exact (hc_bd k hk1 (m + 2)).trans (by gcongr)
            _ = 2 * C₀ * R_c ^ (N + 2) * ((2 * M_c) ^ k / ((k - N).factorial : ℝ)) := by
                rw [mul_pow]; ring
            _ ≤ 2 * C₀ * R_c ^ (N + 2) * (B_β ^ k / ((k - N).factorial : ℝ)) := by gcongr
        have h2 :
            2 * ((2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
              |∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)|) ≤
            2 * (N.factorial : ℝ) * C₀ * R_c ^ 2 * (B_β ^ k / ((k - N).factorial : ℝ)) := by
          have hsum_j : |∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)| ≤
              C₀ * M_c ^ k * R_c ^ 2 * (1 + R_c) ^ k := by
            calc |∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)|
                ≤ ∑ j ∈ Finset.range m, |(Nat.choose k j : ℝ) * laurentCoeff k (j + 2)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j ∈ Finset.range (k + 1), |(Nat.choose k j : ℝ) * laurentCoeff k (j + 2)| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                    fun _ _ _ ↦ abs_nonneg _
              _ ≤ ∑ j ∈ Finset.range (k + 1),
                    (Nat.choose k j : ℝ) * (C₀ * M_c ^ k * R_c ^ (j + 2)) :=
                  Finset.sum_le_sum fun j _ ↦ by
                    rw [abs_mul, Nat.abs_cast]
                    exact mul_le_mul_of_nonneg_left (hc_bd k hk1 (j + 2)) (Nat.cast_nonneg _)
              _ = C₀ * M_c ^ k * R_c ^ 2 * ∑ j ∈ Finset.range (k + 1),
                    (Nat.choose k j : ℝ) * R_c ^ j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
              _ = C₀ * M_c ^ k * R_c ^ 2 * (1 + R_c) ^ k := by
                  congr 1; rw [add_comm 1 R_c, add_pow]
                  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
          have hfac_k1 : ((k - 1).factorial : ℝ)⁻¹ ≤ (2 : ℝ) ^ k / ((k - N).factorial : ℝ) := by
            have hk_eq : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
              exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
            have h1 : ((k - 1).factorial : ℝ)⁻¹ = (k : ℝ) / (k.factorial : ℝ) := by
              rw [← hk_eq, div_mul_cancel_left₀ (by positivity)]
            rw [h1]; gcongr
          have hm_fac : ((m - 1).factorial : ℝ) ≤ (N.factorial : ℝ) :=
            Nat.cast_le.mpr (Nat.factorial_le (by omega))
          calc 2 * ((2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
                |∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)|)
              ≤ 2 * (2 ^ k * (N.factorial : ℝ) * (2 ^ k / ((k - N).factorial : ℝ)) *
                  (C₀ * M_c ^ k * R_c ^ 2 * (1 + R_c) ^ k)) := by
                rw [div_eq_mul_inv]; gcongr
            _ = 2 * (N.factorial : ℝ) * C₀ * R_c ^ 2 * (B_β ^ k / ((k - N).factorial : ℝ)) := by
                dsimp [B_β]; rw [mul_pow, mul_pow, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by
                  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]]; ring
        have hC_pos : C_pos ≤ C_β :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have htri : 2 * |2 ^ k * laurentCoeff k (m + 2) / ((k - m).factorial : ℝ) +
              2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ) *
                ∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)| ≤
            2 * (2 ^ k * |laurentCoeff k (m + 2)| / ((k - m).factorial : ℝ)) +
              2 * ((2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
                |∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)|) := by
          have hadd := abs_add_le (2 ^ k * laurentCoeff k (m + 2) / ((k - m).factorial : ℝ))
            (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ) *
              ∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2))
          rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.abs_cast,
            abs_mul, abs_of_nonneg
              (by positivity : 0 ≤ 2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ))]
            at hadd; linarith
        calc 2 * |2 ^ k * laurentCoeff k (m + 2) / ((k - m).factorial : ℝ) +
                2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ) *
                  ∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)|
            ≤ C_pos * (B_β ^ k / ((k - N).factorial : ℝ)) := by dsimp [C_pos]; linarith
          _ ≤ C_β * (B_β ^ k / ((k - N).factorial : ℝ)) := by gcongr
          _ = C_β * B_β ^ k / ((k - N).factorial : ℝ) := by ring

private lemma sum_betaCoeff_tail_isBigO {A : ℝ} (_hA : 0 ≤ A) (N : ℕ) :
    (fun X : ℝ ↦
      X * ((∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * betaCoeff k (-2)) * (Real.log X) ^ 2 +
        (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * betaCoeff k (-1)) * Real.log X +
        (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * betaCoeff k 0) + ∑ n ∈ Finset.Icc 1 N,
          (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * betaCoeff k (n : ℤ)) /
            (Real.log X) ^ n) -
      mainAsympAtX N X) =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
  obtain ⟨C_β, B_β, hC_β, hB_β, hβ_bd⟩ := exists_two_mul_abs_betaCoeff_le N
  set C_tail : ℝ := C_β * (4 * B_β) ^ N * Real.exp (4 * B_β)
  have hC_tail : 0 ≤ C_tail := by positivity
  refine IsBigO.of_bound (((N : ℝ) + 3) * C_tail) ?_
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with X hX16
  have hX4 : 4 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hL1 : 1 < Real.log X := by
    have he : Real.exp 1 < X :=
      lt_of_lt_of_le (Real.exp_one_lt_d9.trans_le (by norm_num : (2.7182818286 : ℝ) ≤ 4)) hX4
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  have hL0 : 0 < Real.log X := zero_lt_one.trans hL1
  have hll : 1 < Real.log (Real.log X) := one_lt_log_log_of_sixteen_le hX16
  set K₁ : ℕ := cutoffK1Param A N X
  have hK₁_ge : N + 6 ≤ K₁ := by
    have h1 : ((N : ℝ) + 6) < (K₁ : ℝ) := by
      have h2 := log_log_mul_le_cutoffK1Param A N X; nlinarith
    exact_mod_cast h1.le
  have h14_le : (1 / 4 : ℝ) ^ K₁ ≤ 1 / (Real.log X) ^ (N + 6) :=
    inv_four_pow_cutoffK1Param_le A N hX4
  have htail_n : ∀ n ∈ Finset.Icc (-2 : ℤ) N,
      |(∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k n) - alphaCoeff n| ≤
        C_tail / (Real.log X) ^ (N + 6) := fun n hn ↦ by
    have hsum_b := summable_two_mul_betaCoeff n
    have hsplit_alpha :
        alphaCoeff n = (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k n) +
          ∑' m : ℕ, 2 * betaCoeff (K₁ + 1 + m) n := by
      rw [alphaCoeff_def, ← hsum_b.sum_add_tsum_nat_add K₁]; congr 1
      · refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
            by rw [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ rfl)
      · exact tsum_congr fun m ↦ by congr 2; omega
    have hgeom : HasSum (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) ((1 - (1 / 4 : ℝ))⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmaj : HasSum (fun m : ℕ ↦ C_tail * (1 / 4 : ℝ) ^ (K₁ + 1 + m))
        (C_tail * (1 / 4 : ℝ) ^ (K₁ + 1) * (4 / 3 : ℝ)) := by
      have h1 := (hgeom.mul_left (C_tail * (1 / 4 : ℝ) ^ (K₁ + 1)))
      rw [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num] at h1
      refine h1.congr_fun fun m ↦ ?_; rw [pow_add]; ring
    have hterm_le : ∀ m : ℕ,
        2 * |betaCoeff (K₁ + 1 + m) n| ≤ C_tail * (1 / 4 : ℝ) ^ (K₁ + 1 + m) := fun m ↦ by
      have hk_ge : max 1 N ≤ K₁ + 1 + m := by omega
      set d : ℕ := K₁ + 1 + m - N
      have hsub : K₁ + 1 + m = N + d := by omega
      have hexp : (4 * B_β) ^ d / (d.factorial : ℝ) ≤ Real.exp (4 * B_β) :=
        Real.pow_div_factorial_le_exp (4 * B_β) (by positivity) _
      have hfac_div : B_β ^ (K₁ + 1 + m) / (d.factorial : ℝ) ≤
          (4 * B_β) ^ N * Real.exp (4 * B_β) * (1 / 4 : ℝ) ^ (K₁ + 1 + m) := by
        have h4pow : (1 / 4 : ℝ) ^ d = 4 ^ N * (1 / 4 : ℝ) ^ (K₁ + 1 + m) := by
          rw [hsub, pow_add, ← mul_assoc, ← mul_pow]; norm_num
        calc B_β ^ (K₁ + 1 + m) / (d.factorial : ℝ)
            = B_β ^ N * (B_β ^ d / (d.factorial : ℝ)) := by rw [hsub, pow_add]; ring
          _ = B_β ^ N * ((4 * B_β) ^ d / (d.factorial : ℝ) * (1 / 4 : ℝ) ^ d) := by
              have h41 : (4 : ℝ) ^ d * (1 / 4 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
              rw [mul_pow, div_mul_eq_mul_div,
                show 4 ^ d * B_β ^ d * (1 / 4 : ℝ) ^ d = B_β ^ d * (4 ^ d * (1 / 4 : ℝ) ^ d) by
                  ring, h41, mul_one]
          _ ≤ B_β ^ N * (Real.exp (4 * B_β) * (1 / 4 : ℝ) ^ d) := by gcongr
          _ = (4 * B_β) ^ N * Real.exp (4 * B_β) * (1 / 4 : ℝ) ^ (K₁ + 1 + m) := by
              rw [h4pow, mul_pow]; ring
      calc 2 * |betaCoeff (K₁ + 1 + m) n|
          ≤ C_β * B_β ^ (K₁ + 1 + m) / (d.factorial : ℝ) :=
            hβ_bd (K₁ + 1 + m) hk_ge n hn
        _ = C_β * (B_β ^ (K₁ + 1 + m) / (d.factorial : ℝ)) := by ring
        _ ≤ C_β * ((4 * B_β) ^ N * Real.exp (4 * B_β) * (1 / 4 : ℝ) ^ (K₁ + 1 + m)) := by gcongr
        _ = C_tail * (1 / 4 : ℝ) ^ (K₁ + 1 + m) := by dsimp [C_tail]; ring
    have hshift_sum : Summable (fun m : ℕ ↦ 2 * betaCoeff (K₁ + 1 + m) n) :=
      ((summable_nat_add_iff K₁).mpr hsum_b).congr fun m ↦ by congr 2; omega
    calc |(∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k n) - alphaCoeff n|
        = |∑' m : ℕ, 2 * betaCoeff (K₁ + 1 + m) n| := by
          rw [hsplit_alpha, sub_add_cancel_left, abs_neg]
      _ ≤ ∑' m : ℕ, ‖2 * betaCoeff (K₁ + 1 + m) n‖ := norm_tsum_le_tsum_norm hshift_sum.norm
      _ = ∑' m : ℕ, 2 * |betaCoeff (K₁ + 1 + m) n| := tsum_congr fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ C_tail * (1 / 4 : ℝ) ^ (K₁ + 1) * (4 / 3 : ℝ) :=
          ((hshift_sum.norm.congr fun m ↦ by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]).tsum_le_tsum hterm_le
            hmaj.summable).trans_eq hmaj.tsum_eq
      _ ≤ C_tail * (1 / 4 : ℝ) ^ K₁ := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) K₁]
      _ ≤ C_tail * (1 / (Real.log X) ^ (N + 6)) := mul_le_mul_of_nonneg_left h14_le hC_tail
      _ = C_tail / (Real.log X) ^ (N + 6) := by ring
  let d : ℤ → ℝ := fun n ↦ (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k n) - alphaCoeff n
  have hdiff_eq :
      X * ((∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (-2)) * (Real.log X) ^ 2 +
          (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (-1)) * Real.log X +
          (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k 0) +
          ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (n : ℤ)) /
            (Real.log X) ^ n) - mainAsympAtX N X =
      X * (d (-2) * (Real.log X) ^ 2 + d (-1) * Real.log X + d 0 +
        ∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n) := by
    rw [mainAsympAtX_def, ← mul_sub]; congr 1
    simp only [d, sub_div, Finset.sum_sub_distrib]; ring
  have hd2 : |d (-2)| ≤ C_tail / (Real.log X) ^ (N + 6) := htail_n (-2) (by simp)
  have hd1 : |d (-1)| ≤ C_tail / (Real.log X) ^ (N + 6) := htail_n (-1) (by simp)
  have hd0 : |d 0| ≤ C_tail / (Real.log X) ^ (N + 6) := htail_n 0 (by simp)
  have hd_pos : |∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n| ≤
      (N : ℝ) * (C_tail / (Real.log X) ^ (N + 6)) * (Real.log X) ^ 2 := by
    calc |∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n|
        ≤ ∑ n ∈ Finset.Icc 1 N, |d (n : ℤ)| / (Real.log X) ^ n := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
          rw [abs_div, abs_of_pos (pow_pos hL0 n)]
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, C_tail / (Real.log X) ^ (N + 6) * (Real.log X) ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hdn := htail_n (n : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by
            exact_mod_cast (Finset.mem_Icc.mp hn).2⟩)
          have hpow1 : (1 : ℝ) ≤ (Real.log X) ^ n := one_le_pow₀ hL1.le
          have hpow2 : (1 : ℝ) ≤ (Real.log X) ^ 2 := one_le_pow₀ hL1.le
          calc |d (n : ℤ)| / (Real.log X) ^ n
              ≤ |d (n : ℤ)| := div_le_self (abs_nonneg _) hpow1
            _ ≤ C_tail / (Real.log X) ^ (N + 6) := hdn
            _ ≤ C_tail / (Real.log X) ^ (N + 6) * (Real.log X) ^ 2 :=
                le_mul_of_one_le_right (by positivity) hpow2
      _ = ((Finset.Icc 1 N).card : ℝ) * (C_tail / (Real.log X) ^ (N + 6) * (Real.log X) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * (C_tail / (Real.log X) ^ (N + 6)) * (Real.log X) ^ 2 := by
          rw [Nat.card_Icc]; push_cast; ring
  have hlog_red : (Real.log X) ^ 2 / (Real.log X) ^ (N + 6) ≤ 1 / (Real.log X) ^ (N + 1) := by
    have hpow : (Real.log X) ^ (N + 1) * (Real.log X) ^ 2 ≤ (Real.log X) ^ (N + 6) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL1.le (by omega)
    rw [div_le_div_iff₀ (pow_pos hL0 (N + 6)) (pow_pos hL0 (N + 1)), one_mul, mul_comm]
    exact hpow
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hdiff_eq, abs_mul, abs_of_pos hX_pos]
  have htri : |d (-2) * (Real.log X) ^ 2 + d (-1) * Real.log X + d 0 +
        ∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n| ≤
      |d (-2)| * (Real.log X) ^ 2 + |d (-1)| * Real.log X + |d 0| +
        |∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n| := by
    have h1 := abs_add_le (d (-2) * (Real.log X) ^ 2 + d (-1) * Real.log X + d 0)
      (∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n)
    have h2 := abs_add_le (d (-2) * (Real.log X) ^ 2 + d (-1) * Real.log X) (d 0)
    have h3 := abs_add_le (d (-2) * (Real.log X) ^ 2) (d (-1) * Real.log X)
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hL0), abs_of_pos hL0] at h3; linarith
  have hsum_terms :
      |d (-2)| * (Real.log X) ^ 2 + |d (-1)| * Real.log X + |d 0| +
        |∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n| ≤
      ((N : ℝ) + 3) * C_tail * ((Real.log X) ^ 2 / (Real.log X) ^ (N + 6)) := by
    have hL_le_sq : Real.log X ≤ (Real.log X) ^ 2 := by nlinarith
    have h1_le_sq : 1 ≤ (Real.log X) ^ 2 := one_le_pow₀ hL1.le
    have hd1' : |d (-1)| * Real.log X ≤ (C_tail / (Real.log X) ^ (N + 6)) * (Real.log X) ^ 2 :=
      mul_le_mul hd1 hL_le_sq hL0.le (by positivity)
    have hd0' : |d 0| ≤ C_tail / (Real.log X) ^ (N + 6) * (Real.log X) ^ 2 :=
      hd0.trans (le_mul_of_one_le_right (by positivity) h1_le_sq)
    calc |d (-2)| * (Real.log X) ^ 2 + |d (-1)| * Real.log X + |d 0| +
            |∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n|
        ≤ (C_tail / (Real.log X) ^ (N + 6)) * (Real.log X) ^ 2 +
            (C_tail / (Real.log X) ^ (N + 6)) * (Real.log X) ^ 2 +
            (C_tail / (Real.log X) ^ (N + 6)) * (Real.log X) ^ 2 +
            (N : ℝ) * (C_tail / (Real.log X) ^ (N + 6)) * (Real.log X) ^ 2 :=
          add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd2 (sq_nonneg _))
            hd1') hd0') hd_pos
      _ = ((N : ℝ) + 3) * C_tail * ((Real.log X) ^ 2 / (Real.log X) ^ (N + 6)) := by ring
  calc X * |d (-2) * (Real.log X) ^ 2 + d (-1) * Real.log X + d 0 +
          ∑ n ∈ Finset.Icc 1 N, d (n : ℤ) / (Real.log X) ^ n|
      ≤ X * (((N : ℝ) + 3) * C_tail * ((Real.log X) ^ 2 / (Real.log X) ^ (N + 6))) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum_terms) hX_pos.le
    _ ≤ X * (((N : ℝ) + 3) * C_tail * (1 / (Real.log X) ^ (N + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_red (by positivity)) hX_pos.le
    _ = ((N : ℝ) + 3) * C_tail * (X / (Real.log X) ^ (N + 1)) := by ring

private lemma sum_two_discreteJk_param_atTop (hRH : RiemannHypothesis) {A : ℝ} (hA : 0 ≤ A)
    (N : ℕ) :
    (fun X : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * discreteJk k X) - mainAsympAtX N X) =O[atTop]
      fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
  have h1 :
      (fun X : ℝ ↦
        (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * discreteJk k X) -
        X * ((∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * betaCoeff k (-2)) * (Real.log X) ^ 2 +
          (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * betaCoeff k (-1)) * Real.log X +
          (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * betaCoeff k 0) + ∑ n ∈ Finset.Icc 1 N,
            (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X), 2 * betaCoeff k (n : ℤ)) /
              (Real.log X) ^ n)) =O[atTop]
        fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
    refine IsBigO.trans ?_ (sum_partialSummation_remainder_isBigO hRH hA N)
    refine IsBigO.of_bound 1 ?_
    filter_upwards with X
    set K₁ : ℕ := cutoffK1Param A N X
    have hrew :
        (∑ k ∈ Finset.Icc 1 K₁, 2 * discreteJk k X) -
          X * ((∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (-2)) * (Real.log X) ^ 2 +
            (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (-1)) * Real.log X +
            (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k 0) +
            ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (n : ℤ)) /
              (Real.log X) ^ n) = ∑ k ∈ Finset.Icc 1 K₁,
          2 * (2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k -
            X * (betaFromCoeffs k (laurentCoeff k) (-2) * (Real.log X) ^ 2 +
              betaFromCoeffs k (laurentCoeff k) (-1) * Real.log X +
              betaFromCoeffs k (laurentCoeff k) 0 + ∑ n ∈ Finset.Icc 1 N,
                betaFromCoeffs k (laurentCoeff k) (n : ℤ) / (Real.log X) ^ n)) := by
      have hcomm :
          ∑ n ∈ Finset.Icc 1 N,
            (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (n : ℤ)) / (Real.log X) ^ n =
            ∑ k ∈ Finset.Icc 1 K₁,
              2 * ∑ n ∈ Finset.Icc 1 N, betaCoeff k (n : ℤ) / (Real.log X) ^ n := by
        simp only [Finset.sum_div]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hterm : ∀ k ∈ Finset.Icc 1 K₁,
          2 * (2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k -
            X * (betaFromCoeffs k (laurentCoeff k) (-2) * (Real.log X) ^ 2 +
              betaFromCoeffs k (laurentCoeff k) (-1) * Real.log X +
              betaFromCoeffs k (laurentCoeff k) 0 + ∑ n ∈ Finset.Icc 1 N,
                betaFromCoeffs k (laurentCoeff k) (n : ℤ) / (Real.log X) ^ n)) =
          2 * discreteJk k X -
            X * ((2 * betaCoeff k (-2)) * (Real.log X) ^ 2 +
              (2 * betaCoeff k (-1)) * Real.log X + (2 * betaCoeff k 0) +
              2 * ∑ n ∈ Finset.Icc 1 N, betaCoeff k (n : ℤ) / (Real.log X) ^ n) := fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        simp only [discreteJk_def, betaFromCoeffs_laurentCoeff_eq_betaCoeff hk1]; ring
      have hX_split :
          ∑ k ∈ Finset.Icc 1 K₁, X * ((2 * betaCoeff k (-2)) * (Real.log X) ^ 2 +
              (2 * betaCoeff k (-1)) * Real.log X + (2 * betaCoeff k 0) +
              2 * ∑ n ∈ Finset.Icc 1 N, betaCoeff k (n : ℤ) / (Real.log X) ^ n) =
            X * ((∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (-2)) * (Real.log X) ^ 2 +
              (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (-1)) * Real.log X +
              (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k 0) +
              ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc 1 K₁, 2 * betaCoeff k (n : ℤ)) /
                (Real.log X) ^ n) := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, hcomm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hX_split]
    rw [hrew, Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  exact (h1.add (sum_betaCoeff_tail_isBigO hA N)).congr_left fun X ↦ by ring

/-- Under `RiemannHypothesis`, for every `N : ℕ`, the sum of `2 * discreteJk k (T / (2 * π))`
over `1 ≤ k ≤ cutoffK1 N (T / (2 * π))` matches `mainAsymp N T` up to
`O_N(T / (log (T / (2 * π))) ^ (N + 1))`. -/
theorem sum_two_discreteJk_asymp_of_rh (hRH : RiemannHypothesis) (N : ℕ) :
    (fun T : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (cutoffK1 N (T / (2 * Real.pi))),
        2 * discreteJk k (T / (2 * Real.pi))) - mainAsymp N T)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) := by
  simpa only [cutoffK1_def, mainAsymp_eq_atX] using
    isBigO_comp_div_two_pi N (sum_two_discreteJk_param_atTop hRH rankinConstA_pos.le N)

/-- Asymptotic expansion of `∑_{k ≤ cutoffK1} 2 * discreteJk k (T / (2 * π))` via
`RiemannZeta.riemannHypothesis`. -/
theorem sum_two_discreteJk_asymp (N : ℕ) :
    (fun T : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (cutoffK1 N (T / (2 * Real.pi))),
        2 * discreteJk k (T / (2 * Real.pi))) - mainAsymp N T)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  sum_two_discreteJk_asymp_of_rh RiemannZeta.riemannHypothesis N

/-- Under `RiemannHypothesis`, parameterized `atTop` asymptotic for `discreteJkFrom` summed up
to `cutoffK1Param A N X`. -/
theorem sum_two_discreteJkFrom_cutoff_param_atTop_of_rh (hRH : RiemannHypothesis) {A : ℝ}
    (hA : 0 ≤ A) (N : ℕ) :
    (fun X : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X),
        2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X) - mainAsympAtX N X)
      =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
  refine ((sum_two_discreteJk_param_atTop hRH hA N).sub
    (sum_two_discreteJk_sub_discreteJkFrom_isBigO hA N)).congr_left fun X ↦ ?_
  rw [sub_right_comm, ← Finset.sum_sub_distrib]
  have hterm : ∀ k,
      2 * discreteJk k X - 2 * (discreteJk k X - discreteJkFrom k (X ^ (1 / 4 : ℝ)) X) =
        2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X := fun k ↦ by ring
  simp only [hterm]

/-- Parameterized `atTop` asymptotic for `discreteJkFrom` summed up to `cutoffK1Param A N X`
via `RiemannZeta.riemannHypothesis`. -/
theorem sum_two_discreteJkFrom_cutoff_param_atTop {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    (fun X : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X),
        2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X) - mainAsympAtX N X)
      =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) :=
  sum_two_discreteJkFrom_cutoff_param_atTop_of_rh RiemannZeta.riemannHypothesis hA N

/-- Under `RiemannHypothesis`, for every `N : ℕ`, the sum of
`2 * discreteJkFrom k ((T / (2 * π)) ^ (1 / 4)) (T / (2 * π))` over
`1 ≤ k ≤ cutoffK1 N (T / (2 * π))` matches `mainAsymp N T` up to
`O_N(T / (log (T / (2 * π))) ^ (N + 1))`. -/
theorem sum_two_discreteJkFrom_cutoff_asymp_of_rh (hRH : RiemannHypothesis) (N : ℕ) :
    (fun T : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (cutoffK1 N (T / (2 * Real.pi))),
        2 * discreteJkFrom k ((T / (2 * Real.pi)) ^ (1 / 4 : ℝ)) (T / (2 * Real.pi))) -
        mainAsymp N T)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) := by
  simpa only [cutoffK1_def, mainAsymp_eq_atX] using isBigO_comp_div_two_pi N
    (sum_two_discreteJkFrom_cutoff_param_atTop_of_rh hRH rankinConstA_pos.le N)

/-- Asymptotic expansion of `∑_{k ≤ cutoffK1} 2 * discreteJkFrom` at scale `T / (2 * π)` via
`RiemannZeta.riemannHypothesis`. -/
theorem sum_two_discreteJkFrom_cutoff_asymp (N : ℕ) :
    (fun T : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (cutoffK1 N (T / (2 * Real.pi))),
        2 * discreteJkFrom k ((T / (2 * Real.pi)) ^ (1 / 4 : ℝ)) (T / (2 * Real.pi))) -
        mainAsymp N T)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  sum_two_discreteJkFrom_cutoff_asymp_of_rh RiemannZeta.riemannHypothesis N

/-- **Master summed asymptotic expansion for `discreteJkFrom` up to arbitrary `K₂` (`≥ K₁`)**:
under `RiemannHypothesis`, for any `A ≥ rankinConstA`, `N : ℕ`, and `K₂ : ℝ → ℕ` satisfying
`cutoffK1Param A N X ≤ K₂ X` eventually as `X → ∞`, the sum of
`2 * discreteJkFrom k (X ^ (1 / 4)) X` over `1 ≤ k ≤ K₂ X` equals
`mainAsympAtX N X + O_N(X / (log X) ^ (N + 1))`. -/
theorem sum_two_discreteJkFrom_param_atTop_of_rh (hRH : RiemannHypothesis) {A : ℝ}
    (hA : rankinConstA ≤ A) (N : ℕ) {K₂ : ℝ → ℕ}
    (hK₂ : ∀ᶠ X : ℝ in atTop, cutoffK1Param A N X ≤ K₂ X) :
    (fun X : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (K₂ X), 2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X) -
        mainAsympAtX N X)
      =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
  obtain ⟨C₂, hC₂, htail⟩ := discreteJkFrom_rankin_tail_param_le hA
  have hA_nn : 0 ≤ A := rankinConstA_pos.le.trans hA
  have htail_O :
      (fun X : ℝ ↦
        ∑ k ∈ Finset.Ioc (cutoffK1Param A N X) (K₂ X),
          2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X)
        =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
    refine IsBigO.of_bound C₂ ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with X hX4
    have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
    have hnn : 0 ≤ ∑ k ∈ Finset.Ioc (cutoffK1Param A N X) (K₂ X),
        2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg zero_le_two (discreteJkFrom_nonneg k _ _)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (htail N (K₂ X) hX4).trans_eq (mul_div_assoc _ _ _)
  refine ((sum_two_discreteJkFrom_cutoff_param_atTop_of_rh hRH hA_nn N).add htail_O).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hK₂] with X hK
  have hunion : Finset.Icc 1 (K₂ X) =
      Finset.Icc 1 (cutoffK1Param A N X) ∪ Finset.Ioc (cutoffK1Param A N X) (K₂ X) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (cutoffK1Param A N X))
      (Finset.Ioc (cutoffK1Param A N X) (K₂ X)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [hunion, Finset.sum_union hdisj]; ring

/-- Master summed asymptotic expansion for `discreteJkFrom` up to arbitrary `K₂` (`≥ K₁`) via
`RiemannZeta.riemannHypothesis`. -/
theorem sum_two_discreteJkFrom_param_atTop {A : ℝ} (hA : rankinConstA ≤ A) (N : ℕ) {K₂ : ℝ → ℕ}
    (hK₂ : ∀ᶠ X : ℝ in atTop, cutoffK1Param A N X ≤ K₂ X) :
    (fun X : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (K₂ X), 2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X) -
        mainAsympAtX N X)
      =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) :=
  sum_two_discreteJkFrom_param_atTop_of_rh RiemannZeta.riemannHypothesis hA N hK₂

/-- **Master summed asymptotic expansion for `discreteJkFrom` (`T / (2 * π)` scale)**:
under `RiemannHypothesis`, for any `N : ℕ` and any upper summation cutoff `K₂ : ℝ → ℕ` with
`cutoffK1 N (T / (2 * π)) ≤ K₂ T` eventually as `T → ∞`,
`∑ k ∈ Finset.Icc 1 (K₂ T), 2 * discreteJkFrom k ((T / (2 * π)) ^ (1 / 4)) (T / (2 * π)) -
  mainAsymp N T =O[atTop] (fun T ↦ T / (log (T / (2 * π))) ^ (N + 1))`. -/
theorem sum_two_discreteJkFrom_asymp_of_rh (hRH : RiemannHypothesis) (N : ℕ) {K₂ : ℝ → ℕ}
    (hK₂ : ∀ᶠ T : ℝ in atTop, cutoffK1 N (T / (2 * Real.pi)) ≤ K₂ T) :
    (fun T : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (K₂ T),
        2 * discreteJkFrom k ((T / (2 * Real.pi)) ^ (1 / 4 : ℝ)) (T / (2 * Real.pi))) -
        mainAsymp N T)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hK₂' : ∀ᶠ X : ℝ in atTop, cutoffK1Param rankinConstA N X ≤ K₂ (2 * Real.pi * X) := by
    have htend : Tendsto (fun X : ℝ ↦ 2 * Real.pi * X) atTop atTop :=
      tendsto_id.const_mul_atTop h2pi
    filter_upwards [htend.eventually hK₂] with X hX
    have hdiv : 2 * Real.pi * X / (2 * Real.pi) = X := by field_simp [h2pi.ne']
    rwa [hdiv, cutoffK1_def] at hX
  have hX := isBigO_comp_div_two_pi N
    (sum_two_discreteJkFrom_param_atTop_of_rh hRH le_rfl N hK₂')
  refine hX.congr' ?_ EventuallyEq.rfl
  filter_upwards with T
  have hmul : 2 * Real.pi * (T / (2 * Real.pi)) = T := by field_simp [h2pi.ne']
  simp only [hmul, mainAsymp_eq_atX]

/-- Master summed asymptotic expansion for `discreteJkFrom` (`T / (2 * π)` scale) via
`RiemannZeta.riemannHypothesis`. -/
theorem sum_two_discreteJkFrom_asymp (N : ℕ) {K₂ : ℝ → ℕ}
    (hK₂ : ∀ᶠ T : ℝ in atTop, cutoffK1 N (T / (2 * Real.pi)) ≤ K₂ T) :
    (fun T : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (K₂ T),
        2 * discreteJkFrom k ((T / (2 * Real.pi)) ^ (1 / 4 : ℝ)) (T / (2 * Real.pi))) -
        mainAsymp N T)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  sum_two_discreteJkFrom_asymp_of_rh RiemannZeta.riemannHypothesis N hK₂

/-- **Infinite-series form of the master summed asymptotic for `discreteJkFrom`**:
under `RiemannHypothesis`, for every `N : ℕ`,
`∑' k : ℕ, 2 * discreteJkFrom (k + 1) ((T / (2 * π)) ^ (1 / 4)) (T / (2 * π)) - mainAsymp N T =
  O_N(T / (log (T / (2 * π))) ^ (N + 1))`. -/
theorem tsum_two_discreteJkFrom_asymp_of_rh (hRH : RiemannHypothesis) (N : ℕ) :
    (fun T : ℝ ↦
      (∑' k : ℕ,
        2 * discreteJkFrom (k + 1) ((T / (2 * Real.pi)) ^ (1 / 4 : ℝ)) (T / (2 * Real.pi))) -
        mainAsymp N T)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) := by
  let K₂ : ℝ → ℕ := fun T ↦
    max (cutoffK1 N (T / (2 * Real.pi))) (Nat.log 2 ⌊T / (2 * Real.pi)⌋₊ + 1)
  have hK₂ : ∀ᶠ T : ℝ in atTop, cutoffK1 N (T / (2 * Real.pi)) ≤ K₂ T :=
    Eventually.of_forall fun T ↦ le_max_left _ _
  refine (sum_two_discreteJkFrom_asymp_of_rh hRH N hK₂).congr' ?_ EventuallyEq.rfl
  filter_upwards with T
  set X : ℝ := T / (2 * Real.pi)
  have hvanish : ∀ k : ℕ, k ∉ Finset.range (K₂ T) →
      2 * discreteJkFrom (k + 1) (X ^ (1 / 4 : ℝ)) X = 0 := fun k hk ↦ by
    have hk_ge : K₂ T ≤ k := by simpa [Finset.mem_range] using hk
    have hlog_lt : ⌊X⌋₊ < 2 ^ (Nat.log 2 ⌊X⌋₊ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊X⌋₊
    have hpow_le : 2 ^ (Nat.log 2 ⌊X⌋₊ + 1) ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by norm_num) ((le_max_right _ _).trans (hk_ge.trans (Nat.le_succ k)))
    rw [discreteJkFrom_eq_zero_of_floor_lt_two_pow (hlog_lt.trans_le hpow_le), mul_zero]
  rw [tsum_eq_sum hvanish]
  have hbij :
      ∑ k ∈ Finset.range (K₂ T), 2 * discreteJkFrom (k + 1) (X ^ (1 / 4 : ℝ)) X =
        ∑ k ∈ Finset.Icc 1 (K₂ T), 2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]

/-- Infinite-series form of the master summed asymptotic for `discreteJkFrom` via
`RiemannZeta.riemannHypothesis`. -/
theorem tsum_two_discreteJkFrom_asymp (N : ℕ) :
    (fun T : ℝ ↦
      (∑' k : ℕ,
        2 * discreteJkFrom (k + 1) ((T / (2 * Real.pi)) ^ (1 / 4 : ℝ)) (T / (2 * Real.pi))) -
        mainAsymp N T)
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  tsum_two_discreteJkFrom_asymp_of_rh RiemannZeta.riemannHypothesis N

end Papers.arxiv_2411_05573
