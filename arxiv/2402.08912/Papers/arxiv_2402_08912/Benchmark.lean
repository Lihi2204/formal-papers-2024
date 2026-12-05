module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.MainResults

import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Section 6 Benchmark Supercloseness and Non-Vacuity Instantiations

This module instantiates the main DDG supercloseness theorems of `MainResults.lean` on the concrete
Section 6 benchmark operator `-ε w'' + (3 - x) w' + w = f` (`benchmarkConvection`,
`benchmarkReaction`, Section 6, `lines 1323–1330` of
`main.tex`) under standard Lean axioms. It covers both the general
smooth source setting and the non-degenerate
constant source `f = 1`, linear (`k = 1`, `β_1 = 0`, `κ₀ = 64`) and higher-order (`k ≥ 2`,
`β_1 = 1 / (2 k^2 + 2 k)`) parameter regimes, as well as explicit joint inhabitation of all
hypotheses at the numerical-table parameters (`ε = 10⁻⁸`, even `8 ≤ N ≤ 512`, `1 ≤ k ≤ 4`,
`θ = 2 / 3`).

## Main declarations

- `Papers.arxiv_2402_08912.benchmark_supercloseness_thm3`,
  `Papers.arxiv_2402_08912.benchmark_supercloseness_thm4`: Section 6 specializations of the
  order-`(k + 1/2)` and order-`(k + 1)` supercloseness theorems for any smooth source `f`.
- `Papers.arxiv_2402_08912.benchmark_supercloseness_thm4_constSource`,
  `Papers.arxiv_2402_08912.benchmark_supercloseness_thm4_highOrder`,
  `Papers.arxiv_2402_08912.benchmark_supercloseness_thm4_linear`: non-degenerate `f = 1`
  instantiations matching the Section 6 parameter choices (`α = 2`, `γ = 3 / 2`, `θ = 2 / 3`,
  `σ = k + 2`).
- `Papers.arxiv_2402_08912.shishkinTau_benchmark_table_le_half`,
  `Papers.arxiv_2402_08912.benchmark_nonvacuity_thm4_linear`,
  `Papers.arxiv_2402_08912.benchmark_nonvacuity_thm4_highOrder`,
  `Papers.arxiv_2402_08912.benchmark_nonvacuity_thm3`: explicit joint non-vacuity checks at
  the Section 6 Table 1 regime (`ε = 10⁻⁸`, even `8 ≤ N ≤ 512`, `1 ≤ k ≤ 4`).

## Source correspondence

- Section 6 (`Table 1`, `lines 1321–1428`).

## Formalization notes

- Consistent with `DDGScheme.lean`, `FluxAdmissibility.lean`, `MainResults.lean`, and
  `ErrataCounterexamples.lean`, `penaltyScheduleThm4` retains a uniform transition weight `κ₀` (and
  `64 = 4 * ddgFluxBoundConst 1 0` when `k = 1`, `β_1 = 0`), and the benchmark source avoids the
  exponentially blowing-up literal `+` exponent sign in `wLit` (`lines 1333–1335`).
-/

public section

namespace Papers.arxiv_2402_08912

open scoped ContDiff

/-! ### 1. General Smooth-Source Benchmark Supercloseness -/

section SmoothBenchmark

/-- Benchmark specialization of the end-to-end order-`(k + 1/2)` supercloseness theorem for
`-ε w'' + (3 - x) w' + w = f` with `α = 2`, `γ = 3 / 2`, and `penaltyScheduleThm3 ε κ₀ N`. -/
theorem benchmark_supercloseness_thm3
    {σ θ C_ε κ₀ β1 : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hCε : 0 < C_ε)
    (hκ : max 1 C_ε * (4 * ddgFluxBoundConst k β1) ≤ κ₀) :
    ∃ C > 0, ∀ {ε : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε),
      ε * (N : ℝ) ≤ C_ε → ∀ (hτ : shishkinTau ε 2 σ N ≤ 1 / 2),
      let P := shishkinMesh ε 2 σ N hN hEven hε (by norm_num)
        (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]) hτ
      (∃ w : ℝ → ℝ,
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction f w) ∧
      (∃! wh : dgSpace P k,
        IsDDGSolution P k ε benchmarkConvection benchmarkReaction f
          (penaltyScheduleThm3 ε κ₀ N) β1 θ wh) ∧
      ∀ {w : ℝ → ℝ} {wh : dgSpace P k},
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction f w →
        IsDDGSolution P k ε benchmarkConvection benchmarkReaction f
          (penaltyScheduleThm3 ε κ₀ N) β1 θ wh →
        ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm3 ε κ₀ N)
            ((gaussLobattoProj P k w).1 - wh.1) +
          ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm3 ε κ₀ N)
            ((compositeInterp P (N / 2) (one_le_half_of_four_le hN)
              (half_lt_of_four_le hN) k θ w).1 - wh.1) ≤
          C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  have hκ_pos : 0 < κ₀ := lt_of_lt_of_le
    (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_ε))
      (mul_pos (by norm_num) (ddgFluxBoundConst_pos k β1))) hκ
  obtain ⟨C, hC_pos, hmain⟩ := existsUnique_ddg_supercloseness_thm3
    isCoerciveConvDiffData_benchmark hf hk hσk hθ₁ hθ₂ hCε (c_hi := κ₀) hκ_pos.le
    (c_lo_c := κ₀) (c_lo_m := κ₀) (c_lo_f := κ₀) hκ_pos hκ_pos hκ_pos β1
  refine ⟨C, hC_pos, fun {ε N} hN hEven hε hεN hτ ↦ ?_⟩
  refine hmain hN hEven hε hεN hτ (penaltyScheduleThm3 ε κ₀ N) ?_ ?_ ?_ ?_ ?_
  · exact fun j ↦ le_penaltyScheduleThm3 hε (by omega) hCε hεN
      (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le) hκ j
  · intro j; simp [penaltyScheduleThm3_def, j.isLt]
  · intro j; simp [penaltyScheduleThm3_def, j.isLt]
  · simp [penaltyScheduleThm3_def]
  · intro j hj
    simp [penaltyScheduleThm3_def, show ¬ j.val < N / 2 by omega, show j.val ≠ N / 2 by omega]

/-- Benchmark specialization of the end-to-end order-`(k + 1)` supercloseness theorem for
`-ε w'' + (3 - x) w' + w = f` with `α = 2`, `γ = 3 / 2`, and `penaltyScheduleThm4 κ₀ N`. -/
theorem benchmark_supercloseness_thm4
    {σ θ C_ε κ₀ β1 : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hk : 1 ≤ k) (hσk : (k + 2 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hCε : 0 ≤ C_ε)
    (hκ : 4 * ddgFluxBoundConst k β1 ≤ κ₀) :
    ∃ C > 0, ∀ {ε : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε),
      ε * (N : ℝ) ^ 2 ≤ C_ε → ∀ (hτ : shishkinTau ε 2 σ N ≤ 1 / 2),
      let P := shishkinMesh ε 2 σ N hN hEven hε (by norm_num)
        (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]) hτ
      (∃ w : ℝ → ℝ,
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction f w) ∧
      (∃! wh : dgSpace P k,
        IsDDGSolution P k ε benchmarkConvection benchmarkReaction f
          (penaltyScheduleThm4 κ₀ N) β1 θ wh) ∧
      ∀ {w : ℝ → ℝ} {wh : dgSpace P k},
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction f w →
        IsDDGSolution P k ε benchmarkConvection benchmarkReaction f
          (penaltyScheduleThm4 κ₀ N) β1 θ wh →
        ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 κ₀ N)
            ((gaussLobattoProj P k w).1 - wh.1) +
          ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 κ₀ N)
            ((compositeInterp P (N / 2) (one_le_half_of_four_le hN)
              (half_lt_of_four_le hN) k θ w).1 - wh.1) ≤
          C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  have hκ_pos : 0 < κ₀ := lt_of_lt_of_le (mul_pos (by norm_num) (ddgFluxBoundConst_pos k β1)) hκ
  obtain ⟨C, hC_pos, hmain⟩ := existsUnique_ddg_supercloseness_thm4
    isCoerciveConvDiffData_benchmark hf hk hσk hθ₁ hθ₂ hCε (c_hi := κ₀ * C_ε) (mul_nonneg hκ_pos.le
      hCε) (c_lo_m := κ₀) (c_lo_f := κ₀) hκ_pos hκ_pos β1
  refine ⟨C, hC_pos, fun {ε N} hN hEven hε hεN2 hτ ↦ ?_⟩
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine hmain hN hEven hε hεN2 hτ (penaltyScheduleThm4 κ₀ N) ?_ ?_ ?_ ?_
  · exact fun j ↦ le_penaltyScheduleThm4 (by omega)
      (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le) hκ j
  · intro j
    rw [penaltyScheduleThm4_def]
    simp only [show j.val ≤ N / 2 by omega, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ C_ε * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
      have hpos : 0 < ε * (N : ℝ) ^ 2 := mul_pos hε (sq_pos_of_pos hp)
      calc (1 : ℝ) = (ε * (N : ℝ) ^ 2) * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
            field_simp [hε.ne', hp.ne']
        _ ≤ C_ε * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by gcongr
    calc κ₀ = κ₀ * 1 := (mul_one κ₀).symm
      _ ≤ κ₀ * (C_ε * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
      _ = (κ₀ * C_ε) * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by ring
  · rw [penaltyScheduleThm4_def]
    simp only [le_rfl, ↓reduceIte]
    exact mul_le_of_le_one_right hκ_pos.le (inv_le_one_of_one_le₀ h1N)
  · intro j hj
    rw [penaltyScheduleThm4_def]
    simp only [show ¬ j.val ≤ N / 2 by omega, ↓reduceIte, le_rfl]

end SmoothBenchmark

/-! ### 2. Constant-Source (`f = 1`) Non-Degenerate Benchmark Specializations -/

section ConstantSourceBenchmark

/-- Order-`(k + 1)` supercloseness for the benchmark operator with constant source `f = 1`,
exhibiting both a strictly non-degenerate classical solution `w` (`∃ x ∈ Ioo 0 1, w x ≠ 0`) and
a unique discrete DDG solution `wh`. -/
theorem benchmark_supercloseness_thm4_constSource
    {σ θ C_ε κ₀ β1 : ℝ} {k : ℕ} (hk : 1 ≤ k) (hσk : (k + 2 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hCε : 0 ≤ C_ε)
    (hκ : 4 * ddgFluxBoundConst k β1 ≤ κ₀) :
    ∃ C > 0, ∀ {ε : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε),
      ε * (N : ℝ) ^ 2 ≤ C_ε → ∀ (hτ : shishkinTau ε 2 σ N ≤ 1 / 2),
      let P := shishkinMesh ε 2 σ N hN hEven hε (by norm_num)
        (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]) hτ
      (∃ w : ℝ → ℝ,
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w ∧
          ∃ x ∈ Set.Ioo (0 : ℝ) 1, w x ≠ 0) ∧
      (∃! wh : dgSpace P k,
        IsDDGSolution P k ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
          (penaltyScheduleThm4 κ₀ N) β1 θ wh) ∧
      ∀ {w : ℝ → ℝ} {wh : dgSpace P k},
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w →
        IsDDGSolution P k ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
          (penaltyScheduleThm4 κ₀ N) β1 θ wh →
        ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 κ₀ N)
            ((gaussLobattoProj P k w).1 - wh.1) +
          ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 κ₀ N)
            ((compositeInterp P (N / 2) (one_le_half_of_four_le hN)
              (half_lt_of_four_le hN) k θ w).1 - wh.1) ≤
          C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  obtain ⟨C, hC_pos, hmain⟩ := benchmark_supercloseness_thm4 (f := fun _ ↦ 1)
    contDiff_const hk hσk hθ₁ hθ₂ hCε hκ
  refine ⟨C, hC_pos, fun {ε N} hN hEven hε hεN2 hτ ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, huniq, hbound⟩ := hmain hN hEven hε hεN2 hτ
  exact ⟨⟨w, hw, exists_ne_zero_of_benchmark_const_source hw⟩, huniq, hbound⟩

/-- Section 6 higher-order (`2 ≤ k`) benchmark specialization (`line 1358`) with `α = 2`,
`θ = 2 / 3`, `σ = k + 2`, `β_1 = 1 / (2 k^2 + 2 k)`, `κ₀ = 4 * ddgFluxBoundConst k β_1`, and
`C_ε = 1`. -/
theorem benchmark_supercloseness_thm4_highOrder {k : ℕ} (hk : 2 ≤ k) :
    let β1 : ℝ := 1 / (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ))
    let κ₀ : ℝ := 4 * ddgFluxBoundConst k β1
    ∃ C > 0, ∀ {ε : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε),
      ε * (N : ℝ) ^ 2 ≤ 1 → ∀ (hτ : shishkinTau ε 2 ((k : ℝ) + 2) N ≤ 1 / 2),
      let P := shishkinMesh ε 2 ((k : ℝ) + 2) N hN hEven hε (by norm_num) (by positivity) hτ
      (∃ w : ℝ → ℝ,
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w ∧
          ∃ x ∈ Set.Ioo (0 : ℝ) 1, w x ≠ 0) ∧
      (∃! wh : dgSpace P k,
        IsDDGSolution P k ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
          (penaltyScheduleThm4 κ₀ N) β1 (2 / 3) wh) ∧
      ∀ {w : ℝ → ℝ} {wh : dgSpace P k},
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w →
        IsDDGSolution P k ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
          (penaltyScheduleThm4 κ₀ N) β1 (2 / 3) wh →
        ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 κ₀ N)
            ((gaussLobattoProj P k w).1 - wh.1) +
          ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 κ₀ N)
            ((compositeInterp P (N / 2) (one_le_half_of_four_le hN)
              (half_lt_of_four_le hN) k (2 / 3) w).1 - wh.1) ≤
          C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
  benchmark_supercloseness_thm4_constSource (by omega) le_rfl (by norm_num) (by norm_num)
    zero_le_one le_rfl

/-- Section 6 linear-element (`k = 1`, `β_1 = 0`) benchmark specialization (`lines 1369–1378`)
with `α = 2`, `θ = 2 / 3`, `σ = 3`, `κ₀ = 64`, `penaltyScheduleThm4 64 N`, and `C_ε = 1`. -/
theorem benchmark_supercloseness_thm4_linear :
    ∃ C > 0, ∀ {ε : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε),
      ε * (N : ℝ) ^ 2 ≤ 1 → ∀ (hτ : shishkinTau ε 2 3 N ≤ 1 / 2),
      let P := shishkinMesh ε 2 3 N hN hEven hε (by norm_num) (by norm_num) hτ
      (∃ w : ℝ → ℝ,
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w ∧
          ∃ x ∈ Set.Ioo (0 : ℝ) 1, w x ≠ 0) ∧
      (∃! wh : dgSpace P 1,
        IsDDGSolution P 1 ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
          (penaltyScheduleThm4 64 N) 0 (2 / 3) wh) ∧
      ∀ {w : ℝ → ℝ} {wh : dgSpace P 1},
        IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w →
        IsDDGSolution P 1 ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
          (penaltyScheduleThm4 64 N) 0 (2 / 3) wh →
        ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 64 N)
            ((gaussLobattoProj P 1 w).1 - wh.1) +
          ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 64 N)
            ((compositeInterp P (N / 2) (one_le_half_of_four_le hN)
              (half_lt_of_four_le hN) 1 (2 / 3) w).1 - wh.1) ≤
          C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ 2 := by
  have hκ : 4 * ddgFluxBoundConst 1 0 ≤ (64 : ℝ) := four_mul_ddgFluxBoundConst_one_zero.le
  simpa only [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num, show (1 : ℕ) + 1 = 2 by norm_num] using
    benchmark_supercloseness_thm4_constSource le_rfl (σ := 3) (by norm_num)
      (θ := 2 / 3) (by norm_num) (by norm_num) (C_ε := 1) zero_le_one hκ

end ConstantSourceBenchmark

/-! ### 3. Concrete Joint Non-Vacuity at Section 6 Table Parameters (`ε = 10⁻⁸`) -/

section ConcreteNonVacuity

/-- Admissibility of the Shishkin mesh transition parameter and small-`ε` regime across the entire
Section 6 Table 1 parameter grid: `ε = 10⁻⁸`, `k ≤ 4`, `σ = k + 2`, and `8 ≤ N ≤ 512`. -/
theorem shishkinTau_benchmark_table_le_half {k N : ℕ} (hk4 : k ≤ 4)
    (hN8 : 8 ≤ N) (hN512 : N ≤ 512) :
    let ε : ℝ := 1 / 10 ^ 8
    0 < ε ∧ ε * (N : ℝ) ^ 2 ≤ 1 ∧ ε * (N : ℝ) ≤ 1 ∧
      shishkinTau ε 2 ((k : ℝ) + 2) N ≤ 1 / 2 := by
  intro ε
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le : (N : ℝ) ≤ 512 := by exact_mod_cast hN512
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_le : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hεN2 : ε * (N : ℝ) ^ 2 ≤ 1 := by
    have hsq : (N : ℝ) ^ 2 ≤ 512 ^ 2 := by nlinarith
    have h1 : ε * (N : ℝ) ^ 2 ≤ ε * 512 ^ 2 := mul_le_mul_of_nonneg_left hsq hε_pos.le
    have h2 : ε * (512 : ℝ) ^ 2 ≤ 1 := by dsimp [ε]; norm_num
    exact h1.trans h2
  have hεN : ε * (N : ℝ) ≤ 1 := by
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hε_pos.le).trans hεN2
  have hτ : shishkinTau ε 2 ((k : ℝ) + 2) N ≤ 1 / 2 := by
    rw [shishkinTau_def]
    have hlog : Real.log (N : ℝ) ≤ (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hnum : ((k : ℝ) + 2) * ε / 2 * Real.log (N : ℝ) ≤ 6 * ε / 2 * 512 := by
      gcongr
      · linarith
      · exact hlog.trans hN_le
    have hconst : (6 : ℝ) * ε / 2 * 512 ≤ 1 / 2 := by dsimp [ε]; norm_num
    exact hnum.trans hconst
  exact ⟨hε_pos, hεN2, hεN, hτ⟩

/-- Joint non-vacuity check for the Section 6 linear-element (`k = 1`, `β_1 = 0`, `κ₀ = 64`)
benchmark at `ε = 10⁻⁸` and every even `8 ≤ N ≤ 512`: jointly inhabits the classical solution
`w` (nonzero on `(0, 1)`), the unique discrete DDG solution `wh`, the Shishkin mesh transition
constraint `τ_t ≤ 1 / 2`, and the uniform `O((N⁻¹ ln N)^2)` supercloseness bound. -/
theorem benchmark_nonvacuity_thm4_linear :
    ∃ C > 0, ∀ {N : ℕ} (_hN8 : 8 ≤ N) (_hN512 : N ≤ 512) (_hEven : Even N),
      ∃ (hN4 : 4 ≤ N) (hτ : shishkinTau (1 / 10 ^ 8) 2 3 N ≤ 1 / 2),
        let ε : ℝ := 1 / 10 ^ 8
        let P := shishkinMesh ε 2 3 N hN4 _hEven (by norm_num) (by norm_num) (by norm_num) hτ
        ∃ (w : ℝ → ℝ) (wh : dgSpace P 1),
          IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w ∧
          (∃ x ∈ Set.Ioo (0 : ℝ) 1, w x ≠ 0) ∧
          IsDDGSolution P 1 ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
            (penaltyScheduleThm4 64 N) 0 (2 / 3) wh ∧
          (∀ yh : dgSpace P 1,
            IsDDGSolution P 1 ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
              (penaltyScheduleThm4 64 N) 0 (2 / 3) yh → yh = wh) ∧
          ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 64 N)
              ((gaussLobattoProj P 1 w).1 - wh.1) +
            ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 64 N)
              ((compositeInterp P (N / 2) (one_le_half_of_four_le hN4)
                (half_lt_of_four_le hN4) 1 (2 / 3) w).1 - wh.1) ≤
            C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C, hC_pos, hmain⟩ := benchmark_supercloseness_thm4_linear
  refine ⟨C, hC_pos, fun {N} hN8 hN512 hEven ↦ ?_⟩
  have hN4 : 4 ≤ N := by omega
  obtain ⟨_, hεN2, _, hτ⟩ :=
    shishkinTau_benchmark_table_le_half (k := 1) (by decide) hN8 hN512
  have hτ' : shishkinTau (1 / 10 ^ 8) 2 3 N ≤ 1 / 2 := by
    simpa only [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] using hτ
  refine ⟨hN4, hτ', ?_⟩
  intro ε P
  obtain ⟨⟨w, hw_sol, hw_nz⟩, ⟨wh, hwh_sol, hwh_uniq⟩, hbound⟩ :=
    hmain hN4 hEven (ε := 1 / 10 ^ 8) (by norm_num) hεN2 hτ'
  exact ⟨w, wh, hw_sol, hw_nz, hwh_sol, hwh_uniq, hbound hw_sol hwh_sol⟩

/-- Joint non-vacuity check for the Section 6 higher-order (`2 ≤ k ≤ 4`) benchmark at
`ε = 10⁻⁸`, `β_1 = 1 / (2 k^2 + 2 k)`, `κ₀ = 4 * ddgFluxBoundConst k β_1`, and every even
`8 ≤ N ≤ 512`. -/
theorem benchmark_nonvacuity_thm4_highOrder {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) :
    let β1 : ℝ := 1 / (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ))
    let κ₀ : ℝ := 4 * ddgFluxBoundConst k β1
    ∃ C > 0, ∀ {N : ℕ} (_hN8 : 8 ≤ N) (_hN512 : N ≤ 512) (_hEven : Even N),
      ∃ (hN4 : 4 ≤ N) (hτ : shishkinTau (1 / 10 ^ 8) 2 ((k : ℝ) + 2) N ≤ 1 / 2),
        let ε : ℝ := 1 / 10 ^ 8
        let P := shishkinMesh ε 2 ((k : ℝ) + 2) N hN4 _hEven (by norm_num) (by norm_num)
          (by positivity) hτ
        ∃ (w : ℝ → ℝ) (wh : dgSpace P k),
          IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w ∧
          (∃ x ∈ Set.Ioo (0 : ℝ) 1, w x ≠ 0) ∧
          IsDDGSolution P k ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
            (penaltyScheduleThm4 κ₀ N) β1 (2 / 3) wh ∧
          (∀ yh : dgSpace P k,
            IsDDGSolution P k ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
              (penaltyScheduleThm4 κ₀ N) β1 (2 / 3) yh → yh = wh) ∧
          ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 κ₀ N)
              ((gaussLobattoProj P k w).1 - wh.1) +
            ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm4 κ₀ N)
              ((compositeInterp P (N / 2) (one_le_half_of_four_le hN4)
                (half_lt_of_four_le hN4) k (2 / 3) w).1 - wh.1) ≤
            C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  intro β1 κ₀
  obtain ⟨C, hC_pos, hmain⟩ := benchmark_supercloseness_thm4_highOrder hk2
  refine ⟨C, hC_pos, fun {N} hN8 hN512 hEven ↦ ?_⟩
  have hN4 : 4 ≤ N := by omega
  obtain ⟨_, hεN2, _, hτ⟩ :=
    shishkinTau_benchmark_table_le_half hk4 hN8 hN512
  refine ⟨hN4, hτ, ?_⟩
  intro ε P
  obtain ⟨⟨w, hw_sol, hw_nz⟩, ⟨wh, hwh_sol, hwh_uniq⟩, hbound⟩ :=
    hmain hN4 hEven (ε := 1 / 10 ^ 8) (by norm_num) hεN2 hτ
  exact ⟨w, wh, hw_sol, hw_nz, hwh_sol, hwh_uniq, hbound hw_sol hwh_sol⟩

/-- Joint non-vacuity check for Theorem 3 (`penaltyScheduleThm3`, order `(N⁻¹ ln N)^{k + 1/2}`)
on the constant-source benchmark at `ε = 10⁻⁸`, `1 ≤ k ≤ 4`, `σ = k + 1`, and even
`8 ≤ N ≤ 512`. -/
theorem benchmark_nonvacuity_thm3 {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    let β1 : ℝ := 1 / (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ))
    let κ₀ : ℝ := 4 * ddgFluxBoundConst k β1
    ∃ C > 0, ∀ {N : ℕ} (_hN8 : 8 ≤ N) (_hN512 : N ≤ 512) (_hEven : Even N),
      ∃ (hN4 : 4 ≤ N) (hτ : shishkinTau (1 / 10 ^ 8) 2 ((k : ℝ) + 1) N ≤ 1 / 2),
        let ε : ℝ := 1 / 10 ^ 8
        let P := shishkinMesh ε 2 ((k : ℝ) + 1) N hN4 _hEven (by norm_num) (by norm_num)
          (by positivity) hτ
        ∃ (w : ℝ → ℝ) (wh : dgSpace P k),
          IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w ∧
          (∃ x ∈ Set.Ioo (0 : ℝ) 1, w x ≠ 0) ∧
          IsDDGSolution P k ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
            (penaltyScheduleThm3 ε κ₀ N) β1 (2 / 3) wh ∧
          (∀ yh : dgSpace P k,
            IsDDGSolution P k ε benchmarkConvection benchmarkReaction (fun _ ↦ 1)
              (penaltyScheduleThm3 ε κ₀ N) β1 (2 / 3) yh → yh = wh) ∧
          ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm3 ε κ₀ N)
              ((gaussLobattoProj P k w).1 - wh.1) +
            ddgEnergyNorm P ε (3 / 2) (penaltyScheduleThm3 ε κ₀ N)
              ((compositeInterp P (N / 2) (one_le_half_of_four_le hN4)
                (half_lt_of_four_le hN4) k (2 / 3) w).1 - wh.1) ≤
            C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  intro β1 κ₀
  obtain ⟨C, hC_pos, hmain⟩ := benchmark_supercloseness_thm3 (σ := (k : ℝ) + 1) (θ := 2 / 3)
    (C_ε := 1) (κ₀ := κ₀) (β1 := β1) (f := fun _ ↦ 1) contDiff_const hk1 le_rfl (by norm_num)
    (by norm_num) one_pos (by simp [κ₀])
  refine ⟨C, hC_pos, fun {N} hN8 hN512 hEven ↦ ?_⟩
  have hN4 : 4 ≤ N := by omega
  obtain ⟨hε_pos, _, hεN, hτ_add2⟩ :=
    shishkinTau_benchmark_table_le_half hk4 hN8 hN512
  have hτ : shishkinTau (1 / 10 ^ 8) 2 ((k : ℝ) + 1) N ≤ 1 / 2 := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hle : shishkinTau (1 / 10 ^ 8) 2 ((k : ℝ) + 1) N ≤
        shishkinTau (1 / 10 ^ 8) 2 ((k : ℝ) + 2) N := by
      rw [shishkinTau_def, shishkinTau_def]
      gcongr
      linarith
    exact hle.trans hτ_add2
  refine ⟨hN4, hτ, ?_⟩
  intro ε P
  obtain ⟨⟨w, hw_sol⟩, ⟨wh, hwh_sol, hwh_uniq⟩, hbound⟩ :=
    hmain hN4 hEven (ε := 1 / 10 ^ 8) hε_pos hεN hτ
  exact ⟨w, wh, hw_sol, exists_ne_zero_of_benchmark_const_source hw_sol, hwh_sol, hwh_uniq,
    hbound hw_sol hwh_sol⟩

end ConcreteNonVacuity

end Papers.arxiv_2402_08912
