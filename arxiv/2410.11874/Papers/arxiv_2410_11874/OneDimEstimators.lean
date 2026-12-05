module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2410_11874.OneDim

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-Dimensional Scalar-Field Estimator Tests and Complex Exponent (§4.4 of `arXiv:2410.11874`)

This module establishes the remaining results of Section 4.4 of `arXiv:2410.11874` under standard
Lean axioms: the continuous (`ĉ_0`) and discrete (`ĉ_1`, including its closed-form `ln + arctan`
definite integral) 1D estimator regime limits and `2 / 3` complexity ratios (`main.tex:2313–2574`),
together with the complex power-law exponent characterization (`main.tex:2649`).
-/
public section
namespace Papers.arxiv_2410_11874
open Asymptotics Filter Finset MeasureTheory PaperLib Topology

/-! #### 1D Continuous Estimator `ĉ_0` Complexity and Regime Limits (`main.tex:2313–2416`) -/

private lemma c0IterCost1D_rewrite {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    let u := (1 - 1 / (n : ℝ)) ^ t
    0 < u ∧ u < 1 ∧ c0IterCost1D n t = 2 * (n : ℝ) * u / (2 - 3 * (n : ℝ) * Real.log (1 - u)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set q : ℝ := 1 - 1 / (n : ℝ)
  have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hq1 : q < 1 := sub_lt_self 1 (by positivity)
  have hu0 : 0 < q ^ t := Real.rpow_pos_of_pos hq0 t
  have hu1 : q ^ t < 1 := Real.rpow_lt_one hq0.le hq1 ht
  refine ⟨hu0, hu1, ?_⟩
  simp only [c0IterCost1D_eq_ite, ht.ne', ↓reduceIte, c0Hat1D_eq_div,
    expectedElements_eq_expectedDistinct,
    UniformOccupancy.expectedDistinctCount_eq_mul_one_sub, show 1 - 1 / (n : ℝ) = q from rfl]
  rw [mul_div_cancel_left₀ _ (by linarith : (n : ℝ) ≠ 0), sub_sub_cancel]
  ring

private lemma c0IterCost1D_bounds {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ c0IterCost1D n t ∧ c0IterCost1D n t ≤ 2 / 3 := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · simp [c0IterCost1D_eq_ite]; norm_num
  · rcases c0IterCost1D_rewrite hn htp with ⟨hu0, hu1, hrew⟩
    set u := (1 - 1 / (n : ℝ)) ^ t
    have hn_pos : 0 < (n : ℝ) := by positivity
    have hlog_ub : Real.log (1 - u) ≤ -u := by
      linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hu1)]
    have hden_lb : 2 + 3 * (n : ℝ) * u ≤ 2 - 3 * (n : ℝ) * Real.log (1 - u) := by nlinarith
    have hden_pos : 0 < 2 - 3 * (n : ℝ) * Real.log (1 - u) := by linarith [mul_pos hn_pos hu0]
    rw [hrew]
    refine ⟨div_nonneg (by positivity) hden_pos.le, ?_⟩
    rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith

/-- Helper: `(1 - 1 / n)^n → e⁻¹` as `n → ∞`. -/
private lemma tendsto_one_sub_inv_pow_self :
    Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ (n : ℝ)) atTop (𝓝 (Real.exp (-1))) := by
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - 1 / (n : ℝ))) atTop (𝓝 (-1)) := by
    have harg : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop),
         by filter_upwards [eventually_ge_atTop 1] with n _
            exact Set.mem_Iio.mpr (sub_lt_self 1 (by positivity))⟩
    refine (tendsto_log_div_sub_one_nhdsLT.comp harg).neg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]; field_simp; ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  simp only [Function.comp_apply, Real.rpow_def_of_pos hq, mul_comm]

/-- Helper: for `α ∈ (0, 1)`, `u_n = (1 - 1/n)^(n (log n)^α)` satisfies `u_n → 0` and
`n * u_n → +∞`. -/
private lemma tendsto_intermed_occupancy {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let u : ℕ → ℝ := fun n ↦ (1 - 1 / (n : ℝ)) ^ ((n : ℝ) * Real.log (n : ℝ) ^ α)
    Tendsto u atTop (𝓝 0) ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) * u n) atTop atTop := by
  intro u
  have hmlog : Tendsto (fun n : ℕ ↦ -(n : ℝ) * Real.log (1 - 1 / (n : ℝ))) atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop),
         by filter_upwards [eventually_ge_atTop 1] with n _
            exact Set.mem_Iio.mpr (sub_lt_self 1 (by positivity))⟩
    refine (tendsto_log_div_sub_one_nhdsLT.comp harg).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]; field_simp; ring
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) * Real.log (1 - 1 / (n : ℝ)) |>
      fun _ ↦ ((n : ℝ) * Real.log (n : ℝ) ^ α) * Real.log (1 - 1 / (n : ℝ))) atTop atBot := by
    have h1 := Tendsto.neg_mul_atTop (by norm_num : (-1 : ℝ) < 0) hmlog.neg
      ((tendsto_rpow_atTop hα0).comp hlog_atTop)
    refine h1.congr fun n ↦ by simp only [Function.comp_apply]; ring
  have hu0 : Tendsto u atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp hexp1).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    simp only [u, Function.comp_apply, Real.rpow_def_of_pos hq, mul_comm]
  have hnu : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n) atTop atTop := by
    have hratio : Tendsto (fun n : ℕ ↦
        1 - (-(n : ℝ) * Real.log (1 - 1 / (n : ℝ))) * Real.log (n : ℝ) ^ (α - 1))
        atTop (𝓝 1) := by
      have hr : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).comp hlog_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hmlog.mul hr)
    have hlog_nu : Tendsto (fun n : ℕ ↦
        Real.log (n : ℝ) + ((n : ℝ) * Real.log (n : ℝ) ^ α) * Real.log (1 - 1 / (n : ℝ)))
        atTop atTop := by
      refine (Tendsto.atTop_mul_pos one_pos hlog_atTop hratio).congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hl_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hrp : Real.log (n : ℝ) * Real.log (n : ℝ) ^ (α - 1) = Real.log (n : ℝ) ^ α := by
        rw [← Real.rpow_one_add' hl_pos.le (by linarith)]; congr 1; ring
      calc Real.log (n : ℝ) *
              (1 - -(n : ℝ) * Real.log (1 - 1 / (n : ℝ)) * Real.log (n : ℝ) ^ (α - 1))
          = Real.log (n : ℝ) + (n : ℝ) * (Real.log (n : ℝ) * Real.log (n : ℝ) ^ (α - 1)) *
                Real.log (1 - 1 / (n : ℝ)) := by ring
        _ = _ := by rw [hrp]
    refine (Real.tendsto_exp_atTop.comp hlog_nu).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    simp only [u, Function.comp_apply, Real.exp_add, Real.exp_log (by linarith : 0 < (n : ℝ)),
      Real.rpow_def_of_pos hq, mul_comm (Real.log _)]
  exact ⟨hu0, hnu⟩

/-- **1D Continuous Estimator `ĉ_0` Regime Limits and Average-Case Complexity**
(`main.tex:2313–2416`): establishes all four per-iteration limits (`i = o(n)`, `i = n`,
`i = n ln^α n` for `α ∈ (0, 1)`, and `i = n H_n`) and proves that both the continuous integral
`∫_0^{n H_n} c0IterCost1D n t` and the discrete sum `∑_{i=0}^{⌊n H_n⌋} c0IterCost1D n i` satisfy
`lim_{n → ∞} T_avg(n) / (n H_n) = 2 / 3` and `lim_{n → ∞} T_avg(n) / n = +∞`. -/
theorem avgCase_c0Estimator_1D :
    (∀ i : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ i n) → i =o[atTop] (fun n : ℕ ↦ (n : ℝ)) →
      Tendsto (fun n : ℕ ↦ c0IterCost1D n (i n)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ ↦ c0IterCost1D n (n : ℝ)) atTop
      (𝓝 (2 / (3 * Real.exp 1 - 3 * Real.exp 1 * Real.log (Real.exp 1 - 1)))) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ c0IterCost1D n ((n : ℝ) * Real.log (n : ℝ) ^ α)) atTop (𝓝 (2 / 3))) ∧
    Tendsto (fun n : ℕ ↦ c0IterCost1D n (fullExpectedIters n)) atTop
      (𝓝 (2 / (3 + 2 * Real.exp Real.eulerMascheroniConstant))) ∧ Tendsto (fun n : ℕ ↦
      (∫ t in (0 : ℝ)..fullExpectedIters n, c0IterCost1D n t) / fullExpectedIters n)
      atTop (𝓝 (2 / 3)) ∧
    Tendsto (fun n : ℕ ↦ (∫ t in (0 : ℝ)..fullExpectedIters n, c0IterCost1D n t) / (n : ℝ))
      atTop atTop ∧ Tendsto (fun n : ℕ ↦
      (∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), c0IterCost1D n (i : ℝ)) / fullExpectedIters n)
      atTop (𝓝 (2 / 3)) := by
  have hlog1u : ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, 0 < u n ∧ u n < 1) → Tendsto u atTop (𝓝 0) →
      Tendsto (fun n ↦ -Real.log (1 - u n) / u n) atTop (𝓝 1) := by
    intro u huv hu0
    have harg : Tendsto (fun n ↦ 1 - u n) atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0,
         by filter_upwards [huv] with n hn; exact Set.mem_Iio.mpr (by linarith [hn.1])⟩
    refine (tendsto_log_div_sub_one_nhdsLT.comp harg).congr' ?_
    filter_upwards [huv] with n hn
    have hne : u n ≠ 0 := hn.1.ne'
    simp only [Function.comp_apply]; rw [sub_sub_cancel_left, div_neg, neg_div]
  have hharm : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop :=
    UniformOccupancy.tendsto_harmonic_atTop
  have hsum_and_int :
      Tendsto (fun n : ℕ ↦
        (∫ t in (0 : ℝ)..fullExpectedIters n, c0IterCost1D n t) / fullExpectedIters n)
        atTop (𝓝 (2 / 3)) ∧ Tendsto (fun n : ℕ ↦
        (∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), c0IterCost1D n (i : ℝ)) / fullExpectedIters n)
        atTop (𝓝 (2 / 3)) := by
    have hpt_lb : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
        ∀ t : ℝ, A * (n : ℝ) ≤ t → t ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) →
          2 / 3 - ε ≤ c0IterCost1D n t := by
      intro ε hε
      set δ : ℝ := min (1 / 2) (ε / 4)
      have hδ_pos : 0 < δ := by positivity
      set A : ℝ := -Real.log δ + 1
      have hA_pos : 0 < A := by
        have : Real.log δ < 0 :=
          Real.log_neg hδ_pos (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
        linarith
      refine ⟨A, hA_pos, ?_⟩
      have hm := UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime
      have hnu_atTop : Tendsto
          (fun n : ℕ ↦ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ fullExpectedIters n * (harmonic n : ℝ))
          atTop atTop :=
        Tendsto.pos_mul_atTop (Real.exp_pos (-Real.eulerMascheroniConstant)) hm hharm
      filter_upwards [eventually_ge_atTop 2, hharm.eventually (eventually_gt_atTop 1),
        hnu_atTop.eventually (eventually_ge_atTop (2 / (3 * δ)))] with n hn hH hnu t htA htB
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have htp : 0 < t := lt_of_lt_of_le (mul_pos hA_pos (by linarith)) htA
      rcases c0IterCost1D_rewrite hn htp with ⟨hu0, hu1, hrew⟩
      set q : ℝ := 1 - 1 / (n : ℝ)
      set u : ℝ := q ^ t
      have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hq1 : q < 1 := sub_lt_self 1 (by positivity)
      have hqlog : Real.log q ≤ -1 / (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos hq0; simp only [q] at this
        linarith [show -1 / (n : ℝ) = -(1 / (n : ℝ)) by ring]
      have hu_le_δ : u ≤ δ := by
        calc u ≤ q ^ (A * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le htA
          _ = Real.exp (Real.log q * (A * (n : ℝ))) := Real.rpow_def_of_pos hq0 _
          _ ≤ Real.exp (-A) := Real.exp_le_exp.mpr (by
              have hm1 := mul_le_mul_of_nonneg_right hqlog
                (mul_nonneg hA_pos.le (Nat.cast_nonneg n))
              have hc : -1 / (n : ℝ) * (A * (n : ℝ)) = -A := by field_simp
              linarith)
          _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by simp only [A]; linarith)
          _ = δ := Real.exp_log hδ_pos
      have hmlog_ub : -Real.log (1 - u) ≤ u * (1 + 2 * δ) := by
        have h1u : 0 < 1 - u := sub_pos.mpr hu1
        have hl := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1u)
        rw [one_div, Real.log_inv, ← one_div] at hl
        have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
        have hfrac : 1 / (1 - u) - 1 ≤ u * (1 + 2 * δ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ h1u]
          have h1 : u * (2 * δ - u - 2 * δ * u) ≥ 0 :=
            mul_nonneg hu0.le (by nlinarith [mul_le_mul_of_nonneg_left hδ_half hδ_pos.le,
              mul_le_mul_of_nonneg_left hu_le_δ hδ_pos.le])
          linarith
        exact hl.trans hfrac
      have hnu_lb : 2 / (3 * δ) ≤ (n : ℝ) * u := by
        have hboost : (harmonic n : ℝ) ≤ q ^ (-(n : ℝ) * Real.log (harmonic n : ℝ)) := by
          rw [← Real.exp_log (zero_lt_one.trans hH)]
          set L := Real.log (harmonic n : ℝ)
          rw [Real.rpow_def_of_pos hq0, Real.log_exp, Real.exp_le_exp]
          have hlnH : 0 < L := Real.log_pos hH
          have hm1 := mul_le_mul_of_nonneg_right hqlog (mul_nonneg (Nat.cast_nonneg n) hlnH.le)
          have hc : -1 / (n : ℝ) * ((n : ℝ) * L) = -L := by field_simp
          have hcm : Real.log q * (-(n : ℝ) * L) = -(Real.log q * ((n : ℝ) * L)) := by ring
          rw [hc] at hm1; rw [hcm]; linarith
        refine hnu.trans ?_
        calc (n : ℝ) * q ^ fullExpectedIters n * (harmonic n : ℝ)
            ≤ (n : ℝ) * q ^ fullExpectedIters n * q ^ (-(n : ℝ) * Real.log (harmonic n : ℝ)) :=
              mul_le_mul_of_nonneg_left hboost (by positivity)
          _ = (n : ℝ) * q ^ ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))) := by
              rw [mul_assoc, ← Real.rpow_add hq0]
              congr 2
              simp only [fullExpectedIters_eq_coupon,
                UniformOccupancy.couponCollectorTime_eq_mul_harmonic]; ring
          _ ≤ (n : ℝ) * u := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le htB) (by linarith)
      have h2_le : 2 ≤ 3 * δ * ((n : ℝ) * u) := by
        have h := (div_le_iff₀ (by positivity : 0 < 3 * δ)).mp hnu_lb; linarith
      have hden_ub : 2 - 3 * (n : ℝ) * Real.log (1 - u) ≤ 3 * (1 + 3 * δ) * ((n : ℝ) * u) := by
        nlinarith
      have hden_pos : 0 < 2 - 3 * (n : ℝ) * Real.log (1 - u) := by
        have : Real.log (1 - u) < 0 := Real.log_neg (sub_pos.mpr hu1) (by linarith)
        nlinarith
      rw [hrew]
      have hstep : 2 / (3 * (1 + 3 * δ)) ≤
        2 * (n : ℝ) * u / (2 - 3 * (n : ℝ) * Real.log (1 - u)) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      refine le_trans ?_ hstep
      rw [le_div_iff₀ (by positivity)]
      have hδ_ε : δ ≤ ε / 4 := min_le_right _ _
      nlinarith
    have hcont_c0 : ∀ n ≥ 2, ContinuousOn (c0IterCost1D n) (Set.Ici 0) := by
      intro n hn t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | htp
      · -- At `t = 0`, `c0IterCost1D n t → 0 = c0IterCost1D n 0` as `t → 0⁺`
        rw [ContinuousWithinAt, show c0IterCost1D n 0 = 0 by simp [c0IterCost1D_eq_ite]]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        set q : ℝ := 1 - 1 / (n : ℝ)
        have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
        have hq1 : q < 1 := sub_lt_self 1 (by positivity)
        have h1q : Tendsto (fun s : ℝ ↦ 1 - q ^ s) (𝓝[>] 0) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous (fun s : ℝ ↦ 1 - q ^ s) :=
              continuous_const.sub (Real.continuous_const_rpow hq0.ne')
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · rw [eventually_nhdsWithin_iff]
            filter_upwards with s hs
            exact Set.mem_Ioi.mpr (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 (Set.mem_Ioi.mp hs)))
        have hden : Tendsto (fun s : ℝ ↦ 2 - 3 * (n : ℝ) * Real.log (1 - q ^ s))
            (𝓝[>] 0) atTop := by
          have hl : Tendsto (fun s : ℝ ↦ -Real.log (1 - q ^ s)) (𝓝[>] 0) atTop := by
            simpa [Function.comp_def] using
              tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1q)
          exact ((tendsto_const_nhds (x := (2 : ℝ))).add_atTop
            (hl.const_mul_atTop (by positivity : 0 < 3 * (n : ℝ)))).congr fun s ↦ by ring
        have hgt : Tendsto (c0IterCost1D n) (𝓝[>] 0) (𝓝 0) := by
          have hnum : Tendsto (fun s : ℝ ↦ 2 * (n : ℝ) * q ^ s) (𝓝[>] 0) (𝓝 (2 * (n : ℝ))) := by
            have hc : Continuous (fun s : ℝ ↦ 2 * (n : ℝ) * q ^ s) :=
              continuous_const.mul (Real.continuous_const_rpow hq0.ne')
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          refine (hnum.div_atTop hden).congr' ?_
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards with s hs
          exact (c0IterCost1D_rewrite hn (Set.mem_Ioi.mp hs)).2.2.symm
        rw [Metric.tendsto_nhdsWithin_nhds] at hgt ⊢
        intro ε hε
        obtain ⟨r, hr, hball⟩ := hgt ε hε
        refine ⟨r, hr, fun s hs hdist ↦ ?_⟩
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hsp
        · simp [c0IterCost1D_eq_ite, hε]
        · exact hball (Set.mem_Ioi.mpr hsp) hdist
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        set q : ℝ := 1 - 1 / (n : ℝ)
        have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
        have hq1 : q < 1 := sub_lt_self 1 (by positivity)
        have hu1 : q ^ t < 1 := Real.rpow_lt_one hq0.le hq1 htp
        have hlog_neg : Real.log (1 - q ^ t) < 0 := Real.log_neg (sub_pos.mpr hu1)
          (sub_lt_self 1 (Real.rpow_pos_of_pos hq0 t))
        have hca1 : ContinuousAt (fun s : ℝ ↦ 1 - q ^ s) t :=
          continuousAt_const.sub ((Real.continuous_const_rpow hq0.ne').continuousAt (x := t))
        have hcal : ContinuousAt (fun s : ℝ ↦ Real.log (1 - q ^ s)) t :=
          ContinuousAt.comp (g := Real.log) (Real.continuousAt_log (sub_pos.mpr hu1).ne') hca1
        have hca : ContinuousAt
            (fun s : ℝ ↦ 2 * (n : ℝ) * q ^ s / (2 - 3 * (n : ℝ) * Real.log (1 - q ^ s))) t :=
          ContinuousAt.div (continuousAt_const.mul
            ((Real.continuous_const_rpow hq0.ne').continuousAt (x := t)))
            (continuousAt_const.sub (continuousAt_const.mul hcal))
            (by nlinarith)
        refine (hca.congr ?_).continuousWithinAt
        filter_upwards [Ioi_mem_nhds htp] with s hs
        exact (c0IterCost1D_rewrite hn hs).2.2.symm
    have hlogH_div : Tendsto (fun n : ℕ ↦ Real.log (harmonic n : ℝ) / (harmonic n : ℝ))
        atTop (𝓝 0) := by simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hharm
    refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨A, hA, hev_lb⟩ := hpt_lb (ε / 2) (by linarith)
      have hsub : Tendsto (fun n : ℕ ↦ (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ))
          atTop (𝓝 0) := by
        simpa [add_div] using hlogH_div.add ((tendsto_const_nhds (x := A)).div_atTop hharm)
      have hlen_lim : Tendsto (fun n : ℕ ↦
          (2 / 3 - ε / 2) * (1 - (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ)))
          atTop (𝓝 (2 / 3 - ε / 2)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hsub).const_mul (2 / 3 - ε / 2)
      have hev_all := hev_lb.and ((eventually_ge_atTop 2).and
        ((hharm.eventually (eventually_gt_atTop (A + 2))).and
          ((hlen_lim.eventually (Ioi_mem_nhds (by linarith : 2 / 3 - ε < 2 / 3 - ε / 2))).and
            (hsub.eventually (Iio_mem_nhds one_pos)))))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
      refine ⟨N, fun n hn ↦ ?_⟩
      rcases hN n hn with ⟨hlb, hn2, hH, hlow, hlt1⟩
      have hnp : 0 < (n : ℝ) := by positivity
      have hI : 0 < fullExpectedIters n := mul_pos hnp (by linarith)
      set a := A * (n : ℝ)
      set b := (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))
      have hab : a ≤ b := by
        have : (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ) < 1 := hlt1
        have h2 : Real.log (harmonic n : ℝ) + A < (harmonic n : ℝ) :=
          (div_lt_one (by linarith)).mp this
        simp only [a, b]; nlinarith
      have hbI : b ≤ fullExpectedIters n := by
        simp only [b, fullExpectedIters_eq_coupon,
          UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
        have : 0 < Real.log (harmonic n : ℝ) := Real.log_pos (by linarith)
        nlinarith
      have hci : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable (c0IterCost1D n) volume x y :=
        fun x y hx hxy ↦ ((hcont_c0 n hn2).mono fun z hz ↦ by
          rw [Set.uIcc_of_le hxy] at hz; exact Set.mem_Ici.mpr (hx.trans hz.1)).intervalIntegrable
      have hub : (∫ t in (0 : ℝ)..fullExpectedIters n, c0IterCost1D n t) / fullExpectedIters n ≤
          2 / 3 := by
        rw [div_le_iff₀ hI]
        calc (∫ t in (0 : ℝ)..fullExpectedIters n, c0IterCost1D n t)
            ≤ ∫ _t in (0 : ℝ)..fullExpectedIters n, (2 / 3 : ℝ) :=
              intervalIntegral.integral_mono_on hI.le (hci 0 _ le_rfl hI.le)
                intervalIntegrable_const fun t ht ↦ (c0IterCost1D_bounds hn2 t ht.1).2
          _ = 2 / 3 * fullExpectedIters n := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hmid : (2 / 3 - ε / 2) * (b - a) ≤
          ∫ t in (0 : ℝ)..fullExpectedIters n, c0IterCost1D n t := by
        have hsplit : (∫ t in (0 : ℝ)..fullExpectedIters n, c0IterCost1D n t) =
            ((∫ t in (0 : ℝ)..a, c0IterCost1D n t) + ∫ t in a..b, c0IterCost1D n t) +
              ∫ t in b..fullExpectedIters n, c0IterCost1D n t := by
          rw [intervalIntegral.integral_add_adjacent_intervals (hci 0 a le_rfl (by positivity))
              (hci a b (by positivity) hab),
            intervalIntegral.integral_add_adjacent_intervals (hci 0 b le_rfl (le_trans (by
              positivity) hab))
              (hci b _ (le_trans (by positivity) hab) hbI)]
        have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, c0IterCost1D n t :=
          intervalIntegral.integral_nonneg (by positivity) fun t ht ↦
            (c0IterCost1D_bounds hn2 t ht.1).1
        have h3 : 0 ≤ ∫ t in b..fullExpectedIters n, c0IterCost1D n t :=
          intervalIntegral.integral_nonneg hbI fun t ht ↦
            (c0IterCost1D_bounds hn2 t (le_trans (le_trans (by positivity) hab) ht.1)).1
        have h2 : (2 / 3 - ε / 2) * (b - a) ≤ ∫ t in a..b, c0IterCost1D n t := by
          calc (2 / 3 - ε / 2) * (b - a) = ∫ _t in a..b, (2 / 3 - ε / 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ ∫ t in a..b, c0IterCost1D n t :=
              intervalIntegral.integral_mono_on hab intervalIntegrable_const
                (hci a b (by positivity) hab) fun t ht ↦ hlb t ht.1 ht.2
        linarith
      have hlb_div : 2 / 3 - ε <
          (∫ t in (0 : ℝ)..fullExpectedIters n, c0IterCost1D n t) / fullExpectedIters n := by
        refine lt_of_lt_of_le hlow ?_
        have hba : (b - a) / fullExpectedIters n =
            1 - (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ) := by
          simp only [a, b, fullExpectedIters_eq_coupon,
            UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
          have : (n : ℝ) ≠ 0 := hnp.ne'
          have : (harmonic n : ℝ) ≠ 0 := by linarith
          field_simp; ring
        rw [← hba, ← mul_div_assoc, div_le_div_iff_of_pos_right hI]; exact hmid
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨A, hA, hev_lb⟩ := hpt_lb (min (ε / 2) (1 / 3)) (by positivity)
      set η := min (ε / 2) (1 / 3)
      have hη_le : η ≤ ε / 2 := min_le_left _ _
      have h23_pos : 0 < 2 / 3 - η := by have : η ≤ 1 / 3 := min_le_right _ _; linarith
      have hfull_atTop : Tendsto fullExpectedIters atTop atTop :=
        Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hharm
      have hup_lim : Tendsto (fun n : ℕ ↦ 2 / 3 + 1 / fullExpectedIters n)
          atTop (𝓝 (2 / 3)) := by
        simpa using (tendsto_const_nhds (x := (2 / 3 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hfull_atTop)
      have hs : Tendsto (fun n : ℕ ↦ (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ))
          atTop (𝓝 0) := by
        simpa [add_div] using hlogH_div.add ((tendsto_const_nhds (x := A)).div_atTop hharm)
      have hlo_lim : Tendsto (fun n : ℕ ↦
          (2 / 3 - η) * (1 - (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ) -
            2 / fullExpectedIters n)) atTop (𝓝 (2 / 3 - η)) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hfull_atTop)).const_mul (2 / 3 - η)
      have hev_all := hev_lb.and ((eventually_ge_atTop 2).and
        ((hharm.eventually (eventually_gt_atTop (A + 2))).and
          ((hup_lim.eventually (Iio_mem_nhds (by linarith : 2 / 3 < 2 / 3 + ε))).and
            ((hlo_lim.eventually (Ioi_mem_nhds (by linarith : 2 / 3 - ε < 2 / 3 - η))).and
              (hs.eventually (Iio_mem_nhds one_pos))))))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
      refine ⟨N, fun n hn ↦ ?_⟩
      rcases hN n hn with ⟨hlb, hn2, hH, hup, hlo, hlt1⟩
      have hnp : 0 < (n : ℝ) := by positivity
      have hI : 0 < fullExpectedIters n := mul_pos hnp (by linarith)
      have hub : (∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), c0IterCost1D n (i : ℝ)) /
          fullExpectedIters n < 2 / 3 + ε := by
        refine lt_of_le_of_lt ?_ hup
        rw [div_le_iff₀ hI, add_mul, div_mul_cancel₀ _ hI.ne']
        calc ∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), c0IterCost1D n (i : ℝ)
            ≤ ∑ _i ∈ range (⌊fullExpectedIters n⌋₊ + 1), (2 / 3 : ℝ) :=
              sum_le_sum fun i _ ↦ (c0IterCost1D_bounds hn2 (i : ℝ) (Nat.cast_nonneg i)).2
          _ = ((⌊fullExpectedIters n⌋₊ : ℝ) + 1) * (2 / 3) := by
              rw [sum_const, nsmul_eq_mul, card_range]; push_cast; rfl
          _ ≤ 2 / 3 * fullExpectedIters n + 1 := by linarith [Nat.floor_le hI.le]
      set aN := ⌊A * (n : ℝ)⌋₊ + 1
      set bN := ⌊(n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))⌋₊
      have hb_le_I : bN ≤ ⌊fullExpectedIters n⌋₊ := Nat.floor_mono (by
          simp only [fullExpectedIters_eq_coupon,
            UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
          have : 0 < Real.log (harmonic n : ℝ) := Real.log_pos (by linarith)
          nlinarith)
      have hsub_set : Icc aN bN ⊆ range (⌊fullExpectedIters n⌋₊ + 1) := fun i hi ↦
        mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
      have hcard_lb : (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) -
          A * (n : ℝ) - 2 ≤ ((Icc aN bN).card : ℝ) := by
        by_cases hle : aN ≤ bN
        · rw [_root_.Nat.card_Icc, Nat.cast_sub (by omega : aN ≤ bN + 1)]
          push_cast
          have h1 : (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) - 1 < (bN : ℝ) := by
            linarith [Nat.lt_floor_add_one ((n : ℝ) * ((harmonic n : ℝ) -
              Real.log (harmonic n : ℝ)))]
          have h2 : (⌊A * (n : ℝ)⌋₊ : ℝ) ≤ A * (n : ℝ) := Nat.floor_le (by positivity)
          simp only [aN]; push_cast; linarith
        · have h1 := Nat.lt_floor_add_one ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)))
          have h2 := Nat.floor_le (mul_nonneg hA.le hnp.le)
          have hgt : (bN : ℝ) + 1 ≤ (aN : ℝ) := by exact_mod_cast (show bN + 1 ≤ aN by omega)
          simp only [aN] at hgt; push_cast at hgt
          have : 0 ≤ ((Icc aN bN).card : ℝ) := Nat.cast_nonneg _
          linarith
      have hsum_lb : 2 / 3 - ε <
          (∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), c0IterCost1D n (i : ℝ)) /
            fullExpectedIters n := by
        refine lt_of_lt_of_le hlo ?_
        have hrew_f : 1 - (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ) -
            2 / fullExpectedIters n =
            ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) - A * (n : ℝ) - 2) /
              fullExpectedIters n := by
          simp only [fullExpectedIters_eq_coupon,
            UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
          have : (n : ℝ) ≠ 0 := hnp.ne'
          have : (harmonic n : ℝ) ≠ 0 := by linarith
          field_simp; ring
        rw [hrew_f, ← mul_div_assoc, div_le_div_iff_of_pos_right hI]
        calc (2 / 3 - η) *
                ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) - A * (n : ℝ) - 2)
            ≤ (2 / 3 - η) * ((Icc aN bN).card : ℝ) := mul_le_mul_of_nonneg_left hcard_lb h23_pos.le
          _ = ∑ _i ∈ Icc aN bN, (2 / 3 - η) := by rw [sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ Icc aN bN, c0IterCost1D n (i : ℝ) := sum_le_sum fun i hi ↦ by
              rcases mem_Icc.mp hi with ⟨h1, h2⟩
              have hi_lo : A * (n : ℝ) ≤ (i : ℝ) :=
                (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast h1)
              have hbn_nn : 0 ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) := by
                have := (div_lt_one (by linarith : 0 < (harmonic n : ℝ))).mp hlt1; nlinarith
              have hi_hi : (i : ℝ) ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) :=
                (show (i : ℝ) ≤ (bN : ℝ) by exact_mod_cast h2).trans (Nat.floor_le hbn_nn)
              exact hlb (i : ℝ) hi_lo hi_hi
          _ ≤ ∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), c0IterCost1D n (i : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub_set fun i _ _ ↦
                (c0IterCost1D_bounds hn2 (i : ℝ) (Nat.cast_nonneg i)).1
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  refine ⟨fun i hi_nn hio ↦ ?_, ?_, fun α hα ↦ ?_, ?_, hsum_and_int.1, ?_, hsum_and_int.2⟩
  · -- Regime 1: `i = o(n)` ⇒ `c0IterCost1D n (i n) → 0`
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (1 / 4) (Real.exp (-2 / (3 * ε)))
    have hδ_pos : 0 < δ := by positivity
    have hio_ev := hio.bound (show 0 < δ / 2 by positivity)
    filter_upwards [hi_nn, hio_ev, eventually_ge_atTop 2] with n hnn hbd hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (c0IterCost1D_bounds hn (i n) hnn).1]
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0]; simp [c0IterCost1D_eq_ite, hε]
    · rcases c0IterCost1D_rewrite hn hpos with ⟨hu0, hu1, hrew⟩
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos (by linarith)] at hbd
      set q : ℝ := 1 - 1 / (n : ℝ)
      have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hlog_q : -2 / (n : ℝ) ≤ Real.log q := by
        set x := 1 / (n : ℝ)
        have hxp : 0 < x := by positivity
        have hx_le : x ≤ 1 / 2 := by
          simp only [x]; rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
        have hinv : 1 / (1 - x) ≤ Real.exp (2 * x) :=
          ((div_le_iff₀ (by linarith)).mpr (by nlinarith : 1 ≤ (1 + 2 * x) * (1 - x))).trans
            (by linarith [Real.add_one_le_exp (2 * x)] : 1 + 2 * x ≤ Real.exp (2 * x))
        have hl := Real.log_le_log (one_div_pos.mpr (by linarith)) hinv
        rw [one_div, Real.log_inv, Real.log_exp] at hl
        have heq2 : -2 / (n : ℝ) = -(2 * (n : ℝ)⁻¹) := by ring
        simp only [q, x, one_div] at hl ⊢; linarith
      have h1u_le : 1 - q ^ i n ≤ δ := by
        have hlb : 1 - 2 * i n / (n : ℝ) ≤ q ^ i n := by
          calc 1 - 2 * i n / (n : ℝ) ≤ Real.exp (-(2 * i n / (n : ℝ))) := by
                linarith [Real.add_one_le_exp (-(2 * i n / (n : ℝ)))]
            _ ≤ Real.exp (Real.log q * i n) := Real.exp_le_exp.mpr (by
                have hm := mul_le_mul_of_nonneg_right hlog_q hpos.le
                linarith [show (-2 / (n : ℝ)) * i n = -(2 * i n / (n : ℝ)) by ring])
            _ = q ^ i n := (Real.rpow_def_of_pos hq0 (i n)).symm
        have : 2 * i n / (n : ℝ) ≤ δ := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hmlog_lb : 2 / (3 * ε) ≤ -Real.log (1 - q ^ i n) := by
        have hl := Real.log_le_log (sub_pos.mpr hu1) (h1u_le.trans (min_le_right _ _))
        rw [Real.log_exp] at hl; linarith [show -2 / (3 * ε) = -(2 / (3 * ε)) by ring]
      have hden_pos : 0 < 2 - 3 * (n : ℝ) * Real.log (1 - q ^ i n) := by
        have : 0 < 2 / (3 * ε) := by positivity
        nlinarith
      rw [hrew, div_lt_iff₀ hden_pos]
      have h1 : 2 * (n : ℝ) * q ^ i n < 2 * (n : ℝ) := by nlinarith
      have h2 : 2 * (n : ℝ) ≤ ε * (3 * (n : ℝ) * (-Real.log (1 - q ^ i n))) := by
        have hm := mul_le_mul_of_nonneg_left hmlog_lb (by positivity : 0 ≤ 3 * ε * (n : ℝ))
        have : 3 * ε * (n : ℝ) * (2 / (3 * ε)) = 2 * (n : ℝ) := by field_simp
        linarith
      linarith
  · -- Regime 2: `i = n`
    have hu := tendsto_one_sub_inv_pow_self
    have he1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlog_u : Tendsto (fun n : ℕ ↦ Real.log (1 - (1 - 1 / (n : ℝ)) ^ (n : ℝ)))
        atTop (𝓝 (Real.log (1 - Real.exp (-1)))) :=
      (Real.continuousAt_log he1.ne').tendsto.comp (tendsto_const_nhds.sub hu)
    have hq : Tendsto (fun n : ℕ ↦
        2 * (1 - 1 / (n : ℝ)) ^ (n : ℝ) /
          (2 / (n : ℝ) - 3 * Real.log (1 - (1 - 1 / (n : ℝ)) ^ (n : ℝ))))
        atTop (𝓝 (2 * Real.exp (-1) / (0 - 3 * Real.log (1 - Real.exp (-1))))) := by
      refine (hu.const_mul 2).div
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub (hlog_u.const_mul 3)) ?_
      have : Real.log (1 - Real.exp (-1)) < 0 :=
        Real.log_neg he1 (sub_lt_self 1 (Real.exp_pos (-1)))
      linarith
    have htarget : 2 * Real.exp (-1) / (0 - 3 * Real.log (1 - Real.exp (-1))) =
        2 / (3 * Real.exp 1 - 3 * Real.exp 1 * Real.log (Real.exp 1 - 1)) := by
      have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have hlog_eq : Real.log (1 - Real.exp (-1)) = Real.log (Real.exp 1 - 1) - 1 := by
        rw [Real.exp_neg, show 1 - (Real.exp 1)⁻¹ = (Real.exp 1 - 1) / Real.exp 1 by
          field_simp, Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp]
      rw [zero_sub, hlog_eq, Real.exp_neg]
      have hln_lt1 : Real.log (Real.exp 1 - 1) < 1 :=
        (Real.log_lt_log (by linarith) (by linarith : Real.exp 1 - 1 < Real.exp 1)).trans_eq
          (Real.log_exp 1)
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hd1 : -(3 * (Real.log (Real.exp 1 - 1) - 1)) ≠ 0 := by linarith
      have hd2 : 3 * Real.exp 1 - 3 * Real.exp 1 * Real.log (Real.exp 1 - 1) ≠ 0 := by nlinarith
      rw [div_eq_div_iff hd1 hd2]; field_simp; ring
    rw [← htarget]
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have htp : 0 < (n : ℝ) := by positivity
    rw [(c0IterCost1D_rewrite hn htp).2.2]
    have hne : (n : ℝ) ≠ 0 := htp.ne'
    field_simp
  · -- Regime 3: `i = n * (log n)^α` (`0 < α < 1`) ⇒ `→ 2 / 3`
    rcases tendsto_intermed_occupancy hα.1 hα.2 with ⟨hu0, hnu⟩
    set u : ℕ → ℝ := fun n ↦ (1 - 1 / (n : ℝ)) ^ ((n : ℝ) * Real.log (n : ℝ) ^ α)
    have huv : ∀ᶠ n in atTop, 0 < u n ∧ u n < 1 := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have htp : 0 < (n : ℝ) * Real.log (n : ℝ) ^ α :=
        mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) α)
      exact ⟨(c0IterCost1D_rewrite (by omega) htp).1, (c0IterCost1D_rewrite (by omega) htp).2.1⟩
    have hq : Tendsto
        (fun n : ℕ ↦ 2 / (2 / ((n : ℝ) * u n) + 3 * (-Real.log (1 - u n) / u n)))
        atTop (𝓝 (2 / (0 + 3 * 1))) := (tendsto_const_nhds (x := (2 : ℝ))).div
        (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hnu).add
          ((hlog1u u huv hu0).const_mul 3)) (by norm_num)
    have hq' : Tendsto (fun n : ℕ ↦ 2 / (2 / ((n : ℝ) * u n) + 3 * (-Real.log (1 - u n) / u n)))
        atTop (𝓝 (2 / 3)) := by convert hq using 2; norm_num
    refine hq'.congr' ?_
    filter_upwards [eventually_ge_atTop 3, huv] with n hn h
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have htp : 0 < (n : ℝ) * Real.log (n : ℝ) ^ α :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) α)
    rw [(c0IterCost1D_rewrite (by omega) htp).2.2]
    have hne : (n : ℝ) ≠ 0 := by linarith
    have hune : u n ≠ 0 := h.1.ne'
    have hlog : Real.log (1 - u n) < 0 := Real.log_neg (sub_pos.mpr h.2) (by linarith [h.1])
    have hden : 2 - 3 * (n : ℝ) * Real.log (1 - u n) ≠ 0 := by nlinarith
    change 2 / (2 / ((n : ℝ) * u n) + 3 * (-Real.log (1 - u n) / u n)) =
      2 * (n : ℝ) * u n / (2 - 3 * (n : ℝ) * Real.log (1 - u n))
    field_simp; ring
  · -- Regime 4: `i = n H_n` ⇒ `→ 2 / (3 + 2 e^γ)`
    set u : ℕ → ℝ := fun n ↦ (1 - 1 / (n : ℝ)) ^ fullExpectedIters n
    have hnu := UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime
    have hu0 : Tendsto u atTop (𝓝 0) := by
      refine (hnu.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := by positivity
      simp [u, fullExpectedIters_eq_coupon, mul_div_cancel_left₀ _ hne]
    have hHpos : ∀ n : ℕ, 1 ≤ n → 0 < (harmonic n : ℝ) := fun n hn ↦
      lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
        (log_add_one_le_harmonic n)
    have huv : ∀ᶠ n in atTop, 0 < u n ∧ u n < 1 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have htp : 0 < fullExpectedIters n := mul_pos (by positivity) (hHpos n (by omega))
      exact ⟨(c0IterCost1D_rewrite hn htp).1, (c0IterCost1D_rewrite hn htp).2.1⟩
    have hq : Tendsto
        (fun n : ℕ ↦ 2 * ((n : ℝ) * u n) / (2 + 3 * ((n : ℝ) * u n) * (-Real.log (1 - u n) / u n)))
        atTop (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) /
          (2 + 3 * Real.exp (-Real.eulerMascheroniConstant) * 1))) := (hnu.const_mul 2).div
        ((tendsto_const_nhds (x := (2 : ℝ))).add
          ((hnu.const_mul 3).mul (hlog1u u huv hu0)))
        (by have := Real.exp_pos (-Real.eulerMascheroniConstant); positivity)
    have hsimp : 2 * Real.exp (-Real.eulerMascheroniConstant) /
        (2 + 3 * Real.exp (-Real.eulerMascheroniConstant) * 1) =
        2 / (3 + 2 * Real.exp Real.eulerMascheroniConstant) := by
      have : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
      rw [Real.exp_neg]; field_simp; ring
    rw [← hsimp]
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2, huv] with n hn h
    have htp : 0 < fullExpectedIters n := mul_pos (by positivity) (hHpos n (by omega))
    rw [(c0IterCost1D_rewrite hn htp).2.2]
    have hune : u n ≠ 0 := h.1.ne'
    change 2 * ((n : ℝ) * u n) / (2 + 3 * ((n : ℝ) * u n) * (-Real.log (1 - u n) / u n)) =
      2 * (n : ℝ) * u n / (2 - 3 * (n : ℝ) * Real.log (1 - u n))
    field_simp; ring
  · refine (Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3) hsum_and_int.1 hharm).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by positivity
    have hh : (harmonic n : ℝ) ≠ 0 :=
      (lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
        (log_add_one_le_harmonic n)).ne'
    simp only [fullExpectedIters_eq_coupon, UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
    field_simp

/-! #### 1D Discrete Estimator `ĉ_1` Exact Antiderivative, Regimes,
  and Complexity (`main.tex:2438–2574`) -/

/-- Explicit elementary antiderivative of `c1IterCost1D n` (`main.tex:2449–2453`). -/
noncomputable def c1Antideriv1D (n : ℕ) (t : ℝ) : ℝ := let a : ℝ := ((n : ℝ) - 1) ^ ((1 : ℝ) / 3)
  let b : ℝ := ((n : ℝ) + 1) ^ ((1 : ℝ) / 3)
  let q : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  let s : ℝ := q ^ t - 1
  ((n : ℝ) / (3 * ((n : ℝ) - 1) ^ ((4 : ℝ) / 3) * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * Real.log q)) *
    (-3 * b ^ 2 * a * q ^ t + 2 * (n : ℝ) * Real.log (a * s + b) -
      (n : ℝ) * Real.log (-(a * b * s) + a ^ 2 * s ^ 2 + b ^ 2) +
      2 * Real.sqrt 3 * (n : ℝ) * Real.arctan ((2 * (a / b) * s - 1) / Real.sqrt 3) +
      3 * b ^ 2 * a)

/-- **Exact Closed-Form Definite Integral for 1D Discrete Estimator `ĉ_1`** (`main.tex:2447–2473`):
for every `n ≥ 2` and `I ≥ 0`, `∫_0^I c1IterCost1D n t dt = c1Antideriv1D n I - c1Antideriv1D n 0`,
matching the explicit `ln + arctan + π √3` formula of `main.tex:2469–2473`. -/
theorem integral_c1IterCost1D_eq_closed_form {n : ℕ} (hn : 2 ≤ n) {I : ℝ} (hI : 0 ≤ I) :
    (∫ t in (0 : ℝ)..I, c1IterCost1D n t) = ((n : ℝ) / (9 * ((n : ℝ) - 1) ^ ((4 : ℝ) / 3) *
          ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * Real.log (((n : ℝ) - 1) / (n : ℝ)))) *
        (-9 * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * (((n : ℝ) - 1) / (n : ℝ)) ^ I *
            ((n : ℝ) - 1) ^ ((1 : ℝ) / 3) + (n : ℝ) *
            (6 * Real.log (((n : ℝ) - 1) ^ ((1 : ℝ) / 3) *
                ((((n : ℝ) - 1) / (n : ℝ)) ^ I - 1) + ((n : ℝ) + 1) ^ ((1 : ℝ) / 3)) -
              3 * Real.log (-(((n : ℝ) - 1) ^ ((1 : ℝ) / 3) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) *
                  ((((n : ℝ) - 1) / (n : ℝ)) ^ I - 1)) +
                ((n : ℝ) - 1) ^ ((2 : ℝ) / 3) * ((((n : ℝ) - 1) / (n : ℝ)) ^ I - 1) ^ 2 +
                ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) + 6 * Real.sqrt 3 * Real.arctan
                ((2 * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ ((1 : ℝ) / 3) *
                    ((((n : ℝ) - 1) / (n : ℝ)) ^ I - 1) - 1) / Real.sqrt 3) +
              Real.pi * Real.sqrt 3) +
          9 * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * ((n : ℝ) - 1) ^ ((1 : ℝ) / 3)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := ((n : ℝ) - 1) ^ ((1 : ℝ) / 3)
  set b : ℝ := ((n : ℝ) + 1) ^ ((1 : ℝ) / 3)
  set q : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_eq : 1 - 1 / (n : ℝ) = q := by simp only [q]; field_simp
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq_pos hq_lt1).ne
  have ha3 : a ^ 3 = (n : ℝ) - 1 := by
    simp only [a, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (n : ℝ) - 1)]; norm_num
  have hb3 : b ^ 3 = (n : ℝ) + 1 := by
    simp only [b, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (n : ℝ) + 1)]; norm_num
  have ha2 : a ^ 2 = ((n : ℝ) - 1) ^ ((2 : ℝ) / 3) := by
    simp only [a, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (n : ℝ) - 1)]; norm_num
  have hb2 : b ^ 2 = ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
    simp only [b, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (n : ℝ) + 1)]; norm_num
  have ha4 : a ^ 4 = ((n : ℝ) - 1) ^ ((4 : ℝ) / 3) := by
    simp only [a, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (n : ℝ) - 1)]; norm_num
  have hab_lt : a < b := Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) I, HasDerivAt (c1Antideriv1D n) (c1IterCost1D n t) t := by
    intro t ht
    rw [Set.uIcc_of_le hI] at ht
    set s : ℝ := q ^ t - 1
    have hs_hi : s ≤ 0 := sub_nonpos.mpr (Real.rpow_le_one hq_pos.le hq_lt1.le ht.1)
    have hs_lo : -1 < s := by linarith [Real.rpow_pos_of_pos hq_pos t]
    have hlin_pos : 0 < a * s + b := by nlinarith
    have hquad_pos : 0 < -(a * b * s) + a ^ 2 * s ^ 2 + b ^ 2 := by
      have : -(a * b * s) + a ^ 2 * s ^ 2 + b ^ 2 = (a * s - b / 2) ^ 2 + 3 * b ^ 2 / 4 := by
        ring
      rw [this]; positivity
    have hds : HasDerivAt (fun x : ℝ ↦ q ^ x - 1) (q ^ t * Real.log q) t := by
      convert ((hasDerivAt_id' t).const_rpow hq_pos).sub_const 1 using 1; ring
    have hd1 : HasDerivAt (fun x : ℝ ↦ -3 * b ^ 2 * a * q ^ x)
        (-3 * b ^ 2 * a * (q ^ t * Real.log q)) t := by
      convert ((hasDerivAt_id' t).const_rpow hq_pos).const_mul (-3 * b ^ 2 * a) using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * (n : ℝ) * Real.log (a * (q ^ x - 1) + b))
        (2 * (n : ℝ) * (a * (q ^ t * Real.log q) / (a * s + b))) t :=
      ((((hds.const_mul a).add_const b).log hlin_pos.ne').const_mul (2 * (n : ℝ)))
    have hd3 : HasDerivAt
        (fun x : ℝ ↦ (n : ℝ) * Real.log (-(a * b * (q ^ x - 1)) + a ^ 2 * (q ^ x - 1) ^ 2 + b ^ 2))
        ((n : ℝ) * ((-(a * b * (q ^ t * Real.log q)) +
          a ^ 2 * (2 * s * (q ^ t * Real.log q))) / (-(a * b * s) + a ^ 2 * s ^ 2 + b ^ 2))) t := by
      have hq_d : HasDerivAt
          (fun x : ℝ ↦ -(a * b * (q ^ x - 1)) + a ^ 2 * (q ^ x - 1) ^ 2 + b ^ 2)
          (-(a * b * (q ^ t * Real.log q)) + a ^ 2 * (2 * s * (q ^ t * Real.log q))) t := by
        simpa [s, pow_one] using
          (((hds.const_mul (a * b)).neg).add ((hds.pow 2).const_mul (a ^ 2))).add_const (b ^ 2)
      exact (hq_d.log hquad_pos.ne').const_mul (n : ℝ)
    have hd4 : HasDerivAt
        (fun x : ℝ ↦ 2 * Real.sqrt 3 * (n : ℝ) *
          Real.arctan ((2 * (a / b) * (q ^ x - 1) - 1) / Real.sqrt 3))
        (2 * Real.sqrt 3 * (n : ℝ) * ((2 * (a / b) * (q ^ t * Real.log q) / Real.sqrt 3) /
            (1 + ((2 * (a / b) * s - 1) / Real.sqrt 3) ^ 2))) t := by
      have ha_d : HasDerivAt (fun x : ℝ ↦ (2 * (a / b) * (q ^ x - 1) - 1) / Real.sqrt 3)
          (2 * (a / b) * (q ^ t * Real.log q) / Real.sqrt 3) t :=
        (((hds.const_mul (2 * (a / b))).sub_const 1).div_const (Real.sqrt 3))
      convert (ha_d.arctan).const_mul (2 * Real.sqrt 3 * (n : ℝ)) using 1; simp only [s]; ring
    set C : ℝ := (n : ℝ) / (3 * ((n : ℝ) - 1) ^ ((4 : ℝ) / 3) *
      ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * Real.log q)
    have htot1 := (((((hd1.add hd2).sub hd3).add hd4).add_const (3 * b ^ 2 * a)).const_mul C)
    have hfn_eq : c1Antideriv1D n = fun x : ℝ ↦
        C * (-3 * b ^ 2 * a * q ^ x + 2 * (n : ℝ) * Real.log (a * (q ^ x - 1) + b) -
          (n : ℝ) * Real.log (-(a * b * (q ^ x - 1)) + a ^ 2 * (q ^ x - 1) ^ 2 + b ^ 2) +
          2 * Real.sqrt 3 * (n : ℝ) * Real.arctan ((2 * (a / b) * (q ^ x - 1) - 1) / Real.sqrt 3) +
          3 * b ^ 2 * a) := rfl
    rw [hfn_eq]
    refine HasDerivAt.congr_deriv htot1 ?_
    have hatan_den : 1 + ((2 * (a / b) * s - 1) / Real.sqrt 3) ^ 2 =
        4 * (-(a * b * s) + a ^ 2 * s ^ 2 + b ^ 2) / (3 * b ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hbne : b ≠ 0 := hb_pos.ne'
      field_simp; ring
    have hcube_fact : (a * s + b) * (-(a * b * s) + a ^ 2 * s ^ 2 + b ^ 2) =
        b ^ 3 + a ^ 3 * s ^ 3 := by ring
    have hc1_form : c1IterCost1D n t =
        (n : ℝ) * q ^ t * (1 + (-s) ^ 3) / (b ^ 3 + a ^ 3 * s ^ 3) := by
      simp only [c1IterCost1D_eq_mul, c1Hat1D_eq_div, expectedElements_eq_expectedDistinct,
        UniformOccupancy.expectedDistinctCount_eq_mul_one_sub,
        hq_eq]
      rw [mul_div_cancel_left₀ _ (by linarith : (n : ℝ) ≠ 0), sub_sub_cancel, ha3, hb3]
      have h1q : 1 - q ^ t = -s := by simp only [s]; ring
      rw [h1q, mul_div_assoc']; congr 1 <;> ring
    have hn_eq : (n : ℝ) = (b ^ 3 + a ^ 3) / 2 := by rw [ha3, hb3]; ring
    rw [hc1_form, hatan_den]
    simp only [C, ← ha4, ← hb2]
    have hane : a ≠ 0 := ha_pos.ne'
    have hbne : b ≠ 0 := hb_pos.ne'
    have hs3ne : Real.sqrt 3 ≠ 0 := hs3.ne'
    have hlne : a * s + b ≠ 0 := hlin_pos.ne'
    have hqne : -(a * b * s) + a ^ 2 * s ^ 2 + b ^ 2 ≠ 0 := hquad_pos.ne'
    have hqne' : a * s * (-b + a * s) + b ^ 2 ≠ 0 := by linarith [hquad_pos]
    have hcne : b ^ 3 + a ^ 3 * s ^ 3 ≠ 0 := by rw [← hcube_fact]; positivity
    field_simp
    rw [hn_eq]; ring
  have hci : IntervalIntegrable (c1IterCost1D n) volume 0 I := by
    have hcq : Continuous (fun x : ℝ ↦ q ^ x) := Real.continuous_const_rpow hq_pos.ne'
    have hc_eq : ContinuousOn
        (fun x : ℝ ↦ (n : ℝ) * q ^ x * (1 + (1 - q ^ x) ^ 3) / (b ^ 3 + a ^ 3 * (q ^ x - 1) ^ 3))
        (Set.uIcc 0 I) := ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by
        rw [Set.uIcc_of_le hI] at hx
        have h1 : q ^ x - 1 ≤ 0 := sub_nonpos.mpr (Real.rpow_le_one hq_pos.le hq_lt1.le hx.1)
        have h2 : -1 < q ^ x - 1 := by linarith [Real.rpow_pos_of_pos hq_pos x]
        have hf : b ^ 3 + a ^ 3 * (q ^ x - 1) ^ 3 =
            (a * (q ^ x - 1) + b) * ((a * (q ^ x - 1) - b / 2) ^ 2 + 3 * b ^ 2 / 4) := by ring
        rw [hf]; exact (mul_pos (by nlinarith) (by positivity)).ne'
    refine (hc_eq.congr fun x _ ↦ ?_).intervalIntegrable
    simp only [c1IterCost1D_eq_mul, c1Hat1D_eq_div, expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub,
      hq_eq, ha3, hb3, mul_div_cancel_left₀ _ (by linarith : (n : ℝ) ≠ 0), sub_sub_cancel,
      mul_div_assoc']
    congr 1 <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
  have hatan0 : Real.arctan (-1 / Real.sqrt 3) = -Real.pi / 6 := by
    have htan : Real.tan (-(Real.pi / 6)) = -1 / Real.sqrt 3 := by
      rw [Real.tan_neg, Real.tan_pi_div_six, neg_div]
    rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]; ring
  have hlog_b2 : 2 * (n : ℝ) * Real.log b - (n : ℝ) * Real.log (b ^ 2) = 0 := by
    rw [Real.log_pow]; push_cast; ring
  have hab_div : a / b = (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ ((1 : ℝ) / 3) :=
    (Real.div_rpow (by linarith) (by linarith) _).symm
  simp only [c1Antideriv1D, show ((n : ℝ) - 1) ^ ((1 : ℝ) / 3) = a from rfl,
    show ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) = b from rfl,
    show ((n : ℝ) - 1) / (n : ℝ) = q from rfl,
    ← ha2, ← hb2, ← ha4, ← hab_div, Real.rpow_zero, sub_self, mul_zero, zero_add, zero_pow
    (by norm_num : 2 ≠ 0), neg_zero, zero_sub, hatan0]
  have hcancel : 2 * (n : ℝ) * Real.log b - (n : ℝ) * Real.log (b ^ 2) = 0 := hlog_b2
  have hs3_cancel : 2 * Real.sqrt 3 * (n : ℝ) * (-Real.pi / 6) =
      -(n : ℝ) * (Real.pi * Real.sqrt 3) / 3 := by ring
  have hlog_b2' : Real.log (b ^ 2) = 2 * Real.log b := by rw [Real.log_pow]; push_cast; rfl
  rw [hlog_b2', hs3_cancel]
  have hane : a ≠ 0 := ha_pos.ne'
  have hbne : b ≠ 0 := hb_pos.ne'
  field_simp
  ring

private lemma c1_core_pt :
    (∀ (n : ℕ), 2 ≤ n → ∀ t : ℝ, 0 ≤ t → let u := (1 - 1 / (n : ℝ)) ^ t
      0 < u ∧ u ≤ 1 ∧ c1IterCost1D n t = (n : ℝ) * u * (1 + (1 - u) ^ 3) /
        ((n : ℝ) * u * (3 - 3 * u + u ^ 2) + 1 + (1 - u) ^ 3) ∧
      0 ≤ c1IterCost1D n t ∧ c1IterCost1D n t ≤ 1) ∧
    (∀ (n : ℕ), 2 ≤ n → ContinuousOn (c1IterCost1D n) (Set.Ici 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      (∀ t : ℝ, A * (n : ℝ) ≤ t → c1IterCost1D n t ≤ 2 / 3 + ε) ∧ (∀ t : ℝ, A * (n : ℝ) ≤ t →
        t ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) →
        2 / 3 - ε ≤ c1IterCost1D n t)) := by
  have hc1_rw : ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 ≤ t → let u := (1 - 1 / (n : ℝ)) ^ t
      0 < u ∧ u ≤ 1 ∧ c1IterCost1D n t = (n : ℝ) * u * (1 + (1 - u) ^ 3) /
            ((n : ℝ) * u * (3 - 3 * u + u ^ 2) + 1 + (1 - u) ^ 3) ∧
        0 ≤ c1IterCost1D n t ∧ c1IterCost1D n t ≤ 1 := by
    intro n hn t ht
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set q : ℝ := 1 - 1 / (n : ℝ)
    have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hq1 : q < 1 := sub_lt_self 1 (by positivity)
    set u : ℝ := q ^ t
    have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 t
    have hu1 : u ≤ 1 := Real.rpow_le_one hq0.le hq1.le ht
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hquad : 0 < 3 - 3 * u + u ^ 2 := by nlinarith [sq_nonneg (u - 3 / 2)]
    have hform : c1IterCost1D n t = (n : ℝ) * u * (1 + (1 - u) ^ 3) /
          ((n : ℝ) * u * (3 - 3 * u + u ^ 2) + 1 + (1 - u) ^ 3) := by
      simp only [c1IterCost1D_eq_mul, c1Hat1D_eq_div, expectedElements_eq_expectedDistinct,
        UniformOccupancy.expectedDistinctCount_eq_mul_one_sub,
        show 1 - 1 / (n : ℝ) = q from rfl, show q ^ t = u from rfl]
      rw [mul_div_cancel_left₀ _ (by linarith : (n : ℝ) ≠ 0), sub_sub_cancel, mul_div_assoc']
      congr 1 <;> ring
    have hle1 : 1 + (1 - u) ^ 3 ≤ 3 - 3 * u + u ^ 2 := by
      have : (3 - 3 * u + u ^ 2) - (1 + (1 - u) ^ 3) = (1 - u) * (1 + u * (1 - u)) := by ring
      nlinarith [mul_nonneg hu0.le h1u]
    refine ⟨hu0, hu1, hform, ?_, ?_⟩
    · rw [hform]; positivity
    · rw [hform]; exact div_le_one_of_le₀ (by nlinarith [mul_pos (by linarith : 0 < (n : ℝ)) hu0])
        (by positivity)
  have hcont_c1 : ∀ n ≥ 2, ContinuousOn (c1IterCost1D n) (Set.Ici 0) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set q : ℝ := 1 - 1 / (n : ℝ)
    have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    refine ContinuousOn.congr
      (f := fun t ↦ (n : ℝ) * q ^ t * (1 + (1 - q ^ t) ^ 3) /
        ((n : ℝ) * q ^ t * (3 - 3 * q ^ t + (q ^ t) ^ 2) + 1 + (1 - q ^ t) ^ 3)) ?_
      fun t ht ↦ (hc1_rw n hn t (Set.mem_Ici.mp ht)).2.2.1
    have hcq : Continuous (fun t : ℝ ↦ q ^ t) := Real.continuous_const_rpow hq0.ne'
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have hu0 : 0 < q ^ t := Real.rpow_pos_of_pos hq0 t
    have hu1 : q ^ t ≤ 1 :=
      Real.rpow_le_one hq0.le (sub_lt_self 1 (by positivity)).le (Set.mem_Ici.mp ht)
    have hquad : 0 < 3 - 3 * q ^ t + (q ^ t) ^ 2 := by nlinarith [sq_nonneg (q ^ t - 3 / 2)]
    have h1u : 0 ≤ 1 - q ^ t := sub_nonneg.mpr hu1
    positivity
  have hharm := UniformOccupancy.tendsto_harmonic_atTop
  have tc : ∀ c : ℝ, Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := fun _ ↦ tendsto_const_nhds
  have hpt_23 : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      (∀ t : ℝ, A * (n : ℝ) ≤ t → c1IterCost1D n t ≤ 2 / 3 + ε) ∧ (∀ t : ℝ, A * (n : ℝ) ≤ t →
        t ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) →
        2 / 3 - ε ≤ c1IterCost1D n t) := by
    intro ε hε
    set δ : ℝ := min (1 / 4) (ε / 4)
    have hδ_pos : 0 < δ := by positivity
    set A : ℝ := -Real.log δ + 1
    have hA_pos : 0 < A := by
      have : Real.log δ < 0 := Real.log_neg hδ_pos (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      linarith
    have hm := UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime
    have hnu_atTop : Tendsto
        (fun n : ℕ ↦ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ fullExpectedIters n * (harmonic n : ℝ))
        atTop atTop :=
      Tendsto.pos_mul_atTop (Real.exp_pos (-Real.eulerMascheroniConstant)) hm hharm
    refine ⟨A, hA_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hharm.eventually (eventually_gt_atTop 1),
      hnu_atTop.eventually (eventually_ge_atTop (1 / δ))] with n hn hH hnu
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set q : ℝ := 1 - 1 / (n : ℝ)
    have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hq1 : q < 1 := sub_lt_self 1 (by positivity)
    have hqlog : Real.log q ≤ -1 / (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hq0; simp only [q] at this
      linarith [show -1 / (n : ℝ) = -(1 / (n : ℝ)) by ring]
    have hu_small : ∀ t : ℝ, A * (n : ℝ) ≤ t → q ^ t ≤ δ := fun t htA ↦ by
      calc q ^ t ≤ q ^ (A * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le htA
        _ = Real.exp (Real.log q * (A * (n : ℝ))) := Real.rpow_def_of_pos hq0 _
        _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by
            have hm1 := mul_le_mul_of_nonneg_right hqlog (mul_nonneg hA_pos.le (Nat.cast_nonneg n))
            have hc : -1 / (n : ℝ) * (A * (n : ℝ)) = -A := by field_simp
            linarith [show -A = Real.log δ - 1 by simp only [A]; ring])
        _ = δ := Real.exp_log hδ_pos
    refine ⟨fun t htA ↦ ?_, fun t htA htB ↦ ?_⟩
    · have ht0 : 0 ≤ t := le_trans (by positivity) htA
      rcases hc1_rw n hn t ht0 with ⟨hu0, hu1, hform, _, _⟩
      set u : ℝ := q ^ t
      have huδ : u ≤ δ := hu_small t htA
      have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
      have hδε : δ ≤ ε / 4 := min_le_right _ _
      have hnum : 1 + (1 - u) ^ 3 ≤ 2 := by
        linarith [pow_le_one₀ (n := 3) (sub_nonneg.mpr hu1) (by linarith)]
      have hden : 3 * (1 - δ) ≤ 3 - 3 * u + u ^ 2 := by nlinarith [sq_nonneg u]
      have hpos_nu : 0 < (n : ℝ) * u := mul_pos (by linarith) hu0
      have h1u3 : 0 ≤ 1 + (1 - u) ^ 3 := by have := sub_nonneg.mpr hu1; positivity
      have h3d : 0 < 3 * (1 - δ) := by linarith
      have hdpos : 0 < (n : ℝ) * u * (3 - 3 * u + u ^ 2) + 1 + (1 - u) ^ 3 := by
        linarith [mul_pos hpos_nu (show 0 < 3 - 3 * u + u ^ 2 by linarith)]
      rw [hform]
      have hed : ε * δ ≤ ε / 4 := by
        linarith [mul_le_mul_of_nonneg_left hδ4 hε.le]
      have hprod : 2 ≤ (2 / 3 + ε) * (3 * (1 - δ)) := by
        have hid : (2 / 3 + ε) * (3 * (1 - δ)) = 2 - 2 * δ + 3 * ε - 3 * (ε * δ) := by ring
        rw [hid]; set x := ε * δ; linarith
      refine ((div_le_div_iff₀ hdpos h3d).mpr ?_).trans ((div_le_iff₀ h3d).mpr hprod)
      have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hpos_nu.le) h3d.le
      have hm2 := mul_le_mul_of_nonneg_left hden hpos_nu.le
      linarith
    · have ht0 : 0 ≤ t := le_trans (by positivity) htA
      rcases hc1_rw n hn t ht0 with ⟨hu0, hu1, hform, _, _⟩
      set u : ℝ := q ^ t
      have huδ : u ≤ δ := hu_small t htA
      have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
      have hδε : δ ≤ ε / 4 := min_le_right _ _
      have hboost : (harmonic n : ℝ) ≤ q ^ (-(n : ℝ) * Real.log (harmonic n : ℝ)) := by
        rw [← Real.exp_log (zero_lt_one.trans hH)]
        set L := Real.log (harmonic n : ℝ)
        rw [Real.rpow_def_of_pos hq0, Real.log_exp, Real.exp_le_exp]
        have hm1 := mul_le_mul_of_nonneg_right hqlog
          (mul_nonneg (Nat.cast_nonneg n) (Real.log_pos hH).le)
        have hc : -1 / (n : ℝ) * ((n : ℝ) * L) = -L := by field_simp
        rw [hc] at hm1; linarith [show Real.log q * (-(n : ℝ) * L) = -(Real.log q * ((n : ℝ) * L))
          by ring]
      have hnu_lb : 1 / δ ≤ (n : ℝ) * u := hnu.trans (by
        calc (n : ℝ) * q ^ fullExpectedIters n * (harmonic n : ℝ)
            ≤ (n : ℝ) * q ^ fullExpectedIters n * q ^ (-(n : ℝ) * Real.log (harmonic n : ℝ)) :=
              mul_le_mul_of_nonneg_left hboost (by positivity)
          _ = (n : ℝ) * q ^ ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))) := by
              rw [mul_assoc, ← Real.rpow_add hq0]; congr 2
              simp only [fullExpectedIters_eq_coupon,
                UniformOccupancy.couponCollectorTime_eq_mul_harmonic]; ring
          _ ≤ (n : ℝ) * u := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le htB) (by linarith))
      have h1_le : 1 ≤ δ * ((n : ℝ) * u) := by rw [mul_comm]; exact (div_le_iff₀ hδ_pos).mp hnu_lb
      have hnum_lb : 2 - 3 * δ ≤ 1 + (1 - u) ^ 3 := by
        have h3 : 0 ≤ u ^ 2 * (3 - u) := mul_nonneg (sq_nonneg u) (by linarith)
        linarith [show 1 + (1 - u) ^ 3 = 2 - 3 * u + u ^ 2 * (3 - u) by ring]
      have hquad_ub : 3 - 3 * u + u ^ 2 ≤ 3 := by
        linarith [mul_nonneg hu0.le (show 0 ≤ 3 - u by linarith)]
      have h1u_ub : 1 + (1 - u) ^ 3 ≤ 2 := by
        linarith [pow_le_one₀ (n := 3) (sub_nonneg.mpr hu1) (by linarith)]
      have hpos_nu : 0 < (n : ℝ) * u := mul_pos (by linarith) hu0
      have hqpos : 0 < 3 - 3 * u + u ^ 2 := by nlinarith [sq_nonneg (u - 3 / 2)]
      have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      rw [hform, le_div_iff₀ (by positivity)]
      have hden_ub : (n : ℝ) * u * (3 - 3 * u + u ^ 2) + 1 + (1 - u) ^ 3 ≤
          (3 + 2 * δ) * ((n : ℝ) * u) := by
        linarith [mul_le_mul_of_nonneg_left hquad_ub hpos_nu.le]
      have h23_le : (2 / 3 - ε) * (3 + 2 * δ) ≤ 2 - 3 * δ := by nlinarith
      by_cases hsign : 0 ≤ 2 / 3 - ε
      · exact (mul_le_mul_of_nonneg_left hden_ub hsign).trans
          ((by linarith [mul_le_mul_of_nonneg_right h23_le hpos_nu.le] :
            (2 / 3 - ε) * ((3 + 2 * δ) * ((n : ℝ) * u)) ≤ (2 - 3 * δ) * ((n : ℝ) * u)).trans
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnum_lb hpos_nu.le))
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
  exact ⟨hc1_rw, hcont_c1, hpt_23⟩

private lemma c1_int_lim : Tendsto (fun n : ℕ ↦ (∫ t in (0 : ℝ)..fullExpectedIters n,
    c1IterCost1D n t) / fullExpectedIters n) atTop (𝓝 (2 / 3)) := by
  obtain ⟨hc1_rw, hcont_c1, hpt_23⟩ := c1_core_pt
  have hharm := UniformOccupancy.tendsto_harmonic_atTop
  have tc : ∀ c : ℝ, Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := fun _ ↦ tendsto_const_nhds
  have hlogH_div : Tendsto (fun n : ℕ ↦ Real.log (harmonic n : ℝ) / (harmonic n : ℝ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hharm
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨A, hA, hev⟩ := hpt_23 (min (ε / 2) (1 / 3)) (by positivity)
  set η := min (ε / 2) (1 / 3)
  have hη : η ≤ ε / 2 := min_le_left _ _
  have h23_pos : 0 < 2 / 3 - η := by have : η ≤ 1 / 3 := min_le_right _ _; linarith
  have hup_lim : Tendsto (fun n : ℕ ↦ A / (harmonic n : ℝ) + (2 / 3 + η))
      atTop (𝓝 (2 / 3 + η)) := by
    simpa using ((tc A).div_atTop hharm).add tendsto_const_nhds
  have hs : Tendsto (fun n : ℕ ↦ (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ))
      atTop (𝓝 0) := by simpa [add_div] using hlogH_div.add ((tc A).div_atTop hharm)
  have hlo_lim : Tendsto (fun n : ℕ ↦
      (2 / 3 - η) * (1 - (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ)))
      atTop (𝓝 (2 / 3 - η)) := by simpa using ((tc 1).sub hs).const_mul (2 / 3 - η)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and ((eventually_ge_atTop 2).and
    ((hharm.eventually (eventually_gt_atTop (A + 2))).and
      ((hup_lim.eventually (Iio_mem_nhds (by linarith : 2 / 3 + η < 2 / 3 + ε))).and
        ((hlo_lim.eventually (Ioi_mem_nhds (by linarith : 2 / 3 - ε < 2 / 3 - η))).and
          (hs.eventually (Iio_mem_nhds one_pos)))))))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨⟨hpt_u, hpt_l⟩, hn2, hH, hup, hlo, hlt1⟩
  have hnp : 0 < (n : ℝ) := by positivity
  have hI : 0 < fullExpectedIters n := mul_pos hnp (by linarith)
  set a := A * (n : ℝ)
  set b := (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))
  have hab : a ≤ b := by
    have := (div_lt_one (by linarith : 0 < (harmonic n : ℝ))).mp hlt1
    simp only [a, b]; nlinarith
  have hbI : b ≤ fullExpectedIters n := by
    simp only [b, fullExpectedIters_eq_coupon,
      UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
    have := Real.log_pos (by linarith : 1 < (harmonic n : ℝ)); nlinarith
  have hci : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable (c1IterCost1D n) volume x y :=
    fun x y hx hxy ↦ ((hcont_c1 n hn2).mono fun z hz ↦ by
      rw [Set.uIcc_of_le hxy] at hz; exact Set.mem_Ici.mpr (hx.trans hz.1)).intervalIntegrable
  have hub : (∫ t in (0 : ℝ)..fullExpectedIters n, c1IterCost1D n t) / fullExpectedIters n <
      2 / 3 + ε := by
    refine lt_of_le_of_lt ?_ hup
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 a le_rfl (by positivity))
      (hci a _ (by positivity) (hab.trans hbI)), div_le_iff₀ hI]
    have h1 : (∫ t in (0 : ℝ)..a, c1IterCost1D n t) ≤ a := by
      calc (∫ t in (0 : ℝ)..a, c1IterCost1D n t) ≤ ∫ _t in (0 : ℝ)..a, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by positivity) (hci 0 a le_rfl (by positivity))
              intervalIntegrable_const fun t ht ↦ (hc1_rw n hn2 t ht.1).2.2.2.2
        _ = a := by simp
    have h2 : (∫ t in a..fullExpectedIters n, c1IterCost1D n t) ≤
        (2 / 3 + η) * fullExpectedIters n := by
      calc (∫ t in a..fullExpectedIters n, c1IterCost1D n t)
          ≤ ∫ _t in a..fullExpectedIters n, (2 / 3 + η) :=
            intervalIntegral.integral_mono_on (hab.trans hbI)
              (hci a _ (by positivity) (hab.trans hbI))
              intervalIntegrable_const fun t ht ↦ hpt_u t ht.1
        _ = (fullExpectedIters n - a) * (2 / 3 + η) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (2 / 3 + η) * fullExpectedIters n := by
            have ha0 : 0 < a := by positivity
            have h23 : 0 < 2 / 3 + η := by positivity
            linarith [mul_pos ha0 h23]
    have haI : A / (harmonic n : ℝ) * fullExpectedIters n = a := by
      simp only [a, fullExpectedIters_eq_coupon,
        UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
      have : (harmonic n : ℝ) ≠ 0 := by linarith
      field_simp
    nlinarith
  have hlb : 2 / 3 - ε <
      (∫ t in (0 : ℝ)..fullExpectedIters n, c1IterCost1D n t) / fullExpectedIters n := by
    refine lt_of_lt_of_le hlo ?_
    have hsplit : (∫ t in (0 : ℝ)..fullExpectedIters n, c1IterCost1D n t) =
        ((∫ t in (0 : ℝ)..a, c1IterCost1D n t) + ∫ t in a..b, c1IterCost1D n t) +
          ∫ t in b..fullExpectedIters n, c1IterCost1D n t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hci 0 a le_rfl (by positivity))
          (hci a b (by positivity) hab),
        intervalIntegral.integral_add_adjacent_intervals (hci 0 b le_rfl (le_trans (by
          positivity) hab))
          (hci b _ (le_trans (by positivity) hab) hbI)]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, c1IterCost1D n t :=
      intervalIntegral.integral_nonneg (by positivity) fun t ht ↦ (hc1_rw n hn2 t ht.1).2.2.2.1
    have h3 : 0 ≤ ∫ t in b..fullExpectedIters n, c1IterCost1D n t :=
      intervalIntegral.integral_nonneg hbI fun t ht ↦
        (hc1_rw n hn2 t (le_trans (le_trans (by positivity) hab) ht.1)).2.2.2.1
    have h2 : (2 / 3 - η) * (b - a) ≤ ∫ t in a..b, c1IterCost1D n t := by
      calc (2 / 3 - η) * (b - a) = ∫ _t in a..b, (2 / 3 - η) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in a..b, c1IterCost1D n t :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hci a b (by positivity) hab) fun t ht ↦ hpt_l t ht.1 ht.2
    have hba : (b - a) / fullExpectedIters n =
        1 - (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ) := by
      simp only [a, b, fullExpectedIters_eq_coupon,
        UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
      have : (n : ℝ) ≠ 0 := hnp.ne'
      have : (harmonic n : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [← hba, ← mul_div_assoc, div_le_div_iff_of_pos_right hI]; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma c1_sum_lim : Tendsto (fun n : ℕ ↦ (∑ i ∈ range (⌊fullExpectedIters n⌋₊ +
    1), c1IterCost1D n (i : ℝ)) / fullExpectedIters n) atTop (𝓝 (2 / 3)) := by
  obtain ⟨hc1_rw, _, hpt_23⟩ := c1_core_pt
  have hharm := UniformOccupancy.tendsto_harmonic_atTop
  have tc : ∀ c : ℝ, Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := fun _ ↦ tendsto_const_nhds
  have hlogH_div : Tendsto (fun n : ℕ ↦ Real.log (harmonic n : ℝ) / (harmonic n : ℝ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hharm
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨A, hA, hev⟩ := hpt_23 (min (ε / 2) (1 / 3)) (by positivity)
  set η := min (ε / 2) (1 / 3)
  have hη : η ≤ ε / 2 := min_le_left _ _
  have h23_pos : 0 < 2 / 3 - η := by have : η ≤ 1 / 3 := min_le_right _ _; linarith
  have hfull_atTop : Tendsto fullExpectedIters atTop atTop :=
    Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hharm
  have hup_lim : Tendsto
      (fun n : ℕ ↦ A / (harmonic n : ℝ) + 2 / fullExpectedIters n + (2 / 3 + η))
      atTop (𝓝 (2 / 3 + η)) := by
    simpa using (((tc A).div_atTop hharm).add
      ((tc 2).div_atTop hfull_atTop)).add tendsto_const_nhds
  have hs : Tendsto (fun n : ℕ ↦ (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ))
      atTop (𝓝 0) := by simpa [add_div] using hlogH_div.add ((tc A).div_atTop hharm)
  have hlo_lim : Tendsto (fun n : ℕ ↦
      (2 / 3 - η) * (1 - (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ) -
        2 / fullExpectedIters n)) atTop (𝓝 (2 / 3 - η)) := by
    simpa using (((tc 1).sub hs).sub ((tc 2).div_atTop hfull_atTop)).const_mul (2 / 3 - η)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and ((eventually_ge_atTop 2).and
    ((hharm.eventually (eventually_gt_atTop (A + 2))).and
      ((hup_lim.eventually (Iio_mem_nhds (by linarith : 2 / 3 + η < 2 / 3 + ε))).and
        ((hlo_lim.eventually (Ioi_mem_nhds (by linarith : 2 / 3 - ε < 2 / 3 - η))).and
          (hs.eventually (Iio_mem_nhds one_pos)))))))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨⟨hpt_u, hpt_l⟩, hn2, hH, hup, hlo, hlt1⟩
  have hnp : 0 < (n : ℝ) := by positivity
  have hI : 0 < fullExpectedIters n := mul_pos hnp (by linarith)
  set aN := ⌊A * (n : ℝ)⌋₊ + 1
  set bN := ⌊(n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))⌋₊
  set LN := ⌊fullExpectedIters n⌋₊
  have hub : (∑ i ∈ range (LN + 1), c1IterCost1D n (i : ℝ)) / fullExpectedIters n <
      2 / 3 + ε := by
    refine lt_of_le_of_lt ?_ hup
    rw [div_le_iff₀ hI]
    have hpt_each : ∀ i ∈ range (LN + 1),
        c1IterCost1D n (i : ℝ) ≤ (if i < aN then 1 else 2 / 3 + η) := by
      intro i _
      split_ifs with hlt
      · exact (hc1_rw n hn2 (i : ℝ) (Nat.cast_nonneg i)).2.2.2.2
      · exact hpt_u (i : ℝ)
          ((Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (by omega : aN ≤ i)))
    have h23p : 0 < 2 / 3 + η := by positivity
    calc ∑ i ∈ range (LN + 1), c1IterCost1D n (i : ℝ)
        ≤ ∑ i ∈ range (LN + 1), ((2 / 3 + η) + if i < aN then (1 : ℝ) else 0) :=
          sum_le_sum fun i hi ↦ (hpt_each i hi).trans (by split_ifs <;> linarith)
      _ = ((LN : ℝ) + 1) * (2 / 3 + η) + (((range (LN + 1)).filter (· < aN)).card : ℝ) := by
          rw [sum_add_distrib, sum_const, sum_boole, nsmul_eq_mul, card_range]; push_cast; rfl
      _ ≤ (fullExpectedIters n + 1) * (2 / 3 + η) + (A * (n : ℝ) + 1) := by
          have hcl : (((range (LN + 1)).filter (· < aN)).card : ℝ) ≤ (aN : ℝ) := by
            exact_mod_cast (card_le_card fun x hx ↦ mem_range.mpr (mem_filter.mp hx).2).trans
              (card_range aN).le
          have haN_le : (aN : ℝ) ≤ A * (n : ℝ) + 1 := by
            simp only [aN]; push_cast; linarith [Nat.floor_le (mul_nonneg hA.le hnp.le)]
          have hL : (LN : ℝ) ≤ fullExpectedIters n := Nat.floor_le hI.le
          linarith [mul_le_mul_of_nonneg_right hL h23p.le]
      _ ≤ (A / (harmonic n : ℝ) + 2 / fullExpectedIters n + (2 / 3 + η)) *
          fullExpectedIters n := by
          have haI : A / (harmonic n : ℝ) * fullExpectedIters n = A * (n : ℝ) := by
            have hHn : (harmonic n : ℝ) ≠ 0 := by linarith
            simp only [fullExpectedIters_eq_coupon,
              UniformOccupancy.couponCollectorTime_eq_mul_harmonic]; field_simp
          have h2I : 2 / fullExpectedIters n * fullExpectedIters n = 2 := div_mul_cancel₀ 2 hI.ne'
          have h23_le1 : 2 / 3 + η ≤ 1 := by linarith [show η ≤ 1 / 3 from min_le_right _ _]
          linarith
  have hlb : 2 / 3 - ε <
      (∑ i ∈ range (LN + 1), c1IterCost1D n (i : ℝ)) / fullExpectedIters n := by
    refine lt_of_lt_of_le hlo ?_
    have hb_le : bN ≤ LN := Nat.floor_mono (by
      simp only [fullExpectedIters_eq_coupon, UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
      have := Real.log_pos (by linarith : 1 < (harmonic n : ℝ)); nlinarith)
    have hsub_set : Icc aN bN ⊆ range (LN + 1) := fun i hi ↦
      mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
    have hcard_lb : (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) -
        A * (n : ℝ) - 2 ≤ ((Icc aN bN).card : ℝ) := by
      by_cases hle : aN ≤ bN
      · rw [_root_.Nat.card_Icc, Nat.cast_sub (by omega : aN ≤ bN + 1)]
        simp only [aN]; push_cast
        linarith [Nat.lt_floor_add_one ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))),
          Nat.floor_le (mul_nonneg hA.le hnp.le)]
      · have hgt : (bN : ℝ) + 1 ≤ (aN : ℝ) := by exact_mod_cast (show bN + 1 ≤ aN by omega)
        simp only [aN] at hgt; push_cast at hgt
        linarith [Nat.lt_floor_add_one ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))),
          Nat.floor_le (mul_nonneg hA.le hnp.le), Nat.cast_nonneg (α := ℝ) (Icc aN bN).card]
    have hrew_f : 1 - (Real.log (harmonic n : ℝ) + A) / (harmonic n : ℝ) -
        2 / fullExpectedIters n =
        ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) - A * (n : ℝ) - 2) /
          fullExpectedIters n := by
      simp only [fullExpectedIters_eq_coupon, UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
      have : (n : ℝ) ≠ 0 := hnp.ne'; have : (harmonic n : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [hrew_f, ← mul_div_assoc, div_le_div_iff_of_pos_right hI]
    calc (2 / 3 - η) * ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) - A * (n : ℝ) - 2)
        ≤ (2 / 3 - η) * ((Icc aN bN).card : ℝ) := mul_le_mul_of_nonneg_left hcard_lb h23_pos.le
      _ = ∑ _i ∈ Icc aN bN, (2 / 3 - η) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Icc aN bN, c1IterCost1D n (i : ℝ) := sum_le_sum fun i hi ↦ by
          rcases mem_Icc.mp hi with ⟨h1, h2⟩
          have hbn_nn : 0 ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) := by
            have := (div_lt_one (by linarith : 0 < (harmonic n : ℝ))).mp hlt1; nlinarith
          exact hpt_l (i : ℝ) ((Nat.lt_floor_add_one _).le.trans (by exact_mod_cast h1))
            ((show (i : ℝ) ≤ (bN : ℝ) by exact_mod_cast h2).trans (Nat.floor_le hbn_nn))
      _ ≤ ∑ i ∈ range (LN + 1), c1IterCost1D n (i : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub_set fun i _ _ ↦
            (hc1_rw n hn2 (i : ℝ) (Nat.cast_nonneg i)).2.2.2.1
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **1D Discrete Estimator `ĉ_1` Regime Limits and Average-Case Complexity**
(`main.tex:2478–2574`): establishes all four per-iteration regime limits (`i = o(n) → 1`,
`i = n → (2 e - 1)(e(e - 1) + 1) / (e (3 e (e - 1) + 1))`, `i = n ln^α n → 2 / 3`, and
`i = n H_n → 2 / (3 + 2 e^γ)`), sublinear equivalence `T_avg(n, I_n) / I_n → 1` for `I_n = o(n)`,
and full coupon-collector limits `T_avg(n) / (n H_n) → 2 / 3` and `T_avg(n) / n → +∞` for both
the continuous integral and the discrete sum. -/
theorem avgCase_c1Estimator_1D :
    (∀ i : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ i n) → i =o[atTop] (fun n : ℕ ↦ (n : ℝ)) →
      Tendsto (fun n : ℕ ↦ c1IterCost1D n (i n)) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ ↦ c1IterCost1D n (n : ℝ)) atTop
      (𝓝 ((2 * Real.exp 1 - 1) * (Real.exp 1 * (Real.exp 1 - 1) + 1) /
        (Real.exp 1 * (3 * Real.exp 1 * (Real.exp 1 - 1) + 1)))) ∧ (∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ c1IterCost1D n ((n : ℝ) * Real.log (n : ℝ) ^ α)) atTop (𝓝 (2 / 3))) ∧
    Tendsto (fun n : ℕ ↦ c1IterCost1D n (fullExpectedIters n)) atTop
      (𝓝 (2 / (3 + 2 * Real.exp Real.eulerMascheroniConstant))) ∧
    (∀ I : ℕ → ℝ, Tendsto I atTop atTop → I =o[atTop] (fun n : ℕ ↦ (n : ℝ)) →
      Tendsto (fun n : ℕ ↦ (∫ t in (0 : ℝ)..I n, c1IterCost1D n t) / I n) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ ↦
      (∫ t in (0 : ℝ)..fullExpectedIters n, c1IterCost1D n t) / fullExpectedIters n)
      atTop (𝓝 (2 / 3)) ∧
    Tendsto (fun n : ℕ ↦ (∫ t in (0 : ℝ)..fullExpectedIters n, c1IterCost1D n t) / (n : ℝ))
      atTop atTop ∧ Tendsto (fun n : ℕ ↦
      (∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), c1IterCost1D n (i : ℝ)) / fullExpectedIters n)
      atTop (𝓝 (2 / 3)) := by
  obtain ⟨hc1_rw, hcont_c1, _⟩ := c1_core_pt
  have hint_and_sum := And.intro c1_int_lim c1_sum_lim
  have hharm := UniformOccupancy.tendsto_harmonic_atTop
  have tc : ∀ c : ℝ, Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := fun _ ↦ tendsto_const_nhds
  have hu_to1 : ∀ i : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ i n) → i =o[atTop] (fun n : ℕ ↦ (n : ℝ)) →
      Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ i n) atTop (𝓝 1) := by
    intro i hinn hio
    have hlog0 : Tendsto (fun n : ℕ ↦ i n * Real.log (1 - 1 / (n : ℝ))) atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ i n / (n : ℝ)) atTop (𝓝 0) := hio.tendsto_div_nhds_zero
      have hmlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - 1 / (n : ℝ))) atTop (𝓝 (-1)) := by
        have harg : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝[<] 1) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
                  ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop),
             by filter_upwards [eventually_ge_atTop 1] with n _
                exact Set.mem_Iio.mpr (sub_lt_self 1 (by positivity))⟩
        refine (tendsto_log_div_sub_one_nhdsLT.comp harg).neg.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        have hne : (n : ℝ) ≠ 0 := by positivity
        simp only [Function.comp_apply]; field_simp; ring
      have hq := hdiv0.mul hmlog; rw [zero_mul] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      have hne : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hex := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hlog0
    rw [Real.exp_zero] at hex
    refine hex.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    simp only [Function.comp_apply, Real.rpow_def_of_pos hq, mul_comm]
  refine ⟨fun i hinn hio ↦ ?_, ?_, fun α hα ↦ ?_, ?_, fun I hI hio ↦ ?_,
    hint_and_sum.1, ?_, hint_and_sum.2⟩
  · -- Regime 1: `i = o(n)` ⇒ `u → 1`, `c1IterCost1D → 1 / (1 + 0) = 1`
    set u : ℕ → ℝ := fun n ↦ (1 - 1 / (n : ℝ)) ^ i n
    have hu1 := hu_to1 i hinn hio
    have hnum : Tendsto (fun n : ℕ ↦ u n * (1 + (1 - u n) ^ 3)) atTop (𝓝 1) := by
      convert hu1.mul ((tc 1).add (((tc 1).sub hu1).pow 3)) using 2; norm_num
    have hden : Tendsto (fun n : ℕ ↦ u n * (3 - 3 * u n + u n ^ 2) +
        (1 + (1 - u n) ^ 3) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ u n * (3 - 3 * u n + u n ^ 2)) atTop (𝓝 1) := by
        convert hu1.mul (((tc 3).sub (hu1.const_mul 3)).add (hu1.pow 2)) using 2; norm_num
      have h2 : Tendsto (fun n : ℕ ↦ (1 + (1 - u n) ^ 3) / (n : ℝ)) atTop (𝓝 0) :=
        ((tc 1).add (((tc 1).sub hu1).pow 3)).div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    have hq := hnum.div hden one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hinn] with n hn hnn
    rw [(hc1_rw n hn (i n) hnn).2.2.1]
    have hne : (n : ℝ) ≠ 0 := by positivity
    change u n * (1 + (1 - u n) ^ 3) /
        (u n * (3 - 3 * u n + u n ^ 2) + (1 + (1 - u n) ^ 3) / (n : ℝ)) =
      (n : ℝ) * u n * (1 + (1 - u n) ^ 3) /
        ((n : ℝ) * u n * (3 - 3 * u n + u n ^ 2) + 1 + (1 - u n) ^ 3)
    field_simp; ring
  · -- Regime 2: `i = n`
    set u : ℕ → ℝ := fun n ↦ (1 - 1 / (n : ℝ)) ^ (n : ℝ)
    have hu := tendsto_one_sub_inv_pow_self
    set e1 := Real.exp (-1)
    have hnum : Tendsto (fun n : ℕ ↦ u n * (1 + (1 - u n) ^ 3))
        atTop (𝓝 (e1 * (1 + (1 - e1) ^ 3))) := hu.mul ((tc 1).add (((tc 1).sub hu).pow 3))
    have hden : Tendsto
        (fun n : ℕ ↦ u n * (3 - 3 * u n + u n ^ 2) + (1 + (1 - u n) ^ 3) / (n : ℝ))
        atTop (𝓝 (e1 * (3 - 3 * e1 + e1 ^ 2) + 0)) :=
      (hu.mul (((tc 3).sub (hu.const_mul 3)).add (hu.pow 2))).add
        (((tc 1).add (((tc 1).sub hu).pow 3)).div_atTop tendsto_natCast_atTop_atTop)
    have hd_pos : 0 < e1 * (3 - 3 * e1 + e1 ^ 2) :=
      mul_pos (Real.exp_pos _) (by nlinarith [sq_nonneg (e1 - 3 / 2)])
    have hsimp : e1 * (1 + (1 - e1) ^ 3) / (e1 * (3 - 3 * e1 + e1 ^ 2) + 0) =
        (2 * Real.exp 1 - 1) * (Real.exp 1 * (Real.exp 1 - 1) + 1) /
          (Real.exp 1 * (3 * Real.exp 1 * (Real.exp 1 - 1) + 1)) := by
      simp only [e1, Real.exp_neg, add_zero]
      have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp; ring
    rw [← hsimp]
    refine (hnum.div hden (by linarith)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [(hc1_rw n hn (n : ℝ) (Nat.cast_nonneg n)).2.2.1]
    have hne : (n : ℝ) ≠ 0 := by positivity
    change u n * (1 + (1 - u n) ^ 3) /
        (u n * (3 - 3 * u n + u n ^ 2) + (1 + (1 - u n) ^ 3) / (n : ℝ)) =
      (n : ℝ) * u n * (1 + (1 - u n) ^ 3) /
        ((n : ℝ) * u n * (3 - 3 * u n + u n ^ 2) + 1 + (1 - u n) ^ 3)
    field_simp; ring
  · -- Regime 3: `i = n * (log n)^α` (`0 < α < 1`) ⇒ `→ 2 / 3`
    rcases tendsto_intermed_occupancy hα.1 hα.2 with ⟨hu0, hnu⟩
    set u : ℕ → ℝ := fun n ↦ (1 - 1 / (n : ℝ)) ^ ((n : ℝ) * Real.log (n : ℝ) ^ α)
    have hnum : Tendsto (fun n : ℕ ↦ 1 + (1 - u n) ^ 3) atTop (𝓝 2) := by
      convert (tc 1).add (((tc 1).sub hu0).pow 3) using 2; norm_num
    have hden : Tendsto
        (fun n : ℕ ↦ (3 - 3 * u n + u n ^ 2) + (1 + (1 - u n) ^ 3) / ((n : ℝ) * u n))
        atTop (𝓝 3) := by
      convert (((tc 3).sub (hu0.const_mul 3)).add (hu0.pow 2)).add (hnum.div_atTop hnu) using 2
      norm_num
    refine (hnum.div hden (by norm_num)).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ht0 : 0 ≤ (n : ℝ) * Real.log (n : ℝ) ^ α :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_pos (by linarith)).le α)
    rcases hc1_rw n (by omega) _ ht0 with ⟨hup, _, hform, _, _⟩
    rw [hform]
    have hne : (n : ℝ) ≠ 0 := by linarith
    have hune : u n ≠ 0 := hup.ne'
    change (1 + (1 - u n) ^ 3) / (3 - 3 * u n + u n ^ 2 + (1 + (1 - u n) ^ 3) / ((n : ℝ) * u n)) =
      (n : ℝ) * u n * (1 + (1 - u n) ^ 3) /
        ((n : ℝ) * u n * (3 - 3 * u n + u n ^ 2) + 1 + (1 - u n) ^ 3)
    field_simp; ring
  · -- Regime 4: `i = n H_n` ⇒ `→ 2 / (3 + 2 e^γ)`
    set u : ℕ → ℝ := fun n ↦ (1 - 1 / (n : ℝ)) ^ fullExpectedIters n
    have hnu := UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime
    have hu0 : Tendsto u atTop (𝓝 0) := by
      refine (hnu.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := by positivity
      simp [u, fullExpectedIters_eq_coupon, mul_div_cancel_left₀ _ hne]
    have hnum : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n * (1 + (1 - u n) ^ 3))
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) * 2)) := by
      convert hnu.mul ((tc 1).add (((tc 1).sub hu0).pow 3)) using 2; norm_num
    have hden : Tendsto
        (fun n : ℕ ↦ (n : ℝ) * u n * (3 - 3 * u n + u n ^ 2) + (1 + (1 - u n) ^ 3))
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) * 3 + 2)) := by
      convert (hnu.mul (((tc 3).sub (hu0.const_mul 3)).add (hu0.pow 2))).add
        ((tc 1).add (((tc 1).sub hu0).pow 3)) using 2; norm_num
    have hsimp : Real.exp (-Real.eulerMascheroniConstant) * 2 /
        (Real.exp (-Real.eulerMascheroniConstant) * 3 + 2) =
        2 / (3 + 2 * Real.exp Real.eulerMascheroniConstant) := by
      rw [Real.exp_neg]
      have : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    rw [← hsimp]
    refine (hnum.div hden
      (by have := Real.exp_pos (-Real.eulerMascheroniConstant); positivity)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hHn : 0 ≤ (harmonic n : ℝ) :=
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))).trans
        (log_add_one_le_harmonic n)
    dsimp only [Pi.div_apply]
    rw [(hc1_rw n hn (fullExpectedIters n) (mul_nonneg (Nat.cast_nonneg n) hHn)).2.2.1]
    simp only [u]; ring
  · -- Sublinear `I = o(n)`: `(∫_0^{I n} c1IterCost1D n t) / I n → 1`
    have hu1 := hu_to1 I (hI.eventually (eventually_ge_atTop 0)) hio
    set uI : ℕ → ℝ := fun n ↦ (1 - 1 / (n : ℝ)) ^ I n
    have hlb_lim : Tendsto
        (fun n : ℕ ↦ uI n / ((3 - 2 * uI n) + 2 / (n : ℝ))) atTop (𝓝 1) := by
      convert hu1.div (((tc 3).sub (hu1.const_mul 2)).add
        ((tc 2).div_atTop tendsto_natCast_atTop_atTop)) (by norm_num) using 2
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hI.eventually (eventually_gt_atTop 0)] with n hn hi
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      set q : ℝ := 1 - 1 / (n : ℝ)
      have hq0 : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hq1 : q < 1 := sub_lt_self 1 (by positivity)
      have hci : IntervalIntegrable (c1IterCost1D n) volume 0 (I n) :=
        ((hcont_c1 n hn).mono fun z hz ↦ by
          rw [Set.uIcc_of_le hi.le] at hz; exact Set.mem_Ici.mpr hz.1).intervalIntegrable
      rw [le_div_iff₀ hi]
      calc uI n / (3 - 2 * uI n + 2 / (n : ℝ)) * I n
          = ∫ _t in (0 : ℝ)..I n, uI n / (3 - 2 * uI n + 2 / (n : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in (0 : ℝ)..I n, c1IterCost1D n t :=
            intervalIntegral.integral_mono_on hi.le intervalIntegrable_const hci fun t ht ↦ by
              rcases hc1_rw n hn t ht.1 with ⟨hu0, hu1_le, hform, _, _⟩
              set u := q ^ t
              have hu_ge : uI n ≤ u := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le ht.2
              have huI_le1 : uI n ≤ 1 := hu_ge.trans hu1_le
              have huI_pos : 0 < uI n := Real.rpow_pos_of_pos hq0 (I n)
              have hquad_le : u * (3 - 3 * u + u ^ 2) ≤ 3 - 2 * uI n := by
                have : 3 - 3 * u + u ^ 2 ≤ 3 - 2 * u := by
                  nlinarith [mul_nonneg hu0.le (sub_nonneg.mpr hu1_le)]
                nlinarith
              have h1u_b : 0 ≤ (1 - u) ^ 3 ∧ (1 - u) ^ 3 ≤ 1 :=
                ⟨by have := sub_nonneg.mpr hu1_le; positivity,
                 pow_le_one₀ (sub_nonneg.mpr hu1_le) (by linarith)⟩
              have hq_pos : 0 < 3 - 3 * u + u ^ 2 := by nlinarith [sq_nonneg (u - 3 / 2)]
              rw [hform, div_le_div_iff₀ (by linarith [show 0 < 2 / (n : ℝ) by positivity])
                (by positivity)]
              have hden_le : (n : ℝ) * u * (3 - 3 * u + u ^ 2) + 1 + (1 - u) ^ 3 ≤
                  (n : ℝ) * (3 - 2 * uI n + 2 / (n : ℝ)) := by
                have : (n : ℝ) * (2 / (n : ℝ)) = 2 := mul_div_cancel₀ 2 (by linarith)
                nlinarith
              calc uI n * ((n : ℝ) * u * (3 - 3 * u + u ^ 2) + 1 + (1 - u) ^ 3)
                  ≤ uI n * ((n : ℝ) * (3 - 2 * uI n + 2 / (n : ℝ))) :=
                    mul_le_mul_of_nonneg_left hden_le huI_pos.le
                _ ≤ (n : ℝ) * u * (1 + (1 - u) ^ 3) * (3 - 2 * uI n + 2 / (n : ℝ)) := by
                    have hpos_d : 0 < 3 - 2 * uI n + 2 / (n : ℝ) := by
                      linarith [show 0 < 2 / (n : ℝ) by positivity]
                    have h1 : (n : ℝ) * uI n ≤ (n : ℝ) * u * (1 + (1 - u) ^ 3) :=
                      (mul_le_mul_of_nonneg_left hu_ge (Nat.cast_nonneg n)).trans
                        (le_mul_of_one_le_right (by positivity) (by linarith [h1u_b.1]))
                    linarith [mul_le_mul_of_nonneg_right h1 hpos_d.le]
    · filter_upwards [eventually_ge_atTop 2, hI.eventually (eventually_gt_atTop 0)] with n hn hi
      have hci : IntervalIntegrable (c1IterCost1D n) volume 0 (I n) :=
        ((hcont_c1 n hn).mono fun z hz ↦ by
          rw [Set.uIcc_of_le hi.le] at hz; exact Set.mem_Ici.mpr hz.1).intervalIntegrable
      rw [div_le_one hi]
      calc (∫ t in (0 : ℝ)..I n, c1IterCost1D n t) ≤ ∫ _t in (0 : ℝ)..I n, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hi.le hci intervalIntegrable_const fun t ht ↦
              (hc1_rw n hn t ht.1).2.2.2.2
        _ = I n := by simp
  · refine (Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3) hint_and_sum.1 hharm).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by positivity
    have hh : (harmonic n : ℝ) ≠ 0 :=
      (lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
        (log_add_one_le_harmonic n)).ne'
    simp only [fullExpectedIters_eq_coupon, UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
    field_simp

/-- **Complex Power-Law Exponent Characterization** (`main.tex:2649`): for `n ≥ 2` and `x : ℂ`,
`n^x = n * H_n ↔ ∃ c : ℤ, x = (log(n * H_n) + 2 π i c) / log n`. -/
theorem complex_power_eq_fullExpectedIters_iff {n : ℕ} (hn : 2 ≤ n) (x : ℂ) :
    (n : ℂ) ^ x = (fullExpectedIters n : ℂ) ↔
      ∃ c : ℤ, x =
        (Complex.log (fullExpectedIters n : ℂ) + 2 * Complex.I * (Real.pi : ℂ) * (c : ℂ)) /
          Complex.log (n : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hH_pos : 0 < (harmonic n : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
      (log_add_one_le_harmonic n)
  have hI_pos : 0 < fullExpectedIters n := mul_pos hn_pos hH_pos
  have hI_ne : (fullExpectedIters n : ℂ) ≠ 0 := by exact_mod_cast hI_pos.ne'
  have hlog_ne : Complex.log (n : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    exact_mod_cast (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
  have hiff : (n : ℂ) ^ x = (fullExpectedIters n : ℂ) ↔
      ∃ c : ℤ, Complex.log (n : ℂ) * x =
        Complex.log (fullExpectedIters n : ℂ) + c * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_log hI_ne]
    exact Complex.exp_eq_exp_iff_exists_int
  rw [hiff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (eq_div_iff hlog_ne).mpr ?_⟩
    linear_combination hc
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [mul_div_cancel₀ _ hlog_ne]; ring

end Papers.arxiv_2410_11874
