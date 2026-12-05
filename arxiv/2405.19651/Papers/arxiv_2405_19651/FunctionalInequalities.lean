module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Zhen-Hang Yang, "Absolutely
   monotonic functions related to the asymptotic formula for the complete elliptic integral of
   the first kind", arXiv:2405.19651, https://arxiv.org/abs/2405.19651. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19651.MainTheorem
public import Papers.arxiv_2405_19651.AsymptoticsAndLemma4

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Section 3: Functional Inequalities for the Complete Elliptic Integral `K(r)`

Formalizes Section 3 of `arXiv:2405.19651v1` (`\label{P1}` through `\label{F-x=1/2}`):
1. Proposition 1 (`\label{P1}`, Eq. `\label{K<>I1}`), including the Case-1 erratum and
   counterexamples for `p < 0` and `p < -4`, together with the sharp `exp` and `log` repairs.
2. Remarks 2 and 3 and the `m = 1` vs. `m = 0`
   improvements.
3. Proposition 2 (`\label{P2}`, Eq. `\label{K<>I2}`) and sharpness of its lower and upper bounds.
4. Remark 4 (`\label{rmk4}`, Eqs. `\label{K<>I2-m=0}`).
5. Proposition 3 and Corollary 1, including counterexamples
   for strict left inequality at `x = y` and the sharp `≤` / strict-for-`x ≠ y` repairs.
6. Remark 5: the exact value `K(1/√2)`, the symmetric complementary-modulus
   double inequality, its equality condition, and the boundary limit as `r → 0⁺`.

## Source correspondence

* `main.tex` (`arXiv:2405.19651v1`, lines 572–812):
  - Proposition 1, Eq.: `prop1Bound`, `prop1_exp_iff`,
    `prop1_log_iff`, `prop1_log_of_bounds`.
  - Remarks 2–3: `remark2_m0_iff`,
    `remark2_m0_optimal`, `remark3_m1_iff`, `remark3_m1_optimal`, `remark3_lower_improvement_eq`,
    `remark3_lower_improvement_lt`, `remark3_upper_improvement_lt`.
  - Proposition 2, Eq.:
    `tendsto_remG_four_div_pow_nhdsGT_zero`, `tendsto_remG_four_div_pow_nhdsLT_one`,
    `sum_gCoeff_four_pos`, `prop2_remG_double_ineq`, `prop2_double_ineq`, `prop2_sharp_lower`,
    `prop2_sharp_upper`.
  - Remark 4: `remark4_m0_ineq`, `remark4_lower_vs_KQI`, `remark4_upper_vs_KQI`,
    `kqi_upper_ineq`, `remark4_upper_vs_KYI_eq`, `remark4_upper_vs_KYI_lt`, `kyi_upper_ineq`.
  - Proposition 3 & Corollary 1: `prop3_of_le`,
    `prop3_of_le_strict`, `prop3_of_ge`, `prop3_of_ge_strict`, `cor1_of_le`, `cor1_of_le_strict`,
    `cor1_of_ge`, `cor1_of_ge_strict`.
  - Remark 5: `legendreK_one_div_sqrt_two`, `remark5_double_ineq`,
    `remark5_upper_eq_iff`, `remark5_tendsto_zero_right`.

## Formalization Notes

* Case-1 erratum in Proposition 1 (`\label{P1}`, `main.tex:587`): the inequality `\label{K<>I1}`
  requires `0 ≤ p` in addition to `p ≤ b_{m+1} / W_{m+1}` so the logarithm argument stays positive
  near `r = 1⁻` (`prop1_positivity_counterexample`, `prop1_log_counterexample`, `prop1_log_iff`).
* Case-1 erratum in Proposition 3 (`\label{P3}`, `main.tex:753-774`) and Corollary 1
  (`\label{C-P3-m=0}`, `main.tex:779-790`): the left inequality is equality when `x = y`, so it is
  non-strict in general and strict for `x ≠ y` (`prop3_strict_left_counterexample`,
  `cor1_strict_left_counterexample`).
-/

namespace Papers.arxiv_2405_19651

open Finset Filter Real Set TauCeti.Real
open scoped Topology

public section

/-! ### 1. Proposition 1, Counterexamples, and Sharp Repairs -/

/-- The truncated approximation `p / √(1 - r²) + ∑_{n=0}^m c_n(p) r^(2n)` appearing in
Proposition 1. -/
noncomputable def prop1Bound (p : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  p / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 1), gCoeff p n * r ^ (2 * n)

/-- Unfolding lemma for `prop1Bound`. -/
theorem prop1Bound_def (p : ℝ) (m : ℕ) (r : ℝ) :
    prop1Bound p m r =
      p / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 1), gCoeff p n * r ^ (2 * n) := by
  rw [prop1Bound]

/-- Applied `simp` lemma for `prop1Bound`. -/
@[simp]
theorem prop1Bound_apply (p : ℝ) (m : ℕ) (r : ℝ) :
    prop1Bound p m r =
      p / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 1), gCoeff p n * r ^ (2 * n) := by
  rw [prop1Bound_def]

/-- Algebraic relation `prop1Bound p m r = exp(K(r)) - R_{p,m}(r²)` for `r ≥ 0`. -/
theorem prop1Bound_eq_exp_sub_remG {p : ℝ} {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    prop1Bound p m r = Real.exp (legendreK r) - remG p m (r ^ 2) := by
  rw [prop1Bound_def, remG_def, funcG_def, Real.sqrt_sq hr0]
  have hsum : ∑ n ∈ range (m + 1), gCoeff p n * (r ^ 2) ^ n =
      ∑ n ∈ range (m + 1), gCoeff p n * r ^ (2 * n) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [pow_mul]
  rw [hsum]; ring

private lemma tendsto_inv_sqrt_one_sub_sq_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (Real.sqrt (1 - r ^ 2))⁻¹) (𝓝[<] 1) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hc : Continuous (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])

private lemma tendsto_poly_at_one (c : ℕ → ℝ) (k : ℕ) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ ∑ n ∈ range (m + 1), c n * x ^ (k * n))
      (𝓝[<] 1) (𝓝 (∑ n ∈ range (m + 1), c n)) := by
  have hc : Continuous (fun x : ℝ ↦ ∑ n ∈ range (m + 1), c n * x ^ (k * n)) :=
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_pow _)
  simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds

private lemma tendsto_remG_div_pow_nhdsGT_zero (p : ℝ) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ remG p m x / x ^ (m + 1)) (𝓝[>] 0) (𝓝 (gCoeff p (m + 1))) := by
  have hbound : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      ‖remG p m x / x ^ (m + 1) - gCoeff p (m + 1)‖ ≤
        2 * (Real.exp (Real.pi / 2) + |p|) * x := by
    intro x hx
    have hx0 := hx.1; have hx2 : x ≤ 1 / 2 := hx.2.le
    have hsplit := (hasSum_nat_add_iff' 1).mpr (hasSum_remG hx0.le (hx.2.trans (by norm_num)) p m)
    simp only [Finset.range_one, Finset.sum_singleton, zero_add] at hsplit
    have hxpow : x ^ (m + 1) ≠ 0 := (pow_pos hx0 _).ne'
    have hdiv : remG p m x / x ^ (m + 1) - gCoeff p (m + 1) =
        ∑' n : ℕ, gCoeff p (n + 1 + (m + 1)) * x ^ (n + 1) := by
      rw [div_sub' hxpow, mul_comm (x ^ (m + 1)), hsplit.tsum_eq.symm, ← tsum_div_const]
      refine tsum_congr fun n ↦ ?_
      rw [show n + 1 + (m + 1) = (n + 1) + (m + 1) by omega, pow_add, mul_div_assoc,
        mul_div_cancel_right₀ _ hxpow]
    have hC : ∀ k : ℕ, |gCoeff p k| ≤ Real.exp (Real.pi / 2) + |p| := fun k ↦ by
      rw [gCoeff_def]
      have hw1 : wallisRatio k ≤ 1 := by
        rw [wallisRatio_def]; exact Real.centralBinomHalf_le_one k
      have hble := expEllipticCoeff_le_exp_pi_div_two k
      have habs : |p * wallisRatio k| ≤ |p| := by
        rw [abs_mul, abs_of_nonneg (wallisRatio_nonneg k)]
        exact mul_le_of_le_one_right (abs_nonneg p) hw1
      exact (abs_sub _ _).trans (by rw [abs_of_pos (expEllipticCoeff_pos k)]; linarith)
    have hgeom : Summable (fun n : ℕ ↦ (Real.exp (Real.pi / 2) + |p|) * x * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_term : ∀ n : ℕ, ‖gCoeff p (n + 1 + (m + 1)) * x ^ (n + 1)‖ ≤
        (Real.exp (Real.pi / 2) + |p|) * x * (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0, pow_succ', ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hC _) hx0.le)
        (pow_le_pow_left₀ hx0.le hx2 n) (by positivity) (by positivity)
    have htsum_norm := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term
    rw [hdiv]
    refine (norm_tsum_le_tsum_norm htsum_norm).trans
      ((htsum_norm.tsum_le_tsum hle_term hgeom).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hlim0 : Tendsto (fun x : ℝ ↦ 2 * (Real.exp (Real.pi / 2) + |p|) * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0)).const_mul (2 * (Real.exp (Real.pi / 2) + |p|))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx; exact hbound x hx

/-- **Case-1 Erratum Counterexample (positivity)**: for every `p < 0` and `m : ℕ`, there exists
`r ∈ (0, 1)` where `prop1Bound p m r ≤ 0`. -/
theorem prop1_positivity_counterexample {m : ℕ} {p : ℝ} (hp : p < 0) :
    ∃ r ∈ Ioo (0 : ℝ) 1, prop1Bound p m r ≤ 0 := by
  have h1 : Tendsto (fun r : ℝ ↦ p / Real.sqrt (1 - r ^ 2)) (𝓝[<] 1) atBot := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop_of_neg hp tendsto_inv_sqrt_one_sub_sq_nhdsLT_one
  have hlim : Tendsto (prop1Bound p m) (𝓝[<] 1) atBot :=
    (h1.atBot_add (tendsto_poly_at_one (gCoeff p) 2 m)).congr fun r ↦ (prop1Bound_def p m r).symm
  obtain ⟨r, hr_le, hr_mem⟩ :=
    ((hlim.eventually (eventually_le_atBot 0)).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact ⟨r, hr_mem, hr_le⟩

/-- **Case-1 Erratum Counterexample (totalized `Real.log`)**: for `p < -4` and `m : ℕ`, there
exists `r ∈ (0, 1)` with `prop1Bound p m r < 0` and `K(r) ≤ Real.log (prop1Bound p m r)`. -/
theorem prop1_log_counterexample {m : ℕ} {p : ℝ} (hp : p < -4) :
    ∃ r ∈ Ioo (0 : ℝ) 1, prop1Bound p m r < 0 ∧ legendreK r ≤ Real.log (prop1Bound p m r) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ r ^ 2) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      change r ^ 2 < 1; nlinarith [hr.1, hr.2]
  have hexp_lim : Tendsto (fun r : ℝ ↦ Real.exp (legendreK r) - 4 / Real.sqrt (1 - r ^ 2))
      (𝓝[<] 1) (𝓝 0) := by
    refine (tendsto_exp_legendreK_sub_four_div_sqrt_nhdsLT_one.comp hsq).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    simp [Function.comp_apply, Real.sqrt_sq hr.1.le]
  have hlead : Tendsto (fun r : ℝ ↦ (-p - 4) / Real.sqrt (1 - r ^ 2)) (𝓝[<] 1) atTop := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop (by linarith) tendsto_inv_sqrt_one_sub_sq_nhdsLT_one
  have hdiff_lim :
      Tendsto (fun r : ℝ ↦ -prop1Bound p m r - Real.exp (legendreK r)) (𝓝[<] 1) atTop := by
    refine (hlead.atTop_add
      (hexp_lim.add (tendsto_poly_at_one (gCoeff p) 2 m)).neg).congr fun r ↦ ?_
    rw [prop1Bound_def]; ring
  obtain ⟨r, hlt, hr⟩ :=
    ((hdiff_lim.eventually (eventually_gt_atTop 0)).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hneg : prop1Bound p m r < 0 := by linarith [Real.exp_pos (legendreK r)]
  have hexp_lt : Real.exp (legendreK r) < -prop1Bound p m r := by linarith
  have hlog_lt : legendreK r < Real.log (prop1Bound p m r) := by
    rw [← Real.log_neg_eq_log (prop1Bound p m r), ← Real.log_exp (legendreK r)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  exact ⟨r, hr, hneg, hlog_lt.le⟩

/-- Exponential version of **Proposition 1 (`\label{P1}`, Eq. `\label{K<>I1}`)**:
`prop1Bound p m r < exp(K(r)) < prop1Bound q m r` for all `r ∈ (0, 1)` iff
`p ≤ b_{m+1} / W_{m+1}` and `4 ≤ q`. -/
theorem prop1_exp_iff (p q : ℝ) (m : ℕ) :
    (∀ r ∈ Ioo (0 : ℝ) 1,
        prop1Bound p m r < Real.exp (legendreK r) ∧ Real.exp (legendreK r) < prop1Bound q m r) ↔
      p ≤ expEllipticCoeff (m + 1) / wallisRatio (m + 1) ∧ 4 ≤ q := by
  constructor
  · intro h
    have hrem : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < remG p m x ∧ remG q m x < 0 := fun x hx ↦ by
      have hsx : Real.sqrt x ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.sqrt_pos.mpr hx.1, (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one⟩
      obtain ⟨hl, hr⟩ := h (Real.sqrt x) hsx
      rw [prop1Bound_eq_exp_sub_remG (Real.sqrt_nonneg x), Real.sq_sqrt hx.1.le] at hl hr
      exact ⟨by linarith, by linarith⟩
    have hp_ge : 0 ≤ gCoeff p (m + 1) := by
      refine ge_of_tendsto (tendsto_remG_div_pow_nhdsGT_zero p m) ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
      exact (div_pos (hrem x hx).1 (pow_pos hx.1 _)).le
    have hq_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x) * remG q m x) (𝓝[<] 1) (𝓝 (4 - q)) := by
      have hsqrt_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) := by
        have hc : Continuous (fun x : ℝ ↦ Real.sqrt (1 - x)) := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      have htot := (tendsto_sqrt_one_sub_mul_exp_legendreK_sqrt.sub_const q).sub
        ((tendsto_poly_at_one (gCoeff q) 1 m).mul hsqrt_lim)
      rw [mul_zero, sub_zero] at htot
      refine htot.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      have hs : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx.2)).ne'
      simp only [one_mul, remG_def, funcG_def, mul_sub]; rw [mul_div_cancel₀ _ hs]; ring
    have hq_le : 4 - q ≤ 0 := by
      refine le_of_tendsto hq_lim ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (hrem x hx).2.le
    rw [gCoeff_def, sub_nonneg, ← le_div_iff₀ (wallisRatio_pos (m + 1))] at hp_ge
    exact ⟨hp_ge, by linarith⟩
  · rintro ⟨hp, hq⟩ r hr
    have hr2_0 : 0 < r ^ 2 := sq_pos_of_pos hr.1
    have hr2_1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    rw [prop1Bound_eq_exp_sub_remG hr.1.le, prop1Bound_eq_exp_sub_remG hr.1.le]
    exact ⟨by linarith [remG_pos_of_le hp hr2_0 hr2_1],
      by linarith [remG_neg_of_ge (m := m) hq hr2_0 hr2_1]⟩

private lemma prop1Bound_pos_of_nonneg {p : ℝ} (hp : 0 ≤ p) (m : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < prop1Bound p m r := by
  have hxabs : |r ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg r)]; nlinarith
  have hsumW := hasSum_inv_sqrt_one_sub hxabs
  have hsplitW := hsumW.summable.sum_add_tsum_nat_add (m + 1)
  rw [hsumW.tsum_eq] at hsplitW
  have htailW : 0 ≤ 1 / Real.sqrt (1 - r ^ 2) -
      ∑ n ∈ range (m + 1), wallisRatio n * r ^ (2 * n) := by
    have hpow_eq : ∑ n ∈ range (m + 1), wallisRatio n * (r ^ 2) ^ n =
        ∑ n ∈ range (m + 1), wallisRatio n * r ^ (2 * n) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [pow_mul]
    have htsum : 0 ≤ ∑' k : ℕ, wallisRatio (k + (m + 1)) * (r ^ 2) ^ (k + (m + 1)) :=
      tsum_nonneg fun k ↦ mul_nonneg (wallisRatio_nonneg _) (pow_nonneg (sq_nonneg r) _)
    linarith
  have hb_pos : 0 < ∑ n ∈ range (m + 1), expEllipticCoeff n * r ^ (2 * n) :=
    (by simpa using expEllipticCoeff_pos 0 : 0 < expEllipticCoeff 0 * r ^ (2 * 0)).trans_le
      (Finset.single_le_sum (fun n _ ↦ mul_nonneg (expEllipticCoeff_pos n).le (pow_nonneg hr0 _))
        (Finset.mem_range.mpr (Nat.succ_pos m)))
  have hrew : prop1Bound p m r = (∑ n ∈ range (m + 1), expEllipticCoeff n * r ^ (2 * n)) +
      p * (1 / Real.sqrt (1 - r ^ 2) - ∑ n ∈ range (m + 1), wallisRatio n * r ^ (2 * n)) := by
    rw [prop1Bound_def]
    have hsum_split : ∑ n ∈ range (m + 1), gCoeff p n * r ^ (2 * n) =
        ∑ n ∈ range (m + 1), expEllipticCoeff n * r ^ (2 * n) -
          p * ∑ n ∈ range (m + 1), wallisRatio n * r ^ (2 * n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [gCoeff_def]; ring
    rw [hsum_split]; ring
  rw [hrew]; linarith [mul_nonneg hp htailW]

/-- Sharp repaired **Proposition 1 (`\label{P1}`, Eq. `\label{K<>I1}`)**: positivity of the
logarithm argument and the double inequality `\label{K<>I1}` hold on `(0, 1)` iff
`0 ≤ p ≤ b_{m+1} / W_{m+1}` and `4 ≤ q`. -/
theorem prop1_log_iff (p q : ℝ) (m : ℕ) :
    (∀ r ∈ Ioo (0 : ℝ) 1,
        0 < prop1Bound p m r ∧ Real.log (prop1Bound p m r) < legendreK r ∧
          legendreK r < Real.log (prop1Bound q m r)) ↔
      0 ≤ p ∧ p ≤ expEllipticCoeff (m + 1) / wallisRatio (m + 1) ∧ 4 ≤ q := by
  constructor
  · intro h
    have hp0 : 0 ≤ p := by
      by_contra hlt
      obtain ⟨r, hr, hle⟩ := prop1_positivity_counterexample (m := m) (not_le.mp hlt)
      linarith [(h r hr).1]
    have hq_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < prop1Bound q m r := by
      intro r hr
      by_contra hle; push Not at hle
      have h0 : prop1Bound q m 0 = Real.exp (Real.pi / 2) := by
        rw [prop1Bound_def, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, div_one]
        have hsum : ∑ n ∈ range (m + 1), gCoeff q n * (0 : ℝ) ^ (2 * n) = gCoeff q 0 := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
          have hrest : ∑ n ∈ Finset.Ico 1 (m + 1), gCoeff q n * (0 : ℝ) ^ (2 * n) = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              have := (Finset.mem_Ico.mp hn).1; simp [zero_pow (by omega : 2 * n ≠ 0)]
          simp [hrest]
        rw [hsum, gCoeff_def, expEllipticCoeff_zero, wallisRatio_zero, mul_one]; ring
      have hcont : ContinuousOn (prop1Bound q m) (Icc 0 r) := by
        refine ContinuousOn.add (continuousOn_const.div (ContinuousOn.sqrt (by fun_prop)) ?_) ?_
        · exact fun t ht ↦ (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2, hr.2])).ne'
        · exact (continuous_finsetSum _ fun _ _ ↦
            continuous_const.mul (continuous_pow _)).continuousOn
      obtain ⟨r₀, hr₀, hzero⟩ := intermediate_value_Icc' hr.1.le hcont
        ⟨hle, h0 ▸ (Real.exp_pos _).le⟩
      have hr₀_pos : 0 < r₀ := by
        rcases eq_or_lt_of_le hr₀.1 with rfl | hpos
        · linarith [h0, Real.exp_pos (Real.pi / 2)]
        · exact hpos
      have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨hr₀_pos, hr₀.2.trans_lt hr.2⟩
      have hK_lt := (h r₀ hr₀_mem).2.2
      rw [hzero, Real.log_zero] at hK_lt
      linarith [legendreK_pos (by nlinarith [hr₀_mem.1, hr₀_mem.2] : r₀ ^ 2 < 1)]
    have hexp : ∀ r ∈ Ioo (0 : ℝ) 1,
        prop1Bound p m r < Real.exp (legendreK r) ∧
          Real.exp (legendreK r) < prop1Bound q m r := by
      intro r hr
      obtain ⟨hp_pos, hl, hu⟩ := h r hr
      have hl' := Real.exp_lt_exp.mpr hl; have hu' := Real.exp_lt_exp.mpr hu
      rw [Real.exp_log hp_pos] at hl'; rw [Real.exp_log (hq_pos r hr)] at hu'
      exact ⟨hl', hu'⟩
    exact ⟨hp0, (prop1_exp_iff p q m).mp hexp⟩
  · rintro ⟨hp0, hp, hq⟩ r hr
    obtain ⟨hl, hu⟩ := (prop1_exp_iff p q m).mpr ⟨hp, hq⟩ r hr
    have hp_pos := prop1Bound_pos_of_nonneg hp0 m hr.1.le hr.2
    refine ⟨hp_pos, ?_, ?_⟩
    · rw [← Real.log_exp (legendreK r)]; exact Real.log_lt_log hp_pos hl
    · rw [← Real.log_exp (legendreK r)]; exact Real.log_lt_log (Real.exp_pos _) hu

/-- Sufficient-direction corollary of `prop1_log_iff`. -/
theorem prop1_log_of_bounds {m : ℕ} {p q r : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ expEllipticCoeff (m + 1) / wallisRatio (m + 1)) (hq : 4 ≤ q)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log (prop1Bound p m r) < legendreK r ∧ legendreK r < Real.log (prop1Bound q m r) :=
  let h := (prop1_log_iff p q m).mpr ⟨hp0, hp, hq⟩ r ⟨hr0, hr1⟩
  ⟨h.2.1, h.2.2⟩

/-! ### 2. Remarks 2 and 3 -/

private lemma prop1Bound_zero (p r : ℝ) :
    prop1Bound p 0 r = Real.exp (Real.pi / 2) - p + p / Real.sqrt (1 - r ^ 2) := by
  rw [prop1Bound_def, Finset.sum_range_one, mul_zero, pow_zero, mul_one, gCoeff_def,
    expEllipticCoeff_zero, wallisRatio_zero, mul_one]; ring

private lemma prop1Bound_one (p r : ℝ) :
    prop1Bound p 1 r = Real.exp (Real.pi / 2) - p -
      (p / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 + p / Real.sqrt (1 - r ^ 2) := by
  rw [prop1Bound_def, Finset.sum_range_succ, Finset.sum_range_one, mul_zero, pow_zero, mul_one,
    mul_one, gCoeff_def, gCoeff_def, expEllipticCoeff_zero, expEllipticCoeff_one,
    wallisRatio_zero, wallisRatio_one]; ring

/-- **Remark 2**: specialization of Proposition 1 at `m = 0`. -/
theorem remark2_m0_iff (p q : ℝ) :
    (∀ r ∈ Ioo (0 : ℝ) 1,
        0 < Real.exp (Real.pi / 2) - p + p / Real.sqrt (1 - r ^ 2) ∧
          Real.log (Real.exp (Real.pi / 2) - p + p / Real.sqrt (1 - r ^ 2)) < legendreK r ∧
          legendreK r < Real.log (Real.exp (Real.pi / 2) - q + q / Real.sqrt (1 - r ^ 2))) ↔
      0 ≤ p ∧ p ≤ (Real.pi / 4) * Real.exp (Real.pi / 2) ∧ 4 ≤ q := by
  simpa only [Nat.zero_add, prop1Bound_zero, expEllipticCoeff_div_wallisRatio_one] using
    prop1_log_iff p q 0

/-- Optimal case of **Remark 2**: `p = (π / 4) exp(π / 2)` and `q = 4`. -/
theorem remark2_m0_optimal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log (Real.exp (Real.pi / 2) - (Real.pi / 4) * Real.exp (Real.pi / 2) +
        ((Real.pi / 4) * Real.exp (Real.pi / 2)) / Real.sqrt (1 - r ^ 2)) < legendreK r ∧
      legendreK r < Real.log (Real.exp (Real.pi / 2) - 4 + 4 / Real.sqrt (1 - r ^ 2)) := by
  simpa only [prop1Bound_zero] using prop1_log_of_bounds (m := 0) (by positivity)
    (by rw [expEllipticCoeff_div_wallisRatio_one]) le_rfl hr0 hr1

/-- **Remark 3**: specialization of Proposition 1 at `m = 1`. -/
theorem remark3_m1_iff (p q : ℝ) :
    (∀ r ∈ Ioo (0 : ℝ) 1,
        0 < Real.exp (Real.pi / 2) - p -
            (p / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 + p / Real.sqrt (1 - r ^ 2) ∧
          Real.log (Real.exp (Real.pi / 2) - p -
            (p / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 +
            p / Real.sqrt (1 - r ^ 2)) < legendreK r ∧
          legendreK r < Real.log (Real.exp (Real.pi / 2) - q -
            (q / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 +
            q / Real.sqrt (1 - r ^ 2))) ↔
      0 ≤ p ∧ p ≤ Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48 ∧ 4 ≤ q := by
  simpa only [Nat.reduceAdd, prop1Bound_one, expEllipticCoeff_div_wallisRatio_two] using
    prop1_log_iff p q 1

/-- Optimal case of **Remark 3**: `p = π(π + 9) exp(π / 2) / 48` and
`q = 4`. -/
theorem remark3_m1_optimal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log (Real.exp (Real.pi / 2) - Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48 -
        ((Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48) / 2 -
          (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 +
        (Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48) / Real.sqrt (1 - r ^ 2)) <
        legendreK r ∧
      legendreK r < Real.log (Real.exp (Real.pi / 2) - 4 -
        (4 / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 +
          4 / Real.sqrt (1 - r ^ 2)) := by
  simpa only [prop1Bound_one] using prop1_log_of_bounds (m := 1) (by positivity)
    (by rw [expEllipticCoeff_div_wallisRatio_two]) le_rfl hr0 hr1

/-- Exact algebraic identity comparing the optimal `m = 1` and `m = 0` lower bounds in Remark 3
(`main.tex:637-642`). -/
theorem remark3_lower_improvement_eq {r : ℝ} (hr1 : r ^ 2 < 1) :
    let p2 := Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48
    let p1 := (Real.pi / 4) * Real.exp (Real.pi / 2)
    let r' := Real.sqrt (1 - r ^ 2)
    (Real.exp (Real.pi / 2) - p2 - (p2 / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 +
        p2 / r') -
      (Real.exp (Real.pi / 2) - p1 + p1 / r') =
      (Real.pi * (Real.pi - 3) * Real.exp (Real.pi / 2) / 96) *
        (r ^ 4 * (r ^ 2 + 3)) / (r' * (2 + (r ^ 2 + 2) * r')) := by
  intro p2 p1 r'
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (sub_pos.mpr hr1)
  have hden : 0 < 2 + (r ^ 2 + 2) * r' := by positivity
  have hsq : r' ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hr1.le)
  have hfac : (Real.exp (Real.pi / 2) - p2 -
      (p2 / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 + p2 / r') -
      (Real.exp (Real.pi / 2) - p1 + p1 / r') =
      (Real.pi * (Real.pi - 3) * Real.exp (Real.pi / 2) / 96) * (2 / r' - 2 - r ^ 2) := by
    dsimp only [p2, p1]; ring
  have hrat : 2 / r' - 2 - r ^ 2 = (r ^ 4 * (r ^ 2 + 3)) / (r' * (2 + (r ^ 2 + 2) * r')) := by
    field_simp [hr'_pos.ne', hden.ne']
    rw [show (2 * (1 - r') - r' * r ^ 2) * (2 + r' * (r ^ 2 + 2)) =
        4 - (r ^ 2 + 2) ^ 2 * r' ^ 2 by ring, hsq]; ring
  rw [hfac, hrat]; ring

/-- Strict lower improvement of the optimal `m = 1` bound over the optimal `m = 0` bound on
`(0, 1)`. -/
theorem remark3_lower_improvement_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let p2 := Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48
    let p1 := (Real.pi / 4) * Real.exp (Real.pi / 2)
    Real.exp (Real.pi / 2) - p1 + p1 / Real.sqrt (1 - r ^ 2) <
      Real.exp (Real.pi / 2) - p2 - (p2 / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 +
        p2 / Real.sqrt (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have heq := remark3_lower_improvement_eq hr2
  have hpi3 : 0 < Real.pi - 3 := sub_pos.mpr Real.pi_gt_three
  have hr' : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hr2)
  have hpos : 0 < (Real.pi * (Real.pi - 3) * Real.exp (Real.pi / 2) / 96) *
      (r ^ 4 * (r ^ 2 + 3)) /
      (Real.sqrt (1 - r ^ 2) * (2 + (r ^ 2 + 2) * Real.sqrt (1 - r ^ 2))) := by positivity
  linarith

/-- Strict positivity `2 - (π / 8) exp(π / 2) > 0` (`2 - π e^(π/2) / 8 = 0.110... > 0`). -/
theorem two_sub_pi_div_eight_mul_exp_pos : 0 < 2 - (Real.pi / 8) * Real.exp (Real.pi / 2) := by
  have hb2 : expEllipticCoeff 2 / wallisRatio 2 < 4 :=
    expEllipticCoeff_div_wallisRatio_lt_four (by omega)
  rw [expEllipticCoeff_div_wallisRatio_two] at hb2
  have hpi3 : 0 < Real.pi - 3 := sub_pos.mpr Real.pi_gt_three
  have hdiff : 0 < (Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48) / 2 -
      (Real.pi / 8) * Real.exp (Real.pi / 2) := by
    have : (Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48) / 2 -
        (Real.pi / 8) * Real.exp (Real.pi / 2) =
        Real.pi * (Real.pi - 3) * Real.exp (Real.pi / 2) / 96 := by ring
    rw [this]; positivity
  linarith

/-- Strict upper improvement of the optimal `m = 1` bound over the optimal `m = 0` bound on
`(0, 1)`. -/
theorem remark3_upper_improvement_lt {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    Real.exp (Real.pi / 2) - 4 - (4 / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 +
        4 / Real.sqrt (1 - r ^ 2) <
      Real.exp (Real.pi / 2) - 4 + 4 / Real.sqrt (1 - r ^ 2) := by
  have hpos := mul_pos (by linarith [two_sub_pi_div_eight_mul_exp_pos] :
    0 < 4 / 2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) (sq_pos_of_pos hr0)
  linarith

/-! ### 3. Proposition 2 (`\label{P2}`, Eq. `\label{K<>I2}`) and Sharpness -/

/-- Right-hand limit `R_{4,m}(x) / x^(m+1) → c_{m+1}(4)` as `x → 0⁺`. -/
theorem tendsto_remG_four_div_pow_nhdsGT_zero (m : ℕ) :
    Tendsto (fun x : ℝ ↦ remG 4 m x / x ^ (m + 1)) (𝓝[>] 0) (𝓝 (gCoeff 4 (m + 1))) :=
  tendsto_remG_div_pow_nhdsGT_zero 4 m

/-- Left-hand limit `R_{4,m}(x) / x^(m+1) → -∑_{k=0}^m c_k(4)` as `x → 1⁻`. -/
theorem tendsto_remG_four_div_pow_nhdsLT_one (m : ℕ) :
    Tendsto (fun x : ℝ ↦ remG 4 m x / x ^ (m + 1)) (𝓝[<] 1)
      (𝓝 (-∑ k ∈ range (m + 1), gCoeff 4 k)) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (m + 1)) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    have hc : Continuous (fun x : ℝ ↦ x ^ (m + 1)) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hdiv := (tendsto_exp_legendreK_sub_four_div_sqrt_nhdsLT_one.sub
    (by simpa using tendsto_poly_at_one (gCoeff 4) 1 m)).div hpow one_ne_zero
  rw [zero_sub, div_one] at hdiv
  refine hdiv.congr fun x ↦ ?_
  rw [Pi.div_apply, remG_def, funcG_def]

/-- Strict positivity `∑_{k=0}^m c_k(4) > 0` for all `m : ℕ`. -/
theorem sum_gCoeff_four_pos (m : ℕ) : 0 < ∑ k ∈ range (m + 1), gCoeff 4 k := by
  have hanti := strictAntiOn_remG_four_div_pow m
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hlt1 : remG 4 m (1 / 2) / (1 / 2 : ℝ) ^ (m + 1) ≤ gCoeff 4 (m + 1) := by
    refine ge_of_tendsto (tendsto_remG_four_div_pow_nhdsGT_zero m) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact (hanti ⟨hx.1, hx.2.trans (by norm_num)⟩ hhalf hx.2).le
  have hlt2 : -∑ k ∈ range (m + 1), gCoeff 4 k ≤ remG 4 m (1 / 2) / (1 / 2 : ℝ) ^ (m + 1) := by
    refine le_of_tendsto (tendsto_remG_four_div_pow_nhdsLT_one m) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    exact (hanti hhalf ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩ hx.1).le
  linarith [gCoeff_neg_of_ge (by omega : 1 ≤ m + 1) le_rfl]

/-- Sharp double inequality for `R_{4,m}(x)` on `(0, 1)`. -/
theorem prop2_remG_double_ineq (m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -(∑ k ∈ range (m + 1), gCoeff 4 k) * x ^ (m + 1) < remG 4 m x ∧
      remG 4 m x < gCoeff 4 (m + 1) * x ^ (m + 1) := by
  have hanti := strictAntiOn_remG_four_div_pow m
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hmid1 : x / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hx0, by linarith⟩
  have hmid2 : (x + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hgt_mid := hanti hmid1 hx (by linarith)
  have hmid_lt : remG 4 m (x / 2) / (x / 2) ^ (m + 1) ≤ gCoeff 4 (m + 1) := by
    refine ge_of_tendsto (tendsto_remG_four_div_pow_nhdsGT_zero m) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx0)] with t ht
    exact (hanti ⟨ht.1, ht.2.trans hmid1.2⟩ hmid1 ht.2).le
  have hlt_mid := hanti hx hmid2 (by linarith)
  have hmid_gt : -∑ k ∈ range (m + 1), gCoeff 4 k ≤
      remG 4 m ((x + 1) / 2) / ((x + 1) / 2) ^ (m + 1) := by
    refine le_of_tendsto (tendsto_remG_four_div_pow_nhdsLT_one m) ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : (x + 1) / 2 < 1)] with t ht
    exact (hanti hmid2 ⟨hmid2.1.trans ht.1, ht.2⟩ ht.1).le
  have hxpow : 0 < x ^ (m + 1) := pow_pos hx0 _
  exact ⟨(lt_div_iff₀ hxpow).mp (hmid_gt.trans_lt hlt_mid),
    (div_lt_iff₀ hxpow).mp (hgt_mid.trans_le hmid_lt)⟩

/-- Strict positivity (`> 4 > 0`) of the lower-bound logarithm argument in Proposition 2. -/
theorem prop2_lower_arg_pos (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    4 < 4 / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 1), gCoeff 4 n * r ^ (2 * n) -
      (∑ n ∈ range (m + 1), gCoeff 4 n) * r ^ (2 * m + 2) := by
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hs0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hr2_1)
  have hs1 : Real.sqrt (1 - r ^ 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  have h4 : 4 < 4 / Real.sqrt (1 - r ^ 2) := (lt_div_iff₀ hs0).mpr (by linarith)
  have hsum_ge : (∑ n ∈ range (m + 1), gCoeff 4 n) * (1 - r ^ (2 * m + 2)) ≤
      ∑ n ∈ range (m + 1), gCoeff 4 n * (r ^ (2 * n) - r ^ (2 * m + 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact mul_le_mul_of_nonpos_left (by linarith [pow_le_one₀ hr0.le hr1.le (n := 2 * n)])
        (gCoeff_neg_of_ge hn le_rfl).le
  have hpos_prod := mul_pos (sum_gCoeff_four_pos m)
    (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega : 2 * m + 2 ≠ 0)))
  have hsum_eq : ∑ n ∈ range (m + 1), gCoeff 4 n * (r ^ (2 * n) - r ^ (2 * m + 2)) =
      ∑ n ∈ range (m + 1), gCoeff 4 n * r ^ (2 * n) -
        (∑ n ∈ range (m + 1), gCoeff 4 n) * r ^ (2 * m + 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

/-- **Proposition 2 (`\label{P2}`, Eq. `\label{K<>I2}`)**: double logarithmic inequality for
`K(r)` on `(0, 1)`. -/
theorem prop2_double_ineq (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log (4 / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 1), gCoeff 4 n * r ^ (2 * n) -
        (∑ n ∈ range (m + 1), gCoeff 4 n) * r ^ (2 * m + 2)) < legendreK r ∧
      legendreK r <
        Real.log (4 / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 2), gCoeff 4 n * r ^ (2 * n)) := by
  obtain ⟨hl_rem, hu_rem⟩ := prop2_remG_double_ineq m (sq_pos_of_pos hr0) (by nlinarith)
  have hrem_eq : remG 4 m (r ^ 2) = Real.exp (legendreK r) -
      (4 / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 1), gCoeff 4 n * r ^ (2 * n)) := by
    rw [remG_def, funcG_def, Real.sqrt_sq hr0.le]
    have hs : ∑ n ∈ range (m + 1), gCoeff 4 n * (r ^ 2) ^ n =
        ∑ n ∈ range (m + 1), gCoeff 4 n * r ^ (2 * n) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [pow_mul]
    rw [hs]; ring
  rw [hrem_eq, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring] at hl_rem hu_rem
  have hl_pos := (by norm_num : (0 : ℝ) < 4).trans (prop2_lower_arg_pos m hr0 hr1)
  have hu_exp : Real.exp (legendreK r) <
      4 / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 2), gCoeff 4 n * r ^ (2 * n) := by
    rw [Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 2 by ring]; linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.log_exp (legendreK r)]; exact Real.log_lt_log hl_pos (by linarith)
  · rw [← Real.log_exp (legendreK r)]; exact Real.log_lt_log (Real.exp_pos _) hu_exp

private lemma prop2_sqrt_rew (m : ℕ) {x : ℝ} (hx0 : 0 < x) :
    4 / Real.sqrt (1 - x) + ∑ n ∈ range (m + 1), gCoeff 4 n * Real.sqrt x ^ (2 * n) =
      Real.exp (legendreK (Real.sqrt x)) - remG 4 m x := by
  have hsum : ∑ n ∈ range (m + 1), gCoeff 4 n * Real.sqrt x ^ (2 * n) =
      ∑ n ∈ range (m + 1), gCoeff 4 n * x ^ n :=
    Finset.sum_congr rfl fun n _ ↦ by rw [pow_mul, Real.sq_sqrt hx0.le]
  rw [hsum, remG_def, funcG_def]; ring

/-- Sharpness of the lower constant `-∑_{n=0}^m c_n(4)` in Proposition 2. -/
theorem prop2_sharp_lower (m : ℕ) {A : ℝ}
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1,
      4 / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 1), gCoeff 4 n * r ^ (2 * n) +
        A * r ^ (2 * m + 2) ≤ Real.exp (legendreK r)) :
    A ≤ -∑ n ∈ range (m + 1), gCoeff 4 n := by
  refine ge_of_tendsto (tendsto_remG_four_div_pow_nhdsLT_one m) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have h := hA (Real.sqrt x)
    ⟨Real.sqrt_pos.mpr hx.1, (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one⟩
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, Real.sq_sqrt hx.1.le] at h
  rw [le_div_iff₀ (pow_pos hx.1 _)]; linarith [prop2_sqrt_rew m hx.1]

/-- Sharpness of the upper constant `c_{m+1}(4)` in Proposition 2. -/
theorem prop2_sharp_upper (m : ℕ) {B : ℝ}
    (hB : ∀ r ∈ Ioo (0 : ℝ) 1,
      Real.exp (legendreK r) ≤
        4 / Real.sqrt (1 - r ^ 2) + ∑ n ∈ range (m + 1), gCoeff 4 n * r ^ (2 * n) +
          B * r ^ (2 * m + 2)) :
    gCoeff 4 (m + 1) ≤ B := by
  refine le_of_tendsto (tendsto_remG_four_div_pow_nhdsGT_zero m) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
  have h := hB (Real.sqrt x)
    ⟨Real.sqrt_pos.mpr hx.1, (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one⟩
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, Real.sq_sqrt hx.1.le] at h
  rw [div_le_iff₀ (pow_pos hx.1 _)]; linarith [prop2_sqrt_rew m hx.1]

/-! ### 4. Remark 4 (`\label{rmk4}`, Eqs. `\label{K<>I2-m=0}`) -/

/-- **Remark 4**: specialization of Proposition 2 at `m = 0`. -/
theorem remark4_m0_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log (4 / Real.sqrt (1 - r ^ 2) + (Real.exp (Real.pi / 2) - 4) * (1 - r ^ 2)) <
        legendreK r ∧
      legendreK r < Real.log (4 / Real.sqrt (1 - r ^ 2) + (Real.exp (Real.pi / 2) - 4) -
        (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2) := by
  have h := prop2_double_ineq 0 hr0 hr1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, pow_zero, mul_one,
    gCoeff_def, expEllipticCoeff_zero, expEllipticCoeff_one, wallisRatio_zero,
    wallisRatio_one] at h
  convert h using 3 <;> ring

private lemma remark4_m0_exp_upper {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.exp (legendreK r) < 4 / Real.sqrt (1 - r ^ 2) + (Real.exp (Real.pi / 2) - 4) -
      (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hs0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hr2)
  have hs1 : Real.sqrt (1 - r ^ 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  have h4 : 4 < 4 / Real.sqrt (1 - r ^ 2) := (lt_div_iff₀ hs0).mpr (by linarith)
  have h2_pos := two_sub_pi_div_eight_mul_exp_pos
  have h2_lt : 2 - (Real.pi / 8) * Real.exp (Real.pi / 2) < 2 := by
    have : 0 < (Real.pi / 8) * Real.exp (Real.pi / 2) := by positivity
    linarith
  have hr2_lt : (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 < 2 := by nlinarith
  have harg : 0 < 4 / Real.sqrt (1 - r ^ 2) + (Real.exp (Real.pi / 2) - 4) -
      (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 := by
    linarith [four_lt_exp_pi_div_two]
  have hlt := Real.exp_lt_exp.mpr (remark4_m0_ineq hr0 hr1).2
  rwa [Real.exp_log harg] at hlt

/-- Lower-bound comparison between `\label{K<>I2-m=0}` and `\label{K-QI}` on `(0, 1)`. -/
theorem remark4_lower_vs_KQI {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (Real.exp (Real.pi / 2) - 4) * (1 - r ^ 2) <
      (Real.exp (Real.pi / 2) - 4) * Real.sqrt (1 - r ^ 2) := by
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hs1 : Real.sqrt (1 - r ^ 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  have hsq : 1 - r ^ 2 < Real.sqrt (1 - r ^ 2) := by
    nlinarith [Real.sq_sqrt hr2.le, Real.sqrt_pos.mpr hr2]
  exact mul_lt_mul_of_pos_left hsq (sub_pos.mpr four_lt_exp_pi_div_two)

/-- Strict upper improvement of `\label{K<>I2-m=0}` over `\label{K-QI}` on `(0, 1)`. -/
theorem remark4_upper_vs_KQI {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    4 / Real.sqrt (1 - r ^ 2) + (Real.exp (Real.pi / 2) - 4) -
        (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 <
      4 / Real.sqrt (1 - r ^ 2) + Real.exp (Real.pi / 2) - 4 := by
  linarith [mul_pos two_sub_pi_div_eight_mul_exp_pos (sq_pos_of_pos hr0)]

/-- Upper bound `\label{K-QI}` for `K(r)` on `(0, 1)`. -/
theorem kqi_upper_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    legendreK r < Real.log (4 / Real.sqrt (1 - r ^ 2) + Real.exp (Real.pi / 2) - 4) := by
  rw [← Real.log_exp (legendreK r)]
  exact Real.log_lt_log (Real.exp_pos _)
    ((remark4_m0_exp_upper hr0 hr1).trans (remark4_upper_vs_KQI hr0 hr1))

/-- Strict positivity `(π + 2) exp(π / 2) - 24 > 0` (`main.tex:715`). -/
theorem pi_add_two_mul_exp_sub_24_pos : 0 < (Real.pi + 2) * Real.exp (Real.pi / 2) - 24 := by
  have hsum : (4.70 : ℝ) < ∑ i ∈ range 5, (1.57 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial]
    norm_num
  have hexp1 : (4.70 : ℝ) < Real.exp 1.57 :=
    hsum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 5)
  have hexp2 : (4.70 : ℝ) < Real.exp (Real.pi / 2) :=
    hexp1.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_d4]))
  have hpi_lb : (5.1415 : ℝ) < Real.pi + 2 := by linarith [Real.pi_gt_d4]
  nlinarith

/-- Exact algebraic identity comparing `\label{K<>I2-m=0}` and `\label{K-YI}` upper bounds
(`main.tex:712-714`). -/
theorem remark4_upper_vs_KYI_eq {r : ℝ} (hr1 : r ^ 2 < 1) :
    let r' := Real.sqrt (1 - r ^ 2)
    (4 / r' + Real.exp (Real.pi / 2) - 4 -
        (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2) -
      (((Real.pi + 4) * Real.exp (Real.pi / 2)) / (8 * r') +
        (1 / 2 - Real.pi / 8) * Real.exp (Real.pi / 2) * r') =
      -((1 - r') ^ 2 / (8 * r')) *
        (((Real.pi + 4) * Real.exp (Real.pi / 2) - 32) -
          (16 - Real.pi * Real.exp (Real.pi / 2)) * r') := by
  intro r'
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (sub_pos.mpr hr1)
  have hsq : r' ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hr1.le)
  field_simp [hr'_pos.ne']
  have hpoly : 2 * ((4 + r' * Real.exp (Real.pi / 2) - 4 * r') * 8 -
        r' * (2 * 8 - Real.pi * Real.exp (Real.pi / 2)) * r ^ 2) -
      Real.exp (Real.pi / 2) * (2 * (Real.pi + 4) + r' ^ 2 * (8 - Real.pi * 2)) +
      2 * (1 - r') ^ 2 *
        (Real.exp (Real.pi / 2) * (Real.pi + 4) - 32 -
          r' * (16 - Real.pi * Real.exp (Real.pi / 2))) =
      (16 - Real.pi * Real.exp (Real.pi / 2)) * 2 * r' * (1 - r ^ 2 - r' ^ 2) := by ring
  rw [← hsq, sub_self, mul_zero] at hpoly
  linarith

/-- Strict upper improvement of `\label{K<>I2-m=0}` over `\label{K-YI}` on `(0, 1)`
(`main.tex:715-716`). -/
theorem remark4_upper_vs_KYI_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let r' := Real.sqrt (1 - r ^ 2)
    (4 / r' + Real.exp (Real.pi / 2) - 4 -
        (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2) -
      (((Real.pi + 4) * Real.exp (Real.pi / 2)) / (8 * r') +
        (1 / 2 - Real.pi / 8) * Real.exp (Real.pi / 2) * r') <
      -((Real.pi + 2) * Real.exp (Real.pi / 2) - 24) / 4 * ((1 - r') ^ 2 / r') ∧
      4 / r' + Real.exp (Real.pi / 2) - 4 -
        (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 <
      ((Real.pi + 4) * Real.exp (Real.pi / 2)) / (8 * r') +
        (1 / 2 - Real.pi / 8) * Real.exp (Real.pi / 2) * r' := by
  intro r'
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (sub_pos.mpr hr2)
  have hr'_lt : r' < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith [sq_pos_of_pos hr0])
  have h16 : 0 < 16 - Real.pi * Real.exp (Real.pi / 2) := by
    linarith [pi_div_four_mul_exp_pi_div_two_lt_four]
  have hbr : 2 * ((Real.pi + 2) * Real.exp (Real.pi / 2) - 24) <
      ((Real.pi + 4) * Real.exp (Real.pi / 2) - 32) -
        (16 - Real.pi * Real.exp (Real.pi / 2)) * r' := by
    linarith [mul_lt_of_lt_one_right h16 hr'_lt]
  have hfac : 0 < (1 - r') ^ 2 / (8 * r') :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hr'_lt)) (by positivity)
  have hdiv_eq : (1 - r') ^ 2 / (8 * r') * (2 * ((Real.pi + 2) * Real.exp (Real.pi / 2) - 24)) =
      ((Real.pi + 2) * Real.exp (Real.pi / 2) - 24) / 4 * ((1 - r') ^ 2 / r') := by ring
  have hlt1 : (4 / r' + Real.exp (Real.pi / 2) - 4 -
        (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2) -
      (((Real.pi + 4) * Real.exp (Real.pi / 2)) / (8 * r') +
        (1 / 2 - Real.pi / 8) * Real.exp (Real.pi / 2) * r') <
      -((Real.pi + 2) * Real.exp (Real.pi / 2) - 24) / 4 * ((1 - r') ^ 2 / r') := by
    rw [remark4_upper_vs_KYI_eq hr2]
    linarith [mul_lt_mul_of_pos_left hbr hfac]
  have hneg : -((Real.pi + 2) * Real.exp (Real.pi / 2) - 24) / 4 * ((1 - r') ^ 2 / r') < 0 := by
    have h24 := pi_add_two_mul_exp_sub_24_pos
    have hsq : 0 < (1 - r') ^ 2 / r' := div_pos (sq_pos_of_pos (sub_pos.mpr hr'_lt)) hr'_pos
    nlinarith
  exact ⟨hlt1, by linarith⟩

/-- Upper bound `\label{K-YI}` for `K(r)` on `(0, 1)`. -/
theorem kyi_upper_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    legendreK r < Real.log
      (((Real.pi + 4) * Real.exp (Real.pi / 2)) / (8 * Real.sqrt (1 - r ^ 2)) +
      (1 / 2 - Real.pi / 8) * Real.exp (Real.pi / 2) * Real.sqrt (1 - r ^ 2)) := by
  have hexp : Real.exp (legendreK r) < 4 / Real.sqrt (1 - r ^ 2) + Real.exp (Real.pi / 2) - 4 -
      (2 - (Real.pi / 8) * Real.exp (Real.pi / 2)) * r ^ 2 := by
    linarith [remark4_m0_exp_upper hr0 hr1]
  rw [← Real.log_exp (legendreK r)]
  exact Real.log_lt_log (Real.exp_pos _) (hexp.trans (remark4_upper_vs_KYI_lt hr0 hr1).2)

/-! ### 5. Proposition 3 and Corollary 1 -/

/-- Jensen and Petrović double inequality for `R_{p,m}` when `p ≤ π(π+9) exp(π/2) / 48`. -/
theorem remG_jensen_petrovic_of_le {m : ℕ} {p x y : ℝ}
    (hp : p ≤ Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) :
    2 * remG p m ((x + y) / 2) ≤ remG p m x + remG p m y ∧
      (2 * remG p m ((x + y) / 2) = remG p m x + remG p m y ↔ x = y) ∧
      remG p m x + remG p m y < remG p m (x + y) := by
  have hp' : p ≤ expEllipticCoeff 2 / wallisRatio 2 := by
    rw [expEllipticCoeff_div_wallisRatio_two]; exact hp
  have hsc := strictConvexOn_remG_Ico hp' m
  have hx : x ∈ Ico (0 : ℝ) 1 := ⟨hx0.le, by linarith⟩
  have hy : y ∈ Ico (0 : ℝ) 1 := ⟨hy0.le, by linarith⟩
  have hjensen : 2 * remG p m ((x + y) / 2) ≤ remG p m x + remG p m y := by
    have hc := hsc.convexOn.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring] at hc; linarith
  have heq_iff : 2 * remG p m ((x + y) / 2) = remG p m x + remG p m y ↔ x = y := by
    constructor
    · intro heq; by_contra hne
      have hlt := hsc.2 hx hy hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at hlt
      rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring] at hlt; linarith
    · rintro rfl; ring_nf
  have hpet := petrovic_lt_of_strictConvexOn hsc hx0 hy0 hxy1
  rw [remG_zero, zero_add] at hpet
  exact ⟨hjensen, heq_iff, hpet⟩

/-- Reversed Jensen and Petrović double inequality for `R_{p,m}` when `4 ≤ p`. -/
theorem remG_jensen_petrovic_of_ge {m : ℕ} {p x y : ℝ} (hp : 4 ≤ p)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) :
    remG p m (x + y) < remG p m x + remG p m y ∧
      remG p m x + remG p m y ≤ 2 * remG p m ((x + y) / 2) ∧
      (remG p m x + remG p m y = 2 * remG p m ((x + y) / 2) ↔ x = y) := by
  have hsc := strictConcaveOn_remG_Ico hp m
  have hsc_neg : StrictConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -remG p m t) :=
    ⟨hsc.1, fun a ha b hb hab c d hc hd hcd ↦ by
      have h := hsc.2 ha hb hab hc hd hcd; simp only [smul_eq_mul] at *; linarith⟩
  have hx : x ∈ Ico (0 : ℝ) 1 := ⟨hx0.le, by linarith⟩
  have hy : y ∈ Ico (0 : ℝ) 1 := ⟨hy0.le, by linarith⟩
  have hjensen : remG p m x + remG p m y ≤ 2 * remG p m ((x + y) / 2) := by
    have hc := hsc_neg.convexOn.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring] at hc; linarith
  have heq_iff : remG p m x + remG p m y = 2 * remG p m ((x + y) / 2) ↔ x = y := by
    constructor
    · intro heq; by_contra hne
      have hlt := hsc.2 hx hy hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at hlt
      rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring] at hlt; linarith
    · rintro rfl; ring_nf
  have hpet := petrovic_lt_of_strictConvexOn hsc_neg hx0 hy0 hxy1
  simp only [remG_zero, neg_zero, zero_add] at hpet
  exact ⟨by linarith, hjensen, heq_iff⟩

private lemma prop3_left_diff_eq (p : ℝ) (m : ℕ) (x y : ℝ) :
    (2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
        p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 2 / Real.sqrt (1 - (x + y) / 2)) +
        ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - 2 * ((x + y) / 2) ^ n)) -
      (Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y))) =
      2 * remG p m ((x + y) / 2) - (remG p m x + remG p m y) := by
  simp only [remG_def, funcG_def, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

private lemma prop3_right_diff_eq (p : ℝ) (m : ℕ) (x y : ℝ) :
    (Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y))) -
      (Real.exp (legendreK (Real.sqrt (x + y))) +
        p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y)) +
        ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - (x + y) ^ n)) =
      (remG p m x + remG p m y) - remG p m (x + y) := by
  simp only [remG_def, funcG_def, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sub_sub]
  ring

/-- **Case-1 Erratum Counterexample (Proposition 3)**: at `x = y = 1/4`, the left inequality of
Proposition 3 is an identity (`LHS = middle`) for `p = 0 ≤ b_2 / W_2` and `p = 4 ≥ 4`. -/
theorem prop3_strict_left_counterexample (m : ℕ) :
    (∃ p x y : ℝ, p ≤ Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48 ∧
        x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ x + y ∈ Ioo (0 : ℝ) 1 ∧
        2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
            p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) -
              2 / Real.sqrt (1 - (x + y) / 2)) +
            ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - 2 * ((x + y) / 2) ^ n) =
          Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y))) ∧
      (∃ p x y : ℝ, 4 ≤ p ∧ x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ x + y ∈ Ioo (0 : ℝ) 1 ∧
        2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
            p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) -
              2 / Real.sqrt (1 - (x + y) / 2)) +
            ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - 2 * ((x + y) / 2) ^ n) =
          Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y))) := by
  have hid (p : ℝ) :
      2 * Real.exp (legendreK (Real.sqrt (((1 / 4 : ℝ) + 1 / 4) / 2))) +
          p * (1 / Real.sqrt (1 - 1 / 4) + 1 / Real.sqrt (1 - 1 / 4) -
            2 / Real.sqrt (1 - ((1 / 4 : ℝ) + 1 / 4) / 2)) +
          ∑ n ∈ range (m + 1), gCoeff p n *
            ((1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n - 2 * (((1 / 4 : ℝ) + 1 / 4) / 2) ^ n) =
        Real.exp (legendreK (Real.sqrt (1 / 4))) + Real.exp (legendreK (Real.sqrt (1 / 4))) := by
    have heq := prop3_left_diff_eq p m (1 / 4) (1 / 4)
    have hrem : 2 * remG p m (((1 / 4 : ℝ) + 1 / 4) / 2) - (remG p m (1 / 4) + remG p m (1 / 4)) =
        0 := by norm_num; ring
    linarith
  exact ⟨⟨0, 1 / 4, 1 / 4, by positivity, by norm_num, by norm_num, by norm_num, hid 0⟩,
    ⟨4, 1 / 4, 1 / 4, le_rfl, by norm_num, by norm_num, by norm_num, hid 4⟩⟩

/-- Repaired **Proposition 3 (`\label{P3}`, `p ≤ π(π + 9) exp(π / 2) / 48`)**. -/
theorem prop3_of_le (m : ℕ) {p x y : ℝ}
    (hp : p ≤ Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) :
    2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 2 / Real.sqrt (1 - (x + y) / 2)) +
          ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - 2 * ((x + y) / 2) ^ n) ≤
        Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ∧
      Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) <
        Real.exp (legendreK (Real.sqrt (x + y))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y)) +
          ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - (x + y) ^ n) := by
  obtain ⟨hl, _, hr⟩ := remG_jensen_petrovic_of_le (m := m) hp hx0 hy0 hxy1
  exact ⟨by linarith [prop3_left_diff_eq p m x y], by linarith [prop3_right_diff_eq p m x y]⟩

/-- Strict repaired **Proposition 3 (`\label{P3}`, `p ≤ π(π + 9) exp(π / 2) / 48`)** when
`x ≠ y`. -/
theorem prop3_of_le_strict (m : ℕ) {p x y : ℝ}
    (hp : p ≤ Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) (hne : x ≠ y) :
    2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 2 / Real.sqrt (1 - (x + y) / 2)) +
          ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - 2 * ((x + y) / 2) ^ n) <
        Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ∧
      Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) <
        Real.exp (legendreK (Real.sqrt (x + y))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y)) +
          ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - (x + y) ^ n) := by
  obtain ⟨hl, heq, hr⟩ := remG_jensen_petrovic_of_le (m := m) hp hx0 hy0 hxy1
  have hlt := lt_of_le_of_ne hl (fun h ↦ hne (heq.mp h))
  exact ⟨by linarith [prop3_left_diff_eq p m x y], by linarith [prop3_right_diff_eq p m x y]⟩

/-- Reversed repaired **Proposition 3 (`\label{P3}`, `4 ≤ p`)**. -/
theorem prop3_of_ge (m : ℕ) {p x y : ℝ} (hp : 4 ≤ p)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) :
    Real.exp (legendreK (Real.sqrt (x + y))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y)) +
          ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - (x + y) ^ n) <
        Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ∧
      Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ≤
        2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 2 / Real.sqrt (1 - (x + y) / 2)) +
          ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - 2 * ((x + y) / 2) ^ n) := by
  obtain ⟨hr, hl, _⟩ := remG_jensen_petrovic_of_ge (m := m) hp hx0 hy0 hxy1
  exact ⟨by linarith [prop3_right_diff_eq p m x y], by linarith [prop3_left_diff_eq p m x y]⟩

/-- Strict reversed repaired **Proposition 3 (`\label{P3}`, `4 ≤ p`)** when `x ≠ y`. -/
theorem prop3_of_ge_strict (m : ℕ) {p x y : ℝ} (hp : 4 ≤ p)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) (hne : x ≠ y) :
    Real.exp (legendreK (Real.sqrt (x + y))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y)) +
          ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - (x + y) ^ n) <
        Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ∧
      Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) <
        2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 2 / Real.sqrt (1 - (x + y) / 2)) +
          ∑ n ∈ range (m + 1), gCoeff p n * (x ^ n + y ^ n - 2 * ((x + y) / 2) ^ n) := by
  obtain ⟨hr, hl, heq⟩ := remG_jensen_petrovic_of_ge (m := m) hp hx0 hy0 hxy1
  have hlt := lt_of_le_of_ne hl (fun h ↦ hne (heq.mp h))
  exact ⟨by linarith [prop3_right_diff_eq p m x y], by linarith [prop3_left_diff_eq p m x y]⟩

private lemma cor1_sum_left (p x y : ℝ) :
    ∑ n ∈ range (0 + 1), gCoeff p n * (x ^ n + y ^ n - 2 * ((x + y) / 2) ^ n) = 0 := by
  simp; norm_num

private lemma cor1_sum_right (p x y : ℝ) :
    p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y)) +
        ∑ n ∈ range (0 + 1), gCoeff p n * (x ^ n + y ^ n - (x + y) ^ n) =
      p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y) - 1) +
        Real.exp (Real.pi / 2) := by
  simp [gCoeff_def]; ring

/-- **Case-1 Erratum Counterexample (Corollary 1)**: at `m = 0` and `x = y = 1/4`, the left
inequality of Corollary 1 is an identity (`LHS = middle`) for `p = 0` and `p = 4`. -/
theorem cor1_strict_left_counterexample :
    (∃ p x y : ℝ, p ≤ Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48 ∧
        x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ x + y ∈ Ioo (0 : ℝ) 1 ∧
        2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
            p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) -
              2 / Real.sqrt (1 - (x + y) / 2)) =
          Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y))) ∧
      (∃ p x y : ℝ, 4 ≤ p ∧ x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ x + y ∈ Ioo (0 : ℝ) 1 ∧
        2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
            p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) -
              2 / Real.sqrt (1 - (x + y) / 2)) =
          Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y))) := by
  simpa only [cor1_sum_left, add_zero] using prop3_strict_left_counterexample 0

/-- Repaired **Corollary 1 (`\label{C-P3-m=0}`, `p ≤ π(π + 9) exp(π / 2) / 48`)**. -/
theorem cor1_of_le {p x y : ℝ}
    (hp : p ≤ Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) :
    2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 2 / Real.sqrt (1 - (x + y) / 2)) ≤
        Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ∧
      Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) <
        Real.exp (legendreK (Real.sqrt (x + y))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y) - 1) +
          Real.exp (Real.pi / 2) := by
  have h := prop3_of_le 0 hp hx0 hy0 hxy1
  rw [cor1_sum_left, add_zero, add_assoc, cor1_sum_right, ← add_assoc] at h; exact h

/-- Strict repaired **Corollary 1 (`\label{C-P3-m=0}`, `p ≤ π(π + 9) exp(π / 2) / 48`)** when
`x ≠ y`. -/
theorem cor1_of_le_strict {p x y : ℝ}
    (hp : p ≤ Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) (hne : x ≠ y) :
    2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 2 / Real.sqrt (1 - (x + y) / 2)) <
        Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ∧
      Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) <
        Real.exp (legendreK (Real.sqrt (x + y))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y) - 1) +
          Real.exp (Real.pi / 2) := by
  have h := prop3_of_le_strict 0 hp hx0 hy0 hxy1 hne
  rw [cor1_sum_left, add_zero, add_assoc, cor1_sum_right, ← add_assoc] at h; exact h

/-- Reversed repaired **Corollary 1 (`\label{C-P3-m=0}`, `4 ≤ p`)**. -/
theorem cor1_of_ge {p x y : ℝ} (hp : 4 ≤ p) (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) :
    Real.exp (legendreK (Real.sqrt (x + y))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y) - 1) +
          Real.exp (Real.pi / 2) <
        Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ∧
      Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ≤
        2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) -
            2 / Real.sqrt (1 - (x + y) / 2)) := by
  have h := prop3_of_ge 0 hp hx0 hy0 hxy1
  rw [cor1_sum_left, add_zero, add_assoc, cor1_sum_right, ← add_assoc] at h; exact h

/-- Strict reversed repaired **Corollary 1 (`\label{C-P3-m=0}`, `4 ≤ p`)** when `x ≠ y`. -/
theorem cor1_of_ge_strict {p x y : ℝ} (hp : 4 ≤ p)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) (hne : x ≠ y) :
    Real.exp (legendreK (Real.sqrt (x + y))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 - x - y) - 1) +
          Real.exp (Real.pi / 2) <
        Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) ∧
      Real.exp (legendreK (Real.sqrt x)) + Real.exp (legendreK (Real.sqrt y)) <
        2 * Real.exp (legendreK (Real.sqrt ((x + y) / 2))) +
          p * (1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - y) -
            2 / Real.sqrt (1 - (x + y) / 2)) := by
  have h := prop3_of_ge_strict 0 hp hx0 hy0 hxy1 hne
  rw [cor1_sum_left, add_zero, add_assoc, cor1_sum_right, ← add_assoc] at h; exact h

/-! ### 6. Remark 5 -/

/-- Exact value `K(1 / √2) = Γ(1 / 4)^2 / (4 √π)`. -/
theorem legendreK_one_div_sqrt_two :
    legendreK (1 / Real.sqrt 2) = Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi) := by
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [← hsqrt, legendreK_sqrt_eq (by norm_num) (by norm_num),
    ordinaryHypergeometric_half_half_one_at_half, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpi := Real.pi_ne_zero; field_simp; ring

private lemma remark5_remG_id {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    Real.exp (legendreK r) + Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) -
        4 * (1 / r + 1 / Real.sqrt (1 - r ^ 2)) - 2 * (Real.exp (Real.pi / 2) - 4) =
      remG 4 0 (r ^ 2) + remG 4 0 (1 - r ^ 2) := by
  have h1 : remG 4 0 (r ^ 2) =
      Real.exp (legendreK r) - 4 / Real.sqrt (1 - r ^ 2) - (Real.exp (Real.pi / 2) - 4) := by
    simp [remG_def, funcG_def, Real.sqrt_sq hr0.le, gCoeff_def]
  have h2 : remG 4 0 (1 - r ^ 2) =
      Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) - 4 / r - (Real.exp (Real.pi / 2) - 4) := by
    simp [remG_def, funcG_def, Real.sqrt_sq hr0.le, gCoeff_def]
  rw [h1, h2]; ring

private lemma remark5_mid_id :
    2 * Real.exp (legendreK (1 / Real.sqrt 2)) - 8 * Real.sqrt 2 -
        2 * (Real.exp (Real.pi / 2) - 4) =
      2 * remG 4 0 (1 / 2) := by
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  simp only [remG_def, funcG_def, hsqrt, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, gCoeff_def,
    expEllipticCoeff_zero, wallisRatio_zero]
  field_simp; ring

private lemma remG_four_zero_gt_neg_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -x * (Real.exp (Real.pi / 2) - 4) < remG 4 0 x := by
  have hsc := strictConcaveOn_remG_Ico (q := 4) le_rfl 0
  have hslope_anti : ∀ u v : ℝ, 0 < u → u < v → v < 1 → remG 4 0 v / v < remG 4 0 u / u := by
    intro u v hu0 huv hv1
    have hv0 : 0 < v := hu0.trans huv
    have hcomb := hsc.2 ⟨le_rfl, zero_lt_one⟩ ⟨hv0.le, hv1⟩ hv0.ne
      (sub_pos.mpr ((div_lt_one hv0).mpr huv)) (div_pos hu0 hv0) (by ring)
    simp only [smul_eq_mul, remG_zero, mul_zero, zero_add] at hcomb
    rw [show (u / v) * v = u by field_simp [hv0.ne']] at hcomb
    refine (div_lt_div_iff₀ hv0 hu0).mpr ?_
    calc remG 4 0 v * u = (u / v * remG 4 0 v) * v := by field_simp [hv0.ne']
      _ < remG 4 0 u * v := mul_lt_mul_of_pos_right hcomb hv0
  have hlim : Tendsto (fun z : ℝ ↦ remG 4 0 z / z) (𝓝[<] 1)
      (𝓝 (-(Real.exp (Real.pi / 2) - 4))) := by
    have hdiv := (tendsto_exp_legendreK_sub_four_div_sqrt_nhdsLT_one.sub_const
      (Real.exp (Real.pi / 2) - 4)).div
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1))
      one_ne_zero
    rw [zero_sub, div_one] at hdiv
    refine hdiv.congr fun z ↦ ?_
    simp [Pi.div_apply, remG_def, funcG_def, gCoeff_def]
  have hv_mem : (x + 1) / 2 ∈ Ioo x 1 := ⟨by linarith, by linarith⟩
  have h1 := hslope_anti x ((x + 1) / 2) hx0 hv_mem.1 hv_mem.2
  have h2 : -(Real.exp (Real.pi / 2) - 4) ≤ remG 4 0 ((x + 1) / 2) / ((x + 1) / 2) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hv_mem.2] with z hz
    exact (hslope_anti ((x + 1) / 2) z (by linarith) hz.1 hz.2).le
  have hlt := (lt_div_iff₀ hx0).mp (h2.trans_lt h1); linarith

/-- **Remark 5**: double inequality for
`exp(K(r)) + exp(K(r')) - 4(1/r + 1/r')` on `(0, 1)`. -/
theorem remark5_double_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.exp (Real.pi / 2) - 4 <
        Real.exp (legendreK r) + Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) -
          4 * (1 / r + 1 / Real.sqrt (1 - r ^ 2)) ∧
      Real.exp (legendreK r) + Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) -
          4 * (1 / r + 1 / Real.sqrt (1 - r ^ 2)) ≤
        2 * Real.exp (legendreK (1 / Real.sqrt 2)) - 8 * Real.sqrt 2 := by
  have hr2_0 : 0 < r ^ 2 := sq_pos_of_pos hr0; have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hl1 := remG_four_zero_gt_neg_mul hr2_0 hr2_1
  have hl2 := remG_four_zero_gt_neg_mul (sub_pos.mpr hr2_1) (by linarith)
  have hc := (strictConcaveOn_remG_Ico (q := 4) le_rfl 0).concaveOn.2 ⟨hr2_0.le, hr2_1⟩
    ⟨(sub_pos.mpr hr2_1).le, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * r ^ 2 + (1 / 2 : ℝ) * (1 - r ^ 2) = 1 / 2 by ring] at hc
  exact ⟨by linarith [remark5_remG_id hr0 hr1],
    by linarith [remark5_remG_id hr0 hr1, remark5_mid_id]⟩

/-- Equality on the right-hand side of Remark 5 holds iff `r = 1 / √2`. -/
theorem remark5_upper_eq_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.exp (legendreK r) + Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) -
        4 * (1 / r + 1 / Real.sqrt (1 - r ^ 2)) =
      2 * Real.exp (legendreK (1 / Real.sqrt 2)) - 8 * Real.sqrt 2 ↔
      r = 1 / Real.sqrt 2 := by
  constructor
  · intro heq; by_contra hne
    have hsq_ne : r ^ 2 ≠ 1 - r ^ 2 := fun hsq ↦ hne ((sq_eq_sq₀ hr0.le (by positivity)).mp
      (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith))
    have hr2_0 : 0 < r ^ 2 := sq_pos_of_pos hr0; have hr2_1 : r ^ 2 < 1 := by nlinarith
    have hlt := (strictConcaveOn_remG_Ico (q := 4) le_rfl 0).2 ⟨hr2_0.le, hr2_1⟩
      ⟨(sub_pos.mpr hr2_1).le, by linarith⟩ hsq_ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    rw [show (1 / 2 : ℝ) * r ^ 2 + (1 / 2 : ℝ) * (1 - r ^ 2) = 1 / 2 by ring] at hlt
    linarith [remark5_remG_id hr0 hr1, remark5_mid_id]
  · rintro rfl
    have hsq : 1 - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, Real.sqrt_sq (by positivity), one_div_one_div]; ring

/-- Boundary limit `exp(K(r)) + exp(K(r')) - 4(1/r + 1/r') → exp(π / 2) - 4` as `r → 0⁺`, proving
sharpness of the lower bound in Remark 5. -/
theorem remark5_tendsto_zero_right :
    Tendsto (fun r : ℝ ↦ Real.exp (legendreK r) + Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) -
        4 * (1 / r + 1 / Real.sqrt (1 - r ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.exp (Real.pi / 2) - 4)) := by
  have hK0 : ContinuousAt legendreK 0 := TauCeti.Real.continuousOn_legendreK.continuousAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num))
  have hexp0 : Tendsto (fun r : ℝ ↦ Real.exp (legendreK r)) (𝓝[>] 0)
      (𝓝 (Real.exp (Real.pi / 2))) := by
    simpa [Function.comp_def, TauCeti.Real.legendreK_zero] using
      ((Real.continuous_exp.continuousAt.comp hK0).tendsto).mono_left nhdsWithin_le_nhds
  have hs0 : Tendsto (fun r : ℝ ↦ 4 / Real.sqrt (1 - r ^ 2)) (𝓝[>] 0) (𝓝 4) := by
    simpa [Pi.div_def] using
      (ContinuousAt.div continuousAt_const (ContinuousAt.sqrt (by fun_prop))
        (by norm_num) : ContinuousAt (fun r : ℝ ↦ 4 / Real.sqrt (1 - r ^ 2)) 0).tendsto.mono_left
        nhdsWithin_le_nhds
  have hcomp_lim : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ 1 - r ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      change 1 - r ^ 2 < 1; nlinarith [sq_pos_of_pos hr.1]
  have htot := (hexp0.sub hs0).add
    (tendsto_exp_legendreK_sub_four_div_sqrt_nhdsLT_one.comp hcomp_lim)
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
  simp only [Function.comp_apply, sub_sub_cancel, Real.sqrt_sq hr.1.le]; ring

end

end Papers.arxiv_2405_19651
