module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import PaperLib.Combinatorics.Analytic.RayleighContour
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Catalan Generating Function and Logarithmic Singular Expansions

Analyticity of the Catalan generating function `C(z) = 2 / (1 + √(1 - 4z))` and its logarithmic
powers `D^{(m)}(z) = (log C(z))^m` on the rescaled Flajolet–Odlyzko Δ-domain
`rescaledDeltaDomain (1 / 4) phi R`, exact Taylor series identification on `Metric.ball 0 (1 / 4)`,
repaired local singular expansions near `z = 1 / 4`, and the erratum witness for the intermediate
display in Example `eg:Catalan` of `arXiv:2405.08133`, proved under standard Lean axioms.

## Main declarations

- `hasFPowerSeriesOnBall_of_hasSum_ball`: builds a `HasFPowerSeriesOnBall` at `0` from pointwise
  power-series convergence on `Metric.ball 0 R`.
- `catalanGF`, `hasSum_catalan_mul_pow_catalanGF`, `catalanGF_taylorCoeff`: Catalan generating
  function and its Taylor expansion on `Metric.ball 0 (1 / 4)`.
- `catalanLogPower`, `catalanLogLinearCoeff`: logarithmic powers `(log (catalanGF z))^m` and
  subleading linear `(1 - 4z)` coefficients.
- `log_catalanGF_expansion_isBigO`, `catalanLogPower_expansion_isBigO`,
  `catalanLogPower_line70_expansion_isBigO`: repaired singular expansions near `z = 1 / 4`.
- `not_isBigO_paper_line69`: counterexample witness to the intermediate sign/coefficient typo
  in `eg:Catalan`.
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter Metric Set Topology
open scoped Asymptotics

/-! ### 1. Power-Series Helper and Catalan Generating Function -/

/-- Construct a `HasFPowerSeriesOnBall` at `0` from pointwise power-series sums on a ball. -/
theorem hasFPowerSeriesOnBall_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hs : ∀ y ∈ Metric.ball (0 : ℂ) R, HasSum (fun k : ℕ ↦ c k * y ^ k) (f y)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  refine ⟨?_, ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr
      exact hr
    have hsr := hs (r : ℂ) (by
      rw [Metric.mem_ball, dist_zero_right]
      simpa [Complex.norm_real, Real.norm_of_nonneg r.2] using hr_lt)
    have hbd : Tendsto (fun k : ℕ ↦ ‖c k * (r : ℂ) ^ k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hsr.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ ‖c k * (r : ℂ) ^ k‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖c k * (r : ℂ) ^ k‖ ≤ C := by
      rcases lt_or_ge k (N + 1) with hk | hk
      · exact (Finset.le_sup' (fun j ↦ ‖c j * (r : ℂ) ^ j‖)
          (Finset.mem_range.mpr hk)).trans (le_max_right 1 _)
      · have := hN k (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.2] using hle
  · have hy_lt : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hR] at hy
      exact hy
    have hsy := hs y (by simpa [Metric.mem_ball, dist_zero_right] using hy_lt)
    rw [zero_add]
    refine hsy.congr_fun fun k ↦ ?_
    simp [smul_eq_mul, mul_comm]

/-- Catalan generating function `C(z) = 2 / (1 + √(1 - 4z))`, resolving the removable singularity
of `(1 - √(1 - 4z)) / (2z)` at `z = 0`. -/
noncomputable def catalanGF (z : ℂ) : ℂ :=
  2 / (1 + (1 - 4 * z) ^ (1 / 2 : ℂ))

/-- Unfolding formula for `catalanGF`. -/
theorem catalanGF_def :
    catalanGF = fun z : ℂ ↦ 2 / (1 + (1 - 4 * z) ^ (1 / 2 : ℂ)) := by
  rfl

/-- Application formula for `catalanGF`. -/
@[simp]
theorem catalanGF_apply (z : ℂ) :
    catalanGF z = 2 / (1 + (1 - 4 * z) ^ (1 / 2 : ℂ)) := by
  rfl

/-- At `z = 0`, `catalanGF 0 = 1`. -/
theorem catalanGF_zero : catalanGF 0 = 1 := by
  rw [catalanGF_apply]
  norm_num

private lemma one_sub_four_mul_mem_slitPlane {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :
    1 - 4 * z ∈ Complex.slitPlane := by
  have h := Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hphi0 hz
  rwa [show 1 - z / (1 / 4 : ℂ) = 1 - 4 * z by ring] at h

private lemma re_one_add_cpow_half_gt_one {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :
    1 < (1 + (1 - 4 * z) ^ (1 / 2 : ℂ)).re := by
  have hpos := Combinatorics.Analytic.re_cpow_half_pos_of_mem_slitPlane
    (one_sub_four_mul_mem_slitPlane hphi0 hz)
  simpa using add_lt_add_right hpos 1

private lemma one_add_cpow_half_ne_zero {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :
    1 + (1 - 4 * z) ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h0
  have hgt := re_one_add_cpow_half_gt_one hphi0 hz
  rw [h0, Complex.zero_re] at hgt
  linarith

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow z 2

/-- On `rescaledDeltaDomain (1 / 4) phi R` (`0 ≤ phi`), `catalanGF z` has strictly positive real
part. -/
theorem re_catalanGF_pos_of_mem_rescaledDeltaDomain {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :
    0 < (catalanGF z).re := by
  let d : ℂ := 1 + (1 - 4 * z) ^ (1 / 2 : ℂ)
  have hd_re : 0 < d.re := lt_trans zero_lt_one (re_one_add_cpow_half_gt_one hphi0 hz)
  have hd_ne : d ≠ 0 := one_add_cpow_half_ne_zero hphi0 hz
  have hns : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd_ne
  rw [catalanGF_apply]
  change 0 < (2 / d).re
  rw [div_eq_mul_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    Complex.inv_re]
  positivity

/-- Every value of `catalanGF` on `rescaledDeltaDomain (1 / 4) phi R` (`0 ≤ phi`) lies in
`Complex.slitPlane`. -/
theorem catalanGF_mem_slitPlane_of_mem_rescaledDeltaDomain {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :
    catalanGF z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_catalanGF_pos_of_mem_rescaledDeltaDomain hphi0 hz))

/-- `catalanGF z ≠ 0` everywhere on `rescaledDeltaDomain (1 / 4) phi R` (`0 ≤ phi`). -/
theorem catalanGF_ne_zero_of_mem_rescaledDeltaDomain {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :
    catalanGF z ≠ 0 :=
  Complex.slitPlane_ne_zero (catalanGF_mem_slitPlane_of_mem_rescaledDeltaDomain hphi0 hz)

/-- Rationalization identity on `rescaledDeltaDomain (1 / 4) phi R` for `z ≠ 0`:
`catalanGF z = (1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z)`. -/
theorem catalanGF_eq_one_sub_cpow_div {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) (hz0 : z ≠ 0) :
    catalanGF z = (1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z) := by
  have hd_ne : 1 + (1 - 4 * z) ^ (1 / 2 : ℂ) ≠ 0 := one_add_cpow_half_ne_zero hphi0 hz
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
  have hsq : ((1 - 4 * z) ^ (1 / 2 : ℂ)) ^ 2 = 1 - 4 * z := cpow_half_sq (1 - 4 * z)
  rw [catalanGF_apply, div_eq_div_iff hd_ne h2z]
  linear_combination hsq

/-- Quadratic functional equation `z * (catalanGF z) ^ 2 + 1 = catalanGF z` on
`rescaledDeltaDomain (1 / 4) phi R`. -/
theorem mul_sq_catalanGF_add_one {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :
    z * (catalanGF z) ^ 2 + 1 = catalanGF z := by
  have hd_ne : 1 + (1 - 4 * z) ^ (1 / 2 : ℂ) ≠ 0 := one_add_cpow_half_ne_zero hphi0 hz
  have hd2_ne : (1 + (1 - 4 * z) ^ (1 / 2 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
  have hsq : ((1 - 4 * z) ^ (1 / 2 : ℂ)) ^ 2 = 1 - 4 * z := cpow_half_sq (1 - 4 * z)
  rw [catalanGF_apply]
  change z * (2 / (1 + (1 - 4 * z) ^ (1 / 2 : ℂ))) ^ 2 + 1 =
    2 / (1 + (1 - 4 * z) ^ (1 / 2 : ℂ))
  rw [div_pow, mul_div_assoc', div_add_one hd2_ne, div_eq_div_iff hd2_ne hd_ne]
  linear_combination (1 + (1 - 4 * z) ^ (1 / 2 : ℂ)) * hsq

/-- Analyticity of `catalanGF` on `rescaledDeltaDomain (1 / 4) phi R` for `0 ≤ phi < π`. -/
theorem analyticOnNhd_catalanGF {phi R : ℝ} (hphi0 : 0 ≤ phi) (hphiπ : phi < Real.pi) :
    AnalyticOnNhd ℂ catalanGF
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) := by
  have hbase : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 - 4 * z)
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
  have hcpow : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - 4 * z) ^ (1 / 2 : ℂ))
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :=
    hbase.cpow analyticOnNhd_const fun _ hz ↦ one_sub_four_mul_mem_slitPlane hphi0 hz
  have hden : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 + (1 - 4 * z) ^ (1 / 2 : ℂ))
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :=
    analyticOnNhd_const.add hcpow
  refine AnalyticOnNhd.congr
    (Combinatorics.Analytic.isOpen_rescaledDeltaDomain hphi0 hphiπ)
    (analyticOnNhd_const.div hden fun _ hz ↦ one_add_cpow_half_ne_zero hphi0 hz)
    fun z _ ↦ (catalanGF_apply z).symm

private lemma ball_subset_rescaledDeltaDomain_quarter {phi R : ℝ}
    (hphi : phi < Real.pi / 2) (hR : 1 ≤ R) :
    Metric.ball (0 : ℂ) (1 / 4) ⊆
      Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
  refine Combinatorics.Analytic.ball_subset_deltaDomain hphi hR ?_
  rw [Metric.mem_ball, dist_zero_right, norm_div,
    show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  linarith

private lemma neg_half_mul_four_pow_multichoose_neg_half (n : ℕ) :
    -(1 / 2 : ℝ) * (4 : ℝ) ^ (n + 1) * Ring.multichoose (-(1 / 2 : ℝ)) (n + 1) =
      (catalan n : ℝ) := by
  have hmc : Ring.multichoose (-(1 / 2 : ℝ)) (n + 1) =
      (-(1 / 2 : ℝ) / ((n + 1 : ℕ) : ℝ)) * Ring.multichoose (1 / 2 : ℝ) n := by
    rw [Ring.multichoose_eq_prod_range_div_factorial, Ring.multichoose_eq_prod_range_div_factorial,
      Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_zero, add_zero]
    have hprod : (∏ x ∈ Finset.range n, (-(1 / 2 : ℝ) + ((x + 1 : ℕ) : ℝ))) =
        ∏ x ∈ Finset.range n, ((1 / 2 : ℝ) + (x : ℝ)) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      push_cast; ring
    rw [hprod]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hn1, hnf]
  have hcat : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hcb : (n.centralBinom : ℝ) = (4 : ℝ) ^ n * Ring.multichoose (1 / 2 : ℝ) n :=
    Nat.cast_centralBinom_eq_four_pow_mul_multichoose n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hmc, pow_succ]
  apply mul_left_cancel₀ hn1
  calc ((n + 1 : ℕ) : ℝ) *
        (-(1 / 2 : ℝ) * ((4 : ℝ) ^ n * 4) *
          (-(1 / 2 : ℝ) / ((n + 1 : ℕ) : ℝ) * Ring.multichoose (1 / 2 : ℝ) n))
      = (4 : ℝ) ^ n * Ring.multichoose (1 / 2 : ℝ) n := by field_simp [hn1]; ring
    _ = (n.centralBinom : ℝ) := hcb.symm
    _ = ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) := hcat.symm

private lemma cast_multichoose_neg_half (n : ℕ) :
    ((Ring.multichoose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) = Ring.multichoose (-(1 / 2 : ℂ)) n := by
  simp only [Ring.multichoose_eq_prod_range_div_factorial]
  push_cast
  rfl

/-- Power series expansion of `catalanGF` on `Metric.ball 0 (1 / 4)`:
`∑' n, (catalan n : ℂ) * z ^ n = catalanGF z`. -/
theorem hasSum_catalan_mul_pow_catalanGF {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (catalan n : ℂ) * z ^ n) (catalanGF z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [catalanGF_zero]
    have h0 : (fun n : ℕ ↦ (catalan n : ℂ) * (0 : ℂ) ^ n) =
        fun n ↦ if n = 0 then (1 : ℂ) else 0 := by
      ext n; cases n <;> simp
    rw [h0]; exact hasSum_ite_eq 0 1
  have hz_norm : ‖4 * z‖ < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  have hz_eb : 4 * z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]; exact hz_norm
  have hfps := (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose
    (-(1 / 2 : ℂ))).hasSum hz_eb
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hfps
  have h1z : 1 / (1 - 4 * z) ^ (-(1 / 2 : ℂ)) = (1 - 4 * z) ^ (1 / 2 : ℂ) := by
    rw [one_div, Complex.cpow_neg, inv_inv]
  rw [h1z] at hfps
  have hfps' : HasSum (fun n : ℕ ↦ Ring.multichoose (-(1 / 2 : ℂ)) n * (4 * z) ^ n)
      (((1 - 4 * z) ^ (1 / 2 : ℂ) - 1) +
        ∑ i ∈ Finset.range 1, Ring.multichoose (-(1 / 2 : ℂ)) i * (4 * z) ^ i) := by
    simpa [Finset.sum_range_one] using hfps
  have hshift :
      HasSum (fun n : ℕ ↦ Ring.multichoose (-(1 / 2 : ℂ)) (n + 1) * (4 * z) ^ (n + 1))
        ((1 - 4 * z) ^ (1 / 2 : ℂ) - 1) :=
    (hasSum_nat_add_iff 1).mpr hfps'
  have hdiv := hshift.neg.mul_left ((2 * z)⁻¹)
  have hres : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2 :=
    ball_subset_rescaledDeltaDomain_quarter (by linarith [Real.pi_pos]) (by norm_num) hz
  have hgf : catalanGF z = (2 * z)⁻¹ * -((1 - 4 * z) ^ (1 / 2 : ℂ) - 1) := by
    rw [catalanGF_eq_one_sub_cpow_div (by positivity) hres hz0]; ring
  rw [← hgf] at hdiv
  refine hdiv.congr_fun fun n ↦ Eq.symm ?_
  have hcast : -(1 / 2 : ℂ) * (4 : ℂ) ^ (n + 1) * Ring.multichoose (-(1 / 2 : ℂ)) (n + 1) =
      (catalan n : ℂ) := by
    rw [← cast_multichoose_neg_half (n + 1)]
    have hC :
        ((-(1 / 2 : ℝ) * (4 : ℝ) ^ (n + 1) * Ring.multichoose (-(1 / 2 : ℝ)) (n + 1) : ℝ) : ℂ) =
          ((catalan n : ℝ) : ℂ) :=
      congrArg ((↑) : ℝ → ℂ) (neg_half_mul_four_pow_multichoose_neg_half n)
    push_cast at hC; exact hC
  calc (2 * z)⁻¹ * -(Ring.multichoose (-(1 / 2 : ℂ)) (n + 1) * (4 * z) ^ (n + 1))
      = (-(1 / 2 : ℂ) * (4 : ℂ) ^ (n + 1) *
          Ring.multichoose (-(1 / 2 : ℂ)) (n + 1)) * z ^ n := by
        rw [mul_pow, pow_succ z n]; field_simp [hz0]
    _ = (catalan n : ℂ) * z ^ n := by rw [hcast]

/-- Exact Taylor coefficients of `catalanGF` at `0`: `[z^n] catalanGF(z) = catalan n`. -/
theorem catalanGF_taylorCoeff (n : ℕ) :
    iteratedDeriv n catalanGF 0 / (n.factorial : ℂ) = (catalan n : ℂ) := by
  have hres_sub : Metric.ball (0 : ℂ) (1 / 4) ⊆
      Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2 :=
    ball_subset_rescaledDeltaDomain_quarter (by linarith [Real.pi_pos]) (by norm_num)
  have hdiff : DifferentiableOn ℂ catalanGF (Metric.ball (0 : ℂ) (1 / 4)) :=
    ((analyticOnNhd_catalanGF (by positivity)
      (by linarith [Real.pi_pos])).mono hres_sub).differentiableOn
  have hfps : HasFPowerSeriesOnBall catalanGF
      (.ofScalars ℂ fun k ↦ iteratedDeriv k catalanGF 0 / (k.factorial : ℂ)) 0
      (ENNReal.ofReal (1 / 4)) := by
    refine hasFPowerSeriesOnBall_of_hasSum_ball (by norm_num) fun y hy ↦ ?_
    have hts := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := (1 / 4 : ℝ))
      (f := catalanGF) hdiff hy
    refine hts.congr_fun fun k ↦ ?_
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]; ring
  have hfps_cat : HasFPowerSeriesOnBall catalanGF (.ofScalars ℂ fun k ↦ (catalan k : ℂ)) 0
      (ENNReal.ofReal (1 / 4)) :=
    hasFPowerSeriesOnBall_of_hasSum_ball (by norm_num) fun _ hy ↦
      hasSum_catalan_mul_pow_catalanGF hy
  have heq := hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps_cat.hasFPowerSeriesAt
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n fun _ ↦ 1) heq

/-! ### 2. Logarithmic Powers `D^{(m)}(z)` and Singular Expansion at `z = 1 / 4` -/

/-- Logarithmic power `D^{(m)}(z) = (log C(z))^m` from Example `eg:Catalan`. -/
noncomputable def catalanLogPower (m : ℕ) (z : ℂ) : ℂ :=
  (Complex.log (catalanGF z)) ^ m

/-- Unfolding formula for `catalanLogPower`. -/
theorem catalanLogPower_def :
    catalanLogPower = fun (m : ℕ) (z : ℂ) ↦ (Complex.log (catalanGF z)) ^ m := by rfl

/-- Application formula for `catalanLogPower`. -/
@[simp]
theorem catalanLogPower_apply (m : ℕ) (z : ℂ) :
    catalanLogPower m z = (Complex.log (catalanGF z)) ^ m := by rfl

/-- For `m = 0`, `catalanLogPower 0 z = 1` everywhere. -/
theorem catalanLogPower_zero_exp (z : ℂ) : catalanLogPower 0 z = 1 := by simp

/-- For `1 ≤ m`, `catalanLogPower m 0 = 0`. -/
theorem catalanLogPower_at_zero {m : ℕ} (hm : 1 ≤ m) : catalanLogPower m 0 = 0 := by
  rw [catalanLogPower_apply, catalanGF_zero, Complex.log_one, zero_pow (Nat.pos_iff_ne_zero.mp hm)]

/-- Global branch identity on `rescaledDeltaDomain (1 / 4) phi R` (`0 ≤ phi`):
`log (catalanGF z) = log 2 - log (1 + (1 - 4z)^{1/2})`. -/
theorem log_catalanGF_eq_log_two_sub {phi R : ℝ} (hphi0 : 0 ≤ phi) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :
    Complex.log (catalanGF z) =
      (Real.log 2 : ℂ) - Complex.log (1 + (1 - 4 * z) ^ (1 / 2 : ℂ)) := by
  let d : ℂ := 1 + (1 - 4 * z) ^ (1 / 2 : ℂ)
  have hd_slit : d ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (lt_trans zero_lt_one (re_one_add_cpow_half_gt_one hphi0 hz)))
  have hd_arg : d.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp hd_slit).1
  have hd_ne : d ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp hd_slit).2
  rw [catalanGF_apply]
  change Complex.log ((2 : ℂ) / d) = (Real.log 2 : ℂ) - Complex.log d
  rw [div_eq_mul_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.log_ofReal_mul (by norm_num) (inv_ne_zero hd_ne),
    Complex.log_inv d hd_arg, sub_eq_add_neg]

/-- Analyticity of `catalanLogPower m` on `rescaledDeltaDomain (1 / 4) phi R`
(`0 ≤ phi < π`). -/
theorem analyticOnNhd_catalanLogPower {phi R : ℝ} (hphi0 : 0 ≤ phi) (hphiπ : phi < Real.pi)
    (m : ℕ) :
    AnalyticOnNhd ℂ (catalanLogPower m)
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) := by
  have hlog : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.log (catalanGF z))
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :=
    (analyticOnNhd_catalanGF hphi0 hphiπ).clog fun _ hz ↦
      catalanGF_mem_slitPlane_of_mem_rescaledDeltaDomain hphi0 hz
  exact AnalyticOnNhd.congr
    (Combinatorics.Analytic.isOpen_rescaledDeltaDomain hphi0 hphiπ)
    (hlog.pow m) fun _ _ ↦ rfl

/-- Differentiability of `catalanLogPower m` on `rescaledDeltaDomain (1 / 4) phi R`
(`0 ≤ phi < π`). -/
theorem differentiableOn_catalanLogPower {phi R : ℝ} (hphi0 : 0 ≤ phi) (hphiπ : phi < Real.pi)
    (m : ℕ) :
    DifferentiableOn ℂ (catalanLogPower m)
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R) :=
  (analyticOnNhd_catalanLogPower hphi0 hphiπ m).differentiableOn

/-- Taylor series expansion of `catalanLogPower m` on `Metric.ball 0 (1 / 4)`. -/
theorem hasSum_taylorCoeff_catalanLogPower (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (catalanLogPower m) 0 / (n.factorial : ℂ)) * z ^ n)
      (catalanLogPower m z) := by
  have hsub : Metric.ball (0 : ℂ) (1 / 4) ⊆
      Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2 :=
    ball_subset_rescaledDeltaDomain_quarter (by linarith [Real.pi_pos]) (by norm_num)
  have hdiff : DifferentiableOn ℂ (catalanLogPower m) (Metric.ball (0 : ℂ) (1 / 4)) :=
    (differentiableOn_catalanLogPower (by positivity) (by linarith [Real.pi_pos]) m).mono hsub
  have hts := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := (1 / 4 : ℝ))
    (f := catalanLogPower m) hdiff hz
  refine hts.congr_fun fun n ↦ ?_
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]; ring

/-- Subleading `(1 - 4z)`-coefficient in the singular expansion of `catalanLogPower m` at
`z = 1 / 4`. -/
noncomputable def catalanLogLinearCoeff (m : ℕ) : ℂ :=
  ((m : ℂ) / 2) * (Real.log 2 : ℂ) ^ (m - 1) +
    ((m.choose 2 : ℕ) : ℂ) * (Real.log 2 : ℂ) ^ (m - 2)

/-- Unfolding formula for `catalanLogLinearCoeff`. -/
theorem catalanLogLinearCoeff_def :
    catalanLogLinearCoeff = fun (m : ℕ) ↦
      ((m : ℂ) / 2) * (Real.log 2 : ℂ) ^ (m - 1) +
        ((m.choose 2 : ℕ) : ℂ) * (Real.log 2 : ℂ) ^ (m - 2) := by rfl

/-- Application formula for `catalanLogLinearCoeff`. -/
@[simp]
theorem catalanLogLinearCoeff_apply (m : ℕ) :
    catalanLogLinearCoeff m =
      ((m : ℂ) / 2) * (Real.log 2 : ℂ) ^ (m - 1) +
        ((m.choose 2 : ℕ) : ℂ) * (Real.log 2 : ℂ) ^ (m - 2) := by rfl

private lemma norm_cpow_half_eq_rpow (x : ℂ) : ‖x ^ (1 / 2 : ℂ)‖ = ‖x‖ ^ (1 / 2 : ℝ) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Complex.norm_cpow_of_ne_zero hx]
    simp

private lemma tendsto_cpow_half_one_sub_four_mul {phi R : ℝ} :
    Tendsto (fun z : ℂ ↦ (1 - 4 * z) ^ (1 / 2 : ℂ))
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun z : ℂ ↦ ‖1 - 4 * z‖)
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ ‖1 - 4 * z‖) (1 / 4 : ℂ) := by fun_prop
    simpa [show (1 - 4 * (1 / 4 : ℂ)) = 0 by norm_num] using hc.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
    have hval : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simpa [hval] using hcont.tendsto
  exact (h2.comp h1).congr fun z ↦ (norm_cpow_half_eq_rpow (1 - 4 * z)).symm

private lemma logTaylor_three (u : ℂ) : Complex.logTaylor 3 u = u - u ^ 2 / 2 := by
  rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_succ,
    Complex.logTaylor_zero]
  simp only [Nat.cast_zero, div_zero, zero_add, Nat.cast_one, pow_one, div_one, pow_two]
  norm_num; ring

private lemma eventually_norm_one_sub_four_mul_le_one {phi R : ℝ} :
    ∀ᶠ z in 𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ),
      ‖1 - 4 * z‖ ≤ 1 := by
  have hc : ContinuousAt (fun z : ℂ ↦ ‖1 - 4 * z‖) (1 / 4 : ℂ) := by fun_prop
  have ht : Tendsto (fun z : ℂ ↦ ‖1 - 4 * z‖)
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)) (𝓝 0) := by
    simpa [show (1 - 4 * (1 / 4 : ℂ)) = 0 by norm_num] using hc.mono_left nhdsWithin_le_nhds
  have hev := ht.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  filter_upwards [hev] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hz
  exact hz.le

/-- Repaired local expansion of `log (catalanGF z)` near `z = 1 / 4`:
`log C(z) = log 2 - √(1 - 4z) + (1 / 2)(1 - 4z) + O(|1 - 4z|^{3/2})`. -/
theorem log_catalanGF_expansion_isBigO {phi R : ℝ} (hphi0 : 0 ≤ phi) :
    (fun z : ℂ ↦ Complex.log (catalanGF z) - (Real.log 2 : ℂ) + (1 - 4 * z) ^ (1 / 2 : ℂ) -
      (1 / 2 : ℂ) * (1 - 4 * z)) =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain
        (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)]
      (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) := by
  let l := 𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)
  have hlogO := (Complex.log_sub_logTaylor_isBigO 2).comp_tendsto
    (tendsto_cpow_half_one_sub_four_mul (phi := phi) (R := R))
  have heq : (fun z : ℂ ↦ Complex.log (catalanGF z) - (Real.log 2 : ℂ) +
      (1 - 4 * z) ^ (1 / 2 : ℂ) - (1 / 2 : ℂ) * (1 - 4 * z)) =ᶠ[l]
      fun z : ℂ ↦ -(Complex.log (1 + (1 - 4 * z) ^ (1 / 2 : ℂ)) -
        Complex.logTaylor 3 ((1 - 4 * z) ^ (1 / 2 : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [log_catalanGF_eq_log_two_sub hphi0 hz, logTaylor_three]
    have hsq := cpow_half_sq (1 - 4 * z)
    linear_combination (1 / 2 : ℂ) * hsq
  have hnorm : (fun z : ℂ ↦ ((1 - 4 * z) ^ (1 / 2 : ℂ)) ^ 3) =O[l]
      (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
    rw [one_mul, norm_pow, norm_cpow_half_eq_rpow,
      ← Real.rpow_mul_natCast (norm_nonneg (1 - 4 * z)),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    norm_num
  exact (hlogO.neg_left.trans hnorm).congr' heq.symm EventuallyEq.rfl

private lemma one_sub_four_mul_isBigO_half {phi R : ℝ} :
    (fun z : ℂ ↦ 1 - 4 * z) =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain
      (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)]
      (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_norm_one_sub_four_mul_le_one] with z hz
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h1 : ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz (by norm_num)
  calc ‖1 - 4 * z‖ = ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) * ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]; norm_num
    _ ≤ 1 * ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h1
        (Real.rpow_nonneg (norm_nonneg _) _)
    _ = ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) := one_mul _

private lemma rpow_three_halves_isBigO_half {phi R : ℝ} :
    (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain
      (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)]
      (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) := by
  have h1 : (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) =
      fun z ↦ ‖1 - 4 * z‖ * ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) := by
    ext z
    by_cases hz : 1 - 4 * z = 0
    · simp [hz]
    · rw [← Real.rpow_one_add' (norm_nonneg _) (by norm_num)]; norm_num
  rw [h1]
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_norm_one_sub_four_mul_le_one] with z hz
  rw [one_mul,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hz

private lemma rpow_three_halves_isBigO_norm {phi R : ℝ} :
    (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain
      (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)] (fun z : ℂ ↦ ‖1 - 4 * z‖) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_norm_one_sub_four_mul_le_one] with z hz
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (norm_nonneg _)]
  have h12 : ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz (by norm_num)
  by_cases h0 : 1 - 4 * z = 0
  · simp [h0]
  · calc ‖1 - 4 * z‖ ^ (3 / 2 : ℝ) = ‖1 - 4 * z‖ * ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' (norm_nonneg _) (by norm_num)]; norm_num
      _ ≤ ‖1 - 4 * z‖ * 1 := mul_le_mul_of_nonneg_left h12 (norm_nonneg _)
      _ = ‖1 - 4 * z‖ := mul_one _

/-- Repaired singular expansion of `catalanLogPower m` near `z = 1 / 4` (line 69 repaired):
`D^{(m)}(z) = (log 2)^m - m (log 2)^{m - 1} √(1 - 4z) + c₁ (1 - 4z) + O(|1 - 4z|^{3/2})`. -/
theorem catalanLogPower_expansion_isBigO {phi R : ℝ} (hphi0 : 0 ≤ phi) (m : ℕ) :
    (fun z : ℂ ↦ catalanLogPower m z - (Real.log 2 : ℂ) ^ m +
      (m : ℂ) * (Real.log 2 : ℂ) ^ (m - 1) * (1 - 4 * z) ^ (1 / 2 : ℂ) -
      catalanLogLinearCoeff m * (1 - 4 * z))
      =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)]
      (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) := by
  let l := 𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)
  let L : ℂ := (Real.log 2 : ℂ)
  let w : ℂ → ℂ := fun z ↦ (1 - 4 * z) ^ (1 / 2 : ℂ)
  let r : ℂ → ℂ := fun z ↦ Complex.log (catalanGF z) - L + w z - (1 / 2 : ℂ) * (1 - 4 * z)
  let q : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * (1 - 4 * z) + r z
  let δ : ℂ → ℂ := fun z ↦ -w z + q z
  have hr_O : r =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) :=
    log_catalanGF_expansion_isBigO hphi0
  have hw_O : w =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (norm_cpow_half_eq_rpow (1 - 4 * z)).le)
  have h1_O : (fun z : ℂ ↦ 1 - 4 * z) =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) :=
    one_sub_four_mul_isBigO_half
  have hr_half_O : r =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) :=
    hr_O.trans rpow_three_halves_isBigO_half
  have hq_O1 : q =O[l] (fun z ↦ ‖1 - 4 * z‖) := by
    have h1 : (fun z : ℂ ↦ (1 / 2 : ℂ) * (1 - 4 * z)) =O[l] (fun z ↦ ‖1 - 4 * z‖) :=
      Asymptotics.IsBigO.of_bound (1 / 2) (Eventually.of_forall fun z ↦ by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Real.norm_of_nonneg (norm_nonneg _)])
    exact h1.add (hr_O.trans rpow_three_halves_isBigO_norm)
  have hq_half_O : q =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) :=
    (h1_O.const_mul_left (1 / 2 : ℂ)).add hr_half_O
  have hδ_O : δ =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) := hw_O.neg_left.add hq_half_O
  have hrpow3 : (fun z : ℂ ↦ (‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) ^ 3) =
      (fun z ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) := by
    ext z; rw [← Real.rpow_mul_natCast (norm_nonneg (1 - 4 * z))]; norm_num
  have hwq_O : (fun z ↦ w z * q z) =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) := by
    refine (hw_O.mul hq_O1).congr_right fun z ↦ ?_
    by_cases h0 : 1 - 4 * z = 0
    · simp [h0]
    · rw [← Real.rpow_add_one' (norm_nonneg _) (by norm_num)]; norm_num
  have hq2_O : (fun z ↦ q z ^ 2) =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) := by
    refine ((hq_O1.mul hq_half_O).congr_left fun z ↦ by ring).congr_right fun z ↦ ?_
    by_cases h0 : 1 - 4 * z = 0
    · simp [h0]
    · rw [← Real.rpow_one_add' (norm_nonneg _) (by norm_num)]; norm_num
  have hδ_pow_O : ∀ k : ℕ, 3 ≤ k →
      (fun z ↦ δ z ^ k) =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) := by
    intro k hk
    rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
    have h3 : (fun z ↦ δ z ^ 3) =O[l] (fun z ↦ ‖1 - 4 * z‖ ^ (3 / 2 : ℝ)) :=
      (hδ_O.pow 3).congr_right fun z ↦ congrFun hrpow3 z
    have hj : (fun z ↦ δ z ^ j) =O[l] (fun _ ↦ (1 : ℝ)) := by
      have ht : Tendsto δ l (𝓝 0) := by
        have h0 : Tendsto (fun z : ℂ ↦ ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) l (𝓝 0) :=
          (tendsto_zero_iff_norm_tendsto_zero.mp
            (tendsto_cpow_half_one_sub_four_mul (phi := phi) (R := R))).congr
            fun z ↦ norm_cpow_half_eq_rpow (1 - 4 * z)
        exact Asymptotics.IsBigO.trans_tendsto hδ_O h0
      exact ((ht.pow j).isBigO_one ℝ).congr' EventuallyEq.rfl EventuallyEq.rfl
    refine (h3.mul hj).congr (fun z ↦ by ring) (fun z ↦ by ring)
  have hlog_eq : ∀ z : ℂ, Complex.log (catalanGF z) = L + δ z := fun z ↦ by
    dsimp only [δ, q, r, L, w]; ring
  cases m with
  | zero =>
    refine Asymptotics.IsBigO.of_bound 0 (Eventually.of_forall fun z ↦ ?_)
    simp [catalanLogLinearCoeff_apply]
  | succ m' =>
    cases m' with
    | zero =>
      have heq1 : (fun z : ℂ ↦ catalanLogPower (0 + 1) z - L ^ (0 + 1) +
          ((0 + 1 : ℕ) : ℂ) * L ^ (0 + 1 - 1) * w z -
          catalanLogLinearCoeff (0 + 1) * (1 - 4 * z)) = r := by
        ext z
        rw [catalanLogPower_apply, pow_one, hlog_eq]
        simp only [catalanLogLinearCoeff_apply, Nat.zero_add, Nat.cast_one, pow_zero,
          Nat.sub_self, one_mul, show (1 : ℕ).choose 2 = 0 by decide, Nat.cast_zero, zero_mul,
          add_zero]
        dsimp only [δ, q, r, L, w]
        ring
      exact heq1 ▸ hr_O
    | succ m'' =>
      let m := m'' + 2
      have hbin : ∀ z : ℂ, catalanLogPower m z =
          L ^ m + (m : ℂ) * L ^ (m - 1) * δ z +
            ((m.choose 2 : ℕ) : ℂ) * L ^ (m - 2) * δ z ^ 2 +
            ∑ k ∈ Finset.Ico 3 (m + 1), (m.choose k : ℂ) * L ^ (m - k) * δ z ^ k := by
        intro z
        rw [catalanLogPower_apply, hlog_eq, add_comm L (δ z), add_pow]
        have hs1 : Finset.range (m + 1) = Finset.range 3 ∪ Finset.Ico 3 (m + 1) := by
          ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hs1, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_range] at ha; simp only [Finset.mem_Ico] at hb; omega)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right,
          pow_zero, pow_one, one_mul, Nat.cast_one]
        have htail : ∑ x ∈ Finset.Ico 3 (m + 1), δ z ^ x * L ^ (m - x) * (m.choose x : ℂ) =
            ∑ k ∈ Finset.Ico 3 (m + 1), (m.choose k : ℂ) * L ^ (m - k) * δ z ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [htail]; ring
      have hrem : (fun z : ℂ ↦ catalanLogPower m z - L ^ m +
          (m : ℂ) * L ^ (m - 1) * w z - catalanLogLinearCoeff m * (1 - 4 * z)) =
          fun z ↦ (m : ℂ) * L ^ (m - 1) * r z +
            ((m.choose 2 : ℕ) : ℂ) * L ^ (m - 2) * (-2 * (w z * q z) + q z ^ 2) +
            ∑ k ∈ Finset.Ico 3 (m + 1), (m.choose k : ℂ) * L ^ (m - k) * δ z ^ k := by
        ext z
        rw [hbin z, catalanLogLinearCoeff_apply]
        have hδsq : δ z ^ 2 = (1 - 4 * z) + (-2 * (w z * q z) + q z ^ 2) := by
          have hsq := cpow_half_sq (1 - 4 * z)
          dsimp only [δ, w]
          linear_combination hsq
        have hδ1 : δ z = -w z + (1 / 2 : ℂ) * (1 - 4 * z) + r z := by
          dsimp only [δ, q]; ring
        rw [hδsq, hδ1]
        ring
      rw [hrem]
      refine ((hr_O.const_mul_left _).add
        ((((hwq_O.const_mul_left (-2 : ℂ)).add hq2_O)).const_mul_left _)).add ?_
      have hsum := Asymptotics.IsBigO.sum (s := Finset.Ico 3 (m + 1))
        (A := fun k z ↦ (m.choose k : ℂ) * L ^ (m - k) * δ z ^ k)
        fun k hk ↦ (hδ_pow_O k (Finset.mem_Ico.mp hk).1).const_mul_left _
      exact hsum.congr_left fun z ↦ Finset.sum_apply z (Finset.Ico 3 (m + 1)) _

/-- Line 70 singular expansion of `catalanLogPower m` near `z = 1 / 4`:
`D^{(m)}(z) = (log 2)^m - m (log 2)^{m - 1} √(1 - 4z) + O(|1 - 4z|)`. -/
theorem catalanLogPower_line70_expansion_isBigO {phi R : ℝ} (hphi0 : 0 ≤ phi) (m : ℕ) :
    (fun z : ℂ ↦ catalanLogPower m z - (Real.log 2 : ℂ) ^ m +
      (m : ℂ) * (Real.log 2 : ℂ) ^ (m - 1) * (1 - 4 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)]
      (fun z : ℂ ↦ ‖1 - 4 * z‖) := by
  let l := 𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R] (1 / 4 : ℂ)
  have hexp := catalanLogPower_expansion_isBigO (phi := phi) (R := R) hphi0 m
  have hlin : (fun z : ℂ ↦ catalanLogLinearCoeff m * (1 - 4 * z)) =O[l] (fun z ↦ ‖1 - 4 * z‖) :=
    Asymptotics.IsBigO.of_bound ‖catalanLogLinearCoeff m‖ (Eventually.of_forall fun z ↦ by
      rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)])
  refine ((hexp.trans rpow_three_halves_isBigO_norm).add hlin).congr_left fun z ↦ ?_
  ring

/-- Erratum witness for line 69 of `FPSAC-Logarithmic-arXiv.tex`: the paper's intermediate
expression `log 2 + √(1 - 4z) - (7 / 2)(1 - 4z)` differs from `log C(z)` by `Θ(|1 - 4z|^{1/2})`
and is not even `O(|1 - 4z|)` as `z → 1 / 4` in `rescaledDeltaDomain (1 / 4) (π / 4) 2`. -/
theorem not_isBigO_paper_line69 :
    ¬ ((fun z : ℂ ↦ Complex.log (catalanGF z) - (Real.log 2 : ℂ) -
        (1 - 4 * z) ^ (1 / 2 : ℂ) + (7 / 2 : ℂ) * (1 - 4 * z))
      =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2]
        (1 / 4 : ℂ)] (fun z : ℂ ↦ ‖1 - 4 * z‖)) := by
  intro hO
  let l := 𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2] (1 / 4 : ℂ)
  have htrue :=
    catalanLogPower_line70_expansion_isBigO (phi := Real.pi / 4) (R := 2) (by positivity) 1
  have hdiff : (fun z : ℂ ↦ 2 * (1 - 4 * z) ^ (1 / 2 : ℂ)) =O[l] (fun z ↦ ‖1 - 4 * z‖) := by
    have h72 : (fun z : ℂ ↦ (7 / 2 : ℂ) * (1 - 4 * z)) =O[l] (fun z ↦ ‖1 - 4 * z‖) :=
      Asymptotics.IsBigO.of_bound (7 / 2) (Eventually.of_forall fun z ↦ by
        rw [norm_mul, show ‖(7 / 2 : ℂ)‖ = 7 / 2 by norm_num, Real.norm_of_nonneg (norm_nonneg _)])
    have hc := (htrue.sub hO).add h72
    refine hc.congr_left fun z ↦ ?_
    simp only [catalanLogPower_apply, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
    ring
  obtain ⟨C, hC_nn, hbd⟩ := hdiff.exists_nonneg
  have hbd' := hbd.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbd'
  obtain ⟨δ, hδ, hδ_bd⟩ := hbd'
  let t : ℝ := min (δ / 2) (1 / (4 * (C + 2) ^ 2 + 8))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by positivity)
  have ht_lt_quarter : t < 1 / 4 := by
    have ht_le : t ≤ 1 / (4 * (C + 2) ^ 2 + 8) := min_le_right _ _
    have : 4 < 4 * (C + 2) ^ 2 + 8 := by nlinarith
    linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4) this]
  let z : ℂ := ((1 / 4 - t : ℝ) : ℂ)
  have hz_dist : dist z (1 / 4 : ℂ) < δ := by
    rw [Complex.dist_eq, show z - (1 / 4 : ℂ) = ((-t : ℝ) : ℂ) by dsimp [z]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hz_mem : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2 := by
    refine ball_subset_rescaledDeltaDomain_quarter (by linarith [Real.pi_pos]) (by norm_num) ?_
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ht_lt_quarter)]
    linarith
  have hbound := hδ_bd hz_dist hz_mem
  have h14z : 1 - 4 * z = ((4 * t : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
  have hnorm_4t : ‖1 - 4 * z‖ = 4 * t := by
    rw [h14z, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_eq_rpow, hnorm_4t,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * t)] at hbound
  have h4t_pos : 0 < 4 * t := by positivity
  have ht_le_C : 4 * t ≤ 1 / ((C + 1) ^ 2 + 1) := by
    have ht_le : t ≤ 1 / (4 * (C + 2) ^ 2 + 8) := min_le_right _ _
    have hden : 4 * ((C + 1) ^ 2 + 1) ≤ 4 * (C + 2) ^ 2 + 8 := by nlinarith
    have hinv : 4 / (4 * (C + 2) ^ 2 + 8) ≤ 1 / ((C + 1) ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h4mul : 4 * t ≤ 4 / (4 * (C + 2) ^ 2 + 8) := by
      rw [show (4 : ℝ) / (4 * (C + 2) ^ 2 + 8) = 4 * (1 / (4 * (C + 2) ^ 2 + 8)) by ring]
      exact mul_le_mul_of_nonneg_left ht_le (by norm_num)
    exact h4mul.trans hinv
  have hC_lt : C * Real.sqrt (4 * t) < 2 := by
    have hsq : Real.sqrt (4 * t) < 1 / (C + 1) := by
      rw [Real.sqrt_lt' (by positivity), one_div, inv_pow, ← one_div]
      exact lt_of_le_of_lt ht_le_C (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    have h1 : C * Real.sqrt (4 * t) ≤ C * (1 / (C + 1)) :=
      mul_le_mul_of_nonneg_left hsq.le hC_nn
    have h2 : C * (1 / (C + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hbad : 2 * Real.sqrt (4 * t) ≤ C * (4 * t) := by
    simpa [Real.sqrt_eq_rpow] using hbound
  have hbad2 : 2 ≤ C * Real.sqrt (4 * t) := by
    have hsq_pos : 0 < Real.sqrt (4 * t) := Real.sqrt_pos.mpr h4t_pos
    have hmul : 2 * Real.sqrt (4 * t) ≤ (C * Real.sqrt (4 * t)) * Real.sqrt (4 * t) := by
      calc 2 * Real.sqrt (4 * t) ≤ C * (4 * t) := hbad
        _ = C * (Real.sqrt (4 * t) * Real.sqrt (4 * t)) := by rw [Real.mul_self_sqrt h4t_pos.le]
        _ = (C * Real.sqrt (4 * t)) * Real.sqrt (4 * t) := by ring
    exact le_of_mul_le_mul_right hmul hsq_pos
  linarith

end Papers.arxiv_2405_08133
