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

public import Papers.arxiv_2405_08133.CatalanGF
public import Papers.arxiv_2405_08133.StirlingAsymptotics

import PaperLib.Combinatorics.Analytic.DeltaTransfer
import PaperLib.Combinatorics.Analytic.RayleighContour
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Univariate Catalan Logarithm Asymptotics (`eg:Catalan`)

Downstream coefficient asymptotics and exact formula for Example `eg:Catalan` from
`arXiv:2405.08133`, combining the Δ-domain singular expansion from `CatalanGF` and the
Stirling/multichoose bounds from `StirlingAsymptotics` with the Flajolet–Odlyzko transfer theorem
(`Combinatorics.Analytic.isBigO_iteratedDeriv_div_factorial_of_deltaDomain`) under standard Lean
axioms.

## Main declarations

- `catalanLogPower_taylorCoeff_asymptotic`: `[z^n] (log C(z))^m = (m log^{m-1} 2 / (2 √π))
  n^{-3/2} 4^n + O(4^n n^{-5/2})` for every `m : ℕ`.
- `catalanLogPower_leadingCoeff_ne_zero`: non-vanishing of the leading constant for `1 ≤ m`.
- `catalanLogPower_one_taylorCoeff`: exact formula `[z^n] log C(z) = binom(2n, n) / (2n)` for
  `1 ≤ n`.

## Source correspondence

- `\label{eg:Catalan}` (lines 62–77 of `FPSAC-Logarithmic-arXiv.tex`):
  `catalanLogPower_taylorCoeff_asymptotic`, `catalanLogPower_leadingCoeff_ne_zero`,
  `catalanLogPower_one_taylorCoeff`.
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter Metric Set Topology
open scoped Asymptotics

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

private lemma ball_subset_rescaledDeltaDomain_quarter {phi R : ℝ}
    (hphi : phi < Real.pi / 2) (hR : 1 ≤ R) :
    Metric.ball (0 : ℂ) (1 / 4) ⊆
      Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) phi R := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
  refine Combinatorics.Analytic.ball_subset_deltaDomain hphi hR ?_
  rw [Metric.mem_ball, dist_zero_right, norm_div, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  linarith

private lemma cast_multichoose_ofReal (x : ℝ) (n : ℕ) :
    ((Ring.multichoose x n : ℝ) : ℂ) = Ring.multichoose (x : ℂ) n := by
  simp only [Ring.multichoose_eq_prod_range_div_factorial]
  push_cast
  rfl

/-- **Example `eg:Catalan` (line 75 of `FPSAC-Logarithmic-arXiv.tex`)**: for every `m : ℕ`,
`[z^n] (log C(z))^m = (m log^{m-1} 2 / (2 √π)) n^{-3/2} 4^n + O(4^n n^{-5/2})` as `n → ∞`. -/
theorem catalanLogPower_taylorCoeff_asymptotic (m : ℕ) :
    (fun n : ℕ ↦ iteratedDeriv n (catalanLogPower m) 0 / (n.factorial : ℂ) -
      ((m : ℂ) * ((Real.log 2 : ℂ) ^ (m - 1)) / (2 * (Real.sqrt Real.pi : ℂ))) *
        (n : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ n) =O[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  let U := Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2
  let a₀ : ℂ := (Real.log 2 : ℂ) ^ m
  let c₀ : ℂ := -(m : ℂ) * (Real.log 2 : ℂ) ^ (m - 1)
  let c₁ : ℂ := catalanLogLinearCoeff m
  let g : ℂ → ℂ := fun z ↦ c₀ * (1 - 4 * z) ^ (1 / 2 : ℂ)
  let E : ℂ → ℂ := fun z ↦ catalanLogPower m z - a₀ - g z - c₁ * (1 - 4 * z)
  have hphi0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hphi_pi : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hR : (1 : ℝ) < 2 := by norm_num
  have hrho : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hU_open : IsOpen U :=
    Combinatorics.Analytic.isOpen_rescaledDeltaDomain hphi0.le
      (hphi_pi.trans (half_lt_self Real.pi_pos))
  have hzero_mem : (0 : ℂ) ∈ U := by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff, zero_div]
    exact Combinatorics.Analytic.zero_mem_deltaDomain
      (hphi_pi.trans (half_lt_self Real.pi_pos)) (by positivity)
  have hE_diff : DifferentiableOn ℂ E U := by
    have hf := differentiableOn_catalanLogPower (R := 2) hphi0.le
      (hphi_pi.trans (half_lt_self Real.pi_pos)) m
    have hg : DifferentiableOn ℂ g U :=
      (((differentiableOn_const 1).sub
        (differentiableOn_const 4 |>.mul differentiableOn_id)).cpow_const
        fun _ hz ↦ one_sub_four_mul_mem_slitPlane hphi0.le hz).const_mul c₀
    have hlin : DifferentiableOn ℂ (fun z ↦ c₁ * (1 - 4 * z)) U :=
      (differentiable_const c₁ |>.mul
        (differentiable_const 1 |>.sub
          (differentiable_const 4 |>.mul differentiable_id))).differentiableOn
    exact ((hf.sub (differentiableOn_const a₀)).sub hg).sub hlin
  have hE_O_res :
      E =O[𝓝[U] (1 / 4 : ℂ)] (fun z ↦ ‖1 - z / (1 / 4 : ℂ)‖ ^ (-(-(3 / 2 : ℝ)))) := by
    have hexp := catalanLogPower_expansion_isBigO (phi := Real.pi / 4) (R := 2) hphi0.le m
    refine hexp.congr (fun z ↦ ?_) (fun z ↦ ?_)
    · dsimp only [E, g, a₀, c₀, c₁]; ring
    · rw [show 1 - z / (1 / 4 : ℂ) = 1 - 4 * z by ring, neg_neg]
  have hE_coeff_O := Combinatorics.Analytic.isBigO_iteratedDeriv_div_factorial_of_deltaDomain
    hphi0 hphi_pi hR hrho hE_diff (-(3 / 2 : ℝ)) hE_O_res
  have hE_coeff_O' : (fun n : ℕ ↦ iteratedDeriv n E 0 / (n.factorial : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
    refine hE_coeff_O.congr_right fun n ↦ ?_
    rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num, one_div, inv_pow, inv_inv,
      show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by ring]
    ring
  have hg_coeff : ∀ n : ℕ,
      iteratedDeriv n g 0 / (n.factorial : ℂ) =
        c₀ * Ring.multichoose (-(1 / 2 : ℂ)) n * (4 : ℂ) ^ n := by
    intro n
    have hfps : HasFPowerSeriesOnBall g
        (.ofScalars ℂ fun k ↦ c₀ * Ring.multichoose (-(1 / 2 : ℂ)) k * (4 : ℂ) ^ k) 0
        (ENNReal.ofReal (1 / 4)) := by
      refine hasFPowerSeriesOnBall_of_hasSum_ball (by norm_num) fun y hy ↦ ?_
      have hy_eb : (4 : ℂ) * y ∈ Metric.eball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hy
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_mul,
          show ‖(4 : ℂ)‖ = 4 by norm_num]
        linarith
      have hs := (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose
        (-(1 / 2 : ℂ))).hasSum hy_eb
      simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
      have h1y : 1 / (1 - 4 * y) ^ (-(1 / 2 : ℂ)) = (1 - 4 * y) ^ (1 / 2 : ℂ) := by
        rw [one_div, Complex.cpow_neg, inv_inv]
      rw [h1y] at hs
      refine (hs.mul_left c₀).congr_fun fun k ↦ ?_
      rw [mul_pow]
      ring
    have hfac := hfps.factorial_smul 1 n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
  have hmc_O : (fun n : ℕ ↦ c₀ * Ring.multichoose (-(1 / 2 : ℂ)) n * (4 : ℂ) ^ n -
      ((m : ℂ) * ((Real.log 2 : ℂ) ^ (m - 1)) / (2 * (Real.sqrt Real.pi : ℂ))) *
        (n : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ n) =O[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
    obtain ⟨C, _, hC_bd⟩ := multichoose_neg_one_half_isBigO.exists_nonneg
    refine Asymptotics.IsBigO.of_bound (‖c₀‖ * C) ?_
    filter_upwards [hC_bd.bound, eventually_ge_atTop 1] with n hn _
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hcp : (n : ℂ) ^ (-(3 / 2 : ℂ)) = (((n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hn_nn (-(3 / 2 : ℝ))]
      push_cast; rfl
    have hcast_mh :
        ((Ring.multichoose (-(1 / 2 : ℝ)) n : ℝ) : ℂ) = Ring.multichoose (-(1 / 2 : ℂ)) n := by
      simpa using cast_multichoose_ofReal (-(1 / 2 : ℝ)) n
    have heq : c₀ * Ring.multichoose (-(1 / 2 : ℂ)) n * (4 : ℂ) ^ n -
        ((m : ℂ) * ((Real.log 2 : ℂ) ^ (m - 1)) / (2 * (Real.sqrt Real.pi : ℂ))) *
          (n : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ n =
        c₀ * (4 : ℂ) ^ n * (((Ring.multichoose (-(1 / 2 : ℝ)) n +
          (1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ)) : ℂ) := by
      rw [← hcast_mh, hcp]
      dsimp only [c₀]
      push_cast; ring
    rw [heq, norm_mul, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_real,
      Real.norm_eq_abs]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_nn _)] at hn
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hn_nn _))]
    calc ‖c₀‖ * (4 : ℝ) ^ n * |Ring.multichoose (-(1 / 2 : ℝ)) n +
          1 / (2 * Real.sqrt Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ))|
        ≤ ‖c₀‖ * (4 : ℝ) ^ n * (C * (n : ℝ) ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hn (mul_nonneg (norm_nonneg _) (by positivity))
      _ = ‖c₀‖ * C * ((4 : ℝ) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
  have hdecomp : ∀ n : ℕ, 2 ≤ n →
      iteratedDeriv n (catalanLogPower m) 0 / (n.factorial : ℂ) =
        c₀ * Ring.multichoose (-(1 / 2 : ℂ)) n * (4 : ℂ) ^ n +
          iteratedDeriv n E 0 / (n.factorial : ℂ) := by
    intro n hn
    have hf_eq : catalanLogPower m = (fun z ↦ (a₀ + c₁ * (1 - 4 * z)) + g z) + E := by
      ext z; dsimp only [Pi.add_apply, E]; ring
    have ha_cd : ContDiffAt ℂ n (fun z : ℂ ↦ a₀ + c₁ * (1 - 4 * z)) 0 :=
      (analyticAt_const.add (analyticAt_const.mul
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)))).contDiffAt
    have hg_an : AnalyticAt ℂ g 0 :=
      analyticAt_const.mul ((analyticAt_const.sub
        (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const
        (by norm_num : (1 - 4 * (0 : ℂ)) ∈ Complex.slitPlane))
    have hE_an : AnalyticAt ℂ E 0 := (hE_diff.analyticOnNhd hU_open) 0 hzero_mem
    have hlin_zero : iteratedDeriv n (fun z : ℂ ↦ a₀ + c₁ * (1 - 4 * z)) 0 = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hd1 : deriv (fun z : ℂ ↦ a₀ + c₁ * (1 - 4 * z)) = fun _ : ℂ ↦ -4 * c₁ := by
        ext z
        have hd :=
          ((hasDerivAt_id z).const_mul 4 |>.const_sub 1 |>.const_mul c₁ |>.const_add a₀).deriv
        change deriv (fun x ↦ a₀ + c₁ * (1 - 4 * id x)) z = -4 * c₁
        rw [hd]
        ring
      rw [show k + 2 = (k + 1) + 1 by ring, iteratedDeriv_succ', hd1, iteratedDeriv_const]
      simp
    have hlin_g : iteratedDeriv n (fun z ↦ a₀ + c₁ * (1 - 4 * z) + g z) 0 =
        iteratedDeriv n (fun z ↦ a₀ + c₁ * (1 - 4 * z)) 0 + iteratedDeriv n g 0 :=
      iteratedDeriv_add ha_cd hg_an.contDiffAt
    rw [hf_eq, iteratedDeriv_add (ha_cd.add hg_an.contDiffAt) hE_an.contDiffAt, hlin_g,
      hlin_zero, zero_add, add_div, hg_coeff n]
  exact (hmc_O.add hE_coeff_O').congr'
    ((eventually_ge_atTop 2).mono fun n hn ↦ by dsimp only; rw [hdecomp n hn]; ring)
    EventuallyEq.rfl

/-- Non-vacuity witness: for every `1 ≤ m`, the leading asymptotic constant of
`catalanLogPower_taylorCoeff_asymptotic` is nonzero. -/
theorem catalanLogPower_leadingCoeff_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (m : ℂ) * ((Real.log 2 : ℂ) ^ (m - 1)) / (2 * (Real.sqrt Real.pi : ℂ)) ≠ 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hlog_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact div_ne_zero (mul_ne_zero hm_ne (pow_ne_zero _ hlog_ne)) (mul_ne_zero two_ne_zero hpi_ne)

/-- Exact coefficient formula for `m = 1`: for every `1 ≤ n`,
`[z^n] log C(z) = binom(2n, n) / (2n)`. -/
theorem catalanLogPower_one_taylorCoeff {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (catalanLogPower 1) 0 / (n.factorial : ℂ) =
      ((2 * n).choose n : ℂ) / (2 * (n : ℂ)) := by
  let U := Combinatorics.Analytic.rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) 2
  have hphi0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hphi_pi : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hU_open : IsOpen U :=
    Combinatorics.Analytic.isOpen_rescaledDeltaDomain hphi0.le
      (hphi_pi.trans (half_lt_self Real.pi_pos))
  have hsub : Metric.ball (0 : ℂ) (1 / 4) ⊆ U :=
    ball_subset_rescaledDeltaDomain_quarter hphi_pi (by norm_num)
  have hderiv_id : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 4),
      2 * z * deriv (catalanLogPower 1) z = 1 / (1 - 4 * z) ^ (1 / 2 : ℂ) - 1 := by
    intro z hz
    have hzU : z ∈ U := hsub hz
    let w : ℂ := (1 - 4 * z) ^ (1 / 2 : ℂ)
    have hw_re : 0 < w.re := Combinatorics.Analytic.re_cpow_half_pos_of_mem_slitPlane
      (one_sub_four_mul_mem_slitPlane hphi0.le hzU)
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
    have h1w_slit : 1 + w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr
        (Or.inl (lt_trans zero_lt_one (re_one_add_cpow_half_gt_one hphi0.le hzU)))
    have h1w_ne : 1 + w ≠ 0 := one_add_cpow_half_ne_zero hphi0.le hzU
    have hw_deriv : HasDerivAt (fun t : ℂ ↦ (1 - 4 * t) ^ (1 / 2 : ℂ)) (-2 * w⁻¹) z := by
      have h1 : HasDerivAt (fun t : ℂ ↦ 1 - 4 * t) (-4 : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (4 : ℂ)).const_sub 1
      have h2 := h1.cpow_const (c := (1 / 2 : ℂ)) (one_sub_four_mul_mem_slitPlane hphi0.le hzU)
      have hexp : (1 / 2 : ℂ) * (1 - 4 * z) ^ ((1 / 2 : ℂ) - 1) * (-4 : ℂ) = -2 * w⁻¹ := by
        rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
        change (1 / 2 : ℂ) * w⁻¹ * (-4 : ℂ) = -2 * w⁻¹
        ring
      exact hexp ▸ h2
    have hlog_deriv : HasDerivAt
        (fun t : ℂ ↦ (Real.log 2 : ℂ) - Complex.log (1 + (1 - 4 * t) ^ (1 / 2 : ℂ)))
        (2 * w⁻¹ / (1 + w)) z := by
      have h1 := ((hasDerivAt_const z (1 : ℂ)).add hw_deriv).clog h1w_slit
      have h2 := (hasDerivAt_const z (Real.log 2 : ℂ)).sub h1
      have hval : (0 : ℂ) - (0 + -2 * w⁻¹) / (1 + (1 - 4 * z) ^ (1 / 2 : ℂ)) =
          2 * w⁻¹ / (1 + w) := by
        change (0 : ℂ) - (0 + -2 * w⁻¹) / (1 + w) = 2 * w⁻¹ / (1 + w)
        ring
      exact hval ▸ h2
    have hev : catalanLogPower 1 =ᶠ[𝓝 z]
        fun t : ℂ ↦ (Real.log 2 : ℂ) - Complex.log (1 + (1 - 4 * t) ^ (1 / 2 : ℂ)) := by
      filter_upwards [hU_open.mem_nhds hzU] with t ht
      rw [catalanLogPower_apply, pow_one, log_catalanGF_eq_log_two_sub hphi0.le ht]
    have hderiv_val : deriv (catalanLogPower 1) z = 2 * w⁻¹ / (1 + w) :=
      (hlog_deriv.congr_of_eventuallyEq hev).deriv
    have hsq : w ^ 2 = 1 - 4 * z := cpow_half_sq (1 - 4 * z)
    rw [hderiv_val]
    change 2 * z * (2 * w⁻¹ / (1 + w)) = 1 / w - 1
    field_simp [hw_ne, h1w_ne]
    linear_combination hsq
  have hlhs_eq : iteratedDeriv n (fun z ↦ 2 * z * deriv (catalanLogPower 1) z) 0 =
      2 * (n : ℂ) * iteratedDeriv n (catalanLogPower 1) 0 := by
    have hcd_lin : ContDiffAt ℂ n (fun z : ℂ ↦ 2 * z) 0 :=
      (analyticAt_const.mul analyticAt_id).contDiffAt
    have hlog_an : AnalyticAt ℂ (catalanLogPower 1) 0 :=
      (analyticOnNhd_catalanLogPower hphi0.le (hphi_pi.trans (half_lt_self Real.pi_pos)) 1) 0
        (hsub (Metric.mem_ball_self (by norm_num)))
    have hcd_der : ContDiffAt ℂ n (deriv (catalanLogPower 1)) 0 := hlog_an.deriv.contDiffAt
    have hmul : (fun z ↦ 2 * z * deriv (catalanLogPower 1) z) =
        (fun z ↦ 2 * z) * deriv (catalanLogPower 1) := by ext z; rfl
    rw [hmul, iteratedDeriv_mul hcd_lin hcd_der]
    have hi_zero : ∀ i ∈ Finset.range (n + 1), i ≠ 1 →
        (n.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ 2 * z) 0 *
          iteratedDeriv (n - i) (deriv (catalanLogPower 1)) 0 = 0 := by
      intro i _ hi1
      cases i with
      | zero => simp
      | succ j =>
        have hj0 : j ≠ 0 := by omega
        have hd1 : deriv (fun z : ℂ ↦ 2 * z) = fun _ : ℂ ↦ (2 : ℂ) := by
          ext t; exact ((hasDerivAt_id t).const_mul (2 : ℂ)).deriv.trans (mul_one _)
        rw [iteratedDeriv_succ', hd1, iteratedDeriv_const]
        simp [hj0]
    rw [Finset.sum_eq_single 1 hi_zero (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    have hd1_at0 : iteratedDeriv 1 (fun z : ℂ ↦ 2 * z) 0 = 2 := by
      rw [iteratedDeriv_succ', iteratedDeriv_zero]
      exact ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).deriv.trans (mul_one _)
    rw [Nat.choose_one_right, hd1_at0]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 1 - 1 = k by omega, ← iteratedDeriv_succ']
    ring
  have hrhs_eq :
      iteratedDeriv n (fun z ↦ 1 / (1 - 4 * z) ^ (1 / 2 : ℂ) - 1) 0 / (n.factorial : ℂ) =
        ((2 * n).choose n : ℂ) := by
    have hcast_coeff : ∀ k : ℕ, Ring.multichoose (1 / 2 : ℂ) k * (4 : ℂ) ^ k =
        ((2 * k).choose k : ℂ) := fun k ↦ by
      have hc : ((4 : ℝ) ^ k * Ring.multichoose (1 / 2 : ℝ) k : ℝ) =
          (((2 * k).choose k : ℕ) : ℝ) :=
        (Nat.cast_two_mul_choose_eq_four_pow_mul_multichoose k).symm
      have hcC : (((4 : ℝ) ^ k * Ring.multichoose (1 / 2 : ℝ) k : ℝ) : ℂ) =
          ((2 * k).choose k : ℂ) := by exact_mod_cast hc
      have hmC : ((Ring.multichoose (1 / 2 : ℝ) k : ℝ) : ℂ) = Ring.multichoose (1 / 2 : ℂ) k := by
        simpa using cast_multichoose_ofReal (1 / 2 : ℝ) k
      rw [Complex.ofReal_mul, Complex.ofReal_pow, hmC] at hcC
      simpa [mul_comm] using hcC
    have hfps : HasFPowerSeriesOnBall (fun z : ℂ ↦ 1 / (1 - 4 * z) ^ (1 / 2 : ℂ) - 1)
        (.ofScalars ℂ fun k ↦ if k = 0 then 0 else ((2 * k).choose k : ℂ)) 0
        (ENNReal.ofReal (1 / 4)) := by
      refine hasFPowerSeriesOnBall_of_hasSum_ball (by norm_num) fun y hy ↦ ?_
      have hy_eb : (4 : ℂ) * y ∈ Metric.eball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hy
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_mul,
          show ‖(4 : ℂ)‖ = 4 by norm_num]
        linarith
      have hs := (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose
        (1 / 2 : ℂ)).hasSum hy_eb
      simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
      have hs' : HasSum (fun k : ℕ ↦ Ring.multichoose (1 / 2 : ℂ) k * (4 * y) ^ k)
          ((1 / (1 - 4 * y) ^ (1 / 2 : ℂ) - 1) +
            ∑ i ∈ Finset.range 1, Ring.multichoose (1 / 2 : ℂ) i * (4 * y) ^ i) := by
        simpa [Finset.sum_range_one] using hs
      have hshift : HasSum (fun k : ℕ ↦
          Ring.multichoose (1 / 2 : ℂ) (k + 1) * (4 * y) ^ (k + 1))
          (1 / (1 - 4 * y) ^ (1 / 2 : ℂ) - 1) :=
        (hasSum_nat_add_iff 1).mpr hs'
      have h0 : HasSum (fun k : ℕ ↦ (if k = 0 then 0 else ((2 * k).choose k : ℂ)) * y ^ k)
          ((1 / (1 - 4 * y) ^ (1 / 2 : ℂ) - 1) +
            ∑ i ∈ Finset.range 1, (if i = 0 then 0 else ((2 * i).choose i : ℂ)) * y ^ i) := by
        rw [← hasSum_nat_add_iff 1]
        refine hshift.congr_fun fun k ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), mul_pow, ← mul_assoc,
          hcast_coeff (k + 1)]
      simpa [Finset.sum_range_one] using h0
    have hfac := hfps.factorial_smul 1 n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
    simp [hn0]
  have hev_eq : (fun z ↦ 2 * z * deriv (catalanLogPower 1) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 1 / (1 - 4 * z) ^ (1 / 2 : ℂ) - 1 := by
    filter_upwards
      [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))]
      with z hz
    exact hderiv_id z hz
  have hid_eq : iteratedDeriv n (fun z ↦ 2 * z * deriv (catalanLogPower 1) z) 0 =
      iteratedDeriv n (fun z ↦ 1 / (1 - 4 * z) ^ (1 / 2 : ℂ) - 1) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq n hev_eq
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hrhs_eq, ← hid_eq, hlhs_eq]
  field_simp [hn_ne, hnf_ne]

end Papers.arxiv_2405_08133
