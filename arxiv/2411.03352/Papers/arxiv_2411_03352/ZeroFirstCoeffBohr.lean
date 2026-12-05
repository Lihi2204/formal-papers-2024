/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, Rajib Mandal, "The Bohr's
   Phenomenon for the class of K-quasiconformal harmonic mappings", arXiv:2411.03352,
   https://arxiv.org/abs/2411.03352v1, DOI: https://doi.org/10.1007/s10473-026-0215-1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.Bohr.Area
public import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
public import PaperLib.Analysis.Complex.Bohr.SchwarzPick
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.Bloch
public import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
public import PaperLib.Analysis.HarmonicMapping.Colonna
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import PaperLib.Analysis.HarmonicMapping.PartykaSakan
public import PaperLib.Analysis.HarmonicMapping.Quasiconformal

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp Bohr-Type Inequalities with Vanishing First Coanalytic Coefficient

This module formalizes the sharp refined and classical Bohr-type inequalities for sense-preserving
$K$-quasiconformal and general sense-preserving harmonic mappings $f = h + \overline{g}$ on
`Metric.ball (0 : ℂ) 1` with $g'(0) = b_1 = 0$:

* **Refined $K$-quasiconformal Bohr-type inequality with $b_1 = 0$**: for `1 ≤ K`, the function
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly K` is strictly increasing on `[0, 1)` with
  unique root
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius K ∈ Set.Ioo (0 : ℝ) (1 / 3)`. For `h, g`
  holomorphic on
  `Metric.ball (0 : ℂ) 1`, `h + conj g` $K$-quasiconformal harmonic, `deriv g 0 = 0`,
  `MapsTo h (ball 0 1) (closedBall 0 1)`, and `‖z‖ ≤
  Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius K`,
  `Papers.arxiv_2411_03352.zero_first_coeff_refined_bohr_le_one` holds, and is sharp
  (`Papers.arxiv_2411_03352.exists_zero_first_coeff_refined_bohr_gt_one`).
* **Limiting sense-preserving case ($K \to \infty$)**:
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly`
  has unique root `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius ∈ Set.Ioo (0 : ℝ)
  (1 / 3)`
  satisfying `0.2548 < ρ₀ < 0.2550`
  (`Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius_mem_Ioo_approx`),
  with sharp inequality
  `Papers.arxiv_2411_03352.sense_preserving_zero_first_coeff_refined_bohr_le_one` and
  sharpness witness
  `Papers.arxiv_2411_03352.exists_sense_preserving_zero_first_coeff_refined_bohr_gt_one`.
* **Sharp version of Theorem F**: for `1 ≤ K`, `Papers.arxiv_2411_03352.sharpTheoremFEq K` has
  unique root
  `Papers.arxiv_2411_03352.sharpTheoremFRadius K ∈ Set.Ioc (0 : ℝ) (1 / 3)` (`1 / 3` at `K = 1`),
  giving
  `Papers.arxiv_2411_03352.sharp_theorem_F_le_supNorm` and sharpness
  `Papers.arxiv_2411_03352.exists_sharp_theorem_F_gt_supNorm`.

## Main declarations

* `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly_def`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly_apply`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly_zero`,
  `Papers.arxiv_2411_03352.strictMonoOn_zeroFirstCoeffRefinedPoly`,
  `Papers.arxiv_2411_03352.existsUnique_root_zeroFirstCoeffRefinedPoly`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius_mem_Ioo_third`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius_mem_Ioo`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly_zeroFirstCoeffRefinedRadius`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius_unique`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly_nonpos_of_le`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly_pos_of_gt`.
* `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic_def`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic_apply`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic_zero`,
  `Papers.arxiv_2411_03352.hasDerivAt_zeroFirstCoeffExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.differentiableOn_zeroFirstCoeffExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.deriv_zeroFirstCoeffExtremalCoanalytic_zero`,
  `Papers.arxiv_2411_03352.taylorCoeffZero_zeroFirstCoeffExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.isKQuasiconformalHarmonicOn_zeroFirstCoeffExtremal`,
  `Papers.arxiv_2411_03352.isSensePreservingOn_zeroFirstCoeffExtremal`,
  `Papers.arxiv_2411_03352.tsum_norm_taylorCoeffZero_zeroFirstCoeffExtremalCoanalytic`.
* `Papers.arxiv_2411_03352.zero_first_coeff_refined_bohr_le_one`,
  `Papers.arxiv_2411_03352.exists_zero_first_coeff_refined_bohr_gt_one`.
* `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly_def`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly_apply`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly_zero`,
  `Papers.arxiv_2411_03352.strictMonoOn_sensePreservingZeroFirstCoeffPoly`,
  `Papers.arxiv_2411_03352.existsUnique_root_sensePreservingZeroFirstCoeffPoly`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius_mem_Ioo_third`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius_mem_Ioo`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly_radius`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius_unique`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly_nonpos_of_le`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly_pos_of_gt`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius_mem_Ioo_approx`,
  `Papers.arxiv_2411_03352.sense_preserving_zero_first_coeff_refined_bohr_le_one`,
  `Papers.arxiv_2411_03352.exists_sense_preserving_zero_first_coeff_refined_bohr_gt_one`.
* `Papers.arxiv_2411_03352.sharpTheoremFEq`, `Papers.arxiv_2411_03352.sharpTheoremFEq_def`,
  `Papers.arxiv_2411_03352.sharpTheoremFEq_apply`,
  `Papers.arxiv_2411_03352.sharpTheoremFEq_zero`,
  `Papers.arxiv_2411_03352.strictMonoOn_sharpTheoremFEq`,
  `Papers.arxiv_2411_03352.existsUnique_root_sharpTheoremFEq`,
  `Papers.arxiv_2411_03352.sharpTheoremFRadius`,
  `Papers.arxiv_2411_03352.sharpTheoremFRadius_mem_Ioc_third`,
  `Papers.arxiv_2411_03352.sharpTheoremFRadius_mem_Ioo`,
  `Papers.arxiv_2411_03352.sharpTheoremFEq_sharpTheoremFRadius`,
  `Papers.arxiv_2411_03352.sharpTheoremFRadius_unique`,
  `Papers.arxiv_2411_03352.sharpTheoremFEq_nonpos_of_le`,
  `Papers.arxiv_2411_03352.sharpTheoremFEq_pos_of_gt`,
  `Papers.arxiv_2411_03352.sharpTheoremFRadius_one`,
  `Papers.arxiv_2411_03352.sharp_theorem_F_le_one`,
  `Papers.arxiv_2411_03352.sharp_theorem_F_le_supNorm`,
  `Papers.arxiv_2411_03352.exists_sharp_theorem_F_gt_supNorm`.

## Source correspondence

In `Biswas-Mandal.tex`:

* `\label{T6}` (Theorem 3.8, lines 513–574): `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius`,
  `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.zero_first_coeff_refined_bohr_le_one`,
  `Papers.arxiv_2411_03352.exists_zero_first_coeff_refined_bohr_gt_one`.
* Corollary 3.3 (unlabelled, lines 575–580):
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius`,
  `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius_mem_Ioo_approx`,
  `Papers.arxiv_2411_03352.sense_preserving_zero_first_coeff_refined_bohr_le_one`,
  `Papers.arxiv_2411_03352.exists_sense_preserving_zero_first_coeff_refined_bohr_gt_one`.
* Theorem 3.9 (unlabelled, lines 587–598): `Papers.arxiv_2411_03352.sharpTheoremFEq`,
  `Papers.arxiv_2411_03352.sharpTheoremFRadius`,
  `Papers.arxiv_2411_03352.sharp_theorem_F_le_one`,
  `Papers.arxiv_2411_03352.sharp_theorem_F_le_supNorm`,
  `Papers.arxiv_2411_03352.exists_sharp_theorem_F_gt_supNorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03352

open Complex Filter Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Shared logarithmic, Möbius, and root helpers -/

section SharedHelpers

private lemma one_sub_ofReal_mul_ne_zero {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (1 : ℂ) - (a : ℂ) * z ≠ 0 := by
  have ha_norm : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hprod : ‖(a : ℂ) * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (a : ℂ), norm_nonneg z]
  intro h0
  have h1 : ‖(1 : ℂ)‖ = ‖(a : ℂ) * z‖ := congrArg norm (sub_eq_zero.mp h0)
  rw [norm_one] at h1
  linarith

private lemma hasDerivAt_logAux (x : ℝ) (hx : x < 1) :
    HasDerivAt (fun t : ℝ ↦ t + (1 - t) * Real.log (1 - t)) (-Real.log (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
  have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  have hprod :
      HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
    h1sub.mul (h1sub.log h1x)
  refine ((hasDerivAt_id x).add hprod).congr_deriv ?_
  field_simp [h1x]
  ring

private lemma strictMonoOn_logAux :
    StrictMonoOn (fun ρ : ℝ ↦ ρ + (1 - ρ) * Real.log (1 - ρ)) (Ico 0 1) := by
  have hcont : ContinuousOn (fun ρ : ℝ ↦ ρ + (1 - ρ) * Real.log (1 - ρ)) (Ico 0 1) := by
    have h1 : ContinuousOn (fun ρ : ℝ ↦ 1 - ρ) (Ico 0 1) :=
      continuousOn_const.sub continuousOn_id
    exact continuousOn_id.add (h1.mul (h1.log fun ρ hρ ↦ sub_ne_zero.mpr hρ.2.ne'))
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun ρ : ℝ ↦ -Real.log (1 - ρ))
    (convex_Ico 0 1) hcont
    (fun ρ hρ ↦ (hasDerivAt_logAux ρ (by rw [interior_Ico] at hρ; exact hρ.2)).hasDerivWithinAt)
    (fun ρ hρ ↦ ?_)
  rw [interior_Ico] at hρ
  exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hρ.2) (by linarith [hρ.1]))

private lemma logAux_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 ≤ ρ + (1 - ρ) * Real.log (1 - ρ) := by
  have h0 : (0 : ℝ) + (1 - 0) * Real.log (1 - 0) = 0 := by simp
  rw [← h0]
  exact strictMonoOn_logAux.monotoneOn ⟨le_rfl, zero_lt_one⟩ ⟨hρ0, hρ1⟩ hρ0

private lemma div_one_sub_add_log_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 ≤ ρ / (1 - ρ) + Real.log (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hid : ρ / (1 - ρ) + Real.log (1 - ρ) = (ρ + (1 - ρ) * Real.log (1 - ρ)) / (1 - ρ) := by
    field_simp [h1ρ.ne']
  rw [hid]
  exact div_nonneg (logAux_nonneg hρ0 hρ1) h1ρ.le

private noncomputable def zeroFirstCoeffPolyWith (k ρ : ℝ) : ℝ :=
  2 * ρ ^ 4 + 3 * ρ ^ 3 + ρ ^ 2 + 3 * ρ - 1 +
    2 * k * (1 + ρ) ^ 2 * (ρ + (1 - ρ) * Real.log (1 - ρ))

private lemma strictMonoOn_zeroFirstCoeffPolyWith {k : ℝ} (hk : 0 ≤ k) :
    StrictMonoOn (zeroFirstCoeffPolyWith k) (Ico 0 1) := by
  intro x hx y hy hxy
  have hpoly :
      2 * x ^ 4 + 3 * x ^ 3 + x ^ 2 + 3 * x - 1 <
        2 * y ^ 4 + 3 * y ^ 3 + y ^ 2 + 3 * y - 1 := by
    have h4 : x ^ 4 < y ^ 4 := pow_lt_pow_left₀ hxy hx.1 (by norm_num)
    have h3 : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx.1 (by norm_num)
    have h2 : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx.1 two_ne_zero
    linarith
  have hprod_le :
      (1 + x) ^ 2 * (x + (1 - x) * Real.log (1 - x)) ≤
        (1 + y) ^ 2 * (y + (1 - y) * Real.log (1 - y)) :=
    mul_le_mul (by nlinarith [hx.1, hy.1]) (strictMonoOn_logAux hx hy hxy).le
      (logAux_nonneg hx.1 hx.2) (by positivity)
  have h2k_le := mul_le_mul_of_nonneg_left hprod_le (by linarith : 0 ≤ 2 * k)
  simp only [zeroFirstCoeffPolyWith]
  linarith

private lemma zeroFirstCoeffPolyWith_third_pos {k : ℝ} (hk : 0 ≤ k) :
    0 < zeroFirstCoeffPolyWith k (1 / 3) := by
  have hlog_nn := logAux_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have htail_nn :
      0 ≤ 2 * k * (1 + (1 / 3 : ℝ)) ^ 2 * ((1 / 3 : ℝ) + (1 - 1 / 3) * Real.log (1 - 1 / 3)) := by
    positivity
  dsimp only [zeroFirstCoeffPolyWith]
  norm_num at *
  linarith

private lemma existsUnique_root_zeroFirstCoeffPolyWith {k : ℝ} (hk : 0 ≤ k) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo (0 : ℝ) 1 ∧ zeroFirstCoeffPolyWith k ρ₀ = 0 := by
  have hstrict := strictMonoOn_zeroFirstCoeffPolyWith hk
  have h0 : zeroFirstCoeffPolyWith k 0 = -1 := by simp [zeroFirstCoeffPolyWith]
  have hthird_pos := zeroFirstCoeffPolyWith_third_pos hk
  have hcont : ContinuousOn (zeroFirstCoeffPolyWith k) (Icc 0 (1 / 3)) := by
    have hsub : ContinuousOn (fun ρ : ℝ ↦ 1 - ρ) (Icc 0 (1 / 3)) :=
      continuousOn_const.sub continuousOn_id
    have h1 : ContinuousOn (fun ρ : ℝ ↦ ρ + (1 - ρ) * Real.log (1 - ρ)) (Icc 0 (1 / 3)) :=
      continuousOn_id.add (hsub.mul (hsub.log fun ρ hρ ↦ sub_ne_zero.mpr (by linarith [hρ.2])))
    have h2 : ContinuousOn (fun ρ : ℝ ↦ 2 * k * (1 + ρ) ^ 2) (Icc 0 (1 / 3)) := by fun_prop
    have hpoly : ContinuousOn (fun ρ : ℝ ↦ 2 * ρ ^ 4 + 3 * ρ ^ 3 + ρ ^ 2 + 3 * ρ - 1)
        (Icc 0 (1 / 3)) := by fun_prop
    exact hpoly.add (h2.mul h1)
  have hmem : (0 : ℝ) ∈ Icc (zeroFirstCoeffPolyWith k 0) (zeroFirstCoeffPolyWith k (1 / 3)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨ρ₀, hρ₀_Icc, hρ₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) hcont hmem
  have hρ₀_pos : 0 < ρ₀ := hρ₀_Icc.1.lt_of_ne' (fun h ↦ by linarith [h ▸ hρ₀_eq])
  have hρ₀_lt : ρ₀ < 1 := lt_of_le_of_lt hρ₀_Icc.2 (by norm_num)
  refine ⟨ρ₀, ⟨⟨hρ₀_pos, hρ₀_lt⟩, hρ₀_eq⟩, fun ρ ⟨hρ_Ioo, hρ_eq⟩ ↦ ?_⟩
  exact hstrict.injOn ⟨hρ_Ioo.1.le, hρ_Ioo.2⟩ ⟨hρ₀_pos.le, hρ₀_lt⟩ (hρ_eq.trans hρ₀_eq.symm)

private lemma root_lt_third_of_zeroFirstCoeffPolyWith {k ρ₀ : ℝ} (hk : 0 ≤ k)
    (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1) (heq : zeroFirstCoeffPolyWith k ρ₀ = 0) :
    ρ₀ < 1 / 3 := by
  have hthird_pos := zeroFirstCoeffPolyWith_third_pos hk
  by_contra hge
  have hmono := (strictMonoOn_zeroFirstCoeffPolyWith hk).monotoneOn
    ⟨by norm_num, by norm_num⟩ ⟨hρ₀.1.le, hρ₀.2⟩ (le_of_not_gt hge)
  linarith

private lemma continuousAt_extremalLogTerm (k ρ : ℝ) (hρ1 : ρ < 1) :
    ContinuousAt
      (fun a : ℝ ↦ k * (1 + a) * (a * ρ / (1 - a * ρ) + Real.log (1 - a * ρ)) / a ^ 2) 1 := by
  have h1ρ : 1 - 1 * ρ ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hlog : ContinuousAt (fun a : ℝ ↦ Real.log (1 - a * ρ)) 1 :=
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).log h1ρ
  exact ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
    (((continuousAt_id.mul continuousAt_const).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) h1ρ).add hlog)).div
    (continuousAt_id.pow 2) (by norm_num)

end SharedHelpers

/-! ### 1. Characteristic function and radius for Theorem 3.8 -/

section ZeroFirstCoeffRadius

/-- Characteristic function for the sharp refined Bohr-type radius of sense-preserving
`K`-quasiconformal harmonic mappings with `g'(0) = 0`:
$$Q_K(\rho) = 2\rho^4 + 3\rho^3 + \rho^2 + 3\rho - 1
  + 2\frac{K - 1}{K + 1}(1 + \rho)^2\bigl(\rho + (1 - \rho)\log(1 - \rho)\bigr).$$ -/
noncomputable def zeroFirstCoeffRefinedPoly (K ρ : ℝ) : ℝ :=
  2 * ρ ^ 4 + 3 * ρ ^ 3 + ρ ^ 2 + 3 * ρ - 1 +
    2 * beltramiEccentricity K * (1 + ρ) ^ 2 * (ρ + (1 - ρ) * Real.log (1 - ρ))

/-- Function-level unfolding of `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly`. -/
theorem zeroFirstCoeffRefinedPoly_def (K : ℝ) :
    zeroFirstCoeffRefinedPoly K = fun ρ : ℝ ↦
      2 * ρ ^ 4 + 3 * ρ ^ 3 + ρ ^ 2 + 3 * ρ - 1 +
        2 * beltramiEccentricity K * (1 + ρ) ^ 2 * (ρ + (1 - ρ) * Real.log (1 - ρ)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly`. -/
@[simp, grind =]
theorem zeroFirstCoeffRefinedPoly_apply (K ρ : ℝ) :
    zeroFirstCoeffRefinedPoly K ρ =
      2 * ρ ^ 4 + 3 * ρ ^ 3 + ρ ^ 2 + 3 * ρ - 1 +
        2 * beltramiEccentricity K * (1 + ρ) ^ 2 * (ρ + (1 - ρ) * Real.log (1 - ρ)) := rfl

/-- At `ρ = 0`, `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly K 0 = -1`. -/
theorem zeroFirstCoeffRefinedPoly_zero (K : ℝ) : zeroFirstCoeffRefinedPoly K 0 = -1 := by simp

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly K` is strictly increasing on
`[0, 1)`. -/
theorem strictMonoOn_zeroFirstCoeffRefinedPoly {K : ℝ} (hK : 1 ≤ K) :
    StrictMonoOn (zeroFirstCoeffRefinedPoly K) (Ico 0 1) :=
  strictMonoOn_zeroFirstCoeffPolyWith (isBeltramiCoeff_beltramiEccentricity hK).nonneg

/-- For every `1 ≤ K`, `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly K` has a unique root in
`(0, 1)`. -/
theorem existsUnique_root_zeroFirstCoeffRefinedPoly {K : ℝ} (hK : 1 ≤ K) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo (0 : ℝ) 1 ∧ zeroFirstCoeffRefinedPoly K ρ₀ = 0 :=
  existsUnique_root_zeroFirstCoeffPolyWith (isBeltramiCoeff_beltramiEccentricity hK).nonneg

/-- The sharp refined Bohr-type radius `ρ₀ ∈ (0, 1 / 3)` for sense-preserving `K`-quasiconformal
harmonic mappings with `g'(0) = 0`, defined as the unique root of
`Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly K ρ = 0` in `(0, 1)` (and `0` when `K < 1`). -/
noncomputable def zeroFirstCoeffRefinedRadius (K : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ K then (existsUnique_root_zeroFirstCoeffRefinedPoly h).exists.choose else 0

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius K ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem zeroFirstCoeffRefinedRadius_mem_Ioo {K : ℝ} (hK : 1 ≤ K) :
    zeroFirstCoeffRefinedRadius K ∈ Ioo (0 : ℝ) 1 := by
  classical
  rw [zeroFirstCoeffRefinedRadius, dite_eq_left hK]
  exact ((existsUnique_root_zeroFirstCoeffRefinedPoly hK).exists.choose_spec).1

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius K` is a root of
`Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly K`. -/
theorem zeroFirstCoeffRefinedPoly_zeroFirstCoeffRefinedRadius {K : ℝ} (hK : 1 ≤ K) :
    zeroFirstCoeffRefinedPoly K (zeroFirstCoeffRefinedRadius K) = 0 := by
  classical
  rw [zeroFirstCoeffRefinedRadius, dite_eq_left hK]
  exact ((existsUnique_root_zeroFirstCoeffRefinedPoly hK).exists.choose_spec).2

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius K ∈ Set.Ioo (0 : ℝ) (1 /
3)`. -/
theorem zeroFirstCoeffRefinedRadius_mem_Ioo_third {K : ℝ} (hK : 1 ≤ K) :
    zeroFirstCoeffRefinedRadius K ∈ Ioo (0 : ℝ) (1 / 3) :=
  ⟨(zeroFirstCoeffRefinedRadius_mem_Ioo hK).1,
    root_lt_third_of_zeroFirstCoeffPolyWith (isBeltramiCoeff_beltramiEccentricity hK).nonneg
      (zeroFirstCoeffRefinedRadius_mem_Ioo hK)
      (zeroFirstCoeffRefinedPoly_zeroFirstCoeffRefinedRadius hK)⟩

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius K`. -/
theorem zeroFirstCoeffRefinedRadius_unique {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (heq : zeroFirstCoeffRefinedPoly K ρ = 0) :
    ρ = zeroFirstCoeffRefinedRadius K :=
  (existsUnique_root_zeroFirstCoeffRefinedPoly hK).unique ⟨hρ, heq⟩
    ⟨zeroFirstCoeffRefinedRadius_mem_Ioo hK,
      zeroFirstCoeffRefinedPoly_zeroFirstCoeffRefinedRadius hK⟩

/-- For `1 ≤ K` and `0 ≤ ρ ≤ zeroFirstCoeffRefinedRadius K`,
`Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly K ρ ≤ 0`. -/
theorem zeroFirstCoeffRefinedPoly_nonpos_of_le {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ zeroFirstCoeffRefinedRadius K) :
    zeroFirstCoeffRefinedPoly K ρ ≤ 0 := by
  have hrad := zeroFirstCoeffRefinedRadius_mem_Ioo hK
  rw [← zeroFirstCoeffRefinedPoly_zeroFirstCoeffRefinedRadius hK]
  exact (strictMonoOn_zeroFirstCoeffRefinedPoly hK).monotoneOn
    ⟨hρ0, hρ.trans_lt hrad.2⟩ ⟨hrad.1.le, hrad.2⟩ hρ

/-- For `1 ≤ K` and `zeroFirstCoeffRefinedRadius K < ρ < 1`,
`0 < Papers.arxiv_2411_03352.zeroFirstCoeffRefinedPoly K ρ`. -/
theorem zeroFirstCoeffRefinedPoly_pos_of_gt {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ_gt : zeroFirstCoeffRefinedRadius K < ρ) (hρ1 : ρ < 1) :
    0 < zeroFirstCoeffRefinedPoly K ρ := by
  have hrad := zeroFirstCoeffRefinedRadius_mem_Ioo hK
  rw [← zeroFirstCoeffRefinedPoly_zeroFirstCoeffRefinedRadius hK]
  exact strictMonoOn_zeroFirstCoeffRefinedPoly hK ⟨hrad.1.le, hrad.2⟩
    ⟨(hrad.1.trans hρ_gt).le, hρ1⟩ hρ_gt

end ZeroFirstCoeffRadius

/-! ### 2. Extremal coanalytic antiderivative with vanishing first derivative -/

section ZeroFirstCoeffExtremal

/-- Extremal coanalytic antiderivative paired with `Complex.blaschkeInvol a` for the $b_1 = 0$
Bohr-type theorems:
$$g_{k,a}(z) = -\frac{k(1 - a^2)}{a^2}\left(\frac{a z}{1 - a z} + \log(1 - a z)\right).$$ -/
noncomputable def zeroFirstCoeffExtremalCoanalytic (k a : ℝ) (z : ℂ) : ℂ :=
  -((k : ℂ) * (1 - (a : ℂ) ^ 2) / (a : ℂ) ^ 2) *
    ((a : ℂ) * z / (1 - (a : ℂ) * z) + Complex.log (1 - (a : ℂ) * z))

/-- Function-level unfolding of `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic`. -/
theorem zeroFirstCoeffExtremalCoanalytic_def (k a : ℝ) :
    zeroFirstCoeffExtremalCoanalytic k a = fun z : ℂ ↦
      -((k : ℂ) * (1 - (a : ℂ) ^ 2) / (a : ℂ) ^ 2) *
        ((a : ℂ) * z / (1 - (a : ℂ) * z) + Complex.log (1 - (a : ℂ) * z)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic`. -/
@[simp, grind =]
theorem zeroFirstCoeffExtremalCoanalytic_apply (k a : ℝ) (z : ℂ) :
    zeroFirstCoeffExtremalCoanalytic k a z =
      -((k : ℂ) * (1 - (a : ℂ) ^ 2) / (a : ℂ) ^ 2) *
        ((a : ℂ) * z / (1 - (a : ℂ) * z) + Complex.log (1 - (a : ℂ) * z)) := rfl

/-- Normalization at the origin: `zeroFirstCoeffExtremalCoanalytic k a 0 = 0`. -/
theorem zeroFirstCoeffExtremalCoanalytic_zero (k a : ℝ) :
    zeroFirstCoeffExtremalCoanalytic k a 0 = 0 := by simp

private lemma one_sub_mul_mem_slitPlane {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 : ℂ) - (a : ℂ) * z ∈ slitPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha_le : ‖(a : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha.le
  have hnorm : ‖(a : ℂ) * z‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg (a : ℂ), norm_nonneg z]
  exact Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm ((a : ℂ) * z)])

/-- Exact complex derivative of `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic k a` on
`Metric.ball (0 : ℂ) 1` for `a ≠ 0` and `|a| < 1`:
`g_{k,a}'(z) = k * z * deriv (blaschkeInvol a) z`. -/
theorem hasDerivAt_zeroFirstCoeffExtremalCoanalytic (k : ℝ) {a : ℝ} (ha0 : a ≠ 0) (ha : |a| < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (zeroFirstCoeffExtremalCoanalytic k a)
      ((k : ℂ) * z * deriv (blaschkeInvol a) z) z := by
  have hslit : (1 : ℂ) - (a : ℂ) * z ∈ slitPlane := one_sub_mul_mem_slitPlane ha hz
  have h1az : (1 : ℂ) - (a : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  have hlin : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - (a : ℂ) * w) (-(a : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).const_sub 1
  have hquot :
      HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w / (1 - (a : ℂ) * w))
        ((a : ℂ) / (1 - (a : ℂ) * z) ^ 2) z := by
    have hnum : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w) (a : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (a : ℂ)
    refine (hnum.div hlin h1az).congr_deriv ?_
    field_simp [h1az]; ring
  have hlog :
      HasDerivAt (fun w : ℂ ↦ Complex.log (1 - (a : ℂ) * w)) (-(a : ℂ) / (1 - (a : ℂ) * z)) z :=
    (hlin.clog hslit).congr_deriv (by ring)
  have hsum :
      HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w / (1 - (a : ℂ) * w) + Complex.log (1 - (a : ℂ) * w))
        ((a : ℂ) ^ 2 * z / (1 - (a : ℂ) * z) ^ 2) z := by
    refine (hquot.add hlog).congr_deriv ?_
    field_simp [h1az]; ring
  rw [zeroFirstCoeffExtremalCoanalytic_def]
  refine (hsum.const_mul (-((k : ℂ) * (1 - (a : ℂ) ^ 2) / (a : ℂ) ^ 2))).congr_deriv ?_
  rw [(hasDerivAt_blaschkeInvol a h1az).deriv]
  field_simp [ha_c, h1az]

/-- For every `k : ℝ` and `|a| < 1`, `Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic k
a` is holomorphic
on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_zeroFirstCoeffExtremalCoanalytic (k : ℝ) {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (zeroFirstCoeffExtremalCoanalytic k a) (ball (0 : ℂ) 1) := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : zeroFirstCoeffExtremalCoanalytic k 0 = 0 := by
      ext w; simp [zeroFirstCoeffExtremalCoanalytic_apply]
    rw [h0]; exact differentiableOn_const (0 : ℂ)
  · exact fun z hz ↦
      (hasDerivAt_zeroFirstCoeffExtremalCoanalytic k ha0 ha hz).differentiableAt
        |>.differentiableWithinAt

/-- Vanishing first derivative at the origin:
`deriv (zeroFirstCoeffExtremalCoanalytic k a) 0 = 0`. -/
theorem deriv_zeroFirstCoeffExtremalCoanalytic_zero (k : ℝ) {a : ℝ} (ha : |a| < 1) :
    deriv (zeroFirstCoeffExtremalCoanalytic k a) 0 = 0 := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : zeroFirstCoeffExtremalCoanalytic k 0 = 0 := by
      ext w; simp [zeroFirstCoeffExtremalCoanalytic_apply]
    rw [h0]; simp
  · rw [(hasDerivAt_zeroFirstCoeffExtremalCoanalytic k ha0 ha (mem_ball_self one_pos)).deriv]
    simp

/-- Exact higher-order (`n + 2`) Taylor coefficients of
`Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic k a` for `a ≠ 0` and `|a| < 1`. -/
theorem taylorCoeffZero_zeroFirstCoeffExtremalCoanalytic (k : ℝ) {a : ℝ} (ha0 : a ≠ 0)
    (ha : |a| < 1) (n : ℕ) :
    taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2) =
      -((k : ℂ) * (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) *
        (1 - (a : ℂ) ^ 2) * (a : ℂ) ^ n) := by
  have hball : EqOn (deriv (zeroFirstCoeffExtremalCoanalytic k a))
      (fun z ↦ (k : ℂ) * (z * deriv (blaschkeInvol a) z)) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [(hasDerivAt_zeroFirstCoeffExtremalCoanalytic k ha0 ha hz).deriv]; ring
  have hderiv_diff : DifferentiableOn ℂ (deriv (blaschkeInvol a)) (ball (0 : ℂ) 1) :=
    (differentiableOn_blaschkeInvol ha).deriv isOpen_ball
  have h1 :
      ((n + 2 : ℕ) : ℂ) * taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2) =
        taylorCoeffZero (deriv (zeroFirstCoeffExtremalCoanalytic k a)) (n + 1) :=
    (taylorCoeffZero_deriv (zeroFirstCoeffExtremalCoanalytic k a) (n + 1)).symm
  rw [taylorCoeffZero_congr_on_ball hball (n + 1), taylorCoeffZero_const_mul,
    taylorCoeffZero_id_mul_succ hderiv_diff n, taylorCoeffZero_deriv,
    taylorCoeffZero_blaschkeInvol a (Nat.succ_pos n), Nat.succ_sub_one] at h1
  have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  calc
    taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2)
        = (((n + 2 : ℕ) : ℂ) *
            taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2)) /
            ((n + 2 : ℕ) : ℂ) := by field_simp [hn2]
    _ = ((k : ℂ) * (((n + 1 : ℕ) : ℂ) * -((a : ℂ) ^ n * (1 - (a : ℂ) ^ 2)))) /
          ((n + 2 : ℕ) : ℂ) := by rw [h1]
    _ = -((k : ℂ) * (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) *
          (1 - (a : ℂ) ^ 2) * (a : ℂ) ^ n) := by field_simp [hn2]

/-- For `1 ≤ K`, `a ≠ 0`, and `|a| < 1`, the pair
`(blaschkeInvol a, zeroFirstCoeffExtremalCoanalytic (beltramiEccentricity K) a)` defines a
sense-preserving `K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1`. -/
theorem isKQuasiconformalHarmonicOn_zeroFirstCoeffExtremal {K a : ℝ} (hK : 1 ≤ K)
    (ha0 : a ≠ 0) (ha : |a| < 1) :
    IsKQuasiconformalHarmonicOn K
      (fun z ↦ blaschkeInvol a z +
        conj (zeroFirstCoeffExtremalCoanalytic (beltramiEccentricity K) a z))
      (ball (0 : ℂ) 1) := by
  have hh_an : AnalyticOnNhd ℂ (blaschkeInvol a) (ball (0 : ℂ) 1) :=
    (differentiableOn_blaschkeInvol ha).analyticOnNhd isOpen_ball
  have hg_an :
      AnalyticOnNhd ℂ (zeroFirstCoeffExtremalCoanalytic (beltramiEccentricity K) a)
        (ball (0 : ℂ) 1) :=
    (differentiableOn_zeroFirstCoeffExtremalCoanalytic (beltramiEccentricity K) ha).analyticOnNhd
      isOpen_ball
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have ha2_ne : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 - a ^ 2 := by nlinarith [abs_lt.mp ha]
    rw [show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hh_an hg_an hK
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hden := one_sub_ofReal_mul_ne_zero ha hz
    rw [(hasDerivAt_blaschkeInvol a hden).deriv]
    exact neg_ne_zero.mpr (div_ne_zero ha2_ne (pow_ne_zero 2 hden))
  · rw [(hasDerivAt_zeroFirstCoeffExtremalCoanalytic (beltramiEccentricity K) ha0 ha hz).deriv,
      norm_mul, norm_mul, Complex.norm_of_nonneg hk_nn]
    have hmul := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hk_nn
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- For `a ≠ 0` and `|a| < 1`, the limiting pair
`(blaschkeInvol a, zeroFirstCoeffExtremalCoanalytic 1 a)` is a sense-preserving harmonic mapping on
`Metric.ball (0 : ℂ) 1`. -/
theorem isSensePreservingOn_zeroFirstCoeffExtremal {a : ℝ} (ha0 : a ≠ 0) (ha : |a| < 1) :
    IsSensePreservingOn
      (fun z ↦ blaschkeInvol a z + conj (zeroFirstCoeffExtremalCoanalytic 1 a z))
      (ball (0 : ℂ) 1) := by
  have hh_an : AnalyticOnNhd ℂ (blaschkeInvol a) (ball (0 : ℂ) 1) :=
    (differentiableOn_blaschkeInvol ha).analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ (zeroFirstCoeffExtremalCoanalytic 1 a) (ball (0 : ℂ) 1) :=
    (differentiableOn_zeroFirstCoeffExtremalCoanalytic 1 ha).analyticOnNhd isOpen_ball
  rw [isSensePreservingOn_add_conj_iff (fun z hz ↦ (hh_an z hz).differentiableAt)
    (fun z hz ↦ (hg_an z hz).differentiableAt)]
  intro z hz
  have hden := one_sub_ofReal_mul_ne_zero ha hz
  have ha2_ne : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 - a ^ 2 := by nlinarith [abs_lt.mp ha]
    rw [show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hdh_pos : 0 < ‖deriv (blaschkeInvol a) z‖ := by
    rw [(hasDerivAt_blaschkeInvol a hden).deriv]
    exact norm_pos_iff.mpr (neg_ne_zero.mpr (div_ne_zero ha2_ne (pow_ne_zero 2 hden)))
  rw [(hasDerivAt_zeroFirstCoeffExtremalCoanalytic 1 ha0 ha hz).deriv,
    Complex.ofReal_one, one_mul, norm_mul]
  simpa only [one_mul] using mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hz) hdh_pos

/-- Exact closed-form evaluation of the coanalytic majorant series of
`Papers.arxiv_2411_03352.zeroFirstCoeffExtremalCoanalytic k a` for `0 ≤ k`, `0 < a < 1`, and `0 ≤
ρ < 1`:
$$\sum_{n=0}^{\infty} \|b_{n+2}\|\,\rho^{n+2}
  = \frac{k (1 - a^2)}{a^2}\left(\frac{a\rho}{1 - a\rho} + \log(1 - a\rho)\right).$$ -/
theorem tsum_norm_taylorCoeffZero_zeroFirstCoeffExtremalCoanalytic {k a ρ : ℝ}
    (hk : 0 ≤ k) (ha0 : 0 < a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2)‖ * ρ ^ (n + 2) =
      k * (1 - a ^ 2) * (a * ρ / (1 - a * ρ) + Real.log (1 - a * ρ)) / a ^ 2 := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have h1a2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hz_mem : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0]; exact hρ1
  have hsum := hasSum_taylorCoeffZero_mul_pow
    (differentiableOn_zeroFirstCoeffExtremalCoanalytic k ha_abs) hz_mem
  have h0 : taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) 0 = 0 := by simp
  have h1 : taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) 1 = 0 := by
    rw [taylorCoeffZero_one]; exact deriv_zeroFirstCoeffExtremalCoanalytic_zero k ha_abs
  have hshift :
      HasSum
        (fun n : ℕ ↦
          taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2) * (ρ : ℂ) ^ (n + 2))
        (zeroFirstCoeffExtremalCoanalytic k a (ρ : ℂ)) := by
    have hs := (hasSum_nat_add_iff' 2).mpr hsum
    simpa [Finset.sum_range_succ, h0, h1] using hs
  have hre :
      HasSum
        (fun n : ℕ ↦
          -((taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2) *
            (ρ : ℂ) ^ (n + 2)).re))
        (-(zeroFirstCoeffExtremalCoanalytic k a (ρ : ℂ)).re) :=
    (Complex.reCLM.hasSum hshift).neg
  have hcoeff_eq : ∀ n : ℕ,
      ‖taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2)‖ * ρ ^ (n + 2) =
        -((taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2) *
          (ρ : ℂ) ^ (n + 2)).re) := fun n ↦ by
    have htc := taylorCoeffZero_zeroFirstCoeffExtremalCoanalytic k ha0.ne' ha_abs n
    set c : ℝ := k * ((n + 1 : ℝ) / (n + 2 : ℝ)) * (1 - a ^ 2) * a ^ n
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have htc_cast : taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2) = -(c : ℂ) := by
      rw [htc]; dsimp only [c]; push_cast; ring
    rw [htc_cast, norm_neg, Complex.norm_of_nonneg hc_nn]
    have hprod_cast : -(c : ℂ) * (ρ : ℂ) ^ (n + 2) = -(((c * ρ ^ (n + 2) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hprod_cast, Complex.neg_re, Complex.ofReal_re, neg_neg]
  have h1aρ_pos : 0 < 1 - a * ρ := by nlinarith
  have hlog_c : Complex.log ((1 : ℂ) - (a : ℂ) * (ρ : ℂ)) = (Real.log (1 - a * ρ) : ℂ) := by
    rw [show (1 : ℂ) - (a : ℂ) * (ρ : ℂ) = ((1 - a * ρ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log h1aρ_pos.le]
  have heval :
      -(zeroFirstCoeffExtremalCoanalytic k a (ρ : ℂ)).re =
        k * (1 - a ^ 2) * (a * ρ / (1 - a * ρ) + Real.log (1 - a * ρ)) / a ^ 2 := by
    rw [zeroFirstCoeffExtremalCoanalytic_apply, hlog_c]
    have hcast :
        -((k : ℂ) * (1 - (a : ℂ) ^ 2) / (a : ℂ) ^ 2) *
            ((a : ℂ) * (ρ : ℂ) / (1 - (a : ℂ) * (ρ : ℂ)) + (Real.log (1 - a * ρ) : ℂ)) =
          -((k * (1 - a ^ 2) * (a * ρ / (1 - a * ρ) + Real.log (1 - a * ρ)) / a ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.neg_re, Complex.ofReal_re, neg_neg]
  rw [← heval]
  exact (hre.congr_fun hcoeff_eq).tsum_eq

end ZeroFirstCoeffExtremal

/-! ### 3. Theorem 3.8 and Corollary 3.3 -/

section ZeroFirstCoeffBohrMain

private lemma zero_first_coeff_refined_bohr_le_one_of_k {k : ℝ} (hk0 : 0 ≤ k)
    {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ k * ‖w * deriv h w‖)
    (hbd : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hρ_third : ‖z‖ ≤ 1 / 3) (hpoly : zeroFirstCoeffPolyWith k ‖z‖ ≤ 0) :
    ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖h 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ‖z‖ ^ (n + 2)) ≤ 1 := by
  set ρ : ℝ := ‖z‖
  set a : ℝ := ‖h 0‖
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  have hρ1 : ρ < 1 := by linarith
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have ha1 : a ≤ 1 := mem_closedBall_zero_iff.mp (hbd (mem_ball_self one_pos))
  have h1aρ_pos : 0 < 1 + a * ρ := by positivity
  have hpick : ‖h z‖ ≤ (a + ρ) / (1 + a * ρ) := by
    simpa only [add_comm ‖z‖ ‖h 0‖] using
      PaperLib.Complex.norm_le_add_div_one_add_mul hh hbd hz
  have hpick_le_one : (a + ρ) / (1 + a * ρ) ≤ 1 := by rw [div_le_one h1aρ_pos]; nlinarith
  have hderiv_hz := norm_deriv_le_one_sub_norm_sq_div_one_sub_norm_sq hh hbd hz
  have hα_half : ρ / (1 - ρ ^ 2) ≤ 1 / 2 := by rw [div_le_iff₀ h1ρ2_pos]; nlinarith
  have hquad_mono :
      ‖h z‖ + (ρ / (1 - ρ ^ 2)) * (1 - ‖h z‖ ^ 2) ≤
        (a + ρ) / (1 + a * ρ) + (ρ / (1 - ρ ^ 2)) * (1 - ((a + ρ) / (1 + a * ρ)) ^ 2) := by
    set x : ℝ := ‖h z‖
    set y : ℝ := (a + ρ) / (1 + a * ρ)
    set α : ℝ := ρ / (1 - ρ ^ 2)
    have hdiff :
        (y + α * (1 - y ^ 2)) - (x + α * (1 - x ^ 2)) = (y - x) * (1 - α * (x + y)) := by ring
    have hfac : 0 ≤ 1 - α * (x + y) := by
      have hmul : α * (x + y) ≤ (1 / 2 : ℝ) * 2 :=
        mul_le_mul hα_half (by linarith) (add_nonneg (norm_nonneg _) (hpick.trans' (norm_nonneg _)))
          (by norm_num)
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr hpick) hfac]
  have hderiv_mul : ‖h z‖ + ‖deriv h z‖ * ρ ≤
      (a + ρ) / (1 + a * ρ) + ρ * (1 - a ^ 2) / (1 + a * ρ) ^ 2 := by
    have h1 : ‖deriv h z‖ * ρ ≤ (ρ / (1 - ρ ^ 2)) * (1 - ‖h z‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hderiv_hz hρ0
      linarith [show (1 - ‖h z‖ ^ 2) / (1 - ρ ^ 2) * ρ =
        (ρ / (1 - ρ ^ 2)) * (1 - ‖h z‖ ^ 2) by ring]
    have h2 : (ρ / (1 - ρ ^ 2)) * (1 - ((a + ρ) / (1 + a * ρ)) ^ 2) =
        ρ * (1 - a ^ 2) / (1 + a * ρ) ^ 2 := by
      rw [div_pow, one_sub_div (sq_pos_of_pos h1aρ_pos).ne',
        show (1 + a * ρ) ^ 2 - (a + ρ) ^ 2 = (1 - a ^ 2) * (1 - ρ ^ 2) by ring]
      field_simp [h1ρ2_pos.ne', h1aρ_pos.ne']
    linarith
  have htail2 := refined_bohr_tail_two_le hh hbd hρ0 hρ1
  have hg_tail := tsum_norm_taylorCoeffZero_succ_succ_mul_pow_le_of_norm_deriv_le_mul_norm
    hh hbd hg hk0 hdom hρ0 hρ_third
  set L : ℝ := ρ + (1 - ρ) * Real.log (1 - ρ)
  have hM_nn : 0 ≤ ρ ^ 2 + k * L :=
    add_nonneg (sq_nonneg ρ) (mul_nonneg hk0 (logAux_nonneg hρ0 hρ1))
  let G₅ : ℝ → ℝ := fun x ↦
    (1 + x) * (ρ * (1 - ρ)) + (1 + x) * (1 + x * ρ) ^ 2 * (ρ ^ 2 + k * L) -
      (1 - ρ) ^ 2 * (1 + x * ρ)
  have hG₅_le : G₅ a ≤ G₅ 1 := by
    have hlin_nn : 0 ≤ (1 - a) * ρ ^ 2 * (1 - ρ) := by
      have : 0 ≤ 1 - a := sub_nonneg.mpr ha1; positivity
    have hquad_le : (1 + a) * (1 + a * ρ) ^ 2 ≤ (1 + 1) * (1 + 1 * ρ) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ h1aρ_pos.le (by nlinarith [ha1, hρ0]) 2)
        (sq_nonneg _) (by norm_num)
    have hprod_le := mul_le_mul_of_nonneg_right hquad_le hM_nn
    dsimp only [G₅]; linarith
  have hG₅_one : G₅ 1 = zeroFirstCoeffPolyWith k ρ := by
    dsimp only [G₅, zeroFirstCoeffPolyWith, L]; ring
  have hG₅_nonpos : G₅ a ≤ 0 := hG₅_le.trans (hG₅_one ▸ hpoly)
  have hden_pos : 0 < (1 + a * ρ) ^ 2 * (1 - ρ) := mul_pos (sq_pos_of_pos h1aρ_pos) h1ρ_pos
  have hfrac_nonpos : (1 - a) * G₅ a / ((1 + a * ρ) ^ 2 * (1 - ρ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) hG₅_nonpos) hden_pos.le
  have hid :
      (a + ρ) / (1 + a * ρ) + ρ * (1 - a ^ 2) / (1 + a * ρ) ^ 2 +
          (1 - a ^ 2) * ρ ^ 2 / (1 - ρ) +
          k * (1 - a ^ 2) * (ρ / (1 - ρ) + Real.log (1 - ρ)) =
        1 + (1 - a) * G₅ a / ((1 + a * ρ) ^ 2 * (1 - ρ)) := by
    dsimp only [G₅, L]; field_simp [h1aρ_pos.ne', h1ρ_pos.ne']; ring
  linarith

/-- **Refined Bohr-type inequality for `K`-quasiconformal harmonic mappings with `g'(0) = 0`**:
if `h, g` are holomorphic on `Metric.ball (0 : ℂ) 1` such that
`f(z) = h(z) + conj (g z)` is a sense-preserving `K`-quasiconformal harmonic mapping on
`Metric.ball (0 : ℂ) 1` with `deriv g 0 = 0`, and
`MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)`, then for every `z ∈ Metric.ball (0 : ℂ) 1`
with `‖z‖ ≤ Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius K`,
$$\|h(z)\| + \|h'(z)\|\,\|z\| + \sum_{n=2}^\infty \|a_n\|\,\|z\|^n
  + \left(\frac{1}{1 + \|h(0)\|} + \frac{\|z\|}{1 - \|z\|}\right)
    \sum_{n=1}^\infty \|a_n\|^2\,\|z\|^{2n}
  + \sum_{n=2}^\infty \|b_n\|\,\|z\|^n \le 1.$$ -/
theorem zero_first_coeff_refined_bohr_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hg1 : deriv g 0 = 0)
    (hbd : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hρ : ‖z‖ ≤ zeroFirstCoeffRefinedRadius K) :
    ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖h 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ‖z‖ ^ (n + 2)) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  have hdom : ∀ w ∈ ball (0 : ℂ) 1,
      ‖deriv g w‖ ≤ beltramiEccentricity K * ‖w * deriv h w‖ := fun w hw ↦ by
    have h1 := norm_deriv_le_mul_norm_of_isKQuasiconformalHarmonicOn_add_conj
      (hh.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball) hqc hg1 hw
    simpa only [norm_mul, mul_assoc] using h1
  exact zero_first_coeff_refined_bohr_le_one_of_k
    (isBeltramiCoeff_beltramiEccentricity hK).nonneg hh hg hdom hbd hz
    (hρ.trans (zeroFirstCoeffRefinedRadius_mem_Ioo_third hK).2.le)
    (zeroFirstCoeffRefinedPoly_nonpos_of_le hK (norm_nonneg z) hρ)

private lemma exists_zero_first_coeff_refined_bohr_gt_one_of_k {k ρ : ℝ}
    (hk0 : 0 ≤ k) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hpoly_pos : 0 < zeroFirstCoeffPolyWith k ρ) :
    ∃ a : ℝ, a ∈ Ioo (0 : ℝ) 1 ∧
      1 < ‖blaschkeInvol a (-(ρ : ℂ))‖ +
        ‖deriv (blaschkeInvol a) (-(ρ : ℂ))‖ * ‖(-(ρ : ℂ))‖ +
        (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 2)‖ * ‖(-(ρ : ℂ))‖ ^ (n + 2)) +
        (1 / (1 + ‖blaschkeInvol a 0‖) + ‖(-(ρ : ℂ))‖ / (1 - ‖(-(ρ : ℂ))‖)) *
          (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 *
            ‖(-(ρ : ℂ))‖ ^ (2 * (n + 1))) +
        (∑' n : ℕ, ‖taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2)‖ *
          ‖(-(ρ : ℂ))‖ ^ (n + 2)) := by
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1pρ_pos : 0 < 1 + ρ := by linarith
  let G : ℝ → ℝ := fun a ↦
    -(1 - ρ) / (1 + a * ρ) + (1 + a) * ρ / (1 + a * ρ) ^ 2 + (1 + a) * ρ ^ 2 / (1 - ρ) +
      k * (1 + a) * (a * ρ / (1 - a * ρ) + Real.log (1 - a * ρ)) / a ^ 2
  have hG_cont : ContinuousAt G 1 := by
    have hfront :
        ContinuousAt (fun a : ℝ ↦ -(1 - ρ) / (1 + a * ρ) + (1 + a) * ρ / (1 + a * ρ) ^ 2 +
          (1 + a) * ρ ^ 2 / (1 - ρ)) 1 := by
      fun_prop (disch := simp [h1pρ_pos.ne', h1ρ_pos.ne'])
    exact hfront.add (continuousAt_extremalLogTerm k ρ hρ1)
  have hG1_eq : G 1 = zeroFirstCoeffPolyWith k ρ / ((1 + ρ) ^ 2 * (1 - ρ)) := by
    dsimp only [G, zeroFirstCoeffPolyWith]; field_simp [h1pρ_pos.ne', h1ρ_pos.ne']; ring
  have hG1_pos : 0 < G 1 := hG1_eq ▸ div_pos hpoly_pos (mul_pos (sq_pos_of_pos h1pρ_pos) h1ρ_pos)
  have hnhds : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < G a :=
    (hG_cont.continuousWithinAt (s := Iio 1)).tendsto.eventually (lt_mem_nhds hG1_pos)
  obtain ⟨a, hGa_pos, ha_mem⟩ := (hnhds.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha0 : 0 < a := ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  refine ⟨a, ha_mem, ?_⟩
  have hnorm_z : ‖(-(ρ : ℂ))‖ = ρ := by rw [norm_neg, Complex.norm_of_nonneg hρ0.le]
  have hnorm_hz : ‖blaschkeInvol a (-(ρ : ℂ))‖ = (a + ρ) / (1 + a * ρ) := by
    rw [blaschkeInvol_neg_ofReal, Complex.norm_of_nonneg (by positivity)]
  have h1aρ_c : (1 : ℂ) - (a : ℂ) * (-(ρ : ℂ)) ≠ 0 := by
    have hpos : 0 < 1 + a * ρ := by positivity
    rw [show (1 : ℂ) - (a : ℂ) * (-(ρ : ℂ)) = ((1 + a * ρ : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hderiv_hz : ‖deriv (blaschkeInvol a) (-(ρ : ℂ))‖ = (1 - a ^ 2) / (1 + a * ρ) ^ 2 := by
    rw [(hasDerivAt_blaschkeInvol a h1aρ_c).deriv, norm_neg,
      show ((1 - (a : ℂ) ^ 2) / (1 - (a : ℂ) * (-(ρ : ℂ))) ^ 2) =
        (((1 - a ^ 2) / (1 + a * ρ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (div_nonneg (by nlinarith) (sq_nonneg _))]
  have htail := refined_bohr_tail_two_blaschkeInvol_eq ha_abs hρ0.le hρ1
  have h0_norm : ‖blaschkeInvol a 0‖ = a := by
    rw [blaschkeInvol_zero_right, Complex.norm_of_nonneg ha0.le]
  have hg_eval := tsum_norm_taylorCoeffZero_zeroFirstCoeffExtremalCoanalytic hk0 ha0 ha1 hρ0.le hρ1
  have h1aρ_ne : 1 + a * ρ ≠ 0 := by positivity
  have hlhs_eq :
      ‖blaschkeInvol a (-(ρ : ℂ))‖ +
          ‖deriv (blaschkeInvol a) (-(ρ : ℂ))‖ * ‖(-(ρ : ℂ))‖ +
          (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 2)‖ * ‖(-(ρ : ℂ))‖ ^ (n + 2)) +
          (1 / (1 + ‖blaschkeInvol a 0‖) + ‖(-(ρ : ℂ))‖ / (1 - ‖(-(ρ : ℂ))‖)) *
            (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 *
              ‖(-(ρ : ℂ))‖ ^ (2 * (n + 1))) +
          (∑' n : ℕ, ‖taylorCoeffZero (zeroFirstCoeffExtremalCoanalytic k a) (n + 2)‖ *
            ‖(-(ρ : ℂ))‖ ^ (n + 2)) =
        1 + (1 - a) * G a := by
    rw [hnorm_z, hnorm_hz, hderiv_hz,
      add_assoc ((a + ρ) / (1 + a * ρ) + (1 - a ^ 2) / (1 + a * ρ) ^ 2 * ρ),
      htail, h0_norm, hg_eval]
    dsimp only [G]; field_simp [h1aρ_ne, h1ρ_pos.ne', ha0.ne']; ring
  rw [hlhs_eq]
  linarith [mul_pos (sub_pos.mpr ha1) hGa_pos]

/-- **Sharpness of `Papers.arxiv_2411_03352.zero_first_coeff_refined_bohr_le_one`**: for every `1
≤ K` and
`ρ ∈ Set.Ioo (Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius K) 1`, there exist holomorphic
`h, g` on
`Metric.ball (0 : ℂ) 1` and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = ρ` satisfying all hypotheses
(`IsKQuasiconformalHarmonicOn K (h + conj g) (ball 0 1)`, `deriv g 0 = 0`, `g 0 = 0`,
`MapsTo h (ball 0 1) (closedBall 0 1)`) for which the refined sum strictly exceeds `1`. -/
theorem exists_zero_first_coeff_refined_bohr_gt_one {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ : ρ ∈ Ioo (zeroFirstCoeffRefinedRadius K) 1) :
    ∃ h g : ℂ → ℂ, ∃ z : ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      deriv g 0 = 0 ∧ g 0 = 0 ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      z ∈ ball (0 : ℂ) 1 ∧ ‖z‖ = ρ ∧
      1 < ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
        (1 / (1 + ‖h 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ‖z‖ ^ (n + 2)) := by
  have hρ_pos : 0 < ρ := (zeroFirstCoeffRefinedRadius_mem_Ioo hK).1.trans hρ.1
  set k : ℝ := beltramiEccentricity K
  obtain ⟨a, ha_mem, hgt⟩ := exists_zero_first_coeff_refined_bohr_gt_one_of_k
    (isBeltramiCoeff_beltramiEccentricity hK).nonneg hρ_pos hρ.2
    (zeroFirstCoeffRefinedPoly_pos_of_gt hK hρ.1 hρ.2)
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_mem.1], ha_mem.2⟩
  refine ⟨blaschkeInvol a, zeroFirstCoeffExtremalCoanalytic k a, -(ρ : ℂ),
    differentiableOn_blaschkeInvol ha_abs,
    differentiableOn_zeroFirstCoeffExtremalCoanalytic k ha_abs,
    isKQuasiconformalHarmonicOn_zeroFirstCoeffExtremal hK ha_mem.1.ne' ha_abs,
    deriv_zeroFirstCoeffExtremalCoanalytic_zero k ha_abs,
    zeroFirstCoeffExtremalCoanalytic_zero k a, mapsTo_closedBall_blaschkeInvol ha_abs,
    by rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hρ_pos.le]; exact hρ.2,
    by rw [norm_neg, Complex.norm_of_nonneg hρ_pos.le], hgt⟩

/-- Limiting characteristic polynomial for general sense-preserving harmonic mappings with
`g'(0) = 0` (`K → ∞`):
$$G_8(\rho) = 2\rho^4 + 3\rho^3 + \rho^2 + 3\rho - 1
  + 2(1 + \rho)^2\bigl(\rho + (1 - \rho)\log(1 - \rho)\bigr).$$ -/
noncomputable def sensePreservingZeroFirstCoeffPoly (ρ : ℝ) : ℝ :=
  2 * ρ ^ 4 + 3 * ρ ^ 3 + ρ ^ 2 + 3 * ρ - 1 +
    2 * (1 + ρ) ^ 2 * (ρ + (1 - ρ) * Real.log (1 - ρ))

/-- Function-level unfolding of `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly`. -/
theorem sensePreservingZeroFirstCoeffPoly_def :
    sensePreservingZeroFirstCoeffPoly = fun ρ : ℝ ↦
      2 * ρ ^ 4 + 3 * ρ ^ 3 + ρ ^ 2 + 3 * ρ - 1 +
        2 * (1 + ρ) ^ 2 * (ρ + (1 - ρ) * Real.log (1 - ρ)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly`. -/
@[simp, grind =]
theorem sensePreservingZeroFirstCoeffPoly_apply (ρ : ℝ) :
    sensePreservingZeroFirstCoeffPoly ρ =
      2 * ρ ^ 4 + 3 * ρ ^ 3 + ρ ^ 2 + 3 * ρ - 1 +
        2 * (1 + ρ) ^ 2 * (ρ + (1 - ρ) * Real.log (1 - ρ)) := rfl

/-- At `ρ = 0`, `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly 0 = -1`. -/
theorem sensePreservingZeroFirstCoeffPoly_zero :
    sensePreservingZeroFirstCoeffPoly 0 = -1 := by simp

private lemma sensePreservingZeroFirstCoeffPoly_eq_polyWith :
    sensePreservingZeroFirstCoeffPoly = zeroFirstCoeffPolyWith 1 := by
  ext ρ; simp [sensePreservingZeroFirstCoeffPoly_apply, zeroFirstCoeffPolyWith]

/-- `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly` is strictly increasing on `[0,
1)`. -/
theorem strictMonoOn_sensePreservingZeroFirstCoeffPoly :
    StrictMonoOn sensePreservingZeroFirstCoeffPoly (Ico 0 1) := by
  rw [sensePreservingZeroFirstCoeffPoly_eq_polyWith]
  exact strictMonoOn_zeroFirstCoeffPolyWith zero_le_one

/-- `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly` has a unique root in `(0, 1)`. -/
theorem existsUnique_root_sensePreservingZeroFirstCoeffPoly :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo (0 : ℝ) 1 ∧ sensePreservingZeroFirstCoeffPoly ρ₀ = 0 := by
  rw [sensePreservingZeroFirstCoeffPoly_eq_polyWith]
  exact existsUnique_root_zeroFirstCoeffPolyWith zero_le_one

/-- The sharp refined Bohr-type radius `ρ₀ ∈ (0, 1 / 3)` for general sense-preserving harmonic
mappings with `g'(0) = 0`, defined as the unique root of
`Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly ρ = 0` in `(0, 1)`. -/
noncomputable def sensePreservingZeroFirstCoeffRadius : ℝ := by
  classical
  exact existsUnique_root_sensePreservingZeroFirstCoeffPoly.exists.choose

/-- `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem sensePreservingZeroFirstCoeffRadius_mem_Ioo :
    sensePreservingZeroFirstCoeffRadius ∈ Ioo (0 : ℝ) 1 := by
  classical
  exact (existsUnique_root_sensePreservingZeroFirstCoeffPoly.exists.choose_spec).1

/-- `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius` is a root of
`Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly`. -/
theorem sensePreservingZeroFirstCoeffPoly_radius :
    sensePreservingZeroFirstCoeffPoly sensePreservingZeroFirstCoeffRadius = 0 := by
  classical
  exact (existsUnique_root_sensePreservingZeroFirstCoeffPoly.exists.choose_spec).2

/-- `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius ∈ Set.Ioo (0 : ℝ) (1 / 3)`. -/
theorem sensePreservingZeroFirstCoeffRadius_mem_Ioo_third :
    sensePreservingZeroFirstCoeffRadius ∈ Ioo (0 : ℝ) (1 / 3) := by
  have hmem := sensePreservingZeroFirstCoeffRadius_mem_Ioo
  have hval : zeroFirstCoeffPolyWith 1 sensePreservingZeroFirstCoeffRadius = 0 := by
    simpa [← sensePreservingZeroFirstCoeffPoly_eq_polyWith] using
      sensePreservingZeroFirstCoeffPoly_radius
  exact ⟨hmem.1, root_lt_third_of_zeroFirstCoeffPolyWith zero_le_one hmem hval⟩

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius`.
-/
theorem sensePreservingZeroFirstCoeffRadius_unique {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (heq : sensePreservingZeroFirstCoeffPoly ρ = 0) :
    ρ = sensePreservingZeroFirstCoeffRadius :=
  existsUnique_root_sensePreservingZeroFirstCoeffPoly.unique ⟨hρ, heq⟩
    ⟨sensePreservingZeroFirstCoeffRadius_mem_Ioo, sensePreservingZeroFirstCoeffPoly_radius⟩

/-- For `0 ≤ ρ ≤ sensePreservingZeroFirstCoeffRadius`,
`Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly ρ ≤ 0`. -/
theorem sensePreservingZeroFirstCoeffPoly_nonpos_of_le {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ sensePreservingZeroFirstCoeffRadius) :
    sensePreservingZeroFirstCoeffPoly ρ ≤ 0 := by
  have hrad := sensePreservingZeroFirstCoeffRadius_mem_Ioo
  rw [← sensePreservingZeroFirstCoeffPoly_radius]
  exact strictMonoOn_sensePreservingZeroFirstCoeffPoly.monotoneOn
    ⟨hρ0, hρ.trans_lt hrad.2⟩ ⟨hrad.1.le, hrad.2⟩ hρ

/-- For `sensePreservingZeroFirstCoeffRadius < ρ < 1`,
`0 < Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffPoly ρ`. -/
theorem sensePreservingZeroFirstCoeffPoly_pos_of_gt {ρ : ℝ}
    (hρ_gt : sensePreservingZeroFirstCoeffRadius < ρ) (hρ1 : ρ < 1) :
    0 < sensePreservingZeroFirstCoeffPoly ρ := by
  have hrad := sensePreservingZeroFirstCoeffRadius_mem_Ioo
  rw [← sensePreservingZeroFirstCoeffPoly_radius]
  exact strictMonoOn_sensePreservingZeroFirstCoeffPoly ⟨hrad.1.le, hrad.2⟩
    ⟨(hrad.1.trans hρ_gt).le, hρ1⟩ hρ_gt

/-- Numerical enclosure of the limiting sense-preserving radius (`0.254876...`):
`0.2548 < Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius` and
`Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius < 0.2550`. -/
theorem sensePreservingZeroFirstCoeffRadius_mem_Ioo_approx :
    0.2548 < sensePreservingZeroFirstCoeffRadius ∧
      sensePreservingZeroFirstCoeffRadius < 0.2550 := by
  have hrad := sensePreservingZeroFirstCoeffRadius_mem_Ioo
  have hneg : sensePreservingZeroFirstCoeffPoly 0.2548 < 0 := by
    have hlog := Real.abs_log_sub_add_sum_range_le (x := 0.2548) (by norm_num) 6
    have hle :
        Real.log (1 - (0.2548 : ℝ)) ≤
          -(∑ i ∈ Finset.range 6, (0.2548 : ℝ) ^ (i + 1) / (i + 1)) +
            (0.2548 : ℝ) ^ 7 / (1 - 0.2548) := by
      have h1 := (abs_le.mp hlog).2
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.2548)] at h1; linarith
    have hbound :
        sensePreservingZeroFirstCoeffPoly 0.2548 ≤
          2 * (0.2548 : ℝ) ^ 4 + 3 * (0.2548 : ℝ) ^ 3 + (0.2548 : ℝ) ^ 2 + 3 * 0.2548 - 1 +
            2 * (1 + (0.2548 : ℝ)) ^ 2 * (0.2548 + (1 - 0.2548) *
              (-(∑ i ∈ Finset.range 6, (0.2548 : ℝ) ^ (i + 1) / (i + 1)) +
                (0.2548 : ℝ) ^ 7 / (1 - 0.2548))) := by
      simp only [sensePreservingZeroFirstCoeffPoly_apply]; nlinarith
    have hnum :
        2 * (0.2548 : ℝ) ^ 4 + 3 * (0.2548 : ℝ) ^ 3 + (0.2548 : ℝ) ^ 2 + 3 * 0.2548 - 1 +
            2 * (1 + (0.2548 : ℝ)) ^ 2 * (0.2548 + (1 - 0.2548) *
              (-(∑ i ∈ Finset.range 6, (0.2548 : ℝ) ^ (i + 1) / (i + 1)) +
                (0.2548 : ℝ) ^ 7 / (1 - 0.2548))) < 0 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num
    linarith
  have hpos : 0 < sensePreservingZeroFirstCoeffPoly 0.2550 := by
    have hlog := Real.abs_log_sub_add_sum_range_le (x := 0.2550) (by norm_num) 6
    have hge :
        -(∑ i ∈ Finset.range 6, (0.2550 : ℝ) ^ (i + 1) / (i + 1)) -
            (0.2550 : ℝ) ^ 7 / (1 - 0.2550) ≤ Real.log (1 - (0.2550 : ℝ)) := by
      have h1 := (abs_le.mp hlog).1
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.2550)] at h1; linarith
    have hbound :
        2 * (0.2550 : ℝ) ^ 4 + 3 * (0.2550 : ℝ) ^ 3 + (0.2550 : ℝ) ^ 2 + 3 * 0.2550 - 1 +
            2 * (1 + (0.2550 : ℝ)) ^ 2 * (0.2550 + (1 - 0.2550) *
              (-(∑ i ∈ Finset.range 6, (0.2550 : ℝ) ^ (i + 1) / (i + 1)) -
                (0.2550 : ℝ) ^ 7 / (1 - 0.2550))) ≤
          sensePreservingZeroFirstCoeffPoly 0.2550 := by
      simp only [sensePreservingZeroFirstCoeffPoly_apply]; nlinarith
    have hnum :
        0 < 2 * (0.2550 : ℝ) ^ 4 + 3 * (0.2550 : ℝ) ^ 3 + (0.2550 : ℝ) ^ 2 + 3 * 0.2550 - 1 +
            2 * (1 + (0.2550 : ℝ)) ^ 2 * (0.2550 + (1 - 0.2550) *
              (-(∑ i ∈ Finset.range 6, (0.2550 : ℝ) ^ (i + 1) / (i + 1)) -
                (0.2550 : ℝ) ^ 7 / (1 - 0.2550))) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hmono := strictMonoOn_sensePreservingZeroFirstCoeffPoly.monotoneOn
      ⟨hrad.1.le, hrad.2⟩ ⟨by norm_num, by norm_num⟩ (le_of_not_gt hle)
    rw [sensePreservingZeroFirstCoeffPoly_radius] at hmono; linarith
  · by_contra hle
    have hmono := strictMonoOn_sensePreservingZeroFirstCoeffPoly.monotoneOn
      ⟨by norm_num, by norm_num⟩ ⟨hrad.1.le, hrad.2⟩ (le_of_not_gt hle)
    rw [sensePreservingZeroFirstCoeffPoly_radius] at hmono; linarith

/-- **Refined Bohr-type inequality for general sense-preserving harmonic mappings with
`g'(0) = 0`**: if `h, g` are holomorphic on `Metric.ball (0 : ℂ) 1` such that
`f(z) = h(z) + conj (g z)` is sense-preserving on `Metric.ball (0 : ℂ) 1` with `deriv g 0 = 0`,
and `MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)`, then for every `z ∈ Metric.ball (0 : ℂ) 1`
with `‖z‖ ≤ Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius`,
$$\|h(z)\| + \|h'(z)\|\,\|z\| + \sum_{n=2}^\infty \|a_n\|\,\|z\|^n
  + \left(\frac{1}{1 + \|h(0)\|} + \frac{\|z\|}{1 - \|z\|}\right)
    \sum_{n=1}^\infty \|a_n\|^2\,\|z\|^{2n}
  + \sum_{n=2}^\infty \|b_n\|\,\|z\|^n \le 1.$$ -/
theorem sense_preserving_zero_first_coeff_refined_bohr_le_one {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hg1 : deriv g 0 = 0)
    (hbd : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hρ : ‖z‖ ≤ sensePreservingZeroFirstCoeffRadius) :
    ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖h 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ‖z‖ ^ (n + 2)) ≤ 1 := by
  have hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ 1 * ‖w * deriv h w‖ := fun w hw ↦ by
    have h1 := norm_deriv_le_norm_of_isSensePreservingOn_add_conj
      (hh.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball) hsp hg1 hw
    simpa only [one_mul, norm_mul] using h1
  have hpoly : zeroFirstCoeffPolyWith 1 ‖z‖ ≤ 0 := by
    simpa [← sensePreservingZeroFirstCoeffPoly_eq_polyWith] using
      sensePreservingZeroFirstCoeffPoly_nonpos_of_le (norm_nonneg z) hρ
  exact zero_first_coeff_refined_bohr_le_one_of_k zero_le_one hh hg hdom hbd hz
    (hρ.trans sensePreservingZeroFirstCoeffRadius_mem_Ioo_third.2.le) hpoly

/-- **Sharpness of
`Papers.arxiv_2411_03352.sense_preserving_zero_first_coeff_refined_bohr_le_one`**: for every
`ρ ∈ Set.Ioo Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius 1`, there exist
holomorphic `h, g` on
`Metric.ball (0 : ℂ) 1` and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = ρ` satisfying all hypotheses
(`IsSensePreservingOn (h + conj g) (ball 0 1)`, `deriv g 0 = 0`, `g 0 = 0`,
`MapsTo h (ball 0 1) (closedBall 0 1)`) for which the refined sum strictly exceeds `1`. -/
theorem exists_sense_preserving_zero_first_coeff_refined_bohr_gt_one {ρ : ℝ}
    (hρ : ρ ∈ Ioo sensePreservingZeroFirstCoeffRadius 1) :
    ∃ h g : ℂ → ℂ, ∃ z : ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsSensePreservingOn (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      deriv g 0 = 0 ∧ g 0 = 0 ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      z ∈ ball (0 : ℂ) 1 ∧ ‖z‖ = ρ ∧
      1 < ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
        (1 / (1 + ‖h 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ‖z‖ ^ (n + 2)) := by
  have hρ_pos : 0 < ρ := sensePreservingZeroFirstCoeffRadius_mem_Ioo.1.trans hρ.1
  have hpoly_pos : 0 < zeroFirstCoeffPolyWith 1 ρ := by
    simpa [← sensePreservingZeroFirstCoeffPoly_eq_polyWith] using
      sensePreservingZeroFirstCoeffPoly_pos_of_gt hρ.1 hρ.2
  obtain ⟨a, ha_mem, hgt⟩ :=
    exists_zero_first_coeff_refined_bohr_gt_one_of_k zero_le_one hρ_pos hρ.2 hpoly_pos
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_mem.1], ha_mem.2⟩
  refine ⟨blaschkeInvol a, zeroFirstCoeffExtremalCoanalytic 1 a, -(ρ : ℂ),
    differentiableOn_blaschkeInvol ha_abs,
    differentiableOn_zeroFirstCoeffExtremalCoanalytic 1 ha_abs,
    isSensePreservingOn_zeroFirstCoeffExtremal ha_mem.1.ne' ha_abs,
    deriv_zeroFirstCoeffExtremalCoanalytic_zero 1 ha_abs,
    zeroFirstCoeffExtremalCoanalytic_zero 1 a, mapsTo_closedBall_blaschkeInvol ha_abs,
    by rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hρ_pos.le]; exact hρ.2,
    by rw [norm_neg, Complex.norm_of_nonneg hρ_pos.le], hgt⟩

end ZeroFirstCoeffBohrMain

/-! ### 4. Sharp Bohr-type inequality with vanishing first co-analytic coefficient (Theorem 3.9) -/

section SharpTheoremF

/-- Characteristic function for the sharp Bohr-type inequality of sense-preserving
`K`-quasiconformal harmonic mappings with `g'(0) = 0`:
$$R_K(\rho) = \frac{4\rho}{1 - \rho}\frac{K}{K + 1}
  + 2\frac{K - 1}{K + 1}\log(1 - \rho) - 1.$$ -/
noncomputable def sharpTheoremFEq (K ρ : ℝ) : ℝ :=
  (4 * ρ / (1 - ρ)) * (K / (K + 1)) + 2 * ((K - 1) / (K + 1)) * Real.log (1 - ρ) - 1

/-- Function-level unfolding of `Papers.arxiv_2411_03352.sharpTheoremFEq`. -/
theorem sharpTheoremFEq_def (K : ℝ) :
    sharpTheoremFEq K = fun ρ : ℝ ↦
      (4 * ρ / (1 - ρ)) * (K / (K + 1)) + 2 * ((K - 1) / (K + 1)) * Real.log (1 - ρ) - 1 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.sharpTheoremFEq`. -/
@[simp, grind =]
theorem sharpTheoremFEq_apply (K ρ : ℝ) :
    sharpTheoremFEq K ρ =
      (4 * ρ / (1 - ρ)) * (K / (K + 1)) + 2 * ((K - 1) / (K + 1)) * Real.log (1 - ρ) - 1 := rfl

/-- At `ρ = 0`, `Papers.arxiv_2411_03352.sharpTheoremFEq K 0 = -1`. -/
theorem sharpTheoremFEq_zero (K : ℝ) : sharpTheoremFEq K 0 = -1 := by simp

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.sharpTheoremFEq K` is strictly increasing on `[0, 1)`.
-/
theorem strictMonoOn_sharpTheoremFEq {K : ℝ} (hK : 1 ≤ K) :
    StrictMonoOn (sharpTheoremFEq K) (Ico 0 1) := by
  set k : ℝ := beltramiEccentricity K
  have hk0 : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hK1_ne : K + 1 ≠ 0 := by linarith
  have heq : sharpTheoremFEq K =
      fun ρ : ℝ ↦ 2 * (1 + k) * (ρ / (1 - ρ)) + 2 * k * Real.log (1 - ρ) - 1 := by
    ext ρ; simp only [sharpTheoremFEq_apply, k, beltramiEccentricity_def]
    field_simp [hK1_ne]; ring
  rw [heq]
  have hcont :
      ContinuousOn (fun ρ : ℝ ↦ 2 * (1 + k) * (ρ / (1 - ρ)) + 2 * k * Real.log (1 - ρ) - 1)
        (Ico 0 1) := by
    have hsub : ContinuousOn (fun ρ : ℝ ↦ 1 - ρ) (Ico 0 1) :=
      continuousOn_const.sub continuousOn_id
    exact ((continuousOn_const.mul (continuousOn_id.div hsub fun ρ hρ ↦
        sub_ne_zero.mpr hρ.2.ne')).add
      (continuousOn_const.mul (hsub.log fun ρ hρ ↦ sub_ne_zero.mpr hρ.2.ne'))).sub
      continuousOn_const
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun ρ : ℝ ↦ 2 * (1 + k * ρ) / (1 - ρ) ^ 2)
    (convex_Ico 0 1) hcont (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)
  · rw [interior_Ico] at hρ
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.2.ne'
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ρ := (hasDerivAt_id ρ).const_sub 1
    have hq : HasDerivAt (fun t : ℝ ↦ t / (1 - t)) (1 / (1 - ρ) ^ 2) ρ := by
      refine ((hasDerivAt_id ρ).div hsub h1ρ).congr_deriv ?_
      simp only [id_eq]; field_simp [h1ρ]; ring
    exact (((hq.const_mul (2 * (1 + k))).add ((hsub.log h1ρ).const_mul (2 * k))).sub_const
      1).congr_deriv (by field_simp [h1ρ]; ring) |>.hasDerivWithinAt
  · rw [interior_Ico] at hρ
    have : 0 ≤ k * ρ := mul_nonneg hk0 hρ.1.le
    exact div_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hρ.2))

private lemma one_add_two_mul_log_two_thirds_pos : 0 < 1 + 2 * Real.log (2 / 3) := by
  have hexp : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    have hsq : (3 / 2 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact lt_trans (by norm_num) Real.exp_one_gt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog : Real.log (3 / 2) < 1 / 2 := by
    rw [← Real.log_exp (1 / 2)]; exact Real.log_lt_log (by norm_num) hexp
  have hlog_inv : Real.log (2 / 3) = -Real.log (3 / 2) := by
    rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith

private lemma sharpTheoremFEq_third_nonneg {K : ℝ} (hK : 1 ≤ K) :
    0 ≤ sharpTheoremFEq K (1 / 3) := by
  have hK1_pos : 0 < K + 1 := by linarith
  have hrew : sharpTheoremFEq K (1 / 3) = (K - 1) * (1 + 2 * Real.log (2 / 3)) / (K + 1) := by
    simp only [sharpTheoremFEq_apply]; field_simp [hK1_pos.ne']; ring_nf
  rw [hrew]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hK) one_add_two_mul_log_two_thirds_pos.le)
    hK1_pos.le

/-- For every `1 ≤ K`, `Papers.arxiv_2411_03352.sharpTheoremFEq K` has a unique root in `(0, 1)`.
-/
theorem existsUnique_root_sharpTheoremFEq {K : ℝ} (hK : 1 ≤ K) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo (0 : ℝ) 1 ∧ sharpTheoremFEq K ρ₀ = 0 := by
  have hstrict := strictMonoOn_sharpTheoremFEq hK
  have h0 : sharpTheoremFEq K 0 = -1 := sharpTheoremFEq_zero K
  have hthird_nn := sharpTheoremFEq_third_nonneg hK
  have hcont : ContinuousOn (sharpTheoremFEq K) (Icc 0 (1 / 3)) := by
    rw [sharpTheoremFEq_def]
    have hsub : ContinuousOn (fun ρ : ℝ ↦ 1 - ρ) (Icc 0 (1 / 3)) :=
      continuousOn_const.sub continuousOn_id
    have h1 : ContinuousOn (fun ρ : ℝ ↦ 4 * ρ / (1 - ρ)) (Icc 0 (1 / 3)) :=
      (continuousOn_const.mul continuousOn_id).div hsub fun ρ hρ ↦
        sub_ne_zero.mpr (by linarith [hρ.2])
    have h2 : ContinuousOn (fun ρ : ℝ ↦ Real.log (1 - ρ)) (Icc 0 (1 / 3)) :=
      hsub.log fun ρ hρ ↦ sub_ne_zero.mpr (by linarith [hρ.2])
    exact ((h1.mul continuousOn_const).add (continuousOn_const.mul h2)).sub continuousOn_const
  have hmem : (0 : ℝ) ∈ Icc (sharpTheoremFEq K 0) (sharpTheoremFEq K (1 / 3)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨ρ₀, hρ₀_Icc, hρ₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) hcont hmem
  have hρ₀_pos : 0 < ρ₀ := hρ₀_Icc.1.lt_of_ne' (fun h ↦ by linarith [h ▸ hρ₀_eq])
  have hρ₀_lt : ρ₀ < 1 := lt_of_le_of_lt hρ₀_Icc.2 (by norm_num)
  refine ⟨ρ₀, ⟨⟨hρ₀_pos, hρ₀_lt⟩, hρ₀_eq⟩, fun ρ ⟨hρ_Ioo, hρ_eq⟩ ↦ ?_⟩
  exact hstrict.injOn ⟨hρ_Ioo.1.le, hρ_Ioo.2⟩ ⟨hρ₀_pos.le, hρ₀_lt⟩ (hρ_eq.trans hρ₀_eq.symm)

/-- The sharp Bohr radius `ρ₀ ∈ (0, 1 / 3]` for sense-preserving `K`-quasiconformal harmonic
mappings with `g'(0) = 0`, defined as the unique root of `Papers.arxiv_2411_03352.sharpTheoremFEq
K ρ = 0` in
`(0, 1)` (and `0` when `K < 1`). -/
noncomputable def sharpTheoremFRadius (K : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ K then (existsUnique_root_sharpTheoremFEq h).exists.choose else 0

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.sharpTheoremFRadius K ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem sharpTheoremFRadius_mem_Ioo {K : ℝ} (hK : 1 ≤ K) :
    sharpTheoremFRadius K ∈ Ioo (0 : ℝ) 1 := by
  classical
  rw [sharpTheoremFRadius, dite_eq_left hK]
  exact ((existsUnique_root_sharpTheoremFEq hK).exists.choose_spec).1

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.sharpTheoremFRadius K` is a root of
`Papers.arxiv_2411_03352.sharpTheoremFEq K`. -/
theorem sharpTheoremFEq_sharpTheoremFRadius {K : ℝ} (hK : 1 ≤ K) :
    sharpTheoremFEq K (sharpTheoremFRadius K) = 0 := by
  classical
  rw [sharpTheoremFRadius, dite_eq_left hK]
  exact ((existsUnique_root_sharpTheoremFEq hK).exists.choose_spec).2

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.sharpTheoremFRadius K`. -/
theorem sharpTheoremFRadius_unique {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (heq : sharpTheoremFEq K ρ = 0) :
    ρ = sharpTheoremFRadius K :=
  (existsUnique_root_sharpTheoremFEq hK).unique ⟨hρ, heq⟩
    ⟨sharpTheoremFRadius_mem_Ioo hK, sharpTheoremFEq_sharpTheoremFRadius hK⟩

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.sharpTheoremFRadius K ∈ Set.Ioc (0 : ℝ) (1 / 3)`. -/
theorem sharpTheoremFRadius_mem_Ioc_third {K : ℝ} (hK : 1 ≤ K) :
    sharpTheoremFRadius K ∈ Ioc (0 : ℝ) (1 / 3) := by
  have hrad := sharpTheoremFRadius_mem_Ioo hK
  have hthird_nn := sharpTheoremFEq_third_nonneg hK
  refine ⟨hrad.1, ?_⟩
  by_contra hgt
  have hmono := strictMonoOn_sharpTheoremFEq hK ⟨by norm_num, by norm_num⟩
    ⟨hrad.1.le, hrad.2⟩ (lt_of_not_ge hgt)
  rw [sharpTheoremFEq_sharpTheoremFRadius hK] at hmono
  linarith

/-- At `K = 1`, `Papers.arxiv_2411_03352.sharpTheoremFRadius 1 = 1 / 3`. -/
theorem sharpTheoremFRadius_one : sharpTheoremFRadius 1 = 1 / 3 := by
  have hroot : sharpTheoremFEq 1 (1 / 3) = 0 := by simp [sharpTheoremFEq_apply]; norm_num
  exact (sharpTheoremFRadius_unique le_rfl ⟨by norm_num, by norm_num⟩ hroot).symm

/-- For `1 ≤ K` and `0 ≤ ρ ≤ sharpTheoremFRadius K`, `Papers.arxiv_2411_03352.sharpTheoremFEq K ρ
≤ 0`. -/
theorem sharpTheoremFEq_nonpos_of_le {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ sharpTheoremFRadius K) : sharpTheoremFEq K ρ ≤ 0 := by
  have hrad := sharpTheoremFRadius_mem_Ioo hK
  rw [← sharpTheoremFEq_sharpTheoremFRadius hK]
  exact (strictMonoOn_sharpTheoremFEq hK).monotoneOn
    ⟨hρ0, hρ.trans_lt hrad.2⟩ ⟨hrad.1.le, hrad.2⟩ hρ

/-- For `1 ≤ K` and `sharpTheoremFRadius K < ρ < 1`, `0 < Papers.arxiv_2411_03352.sharpTheoremFEq
K ρ`. -/
theorem sharpTheoremFEq_pos_of_gt {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ_gt : sharpTheoremFRadius K < ρ) (hρ1 : ρ < 1) : 0 < sharpTheoremFEq K ρ := by
  have hrad := sharpTheoremFRadius_mem_Ioo hK
  rw [← sharpTheoremFEq_sharpTheoremFRadius hK]
  exact strictMonoOn_sharpTheoremFEq hK ⟨hrad.1.le, hrad.2⟩
    ⟨(hrad.1.trans hρ_gt).le, hρ1⟩ hρ_gt

/-- **Normalized sharp Bohr-type inequality for `K`-quasiconformal harmonic mappings with
`g'(0) = 0`** (`‖h‖_∞ ≤ 1`): if `h, g` are holomorphic on `Metric.ball (0 : ℂ) 1` such that
`f(z) = h(z) + conj (g z)` is a sense-preserving `K`-quasiconformal harmonic mapping on
`Metric.ball (0 : ℂ) 1` with `deriv g 0 = 0`, and
`MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)`, then for every
`0 ≤ ρ ≤ Papers.arxiv_2411_03352.sharpTheoremFRadius K`,
$$\sum_{n=0}^\infty \|a_n\|\,\rho^n + \sum_{n=2}^\infty \|b_n\|\,\rho^n \le 1.$$ -/
theorem sharp_theorem_F_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hg1 : deriv g 0 = 0)
    (hbd : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ sharpTheoremFRadius K) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ρ ^ (n + 2)) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  set k : ℝ := beltramiEccentricity K
  have hk0 : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hρ_third : ρ ≤ 1 / 3 := hρ.trans (sharpTheoremFRadius_mem_Ioc_third hK).2
  have hρ1 : ρ < 1 := by linarith
  set a : ℝ := ‖h 0‖
  have ha1 : a ≤ 1 := mem_closedBall_zero_iff.mp (hbd (mem_ball_self one_pos))
  have hsplit :
      (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) =
        a + ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1) := by
    rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh hρ0 hρ1).tsum_eq_zero_add,
      pow_zero, mul_one, taylorCoeffZero_zero]
  have htail1 :
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1)) ≤ (1 - a ^ 2) * ρ / (1 - ρ) := by
    have href := refined_bohr_tail_one_le hh hbd hρ0 hρ1
    have hnn : 0 ≤ (1 / (1 + a) + ρ / (1 - ρ)) *
        ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) :=
      mul_nonneg (add_nonneg (by positivity) (div_nonneg hρ0 (by linarith)))
        (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ0 _))
    linarith
  have hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ k * ‖w * deriv h w‖ := fun w hw ↦ by
    have h1 := norm_deriv_le_mul_norm_of_isKQuasiconformalHarmonicOn_add_conj
      (hh.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball) hqc hg1 hw
    simpa only [norm_mul, mul_assoc] using h1
  have hg_tail := tsum_norm_taylorCoeffZero_succ_succ_mul_pow_le_of_norm_deriv_le_mul_norm
    hh hbd hg hk0 hdom hρ0 hρ_third
  have hM_nn : 0 ≤ (k + 1) * (ρ / (1 - ρ)) + k * Real.log (1 - ρ) := by
    have hid :
        (k + 1) * (ρ / (1 - ρ)) + k * Real.log (1 - ρ) =
          ρ / (1 - ρ) + k * (ρ / (1 - ρ) + Real.log (1 - ρ)) := by ring
    rw [hid]
    exact add_nonneg (div_nonneg hρ0 (sub_nonneg.mpr hρ1.le))
      (mul_nonneg hk0 (div_one_sub_add_log_nonneg hρ0 hρ1))
  have hG9_le :
      (1 + a) * ((k + 1) * (ρ / (1 - ρ)) + k * Real.log (1 - ρ)) - 1 ≤
        2 * ((k + 1) * (ρ / (1 - ρ)) + k * Real.log (1 - ρ)) - 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 + a ≤ 2) hM_nn; linarith
  have hG9_eq :
      2 * ((k + 1) * (ρ / (1 - ρ)) + k * Real.log (1 - ρ)) - 1 = sharpTheoremFEq K ρ := by
    have hK1_ne : K + 1 ≠ 0 := by linarith
    have h1ρ_ne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
    simp only [sharpTheoremFEq_apply, k, beltramiEccentricity_def]
    field_simp [hK1_ne, h1ρ_ne]; ring
  have hG9_nonpos : (1 + a) * ((k + 1) * (ρ / (1 - ρ)) + k * Real.log (1 - ρ)) - 1 ≤ 0 :=
    hG9_le.trans (hG9_eq ▸ sharpTheoremFEq_nonpos_of_le hK hρ0 hρ)
  have hid :
      a + (1 - a ^ 2) * ρ / (1 - ρ) + k * (1 - a ^ 2) * (ρ / (1 - ρ) + Real.log (1 - ρ)) =
        1 + (1 - a) * ((1 + a) * ((k + 1) * (ρ / (1 - ρ)) + k * Real.log (1 - ρ)) - 1) := by ring
  have hprod_nonpos := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) hG9_nonpos
  linarith

/-- **Sharp Bohr-type inequality for `K`-quasiconformal harmonic mappings with `g'(0) = 0`**: if
`h ∈ H^\infty(B(0, 1))`, `g` is holomorphic on `Metric.ball (0 : ℂ) 1`,
`f(z) = h(z) + conj (g z)` is a sense-preserving `K`-quasiconformal harmonic mapping on
`Metric.ball (0 : ℂ) 1` with `deriv g 0 = 0`, then for every
`0 ≤ ρ ≤ Papers.arxiv_2411_03352.sharpTheoremFRadius K`,
$$\sum_{n=0}^\infty \|a_n\|\,\rho^n + \sum_{n=2}^\infty \|b_n\|\,\rho^n
  \le \|h\|_{H^\infty(B(0, 1))}.$$ -/
theorem sharp_theorem_F_le_supNorm {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hg1 : deriv g 0 = 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ sharpTheoremFRadius K) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ρ ^ (n + 2)) ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h
  have hM_nn : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) h
  have hM_pos : 0 < M := by
    rcases hM_nn.eq_or_lt with h0 | hpos
    · exfalso
      have heq0 : EqOn h 0 (ball (0 : ℂ) 1) := hh.eqOn_zero_of_supNorm_ball_eq_zero h0.symm
      have hnhds : h =ᶠ[𝓝 (0 : ℂ)] 0 :=
        heq0.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hdh0 : deriv h 0 = 0 := by simp [hnhds.deriv_eq]
      have hlt := ((isKQuasiconformalHarmonicOn_add_conj_iff
        (hh.differentiableOn.analyticOnNhd isOpen_ball)
        (hg.analyticOnNhd isOpen_ball)).mp hqc).2.1 0 (mem_ball_self one_pos)
      rw [hdh0, norm_zero] at hlt
      exact (norm_nonneg (deriv g 0)).not_gt hlt
    · exact hpos
  let h₁ : ℂ → ℂ := fun z ↦ h z / (M : ℂ)
  let g₁ : ℂ → ℂ := fun z ↦ g z / (M : ℂ)
  have hdh₁ : ∀ z ∈ ball (0 : ℂ) 1, deriv h₁ z = deriv h z / (M : ℂ) := fun z hz ↦
    ((hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const
      (M : ℂ)).deriv
  have hdg₁ : ∀ z ∈ ball (0 : ℂ) 1, deriv g₁ z = deriv g z / (M : ℂ) := fun z hz ↦
    ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const (M : ℂ)).deriv
  have hqc₁ : IsKQuasiconformalHarmonicOn K (fun z ↦ h₁ z + conj (g₁ z)) (ball (0 : ℂ) 1) := by
    rw [isKQuasiconformalHarmonicOn_add_conj_iff
      (hh.differentiableOn_div_supNorm.analyticOnNhd isOpen_ball)
      ((hg.div_const (M : ℂ)).analyticOnNhd isOpen_ball)]
    obtain ⟨hK, hsp, hle⟩ := (isKQuasiconformalHarmonicOn_add_conj_iff
      (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc
    refine ⟨hK, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hdg₁ z hz, hdh₁ z hz, norm_div, norm_div, Complex.norm_of_nonneg hM_pos.le]
      exact div_lt_div_of_pos_right (hsp z hz) hM_pos
    · rw [hdg₁ z hz, hdh₁ z hz, norm_div, norm_div, Complex.norm_of_nonneg hM_pos.le,
        mul_div_assoc']
      exact div_le_div_of_nonneg_right (hle z hz) hM_pos.le
  have hg₁_zero : deriv g₁ 0 = 0 := by rw [hdg₁ 0 (mem_ball_self one_pos), hg1, zero_div]
  have hnorm := sharp_theorem_F_le_one hh.differentiableOn_div_supNorm (hg.div_const (M : ℂ))
    hqc₁ hg₁_zero hh.mapsTo_closedBall_div_supNorm hρ0 hρ
  have hnormM : ‖(M : ℂ)‖ = M := Complex.norm_of_nonneg hM_pos.le
  have h1 :
      M * ∑' n : ℕ, ‖taylorCoeffZero h₁ n‖ * ρ ^ n =
        ∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n := by
    rw [← tsum_mul_left]; congr 1 with n
    simp only [h₁, taylorCoeffZero_div_const, norm_div, hnormM]; field_simp [hM_pos.ne']
  have h2 :
      M * ∑' n : ℕ, ‖taylorCoeffZero g₁ (n + 2)‖ * ρ ^ (n + 2) =
        ∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ρ ^ (n + 2) := by
    rw [← tsum_mul_left]; congr 1 with n
    simp only [g₁, taylorCoeffZero_div_const, norm_div, hnormM]; field_simp [hM_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hnorm hM_pos.le
  rw [mul_one, mul_add, h1, h2] at hmul
  exact hmul

private lemma tsum_norm_taylorCoeffZero_blaschkeInvol {a ρ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) n‖ * ρ ^ n =
      a + (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have h1a2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith
  rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg
    (differentiableOn_blaschkeInvol ha_abs) hρ0 hρ1).tsum_eq_zero_add,
    pow_zero, mul_one, taylorCoeffZero_zero, blaschkeInvol_zero_right,
    Complex.norm_of_nonneg ha0]
  congr 1
  have hterm : ∀ n : ℕ,
      ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ρ ^ (n + 1) =
        ((1 - a ^ 2) * ρ) * (a * ρ) ^ n := fun n ↦ by
    rw [taylorCoeffZero_blaschkeInvol a (Nat.succ_pos n), Nat.succ_sub_one, norm_neg, norm_mul,
      norm_pow, Complex.norm_of_nonneg ha0,
      show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg h1a2_nn, mul_pow, pow_succ']
    ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha0 hρ0) (by nlinarith),
    div_eq_mul_inv]

/-- **Sharpness of `Papers.arxiv_2411_03352.sharp_theorem_F_le_supNorm`**: for every `1 ≤ K` and
`ρ ∈ Set.Ioo (Papers.arxiv_2411_03352.sharpTheoremFRadius K) 1`, there exist `h` in
`H^\infty(B(0, 1))` and holomorphic `g` on `Metric.ball (0 : ℂ) 1` such that `h + conj g` is a
sense-preserving `K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1` with
`deriv g 0 = 0` and `g 0 = 0`, for which
`BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h < ∑' n, ‖a_n‖ ρ^n + ∑' n, ‖b_{n+2}‖ ρ^{n+2}`.
-/
theorem exists_sharp_theorem_F_gt_supNorm {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ : ρ ∈ Ioo (sharpTheoremFRadius K) 1) :
    ∃ h g : ℂ → ℂ,
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      deriv g 0 = 0 ∧ g 0 = 0 ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h <
        (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
          (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ρ ^ (n + 2)) := by
  have hρ_pos : 0 < ρ := (sharpTheoremFRadius_mem_Ioo hK).1.trans hρ.1
  have hρ1 : ρ < 1 := hρ.2
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  set k : ℝ := beltramiEccentricity K
  let G : ℝ → ℝ := fun a ↦
    (1 + a) * ρ / (1 - a * ρ) +
      k * (1 + a) * (a * ρ / (1 - a * ρ) + Real.log (1 - a * ρ)) / a ^ 2 - 1
  have hG_cont : ContinuousAt G 1 :=
    ((by fun_prop (disch := simp [h1ρ_pos.ne']) :
      ContinuousAt (fun a : ℝ ↦ (1 + a) * ρ / (1 - a * ρ)) 1).add
      (continuousAt_extremalLogTerm k ρ hρ1)).sub continuousAt_const
  have hG1_eq : G 1 = sharpTheoremFEq K ρ := by
    have hK1_ne : K + 1 ≠ 0 := by linarith
    dsimp only [G]
    simp only [sharpTheoremFEq_apply, k, beltramiEccentricity_def]
    field_simp [hK1_ne, h1ρ_pos.ne']; ring
  have hG1_pos : 0 < G 1 := hG1_eq ▸ sharpTheoremFEq_pos_of_gt hK hρ.1 hρ1
  have hnhds : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < G a :=
    (hG_cont.continuousWithinAt (s := Iio 1)).tendsto.eventually (lt_mem_nhds hG1_pos)
  obtain ⟨a, hGa_pos, ha_mem⟩ := (hnhds.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_mem.1], ha_mem.2⟩
  refine ⟨blaschkeInvol a, zeroFirstCoeffExtremalCoanalytic k a,
    isBoundedHolomorphicOn_blaschkeInvol ha_abs,
    differentiableOn_zeroFirstCoeffExtremalCoanalytic k ha_abs,
    isKQuasiconformalHarmonicOn_zeroFirstCoeffExtremal hK ha_mem.1.ne' ha_abs,
    deriv_zeroFirstCoeffExtremalCoanalytic_zero k ha_abs,
    zeroFirstCoeffExtremalCoanalytic_zero k a, ?_⟩
  rw [supNorm_blaschkeInvol_eq_one ha_abs,
    tsum_norm_taylorCoeffZero_blaschkeInvol ha_mem.1.le ha_mem.2 hρ_pos.le hρ1,
    tsum_norm_taylorCoeffZero_zeroFirstCoeffExtremalCoanalytic
      (isBeltramiCoeff_beltramiEccentricity hK).nonneg ha_mem.1 ha_mem.2 hρ_pos.le hρ1]
  have hlhs_eq :
      a + (1 - a ^ 2) * ρ / (1 - a * ρ) +
          k * (1 - a ^ 2) * (a * ρ / (1 - a * ρ) + Real.log (1 - a * ρ)) / a ^ 2 =
        1 + (1 - a) * G a := by
    dsimp only [G]; ring
  rw [hlhs_eq]
  linarith [mul_pos (sub_pos.mpr ha_mem.2) hGa_pos]

end SharpTheoremF

end Papers.arxiv_2411_03352
