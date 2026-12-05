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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp Refined Bohr and Bohr–Rogosinski Inequalities for $K$-Quasiconformal Harmonic Mappings

This module formalizes the sharp refined Bohr-type inequality with the planar subdisk area integral
$S_\rho(h)$ and the sharp refined Bohr–Rogosinski inequality for $p \in (0, 2]$ in the setting of
sense-preserving $K$-quasiconformal harmonic mappings $f = h + \overline{g}$ on the open unit disk
`Metric.ball (0 : ℂ) 1`:

* **Refined area-augmented Bohr inequality** (`Papers.arxiv_2411_03352.refined_bohr_area_le_one`
  and homogeneous
  $H^\infty$ form `Papers.arxiv_2411_03352.refined_bohr_area_le_supNorm`): for $\rho \le (K + 1) /
  (5 K + 1)$,
  $$\sum_{n=0}^\infty \|a_n\|\,\rho^n
    + \left(\frac{1}{1 + \|h(0)\|} + \frac{\rho}{1 - \rho}\right)
      \sum_{n=1}^\infty \|a_n\|^2\,\rho^{2n}
    + \sum_{n=1}^\infty \|b_n\|\,\rho^n
    + \frac{8 K^2 (3 K + 1)^2}{(5 K + 1)^2 (K + 1)^2} \frac{S_\rho(h)}{\pi} \le 1$$
  when $h$ maps `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`. Both the radius
  $(K + 1) / (5 K + 1)$ (`Papers.arxiv_2411_03352.exists_refined_bohr_area_gt_one`) and the
  conformal area
  coefficient $8 / 9$ at $K = 1$
  (`Papers.arxiv_2411_03352.exists_refined_bohr_area_conformal_gt_one_of_gt_coeff`)
  are sharp.
* **Refined Bohr–Rogosinski inequality for $p \in (0, 2]$**: for every `1 ≤ K` and `0 < p`, the
  characteristic function
  $$P_{K,p}(\rho) = p(1 - \rho)^2 - \frac{4 K}{K + 1}\rho(1 + \rho)$$
  (`Papers.arxiv_2411_03352.refinedBohrRogosinskiEq`) is strictly decreasing on `[0, 1]` with a
  unique root
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p ∈ Set.Ioo (0 : ℝ) 1`. Whenever `0 < p ≤
  2` and
  `‖z‖ ≤ Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p`,
  $$\|h(z)\|^p + \sum_{n=1}^\infty \|a_n\|\,\|z\|^n
    + \left(\frac{1}{1 + \|h(0)\|} + \frac{\|z\|}{1 - \|z\|}\right)
      \sum_{n=1}^\infty \|a_n\|^2\,\|z\|^{2n}
    + \sum_{n=1}^\infty \|b_n\|\,\|z\|^n \le 1$$
  (`Papers.arxiv_2411_03352.refined_bohr_rogosinski_le_one`), and this radius is sharp
  (`Papers.arxiv_2411_03352.exists_refined_bohr_rogosinski_gt_one`).

## Main declarations

* `Papers.arxiv_2411_03352.refined_bohr_area_le_one`,
  `Papers.arxiv_2411_03352.refined_bohr_area_le_supNorm`,
  `Papers.arxiv_2411_03352.exists_refined_bohr_area_gt_one`,
  `Papers.arxiv_2411_03352.exists_refined_bohr_area_conformal_gt_one_of_gt_coeff`,
  `Papers.arxiv_2411_03352.exists_unrescaled_refined_bohr_area_gt_supNorm`: sharp refined
  area-augmented Bohr
  inequality, homogeneous $H^\infty$ form, sharpness witnesses, and unrescaled counterexample.
* `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq_def`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq_apply`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq_zero`,
  `Papers.arxiv_2411_03352.strictAntiOn_refinedBohrRogosinskiEq`,
  `Papers.arxiv_2411_03352.existsUnique_root_refinedBohrRogosinskiEq`: characteristic equation for
  the refined
  Bohr–Rogosinski radius.
* `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius_mem_Ioo`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq_refinedBohrRogosinskiRadius`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius_unique`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq_nonneg_of_le`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq_neg_of_gt`: sharp refined Bohr–Rogosinski
  radius API.
* `Papers.arxiv_2411_03352.refined_bohr_rogosinski_le_one`,
  `Papers.arxiv_2411_03352.exists_refined_bohr_rogosinski_gt_one`:
  sharp refined Bohr–Rogosinski inequality for $p \in (0, 2]$ and sharpness witness.

## Source correspondence

In `Biswas-Mandal.tex`:

* `\label{T3}` (Theorem 3.6, lines 412–449): `Papers.arxiv_2411_03352.refined_bohr_area_le_one`,
  `Papers.arxiv_2411_03352.refined_bohr_area_le_supNorm`,
  `Papers.arxiv_2411_03352.exists_refined_bohr_area_gt_one`,
  `Papers.arxiv_2411_03352.exists_refined_bohr_area_conformal_gt_one_of_gt_coeff`.
* `\label{T4}` (Theorem 3.7, lines 451–511): `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq`,
  `Papers.arxiv_2411_03352.existsUnique_root_refinedBohrRogosinskiEq`,
  `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius`,
  `Papers.arxiv_2411_03352.refined_bohr_rogosinski_le_one`,
  `Papers.arxiv_2411_03352.exists_refined_bohr_rogosinski_gt_one`.

## Formalization Notes

* In `\label{T3}` (`Biswas-Mandal.tex`, lines 413–414), the inequality is written with
  `\|h\|_\infty` on the right-hand side without dividing the quadratic refined term and
  $S_\rho(h) / \pi$ by $\|h\|_\infty$ (or normalizing $\|h\|_\infty \le 1$). When $\|h\|_\infty > 1$
  (for instance $K = 1$, $h(z) = 10z$, $g(z) = 0$, $\rho = 1/3$), the unrescaled left-hand side
  strictly exceeds $\|h\|_\infty$
  (`Papers.arxiv_2411_03352.exists_unrescaled_refined_bohr_area_gt_supNorm`).
  Rescaling by $M = \|h\|_{H^\infty(B(0, 1))}$ yields the homogeneous inequality
  `Papers.arxiv_2411_03352.refined_bohr_area_le_supNorm`, while the normalized case $\|h\|_\infty
  \le 1$
  (`Papers.arxiv_2411_03352.refined_bohr_area_le_one`) holds directly.
* In the sharpness proof of `\label{T4}` (`Biswas-Mandal.tex`, line 501), the text writes
  $|h_7(\rho)|^p$ while evaluating $((a + \rho)/(1 + a \rho))^p = |h_7(-\rho)|^p$ (since
  $|h_7(\rho)| = |a - \rho|/(1 - a\rho) < (a + \rho)/(1 + a \rho)$ for $a, \rho \in (0, 1)$).
  Evaluating at $z = -\rho$ yields the exact expression on line 502 and proves sharpness in
  `Papers.arxiv_2411_03352.exists_refined_bohr_rogosinski_gt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03352

open Complex Filter Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Shared extremal helpers -/

section ExtremalHelpers

private noncomputable def blaschkeCoanalytic (k a : ℝ) (z : ℂ) : ℂ :=
  ((k : ℝ) : ℂ) * (blaschkeInvol a z - (a : ℂ))

private lemma blaschkeCoanalytic_zero (k a : ℝ) : blaschkeCoanalytic k a 0 = 0 := by
  simp [blaschkeCoanalytic]

private lemma differentiableOn_blaschkeCoanalytic (k : ℝ) {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (blaschkeCoanalytic k a) (ball (0 : ℂ) 1) :=
  (differentiableOn_const _).mul
    ((differentiableOn_blaschkeInvol ha).sub (differentiableOn_const (a : ℂ)))

private lemma taylorCoeffZero_blaschkeCoanalytic (k : ℝ) {a : ℝ} (ha : |a| < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (blaschkeCoanalytic k a) n =
      ((k : ℝ) : ℂ) * taylorCoeffZero (blaschkeInvol a) n := by
  change taylorCoeffZero (fun z ↦ (k : ℂ) * (blaschkeInvol a z - (a : ℂ))) n = _
  rw [taylorCoeffZero_const_mul]
  change (k : ℂ) * taylorCoeffZero (blaschkeInvol a - fun _ ↦ (a : ℂ)) n = _
  rw [taylorCoeffZero_sub (differentiableOn_blaschkeInvol ha) (differentiableOn_const (a : ℂ)) n,
    taylorCoeffZero_const_of_ne_zero (a : ℂ) (Nat.pos_iff_ne_zero.mp hn), sub_zero]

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

private lemma isKQuasiconformalHarmonicOn_blaschkePair {K a : ℝ} (hK : 1 ≤ K) (ha : |a| < 1) :
    IsKQuasiconformalHarmonicOn K
      (fun z ↦ blaschkeInvol a z + conj (blaschkeCoanalytic (beltramiEccentricity K) a z))
      (ball (0 : ℂ) 1) := by
  have hh_an : AnalyticOnNhd ℂ (blaschkeInvol a) (ball (0 : ℂ) 1) :=
    (differentiableOn_blaschkeInvol ha).analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ (blaschkeCoanalytic (beltramiEccentricity K) a) (ball (0 : ℂ) 1) :=
    (differentiableOn_blaschkeCoanalytic (beltramiEccentricity K) ha).analyticOnNhd isOpen_ball
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have ha2_ne : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 - a ^ 2 := by nlinarith [abs_lt.mp ha]
    have hcast : (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hh_an hg_an hK
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hden := one_sub_ofReal_mul_ne_zero ha hz
    rw [(hasDerivAt_blaschkeInvol a hden).deriv]
    exact neg_ne_zero.mpr (div_ne_zero ha2_ne (pow_ne_zero 2 hden))
  · have hd : deriv (blaschkeCoanalytic (beltramiEccentricity K) a) z =
        (beltramiEccentricity K : ℂ) * deriv (blaschkeInvol a) z := by
      have hdiff : DifferentiableAt ℂ (blaschkeInvol a) z := (hh_an z hz).differentiableAt
      have hsub : deriv (fun w : ℂ ↦ blaschkeInvol a w - (a : ℂ)) z = deriv (blaschkeInvol a) z :=
        (hdiff.hasDerivAt.sub_const (a : ℂ)).deriv
      rw [show blaschkeCoanalytic (beltramiEccentricity K) a =
        fun w ↦ (beltramiEccentricity K : ℂ) * (blaschkeInvol a w - (a : ℂ)) from rfl,
        deriv_const_mul_field, hsub]
    rw [hd, norm_mul, Complex.norm_of_nonneg hk_nn]

private lemma tsum_norm_taylorCoeffZero_blaschkeCoanalytic {k a ρ : ℝ}
    (hk : 0 ≤ k) (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero (blaschkeCoanalytic k a) (n + 1)‖ * ρ ^ (n + 1) =
      k * (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have haρ_nn : 0 ≤ a * ρ := mul_nonneg ha0 hρ0
  have haρ_lt : a * ρ < 1 := by nlinarith
  have h1a2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hterm : ∀ n : ℕ,
      ‖taylorCoeffZero (blaschkeCoanalytic k a) (n + 1)‖ * ρ ^ (n + 1) =
        (k * (1 - a ^ 2) * ρ) * (a * ρ) ^ n := fun n ↦ by
    rw [taylorCoeffZero_blaschkeCoanalytic k ha_abs (Nat.succ_pos n), norm_mul,
      Complex.norm_of_nonneg hk, taylorCoeffZero_blaschkeInvol a (Nat.succ_pos n),
      Nat.succ_sub_one, norm_neg, norm_mul, norm_pow,
      Complex.norm_of_nonneg ha0,
      show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg h1a2_nn, mul_pow, pow_succ']
    ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one haρ_nn haρ_lt, div_eq_mul_inv]

private lemma norm_deriv_le_of_isKQuasiconformalHarmonicOn {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖ :=
  ((isKQuasiconformalHarmonicOn_add_conj_iff
    (hh.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc).2.2

private lemma supNorm_ball_pos_of_isKQuasiconformalHarmonicOn {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    0 < BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  have hnn : 0 ≤ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h :=
    BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) h
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    have heq0 : EqOn h 0 (ball (0 : ℂ) 1) :=
      hh.eqOn_zero_of_supNorm_ball_eq_zero h0.symm
    have hnhds : h =ᶠ[𝓝 (0 : ℂ)] 0 :=
      heq0.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hdh0 : deriv h 0 = 0 := by simp [hnhds.deriv_eq]
    have hlt := ((isKQuasiconformalHarmonicOn_add_conj_iff
      (hh.differentiableOn.analyticOnNhd isOpen_ball)
      (hg.analyticOnNhd isOpen_ball)).mp hqc).2.1 0 (mem_ball_self one_pos)
    rw [hdh0, norm_zero] at hlt
    exact (norm_nonneg (deriv g 0)).not_gt hlt
  · exact hpos

end ExtremalHelpers

/-! ### 1. Refined area-augmented Bohr inequality (Theorem 3.6) -/

section RefinedAreaBohr

private lemma refined_area_algebra_bound {a k ρ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hk0 : 0 ≤ k) (hρ0 : 0 ≤ ρ)
    (hρ_le : ρ ≤ 1 / (2 * k + 3)) :
    a + (1 + k) * (1 - a ^ 2) * (ρ / (1 - ρ)) +
      (2 * (k + 1) ^ 2 * (k + 2) ^ 2 / (2 * k + 3) ^ 2) *
        ((1 - a ^ 2) ^ 2 * (ρ ^ 2 / (1 - ρ ^ 2) ^ 2)) ≤ 1 := by
  set ρ₀ : ℝ := 1 / (2 * k + 3)
  have h2k3_pos : 0 < 2 * k + 3 := by linarith
  have hρ₀_pos : 0 < ρ₀ := div_pos one_pos h2k3_pos
  have hρ₀_lt : ρ₀ < 1 := by
    dsimp only [ρ₀]
    rw [div_lt_one h2k3_pos]
    linarith
  have hρ1 : ρ < 1 := hρ_le.trans_lt hρ₀_lt
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ₀_pos : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_lt
  have h1a2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hfrac1 : ρ / (1 - ρ) ≤ ρ₀ / (1 - ρ₀) := by
    rw [div_le_div_iff₀ h1ρ_pos h1ρ₀_pos]
    nlinarith
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1ρ₀2_pos : 0 < 1 - ρ₀ ^ 2 := by nlinarith
  have hfrac2_base : ρ / (1 - ρ ^ 2) ≤ ρ₀ / (1 - ρ₀ ^ 2) := by
    rw [div_le_div_iff₀ h1ρ2_pos h1ρ₀2_pos]
    have hdiff : ρ₀ * (1 - ρ ^ 2) - ρ * (1 - ρ₀ ^ 2) = (ρ₀ - ρ) * (1 + ρ * ρ₀) := by ring
    have hnn : 0 ≤ (ρ₀ - ρ) * (1 + ρ * ρ₀) := mul_nonneg (sub_nonneg.mpr hρ_le) (by positivity)
    linarith
  have hfrac2 : ρ ^ 2 / (1 - ρ ^ 2) ^ 2 ≤ ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2 := by
    rw [← div_pow, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg hρ0 h1ρ2_pos.le) hfrac2_base 2
  have hval1 : (1 + k) * (ρ₀ / (1 - ρ₀)) = 1 / 2 := by
    have hk1 : k + 1 ≠ 0 := by linarith
    have h2k2 : 2 * k + 2 ≠ 0 := by linarith
    have h1sub : 1 - ρ₀ = (2 * k + 2) / (2 * k + 3) := by
      dsimp only [ρ₀]
      field_simp [h2k3_pos.ne']
      ring
    rw [h1sub]
    dsimp only [ρ₀]
    field_simp [h2k3_pos.ne', hk1, h2k2]
    ring
  have hval2 :
      (2 * (k + 1) ^ 2 * (k + 2) ^ 2 / (2 * k + 3) ^ 2) * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) = 1 / 8 := by
    have hk1 : k + 1 ≠ 0 := by linarith
    have hk2 : k + 2 ≠ 0 := by linarith
    have hden_eq : 1 - ρ₀ ^ 2 = 4 * (k + 1) * (k + 2) / (2 * k + 3) ^ 2 := by
      dsimp only [ρ₀]
      field_simp [h2k3_pos.ne']
      ring
    rw [hden_eq]
    dsimp only [ρ₀]
    field_simp [h2k3_pos.ne', hk1, hk2]
    ring
  have hmono1 : (1 + k) * (1 - a ^ 2) * (ρ / (1 - ρ)) ≤ (1 - a ^ 2) / 2 := by
    have hle : (1 + k) * (1 - a ^ 2) * (ρ / (1 - ρ)) ≤
        (1 + k) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) :=
      mul_le_mul_of_nonneg_left hfrac1 (by positivity)
    calc
      (1 + k) * (1 - a ^ 2) * (ρ / (1 - ρ))
          ≤ (1 + k) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) := hle
      _ = (1 - a ^ 2) * ((1 + k) * (ρ₀ / (1 - ρ₀))) := by ring
      _ = (1 - a ^ 2) / 2 := by rw [hval1]; ring
  have hmono2 :
      (2 * (k + 1) ^ 2 * (k + 2) ^ 2 / (2 * k + 3) ^ 2) *
          ((1 - a ^ 2) ^ 2 * (ρ ^ 2 / (1 - ρ ^ 2) ^ 2)) ≤
        (1 - a ^ 2) ^ 2 / 8 := by
    have hcoeff_nn : 0 ≤ 2 * (k + 1) ^ 2 * (k + 2) ^ 2 / (2 * k + 3) ^ 2 := by positivity
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfrac2 (sq_nonneg (1 - a ^ 2))) hcoeff_nn
    calc
      (2 * (k + 1) ^ 2 * (k + 2) ^ 2 / (2 * k + 3) ^ 2) *
          ((1 - a ^ 2) ^ 2 * (ρ ^ 2 / (1 - ρ ^ 2) ^ 2))
          ≤ (2 * (k + 1) ^ 2 * (k + 2) ^ 2 / (2 * k + 3) ^ 2) *
              ((1 - a ^ 2) ^ 2 * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2)) := hle
      _ = (1 - a ^ 2) ^ 2 *
            ((2 * (k + 1) ^ 2 * (k + 2) ^ 2 / (2 * k + 3) ^ 2) * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2)) := by
            ring
      _ = (1 - a ^ 2) ^ 2 / 8 := by rw [hval2]; ring
  have hpoly : 0 ≤ (1 - a) ^ 3 * (3 + a) / 8 := by
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    have h3a : 0 ≤ 3 + a := by linarith
    positivity
  have hid :
      1 - (a + (1 - a ^ 2) / 2 + (1 - a ^ 2) ^ 2 / 8) = (1 - a) ^ 3 * (3 + a) / 8 := by
    ring
  linarith

private lemma beltramiEccentricity_radius_eq {K : ℝ} (hK : 1 ≤ K) :
    1 / (2 * beltramiEccentricity K + 3) = (K + 1) / (5 * K + 1) := by
  have hK1 : K + 1 ≠ 0 := by linarith
  have h5K1 : 5 * K + 1 ≠ 0 := by linarith
  rw [beltramiEccentricity_def]
  field_simp [hK1, h5K1]
  ring

private lemma beltramiEccentricity_areaCoeff_eq {K : ℝ} (hK : 1 ≤ K) :
    2 * (beltramiEccentricity K + 1) ^ 2 * (beltramiEccentricity K + 2) ^ 2 /
        (2 * beltramiEccentricity K + 3) ^ 2 =
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) := by
  have hK1 : K + 1 ≠ 0 := by linarith
  have h5K1 : 5 * K + 1 ≠ 0 := by linarith
  rw [beltramiEccentricity_def]
  field_simp [hK1, h5K1]
  ring

/-- **Normalized refined Bohr-type inequality with subdisk area** (`‖h‖_∞ ≤ 1`): if `h, g` are
holomorphic on `Metric.ball (0 : ℂ) 1` such that `f(z) = h(z) + conj (g z)` is a sense-preserving
`K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1` and
`MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)`, then for every `0 ≤ ρ ≤ (K + 1) / (5 * K + 1)`,
$$\sum_{n=0}^\infty \|a_n\|\,\rho^n
  + \left(\frac{1}{1 + \|h(0)\|} + \frac{\rho}{1 - \rho}\right)
    \sum_{n=1}^\infty \|a_n\|^2\,\rho^{2n}
  + \sum_{n=1}^\infty \|b_n\|\,\rho^n
  + \frac{8 K^2 (3 K + 1)^2}{(5 K + 1)^2 (K + 1)^2}\frac{S_\rho(h)}{\pi} \le 1.$$ -/
theorem refined_bohr_area_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hbd : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (K + 1) / (5 * K + 1)) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (1 / (1 + ‖h 0‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
      (8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
        (subdiskAreaIntegral h ρ / Real.pi) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  set k : ℝ := beltramiEccentricity K
  have hk_nn : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hρ_le' : ρ ≤ 1 / (2 * k + 3) := by
    rwa [beltramiEccentricity_radius_eq hK]
  have hρ1 : ρ < 1 := hρ.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have ha0 : 0 ≤ ‖h 0‖ := norm_nonneg _
  have ha1 : ‖h 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hbd (mem_ball_self one_pos))
  have hsplit :
      (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) =
        ‖h 0‖ + ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1) := by
    rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh hρ0 hρ1).tsum_eq_zero_add,
      pow_zero, mul_one, taylorCoeffZero_zero]
  have htail :
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1)) +
        (1 / (1 + ‖h 0‖) + ρ / (1 - ρ)) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤
        (1 - ‖h 0‖ ^ 2) * ρ / (1 - ρ) :=
    refined_bohr_tail_one_le hh hbd hρ0 hρ1
  have hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖ :=
    norm_deriv_le_of_isKQuasiconformalHarmonicOn hh hg hqc
  have hg_sum :
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) ≤
        k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) :=
    tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le hh hbd hg hk_nn hdom hρ0 hρ1
  have harea :
      subdiskAreaIntegral h ρ / Real.pi ≤ (1 - ‖h 0‖ ^ 2) ^ 2 * (ρ ^ 2 / (1 - ρ ^ 2) ^ 2) :=
    subdiskAreaIntegral_div_pi_le hh hbd hρ0 hρ1
  have hlam_nn : 0 ≤ 8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) := by
    positivity
  have harea_mul := mul_le_mul_of_nonneg_left harea hlam_nn
  have hbound := refined_area_algebra_bound ha0 ha1 hk_nn hρ0 hρ_le'
  rw [beltramiEccentricity_areaCoeff_eq hK] at hbound
  have hcomb :
      ‖h 0‖ + (1 - ‖h 0‖ ^ 2) * ρ / (1 - ρ) + k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) =
        ‖h 0‖ + (1 + k) * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) := by
    ring
  linarith

/-- **Scale-invariant $H^\infty$ refined Bohr-type inequality with subdisk area**: if `h` belongs to
$H^\infty(B(0, 1))$ with `M = BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h`, `g` is
holomorphic on `Metric.ball (0 : ℂ) 1`, and `f(z) = h(z) + conj (g z)` is a sense-preserving
`K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1`, then for every
`0 ≤ ρ ≤ (K + 1) / (5 * K + 1)`,
$$\sum_{n=0}^\infty \|a_n\|\,\rho^n
  + \left(\frac{1}{1 + \|h(0)\| / M} + \frac{\rho}{1 - \rho}\right)
    \frac{\sum_{n=1}^\infty \|a_n\|^2\,\rho^{2n}}{M}
  + \sum_{n=1}^\infty \|b_n\|\,\rho^n
  + \frac{8 K^2 (3 K + 1)^2}{(5 K + 1)^2 (K + 1)^2} \frac{S_\rho(h)}{\pi M} \le M.$$ -/
theorem refined_bohr_area_le_supNorm {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (K + 1) / (5 * K + 1)) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (1 / (1 + ‖h 0‖ / BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h) + ρ / (1 - ρ)) *
        ((∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) /
          BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
      (8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
        (subdiskAreaIntegral h ρ /
          (Real.pi * BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h)) ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h
  have hM_pos : 0 < M := supNorm_ball_pos_of_isKQuasiconformalHarmonicOn hh hg hqc
  have hM_ne : M ≠ 0 := hM_pos.ne'
  let h₁ : ℂ → ℂ := fun z ↦ h z / (M : ℂ)
  let g₁ : ℂ → ℂ := fun z ↦ g z / (M : ℂ)
  have hh₁ : DifferentiableOn ℂ h₁ (ball (0 : ℂ) 1) := hh.differentiableOn_div_supNorm
  have hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := hg.div_const (M : ℂ)
  have hbd₁ : MapsTo h₁ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := hh.mapsTo_closedBall_div_supNorm
  have hqc₁ : IsKQuasiconformalHarmonicOn K (fun z ↦ h₁ z + conj (g₁ z)) (ball (0 : ℂ) 1) := by
    rw [isKQuasiconformalHarmonicOn_add_conj_iff
      (hh₁.analyticOnNhd isOpen_ball) (hg₁.analyticOnNhd isOpen_ball)]
    obtain ⟨hK, hsp, hle⟩ := (isKQuasiconformalHarmonicOn_add_conj_iff
      (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc
    have hdh₁ : ∀ z ∈ ball (0 : ℂ) 1, deriv h₁ z = deriv h z / (M : ℂ) := fun z hz ↦
      ((hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const
        (M : ℂ)).deriv
    have hdg₁ : ∀ z ∈ ball (0 : ℂ) 1, deriv g₁ z = deriv g z / (M : ℂ) := fun z hz ↦
      ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const (M : ℂ)).deriv
    refine ⟨hK, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hdg₁ z hz, hdh₁ z hz, norm_div, norm_div, Complex.norm_of_nonneg hM_pos.le]
      exact div_lt_div_of_pos_right (hsp z hz) hM_pos
    · rw [hdg₁ z hz, hdh₁ z hz, norm_div, norm_div, Complex.norm_of_nonneg hM_pos.le,
        mul_div_assoc']
      exact div_le_div_of_nonneg_right (hle z hz) hM_pos.le
  have hnorm := refined_bohr_area_le_one hh₁ hg₁ hqc₁ hbd₁ hρ0 hρ
  have hnormM : ‖(M : ℂ)‖ = M := Complex.norm_of_nonneg hM_pos.le
  have h1 :
      M * ∑' n : ℕ, ‖taylorCoeffZero h₁ n‖ * ρ ^ n =
        ∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n := by
    rw [← tsum_mul_left]
    congr 1 with n
    simp only [h₁, taylorCoeffZero_div_const, norm_div, hnormM]
    field_simp [hM_ne]
  have h2 :
      M * ((1 / (1 + ‖h₁ 0‖) + ρ / (1 - ρ)) *
          ∑' n : ℕ, ‖taylorCoeffZero h₁ (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) =
        (1 / (1 + ‖h 0‖ / M) + ρ / (1 - ρ)) *
          ((∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) / M) := by
    have h0 : ‖h₁ 0‖ = ‖h 0‖ / M := by
      rw [show h₁ 0 = h 0 / (M : ℂ) from rfl, norm_div, hnormM]
    have hsum :
        ∑' n : ℕ, ‖taylorCoeffZero h₁ (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) =
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) / M ^ 2 := by
      rw [← tsum_div_const]
      congr 1 with n
      simp only [h₁, taylorCoeffZero_div_const, norm_div, hnormM, div_pow]
      ring
    rw [h0, hsum]
    field_simp [hM_ne]
  have h3 :
      M * ∑' n : ℕ, ‖taylorCoeffZero g₁ (n + 1)‖ * ρ ^ (n + 1) =
        ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1) := by
    rw [← tsum_mul_left]
    congr 1 with n
    simp only [g₁, taylorCoeffZero_div_const, norm_div, hnormM]
    field_simp [hM_ne]
  have h4 :
      M * ((8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
          (subdiskAreaIntegral h₁ ρ / Real.pi)) =
        (8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
          (subdiskAreaIntegral h ρ / (Real.pi * M)) := by
    have ha : subdiskAreaIntegral h₁ ρ = subdiskAreaIntegral h ρ / M ^ 2 := by
      simp only [h₁, subdiskAreaIntegral_div_const, hnormM]
    rw [ha]
    field_simp [hM_ne, Real.pi_ne_zero]
  have hmul := mul_le_mul_of_nonneg_left hnorm hM_pos.le
  rw [mul_one, mul_add, mul_add, mul_add, h1, h2, h3, h4] at hmul
  exact hmul

/-- **Sharpness of radius `(K + 1) / (5 * K + 1)` in
`Papers.arxiv_2411_03352.refined_bohr_area_le_one`**: for
every `1 ≤ K` and `ρ ∈ Set.Ioo ((K + 1) / (5 * K + 1)) 1`, there exist holomorphic `h, g` on
`Metric.ball (0 : ℂ) 1` satisfying all hypotheses of
`Papers.arxiv_2411_03352.refined_bohr_area_le_one` with
`g 0 = 0` for which the area-augmented refined Bohr sum strictly exceeds `1`. -/
theorem exists_refined_bohr_area_gt_one {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ : ρ ∈ Ioo ((K + 1) / (5 * K + 1)) 1) :
    ∃ h g : ℂ → ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      g 0 = 0 ∧
      1 < (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
        (1 / (1 + ‖h 0‖) + ρ / (1 - ρ)) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
        (8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
          (subdiskAreaIntegral h ρ / Real.pi) := by
  set k : ℝ := beltramiEccentricity K
  set lam : ℝ := 8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)
  have hK1_pos : 0 < K + 1 := by linarith
  have h5K1_pos : 0 < 5 * K + 1 := by linarith
  have hρ_pos : 0 < ρ := (div_pos hK1_pos h5K1_pos).trans hρ.1
  have hρ1 : ρ < 1 := hρ.2
  have hk_nn : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  let G : ℝ → ℝ := fun a ↦
    (1 + a) * ρ / (1 - ρ) + k * (1 + a) * ρ / (1 - a * ρ) +
      lam * (1 - a ^ 2) * (1 + a) * ρ ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 - 1
  have h1ρ_ne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  have h1ρ2_ne : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hG_cont : ContinuousAt G 1 := by
    dsimp only [G]
    fun_prop (disch := simp [h1ρ_ne, h1ρ2_ne])
  have hG1_val : G 1 = 2 * (1 + k) * ρ / (1 - ρ) - 1 := by
    dsimp only [G]
    simp only [one_add_one_eq_two, one_mul, one_pow, sub_self, zero_mul, mul_zero, zero_div,
      add_zero]
    ring
  have hG1_eq : G 1 = ((5 * K + 1) * ρ - (K + 1)) / ((K + 1) * (1 - ρ)) := by
    rw [hG1_val]
    have hk_eq : k = (K - 1) / (K + 1) := beltramiEccentricity_def K
    rw [hk_eq]
    field_simp [hK1_pos.ne', h1ρ_ne]
    ring
  have hG1_pos : 0 < G 1 := by
    rw [hG1_eq]
    have hnum : 0 < (5 * K + 1) * ρ - (K + 1) := by
      have := (div_lt_iff₀ h5K1_pos).mp hρ.1
      linarith
    exact div_pos hnum (mul_pos hK1_pos (sub_pos.mpr hρ1))
  have hnhds : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < G a :=
    (hG_cont.continuousWithinAt (s := Iio 1)).tendsto.eventually (lt_mem_nhds hG1_pos)
  obtain ⟨a, hGa_pos, ha_mem⟩ := (hnhds.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha0 : 0 < a := ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  refine ⟨blaschkeInvol a, blaschkeCoanalytic k a,
    differentiableOn_blaschkeInvol ha_abs, differentiableOn_blaschkeCoanalytic k ha_abs,
    isKQuasiconformalHarmonicOn_blaschkePair hK ha_abs, mapsTo_closedBall_blaschkeInvol ha_abs,
    blaschkeCoanalytic_zero k a, ?_⟩
  have hsplit :
      (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) n‖ * ρ ^ n) =
        ‖blaschkeInvol a 0‖ +
          ∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ρ ^ (n + 1) := by
    rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg
      (differentiableOn_blaschkeInvol ha_abs) hρ_pos.le hρ1).tsum_eq_zero_add,
      pow_zero, mul_one, taylorCoeffZero_zero]
  have htail := refined_bohr_tail_one_blaschkeInvol_eq ha_abs hρ_pos.le hρ1
  have h0_norm : ‖blaschkeInvol a 0‖ = a := by
    rw [blaschkeInvol_zero_right, Complex.norm_of_nonneg ha0.le]
  rw [h0_norm] at htail
  have hg_eval := tsum_norm_taylorCoeffZero_blaschkeCoanalytic hk_nn ha0.le ha1 hρ_pos.le hρ1
  have harea := subdiskAreaIntegral_blaschkeInvol_div_pi ha_abs hρ_pos.le hρ1
  have hlhs_eq :
      (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) n‖ * ρ ^ n) +
          (1 / (1 + ‖blaschkeInvol a 0‖) + ρ / (1 - ρ)) *
            (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) +
          (∑' n : ℕ, ‖taylorCoeffZero (blaschkeCoanalytic k a) (n + 1)‖ * ρ ^ (n + 1)) +
          lam * (subdiskAreaIntegral (blaschkeInvol a) ρ / Real.pi) =
        1 + (1 - a) * G a := by
    rw [h0_norm]
    dsimp only [G]
    linear_combination hsplit + htail + hg_eval + lam * harea + h0_norm
  rw [hlhs_eq]
  have hprod : 0 < (1 - a) * G a := mul_pos (sub_pos.mpr ha1) hGa_pos
  linarith

/-- **Sharpness of the conformal area constant `8 / 9` at `K = 1` and `ρ = 1 / 3`**: for every
`8 / 9 < lam`, there exists a conformal (`1`-quasiconformal) unit-disk pair `(h, 0)` whose
area-augmented refined Bohr sum with weight `lam` at `ρ = 1 / 3` strictly exceeds `1`. -/
theorem exists_refined_bohr_area_conformal_gt_one_of_gt_coeff {lam : ℝ} (hlam : 8 / 9 < lam) :
    ∃ h g : ℂ → ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn 1 (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      g 0 = 0 ∧
      1 < (∑' n : ℕ, ‖taylorCoeffZero h n‖ * (1 / 3 : ℝ) ^ n) +
        (1 / (1 + ‖h 0‖) + (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ))) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1))) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1)) +
        lam * (subdiskAreaIntegral h (1 / 3) / Real.pi) := by
  let H : ℝ → ℝ := fun a ↦ 9 * lam * (1 + a) ^ 2 / (9 - a ^ 2) ^ 2 - 1 / 2
  have hH_cont : ContinuousAt H 1 := by
    dsimp only [H]
    fun_prop (disch := norm_num)
  have hH1_pos : 0 < H 1 := by
    dsimp only [H]
    linarith
  have hnhds : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < H a :=
    (hH_cont.continuousWithinAt (s := Iio 1)).tendsto.eventually (lt_mem_nhds hH1_pos)
  obtain ⟨a, hHa_pos, ha_mem⟩ := (hnhds.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha0 : 0 < a := ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have hqc : IsKQuasiconformalHarmonicOn 1
      (fun z ↦ blaschkeInvol a z + conj ((0 : ℂ → ℂ) z)) (ball (0 : ℂ) 1) := by
    simpa [blaschkeCoanalytic, beltramiEccentricity_one] using
      isKQuasiconformalHarmonicOn_blaschkePair (K := 1) le_rfl ha_abs
  refine ⟨blaschkeInvol a, 0, differentiableOn_blaschkeInvol ha_abs, differentiableOn_const 0,
    hqc, mapsTo_closedBall_blaschkeInvol ha_abs, rfl, ?_⟩
  have hsplit :
      (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) n‖ * (1 / 3 : ℝ) ^ n) =
        ‖blaschkeInvol a 0‖ +
          ∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1) := by
    rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg
      (differentiableOn_blaschkeInvol ha_abs) (by norm_num) (by norm_num)).tsum_eq_zero_add,
      pow_zero, mul_one, taylorCoeffZero_zero]
  have htail := refined_bohr_tail_one_blaschkeInvol_eq ha_abs (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)
  have h0_norm : ‖blaschkeInvol a 0‖ = a := by
    rw [blaschkeInvol_zero_right, Complex.norm_of_nonneg ha0.le]
  rw [h0_norm] at htail
  have harea := subdiskAreaIntegral_blaschkeInvol_div_pi ha_abs (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)
  have hg_zero : (∑' n : ℕ, ‖taylorCoeffZero (0 : ℂ → ℂ) (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1)) = 0 := by
    simp
  have hlhs_eq :
      (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) n‖ * (1 / 3 : ℝ) ^ n) +
          (1 / (1 + ‖blaschkeInvol a 0‖) + (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ))) *
            (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 *
              (1 / 3 : ℝ) ^ (2 * (n + 1))) +
          (∑' n : ℕ, ‖taylorCoeffZero (0 : ℂ → ℂ) (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1)) +
          lam * (subdiskAreaIntegral (blaschkeInvol a) (1 / 3) / Real.pi) =
        1 + (1 - a) ^ 2 * H a := by
    rw [h0_norm]
    have hrew :
        (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) n‖ * (1 / 3 : ℝ) ^ n) +
            (1 / (1 + a) + (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ))) *
              (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 *
                (1 / 3 : ℝ) ^ (2 * (n + 1))) +
            (∑' n : ℕ, ‖taylorCoeffZero (0 : ℂ → ℂ) (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1)) +
            lam * (subdiskAreaIntegral (blaschkeInvol a) (1 / 3) / Real.pi) =
          a + (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - 1 / 3) +
            lam * ((1 - a ^ 2) ^ 2 * (1 / 3 : ℝ) ^ 2 / (1 - a ^ 2 * (1 / 3 : ℝ) ^ 2) ^ 2) := by
      linear_combination hsplit + htail + h0_norm + hg_zero + lam * harea
    rw [hrew]
    dsimp only [H]
    have h9a2 : 9 - a ^ 2 ≠ 0 := by nlinarith
    have hden : 1 - a ^ 2 * (1 / 3 : ℝ) ^ 2 = (9 - a ^ 2) / 9 := by ring
    rw [hden]
    field_simp [h9a2]
    ring
  rw [hlhs_eq]
  have hprod : 0 < (1 - a) ^ 2 * H a := mul_pos (sq_pos_of_pos (sub_pos.mpr ha1)) hHa_pos
  linarith

/-- **Counterexample to the unrescaled $H^\infty$ area-augmented Bohr inequality**: for `K = 1`,
`ρ = 1 / 3`, `h(z) = 10 z`, and `g = 0`, the unrescaled area-augmented refined Bohr sum strictly
exceeds `BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h` (see `Source discrepancies`). -/
theorem exists_unrescaled_refined_bohr_area_gt_supNorm :
    ∃ h g : ℂ → ℂ,
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn 1 (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      g 0 = 0 ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h <
        (∑' n : ℕ, ‖taylorCoeffZero h n‖ * (1 / 3 : ℝ) ^ n) +
          (1 / (1 + ‖h 0‖) + (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ))) *
            (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1))) +
          (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1)) +
          (8 * (1 : ℝ) ^ 2 * (3 * 1 + 1) ^ 2 / ((5 * 1 + 1) ^ 2 * (1 + 1) ^ 2)) *
            (subdiskAreaIntegral h (1 / 3) / Real.pi) := by
  let h : ℂ → ℂ := fun z ↦ (10 : ℂ) * z
  have hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h :=
    (isBoundedHolomorphicOn_id_ball.smul (10 : ℂ)).congr fun _ _ ↦ rfl
  have hqc :
      IsKQuasiconformalHarmonicOn 1 (fun z ↦ h z + conj ((0 : ℂ → ℂ) z)) (ball (0 : ℂ) 1) := by
    refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero
      (hh.differentiableOn.analyticOnNhd isOpen_ball) analyticOnNhd_const le_rfl
      (fun z _ ↦ ?_) (fun z _ ↦ by simp [beltramiEccentricity_one])
    have hd : deriv h z = (10 : ℂ) := by
      simp [h]
    rw [hd]
    norm_num
  have hsup_le : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h ≤ 10 := by
    refine BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le (by norm_num) fun z hz ↦ ?_
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    calc
      ‖h z‖ = 10 * ‖z‖ := by simp [h]
      _ ≤ 10 * 1 := mul_le_mul_of_nonneg_left hz1 (by norm_num)
      _ = 10 := mul_one 10
  have hcoeff : ∀ n : ℕ, taylorCoeffZero h n = if n = 1 then (10 : ℂ) else 0 := fun n ↦ by
    have hpow : h = fun z ↦ (10 : ℂ) * z ^ 1 := funext fun z ↦ by simp [h]
    rw [hpow, taylorCoeffZero_const_mul, taylorCoeffZero_pow 1 n]
    split_ifs <;> simp
  have hlin : ∑' n : ℕ, ‖taylorCoeffZero h n‖ * (1 / 3 : ℝ) ^ n = 10 / 3 := by
    rw [tsum_eq_single 1 (fun n hn ↦ by simp [hcoeff n, hn]), hcoeff 1]
    norm_num
  have hquad :
      ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1)) = 100 / 9 := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hcoeff (n + 1), hn]), hcoeff 1]
    norm_num
  have harea_nn : 0 ≤ subdiskAreaIntegral h (1 / 3) := subdiskAreaIntegral_nonneg h (1 / 3)
  have h0 : h 0 = 0 := by simp [h]
  refine ⟨h, 0, hh, differentiableOn_const 0, hqc, rfl, ?_⟩
  rw [hlin, hquad, h0, norm_zero]
  have hg_zero : (∑' n : ℕ, ‖taylorCoeffZero (0 : ℂ → ℂ) (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1)) = 0 := by
    simp
  rw [hg_zero]
  have harea_term :
      0 ≤ (8 * (1 : ℝ) ^ 2 * (3 * 1 + 1) ^ 2 / ((5 * 1 + 1) ^ 2 * (1 + 1) ^ 2)) *
        (subdiskAreaIntegral h (1 / 3) / Real.pi) := by
    positivity
  linarith

end RefinedAreaBohr

/-! ### 2. Refined Bohr–Rogosinski inequality for `p ∈ (0, 2]` (Theorem 3.7) -/

section RefinedBohrRogosinski

/-- Characteristic function for the sharp refined Bohr–Rogosinski radius of sense-preserving
`K`-quasiconformal harmonic mappings with exponent `p`:
$$P_{K,p}(\rho) = p (1 - \rho)^2 - \frac{4 K}{K + 1}\rho(1 + \rho).$$ -/
noncomputable def refinedBohrRogosinskiEq (K p ρ : ℝ) : ℝ :=
  p * (1 - ρ) ^ 2 - (4 * K / (K + 1)) * ρ * (1 + ρ)

/-- Function-level unfolding of `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq`. -/
theorem refinedBohrRogosinskiEq_def (K p : ℝ) :
    refinedBohrRogosinskiEq K p =
      fun ρ : ℝ ↦ p * (1 - ρ) ^ 2 - (4 * K / (K + 1)) * ρ * (1 + ρ) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq`. -/
@[simp, grind =]
theorem refinedBohrRogosinskiEq_apply (K p ρ : ℝ) :
    refinedBohrRogosinskiEq K p ρ =
      p * (1 - ρ) ^ 2 - (4 * K / (K + 1)) * ρ * (1 + ρ) :=
  rfl

/-- Evaluation at `ρ = 0`: `refinedBohrRogosinskiEq K p 0 = p`. -/
theorem refinedBohrRogosinskiEq_zero (K p : ℝ) :
    refinedBohrRogosinskiEq K p 0 = p := by
  simp [refinedBohrRogosinskiEq_apply]

/-- For `1 ≤ K` and `0 < p`, `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq K p` is strictly
decreasing on
`[0, 1]`. -/
theorem strictAntiOn_refinedBohrRogosinskiEq {K p : ℝ} (hK : 1 ≤ K) (hp : 0 < p) :
    StrictAntiOn (refinedBohrRogosinskiEq K p) (Icc 0 1) := by
  intro x hx y hy hxy
  have hsq : (1 - y) ^ 2 < (1 - x) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hy.2) two_ne_zero
  have hprod : x * (1 + x) < y * (1 + y) := by nlinarith [hx.1, hy.1]
  have hK_pos : 0 < 4 * K / (K + 1) := by positivity
  simp only [refinedBohrRogosinskiEq_apply]
  nlinarith

/-- For `1 ≤ K` and `0 < p`, `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq K p` has a unique
root in `(0, 1)`.
-/
theorem existsUnique_root_refinedBohrRogosinskiEq {K p : ℝ} (hK : 1 ≤ K) (hp : 0 < p) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo (0 : ℝ) 1 ∧ refinedBohrRogosinskiEq K p ρ₀ = 0 := by
  have hanti := strictAntiOn_refinedBohrRogosinskiEq hK hp
  have hcont : ContinuousOn (fun ρ ↦ -refinedBohrRogosinskiEq K p ρ) (Icc 0 1) := by
    rw [refinedBohrRogosinskiEq_def]
    fun_prop
  have h0 : -refinedBohrRogosinskiEq K p 0 = -p := by simp
  have h1 : -refinedBohrRogosinskiEq K p 1 = 8 * K / (K + 1) := by
    simp [refinedBohrRogosinskiEq_apply]
    ring
  have hK_pos : 0 < 8 * K / (K + 1) := by positivity
  have hmem : (0 : ℝ) ∈ Icc (-refinedBohrRogosinskiEq K p 0) (-refinedBohrRogosinskiEq K p 1) := by
    constructor <;> linarith
  obtain ⟨ρ₀, hρ₀_Icc, hρ₀_neg⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont hmem
  have hρ₀_eq : refinedBohrRogosinskiEq K p ρ₀ = 0 := neg_eq_zero.mp hρ₀_neg
  have hρ₀_pos : 0 < ρ₀ := by
    rcases hρ₀_Icc.1.eq_or_lt with rfl | hlt
    · rw [refinedBohrRogosinskiEq_zero] at hρ₀_eq
      linarith
    · exact hlt
  have hρ₀_lt : ρ₀ < 1 := by
    rcases hρ₀_Icc.2.eq_or_lt with rfl | hlt
    · have : -refinedBohrRogosinskiEq K p 1 = 0 := hρ₀_neg
      linarith
    · exact hlt
  refine ⟨ρ₀, ⟨⟨hρ₀_pos, hρ₀_lt⟩, hρ₀_eq⟩, ?_⟩
  rintro ρ ⟨hρ_Ioo, hρ_eq⟩
  exact hanti.injOn (Ioo_subset_Icc_self hρ_Ioo) (Ioo_subset_Icc_self ⟨hρ₀_pos, hρ₀_lt⟩)
    (hρ_eq.trans hρ₀_eq.symm)

/-- The sharp refined Bohr–Rogosinski radius `ρ₀ ∈ (0, 1)` for `1 ≤ K` and `0 < p`, defined as
the unique root of `Papers.arxiv_2411_03352.refinedBohrRogosinskiEq K p ρ = 0` in `(0, 1)` (and
`0` outside the
valid parameter range). -/
noncomputable def refinedBohrRogosinskiRadius (K p : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ K ∧ 0 < p then (existsUnique_root_refinedBohrRogosinskiEq h.1 h.2).exists.choose
    else 0

/-- For `1 ≤ K` and `0 < p`, `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p ∈ Set.Ioo (0
: ℝ) 1`. -/
theorem refinedBohrRogosinskiRadius_mem_Ioo {K p : ℝ} (hK : 1 ≤ K) (hp : 0 < p) :
    refinedBohrRogosinskiRadius K p ∈ Ioo (0 : ℝ) 1 := by
  classical
  have h : 1 ≤ K ∧ 0 < p := ⟨hK, hp⟩
  rw [refinedBohrRogosinskiRadius, dite_eq_left h]
  exact ((existsUnique_root_refinedBohrRogosinskiEq h.1 h.2).exists.choose_spec).1

/-- For `1 ≤ K` and `0 < p`, `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p` is a root
of
`Papers.arxiv_2411_03352.refinedBohrRogosinskiEq K p`. -/
theorem refinedBohrRogosinskiEq_refinedBohrRogosinskiRadius {K p : ℝ} (hK : 1 ≤ K) (hp : 0 < p) :
    refinedBohrRogosinskiEq K p (refinedBohrRogosinskiRadius K p) = 0 := by
  classical
  have h : 1 ≤ K ∧ 0 < p := ⟨hK, hp⟩
  rw [refinedBohrRogosinskiRadius, dite_eq_left h]
  exact ((existsUnique_root_refinedBohrRogosinskiEq h.1 h.2).exists.choose_spec).2

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p`: any
root of
`Papers.arxiv_2411_03352.refinedBohrRogosinskiEq K p` in `(0, 1)` equals
`Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p`.
-/
theorem refinedBohrRogosinskiRadius_unique {K p ρ : ℝ} (hK : 1 ≤ K) (hp : 0 < p)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (heq : refinedBohrRogosinskiEq K p ρ = 0) :
    ρ = refinedBohrRogosinskiRadius K p :=
  (existsUnique_root_refinedBohrRogosinskiEq hK hp).unique ⟨hρ, heq⟩
    ⟨refinedBohrRogosinskiRadius_mem_Ioo hK hp,
      refinedBohrRogosinskiEq_refinedBohrRogosinskiRadius hK hp⟩

/-- For `1 ≤ K`, `0 < p`, and `0 ≤ ρ ≤ refinedBohrRogosinskiRadius K p`,
`0 ≤ Papers.arxiv_2411_03352.refinedBohrRogosinskiEq K p ρ`. -/
theorem refinedBohrRogosinskiEq_nonneg_of_le {K p ρ : ℝ} (hK : 1 ≤ K) (hp : 0 < p)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ refinedBohrRogosinskiRadius K p) :
    0 ≤ refinedBohrRogosinskiEq K p ρ := by
  have hrad := refinedBohrRogosinskiRadius_mem_Ioo hK hp
  rw [← refinedBohrRogosinskiEq_refinedBohrRogosinskiRadius hK hp]
  exact (strictAntiOn_refinedBohrRogosinskiEq hK hp).antitoneOn
    ⟨hρ0, (hρ.trans_lt hrad.2).le⟩ ⟨hrad.1.le, hrad.2.le⟩ hρ

/-- For `1 ≤ K`, `0 < p`, and `refinedBohrRogosinskiRadius K p < ρ ≤ 1`,
`Papers.arxiv_2411_03352.refinedBohrRogosinskiEq K p ρ < 0`. -/
theorem refinedBohrRogosinskiEq_neg_of_gt {K p ρ : ℝ} (hK : 1 ≤ K) (hp : 0 < p)
    (hρ_gt : refinedBohrRogosinskiRadius K p < ρ) (hρ1 : ρ ≤ 1) :
    refinedBohrRogosinskiEq K p ρ < 0 := by
  have hrad := refinedBohrRogosinskiRadius_mem_Ioo hK hp
  rw [← refinedBohrRogosinskiEq_refinedBohrRogosinskiRadius hK hp]
  exact strictAntiOn_refinedBohrRogosinskiEq hK hp ⟨hrad.1.le, hrad.2.le⟩
    ⟨(hrad.1.trans hρ_gt).le, hρ1⟩ hρ_gt

private lemma refined_bohr_rogosinski_aux_le_one {k p ρ a : ℝ}
    (hk0 : 0 ≤ k) (hp0 : 0 < p) (hp2 : p ≤ 2) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hcrit : 2 * (k + 1) * ρ * (1 + ρ) ≤ p * (1 - ρ) ^ 2) :
    ((a + ρ) / (1 + a * ρ)) ^ p + (k + 1) * (1 - a ^ 2) * (ρ / (1 - ρ)) ≤ 1 := by
  let G : ℝ → ℝ := fun x ↦
    ((x + ρ) / (1 + x * ρ)) ^ p + (k + 1) * (1 - x ^ 2) * (ρ / (1 - ρ)) - 1
  let G' : ℝ → ℝ := fun x ↦
    p * (1 - ρ ^ 2) * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) -
      2 * x * (k + 1) * (ρ / (1 - ρ))
  have hden_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 + x * ρ := fun x hx ↦ by
    have : 0 ≤ x * ρ := mul_nonneg hx.1 hρ0.le
    linarith
  have hnum_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < x + ρ := fun x hx ↦ by linarith [hx.1]
  have hcont : ContinuousOn G (Icc 0 1) := by
    have hr_cont : ContinuousOn (fun x : ℝ ↦ (x + ρ) / (1 + x * ρ)) (Icc 0 1) :=
      (continuousOn_id.add continuousOn_const).div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        (fun x hx ↦ (hden_pos x hx).ne')
    have hrpow_cont : ContinuousOn (fun x : ℝ ↦ ((x + ρ) / (1 + x * ρ)) ^ p) (Icc 0 1) :=
      hr_cont.rpow continuousOn_const fun x hx ↦
        Or.inl (div_pos (hnum_pos x hx) (hden_pos x hx)).ne'
    have hpoly_cont : ContinuousOn (fun x : ℝ ↦ (k + 1) * (1 - x ^ 2) * (ρ / (1 - ρ)))
        (Icc 0 1) := by
      fun_prop
    exact (hrpow_cont.add hpoly_cont).sub continuousOn_const
  have hderiv : ∀ x ∈ interior (Icc (0 : ℝ) 1), HasDerivWithinAt G (G' x) (interior (Icc 0 1)) x :=
    fun x hx ↦ by
      rw [interior_Icc] at hx
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
      have hxnum : 0 < x + ρ := hnum_pos x hxIcc
      have hxden : 0 < 1 + x * ρ := hden_pos x hxIcc
      have hq_pos : 0 < (x + ρ) / (1 + x * ρ) := div_pos hxnum hxden
      have hq_deriv :
          HasDerivAt (fun t : ℝ ↦ (t + ρ) / (1 + t * ρ)) ((1 - ρ ^ 2) / (1 + x * ρ) ^ 2) x := by
        have hnum : HasDerivAt (fun t : ℝ ↦ t + ρ) 1 x := (hasDerivAt_id x).add_const ρ
        have hden : HasDerivAt (fun t : ℝ ↦ 1 + t * ρ) ρ x := by
          simpa using ((hasDerivAt_id x).mul_const ρ).const_add 1
        refine (hnum.div hden hxden.ne').congr_deriv ?_
        field_simp [hxden.ne']
        ring
      have hrpow_deriv :
          HasDerivAt (fun t : ℝ ↦ ((t + ρ) / (1 + t * ρ)) ^ p)
            (p * ((x + ρ) / (1 + x * ρ)) ^ (p - 1) * ((1 - ρ ^ 2) / (1 + x * ρ) ^ 2)) x :=
        (hq_deriv.rpow_const (p := p) (Or.inl hq_pos.ne')).congr_deriv (by ring)
      have hpoly_deriv :
          HasDerivAt (fun t : ℝ ↦ (k + 1) * (1 - t ^ 2) * (ρ / (1 - ρ)))
            (-(2 * x * (k + 1) * (ρ / (1 - ρ)))) x := by
        have hp2_d : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
          simpa using ((hasDerivAt_pow 2 x).const_sub 1)
        exact ((hp2_d.const_mul (k + 1)).mul_const (ρ / (1 - ρ))).congr_deriv (by ring)
      refine ((hrpow_deriv.add hpoly_deriv).sub_const 1).hasDerivWithinAt.congr_deriv ?_
      have hrpow_split :
          ((x + ρ) / (1 + x * ρ)) ^ (p - 1) / (1 + x * ρ) ^ 2 =
            (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) := by
        rw [div_rpow hxnum.le hxden.le, div_div, ← rpow_natCast (1 + x * ρ) 2,
          ← rpow_add hxden, show p - 1 + (2 : ℕ) = p + 1 by ring]
      dsimp only [G']
      calc
        p * ((x + ρ) / (1 + x * ρ)) ^ (p - 1) * ((1 - ρ ^ 2) / (1 + x * ρ) ^ 2) +
            -(2 * x * (k + 1) * (ρ / (1 - ρ)))
            = p * (1 - ρ ^ 2) * (((x + ρ) / (1 + x * ρ)) ^ (p - 1) / (1 + x * ρ) ^ 2) -
                2 * x * (k + 1) * (ρ / (1 - ρ)) := by ring
        _ = p * (1 - ρ ^ 2) * ((x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1)) -
                2 * x * (k + 1) * (ρ / (1 - ρ)) := by rw [hrpow_split]
        _ = p * (1 - ρ ^ 2) * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) -
                2 * x * (k + 1) * (ρ / (1 - ρ)) := by ring
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hG'_nn : ∀ x ∈ interior (Icc (0 : ℝ) 1), 0 ≤ G' x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hxnum : 0 < x + ρ := hnum_pos x hxIcc
    have hxden : 0 < 1 + x * ρ := hden_pos x hxIcc
    have h1ρ_ge1 : (0 : ℝ) < 1 + ρ := by linarith
    rcases le_or_gt p 1 with hp1 | hp1
    · have hnum_ge : (1 + ρ) ^ (p - 1) ≤ (x + ρ) ^ (p - 1) :=
        rpow_le_rpow_of_nonpos hxnum (by linarith [hx.2]) (by linarith)
      have hden_le : (1 + x * ρ) ^ (p + 1) ≤ (1 + ρ) ^ (p + 1) :=
        rpow_le_rpow hxden.le (by nlinarith [hx.2]) (by linarith)
      have hquot_ge :
          (1 + ρ) ^ (p - 1) / (1 + ρ) ^ (p + 1) ≤ (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) :=
        div_le_div₀ (rpow_nonneg hxnum.le (p - 1)) hnum_ge (rpow_pos_of_pos hxden _) hden_le
      have hpow_simp : (1 + ρ) ^ (p - 1) / (1 + ρ) ^ (p + 1) = ((1 + ρ) ^ 2)⁻¹ := by
        rw [← rpow_sub h1ρ_ge1, show p - 1 - (p + 1) = (-2 : ℤ) by ring, rpow_intCast, zpow_neg]
        norm_cast
      have hfirst : p * (1 - ρ ^ 2) / (1 + ρ) ^ 2 ≤
          p * (1 - ρ ^ 2) * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hquot_ge (mul_nonneg hp0.le h1ρ2_pos.le)
        rw [hpow_simp] at hmul
        linarith [show p * (1 - ρ ^ 2) * ((1 + ρ) ^ 2)⁻¹ = p * (1 - ρ ^ 2) / (1 + ρ) ^ 2 by ring,
          show p * (1 - ρ ^ 2) * ((x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1)) =
            p * (1 - ρ ^ 2) * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) by ring]
      have hsecond : 2 * x * (k + 1) * (ρ / (1 - ρ)) ≤ 2 * (k + 1) * (ρ / (1 - ρ)) := by
        have hnn : 0 ≤ 2 * (k + 1) * (ρ / (1 - ρ)) := by positivity
        nlinarith [hx.2]
      have hdiff_nn : 0 ≤ p * (1 - ρ ^ 2) / (1 + ρ) ^ 2 - 2 * (k + 1) * (ρ / (1 - ρ)) := by
        have hid :
            p * (1 - ρ ^ 2) / (1 + ρ) ^ 2 - 2 * (k + 1) * (ρ / (1 - ρ)) =
              (p * (1 - ρ) ^ 2 - 2 * (k + 1) * ρ * (1 + ρ)) / (1 - ρ ^ 2) := by
          field_simp [h1ρ_ge1.ne', h1ρ_pos.ne', h1ρ2_pos.ne']
          ring
        rw [hid]
        exact div_nonneg (sub_nonneg.mpr hcrit) h1ρ2_pos.le
      dsimp only [G']
      linarith
    · have hx2_le : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hxρ_le : x * ρ ≤ ρ := mul_le_of_le_one_left hρ0.le hx.2.le
      have hratio_ge : x ≤ (x + ρ) / (1 + x * ρ) := by
        rw [le_div_iff₀ hxden]
        nlinarith [hρ0]
      have hpow_ge : x ^ (p - 1) ≤ ((x + ρ) / (1 + x * ρ)) ^ (p - 1) :=
        rpow_le_rpow hx.1.le hratio_ge (by linarith)
      have hfac_ge : 1 ≤ (1 + ρ) ^ 2 / (1 + x * ρ) ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hxden)]
        nlinarith [hxden.le]
      have hG3_ge :
          x ^ (p - 1) ≤ (1 + ρ) ^ 2 * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) := by
        have hmul := one_mul (x ^ (p - 1)) |>.symm.le.trans
          (mul_le_mul hfac_ge hpow_ge (rpow_nonneg hx.1.le _) (by positivity))
        have hid :
            (1 + ρ) ^ 2 / (1 + x * ρ) ^ 2 * ((x + ρ) / (1 + x * ρ)) ^ (p - 1) =
              (1 + ρ) ^ 2 * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) := by
          rw [div_rpow hxnum.le hxden.le, div_mul_div_comm,
            ← rpow_natCast (1 + x * ρ) 2, ← rpow_add hxden, show (2 : ℕ) + (p - 1) = p + 1 by ring]
        exact hmul.trans_eq hid
      have hfirst :
          p * (1 - ρ) / (1 + ρ) * x ^ (p - 1) ≤
            p * (1 - ρ ^ 2) * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) := by
        have hcoeff_nn : 0 ≤ p * (1 - ρ) / (1 + ρ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hG3_ge hcoeff_nn
        have hid :
            p * (1 - ρ) / (1 + ρ) * ((1 + ρ) ^ 2 * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1)) =
              p * (1 - ρ ^ 2) * (x + ρ) ^ (p - 1) / (1 + x * ρ) ^ (p + 1) := by
          field_simp [h1ρ_ge1.ne']
          ring
        exact hmul.trans_eq hid
      have hx_le_pow : x ≤ x ^ (p - 1) := by
        simpa using rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith : p - 1 ≤ 1)
      have hsecond : 2 * x * (k + 1) * (ρ / (1 - ρ)) ≤
          2 * x ^ (p - 1) * (k + 1) * (ρ / (1 - ρ)) := by
        have hnn : 0 ≤ 2 * (k + 1) * (ρ / (1 - ρ)) := by positivity
        nlinarith
      have hdiff_nn :
          0 ≤ p * (1 - ρ) / (1 + ρ) * x ^ (p - 1) - 2 * x ^ (p - 1) * (k + 1) * (ρ / (1 - ρ)) := by
        have hid :
            p * (1 - ρ) / (1 + ρ) * x ^ (p - 1) - 2 * x ^ (p - 1) * (k + 1) * (ρ / (1 - ρ)) =
              x ^ (p - 1) * ((p * (1 - ρ) ^ 2 - 2 * (k + 1) * ρ * (1 + ρ)) / (1 - ρ ^ 2)) := by
          field_simp [h1ρ_ge1.ne', h1ρ_pos.ne', h1ρ2_pos.ne']
          ring
        rw [hid]
        exact mul_nonneg (rpow_nonneg hx.1.le _) (div_nonneg (sub_nonneg.mpr hcrit) h1ρ2_pos.le)
      dsimp only [G']
      linarith
  have hmono : MonotoneOn G (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv hG'_nn
  have hGa_le : G a ≤ G 1 := hmono ⟨ha0, ha1⟩ ⟨zero_le_one, le_rfl⟩ ha1
  have hG1_eq : G 1 = 0 := by
    have h1ρ : 1 + ρ ≠ 0 := by linarith
    dsimp only [G]
    rw [one_mul, div_self h1ρ, one_rpow]
    ring
  rw [hG1_eq] at hGa_le
  dsimp only [G] at hGa_le
  linarith

/-- **Refined Bohr–Rogosinski inequality for `p ∈ (0, 2]`**: if `h, g` are holomorphic on
`Metric.ball (0 : ℂ) 1` such that `f(z) = h(z) + conj (g z)` is a sense-preserving
`K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1` and
`MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)`, then for every `0 < p ≤ 2` and every
`z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ ≤ Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p`,
$$\|h(z)\|^p + \sum_{n=1}^\infty \|a_n\|\,\|z\|^n
  + \left(\frac{1}{1 + \|h(0)\|} + \frac{\|z\|}{1 - \|z\|}\right)
    \sum_{n=1}^\infty \|a_n\|^2\,\|z\|^{2n}
  + \sum_{n=1}^\infty \|b_n\|\,\|z\|^n \le 1.$$ -/
theorem refined_bohr_rogosinski_le_one {K p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hbd : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hρ : ‖z‖ ≤ refinedBohrRogosinskiRadius K p) :
    ‖h z‖ ^ p +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ‖z‖ ^ (n + 1)) +
      (1 / (1 + ‖h 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  rcases eq_or_ne z 0 with rfl | hz_ne
  · simp only [norm_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, tsum_zero, zero_div, add_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or]
    have ha1 : ‖h 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hbd (mem_ball_self one_pos))
    exact Real.rpow_le_one (norm_nonneg _) ha1 hp0.le
  · have hρ_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hρ_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set k : ℝ := beltramiEccentricity K
    have hk_nn : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
    have ha0 : 0 ≤ ‖h 0‖ := norm_nonneg _
    have ha1 : ‖h 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hbd (mem_ball_self one_pos))
    have hpick : ‖h z‖ ≤ (‖h 0‖ + ‖z‖) / (1 + ‖h 0‖ * ‖z‖) := by
      simpa only [add_comm ‖z‖ ‖h 0‖] using
        PaperLib.Complex.norm_le_add_div_one_add_mul hh hbd hz
    have hrpow : ‖h z‖ ^ p ≤ ((‖h 0‖ + ‖z‖) / (1 + ‖h 0‖ * ‖z‖)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hpick hp0.le
    have htail := refined_bohr_tail_one_le hh hbd hρ_pos.le hρ_lt
    have hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ k * ‖deriv h w‖ :=
      norm_deriv_le_of_isKQuasiconformalHarmonicOn hh hg hqc
    have hg_sum :=
      tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le hh hbd hg hk_nn hdom hρ_pos.le hρ_lt
    have heq_nn : 0 ≤ refinedBohrRogosinskiEq K p ‖z‖ :=
      refinedBohrRogosinskiEq_nonneg_of_le hK hp0 hρ_pos.le hρ
    have hk_eq : 2 * (k + 1) = 4 * K / (K + 1) := by
      have hK1 : K + 1 ≠ 0 := by linarith
      dsimp only [k]
      rw [beltramiEccentricity_def]
      field_simp [hK1]
      ring
    have hcrit : 2 * (k + 1) * ‖z‖ * (1 + ‖z‖) ≤ p * (1 - ‖z‖) ^ 2 := by
      simp only [refinedBohrRogosinskiEq_apply] at heq_nn
      rw [hk_eq]
      linarith
    have haux := refined_bohr_rogosinski_aux_le_one hk_nn hp0 hp2 hρ_pos hρ_lt ha0 ha1 hcrit
    have hcomb :
        (1 - ‖h 0‖ ^ 2) * ‖z‖ / (1 - ‖z‖) + k * (1 - ‖h 0‖ ^ 2) * (‖z‖ / (1 - ‖z‖)) =
          (k + 1) * (1 - ‖h 0‖ ^ 2) * (‖z‖ / (1 - ‖z‖)) := by
      ring
    linarith

/-- **Sharpness of `Papers.arxiv_2411_03352.refined_bohr_rogosinski_le_one`**: for every `1 ≤ K`,
`0 < p`,
and `ρ ∈ Set.Ioo (Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p) 1`, there exist
holomorphic `h, g` on
`Metric.ball (0 : ℂ) 1` and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = ρ` satisfying all hypotheses
(`IsKQuasiconformalHarmonicOn K (h + conj g) (ball 0 1)`, `MapsTo h (ball 0 1) (closedBall 0 1)`,
`g 0 = 0`) for which the refined Bohr–Rogosinski sum strictly exceeds `1`. -/
theorem exists_refined_bohr_rogosinski_gt_one {K p ρ : ℝ} (hK : 1 ≤ K) (hp0 : 0 < p)
    (hρ : ρ ∈ Ioo (refinedBohrRogosinskiRadius K p) 1) :
    ∃ h g : ℂ → ℂ, ∃ z : ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      g 0 = 0 ∧
      z ∈ ball (0 : ℂ) 1 ∧ ‖z‖ = ρ ∧
      1 < ‖h z‖ ^ p +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ‖z‖ ^ (n + 1)) +
        (1 / (1 + ‖h 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
  have hrad := refinedBohrRogosinskiRadius_mem_Ioo hK hp0
  have hρ_pos : 0 < ρ := hrad.1.trans hρ.1
  have hρ1 : ρ < 1 := hρ.2
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1pρ_pos : 0 < 1 + ρ := by linarith
  set k : ℝ := beltramiEccentricity K
  have hk_nn : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  let φ : ℝ → ℝ := fun a ↦ ((a + ρ) / (1 + a * ρ)) ^ p
  have hφ1 : φ 1 = 1 := by
    dsimp only [φ]
    rw [one_mul, div_self h1pρ_pos.ne', one_rpow]
  have hφ_deriv : HasDerivAt φ (p * (1 - ρ) / (1 + ρ)) 1 := by
    have hq_deriv :
        HasDerivAt (fun a : ℝ ↦ (a + ρ) / (1 + a * ρ)) ((1 - ρ ^ 2) / (1 + ρ) ^ 2) 1 := by
      have hnum : HasDerivAt (fun a : ℝ ↦ a + ρ) 1 1 := (hasDerivAt_id 1).add_const ρ
      have hden : HasDerivAt (fun a : ℝ ↦ 1 + a * ρ) ρ 1 := by
        simpa using ((hasDerivAt_id 1).mul_const ρ).const_add 1
      refine (hnum.div hden (by linarith)).congr_deriv ?_
      field_simp [h1pρ_pos.ne']
      ring
    have hrpow_deriv := hq_deriv.rpow_const (x := 1) (p := p)
      (Or.inl (by rw [one_mul, div_self h1pρ_pos.ne']; exact one_ne_zero))
    refine hrpow_deriv.congr_deriv ?_
    rw [one_mul, div_self h1pρ_pos.ne', one_rpow]
    field_simp [h1pρ_pos.ne']
    ring
  have hslope : Tendsto (fun a : ℝ ↦ -(slope φ 1 a)) (𝓝[<] 1) (𝓝 (-(p * (1 - ρ) / (1 + ρ)))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
      (nhdsWithin_mono 1 (fun _ hx ↦ ne_of_lt hx))).neg
  let R : ℝ → ℝ := fun a ↦ (1 + a) * ρ / (1 - ρ) + k * (1 + a) * ρ / (1 - a * ρ)
  have hR_cont : ContinuousAt R 1 := by
    dsimp only [R]
    fun_prop (disch := simp [h1ρ_pos.ne'])
  have hR_tend : Tendsto R (𝓝[<] 1) (𝓝 (2 * (1 + k) * ρ / (1 - ρ))) := by
    have hval : R 1 = 2 * (1 + k) * ρ / (1 - ρ) := by
      dsimp only [R]
      simp only [one_add_one_eq_two, one_mul]
      ring
    rw [← hval]
    exact (hR_cont.continuousWithinAt (s := Iio 1)).tendsto
  have hk_eq : 2 * (1 + k) = 4 * K / (K + 1) := by
    have hK1 : K + 1 ≠ 0 := by linarith
    dsimp only [k]
    rw [beltramiEccentricity_def]
    field_simp [hK1]
    ring
  have hlim_pos : 0 < -(p * (1 - ρ) / (1 + ρ)) + 2 * (1 + k) * ρ / (1 - ρ) := by
    have hneg := refinedBohrRogosinskiEq_neg_of_gt hK hp0 hρ.1 hρ.2.le
    have hid :
        -(p * (1 - ρ) / (1 + ρ)) + 2 * (1 + k) * ρ / (1 - ρ) =
          -(refinedBohrRogosinskiEq K p ρ) / ((1 + ρ) * (1 - ρ)) := by
      simp only [refinedBohrRogosinskiEq_apply]
      rw [hk_eq]
      field_simp [h1pρ_pos.ne', h1ρ_pos.ne']
      ring
    rw [hid]
    exact div_pos (neg_pos.mpr hneg) (mul_pos h1pρ_pos h1ρ_pos)
  have hnhds : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < -(slope φ 1 a) + R a :=
    (hslope.add hR_tend).eventually (lt_mem_nhds hlim_pos)
  obtain ⟨a, hGa_pos, ha_mem⟩ := (hnhds.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha0 : 0 < a := ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  refine ⟨blaschkeInvol a, blaschkeCoanalytic k a, -(ρ : ℂ),
    differentiableOn_blaschkeInvol ha_abs, differentiableOn_blaschkeCoanalytic k ha_abs,
    isKQuasiconformalHarmonicOn_blaschkePair hK ha_abs, mapsTo_closedBall_blaschkeInvol ha_abs,
    blaschkeCoanalytic_zero k a, ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hρ_pos.le]
    exact hρ1
  · rw [norm_neg, Complex.norm_of_nonneg hρ_pos.le]
  · have hnorm_z : ‖(-(ρ : ℂ))‖ = ρ := by rw [norm_neg, Complex.norm_of_nonneg hρ_pos.le]
    have hnorm_hz : ‖blaschkeInvol a (-(ρ : ℂ))‖ = (a + ρ) / (1 + a * ρ) := by
      rw [blaschkeInvol_neg_ofReal, Complex.norm_of_nonneg (by positivity)]
    have htail := refined_bohr_tail_one_blaschkeInvol_eq ha_abs hρ_pos.le hρ1
    have h0_norm : ‖blaschkeInvol a 0‖ = a := by
      rw [blaschkeInvol_zero_right, Complex.norm_of_nonneg ha0.le]
    have hg_eval := tsum_norm_taylorCoeffZero_blaschkeCoanalytic hk_nn ha0.le ha1 hρ_pos.le hρ1
    have hslope_eq : -(slope φ 1 a) = (φ a - 1) / (1 - a) := by
      rw [slope_def_field, hφ1]
      have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
      have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1.ne
      field_simp [h1a, ha1']
      ring
    have hlhs_eq :
        ‖blaschkeInvol a (-(ρ : ℂ))‖ ^ p +
            (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ‖(-(ρ : ℂ))‖ ^ (n + 1)) +
            (1 / (1 + ‖blaschkeInvol a 0‖) + ‖(-(ρ : ℂ))‖ / (1 - ‖(-(ρ : ℂ))‖)) *
              (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 *
                ‖(-(ρ : ℂ))‖ ^ (2 * (n + 1))) +
            (∑' n : ℕ, ‖taylorCoeffZero (blaschkeCoanalytic k a) (n + 1)‖ *
              ‖(-(ρ : ℂ))‖ ^ (n + 1)) =
          1 + (1 - a) * (-(slope φ 1 a) + R a) := by
      rw [hnorm_z, hnorm_hz, add_assoc (((a + ρ) / (1 + a * ρ)) ^ p), htail, h0_norm, hg_eval,
        hslope_eq]
      change φ a + (1 - a ^ 2) * ρ / (1 - ρ) + k * (1 - a ^ 2) * ρ / (1 - a * ρ) =
        1 + (1 - a) * ((φ a - 1) / (1 - a) + R a)
      have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
      dsimp only [R]
      field_simp [h1a]
      ring
    rw [hlhs_eq]
    have hprod : 0 < (1 - a) * (-(slope φ 1 a) + R a) := mul_pos (sub_pos.mpr ha1) hGa_pos
    linarith

end RefinedBohrRogosinski

end Papers.arxiv_2411_03352
