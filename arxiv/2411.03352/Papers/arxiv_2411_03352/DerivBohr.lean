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
public import Papers.arxiv_2411_03352.ImprovedBohr

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Derivative-Augmented Bohr Inequalities for $K$-Quasiconformal Harmonic Mappings

This module formalizes the derivative-augmented improved Bohr inequalities for sense-preserving
$K$-quasiconformal and general sense-preserving planar harmonic mappings $f = h + \overline{g}$ on
the open unit disk `Metric.ball (0 : ℂ) 1` with bounded analytic part $h$:

1. **Improved Bohr inequality with $\|h(z)\| + \|h'(z)\| \rho$**:
   sharp radius `Papers.arxiv_2411_03352.derivBohrRadiusOne K` in $(0, \sqrt{2} - 1)$ given as the
   unique root of
   `(1 - ρ) * (ρ ^ 2 + 2 * ρ - 1) + 2 * ρ * (1 + ρ) ^ 2 * (beltramiEccentricity K + ρ) = 0`,
   together with its sharpness witness via the Blaschke harmonic family.
2. **Improved Bohr inequality with $\|h(z)\|^2 + \|h'(z)\| \rho$**:
   sharp radius `Papers.arxiv_2411_03352.derivBohrRadiusTwo K` in $(0, (\sqrt{5} - 1) / 2)$ given
   as the unique root of
   `(1 - ρ) * (1 - ρ ^ 2 - ρ) - ρ * (1 + ρ) ^ 2 * (ρ + beltramiEccentricity K) = 0`,
   together with sharpness.
3. **General sense-preserving harmonic corollaries ($K \to \infty$)**:
   sharp radii `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne` ($\approx 0.1671$,
   unique positive root of $2\rho^4 + 5\rho^3 + 5\rho^2 + 5\rho - 1 = 0$) and
   `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo` ($\approx 0.255508$, unique
   positive root of $\rho^4 + 2\rho^3 + 3\rho^2 + 3\rho - 1 = 0$), proved unconditionally for all
   sense-preserving harmonic mappings, with numerical enclosures and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2411_03352.derivBohrPolyOne`,
  `Papers.arxiv_2411_03352.existsUnique_root_derivBohrPolyOne`,
  `Papers.arxiv_2411_03352.derivBohrRadiusOne`, `Papers.arxiv_2411_03352.deriv_bohr_one_le_one`,
  `Papers.arxiv_2411_03352.exists_deriv_bohr_one_gt_one`.
- `Papers.arxiv_2411_03352.derivBohrPolyTwo`,
  `Papers.arxiv_2411_03352.existsUnique_root_derivBohrPolyTwo`,
  `Papers.arxiv_2411_03352.derivBohrRadiusTwo`, `Papers.arxiv_2411_03352.deriv_bohr_two_le_one`,
  `Papers.arxiv_2411_03352.exists_deriv_bohr_two_gt_one`.
- `Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyOne`,
  `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne`,
  `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne_bounds`,
  `Papers.arxiv_2411_03352.sense_preserving_deriv_bohr_one_le_one`,
  `Papers.arxiv_2411_03352.exists_sense_preserving_deriv_bohr_one_gt_one`.
- `Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyTwo`,
  `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo`,
  `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo_bounds`,
  `Papers.arxiv_2411_03352.sense_preserving_deriv_bohr_two_le_one`,
  `Papers.arxiv_2411_03352.exists_sense_preserving_deriv_bohr_two_gt_one`.

## Source correspondence

In `Biswas-Mandal.tex` (`arXiv:2411.03352v1`):

- `\label{TT1}`: `Papers.arxiv_2411_03352.derivBohrPolyOne`,
  `Papers.arxiv_2411_03352.existsUnique_root_derivBohrPolyOne`,
  `Papers.arxiv_2411_03352.derivBohrRadiusOne`, `Papers.arxiv_2411_03352.deriv_bohr_one_le_one`,
  `Papers.arxiv_2411_03352.exists_deriv_bohr_one_gt_one`.
- `\label{T7}`: `Papers.arxiv_2411_03352.derivBohrPolyTwo`,
  `Papers.arxiv_2411_03352.existsUnique_root_derivBohrPolyTwo`,
  `Papers.arxiv_2411_03352.derivBohrRadiusTwo`, `Papers.arxiv_2411_03352.deriv_bohr_two_le_one`,
  `Papers.arxiv_2411_03352.exists_deriv_bohr_two_gt_one`.
- First corollary after `\label{T7}`: `Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyOne`,
  `Papers.arxiv_2411_03352.existsUnique_root_sensePreservingDerivBohrPolyOne`,
  `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne`,
  `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne_bounds`,
  `Papers.arxiv_2411_03352.sense_preserving_deriv_bohr_one_le_one`,
  `Papers.arxiv_2411_03352.exists_sense_preserving_deriv_bohr_one_gt_one`.
- Second corollary after `\label{T7}`: `Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyTwo`,
  `Papers.arxiv_2411_03352.existsUnique_root_sensePreservingDerivBohrPolyTwo`,
  `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo`,
  `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo_bounds`,
  `Papers.arxiv_2411_03352.sense_preserving_deriv_bohr_two_le_one`,
  `Papers.arxiv_2411_03352.exists_sense_preserving_deriv_bohr_two_gt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03352

open Complex Filter Metric Real Set Topology
open scoped ComplexConjugate

/-! ### 1. Shared derivative and Blaschke helpers -/

section SharedHelpers

private lemma norm_deriv_le_of_isKQuasiconformalHarmonicOn {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖ :=
  ((isKQuasiconformalHarmonicOn_add_conj_iff (hh.analyticOnNhd isOpen_ball)
    (hg.analyticOnNhd isOpen_ball)).mp hqc).2.2

private lemma norm_deriv_le_of_isSensePreservingOn {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ 1 * ‖deriv h z‖ := by
  have hlt := (isSensePreservingOn_add_conj_iff
    (fun z hz ↦ hh.differentiableAt (isOpen_ball.mem_nhds hz))
    (fun z hz ↦ hg.differentiableAt (isOpen_ball.mem_nhds hz))).mp hsp
  exact fun z hz ↦ by rw [one_mul]; exact (hlt z hz).le

private lemma tsum_norm_taylorCoeffZero_shift_le {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (m : ℕ) (hm : 1 ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero h (n + m)‖ * ρ ^ (n + m) ≤
      (1 - ‖h 0‖ ^ 2) * (ρ ^ m / (1 - ρ)) := by
  have hhs_geom : HasSum (fun n : ℕ ↦ (1 - ‖h 0‖ ^ 2) * ρ ^ (n + m))
      ((1 - ‖h 0‖ ^ 2) * (ρ ^ m / (1 - ρ))) := by
    have hg : HasSum (fun n : ℕ ↦ ρ ^ (n + m)) (ρ ^ m / (1 - ρ)) := by
      rw [div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (ρ ^ m)).congr_fun fun n ↦ by
        rw [pow_add, mul_comm]
    exact hg.mul_left (1 - ‖h 0‖ ^ 2)
  have hsum_h := (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh hρ0 hρ1).comp_injective
    (add_left_injective m)
  rw [← hhs_geom.tsum_eq]
  exact hsum_h.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right
    (norm_taylorCoeffZero_le_one_sub_norm_sq hh hmaps (by omega)) (pow_nonneg hρ0 _))
    hhs_geom.summable

private lemma norm_deriv_blaschkeInvol_neg_ofReal {a ρ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) :
    ‖deriv (blaschkeInvol a) (-(ρ : ℂ))‖ = (1 - a ^ 2) / (1 + a * ρ) ^ 2 := by
  have hden_pos : 0 < 1 + a * ρ := by positivity
  have hden_ne : (1 : ℂ) - (a : ℂ) * (-(ρ : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) - (a : ℂ) * (-(ρ : ℂ)) = ((1 + a * ρ : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast hden_pos.ne'
  rw [(hasDerivAt_blaschkeInvol a hden_ne).deriv, norm_neg, norm_div, norm_pow,
    show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - (a : ℂ) * (-(ρ : ℂ)) = ((1 + a * ρ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by nlinarith : 0 ≤ 1 - a ^ 2),
    Complex.norm_of_nonneg hden_pos.le]

private lemma norm_blaschkeInvol_neg_ofReal_eq {a ρ : ℝ} (ha0 : 0 ≤ a) (hρ0 : 0 ≤ ρ) :
    ‖blaschkeInvol a (-(ρ : ℂ))‖ = (a + ρ) / (1 + a * ρ) := by
  rw [blaschkeInvol_neg_ofReal, Complex.norm_of_nonneg (by positivity)]

private lemma eventually_mem_Ioo_zero_one_nhdsWithin :
    ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Ioo (0 : ℝ) 1 :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩

end SharedHelpers

/-! ### 2. Improved Bohr inequality with $\|h(z)\| + \|h'(z)\| \rho$ -/

section DerivBohrOne

/-- Characteristic polynomial
$P_1(K, \rho) = (1 - \rho)(\rho^2 + 2\rho - 1)
  + 2\rho(1 + \rho)^2\left(\frac{K - 1}{K + 1} + \rho\right)$
whose unique root in $(0, \sqrt{2} - 1)$ is the sharp radius for the improved Bohr inequality with
$\|h(z)\| + \|h'(z)\| \rho$. -/
noncomputable def derivBohrPolyOne (K ρ : ℝ) : ℝ :=
  (1 - ρ) * (ρ ^ 2 + 2 * ρ - 1) + 2 * ρ * (1 + ρ) ^ 2 * (beltramiEccentricity K + ρ)

/-- Function-level unfolding of `Papers.arxiv_2411_03352.derivBohrPolyOne`. -/
theorem derivBohrPolyOne_def (K : ℝ) :
    derivBohrPolyOne K = fun ρ : ℝ ↦
      (1 - ρ) * (ρ ^ 2 + 2 * ρ - 1) + 2 * ρ * (1 + ρ) ^ 2 * (beltramiEccentricity K + ρ) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.derivBohrPolyOne`. -/
@[simp, grind =]
theorem derivBohrPolyOne_apply (K ρ : ℝ) :
    derivBohrPolyOne K ρ =
      (1 - ρ) * (ρ ^ 2 + 2 * ρ - 1) + 2 * ρ * (1 + ρ) ^ 2 * (beltramiEccentricity K + ρ) := rfl

private def derivBohrPolyOneParam (k ρ : ℝ) : ℝ :=
  (1 - ρ) * (ρ ^ 2 + 2 * ρ - 1) + 2 * ρ * (1 + ρ) ^ 2 * (k + ρ)

private lemma sqrt_two_sub_one_pos : 0 < Real.sqrt 2 - 1 := by
  have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

private lemma hasDerivAt_derivBohrPolyOneParam (k ρ : ℝ) :
    HasDerivAt (derivBohrPolyOneParam k)
      (3 + 2 * k + 2 * ρ + 8 * k * ρ + 9 * ρ ^ 2 + 6 * k * ρ ^ 2 + 8 * ρ ^ 3) ρ := by
  rw [show derivBohrPolyOneParam k = fun x : ℝ ↦
      -1 + (3 + 2 * k) * x + (1 + 4 * k) * x ^ 2 + (3 + 2 * k) * x ^ 3 + 2 * x ^ 4 from
    funext fun x ↦ by dsimp only [derivBohrPolyOneParam]; ring]
  exact (((((hasDerivAt_const ρ (-1)).add ((hasDerivAt_id ρ).const_mul (3 + 2 * k))).add
    ((hasDerivAt_pow 2 ρ).const_mul (1 + 4 * k))).add
    ((hasDerivAt_pow 3 ρ).const_mul (3 + 2 * k))).add
    ((hasDerivAt_pow 4 ρ).const_mul 2)).congr_deriv (by ring)

private lemma strictMonoOn_derivBohrPolyOneParam {k : ℝ} (hk : 0 ≤ k) :
    StrictMonoOn (derivBohrPolyOneParam k) (Ici (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_derivBohrPolyOneParam k x).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; have hx0 : 0 < x := hx
  rw [(hasDerivAt_derivBohrPolyOneParam k x).deriv]; positivity

private lemma existsUnique_root_derivBohrPolyOneParam {k : ℝ} (hk : 0 ≤ k) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo 0 (Real.sqrt 2 - 1) ∧ derivBohrPolyOneParam k ρ₀ = 0 := by
  have hcont : ContinuousOn (derivBohrPolyOneParam k) (Icc 0 (Real.sqrt 2 - 1)) :=
    fun x _ ↦ (hasDerivAt_derivBohrPolyOneParam k x).continuousAt.continuousWithinAt
  have h0 : derivBohrPolyOneParam k 0 < 0 := by dsimp only [derivBohrPolyOneParam]; norm_num
  have h1 : 0 < derivBohrPolyOneParam k (Real.sqrt 2 - 1) := by
    dsimp only [derivBohrPolyOneParam]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hquad : (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) - 1 = 0 := by nlinarith
    rw [hquad, mul_zero, zero_add]
    have hpos := sqrt_two_sub_one_pos
    positivity
  obtain ⟨ρ₀, hρ₀_Icc, hρ₀_eq⟩ :=
    intermediate_value_Icc sqrt_two_sub_one_pos.le hcont ⟨h0.le, h1.le⟩
  have hρ₀_Ioo : ρ₀ ∈ Ioo 0 (Real.sqrt 2 - 1) :=
    ⟨lt_of_le_of_ne hρ₀_Icc.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hρ₀_Icc.2 (by rintro rfl; linarith)⟩
  exact ⟨ρ₀, ⟨hρ₀_Ioo, hρ₀_eq⟩, fun r ⟨hr_Ioo, hr_eq⟩ ↦
    (strictMonoOn_derivBohrPolyOneParam hk).injOn hr_Ioo.1.le hρ₀_Ioo.1.le
      (hr_eq.trans hρ₀_eq.symm)⟩

/-- Existence and uniqueness of the root `ρ₀ ∈ Ioo 0 (Real.sqrt 2 - 1)` of
`Papers.arxiv_2411_03352.derivBohrPolyOne K ρ = 0` for every `K ≥ 1`. -/
theorem existsUnique_root_derivBohrPolyOne {K : ℝ} (hK : 1 ≤ K) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo 0 (Real.sqrt 2 - 1) ∧ derivBohrPolyOne K ρ₀ = 0 :=
  existsUnique_root_derivBohrPolyOneParam (isBeltramiCoeff_beltramiEccentricity hK).nonneg

/-- The sharp radius $\rho_0(K) \in (0, \sqrt{2} - 1)$ for the improved $K$-quasiconformal harmonic
Bohr inequality with $\|h(z)\| + \|h'(z)\| \rho$, defined as the unique root of
`Papers.arxiv_2411_03352.derivBohrPolyOne K ρ = 0` in $(0, \sqrt{2} - 1)$ (defaulting to `0` for
`K < 1`). -/
noncomputable def derivBohrRadiusOne (K : ℝ) : ℝ :=
  if hK : 1 ≤ K then (existsUnique_root_derivBohrPolyOne hK).exists.choose else 0

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.derivBohrRadiusOne K` lies in `Ioo 0 (Real.sqrt 2 - 1)`.
-/
theorem derivBohrRadiusOne_mem_Ioo {K : ℝ} (hK : 1 ≤ K) :
    derivBohrRadiusOne K ∈ Ioo 0 (Real.sqrt 2 - 1) := by
  rw [derivBohrRadiusOne, dite_eq_left hK]
  exact (existsUnique_root_derivBohrPolyOne hK).exists.choose_spec.1

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.derivBohrRadiusOne K` satisfies `derivBohrPolyOne K _ =
0`. -/
theorem derivBohrPolyOne_derivBohrRadiusOne {K : ℝ} (hK : 1 ≤ K) :
    derivBohrPolyOne K (derivBohrRadiusOne K) = 0 := by
  rw [derivBohrRadiusOne, dite_eq_left hK]
  exact (existsUnique_root_derivBohrPolyOne hK).exists.choose_spec.2

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.derivBohrRadiusOne K`: any
`ρ₀ ∈ Ioo 0 (Real.sqrt 2 - 1)` with `derivBohrPolyOne K ρ₀ = 0` equals `derivBohrRadiusOne K`. -/
theorem derivBohrRadiusOne_unique {K ρ₀ : ℝ} (hK : 1 ≤ K)
    (hρ₀ : ρ₀ ∈ Ioo 0 (Real.sqrt 2 - 1)) (hroot : derivBohrPolyOne K ρ₀ = 0) :
    ρ₀ = derivBohrRadiusOne K :=
  (existsUnique_root_derivBohrPolyOne hK).unique ⟨hρ₀, hroot⟩
    ⟨derivBohrRadiusOne_mem_Ioo hK, derivBohrPolyOne_derivBohrRadiusOne hK⟩

private lemma deriv_bohr_one_core {h g : ℂ → ℂ} {k : ℝ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hk : 0 ≤ k) (hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ k * ‖deriv h w‖)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hρ_sqrt : ‖z‖ ≤ Real.sqrt 2 - 1) (hpoly : derivBohrPolyOneParam k ‖z‖ ≤ 0) :
    ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  set ρ : ℝ := ‖z‖; set a : ℝ := ‖h 0‖
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  have hρ1 : ρ < 1 := mem_ball_zero_iff.mp hz
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hα_le : ρ / (1 - ρ ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by nlinarith : 0 < 1 - ρ ^ 2) two_pos]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have : (ρ + 1) ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hpick : ‖h z‖ ≤ (a + ρ) / (1 + a * ρ) := by
    simpa [a, ρ, add_comm] using PaperLib.Complex.norm_le_add_div_one_add_mul hh hmaps hz
  have hspick := norm_deriv_le_one_sub_norm_sq_div_one_sub_norm_sq hh hmaps hz
  have hx0_le : (a + ρ) / (1 + a * ρ) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hmono_F : ‖h z‖ + (ρ / (1 - ρ ^ 2)) * (1 - ‖h z‖ ^ 2) ≤
      (a + ρ) / (1 + a * ρ) + (ρ / (1 - ρ ^ 2)) * (1 - ((a + ρ) / (1 + a * ρ)) ^ 2) := by
    set x : ℝ := ‖h z‖; set x₀ : ℝ := (a + ρ) / (1 + a * ρ); set α : ℝ := ρ / (1 - ρ ^ 2)
    have hdiff : (x₀ + α * (1 - x₀ ^ 2)) - (x + α * (1 - x ^ 2)) =
        (x₀ - x) * (1 - α * (x₀ + x)) := by ring
    have hα_nn : 0 ≤ α := div_nonneg hρ0 (by nlinarith)
    have hx_nn : 0 ≤ x := norm_nonneg _
    linarith [hdiff, mul_nonneg (sub_nonneg.mpr hpick) (by nlinarith : 0 ≤ 1 - α * (x₀ + x))]
  have hterm_hd : ‖h z‖ + ‖deriv h z‖ * ρ ≤
      (a + ρ) / (1 + a * ρ) + (1 - a ^ 2) * ρ / (1 + a * ρ) ^ 2 := by
    have h1 : ‖h z‖ + ‖deriv h z‖ * ρ ≤ ‖h z‖ + (ρ / (1 - ρ ^ 2)) * (1 - ‖h z‖ ^ 2) := by
      linarith [mul_le_mul_of_nonneg_right hspick hρ0,
        show (1 - ‖h z‖ ^ 2) / (1 - ρ ^ 2) * ρ = (ρ / (1 - ρ ^ 2)) * (1 - ‖h z‖ ^ 2) by ring]
    have h2 : (a + ρ) / (1 + a * ρ) + (ρ / (1 - ρ ^ 2)) * (1 - ((a + ρ) / (1 + a * ρ)) ^ 2) =
        (a + ρ) / (1 + a * ρ) + (1 - a ^ 2) * ρ / (1 + a * ρ) ^ 2 := by
      field_simp [show 1 + a * ρ ≠ 0 by positivity, show 1 - ρ ^ 2 ≠ 0 by nlinarith]; ring
    exact (h1.trans hmono_F).trans_eq h2
  have htail_h := tsum_norm_taylorCoeffZero_shift_le hh hmaps 2 (by omega) hρ0 hρ1
  have htail_g := tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le hh hmaps hg hk hdom hρ0 hρ1
  have hsum_le :
      ‖h z‖ + ‖deriv h z‖ * ρ +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ρ ^ (n + 2)) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) ≤
      (a + ρ) / (1 + a * ρ) + (1 - a ^ 2) * ρ / (1 + a * ρ) ^ 2 +
        (1 - a ^ 2) * (ρ ^ 2 / (1 - ρ)) + k * (1 - a ^ 2) * (ρ / (1 - ρ)) := by linarith
  refine hsum_le.trans ?_
  have h1aρ_pos : 0 < 1 + a * ρ := by positivity
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  let F₄ : ℝ → ℝ := fun t ↦
    (1 + t) * ρ * (1 - ρ) + (1 + t) * ρ * (k + ρ) * (1 + t * ρ) ^ 2 - (1 - ρ) ^ 2 * (1 + t * ρ)
  have hident : (a + ρ) / (1 + a * ρ) + (1 - a ^ 2) * ρ / (1 + a * ρ) ^ 2 +
        (1 - a ^ 2) * (ρ ^ 2 / (1 - ρ)) + k * (1 - a ^ 2) * (ρ / (1 - ρ)) =
      1 + (1 - a) * F₄ a / ((1 + a * ρ) ^ 2 * (1 - ρ)) := by
    dsimp only [F₄]; field_simp [h1aρ_pos.ne', h1ρ_pos.ne']; ring
  rw [hident]
  have hF₄_le : F₄ a ≤ F₄ 1 := by
    have hdiff : F₄ 1 - F₄ a = (1 - a) * (ρ ^ 2 * (1 - ρ)) +
        ρ * (k + ρ) * (2 * (1 + ρ) ^ 2 - (1 + a) * (1 + a * ρ) ^ 2) := by
      dsimp only [F₄]; ring
    have h2 : (1 + a * ρ) ^ 2 ≤ (1 + ρ) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h3 : (1 + a) * (1 + a * ρ) ^ 2 ≤ 2 * (1 + ρ) ^ 2 :=
      mul_le_mul (by linarith) h2 (sq_nonneg _) (by positivity)
    linarith [mul_nonneg (sub_nonneg.mpr ha1) (mul_nonneg (sq_nonneg ρ) h1ρ_pos.le),
      mul_nonneg (by positivity : 0 ≤ ρ * (k + ρ)) (sub_nonneg.mpr h3)]
  have hF₄_1 : F₄ 1 = derivBohrPolyOneParam k ρ := by dsimp only [F₄, derivBohrPolyOneParam]; ring
  have hquot_np : (1 - a) * F₄ a / ((1 + a * ρ) ^ 2 * (1 - ρ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hF₄_le.trans (hF₄_1 ▸ hpoly))) (by positivity)
  linarith

/-- **Improved Bohr inequality with $\|h(z)\| + \|h'(z)\| \rho$ for $K$-quasiconformal harmonic
mappings**: if $f = h + \overline{g}$ is a sense-preserving $K$-quasiconformal harmonic mapping on
`Metric.ball (0 : ℂ) 1` with $h$ mapping `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`,
then for every $z \in B(0, 1)$ with $\|z\| \le \rho_0(K) = \text{derivBohrRadiusOne } K$,
$$\|h(z)\| + \|h'(z)\| \|z\| + \sum_{n=2}^{\infty} \|a_n\| \|z\|^n
  + \sum_{n=1}^{\infty} \|b_n\| \|z\|^n \le 1.$$ -/
theorem deriv_bohr_one_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz_le : ‖z‖ ≤ derivBohrRadiusOne K) :
    ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  have hk_nn := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hρ₀_Ioo := derivBohrRadiusOne_mem_Ioo hK
  have hpoly : derivBohrPolyOneParam (beltramiEccentricity K) ‖z‖ ≤ 0 := by
    rw [← derivBohrPolyOne_derivBohrRadiusOne hK]
    exact (strictMonoOn_derivBohrPolyOneParam hk_nn).monotoneOn (norm_nonneg z) hρ₀_Ioo.1.le hz_le
  exact deriv_bohr_one_core hh hg hmaps hk_nn
    (norm_deriv_le_of_isKQuasiconformalHarmonicOn hh hg hqc) hz (hz_le.trans hρ₀_Ioo.2.le) hpoly

private lemma blaschke_deriv_bohr_one_eval {K a ρ : ℝ} (hK : 1 ≤ K)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ‖blaschkeInvol a (-(ρ : ℂ))‖ + ‖deriv (blaschkeInvol a) (-(ρ : ℂ))‖ * ρ +
      (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 2)‖ * ρ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero (blaschkeHarmonicCoanalytic K a) (n + 1)‖ * ρ ^ (n + 1)) =
    1 + (1 - a) * ((1 + a) * ρ * (1 - a * ρ) +
        (1 + a) * (beltramiEccentricity K + a * ρ) * ρ * (1 + a * ρ) ^ 2 -
        (1 - ρ) * (1 - a * ρ) * (1 + a * ρ)) / ((1 + a * ρ) ^ 2 * (1 - a * ρ)) := by
  rw [norm_blaschkeInvol_neg_ofReal_eq ha0 hρ0, norm_deriv_blaschkeInvol_neg_ofReal ha0 ha1 hρ0,
    tsum_norm_taylorCoeffZero_blaschkeInvol_shift 2 (by omega) ha0 ha1 hρ0 hρ1,
    tsum_norm_taylorCoeffZero_blaschkeHarmonicCoanalytic_succ hK ha0 ha1 hρ0 hρ1]
  field_simp [show 1 + a * ρ ≠ 0 by positivity, show 1 - a * ρ ≠ 0 by nlinarith]; ring

/-- **Sharpness of `Papers.arxiv_2411_03352.derivBohrRadiusOne K`**: for every `K ≥ 1` and
`ρ ∈ Ioo (derivBohrRadiusOne K) 1`, there exist holomorphic `h, g` on `Metric.ball (0 : ℂ) 1` with
`IsKQuasiconformalHarmonicOn K (h + conj g) (ball 0 1)`, `MapsTo h (ball 0 1) (closedBall 0 1)`,
`g 0 = 0`, and `z ∈ ball 0 1` with `‖z‖ = ρ` violating `≤ 1`. -/
theorem exists_deriv_bohr_one_gt_one {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ : ρ ∈ Ioo (derivBohrRadiusOne K) 1) :
    ∃ h g : ℂ → ℂ, ∃ z ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧ ‖z‖ = ρ ∧
      1 < ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
  have hρ₀_Ioo := derivBohrRadiusOne_mem_Ioo hK
  have hρ_pos : 0 < ρ := hρ₀_Ioo.1.trans hρ.1
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hpoly_pos : 0 < derivBohrPolyOneParam (beltramiEccentricity K) ρ := by
    rw [← derivBohrPolyOne_derivBohrRadiusOne hK]
    exact strictMonoOn_derivBohrPolyOneParam hk_nn hρ₀_Ioo.1.le hρ_pos.le hρ.1
  let F₆ : ℝ → ℝ := fun a ↦ (1 + a) * ρ * (1 - a * ρ) +
    (1 + a) * (beltramiEccentricity K + a * ρ) * ρ * (1 + a * ρ) ^ 2 -
    (1 - ρ) * (1 - a * ρ) * (1 + a * ρ)
  have hF₆_at_one : F₆ 1 = derivBohrPolyOneParam (beltramiEccentricity K) ρ := by
    dsimp only [F₆, derivBohrPolyOneParam]; ring
  have hF₆_lim : Tendsto F₆ (𝓝[<] (1 : ℝ)) (𝓝 (F₆ 1)) :=
    ((by dsimp only [F₆]; fun_prop : Continuous F₆).continuousWithinAt (s := Iio 1)).tendsto
  obtain ⟨a, ha_Ioo, hFa_pos⟩ := (eventually_mem_Ioo_zero_one_nhdsWithin.and
    (hF₆_lim.eventually (Ioi_mem_nhds (hF₆_at_one.symm ▸ hpoly_pos)))).exists
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_Ioo.1], ha_Ioo.2⟩
  have hz_norm : ‖-(ρ : ℂ)‖ = ρ := by rw [norm_neg, Complex.norm_of_nonneg hρ_pos.le]
  have hz_ball : -(ρ : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; exact hρ.2
  refine ⟨blaschkeInvol a, blaschkeHarmonicCoanalytic K a, -(ρ : ℂ), hz_ball,
    differentiableOn_blaschkeInvol ha_abs, differentiableOn_blaschkeHarmonicCoanalytic K ha_abs,
    isKQuasiconformalHarmonicOn_blaschkeHarmonic hK ha_abs, mapsTo_closedBall_blaschkeInvol ha_abs,
    blaschkeHarmonicCoanalytic_zero K a, hz_norm, ?_⟩
  rw [hz_norm, blaschke_deriv_bohr_one_eval hK ha_Ioo.1.le ha_Ioo.2 hρ_pos.le hρ.2]
  have h1a_pos : 0 < 1 - a := by linarith [ha_Ioo.2]
  have hden_pos : 0 < (1 + a * ρ) ^ 2 * (1 - a * ρ) :=
    mul_pos (sq_pos_of_pos (by nlinarith [ha_Ioo.1])) (by nlinarith [ha_Ioo.1, ha_Ioo.2, hρ.2])
  linarith [div_pos (mul_pos h1a_pos hFa_pos) hden_pos]

end DerivBohrOne

/-! ### 3. Improved Bohr inequality with $\|h(z)\|^2 + \|h'(z)\| \rho$ -/

section DerivBohrTwo

/-- Characteristic polynomial
$P_2(K, \rho) = (1 - \rho)(1 - \rho^2 - \rho)
  - \rho(1 + \rho)^2\left(\rho + \frac{K - 1}{K + 1}\right)$
whose unique root in $(0, (\sqrt{5} - 1) / 2)$ is the sharp radius for the improved Bohr inequality
with $\|h(z)\|^2 + \|h'(z)\| \rho$. -/
noncomputable def derivBohrPolyTwo (K ρ : ℝ) : ℝ :=
  (1 - ρ) * (1 - ρ ^ 2 - ρ) - ρ * (1 + ρ) ^ 2 * (ρ + beltramiEccentricity K)

/-- Function-level unfolding of `Papers.arxiv_2411_03352.derivBohrPolyTwo`. -/
theorem derivBohrPolyTwo_def (K : ℝ) :
    derivBohrPolyTwo K = fun ρ : ℝ ↦
      (1 - ρ) * (1 - ρ ^ 2 - ρ) - ρ * (1 + ρ) ^ 2 * (ρ + beltramiEccentricity K) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.derivBohrPolyTwo`. -/
@[simp, grind =]
theorem derivBohrPolyTwo_apply (K ρ : ℝ) :
    derivBohrPolyTwo K ρ =
      (1 - ρ) * (1 - ρ ^ 2 - ρ) - ρ * (1 + ρ) ^ 2 * (ρ + beltramiEccentricity K) := rfl

private def derivBohrPolyTwoParam (k ρ : ℝ) : ℝ :=
  (1 - ρ) * (1 - ρ ^ 2 - ρ) - ρ * (1 + ρ) ^ 2 * (ρ + k)

private lemma golden_ratio_inv_pos : 0 < (Real.sqrt 5 - 1) / 2 := by
  have : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

private lemma hasDerivAt_derivBohrPolyTwoParam (k ρ : ℝ) :
    HasDerivAt (derivBohrPolyTwoParam k)
      (-(2 + 2 * ρ + 3 * ρ ^ 2 + 4 * ρ ^ 3 + k * (1 + 4 * ρ + 3 * ρ ^ 2))) ρ := by
  rw [show derivBohrPolyTwoParam k = fun x : ℝ ↦
      1 - (2 + k) * x - (1 + 2 * k) * x ^ 2 - (1 + k) * x ^ 3 - x ^ 4 from
    funext fun x ↦ by dsimp only [derivBohrPolyTwoParam]; ring]
  exact (((((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id ρ).const_mul (2 + k))).sub
    ((hasDerivAt_pow 2 ρ).const_mul (1 + 2 * k))).sub
    ((hasDerivAt_pow 3 ρ).const_mul (1 + k))).sub (hasDerivAt_pow 4 ρ)).congr_deriv (by ring)

private lemma strictAntiOn_derivBohrPolyTwoParam {k : ℝ} (hk : 0 ≤ k) :
    StrictAntiOn (derivBohrPolyTwoParam k) (Ici (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_derivBohrPolyTwoParam k x).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; have hx0 : 0 < x := hx
  rw [(hasDerivAt_derivBohrPolyTwoParam k x).deriv]
  linarith [show 0 < 2 + 2 * x + 3 * x ^ 2 + 4 * x ^ 3 + k * (1 + 4 * x + 3 * x ^ 2) by positivity]

private lemma existsUnique_root_derivBohrPolyTwoParam {k : ℝ} (hk : 0 ≤ k) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2) ∧ derivBohrPolyTwoParam k ρ₀ = 0 := by
  have hcont : ContinuousOn (derivBohrPolyTwoParam k) (Icc 0 ((Real.sqrt 5 - 1) / 2)) :=
    fun x _ ↦ (hasDerivAt_derivBohrPolyTwoParam k x).continuousAt.continuousWithinAt
  have h0 : 0 < derivBohrPolyTwoParam k 0 := by dsimp only [derivBohrPolyTwoParam]; norm_num
  have h1 : derivBohrPolyTwoParam k ((Real.sqrt 5 - 1) / 2) < 0 := by
    dsimp only [derivBohrPolyTwoParam]
    have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hquad : 1 - ((Real.sqrt 5 - 1) / 2) ^ 2 - (Real.sqrt 5 - 1) / 2 = 0 := by nlinarith
    rw [hquad, mul_zero, zero_sub, neg_lt_zero]
    have hpos := golden_ratio_inv_pos
    positivity
  obtain ⟨ρ₀, hρ₀_Icc, hρ₀_eq⟩ :=
    intermediate_value_Icc' golden_ratio_inv_pos.le hcont ⟨h1.le, h0.le⟩
  have hρ₀_Ioo : ρ₀ ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2) :=
    ⟨lt_of_le_of_ne hρ₀_Icc.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hρ₀_Icc.2 (by rintro rfl; linarith)⟩
  exact ⟨ρ₀, ⟨hρ₀_Ioo, hρ₀_eq⟩, fun r ⟨hr_Ioo, hr_eq⟩ ↦
    (strictAntiOn_derivBohrPolyTwoParam hk).injOn hr_Ioo.1.le hρ₀_Ioo.1.le
      (hr_eq.trans hρ₀_eq.symm)⟩

/-- Existence and uniqueness of the root `ρ₀ ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2)` of
`Papers.arxiv_2411_03352.derivBohrPolyTwo K ρ = 0` for every `K ≥ 1`. -/
theorem existsUnique_root_derivBohrPolyTwo {K : ℝ} (hK : 1 ≤ K) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2) ∧ derivBohrPolyTwo K ρ₀ = 0 :=
  existsUnique_root_derivBohrPolyTwoParam (isBeltramiCoeff_beltramiEccentricity hK).nonneg

/-- The sharp radius $\rho_0(K) \in (0, (\sqrt{5} - 1) / 2)$ for the improved $K$-quasiconformal
harmonic Bohr inequality with $\|h(z)\|^2 + \|h'(z)\| \rho$, defined as the unique root of
`Papers.arxiv_2411_03352.derivBohrPolyTwo K ρ = 0` in $(0, (\sqrt{5} - 1) / 2)$ (defaulting to `0`
for `K < 1`). -/
noncomputable def derivBohrRadiusTwo (K : ℝ) : ℝ :=
  if hK : 1 ≤ K then (existsUnique_root_derivBohrPolyTwo hK).exists.choose else 0

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.derivBohrRadiusTwo K` lies in `Ioo 0 ((Real.sqrt 5 - 1)
/ 2)`. -/
theorem derivBohrRadiusTwo_mem_Ioo {K : ℝ} (hK : 1 ≤ K) :
    derivBohrRadiusTwo K ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2) := by
  rw [derivBohrRadiusTwo, dite_eq_left hK]
  exact (existsUnique_root_derivBohrPolyTwo hK).exists.choose_spec.1

/-- For `1 ≤ K`, `Papers.arxiv_2411_03352.derivBohrRadiusTwo K` satisfies `derivBohrPolyTwo K _ =
0`. -/
theorem derivBohrPolyTwo_derivBohrRadiusTwo {K : ℝ} (hK : 1 ≤ K) :
    derivBohrPolyTwo K (derivBohrRadiusTwo K) = 0 := by
  rw [derivBohrRadiusTwo, dite_eq_left hK]
  exact (existsUnique_root_derivBohrPolyTwo hK).exists.choose_spec.2

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.derivBohrRadiusTwo K`: any
`ρ₀ ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2)` with `derivBohrPolyTwo K ρ₀ = 0` equals
`derivBohrRadiusTwo K`. -/
theorem derivBohrRadiusTwo_unique {K ρ₀ : ℝ} (hK : 1 ≤ K)
    (hρ₀ : ρ₀ ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2)) (hroot : derivBohrPolyTwo K ρ₀ = 0) :
    ρ₀ = derivBohrRadiusTwo K :=
  (existsUnique_root_derivBohrPolyTwo hK).unique ⟨hρ₀, hroot⟩
    ⟨derivBohrRadiusTwo_mem_Ioo hK, derivBohrPolyTwo_derivBohrRadiusTwo hK⟩

private lemma deriv_bohr_two_core {h g : ℂ → ℂ} {k : ℝ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hk : 0 ≤ k) (hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ k * ‖deriv h w‖)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hρ_gold : ‖z‖ ≤ (Real.sqrt 5 - 1) / 2) (hpoly : 0 ≤ derivBohrPolyTwoParam k ‖z‖) :
    ‖h z‖ ^ 2 + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  set ρ : ℝ := ‖z‖; set a : ℝ := ‖h 0‖
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  have hρ1 : ρ < 1 := mem_ball_zero_iff.mp hz
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hquad_nn : 0 ≤ 1 - ρ ^ 2 - ρ := by
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have : (2 * ρ + 1) ^ 2 ≤ (Real.sqrt 5) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have h1aρ_pos : 0 < 1 + a * ρ := by positivity
  have hpick : ‖h z‖ ≤ (a + ρ) / (1 + a * ρ) := by
    simpa [a, ρ, add_comm] using PaperLib.Complex.norm_le_add_div_one_add_mul hh hmaps hz
  have hspick := norm_deriv_le_one_sub_norm_sq_div_one_sub_norm_sq hh hmaps hz
  have hterm_hd : ‖h z‖ ^ 2 + ‖deriv h z‖ * ρ ≤
      (1 - ρ ^ 2 - ρ) / (1 - ρ ^ 2) * ((a + ρ) / (1 + a * ρ)) ^ 2 + ρ / (1 - ρ ^ 2) := by
    have h1 : ‖h z‖ ^ 2 + ‖deriv h z‖ * ρ ≤
        (1 - ρ ^ 2 - ρ) / (1 - ρ ^ 2) * ‖h z‖ ^ 2 + ρ / (1 - ρ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hspick hρ0
      have hrew : ‖h z‖ ^ 2 + (1 - ‖h z‖ ^ 2) / (1 - ρ ^ 2) * ρ =
          (1 - ρ ^ 2 - ρ) / (1 - ρ ^ 2) * ‖h z‖ ^ 2 + ρ / (1 - ρ ^ 2) := by
        field_simp [h1ρ2_pos.ne']; ring
      linarith
    have hm2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpick 2)
      (div_nonneg hquad_nn h1ρ2_pos.le)
    linarith
  have htail_h := tsum_norm_taylorCoeffZero_shift_le hh hmaps 2 (by omega) hρ0 hρ1
  have htail_g := tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le hh hmaps hg hk hdom hρ0 hρ1
  have hsum_le :
      ‖h z‖ ^ 2 + ‖deriv h z‖ * ρ +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ρ ^ (n + 2)) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) ≤
      (1 - ρ ^ 2 - ρ) / (1 - ρ ^ 2) * ((a + ρ) / (1 + a * ρ)) ^ 2 + ρ / (1 - ρ ^ 2) +
        (1 - a ^ 2) * (ρ ^ 2 / (1 - ρ)) + k * (1 - a ^ 2) * (ρ / (1 - ρ)) := by linarith
  refine hsum_le.trans ?_
  let F₇ : ℝ → ℝ := fun t ↦ (1 - ρ ^ 2 - ρ) * (1 - ρ) - ρ * (k + ρ) * (1 + t * ρ) ^ 2
  have hident : (1 - ρ ^ 2 - ρ) / (1 - ρ ^ 2) * ((a + ρ) / (1 + a * ρ)) ^ 2 + ρ / (1 - ρ ^ 2) +
        (1 - a ^ 2) * (ρ ^ 2 / (1 - ρ)) + k * (1 - a ^ 2) * (ρ / (1 - ρ)) =
      1 - (1 - a ^ 2) * F₇ a / ((1 - ρ) * (1 + a * ρ) ^ 2) := by
    dsimp only [F₇]; field_simp [h1ρ2_pos.ne', h1ρ_pos.ne', h1aρ_pos.ne']; ring
  rw [hident]
  have hF₇_ge : F₇ 1 ≤ F₇ a := by
    have hsq : (1 + a * ρ) ^ 2 ≤ (1 + ρ) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    dsimp only [F₇]; linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ρ * (k + ρ))]
  have hF₇_1 : F₇ 1 = derivBohrPolyTwoParam k ρ := by dsimp only [F₇, derivBohrPolyTwoParam]; ring
  have hquot_nn : 0 ≤ (1 - a ^ 2) * F₇ a / ((1 - ρ) * (1 + a * ρ) ^ 2) :=
    div_nonneg (mul_nonneg (by nlinarith) ((hF₇_1 ▸ hpoly).trans hF₇_ge)) (by positivity)
  linarith

/-- **Improved Bohr inequality with $\|h(z)\|^2 + \|h'(z)\| \rho$ for $K$-quasiconformal harmonic
mappings**: if $f = h + \overline{g}$ is a sense-preserving $K$-quasiconformal harmonic mapping on
`Metric.ball (0 : ℂ) 1` with $h$ mapping `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`,
then for every $z \in B(0, 1)$ with $\|z\| \le \rho_0(K) = \text{derivBohrRadiusTwo } K$,
$$\|h(z)\|^2 + \|h'(z)\| \|z\| + \sum_{n=2}^{\infty} \|a_n\| \|z\|^n
  + \sum_{n=1}^{\infty} \|b_n\| \|z\|^n \le 1.$$ -/
theorem deriv_bohr_two_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz_le : ‖z‖ ≤ derivBohrRadiusTwo K) :
    ‖h z‖ ^ 2 + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  have hk_nn := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hρ₀_Ioo := derivBohrRadiusTwo_mem_Ioo hK
  have hpoly : 0 ≤ derivBohrPolyTwoParam (beltramiEccentricity K) ‖z‖ := by
    rw [← derivBohrPolyTwo_derivBohrRadiusTwo hK]
    exact (strictAntiOn_derivBohrPolyTwoParam hk_nn).antitoneOn (norm_nonneg z) hρ₀_Ioo.1.le hz_le
  exact deriv_bohr_two_core hh hg hmaps hk_nn
    (norm_deriv_le_of_isKQuasiconformalHarmonicOn hh hg hqc) hz (hz_le.trans hρ₀_Ioo.2.le) hpoly

private lemma blaschke_deriv_bohr_two_eval {K a ρ : ℝ} (hK : 1 ≤ K)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ‖blaschkeInvol a (-(ρ : ℂ))‖ ^ 2 + ‖deriv (blaschkeInvol a) (-(ρ : ℂ))‖ * ρ +
      (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 2)‖ * ρ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero (blaschkeHarmonicCoanalytic K a) (n + 1)‖ * ρ ^ (n + 1)) =
    1 + (1 - a ^ 2) * (-(1 - ρ ^ 2) * (1 - a * ρ) + ρ * (1 - a * ρ) +
        (beltramiEccentricity K + a * ρ) * ρ * (1 + a * ρ) ^ 2) /
      ((1 + a * ρ) ^ 2 * (1 - a * ρ)) := by
  rw [norm_blaschkeInvol_neg_ofReal_eq ha0 hρ0, norm_deriv_blaschkeInvol_neg_ofReal ha0 ha1 hρ0,
    tsum_norm_taylorCoeffZero_blaschkeInvol_shift 2 (by omega) ha0 ha1 hρ0 hρ1,
    tsum_norm_taylorCoeffZero_blaschkeHarmonicCoanalytic_succ hK ha0 ha1 hρ0 hρ1]
  field_simp [show 1 + a * ρ ≠ 0 by positivity, show 1 - a * ρ ≠ 0 by nlinarith]; ring

/-- **Sharpness of `Papers.arxiv_2411_03352.derivBohrRadiusTwo K`**: for every `K ≥ 1` and
`ρ ∈ Ioo (derivBohrRadiusTwo K) 1`, there exist holomorphic `h, g` on `Metric.ball (0 : ℂ) 1` with
`IsKQuasiconformalHarmonicOn K (h + conj g) (ball 0 1)`, `MapsTo h (ball 0 1) (closedBall 0 1)`,
`g 0 = 0`, and `z ∈ ball 0 1` with `‖z‖ = ρ` violating `≤ 1`. -/
theorem exists_deriv_bohr_two_gt_one {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ : ρ ∈ Ioo (derivBohrRadiusTwo K) 1) :
    ∃ h g : ℂ → ℂ, ∃ z ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧ ‖z‖ = ρ ∧
      1 < ‖h z‖ ^ 2 + ‖deriv h z‖ * ‖z‖ +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
  have hρ₀_Ioo := derivBohrRadiusTwo_mem_Ioo hK
  have hρ_pos : 0 < ρ := hρ₀_Ioo.1.trans hρ.1
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hpoly_neg : derivBohrPolyTwoParam (beltramiEccentricity K) ρ < 0 := by
    rw [← derivBohrPolyTwo_derivBohrRadiusTwo hK]
    exact strictAntiOn_derivBohrPolyTwoParam hk_nn hρ₀_Ioo.1.le hρ_pos.le hρ.1
  let F₉ : ℝ → ℝ := fun a ↦ -(1 - ρ ^ 2) * (1 - a * ρ) + ρ * (1 - a * ρ) +
    (beltramiEccentricity K + a * ρ) * ρ * (1 + a * ρ) ^ 2
  have hF₉_at_one : F₉ 1 = -derivBohrPolyTwoParam (beltramiEccentricity K) ρ := by
    dsimp only [F₉, derivBohrPolyTwoParam]; ring
  have hF₉_lim : Tendsto F₉ (𝓝[<] (1 : ℝ)) (𝓝 (F₉ 1)) :=
    ((by dsimp only [F₉]; fun_prop : Continuous F₉).continuousWithinAt (s := Iio 1)).tendsto
  obtain ⟨a, ha_Ioo, hFa_pos⟩ := (eventually_mem_Ioo_zero_one_nhdsWithin.and
    (hF₉_lim.eventually (Ioi_mem_nhds (by linarith : 0 < F₉ 1)))).exists
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_Ioo.1], ha_Ioo.2⟩
  have hz_norm : ‖-(ρ : ℂ)‖ = ρ := by rw [norm_neg, Complex.norm_of_nonneg hρ_pos.le]
  have hz_ball : -(ρ : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; exact hρ.2
  refine ⟨blaschkeInvol a, blaschkeHarmonicCoanalytic K a, -(ρ : ℂ), hz_ball,
    differentiableOn_blaschkeInvol ha_abs, differentiableOn_blaschkeHarmonicCoanalytic K ha_abs,
    isKQuasiconformalHarmonicOn_blaschkeHarmonic hK ha_abs, mapsTo_closedBall_blaschkeInvol ha_abs,
    blaschkeHarmonicCoanalytic_zero K a, hz_norm, ?_⟩
  rw [hz_norm, blaschke_deriv_bohr_two_eval hK ha_Ioo.1.le ha_Ioo.2 hρ_pos.le hρ.2]
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith [ha_Ioo.1, ha_Ioo.2]
  have hden_pos : 0 < (1 + a * ρ) ^ 2 * (1 - a * ρ) :=
    mul_pos (sq_pos_of_pos (by nlinarith [ha_Ioo.1])) (by nlinarith [ha_Ioo.1, ha_Ioo.2, hρ.2])
  linarith [div_pos (mul_pos h1a2_pos hFa_pos) hden_pos]

end DerivBohrTwo

/-! ### 4. General sense-preserving harmonic corollaries ($K \to \infty$) -/

section SensePreservingCorollaries

private lemma exists_kqc_of_limit_one_lt {f : ℝ → ℝ} (hf : Continuous f) (h1 : 0 < f 1) :
    ∃ K : ℝ, 1 ≤ K ∧ 0 < f (beltramiEccentricity K) := by
  have hlim : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) :=
    (hf.continuousAt.continuousWithinAt (s := Iio 1)).tendsto
  obtain ⟨k, hk_Ioo, hk_pos⟩ :=
    (eventually_mem_Ioo_zero_one_nhdsWithin.and (hlim.eventually (Ioi_mem_nhds h1))).exists
  set K : ℝ := (1 + k) / (1 - k)
  refine ⟨K, by rw [one_le_div (by linarith [hk_Ioo.2])]; linarith [hk_Ioo.1], ?_⟩
  have hbeltrami : beltramiEccentricity K = k := by
    rw [beltramiEccentricity_def]; dsimp only [K]
    have h1mk : 1 - k ≠ 0 := by linarith [hk_Ioo.2]
    field_simp [h1mk]; ring
  rwa [hbeltrami]

/-- Characteristic polynomial $2\rho^4 + 5\rho^3 + 5\rho^2 + 5\rho - 1$ for the general
sense-preserving harmonic Bohr inequality with $\|h(z)\| + \|h'(z)\| \rho$. -/
def sensePreservingDerivBohrPolyOne (ρ : ℝ) : ℝ :=
  2 * ρ ^ 4 + 5 * ρ ^ 3 + 5 * ρ ^ 2 + 5 * ρ - 1

/-- Function-level unfolding of `Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyOne`. -/
theorem sensePreservingDerivBohrPolyOne_def :
    sensePreservingDerivBohrPolyOne =
      fun ρ : ℝ ↦ 2 * ρ ^ 4 + 5 * ρ ^ 3 + 5 * ρ ^ 2 + 5 * ρ - 1 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyOne`. -/
@[simp, grind =]
theorem sensePreservingDerivBohrPolyOne_apply (ρ : ℝ) :
    sensePreservingDerivBohrPolyOne ρ = 2 * ρ ^ 4 + 5 * ρ ^ 3 + 5 * ρ ^ 2 + 5 * ρ - 1 := rfl

private lemma sensePreservingDerivBohrPolyOne_eq_param (ρ : ℝ) :
    sensePreservingDerivBohrPolyOne ρ = derivBohrPolyOneParam 1 ρ := by
  dsimp only [sensePreservingDerivBohrPolyOne, derivBohrPolyOneParam]; ring

/-- Existence and uniqueness of the positive root in `Ioo 0 (Real.sqrt 2 - 1)` of
`Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyOne ρ = 0`. -/
theorem existsUnique_root_sensePreservingDerivBohrPolyOne :
    ∃! R₁ : ℝ, R₁ ∈ Ioo 0 (Real.sqrt 2 - 1) ∧ sensePreservingDerivBohrPolyOne R₁ = 0 := by
  simp_rw [sensePreservingDerivBohrPolyOne_eq_param]
  exact existsUnique_root_derivBohrPolyOneParam zero_le_one

/-- The sharp radius $R_1 \approx 0.1671$ for the general sense-preserving harmonic Bohr inequality
with $\|h(z)\| + \|h'(z)\| \rho$, defined as the unique root of
`Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyOne ρ = 0` in $(0, \sqrt{2} - 1)$. -/
noncomputable def sensePreservingDerivBohrRadiusOne : ℝ :=
  existsUnique_root_sensePreservingDerivBohrPolyOne.exists.choose

/-- `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne` lies in `Ioo 0 (Real.sqrt 2 - 1)`.
-/
theorem sensePreservingDerivBohrRadiusOne_mem_Ioo :
    sensePreservingDerivBohrRadiusOne ∈ Ioo 0 (Real.sqrt 2 - 1) :=
  existsUnique_root_sensePreservingDerivBohrPolyOne.exists.choose_spec.1

/-- `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne` is a root of
`Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyOne`. -/
theorem sensePreservingDerivBohrPolyOne_radius :
    sensePreservingDerivBohrPolyOne sensePreservingDerivBohrRadiusOne = 0 :=
  existsUnique_root_sensePreservingDerivBohrPolyOne.exists.choose_spec.2

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne`. -/
theorem sensePreservingDerivBohrRadiusOne_unique {R₁ : ℝ}
    (hR₁ : R₁ ∈ Ioo 0 (Real.sqrt 2 - 1)) (hroot : sensePreservingDerivBohrPolyOne R₁ = 0) :
    R₁ = sensePreservingDerivBohrRadiusOne :=
  existsUnique_root_sensePreservingDerivBohrPolyOne.unique ⟨hR₁, hroot⟩
    ⟨sensePreservingDerivBohrRadiusOne_mem_Ioo, sensePreservingDerivBohrPolyOne_radius⟩

/-- Numerical enclosure $0.1670 < R_1 < 0.1672$ for
`Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne` ($\approx 0.1671$). -/
theorem sensePreservingDerivBohrRadiusOne_bounds :
    (0.1670 : ℝ) < sensePreservingDerivBohrRadiusOne ∧
      sensePreservingDerivBohrRadiusOne < (0.1672 : ℝ) := by
  have hmono : StrictMonoOn sensePreservingDerivBohrPolyOne (Ici (0 : ℝ)) := by
    rw [show sensePreservingDerivBohrPolyOne = derivBohrPolyOneParam 1 from
      funext sensePreservingDerivBohrPolyOne_eq_param]
    exact strictMonoOn_derivBohrPolyOneParam zero_le_one
  have hlo : sensePreservingDerivBohrPolyOne (0.1670 : ℝ) < 0 := by norm_num
  have hhi : 0 < sensePreservingDerivBohrPolyOne (0.1672 : ℝ) := by norm_num
  have hr0 := sensePreservingDerivBohrRadiusOne_mem_Ioo.1.le
  have hval := sensePreservingDerivBohrPolyOne_radius
  exact ⟨by by_contra! hle; linarith [hmono.monotoneOn hr0 (by norm_num) hle],
    by by_contra! hle; linarith [hmono.monotoneOn (by norm_num) hr0 hle]⟩

/-- **Improved Bohr inequality with $\|h(z)\| + \|h'(z)\| \rho$ for general sense-preserving
harmonic mappings**: if $f = h + \overline{g}$ is sense-preserving on `Metric.ball (0 : ℂ) 1`
with $h$ mapping `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`, then for every
$z \in B(0, 1)$ with $\|z\| \le R_1 = \text{sensePreservingDerivBohrRadiusOne}$,
$$\|h(z)\| + \|h'(z)\| \|z\| + \sum_{n=2}^{\infty} \|a_n\| \|z\|^n
  + \sum_{n=1}^{\infty} \|b_n\| \|z\|^n \le 1.$$ -/
theorem sense_preserving_deriv_bohr_one_le_one {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz_le : ‖z‖ ≤ sensePreservingDerivBohrRadiusOne) :
    ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  have hR₁_Ioo := sensePreservingDerivBohrRadiusOne_mem_Ioo
  have hR₁_val : derivBohrPolyOneParam 1 sensePreservingDerivBohrRadiusOne = 0 := by
    rw [← sensePreservingDerivBohrPolyOne_eq_param]; exact sensePreservingDerivBohrPolyOne_radius
  have hpoly : derivBohrPolyOneParam 1 ‖z‖ ≤ 0 := by
    rw [← hR₁_val]
    exact (strictMonoOn_derivBohrPolyOneParam zero_le_one).monotoneOn
      (norm_nonneg z) hR₁_Ioo.1.le hz_le
  exact deriv_bohr_one_core hh hg hmaps zero_le_one
    (norm_deriv_le_of_isSensePreservingOn hh hg hsp) hz (hz_le.trans hR₁_Ioo.2.le) hpoly

/-- **Sharpness of `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne`**: for every
`ρ ∈ Ioo sensePreservingDerivBohrRadiusOne 1`, there exist holomorphic `h, g` on
`Metric.ball (0 : ℂ) 1` with `IsSensePreservingOn (h + conj g) (ball 0 1)`,
`MapsTo h (ball 0 1) (closedBall 0 1)`, `g 0 = 0`, and `z ∈ ball 0 1` with `‖z‖ = ρ`
violating `≤ 1`. -/
theorem exists_sense_preserving_deriv_bohr_one_gt_one {ρ : ℝ}
    (hρ : ρ ∈ Ioo sensePreservingDerivBohrRadiusOne 1) :
    ∃ h g : ℂ → ℂ, ∃ z ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsSensePreservingOn (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧ ‖z‖ = ρ ∧
      1 < ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
  have hR₁_Ioo := sensePreservingDerivBohrRadiusOne_mem_Ioo
  have hρ_pos : 0 < ρ := hR₁_Ioo.1.trans hρ.1
  have hpoly1_pos : 0 < derivBohrPolyOneParam 1 ρ := by
    have hval : derivBohrPolyOneParam 1 sensePreservingDerivBohrRadiusOne = 0 := by
      rw [← sensePreservingDerivBohrPolyOne_eq_param]; exact sensePreservingDerivBohrPolyOne_radius
    rw [← hval]
    exact strictMonoOn_derivBohrPolyOneParam zero_le_one hR₁_Ioo.1.le hρ_pos.le hρ.1
  obtain ⟨K, hK, hpoly_k_pos⟩ := exists_kqc_of_limit_one_lt
    (by dsimp only [derivBohrPolyOneParam]; fun_prop :
      Continuous fun k : ℝ ↦ derivBohrPolyOneParam k ρ) hpoly1_pos
  have hρ_gt_rad : derivBohrRadiusOne K < ρ := by
    have hk_nn := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
    have hrad_val : derivBohrPolyOneParam (beltramiEccentricity K) (derivBohrRadiusOne K) = 0 :=
      derivBohrPolyOne_derivBohrRadiusOne hK
    by_contra! hle
    linarith [(strictMonoOn_derivBohrPolyOneParam hk_nn).monotoneOn
      hρ_pos.le (derivBohrRadiusOne_mem_Ioo hK).1.le hle]
  obtain ⟨h, g, z, hz, hh, hg, hqc, hmaps, hg0, hznorm, hgt⟩ :=
    exists_deriv_bohr_one_gt_one hK ⟨hρ_gt_rad, hρ.2⟩
  exact ⟨h, g, z, hz, hh, hg, hqc.isSensePreservingOn, hmaps, hg0, hznorm, hgt⟩

/-- Characteristic polynomial $\rho^4 + 2\rho^3 + 3\rho^2 + 3\rho - 1$ for the general
sense-preserving harmonic Bohr inequality with $\|h(z)\|^2 + \|h'(z)\| \rho$. -/
def sensePreservingDerivBohrPolyTwo (ρ : ℝ) : ℝ :=
  ρ ^ 4 + 2 * ρ ^ 3 + 3 * ρ ^ 2 + 3 * ρ - 1

/-- Function-level unfolding of `Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyTwo`. -/
theorem sensePreservingDerivBohrPolyTwo_def :
    sensePreservingDerivBohrPolyTwo =
      fun ρ : ℝ ↦ ρ ^ 4 + 2 * ρ ^ 3 + 3 * ρ ^ 2 + 3 * ρ - 1 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyTwo`. -/
@[simp, grind =]
theorem sensePreservingDerivBohrPolyTwo_apply (ρ : ℝ) :
    sensePreservingDerivBohrPolyTwo ρ = ρ ^ 4 + 2 * ρ ^ 3 + 3 * ρ ^ 2 + 3 * ρ - 1 := rfl

private lemma sensePreservingDerivBohrPolyTwo_eq_neg_param (ρ : ℝ) :
    sensePreservingDerivBohrPolyTwo ρ = -derivBohrPolyTwoParam 1 ρ := by
  dsimp only [sensePreservingDerivBohrPolyTwo, derivBohrPolyTwoParam]; ring

/-- Existence and uniqueness of the positive root in `Ioo 0 ((Real.sqrt 5 - 1) / 2)` of
`Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyTwo ρ = 0`. -/
theorem existsUnique_root_sensePreservingDerivBohrPolyTwo :
    ∃! R₂ : ℝ, R₂ ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2) ∧ sensePreservingDerivBohrPolyTwo R₂ = 0 := by
  have heq : ∀ ρ : ℝ, sensePreservingDerivBohrPolyTwo ρ = 0 ↔ derivBohrPolyTwoParam 1 ρ = 0 :=
    fun ρ ↦ by rw [sensePreservingDerivBohrPolyTwo_eq_neg_param, neg_eq_zero]
  simpa only [heq] using existsUnique_root_derivBohrPolyTwoParam zero_le_one

/-- The sharp radius $R_2 \approx 0.255508$ for the general sense-preserving harmonic Bohr
inequality with $\|h(z)\|^2 + \|h'(z)\| \rho$, defined as the unique root of
`Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyTwo ρ = 0` in $(0, (\sqrt{5} - 1) / 2)$. -/
noncomputable def sensePreservingDerivBohrRadiusTwo : ℝ :=
  existsUnique_root_sensePreservingDerivBohrPolyTwo.exists.choose

/-- `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo` lies in `Ioo 0 ((Real.sqrt 5 - 1)
/ 2)`. -/
theorem sensePreservingDerivBohrRadiusTwo_mem_Ioo :
    sensePreservingDerivBohrRadiusTwo ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2) :=
  existsUnique_root_sensePreservingDerivBohrPolyTwo.exists.choose_spec.1

/-- `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo` is a root of
`Papers.arxiv_2411_03352.sensePreservingDerivBohrPolyTwo`. -/
theorem sensePreservingDerivBohrPolyTwo_radius :
    sensePreservingDerivBohrPolyTwo sensePreservingDerivBohrRadiusTwo = 0 :=
  existsUnique_root_sensePreservingDerivBohrPolyTwo.exists.choose_spec.2

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo`. -/
theorem sensePreservingDerivBohrRadiusTwo_unique {R₂ : ℝ}
    (hR₂ : R₂ ∈ Ioo 0 ((Real.sqrt 5 - 1) / 2)) (hroot : sensePreservingDerivBohrPolyTwo R₂ = 0) :
    R₂ = sensePreservingDerivBohrRadiusTwo :=
  existsUnique_root_sensePreservingDerivBohrPolyTwo.unique ⟨hR₂, hroot⟩
    ⟨sensePreservingDerivBohrRadiusTwo_mem_Ioo, sensePreservingDerivBohrPolyTwo_radius⟩

/-- Numerical enclosure $0.25550 < R_2 < 0.25552$ for
`Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo` ($\approx 0.255508$). -/
theorem sensePreservingDerivBohrRadiusTwo_bounds :
    (0.25550 : ℝ) < sensePreservingDerivBohrRadiusTwo ∧
      sensePreservingDerivBohrRadiusTwo < (0.25552 : ℝ) := by
  have hmono : StrictMonoOn sensePreservingDerivBohrPolyTwo (Ici (0 : ℝ)) := by
    rw [show sensePreservingDerivBohrPolyTwo = fun ρ ↦ -derivBohrPolyTwoParam 1 ρ from
      funext sensePreservingDerivBohrPolyTwo_eq_neg_param]
    exact (strictAntiOn_derivBohrPolyTwoParam zero_le_one).neg
  have hlo : sensePreservingDerivBohrPolyTwo (0.25550 : ℝ) < 0 := by norm_num
  have hhi : 0 < sensePreservingDerivBohrPolyTwo (0.25552 : ℝ) := by norm_num
  have hr0 := sensePreservingDerivBohrRadiusTwo_mem_Ioo.1.le
  have hval := sensePreservingDerivBohrPolyTwo_radius
  exact ⟨by by_contra! hle; linarith [hmono.monotoneOn hr0 (by norm_num) hle],
    by by_contra! hle; linarith [hmono.monotoneOn (by norm_num) hr0 hle]⟩

/-- **Improved Bohr inequality with $\|h(z)\|^2 + \|h'(z)\| \rho$ for general sense-preserving
harmonic mappings**: if $f = h + \overline{g}$ is sense-preserving on `Metric.ball (0 : ℂ) 1`
with $h$ mapping `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`, then for every
$z \in B(0, 1)$ with $\|z\| \le R_2 = \text{sensePreservingDerivBohrRadiusTwo}$,
$$\|h(z)\|^2 + \|h'(z)\| \|z\| + \sum_{n=2}^{\infty} \|a_n\| \|z\|^n
  + \sum_{n=1}^{\infty} \|b_n\| \|z\|^n \le 1.$$ -/
theorem sense_preserving_deriv_bohr_two_le_one {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz_le : ‖z‖ ≤ sensePreservingDerivBohrRadiusTwo) :
    ‖h z‖ ^ 2 + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  have hR₂_Ioo := sensePreservingDerivBohrRadiusTwo_mem_Ioo
  have hR₂_val : derivBohrPolyTwoParam 1 sensePreservingDerivBohrRadiusTwo = 0 := by
    have h := sensePreservingDerivBohrPolyTwo_radius
    rwa [sensePreservingDerivBohrPolyTwo_eq_neg_param, neg_eq_zero] at h
  have hpoly : 0 ≤ derivBohrPolyTwoParam 1 ‖z‖ := by
    rw [← hR₂_val]
    exact (strictAntiOn_derivBohrPolyTwoParam zero_le_one).antitoneOn
      (norm_nonneg z) hR₂_Ioo.1.le hz_le
  exact deriv_bohr_two_core hh hg hmaps zero_le_one
    (norm_deriv_le_of_isSensePreservingOn hh hg hsp) hz (hz_le.trans hR₂_Ioo.2.le) hpoly

/-- **Sharpness of `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo`**: for every
`ρ ∈ Ioo sensePreservingDerivBohrRadiusTwo 1`, there exist holomorphic `h, g` on
`Metric.ball (0 : ℂ) 1` with `IsSensePreservingOn (h + conj g) (ball 0 1)`,
`MapsTo h (ball 0 1) (closedBall 0 1)`, `g 0 = 0`, and `z ∈ ball 0 1` with `‖z‖ = ρ`
violating `≤ 1`. -/
theorem exists_sense_preserving_deriv_bohr_two_gt_one {ρ : ℝ}
    (hρ : ρ ∈ Ioo sensePreservingDerivBohrRadiusTwo 1) :
    ∃ h g : ℂ → ℂ, ∃ z ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsSensePreservingOn (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧ ‖z‖ = ρ ∧
      1 < ‖h z‖ ^ 2 + ‖deriv h z‖ * ‖z‖ +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
  have hR₂_Ioo := sensePreservingDerivBohrRadiusTwo_mem_Ioo
  have hρ_pos : 0 < ρ := hR₂_Ioo.1.trans hρ.1
  have hR₂_val : derivBohrPolyTwoParam 1 sensePreservingDerivBohrRadiusTwo = 0 := by
    have h := sensePreservingDerivBohrPolyTwo_radius
    rwa [sensePreservingDerivBohrPolyTwo_eq_neg_param, neg_eq_zero] at h
  have hpoly1_pos : 0 < -derivBohrPolyTwoParam 1 ρ := by
    have hlt : derivBohrPolyTwoParam 1 ρ < 0 := by
      rw [← hR₂_val]
      exact strictAntiOn_derivBohrPolyTwoParam zero_le_one hR₂_Ioo.1.le hρ_pos.le hρ.1
    linarith
  obtain ⟨K, hK, hpoly_k_pos⟩ := exists_kqc_of_limit_one_lt
    (by dsimp only [derivBohrPolyTwoParam]; fun_prop :
      Continuous fun k : ℝ ↦ -derivBohrPolyTwoParam k ρ) hpoly1_pos
  have hρ_gt_rad : derivBohrRadiusTwo K < ρ := by
    have hk_nn := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
    have hrad_val : derivBohrPolyTwoParam (beltramiEccentricity K) (derivBohrRadiusTwo K) = 0 :=
      derivBohrPolyTwo_derivBohrRadiusTwo hK
    by_contra! hle
    have := (strictAntiOn_derivBohrPolyTwoParam hk_nn).antitoneOn
      hρ_pos.le (derivBohrRadiusTwo_mem_Ioo hK).1.le hle
    linarith
  obtain ⟨h, g, z, hz, hh, hg, hqc, hmaps, hg0, hznorm, hgt⟩ :=
    exists_deriv_bohr_two_gt_one hK ⟨hρ_gt_rad, hρ.2⟩
  exact ⟨h, g, z, hz, hh, hg, hqc.isSensePreservingOn, hmaps, hg0, hznorm, hgt⟩

end SensePreservingCorollaries

end Papers.arxiv_2411_03352
