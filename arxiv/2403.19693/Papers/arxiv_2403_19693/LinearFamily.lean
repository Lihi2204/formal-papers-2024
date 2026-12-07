module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milos Micovic, Branko Malesevic,
   "Jordan-Type Inequalities and Stratification", arXiv:2403.19693 (v2),
   https://arxiv.org/abs/2403.19693v2, DOI: https://doi.org/10.3390/axioms13040262. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2403_19693.Defs

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2403_19693.StatementA
import Papers.arxiv_2403_19693.StatementB

/-!
# Jordan-Type Inequalities and Minimax Approximant for the Linear Family

This module formalizes the sharp Jordan-type lower and upper bounds, concavity, unique interior
zero crossing, extremum structure, equioscillation equation, minimax optimality, and certified
decimal enclosures for the `q = 1` linear Jordan-type family
`φ_{p, 1}(x) = sinc x - 2 / π - p (π - 2x)` on `(0, π / 2)` from Miloš Mićović and Branko
Malešević, *"Jordan-Type Inequalities and Stratification"* (`arXiv:2403.19693v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.p1T1`, `Papers.arxiv_2403_19693.p2T1`,
  `Papers.arxiv_2403_19693.jordanPhiT1`,
  `Papers.arxiv_2403_19693.jordanPhiT1_decreasinglyStratified`: threshold parameters
  `p₁ = (π - 2) / π²`, `p₂ = 2 / π²`, the linear family `φ_{p, 1}`, and its decreasing
  stratification on `(0, π / 2)`.
* `Papers.arxiv_2403_19693.hasDerivAt_jordanPhiT1_x`,
  `Papers.arxiv_2403_19693.iteratedDeriv_two_jordanPhiT1_neg`,
  `Papers.arxiv_2403_19693.strictConcaveOn_jordanPhiT1`,
  `Papers.arxiv_2403_19693.strictMonoOn_jordanPhiT1_p2`: spatial derivatives, strict concavity
  on `[0, π / 2]`, and strict monotonicity at the upper threshold `p₂`.
* `Papers.arxiv_2403_19693.statementT1_part_i`,
  `Papers.arxiv_2403_19693.statementT1_p1_best`,
  `Papers.arxiv_2403_19693.statementT1_part_ii`,
  `Papers.arxiv_2403_19693.statementT1_part_iii`,
  `Papers.arxiv_2403_19693.statementT1_p2_best`: sharp lower bounds for `p ∈ (0, p₁]`, unique
  zero crossing for `p ∈ (p₁, p₂)`, and sharp upper bounds for `p ∈ [p₂, ∞)`.
* `Papers.arxiv_2403_19693.statementT1_part_iv_erratum_p2`,
  `Papers.arxiv_2403_19693.statementT1_part_iv`,
  `Papers.arxiv_2403_19693.statementT1_part_iv_open`: boundary counterexample at `p = p₂` and
  sharp repaired unique-maximum theorem on `[p₁, p₂)` and `(0, p₂)`.
* `Papers.arxiv_2403_19693.statementT1_part_v`,
  `Papers.arxiv_2403_19693.existsUnique_minimax_jordanPhiT1`: equioscillation solution
  `p₀ ∈ (p₁, p₂)`, unique minimax approximant over `(0, ∞)`, and certified decimal enclosures
  `0.13323 < p₀ < 0.13324` and `0.055187 < d₀ < 0.055188`.

## Source correspondence

* `arXiv.TeX`:
  - Equation (`\label{family_T1}`, lines 1119–1127): `jordanPhiT1`,
    `jordanPhiT1_decreasinglyStratified`.
  - Statement 4 (`\label{statement_T1}`, parts (i)–(v), lines 1132–1340):
    `statementT1_part_i`, `statementT1_part_ii`, `statementT1_part_iii`,
    `statementT1_part_iv_erratum_p2`, `statementT1_part_iv`, `statementT1_part_v`.

## Formalization Notes

* In Statement 4(iv) (`\label{statement_T1}`, `arXiv:2403.19693v2`, line 1206), the parameter
  range for the existence of a unique maximum of `φ_{p, 1}` on `(0, π / 2)` is written as the
  half-open interval `(p₁, p₂]` with `p₂ = 2 / π²`, whereas the proof in lines 1255–1323 works
  on the open interval `(p₁, p₂)` using `(∂φ_{p, 1} / ∂x)(π / 2) = -4 / π² + 2p < 0`. At the
  right endpoint `p = p₂ = 2 / π²`, `(∂φ_{p₂, 1} / ∂x)(π / 2) = 0`; combined with
  `∂²φ_{p₂, 1} / ∂x² < 0` on `(0, π / 2)`, this gives `∂φ_{p₂, 1} / ∂x > 0` throughout
  `(0, π / 2)`, so `φ_{p₂, 1}` is strictly increasing on `[0, π / 2]` and has neither a global
  nor a local maximum on `(0, π / 2)` (`statementT1_part_iv_erratum_p2`). Excluding `p = p₂`
  restores the unique interior maximum on `(0, π / 2)` for every `p ∈ [p₁, p₂)`
  (`statementT1_part_iv`) and more generally every `p ∈ (0, p₂)` (`statementT1_part_iv_open`).
-/

public section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2403_19693

/-! ### Threshold Constants and the Linear Family `φ_{p, 1}` -/

/-- Lower threshold parameter `p₁ = (π - 2) / π²` for the linear Jordan-type family. -/
noncomputable def p1T1 : ℝ := (Real.pi - 2) / Real.pi ^ 2

/-- Definitional unfolding of `p1T1`. -/
theorem p1T1_def : p1T1 = (Real.pi - 2) / Real.pi ^ 2 := by rw [p1T1]

/-- Identification `p1T1 = coeffA 1`. -/
theorem p1T1_eq_coeffA_one : p1T1 = coeffA 1 := by
  rw [p1T1_def, coeffA_apply]
  norm_num

/-- Strict lower decimal bound `0.11566 < p1T1`. -/
theorem p1T1_gt : (0.11566 : ℝ) < p1T1 := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  rw [p1T1_def, lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
  nlinarith

/-- Strict upper decimal bound `p1T1 < 0.11567`. -/
theorem p1T1_lt : p1T1 < (0.11567 : ℝ) := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  rw [p1T1_def, div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]
  nlinarith

/-- Certified five-digit decimal enclosure `0.11566 < p1T1 < 0.11567`. -/
theorem p1T1_bounds : (0.11566 : ℝ) < p1T1 ∧ p1T1 < 0.11567 := ⟨p1T1_gt, p1T1_lt⟩

/-- Strict positivity `0 < p1T1`. -/
theorem p1T1_pos : 0 < p1T1 := lt_trans (by norm_num) p1T1_gt

/-- Upper threshold parameter `p₂ = 2 / π²` for the linear Jordan-type family. -/
noncomputable def p2T1 : ℝ := 2 / Real.pi ^ 2

/-- Definitional unfolding of `p2T1`. -/
theorem p2T1_def : p2T1 = 2 / Real.pi ^ 2 := by rw [p2T1]

/-- Identification `p2T1 = coeffB 1`. -/
theorem p2T1_eq_coeffB_one : p2T1 = coeffB 1 := by
  rw [p2T1_def, coeffB_apply]
  norm_num

/-- Strict lower decimal bound `0.20264 < p2T1`. -/
theorem p2T1_gt : (0.20264 : ℝ) < p2T1 := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  rw [p2T1_def, lt_div_iff₀ (sq_pos_of_pos hpi0)]
  nlinarith

/-- Strict upper decimal bound `p2T1 < 0.20265`. -/
theorem p2T1_lt : p2T1 < (0.20265 : ℝ) := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  rw [p2T1_def, div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]
  nlinarith

/-- Certified five-digit decimal enclosure `0.20264 < p2T1 < 0.20265`. -/
theorem p2T1_bounds : (0.20264 : ℝ) < p2T1 ∧ p2T1 < 0.20265 := ⟨p2T1_gt, p2T1_lt⟩

/-- Strict ordering `p1T1 < p2T1`. -/
theorem p1T1_lt_p2T1 : p1T1 < p2T1 :=
  p1T1_lt.trans ((by norm_num : (0.11567 : ℝ) < 0.20264).trans p2T1_gt)

/-- Strict positivity `0 < p2T1`. -/
theorem p2T1_pos : 0 < p2T1 := p1T1_pos.trans p1T1_lt_p2T1

/-- Linear (`q = 1`) Jordan-type difference family
`φ_{p, 1}(x) = sinc x - 2 / π - p * (π - 2 * x)`. -/
noncomputable def jordanPhiT1 (p x : ℝ) : ℝ := jordanPhi p 1 x

/-- Definitional unfolding of `jordanPhiT1` as `jordanPhi p 1`. -/
theorem jordanPhiT1_def (p : ℝ) : jordanPhiT1 p = jordanPhi p 1 := by
  ext x
  rw [jordanPhiT1]

@[simp]
theorem jordanPhiT1_apply (p x : ℝ) :
    jordanPhiT1 p x = Real.sinc x - 2 / Real.pi - p * (Real.pi - 2 * x) := by
  rw [jordanPhiT1, jordanPhi_apply, Real.rpow_one, Real.rpow_one]

/-- Explicit `sin x / x` evaluation of `jordanPhiT1 p x` for `x ≠ 0`. -/
theorem jordanPhiT1_eq_div_of_ne_zero {p x : ℝ} (hx : x ≠ 0) :
    jordanPhiT1 p x = Real.sin x / x - 2 / Real.pi - p * (Real.pi - 2 * x) := by
  rw [jordanPhiT1_apply, Real.sinc_of_ne_zero hx]

/-- Value of `jordanPhiT1 p` at `x = 0`. -/
theorem jordanPhiT1_zero (p : ℝ) :
    jordanPhiT1 p 0 = 1 - 2 / Real.pi - p * Real.pi := by
  simp [Real.sinc_zero]

/-- Factored form `jordanPhiT1 p 0 = π * (p1T1 - p)`. -/
theorem jordanPhiT1_zero_eq_mul_sub (p : ℝ) :
    jordanPhiT1 p 0 = Real.pi * (p1T1 - p) := by
  rw [jordanPhiT1_zero, p1T1_def]
  field_simp [Real.pi_pos.ne']

/-- Value of `jordanPhiT1 p` at `x = π / 2`. -/
theorem jordanPhiT1_pi_div_two (p : ℝ) : jordanPhiT1 p (Real.pi / 2) = 0 := by
  rw [jordanPhiT1_def, jordanPhi_pi_div_two]

/-- Global continuity of `x ↦ jordanPhiT1 p x` on `ℝ`. -/
theorem continuous_jordanPhiT1 (p : ℝ) : Continuous (jordanPhiT1 p) := by
  have hfun : jordanPhiT1 p = fun x ↦ Real.sinc x - 2 / Real.pi - p * (Real.pi - 2 * x) :=
    funext (jordanPhiT1_apply p)
  rw [hfun]
  exact (Real.continuous_sinc.sub continuous_const).sub
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))

/-- Right-hand limit `φ_{p, 1}(0+) = jordanPhiT1 p 0`. -/
theorem tendsto_jordanPhiT1_zero_right (p : ℝ) :
    Tendsto (jordanPhiT1 p) (𝓝[>] 0) (𝓝 (jordanPhiT1 p 0)) :=
  (continuous_jordanPhiT1 p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Decreasing stratification of `jordanPhiT1` with respect to `p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem jordanPhiT1_decreasinglyStratified :
    DecreasinglyStratifiedOn jordanPhiT1 (Ioi 0) (Ioo 0 (Real.pi / 2)) :=
  jordanPhi_decreasinglyStratified_param zero_lt_one

/-! ### Derivatives, Strict Concavity, and Monotonicity at `p₂` -/

private lemma sincNumer₁_eq (x : ℝ) : sincNumer₁ x = x * Real.cos x - Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h1 : deriv Real.sinc x = sincNumer₁ x / x ^ 2 := deriv_sinc_of_ne_zero hx
    have h2 : deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2 :=
      (Real.hasDerivAt_sinc_of_ne_zero hx).deriv
    exact (div_left_inj₀ (pow_ne_zero 2 hx)).mp (h1.symm.trans h2)

/-- First spatial derivative of `jordanPhiT1 p` at any `x ≠ 0`. -/
theorem hasDerivAt_jordanPhiT1_x {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (jordanPhiT1 p) (sincNumer₁ x / x ^ 2 + 2 * p) x := by
  have hfun : jordanPhiT1 p = fun t ↦ Real.sinc t - 2 / Real.pi - p * (Real.pi - 2 * t) :=
    funext (jordanPhiT1_apply p)
  rw [hfun]
  have hsinc : HasDerivAt (fun t ↦ Real.sinc t - 2 / Real.pi) (sincNumer₁ x / x ^ 2) x := by
    rw [sincNumer₁_eq]
    exact (Real.hasDerivAt_sinc_of_ne_zero hx).sub_const (2 / Real.pi)
  have hlin : HasDerivAt (fun t : ℝ ↦ p * (Real.pi - 2 * t)) (-2 * p) x := by
    convert (((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub Real.pi).const_mul p using 1
    ring
  convert hsinc.sub hlin using 1
  ring

/-- Formula for `deriv (jordanPhiT1 p) x` away from `0`. -/
theorem deriv_jordanPhiT1_x {p x : ℝ} (hx : x ≠ 0) :
    deriv (jordanPhiT1 p) x = sincNumer₁ x / x ^ 2 + 2 * p :=
  (hasDerivAt_jordanPhiT1_x hx).deriv

/-- Derivative of `deriv (jordanPhiT1 p)` away from `0`. -/
theorem hasDerivAt_deriv_jordanPhiT1_x {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (jordanPhiT1 p)) (sincNumer₂ x / x ^ 3) x := by
  have heq : deriv (jordanPhiT1 p) =ᶠ[𝓝 x] fun t ↦ deriv Real.sinc t + 2 * p := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    rw [deriv_jordanPhiT1_x ht, deriv_sinc_of_ne_zero ht]
  exact ((hasDerivAt_deriv_sinc_of_ne_zero hx).add_const (2 * p)).congr_of_eventuallyEq heq

/-- Second spatial derivative formula `(φ_{p, 1})''(x) = sincNumer₂ x / x ^ 3` for `x ≠ 0`. -/
theorem iteratedDeriv_two_jordanPhiT1_x {p x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 (jordanPhiT1 p) x = sincNumer₂ x / x ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_jordanPhiT1_x hx).deriv]

/-- Strict negativity `(φ_{p, 1})''(x) < 0` on `(0, π / 2)` for every `p : ℝ`. -/
theorem iteratedDeriv_two_jordanPhiT1_neg (p : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    iteratedDeriv 2 (jordanPhiT1 p) x < 0 := by
  rw [iteratedDeriv_two_jordanPhiT1_x hx.1.ne']
  exact div_neg_of_neg_of_pos (sincNumer₂_neg_of_mem_Ioo hx) (pow_pos hx.1 3)

/-- Strict decrease of `deriv (jordanPhiT1 p)` on `(0, π / 2]`. -/
theorem strictAntiOn_deriv_jordanPhiT1 (p : ℝ) :
    StrictAntiOn (deriv (jordanPhiT1 p)) (Ioc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 2))
    (fun x hx ↦ (hasDerivAt_deriv_jordanPhiT1_x hx.1.ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_deriv_jordanPhiT1_x hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (sincNumer₂_neg_of_mem_Ioo hx) (pow_pos hx.1 3)

/-- Strict concavity of `jordanPhiT1 p` on `[0, π / 2]` for every `p : ℝ`. -/
theorem strictConcaveOn_jordanPhiT1 (p : ℝ) :
    StrictConcaveOn ℝ (Icc 0 (Real.pi / 2)) (jordanPhiT1 p) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 (Real.pi / 2))
    (continuous_jordanPhiT1 p).continuousOn ?_
  rw [interior_Icc]
  exact (strictAntiOn_deriv_jordanPhiT1 p).mono Ioo_subset_Ioc_self

/-- Endpoint derivative `deriv (jordanPhiT1 p) (π / 2) = 2 * (p - p2T1)`. -/
theorem deriv_jordanPhiT1_pi_div_two (p : ℝ) :
    deriv (jordanPhiT1 p) (Real.pi / 2) = 2 * (p - p2T1) := by
  rw [deriv_jordanPhiT1_x Real.pi_div_two_pos.ne', sincNumer₁_eq, Real.cos_pi_div_two,
    Real.sin_pi_div_two, p2T1_def]
  field_simp [Real.pi_pos.ne']
  ring

/-- Right-hand limit `lim_{x → 0+} deriv (jordanPhiT1 p) x = 2 * p`. -/
theorem tendsto_deriv_jordanPhiT1_zero_right (p : ℝ) :
    Tendsto (deriv (jordanPhiT1 p)) (𝓝[>] 0) (𝓝 (2 * p)) := by
  have hsinc : Tendsto (fun x : ℝ ↦ sincNumer₁ x / x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hlow : Tendsto (fun x : ℝ ↦ -x / 3) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ ↦ -x / 3) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ) / 3)) :=
        (continuous_neg.div_const (3 : ℝ)).tendsto (0 : ℝ)
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [le_div_iff₀ (sq_pos_of_pos hx.1)]
      nlinarith [(sincNumer₁_bounds hx.1.le hx.2.le).1]
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      exact div_nonpos_of_nonpos_of_nonneg (sincNumer₁_bounds hx.1.le hx.2.le).2 (sq_nonneg x)
  have hsum : Tendsto (fun x : ℝ ↦ sincNumer₁ x / x ^ 2 + 2 * p) (𝓝[>] 0) (𝓝 (2 * p)) := by
    simpa using hsinc.add (tendsto_const_nhds (x := 2 * p))
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (deriv_jordanPhiT1_x hx.ne').symm

/-- Strict positivity of `deriv (jordanPhiT1 p2T1)` on `(0, π / 2)`. -/
theorem deriv_jordanPhiT1_p2_pos {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < deriv (jordanPhiT1 p2T1) x := by
  have h := strictAntiOn_deriv_jordanPhiT1 p2T1 ⟨hx.1, hx.2.le⟩
    ⟨Real.pi_div_two_pos, le_rfl⟩ hx.2
  rwa [deriv_jordanPhiT1_pi_div_two, sub_self, mul_zero] at h

/-- Strict monotonicity of `jordanPhiT1 p2T1` on `[0, π / 2]`. -/
theorem strictMonoOn_jordanPhiT1_p2 :
    StrictMonoOn (jordanPhiT1 p2T1) (Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (continuous_jordanPhiT1 p2T1).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_jordanPhiT1_p2_pos hx

/-! ### Lower Bounds, Upper Bounds, Boundary Erratum, and Unique Interior Maximum -/

/-- Lower Jordan-type inequality chain (`sinc` form) for `p ∈ (0, p1T1]` on `(0, π / 2)`. -/
theorem statementT1_part_i_sinc {p x : ℝ} (hp : p ∈ Ioc 0 p1T1)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    2 / Real.pi + p * (Real.pi - 2 * x) ≤ 2 / Real.pi + p1T1 * (Real.pi - 2 * x) ∧
      2 / Real.pi + p1T1 * (Real.pi - 2 * x) < Real.sinc x := by
  have h1_mem : (1 : ℝ) ∈ Ioc 0 q1A :=
    ⟨zero_lt_one, le_of_lt ((by norm_num : (1 : ℝ) < 1.75193).trans q1A_gt)⟩
  have hA := (statementA_part_i h1_mem hx).2
  have hp1_pos : 0 < jordanPhiT1 p1T1 x := by
    have heq : jordanPhiT1 p1T1 x = jordanPhiA 1 x := by
      rw [jordanPhiT1_def, p1T1_eq_coeffA_one, jordanPhiA_def]
    exact (statementA_part_i h1_mem hx).1.trans_le (heq ▸ hA)
  have hle : jordanPhiT1 p1T1 x ≤ jordanPhiT1 p x := by
    rcases hp.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ((decreasinglyStratifiedOn_def _ _ _).mp jordanPhiT1_decreasinglyStratified
        x hx hp.1 p1T1_pos hlt).le
  rw [jordanPhiT1_apply] at hp1_pos hle
  rw [jordanPhiT1_apply] at hle
  exact ⟨by linarith, by linarith⟩

/-- Lower Jordan-type inequality chain (`sin x / x` form) for `p ∈ (0, p1T1]` on `(0, π / 2)`. -/
theorem statementT1_part_i {p x : ℝ} (hp : p ∈ Ioc 0 p1T1)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    2 / Real.pi + p * (Real.pi - 2 * x) ≤ 2 / Real.pi + p1T1 * (Real.pi - 2 * x) ∧
      2 / Real.pi + p1T1 * (Real.pi - 2 * x) < Real.sin x / x := by
  rw [← Real.sinc_of_ne_zero hx.1.ne']
  exact statementT1_part_i_sinc hp hx

/-- Sharpness of `p1T1`: for every `p > p1T1`, there exists `x ∈ (0, π / 2)` where
`jordanPhiT1 p x < 0` (equivalently `Real.sin x / x < 2 / π + p * (π - 2 * x)`). -/
theorem statementT1_p1_best {p : ℝ} (hp : p1T1 < p) :
    ∃ x ∈ Ioo 0 (Real.pi / 2),
      jordanPhiT1 p x < 0 ∧ Real.sin x / x < 2 / Real.pi + p * (Real.pi - 2 * x) := by
  have h0_neg : jordanPhiT1 p 0 < 0 := by
    rw [jordanPhiT1_zero_eq_mul_sub]
    exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hp)
  have hev : ∀ᶠ x in 𝓝[>] 0, jordanPhiT1 p x < 0 :=
    (tendsto_jordanPhiT1_zero_right p) (Iio_mem_nhds h0_neg)
  obtain ⟨x, hx_neg, hx_oo⟩ := (hev.and (Ioo_mem_nhdsGT Real.pi_div_two_pos)).exists
  refine ⟨x, hx_oo, hx_neg, ?_⟩
  rw [jordanPhiT1_eq_div_of_ne_zero hx_oo.1.ne'] at hx_neg
  linarith

/-- Upper Jordan-type inequality chain (`sinc` form) for `p ∈ [p2T1, ∞)` on `(0, π / 2)`. -/
theorem statementT1_part_iii_sinc {p x : ℝ} (hp : p ∈ Ici p2T1)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.sinc x < 2 / Real.pi + p2T1 * (Real.pi - 2 * x) ∧
      2 / Real.pi + p2T1 * (Real.pi - 2 * x) ≤ 2 / Real.pi + p * (Real.pi - 2 * x) := by
  have h1_mem : (1 : ℝ) ∈ Ioc 0 q1B := ⟨zero_lt_one, one_lt_q1B.le⟩
  have hp2_neg : jordanPhiT1 p2T1 x < 0 := by
    have heq : jordanPhiT1 p2T1 x = jordanPhiB 1 x := by
      rw [jordanPhiT1_def, p2T1_eq_coeffB_one, jordanPhiB_def]
    rw [heq]
    exact (jordanPhiB_le_jordanPhiB_q1 h1_mem hx).trans_lt (jordanPhiB_q1_neg hx)
  have hle : jordanPhiT1 p x ≤ jordanPhiT1 p2T1 x := by
    rcases hp.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ((decreasinglyStratifiedOn_def _ _ _).mp jordanPhiT1_decreasinglyStratified
        x hx p2T1_pos (p2T1_pos.trans hlt) hlt).le
  rw [jordanPhiT1_apply] at hp2_neg hle
  rw [jordanPhiT1_apply] at hle
  exact ⟨by linarith, by linarith⟩

/-- Upper Jordan-type inequality chain (`sin x / x` form) for `p ∈ [p2T1, ∞)` on `(0, π / 2)`. -/
theorem statementT1_part_iii {p x : ℝ} (hp : p ∈ Ici p2T1)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.sin x / x < 2 / Real.pi + p2T1 * (Real.pi - 2 * x) ∧
      2 / Real.pi + p2T1 * (Real.pi - 2 * x) ≤ 2 / Real.pi + p * (Real.pi - 2 * x) := by
  rw [← Real.sinc_of_ne_zero hx.1.ne']
  exact statementT1_part_iii_sinc hp hx

/-- Boundary counterexample at `p = p2T1 ∈ (p1T1, p2T1]`: `jordanPhiT1 p2T1` has strictly
positive derivative on `(0, π / 2)`, is strictly increasing on `[0, π / 2]`, and attains neither
a global maximum nor a local maximum at any point of `(0, π / 2)`. -/
theorem statementT1_part_iv_erratum_p2 :
    StrictMonoOn (jordanPhiT1 p2T1) (Icc 0 (Real.pi / 2)) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), 0 < deriv (jordanPhiT1 p2T1) x) ∧
      (¬ ∃ m ∈ Ioo 0 (Real.pi / 2), IsMaxOn (jordanPhiT1 p2T1) (Ioo 0 (Real.pi / 2)) m) ∧
      (¬ ∃ m ∈ Ioo 0 (Real.pi / 2), IsLocalMax (jordanPhiT1 p2T1) m) := by
  refine ⟨strictMonoOn_jordanPhiT1_p2, fun x hx ↦ deriv_jordanPhiT1_p2_pos hx, ?_, ?_⟩
  · rintro ⟨m, hm, hmax⟩
    let y : ℝ := (m + Real.pi / 2) / 2
    have hy : y ∈ Ioo 0 (Real.pi / 2) := by
      dsimp only [y]; exact ⟨by linarith [hm.1, hm.2], by linarith [hm.2]⟩
    have hmy : m < y := by dsimp only [y]; linarith [hm.2]
    have hlt : jordanPhiT1 p2T1 m < jordanPhiT1 p2T1 y :=
      strictMonoOn_jordanPhiT1_p2 ⟨hm.1.le, hm.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hmy
    have hle : jordanPhiT1 p2T1 y ≤ jordanPhiT1 p2T1 m := hmax hy
    linarith
  · rintro ⟨m, hm, hlmax⟩
    linarith [deriv_jordanPhiT1_p2_pos hm, hlmax.deriv_eq_zero]

private lemma exists_unique_crit_jordanPhiT1 {p : ℝ} (hp : p ∈ Ioo 0 p2T1) :
    ∃ m ∈ Ioo 0 (Real.pi / 2),
      deriv (jordanPhiT1 p) m = 0 ∧
      StrictMonoOn (jordanPhiT1 p) (Icc 0 m) ∧
      StrictAntiOn (jordanPhiT1 p) (Icc m (Real.pi / 2)) ∧
      0 < jordanPhiT1 p m ∧
      (∀ x ∈ Icc 0 (Real.pi / 2), x ≠ m → jordanPhiT1 p x < jordanPhiT1 p m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiT1 p) x = 0 ↔ x = m) := by
  have hev0 : ∀ᶠ a in 𝓝[>] 0, 0 < deriv (jordanPhiT1 p) a :=
    (tendsto_deriv_jordanPhiT1_zero_right p) (Ioi_mem_nhds (mul_pos two_pos hp.1))
  obtain ⟨a, ha_pos, ha_oo⟩ := (hev0.and (Ioo_mem_nhdsGT Real.pi_div_two_pos)).exists
  have hpi_neg : deriv (jordanPhiT1 p) (Real.pi / 2) < 0 := by
    rw [deriv_jordanPhiT1_pi_div_two]
    linarith [hp.2]
  have hcont_d : ContinuousOn (deriv (jordanPhiT1 p)) (Icc a (Real.pi / 2)) :=
    fun x hx ↦ (hasDerivAt_deriv_jordanPhiT1_x (ha_oo.1.trans_le hx.1).ne')
      |>.continuousAt.continuousWithinAt
  obtain ⟨m, hm_ab, hdm⟩ :=
    intermediate_value_Ioo' ha_oo.2.le hcont_d ⟨hpi_neg, ha_pos⟩
  have hm_oo : m ∈ Ioo 0 (Real.pi / 2) := ⟨ha_oo.1.trans hm_ab.1, hm_ab.2⟩
  have hd_pos : ∀ x ∈ Ioo 0 m, 0 < deriv (jordanPhiT1 p) x := fun x hx ↦ by
    have hgt := strictAntiOn_deriv_jordanPhiT1 p ⟨hx.1, hx.2.le.trans hm_oo.2.le⟩
      ⟨hm_oo.1, hm_oo.2.le⟩ hx.2
    rwa [hdm] at hgt
  have hd_neg : ∀ x ∈ Ioo m (Real.pi / 2), deriv (jordanPhiT1 p) x < 0 := fun x hx ↦ by
    have hlt := strictAntiOn_deriv_jordanPhiT1 p ⟨hm_oo.1, hm_oo.2.le⟩
      ⟨hm_oo.1.trans hx.1, hx.2.le⟩ hx.1
    rwa [hdm] at hlt
  have hmono : StrictMonoOn (jordanPhiT1 p) (Icc 0 m) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 m)
      (continuous_jordanPhiT1 p).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hd_pos x hx
  have hanti : StrictAntiOn (jordanPhiT1 p) (Icc m (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc m (Real.pi / 2))
      (continuous_jordanPhiT1 p).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hd_neg x hx
  have hgmax : ∀ x ∈ Icc 0 (Real.pi / 2), x ≠ m → jordanPhiT1 p x < jordanPhiT1 p m := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hx.1, hlt.le⟩ (right_mem_Icc.mpr hm_oo.1.le) hlt
    · exact hanti (left_mem_Icc.mpr hm_oo.2.le) ⟨hgt.le, hx.2⟩ hgt
  have hm_pos : 0 < jordanPhiT1 p m := by
    have h := hgmax (Real.pi / 2) (right_mem_Icc.mpr Real.pi_div_two_pos.le) hm_oo.2.ne'
    rwa [jordanPhiT1_pi_div_two] at h
  have hcrit : ∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiT1 p) x = 0 ↔ x = m := fun x hx ↦ by
    refine ⟨fun hd0 ↦ ?_, by rintro rfl; exact hdm⟩
    rcases lt_trichotomy x m with hlt | rfl | hgt
    · exact ((hd_pos x ⟨hx.1, hlt⟩).ne' hd0).elim
    · rfl
    · exact ((hd_neg x ⟨hgt, hx.2⟩).ne hd0).elim
  exact ⟨m, hm_oo, hdm, hmono, hanti, hm_pos, hgmax, hcrit⟩

/-- Existence and uniqueness of the global maximum of `jordanPhiT1 p` on `(0, π / 2)` for every
`p ∈ (0, p2T1)`. -/
theorem existsUnique_isMaxOn_jordanPhiT1 {p : ℝ} (hp : p ∈ Ioo 0 p2T1) :
    ∃! m ∈ Ioo 0 (Real.pi / 2), IsMaxOn (jordanPhiT1 p) (Ioo 0 (Real.pi / 2)) m := by
  obtain ⟨m, hm_oo, _, _, _, _, hgmax, _⟩ := exists_unique_crit_jordanPhiT1 hp
  have hismax : IsMaxOn (jordanPhiT1 p) (Ioo 0 (Real.pi / 2)) m := fun x hx ↦ by
    by_cases hxm : x = m
    · subst hxm; exact le_rfl
    · exact (hgmax x ⟨hx.1.le, hx.2.le⟩ hxm).le
  refine ⟨m, ⟨hm_oo, hismax⟩, fun m' ⟨hm'_oo, hmax'⟩ ↦ ?_⟩
  by_contra hne
  have hle : jordanPhiT1 p m ≤ jordanPhiT1 p m' := hmax' hm_oo
  linarith [hgmax m' ⟨hm'_oo.1.le, hm'_oo.2.le⟩ hne]

/-- Sharp unique-maximum theorem for `jordanPhiT1 p` on `(0, π / 2)` across the full open
parameter interval `p ∈ (0, p2T1)`, including global and local extremum characterizations. -/
theorem statementT1_part_iv_open {p : ℝ} (hp : p ∈ Ioo 0 p2T1) :
    ∃! m ∈ Ioo 0 (Real.pi / 2),
      IsMaxOn (jordanPhiT1 p) (Ioo 0 (Real.pi / 2)) m ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMax (jordanPhiT1 p) x ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMin (jordanPhiT1 p) x) := by
  obtain ⟨m, hm_oo, _, hmono, hanti, _, hgmax, hcrit⟩ := exists_unique_crit_jordanPhiT1 hp
  have hismax : IsMaxOn (jordanPhiT1 p) (Ioo 0 (Real.pi / 2)) m := fun x hx ↦ by
    by_cases hxm : x = m
    · subst hxm; exact le_rfl
    · exact (hgmax x ⟨hx.1.le, hx.2.le⟩ hxm).le
  have hlmax : ∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMax (jordanPhiT1 p) x ↔ x = m := fun x hx ↦ by
    refine ⟨fun h ↦ (hcrit x hx).mp h.deriv_eq_zero, ?_⟩
    rintro rfl
    refine Filter.mem_of_superset (Ioo_mem_nhds hm_oo.1 hm_oo.2) fun y hy ↦ ?_
    rcases le_or_gt y x with hle | hgt
    · exact hmono.monotoneOn ⟨hy.1.le, hle⟩ (right_mem_Icc.mpr hm_oo.1.le) hle
    · exact hanti.antitoneOn (left_mem_Icc.mpr hm_oo.2.le) ⟨hgt.le, hy.2.le⟩ hgt.le
  have hlmin : ∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMin (jordanPhiT1 p) x := fun x hx hmin ↦ by
    rw [(hcrit x hx).mp hmin.deriv_eq_zero] at hmin
    obtain ⟨y, hy, hle⟩ := Filter.Eventually.exists
      (Filter.inter_mem (Ioo_mem_nhdsGT hm_oo.2) (hmin.filter_mono nhdsWithin_le_nhds))
    simp only [Set.mem_ofPred_eq] at hle
    linarith [hanti (left_mem_Icc.mpr hm_oo.2.le) ⟨hy.1.le, hy.2.le⟩ hy.1]
  refine ⟨m, ⟨hm_oo, hismax, hlmax, hlmin⟩, fun m' ⟨hm'_oo, hmax', _, _⟩ ↦ ?_⟩
  exact (existsUnique_isMaxOn_jordanPhiT1 hp).unique ⟨hm'_oo, hmax'⟩ ⟨hm_oo, hismax⟩

/-- Repaired unique-maximum theorem for `jordanPhiT1 p` on `(0, π / 2)` for `p ∈ [p1T1, p2T1)`. -/
theorem statementT1_part_iv {p : ℝ} (hp : p ∈ Ico p1T1 p2T1) :
    ∃! m ∈ Ioo 0 (Real.pi / 2),
      IsMaxOn (jordanPhiT1 p) (Ioo 0 (Real.pi / 2)) m ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMax (jordanPhiT1 p) x ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMin (jordanPhiT1 p) x) :=
  statementT1_part_iv_open ⟨p1T1_pos.trans_le hp.1, hp.2⟩

/-- Sharpness of `p2T1`: for every `p ∈ (0, p2T1)`, there exists `x ∈ (0, π / 2)` where
`0 < jordanPhiT1 p x` (equivalently `2 / π + p * (π - 2 * x) < Real.sin x / x`). -/
theorem statementT1_p2_best {p : ℝ} (hp : p ∈ Ioo 0 p2T1) :
    ∃ x ∈ Ioo 0 (Real.pi / 2),
      0 < jordanPhiT1 p x ∧ 2 / Real.pi + p * (Real.pi - 2 * x) < Real.sin x / x := by
  obtain ⟨m, hm_oo, _, _, _, hm_pos, _, _⟩ := exists_unique_crit_jordanPhiT1 hp
  refine ⟨m, hm_oo, hm_pos, ?_⟩
  have hm_pos' := hm_pos
  rw [jordanPhiT1_eq_div_of_ne_zero hm_oo.1.ne'] at hm_pos'
  linarith

/-- Existence and uniqueness of the root `x₀ ∈ (0, π / 2)` of `jordanPhiT1 p` for
`p ∈ (p1T1, p2T1)`. -/
theorem existsUnique_zero_jordanPhiT1 {p : ℝ} (hp : p ∈ Ioo p1T1 p2T1) :
    ∃! x₀ ∈ Ioo 0 (Real.pi / 2), jordanPhiT1 p x₀ = 0 := by
  obtain ⟨m, hm_oo, _, hmono, hanti, hm_pos, _, _⟩ :=
    exists_unique_crit_jordanPhiT1 ⟨p1T1_pos.trans hp.1, hp.2⟩
  have h0_neg : jordanPhiT1 p 0 < 0 := by
    rw [jordanPhiT1_zero_eq_mul_sub]
    exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hp.1)
  obtain ⟨x₀, hx₀_m, hx₀_zero⟩ := intermediate_value_Ioo hm_oo.1.le
    (continuous_jordanPhiT1 p).continuousOn ⟨h0_neg, hm_pos⟩
  have hpos_right : ∀ x ∈ Ioo x₀ (Real.pi / 2), 0 < jordanPhiT1 p x := fun x hx ↦ by
    rcases le_or_gt x m with hle | hgt
    · have h := hmono ⟨hx₀_m.1.le, hx₀_m.2.le⟩ ⟨(hx₀_m.1.trans hx.1).le, hle⟩ hx.1
      rwa [hx₀_zero] at h
    · have h := hanti ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hm_oo.2.le) hx.2
      rwa [jordanPhiT1_pi_div_two] at h
  have hneg_left : ∀ x ∈ Ioo 0 x₀, jordanPhiT1 p x < 0 := fun x hx ↦ by
    have h := hmono ⟨hx.1.le, hx.2.le.trans hx₀_m.2.le⟩ ⟨hx₀_m.1.le, hx₀_m.2.le⟩ hx.2
    rwa [hx₀_zero] at h
  refine ⟨x₀, ⟨⟨hx₀_m.1, hx₀_m.2.trans hm_oo.2⟩, hx₀_zero⟩, fun y ⟨hy_oo, hy_zero⟩ ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · linarith [hneg_left y ⟨hy_oo.1, hlt⟩]
  · rfl
  · linarith [hpos_right y ⟨hgt, hy_oo.2⟩]

/-- Unique interior zero and sign separation (`sinc` form) of `jordanPhiT1 p` on `(0, π / 2)`
for `p ∈ (p1T1, p2T1)`. -/
theorem statementT1_part_ii_sinc {p : ℝ} (hp : p ∈ Ioo p1T1 p2T1) :
    ∃! x₀ ∈ Ioo 0 (Real.pi / 2),
      jordanPhiT1 p x₀ = 0 ∧
      (∀ x ∈ Ioo 0 x₀, Real.sinc x < 2 / Real.pi + p * (Real.pi - 2 * x)) ∧
      (∀ x ∈ Ioo x₀ (Real.pi / 2), 2 / Real.pi + p * (Real.pi - 2 * x) < Real.sinc x) := by
  obtain ⟨m, hm_oo, _, hmono, hanti, hm_pos, _, _⟩ :=
    exists_unique_crit_jordanPhiT1 ⟨p1T1_pos.trans hp.1, hp.2⟩
  have h0_neg : jordanPhiT1 p 0 < 0 := by
    rw [jordanPhiT1_zero_eq_mul_sub]
    exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hp.1)
  obtain ⟨x₀, hx₀_m, hx₀_zero⟩ := intermediate_value_Ioo hm_oo.1.le
    (continuous_jordanPhiT1 p).continuousOn ⟨h0_neg, hm_pos⟩
  have hneg_left : ∀ x ∈ Ioo 0 x₀, jordanPhiT1 p x < 0 := fun x hx ↦ by
    have h := hmono ⟨hx.1.le, hx.2.le.trans hx₀_m.2.le⟩ ⟨hx₀_m.1.le, hx₀_m.2.le⟩ hx.2
    rwa [hx₀_zero] at h
  have hpos_right : ∀ x ∈ Ioo x₀ (Real.pi / 2), 0 < jordanPhiT1 p x := fun x hx ↦ by
    rcases le_or_gt x m with hle | hgt
    · have h := hmono ⟨hx₀_m.1.le, hx₀_m.2.le⟩ ⟨(hx₀_m.1.trans hx.1).le, hle⟩ hx.1
      rwa [hx₀_zero] at h
    · have h := hanti ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hm_oo.2.le) hx.2
      rwa [jordanPhiT1_pi_div_two] at h
  refine ⟨x₀, ⟨⟨hx₀_m.1, hx₀_m.2.trans hm_oo.2⟩, hx₀_zero, fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    fun y ⟨hy_oo, hy_zero, _, _⟩ ↦ ?_⟩
  · have h := hneg_left x hx; rw [jordanPhiT1_apply] at h; linarith
  · have h := hpos_right x hx; rw [jordanPhiT1_apply] at h; linarith
  · exact (existsUnique_zero_jordanPhiT1 hp).unique ⟨hy_oo, hy_zero⟩
      ⟨⟨hx₀_m.1, hx₀_m.2.trans hm_oo.2⟩, hx₀_zero⟩

/-- Unique interior zero and sign separation (`sin x / x` form) of `jordanPhiT1 p` on
`(0, π / 2)` for `p ∈ (p1T1, p2T1)`. -/
theorem statementT1_part_ii {p : ℝ} (hp : p ∈ Ioo p1T1 p2T1) :
    ∃! x₀ ∈ Ioo 0 (Real.pi / 2),
      jordanPhiT1 p x₀ = 0 ∧
      (∀ x ∈ Ioo 0 x₀, Real.sin x / x < 2 / Real.pi + p * (Real.pi - 2 * x)) ∧
      (∀ x ∈ Ioo x₀ (Real.pi / 2), 2 / Real.pi + p * (Real.pi - 2 * x) < Real.sin x / x) := by
  obtain ⟨x₀, ⟨hx₀_oo, hx₀_zero, hleft, hright⟩, _⟩ := statementT1_part_ii_sinc hp
  refine ⟨x₀, ⟨hx₀_oo, hx₀_zero,
    fun x hx ↦ by rw [← Real.sinc_of_ne_zero hx.1.ne']; exact hleft x hx,
    fun x hx ↦ by rw [← Real.sinc_of_ne_zero (hx₀_oo.1.trans hx.1).ne']; exact hright x hx⟩,
    fun y ⟨hy_oo, hy_zero, _, _⟩ ↦ ?_⟩
  exact (existsUnique_zero_jordanPhiT1 hp).unique ⟨hy_oo, hy_zero⟩ ⟨hx₀_oo, hx₀_zero⟩

/-! ### Equioscillation, Minimax Optimality, and Certified Decimal Enclosures -/

private noncomputable def maxPointT1 (p : ℝ) : ℝ :=
  if hp : p ∈ Ioo 0 p2T1 then Classical.choose (exists_unique_crit_jordanPhiT1 hp)
  else Real.pi / 4

private lemma maxPointT1_spec {p : ℝ} (hp : p ∈ Ioo 0 p2T1) :
    maxPointT1 p ∈ Ioo 0 (Real.pi / 2) ∧
    deriv (jordanPhiT1 p) (maxPointT1 p) = 0 ∧
    StrictMonoOn (jordanPhiT1 p) (Icc 0 (maxPointT1 p)) ∧
    StrictAntiOn (jordanPhiT1 p) (Icc (maxPointT1 p) (Real.pi / 2)) ∧
    0 < jordanPhiT1 p (maxPointT1 p) ∧
    (∀ x ∈ Icc 0 (Real.pi / 2), x ≠ maxPointT1 p →
      jordanPhiT1 p x < jordanPhiT1 p (maxPointT1 p)) ∧
    (∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiT1 p) x = 0 ↔ x = maxPointT1 p) := by
  rw [maxPointT1]
  split_ifs
  exact Classical.choose_spec (exists_unique_crit_jordanPhiT1 hp)

private lemma maxPointT1_isMaxOn {p : ℝ} (hp : p ∈ Ioo 0 p2T1) :
    IsMaxOn (jordanPhiT1 p) (Ioo 0 (Real.pi / 2)) (maxPointT1 p) := fun x hx ↦ by
  by_cases hxm : x = maxPointT1 p
  · subst hxm; exact le_rfl
  · exact ((maxPointT1_spec hp).2.2.2.2.2.1 x ⟨hx.1.le, hx.2.le⟩ hxm).le

private noncomputable def maxValT1 (p : ℝ) : ℝ := jordanPhiT1 p (maxPointT1 p)
private noncomputable def negEndT1 (p : ℝ) : ℝ := -jordanPhiT1 p 0
private noncomputable def gapT1 (p : ℝ) : ℝ := negEndT1 p - maxValT1 p

private lemma negEndT1_eq (p : ℝ) : negEndT1 p = p * Real.pi + 2 / Real.pi - 1 := by
  rw [negEndT1, jordanPhiT1_zero]
  ring

private lemma negEndT1_pos {p : ℝ} (hp : p1T1 < p) : 0 < negEndT1 p := by
  rw [negEndT1, jordanPhiT1_zero_eq_mul_sub]
  have : Real.pi * (p1T1 - p) < 0 := mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hp)
  linarith

private lemma strictMonoOn_negEndT1 : StrictMonoOn negEndT1 univ := fun p₁ _ p₂ _ hp ↦ by
  rw [negEndT1_eq, negEndT1_eq]
  nlinarith [Real.pi_pos]

private lemma strictAntiOn_maxValT1 : StrictAntiOn maxValT1 (Ioo 0 p2T1) :=
    fun p₁ hp₁ p₂ hp₂ hp ↦ by
  have hm₂ := (maxPointT1_spec hp₂).1
  calc maxValT1 p₂ = jordanPhiT1 p₂ (maxPointT1 p₂) := rfl
    _ < jordanPhiT1 p₁ (maxPointT1 p₂) :=
      (decreasinglyStratifiedOn_def _ _ _).mp jordanPhiT1_decreasinglyStratified
        (maxPointT1 p₂) hm₂ hp₁.1 hp₂.1 hp
    _ ≤ maxValT1 p₁ := maxPointT1_isMaxOn hp₁ hm₂

private lemma strictMonoOn_gapT1 : StrictMonoOn gapT1 (Ioo p1T1 p2T1) :=
    fun p₁ hp₁ p₂ hp₂ hp ↦ by
  rw [gapT1, gapT1]
  linarith [strictMonoOn_negEndT1 trivial trivial hp,
    strictAntiOn_maxValT1 ⟨p1T1_pos.trans hp₁.1, hp₁.2⟩ ⟨p1T1_pos.trans hp₂.1, hp₂.2⟩ hp]

private lemma jordanPhiT1_p_lipschitz (p₁ p₂ : ℝ) {x : ℝ} (hx : x ∈ Icc 0 (Real.pi / 2)) :
    |jordanPhiT1 p₁ x - jordanPhiT1 p₂ x| ≤ Real.pi * |p₁ - p₂| := by
  have hdiff : jordanPhiT1 p₁ x - jordanPhiT1 p₂ x = (p₂ - p₁) * (Real.pi - 2 * x) := by
    rw [jordanPhiT1_apply, jordanPhiT1_apply]
    ring
  have hb0 : 0 ≤ Real.pi - 2 * x := by linarith [hx.2]
  have hb1 : Real.pi - 2 * x ≤ Real.pi := by linarith [hx.1]
  rw [hdiff, abs_mul, abs_sub_comm p₂ p₁, abs_of_nonneg hb0, mul_comm]
  exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)

private lemma continuousOn_gapT1 : ContinuousOn gapT1 (Ioo p1T1 p2T1) := by
  have hmax_cont : ContinuousOn maxValT1 (Ioo p1T1 p2T1) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    refine ⟨ε / Real.pi, div_pos hε Real.pi_pos, fun p' hp' hdist ↦ ?_⟩
    have hp0 : p ∈ Ioo 0 p2T1 := ⟨p1T1_pos.trans hp.1, hp.2⟩
    have hp'0 : p' ∈ Ioo 0 p2T1 := ⟨p1T1_pos.trans hp'.1, hp'.2⟩
    have hm := (maxPointT1_spec hp0).1
    have hm' := (maxPointT1_spec hp'0).1
    have hlip1 := jordanPhiT1_p_lipschitz p' p ⟨hm'.1.le, hm'.2.le⟩
    have hlip2 := jordanPhiT1_p_lipschitz p p' ⟨hm.1.le, hm.2.le⟩
    have hmax1 : jordanPhiT1 p (maxPointT1 p') ≤ jordanPhiT1 p (maxPointT1 p) :=
      maxPointT1_isMaxOn hp0 hm'
    have hmax2 : jordanPhiT1 p' (maxPointT1 p) ≤ jordanPhiT1 p' (maxPointT1 p') :=
      maxPointT1_isMaxOn hp'0 hm
    rw [Real.dist_eq] at hdist ⊢
    have hpidist : Real.pi * |p' - p| < ε := (lt_div_iff₀' Real.pi_pos).mp hdist
    have h1 : maxValT1 p' - maxValT1 p ≤ Real.pi * |p' - p| := by
      have hsub : maxValT1 p' - maxValT1 p ≤
          jordanPhiT1 p' (maxPointT1 p') - jordanPhiT1 p (maxPointT1 p') := by
        rw [maxValT1, maxValT1]; linarith
      exact hsub.trans ((le_abs_self _).trans hlip1)
    have h2 : maxValT1 p - maxValT1 p' ≤ Real.pi * |p' - p| := by
      have hsub : maxValT1 p - maxValT1 p' ≤
          jordanPhiT1 p (maxPointT1 p) - jordanPhiT1 p' (maxPointT1 p) := by
        rw [maxValT1, maxValT1]; linarith
      rw [abs_sub_comm p p'] at hlip2
      exact hsub.trans ((le_abs_self _).trans hlip2)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hneg_cont : ContinuousOn negEndT1 (Ioo p1T1 p2T1) := by
    have hfun : negEndT1 = fun p ↦ p * Real.pi + 2 / Real.pi - 1 := funext negEndT1_eq
    rw [hfun]
    exact (((continuous_id.mul continuous_const).add continuous_const).sub
      continuous_const).continuousOn
  exact hneg_cont.sub hmax_cont

/-- Concave tangent-line upper bound for `jordanPhiT1 p` on `(0, π / 2)`. -/
private lemma jordanPhiT1_le_tangent (p : ℝ) {x y : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2)) (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    jordanPhiT1 p x ≤ jordanPhiT1 p y + deriv (jordanPhiT1 p) y * (x - y) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (jordanPhiT1 p)
      (deriv (jordanPhiT1 p)) hlt (continuous_jordanPhiT1 p).continuousOn
      fun t ht ↦ (hasDerivAt_jordanPhiT1_x (hx.1.trans ht.1).ne').differentiableAt.hasDerivAt
    have hcd : deriv (jordanPhiT1 p) y < deriv (jordanPhiT1 p) c :=
      strictAntiOn_deriv_jordanPhiT1 p ⟨hx.1.trans hc.1, hc.2.le.trans hy.2.le⟩
        ⟨hy.1, hy.2.le⟩ hc.2
    have hdiff : deriv (jordanPhiT1 p) c * (y - x) = jordanPhiT1 p y - jordanPhiT1 p x :=
      (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
    have hmul : deriv (jordanPhiT1 p) y * (y - x) < deriv (jordanPhiT1 p) c * (y - x) :=
      mul_lt_mul_of_pos_right hcd (sub_pos.mpr hlt)
    linarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (jordanPhiT1 p)
      (deriv (jordanPhiT1 p)) hgt (continuous_jordanPhiT1 p).continuousOn
      fun t ht ↦ (hasDerivAt_jordanPhiT1_x (hy.1.trans ht.1).ne').differentiableAt.hasDerivAt
    have hcd : deriv (jordanPhiT1 p) c < deriv (jordanPhiT1 p) y :=
      strictAntiOn_deriv_jordanPhiT1 p ⟨hy.1, hy.2.le⟩
        ⟨hy.1.trans hc.1, hc.2.le.trans hx.2.le⟩ hc.1
    have hdiff : deriv (jordanPhiT1 p) c * (x - y) = jordanPhiT1 p x - jordanPhiT1 p y :=
      (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
    have hmul : deriv (jordanPhiT1 p) c * (x - y) < deriv (jordanPhiT1 p) y * (x - y) :=
      mul_lt_mul_of_pos_right hcd (sub_pos.mpr hgt)
    linarith

private lemma sinPoly_six_eq (x : ℝ) :
    sinPoly 6 x =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 := by
  simp only [sinPoly_succ, sinPoly_zero]; norm_num [Nat.factorial]; ring

private lemma sinPoly_seven_eq (x : ℝ) :
    sinPoly 7 x = sinPoly 6 x + x ^ 13 / 6227020800 := by
  rw [sinPoly_succ 6 x]; norm_num [Nat.factorial]

private lemma cosPoly_five_eq (x : ℝ) :
    cosPoly 5 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  simp only [cosPoly_succ, cosPoly_zero]; norm_num [Nat.factorial]; ring

private lemma cosPoly_six_eq (x : ℝ) :
    cosPoly 6 x = cosPoly 5 x - x ^ 10 / 3628800 := by
  rw [cosPoly_succ 5 x]; norm_num [Nat.factorial]; ring

private noncomputable def piLo : ℝ := 833719 / 265381
private noncomputable def piHi : ℝ := 312689 / 99532
private noncomputable def pLoT1 : ℝ := 1332342 / 10000000
private noncomputable def pHiT1 : ℝ := 13323439 / 100000000
private noncomputable def xLoT1 : ℝ := 86172 / 100000
private noncomputable def xHiT1 : ℝ := 2474 / 2871
private noncomputable def deltaT1 : ℝ := 3 / 40000000

private lemma piLo_lt_pi : piLo < Real.pi :=
  lt_trans (by rw [piLo]; norm_num) Real.pi_gt_d20

private lemma pi_lt_piHi : Real.pi < piHi :=
  lt_trans Real.pi_lt_d20 (by rw [piHi]; norm_num)

private lemma piLo_pos : 0 < piLo := by rw [piLo]; norm_num

private lemma pLoT1_mem_Ioo : pLoT1 ∈ Ioo p1T1 p2T1 :=
  ⟨p1T1_lt.trans (by rw [pLoT1]; norm_num : (0.11567 : ℝ) < pLoT1),
    (by rw [pLoT1]; norm_num : pLoT1 < 0.20264).trans p2T1_gt⟩

private lemma pHiT1_mem_Ioo : pHiT1 ∈ Ioo p1T1 p2T1 :=
  ⟨p1T1_lt.trans (by rw [pHiT1]; norm_num : (0.11567 : ℝ) < pHiT1),
    (by rw [pHiT1]; norm_num : pHiT1 < 0.20264).trans p2T1_gt⟩

private lemma gapT1_pLoT1_neg : gapT1 pLoT1 < 0 := by
  have hx₀_oo : xLoT1 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by rw [xLoT1]; norm_num, by rw [xLoT1]; linarith [Real.pi_gt_d6]⟩
  have hmax : jordanPhiT1 pLoT1 xLoT1 ≤ jordanPhiT1 pLoT1 (maxPointT1 pLoT1) :=
    maxPointT1_isMaxOn ⟨p1T1_pos.trans pLoT1_mem_Ioo.1, pLoT1_mem_Ioo.2⟩ hx₀_oo
  have hsin_lb : sinPoly 6 xLoT1 < Real.sin xLoT1 := sinPoly_even_lt_sin 2 hx₀_oo.1
  have hsin_div : sinPoly 6 xLoT1 / xLoT1 < Real.sin xLoT1 / xLoT1 :=
    div_lt_div_of_pos_right hsin_lb hx₀_oo.1
  have hpi_inv : 4 / Real.pi < 4 / piLo :=
    div_lt_div_of_pos_left (by norm_num) piLo_pos piLo_lt_pi
  have hmul_pi : 2 * pLoT1 * (Real.pi - xLoT1) < 2 * pLoT1 * (piHi - xLoT1) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right pi_lt_piHi xLoT1) (by rw [pLoT1]; norm_num)
  have hnum : 4 / piLo - 1 + 2 * pLoT1 * (piHi - xLoT1) - sinPoly 6 xLoT1 / xLoT1 < 0 := by
    rw [sinPoly_six_eq, piLo, piHi, pLoT1, xLoT1]; norm_num
  have hgap_eq : negEndT1 pLoT1 - jordanPhiT1 pLoT1 xLoT1 =
      4 / Real.pi - 1 + 2 * pLoT1 * (Real.pi - xLoT1) - Real.sin xLoT1 / xLoT1 := by
    rw [negEndT1_eq, jordanPhiT1_eq_div_of_ne_zero hx₀_oo.1.ne']
    ring
  rw [gapT1, maxValT1]
  linarith

private lemma gapT1_pHiT1_pos : 0 < gapT1 pHiT1 := by
  have hy_oo : xHiT1 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by rw [xHiT1]; norm_num, by rw [xHiT1]; linarith [Real.pi_gt_d6]⟩
  have hp_mem : pHiT1 ∈ Ioo 0 p2T1 := ⟨p1T1_pos.trans pHiT1_mem_Ioo.1, pHiT1_mem_Ioo.2⟩
  have hm_oo : maxPointT1 pHiT1 ∈ Ioo 0 (Real.pi / 2) := (maxPointT1_spec hp_mem).1
  have htan := jordanPhiT1_le_tangent pHiT1 hm_oo hy_oo
  have hdist : |maxPointT1 pHiT1 - xHiT1| < 1 := by
    rw [abs_lt]
    have h1 : piHi / 2 - xHiT1 < 1 := by rw [piHi, xHiT1]; norm_num
    have h2 : -1 < 0 - xHiT1 := by rw [xHiT1]; norm_num
    exact ⟨by linarith [hm_oo.1, h2], by linarith [hm_oo.2, pi_lt_piHi, h1]⟩
  have hsin_ub : Real.sin xHiT1 < sinPoly 7 xHiT1 := sin_lt_sinPoly_odd 3 hy_oo.1
  have hsin_lb : sinPoly 6 xHiT1 < Real.sin xHiT1 := sinPoly_even_lt_sin 2 hy_oo.1
  have hcos_ub : Real.cos xHiT1 < cosPoly 5 xHiT1 :=
    cos_lt_cosPoly_odd (k := 2) (by norm_num) hy_oo.1
  have hcos_lb : cosPoly 6 xHiT1 < Real.cos xHiT1 := cosPoly_even_lt_cos 2 hy_oo.1
  have hd_eq : deriv (jordanPhiT1 pHiT1) xHiT1 =
      (xHiT1 * Real.cos xHiT1 - Real.sin xHiT1) / xHiT1 ^ 2 + 2 * pHiT1 := by
    rw [deriv_jordanPhiT1_x hy_oo.1.ne', sincNumer₁_eq]
  have hd_abs : |deriv (jordanPhiT1 pHiT1) xHiT1| ≤ deltaT1 := by
    rw [abs_le, hd_eq]
    have hy2 : 0 < xHiT1 ^ 2 := sq_pos_of_pos hy_oo.1
    have hub : (xHiT1 * Real.cos xHiT1 - Real.sin xHiT1) / xHiT1 ^ 2 + 2 * pHiT1 ≤
        (xHiT1 * cosPoly 5 xHiT1 - sinPoly 6 xHiT1) / xHiT1 ^ 2 + 2 * pHiT1 := by
      have h1 : xHiT1 * Real.cos xHiT1 - Real.sin xHiT1 ≤
          xHiT1 * cosPoly 5 xHiT1 - sinPoly 6 xHiT1 := by
        linarith [mul_lt_mul_of_pos_left hcos_ub hy_oo.1, hsin_lb]
      linarith [div_le_div_of_nonneg_right h1 hy2.le]
    have hlb : (xHiT1 * cosPoly 6 xHiT1 - sinPoly 7 xHiT1) / xHiT1 ^ 2 + 2 * pHiT1 ≤
        (xHiT1 * Real.cos xHiT1 - Real.sin xHiT1) / xHiT1 ^ 2 + 2 * pHiT1 := by
      have h1 : xHiT1 * cosPoly 6 xHiT1 - sinPoly 7 xHiT1 ≤
          xHiT1 * Real.cos xHiT1 - Real.sin xHiT1 := by
        linarith [mul_lt_mul_of_pos_left hcos_lb hy_oo.1, hsin_ub]
      linarith [div_le_div_of_nonneg_right h1 hy2.le]
    have hnum1 : (xHiT1 * cosPoly 5 xHiT1 - sinPoly 6 xHiT1) / xHiT1 ^ 2 + 2 * pHiT1 ≤
        deltaT1 := by
      rw [cosPoly_five_eq, sinPoly_six_eq, pHiT1, xHiT1, deltaT1]; norm_num
    have hnum2 : -deltaT1 ≤
        (xHiT1 * cosPoly 6 xHiT1 - sinPoly 7 xHiT1) / xHiT1 ^ 2 + 2 * pHiT1 := by
      rw [cosPoly_six_eq, cosPoly_five_eq, sinPoly_seven_eq, sinPoly_six_eq, pHiT1, xHiT1,
        deltaT1]
      norm_num
    exact ⟨by linarith, by linarith⟩
  have hprod : deriv (jordanPhiT1 pHiT1) xHiT1 * (maxPointT1 pHiT1 - xHiT1) ≤ deltaT1 := by
    calc deriv (jordanPhiT1 pHiT1) xHiT1 * (maxPointT1 pHiT1 - xHiT1)
        ≤ |deriv (jordanPhiT1 pHiT1) xHiT1 * (maxPointT1 pHiT1 - xHiT1)| := le_abs_self _
      _ = |deriv (jordanPhiT1 pHiT1) xHiT1| * |maxPointT1 pHiT1 - xHiT1| := abs_mul _ _
      _ ≤ deltaT1 * 1 :=
        mul_le_mul hd_abs hdist.le (abs_nonneg _) (by rw [deltaT1]; norm_num)
      _ = deltaT1 := mul_one _
  have hsin_div : Real.sin xHiT1 / xHiT1 < sinPoly 7 xHiT1 / xHiT1 :=
    div_lt_div_of_pos_right hsin_ub hy_oo.1
  have hpi_inv : 4 / piHi < 4 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos pi_lt_piHi
  have hmul_pi : 2 * pHiT1 * (piLo - xHiT1) < 2 * pHiT1 * (Real.pi - xHiT1) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right piLo_lt_pi xHiT1) (by rw [pHiT1]; norm_num)
  have hgap_eq : negEndT1 pHiT1 - jordanPhiT1 pHiT1 xHiT1 =
      2 * pHiT1 * (Real.pi - xHiT1) + 4 / Real.pi - 1 - Real.sin xHiT1 / xHiT1 := by
    rw [negEndT1_eq, jordanPhiT1_eq_div_of_ne_zero hy_oo.1.ne']
    ring
  have hnum : 0 <
      2 * pHiT1 * (piLo - xHiT1) + 4 / piHi - 1 - sinPoly 7 xHiT1 / xHiT1 - deltaT1 := by
    rw [sinPoly_seven_eq, sinPoly_six_eq, piLo, piHi, pHiT1, xHiT1, deltaT1]; norm_num
  rw [gapT1, maxValT1]
  linarith

private lemma negEndT1_pLoT1_gt : (0.055187 : ℝ) < negEndT1 pLoT1 := by
  have hp_pos : 0 < pLoT1 := by rw [pLoT1]; norm_num
  have hpi_lo : piLo < Real.pi := piLo_lt_pi
  have hinv : 2 / piHi < 2 / Real.pi :=
    div_lt_div_of_pos_left two_pos Real.pi_pos pi_lt_piHi
  have hnum : (0.055187 : ℝ) < pLoT1 * piLo + 2 / piHi - 1 := by
    rw [pLoT1, piLo, piHi]; norm_num
  rw [negEndT1_eq]
  nlinarith

private lemma negEndT1_pHiT1_lt : negEndT1 pHiT1 < (0.055188 : ℝ) := by
  have hp_pos : 0 < pHiT1 := by rw [pHiT1]; norm_num
  have hpi_hi : Real.pi < piHi := pi_lt_piHi
  have hinv : 2 / Real.pi < 2 / piLo :=
    div_lt_div_of_pos_left two_pos piLo_pos piLo_lt_pi
  have hnum : pHiT1 * piHi + 2 / piLo - 1 < (0.055188 : ℝ) := by
    rw [pHiT1, piLo, piHi]; norm_num
  rw [negEndT1_eq]
  nlinarith

private lemma bddAbove_abs_jordanPhiT1 (p : ℝ) :
    BddAbove ((fun x ↦ |jordanPhiT1 p x|) '' Ioo 0 (Real.pi / 2)) :=
  (isCompact_Icc.image_of_continuousOn (continuous_jordanPhiT1 p).abs.continuousOn).bddAbove.mono
    (Set.image_mono Ioo_subset_Icc_self)

private lemma abs_zero_le_supAbsError_jordanPhiT1 (p : ℝ) :
    |jordanPhiT1 p 0| ≤ supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p := by
  refine le_of_tendsto (tendsto_jordanPhiT1_zero_right p).abs ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
  exact abs_le_supAbsError (bddAbove_abs_jordanPhiT1 p) hx

private lemma Ioo_pi_div_two_nonempty : (Ioo (0 : ℝ) (Real.pi / 2)).Nonempty :=
  ⟨Real.pi / 4, by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma bddBelow_supAbsError_T1 :
    BddBelow (supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) '' Ioi 0) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩
         exact supAbsError_nonneg Ioo_pi_div_two_nonempty (bddAbove_abs_jordanPhiT1 p)⟩

private lemma supAbsError_eq_of_gapT1_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T1 p2T1)
    (hgap : gapT1 p₀ = 0) :
    supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ = negEndT1 p₀ := by
  have hp₀_open : p₀ ∈ Ioo 0 p2T1 := ⟨p1T1_pos.trans hp₀.1, hp₀.2⟩
  obtain ⟨hm_oo, _, hmono, hanti, hm_pos, _, _⟩ := maxPointT1_spec hp₀_open
  have heq : negEndT1 p₀ = maxValT1 p₀ := by rw [gapT1] at hgap; linarith
  have hle : supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ ≤ negEndT1 p₀ := by
    refine supAbsError_le Ioo_pi_div_two_nonempty fun x hx ↦ ?_
    rw [abs_le]
    have hlow : -negEndT1 p₀ ≤ jordanPhiT1 p₀ x := by
      rcases le_or_gt x (maxPointT1 p₀) with hxm | hmx
      · have h := hmono (left_mem_Icc.mpr hm_oo.1.le) ⟨hx.1.le, hxm⟩ hx.1
        rw [negEndT1]; linarith
      · have h := hanti ⟨hmx.le, hx.2.le⟩ (right_mem_Icc.mpr hm_oo.2.le) hx.2
        rw [jordanPhiT1_pi_div_two] at h
        have hpos := negEndT1_pos hp₀.1
        linarith
    have hup : jordanPhiT1 p₀ x ≤ maxValT1 p₀ := maxPointT1_isMaxOn hp₀_open hx
    exact ⟨hlow, hup.trans_eq heq.symm⟩
  have hge : negEndT1 p₀ ≤ supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ := by
    calc negEndT1 p₀ = maxValT1 p₀ := heq
      _ = |jordanPhiT1 p₀ (maxPointT1 p₀)| := (abs_of_pos hm_pos).symm
      _ ≤ supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ :=
        abs_le_supAbsError (bddAbove_abs_jordanPhiT1 p₀) hm_oo
  exact le_antisymm hle hge

private lemma minimax_strict_of_gapT1_zero {p₀ p : ℝ} (hp₀ : p₀ ∈ Ioo p1T1 p2T1)
    (hgap : gapT1 p₀ = 0) (hp : p ∈ Ioi 0) (hne : p ≠ p₀) :
    supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ <
      supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p := by
  have hsup0 := supAbsError_eq_of_gapT1_zero hp₀ hgap
  have hp₀_open : p₀ ∈ Ioo 0 p2T1 := ⟨p1T1_pos.trans hp₀.1, hp₀.2⟩
  have hm₀ := (maxPointT1_spec hp₀_open).1
  have heq : negEndT1 p₀ = maxValT1 p₀ := by rw [gapT1] at hgap; linarith
  rcases lt_trichotomy p p₀ with hlt | rfl | hgt
  · rw [hsup0, heq]
    calc maxValT1 p₀ < jordanPhiT1 p (maxPointT1 p₀) :=
          (decreasinglyStratifiedOn_def _ _ _).mp jordanPhiT1_decreasinglyStratified
            (maxPointT1 p₀) hm₀ hp hp₀_open.1 hlt
      _ ≤ |jordanPhiT1 p (maxPointT1 p₀)| := le_abs_self _
      _ ≤ supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p :=
        abs_le_supAbsError (bddAbove_abs_jordanPhiT1 p) hm₀
  · exact (hne rfl).elim
  · have h0_neg : jordanPhiT1 p 0 < 0 := by
      rw [jordanPhiT1_zero_eq_mul_sub]
      exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr (hp₀.1.trans hgt))
    rw [hsup0]
    calc negEndT1 p₀ < negEndT1 p := strictMonoOn_negEndT1 trivial trivial hgt
      _ = |jordanPhiT1 p 0| := by rw [negEndT1, abs_of_neg h0_neg]
      _ ≤ supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p :=
        abs_zero_le_supAbsError_jordanPhiT1 p

private lemma isMinimaxApproximantOn_of_gapT1_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T1 p2T1)
    (hgap : gapT1 p₀ = 0) :
    IsMinimaxApproximantOn jordanPhiT1 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ := by
  have hp₀_pos : 0 < p₀ := p1T1_pos.trans hp₀.1
  rw [isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty]
  refine ⟨hp₀_pos, fun p _ ↦ bddAbove_abs_jordanPhiT1 p, le_antisymm
    (csInf_le bddBelow_supAbsError_T1 ⟨p₀, hp₀_pos, rfl⟩)
    (le_csInf ⟨supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀, p₀, hp₀_pos, rfl⟩ ?_)⟩
  rintro _ ⟨p, hp, rfl⟩
  by_cases heq : p = p₀
  · rw [heq]
  · exact (minimax_strict_of_gapT1_zero hp₀ hgap hp heq).le

private lemma supAbsError_le_of_isMinimax_T1 {p p' : ℝ} (hp : 0 < p)
    (hmin : IsMinimaxApproximantOn jordanPhiT1 (Ioi 0) (Ioo 0 (Real.pi / 2)) p') :
    supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p' ≤
      supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p := by
  rw [← ((isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty).mp hmin).2.2]
  exact csInf_le bddBelow_supAbsError_T1 ⟨p, hp, rfl⟩

private lemma equioscillation_witness_T1 : ∃ p₀ ∈ Ioo pLoT1 pHiT1, gapT1 p₀ = 0 :=
  intermediate_value_Ioo (by rw [pLoT1, pHiT1]; norm_num)
    (continuousOn_gapT1.mono fun p hp ↦
      ⟨pLoT1_mem_Ioo.1.trans_le hp.1, hp.2.trans_lt pHiT1_mem_Ioo.2⟩)
    ⟨gapT1_pLoT1_neg, gapT1_pHiT1_pos⟩

private lemma equioscillation_of_gapT1_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T1 p2T1)
    (hgap : gapT1 p₀ = 0) :
    ∃ m ∈ Ioo 0 (Real.pi / 2),
      IsMaxOn (jordanPhiT1 p₀) (Ioo 0 (Real.pi / 2)) m ∧
      |jordanPhiT1 p₀ 0| = |jordanPhiT1 p₀ m| := by
  have hp₀_open : p₀ ∈ Ioo 0 p2T1 := ⟨p1T1_pos.trans hp₀.1, hp₀.2⟩
  have hm_spec := maxPointT1_spec hp₀_open
  have h0_neg : jordanPhiT1 p₀ 0 < 0 := by
    rw [jordanPhiT1_zero_eq_mul_sub]
    exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hp₀.1)
  refine ⟨maxPointT1 p₀, hm_spec.1, maxPointT1_isMaxOn hp₀_open, ?_⟩
  rw [abs_of_neg h0_neg, abs_of_pos hm_spec.2.2.2.2.1]
  rw [gapT1, negEndT1, maxValT1] at hgap
  linarith

private lemma gapT1_eq_zero_of_equioscillation {p : ℝ} (hp : p ∈ Ioo p1T1 p2T1)
    (heq : ∃ m ∈ Ioo 0 (Real.pi / 2),
      IsMaxOn (jordanPhiT1 p) (Ioo 0 (Real.pi / 2)) m ∧ |jordanPhiT1 p 0| = |jordanPhiT1 p m|) :
    gapT1 p = 0 := by
  obtain ⟨m, hm_oo, hmax, habs⟩ := heq
  have hp_open : p ∈ Ioo 0 p2T1 := ⟨p1T1_pos.trans hp.1, hp.2⟩
  have hm_spec := maxPointT1_spec hp_open
  have hm_eq : m = maxPointT1 p :=
    (existsUnique_isMaxOn_jordanPhiT1 hp_open).unique ⟨hm_oo, hmax⟩
      ⟨hm_spec.1, maxPointT1_isMaxOn hp_open⟩
  subst hm_eq
  have h0_neg : jordanPhiT1 p 0 < 0 := by
    rw [jordanPhiT1_zero_eq_mul_sub]
    exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hp.1)
  rw [abs_of_neg h0_neg, abs_of_pos hm_spec.2.2.2.2.1] at habs
  rw [gapT1, negEndT1, maxValT1]
  linarith

/-- Existence and uniqueness of the equioscillation parameter `p₀ ∈ (p1T1, p2T1)` solving
`|jordanPhiT1 p₀ 0| = |jordanPhiT1 p₀ m|` at the unique interior maximum `m`. -/
theorem existsUnique_equioscillation_jordanPhiT1 :
    ∃! p₀ ∈ Ioo p1T1 p2T1,
      ∃ m ∈ Ioo 0 (Real.pi / 2),
        IsMaxOn (jordanPhiT1 p₀) (Ioo 0 (Real.pi / 2)) m ∧
        |jordanPhiT1 p₀ 0| = |jordanPhiT1 p₀ m| := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T1
  have hp₀_oo : p₀ ∈ Ioo p1T1 p2T1 :=
    ⟨pLoT1_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT1_mem_Ioo.2⟩
  refine ⟨p₀, ⟨hp₀_oo, equioscillation_of_gapT1_zero hp₀_oo hgap₀⟩, ?_⟩
  rintro p' ⟨hp'_oo, heq'⟩
  have hgap' := gapT1_eq_zero_of_equioscillation hp'_oo heq'
  rcases lt_trichotomy p' p₀ with hlt | rfl | hgt
  · linarith [strictMonoOn_gapT1 hp'_oo hp₀_oo hlt]
  · rfl
  · linarith [strictMonoOn_gapT1 hp₀_oo hp'_oo hgt]

/-- Existence and uniqueness of the minimax approximant of `jordanPhiT1` over `p ∈ (0, ∞)` on
`(0, π / 2)`. -/
theorem existsUnique_minimax_jordanPhiT1 :
    ∃! p₀ ∈ Ioi 0, IsMinimaxApproximantOn jordanPhiT1 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T1
  have hp₀_oo : p₀ ∈ Ioo p1T1 p2T1 :=
    ⟨pLoT1_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT1_mem_Ioo.2⟩
  have hp₀_pos : 0 < p₀ := p1T1_pos.trans hp₀_oo.1
  refine ⟨p₀, ⟨hp₀_pos, isMinimaxApproximantOn_of_gapT1_zero hp₀_oo hgap₀⟩, ?_⟩
  rintro p' ⟨hp'_pos, hmin'⟩
  by_contra hne
  linarith [minimax_strict_of_gapT1_zero hp₀_oo hgap₀ hp'_pos hne,
    supAbsError_le_of_isMinimax_T1 hp₀_pos hmin']

/-- Existence, uniqueness, equioscillation, strict minimax optimality over `(0, ∞)`, and
certified decimal enclosures `0.13323 < p₀ < 0.13324` and `0.055187 < d₀ < 0.055188` for the
linear Jordan-type family `jordanPhiT1`. -/
theorem statementT1_part_v :
    ∃! p₀ ∈ Ioo p1T1 p2T1,
      (∃ m ∈ Ioo 0 (Real.pi / 2),
        IsMaxOn (jordanPhiT1 p₀) (Ioo 0 (Real.pi / 2)) m ∧
        |jordanPhiT1 p₀ 0| = |jordanPhiT1 p₀ m|) ∧
      IsMinimaxApproximantOn jordanPhiT1 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ ∧
      (∀ p ∈ Ioi 0, p ≠ p₀ →
        supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ <
          supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p) ∧
      (0.13323 : ℝ) < p₀ ∧ p₀ < 0.13324 ∧
      (0.055187 : ℝ) < supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ ∧
      supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ < 0.055188 := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T1
  have hp₀_oo : p₀ ∈ Ioo p1T1 p2T1 :=
    ⟨pLoT1_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT1_mem_Ioo.2⟩
  have hsup0 := supAbsError_eq_of_gapT1_zero hp₀_oo hgap₀
  have hd_lo : (0.055187 : ℝ) < supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ := by
    rw [hsup0]
    exact negEndT1_pLoT1_gt.trans (strictMonoOn_negEndT1 trivial trivial hp₀_lohi.1)
  have hd_hi : supAbsError jordanPhiT1 (Ioo 0 (Real.pi / 2)) p₀ < (0.055188 : ℝ) := by
    rw [hsup0]
    exact (strictMonoOn_negEndT1 trivial trivial hp₀_lohi.2).trans negEndT1_pHiT1_lt
  refine ⟨p₀, ⟨hp₀_oo, equioscillation_of_gapT1_zero hp₀_oo hgap₀,
    isMinimaxApproximantOn_of_gapT1_zero hp₀_oo hgap₀,
    fun p hp hne ↦ minimax_strict_of_gapT1_zero hp₀_oo hgap₀ hp hne,
    (by rw [pLoT1]; norm_num : (0.13323 : ℝ) < pLoT1).trans hp₀_lohi.1,
    hp₀_lohi.2.trans (by rw [pHiT1]; norm_num : pHiT1 < (0.13324 : ℝ)),
    hd_lo, hd_hi⟩, ?_⟩
  rintro p' ⟨hp'_oo, heq', _⟩
  exact existsUnique_equioscillation_jordanPhiT1.unique ⟨hp'_oo, heq'⟩
    ⟨hp₀_oo, equioscillation_of_gapT1_zero hp₀_oo hgap₀⟩

end Papers.arxiv_2403_19693
