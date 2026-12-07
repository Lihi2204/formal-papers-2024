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

public import Papers.arxiv_2403_19693.Defs

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2403_19693.StatementA
import Papers.arxiv_2403_19693.StatementB

/-!
# Jordan-Type Inequalities and Minimax Approximant for the Quadratic Family

This module formalizes the sharp Jordan-type lower and upper bounds, third-derivative sign,
strict anti-monotonicity at the lower threshold `p₁`, unique interior zero crossing, unique
interior minimum on `(p₁, p₂]`, equioscillation equation, minimax optimality, and certified
decimal enclosures for the `q = 2` quadratic Jordan-type family
`φ_{p, 2}(x) = sinc x - 2 / π - p (π² - 4x²)` on `(0, π / 2)` from Miloš Mićović and Branko
Malešević, *"Jordan-Type Inequalities and Stratification"* (`arXiv:2403.19693v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.p1T2`, `Papers.arxiv_2403_19693.p2T2`,
  `Papers.arxiv_2403_19693.jordanPhiT2`,
  `Papers.arxiv_2403_19693.jordanPhiT2_decreasinglyStratified`: threshold parameters
  `p₁ = 1 / π³`, `p₂ = (π - 2) / π³`, the quadratic family `φ_{p, 2}`, and its decreasing
  stratification on `(0, π / 2)`.
* `Papers.arxiv_2403_19693.hasDerivAt_jordanPhiT2_x`,
  `Papers.arxiv_2403_19693.iteratedDeriv_three_jordanPhiT2_pos`,
  `Papers.arxiv_2403_19693.strictAntiOn_jordanPhiT2_p1`: spatial derivatives, positivity of the
  third derivative on `(0, π / 2)`, and strict anti-monotonicity of `φ_{p₁, 2}` on `[0, π / 2]`.
* `Papers.arxiv_2403_19693.statementT2_part_i`,
  `Papers.arxiv_2403_19693.statementT2_p1_best`,
  `Papers.arxiv_2403_19693.statementT2_part_ii`,
  `Papers.arxiv_2403_19693.statementT2_part_iii`,
  `Papers.arxiv_2403_19693.statementT2_p2_best`,
  `Papers.arxiv_2403_19693.statementT2_part_iv`: sharp lower bounds for `p ∈ (0, p₁]`, unique
  zero crossing for `p ∈ (p₁, p₂)`, sharp upper bounds for `p ∈ [p₂, ∞)`, and unique interior
  minimum for `p ∈ (p₁, p₂]`.
* `Papers.arxiv_2403_19693.statementT2_part_v`,
  `Papers.arxiv_2403_19693.existsUnique_minimax_jordanPhiT2`: equioscillation solution
  `p₀ ∈ (p₁, p₂)`, unique minimax approximant over `(0, ∞)`, and certified decimal enclosures
  `0.036014 < p₀ < 0.036015` and `0.0079283 < d₀ < 0.0079284`.

## Source correspondence

* `arXiv.TeX`:
  - Equation (`\label{family_T2}`, lines 1343–1351): `jordanPhiT2`,
    `jordanPhiT2_decreasinglyStratified`.
  - Statement 5 (`\label{statement_T2}`, parts (i)–(v), lines 1356–1566):
    `statementT2_part_i`, `statementT2_part_ii`, `statementT2_part_iii`,
    `statementT2_part_iv`, `statementT2_part_v`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2403_19693

/-! ### Threshold Constants and the Quadratic Family `φ_{p, 2}` -/

/-- Lower threshold parameter `p₁ = 1 / π³` for the quadratic Jordan-type family. -/
noncomputable def p1T2 : ℝ := 1 / Real.pi ^ 3

/-- Definitional unfolding of `p1T2`. -/
theorem p1T2_def : p1T2 = 1 / Real.pi ^ 3 := by rw [p1T2]

/-- Identification `p1T2 = coeffB 2`. -/
theorem p1T2_eq_coeffB_two : p1T2 = coeffB 2 := by
  rw [p1T2_def, coeffB_apply, show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- Strict lower decimal bound `0.032251 < p1T2`. -/
theorem p1T2_gt : (0.032251 : ℝ) < p1T2 := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi3 : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hpi2 hpi0.le (by norm_num)
  rw [p1T2_def, lt_div_iff₀ (pow_pos hpi0 3)]
  linarith

/-- Strict upper decimal bound `p1T2 < 0.032252`. -/
theorem p1T2_lt : p1T2 < (0.032252 : ℝ) := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi3 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hpi1 (by norm_num) (by norm_num)
  rw [p1T2_def, div_lt_iff₀ (pow_pos Real.pi_pos 3)]
  linarith

/-- Certified six-digit decimal enclosure `0.032251 < p1T2 < 0.032252`. -/
theorem p1T2_bounds : (0.032251 : ℝ) < p1T2 ∧ p1T2 < 0.032252 := ⟨p1T2_gt, p1T2_lt⟩

/-- Strict positivity `0 < p1T2`. -/
theorem p1T2_pos : 0 < p1T2 := lt_trans (by norm_num) p1T2_gt

/-- Upper threshold parameter `p₂ = (π - 2) / π³` for the quadratic Jordan-type family. -/
noncomputable def p2T2 : ℝ := (Real.pi - 2) / Real.pi ^ 3

/-- Definitional unfolding of `p2T2`. -/
theorem p2T2_def : p2T2 = (Real.pi - 2) / Real.pi ^ 3 := by rw [p2T2]

/-- Identification `p2T2 = coeffA 2`. -/
theorem p2T2_eq_coeffA_two : p2T2 = coeffA 2 := by
  rw [p2T2_def, coeffA_apply, show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Strict lower decimal bound `0.036818 < p2T2`. -/
theorem p2T2_gt : (0.036818 : ℝ) < p2T2 := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi3 : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hpi2 Real.pi_pos.le (by norm_num)
  rw [p2T2_def, lt_div_iff₀ (pow_pos Real.pi_pos 3)]
  linarith

/-- Strict upper decimal bound `p2T2 < 0.036819`. -/
theorem p2T2_lt : p2T2 < (0.036819 : ℝ) := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi3 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hpi1 (by norm_num) (by norm_num)
  rw [p2T2_def, div_lt_iff₀ (pow_pos Real.pi_pos 3)]
  linarith

/-- Certified six-digit decimal enclosure `0.036818 < p2T2 < 0.036819`. -/
theorem p2T2_bounds : (0.036818 : ℝ) < p2T2 ∧ p2T2 < 0.036819 := ⟨p2T2_gt, p2T2_lt⟩

/-- Strict ordering `p1T2 < p2T2`. -/
theorem p1T2_lt_p2T2 : p1T2 < p2T2 :=
  p1T2_lt.trans ((by norm_num : (0.032252 : ℝ) < 0.036818).trans p2T2_gt)

/-- Strict positivity `0 < p2T2`. -/
theorem p2T2_pos : 0 < p2T2 := p1T2_pos.trans p1T2_lt_p2T2

/-- Quadratic (`q = 2`) Jordan-type difference family
`φ_{p, 2}(x) = sinc x - 2 / π - p * (π ^ 2 - 4 * x ^ 2)`. -/
noncomputable def jordanPhiT2 (p x : ℝ) : ℝ := jordanPhi p 2 x

/-- Definitional unfolding of `jordanPhiT2` as `jordanPhi p 2`. -/
theorem jordanPhiT2_def (p : ℝ) : jordanPhiT2 p = jordanPhi p 2 := by
  ext x
  rw [jordanPhiT2]

@[simp]
theorem jordanPhiT2_apply (p x : ℝ) :
    jordanPhiT2 p x = Real.sinc x - 2 / Real.pi - p * (Real.pi ^ 2 - 4 * x ^ 2) := by
  rw [jordanPhiT2, jordanPhi_apply, Real.rpow_two, Real.rpow_two]
  ring

/-- Explicit `sin x / x` evaluation of `jordanPhiT2 p x` for `x ≠ 0`. -/
theorem jordanPhiT2_eq_div_of_ne_zero {p x : ℝ} (hx : x ≠ 0) :
    jordanPhiT2 p x = Real.sin x / x - 2 / Real.pi - p * (Real.pi ^ 2 - 4 * x ^ 2) := by
  rw [jordanPhiT2_apply, Real.sinc_of_ne_zero hx]

/-- Value of `jordanPhiT2 p` at `x = 0`. -/
theorem jordanPhiT2_zero (p : ℝ) :
    jordanPhiT2 p 0 = 1 - 2 / Real.pi - p * Real.pi ^ 2 := by
  simp [Real.sinc_zero]

/-- Factored form `jordanPhiT2 p 0 = π ^ 2 * (p2T2 - p)`. -/
theorem jordanPhiT2_zero_eq_mul_sub (p : ℝ) :
    jordanPhiT2 p 0 = Real.pi ^ 2 * (p2T2 - p) := by
  rw [jordanPhiT2_zero, p2T2_def]
  field_simp [Real.pi_pos.ne']

/-- Value of `jordanPhiT2 p` at `x = π / 2`. -/
theorem jordanPhiT2_pi_div_two (p : ℝ) : jordanPhiT2 p (Real.pi / 2) = 0 := by
  rw [jordanPhiT2_def, jordanPhi_pi_div_two]

/-- Global continuity of `x ↦ jordanPhiT2 p x` on `ℝ`. -/
theorem continuous_jordanPhiT2 (p : ℝ) : Continuous (jordanPhiT2 p) := by
  have hfun : jordanPhiT2 p =
      fun x ↦ Real.sinc x - 2 / Real.pi - p * (Real.pi ^ 2 - 4 * x ^ 2) :=
    funext (jordanPhiT2_apply p)
  rw [hfun]
  exact (Real.continuous_sinc.sub continuous_const).sub
    (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_pow 2))))

/-- Right-hand limit `φ_{p, 2}(0+) = jordanPhiT2 p 0`. -/
theorem tendsto_jordanPhiT2_zero_right (p : ℝ) :
    Tendsto (jordanPhiT2 p) (𝓝[>] 0) (𝓝 (jordanPhiT2 p 0)) :=
  (continuous_jordanPhiT2 p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Decreasing stratification of `jordanPhiT2` with respect to `p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem jordanPhiT2_decreasinglyStratified :
    DecreasinglyStratifiedOn jordanPhiT2 (Ioi 0) (Ioo 0 (Real.pi / 2)) :=
  jordanPhi_decreasinglyStratified_param two_pos

/-! ### Iterated Derivatives, Third-Derivative Positivity, and Strict Decrease at `p₁` -/

private lemma sincNumer₁_eq (x : ℝ) : sincNumer₁ x = x * Real.cos x - Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h1 : deriv Real.sinc x = sincNumer₁ x / x ^ 2 := deriv_sinc_of_ne_zero hx
    have h2 : deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2 :=
      (Real.hasDerivAt_sinc_of_ne_zero hx).deriv
    exact (div_left_inj₀ (pow_ne_zero 2 hx)).mp (h1.symm.trans h2)

private lemma sincNumer₂_eq (x : ℝ) :
    sincNumer₂ x = -2 * x * Real.cos x - (x ^ 2 - 2) * Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have heq : deriv Real.sinc =ᶠ[𝓝 x] fun t ↦ (t * Real.cos t - Real.sin t) / t ^ 2 := by
      filter_upwards [eventually_ne_nhds hx] with t ht
      rw [deriv_sinc_of_ne_zero ht, sincNumer₁_eq]
    have hd : HasDerivAt (fun t ↦ t * Real.cos t - Real.sin t) (-x * Real.sin x) x := by
      convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).sub (Real.hasDerivAt_sin x) using 1
      ring
    have hu := (hasDerivAt_deriv_sinc_of_ne_zero hx).unique
      ((hasDerivAt_div_pow 2 hx hd).congr_of_eventuallyEq heq)
    linear_combination (pow_ne_zero 3 hx |> fun h ↦
      mul_right_cancel₀ h ((div_eq_div_iff h h).mp hu))

/-- First spatial derivative of `jordanPhiT2 p` away from `0`. -/
theorem hasDerivAt_jordanPhiT2_x {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (jordanPhiT2 p) (sincNumer₁ x / x ^ 2 + 8 * p * x) x := by
  have hfun : jordanPhiT2 p =
      fun t ↦ Real.sinc t - 2 / Real.pi - p * (Real.pi ^ 2 - 4 * t ^ 2) :=
    funext (jordanPhiT2_apply p)
  rw [hfun]
  have hsinc : HasDerivAt (fun t ↦ Real.sinc t - 2 / Real.pi) (sincNumer₁ x / x ^ 2) x := by
    rw [sincNumer₁_eq]
    exact (Real.hasDerivAt_sinc_of_ne_zero hx).sub_const (2 / Real.pi)
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    have h : HasDerivAt (fun t : ℝ ↦ t * t) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have hfun' : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t * t := funext sq
    rw [hfun']
    convert h using 1
    ring
  have hquad : HasDerivAt (fun t : ℝ ↦ p * (Real.pi ^ 2 - 4 * t ^ 2)) (-8 * p * x) x := by
    convert ((hsq.const_mul (4 : ℝ)).const_sub (Real.pi ^ 2)).const_mul p using 1
    ring
  convert hsinc.sub hquad using 1
  ring

/-- Formula for `deriv (jordanPhiT2 p) x` away from `0`. -/
theorem deriv_jordanPhiT2_x {p x : ℝ} (hx : x ≠ 0) :
    deriv (jordanPhiT2 p) x = sincNumer₁ x / x ^ 2 + 8 * p * x :=
  (hasDerivAt_jordanPhiT2_x hx).deriv

/-- Derivative of `deriv (jordanPhiT2 p)` away from `0`. -/
theorem hasDerivAt_deriv_jordanPhiT2_x {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (jordanPhiT2 p)) (sincNumer₂ x / x ^ 3 + 8 * p) x := by
  have heq : deriv (jordanPhiT2 p) =ᶠ[𝓝 x] fun t ↦ deriv Real.sinc t + 8 * p * t := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    rw [deriv_jordanPhiT2_x ht, deriv_sinc_of_ne_zero ht]
  have hlin : HasDerivAt (fun t : ℝ ↦ 8 * p * t) (8 * p) x := by
    simpa using (hasDerivAt_id' x).const_mul (8 * p)
  exact ((hasDerivAt_deriv_sinc_of_ne_zero hx).add hlin).congr_of_eventuallyEq heq

/-- Second spatial derivative formula `(φ_{p, 2})''(x) = sincNumer₂ x / x ^ 3 + 8 * p`
away from `0`. -/
theorem iteratedDeriv_two_jordanPhiT2_x {p x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 (jordanPhiT2 p) x = sincNumer₂ x / x ^ 3 + 8 * p := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_jordanPhiT2_x hx).deriv]

/-- Derivative of `iteratedDeriv 2 (jordanPhiT2 p)` away from `0`. -/
theorem hasDerivAt_iteratedDeriv_two_jordanPhiT2_x {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (iteratedDeriv 2 (jordanPhiT2 p)) (sincNumer₃ x / x ^ 4) x := by
  have heq : iteratedDeriv 2 (jordanPhiT2 p) =ᶠ[𝓝 x]
      fun t ↦ iteratedDeriv 2 Real.sinc t + 8 * p := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    rw [iteratedDeriv_two_jordanPhiT2_x ht, iteratedDeriv_two_sinc_of_ne_zero ht]
  exact ((hasDerivAt_iteratedDeriv_two_sinc_of_ne_zero hx).add_const
    (8 * p)).congr_of_eventuallyEq heq

/-- Third spatial derivative formula `(φ_{p, 2})'''(x) = sincNumer₃ x / x ^ 4` away from `0`. -/
theorem iteratedDeriv_three_jordanPhiT2_x {p x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 3 (jordanPhiT2 p) x = sincNumer₃ x / x ^ 4 := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_two_jordanPhiT2_x hx).deriv]

/-- Strict positivity `(φ_{p, 2})'''(x) > 0` on `(0, π / 2)` for every `p : ℝ`. -/
theorem iteratedDeriv_three_jordanPhiT2_pos (p : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < iteratedDeriv 3 (jordanPhiT2 p) x := by
  rw [iteratedDeriv_three_jordanPhiT2_x hx.1.ne']
  exact div_pos (sincNumer₃_pos_of_mem_Ioo hx) (pow_pos hx.1 4)

/-- Strict increase of `iteratedDeriv 2 (jordanPhiT2 p)` on `(0, π / 2]`. -/
theorem strictMonoOn_iteratedDeriv_two_jordanPhiT2 (p : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (jordanPhiT2 p)) (Ioc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.pi / 2))
    (fun x hx ↦ (hasDerivAt_iteratedDeriv_two_jordanPhiT2_x
      hx.1.ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_iteratedDeriv_two_jordanPhiT2_x hx.1.ne').deriv]
  exact div_pos (sincNumer₃_pos_of_mem_Ioo hx) (pow_pos hx.1 4)

/-- Endpoint derivative `deriv (jordanPhiT2 p) (π / 2) = 4 * π * (p - p1T2)`. -/
theorem deriv_jordanPhiT2_pi_div_two (p : ℝ) :
    deriv (jordanPhiT2 p) (Real.pi / 2) = 4 * Real.pi * (p - p1T2) := by
  rw [deriv_jordanPhiT2_x Real.pi_div_two_pos.ne', sincNumer₁_eq, Real.cos_pi_div_two,
    Real.sin_pi_div_two, p1T2_def]
  field_simp [Real.pi_pos.ne']
  ring

/-- Right-hand limit `lim_{x → 0+} deriv (jordanPhiT2 p) x = 0`. -/
theorem tendsto_deriv_jordanPhiT2_zero_right (p : ℝ) :
    Tendsto (deriv (jordanPhiT2 p)) (𝓝[>] 0) (𝓝 0) := by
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
  have hlin : Tendsto (fun x : ℝ ↦ 8 * p * x) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ 8 * p * x) (𝓝 0) (𝓝 (8 * p * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun x : ℝ ↦ sincNumer₁ x / x ^ 2 + 8 * p * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using hsinc.add hlin
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (deriv_jordanPhiT2_x hx.ne').symm

/-- Right-hand limit `lim_{x → 0+} (φ_{p, 2})''(x) = -1 / 3 + 8 * p`. -/
theorem tendsto_iteratedDeriv_two_jordanPhiT2_zero_right (p : ℝ) :
    Tendsto (iteratedDeriv 2 (jordanPhiT2 p)) (𝓝[>] 0) (𝓝 (-1 / 3 + 8 * p)) := by
  have hsinc2 : Tendsto (fun x : ℝ ↦ sincNumer₂ x / x ^ 3) (𝓝[>] 0) (𝓝 (-1 / 3)) := by
    have hup : Tendsto (fun x : ℝ ↦ -1 / 3 + x ^ 2 / 10) (𝓝[>] 0) (𝓝 (-1 / 3)) := by
      have ht : Tendsto (fun x : ℝ ↦ -1 / 3 + x ^ 2 / 10) (𝓝 (0 : ℝ))
          (𝓝 (-1 / 3 + (0 : ℝ) ^ 2 / 10)) :=
        (continuous_const.add ((continuous_pow 2).div_const (10 : ℝ))).tendsto 0
      have h0 : (-1 : ℝ) / 3 + (0 : ℝ) ^ 2 / 10 = -1 / 3 := by ring
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [le_div_iff₀ (pow_pos hx.1 3)]
      nlinarith [(sincNumer₂_bounds hx.1.le hx.2.le).1]
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [div_le_iff₀ (pow_pos hx.1 3)]
      nlinarith [(sincNumer₂_bounds hx.1.le hx.2.le).2]
  have hsum := hsinc2.add (tendsto_const_nhds (x := 8 * p))
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (iteratedDeriv_two_jordanPhiT2_x hx.ne').symm

private lemma exists_small_deriv_jordanPhiT2_neg {p b : ℝ} (hp : p ≤ p2T2) (hb : 0 < b) :
    ∃ a ∈ Ioo 0 (min b (Real.pi / 2)),
      deriv (jordanPhiT2 p) a < 0 ∧ iteratedDeriv 2 (jordanPhiT2 p) a < 0 := by
  have hlim_neg : -1 / 3 + 8 * p < 0 := by
    have := p2T2_lt
    linarith
  have hev : ∀ᶠ t in 𝓝[>] 0, iteratedDeriv 2 (jordanPhiT2 p) t < 0 :=
    (tendsto_iteratedDeriv_two_jordanPhiT2_zero_right p) (Iio_mem_nhds hlim_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hd2_neg⟩ := hev
  let δ : ℝ := min (min b (Real.pi / 2)) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hb Real.pi_div_two_pos) (half_pos hε)
  have hanti : StrictAntiOn (deriv (jordanPhiT2 p)) (Ioo 0 δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 δ)
      (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x ht.1.ne').continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [(hasDerivAt_deriv_jordanPhiT2_x ht.1.ne').deriv,
      ← iteratedDeriv_two_jordanPhiT2_x ht.1.ne']
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans ((min_le_right _ _).trans_lt (half_lt_self hε))
    exact hd2_neg hdist ht.1
  let a : ℝ := δ / 2
  have ha_mem : a ∈ Ioo 0 δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  have ha_le0 : deriv (jordanPhiT2 p) (a / 2) ≤ 0 := by
    refine ge_of_tendsto (tendsto_deriv_jordanPhiT2_zero_right p) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos ha_mem.1)] with t ht
    exact (hanti ⟨ht.1, ht.2.trans (half_lt_self ha_mem.1 |>.trans ha_mem.2)⟩
      ⟨half_pos ha_mem.1, (half_lt_self ha_mem.1).trans ha_mem.2⟩ ht.2).le
  have ha_d1 : deriv (jordanPhiT2 p) a < 0 :=
    (hanti ⟨half_pos ha_mem.1, (half_lt_self ha_mem.1).trans ha_mem.2⟩ ha_mem
      (half_lt_self ha_mem.1)).trans_le ha_le0
  have ha_d2 : iteratedDeriv 2 (jordanPhiT2 p) a < 0 := by
    have hdist : dist a 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha_mem.1]
      exact ha_mem.2.trans ((min_le_right _ _).trans_lt (half_lt_self hε))
    exact hd2_neg hdist ha_mem.1
  exact ⟨a, ⟨ha_mem.1, ha_mem.2.trans_le (min_le_left _ _)⟩, ha_d1, ha_d2⟩

/-- Strict negativity `deriv (jordanPhiT2 p1T2) x < 0` on `(0, π / 2)`. -/
theorem deriv_jordanPhiT2_p1_neg {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    deriv (jordanPhiT2 p1T2) x < 0 := by
  by_contra hge
  push Not at hge
  obtain ⟨a, ha_mem, ha_d1, _⟩ := exists_small_deriv_jordanPhiT2_neg p1T2_lt_p2T2.le hx.1
  have ha_lt_x : a < x := ha_mem.2.trans_le (min_le_left _ _)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv (jordanPhiT2 p1T2))
    (fun t ↦ sincNumer₂ t / t ^ 3 + 8 * p1T2) ha_lt_x
    (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x
      (ha_mem.1.trans_le ht.1).ne').continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_deriv_jordanPhiT2_x (ha_mem.1.trans ht.1).ne')
  have hc_pos : 0 < iteratedDeriv 2 (jordanPhiT2 p1T2) c := by
    rw [iteratedDeriv_two_jordanPhiT2_x (ha_mem.1.trans hc.1).ne', hslope]
    exact div_pos (by linarith) (sub_pos.mpr ha_lt_x)
  have hmono_right : StrictMonoOn (deriv (jordanPhiT2 p1T2)) (Icc x (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x (Real.pi / 2))
      (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x
        (hx.1.trans_le ht.1).ne').continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_deriv_jordanPhiT2_x (hx.1.trans ht.1).ne').deriv,
      ← iteratedDeriv_two_jordanPhiT2_x (hx.1.trans ht.1).ne']
    exact hc_pos.trans (strictMonoOn_iteratedDeriv_two_jordanPhiT2 p1T2
      ⟨ha_mem.1.trans hc.1, (hc.2.trans hx.2).le⟩ ⟨hx.1.trans ht.1, ht.2.le⟩
      (hc.2.trans ht.1))
  have hpi := hmono_right (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2
  rw [deriv_jordanPhiT2_pi_div_two, sub_self, mul_zero] at hpi
  linarith

/-- Strict anti-monotonicity of `jordanPhiT2 p1T2` on `[0, π / 2]`. -/
theorem strictAntiOn_jordanPhiT2_p1 :
    StrictAntiOn (jordanPhiT2 p1T2) (Icc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    (continuous_jordanPhiT2 p1T2).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_jordanPhiT2_p1_neg hx

/-! ### Lower Bounds, Upper Bounds, Unique Interior Minimum, and Unique Zero Crossing -/

/-- Lower Jordan-type inequality chain (`sinc` form) for `p ∈ (0, p1T2]` on `(0, π / 2)`. -/
theorem statementT2_part_i_sinc {p x : ℝ} (hp : p ∈ Ioc 0 p1T2)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2) ≤
      2 / Real.pi + p1T2 * (Real.pi ^ 2 - 4 * x ^ 2) ∧
    2 / Real.pi + p1T2 * (Real.pi ^ 2 - 4 * x ^ 2) < Real.sinc x := by
  have hp1_pos : 0 < jordanPhiT2 p1T2 x := by
    have h := strictAntiOn_jordanPhiT2_p1 ⟨hx.1.le, hx.2.le⟩
      (right_mem_Icc.mpr Real.pi_div_two_pos.le) hx.2
    rwa [jordanPhiT2_pi_div_two] at h
  have hle : jordanPhiT2 p1T2 x ≤ jordanPhiT2 p x := by
    rcases hp.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ((decreasinglyStratifiedOn_def _ _ _).mp jordanPhiT2_decreasinglyStratified
        x hx hp.1 p1T2_pos hlt).le
  rw [jordanPhiT2_apply] at hp1_pos hle
  rw [jordanPhiT2_apply] at hle
  exact ⟨by linarith, by linarith⟩

/-- Lower Jordan-type inequality chain (`sin x / x` form) for `p ∈ (0, p1T2]` on `(0, π / 2)`. -/
theorem statementT2_part_i {p x : ℝ} (hp : p ∈ Ioc 0 p1T2)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2) ≤
      2 / Real.pi + p1T2 * (Real.pi ^ 2 - 4 * x ^ 2) ∧
    2 / Real.pi + p1T2 * (Real.pi ^ 2 - 4 * x ^ 2) < Real.sin x / x := by
  rw [← Real.sinc_of_ne_zero hx.1.ne']
  exact statementT2_part_i_sinc hp hx

/-- Sharpness of `p1T2`: for every `p > p1T2`, there exists `x ∈ (0, π / 2)` where
`jordanPhiT2 p x < 0` (equivalently `Real.sin x / x < 2 / π + p * (π ^ 2 - 4 * x ^ 2)`). -/
theorem statementT2_p1_best {p : ℝ} (hp : p1T2 < p) :
    ∃ x ∈ Ioo 0 (Real.pi / 2),
      jordanPhiT2 p x < 0 ∧ Real.sin x / x < 2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2) := by
  have hd_pos : 0 < 4 * Real.pi * (p - p1T2) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hp)
  have hd_at : HasDerivAt (jordanPhiT2 p) (4 * Real.pi * (p - p1T2)) (Real.pi / 2) := by
    rw [← deriv_jordanPhiT2_pi_div_two]
    exact (hasDerivAt_jordanPhiT2_x Real.pi_div_two_pos.ne').differentiableAt.hasDerivAt
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
    (nhdsWithin_mono _ fun _ (h : _ ∈ Iio _) ↦ ne_of_lt h)
  have hev : ∀ᶠ x in 𝓝[<] (Real.pi / 2), 0 < slope (jordanPhiT2 p) (Real.pi / 2) x :=
    hslope (Ioi_mem_nhds hd_pos)
  obtain ⟨x, hx_slope, hx_oo⟩ := (hev.and (Ioo_mem_nhdsLT Real.pi_div_two_pos)).exists
  rw [slope_def_field, jordanPhiT2_pi_div_two, sub_zero] at hx_slope
  have hx_neg : jordanPhiT2 p x < 0 := by
    have hden_neg : x - Real.pi / 2 < 0 := sub_neg.mpr hx_oo.2
    by_contra hnn
    push Not at hnn
    have : jordanPhiT2 p x / (x - Real.pi / 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnn hden_neg.le
    linarith
  refine ⟨x, hx_oo, hx_neg, ?_⟩
  rw [jordanPhiT2_eq_div_of_ne_zero hx_oo.1.ne'] at hx_neg
  linarith

/-- Upper Jordan-type inequality chain (`sinc` form) for `p ∈ [p2T2, ∞)` on `(0, π / 2)`. -/
theorem statementT2_part_iii_sinc {p x : ℝ} (hp : p ∈ Ici p2T2)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.sinc x < 2 / Real.pi + p2T2 * (Real.pi ^ 2 - 4 * x ^ 2) ∧
      2 / Real.pi + p2T2 * (Real.pi ^ 2 - 4 * x ^ 2) ≤
        2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2) := by
  have h2_mem : (2 : ℝ) ∈ Ici q2A := by rw [q2A_def]; exact le_rfl
  have hp2_neg : jordanPhiT2 p2T2 x < 0 := by
    have heq : jordanPhiT2 p2T2 x = jordanPhiA 2 x := by
      rw [jordanPhiT2_def, p2T2_eq_coeffA_two, jordanPhiA_def]
    rw [heq]
    exact (statementA_part_iii h2_mem hx).1.trans_lt (statementA_part_iii h2_mem hx).2
  have hle : jordanPhiT2 p x ≤ jordanPhiT2 p2T2 x := by
    rcases hp.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ((decreasinglyStratifiedOn_def _ _ _).mp jordanPhiT2_decreasinglyStratified
        x hx p2T2_pos (p2T2_pos.trans hlt) hlt).le
  rw [jordanPhiT2_apply] at hp2_neg hle
  rw [jordanPhiT2_apply] at hle
  exact ⟨by linarith, by linarith⟩

/-- Upper Jordan-type inequality chain (`sin x / x` form) for `p ∈ [p2T2, ∞)` on `(0, π / 2)`. -/
theorem statementT2_part_iii {p x : ℝ} (hp : p ∈ Ici p2T2)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.sin x / x < 2 / Real.pi + p2T2 * (Real.pi ^ 2 - 4 * x ^ 2) ∧
      2 / Real.pi + p2T2 * (Real.pi ^ 2 - 4 * x ^ 2) ≤
        2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2) := by
  rw [← Real.sinc_of_ne_zero hx.1.ne']
  exact statementT2_part_iii_sinc hp hx

/-- Sharpness of `p2T2`: for every `p ∈ (0, p2T2)`, there exists `x ∈ (0, π / 2)` where
`0 < jordanPhiT2 p x` (equivalently `2 / π + p * (π ^ 2 - 4 * x ^ 2) < Real.sin x / x`). -/
theorem statementT2_p2_best {p : ℝ} (hp : p ∈ Ioo 0 p2T2) :
    ∃ x ∈ Ioo 0 (Real.pi / 2),
      0 < jordanPhiT2 p x ∧ 2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2) < Real.sin x / x := by
  have h0_pos : 0 < jordanPhiT2 p 0 := by
    rw [jordanPhiT2_zero_eq_mul_sub]
    exact mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr hp.2)
  have hev : ∀ᶠ x in 𝓝[>] 0, 0 < jordanPhiT2 p x :=
    (tendsto_jordanPhiT2_zero_right p) (Ioi_mem_nhds h0_pos)
  obtain ⟨x, hx_pos, hx_oo⟩ := (hev.and (Ioo_mem_nhdsGT Real.pi_div_two_pos)).exists
  refine ⟨x, hx_oo, hx_pos, ?_⟩
  have hx_pos' := hx_pos
  rw [jordanPhiT2_eq_div_of_ne_zero hx_oo.1.ne'] at hx_pos'
  linarith

private lemma exists_unique_crit_jordanPhiT2 {p : ℝ} (hp : p ∈ Ioc p1T2 p2T2) :
    ∃ m ∈ Ioo 0 (Real.pi / 2),
      deriv (jordanPhiT2 p) m = 0 ∧
      StrictAntiOn (jordanPhiT2 p) (Icc 0 m) ∧
      StrictMonoOn (jordanPhiT2 p) (Icc m (Real.pi / 2)) ∧
      jordanPhiT2 p m < 0 ∧
      (∀ x ∈ Icc 0 (Real.pi / 2), x ≠ m → jordanPhiT2 p m < jordanPhiT2 p x) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiT2 p) x = 0 ↔ x = m) := by
  obtain ⟨a, ha_mem, ha_d1, ha_d2⟩ := exists_small_deriv_jordanPhiT2_neg hp.2 Real.pi_div_two_pos
  have ha_oo : a ∈ Ioo 0 (Real.pi / 2) :=
    ⟨ha_mem.1, ha_mem.2.trans_le (min_le_right _ _)⟩
  have hpi_d1 : 0 < deriv (jordanPhiT2 p) (Real.pi / 2) := by
    rw [deriv_jordanPhiT2_pi_div_two]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hp.1)
  obtain ⟨c₀, hc₀, hslope₀⟩ := exists_hasDerivAt_eq_slope (deriv (jordanPhiT2 p))
    (fun t ↦ sincNumer₂ t / t ^ 3 + 8 * p) ha_oo.2
    (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x
      (ha_oo.1.trans_le ht.1).ne').continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_deriv_jordanPhiT2_x (ha_oo.1.trans ht.1).ne')
  have hc₀_d2 : 0 < iteratedDeriv 2 (jordanPhiT2 p) c₀ := by
    rw [iteratedDeriv_two_jordanPhiT2_x (ha_oo.1.trans hc₀.1).ne', hslope₀]
    exact div_pos (by linarith) (sub_pos.mpr ha_oo.2)
  have hpi_d2 : 0 < iteratedDeriv 2 (jordanPhiT2 p) (Real.pi / 2) :=
    hc₀_d2.trans (strictMonoOn_iteratedDeriv_two_jordanPhiT2 p
      ⟨ha_oo.1.trans hc₀.1, hc₀.2.le⟩ ⟨Real.pi_div_two_pos, le_rfl⟩ hc₀.2)
  have hcont_d2 : ContinuousOn (iteratedDeriv 2 (jordanPhiT2 p)) (Icc a (Real.pi / 2)) :=
    fun t ht ↦ (hasDerivAt_iteratedDeriv_two_jordanPhiT2_x
      (ha_oo.1.trans_le ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨z₂, hz₂_ab, hdz₂⟩ :=
    intermediate_value_Ioo ha_oo.2.le hcont_d2 ⟨ha_d2, hpi_d2⟩
  have hz₂_oo : z₂ ∈ Ioo 0 (Real.pi / 2) := ⟨ha_oo.1.trans hz₂_ab.1, hz₂_ab.2⟩
  have hd2_neg : ∀ x ∈ Ioo 0 z₂, iteratedDeriv 2 (jordanPhiT2 p) x < 0 := fun x hx ↦ by
    have h := strictMonoOn_iteratedDeriv_two_jordanPhiT2 p
      ⟨hx.1, hx.2.le.trans hz₂_oo.2.le⟩ ⟨hz₂_oo.1, hz₂_oo.2.le⟩ hx.2
    rwa [hdz₂] at h
  have hd2_pos : ∀ x ∈ Ioo z₂ (Real.pi / 2), 0 < iteratedDeriv 2 (jordanPhiT2 p) x :=
      fun x hx ↦ by
    have h := strictMonoOn_iteratedDeriv_two_jordanPhiT2 p
      ⟨hz₂_oo.1, hz₂_oo.2.le⟩ ⟨hz₂_oo.1.trans hx.1, hx.2.le⟩ hx.1
    rwa [hdz₂] at h
  have hd1_anti : StrictAntiOn (deriv (jordanPhiT2 p)) (Ioc 0 z₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 z₂)
      (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x ht.1.ne').continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_deriv_jordanPhiT2_x ht.1.ne').deriv,
      ← iteratedDeriv_two_jordanPhiT2_x ht.1.ne']
    exact hd2_neg t ht
  have hd1_mono : StrictMonoOn (deriv (jordanPhiT2 p)) (Icc z₂ (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc z₂ (Real.pi / 2))
      (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x
        (hz₂_oo.1.trans_le ht.1).ne').continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_deriv_jordanPhiT2_x (hz₂_oo.1.trans ht.1).ne').deriv,
      ← iteratedDeriv_two_jordanPhiT2_x (hz₂_oo.1.trans ht.1).ne']
    exact hd2_pos t ht
  have hd1_neg_left : ∀ x ∈ Ioc 0 z₂, deriv (jordanPhiT2 p) x < 0 := fun x hx ↦ by
    have hy_le : deriv (jordanPhiT2 p) (x / 2) ≤ 0 := by
      refine ge_of_tendsto (tendsto_deriv_jordanPhiT2_zero_right p) ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hx.1)] with t ht
      exact (hd1_anti ⟨ht.1, ht.2.le.trans ((half_lt_self hx.1).le.trans hx.2)⟩
        ⟨half_pos hx.1, (half_lt_self hx.1).le.trans hx.2⟩ ht.2).le
    exact (hd1_anti ⟨half_pos hx.1, (half_lt_self hx.1).le.trans hx.2⟩ hx
      (half_lt_self hx.1)).trans_le hy_le
  have hz₂_d1_neg : deriv (jordanPhiT2 p) z₂ < 0 := hd1_neg_left z₂ ⟨hz₂_oo.1, le_rfl⟩
  have hcont_d1 : ContinuousOn (deriv (jordanPhiT2 p)) (Icc z₂ (Real.pi / 2)) :=
    fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x
      (hz₂_oo.1.trans_le ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨m, hm_z, hdm⟩ :=
    intermediate_value_Ioo hz₂_oo.2.le hcont_d1 ⟨hz₂_d1_neg, hpi_d1⟩
  have hm_oo : m ∈ Ioo 0 (Real.pi / 2) := ⟨hz₂_oo.1.trans hm_z.1, hm_z.2⟩
  have hd_neg : ∀ x ∈ Ioo 0 m, deriv (jordanPhiT2 p) x < 0 := fun x hx ↦ by
    rcases le_or_gt x z₂ with hle | hgt
    · exact hd1_neg_left x ⟨hx.1, hle⟩
    · have h := hd1_mono ⟨hgt.le, hx.2.le.trans hm_oo.2.le⟩ ⟨hm_z.1.le, hm_z.2.le⟩ hx.2
      rwa [hdm] at h
  have hd_pos : ∀ x ∈ Ioo m (Real.pi / 2), 0 < deriv (jordanPhiT2 p) x := fun x hx ↦ by
    have h := hd1_mono ⟨hm_z.1.le, hm_z.2.le⟩ ⟨(hm_z.1.trans hx.1).le, hx.2.le⟩ hx.1
    rwa [hdm] at h
  have hanti : StrictAntiOn (jordanPhiT2 p) (Icc 0 m) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 m)
      (continuous_jordanPhiT2 p).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hd_neg x hx
  have hmono : StrictMonoOn (jordanPhiT2 p) (Icc m (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc m (Real.pi / 2))
      (continuous_jordanPhiT2 p).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hd_pos x hx
  have hgmin : ∀ x ∈ Icc 0 (Real.pi / 2), x ≠ m → jordanPhiT2 p m < jordanPhiT2 p x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hx.1, hlt.le⟩ (right_mem_Icc.mpr hm_oo.1.le) hlt
    · exact hmono (left_mem_Icc.mpr hm_oo.2.le) ⟨hgt.le, hx.2⟩ hgt
  have hm_neg : jordanPhiT2 p m < 0 := by
    have h := hgmin (Real.pi / 2) (right_mem_Icc.mpr Real.pi_div_two_pos.le) hm_oo.2.ne'
    rwa [jordanPhiT2_pi_div_two] at h
  have hcrit : ∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiT2 p) x = 0 ↔ x = m := fun x hx ↦ by
    refine ⟨fun hd0 ↦ ?_, by rintro rfl; exact hdm⟩
    rcases lt_trichotomy x m with hlt | rfl | hgt
    · exact ((hd_neg x ⟨hx.1, hlt⟩).ne hd0).elim
    · rfl
    · exact ((hd_pos x ⟨hgt, hx.2⟩).ne' hd0).elim
  exact ⟨m, hm_oo, hdm, hanti, hmono, hm_neg, hgmin, hcrit⟩

/-- Existence and uniqueness of the global minimum of `jordanPhiT2 p` on `(0, π / 2)` for every
`p ∈ (p1T2, p2T2]`. -/
theorem existsUnique_isMinOn_jordanPhiT2 {p : ℝ} (hp : p ∈ Ioc p1T2 p2T2) :
    ∃! m ∈ Ioo 0 (Real.pi / 2), IsMinOn (jordanPhiT2 p) (Ioo 0 (Real.pi / 2)) m := by
  obtain ⟨m, hm_oo, _, _, _, _, hgmin, _⟩ := exists_unique_crit_jordanPhiT2 hp
  have hismin : IsMinOn (jordanPhiT2 p) (Ioo 0 (Real.pi / 2)) m := fun x hx ↦ by
    by_cases hxm : x = m
    · subst hxm; exact le_rfl
    · exact (hgmin x ⟨hx.1.le, hx.2.le⟩ hxm).le
  refine ⟨m, ⟨hm_oo, hismin⟩, fun m' ⟨hm'_oo, hmin'⟩ ↦ ?_⟩
  by_contra hne
  have hle : jordanPhiT2 p m' ≤ jordanPhiT2 p m := hmin' hm_oo
  linarith [hgmin m' ⟨hm'_oo.1.le, hm'_oo.2.le⟩ hne]

/-- Unique interior minimum theorem for `jordanPhiT2 p` on `(0, π / 2)` for `p ∈ (p1T2, p2T2]`,
including both global (`IsMinOn`) and local (`IsLocalMin`, `¬ IsLocalMax`) characterizations. -/
theorem statementT2_part_iv {p : ℝ} (hp : p ∈ Ioc p1T2 p2T2) :
    ∃! m ∈ Ioo 0 (Real.pi / 2),
      IsMinOn (jordanPhiT2 p) (Ioo 0 (Real.pi / 2)) m ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMin (jordanPhiT2 p) x ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMax (jordanPhiT2 p) x) := by
  obtain ⟨m, hm_oo, _, hanti, hmono, _, hgmin, hcrit⟩ := exists_unique_crit_jordanPhiT2 hp
  have hismin : IsMinOn (jordanPhiT2 p) (Ioo 0 (Real.pi / 2)) m := fun x hx ↦ by
    by_cases hxm : x = m
    · subst hxm; exact le_rfl
    · exact (hgmin x ⟨hx.1.le, hx.2.le⟩ hxm).le
  have hlmin : ∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMin (jordanPhiT2 p) x ↔ x = m := fun x hx ↦ by
    refine ⟨fun h ↦ (hcrit x hx).mp h.deriv_eq_zero, ?_⟩
    rintro rfl
    refine Filter.mem_of_superset (Ioo_mem_nhds hm_oo.1 hm_oo.2) fun y hy ↦ ?_
    rcases le_or_gt y x with hle | hgt
    · exact hanti.antitoneOn ⟨hy.1.le, hle⟩ (right_mem_Icc.mpr hm_oo.1.le) hle
    · exact hmono.monotoneOn (left_mem_Icc.mpr hm_oo.2.le) ⟨hgt.le, hy.2.le⟩ hgt.le
  have hlmax : ∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMax (jordanPhiT2 p) x := fun x hx hmax ↦ by
    rw [(hcrit x hx).mp hmax.deriv_eq_zero] at hmax
    obtain ⟨y, hy, hge⟩ := Filter.Eventually.exists
      (Filter.inter_mem (Ioo_mem_nhdsGT hm_oo.2) (hmax.filter_mono nhdsWithin_le_nhds))
    simp only [Set.mem_ofPred_eq] at hge
    linarith [hmono (left_mem_Icc.mpr hm_oo.2.le) ⟨hy.1.le, hy.2.le⟩ hy.1]
  refine ⟨m, ⟨hm_oo, hismin, hlmin, hlmax⟩, fun m' ⟨hm'_oo, hmin', _, _⟩ ↦ ?_⟩
  exact (existsUnique_isMinOn_jordanPhiT2 hp).unique ⟨hm'_oo, hmin'⟩ ⟨hm_oo, hismin⟩

/-- Existence and uniqueness of the root `x₀ ∈ (0, π / 2)` of `jordanPhiT2 p` for
`p ∈ (p1T2, p2T2)`. -/
theorem existsUnique_zero_jordanPhiT2 {p : ℝ} (hp : p ∈ Ioo p1T2 p2T2) :
    ∃! x₀ ∈ Ioo 0 (Real.pi / 2), jordanPhiT2 p x₀ = 0 := by
  obtain ⟨m, hm_oo, _, hanti, hmono, hm_neg, _, _⟩ :=
    exists_unique_crit_jordanPhiT2 ⟨hp.1, hp.2.le⟩
  have h0_pos : 0 < jordanPhiT2 p 0 := by
    rw [jordanPhiT2_zero_eq_mul_sub]
    exact mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr hp.2)
  obtain ⟨x₀, hx₀_m, hx₀_zero⟩ := intermediate_value_Ioo' hm_oo.1.le
    (continuous_jordanPhiT2 p).continuousOn ⟨hm_neg, h0_pos⟩
  have hpos_left : ∀ x ∈ Ioo 0 x₀, 0 < jordanPhiT2 p x := fun x hx ↦ by
    have h := hanti ⟨hx.1.le, hx.2.le.trans hx₀_m.2.le⟩ ⟨hx₀_m.1.le, hx₀_m.2.le⟩ hx.2
    rwa [hx₀_zero] at h
  have hneg_right : ∀ x ∈ Ioo x₀ (Real.pi / 2), jordanPhiT2 p x < 0 := fun x hx ↦ by
    rcases le_or_gt x m with hle | hgt
    · have h := hanti ⟨hx₀_m.1.le, hx₀_m.2.le⟩ ⟨(hx₀_m.1.trans hx.1).le, hle⟩ hx.1
      rwa [hx₀_zero] at h
    · have h := hmono ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hm_oo.2.le) hx.2
      rwa [jordanPhiT2_pi_div_two] at h
  refine ⟨x₀, ⟨⟨hx₀_m.1, hx₀_m.2.trans hm_oo.2⟩, hx₀_zero⟩, fun y ⟨hy_oo, hy_zero⟩ ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · linarith [hpos_left y ⟨hy_oo.1, hlt⟩]
  · rfl
  · linarith [hneg_right y ⟨hgt, hy_oo.2⟩]

/-- Unique interior zero and sign separation (`sinc` form) of `jordanPhiT2 p` on `(0, π / 2)`
for `p ∈ (p1T2, p2T2)`. -/
theorem statementT2_part_ii_sinc {p : ℝ} (hp : p ∈ Ioo p1T2 p2T2) :
    ∃! x₀ ∈ Ioo 0 (Real.pi / 2),
      jordanPhiT2 p x₀ = 0 ∧
      (∀ x ∈ Ioo 0 x₀, 2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2) < Real.sinc x) ∧
      (∀ x ∈ Ioo x₀ (Real.pi / 2),
        Real.sinc x < 2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2)) := by
  obtain ⟨m, hm_oo, _, hanti, hmono, hm_neg, _, _⟩ :=
    exists_unique_crit_jordanPhiT2 ⟨hp.1, hp.2.le⟩
  have h0_pos : 0 < jordanPhiT2 p 0 := by
    rw [jordanPhiT2_zero_eq_mul_sub]
    exact mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr hp.2)
  obtain ⟨x₀, hx₀_m, hx₀_zero⟩ := intermediate_value_Ioo' hm_oo.1.le
    (continuous_jordanPhiT2 p).continuousOn ⟨hm_neg, h0_pos⟩
  have hpos_left : ∀ x ∈ Ioo 0 x₀, 0 < jordanPhiT2 p x := fun x hx ↦ by
    have h := hanti ⟨hx.1.le, hx.2.le.trans hx₀_m.2.le⟩ ⟨hx₀_m.1.le, hx₀_m.2.le⟩ hx.2
    rwa [hx₀_zero] at h
  have hneg_right : ∀ x ∈ Ioo x₀ (Real.pi / 2), jordanPhiT2 p x < 0 := fun x hx ↦ by
    rcases le_or_gt x m with hle | hgt
    · have h := hanti ⟨hx₀_m.1.le, hx₀_m.2.le⟩ ⟨(hx₀_m.1.trans hx.1).le, hle⟩ hx.1
      rwa [hx₀_zero] at h
    · have h := hmono ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hm_oo.2.le) hx.2
      rwa [jordanPhiT2_pi_div_two] at h
  refine ⟨x₀, ⟨⟨hx₀_m.1, hx₀_m.2.trans hm_oo.2⟩, hx₀_zero, fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    fun y ⟨hy_oo, hy_zero, _, _⟩ ↦ ?_⟩
  · have h := hpos_left x hx; rw [jordanPhiT2_apply] at h; linarith
  · have h := hneg_right x hx; rw [jordanPhiT2_apply] at h; linarith
  · exact (existsUnique_zero_jordanPhiT2 hp).unique ⟨hy_oo, hy_zero⟩
      ⟨⟨hx₀_m.1, hx₀_m.2.trans hm_oo.2⟩, hx₀_zero⟩

/-- Unique interior zero and sign separation (`sin x / x` form) of `jordanPhiT2 p` on
`(0, π / 2)` for `p ∈ (p1T2, p2T2)`. -/
theorem statementT2_part_ii {p : ℝ} (hp : p ∈ Ioo p1T2 p2T2) :
    ∃! x₀ ∈ Ioo 0 (Real.pi / 2),
      jordanPhiT2 p x₀ = 0 ∧
      (∀ x ∈ Ioo 0 x₀, 2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2) < Real.sin x / x) ∧
      (∀ x ∈ Ioo x₀ (Real.pi / 2),
        Real.sin x / x < 2 / Real.pi + p * (Real.pi ^ 2 - 4 * x ^ 2)) := by
  obtain ⟨x₀, ⟨hx₀_oo, hx₀_zero, hleft, hright⟩, _⟩ := statementT2_part_ii_sinc hp
  refine ⟨x₀, ⟨hx₀_oo, hx₀_zero,
    fun x hx ↦ by rw [← Real.sinc_of_ne_zero hx.1.ne']; exact hleft x hx,
    fun x hx ↦ by rw [← Real.sinc_of_ne_zero (hx₀_oo.1.trans hx.1).ne']; exact hright x hx⟩,
    fun y ⟨hy_oo, hy_zero, _, _⟩ ↦ ?_⟩
  exact (existsUnique_zero_jordanPhiT2 hp).unique ⟨hy_oo, hy_zero⟩ ⟨hx₀_oo, hx₀_zero⟩

/-! ### Equioscillation, Minimax Optimality, and Certified Decimal Enclosures -/

private noncomputable def minPointT2 (p : ℝ) : ℝ :=
  if hp : p ∈ Ioc p1T2 p2T2 then Classical.choose (exists_unique_crit_jordanPhiT2 hp)
  else Real.pi / 4

private lemma minPointT2_spec {p : ℝ} (hp : p ∈ Ioc p1T2 p2T2) :
    minPointT2 p ∈ Ioo 0 (Real.pi / 2) ∧
    deriv (jordanPhiT2 p) (minPointT2 p) = 0 ∧
    StrictAntiOn (jordanPhiT2 p) (Icc 0 (minPointT2 p)) ∧
    StrictMonoOn (jordanPhiT2 p) (Icc (minPointT2 p) (Real.pi / 2)) ∧
    jordanPhiT2 p (minPointT2 p) < 0 ∧
    (∀ x ∈ Icc 0 (Real.pi / 2), x ≠ minPointT2 p →
      jordanPhiT2 p (minPointT2 p) < jordanPhiT2 p x) ∧
    (∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiT2 p) x = 0 ↔ x = minPointT2 p) := by
  rw [minPointT2]
  split_ifs
  exact Classical.choose_spec (exists_unique_crit_jordanPhiT2 hp)

private lemma minPointT2_isMinOn {p : ℝ} (hp : p ∈ Ioc p1T2 p2T2) :
    IsMinOn (jordanPhiT2 p) (Ioo 0 (Real.pi / 2)) (minPointT2 p) := fun x hx ↦ by
  by_cases hxm : x = minPointT2 p
  · subst hxm; exact le_rfl
  · exact ((minPointT2_spec hp).2.2.2.2.2.1 x ⟨hx.1.le, hx.2.le⟩ hxm).le

private noncomputable def posEndT2 (p : ℝ) : ℝ := jordanPhiT2 p 0
private noncomputable def minValT2 (p : ℝ) : ℝ := jordanPhiT2 p (minPointT2 p)
private noncomputable def gapT2 (p : ℝ) : ℝ := posEndT2 p + minValT2 p

private lemma posEndT2_eq (p : ℝ) : posEndT2 p = 1 - 2 / Real.pi - p * Real.pi ^ 2 := by
  rw [posEndT2, jordanPhiT2_zero]

private lemma posEndT2_pos {p : ℝ} (hp : p < p2T2) : 0 < posEndT2 p := by
  rw [posEndT2, jordanPhiT2_zero_eq_mul_sub]
  exact mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr hp)

private lemma strictAntiOn_posEndT2 : StrictAntiOn posEndT2 univ := fun p₁ _ p₂ _ hp ↦ by
  rw [posEndT2_eq, posEndT2_eq]
  nlinarith [sq_pos_of_pos Real.pi_pos]

private lemma strictAntiOn_minValT2 : StrictAntiOn minValT2 (Ioc p1T2 p2T2) :=
    fun p₁ hp₁ p₂ hp₂ hp ↦ by
  have hm₁ := (minPointT2_spec hp₁).1
  calc minValT2 p₂ ≤ jordanPhiT2 p₂ (minPointT2 p₁) := minPointT2_isMinOn hp₂ hm₁
    _ < jordanPhiT2 p₁ (minPointT2 p₁) :=
      (decreasinglyStratifiedOn_def _ _ _).mp jordanPhiT2_decreasinglyStratified
        (minPointT2 p₁) hm₁ (p1T2_pos.trans hp₁.1) (p1T2_pos.trans hp₂.1) hp
    _ = minValT2 p₁ := rfl

private lemma strictAntiOn_gapT2 : StrictAntiOn gapT2 (Ioo p1T2 p2T2) :=
    fun p₁ hp₁ p₂ hp₂ hp ↦ by
  rw [gapT2, gapT2]
  linarith [strictAntiOn_posEndT2 trivial trivial hp,
    strictAntiOn_minValT2 ⟨hp₁.1, hp₁.2.le⟩ ⟨hp₂.1, hp₂.2.le⟩ hp]

private lemma jordanPhiT2_p_lipschitz (p₁ p₂ : ℝ) {x : ℝ} (hx : x ∈ Icc 0 (Real.pi / 2)) :
    |jordanPhiT2 p₁ x - jordanPhiT2 p₂ x| ≤ Real.pi ^ 2 * |p₁ - p₂| := by
  have hdiff : jordanPhiT2 p₁ x - jordanPhiT2 p₂ x =
      (p₂ - p₁) * (Real.pi ^ 2 - 4 * x ^ 2) := by
    rw [jordanPhiT2_apply, jordanPhiT2_apply]
    ring
  have hb0 : 0 ≤ Real.pi ^ 2 - 4 * x ^ 2 := by nlinarith [hx.1, hx.2]
  have hb1 : Real.pi ^ 2 - 4 * x ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_nonneg x]
  rw [hdiff, abs_mul, abs_sub_comm p₂ p₁, abs_of_nonneg hb0, mul_comm]
  exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)

private lemma continuousOn_gapT2 : ContinuousOn gapT2 (Ioo p1T2 p2T2) := by
  have hmin_cont : ContinuousOn minValT2 (Ioo p1T2 p2T2) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    refine ⟨ε / Real.pi ^ 2, div_pos hε hpi2, fun p' hp' hdist ↦ ?_⟩
    have hp_oc : p ∈ Ioc p1T2 p2T2 := ⟨hp.1, hp.2.le⟩
    have hp'_oc : p' ∈ Ioc p1T2 p2T2 := ⟨hp'.1, hp'.2.le⟩
    have hm := (minPointT2_spec hp_oc).1
    have hm' := (minPointT2_spec hp'_oc).1
    have hlip1 := jordanPhiT2_p_lipschitz p' p ⟨hm.1.le, hm.2.le⟩
    have hlip2 := jordanPhiT2_p_lipschitz p p' ⟨hm'.1.le, hm'.2.le⟩
    have hmin1 : jordanPhiT2 p (minPointT2 p) ≤ jordanPhiT2 p (minPointT2 p') :=
      minPointT2_isMinOn hp_oc hm'
    have hmin2 : jordanPhiT2 p' (minPointT2 p') ≤ jordanPhiT2 p' (minPointT2 p) :=
      minPointT2_isMinOn hp'_oc hm
    rw [Real.dist_eq] at hdist ⊢
    have hpidist : Real.pi ^ 2 * |p' - p| < ε := (lt_div_iff₀' hpi2).mp hdist
    have h1 : minValT2 p' - minValT2 p ≤ Real.pi ^ 2 * |p' - p| := by
      have hsub : minValT2 p' - minValT2 p ≤
          jordanPhiT2 p' (minPointT2 p) - jordanPhiT2 p (minPointT2 p) := by
        rw [minValT2, minValT2]; linarith
      exact hsub.trans ((le_abs_self _).trans hlip1)
    have h2 : minValT2 p - minValT2 p' ≤ Real.pi ^ 2 * |p' - p| := by
      have hsub : minValT2 p - minValT2 p' ≤
          jordanPhiT2 p (minPointT2 p') - jordanPhiT2 p' (minPointT2 p') := by
        rw [minValT2, minValT2]; linarith
      rw [abs_sub_comm p p'] at hlip2
      exact hsub.trans ((le_abs_self _).trans hlip2)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpos_cont : ContinuousOn posEndT2 (Ioo p1T2 p2T2) := by
    have hfun : posEndT2 = fun p ↦ 1 - 2 / Real.pi - p * Real.pi ^ 2 := funext posEndT2_eq
    rw [hfun]
    exact ((continuous_const.sub continuous_const).sub
      (continuous_id.mul continuous_const)).continuousOn
  exact hpos_cont.add hmin_cont

private lemma sinPoly_two_eq (x : ℝ) : sinPoly 2 x = x - x ^ 3 / 6 := by
  simp only [sinPoly_succ, sinPoly_zero]; norm_num [Nat.factorial]; ring

private lemma sinPoly_six_eq (x : ℝ) :
    sinPoly 6 x =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 := by
  simp only [sinPoly_succ, sinPoly_zero]; norm_num [Nat.factorial]; ring

private lemma sinPoly_seven_eq (x : ℝ) :
    sinPoly 7 x = sinPoly 6 x + x ^ 13 / 6227020800 := by
  rw [sinPoly_succ 6 x]; norm_num [Nat.factorial]

private lemma sinPoly_eight_eq (x : ℝ) :
    sinPoly 8 x = sinPoly 7 x - x ^ 15 / 1307674368000 := by
  rw [sinPoly_succ 7 x]; norm_num [Nat.factorial]; ring

private lemma cosPoly_three_eq (x : ℝ) : cosPoly 3 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  simp only [cosPoly_succ, cosPoly_zero]; norm_num [Nat.factorial]; ring

private lemma cosPoly_five_eq (x : ℝ) :
    cosPoly 5 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  simp only [cosPoly_succ, cosPoly_zero]; norm_num [Nat.factorial]; ring

private lemma cosPoly_seven_eq (x : ℝ) :
    cosPoly 7 x = cosPoly 5 x - x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
  rw [cosPoly_succ 6 x, cosPoly_succ 5 x]; norm_num [Nat.factorial]; ring

private lemma cosPoly_eight_eq (x : ℝ) :
    cosPoly 8 x = cosPoly 7 x - x ^ 14 / 87178291200 := by
  rw [cosPoly_succ 7 x]; norm_num [Nat.factorial]; ring

private noncomputable def piLo : ℝ := 833719 / 265381
private noncomputable def piHi : ℝ := 312689 / 99532
private noncomputable def pLoT2 : ℝ := 36014802 / 1000000000
private noncomputable def pHiT2 : ℝ := 36014808 / 1000000000
private noncomputable def xHiT2 : ℝ := 11947 / 10000
private noncomputable def xLoT2 : ℝ := 9787 / 8192
private noncomputable def deltaT2 : ℝ := 1 / 100000000

private lemma piLo_lt_pi : piLo < Real.pi :=
  lt_trans (by rw [piLo]; norm_num) Real.pi_gt_d20

private lemma pi_lt_piHi : Real.pi < piHi :=
  lt_trans Real.pi_lt_d20 (by rw [piHi]; norm_num)

private lemma piLo_pos : 0 < piLo := by rw [piLo]; norm_num

private lemma pLoT2_mem_Ioo : pLoT2 ∈ Ioo p1T2 p2T2 :=
  ⟨p1T2_lt.trans (by rw [pLoT2]; norm_num : (0.032252 : ℝ) < pLoT2),
    (by rw [pLoT2]; norm_num : pLoT2 < 0.036818).trans p2T2_gt⟩

private lemma pHiT2_mem_Ioo : pHiT2 ∈ Ioo p1T2 p2T2 :=
  ⟨p1T2_lt.trans (by rw [pHiT2]; norm_num : (0.032252 : ℝ) < pHiT2),
    (by rw [pHiT2]; norm_num : pHiT2 < 0.036818).trans p2T2_gt⟩

private lemma gapT2_pHiT2_neg : gapT2 pHiT2 < 0 := by
  have hy_oo : xHiT2 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by rw [xHiT2]; norm_num, by rw [xHiT2]; linarith [Real.pi_gt_d6]⟩
  have hp_oc : pHiT2 ∈ Ioc p1T2 p2T2 := ⟨pHiT2_mem_Ioo.1, pHiT2_mem_Ioo.2.le⟩
  have hmin : jordanPhiT2 pHiT2 (minPointT2 pHiT2) ≤ jordanPhiT2 pHiT2 xHiT2 :=
    minPointT2_isMinOn hp_oc hy_oo
  have hsin_ub : Real.sin xHiT2 < sinPoly 7 xHiT2 := sin_lt_sinPoly_odd 3 hy_oo.1
  have hsin_div : Real.sin xHiT2 / xHiT2 < sinPoly 7 xHiT2 / xHiT2 :=
    div_lt_div_of_pos_right hsin_ub hy_oo.1
  have hpi_inv : 4 / piHi < 4 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos pi_lt_piHi
  have hpi2_lo : piLo ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ piLo_lt_pi piLo_pos.le (by norm_num)
  have hmul_pi :
      2 * pHiT2 * (piLo ^ 2 - 2 * xHiT2 ^ 2) < 2 * pHiT2 * (Real.pi ^ 2 - 2 * xHiT2 ^ 2) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hpi2_lo _) (by rw [pHiT2]; norm_num)
  have hsum_eq : posEndT2 pHiT2 + jordanPhiT2 pHiT2 xHiT2 =
      1 - 4 / Real.pi + Real.sin xHiT2 / xHiT2 -
        2 * pHiT2 * (Real.pi ^ 2 - 2 * xHiT2 ^ 2) := by
    rw [posEndT2_eq, jordanPhiT2_eq_div_of_ne_zero hy_oo.1.ne']
    ring
  have hnum : 1 - 4 / piHi + sinPoly 7 xHiT2 / xHiT2 -
      2 * pHiT2 * (piLo ^ 2 - 2 * xHiT2 ^ 2) < 0 := by
    rw [sinPoly_seven_eq, sinPoly_six_eq, piLo, piHi, pHiT2, xHiT2]; norm_num
  rw [gapT2, minValT2]
  linarith

private lemma strictMonoOn_deriv_pLoT2_Icc_one :
    StrictMonoOn (deriv (jordanPhiT2 pLoT2)) (Icc 1 (Real.pi / 2)) := by
  have hcos1 : Real.cos 1 < cosPoly 3 1 := cos_lt_cosPoly_odd le_rfl zero_lt_one
  have hsin1 : sinPoly 2 1 < Real.sin 1 := sinPoly_even_lt_sin 0 zero_lt_one
  have hd2_one : 0 < iteratedDeriv 2 (jordanPhiT2 pLoT2) 1 := by
    rw [iteratedDeriv_two_jordanPhiT2_x one_ne_zero, sincNumer₂_eq]
    rw [cosPoly_three_eq] at hcos1
    rw [sinPoly_two_eq] at hsin1
    rw [pLoT2]
    norm_num at hcos1 hsin1 ⊢
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (Real.pi / 2))
    (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x
      (zero_lt_one.trans_le ht.1).ne').continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_deriv_jordanPhiT2_x (zero_lt_one.trans ht.1).ne').deriv,
    ← iteratedDeriv_two_jordanPhiT2_x (zero_lt_one.trans ht.1).ne']
  exact hd2_one.trans (strictMonoOn_iteratedDeriv_two_jordanPhiT2 pLoT2
    ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩ ⟨zero_lt_one.trans ht.1, ht.2.le⟩ ht.1)

private lemma minPointT2_pLoT2_gt_one : 1 < minPointT2 pLoT2 := by
  have hp_oc : pLoT2 ∈ Ioc p1T2 p2T2 := ⟨pLoT2_mem_Ioo.1, pLoT2_mem_Ioo.2.le⟩
  obtain ⟨hm_oo, hdm, _, hmono, _, _, _⟩ := minPointT2_spec hp_oc
  have hcos1 : Real.cos 1 < cosPoly 3 1 := cos_lt_cosPoly_odd le_rfl zero_lt_one
  have hsin1 : sinPoly 2 1 < Real.sin 1 := sinPoly_even_lt_sin 0 zero_lt_one
  have hd1_one : deriv (jordanPhiT2 pLoT2) 1 < 0 := by
    rw [deriv_jordanPhiT2_x one_ne_zero, sincNumer₁_eq]
    rw [cosPoly_three_eq] at hcos1
    rw [sinPoly_two_eq] at hsin1
    rw [pLoT2]
    norm_num at hcos1 hsin1 ⊢
    linarith
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with h_eq | hlt
  · rw [h_eq] at hdm; linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (jordanPhiT2 pLoT2)
      (deriv (jordanPhiT2 pLoT2)) hlt (continuous_jordanPhiT2 pLoT2).continuousOn
      fun t ht ↦ (hasDerivAt_jordanPhiT2_x (hm_oo.1.trans ht.1).ne').differentiableAt.hasDerivAt
    have hlt_val : jordanPhiT2 pLoT2 (minPointT2 pLoT2) < jordanPhiT2 pLoT2 1 :=
      hmono (left_mem_Icc.mpr hm_oo.2.le) ⟨hlt.le, by linarith [Real.pi_gt_three]⟩ hlt
    have hdc_pos : 0 < deriv (jordanPhiT2 pLoT2) c := by
      rw [hslope]
      exact div_pos (sub_pos.mpr hlt_val) (sub_pos.mpr hlt)
    have hanti_d := strictMonoOn_iteratedDeriv_two_jordanPhiT2 pLoT2
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (deriv (jordanPhiT2 pLoT2))
      (fun t ↦ sincNumer₂ t / t ^ 3 + 8 * pLoT2) hc.1
      (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x
        (hm_oo.1.trans_le ht.1).ne').continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_deriv_jordanPhiT2_x (hm_oo.1.trans ht.1).ne')
    rw [hdm, sub_zero] at hslope₂
    have hc₂_d2 : 0 < iteratedDeriv 2 (jordanPhiT2 pLoT2) c₂ := by
      rw [iteratedDeriv_two_jordanPhiT2_x (hm_oo.1.trans hc₂.1).ne', hslope₂]
      exact div_pos hdc_pos (sub_pos.mpr hc.1)
    have hmono_c : StrictMonoOn (deriv (jordanPhiT2 pLoT2)) (Icc c 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc c 1)
        (fun t ht ↦ (hasDerivAt_deriv_jordanPhiT2_x
          ((hm_oo.1.trans hc.1).trans_le ht.1).ne').continuousAt.continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_deriv_jordanPhiT2_x ((hm_oo.1.trans hc.1).trans ht.1).ne').deriv,
        ← iteratedDeriv_two_jordanPhiT2_x ((hm_oo.1.trans hc.1).trans ht.1).ne']
      exact hc₂_d2.trans (hanti_d ⟨hm_oo.1.trans hc₂.1,
        (hc₂.2.trans hc.2).le.trans (by linarith [Real.pi_gt_three])⟩
        ⟨(hm_oo.1.trans hc.1).trans ht.1, ht.2.le.trans (by linarith [Real.pi_gt_three])⟩
        (hc₂.2.trans ht.1))
    linarith [hmono_c (left_mem_Icc.mpr hc.2.le) (right_mem_Icc.mpr hc.2.le) hc.2]

private lemma jordanPhiT2_pLoT2_ge_tangent {x y : ℝ}
    (hx : x ∈ Ioo 1 (Real.pi / 2)) (hy : y ∈ Ioo 1 (Real.pi / 2)) :
    jordanPhiT2 pLoT2 y + deriv (jordanPhiT2 pLoT2) y * (x - y) ≤ jordanPhiT2 pLoT2 x := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (jordanPhiT2 pLoT2)
      (deriv (jordanPhiT2 pLoT2)) hlt (continuous_jordanPhiT2 pLoT2).continuousOn
      fun t ht ↦
        (hasDerivAt_jordanPhiT2_x ((zero_lt_one.trans hx.1).trans ht.1).ne')
          |>.differentiableAt.hasDerivAt
    have hcd : deriv (jordanPhiT2 pLoT2) c < deriv (jordanPhiT2 pLoT2) y :=
      strictMonoOn_deriv_pLoT2_Icc_one ⟨(hx.1.trans hc.1).le, hc.2.le.trans hy.2.le⟩
        ⟨hy.1.le, hy.2.le⟩ hc.2
    have hdiff : deriv (jordanPhiT2 pLoT2) c * (y - x) =
        jordanPhiT2 pLoT2 y - jordanPhiT2 pLoT2 x :=
      (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
    have hmul : deriv (jordanPhiT2 pLoT2) c * (y - x) < deriv (jordanPhiT2 pLoT2) y * (y - x) :=
      mul_lt_mul_of_pos_right hcd (sub_pos.mpr hlt)
    linarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (jordanPhiT2 pLoT2)
      (deriv (jordanPhiT2 pLoT2)) hgt (continuous_jordanPhiT2 pLoT2).continuousOn
      fun t ht ↦
        (hasDerivAt_jordanPhiT2_x ((zero_lt_one.trans hy.1).trans ht.1).ne')
          |>.differentiableAt.hasDerivAt
    have hcd : deriv (jordanPhiT2 pLoT2) y < deriv (jordanPhiT2 pLoT2) c :=
      strictMonoOn_deriv_pLoT2_Icc_one ⟨hy.1.le, hy.2.le⟩
        ⟨(hy.1.trans hc.1).le, hc.2.le.trans hx.2.le⟩ hc.1
    have hdiff : deriv (jordanPhiT2 pLoT2) c * (x - y) =
        jordanPhiT2 pLoT2 x - jordanPhiT2 pLoT2 y :=
      (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
    have hmul : deriv (jordanPhiT2 pLoT2) y * (x - y) < deriv (jordanPhiT2 pLoT2) c * (x - y) :=
      mul_lt_mul_of_pos_right hcd (sub_pos.mpr hgt)
    linarith

private lemma gapT2_pLoT2_pos : 0 < gapT2 pLoT2 := by
  have hy_1 : xLoT2 ∈ Ioo 1 (Real.pi / 2) :=
    ⟨by rw [xLoT2]; norm_num, by rw [xLoT2]; linarith [Real.pi_gt_d6]⟩
  have hy_pos : 0 < xLoT2 := zero_lt_one.trans hy_1.1
  have hp_oc : pLoT2 ∈ Ioc p1T2 p2T2 := ⟨pLoT2_mem_Ioo.1, pLoT2_mem_Ioo.2.le⟩
  have hm_oo : minPointT2 pLoT2 ∈ Ioo 0 (Real.pi / 2) := (minPointT2_spec hp_oc).1
  have hm_1 : minPointT2 pLoT2 ∈ Ioo 1 (Real.pi / 2) := ⟨minPointT2_pLoT2_gt_one, hm_oo.2⟩
  have htan := jordanPhiT2_pLoT2_ge_tangent hm_1 hy_1
  have hdist : |minPointT2 pLoT2 - xLoT2| < 1 := by
    rw [abs_lt]
    have h1 : piHi / 2 - xLoT2 < 1 := by rw [piHi, xLoT2]; norm_num
    have h2 : -1 < 1 - xLoT2 := by rw [xLoT2]; norm_num
    exact ⟨by linarith [hm_1.1, h2], by linarith [hm_1.2, pi_lt_piHi, h1]⟩
  have hsin_ub : Real.sin xLoT2 < sinPoly 7 xLoT2 := sin_lt_sinPoly_odd 3 hy_pos
  have hsin_lb : sinPoly 8 xLoT2 < Real.sin xLoT2 := sinPoly_even_lt_sin 3 hy_pos
  have hcos_ub : Real.cos xLoT2 < cosPoly 7 xLoT2 :=
    cos_lt_cosPoly_odd (k := 3) (by norm_num) hy_pos
  have hcos_lb : cosPoly 8 xLoT2 < Real.cos xLoT2 := cosPoly_even_lt_cos 3 hy_pos
  have hd_eq : deriv (jordanPhiT2 pLoT2) xLoT2 =
      (xLoT2 * Real.cos xLoT2 - Real.sin xLoT2) / xLoT2 ^ 2 + 8 * pLoT2 * xLoT2 := by
    rw [deriv_jordanPhiT2_x hy_pos.ne', sincNumer₁_eq]
  have hd_abs : |deriv (jordanPhiT2 pLoT2) xLoT2| ≤ deltaT2 := by
    rw [abs_le, hd_eq]
    have hy2 : 0 < xLoT2 ^ 2 := sq_pos_of_pos hy_pos
    have hub : (xLoT2 * Real.cos xLoT2 - Real.sin xLoT2) / xLoT2 ^ 2 + 8 * pLoT2 * xLoT2 ≤
        (xLoT2 * cosPoly 7 xLoT2 - sinPoly 8 xLoT2) / xLoT2 ^ 2 + 8 * pLoT2 * xLoT2 := by
      have h1 : xLoT2 * Real.cos xLoT2 - Real.sin xLoT2 ≤
          xLoT2 * cosPoly 7 xLoT2 - sinPoly 8 xLoT2 := by
        linarith [mul_lt_mul_of_pos_left hcos_ub hy_pos, hsin_lb]
      linarith [div_le_div_of_nonneg_right h1 hy2.le]
    have hlb : (xLoT2 * cosPoly 8 xLoT2 - sinPoly 7 xLoT2) / xLoT2 ^ 2 + 8 * pLoT2 * xLoT2 ≤
        (xLoT2 * Real.cos xLoT2 - Real.sin xLoT2) / xLoT2 ^ 2 + 8 * pLoT2 * xLoT2 := by
      have h1 : xLoT2 * cosPoly 8 xLoT2 - sinPoly 7 xLoT2 ≤
          xLoT2 * Real.cos xLoT2 - Real.sin xLoT2 := by
        linarith [mul_lt_mul_of_pos_left hcos_lb hy_pos, hsin_ub]
      linarith [div_le_div_of_nonneg_right h1 hy2.le]
    have hnum1 : (xLoT2 * cosPoly 7 xLoT2 - sinPoly 8 xLoT2) / xLoT2 ^ 2 + 8 * pLoT2 * xLoT2 ≤
        deltaT2 := by
      rw [cosPoly_seven_eq, cosPoly_five_eq, sinPoly_eight_eq, sinPoly_seven_eq, sinPoly_six_eq,
        pLoT2, xLoT2, deltaT2]
      norm_num
    have hnum2 : -deltaT2 ≤
        (xLoT2 * cosPoly 8 xLoT2 - sinPoly 7 xLoT2) / xLoT2 ^ 2 + 8 * pLoT2 * xLoT2 := by
      rw [cosPoly_eight_eq, cosPoly_seven_eq, cosPoly_five_eq, sinPoly_seven_eq, sinPoly_six_eq,
        pLoT2, xLoT2, deltaT2]
      norm_num
    exact ⟨by linarith, by linarith⟩
  have hprod : -deltaT2 ≤ deriv (jordanPhiT2 pLoT2) xLoT2 * (minPointT2 pLoT2 - xLoT2) := by
    have habs : |deriv (jordanPhiT2 pLoT2) xLoT2 * (minPointT2 pLoT2 - xLoT2)| ≤ deltaT2 := by
      rw [abs_mul]
      calc |deriv (jordanPhiT2 pLoT2) xLoT2| * |minPointT2 pLoT2 - xLoT2|
          ≤ deltaT2 * 1 :=
            mul_le_mul hd_abs hdist.le (abs_nonneg _) (by rw [deltaT2]; norm_num)
        _ = deltaT2 := mul_one _
    linarith [neg_abs_le (deriv (jordanPhiT2 pLoT2) xLoT2 * (minPointT2 pLoT2 - xLoT2))]
  have hsin_div : sinPoly 8 xLoT2 / xLoT2 < Real.sin xLoT2 / xLoT2 :=
    div_lt_div_of_pos_right hsin_lb hy_pos
  have hpi_inv : 4 / Real.pi < 4 / piLo :=
    div_lt_div_of_pos_left (by norm_num) piLo_pos piLo_lt_pi
  have hpi2_hi : Real.pi ^ 2 < piHi ^ 2 :=
    pow_lt_pow_left₀ pi_lt_piHi Real.pi_pos.le (by norm_num)
  have hmul_pi :
      2 * pLoT2 * (Real.pi ^ 2 - 2 * xLoT2 ^ 2) < 2 * pLoT2 * (piHi ^ 2 - 2 * xLoT2 ^ 2) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hpi2_hi _) (by rw [pLoT2]; norm_num)
  have hsum_eq : posEndT2 pLoT2 + jordanPhiT2 pLoT2 xLoT2 =
      1 - 4 / Real.pi + Real.sin xLoT2 / xLoT2 -
        2 * pLoT2 * (Real.pi ^ 2 - 2 * xLoT2 ^ 2) := by
    rw [posEndT2_eq, jordanPhiT2_eq_div_of_ne_zero hy_pos.ne']
    ring
  have hnum : 0 < 1 - 4 / piLo + sinPoly 8 xLoT2 / xLoT2 -
      2 * pLoT2 * (piHi ^ 2 - 2 * xLoT2 ^ 2) - deltaT2 := by
    rw [sinPoly_eight_eq, sinPoly_seven_eq, sinPoly_six_eq, piLo, piHi, pLoT2, xLoT2, deltaT2]
    norm_num
  rw [gapT2, minValT2]
  linarith

private lemma posEndT2_pHiT2_gt : (0.0079283 : ℝ) < posEndT2 pHiT2 := by
  have hpi2_hi : Real.pi ^ 2 < piHi ^ 2 :=
    pow_lt_pow_left₀ pi_lt_piHi Real.pi_pos.le (by norm_num)
  have hmul_pi : pHiT2 * Real.pi ^ 2 < pHiT2 * piHi ^ 2 :=
    mul_lt_mul_of_pos_left hpi2_hi (by rw [pHiT2]; norm_num)
  have hinv : 2 / Real.pi < 2 / piLo :=
    div_lt_div_of_pos_left two_pos piLo_pos piLo_lt_pi
  have hnum : (0.0079283 : ℝ) < 1 - 2 / piLo - pHiT2 * piHi ^ 2 := by
    rw [pHiT2, piLo, piHi]; norm_num
  rw [posEndT2_eq]
  linarith

private lemma posEndT2_pLoT2_lt : posEndT2 pLoT2 < (0.0079284 : ℝ) := by
  have hpi2_lo : piLo ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ piLo_lt_pi piLo_pos.le (by norm_num)
  have hmul_pi : pLoT2 * piLo ^ 2 < pLoT2 * Real.pi ^ 2 :=
    mul_lt_mul_of_pos_left hpi2_lo (by rw [pLoT2]; norm_num)
  have hinv : 2 / piHi < 2 / Real.pi :=
    div_lt_div_of_pos_left two_pos Real.pi_pos pi_lt_piHi
  have hnum : 1 - 2 / piHi - pLoT2 * piLo ^ 2 < (0.0079284 : ℝ) := by
    rw [pLoT2, piLo, piHi]; norm_num
  rw [posEndT2_eq]
  linarith

private lemma bddAbove_abs_jordanPhiT2 (p : ℝ) :
    BddAbove ((fun x ↦ |jordanPhiT2 p x|) '' Ioo 0 (Real.pi / 2)) :=
  (isCompact_Icc.image_of_continuousOn (continuous_jordanPhiT2 p).abs.continuousOn).bddAbove.mono
    (Set.image_mono Ioo_subset_Icc_self)

private lemma abs_zero_le_supAbsError_jordanPhiT2 (p : ℝ) :
    |jordanPhiT2 p 0| ≤ supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p := by
  refine le_of_tendsto (tendsto_jordanPhiT2_zero_right p).abs ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
  exact abs_le_supAbsError (bddAbove_abs_jordanPhiT2 p) hx

private lemma Ioo_pi_div_two_nonempty : (Ioo (0 : ℝ) (Real.pi / 2)).Nonempty :=
  ⟨Real.pi / 4, by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma bddBelow_supAbsError_T2 :
    BddBelow (supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) '' Ioi 0) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩
         exact supAbsError_nonneg Ioo_pi_div_two_nonempty (bddAbove_abs_jordanPhiT2 p)⟩

private lemma supAbsError_eq_of_gapT2_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T2 p2T2)
    (hgap : gapT2 p₀ = 0) :
    supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ = posEndT2 p₀ := by
  have hp₀_oc : p₀ ∈ Ioc p1T2 p2T2 := ⟨hp₀.1, hp₀.2.le⟩
  obtain ⟨hm_oo, _, hanti, hmono, hm_neg, _, _⟩ := minPointT2_spec hp₀_oc
  have heq : posEndT2 p₀ = -minValT2 p₀ := by rw [gapT2] at hgap; linarith
  have hpos : 0 < posEndT2 p₀ := posEndT2_pos hp₀.2
  have hle : supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ ≤ posEndT2 p₀ := by
    refine supAbsError_le Ioo_pi_div_two_nonempty fun x hx ↦ ?_
    rw [abs_le]
    have hlow : -posEndT2 p₀ ≤ jordanPhiT2 p₀ x := by
      have hmin : jordanPhiT2 p₀ (minPointT2 p₀) ≤ jordanPhiT2 p₀ x :=
        minPointT2_isMinOn hp₀_oc hx
      rw [minValT2] at heq
      linarith
    have hup : jordanPhiT2 p₀ x ≤ posEndT2 p₀ := by
      rcases le_or_gt x (minPointT2 p₀) with hxm | hmx
      · exact (hanti (left_mem_Icc.mpr hm_oo.1.le) ⟨hx.1.le, hxm⟩ hx.1).le
      · have h := hmono ⟨hmx.le, hx.2.le⟩ (right_mem_Icc.mpr hm_oo.2.le) hx.2
        rw [jordanPhiT2_pi_div_two] at h
        linarith
    exact ⟨hlow, hup⟩
  have hge : posEndT2 p₀ ≤ supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ := by
    calc posEndT2 p₀ = -minValT2 p₀ := heq
      _ = |jordanPhiT2 p₀ (minPointT2 p₀)| := (abs_of_neg hm_neg).symm
      _ ≤ supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ :=
        abs_le_supAbsError (bddAbove_abs_jordanPhiT2 p₀) hm_oo
  exact le_antisymm hle hge

private lemma minimax_strict_of_gapT2_zero {p₀ p : ℝ} (hp₀ : p₀ ∈ Ioo p1T2 p2T2)
    (hgap : gapT2 p₀ = 0) (hp : p ∈ Ioi 0) (hne : p ≠ p₀) :
    supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ <
      supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p := by
  have hsup0 := supAbsError_eq_of_gapT2_zero hp₀ hgap
  have hp₀_oc : p₀ ∈ Ioc p1T2 p2T2 := ⟨hp₀.1, hp₀.2.le⟩
  obtain ⟨hm₀, _, _, _, hm₀_neg, _, _⟩ := minPointT2_spec hp₀_oc
  have heq : posEndT2 p₀ = -minValT2 p₀ := by rw [gapT2] at hgap; linarith
  rcases lt_trichotomy p p₀ with hlt | rfl | hgt
  · have h0_pos : 0 < jordanPhiT2 p 0 := posEndT2_pos (hlt.trans hp₀.2)
    rw [hsup0]
    calc posEndT2 p₀ < posEndT2 p := strictAntiOn_posEndT2 trivial trivial hlt
      _ = |jordanPhiT2 p 0| := (abs_of_pos h0_pos).symm
      _ ≤ supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p :=
        abs_zero_le_supAbsError_jordanPhiT2 p
  · exact (hne rfl).elim
  · have hlt_m : jordanPhiT2 p (minPointT2 p₀) < jordanPhiT2 p₀ (minPointT2 p₀) :=
      (decreasinglyStratifiedOn_def _ _ _).mp jordanPhiT2_decreasinglyStratified
        (minPointT2 p₀) hm₀ (p1T2_pos.trans hp₀.1) hp hgt
    have hm_p_neg : jordanPhiT2 p (minPointT2 p₀) < 0 := hlt_m.trans hm₀_neg
    rw [hsup0, heq, minValT2]
    calc -jordanPhiT2 p₀ (minPointT2 p₀) < -jordanPhiT2 p (minPointT2 p₀) := neg_lt_neg hlt_m
      _ = |jordanPhiT2 p (minPointT2 p₀)| := (abs_of_neg hm_p_neg).symm
      _ ≤ supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p :=
        abs_le_supAbsError (bddAbove_abs_jordanPhiT2 p) hm₀

private lemma isMinimaxApproximantOn_of_gapT2_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T2 p2T2)
    (hgap : gapT2 p₀ = 0) :
    IsMinimaxApproximantOn jordanPhiT2 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ := by
  have hp₀_pos : 0 < p₀ := p1T2_pos.trans hp₀.1
  rw [isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty]
  refine ⟨hp₀_pos, fun p _ ↦ bddAbove_abs_jordanPhiT2 p, le_antisymm
    (csInf_le bddBelow_supAbsError_T2 ⟨p₀, hp₀_pos, rfl⟩)
    (le_csInf ⟨supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀, p₀, hp₀_pos, rfl⟩ ?_)⟩
  rintro _ ⟨p, hp, rfl⟩
  by_cases heq : p = p₀
  · rw [heq]
  · exact (minimax_strict_of_gapT2_zero hp₀ hgap hp heq).le

private lemma supAbsError_le_of_isMinimax_T2 {p p' : ℝ} (hp : 0 < p)
    (hmin : IsMinimaxApproximantOn jordanPhiT2 (Ioi 0) (Ioo 0 (Real.pi / 2)) p') :
    supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p' ≤
      supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p := by
  rw [← ((isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty).mp hmin).2.2]
  exact csInf_le bddBelow_supAbsError_T2 ⟨p, hp, rfl⟩

private lemma equioscillation_witness_T2 : ∃ p₀ ∈ Ioo pLoT2 pHiT2, gapT2 p₀ = 0 :=
  intermediate_value_Ioo' (by rw [pLoT2, pHiT2]; norm_num)
    (continuousOn_gapT2.mono fun p hp ↦
      ⟨pLoT2_mem_Ioo.1.trans_le hp.1, hp.2.trans_lt pHiT2_mem_Ioo.2⟩)
    ⟨gapT2_pHiT2_neg, gapT2_pLoT2_pos⟩

private lemma equioscillation_of_gapT2_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T2 p2T2)
    (hgap : gapT2 p₀ = 0) :
    ∃ m ∈ Ioo 0 (Real.pi / 2),
      IsMinOn (jordanPhiT2 p₀) (Ioo 0 (Real.pi / 2)) m ∧
      |jordanPhiT2 p₀ 0| = |jordanPhiT2 p₀ m| := by
  have hp₀_oc : p₀ ∈ Ioc p1T2 p2T2 := ⟨hp₀.1, hp₀.2.le⟩
  have hm_spec := minPointT2_spec hp₀_oc
  have h0_pos : 0 < jordanPhiT2 p₀ 0 := posEndT2_pos hp₀.2
  refine ⟨minPointT2 p₀, hm_spec.1, minPointT2_isMinOn hp₀_oc, ?_⟩
  rw [abs_of_pos h0_pos, abs_of_neg hm_spec.2.2.2.2.1]
  rw [gapT2, posEndT2, minValT2] at hgap
  linarith

private lemma gapT2_eq_zero_of_equioscillation {p : ℝ} (hp : p ∈ Ioo p1T2 p2T2)
    (heq : ∃ m ∈ Ioo 0 (Real.pi / 2),
      IsMinOn (jordanPhiT2 p) (Ioo 0 (Real.pi / 2)) m ∧ |jordanPhiT2 p 0| = |jordanPhiT2 p m|) :
    gapT2 p = 0 := by
  obtain ⟨m, hm_oo, hmin, habs⟩ := heq
  have hp_oc : p ∈ Ioc p1T2 p2T2 := ⟨hp.1, hp.2.le⟩
  have hm_spec := minPointT2_spec hp_oc
  have hm_eq : m = minPointT2 p :=
    (existsUnique_isMinOn_jordanPhiT2 hp_oc).unique ⟨hm_oo, hmin⟩
      ⟨hm_spec.1, minPointT2_isMinOn hp_oc⟩
  subst hm_eq
  have h0_pos : 0 < jordanPhiT2 p 0 := posEndT2_pos hp.2
  rw [abs_of_pos h0_pos, abs_of_neg hm_spec.2.2.2.2.1] at habs
  rw [gapT2, posEndT2, minValT2]
  linarith

/-- Existence and uniqueness of the equioscillation parameter `p₀ ∈ (p1T2, p2T2)` solving
`|jordanPhiT2 p₀ 0| = |jordanPhiT2 p₀ m|` at the unique interior minimum `m`. -/
theorem existsUnique_equioscillation_jordanPhiT2 :
    ∃! p₀ ∈ Ioo p1T2 p2T2,
      ∃ m ∈ Ioo 0 (Real.pi / 2),
        IsMinOn (jordanPhiT2 p₀) (Ioo 0 (Real.pi / 2)) m ∧
        |jordanPhiT2 p₀ 0| = |jordanPhiT2 p₀ m| := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T2
  have hp₀_oo : p₀ ∈ Ioo p1T2 p2T2 :=
    ⟨pLoT2_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT2_mem_Ioo.2⟩
  refine ⟨p₀, ⟨hp₀_oo, equioscillation_of_gapT2_zero hp₀_oo hgap₀⟩, ?_⟩
  rintro p' ⟨hp'_oo, heq'⟩
  have hgap' := gapT2_eq_zero_of_equioscillation hp'_oo heq'
  rcases lt_trichotomy p' p₀ with hlt | rfl | hgt
  · linarith [strictAntiOn_gapT2 hp'_oo hp₀_oo hlt]
  · rfl
  · linarith [strictAntiOn_gapT2 hp₀_oo hp'_oo hgt]

/-- Existence and uniqueness of the minimax approximant of `jordanPhiT2` over `p ∈ (0, ∞)` on
`(0, π / 2)`. -/
theorem existsUnique_minimax_jordanPhiT2 :
    ∃! p₀ ∈ Ioi 0, IsMinimaxApproximantOn jordanPhiT2 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T2
  have hp₀_oo : p₀ ∈ Ioo p1T2 p2T2 :=
    ⟨pLoT2_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT2_mem_Ioo.2⟩
  have hp₀_pos : 0 < p₀ := p1T2_pos.trans hp₀_oo.1
  refine ⟨p₀, ⟨hp₀_pos, isMinimaxApproximantOn_of_gapT2_zero hp₀_oo hgap₀⟩, ?_⟩
  rintro p' ⟨hp'_pos, hmin'⟩
  by_contra hne
  linarith [minimax_strict_of_gapT2_zero hp₀_oo hgap₀ hp'_pos hne,
    supAbsError_le_of_isMinimax_T2 hp₀_pos hmin']

/-- Existence, uniqueness, equioscillation, strict minimax optimality over `(0, ∞)`, and
certified decimal enclosures `0.036014 < p₀ < 0.036015` and `0.0079283 < d₀ < 0.0079284` for
the quadratic Jordan-type family `jordanPhiT2`. -/
theorem statementT2_part_v :
    ∃! p₀ ∈ Ioo p1T2 p2T2,
      (∃ m ∈ Ioo 0 (Real.pi / 2),
        IsMinOn (jordanPhiT2 p₀) (Ioo 0 (Real.pi / 2)) m ∧
        |jordanPhiT2 p₀ 0| = |jordanPhiT2 p₀ m|) ∧
      IsMinimaxApproximantOn jordanPhiT2 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ ∧
      (∀ p ∈ Ioi 0, p ≠ p₀ →
        supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ <
          supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p) ∧
      (0.036014 : ℝ) < p₀ ∧ p₀ < 0.036015 ∧
      (0.0079283 : ℝ) < supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ ∧
      supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ < 0.0079284 := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T2
  have hp₀_oo : p₀ ∈ Ioo p1T2 p2T2 :=
    ⟨pLoT2_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT2_mem_Ioo.2⟩
  have hsup0 := supAbsError_eq_of_gapT2_zero hp₀_oo hgap₀
  have hd_lo : (0.0079283 : ℝ) < supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ := by
    rw [hsup0]
    exact posEndT2_pHiT2_gt.trans (strictAntiOn_posEndT2 trivial trivial hp₀_lohi.2)
  have hd_hi : supAbsError jordanPhiT2 (Ioo 0 (Real.pi / 2)) p₀ < (0.0079284 : ℝ) := by
    rw [hsup0]
    exact (strictAntiOn_posEndT2 trivial trivial hp₀_lohi.1).trans posEndT2_pLoT2_lt
  refine ⟨p₀, ⟨hp₀_oo, equioscillation_of_gapT2_zero hp₀_oo hgap₀,
    isMinimaxApproximantOn_of_gapT2_zero hp₀_oo hgap₀,
    fun p hp hne ↦ minimax_strict_of_gapT2_zero hp₀_oo hgap₀ hp hne,
    (by rw [pLoT2]; norm_num : (0.036014 : ℝ) < pLoT2).trans hp₀_lohi.1,
    hp₀_lohi.2.trans (by rw [pHiT2]; norm_num : pHiT2 < (0.036015 : ℝ)),
    hd_lo, hd_hi⟩, ?_⟩
  rintro p' ⟨hp'_oo, heq', _⟩
  exact existsUnique_equioscillation_jordanPhiT2.unique ⟨hp'_oo, heq'⟩
    ⟨hp₀_oo, equioscillation_of_gapT2_zero hp₀_oo hgap₀⟩

end Papers.arxiv_2403_19693
