module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milos Micovic, Branko Malesevic,
   "Jordan-Type Inequalities and Stratification", arXiv:2403.19693 (v1),
   https://arxiv.org/abs/2403.19693v1, DOI: https://doi.org/10.3390/axioms13040262. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19693.Defs

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2403_19693.StatementA
import Papers.arxiv_2403_19693.StatementB

/-!
# Quartic Jordan-Type Family and Minimax Approximant

This module formalizes the sharp Jordan-type inequalities, unique zero crossing, interior minimum
characterization, equioscillation equation, minimax optimality, and certified decimal enclosures
for the quartic Jordan-type family
`φ_{p, 4}(x) = sinc x - 2 / π - p * (π ^ 4 - 16 * x ^ 4)` on `(0, π / 2)` from Miloš Mićović and
Branko Malešević, *"Jordan-Type Inequalities and Stratification"* (`arXiv:2403.19693v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.p1T4`, `Papers.arxiv_2403_19693.p2T4`,
  `Papers.arxiv_2403_19693.jordanPhiT4`: sharp parameter thresholds
  `p₁ = 1 / (2 * π ^ 5)` and `p₂ = (π - 2) / π ^ 5` and the quartic difference family `φ_{p, 4}`.
* `Papers.arxiv_2403_19693.jordanPhiT4_decreasinglyStratified`,
  `Papers.arxiv_2403_19693.hasDerivAt_jordanPhiT4_x`,
  `Papers.arxiv_2403_19693.strictAntiOn_jordanPhiT4_p1`: decreasing stratification in `p`,
  spatial derivative formula, and strict decrease on `[0, π / 2]` at `p = p₁`.
* `Papers.arxiv_2403_19693.statementT4_part_i`,
  `Papers.arxiv_2403_19693.statementT4_p1_best`: lower bounds for `p ∈ (0, p₁]` and optimality
  of `p₁`.
* `Papers.arxiv_2403_19693.statementT4_part_ii`: unique interior zero and sign separation for
  `p ∈ (p₁, p₂)`.
* `Papers.arxiv_2403_19693.statementT4_part_iii`,
  `Papers.arxiv_2403_19693.statementT4_p2_best`: upper bounds for `p ∈ [p₂, ∞)` and optimality
  of `p₂`.
* `Papers.arxiv_2403_19693.statementT4_part_iv`,
  `Papers.arxiv_2403_19693.minPointT4`: unique interior global and local minimum on
  `(0, π / 2)` for `p ∈ (p₁, p₂]`.
* `Papers.arxiv_2403_19693.statementT4_part_v`,
  `Papers.arxiv_2403_19693.existsUnique_equioscillation_jordanPhiT4`,
  `Papers.arxiv_2403_19693.existsUnique_minimax_jordanPhiT4`: equioscillation parameter `p₀`,
  unique minimax approximant over `(0, ∞)`, and certified decimal bounds for `p₀` and `d₀`.

## Source correspondence

* `arXiv.TeX`:
  - Statement 7 (`\label{statement_T4}`, parts (i)–(v), lines 1700–1833).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2403_19693

/-! ### Parameter Thresholds and Quartic Family `jordanPhiT4` -/

/-- Lower critical parameter `p₁ = 1 / (2 * π ^ 5)` for the quartic Jordan-type family. -/
noncomputable def p1T4 : ℝ := 1 / (2 * Real.pi ^ 5)

/-- Definitional unfolding of `p1T4`. -/
theorem p1T4_def : p1T4 = 1 / (2 * Real.pi ^ 5) := by rw [p1T4]

/-- Identification `p1T4 = coeffB 4`. -/
theorem p1T4_eq_coeffB : p1T4 = coeffB 4 := by
  rw [p1T4_def, coeffB_apply, show (4 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- Strict lower decimal bound `0.0016338 < p1T4`. -/
theorem p1T4_gt : (0.0016338 : ℝ) < p1T4 := by
  have hpi5 : Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num)
  rw [p1T4_def, lt_div_iff₀ (by positivity)]
  linarith

/-- Strict upper decimal bound `p1T4 < 0.0016339`. -/
theorem p1T4_lt : p1T4 < (0.0016339 : ℝ) := by
  have hpi5 : (3.141592 : ℝ) ^ 5 < Real.pi ^ 5 :=
    pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num)
  rw [p1T4_def, div_lt_iff₀ (by positivity)]
  linarith

/-- Certified decimal enclosure `0.0016338 < p1T4 < 0.0016339`. -/
theorem p1T4_bounds : (0.0016338 : ℝ) < p1T4 ∧ p1T4 < (0.0016339 : ℝ) :=
  ⟨p1T4_gt, p1T4_lt⟩

/-- Strict positivity `0 < p1T4`. -/
theorem p1T4_pos : 0 < p1T4 := lt_trans (by norm_num) p1T4_gt

/-- Upper critical parameter `p₂ = (π - 2) / π ^ 5` for the quartic Jordan-type family. -/
noncomputable def p2T4 : ℝ := (Real.pi - 2) / Real.pi ^ 5

/-- Definitional unfolding of `p2T4`. -/
theorem p2T4_def : p2T4 = (Real.pi - 2) / Real.pi ^ 5 := by rw [p2T4]

/-- Identification `p2T4 = coeffA 4`. -/
theorem p2T4_eq_coeffA : p2T4 = coeffA 4 := by
  rw [p2T4_def, coeffA_apply, show (4 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Strict lower decimal bound `0.0037304 < p2T4`. -/
theorem p2T4_gt : (0.0037304 : ℝ) < p2T4 := by
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi5 : Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num)
  rw [p2T4_def, lt_div_iff₀ (by positivity)]
  linarith

/-- Strict upper decimal bound `p2T4 < 0.0037305`. -/
theorem p2T4_lt : p2T4 < (0.0037305 : ℝ) := by
  have hpi2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi5 : (3.141592 : ℝ) ^ 5 < Real.pi ^ 5 :=
    pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num)
  rw [p2T4_def, div_lt_iff₀ (by positivity)]
  linarith

/-- Certified decimal enclosure `0.0037304 < p2T4 < 0.0037305`. -/
theorem p2T4_bounds : (0.0037304 : ℝ) < p2T4 ∧ p2T4 < (0.0037305 : ℝ) :=
  ⟨p2T4_gt, p2T4_lt⟩

/-- Strict ordering `p1T4 < p2T4`. -/
theorem p1T4_lt_p2T4 : p1T4 < p2T4 :=
  p1T4_lt.trans ((by norm_num : (0.0016339 : ℝ) < 0.0037304).trans p2T4_gt)

/-- Strict positivity `0 < p2T4`. -/
theorem p2T4_pos : 0 < p2T4 := p1T4_pos.trans p1T4_lt_p2T4

/-- Quartic Jordan-type difference family
`φ_{p, 4}(x) = sinc x - 2 / π - p * (π ^ 4 - 16 * x ^ 4)`. -/
noncomputable def jordanPhiT4 (p x : ℝ) : ℝ := jordanPhi p 4 x

/-- Definitional unfolding of `jordanPhiT4`. -/
theorem jordanPhiT4_def (p : ℝ) : jordanPhiT4 p = jordanPhi p 4 := by
  ext x
  rw [jordanPhiT4]

/-- Evaluation formula for `jordanPhiT4`. -/
@[simp]
theorem jordanPhiT4_apply (p x : ℝ) :
    jordanPhiT4 p x = Real.sinc x - 2 / Real.pi - p * (Real.pi ^ 4 - 16 * x ^ 4) := by
  rw [jordanPhiT4, jordanPhi_apply, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- Value of `jordanPhiT4 p` at `x = 0`. -/
theorem jordanPhiT4_zero (p : ℝ) :
    jordanPhiT4 p 0 = 1 - 2 / Real.pi - p * Real.pi ^ 4 := by
  simp

/-- Value of `jordanPhiT4 p` at `x = π / 2`. -/
theorem jordanPhiT4_pi_div_two (p : ℝ) : jordanPhiT4 p (Real.pi / 2) = 0 := by
  rw [jordanPhiT4_def, jordanPhi_pi_div_two]

/-- Endpoint value `jordanPhiT4 p2T4 0 = 0`. -/
theorem jordanPhiT4_p2_zero : jordanPhiT4 p2T4 0 = 0 := by
  rw [jordanPhiT4_zero, p2T4_def]
  field_simp [Real.pi_pos.ne']
  ring

/-- Positivity of `jordanPhiT4 p 0` for `p < p2T4`. -/
theorem jordanPhiT4_zero_pos {p : ℝ} (hp : p < p2T4) : 0 < jordanPhiT4 p 0 := by
  have heq : jordanPhiT4 p 0 = Real.pi ^ 4 * (p2T4 - p) := by
    rw [jordanPhiT4_zero, p2T4_def]
    field_simp [Real.pi_pos.ne']
  rw [heq]
  exact mul_pos (pow_pos Real.pi_pos 4) (sub_pos.mpr hp)

/-- Continuity of `jordanPhiT4 p` on `ℝ`. -/
theorem continuous_jordanPhiT4 (p : ℝ) : Continuous (jordanPhiT4 p) := by
  have hfun : jordanPhiT4 p =
      fun x : ℝ ↦ Real.sinc x - 2 / Real.pi - p * (Real.pi ^ 4 - 16 * x ^ 4) := by
    ext x; exact jordanPhiT4_apply p x
  rw [hfun]
  exact (Real.continuous_sinc.sub continuous_const).sub
    (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_pow 4))))

/-- Right-hand limit of `jordanPhiT4 p` at `0` equals `jordanPhiT4 p 0`. -/
theorem tendsto_jordanPhiT4_zero_right (p : ℝ) :
    Tendsto (jordanPhiT4 p) (𝓝[>] 0) (𝓝 (jordanPhiT4 p 0)) :=
  (continuous_jordanPhiT4 p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Decreasing stratification of `jordanPhiT4` with respect to `p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem jordanPhiT4_decreasinglyStratified :
    DecreasinglyStratifiedOn jordanPhiT4 (Ioi 0) (Ioo 0 (Real.pi / 2)) := by
  have heq : jordanPhiT4 = fun p x ↦ jordanPhi p 4 x := rfl
  rw [heq]
  exact jordanPhi_decreasinglyStratified_param (q := 4) (by norm_num)

/-- Spatial derivative of `jordanPhiT4 p` on `(0, ∞)`. -/
theorem hasDerivAt_jordanPhiT4_x {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (jordanPhiT4 p) (sincNumer₁ x / x ^ 2 + 64 * p * x ^ 3) x := by
  rw [jordanPhiT4_def]
  refine (hasDerivAt_jordanPhi_x (p := p) (q := 4) hx).congr_deriv ?_
  rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- Spatial derivative formula for `jordanPhiT4 p` on `(0, ∞)`. -/
theorem deriv_jordanPhiT4_x {p x : ℝ} (hx : 0 < x) :
    deriv (jordanPhiT4 p) x = sincNumer₁ x / x ^ 2 + 64 * p * x ^ 3 :=
  (hasDerivAt_jordanPhiT4_x hx).deriv

/-! ### Higher-Derivative Convexity Profile and Monotonicity at `p₁` and `p > p₁` -/

private lemma sincNumer₁_eq_T4 (x : ℝ) : sincNumer₁ x = x * Real.cos x - Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h1 : deriv Real.sinc x = sincNumer₁ x / x ^ 2 := deriv_sinc_of_ne_zero hx
    have h2 : deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2 :=
      (Real.hasDerivAt_sinc_of_ne_zero hx).deriv
    exact (div_left_inj₀ (pow_ne_zero 2 hx)).mp (h1.symm.trans h2)

private lemma sincNumer₂_eq_T4 (x : ℝ) :
    sincNumer₂ x = -2 * x * Real.cos x - (x ^ 2 - 2) * Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have heq : deriv Real.sinc =ᶠ[𝓝 x] fun t ↦ (t * Real.cos t - Real.sin t) / t ^ 2 := by
      filter_upwards [eventually_ne_nhds hx] with t ht
      rw [deriv_sinc_of_ne_zero ht, sincNumer₁_eq_T4]
    have hd : HasDerivAt (fun t ↦ t * Real.cos t - Real.sin t) (-x * Real.sin x) x := by
      convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).sub (Real.hasDerivAt_sin x) using 1
      ring
    have hu := (hasDerivAt_deriv_sinc_of_ne_zero hx).unique
      ((hasDerivAt_div_pow 2 hx hd).congr_of_eventuallyEq heq)
    linear_combination (pow_ne_zero 3 hx |> fun h ↦
      mul_right_cancel₀ h ((div_eq_div_iff h h).mp hu))

private noncomputable def phiT4D1 (p x : ℝ) : ℝ :=
  deriv Real.sinc x + 64 * p * x ^ 3

private noncomputable def phiT4D2 (p x : ℝ) : ℝ :=
  iteratedDeriv 2 Real.sinc x + 192 * p * x ^ 2

private noncomputable def phiT4D3 (p x : ℝ) : ℝ :=
  iteratedDeriv 3 Real.sinc x + 384 * p * x

private lemma hasDerivAt_jordanPhiT4_phiT4D1 {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (jordanPhiT4 p) (phiT4D1 p x) x := by
  refine (hasDerivAt_jordanPhiT4_x hx).congr_deriv ?_
  rw [phiT4D1, deriv_sinc_of_ne_zero hx.ne']

private lemma hasDerivAt_phiT4D1 {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiT4D1 p) (phiT4D2 p x) x := by
  refine ((hasDerivAt_deriv_sinc_of_ne_zero hx.ne').add
    ((hasDerivAt_pow 3 x).const_mul (64 * p))).congr_deriv ?_
  rw [phiT4D2, iteratedDeriv_two_sinc_of_ne_zero hx.ne']
  ring

private lemma hasDerivAt_phiT4D2 {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiT4D2 p) (phiT4D3 p x) x := by
  refine ((hasDerivAt_iteratedDeriv_two_sinc_of_ne_zero hx.ne').add
    ((hasDerivAt_pow 2 x).const_mul (192 * p))).congr_deriv ?_
  rw [phiT4D3, iteratedDeriv_three_sinc_of_ne_zero hx.ne']
  ring

private lemma phiT4D3_pos {p x : ℝ} (hp : 0 ≤ p) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < phiT4D3 p x := by
  rw [phiT4D3, iteratedDeriv_three_sinc_of_ne_zero hx.1.ne']
  have hpos : 0 < sincNumer₃ x / x ^ 4 :=
    div_pos (sincNumer₃_pos_of_mem_Ioo hx) (pow_pos hx.1 4)
  exact add_pos_of_pos_of_nonneg hpos (by positivity [hx.1.le])

private lemma strictMonoOn_phiT4D2 {p : ℝ} (hp : 0 ≤ p) :
    StrictMonoOn (phiT4D2 p) (Ioc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.pi / 2))
    (fun x hx ↦ (hasDerivAt_phiT4D2 hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_phiT4D2 hx.1).deriv]
  exact phiT4D3_pos hp hx

private lemma tendsto_phiT4D1_zero (p : ℝ) :
    Tendsto (phiT4D1 p) (𝓝[>] 0) (𝓝 0) := by
  have ht1 : Tendsto (fun x : ℝ ↦ 64 * p * x ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((continuous_const (y := 64 * p)).mul (continuous_pow 3)).tendsto (0 : ℝ)
    norm_num at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun x : ℝ ↦ deriv Real.sinc x) (𝓝[>] 0) (𝓝 0) := by
    have hlow : Tendsto (fun x : ℝ ↦ -x / 3) (𝓝[>] 0) (𝓝 0) := by
      have ht := (continuous_neg.div_const (3 : ℝ)).tendsto (0 : ℝ)
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [deriv_sinc_of_ne_zero hx.1.ne', le_div_iff₀ (sq_pos_of_pos hx.1)]
      nlinarith [(sincNumer₁_bounds hx.1.le hx.2.le).1]
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [deriv_sinc_of_ne_zero hx.1.ne']
      exact div_nonpos_of_nonpos_of_nonneg (sincNumer₁_bounds hx.1.le hx.2.le).2 (sq_nonneg x)
  have hfun : phiT4D1 p = fun x ↦ deriv Real.sinc x + 64 * p * x ^ 3 := rfl
  rw [hfun]
  simpa using ht2.add ht1

private lemma exists_phiT4D2_neg (p : ℝ) :
    ∃ a ∈ Ioo 0 (Real.pi / 2), phiT4D2 p a < 0 := by
  have ht1 : Tendsto (fun x : ℝ ↦ 192 * p * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((continuous_const (y := 192 * p)).mul (continuous_pow 2)).tendsto (0 : ℝ)
    norm_num at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun x : ℝ ↦ iteratedDeriv 2 Real.sinc x) (𝓝[>] 0) (𝓝 (-1 / 3)) := by
    have hlo : Tendsto (fun _ : ℝ ↦ (-1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (-1 / 3)) := tendsto_const_nhds
    have hhi : Tendsto (fun x : ℝ ↦ -1 / 3 + x ^ 2 / 10) (𝓝[>] 0) (𝓝 (-1 / 3)) := by
      have ht : Tendsto (fun x : ℝ ↦ x ^ 2 / 10) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((continuous_pow 2).div_const (10 : ℝ)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [iteratedDeriv_two_sinc_of_ne_zero hx.1.ne', le_div_iff₀ (pow_pos hx.1 3)]
      linarith [(sincNumer₂_bounds hx.1.le hx.2.le).1]
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [iteratedDeriv_two_sinc_of_ne_zero hx.1.ne', div_le_iff₀ (pow_pos hx.1 3)]
      linarith [(sincNumer₂_bounds hx.1.le hx.2.le).2]
  have htot : Tendsto (phiT4D2 p) (𝓝[>] 0) (𝓝 (-1 / 3)) := by
    have hfun : phiT4D2 p = fun x ↦ iteratedDeriv 2 Real.sinc x + 192 * p * x ^ 2 := rfl
    rw [hfun]
    simpa using ht2.add ht1
  obtain ⟨a, ha_oo, ha_neg⟩ := Filter.Eventually.exists
    (Filter.inter_mem (Ioo_mem_nhdsGT Real.pi_div_two_pos)
      (htot (Iio_mem_nhds (by norm_num : (-1 / 3 : ℝ) < 0))))
  exact ⟨a, ha_oo, ha_neg⟩

private lemma phiT4D2_pi_div_two_pos {p : ℝ} (hp : p1T4 ≤ p) :
    0 < phiT4D2 p (Real.pi / 2) := by
  have hs2 : sincNumer₂ (Real.pi / 2) = -(Real.pi ^ 2 / 4 - 2) := by
    rw [sincNumer₂_eq_T4, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have h192 : 24 / Real.pi ^ 3 ≤ 192 * p * (Real.pi / 2) ^ 2 := by
    have h1 : 192 * p1T4 * (Real.pi / 2) ^ 2 = 24 / Real.pi ^ 3 := by
      rw [p1T4_def]; field_simp [Real.pi_pos.ne']; ring
    have h2 : 192 * p1T4 ≤ 192 * p :=
      mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 192)
    linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.pi / 2))]
  have h24 : 24 / Real.pi ^ 3 = 3 / (Real.pi / 2) ^ 3 := by
    field_simp [Real.pi_pos.ne']; ring
  have hpi_lt : Real.pi ^ 2 / 4 < 4 := by
    have h4 := Real.pi_lt_four; nlinarith [Real.pi_pos]
  rw [phiT4D2, iteratedDeriv_two_sinc_of_ne_zero Real.pi_div_two_pos.ne', hs2]
  have hpos : 0 < (-(Real.pi ^ 2 / 4 - 2) + 3) / (Real.pi / 2) ^ 3 :=
    div_pos (by linarith) (pow_pos Real.pi_div_two_pos 3)
  rw [add_div] at hpos
  linarith

private lemma phiT4D1_pi_div_two_eq (p : ℝ) :
    phiT4D1 p (Real.pi / 2) = 8 * Real.pi ^ 3 * (p - p1T4) := by
  rw [phiT4D1, deriv_sinc_of_ne_zero Real.pi_div_two_pos.ne', sincNumer₁_eq_T4,
    Real.cos_pi_div_two, Real.sin_pi_div_two, p1T4_def]
  field_simp [Real.pi_pos.ne']
  ring

private lemma exists_zero_of_strictMonoOn_T4 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ c ∈ Ioo a b, f c = 0 ∧ (∀ x ∈ Ico a c, f x < 0) ∧ (∀ x ∈ Ioc c b, 0 < f x) := by
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
  have hca : a < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hcb : c < b := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  exact ⟨c, ⟨hca, hcb⟩, hfc, fun x hx ↦ hfc ▸ hmono ⟨hx.1, hx.2.le.trans hcb.le⟩ hc hx.2,
    fun x hx ↦ hfc ▸ hmono hc ⟨hca.le.trans hx.1.le, hx.2⟩ hx.1⟩

private lemma phiT4D1_profile {p : ℝ} (hp : p1T4 ≤ p) :
    ∃ z₂ ∈ Ioo 0 (Real.pi / 2),
      StrictAntiOn (phiT4D1 p) (Ioc 0 z₂) ∧
      StrictMonoOn (phiT4D1 p) (Icc z₂ (Real.pi / 2)) ∧
      ∀ x ∈ Ioc 0 z₂, phiT4D1 p x < 0 := by
  have hp0 : 0 ≤ p := (p1T4_pos.trans_le hp).le
  have h2_mono := strictMonoOn_phiT4D2 hp0
  obtain ⟨a₂, ha₂, ha₂_neg⟩ := exists_phiT4D2_neg p
  obtain ⟨z₂, hz₂, _, hz₂_neg, hz₂_pos⟩ := exists_zero_of_strictMonoOn_T4 ha₂.2
    (fun x hx ↦ (hasDerivAt_phiT4D2 (ha₂.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (h2_mono.mono fun x hx ↦ ⟨ha₂.1.trans_le hx.1, hx.2⟩) ha₂_neg (phiT4D2_pi_div_two_pos hp)
  have hz₂_mem : z₂ ∈ Ioo 0 (Real.pi / 2) := ⟨ha₂.1.trans hz₂.1, hz₂.2⟩
  have h1_anti : StrictAntiOn (phiT4D1 p) (Ioc 0 z₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 z₂)
      (fun x hx ↦ (hasDerivAt_phiT4D1 hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hasDerivAt_phiT4D1 hx.1).deriv]
    rcases lt_or_ge x a₂ with hxa | hax
    · linarith [h2_mono ⟨hx.1, hx.2.le.trans hz₂_mem.2.le⟩ ⟨ha₂.1, ha₂.2.le⟩ hxa]
    · exact hz₂_neg x ⟨hax, hx.2⟩
  have h1_mono : StrictMonoOn (phiT4D1 p) (Icc z₂ (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc z₂ (Real.pi / 2))
      (fun x hx ↦ (hasDerivAt_phiT4D1 (hz₂_mem.1.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_phiT4D1 (hz₂_mem.1.trans hx.1)).deriv]
    exact hz₂_pos x ⟨hx.1, hx.2.le⟩
  have h1_neg : ∀ x ∈ Ioc 0 z₂, phiT4D1 p x < 0 := fun x hx ↦ by
    have hy : x / 2 ∈ Ioc 0 z₂ := ⟨half_pos hx.1, by linarith [hx.1, hx.2]⟩
    have h0 : phiT4D1 p (x / 2) ≤ 0 := by
      refine ge_of_tendsto (tendsto_phiT4D1_zero p) ?_
      filter_upwards [Ioo_mem_nhdsGT hy.1] with t ht
      exact (h1_anti ⟨ht.1, ht.2.le.trans hy.2⟩ hy ht.2).le
    exact (h1_anti hy hx (half_lt_self hx.1)).trans_le h0
  exact ⟨z₂, hz₂_mem, h1_anti, h1_mono, h1_neg⟩

/-- At the lower critical parameter `p = p1T4`, `jordanPhiT4 p1T4` is strictly decreasing on
`[0, π / 2]`. -/
theorem strictAntiOn_jordanPhiT4_p1 :
    StrictAntiOn (jordanPhiT4 p1T4) (Icc 0 (Real.pi / 2)) := by
  obtain ⟨z₂, hz₂, _, h1_mono, h1_neg⟩ := phiT4D1_profile le_rfl
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    (continuous_jordanPhiT4 p1T4).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_jordanPhiT4_phiT4D1 hx.1).deriv]
  rcases le_or_gt x z₂ with hle | hgt
  · exact h1_neg x ⟨hx.1, hle⟩
  · have hpi0 : phiT4D1 p1T4 (Real.pi / 2) = 0 := by
      rw [phiT4D1_pi_div_two_eq, sub_self, mul_zero]
    rw [← hpi0]
    exact h1_mono ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hz₂.2.le) hx.2

/-! ### Part (i) and Part (iii): Sharp Lower and Upper Bounds -/

/-- Lower Jordan-type bounds for the quartic family when `p ∈ (0, p1T4]` and `x ∈ (0, π / 2)`. -/
theorem statementT4_part_i {p x : ℝ} (hp : p ∈ Ioc 0 p1T4) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    2 / Real.pi + p * (Real.pi ^ 4 - 16 * x ^ 4) ≤
        2 / Real.pi + p1T4 * (Real.pi ^ 4 - 16 * x ^ 4) ∧
      2 / Real.pi + p1T4 * (Real.pi ^ 4 - 16 * x ^ 4) < Real.sin x / x := by
  have h4_ge : (4 : ℝ) ∈ Ici q2B := le_trans q2B_lt_two.le (by norm_num)
  have hB := statementB_part_iii h4_ge hx
  have hB_pos : 0 < jordanPhiT4 p1T4 x := by
    rw [jordanPhiT4_def, p1T4_eq_coeffB, ← jordanPhiB_def, jordanPhiB_apply]
    linarith [hB.1, hB.2]
  have hstrat : jordanPhiT4 p1T4 x ≤ jordanPhiT4 p x := by
    rcases hp.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ((decreasinglyStratifiedOn_def jordanPhiT4 (Ioi 0) (Ioo 0 (Real.pi / 2))).mp
        jordanPhiT4_decreasinglyStratified x hx hp.1 p1T4_pos hlt).le
  rw [jordanPhiT4_apply, Real.sinc_of_ne_zero hx.1.ne'] at hB_pos hstrat
  rw [jordanPhiT4_apply, Real.sinc_of_ne_zero hx.1.ne'] at hstrat
  exact ⟨by linarith, by linarith⟩

/-- Upper Jordan-type bounds for the quartic family when `p ∈ [p2T4, ∞)` and `x ∈ (0, π / 2)`. -/
theorem statementT4_part_iii {p x : ℝ} (hp : p ∈ Ici p2T4) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.sin x / x < 2 / Real.pi + p2T4 * (Real.pi ^ 4 - 16 * x ^ 4) ∧
      2 / Real.pi + p2T4 * (Real.pi ^ 4 - 16 * x ^ 4) ≤
        2 / Real.pi + p * (Real.pi ^ 4 - 16 * x ^ 4) := by
  have h4_ge : (4 : ℝ) ∈ Ici q2A := by rw [q2A_def]; norm_num
  have hA := statementA_part_iii h4_ge hx
  have hA_neg : jordanPhiT4 p2T4 x < 0 := by
    rw [jordanPhiT4_def, p2T4_eq_coeffA, ← jordanPhiA_def]
    exact hA.1.trans_lt hA.2
  have hstrat : jordanPhiT4 p x ≤ jordanPhiT4 p2T4 x := by
    rcases eq_or_lt_of_le hp with rfl | hlt
    · exact le_rfl
    · exact ((decreasinglyStratifiedOn_def jordanPhiT4 (Ioi 0) (Ioo 0 (Real.pi / 2))).mp
        jordanPhiT4_decreasinglyStratified x hx p2T4_pos (p2T4_pos.trans hlt) hlt).le
  rw [jordanPhiT4_apply, Real.sinc_of_ne_zero hx.1.ne'] at hA_neg hstrat
  rw [jordanPhiT4_apply, Real.sinc_of_ne_zero hx.1.ne'] at hstrat
  exact ⟨by linarith, by linarith⟩

/-- Sharpness of `p2T4`: for every `p < p2T4`, there exists `x ∈ (0, π / 2)` where
`jordanPhiT4 p x > 0`. -/
theorem statementT4_p2_best {p : ℝ} (hp : p < p2T4) :
    ∃ x ∈ Ioo 0 (Real.pi / 2), 0 < jordanPhiT4 p x := by
  have hev : ∀ᶠ x in 𝓝[>] 0, 0 < jordanPhiT4 p x :=
    (tendsto_jordanPhiT4_zero_right p) (Ioi_mem_nhds (jordanPhiT4_zero_pos hp))
  obtain ⟨x, hx_pos, hx_oo⟩ := (hev.and (Ioo_mem_nhdsGT Real.pi_div_two_pos)).exists
  exact ⟨x, hx_oo, hx_pos⟩

/-! ### Part (iv) and Part (ii): Unique Interior Minimum and Unique Zero Crossing -/

/-- Existence, uniqueness, and sign separation for the critical point of `jordanPhiT4 p` on
`(0, π / 2)` when `p > p1T4`. -/
theorem existsUnique_deriv_jordanPhiT4_eq_zero {p : ℝ} (hp : p1T4 < p) :
    ∃! m ∈ Ioo 0 (Real.pi / 2),
      deriv (jordanPhiT4 p) m = 0 ∧
      (∀ x ∈ Ioo 0 m, deriv (jordanPhiT4 p) x < 0) ∧
      (∀ x ∈ Ioo m (Real.pi / 2), 0 < deriv (jordanPhiT4 p) x) := by
  obtain ⟨z₂, hz₂, _, h1_mono, h1_neg⟩ := phiT4D1_profile hp.le
  have hpi_pos : 0 < phiT4D1 p (Real.pi / 2) := by
    rw [phiT4D1_pi_div_two_eq]
    exact mul_pos (by positivity [Real.pi_pos]) (sub_pos.mpr hp)
  obtain ⟨m, hm, hm_eq, hm_neg, hm_pos⟩ := exists_zero_of_strictMonoOn_T4 hz₂.2
    (fun x hx ↦ (hasDerivAt_phiT4D1 (hz₂.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    h1_mono (h1_neg z₂ ⟨hz₂.1, le_rfl⟩) hpi_pos
  have hm_oo : m ∈ Ioo 0 (Real.pi / 2) := ⟨hz₂.1.trans hm.1, hm.2⟩
  have hd_neg : ∀ x ∈ Ioo 0 m, deriv (jordanPhiT4 p) x < 0 := fun x hx ↦ by
    rw [(hasDerivAt_jordanPhiT4_phiT4D1 hx.1).deriv]
    rcases le_or_gt x z₂ with hle | hgt
    · exact h1_neg x ⟨hx.1, hle⟩
    · exact hm_neg x ⟨hgt.le, hx.2⟩
  have hd_pos : ∀ x ∈ Ioo m (Real.pi / 2), 0 < deriv (jordanPhiT4 p) x := fun x hx ↦ by
    rw [(hasDerivAt_jordanPhiT4_phiT4D1 (hm_oo.1.trans hx.1)).deriv]
    exact hm_pos x ⟨hx.1, hx.2.le⟩
  have hd_zero : deriv (jordanPhiT4 p) m = 0 := by
    rw [(hasDerivAt_jordanPhiT4_phiT4D1 hm_oo.1).deriv, hm_eq]
  refine ⟨m, ⟨hm_oo, hd_zero, hd_neg, hd_pos⟩, fun m' ⟨hm'_oo, hm'_zero, _, _⟩ ↦ ?_⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · exact ((hd_neg m' ⟨hm'_oo.1, hlt⟩).ne hm'_zero).elim
  · rfl
  · exact ((hd_pos m' ⟨hgt, hm'_oo.2⟩).ne' hm'_zero).elim

/-- Unique interior critical point `m^{(p)} ∈ (0, π / 2)` of `jordanPhiT4 p` for `p > p1T4`. -/
noncomputable def minPointT4 (p : ℝ) : ℝ :=
  if hp : p1T4 < p then Classical.choose (existsUnique_deriv_jordanPhiT4_eq_zero hp).exists
  else Real.pi / 4

/-- Membership `minPointT4 p ∈ (0, π / 2)` for `p > p1T4`. -/
theorem minPointT4_mem_Ioo {p : ℝ} (hp : p1T4 < p) :
    minPointT4 p ∈ Ioo 0 (Real.pi / 2) := by
  rw [minPointT4]; split_ifs
  exact (Classical.choose_spec (existsUnique_deriv_jordanPhiT4_eq_zero hp).exists).1

private lemma minPointT4_spec {p : ℝ} (hp : p1T4 < p) :
    deriv (jordanPhiT4 p) (minPointT4 p) = 0 ∧
    (∀ x ∈ Ioo 0 (minPointT4 p), deriv (jordanPhiT4 p) x < 0) ∧
    (∀ x ∈ Ioo (minPointT4 p) (Real.pi / 2), 0 < deriv (jordanPhiT4 p) x) := by
  have h := (Classical.choose_spec (existsUnique_deriv_jordanPhiT4_eq_zero hp).exists).2
  have heq : minPointT4 p =
      Classical.choose (existsUnique_deriv_jordanPhiT4_eq_zero hp).exists := by
    rw [minPointT4]; split_ifs; rfl
  rwa [← heq] at h

/-- Critical-point characterization `deriv (jordanPhiT4 p) x = 0 ↔ x = minPointT4 p` on
`(0, π / 2)` for `p > p1T4`. -/
theorem deriv_jordanPhiT4_eq_zero_iff {p x : ℝ} (hp : p1T4 < p)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    deriv (jordanPhiT4 p) x = 0 ↔ x = minPointT4 p := by
  obtain ⟨h0, hneg, hpos⟩ := minPointT4_spec hp
  refine ⟨fun hd ↦ ?_, by rintro rfl; exact h0⟩
  rcases lt_trichotomy x (minPointT4 p) with hlt | rfl | hgt
  · exact ((hneg x ⟨hx.1, hlt⟩).ne hd).elim
  · rfl
  · exact ((hpos x ⟨hgt, hx.2⟩).ne' hd).elim

/-- Derivative negativity characterization `deriv (jordanPhiT4 p) x < 0 ↔ x < minPointT4 p` on
`(0, π / 2)` for `p > p1T4`. -/
theorem deriv_jordanPhiT4_neg_iff {p x : ℝ} (hp : p1T4 < p)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    deriv (jordanPhiT4 p) x < 0 ↔ x < minPointT4 p := by
  obtain ⟨h0, hneg, hpos⟩ := minPointT4_spec hp
  refine ⟨fun hd ↦ ?_, fun hlt ↦ hneg x ⟨hx.1, hlt⟩⟩
  rcases lt_trichotomy x (minPointT4 p) with hlt | rfl | hgt
  · exact hlt
  · linarith
  · linarith [hpos x ⟨hgt, hx.2⟩]

/-- Derivative positivity characterization `0 < deriv (jordanPhiT4 p) x ↔ minPointT4 p < x` on
`(0, π / 2)` for `p > p1T4`. -/
theorem deriv_jordanPhiT4_pos_iff {p x : ℝ} (hp : p1T4 < p)
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < deriv (jordanPhiT4 p) x ↔ minPointT4 p < x := by
  obtain ⟨h0, hneg, hpos⟩ := minPointT4_spec hp
  refine ⟨fun hd ↦ ?_, fun hgt ↦ hpos x ⟨hgt, hx.2⟩⟩
  rcases lt_trichotomy x (minPointT4 p) with hlt | rfl | hgt
  · linarith [hneg x ⟨hx.1, hlt⟩]
  · linarith
  · exact hgt

/-- `jordanPhiT4 p` is strictly decreasing on `[0, minPointT4 p]` for `p > p1T4`. -/
theorem strictAntiOn_jordanPhiT4_Icc_minPointT4 {p : ℝ} (hp : p1T4 < p) :
    StrictAntiOn (jordanPhiT4 p) (Icc 0 (minPointT4 p)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (minPointT4 p))
    (continuous_jordanPhiT4 p).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact (minPointT4_spec hp).2.1 x hx

/-- `jordanPhiT4 p` is strictly increasing on `[minPointT4 p, π / 2]` for `p > p1T4`. -/
theorem strictMonoOn_jordanPhiT4_minPointT4_Icc {p : ℝ} (hp : p1T4 < p) :
    StrictMonoOn (jordanPhiT4 p) (Icc (minPointT4 p) (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (minPointT4 p) (Real.pi / 2))
    (continuous_jordanPhiT4 p).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact (minPointT4_spec hp).2.2 x hx

/-- Strict global minimum inequality `jordanPhiT4 p (minPointT4 p) < jordanPhiT4 p x` on
`[0, π / 2]` for `x ≠ minPointT4 p` and `p > p1T4`. -/
theorem jordanPhiT4_minPointT4_lt {p x : ℝ} (hp : p1T4 < p)
    (hx : x ∈ Icc 0 (Real.pi / 2)) (hne : x ≠ minPointT4 p) :
    jordanPhiT4 p (minPointT4 p) < jordanPhiT4 p x := by
  have hm := minPointT4_mem_Ioo hp
  rcases lt_trichotomy x (minPointT4 p) with hlt | rfl | hgt
  · exact strictAntiOn_jordanPhiT4_Icc_minPointT4 hp ⟨hx.1, hlt.le⟩
      (right_mem_Icc.mpr hm.1.le) hlt
  · exact (hne rfl).elim
  · exact strictMonoOn_jordanPhiT4_minPointT4_Icc hp (left_mem_Icc.mpr hm.2.le)
      ⟨hgt.le, hx.2⟩ hgt

/-- Strict negativity `jordanPhiT4 p (minPointT4 p) < 0` for `p > p1T4`. -/
theorem jordanPhiT4_minPointT4_neg {p : ℝ} (hp : p1T4 < p) :
    jordanPhiT4 p (minPointT4 p) < 0 := by
  have hm := minPointT4_mem_Ioo hp
  have hlt := jordanPhiT4_minPointT4_lt hp (right_mem_Icc.mpr Real.pi_div_two_pos.le) hm.2.ne'
  rwa [jordanPhiT4_pi_div_two] at hlt

/-- `minPointT4 p` is a global minimum of `jordanPhiT4 p` on `(0, π / 2)` for `p > p1T4`. -/
theorem minPointT4_isMinOn {p : ℝ} (hp : p1T4 < p) :
    IsMinOn (jordanPhiT4 p) (Ioo 0 (Real.pi / 2)) (minPointT4 p) := fun x hx ↦ by
  by_cases hxm : x = minPointT4 p
  · subst hxm; exact le_rfl
  · exact (jordanPhiT4_minPointT4_lt hp ⟨hx.1.le, hx.2.le⟩ hxm).le

/-- Sharpness of `p1T4`: for every `p > p1T4`, there exists `x ∈ (0, π / 2)` where
`jordanPhiT4 p x < 0`. -/
theorem statementT4_p1_best {p : ℝ} (hp : p1T4 < p) :
    ∃ x ∈ Ioo 0 (Real.pi / 2), jordanPhiT4 p x < 0 :=
  ⟨minPointT4 p, minPointT4_mem_Ioo hp, jordanPhiT4_minPointT4_neg hp⟩

/-- Unique interior global and local minimum characterization of `jordanPhiT4 p` on `(0, π / 2)`
for `p ∈ (p1T4, p2T4]`. -/
theorem statementT4_part_iv {p : ℝ} (hp : p ∈ Ioc p1T4 p2T4) :
    ∃! m ∈ Ioo 0 (Real.pi / 2),
      IsMinOn (jordanPhiT4 p) (Ioo 0 (Real.pi / 2)) m ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2),
        IsMinOn (jordanPhiT4 p) (Ioo 0 (Real.pi / 2)) x ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMin (jordanPhiT4 p) x ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMax (jordanPhiT4 p) x) := by
  have hm := minPointT4_mem_Ioo hp.1
  have hinc := strictMonoOn_jordanPhiT4_minPointT4_Icc hp.1
  have hgmin_iff : ∀ x ∈ Ioo 0 (Real.pi / 2),
      IsMinOn (jordanPhiT4 p) (Ioo 0 (Real.pi / 2)) x ↔ x = minPointT4 p := fun x hx ↦ by
    refine ⟨fun hmin ↦ ?_, by rintro rfl; exact minPointT4_isMinOn hp.1⟩
    by_contra hne
    have hlt := jordanPhiT4_minPointT4_lt hp.1 ⟨hx.1.le, hx.2.le⟩ hne
    have hle : jordanPhiT4 p x ≤ jordanPhiT4 p (minPointT4 p) := hmin hm
    linarith
  have hlmin_iff : ∀ x ∈ Ioo 0 (Real.pi / 2),
      IsLocalMin (jordanPhiT4 p) x ↔ x = minPointT4 p := fun x hx ↦ by
    refine ⟨fun hlmin ↦ (deriv_jordanPhiT4_eq_zero_iff hp.1 hx).mp hlmin.deriv_eq_zero, ?_⟩
    rintro rfl
    exact (minPointT4_isMinOn hp.1).isLocalMin (isOpen_Ioo.mem_nhds hm)
  have hnmax : ∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMax (jordanPhiT4 p) x := fun x hx hlmax ↦ by
    have hxm := (deriv_jordanPhiT4_eq_zero_iff hp.1 hx).mp hlmax.deriv_eq_zero
    rw [hxm] at hlmax
    obtain ⟨y, hy_oo, hle⟩ := Filter.Eventually.exists
      (Filter.inter_mem (Ioo_mem_nhdsGT hm.2) (hlmax.filter_mono nhdsWithin_le_nhds))
    simp only [Set.mem_ofPred_eq] at hle
    linarith [hinc (left_mem_Icc.mpr hm.2.le) ⟨hy_oo.1.le, hy_oo.2.le⟩ hy_oo.1]
  refine ⟨minPointT4 p, ⟨hm, minPointT4_isMinOn hp.1, hgmin_iff, hlmin_iff, hnmax⟩, ?_⟩
  rintro m' ⟨hm', hmin', _⟩
  exact (hgmin_iff m' hm').mp hmin'

/-- Unique interior zero crossing and sign separation of `jordanPhiT4 p` on `(0, π / 2)` for
`p ∈ (p1T4, p2T4)`. -/
theorem statementT4_part_ii {p : ℝ} (hp : p ∈ Ioo p1T4 p2T4) :
    ∃! x₀ ∈ Ioo 0 (Real.pi / 2),
      jordanPhiT4 p x₀ = 0 ∧
      (∀ y ∈ Ioo 0 (Real.pi / 2), jordanPhiT4 p y = 0 → y = x₀) ∧
      (∀ x ∈ Ioo 0 x₀,
        2 / Real.pi + p * (Real.pi ^ 4 - 16 * x ^ 4) < Real.sin x / x) ∧
      (∀ x ∈ Ioo x₀ (Real.pi / 2),
        Real.sin x / x < 2 / Real.pi + p * (Real.pi ^ 4 - 16 * x ^ 4)) := by
  have hm := minPointT4_mem_Ioo hp.1
  have hdec := strictAntiOn_jordanPhiT4_Icc_minPointT4 hp.1
  have hinc := strictMonoOn_jordanPhiT4_minPointT4_Icc hp.1
  have h0_pos : 0 < jordanPhiT4 p 0 := jordanPhiT4_zero_pos hp.2
  have hm_neg : jordanPhiT4 p (minPointT4 p) < 0 := jordanPhiT4_minPointT4_neg hp.1
  obtain ⟨x₀, hx₀_m, hx₀_zero⟩ := intermediate_value_Ioo' hm.1.le
    (continuous_jordanPhiT4 p).continuousOn ⟨hm_neg, h0_pos⟩
  have hx₀_oo : x₀ ∈ Ioo 0 (Real.pi / 2) := ⟨hx₀_m.1, hx₀_m.2.trans hm.2⟩
  have hpos_left : ∀ x ∈ Ioo 0 x₀, 0 < jordanPhiT4 p x := fun x hx ↦ by
    have hgt := hdec ⟨hx.1.le, (hx.2.trans hx₀_m.2).le⟩ ⟨hx₀_m.1.le, hx₀_m.2.le⟩ hx.2
    rwa [hx₀_zero] at hgt
  have hneg_right : ∀ x ∈ Ioo x₀ (Real.pi / 2), jordanPhiT4 p x < 0 := fun x hx ↦ by
    rcases le_or_gt x (minPointT4 p) with hle | hgt
    · have hlt := hdec ⟨hx₀_m.1.le, hx₀_m.2.le⟩ ⟨(hx₀_m.1.trans hx.1).le, hle⟩ hx.1
      rwa [hx₀_zero] at hlt
    · have hlt := hinc ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hm.2.le) hx.2
      rwa [jordanPhiT4_pi_div_two] at hlt
  have huniq_root : ∀ y ∈ Ioo 0 (Real.pi / 2), jordanPhiT4 p y = 0 → y = x₀ := fun y hy hy0 ↦ by
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · exact ((hpos_left y ⟨hy.1, hlt⟩).ne' hy0).elim
    · rfl
    · exact ((hneg_right y ⟨hgt, hy.2⟩).ne hy0).elim
  refine ⟨x₀, ⟨hx₀_oo, hx₀_zero, huniq_root, fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    fun y ⟨hy_oo, hy_zero, _⟩ ↦ huniq_root y hy_oo hy_zero⟩
  · have h := hpos_left x hx
    rw [jordanPhiT4_apply, Real.sinc_of_ne_zero hx.1.ne'] at h; linarith
  · have h := hneg_right x hx
    rw [jordanPhiT4_apply, Real.sinc_of_ne_zero (hx₀_oo.1.trans hx.1).ne'] at h; linarith

/-! ### Part (v): Equioscillation, Minimax Optimality, and Certified Decimal Bounds -/

private noncomputable def posEndT4 (p : ℝ) : ℝ := jordanPhiT4 p 0
private noncomputable def negMinT4 (p : ℝ) : ℝ := -jordanPhiT4 p (minPointT4 p)
private noncomputable def gapT4 (p : ℝ) : ℝ := posEndT4 p - negMinT4 p

private lemma strictAnti_posEndT4 : StrictAnti posEndT4 := fun p₁ p₂ hp ↦ by
  rw [posEndT4, posEndT4, jordanPhiT4_zero, jordanPhiT4_zero]
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  nlinarith

private lemma strictMonoOn_negMinT4 :
    StrictMonoOn negMinT4 (Ioi p1T4) := fun p₁ hp₁ p₂ hp₂ hp ↦ by
  have hm₁ := minPointT4_mem_Ioo hp₁
  have hstrat := (decreasinglyStratifiedOn_def jordanPhiT4 (Ioi 0)
    (Ioo 0 (Real.pi / 2))).mp jordanPhiT4_decreasinglyStratified
  have hlt : jordanPhiT4 p₂ (minPointT4 p₁) < jordanPhiT4 p₁ (minPointT4 p₁) :=
    hstrat (minPointT4 p₁) hm₁ (p1T4_pos.trans hp₁) (p1T4_pos.trans hp₂) hp
  have hle : jordanPhiT4 p₂ (minPointT4 p₂) ≤ jordanPhiT4 p₂ (minPointT4 p₁) :=
    minPointT4_isMinOn hp₂ hm₁
  rw [negMinT4, negMinT4]
  linarith

private lemma strictAntiOn_gapT4 : StrictAntiOn gapT4 (Ioi p1T4) := fun p₁ hp₁ p₂ hp₂ hp ↦ by
  rw [gapT4, gapT4]
  linarith [strictAnti_posEndT4 hp, strictMonoOn_negMinT4 hp₁ hp₂ hp]

private lemma jordanPhiT4_p_lipschitz (p₁ p₂ : ℝ) {x : ℝ} (hx : x ∈ Icc 0 (Real.pi / 2)) :
    |jordanPhiT4 p₁ x - jordanPhiT4 p₂ x| ≤ Real.pi ^ 4 * |p₁ - p₂| := by
  have hdiff : jordanPhiT4 p₁ x - jordanPhiT4 p₂ x = -(p₁ - p₂) * (Real.pi ^ 4 - 16 * x ^ 4) := by
    rw [jordanPhiT4_apply, jordanPhiT4_apply]; ring
  have hnonneg : 0 ≤ Real.pi ^ 4 - 16 * x ^ 4 := by
    have h2x : 2 * x ≤ Real.pi := by linarith [hx.2]
    have hpow : (2 * x) ^ 4 ≤ Real.pi ^ 4 := pow_le_pow_left₀ (by positivity [hx.1]) h2x 4
    linarith [show (2 * x) ^ 4 = 16 * x ^ 4 by ring]
  have hle : Real.pi ^ 4 - 16 * x ^ 4 ≤ Real.pi ^ 4 := by linarith [pow_nonneg hx.1 4]
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hnonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma continuousOn_gapT4 : ContinuousOn gapT4 (Ioi p1T4) := by
  have hpos_cont : Continuous posEndT4 := by
    have hfun : posEndT4 = fun p : ℝ ↦ 1 - 2 / Real.pi - p * Real.pi ^ 4 := by
      ext p; exact jordanPhiT4_zero p
    rw [hfun]
    exact continuous_const.sub (continuous_id.mul continuous_const)
  have hmin_cont : ContinuousOn negMinT4 (Ioi p1T4) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
    refine ⟨ε / Real.pi ^ 4, div_pos hε hpi4, fun p' hp' hdist ↦ ?_⟩
    have hm := minPointT4_mem_Ioo hp
    have hm' := minPointT4_mem_Ioo hp'
    have hlip1 := jordanPhiT4_p_lipschitz p' p ⟨hm.1.le, hm.2.le⟩
    have hlip2 := jordanPhiT4_p_lipschitz p' p ⟨hm'.1.le, hm'.2.le⟩
    have hmin1 : jordanPhiT4 p (minPointT4 p) ≤ jordanPhiT4 p (minPointT4 p') :=
      minPointT4_isMinOn hp hm'
    have hmin2 : jordanPhiT4 p' (minPointT4 p') ≤ jordanPhiT4 p' (minPointT4 p) :=
      minPointT4_isMinOn hp' hm
    rw [Real.dist_eq] at hdist ⊢
    have hLdist : Real.pi ^ 4 * |p' - p| < ε := (lt_div_iff₀' hpi4).mp hdist
    have h1 : negMinT4 p' - negMinT4 p ≤ Real.pi ^ 4 * |p' - p| := by
      have hsub : negMinT4 p' - negMinT4 p ≤
          jordanPhiT4 p (minPointT4 p') - jordanPhiT4 p' (minPointT4 p') := by
        rw [negMinT4, negMinT4]; linarith
      exact hsub.trans ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le hlip2))
    have h2 : negMinT4 p - negMinT4 p' ≤ Real.pi ^ 4 * |p' - p| := by
      have hsub : negMinT4 p - negMinT4 p' ≤
          jordanPhiT4 p' (minPointT4 p) - jordanPhiT4 p (minPointT4 p) := by
        rw [negMinT4, negMinT4]; linarith
      exact hsub.trans ((le_abs_self _).trans hlip1)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact hpos_cont.continuousOn.sub hmin_cont

private noncomputable def piLoT4 : ℝ := 208341 / 66317
private noncomputable def piHiT4 : ℝ := 104348 / 33215
private noncomputable def pLoT4 : ℝ := 3114682 / 1000000000
private noncomputable def pHiT4 : ℝ := 3114684 / 1000000000

private lemma piLoT4_lt_pi : piLoT4 < Real.pi :=
  lt_trans (by rw [piLoT4]; norm_num) Real.pi_gt_d20

private lemma pi_lt_piHiT4 : Real.pi < piHiT4 :=
  lt_trans Real.pi_lt_d20 (by rw [piHiT4]; norm_num)

private lemma piLoT4_pos : 0 < piLoT4 := by rw [piLoT4]; norm_num

private lemma two_div_pi_lb_T4 : 2 / piHiT4 ≤ 2 / Real.pi :=
  div_le_div_of_nonneg_left zero_le_two Real.pi_pos pi_lt_piHiT4.le

private lemma two_div_pi_ub_T4 : 2 / Real.pi ≤ 2 / piLoT4 :=
  div_le_div_of_nonneg_left zero_le_two piLoT4_pos piLoT4_lt_pi.le

private lemma pi_pow4_lb_T4 : piLoT4 ^ 4 ≤ Real.pi ^ 4 :=
  pow_le_pow_left₀ piLoT4_pos.le piLoT4_lt_pi.le 4

private lemma pi_pow4_ub_T4 : Real.pi ^ 4 ≤ piHiT4 ^ 4 :=
  pow_le_pow_left₀ Real.pi_pos.le pi_lt_piHiT4.le 4

private lemma pLoT4_mem_Ioo : pLoT4 ∈ Ioo p1T4 p2T4 :=
  ⟨p1T4_lt.trans (by rw [pLoT4]; norm_num),
   (by rw [pLoT4]; norm_num : pLoT4 < 0.0037304).trans p2T4_gt⟩

private lemma pHiT4_mem_Ioo : pHiT4 ∈ Ioo p1T4 p2T4 :=
  ⟨p1T4_lt.trans (by rw [pHiT4]; norm_num),
   (by rw [pHiT4]; norm_num : pHiT4 < 0.0037304).trans p2T4_gt⟩

private lemma sinPoly_four_eq_T4 (x : ℝ) :
    sinPoly 4 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
  simp only [sinPoly_succ, sinPoly_zero]; norm_num [Nat.factorial]; ring

private lemma sinPoly_five_eq_T4 (x : ℝ) :
    sinPoly 5 x = sinPoly 4 x + x ^ 9 / 362880 := by
  rw [sinPoly_succ 4 x]; norm_num [Nat.factorial]

private lemma sinPoly_six_eq_T4 (x : ℝ) :
    sinPoly 6 x = sinPoly 5 x - x ^ 11 / 39916800 := by
  rw [sinPoly_succ 5 x]; norm_num [Nat.factorial]; ring

private lemma cosPoly_five_eq_T4 (x : ℝ) :
    cosPoly 5 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  simp only [cosPoly_succ, cosPoly_zero]; norm_num [Nat.factorial]; ring

private lemma cosPoly_six_eq_T4 (x : ℝ) :
    cosPoly 6 x = cosPoly 5 x - x ^ 10 / 3628800 := by
  rw [cosPoly_succ 5 x]; norm_num [Nat.factorial]; ring

private lemma gapT4_pLoT4_pos : 0 < gapT4 pLoT4 := by
  let ma : ℝ := 1201 / 1000
  let mb : ℝ := 961 / 800
  have hp_gt : p1T4 < pLoT4 := pLoT4_mem_Ioo.1
  have hp_pos : 0 < pLoT4 := by rw [pLoT4]; norm_num
  have hma_oo : ma ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [ma], by linarith [Real.pi_gt_three]⟩
  have hmb_oo : mb ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [mb], by linarith [Real.pi_gt_three]⟩
  have hcos_ma_hi : Real.cos ma < cosPoly 5 ma :=
    cos_lt_cosPoly_odd (k := 2) (by norm_num) hma_oo.1
  have hcos_ma_lo : cosPoly 6 ma < Real.cos ma := cosPoly_even_lt_cos 2 hma_oo.1
  have hsin_ma_lo4 : sinPoly 4 ma < Real.sin ma := sinPoly_even_lt_sin 1 hma_oo.1
  have hsin_ma_hi5 : Real.sin ma < sinPoly 5 ma := sin_lt_sinPoly_odd 2 hma_oo.1
  have hsin_ma_lo6 : sinPoly 6 ma < Real.sin ma := sinPoly_even_lt_sin 2 hma_oo.1
  have hcos_mb_lo : cosPoly 6 mb < Real.cos mb := cosPoly_even_lt_cos 2 hmb_oo.1
  have hsin_mb_hi5 : Real.sin mb < sinPoly 5 mb := sin_lt_sinPoly_odd 2 hmb_oo.1
  have hd2_ma_pos : 0 < phiT4D2 pLoT4 ma := by
    rw [phiT4D2, iteratedDeriv_two_sinc_of_ne_zero hma_oo.1.ne', sincNumer₂_eq_T4]
    have h1 := mul_lt_mul_of_pos_left hcos_ma_hi (by norm_num [ma] : (0 : ℝ) < 2 * ma)
    have h2 := mul_lt_mul_of_pos_left hsin_ma_lo4 (by norm_num [ma] : (0 : ℝ) < 2 - ma ^ 2)
    have hnum : 0 < (-2 * ma * cosPoly 5 ma + (2 - ma ^ 2) * sinPoly 4 ma) / ma ^ 3 +
        192 * pLoT4 * ma ^ 2 := by
      rw [cosPoly_five_eq_T4, sinPoly_four_eq_T4, pLoT4]; norm_num [ma]
    have hle : (-2 * ma * cosPoly 5 ma + (2 - ma ^ 2) * sinPoly 4 ma) / ma ^ 3 ≤
        (-2 * ma * Real.cos ma - (ma ^ 2 - 2) * Real.sin ma) / ma ^ 3 :=
      div_le_div_of_nonneg_right (by linarith) (pow_pos hma_oo.1 3).le
    linarith
  have hd1_mono_ma : StrictMonoOn (phiT4D1 pLoT4) (Icc ma (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ma (Real.pi / 2))
      (fun x hx ↦ (hasDerivAt_phiT4D1 (hma_oo.1.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_phiT4D1 (hma_oo.1.trans hx.1)).deriv]
    exact hd2_ma_pos.trans
      (strictMonoOn_phiT4D2 hp_pos.le ⟨hma_oo.1, hma_oo.2.le⟩
        ⟨hma_oo.1.trans hx.1, hx.2.le⟩ hx.1)
  have hd1_ma_neg : deriv (jordanPhiT4 pLoT4) ma < 0 := by
    rw [deriv_jordanPhiT4_x hma_oo.1, sincNumer₁_eq_T4]
    have h1 := mul_lt_mul_of_pos_left hcos_ma_hi hma_oo.1
    have hub : (ma * cosPoly 5 ma - sinPoly 6 ma) / ma ^ 2 + 64 * pLoT4 * ma ^ 3 < 0 := by
      rw [cosPoly_five_eq_T4, sinPoly_six_eq_T4, sinPoly_five_eq_T4, sinPoly_four_eq_T4, pLoT4]
      norm_num [ma]
    have hle : (ma * Real.cos ma - Real.sin ma) / ma ^ 2 ≤
        (ma * cosPoly 5 ma - sinPoly 6 ma) / ma ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [hsin_ma_lo6]) (sq_nonneg ma)
    linarith
  have hd1_mb_pos : 0 < deriv (jordanPhiT4 pLoT4) mb := by
    rw [deriv_jordanPhiT4_x hmb_oo.1, sincNumer₁_eq_T4]
    have h1 := mul_lt_mul_of_pos_left hcos_mb_lo hmb_oo.1
    have hlb : 0 < (mb * cosPoly 6 mb - sinPoly 5 mb) / mb ^ 2 + 64 * pLoT4 * mb ^ 3 := by
      rw [cosPoly_six_eq_T4, cosPoly_five_eq_T4, sinPoly_five_eq_T4, sinPoly_four_eq_T4, pLoT4]
      norm_num [mb]
    have hle : (mb * cosPoly 6 mb - sinPoly 5 mb) / mb ^ 2 ≤
        (mb * Real.cos mb - Real.sin mb) / mb ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [hsin_mb_hi5]) (sq_nonneg mb)
    linarith
  have hm_gt : ma < minPointT4 pLoT4 := (deriv_jordanPhiT4_neg_iff hp_gt hma_oo).mp hd1_ma_neg
  have hm_lt : minPointT4 pLoT4 < mb := (deriv_jordanPhiT4_pos_iff hp_gt hmb_oo).mp hd1_mb_pos
  obtain ⟨c, hc_oo, hslope⟩ := exists_hasDerivAt_eq_slope (jordanPhiT4 pLoT4)
    (phiT4D1 pLoT4) hm_gt (continuous_jordanPhiT4 pLoT4).continuousOn
    fun t ht ↦ hasDerivAt_jordanPhiT4_phiT4D1 (hma_oo.1.trans ht.1)
  have hslope_eq : jordanPhiT4 pLoT4 (minPointT4 pLoT4) - jordanPhiT4 pLoT4 ma =
      phiT4D1 pLoT4 c * (minPointT4 pLoT4 - ma) := by
    rw [hslope]; field_simp [(sub_pos.mpr hm_gt).ne']
  have hc_ge : phiT4D1 pLoT4 ma ≤ phiT4D1 pLoT4 c :=
    (hd1_mono_ma ⟨le_rfl, hma_oo.2.le⟩
      ⟨hc_oo.1.le, (hc_oo.2.trans (minPointT4_mem_Ioo hp_gt).2).le⟩ hc_oo.1).le
  have hd1_ma_eq : phiT4D1 pLoT4 ma = deriv (jordanPhiT4 pLoT4) ma :=
    (hasDerivAt_jordanPhiT4_phiT4D1 hma_oo.1).deriv.symm
  have hd1_lb : (ma * cosPoly 6 ma - sinPoly 5 ma) / ma ^ 2 + 64 * pLoT4 * ma ^ 3 ≤
      phiT4D1 pLoT4 ma := by
    rw [hd1_ma_eq, deriv_jordanPhiT4_x hma_oo.1, sincNumer₁_eq_T4]
    have h1 := mul_lt_mul_of_pos_left hcos_ma_lo hma_oo.1
    have hdiv : (ma * cosPoly 6 ma - sinPoly 5 ma) / ma ^ 2 ≤
        (ma * Real.cos ma - Real.sin ma) / ma ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [hsin_ma_hi5]) (sq_nonneg ma)
    linarith
  have hprod_lb : ((ma * cosPoly 6 ma - sinPoly 5 ma) / ma ^ 2 + 64 * pLoT4 * ma ^ 3) *
      (mb - ma) ≤ phiT4D1 pLoT4 c * (minPointT4 pLoT4 - ma) := by
    calc ((ma * cosPoly 6 ma - sinPoly 5 ma) / ma ^ 2 + 64 * pLoT4 * ma ^ 3) * (mb - ma)
        ≤ phiT4D1 pLoT4 ma * (mb - ma) :=
          mul_le_mul_of_nonneg_right hd1_lb (by norm_num [ma, mb])
      _ ≤ phiT4D1 pLoT4 ma * (minPointT4 pLoT4 - ma) :=
          mul_le_mul_of_nonpos_left (by linarith) (by linarith [hd1_ma_eq, hd1_ma_neg])
      _ ≤ phiT4D1 pLoT4 c * (minPointT4 pLoT4 - ma) :=
          mul_le_mul_of_nonneg_right hc_ge (sub_pos.mpr hm_gt).le
  have hmin_lb : jordanPhiT4 pLoT4 ma +
      ((ma * cosPoly 6 ma - sinPoly 5 ma) / ma ^ 2 + 64 * pLoT4 * ma ^ 3) * (mb - ma) ≤
        jordanPhiT4 pLoT4 (minPointT4 pLoT4) := by
    rwa [← le_sub_iff_add_le', hslope_eq]
  have h0_lb : 1 - 2 / piLoT4 - pLoT4 * piHiT4 ^ 4 ≤ jordanPhiT4 pLoT4 0 := by
    rw [jordanPhiT4_zero]
    linarith [two_div_pi_ub_T4, mul_le_mul_of_nonneg_left pi_pow4_ub_T4 hp_pos.le]
  have hphi_ma_lb : sinPoly 6 ma / ma - 2 / piLoT4 - pLoT4 * (piHiT4 ^ 4 - 16 * ma ^ 4) ≤
      jordanPhiT4 pLoT4 ma := by
    rw [jordanPhiT4_apply, Real.sinc_of_ne_zero hma_oo.1.ne']
    have hs := div_le_div_of_nonneg_right hsin_ma_lo6.le hma_oo.1.le
    have hp4 := mul_le_mul_of_nonneg_left
      (sub_le_sub_right pi_pow4_ub_T4 (16 * ma ^ 4)) hp_pos.le
    linarith [two_div_pi_ub_T4]
  have hrat_pos : 0 < (1 - 2 / piLoT4 - pLoT4 * piHiT4 ^ 4) +
      ((sinPoly 6 ma / ma - 2 / piLoT4 - pLoT4 * (piHiT4 ^ 4 - 16 * ma ^ 4)) +
        ((ma * cosPoly 6 ma - sinPoly 5 ma) / ma ^ 2 + 64 * pLoT4 * ma ^ 3) * (mb - ma)) := by
    rw [sinPoly_six_eq_T4, sinPoly_five_eq_T4, sinPoly_four_eq_T4,
      cosPoly_six_eq_T4, cosPoly_five_eq_T4, pLoT4, piLoT4, piHiT4]
    norm_num [ma, mb]
  rw [gapT4, posEndT4, negMinT4, sub_neg_eq_add]
  exact hrat_pos.trans_le
    (add_le_add h0_lb ((add_le_add hphi_ma_lb le_rfl).trans hmin_lb))

private lemma gapT4_pHiT4_neg : gapT4 pHiT4 < 0 := by
  let ms : ℝ := 961 / 800
  have hp_gt : p1T4 < pHiT4 := pHiT4_mem_Ioo.1
  have hp_pos : 0 < pHiT4 := by rw [pHiT4]; norm_num
  have hms_oo : ms ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num [ms], by linarith [Real.pi_gt_three]⟩
  have hsin_hi : Real.sin ms < sinPoly 5 ms := sin_lt_sinPoly_odd 2 hms_oo.1
  have h0_ub : jordanPhiT4 pHiT4 0 ≤ 1 - 2 / piHiT4 - pHiT4 * piLoT4 ^ 4 := by
    rw [jordanPhiT4_zero]
    linarith [two_div_pi_lb_T4, mul_le_mul_of_nonneg_left pi_pow4_lb_T4 hp_pos.le]
  have hphi_ms_ub : jordanPhiT4 pHiT4 ms ≤
      sinPoly 5 ms / ms - 2 / piHiT4 - pHiT4 * (piLoT4 ^ 4 - 16 * ms ^ 4) := by
    rw [jordanPhiT4_apply, Real.sinc_of_ne_zero hms_oo.1.ne']
    have hs := div_le_div_of_nonneg_right hsin_hi.le hms_oo.1.le
    have hp4 := mul_le_mul_of_nonneg_left
      (sub_le_sub_right pi_pow4_lb_T4 (16 * ms ^ 4)) hp_pos.le
    linarith [two_div_pi_lb_T4]
  have hmin_le : jordanPhiT4 pHiT4 (minPointT4 pHiT4) ≤ jordanPhiT4 pHiT4 ms :=
    minPointT4_isMinOn hp_gt hms_oo
  have hrat_neg : (1 - 2 / piHiT4 - pHiT4 * piLoT4 ^ 4) +
      (sinPoly 5 ms / ms - 2 / piHiT4 - pHiT4 * (piLoT4 ^ 4 - 16 * ms ^ 4)) < 0 := by
    rw [sinPoly_five_eq_T4, sinPoly_four_eq_T4, pHiT4, piLoT4, piHiT4]
    norm_num [ms]
  rw [gapT4, posEndT4, negMinT4, sub_neg_eq_add]
  exact (add_le_add h0_ub (hmin_le.trans hphi_ms_ub)).trans_lt hrat_neg

private lemma posEndT4_pHiT4_gt : (0.059981 : ℝ) < posEndT4 pHiT4 := by
  have hp_pos : 0 < pHiT4 := by rw [pHiT4]; norm_num
  have h0_lb : 1 - 2 / piLoT4 - pHiT4 * piHiT4 ^ 4 ≤ posEndT4 pHiT4 := by
    rw [posEndT4, jordanPhiT4_zero]
    linarith [two_div_pi_ub_T4, mul_le_mul_of_nonneg_left pi_pow4_ub_T4 hp_pos.le]
  exact lt_of_lt_of_le (by rw [pHiT4, piLoT4, piHiT4]; norm_num) h0_lb

private lemma posEndT4_pLoT4_lt : posEndT4 pLoT4 < (0.059982 : ℝ) := by
  have hp_pos : 0 < pLoT4 := by rw [pLoT4]; norm_num
  have h0_ub : posEndT4 pLoT4 ≤ 1 - 2 / piHiT4 - pLoT4 * piLoT4 ^ 4 := by
    rw [posEndT4, jordanPhiT4_zero]
    linarith [two_div_pi_lb_T4, mul_le_mul_of_nonneg_left pi_pow4_lb_T4 hp_pos.le]
  exact h0_ub.trans_lt (by rw [pLoT4, piLoT4, piHiT4]; norm_num)

private lemma bddAbove_abs_jordanPhiT4 (p : ℝ) :
    BddAbove ((fun x ↦ |jordanPhiT4 p x|) '' Ioo 0 (Real.pi / 2)) :=
  (isCompact_Icc.image_of_continuousOn (continuous_jordanPhiT4 p).abs.continuousOn).bddAbove.mono
    (Set.image_mono Ioo_subset_Icc_self)

private lemma abs_zero_le_supAbsError_T4 (p : ℝ) :
    |jordanPhiT4 p 0| ≤ supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p := by
  refine le_of_tendsto (tendsto_jordanPhiT4_zero_right p).abs ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
  exact abs_le_supAbsError (bddAbove_abs_jordanPhiT4 p) hx

private lemma supAbsError_eq_of_gapT4_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T4 p2T4)
    (hgap : gapT4 p₀ = 0) :
    supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ = posEndT4 p₀ := by
  have hm := minPointT4_mem_Ioo hp₀.1
  have heq : posEndT4 p₀ = negMinT4 p₀ := by rw [gapT4] at hgap; linarith
  have hpos_end : 0 < posEndT4 p₀ := jordanPhiT4_zero_pos hp₀.2
  have hm_neg : jordanPhiT4 p₀ (minPointT4 p₀) < 0 := jordanPhiT4_minPointT4_neg hp₀.1
  have hle : supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ ≤ posEndT4 p₀ := by
    refine supAbsError_le ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos]⟩ fun x hx ↦ ?_
    rw [abs_le]
    have hlow : -posEndT4 p₀ ≤ jordanPhiT4 p₀ x := by
      have hmin : jordanPhiT4 p₀ (minPointT4 p₀) ≤ jordanPhiT4 p₀ x :=
        minPointT4_isMinOn hp₀.1 hx
      rw [heq, negMinT4]; linarith
    have hup : jordanPhiT4 p₀ x ≤ posEndT4 p₀ := by
      rcases le_or_gt x (minPointT4 p₀) with hxm | hmx
      · exact (strictAntiOn_jordanPhiT4_Icc_minPointT4 hp₀.1
          (left_mem_Icc.mpr hm.1.le) ⟨hx.1.le, hxm⟩ hx.1).le
      · have hpi := strictMonoOn_jordanPhiT4_minPointT4_Icc hp₀.1
          ⟨hmx.le, hx.2.le⟩ (right_mem_Icc.mpr hm.2.le) hx.2
        rw [jordanPhiT4_pi_div_two] at hpi
        linarith
    exact ⟨hlow, hup⟩
  have hge : posEndT4 p₀ ≤ supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ := by
    calc posEndT4 p₀ = negMinT4 p₀ := heq
      _ = |jordanPhiT4 p₀ (minPointT4 p₀)| := by rw [negMinT4, abs_of_neg hm_neg]
      _ ≤ supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ :=
        abs_le_supAbsError (bddAbove_abs_jordanPhiT4 p₀) hm
  exact le_antisymm hle hge

private lemma minimax_strict_of_gapT4_zero {p₀ p : ℝ} (hp₀ : p₀ ∈ Ioo p1T4 p2T4)
    (hgap : gapT4 p₀ = 0) (hp : p ∈ Ioi 0) (hne : p ≠ p₀) :
    supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ <
      supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p := by
  have hsup0 := supAbsError_eq_of_gapT4_zero hp₀ hgap
  have hm₀ := minPointT4_mem_Ioo hp₀.1
  have heq : posEndT4 p₀ = negMinT4 p₀ := by rw [gapT4] at hgap; linarith
  rcases lt_trichotomy p p₀ with hlt | rfl | hgt
  · have h0_pos : 0 < jordanPhiT4 p 0 := jordanPhiT4_zero_pos (hlt.trans hp₀.2)
    rw [hsup0]
    calc posEndT4 p₀ < posEndT4 p := strictAnti_posEndT4 hlt
      _ = |jordanPhiT4 p 0| := (abs_of_pos h0_pos).symm
      _ ≤ supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p := abs_zero_le_supAbsError_T4 p
  · exact (hne rfl).elim
  · have hstrat := (decreasinglyStratifiedOn_def jordanPhiT4 (Ioi 0)
      (Ioo 0 (Real.pi / 2))).mp jordanPhiT4_decreasinglyStratified
    have hlt_m : jordanPhiT4 p (minPointT4 p₀) < jordanPhiT4 p₀ (minPointT4 p₀) :=
      hstrat (minPointT4 p₀) hm₀ (p1T4_pos.trans hp₀.1) hp hgt
    have hm_neg : jordanPhiT4 p (minPointT4 p₀) < 0 :=
      hlt_m.trans (jordanPhiT4_minPointT4_neg hp₀.1)
    rw [hsup0, heq, negMinT4]
    calc -jordanPhiT4 p₀ (minPointT4 p₀) < -jordanPhiT4 p (minPointT4 p₀) := neg_lt_neg hlt_m
      _ = |jordanPhiT4 p (minPointT4 p₀)| := (abs_of_neg hm_neg).symm
      _ ≤ supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p :=
        abs_le_supAbsError (bddAbove_abs_jordanPhiT4 p) hm₀

private lemma Ioo_pi_div_two_nonempty_T4 : (Ioo (0 : ℝ) (Real.pi / 2)).Nonempty :=
  ⟨Real.pi / 4, by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma bddBelow_supAbsError_image_T4 :
    BddBelow (supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) '' Ioi 0) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩
         exact supAbsError_nonneg Ioo_pi_div_two_nonempty_T4 (bddAbove_abs_jordanPhiT4 p)⟩

private lemma isMinimaxApproximantOn_of_gapT4_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T4 p2T4)
    (hgap : gapT4 p₀ = 0) :
    IsMinimaxApproximantOn jordanPhiT4 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ := by
  have hp₀_pos : 0 < p₀ := p1T4_pos.trans hp₀.1
  rw [isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty_T4]
  refine ⟨hp₀_pos, fun p _ ↦ bddAbove_abs_jordanPhiT4 p, le_antisymm
    (csInf_le bddBelow_supAbsError_image_T4 ⟨p₀, hp₀_pos, rfl⟩)
    (le_csInf ⟨supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀, p₀, hp₀_pos, rfl⟩ ?_)⟩
  rintro _ ⟨p, hp, rfl⟩
  by_cases heq : p = p₀
  · rw [heq]
  · exact (minimax_strict_of_gapT4_zero hp₀ hgap hp heq).le

private lemma supAbsError_le_of_isMinimax_T4 {p p' : ℝ} (hp : 0 < p)
    (hmin : IsMinimaxApproximantOn jordanPhiT4 (Ioi 0) (Ioo 0 (Real.pi / 2)) p') :
    supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p' ≤
      supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p := by
  rw [← ((isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty_T4).mp hmin).2.2]
  exact csInf_le bddBelow_supAbsError_image_T4 ⟨p, hp, rfl⟩

private lemma equioscillation_witness_T4 : ∃ p₀ ∈ Ioo pLoT4 pHiT4, gapT4 p₀ = 0 :=
  intermediate_value_Ioo' (by rw [pLoT4, pHiT4]; norm_num)
    (continuousOn_gapT4.mono fun p hp ↦ pLoT4_mem_Ioo.1.trans_le hp.1)
    ⟨gapT4_pHiT4_neg, gapT4_pLoT4_pos⟩

private lemma equioscillation_of_gapT4_zero {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo p1T4 p2T4)
    (hgap : gapT4 p₀ = 0) :
    ∃ m ∈ Ioo 0 (Real.pi / 2),
      IsMinOn (jordanPhiT4 p₀) (Ioo 0 (Real.pi / 2)) m ∧
      |jordanPhiT4 p₀ 0| = |jordanPhiT4 p₀ m| := by
  refine ⟨minPointT4 p₀, minPointT4_mem_Ioo hp₀.1, minPointT4_isMinOn hp₀.1, ?_⟩
  rw [abs_of_pos (jordanPhiT4_zero_pos hp₀.2), abs_of_neg (jordanPhiT4_minPointT4_neg hp₀.1)]
  rw [gapT4, posEndT4, negMinT4] at hgap
  linarith

private lemma gapT4_eq_zero_of_equioscillation {p : ℝ} (hp : p ∈ Ioo p1T4 p2T4)
    (heq : ∃ m ∈ Ioo 0 (Real.pi / 2),
      IsMinOn (jordanPhiT4 p) (Ioo 0 (Real.pi / 2)) m ∧
      |jordanPhiT4 p 0| = |jordanPhiT4 p m|) :
    gapT4 p = 0 := by
  obtain ⟨m, hm_oo, hmin, habs⟩ := heq
  obtain ⟨m'', ⟨_, _, hgmin_iff, _⟩, _⟩ := statementT4_part_iv ⟨hp.1, hp.2.le⟩
  have hm_eq : m = minPointT4 p :=
    (hgmin_iff m hm_oo).mp hmin |>.trans ((hgmin_iff (minPointT4 p) (minPointT4_mem_Ioo hp.1)).mp
      (minPointT4_isMinOn hp.1)).symm
  subst hm_eq
  rw [abs_of_pos (jordanPhiT4_zero_pos hp.2),
    abs_of_neg (jordanPhiT4_minPointT4_neg hp.1)] at habs
  rw [gapT4, posEndT4, negMinT4]; linarith

/-- Existence and uniqueness of the equioscillation parameter `p₀ ∈ (p1T4, p2T4)` for the quartic
Jordan-type family. -/
theorem existsUnique_equioscillation_jordanPhiT4 :
    ∃! p₀ ∈ Ioo p1T4 p2T4,
      ∃ m ∈ Ioo 0 (Real.pi / 2),
        IsMinOn (jordanPhiT4 p₀) (Ioo 0 (Real.pi / 2)) m ∧
        |jordanPhiT4 p₀ 0| = |jordanPhiT4 p₀ m| := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T4
  have hp₀_oo : p₀ ∈ Ioo p1T4 p2T4 :=
    ⟨pLoT4_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT4_mem_Ioo.2⟩
  refine ⟨p₀, ⟨hp₀_oo, equioscillation_of_gapT4_zero hp₀_oo hgap₀⟩, ?_⟩
  rintro p' ⟨hp'_oo, heq'⟩
  have hgap' := gapT4_eq_zero_of_equioscillation hp'_oo heq'
  rcases lt_trichotomy p' p₀ with hlt | rfl | hgt
  · linarith [strictAntiOn_gapT4 hp'_oo.1 hp₀_oo.1 hlt]
  · rfl
  · linarith [strictAntiOn_gapT4 hp₀_oo.1 hp'_oo.1 hgt]

/-- Existence and uniqueness of the minimax approximant of `jordanPhiT4` over `(0, ∞)` on
`(0, π / 2)`. -/
theorem existsUnique_minimax_jordanPhiT4 :
    ∃! p₀ ∈ Ioi 0,
      IsMinimaxApproximantOn jordanPhiT4 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T4
  have hp₀_oo : p₀ ∈ Ioo p1T4 p2T4 :=
    ⟨pLoT4_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT4_mem_Ioo.2⟩
  have hp₀_pos : 0 < p₀ := p1T4_pos.trans hp₀_oo.1
  refine ⟨p₀, ⟨hp₀_pos, isMinimaxApproximantOn_of_gapT4_zero hp₀_oo hgap₀⟩, ?_⟩
  rintro p' ⟨hp'_pos, hmin'⟩
  by_contra hne
  linarith [minimax_strict_of_gapT4_zero hp₀_oo hgap₀ hp'_pos hne,
    supAbsError_le_of_isMinimax_T4 hp₀_pos hmin']

/-- Existence, uniqueness, minimax optimality, and certified decimal enclosures for the
equioscillation parameter `p₀ ∈ (p1T4, p2T4)` and minimax error
`supAbsError jordanPhiT4 (Ioo 0 (π / 2)) p₀` of the quartic Jordan-type family. -/
theorem statementT4_part_v :
    ∃! p₀ ∈ Ioo p1T4 p2T4,
      (∃ m ∈ Ioo 0 (Real.pi / 2),
        IsMinOn (jordanPhiT4 p₀) (Ioo 0 (Real.pi / 2)) m ∧
        |jordanPhiT4 p₀ 0| = |jordanPhiT4 p₀ m|) ∧
      supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ = |jordanPhiT4 p₀ 0| ∧
      IsMinimaxApproximantOn jordanPhiT4 (Ioi 0) (Ioo 0 (Real.pi / 2)) p₀ ∧
      (∀ p ∈ Ioi 0, p ≠ p₀ →
        supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ <
          supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p) ∧
      (0.0031146 : ℝ) < p₀ ∧ p₀ < 0.0031147 ∧
      (0.059981 : ℝ) < supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ ∧
      supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ < 0.059982 := by
  obtain ⟨p₀, hp₀_lohi, hgap₀⟩ := equioscillation_witness_T4
  have hp₀_oo : p₀ ∈ Ioo p1T4 p2T4 :=
    ⟨pLoT4_mem_Ioo.1.trans hp₀_lohi.1, hp₀_lohi.2.trans pHiT4_mem_Ioo.2⟩
  have hsup0 := supAbsError_eq_of_gapT4_zero hp₀_oo hgap₀
  have hsup_abs : supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ = |jordanPhiT4 p₀ 0| := by
    rw [hsup0, posEndT4, abs_of_pos (jordanPhiT4_zero_pos hp₀_oo.2)]
  have hd_lo : (0.059981 : ℝ) < supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ := by
    rw [hsup0]
    exact posEndT4_pHiT4_gt.trans (strictAnti_posEndT4 hp₀_lohi.2)
  have hd_hi : supAbsError jordanPhiT4 (Ioo 0 (Real.pi / 2)) p₀ < (0.059982 : ℝ) := by
    rw [hsup0]
    exact (strictAnti_posEndT4 hp₀_lohi.1).trans posEndT4_pLoT4_lt
  refine ⟨p₀, ⟨hp₀_oo, equioscillation_of_gapT4_zero hp₀_oo hgap₀, hsup_abs,
    isMinimaxApproximantOn_of_gapT4_zero hp₀_oo hgap₀,
    fun p hp hne ↦ minimax_strict_of_gapT4_zero hp₀_oo hgap₀ hp hne,
    (by rw [pLoT4]; norm_num : (0.0031146 : ℝ) < pLoT4).trans hp₀_lohi.1,
    hp₀_lohi.2.trans (by rw [pHiT4]; norm_num : pHiT4 < (0.0031147 : ℝ)),
    hd_lo, hd_hi⟩, ?_⟩
  rintro p' ⟨hp'_oo, heq', _⟩
  exact existsUnique_equioscillation_jordanPhiT4.unique ⟨hp'_oo, heq'⟩
    ⟨hp₀_oo, equioscillation_of_gapT4_zero hp₀_oo hgap₀⟩

end Papers.arxiv_2403_19693
