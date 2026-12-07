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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Jordan-Type Inequalities and Extrema for the Upper-Branch Family

This module formalizes the threshold exponents, monotonicity of the logarithmic critical-exponent
quotient, sharp upper and lower Jordan-type bounds, unique interior zero crossing, and fourth-order
derivative profile for the one-parameter family
`φ_{A(q), q}(x) = sinc x - 2 / π - A(q) (π ^ q - (2x) ^ q)` on `(0, π / 2)` for `q > 0`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.q1A`, `Papers.arxiv_2403_19693.q2A`: sharp threshold exponents
  `q₁ = 2 / (π - 2)` and `q₂ = 2`.
* `Papers.arxiv_2403_19693.statementA_part_i`,
  `Papers.arxiv_2403_19693.statementA_part_i_sinc`,
  `Papers.arxiv_2403_19693.statementA_q1_best`: lower Jordan-type bounds for `q ∈ (0, q₁]`
  and optimality of `q₁`.
* `Papers.arxiv_2403_19693.statementA_part_ii`,
  `Papers.arxiv_2403_19693.statementA_part_ii_sinc`: unique zero crossing and sign separation
  for `q ∈ (q₁, q₂)`.
* `Papers.arxiv_2403_19693.statementA_part_iii`,
  `Papers.arxiv_2403_19693.statementA_part_iii_sinc`,
  `Papers.arxiv_2403_19693.statementA_q2_best`: upper Jordan-type bounds for `q ∈ [q₂, ∞)`
  and optimality of `q₂`.
* `Papers.arxiv_2403_19693.statementA_part_iv`,
  `Papers.arxiv_2403_19693.statementA_part_iv_q1`,
  `Papers.arxiv_2403_19693.statementA_part_iv_q2`: exact monotonicity profile and unique
  extrema on `(0, π / 2)` for `q ∈ (q₁, q₂)` and the boundary exponents `q₁`, `q₂`.

## Source correspondence

* `arXiv.TeX`:
  - Statement 1 (`\label{Statement_A}`, parts (i)–(iv), lines 410–483, proof lines 525–777).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_19693

/-! ### Sharp Threshold Exponents and Sinc Numerator Identities -/

/-- Lower threshold exponent `q₁ = 2 / (π - 2)` for the upper-branch Jordan-type family. -/
noncomputable def q1A : ℝ := 2 / (Real.pi - 2)

/-- Definitional unfolding of `q1A`. -/
theorem q1A_def : q1A = 2 / (Real.pi - 2) := by rw [q1A]

/-- Upper threshold exponent `q₂ = 2` for the upper-branch Jordan-type family. -/
def q2A : ℝ := 2

/-- Definitional unfolding of `q2A`. -/
theorem q2A_def : q2A = 2 := by rw [q2A]

/-- Strict lower decimal bound `1.75193 < q1A`. -/
theorem q1A_gt : (1.75193 : ℝ) < q1A := by rw [q1A_def]; exact two_div_pi_sub_two_gt

/-- Strict upper decimal bound `q1A < 1.75194`. -/
theorem q1A_lt : q1A < (1.75194 : ℝ) := by rw [q1A_def]; exact two_div_pi_sub_two_lt

/-- Strict positivity `0 < q1A`. -/
theorem q1A_pos : 0 < q1A := lt_trans (by norm_num) q1A_gt

/-- Strict ordering `q1A < q2A`. -/
theorem q1A_lt_q2A : q1A < q2A := by rw [q1A_def, q2A_def]; exact two_div_pi_sub_two_lt_two

/-- Strict positivity `0 < q2A`. -/
theorem q2A_pos : 0 < q2A := by rw [q2A_def]; norm_num

private lemma sincNumer₁_eq (x : ℝ) : sincNumer₁ x = x * Real.cos x - Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact mul_right_cancel₀ (pow_ne_zero 2 hx) ((div_eq_div_iff (pow_ne_zero 2 hx)
      (pow_ne_zero 2 hx)).mp ((deriv_sinc_of_ne_zero hx).symm.trans
      (Real.hasDerivAt_sinc_of_ne_zero hx).deriv))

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
    have h_u := (hasDerivAt_deriv_sinc_of_ne_zero hx).unique
      ((hasDerivAt_div_pow 2 hx hd).congr_of_eventuallyEq heq)
    linear_combination (pow_ne_zero 3 hx |> fun h ↦
      mul_right_cancel₀ h ((div_eq_div_iff h h).mp h_u))

private lemma sincNumer₃_eq (x : ℝ) :
    sincNumer₃ x = (-x ^ 3 + 6 * x) * Real.cos x + (3 * x ^ 2 - 6) * Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have heq : iteratedDeriv 2 Real.sinc =ᶠ[𝓝 x]
        fun t ↦ (-2 * t * Real.cos t - (t ^ 2 - 2) * Real.sin t) / t ^ 3 := by
      filter_upwards [eventually_ne_nhds hx] with t ht
      rw [iteratedDeriv_two_sinc_of_ne_zero ht, sincNumer₂_eq]
    have hd : HasDerivAt (fun t ↦ -2 * t * Real.cos t - (t ^ 2 - 2) * Real.sin t)
        (-x ^ 2 * Real.cos x) x := by
      convert (((hasDerivAt_id' x).const_mul (-2 : ℝ)).mul (Real.hasDerivAt_cos x)).sub
        (((hasDerivAt_pow 2 x).sub_const (2 : ℝ)).mul (Real.hasDerivAt_sin x)) using 1
      ring
    have h_u := (hasDerivAt_iteratedDeriv_two_sinc_of_ne_zero hx).unique
      ((hasDerivAt_div_pow 3 hx hd).congr_of_eventuallyEq heq)
    linear_combination (pow_ne_zero 4 hx |> fun h ↦
      mul_right_cancel₀ h ((div_eq_div_iff h h).mp h_u))

/-! ### Auxiliary Quotient `gA`, Monotonicity, and Endpoint Limits -/

private noncomputable def gA1 (x : ℝ) : ℝ :=
  Real.log (x * (Real.pi - 2) / (Real.pi * (x - Real.sin x)))

private noncomputable def gA2 (x : ℝ) : ℝ := Real.log (Real.pi / (2 * x))

private noncomputable def gA (x : ℝ) : ℝ := gA1 x / gA2 x

private lemma one_sub_two_div_pi_pos : 0 < 1 - 2 / Real.pi := by
  rw [sub_pos, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]

private lemma gA_sign_iff {q x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    (0 < jordanPhiA q x ↔ q < gA x) ∧
    (jordanPhiA q x = 0 ↔ q = gA x) ∧
    (jordanPhiA q x < 0 ↔ gA x < q) := by
  have hxpos : 0 < x := hx.1
  have hpi2 : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hc : 0 < 1 - 2 / Real.pi := one_sub_two_div_pi_pos
  have hu_pos : 0 < 2 * x / Real.pi := div_pos (mul_pos two_pos hxpos) Real.pi_pos
  have hr_pos : 0 < Real.pi * (x - Real.sin x) / (x * (Real.pi - 2)) :=
    div_pos (mul_pos Real.pi_pos (sub_pos.mpr (Real.sin_lt hxpos))) (mul_pos hxpos hpi2)
  have hlog_den : 0 < gA2 x :=
    Real.log_pos ((one_lt_div (mul_pos two_pos hxpos)).mpr (by linarith [hx.2]))
  have hphi_eq : jordanPhiA q x =
      (1 - 2 / Real.pi) * ((2 * x / Real.pi) ^ q -
        Real.pi * (x - Real.sin x) / (x * (Real.pi - 2))) := by
    rw [jordanPhiA_eq hxpos.le, Real.sinc_of_ne_zero hxpos.ne']
    field_simp [Real.pi_pos.ne', hxpos.ne', hpi2.ne']; ring
  have hlog_eq : Real.log ((2 * x / Real.pi) ^ q) = -(q * gA2 x) := by
    dsimp only [gA2]
    rw [Real.log_rpow hu_pos, show 2 * x / Real.pi = (Real.pi / (2 * x))⁻¹ by rw [inv_div],
      Real.log_inv]; ring
  have hlog_rhs : Real.log (Real.pi * (x - Real.sin x) / (x * (Real.pi - 2))) = -gA1 x := by
    dsimp only [gA1]; rw [← Real.log_inv, inv_div]
  have hmul_neg : ∀ b : ℝ, (1 - 2 / Real.pi) * b < 0 ↔ b < 0 := fun b ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hphi_eq, mul_pos_iff_of_pos_left hc, sub_pos, ← Real.log_lt_log_iff hr_pos
      (Real.rpow_pos_of_pos hu_pos q), hlog_eq, hlog_rhs, neg_lt_neg_iff,
      mul_comm q _, ← lt_div_iff₀' hlog_den]; rfl
  · rw [hphi_eq, mul_eq_zero, or_iff_right hc.ne', sub_eq_zero,
      ← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos hu_pos q) hr_pos, hlog_eq, hlog_rhs,
      neg_inj, ← eq_div_iff hlog_den.ne']; rfl
  · rw [hphi_eq, hmul_neg, sub_neg, ← Real.log_lt_log_iff
      (Real.rpow_pos_of_pos hu_pos q) hr_pos, hlog_eq, hlog_rhs, neg_lt_neg_iff,
      mul_comm q _, ← div_lt_iff₀' hlog_den]; rfl

private lemma h1_MTP_neg {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    x * Real.cos x + Real.cos x * Real.sin x + x ^ 2 * Real.sin x - Real.sin x - x < 0 := by
  have hxpos : 0 < x := hx.1
  have hxsq_lt : x ^ 2 < 4 := by
    have : x < 2 := hx.2.trans (by linarith [Real.pi_lt_four]); nlinarith
  have hP1 : ((2 : ℝ) / 2835 * x ^ 2 - 1 / 240) * x ^ 7 < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (pow_pos hxpos 7)
  have h2 : Real.cos x * Real.sin x <
      (2 * x - (2 * x) ^ 3 / 6 + (2 * x) ^ 5 / 120 - (2 * x) ^ 7 / 5040 +
        (2 * x) ^ 9 / 362880) / 2 := by
    rw [show Real.cos x * Real.sin x = Real.sin (2 * x) / 2 by rw [Real.sin_two_mul]; ring]
    linarith [sin_lt_maclaurin9 (mul_pos two_pos hxpos)]
  linarith [mul_lt_mul_of_pos_left (cos_lt_maclaurin4 hxpos) hxpos,
    mul_lt_mul_of_pos_left (sin_lt_maclaurin5 hxpos) (sq_pos_of_pos hxpos), maclaurin7_lt_sin hxpos]

private lemma hasDerivAt_gA1 {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    HasDerivAt gA1 (sincNumer₁ x / (x * (x - Real.sin x))) x := by
  have hpi2_pos : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hxsin : 0 < x - Real.sin x := sub_pos.mpr (Real.sin_lt hx.1)
  have heq : gA1 =ᶠ[𝓝 x] fun t ↦ Real.log t + Real.log (Real.pi - 2) -
      Real.log Real.pi - Real.log (t - Real.sin t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have htsin : 0 < t - Real.sin t := sub_pos.mpr (Real.sin_lt ht.1)
    dsimp only [gA1]
    rw [Real.log_div (mul_pos ht.1 hpi2_pos).ne' (mul_pos Real.pi_pos htsin).ne',
      Real.log_mul ht.1.ne' hpi2_pos.ne', Real.log_mul Real.pi_pos.ne' htsin.ne']; ring
  refine (((((Real.hasDerivAt_log hx.1.ne').add_const _).sub_const _).sub
    (((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)).log hxsin.ne')).congr_of_eventuallyEq
      heq).congr_deriv ?_
  simp only [Pi.sub_apply]; rw [sincNumer₁_eq]; field_simp [hx.1.ne', hxsin.ne']; ring

private lemma hasDerivAt_gA2 {x : ℝ} (hx : 0 < x) : HasDerivAt gA2 (-x⁻¹) x := by
  have heq : gA2 =ᶠ[𝓝 x] fun t ↦ Real.log Real.pi - Real.log 2 - Real.log t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    dsimp only [gA2]
    rw [Real.log_div Real.pi_pos.ne' (mul_pos two_pos ht).ne', Real.log_mul two_pos.ne' ht.ne']
    ring
  exact ((Real.hasDerivAt_log hx.ne').const_sub _).congr_of_eventuallyEq heq |>.congr_deriv
    (by ring)

private lemma gA1_pi_div_two : gA1 (Real.pi / 2) = 0 := by
  have hpi2_ne : Real.pi - 2 ≠ 0 := by linarith [Real.pi_gt_three]
  dsimp only [gA1]
  rw [show Real.pi / 2 * (Real.pi - 2) / (Real.pi * (Real.pi / 2 - Real.sin (Real.pi / 2))) = 1 by
    rw [Real.sin_pi_div_two]; field_simp [Real.pi_pos.ne', hpi2_ne], Real.log_one]

private lemma gA2_pi_div_two : gA2 (Real.pi / 2) = 0 := by
  dsimp only [gA2]
  rw [show Real.pi / (2 * (Real.pi / 2)) = 1 by field_simp [Real.pi_pos.ne'], Real.log_one]

private lemma strictAntiOn_gA : StrictAntiOn gA (Ioo 0 (Real.pi / 2)) := by
  have hsub : Ioo 0 (Real.pi / 2) ⊆ Ioo 0 Real.pi := fun x hx ↦
    ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩
  have hpi2_mem : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
  have hanti_ratio : StrictAntiOn (fun x ↦ deriv gA1 x / deriv gA2 x) (Ioo 0 (Real.pi / 2)) := by
    let h : ℝ → ℝ := fun x ↦ (-x * Real.cos x + Real.sin x) / (x - Real.sin x)
    have hr_eq : ∀ x ∈ Ioo 0 (Real.pi / 2), deriv gA1 x / deriv gA2 x = h x := fun x hx ↦ by
      rw [(hasDerivAt_gA1 (hsub hx)).deriv, (hasDerivAt_gA2 hx.1).deriv, sincNumer₁_eq]
      dsimp only [h]; field_simp [hx.1.ne', (sub_pos.mpr (Real.sin_lt hx.1)).ne']; ring
    have hh_deriv : ∀ x ∈ Ioo 0 (Real.pi / 2),
        HasDerivAt h ((x * Real.cos x + Real.cos x * Real.sin x +
          x ^ 2 * Real.sin x - Real.sin x - x) / (x - Real.sin x) ^ 2) x := fun x hx ↦ by
      have hxsin_ne : (x - Real.sin x) ≠ 0 := (sub_pos.mpr (Real.sin_lt hx.1)).ne'
      have hnum : HasDerivAt (fun t ↦ -t * Real.cos t + Real.sin t) (x * Real.sin x) x :=
        (((hasDerivAt_neg x).mul (Real.hasDerivAt_cos x)).add
          (Real.hasDerivAt_sin x)).congr_deriv (by ring)
      refine (hnum.div ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)) hxsin_ne).congr_deriv ?_
      simp only [Pi.sub_apply]; field_simp [hxsin_ne]
      linear_combination -x * Real.sin_sq_add_cos_sq x
    have hh_anti : StrictAntiOn h (Ioo 0 (Real.pi / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2))
        (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
      rw [interior_Ioo] at hx; rw [(hh_deriv x hx).deriv]
      exact div_neg_of_neg_of_pos (h1_MTP_neg hx) (sq_pos_of_pos (sub_pos.mpr (Real.sin_lt hx.1)))
    exact fun x hx y hy hxy ↦ by dsimp only; rw [hr_eq x hx, hr_eq y hy]; exact hh_anti hx hy hxy
  exact strictAntiOn_div_of_tendsto_right
    (fun x hx ↦ (hasDerivAt_gA1 (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_gA2 hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_gA1 (hsub hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hasDerivAt_gA2 hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hasDerivAt_gA2 hx.1).deriv]; exact neg_ne_zero.mpr (inv_ne_zero hx.1.ne'))
    (gA1_pi_div_two ▸ (hasDerivAt_gA1 hpi2_mem).continuousAt.continuousWithinAt)
    (gA2_pi_div_two ▸ (hasDerivAt_gA2 Real.pi_div_two_pos).continuousAt.continuousWithinAt)
    hanti_ratio

private lemma tendsto_gA_right : Tendsto gA (𝓝[<] (Real.pi / 2)) (𝓝 q1A) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpi2_ne : Real.pi - 2 ≠ 0 := by linarith [Real.pi_gt_three]
  have hf1_at : HasDerivAt gA1 (-4 / (Real.pi * (Real.pi - 2))) (Real.pi / 2) := by
    refine (hasDerivAt_gA1 ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩).congr_deriv ?_
    rw [sincNumer₁_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
    field_simp [hpi_ne, hpi2_ne]; ring
  have hf2_at : HasDerivAt gA2 (-2 / Real.pi) (Real.pi / 2) :=
    (hasDerivAt_gA2 Real.pi_div_two_pos).congr_deriv (by field_simp [hpi_ne])
  have hs1 := ((hasDerivAt_iff_tendsto_slope.mp hf1_at).mono_left
    (nhdsWithin_mono _ fun _ (h : _ ∈ Iio _) ↦ ne_of_lt h)).congr fun _ ↦ by rw [slope_def_field]
  have hs2 := ((hasDerivAt_iff_tendsto_slope.mp hf2_at).mono_left
    (nhdsWithin_mono _ fun _ (h : _ ∈ Iio _) ↦ ne_of_lt h)).congr fun _ ↦ by rw [slope_def_field]
  have hdiv := hs1.div hs2 (div_ne_zero (by norm_num) hpi_ne)
  rw [show (-4 / (Real.pi * (Real.pi - 2))) / (-2 / Real.pi) = q1A by
    rw [q1A_def]; field_simp [hpi_ne, hpi2_ne]; ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < Real.pi / 2)
  dsimp only [gA]
  simp only [Pi.div_apply, gA1_pi_div_two, gA2_pi_div_two, sub_zero]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hx.ne) (gA1 x) (gA2 x)

private lemma tendsto_gA_left : Tendsto gA (𝓝[>] 0) (𝓝 q2A) := by
  let u : ℝ → ℝ := fun x ↦ 6 * (x - Real.sin x) / x ^ 3
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 1) := by
    have hlow : Tendsto (fun x : ℝ ↦ 1 - x ^ 2 / 20) (𝓝[>] 0) (𝓝 1) := by
      have ht := (((continuous_const (y := (1 : ℝ))).sub
        ((continuous_pow 2).div_const (20 : ℝ))).continuousAt (x := (0 : ℝ))).tendsto
      simp only [Pi.sub_apply] at ht; norm_num at ht; exact ht.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      dsimp only [u]; rw [le_div_iff₀ (pow_pos hx 3)]; nlinarith [sin_lt_maclaurin5 hx]
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have h2 := sinPoly_even_lt_sin 0 hx
      rw [show 2 * 0 + 2 = 1 + 1 by rfl, sinPoly_succ, show (1 : ℕ) = 0 + 1 by rfl,
        sinPoly_succ, sinPoly_zero] at h2
      norm_num at h2; dsimp only [u]; rw [div_le_one (pow_pos hx 3)]; linarith
  have hlog_u : Tendsto (fun x ↦ Real.log (u x)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hu_tend
    rwa [Real.log_one] at h
  have hlog_neg_inv : Tendsto (fun x ↦ (-Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ (fun _ h ↦ h.ne'))))
  have hnum_tend : Tendsto (fun x ↦ (Real.log (6 * (Real.pi - 2) / Real.pi) -
      Real.log (u x)) * (-Real.log x)⁻¹ + 2) (𝓝[>] 0) (𝓝 2) := by
    simpa using (((tendsto_const_nhds (x := Real.log (6 * (Real.pi - 2) / Real.pi))).sub
      hlog_u).mul hlog_neg_inv).add (tendsto_const_nhds (x := (2 : ℝ)))
  have hden_tend : Tendsto (fun x ↦ Real.log (Real.pi / 2) * (-Real.log x)⁻¹ + 1)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := Real.log (Real.pi / 2))).mul hlog_neg_inv).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv_pi : Tendsto ((fun x ↦ (Real.log (6 * (Real.pi - 2) / Real.pi) - Real.log (u x)) *
      (-Real.log x)⁻¹ + 2) / fun x ↦ Real.log (Real.pi / 2) * (-Real.log x)⁻¹ + 1)
      (𝓝[>] 0) (𝓝 2) := by
    simpa only [div_one] using hnum_tend.div hden_tend one_ne_zero
  have halg : ∀ A B L : ℝ, L ≠ 0 →
      (A * (-L)⁻¹ + 2) / (B * (-L)⁻¹ + 1) = (A - 2 * L) / (B - L) := fun A B L hL ↦ by
    have hneg : -L ≠ 0 := neg_ne_zero.mpr hL
    rw [show A * (-L)⁻¹ + 2 = (A - 2 * L) / (-L) by field_simp [hneg]; ring,
      show B * (-L)⁻¹ + 1 = (B - L) / (-L) by field_simp [hneg]; ring,
      div_div_div_cancel_right₀ hneg]
  rw [q2A_def]
  refine (hdiv_pi.congr fun x ↦ Pi.div_apply _ _ x).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
  have hlogx_ne : Real.log x ≠ 0 := (Real.log_neg hx.1 hx.2).ne
  have hpi2_pos : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hxsin_pos : 0 < x - Real.sin x := sub_pos.mpr (Real.sin_lt hx.1)
  have hu_pos : 0 < u x := div_pos (mul_pos (by norm_num) hxsin_pos) (pow_pos hx.1 3)
  have harg1 : x * (Real.pi - 2) / (Real.pi * (x - Real.sin x)) =
      (6 * (Real.pi - 2) / Real.pi) / (u x * x ^ 2) := by
    dsimp only [u]; field_simp [hx.1.ne', Real.pi_pos.ne', hxsin_pos.ne']
  dsimp only [gA, gA1, gA2]
  rw [harg1, show Real.pi / (2 * x) = (Real.pi / 2) / x by ring,
    Real.log_div (by positivity) (mul_pos hu_pos (sq_pos_of_pos hx.1)).ne',
    Real.log_mul hu_pos.ne' (sq_pos_of_pos hx.1).ne', Real.log_pow, Nat.cast_ofNat,
    Real.log_div Real.pi_div_two_pos.ne' hx.1.ne', halg _ _ _ hlogx_ne]
  ring

/-! ### Lower and Upper Bounds and Threshold Sharpness -/

private lemma q1A_lt_gA_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) : q1A < gA x := by
  let y := (x + Real.pi / 2) / 2
  have hy : y ∈ Ioo 0 (Real.pi / 2) := by
    dsimp only [y]; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hle : q1A ≤ gA y := by
    refine le_of_tendsto tendsto_gA_right ?_
    filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
    exact (strictAntiOn_gA hy ⟨hy.1.trans hz.1, hz.2⟩ hz.1).le
  exact hle.trans_lt (strictAntiOn_gA hx hy (by dsimp only [y]; linarith [hx.2]))

private lemma gA_lt_q2A_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) : gA x < q2A := by
  let y := x / 2
  have hy : y ∈ Ioo 0 (Real.pi / 2) := by
    dsimp only [y]; exact ⟨half_pos hx.1, by linarith [hx.1, hx.2]⟩
  have hle : gA y ≤ q2A := by
    refine ge_of_tendsto tendsto_gA_left ?_
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    exact (strictAntiOn_gA ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2).le
  exact (strictAntiOn_gA hy hx (half_lt_self hx.1)).trans_le hle

/-- For every `q ∈ (0, q₁]` and `x ∈ (0, π / 2)`, `0 < φ_{A(q₁), q₁}(x) ≤ φ_{A(q), q}(x)`. -/
theorem statementA_part_i {q x : ℝ} (hq : q ∈ Ioc 0 q1A) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < jordanPhiA q1A x ∧ jordanPhiA q1A x ≤ jordanPhiA q x := by
  refine ⟨(gA_sign_iff hx).1.mpr (q1A_lt_gA_of_mem_Ioo hx), ?_⟩
  rcases hq.2.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact ((decreasinglyStratifiedOn_iff.mp jordanPhiA_decreasinglyStratified x hx
      q hq.1 q1A q1A_pos).mp hlt).le

/-- Explicit lower-bound chain for `Real.sinc x` on `(0, π / 2)` when `q ∈ (0, q₁]`. -/
theorem statementA_part_i_sinc {q x : ℝ} (hq : q ∈ Ioc 0 q1A) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    2 / Real.pi + coeffA q * (Real.pi ^ q - (2 * x) ^ q) ≤
      2 / Real.pi + coeffA q1A * (Real.pi ^ q1A - (2 * x) ^ q1A) ∧
    2 / Real.pi + coeffA q1A * (Real.pi ^ q1A - (2 * x) ^ q1A) < Real.sinc x := by
  have h := statementA_part_i hq hx
  simp only [jordanPhiA_apply] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Sharpness of `q₁`: for every `q > q₁`, there exists `x ∈ (0, π / 2)` with
`φ_{A(q), q}(x) < 0`. -/
theorem statementA_q1_best {q : ℝ} (hq : q1A < q) :
    ∃ x ∈ Ioo 0 (Real.pi / 2), jordanPhiA q x < 0 := by
  obtain ⟨x, hx, hgx⟩ := Filter.Eventually.exists
    (Filter.inter_mem (Ioo_mem_nhdsLT Real.pi_div_two_pos) (tendsto_gA_right (Iio_mem_nhds hq)))
  exact ⟨x, hx, (gA_sign_iff hx).2.2.mpr hgx⟩

/-- For every `q ∈ [q₂, ∞)` and `x ∈ (0, π / 2)`, `φ_{A(q), q}(x) ≤ φ_{A(q₂), q₂}(x) < 0`. -/
theorem statementA_part_iii {q x : ℝ} (hq : q ∈ Ici q2A) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    jordanPhiA q x ≤ jordanPhiA q2A x ∧ jordanPhiA q2A x < 0 := by
  refine ⟨?_, (gA_sign_iff hx).2.2.mpr (gA_lt_q2A_of_mem_Ioo hx)⟩
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact le_rfl
  · exact ((decreasinglyStratifiedOn_iff.mp jordanPhiA_decreasinglyStratified x hx
      q2A q2A_pos q (q2A_pos.trans hlt)).mp hlt).le

/-- Explicit upper-bound chain for `Real.sinc x` on `(0, π / 2)` when `q ∈ [q₂, ∞)`. -/
theorem statementA_part_iii_sinc {q x : ℝ} (hq : q ∈ Ici q2A) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.sinc x < 2 / Real.pi + coeffA q2A * (Real.pi ^ q2A - (2 * x) ^ q2A) ∧
    2 / Real.pi + coeffA q2A * (Real.pi ^ q2A - (2 * x) ^ q2A) ≤
      2 / Real.pi + coeffA q * (Real.pi ^ q - (2 * x) ^ q) := by
  have h := statementA_part_iii hq hx
  simp only [jordanPhiA_apply] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Sharpness of `q₂`: for every `q < q₂`, there exists `x ∈ (0, π / 2)` with
`φ_{A(q), q}(x) > 0`. -/
theorem statementA_q2_best {q : ℝ} (hq : q < q2A) :
    ∃ x ∈ Ioo 0 (Real.pi / 2), 0 < jordanPhiA q x := by
  obtain ⟨x, hx, hgx⟩ := Filter.Eventually.exists
    (Filter.inter_mem (Ioo_mem_nhdsGT Real.pi_div_two_pos) (tendsto_gA_left (Ioi_mem_nhds hq)))
  exact ⟨x, hx, (gA_sign_iff hx).1.mpr hgx⟩

/-! ### Higher Derivatives and Monotonicity Profile -/

private lemma exists_zero_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ c ∈ Ioo a b, f c = 0 ∧ (∀ x ∈ Ico a c, f x < 0) ∧ (∀ x ∈ Ioc c b, 0 < f x) ∧
      (∀ x ∈ Icc a b, f x = 0 → x = c) := by
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
  have hca : a < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hcb : c < b := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  refine ⟨c, ⟨hca, hcb⟩, hfc, fun x hx ↦ hfc ▸ hmono ⟨hx.1, hx.2.le.trans hcb.le⟩ hc hx.2,
    fun x hx ↦ hfc ▸ hmono hc ⟨hca.le.trans hx.1.le, hx.2⟩ hx.1, fun x hx hfx ↦ ?_⟩
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · exact ((hfc ▸ hmono hx hc hlt).ne hfx).elim
  · rfl
  · exact ((hfc ▸ hmono hc hx hgt).ne' hfx).elim

private lemma exists_zero_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b))
    (ha : 0 < f a) (hb : f b < 0) :
    ∃ c ∈ Ioo a b, f c = 0 ∧ (∀ x ∈ Ico a c, 0 < f x) ∧ (∀ x ∈ Ioc c b, f x < 0) ∧
      (∀ x ∈ Icc a b, f x = 0 → x = c) := by
  obtain ⟨c, hc, hfc, hlt, hgt, huniq⟩ := exists_zero_of_strictMonoOn hab hcont.neg
    (fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy)) (neg_neg_of_pos ha) (neg_pos_of_neg hb)
  exact ⟨c, hc, neg_eq_zero.mp hfc, fun x hx ↦ neg_lt_zero.mp (hlt x hx),
    fun x hx ↦ neg_pos.mp (hgt x hx), fun x hx hfx ↦ huniq x hx (neg_eq_zero.mpr hfx)⟩

/-- First-derivative power coefficient `f₁(q) = π ^ (-q - 1) * 2 ^ q * q * (π - 2)` of
`φ_{A(q), q}`. -/
noncomputable def f1A (q : ℝ) : ℝ :=
  Real.pi ^ (-q - 1) * (2 : ℝ) ^ q * q * (Real.pi - 2)

theorem f1A_def : f1A = fun q ↦ Real.pi ^ (-q - 1) * (2 : ℝ) ^ q * q * (Real.pi - 2) := by
  ext q; rw [f1A]

@[simp]
theorem f1A_apply (q : ℝ) :
    f1A q = Real.pi ^ (-q - 1) * (2 : ℝ) ^ q * q * (Real.pi - 2) := by
  rw [f1A]

private noncomputable def f2A (q : ℝ) : ℝ := (q - 1) * f1A q
private noncomputable def f3A (q : ℝ) : ℝ := (q - 2) * f2A q
private noncomputable def f4A (q : ℝ) : ℝ := (q - 3) * f3A q

/-- First spatial derivative expression `deriv Real.sinc x + f₁(q) * x ^ (q - 1)` for
`φ_{A(q), q}` on `(0, ∞)`. -/
noncomputable def phiAD1 (q x : ℝ) : ℝ := deriv Real.sinc x + f1A q * x ^ (q - 1)

theorem phiAD1_def (q : ℝ) : phiAD1 q = fun x ↦ deriv Real.sinc x + f1A q * x ^ (q - 1) := by
  ext x; rw [phiAD1]

@[simp]
theorem phiAD1_apply (q x : ℝ) : phiAD1 q x = deriv Real.sinc x + f1A q * x ^ (q - 1) := by
  rw [phiAD1]

private noncomputable def phiAD2 (q x : ℝ) : ℝ :=
  iteratedDeriv 2 Real.sinc x + f2A q * x ^ (q - 2)
private noncomputable def phiAD3 (q x : ℝ) : ℝ :=
  iteratedDeriv 3 Real.sinc x + f3A q * x ^ (q - 3)
private noncomputable def phiAD4 (q x : ℝ) : ℝ :=
  iteratedDeriv 4 Real.sinc x + f4A q * x ^ (q - 4)

/-- Quotient form of `f₁(q) * x ^ (q - 1)` for `x > 0`. -/
theorem f1A_mul_rpow_eq {q x : ℝ} (hx : 0 < x) :
    f1A q * x ^ (q - 1) = q * (Real.pi - 2) / 2 * (2 * x / Real.pi) ^ (q + 1) / x ^ 2 := by
  rw [f1A_apply]
  have hpi := Real.pi_pos
  have hxq : x ^ (q + 1) = x ^ (q - 1) * x ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; ring
  rw [Real.div_rpow (by positivity) hpi.le (q + 1), Real.mul_rpow zero_le_two hx.le,
    (Real.rpow_add two_pos q 1).trans (by rw [Real.rpow_one]), hxq,
    show -q - 1 = -(q + 1) by ring, Real.rpow_neg hpi.le]
  field_simp [(Real.rpow_pos_of_pos hpi (q + 1)).ne', hx.ne']

/-- First derivative of `jordanPhiA q` on `(0, ∞)` equals `phiAD1 q x`. -/
theorem hasDerivAt_jordanPhiA_phiAD1 {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (jordanPhiA q) (phiAD1 q x) x := by
  refine (hasDerivAt_jordanPhiA_x hx).congr_deriv ?_
  rw [phiAD1_apply, deriv_sinc_of_ne_zero hx.ne', f1A_mul_rpow_eq hx]; ring

private lemma hasDerivAt_phiAD1 {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiAD1 q) (phiAD2 q x) x := by
  rw [phiAD1_def]
  refine ((hasDerivAt_deriv_sinc_of_ne_zero hx.ne').add
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (f1A q))).congr_deriv ?_
  dsimp only [phiAD2, f2A]
  rw [iteratedDeriv_two_sinc_of_ne_zero hx.ne', show q - 1 - 1 = q - 2 by ring]
  ring

/-- Continuity of `phiAD1 q` on `(0, ∞)`. -/
theorem continuousOn_phiAD1 (q : ℝ) : ContinuousOn (phiAD1 q) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_phiAD1 hx).continuousAt.continuousWithinAt

private lemma hasDerivAt_phiAD2 {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiAD2 q) (phiAD3 q x) x := by
  refine ((hasDerivAt_iteratedDeriv_two_sinc_of_ne_zero hx.ne').add
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (f2A q))).congr_deriv ?_
  dsimp only [phiAD3, f3A]
  rw [iteratedDeriv_three_sinc_of_ne_zero hx.ne', show q - 2 - 1 = q - 3 by ring]
  ring

private lemma hasDerivAt_phiAD3 {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiAD3 q) (phiAD4 q x) x := by
  refine ((hasDerivAt_iteratedDeriv_three_sinc_of_ne_zero hx.ne').add
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (f3A q))).congr_deriv ?_
  dsimp only [phiAD4, f4A]
  rw [iteratedDeriv_four_sinc_of_ne_zero hx.ne', show q - 3 - 1 = q - 4 by ring]
  ring

/-- Positivity `0 < f₁(q)` when `0 < q`. -/
theorem f1A_pos {q : ℝ} (hq : 0 < q) : 0 < f1A q := by
  rw [f1A_apply]
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.rpow_pos_of_pos two_pos _)) hq) (by linarith [Real.pi_gt_three])

private lemma phiAD4_pos {q x : ℝ} (hq : q ∈ Icc q1A q2A) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < phiAD4 q x := by
  have hf4_nn : 0 ≤ f4A q := by
    dsimp only [f4A, f3A, f2A]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hq.2, q2A_def])
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hq.2, q2A_def])
        (mul_pos (by linarith [hq.1, q1A_gt]) (f1A_pos (q1A_pos.trans_le hq.1))).le)
  dsimp only [phiAD4]; rw [iteratedDeriv_four_sinc_of_ne_zero hx.1.ne']
  exact add_pos_of_pos_of_nonneg (div_pos (sincNumer₄_pos_of_mem_Ioo hx) (pow_pos hx.1 5))
    (mul_nonneg hf4_nn (Real.rpow_nonneg hx.1.le _))

private lemma two_mul_pi_div_two_div_pi : 2 * (Real.pi / 2) / Real.pi = 1 := by
  field_simp [Real.pi_pos.ne']

private lemma phiAD3_pi_div_two_pos {q : ℝ} (hq : q ∈ Icc q1A q2A) :
    0 < phiAD3 q (Real.pi / 2) := by
  have hpi2_pos : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hpow : f3A q * (Real.pi / 2) ^ (q - 3) =
      (q - 2) * (q - 1) * q * (Real.pi - 2) / 2 / (Real.pi / 2) ^ 4 := by
    dsimp only [f3A, f2A]
    have h2 : (2 * (Real.pi / 2) / Real.pi) ^ (q + 1) = 1 := by
      rw [two_mul_pi_div_two_div_pi, Real.one_rpow]
    have hxp : (Real.pi / 2) ^ (q - 3) = (Real.pi / 2) ^ (q - 1) / (Real.pi / 2) ^ 2 := by
      rw [← Real.rpow_natCast (Real.pi / 2) 2, ← Real.rpow_sub Real.pi_div_two_pos]; congr 1; ring
    rw [hxp, show (q - 2) * ((q - 1) * f1A q) * ((Real.pi / 2) ^ (q - 1) / (Real.pi / 2) ^ 2) =
      (q - 2) * (q - 1) * (f1A q * (Real.pi / 2) ^ (q - 1)) / (Real.pi / 2) ^ 2 by ring,
      f1A_mul_rpow_eq Real.pi_div_two_pos, h2]; ring
  have hcub : (q1A - 2) * (q1A - 1) * q1A ≤ (q - 2) * (q - 1) * q := by
    have hq1 := hq.1; have hq2 : q ≤ 2 := hq.2; have hq1_gt := q1A_gt
    rw [← sub_nonneg, show (q - 2) * (q - 1) * q - (q1A - 2) * (q1A - 1) * q1A =
      (q - q1A) * (q ^ 2 + (q1A - 3) * q + (q1A ^ 2 - 3 * q1A + 2)) by ring]
    exact mul_nonneg (sub_nonneg.mpr hq1) (by nlinarith)
  have hq1_mul : (q1A - 2) * (q1A - 1) * q1A * (Real.pi - 2) / 2 = (q1A - 2) * (q1A - 1) := by
    rw [q1A_def]; field_simp [hpi2_pos.ne']
  have hnum_q1 : 0 < (q1A - 2) * (q1A - 1) + (3 * Real.pi ^ 2 / 4 - 6) := by
    have := Real.pi_gt_d6; have := Real.pi_lt_d6; have := q1A_gt; have := q1A_lt; nlinarith
  dsimp only [phiAD3]
  have hs3 : sincNumer₃ (Real.pi / 2) = 3 * Real.pi ^ 2 / 4 - 6 := by
    rw [sincNumer₃_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [iteratedDeriv_three_sinc_of_ne_zero Real.pi_div_two_pos.ne', hs3, hpow, ← add_div]
  refine div_pos ?_ (pow_pos Real.pi_div_two_pos 4)
  have hmul : (q1A - 2) * (q1A - 1) * q1A * (Real.pi - 2) / 2 ≤
      (q - 2) * (q - 1) * q * (Real.pi - 2) / 2 := by nlinarith
  linarith

private lemma phiAD2_pi_div_two_pos {q : ℝ} (hq : q1A ≤ q) : 0 < phiAD2 q (Real.pi / 2) := by
  have hpi2_pos : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hpow : f2A q * (Real.pi / 2) ^ (q - 2) =
      (q - 1) * q * (Real.pi - 2) / 2 / (Real.pi / 2) ^ 3 := by
    dsimp only [f2A]
    have h2 : (2 * (Real.pi / 2) / Real.pi) ^ (q + 1) = 1 := by
      rw [two_mul_pi_div_two_div_pi, Real.one_rpow]
    have hxp : (Real.pi / 2) ^ (q - 2) = (Real.pi / 2) ^ (q - 1) / (Real.pi / 2) := by
      rw [← Real.rpow_sub_one Real.pi_div_two_pos.ne']; congr 1; ring
    rw [hxp, show (q - 1) * f1A q * ((Real.pi / 2) ^ (q - 1) / (Real.pi / 2)) =
      (q - 1) * (f1A q * (Real.pi / 2) ^ (q - 1)) / (Real.pi / 2) by ring,
      f1A_mul_rpow_eq Real.pi_div_two_pos, h2]; ring
  have h1 : 1 < q1A := lt_trans (by norm_num) q1A_gt
  have hquad : (q1A - 1) * q1A ≤ (q - 1) * q := by nlinarith
  have hq1_mul : (q1A - 1) * q1A * (Real.pi - 2) / 2 = q1A - 1 := by
    rw [q1A_def]; field_simp [hpi2_pos.ne']
  have hlt : Real.pi ^ 2 / 4 - 1 < q1A := by
    rw [q1A_def]; exact pi_sq_div_four_sub_one_lt_two_div_pi_sub_two
  dsimp only [phiAD2]
  have hs2 : sincNumer₂ (Real.pi / 2) = -(Real.pi ^ 2 / 4 - 2) := by
    rw [sincNumer₂_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [iteratedDeriv_two_sinc_of_ne_zero Real.pi_div_two_pos.ne', hs2, hpow, ← add_div]
  refine div_pos ?_ (pow_pos Real.pi_div_two_pos 3)
  have hmul : (q1A - 1) * q1A * (Real.pi - 2) / 2 ≤ (q - 1) * q * (Real.pi - 2) / 2 := by
    nlinarith
  linarith

private lemma phiAD1_pi_div_two_eq {q : ℝ} :
    phiAD1 q (Real.pi / 2) = 2 * (q * (Real.pi - 2) - 2) / Real.pi ^ 2 := by
  rw [phiAD1_apply, deriv_sinc_of_ne_zero Real.pi_div_two_pos.ne',
    f1A_mul_rpow_eq Real.pi_div_two_pos, two_mul_pi_div_two_div_pi, Real.one_rpow,
    sincNumer₁_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
  field_simp [Real.pi_pos.ne']; ring

private lemma phiAD1_pi_div_two_pos {q : ℝ} (hq : q1A < q) : 0 < phiAD1 q (Real.pi / 2) := by
  rw [phiAD1_pi_div_two_eq]
  rw [q1A_def, div_lt_iff₀ (by linarith [Real.pi_gt_three])] at hq
  exact div_pos (by linarith) (sq_pos_of_pos Real.pi_pos)

private lemma phiAD1_q1A_pi_div_two : phiAD1 q1A (Real.pi / 2) = 0 := by
  rw [phiAD1_pi_div_two_eq, q1A_def]
  have hpi2 : Real.pi - 2 ≠ 0 := by linarith [Real.pi_gt_three]
  field_simp [Real.pi_pos.ne', hpi2]; ring

private lemma phiAD1_pi_div_four_neg {q : ℝ} (hq : q1A ≤ q) : phiAD1 q (Real.pi / 4) < 0 := by
  have hpi4_pos : 0 < Real.pi / 4 := by positivity [Real.pi_pos]
  have hpow : ∀ r : ℝ, f1A r * (Real.pi / 4) ^ (r - 1) =
      r * (Real.pi - 2) / 4 * (2 : ℝ) ^ (-r) / (Real.pi / 4) ^ 2 := fun r ↦ by
    rw [f1A_mul_rpow_eq hpi4_pos,
      show 2 * (Real.pi / 4) / Real.pi = 2⁻¹ by field_simp [Real.pi_pos.ne']; ring,
      Real.inv_rpow zero_le_two, show r + 1 = 1 + r by ring,
      Real.rpow_add two_pos, Real.rpow_one, Real.rpow_neg zero_le_two]; ring
  have hd : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ t * (2 : ℝ) ^ (-t))
      ((2 : ℝ) ^ (-r) * (1 - r * Real.log 2)) r := fun r ↦ by
    refine ((hasDerivAt_id' r).mul
      ((Real.hasStrictDerivAt_const_rpow two_pos (-r)).hasDerivAt.comp r
        (hasDerivAt_neg r))).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have hanti : AntitoneOn (fun r : ℝ ↦ r * (2 : ℝ) ^ (-r)) (Ici q1A) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici q1A)
      (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hd r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
    rw [interior_Ici] at hr; rw [(hd r).deriv]
    have hlog2 : 0.693 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hr_gt : 1.75 < r := (lt_trans (by norm_num) q1A_gt).trans hr
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg zero_le_two _) (by nlinarith)
  have hrpow_bound : (2 : ℝ) ^ (-q1A) < 3 / 10 := by
    have hlt1 : (2 : ℝ) ^ (-q1A) < (2 : ℝ) ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg (lt_trans (by norm_num) q1A_gt))
    have hpow4 : ((10 / 3 : ℝ) ^ (4 : ℕ)) < ((2 : ℝ) ^ (7 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (7 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two]; norm_num
    have hlt_pow := lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg zero_le_two _) hpow4
    have hlt2 : (2 : ℝ) ^ (-(7 / 4 : ℝ)) < 3 / 10 := by
      rw [Real.rpow_neg zero_le_two, inv_lt_iff_one_lt_mul₀ (Real.rpow_pos_of_pos two_pos _)]
      linarith
    exact hlt1.trans hlt2
  have hq2_bound : q * (2 : ℝ) ^ (-q) < 1.75194 * (3 / 10) := by
    have hle := hanti self_mem_Ici hq hq; have hq1_lt := q1A_lt
    have hpos := Real.rpow_pos_of_pos two_pos (-q1A); nlinarith
  have hpi4 : sincNumer₁ (Real.pi / 4) = Real.sqrt 2 / 2 * (Real.pi / 4 - 1) := by
    rw [sincNumer₁_eq, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsqrt2 : 1.414 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  rw [phiAD1_apply, deriv_sinc_of_ne_zero hpi4_pos.ne', hpow, ← add_div, hpi4]
  exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hpi4_pos)

private lemma tendsto_phiAD1_zero {q : ℝ} (hq : 1 < q) :
    Tendsto (phiAD1 q) (𝓝[>] 0) (𝓝 0) := by
  have ht1 : Tendsto (fun x : ℝ ↦ f1A q * x ^ (q - 1)) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((continuous_const (y := f1A q)).continuousAt.mul
      (Real.continuousAt_rpow_const 0 (q - 1) (Or.inr (sub_pos.mpr hq).le))).tendsto
    simp only [Pi.mul_apply, Real.zero_rpow (sub_pos.mpr hq).ne', mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun x : ℝ ↦ deriv Real.sinc x) (𝓝[>] 0) (𝓝 0) := by
    have hlow : Tendsto (fun x : ℝ ↦ -x / 3) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ ↦ -x / 3) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ) / 3)) :=
        (continuous_neg.div_const (3 : ℝ)).tendsto (0 : ℝ)
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [deriv_sinc_of_ne_zero hx.1.ne', le_div_iff₀ (sq_pos_of_pos hx.1)]
      nlinarith [(sincNumer₁_bounds hx.1.le hx.2.le).1]
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with x hx
      rw [deriv_sinc_of_ne_zero hx.1.ne']
      exact div_nonpos_of_nonpos_of_nonneg (sincNumer₁_bounds hx.1.le hx.2.le).2 (sq_nonneg x)
  rw [phiAD1_def]
  simpa using ht2.add ht1

private lemma exists_phiAD3_neg {q : ℝ} (hq : q ∈ Ico q1A q2A) :
    ∃ x ∈ Ioo 0 (Real.pi / 2), phiAD3 q x < 0 := by
  have hf3_neg : f3A q < 0 := by
    dsimp only [f3A, f2A]
    exact mul_neg_of_neg_of_pos (by linarith [hq.2, q2A_def])
      (mul_pos (by linarith [hq.1, q1A_gt]) (f1A_pos (q1A_pos.trans_le hq.1)))
  have hneg_pos : 0 < -f3A q := neg_pos.mpr hf3_neg
  have h3q : 0 < 3 - q := by linarith [hq.2, q2A_def]
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (3 - q)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (3 - q) (Or.inr h3q.le)).tendsto
    rw [Real.zero_rpow h3q.ne'] at ht; exact ht.mono_left nhdsWithin_le_nhds
  obtain ⟨x, hx, hxp⟩ := Filter.Eventually.exists (Filter.inter_mem
    (Ioo_mem_nhdsGT Real.pi_div_two_pos)
    (hpow (Iio_mem_nhds (by positivity : (0 : ℝ) < -f3A q / 2))))
  simp only [Set.mem_preimage, Set.mem_Iio] at hxp
  refine ⟨x, hx, ?_⟩
  have hx_lt2 : x < 2 := hx.2.trans (by linarith [Real.pi_lt_four])
  have hsin_bd : sincNumer₃ x / x ^ 4 ≤ 1 := by
    rw [div_le_one (pow_pos hx.1 4)]
    nlinarith [sincNumer₃_le_pow_five hx.1.le hx.2.le, pow_pos hx.1 4]
  have hinv : -2 / f3A q < (x ^ (3 - q))⁻¹ := by
    have h2pos : 0 < -2 / f3A q := by rw [show -2 / f3A q = 2 / (-f3A q) by ring]; positivity
    rw [lt_inv_comm₀ h2pos (Real.rpow_pos_of_pos hx.1 _)]
    have heq : (-2 / f3A q)⁻¹ = -f3A q / 2 := by field_simp [hf3_neg.ne]
    linarith
  have hmain := mul_lt_mul_of_pos_left hinv hneg_pos
  have heq_main : -f3A q * (-2 / f3A q) = 2 := by field_simp [hf3_neg.ne]
  dsimp only [phiAD3]
  rw [iteratedDeriv_three_sinc_of_ne_zero hx.1.ne',
    show x ^ (q - 3) = (x ^ (3 - q))⁻¹ by rw [← Real.rpow_neg hx.1.le]; congr 1; ring]
  linarith

private lemma exists_phiAD2_pos {q b : ℝ} (hq : q ∈ Ico q1A q2A) (hb : 0 < b) :
    ∃ x ∈ Ioo 0 (min (Real.pi / 2) b), 0 < phiAD2 q x := by
  have hf2_pos : 0 < f2A q := by
    dsimp only [f2A]; exact mul_pos (by linarith [hq.1, q1A_gt]) (f1A_pos (q1A_pos.trans_le hq.1))
  have h2q : 0 < 2 - q := by linarith [hq.2, q2A_def]
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (2 - q)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (2 - q) (Or.inr h2q.le)).tendsto
    rw [Real.zero_rpow h2q.ne'] at ht; exact ht.mono_left nhdsWithin_le_nhds
  obtain ⟨x, hx, hxp⟩ := Filter.Eventually.exists (Filter.inter_mem
    (Ioo_mem_nhdsGT (lt_min Real.pi_div_two_pos hb)) (hpow (Iio_mem_nhds hf2_pos)))
  simp only [Set.mem_preimage, Set.mem_Iio] at hxp
  refine ⟨x, hx, ?_⟩
  have hsin_bd : -1 / 3 ≤ sincNumer₂ x / x ^ 3 := by
    rw [le_div_iff₀ (pow_pos hx.1 3)]
    linarith [(sincNumer₂_bounds hx.1.le (hx.2.trans_le (min_le_left _ _)).le).1]
  have hmain := mul_lt_mul_of_pos_left
    ((inv_lt_inv₀ hf2_pos (Real.rpow_pos_of_pos hx.1 _)).mpr hxp) hf2_pos
  rw [mul_inv_cancel₀ hf2_pos.ne'] at hmain
  dsimp only [phiAD2]
  rw [iteratedDeriv_two_sinc_of_ne_zero hx.1.ne',
    show x ^ (q - 2) = (x ^ (2 - q))⁻¹ by rw [← Real.rpow_neg hx.1.le]; congr 1; ring]
  linarith

private lemma phiAD2_q2_small_neg : ∃ x ∈ Ioo 0 (Real.pi / 2), phiAD2 q2A x < 0 := by
  refine ⟨1 / 10, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩, ?_⟩
  have hpi3 : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by norm_num)
  have hf2 : f2A q2A < 3 / 10 := by
    have heq : f2A q2A = 8 * (Real.pi - 2) / Real.pi ^ 3 := by
      dsimp only [f2A, f1A, q2A]
      rw [show (-2 - 1 : ℝ) = -((3 : ℕ) : ℝ) by ring, Real.rpow_neg Real.pi_pos.le,
        Real.rpow_natCast, Real.rpow_two]; ring
    have := Real.pi_lt_d4; rw [heq, div_lt_iff₀ (pow_pos Real.pi_pos 3)]; nlinarith
  have hbd := (sincNumer₂_bounds (by norm_num) (by linarith [Real.pi_gt_three] :
    (1 / 10 : ℝ) ≤ Real.pi / 2)).2
  have hsin_bd : sincNumer₂ (1 / 10) / (1 / 10) ^ 3 ≤ -1 / 3 + 1 / 1000 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 10) ^ 3)]; linarith
  dsimp only [phiAD2]
  rw [iteratedDeriv_two_sinc_of_ne_zero (by norm_num), q2A_def, sub_self, Real.rpow_zero, mul_one]
  rw [q2A_def] at hf2; linarith

private lemma profile_q1_to_q2 {q : ℝ} (hq : q ∈ Ico q1A q2A) :
    ∃ z₂₁ ∈ Ioo 0 (Real.pi / 2), ∃ z₂₂ ∈ Ioo 0 (Real.pi / 2),
      z₂₁ < z₂₂ ∧
      StrictMonoOn (phiAD1 q) (Ioc 0 z₂₁) ∧
      StrictAntiOn (phiAD1 q) (Icc z₂₁ z₂₂) ∧
      StrictMonoOn (phiAD1 q) (Icc z₂₂ (Real.pi / 2)) ∧
      (∀ x ∈ Ioc 0 z₂₁, 0 < phiAD1 q x) ∧
      phiAD1 q z₂₂ < 0 := by
  have hq_cc : q ∈ Icc q1A q2A := ⟨hq.1, hq.2.le⟩
  have h3_mono : StrictMonoOn (phiAD3 q) (Ioc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.pi / 2))
      (fun x hx ↦ (hasDerivAt_phiAD3 hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hasDerivAt_phiAD3 hx.1).deriv]; exact phiAD4_pos hq_cc hx
  obtain ⟨a₃, ha₃, ha₃_neg⟩ := exists_phiAD3_neg hq
  obtain ⟨z₃, hz₃, _, hz₃_neg, hz₃_pos, _⟩ := exists_zero_of_strictMonoOn ha₃.2
    (fun x hx ↦ (hasDerivAt_phiAD3 (ha₃.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (h3_mono.mono fun x hx ↦ ⟨ha₃.1.trans_le hx.1, hx.2⟩) ha₃_neg (phiAD3_pi_div_two_pos hq_cc)
  have hz₃_mem : z₃ ∈ Ioo 0 (Real.pi / 2) := ⟨ha₃.1.trans hz₃.1, hz₃.2⟩
  have h2_anti : StrictAntiOn (phiAD2 q) (Ioc 0 z₃) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 z₃)
      (fun x hx ↦ (hasDerivAt_phiAD2 hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hasDerivAt_phiAD2 hx.1).deriv]
    rcases lt_or_ge x a₃ with hxa | hax
    · linarith [h3_mono ⟨hx.1, hx.2.le.trans hz₃_mem.2.le⟩ ⟨ha₃.1, ha₃.2.le⟩ hxa]
    · exact hz₃_neg x ⟨hax, hx.2⟩
  have h2_mono : StrictMonoOn (phiAD2 q) (Icc z₃ (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc z₃ (Real.pi / 2))
      (fun x hx ↦ (hasDerivAt_phiAD2 (hz₃_mem.1.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_phiAD2 (hz₃_mem.1.trans hx.1)).deriv]
    exact hz₃_pos x ⟨hx.1, hx.2.le⟩
  have h1_lt : 1 < q := (lt_trans (by norm_num) q1A_gt).trans_le hq.1
  have hz₂_neg : phiAD2 q z₃ < 0 := by
    by_contra hge; push Not at hge
    have h1_mono : MonotoneOn (phiAD1 q) (Ioo 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (Real.pi / 2))
        (fun x hx ↦ (hasDerivAt_phiAD1 hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hasDerivAt_phiAD1
          (by rw [interior_Ioo] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ioo] at hx; rw [(hasDerivAt_phiAD1 hx.1).deriv]
      rcases le_total x z₃ with hle | hge'
      · exact hge.trans (h2_anti.antitoneOn ⟨hx.1, hle⟩ ⟨hz₃_mem.1, le_rfl⟩ hle)
      · exact hge.trans (h2_mono.monotoneOn ⟨le_rfl, hz₃_mem.2.le⟩ ⟨hge', hx.2.le⟩ hge')
    have hpi4_mem : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) :=
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hle0 : 0 ≤ phiAD1 q (Real.pi / 4) := by
      refine le_of_tendsto (tendsto_phiAD1_zero h1_lt) ?_
      filter_upwards [Ioo_mem_nhdsGT hpi4_mem.1] with t ht
      exact h1_mono ⟨ht.1, ht.2.trans hpi4_mem.2⟩ hpi4_mem ht.2.le
    linarith [phiAD1_pi_div_four_neg hq.1]
  obtain ⟨a₂, ha₂, ha₂_pos⟩ := exists_phiAD2_pos hq hz₃_mem.1
  have ha₂_lt : a₂ < z₃ := ha₂.2.trans_le (min_le_right _ _)
  obtain ⟨z₂₁, hz₂₁, _, hz₂₁_pos, hz₂₁_neg, _⟩ := exists_zero_of_strictAntiOn ha₂_lt
    (fun x hx ↦ (hasDerivAt_phiAD2 (ha₂.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (h2_anti.mono fun x hx ↦ ⟨ha₂.1.trans_le hx.1, hx.2⟩) ha₂_pos hz₂_neg
  obtain ⟨z₂₂, hz₂₂, _, hz₂₂_neg, hz₂₂_pos, _⟩ := exists_zero_of_strictMonoOn hz₃_mem.2
    (fun x hx ↦ (hasDerivAt_phiAD2 (hz₃_mem.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    h2_mono hz₂_neg (phiAD2_pi_div_two_pos hq.1)
  have hz₂₁_mem : z₂₁ ∈ Ioo 0 (Real.pi / 2) := ⟨ha₂.1.trans hz₂₁.1, hz₂₁.2.trans hz₃_mem.2⟩
  have hz₂₂_mem : z₂₂ ∈ Ioo 0 (Real.pi / 2) := ⟨hz₃_mem.1.trans hz₂₂.1, hz₂₂.2⟩
  have hz_lt : z₂₁ < z₂₂ := hz₂₁.2.trans hz₂₂.1
  have h1_mono1 : StrictMonoOn (phiAD1 q) (Ioc 0 z₂₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 z₂₁)
      (fun x hx ↦ (hasDerivAt_phiAD1 hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hasDerivAt_phiAD1 hx.1).deriv]
    rcases lt_or_ge x a₂ with hxa | hax
    · linarith [h2_anti ⟨hx.1, hx.2.le.trans hz₂₁.2.le⟩ ⟨ha₂.1, ha₂_lt.le⟩ hxa]
    · exact hz₂₁_pos x ⟨hax, hx.2⟩
  have h1_anti : StrictAntiOn (phiAD1 q) (Icc z₂₁ z₂₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc z₂₁ z₂₂)
      (fun x hx ↦ (hasDerivAt_phiAD1 (hz₂₁_mem.1.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_phiAD1 (hz₂₁_mem.1.trans hx.1)).deriv]
    rcases lt_trichotomy x z₃ with hlt | rfl | hgt
    · exact hz₂₁_neg x ⟨hx.1, hlt.le⟩
    · exact hz₂_neg
    · exact hz₂₂_neg x ⟨hgt.le, hx.2⟩
  have h1_mono2 : StrictMonoOn (phiAD1 q) (Icc z₂₂ (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc z₂₂ (Real.pi / 2))
      (fun x hx ↦ (hasDerivAt_phiAD1 (hz₂₂_mem.1.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_phiAD1 (hz₂₂_mem.1.trans hx.1)).deriv]
    exact hz₂₂_pos x ⟨hx.1, hx.2.le⟩
  have h1_pos1 : ∀ x ∈ Ioc 0 z₂₁, 0 < phiAD1 q x := fun x hx ↦ by
    let y := x / 2
    have hy : y ∈ Ioc 0 z₂₁ := by dsimp only [y]; exact ⟨half_pos hx.1, by linarith [hx.1, hx.2]⟩
    have h0 : 0 ≤ phiAD1 q y := by
      refine le_of_tendsto (tendsto_phiAD1_zero h1_lt) ?_
      filter_upwards [Ioo_mem_nhdsGT hy.1] with t ht
      exact (h1_mono1 ⟨ht.1, ht.2.le.trans hy.2⟩ hy ht.2).le
    exact h0.trans_lt (h1_mono1 hy hx (half_lt_self hx.1))
  have h1_z22_neg : phiAD1 q z₂₂ < 0 := by
    have hpi4 := phiAD1_pi_div_four_neg hq.1
    rcases le_or_gt (Real.pi / 4) z₂₂ with hle | hgt
    · have hpi4_gt : z₂₁ < Real.pi / 4 := by
        by_contra hle2; push Not at hle2
        linarith [h1_pos1 (Real.pi / 4) ⟨by positivity [Real.pi_pos], hle2⟩]
      rcases hle.eq_or_lt with h_eq | hlt
      · rwa [← h_eq]
      · exact (h1_anti ⟨hpi4_gt.le, hle⟩ ⟨hz_lt.le, le_rfl⟩ hlt).trans hpi4
    · exact (h1_mono2 ⟨le_rfl, hz₂₂_mem.2.le⟩ ⟨hgt.le, by linarith [Real.pi_pos]⟩ hgt).trans hpi4
  exact ⟨z₂₁, hz₂₁_mem, z₂₂, hz₂₂_mem, hz_lt, h1_mono1, h1_anti, h1_mono2, h1_pos1, h1_z22_neg⟩

private lemma isLocalMax_iff_on_Ioo {f : ℝ → ℝ} {a b m : ℝ} (hm : m ∈ Ioo a b)
    (hinc : StrictMonoOn f (Icc a m)) (hdec : StrictAntiOn f (Icc m b))
    (hcrit : ∀ x ∈ Ioo a b, deriv f x = 0 ↔ x = m) :
    (∀ x ∈ Ioo a b, IsLocalMax f x ↔ x = m) ∧ (∀ x ∈ Ioo a b, ¬ IsLocalMin f x) := by
  refine ⟨fun x hx ↦ ⟨fun hmax ↦ (hcrit x hx).mp hmax.deriv_eq_zero, ?_⟩, fun x hx hmin ↦ ?_⟩
  · rintro rfl
    refine Filter.mem_of_superset (Ioo_mem_nhds hm.1 hm.2) fun y hy ↦ ?_
    rcases le_or_gt y x with hle | hgt
    · exact hinc.monotoneOn ⟨hy.1.le, hle⟩ (right_mem_Icc.mpr hm.1.le) hle
    · exact hdec.antitoneOn (left_mem_Icc.mpr hm.2.le) ⟨hgt.le, hy.2.le⟩ hgt.le
  · rw [(hcrit x hx).mp hmin.deriv_eq_zero] at hmin
    obtain ⟨y, hy, hle⟩ := Filter.Eventually.exists
      (Filter.inter_mem (Ioo_mem_nhdsGT hm.2) (hmin.filter_mono nhdsWithin_le_nhds))
    simp only [Set.mem_ofPred_eq] at hle
    linarith [hdec (left_mem_Icc.mpr hm.2.le) ⟨hy.1.le, hy.2.le⟩ hy.1]

private lemma isLocalMin_iff_on_Ioo {f : ℝ → ℝ} {a b m : ℝ} (hm : m ∈ Ioo a b)
    (hdec : StrictAntiOn f (Icc a m)) (hinc : StrictMonoOn f (Icc m b))
    (hcrit : ∀ x ∈ Ioo a b, deriv f x = 0 ↔ x = m) :
    (∀ x ∈ Ioo a b, IsLocalMin f x ↔ x = m) ∧ (∀ x ∈ Ioo a b, ¬ IsLocalMax f x) := by
  obtain ⟨h1, h2⟩ := isLocalMax_iff_on_Ioo hm
    (fun u hu v hv huv ↦ neg_lt_neg (hdec hu hv huv))
    (fun u hu v hv huv ↦ neg_lt_neg (hinc hu hv huv))
    (fun x hx ↦ by rw [deriv.fun_neg, neg_eq_zero]; exact hcrit x hx)
  have hiff : ∀ x : ℝ, IsLocalMax (fun t ↦ -f t) x ↔ IsLocalMin f x :=
    fun x ↦ Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ neg_le_neg_iff)
  exact ⟨fun x hx ↦ (hiff x).symm.trans (h1 x hx),
    fun x hx hmax ↦ h2 x hx (Filter.Eventually.mono hmax fun _ hy ↦ neg_le_neg hy)⟩

private lemma strictMonoOn_jordanPhiA_Icc {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (hpos : ∀ x ∈ Ioo a b, 0 < phiAD1 q x) : StrictMonoOn (jordanPhiA q) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    ((continuousOn_jordanPhiA hq).mono fun _ hx ↦ ha.trans hx.1) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_jordanPhiA_phiAD1 (ha.trans_lt hx.1)).deriv]
  exact hpos x hx

private lemma strictAntiOn_jordanPhiA_Icc {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (hneg : ∀ x ∈ Ioo a b, phiAD1 q x < 0) : StrictAntiOn (jordanPhiA q) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    ((continuousOn_jordanPhiA hq).mono fun _ hx ↦ ha.trans hx.1) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_jordanPhiA_phiAD1 (ha.trans_lt hx.1)).deriv]
  exact hneg x hx

/-- For every `q ∈ (q₁, q₂)`, `φ_{A(q), q}` has a unique local and global maximum `m₁` and a
unique local and global minimum `m₂` on `(0, π / 2)`, satisfying `0 < m₁ < m₂ < π / 2`,
`φ_{A(q), q}(m₁) > 0`, `φ_{A(q), q}(m₂) < 0`, exact piecewise monotonicity on `[0, m₁]`,
`[m₁, m₂]`, and `[m₂, π / 2]`, and characterization of all critical points in `(0, π / 2)`. -/
theorem statementA_part_iv {q : ℝ} (hq : q ∈ Ioo q1A q2A) :
    ∃ m₁ ∈ Ioo 0 (Real.pi / 2), ∃ m₂ ∈ Ioo 0 (Real.pi / 2),
      m₁ < m₂ ∧
      StrictMonoOn (jordanPhiA q) (Icc 0 m₁) ∧
      StrictAntiOn (jordanPhiA q) (Icc m₁ m₂) ∧
      StrictMonoOn (jordanPhiA q) (Icc m₂ (Real.pi / 2)) ∧
      0 < jordanPhiA q m₁ ∧ jordanPhiA q m₂ < 0 ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), x ≠ m₁ → jordanPhiA q x < jordanPhiA q m₁) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), x ≠ m₂ → jordanPhiA q m₂ < jordanPhiA q x) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiA q) x = 0 ↔ x = m₁ ∨ x = m₂) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMax (jordanPhiA q) x ↔ x = m₁) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMin (jordanPhiA q) x ↔ x = m₂) := by
  obtain ⟨z₂₁, hz₂₁, z₂₂, hz₂₂, hz_lt, _, h1_anti, h1_mono2, h1_pos1, h1_z22_neg⟩ :=
    profile_q1_to_q2 ⟨hq.1.le, hq.2⟩
  obtain ⟨m₁, hm₁, hm₁_eq, hm₁_pos, hm₁_neg, _⟩ := exists_zero_of_strictAntiOn hz_lt
    (fun x hx ↦ (hasDerivAt_phiAD1 (hz₂₁.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    h1_anti (h1_pos1 z₂₁ ⟨hz₂₁.1, le_rfl⟩) h1_z22_neg
  obtain ⟨m₂, hm₂, hm₂_eq, hm₂_neg, hm₂_pos, _⟩ := exists_zero_of_strictMonoOn hz₂₂.2
    (fun x hx ↦ (hasDerivAt_phiAD1 (hz₂₂.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    h1_mono2 h1_z22_neg (phiAD1_pi_div_two_pos hq.1)
  have hm₁_mem : m₁ ∈ Ioo 0 (Real.pi / 2) := ⟨hz₂₁.1.trans hm₁.1, hm₁.2.trans hz₂₂.2⟩
  have hm₂_mem : m₂ ∈ Ioo 0 (Real.pi / 2) := ⟨hz₂₂.1.trans hm₂.1, hm₂.2⟩
  have hm_lt : m₁ < m₂ := hm₁.2.trans hm₂.1
  have hq_pos : 0 < q := q1A_pos.trans hq.1
  have hd_pos1 : ∀ x ∈ Ioo 0 m₁, 0 < phiAD1 q x := fun x hx ↦ by
    rcases le_or_gt x z₂₁ with hle | hgt
    · exact h1_pos1 x ⟨hx.1, hle⟩
    · exact hm₁_pos x ⟨hgt.le, hx.2⟩
  have hd_neg : ∀ x ∈ Ioo m₁ m₂, phiAD1 q x < 0 := fun x hx ↦ by
    rcases lt_trichotomy x z₂₂ with hlt | rfl | hgt
    · exact hm₁_neg x ⟨hx.1, hlt.le⟩
    · exact h1_z22_neg
    · exact hm₂_neg x ⟨hgt.le, hx.2⟩
  have hd_pos2 : ∀ x ∈ Ioo m₂ (Real.pi / 2), 0 < phiAD1 q x :=
    fun x hx ↦ hm₂_pos x ⟨hx.1, hx.2.le⟩
  have hphi_m1 := strictMonoOn_jordanPhiA_Icc hq_pos le_rfl hd_pos1
  have hphi_mid := strictAntiOn_jordanPhiA_Icc hq_pos hm₁_mem.1.le hd_neg
  have hphi_m2 := strictMonoOn_jordanPhiA_Icc hq_pos hm₂_mem.1.le hd_pos2
  have hm₁_val : 0 < jordanPhiA q m₁ := by
    rw [← jordanPhiA_zero hq_pos]
    exact hphi_m1 (left_mem_Icc.mpr hm₁_mem.1.le) (right_mem_Icc.mpr hm₁_mem.1.le) hm₁_mem.1
  have hm₂_val : jordanPhiA q m₂ < 0 := by
    rw [← jordanPhiA_pi_div_two q]
    exact hphi_m2 (left_mem_Icc.mpr hm₂_mem.2.le) (right_mem_Icc.mpr hm₂_mem.2.le) hm₂_mem.2
  have hgmax : ∀ x ∈ Ioo 0 (Real.pi / 2), x ≠ m₁ → jordanPhiA q x < jordanPhiA q m₁ := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hphi_m1 ⟨hx.1.le, hlt.le⟩ (right_mem_Icc.mpr hm₁_mem.1.le) hlt
    · rcases le_or_gt x m₂ with hle2 | hgt2
      · exact hphi_mid (left_mem_Icc.mpr hm_lt.le) ⟨hgt.le, hle2⟩ hgt
      · exact (jordanPhiA_pi_div_two q ▸
          hphi_m2 ⟨hgt2.le, hx.2.le⟩ (right_mem_Icc.mpr hm₂_mem.2.le) hx.2).trans hm₁_val
  have hgmin : ∀ x ∈ Ioo 0 (Real.pi / 2), x ≠ m₂ → jordanPhiA q m₂ < jordanPhiA q x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases le_or_gt m₁ x with hle1 | hlt1
      · exact hphi_mid ⟨hle1, hlt.le⟩ (right_mem_Icc.mpr hm_lt.le) hlt
      · exact hm₂_val.trans (jordanPhiA_zero hq_pos ▸
          hphi_m1 (left_mem_Icc.mpr hm₁_mem.1.le) ⟨hx.1.le, hlt1.le⟩ hx.1)
    · exact hphi_m2 (left_mem_Icc.mpr hm₂_mem.2.le) ⟨hgt.le, hx.2.le⟩ hgt
  have hcrit : ∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiA q) x = 0 ↔ x = m₁ ∨ x = m₂ := by
    intro x hx; rw [(hasDerivAt_jordanPhiA_phiAD1 hx.1).deriv]
    refine ⟨fun hd0 ↦ ?_, by rintro (rfl | rfl); exacts [hm₁_eq, hm₂_eq]⟩
    rcases lt_trichotomy x m₁ with h1 | rfl | h1
    · exact ((hd_pos1 x ⟨hx.1, h1⟩).ne' hd0).elim
    · exact Or.inl rfl
    · rcases lt_trichotomy x m₂ with h2 | rfl | h2
      · exact ((hd_neg x ⟨h1, h2⟩).ne hd0).elim
      · exact Or.inr rfl
      · exact ((hd_pos2 x ⟨h2, hx.2⟩).ne' hd0).elim
  obtain ⟨hlmax1, hnmin1⟩ := isLocalMax_iff_on_Ioo ⟨hm₁_mem.1, hm_lt⟩ hphi_m1 hphi_mid
    fun x hx ↦ ⟨fun h ↦ ((hcrit x ⟨hx.1, hx.2.trans hm₂_mem.2⟩).mp h).resolve_right hx.2.ne,
      fun h ↦ (hcrit x ⟨hx.1, hx.2.trans hm₂_mem.2⟩).mpr (Or.inl h)⟩
  obtain ⟨hlmin2, hnmax2⟩ := isLocalMin_iff_on_Ioo ⟨hm_lt, hm₂_mem.2⟩ hphi_mid hphi_m2
    fun x hx ↦ ⟨fun h ↦ ((hcrit x ⟨hm₁_mem.1.trans hx.1, hx.2⟩).mp h).resolve_left hx.1.ne',
      fun h ↦ (hcrit x ⟨hm₁_mem.1.trans hx.1, hx.2⟩).mpr (Or.inr h)⟩
  exact ⟨m₁, hm₁_mem, m₂, hm₂_mem, hm_lt, hphi_m1, hphi_mid, hphi_m2, hm₁_val, hm₂_val,
    hgmax, hgmin, hcrit,
    fun x hx ↦ ⟨fun hm ↦ ((hcrit x hx).mp hm.deriv_eq_zero).resolve_right
      fun h ↦ hnmax2 m₂ ⟨hm_lt, hm₂_mem.2⟩ (h ▸ hm),
      fun h ↦ (hlmax1 x (h ▸ ⟨hm₁_mem.1, hm_lt⟩)).mpr h⟩,
    fun x hx ↦ ⟨fun hm ↦ ((hcrit x hx).mp hm.deriv_eq_zero).resolve_left
      fun h ↦ hnmin1 m₁ ⟨hm₁_mem.1, hm_lt⟩ (h ▸ hm),
      fun h ↦ (hlmin2 x (h ▸ ⟨hm_lt, hm₂_mem.2⟩)).mpr h⟩⟩

/-- Boundary case `q = q₁`: `φ_{A(q₁), q₁}` has a unique local and global maximum
`m ∈ (0, π / 2)` on `(0, π / 2)` and no local minimum on `(0, π / 2)`. -/
theorem statementA_part_iv_q1 :
    ∃ m ∈ Ioo 0 (Real.pi / 2),
      StrictMonoOn (jordanPhiA q1A) (Icc 0 m) ∧
      StrictAntiOn (jordanPhiA q1A) (Icc m (Real.pi / 2)) ∧
      0 < jordanPhiA q1A m ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), x ≠ m → jordanPhiA q1A x < jordanPhiA q1A m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiA q1A) x = 0 ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMax (jordanPhiA q1A) x ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMin (jordanPhiA q1A) x) := by
  obtain ⟨z₂₁, hz₂₁, z₂₂, hz₂₂, hz_lt, _, h1_anti, h1_mono2, h1_pos1, h1_z22_neg⟩ :=
    profile_q1_to_q2 ⟨le_rfl, q1A_lt_q2A⟩
  obtain ⟨m, hm, hm_eq, hm_pos, hm_neg, _⟩ := exists_zero_of_strictAntiOn hz_lt
    (fun x hx ↦ (hasDerivAt_phiAD1 (hz₂₁.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    h1_anti (h1_pos1 z₂₁ ⟨hz₂₁.1, le_rfl⟩) h1_z22_neg
  have hm_mem : m ∈ Ioo 0 (Real.pi / 2) := ⟨hz₂₁.1.trans hm.1, hm.2.trans hz₂₂.2⟩
  have hd_pos : ∀ x ∈ Ioo 0 m, 0 < phiAD1 q1A x := fun x hx ↦ by
    rcases le_or_gt x z₂₁ with hle | hgt
    · exact h1_pos1 x ⟨hx.1, hle⟩
    · exact hm_pos x ⟨hgt.le, hx.2⟩
  have hd_neg : ∀ x ∈ Ioo m (Real.pi / 2), phiAD1 q1A x < 0 := fun x hx ↦ by
    rcases lt_trichotomy x z₂₂ with hlt | rfl | hgt
    · exact hm_neg x ⟨hx.1, hlt.le⟩
    · exact h1_z22_neg
    · rw [← phiAD1_q1A_pi_div_two]
      exact h1_mono2 ⟨hgt.le, hx.2.le⟩ (right_mem_Icc.mpr hz₂₂.2.le) hx.2
  have hphi_inc := strictMonoOn_jordanPhiA_Icc q1A_pos le_rfl hd_pos
  have hphi_dec := strictAntiOn_jordanPhiA_Icc q1A_pos hm_mem.1.le hd_neg
  have hm_val : 0 < jordanPhiA q1A m := by
    rw [← jordanPhiA_zero q1A_pos]
    exact hphi_inc (left_mem_Icc.mpr hm_mem.1.le) (right_mem_Icc.mpr hm_mem.1.le) hm_mem.1
  have hgmax : ∀ x ∈ Ioo 0 (Real.pi / 2), x ≠ m → jordanPhiA q1A x < jordanPhiA q1A m := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hphi_inc ⟨hx.1.le, hlt.le⟩ (right_mem_Icc.mpr hm_mem.1.le) hlt
    · exact hphi_dec (left_mem_Icc.mpr hm_mem.2.le) ⟨hgt.le, hx.2.le⟩ hgt
  have hcrit : ∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiA q1A) x = 0 ↔ x = m := fun x hx ↦ by
    rw [(hasDerivAt_jordanPhiA_phiAD1 hx.1).deriv]
    refine ⟨fun hd0 ↦ ?_, by rintro rfl; exact hm_eq⟩
    rcases lt_trichotomy x m with hlt | rfl | hgt
    · exact ((hd_pos x ⟨hx.1, hlt⟩).ne' hd0).elim
    · rfl
    · exact ((hd_neg x ⟨hgt, hx.2⟩).ne hd0).elim
  obtain ⟨hlmax, hlmin⟩ := isLocalMax_iff_on_Ioo hm_mem hphi_inc hphi_dec hcrit
  exact ⟨m, hm_mem, hphi_inc, hphi_dec, hm_val, hgmax, hcrit, hlmax, hlmin⟩

/-- Boundary case `q = q₂`: `φ_{A(q₂), q₂}` has a unique local and global minimum
`m ∈ (0, π / 2)` on `(0, π / 2)` and no local maximum on `(0, π / 2)`. -/
theorem statementA_part_iv_q2 :
    ∃ m ∈ Ioo 0 (Real.pi / 2),
      StrictAntiOn (jordanPhiA q2A) (Icc 0 m) ∧
      StrictMonoOn (jordanPhiA q2A) (Icc m (Real.pi / 2)) ∧
      jordanPhiA q2A m < 0 ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), x ≠ m → jordanPhiA q2A m < jordanPhiA q2A x) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiA q2A) x = 0 ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), IsLocalMin (jordanPhiA q2A) x ↔ x = m) ∧
      (∀ x ∈ Ioo 0 (Real.pi / 2), ¬ IsLocalMax (jordanPhiA q2A) x) := by
  have h3_pos : ∀ x ∈ Ioo 0 (Real.pi / 2), 0 < phiAD3 q2A x := fun x hx ↦ by
    have hf3 : f3A q2A = 0 := by dsimp only [f3A, q2A]; ring
    dsimp only [phiAD3]
    rw [iteratedDeriv_three_sinc_of_ne_zero hx.1.ne', hf3, zero_mul, add_zero]
    exact div_pos (sincNumer₃_pos_of_mem_Ioo hx) (pow_pos hx.1 4)
  have h2_mono : StrictMonoOn (phiAD2 q2A) (Ioc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.pi / 2))
      (fun x hx ↦ (hasDerivAt_phiAD2 hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hasDerivAt_phiAD2 hx.1).deriv]; exact h3_pos x hx
  obtain ⟨a₂, ha₂, ha₂_neg⟩ := phiAD2_q2_small_neg
  obtain ⟨z₂, hz₂, _, hz₂_neg, hz₂_pos, _⟩ := exists_zero_of_strictMonoOn ha₂.2
    (fun x hx ↦ (hasDerivAt_phiAD2 (ha₂.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (h2_mono.mono fun x hx ↦ ⟨ha₂.1.trans_le hx.1, hx.2⟩) ha₂_neg
    (phiAD2_pi_div_two_pos q1A_lt_q2A.le)
  have hz₂_mem : z₂ ∈ Ioo 0 (Real.pi / 2) := ⟨ha₂.1.trans hz₂.1, hz₂.2⟩
  have h1_anti : StrictAntiOn (phiAD1 q2A) (Ioc 0 z₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 z₂)
      (fun x hx ↦ (hasDerivAt_phiAD1 hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hasDerivAt_phiAD1 hx.1).deriv]
    rcases lt_or_ge x a₂ with hxa | hax
    · linarith [h2_mono ⟨hx.1, hx.2.le.trans hz₂_mem.2.le⟩ ⟨ha₂.1, ha₂.2.le⟩ hxa]
    · exact hz₂_neg x ⟨hax, hx.2⟩
  have h1_mono : StrictMonoOn (phiAD1 q2A) (Icc z₂ (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc z₂ (Real.pi / 2))
      (fun x hx ↦ (hasDerivAt_phiAD1 (hz₂_mem.1.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_phiAD1 (hz₂_mem.1.trans hx.1)).deriv]
    exact hz₂_pos x ⟨hx.1, hx.2.le⟩
  have h1_neg_all : ∀ x ∈ Ioc 0 z₂, phiAD1 q2A x < 0 := fun x hx ↦ by
    let y := x / 2
    have hy : y ∈ Ioc 0 z₂ := by dsimp only [y]; exact ⟨half_pos hx.1, by linarith [hx.1, hx.2]⟩
    have h0 : phiAD1 q2A y ≤ 0 := by
      refine ge_of_tendsto (tendsto_phiAD1_zero (q := q2A) (by rw [q2A_def]; norm_num)) ?_
      filter_upwards [Ioo_mem_nhdsGT hy.1] with t ht
      exact (h1_anti ⟨ht.1, ht.2.le.trans hy.2⟩ hy ht.2).le
    exact (h1_anti hy hx (half_lt_self hx.1)).trans_le h0
  obtain ⟨m, hm, hm_eq, hm_neg, hm_pos, _⟩ := exists_zero_of_strictMonoOn hz₂_mem.2
    (fun x hx ↦ (hasDerivAt_phiAD1 (hz₂_mem.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    h1_mono (h1_neg_all z₂ ⟨hz₂_mem.1, le_rfl⟩) (phiAD1_pi_div_two_pos q1A_lt_q2A)
  have hm_mem : m ∈ Ioo 0 (Real.pi / 2) := ⟨hz₂_mem.1.trans hm.1, hm.2⟩
  have hd_neg : ∀ x ∈ Ioo 0 m, phiAD1 q2A x < 0 := fun x hx ↦ by
    rcases le_or_gt x z₂ with hle | hgt
    · exact h1_neg_all x ⟨hx.1, hle⟩
    · exact hm_neg x ⟨hgt.le, hx.2⟩
  have hd_pos : ∀ x ∈ Ioo m (Real.pi / 2), 0 < phiAD1 q2A x :=
    fun x hx ↦ hm_pos x ⟨hx.1, hx.2.le⟩
  have hphi_dec := strictAntiOn_jordanPhiA_Icc q2A_pos le_rfl hd_neg
  have hphi_inc := strictMonoOn_jordanPhiA_Icc q2A_pos hm_mem.1.le hd_pos
  have hm_val : jordanPhiA q2A m < 0 := by
    rw [← jordanPhiA_pi_div_two q2A]
    exact hphi_inc (left_mem_Icc.mpr hm_mem.2.le) (right_mem_Icc.mpr hm_mem.2.le) hm_mem.2
  have hgmin : ∀ x ∈ Ioo 0 (Real.pi / 2), x ≠ m → jordanPhiA q2A m < jordanPhiA q2A x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hphi_dec ⟨hx.1.le, hlt.le⟩ (right_mem_Icc.mpr hm_mem.1.le) hlt
    · exact hphi_inc (left_mem_Icc.mpr hm_mem.2.le) ⟨hgt.le, hx.2.le⟩ hgt
  have hcrit : ∀ x ∈ Ioo 0 (Real.pi / 2), deriv (jordanPhiA q2A) x = 0 ↔ x = m := fun x hx ↦ by
    rw [(hasDerivAt_jordanPhiA_phiAD1 hx.1).deriv]
    refine ⟨fun hd0 ↦ ?_, by rintro rfl; exact hm_eq⟩
    rcases lt_trichotomy x m with hlt | rfl | hgt
    · exact ((hd_neg x ⟨hx.1, hlt⟩).ne hd0).elim
    · rfl
    · exact ((hd_pos x ⟨hgt, hx.2⟩).ne' hd0).elim
  obtain ⟨hlmin, hlmax⟩ := isLocalMin_iff_on_Ioo hm_mem hphi_dec hphi_inc hcrit
  exact ⟨m, hm_mem, hphi_dec, hphi_inc, hm_val, hgmin, hcrit, hlmin, hlmax⟩

/-- For every `q ∈ (q₁, q₂)`, `φ_{A(q), q}` has a unique root `x₀ ∈ (0, π / 2)`, with
`φ_{A(q), q}(x) > 0` on `(0, x₀)` and `φ_{A(q), q}(x) < 0` on `(x₀, π / 2)`. -/
theorem statementA_part_ii {q : ℝ} (hq : q ∈ Ioo q1A q2A) :
    ∃ x₀ ∈ Ioo 0 (Real.pi / 2),
      jordanPhiA q x₀ = 0 ∧
      (∀ y ∈ Ioo 0 (Real.pi / 2), jordanPhiA q y = 0 → y = x₀) ∧
      (∀ x ∈ Ioo 0 x₀, 0 < jordanPhiA q x) ∧
      (∀ x ∈ Ioo x₀ (Real.pi / 2), jordanPhiA q x < 0) := by
  obtain ⟨m₁, hm₁, m₂, hm₂, hm_lt, hphi_m1, hphi_mid, hphi_m2, hm₁_val, hm₂_val, _⟩ :=
    statementA_part_iv hq
  have hq_pos : 0 < q := q1A_pos.trans hq.1
  obtain ⟨x₀, hx₀, hx₀_eq, hx₀_pos, hx₀_neg, _⟩ := exists_zero_of_strictAntiOn hm_lt
    ((continuousOn_jordanPhiA hq_pos).mono fun _ hx ↦ hm₁.1.le.trans hx.1)
    hphi_mid hm₁_val hm₂_val
  have hpos_all : ∀ x ∈ Ioo 0 x₀, 0 < jordanPhiA q x := fun x hx ↦ by
    rcases le_or_gt x m₁ with hle | hgt
    · rw [← jordanPhiA_zero hq_pos]
      exact hphi_m1 (left_mem_Icc.mpr hm₁.1.le) ⟨hx.1.le, hle⟩ hx.1
    · exact hx₀_pos x ⟨hgt.le, hx.2⟩
  have hneg_all : ∀ x ∈ Ioo x₀ (Real.pi / 2), jordanPhiA q x < 0 := fun x hx ↦ by
    rcases lt_or_ge x m₂ with hlt | hge
    · exact hx₀_neg x ⟨hx.1, hlt.le⟩
    · rw [← jordanPhiA_pi_div_two q]
      exact hphi_m2 ⟨hge, hx.2.le⟩ (right_mem_Icc.mpr hm₂.2.le) hx.2
  refine ⟨x₀, ⟨hm₁.1.trans hx₀.1, hx₀.2.trans hm₂.2⟩, hx₀_eq, fun y hy hy0 ↦ ?_, hpos_all,
    hneg_all⟩
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · exact ((hpos_all y ⟨hy.1, hlt⟩).ne' hy0).elim
  · rfl
  · exact ((hneg_all y ⟨hgt, hy.2⟩).ne hy0).elim

/-- Explicit sign-separation inequalities for `Real.sinc x` on `(0, π / 2)` when
`q ∈ (q₁, q₂)`. -/
theorem statementA_part_ii_sinc {q : ℝ} (hq : q ∈ Ioo q1A q2A) :
    ∃ x₀ ∈ Ioo 0 (Real.pi / 2),
      jordanPhiA q x₀ = 0 ∧
      (∀ y ∈ Ioo 0 (Real.pi / 2), jordanPhiA q y = 0 → y = x₀) ∧
      (∀ x ∈ Ioo 0 x₀, 2 / Real.pi + coeffA q * (Real.pi ^ q - (2 * x) ^ q) < Real.sinc x) ∧
      (∀ x ∈ Ioo x₀ (Real.pi / 2),
        Real.sinc x < 2 / Real.pi + coeffA q * (Real.pi ^ q - (2 * x) ^ q)) := by
  obtain ⟨x₀, hx₀, hz, huniq, hpos, hneg⟩ := statementA_part_ii hq
  refine ⟨x₀, hx₀, hz, huniq, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h := hpos x hx; rw [jordanPhiA_apply] at h; linarith
  · have h := hneg x hx; rw [jordanPhiA_apply] at h; linarith

end Papers.arxiv_2403_19693
