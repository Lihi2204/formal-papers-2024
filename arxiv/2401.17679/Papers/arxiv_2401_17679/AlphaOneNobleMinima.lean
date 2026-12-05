module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.AlphaOneScaling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Minimum of $B_1$ on $(0, 1/2)$ and Local Minima at Noble Numbers

Formalizes **Corollary 4.1 (`\label{CBM}`, Subsection 4.2 `\label{PCBM}`)** and
**Corollary 1.5 / Corollary 4.5** from Sections 1.1 and 4 of
Bakhtawar–Carminati–Marmi (`arXiv:2401.17679v2`), proving:
1. **Corollary 4.1 (`\label{CBM}`, Subsection 4.2 `\label{PCBM}`)**:
   `brjunoFun_one_ge_goldenInv_sq_of_mem_Ioo` and
   `brjunoFun_one_ge_one_sub_goldenInv_of_mem_Ioo`, showing $B_1(g^2) = B_1(1 - g) \le B_1(x)$
   for all $x \in (0, 1/2)$.
2. **Corollary 1.5 / Corollary 4.5**: `eventually_brjunoFun_one_ge_nhds_of_isNobleNumber`,
   `isLocalMin_brjunoFun_one_of_isNobleNumber`: every noble number $\nu \in \mathcal{N}$ is a
   local minimum of $B_1$ (via Mathlib `IsLocalMin`).

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`, Secs. 1.1 & 4 `\label{Ca1}`):
- Corollary 4.1 (`\label{CBM}`, `BCM.tex:759-761`) & Subsection 4.2 (`\label{PCBM}`,
  `BCM.tex:950-1000`): `brjunoFun_one_ge_goldenInv_sq_of_mem_Ioo`,
  `brjunoFun_one_ge_one_sub_goldenInv_of_mem_Ioo`.
- Corollary 1.5 (`BCM.tex:290-292`) / Corollary 4.5 (`BCM.tex:937-948`):
  `eventually_brjunoFun_one_ge_nhds_of_isNobleNumber`,
  `isLocalMin_brjunoFun_one_of_isNobleNumber`.
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Minimum on $(0, 1/2)$: Corollary 4.1 (`\label{CBM}`, Subsection 4.2 `\label{PCBM}`) -/

section MinOnHalf

private lemma mvt_mono_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    f a ≤ f b := by linarith [mvt_lower_of_deriv_ge hab hd hnn]

private lemma log_thirteen_div_thirtyfour_bounds :
    (-0.96144 : ℝ) < Real.log (13 / 34) ∧ Real.log (13 / 34) < -0.96139 := by
  obtain ⟨hlo, hhi⟩ :=
    log_div_bounds (by norm_num : (0 : ℝ) < 13 / 34) (by norm_num : (0 : ℝ) < 48 / 125)
  have hs : Real.log (48 / 125 : ℝ) = 4 * Real.log 2 + Real.log 3 - 3 * Real.log 5 := by
    rw [show (48 / 125 : ℝ) = (2 ^ 4 * 3) / 5 ^ 3 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [hs] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma log_seventeen_inv_bounds :
    (-2.83324 : ℝ) < Real.log (1 / 17) ∧ Real.log (1 / 17) < -2.83318 := by
  obtain ⟨hlo, hhi⟩ :=
    log_div_bounds (by norm_num : (0 : ℝ) < 1 / 17) (by norm_num : (0 : ℝ) < 15 / 256)
  have hs : Real.log (15 / 256 : ℝ) = Real.log 3 + Real.log 5 - 8 * Real.log 2 := by
    rw [show (15 / 256 : ℝ) = (3 * 5) / 2 ^ 8 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [hs] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma phiZero_antitone_on_goldenInvSq {x : ℝ} (hx0 : 0 < x) (hx_le : x ≤ goldenInv ^ 2) :
    (brjunoFun 1 (goldenInv ^ 2)).toReal ≤ -Real.log x + x * (brjunoFun 1 goldenInv).toReal := by
  have hval : -Real.log (goldenInv ^ 2) + goldenInv ^ 2 * (brjunoFun 1 goldenInv).toReal =
      (brjunoFun 1 (goldenInv ^ 2)).toReal := by
    rw [brjuno_goldenInv_sq_toReal_eq, brjuno_goldenInv_toReal_eq, Real.log_pow, goldenInv_sq]
    norm_num; field_simp [(sub_pos.mpr goldenInv_lt_one).ne']; ring
  rw [← hval]; rcases eq_or_lt_of_le hx_le with rfl | hlt; · exact le_rfl
  exact (strictAntiOn_phiZero_local
    ⟨hx0, hlt.le.trans (by linarith [goldenInv_sq_lt_one_half, one_half_lt_goldenInv])⟩
    ⟨sq_pos_of_pos goldenInv_pos, by linarith [goldenInv_sq_lt_one_half, one_half_lt_goldenInv]⟩
    hlt).le

private lemma brjuno_ge_goldenInv_sq_on_second_piece {x : ℝ} (hx_gt : goldenInv ^ 2 < x)
    (hx_lt : x < 13 / 34) (hBx : brjunoFun 1 x ≠ ⊤) :
    (brjunoFun 1 (goldenInv ^ 2)).toReal ≤ (brjunoFun 1 x).toReal := by
  let C := (brjunoFun 1 goldenInv).toReal
  have hx0 : 0 < x := lt_trans (sq_pos_of_pos goldenInv_pos) hx_gt
  obtain ⟨hy_ne, hrec⟩ := toReal_brjunoFun_one_step_local hx0 (by linarith) hBx
  set y : ℝ := (1 - 2 * x) / x
  rw [alphaGaussMap_one_third_half (one_third_lt_goldenInv_sq.trans hx_gt) (by linarith)]
    at hy_ne hrec
  have hy_gt : 8 / 13 < y := by dsimp [y]; rw [lt_div_iff₀ hx0]; linarith
  have hy_lt : y < goldenInv := by
    dsimp [y]; rw [div_lt_iff₀ hx0]
    have hg2 : 1 - 2 * goldenInv ^ 2 = goldenInv ^ 3 := by
      linear_combination -(1 + goldenInv) * goldenInv_sq
    nlinarith [goldenInv_pos]
  have hlem9 := brjuno_sub_goldenInv_ge_of_mem_Ioo_half_goldenInv (by linarith) hy_lt hy_ne
  have hx_y : x = (2 + y)⁻¹ := by dsimp [y]; field_simp [hx0.ne']; ring
  have hg2_g : goldenInv ^ 2 = (2 + goldenInv)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination (1 + goldenInv) * goldenInv_sq)
  have hBg2_eq : (brjunoFun 1 (goldenInv ^ 2)).toReal =
      Real.log (2 + goldenInv) + C / (2 + goldenInv) := by
    have hsplit : -3 * Real.log goldenInv = -Real.log (goldenInv ^ 2) + goldenInv ^ 2 * C := by
      rw [show C = (brjunoFun 1 goldenInv).toReal from rfl, brjuno_goldenInv_toReal_eq,
        Real.log_pow, one_sub_goldenInv]; norm_num
      field_simp [(sq_pos_of_pos goldenInv_pos).ne', goldenInv_pos.ne']; ring
    rw [brjuno_goldenInv_sq_toReal_eq, hsplit, hg2_g, Real.log_inv, neg_neg, inv_mul_eq_div]
  have hBx_eq : (brjunoFun 1 x).toReal = Real.log (2 + y) + (brjunoFun 1 y).toReal / (2 + y) := by
    rw [hrec]; change -Real.log x + x * (brjunoFun 1 y).toReal = _
    rw [hx_y, Real.log_inv, neg_neg, inv_mul_eq_div]
  have h2y_pos : 0 < 2 + y := by linarith
  have h2g_pos : 0 < 2 + goldenInv := by linarith [goldenInv_pos]
  have hlog_ineq : -(goldenInv - y) / (2 + y) ≤ Real.log (2 + y) - Real.log (2 + goldenInv) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos h2g_pos h2y_pos)
    rw [Real.log_div h2g_pos.ne' h2y_pos.ne', div_sub_one h2y_pos.ne'] at h1
    linarith [show -(goldenInv - y) / (2 + y) = -((2 + goldenInv - (2 + y)) / (2 + y)) by ring]
  have hdiff_C : C / (2 + y) - C / (2 + goldenInv) =
      (C / (2 + goldenInv)) * (goldenInv - y) / (2 + y) := by
    field_simp [h2y_pos.ne', h2g_pos.ne']; ring
  have hcoef : 1 - C / (2 + goldenInv) ≤ 0.55 := by
    have : (0.45 : ℝ) ≤ C / (2 + goldenInv) := by
      rw [le_div_iff₀ h2g_pos]; linarith [brjuno_goldenInv_toReal_bounds.1, goldenInv_bounds.2]
    linarith
  have hsqrt_le :
      (0.55 : ℝ) * Real.sqrt (goldenInv - y) ≤ scalingSigma * phiStepMinExcess / 2 := by
    have hsig_gt : (0.8539 : ℝ) < scalingSigma := by
      have hg2 : (0.61803395 : ℝ) ^ 2 < goldenInv ^ 2 := by nlinarith [goldenInv_bounds.1]
      rw [scalingSigma_def]; nlinarith [sqrt_five_bounds.1]
    have hc_gt : (0.0444 : ℝ) < scalingSigma * phiStepMinExcess / 2 := by
      rw [phiStepMinExcess_def]; linarith
    have h1 : Real.sqrt (goldenInv - y) ≤ (scalingSigma * phiStepMinExcess / 2) / 0.55 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by norm_num)]; nlinarith [goldenInv_bounds.2, hy_gt]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  have hnum : 0 ≤ -(1 - C / (2 + goldenInv)) * (goldenInv - y) + ((brjunoFun 1 y).toReal - C) := by
    nlinarith [sub_pos.mpr hy_lt, Real.mul_self_sqrt (sub_pos.mpr hy_lt).le,
      Real.sqrt_nonneg (goldenInv - y)]
  have hdiv_nn := div_nonneg hnum h2y_pos.le
  rw [show (-(1 - C / (2 + goldenInv)) * (goldenInv - y) + ((brjunoFun 1 y).toReal - C)) /
      (2 + y) = -(goldenInv - y) / (2 + y) +
      ((C / (2 + goldenInv)) * (goldenInv - y) / (2 + y) +
        ((brjunoFun 1 y).toReal - C) / (2 + y)) by ring, sub_div] at hdiv_nn
  linarith [hBx_eq, hBg2_eq, hdiff_C, hlog_ineq, hdiv_nn]

private noncomputable def L4Fun (t : ℝ) : ℝ :=
  (t - 1) * Real.log t + (1 - 3 * t) * Real.log (1 - 2 * t) +
    (5 * t - 2) * Real.log (3 * t - 1) + (1 - 3 * t) * Real.log (2 - 5 * t) +
    (2 - 5 * t) * ((brjunoFun 1 goldenInv).toReal + phiStepMinExcess)

private noncomputable def L4Deriv (t : ℝ) : ℝ :=
  Real.log t - t⁻¹ - 3 * Real.log (1 - 2 * t) + (1 - 2 * t)⁻¹ +
    5 * Real.log (3 * t - 1) - (3 * t - 1)⁻¹ - 3 * Real.log (2 - 5 * t) + (2 - 5 * t)⁻¹ -
    5 * ((brjunoFun 1 goldenInv).toReal + phiStepMinExcess)

private lemma hasDerivAt_L4Fun {t : ℝ} (ht_lo : 13 / 34 ≤ t) (ht_hi : t < 5 / 13) :
    HasDerivAt L4Fun (L4Deriv t) t := by
  have ht0 : 0 < t := by linarith
  have h12 : 0 < 1 - 2 * t := by linarith
  have h31 : 0 < 3 * t - 1 := by linarith
  have h25 : 0 < 2 - 5 * t := by linarith
  have d1 := ((hasDerivAt_id t).sub_const 1).mul (Real.hasDerivAt_log ht0.ne')
  have d2 := ((hasDerivAt_id t).const_mul 3 |>.const_sub 1).mul
    ((((hasDerivAt_id t).const_mul 2).const_sub 1).log h12.ne')
  have d3 := (((hasDerivAt_id t).const_mul 5).sub_const 2).mul
    ((((hasDerivAt_id t).const_mul 3).sub_const 1).log h31.ne')
  have d4 := ((hasDerivAt_id t).const_mul 3 |>.const_sub 1).mul
    ((((hasDerivAt_id t).const_mul 5).const_sub 2).log h25.ne')
  have d5 := (((hasDerivAt_id t).const_mul 5).const_sub 2).mul_const
    ((brjunoFun 1 goldenInv).toReal + phiStepMinExcess)
  refine ((((d1.add d2).add d3).add d4).add d5).congr_deriv ?_; dsimp only [L4Deriv, id_eq]
  have e1 : (t - 1) * t⁻¹ = 1 - t⁻¹ := by rw [sub_mul, one_mul, mul_inv_cancel₀ ht0.ne']
  have e2 : (1 - 3 * t) * (-(2 * 1) / (1 - 2 * t)) = -3 + (1 - 2 * t)⁻¹ := by
    rw [mul_div_assoc', div_eq_iff h12.ne', add_mul, inv_mul_cancel₀ h12.ne']; ring
  have e3 : (5 * t - 2) * (3 * 1 / (3 * t - 1)) = 5 - (3 * t - 1)⁻¹ := by
    rw [mul_div_assoc', div_eq_iff h31.ne']
    nth_rw 2 [sub_mul]; rw [inv_mul_cancel₀ h31.ne']; ring
  have e4 : (1 - 3 * t) * (-(5 * 1) / (2 - 5 * t)) = -3 + (2 - 5 * t)⁻¹ := by
    rw [mul_div_assoc', div_eq_iff h25.ne', add_mul, inv_mul_cancel₀ h25.ne']; ring
  rw [e1, e2, e3, e4]; ring

private lemma L4Deriv_mono : MonotoneOn L4Deriv (Ico (13 / 34 : ℝ) (5 / 13)) := by
  intro a ha b hb hab
  have ha0 : 0 < a := by linarith [ha.1]
  have hb12 : 0 < 1 - 2 * b := by linarith [hb.2]
  have ha31 : 0 < 3 * a - 1 := by linarith [ha.1]
  have hb25 : 0 < 2 - 5 * b := by linarith [hb.2]
  dsimp only [L4Deriv]
  linarith [Real.log_le_log ha0 hab, neg_le_neg (inv_anti₀ ha0 hab),
    Real.log_le_log hb12 (by linarith : 1 - 2 * b ≤ 1 - 2 * a),
    inv_anti₀ hb12 (by linarith : 1 - 2 * b ≤ 1 - 2 * a),
    Real.log_le_log ha31 (by linarith : 3 * a - 1 ≤ 3 * b - 1),
    neg_le_neg (inv_anti₀ ha31 (by linarith : 3 * a - 1 ≤ 3 * b - 1)),
    Real.log_le_log hb25 (by linarith : 2 - 5 * b ≤ 2 - 5 * a),
    inv_anti₀ hb25 (by linarith : 2 - 5 * b ≤ 2 - 5 * a)]

private lemma phiStep_div_eq {a b : ℝ} (ha : a ≠ 0) (hab : a + b ≠ 0) :
    phiStep (b / a) = a / (a + b) := by rw [phiStep_def]; field_simp [ha, hab]

private lemma brjuno_ge_goldenInv_sq_on_third_piece {x : ℝ} (hx_gt : 13 / 34 < x)
    (hx_lt : x < 5 / 13) (hBx : brjunoFun 1 x ≠ ⊤) :
    (brjunoFun 1 (goldenInv ^ 2)).toReal ≤ (brjunoFun 1 x).toReal := by
  have hx0 : 0 < x := (by linarith); have h12_pos : 0 < 1 - 2 * x := by linarith
  have h31_pos : 0 < 3 * x - 1 := (by linarith); have h25_pos : 0 < 2 - 5 * x := by linarith
  have h83_pos : 0 < 8 * x - 3 := by linarith
  set x₁ := (1 - 2 * x) / x; set x₂ := (3 * x - 1) / (1 - 2 * x)
  set x₃ := (2 - 5 * x) / (3 * x - 1); set x₄ := (8 * x - 3) / (2 - 5 * x)
  set x₅ := (5 - 13 * x) / (8 * x - 3)
  have hx5_m : x₅ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨div_pos (by linarith) h83_pos, (div_lt_iff₀ h83_pos).mpr (by linarith)⟩
  have hA1 : alphaGaussMap 1 x = x₁ := alphaGaussMap_one_third_half (by linarith) (by linarith)
  have hA2 : alphaGaussMap 1 x₁ = x₂ := by
    simpa [x₁, x₂, show x - (1 - 2 * x) = 3 * x - 1 by ring] using
      alphaGaussMap_one_div_eq h12_pos hx0 (by linarith) (by linarith)
  have hA3 : alphaGaussMap 1 x₂ = x₃ := by
    simpa [x₂, x₃, show 1 - 2 * x - (3 * x - 1) = 2 - 5 * x by ring] using
      alphaGaussMap_one_div_eq h31_pos h12_pos (by linarith) (by linarith)
  have hA4 : alphaGaussMap 1 x₃ = x₄ := by
    simpa [x₃, x₄, show 3 * x - 1 - (2 - 5 * x) = 8 * x - 3 by ring] using
      alphaGaussMap_one_div_eq h25_pos h31_pos (by linarith) (by linarith)
  have hx4_phi : phiStep x₅ = x₄ := by
    simpa [x₄, x₅, show (8 * x - 3) + (5 - 13 * x) = 2 - 5 * x by ring] using
      phiStep_div_eq h83_pos.ne' (by linarith : (8 * x - 3) + (5 - 13 * x) ≠ 0)
  obtain ⟨hB1, hr1⟩ := toReal_brjunoFun_one_step_local hx0 (by linarith) hBx; rw [hA1] at hB1 hr1
  obtain ⟨hB2, hr2⟩ := toReal_brjunoFun_one_step_local
    (div_pos h12_pos hx0) ((div_lt_one hx0).mpr (by linarith)) hB1; rw [hA2] at hB2 hr2
  obtain ⟨hB3, hr3⟩ := toReal_brjunoFun_one_step_local
    (div_pos h31_pos h12_pos) ((div_lt_one h12_pos).mpr (by linarith)) hB2; rw [hA3] at hB3 hr3
  obtain ⟨hB4, hr4⟩ := toReal_brjunoFun_one_step_local
    (div_pos h25_pos h31_pos) ((div_lt_one h31_pos).mpr (by linarith)) hB3; rw [hA4] at hB4 hr4
  have hB5 : brjunoFun 1 x₅ ≠ ⊤ :=
    (one_step_phi_ineq_local hx5_m.1 (hx5_m.2.trans (by norm_num)) (by rwa [hx4_phi])).1
  have hx4_ge : (brjunoFun 1 goldenInv).toReal + phiStepMinExcess ≤ (brjunoFun 1 x₄).toReal := by
    have := phiStep_excess_ge hx5_m hB5; rw [hx4_phi] at this; linarith
  have hB_ge_L4 : L4Fun x ≤ (brjunoFun 1 x).toReal := by
    have halg : (brjunoFun 1 x).toReal =
        (x - 1) * Real.log x + (1 - 3 * x) * Real.log (1 - 2 * x) +
          (5 * x - 2) * Real.log (3 * x - 1) + (1 - 3 * x) * Real.log (2 - 5 * x) +
          (2 - 5 * x) * (brjunoFun 1 x₄).toReal := by
      rw [hr1, hr2, hr3, hr4, Real.log_div h12_pos.ne' hx0.ne',
        Real.log_div h31_pos.ne' h12_pos.ne', Real.log_div h25_pos.ne' h31_pos.ne']
      simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ hx0.ne',
        mul_div_cancel₀ _ h12_pos.ne', mul_div_cancel₀ _ h31_pos.ne']; ring
    rw [halg, L4Fun]; nlinarith
  have hlog417 : Real.log (4 / 17 : ℝ) = 2 * Real.log 2 + Real.log (1 / 17) := by
    rw [show (4 / 17 : ℝ) = 2 ^ 2 * (1 / 17) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hlog534 : Real.log (5 / 34 : ℝ) = Real.log 5 - Real.log 2 + Real.log (1 / 17) := by
    rw [show (5 / 34 : ℝ) = (5 / 2) * (1 / 17) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have hlog334 : Real.log (3 / 34 : ℝ) = Real.log 3 - Real.log 2 + Real.log (1 / 17) := by
    rw [show (3 / 34 : ℝ) = (3 / 2) * (1 / 17) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have hs13 : (1 - 2 * (13 / 34) : ℝ) = 4 / 17 ∧ (3 * (13 / 34) - 1 : ℝ) = 5 / 34 ∧
      (2 - 5 * (13 / 34) : ℝ) = 3 / 34 := by norm_num
  have hL4_d_pos : 0 < L4Deriv (13 / 34) := by
    rw [L4Deriv, hs13.1, hs13.2.1, hs13.2.2, hlog417, hlog534, hlog334, phiStepMinExcess_def]
    norm_num; linarith [log_thirteen_div_thirtyfour_bounds.1, log_seventeen_inv_bounds.2,
      Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9,
      brjuno_goldenInv_toReal_bounds.2]
  have hL4_val : (brjunoFun 1 (goldenInv ^ 2)).toReal ≤ L4Fun (13 / 34) := by
    rw [L4Fun, hs13.1, hs13.2.1, hs13.2.2, hlog417, hlog534, hlog334, phiStepMinExcess_def]
    norm_num; linarith [log_thirteen_div_thirtyfour_bounds.2, log_seventeen_inv_bounds.2,
      Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9,
      brjuno_goldenInv_toReal_bounds.1, brjuno_goldenInv_sq_toReal_bounds.2]
  linarith [mvt_mono_of_deriv_nonneg hx_gt
    (fun t ht ↦ hasDerivAt_L4Fun ht.1 (ht.2.trans_lt hx_lt))
    (fun c hc ↦ (hL4_d_pos.trans_le (L4Deriv_mono ⟨le_rfl, by norm_num⟩
      ⟨hc.1.le, hc.2.trans hx_lt⟩ hc.1.le)).le)]

private lemma brjuno_ge_goldenInv_sq_on_fourth_fifth {x : ℝ} (hx_gt : 5 / 13 < x)
    (hx_lt : x < 1 / 2) (hBx : brjunoFun 1 x ≠ ⊤) :
    (brjunoFun 1 (goldenInv ^ 2)).toReal ≤ (brjunoFun 1 x).toReal := by
  have hx_third : 1 / 3 < x := by linarith
  rcases lt_trichotomy x (2 / 5) with hx_25 | rfl | hx_gt_25
  · have h12_pos : 0 < 1 - 2 * x := (by linarith); have h31_pos : 0 < 3 * x - 1 := by linarith
    set x₃ := (2 - 5 * x) / (3 * x - 1)
    have hx3_m : x₃ ∈ Ioo (0 : ℝ) (1 / 2) :=
      ⟨div_pos (by linarith) h31_pos, (div_lt_iff₀ h31_pos).mpr (by linarith)⟩
    obtain ⟨hz_ne, hcalc⟩ := brjuno_toReal_two_steps_third_half hx_third hx_lt hBx
    have hA2 : alphaGaussMap 1 ((1 - 2 * x) / x) = phiStep x₃ := by
      have h1 : alphaGaussMap 1 ((1 - 2 * x) / x) = (3 * x - 1) / (1 - 2 * x) := by
        simpa [show x - (1 - 2 * x) = 3 * x - 1 by ring] using
          alphaGaussMap_one_div_eq h12_pos (by linarith : 0 < x) (by linarith) (by linarith)
      rw [h1, show phiStep x₃ = (3 * x - 1) / (1 - 2 * x) by
        simpa [x₃, show (3 * x - 1) + (2 - 5 * x) = 1 - 2 * x by ring] using
          phiStep_div_eq h31_pos.ne' (by linarith : (3 * x - 1) + (2 - 5 * x) ≠ 0)]
    rw [hA2] at hz_ne hcalc
    have hB3 : brjunoFun 1 x₃ ≠ ⊤ :=
      (one_step_phi_ineq_local hx3_m.1 (hx3_m.2.trans (by norm_num)) hz_ne).1
    have hx2_ge : (brjunoFun 1 goldenInv).toReal + phiStepMinExcess ≤
        (brjunoFun 1 (phiStep x₃)).toReal := by linarith [phiStep_excess_ge hx3_m hB3]
    let psiMid : ℝ → ℝ := fun t ↦ phiOne t + (1 - 2 * t) * phiStepMinExcess
    have hB_ge_psi : psiMid x ≤ (brjunoFun 1 x).toReal := by
      rw [hcalc]; dsimp only [psiMid]; rw [phiOne_def]; nlinarith
    obtain ⟨hphi25, hd25_lo', hd25_hi'⟩ := phiOne_25_64_bounds
    have hpsi25 : (1464 / 1000 : ℝ) < psiMid (25 / 64) := by
      dsimp only [psiMid]; rw [phiStepMinExcess_def]; linarith
    have hd25_lo : (-0.14 : ℝ) < phiOneDeriv (25 / 64) - 2 * phiStepMinExcess := by
      rw [phiStepMinExcess_def]; linarith
    have hd25_neg : phiOneDeriv (25 / 64) - 2 * phiStepMinExcess < 0 := by
      rw [phiStepMinExcess_def]; linarith
    have hd_psi : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
        HasDerivAt psiMid (phiOneDeriv t - 2 * phiStepMinExcess) t := fun t ht ↦
      ((hasDerivAt_phiOne ht.1 ht.2).add
        ((((hasDerivAt_id t).const_mul 2).const_sub 1).mul_const phiStepMinExcess)).congr_deriv
        (by ring)
    have hpsi_ge : (brjunoFun 1 (goldenInv ^ 2)).toReal ≤ psiMid x := by
      rcases le_or_gt x (25 / 64) with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith [hpsi25, brjuno_goldenInv_sq_toReal_bounds.2]
        · linarith [hpsi25, brjuno_goldenInv_sq_toReal_bounds.2, mvt_anti_of_deriv_nonpos hlt
            (fun t ht ↦ hd_psi t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            (fun c hc ↦ by
              have := strictMonoOn_phiOneDeriv ⟨by linarith [hc.1], by linarith [hc.2]⟩
                ⟨by norm_num, by norm_num⟩ hc.2; linarith)]
      · linarith [hpsi25, brjuno_goldenInv_sq_toReal_bounds.2,
          mvt_lower_of_deriv_ge hgt (M := -0.14)
            (fun t ht ↦ hd_psi t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            (fun c hc ↦ by
              have := strictMonoOn_phiOneDeriv ⟨by norm_num, by norm_num⟩
                ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1; linarith),
          show (-0.14 : ℝ) * (2 / 5 - 25 / 64) ≤ (-0.14 : ℝ) * (x - 25 / 64) by nlinarith [hx_25]]
    exact hpsi_ge.trans hB_ge_psi
  · exfalso; apply hBx; rw [show (2 / 5 : ℝ) = ((2 / 5 : ℚ) : ℝ) by norm_num, brjunoFun_rat]
  · have hB_ge := brjuno_toReal_ge_phiOne hx_third hx_lt hBx
    have hs25' : (1 - 2 * (2 / 5) : ℝ) = 1 / 5 ∧ (2 / 5 : ℝ) / (1 / 5) = 2 := by norm_num
    have hphi25 : (brjunoFun 1 (goldenInv ^ 2)).toReal < phiOne (2 / 5) := by
      rw [phiOne_def, hs25'.1, hs25'.2, Real.log_div (by norm_num) (by norm_num)]
      linarith [Real.log_five_gt_d9, Real.log_two_lt_d9, brjuno_goldenInv_toReal_bounds.1,
        brjuno_goldenInv_sq_toReal_bounds.2]
    have hd25 : 0 < phiOneDeriv (2 / 5) := by
      rw [phiOneDeriv_def, hs25'.1, hs25'.2]
      linarith [Real.log_two_gt_d9, brjuno_goldenInv_toReal_bounds.2]
    linarith [mvt_mono_of_deriv_nonneg hx_gt_25
      (fun t ht ↦ hasDerivAt_phiOne (by linarith [ht.1]) (by linarith [ht.2]))
      (fun c hc ↦ (hd25.trans (strictMonoOn_phiOneDeriv ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1)).le)]

/-- **Corollary 4.1 (`\label{CBM}`, Subsection 4.2 `\label{PCBM}`)**:
$\min_{x \in (0, 1/2)} B_1(x) \ge B_1(1 - g) = B_1(g^2)$. -/
theorem brjunoFun_one_ge_goldenInv_sq_of_mem_Ioo :
    ∀ x ∈ Ioo (0 : ℝ) (1 / 2), brjunoFun 1 (goldenInv ^ 2) ≤ brjunoFun 1 x := by
  intro x hx; by_cases htop : brjunoFun 1 x = ⊤; · rw [htop]; exact le_top
  have hreal : (brjunoFun 1 (goldenInv ^ 2)).toReal ≤ (brjunoFun 1 x).toReal := by
    rcases le_or_gt x (goldenInv ^ 2) with hle1 | hgt1
    · obtain ⟨hy_ne, hrec⟩ := toReal_brjunoFun_one_step_local hx.1 (by linarith [hx.2]) htop
      have hC := brjuno_ge_toReal_C hy_ne
      exact (phiZero_antitone_on_goldenInvSq hx.1 hle1).trans (by nlinarith [hx.1])
    · rcases lt_trichotomy x (13 / 34) with hlt2 | rfl | hgt2
      · exact brjuno_ge_goldenInv_sq_on_second_piece hgt1 hlt2 htop
      · exfalso; apply htop
        rw [show (13 / 34 : ℝ) = ((13 / 34 : ℚ) : ℝ) by norm_num, brjunoFun_rat]
      · rcases lt_trichotomy x (5 / 13) with hlt3 | rfl | hgt3
        · exact brjuno_ge_goldenInv_sq_on_third_piece hgt2 hlt3 htop
        · exfalso; apply htop
          rw [show (5 / 13 : ℝ) = ((5 / 13 : ℚ) : ℝ) by norm_num, brjunoFun_rat]
        · exact brjuno_ge_goldenInv_sq_on_fourth_fifth hgt3 hx.2 htop
  have hg2_ne : brjunoFun 1 (goldenInv ^ 2) ≠ ⊤ := by
    rw [brjunoFun_one_goldenInv_sq]; exact ENNReal.ofReal_ne_top
  simpa using ofReal_add_le_of_toReal hg2_ne htop le_rfl (by linarith)

/-- **Corollary 4.1** ($1 - g$ form): $B_1(1 - g) \le B_1(x)$ for all $x \in (0, 1/2)$. -/
theorem brjunoFun_one_ge_one_sub_goldenInv_of_mem_Ioo :
    ∀ x ∈ Ioo (0 : ℝ) (1 / 2), brjunoFun 1 (1 - goldenInv) ≤ brjunoFun 1 x := by
  rw [one_sub_goldenInv]; exact brjunoFun_one_ge_goldenInv_sq_of_mem_Ioo

end MinOnHalf

/-! ### Local Minima at Noble Numbers: Corollary 1.5 / Corollary 4.5 -/

section NobleLocalMin

private noncomputable def blockMap (S : List ℕ) (y : ℝ) : ℝ :=
  (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch y

private lemma blockMap_cons (d : ℕ) (R : List ℕ) (y : ℝ) :
    blockMap (d :: R) y = ((d : ℝ) + blockMap R y)⁻¹ := by
  simp [blockMap, GenContFract.gaussBranch_eq_inv]

private lemma blockMap_mem_Ioo :
    ∀ (S : List ℕ), (∀ d ∈ S, 1 ≤ d) → ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 →
      blockMap S y ∈ Ioo (0 : ℝ) 1
  | [], _, _, hy => hy
  | d :: R, hS, y, hy => by
    have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (hS d List.mem_cons_self)
    have hR := blockMap_mem_Ioo R (fun b hb ↦ hS b (List.mem_cons_of_mem d hb)) hy
    rw [blockMap_cons]
    exact ⟨inv_pos.mpr (by linarith [hR.1]), inv_lt_one_of_one_lt₀ (by linarith [hR.1])⟩

private lemma blockMap_irrational_iff :
    ∀ (S : List ℕ), (∀ d ∈ S, 1 ≤ d) → ∀ {y : ℝ}, 0 < y →
      (Irrational (blockMap S y) ↔ Irrational y)
  | [], _, _, _ => Iff.rfl
  | d :: R, hS, y, hy => by
    rw [blockMap_cons, irrational_inv_iff, irrational_natCast_add_iff]
    exact blockMap_irrational_iff R (fun b hb ↦ hS b (List.mem_cons_of_mem d hb)) hy

private lemma alphaGaussMap_blockMap_cons {d : ℕ} (hd : 1 ≤ d) (R : List ℕ)
    (hR_s : ∀ b ∈ R, 1 ≤ b) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    alphaGaussMap 1 (blockMap (d :: R) y) = blockMap R y := by
  have hmem := blockMap_mem_Ioo (d :: R)
    (fun b hb ↦ by rcases List.mem_cons.mp hb with rfl | hb' <;> [exact hd; exact hR_s b hb']) hy
  have hR := blockMap_mem_Ioo R hR_s hy
  rw [alphaGaussMap_of_ne_zero hmem.1.ne', blockMap_cons, inv_inv]
  have hfl : ⌊(d : ℝ) + blockMap R y - 1 + 1⌋ = (d : ℤ) := by
    rw [show (d : ℝ) + blockMap R y - 1 + 1 = blockMap R y + (d : ℤ) by push_cast; ring,
      Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨hR.1.le, hR.2⟩, zero_add]
  rw [hfl, Int.cast_natCast, add_sub_cancel_left, abs_of_pos hR.1]

private lemma iterate_alphaGaussMap_blockMap :
    ∀ (S : List ℕ), (∀ d ∈ S, 1 ≤ d) → ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 →
      (alphaGaussMap 1)^[S.length] (blockMap S y) = y
  | [], _, _, _ => rfl
  | d :: R, hS, y, hy => by
    have hR_s : ∀ b ∈ R, 1 ≤ b := fun b hb ↦ hS b (List.mem_cons_of_mem d hb)
    rw [List.length_cons, Function.iterate_succ_apply,
      alphaGaussMap_blockMap_cons (hS d List.mem_cons_self) R hR_s hy]
    exact iterate_alphaGaussMap_blockMap R hR_s hy

private lemma contDiffOn_blockMap :
    ∀ (S : List ℕ), (∀ d ∈ S, 1 ≤ d) → ContDiffOn ℝ ⊤ (blockMap S) (Ioo (0 : ℝ) 1)
  | [], _ => contDiffOn_id
  | d :: R, hS => by
    have hR_s : ∀ b ∈ R, 1 ≤ b := fun b hb ↦ hS b (List.mem_cons_of_mem d hb)
    have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (hS d List.mem_cons_self)
    rw [show blockMap (d :: R) = fun y ↦ ((d : ℝ) + blockMap R y)⁻¹ from
      funext (blockMap_cons d R)]
    exact (contDiffOn_const.add (contDiffOn_blockMap R hR_s)).inv fun y hy ↦ by
      have := (blockMap_mem_Ioo R hR_s hy).1; linarith

private lemma alphaOrbit_blockMap_eq_drop (S : List ℕ) (hS : ∀ d ∈ S, 1 ≤ d)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∀ j : ℕ, j ≤ S.length → alphaOrbit 1 (blockMap S y) j = blockMap (S.drop j) y := by
  intro j hj; induction j generalizing S with
  | zero =>
    have hm := blockMap_mem_Ioo S hS hy
    rw [alphaOrbit_zero, alphaMod_eq_self le_rfl hm.1.le hm.2, List.drop_zero]
  | succ j ih =>
    rcases S with _ | ⟨d, R⟩; · simp at hj
    have hR_s : ∀ b ∈ R, 1 ≤ b := fun b hb ↦ hS b (List.mem_cons_of_mem d hb)
    have hm := blockMap_mem_Ioo (d :: R) hS hy; have hR := blockMap_mem_Ioo R hR_s hy
    rw [alphaOrbit_eq_iterate le_rfl hm.1.le hm.2 (j + 1), Function.iterate_succ_apply,
      alphaGaussMap_blockMap_cons (hS d List.mem_cons_self) R hR_s hy,
      ← alphaOrbit_eq_iterate le_rfl hR.1.le hR.2 j]
    exact ih R hR_s (Nat.le_of_succ_le_succ hj)

private lemma alphaBeta_blockMap_eq_prod (S : List ℕ) (hS : ∀ d ∈ S, 1 ≤ d)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∀ m ≤ S.length,
      alphaBeta 1 (blockMap S y) m = ∏ j ∈ Finset.range m, blockMap (S.drop j) y
  | 0, _ => by simp
  | m + 1, hm => by
    rw [alphaBeta_succ, Finset.prod_range_succ,
      alphaBeta_blockMap_eq_prod S hS hy m (Nat.le_of_succ_le hm),
      alphaOrbit_blockMap_eq_drop S hS hy m (Nat.lt_of_succ_le hm).le]

private lemma blockMap_image_Ioo_nhds :
    ∀ (S : List ℕ), (∀ d ∈ S, 1 ≤ d) → ∀ {a y b : ℝ}, 0 ≤ a → a < y → y < b → b ≤ 1 →
      ∃ a' b', 0 ≤ a' ∧ a' < blockMap S y ∧ blockMap S y < b' ∧ b' ≤ 1 ∧
        Ioo a' b' ⊆ blockMap S '' Ioo a b
  | [], _, a, y, b, ha, hay, hyb, hb => ⟨a, b, ha, hay, hyb, hb, fun z hz ↦ ⟨z, hz, rfl⟩⟩
  | d :: R, hS, a, y, b, ha, hay, hyb, hb => by
    have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (hS d List.mem_cons_self)
    obtain ⟨a', b', ha', ha'y, hyb', hb', hsub⟩ :=
      blockMap_image_Ioo_nhds R (fun c hc ↦ hS c (List.mem_cons_of_mem d hc)) ha hay hyb hb
    have hda : 0 < (d : ℝ) + a' := (by linarith); have hdb : 0 < (d : ℝ) + b' := by linarith
    refine ⟨((d : ℝ) + b')⁻¹, ((d : ℝ) + a')⁻¹, by positivity,
      by rw [blockMap_cons]; exact inv_strictAnti₀ (by linarith) (by linarith),
      by rw [blockMap_cons]; exact inv_strictAnti₀ hda (by linarith),
      inv_le_one_of_one_le₀ (by linarith), fun z hz ↦ ?_⟩
    have hz_pos : 0 < z := lt_of_le_of_lt (by positivity) hz.1
    have hinv1 : z⁻¹ < (d : ℝ) + b' := (inv_lt_comm₀ hdb hz_pos).mp hz.1
    have hinv2 : (d : ℝ) + a' < z⁻¹ := (lt_inv_comm₀ hz_pos hda).mp hz.2
    obtain ⟨w, hw, hw_eq⟩ := hsub (⟨by linarith, by linarith⟩ : z⁻¹ - (d : ℝ) ∈ Ioo a' b')
    exact ⟨w, hw, by rw [blockMap_cons, hw_eq, add_sub_cancel, inv_inv]⟩

private lemma lipschitz_on_Icc_of_contDiffOn {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsub : Icc (goldenInv - r) (goldenInv + r) ⊆ Ioo (0 : ℝ) 1)
    (hcd : ContDiffOn ℝ ⊤ f (Ioo (0 : ℝ) 1)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ Icc (goldenInv - r) (goldenInv + r),
      |f y - f goldenInv| ≤ L * |y - goldenInv| := by
  have hcont : ContinuousOn (deriv f) (Icc (goldenInv - r) (goldenInv + r)) :=
    (hcd.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono hsub
  obtain ⟨yM, _, hyM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hcont.norm
  refine ⟨‖deriv f yM‖, norm_nonneg _, fun y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ Icc (goldenInv - r) (goldenInv + r), DifferentiableAt ℝ f z := fun z hz ↦
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hz))
  simpa [Real.norm_eq_abs] using
    (convex_Icc (goldenInv - r) (goldenInv + r)).norm_image_sub_le_of_norm_deriv_le
      hdiff (fun z hz ↦ hyM hz) ⟨by linarith, by linarith⟩ hy

/-- **Corollary 1.5 / Corollary 4.5** (neighborhood inequality form): every noble number
$\nu \in \mathcal{N}$ is a local minimum of $B_1$, i.e. $B_1(\nu) \le B_1(x)$ near $\nu$. -/
theorem eventually_brjunoFun_one_ge_nhds_of_isNobleNumber (ν : ℝ) (hν : IsNobleNumber ν) :
    ∀ᶠ x in nhds ν, brjunoFun 1 ν ≤ brjunoFun 1 x := by
  rw [isNobleNumber_iff_exists_block] at hν; obtain ⟨a₀, S, hS, rfl⟩ := hν
  have hshift : (∀ᶠ x in nhds (blockMap S goldenInv),
      brjunoFun 1 (blockMap S goldenInv) ≤ brjunoFun 1 x) →
      ∀ᶠ x in nhds ((a₀ : ℝ) + blockMap S goldenInv),
        brjunoFun 1 ((a₀ : ℝ) + blockMap S goldenInv) ≤ brjunoFun 1 x := fun hloc ↦ by
    have htend : Tendsto (fun x : ℝ ↦ x - (a₀ : ℝ))
        (nhds ((a₀ : ℝ) + blockMap S goldenInv)) (nhds (blockMap S goldenInv)) := by
      simpa using (continuous_sub_right (a₀ : ℝ)).tendsto ((a₀ : ℝ) + blockMap S goldenInv)
    filter_upwards [htend.eventually hloc] with x hx
    rw [← brjunoFun_add_intCast 1 (x - (a₀ : ℝ)) a₀, sub_add_cancel] at hx
    rwa [add_comm, brjunoFun_add_intCast]
  apply hshift; rcases S with _ | ⟨d₀, R⟩
  · exact Filter.Eventually.of_forall fun x ↦ brjunoFun_one_ge_goldenInv x
  · let S := d₀ :: R; let K := S.length - 1
    have hK : K + 1 = S.length := by simp [K, S]
    let βS : ℝ → ℝ := fun y ↦ alphaBeta 1 (blockMap S y) (K + 1)
    let FS : ℝ → ℝ := fun y ↦ brjunoPartialSum 1 (blockMap S y) K
    have hS_drop : ∀ j, ∀ b ∈ S.drop j, 1 ≤ b := fun _ b hb ↦ hS b (List.mem_of_mem_drop hb)
    have hβ_eq : ∀ y ∈ Ioo (0 : ℝ) 1,
        βS y = ∏ j ∈ Finset.range (K + 1), blockMap (S.drop j) y :=
      fun y hy ↦ alphaBeta_blockMap_eq_prod S hS hy (K + 1) hK.le
    have hβ_pos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < βS y := fun y hy ↦ by
      rw [hβ_eq y hy]
      exact Finset.prod_pos fun j _ ↦ (blockMap_mem_Ioo (S.drop j) (hS_drop j) hy).1
    have hβ_cd : ContDiffOn ℝ ⊤ βS (Ioo (0 : ℝ) 1) :=
      (contDiffOn_prod fun j _ ↦ contDiffOn_blockMap (S.drop j) (hS_drop j)).congr
        fun y hy ↦ hβ_eq y hy
    have hF_cd : ContDiffOn ℝ ⊤ FS (Ioo (0 : ℝ) 1) := by
      have hsum_cd : ContDiffOn ℝ ⊤ (fun y : ℝ ↦ ∑ j ∈ Finset.range (K + 1),
          (∏ i ∈ Finset.range j, blockMap (S.drop i) y) *
            (-Real.log (blockMap (S.drop j) y))) (Ioo (0 : ℝ) 1) :=
        ContDiffOn.sum fun j _ ↦
          (contDiffOn_prod fun i _ ↦ contDiffOn_blockMap (S.drop i) (hS_drop i)).mul
            ((Real.contDiffOn_log.comp (contDiffOn_blockMap (S.drop j) (hS_drop j)) fun y hy ↦
              (blockMap_mem_Ioo (S.drop j) (hS_drop j) hy).1.ne').neg)
      refine hsum_cd.congr fun y hy ↦ ?_; dsimp only [FS]; rw [brjunoPartialSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ S.length := by have := Finset.mem_range.mp hj; omega
      rw [alphaBeta_blockMap_eq_prod S hS hy j hj_le,
        alphaOrbit_blockMap_eq_drop S hS hy j hj_le, one_div, Real.log_inv]
    let r : ℝ := min (goldenInv / 2) ((1 - goldenInv) / 2)
    have hr_pos : 0 < r := lt_min (by linarith [goldenInv_pos]) (by linarith [goldenInv_lt_one])
    have hIcc_sub : Icc (goldenInv - r) (goldenInv + r) ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦
      ⟨by linarith [hy.1, min_le_left (goldenInv / 2) ((1 - goldenInv) / 2), goldenInv_pos],
        by linarith [hy.2, min_le_right (goldenInv / 2) ((1 - goldenInv) / 2), goldenInv_lt_one]⟩
    obtain ⟨LF, hLF, hF_bound⟩ := lipschitz_on_Icc_of_contDiffOn hr_pos hIcc_sub hF_cd
    obtain ⟨Lβ, hLβ, hβ_bound⟩ := lipschitz_on_Icc_of_contDiffOn hr_pos hIcc_sub hβ_cd
    have hβg_pos : 0 < βS goldenInv := hβ_pos goldenInv ⟨goldenInv_pos, goldenInv_lt_one⟩
    obtain ⟨c, hc_pos, hcusp⟩ := brjunoFun_one_cusp_min_goldenInv
    let C := (brjunoFun 1 goldenInv).toReal; let M : ℝ := LF + Lβ * C + 1
    have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg; have hM_pos : 0 < M := by positivity
    let δ : ℝ := min r (min (βS goldenInv / (2 * (Lβ + 1))) ((βS goldenInv * c / (2 * M)) ^ 2))
    have hδ_pos : 0 < δ := lt_min hr_pos (lt_min (by positivity) (sq_pos_of_pos (by positivity)))
    have hδ_r : δ ≤ r := min_le_left _ _
    have hsub_δ : Ioo (goldenInv - δ) (goldenInv + δ) ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦
      hIcc_sub ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsplit : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → Irrational y → brjunoFun 1 y ≠ ⊤ →
        brjunoFun 1 (blockMap S y) ≠ ⊤ ∧
          (brjunoFun 1 (blockMap S y)).toReal = FS y + βS y * (brjunoFun 1 y).toReal := by
      intro y hy hy_irr hBy
      have hψ_irr := (blockMap_irrational_iff S hS hy.1).mpr hy_irr
      have hψ_mem := blockMap_mem_Ioo S hS hy
      have hs := brjunoFun_eq_partialSum_add (by norm_num) le_rfl hψ_irr hψ_mem.1 hψ_mem.2 K
      rw [hK, iterate_alphaGaussMap_blockMap S hS hy, ← hK] at hs
      refine ⟨by rw [hs]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBy⟩, ?_⟩
      rw [hs, ENNReal.toReal_add ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBy),
          ENNReal.toReal_ofReal (brjunoPartialSum_nonneg (by norm_num) le_rfl hψ_irr K),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (alphaBeta_nonneg 1 (blockMap S y) (K + 1))]
    have hg_irr : Irrational goldenInv := by
      rw [goldenInv_eq_goldenRatio_sub_one]
      simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)
    have hBy_ne_g : brjunoFun 1 goldenInv ≠ ⊤ := by rw [brjunoFun_one_goldenInv]; simp
    obtain ⟨hψg_ne, hFg_real⟩ := hsplit ⟨goldenInv_pos, goldenInv_lt_one⟩ hg_irr hBy_ne_g
    obtain ⟨a', b', _, ha'g, hgb', _, h_img⟩ :=
      blockMap_image_Ioo_nhds S hS (a := goldenInv - δ) (y := goldenInv) (b := goldenInv + δ)
        (by linarith [min_le_left (goldenInv / 2) ((1 - goldenInv) / 2), goldenInv_pos])
        (by linarith) (by linarith)
        (by linarith [min_le_right (goldenInv / 2) ((1 - goldenInv) / 2), goldenInv_lt_one])
    refine Filter.eventually_of_mem (Ioo_mem_nhds ha'g hgb') fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := h_img hx
    by_cases hy_irr : Irrational y
    · by_cases hBy_top : brjunoFun 1 y = ⊤
      · have hψ_irr := (blockMap_irrational_iff S hS (hsub_δ hy).1).mpr hy_irr
        have hψ_mem := blockMap_mem_Ioo S hS (hsub_δ hy)
        have hs := brjunoFun_eq_partialSum_add (by norm_num) le_rfl hψ_irr hψ_mem.1 hψ_mem.2 K
        rw [hK, iterate_alphaGaussMap_blockMap S hS (hsub_δ hy), ← hK] at hs
        rw [hs, hBy_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hβ_pos y (hsub_δ hy))).ne',
          add_top]; exact le_top
      · obtain ⟨hψy_ne, hFy_real⟩ := hsplit (hsub_δ hy) hy_irr hBy_top
        have hy_Icc : y ∈ Icc (goldenInv - r) (goldenInv + r) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hcusp_real : c * Real.sqrt |y - goldenInv| ≤ (brjunoFun 1 y).toReal - C := by
          have hc_mem := hcusp y (hsub_δ hy)
          rw [← ENNReal.ofReal_toReal hBy_ne_g, ← ENNReal.ofReal_toReal hBy_top,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg
              (mul_nonneg hc_pos.le (Real.sqrt_nonneg _)),
            ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hc_mem
          linarith
        have hβ_diff := (abs_sub_le_iff.mp (hβ_bound y hy_Icc)).2
        have hF_diff := (abs_sub_le_iff.mp (hF_bound y hy_Icc)).2
        have hβy_ge : βS goldenInv / 2 ≤ βS y := by
          have hδ1 : δ ≤ βS goldenInv / (2 * (Lβ + 1)) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have h2 : |y - goldenInv| * (2 * (Lβ + 1)) ≤ βS goldenInv := (le_div_iff₀
            (by positivity)).mp (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          nlinarith [abs_nonneg (y - goldenInv)]
        have hsqrt_bound :
            M * |y - goldenInv| ≤ (βS goldenInv / 2) * (c * Real.sqrt |y - goldenInv|) := by
          have hδ2 : δ ≤ (βS goldenInv * c / (2 * M)) ^ 2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hsq : Real.sqrt |y - goldenInv| ≤ βS goldenInv * c / (2 * M) :=
            Real.sqrt_le_iff.mpr
              ⟨by positivity, abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
          calc M * |y - goldenInv|
              = M * Real.sqrt |y - goldenInv| * Real.sqrt |y - goldenInv| := by
                rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
            _ ≤ M * (βS goldenInv * c / (2 * M)) * Real.sqrt |y - goldenInv| := by gcongr
            _ = (βS goldenInv / 2) * (c * Real.sqrt |y - goldenInv|) := by
                field_simp [hM_pos.ne']
        have hterm2 : (βS goldenInv / 2) * (c * Real.sqrt |y - goldenInv|) ≤
            βS y * ((brjunoFun 1 y).toReal - C) :=
          (mul_le_mul_of_nonneg_right hβy_ge (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hcusp_real (by linarith))
        have hterm3 : -(Lβ * C * |y - goldenInv|) ≤ (βS y - βS goldenInv) * C := by nlinarith
        simpa using ofReal_add_le_of_toReal hψg_ne hψy_ne le_rfl
          (by rw [hFy_real, hFg_real]; nlinarith [abs_nonneg (y - goldenInv)])
    · rw [brjunoFun_of_not_irrational fun h ↦
        hy_irr ((blockMap_irrational_iff S hS (hsub_δ hy).1).mp h)]; exact le_top

/-- **Corollary 1.5 / Corollary 4.5** (`IsLocalMin` form): every noble number $\nu \in \mathcal{N}$
is a local minimum of $B_1$. -/
theorem isLocalMin_brjunoFun_one_of_isNobleNumber (ν : ℝ) (hν : IsNobleNumber ν) :
    IsLocalMin (brjunoFun 1) ν :=
  eventually_brjunoFun_one_ge_nhds_of_isNobleNumber ν hν

end NobleLocalMin

end Papers.arxiv_2401_17679
