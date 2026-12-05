module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2406_13328.QuotientSubordinationNumerator
import Papers.arxiv_2406_13328.QuotientSubordinationPoly
import Papers.arxiv_2406_13328.QuotientSubordinationRayLower

/-!
# Boundary-Ray Integral Inequality for $\mathcal{G}(\alpha)$ ($1 < \alpha \le 2$)

Miller--Mocanu boundary-ray positivity estimate for `QuotientSubordination.lean`:
- `re_ray_integrals_mul_conj_pos`: for $p \in (0, 1]$ and $u, v \in B(1, 1)$,
  $$\Re\!\left(\left(\int_0^1 t (1 - t + t u)^p\,dt\right)
    \overline{\left(\int_0^1 ((1 - t)u + t v)^p\,dt\right)}\right) > 0.$$
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2406_13328

section RayBoundary

private lemma ray_ar_alg
    {u_im y k s c p Bar u_re vx0 K zstar_v0 D0_v0 Pos0_v0 Pos1_v0 Neg_v0 A0 A1 : ℝ}
    (hu : u_im ≠ 0) (hk1 : k + 1 ≠ 0)
    (hD0 : D0_v0 ≠ 0) (hy : y = k * u_im) (hure : u_re = (1 + s) * u_im ^ 2 / 2)
    (hvx0 : vx0 = y ^ 2 / 2) (hK : K = 2 * c * u_im)
    (hzs : zstar_v0 = (y * u_re + u_im * vx0) / (u_im + y))
    (hD0_eq : D0_v0 = zstar_v0 + K * y - vx0)
    (hPos0 : Pos0_v0 = (u_im / (u_im + y)) * (zstar_v0 + u_re + p * K * u_im) / 2)
    (hPos1 : Pos1_v0 = (y / (u_im + y)) * zstar_v0 ^ 2 / (2 * D0_v0))
    (hNeg : Neg_v0 = (y / (u_im + y)) * (K * y - vx0) ^ 2 / (2 * D0_v0))
    (hA0 : A0 = 16 * c ^ 2 * p - 4 * c * k * p + 4 * c * k + 4 * c * p + 4 * c + 1)
    (hA1 : A1 = 4 * c * k + 2 * c * p + 2 * c + k + 1) :
    Bar * (Pos0_v0 + Pos1_v0) * zstar_v0 * y - Neg_v0 * D0_v0 * (u_im * (9 + 4 * s) / 8) =
      (k ^ 3 * u_im ^ 7 / (128 * (k + 1) ^ 4 * D0_v0)) *
        (((k + 1) ^ 3 * (8 * Bar * A0 - 9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1))) +
          ((k + 1) ^ 2 * (8 * Bar * (A0 + 2 * A1) -
            k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13))) * s +
          (4 * ((k + 1) * (2 * Bar * (2 * A1 + (k + 1) ^ 2) -
            k * (4 * c - k) ^ 2 * (k + 1)))) * s ^ 2 +
          (8 * Bar * (k + 1) ^ 2) * s ^ 3) := by
  have huy' : u_im + y = (k + 1) * u_im := by rw [hy]; ring
  have hzs' : zstar_v0 = k * u_im ^ 2 * (k + 1 + s) / (2 * (k + 1)) := by
    rw [hzs, hvx0, huy', hy, hure]
    field_simp [hu, hk1]
    ring
  have hD0_val : D0_v0 = k * u_im ^ 2 * ((k + 1) * (1 + 4 * c - k) + s) / (2 * (k + 1)) := by
    rw [hD0_eq, hzs', hvx0, hy, hK]
    field_simp [hk1]
    ring
  have hPD : (Pos0_v0 + Pos1_v0) * D0_v0 =
      k * u_im ^ 4 * ((k + 1) * A0 + 2 * A1 * s + (k + 1) * s ^ 2) / (8 * (k + 1) ^ 2) := by
    have h1 : Pos1_v0 * D0_v0 = (y / (u_im + y)) * zstar_v0 ^ 2 / 2 := by
      rw [hPos1]; field_simp [hD0]
    rw [add_mul, h1, hPos0, hD0_val, hzs', huy', hy, hure, hK, hA0, hA1]
    field_simp [hu, hk1]
    ring
  have hND : Neg_v0 * D0_v0 = k ^ 3 * u_im ^ 4 * (4 * c - k) ^ 2 / (8 * (k + 1)) := by
    have h1 : Neg_v0 * D0_v0 = (y / (u_im + y)) * (K * y - vx0) ^ 2 / 2 := by
      rw [hNeg]; field_simp [hD0]
    rw [h1, huy', hvx0, hy, hK]
    field_simp [hu, hk1]
    ring
  apply mul_right_cancel₀ hD0
  set P := (((k + 1) ^ 3 * (8 * Bar * A0 - 9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1))) +
      ((k + 1) ^ 2 * (8 * Bar * (A0 + 2 * A1) -
        k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13))) * s +
      (4 * ((k + 1) * (2 * Bar * (2 * A1 + (k + 1) ^ 2) -
        k * (4 * c - k) ^ 2 * (k + 1)))) * s ^ 2 +
      (8 * Bar * (k + 1) ^ 2) * s ^ 3)
  have hL : (Bar * (Pos0_v0 + Pos1_v0) * zstar_v0 * y -
      Neg_v0 * D0_v0 * (u_im * (9 + 4 * s) / 8)) * D0_v0 =
      Bar * ((Pos0_v0 + Pos1_v0) * D0_v0) * zstar_v0 * y -
      (Neg_v0 * D0_v0) * (u_im * (9 + 4 * s) / 8) * D0_v0 := by ring
  have hR : (k ^ 3 * u_im ^ 7 / (128 * (k + 1) ^ 4 * D0_v0) * P) * D0_v0 =
      k ^ 3 * u_im ^ 7 / (128 * (k + 1) ^ 4) * P := by field_simp [hD0]
  rw [hL, hR, hPD, hND, hzs', hy, hD0_val]
  dsimp only [P]
  field_simp [hk1]
  ring

private lemma ray_rl_bound
    {p p_lo c Brl y k K u_im u_re vx0 zstar_v0 D0_v0 Pos0_v0 Pos1_v0 Neg_v0 Pos0 Pos1 Neg : ℝ}
    {p100 c100 Brl100 : ℤ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hc_eq : c = (c100 : ℝ) / 100)
    (hBrl_eq : Brl = (Brl100 : ℝ) / 100)
    (hp_ge : p_lo ≤ p) (hp0 : 0 < p) (hc0 : 0 < c) (hBrl0 : 0 < Brl)
    (hP_rl0 : 0 ≤ polyEvalZ (polyRL0Z c100 p100 Brl100) (100 * k))
    (huy : 0 < u_im) (huy_re : u_im ^ 2 / 2 < u_re) (hy : 0 < y)
    (hk_pos : 0 < k) (hkc : k ≤ 4 * c) (hy_k : y = k * u_im)
    (hvx0 : vx0 = y ^ 2 / 2) (hK : K = 2 * c * u_im)
    (hzs : zstar_v0 = (y * u_re + u_im * vx0) / (u_im + y))
    (hD0_eq : D0_v0 = zstar_v0 + K * y - vx0)
    (hPos0_eq : Pos0_v0 = (u_im / (u_im + y)) * (zstar_v0 + u_re + p * K * u_im) / 2)
    (hPos1_eq : Pos1_v0 = (y / (u_im + y)) * zstar_v0 ^ 2 / (2 * D0_v0))
    (hNeg_eq : Neg_v0 = (y / (u_im + y)) * (K * y - vx0) ^ 2 / (2 * D0_v0))
    (hD0_v0_pos : 0 < D0_v0)
    (hPos0_le : Pos0_v0 ≤ Pos0) (hPos1_le : Pos1_v0 ≤ Pos1) (hNeg_le : Neg ≤ Neg_v0) :
    Neg ≤ Brl * (Pos0 + Pos1) := by
  let ux0 : ℝ := u_im ^ 2 / 2
  let zstar0 : ℝ := (y * ux0 + u_im * vx0) / (u_im + y)
  let D00 : ℝ := zstar0 + K * y - vx0
  let Pos00 : ℝ := (u_im / (u_im + y)) * (zstar0 + ux0 + p * K * u_im) / 2
  let Pos10 : ℝ := (y / (u_im + y)) * zstar0 ^ 2 / (2 * D00)
  let Neg0 : ℝ := (y / (u_im + y)) * (K * y - vx0) ^ 2 / (2 * D00)
  have hzstar0_pos : 0 < zstar0 := by dsimp [zstar0, ux0]; rw [hvx0]; positivity
  have hKy_vx0_nn : 0 ≤ K * y - vx0 := by
    rw [hK, hvx0, hy_k, show 2 * c * u_im * (k * u_im) - (k * u_im) ^ 2 / 2 =
      u_im ^ 2 * k * (4 * c - k) / 2 by ring]
    have hsub : 0 ≤ 4 * c - k := sub_nonneg.mpr hkc
    positivity
  have hD00_pos : 0 < D00 := by dsimp [D00]; linarith only [hzstar0_pos, hKy_vx0_nn]
  have hzstar0_le : zstar0 ≤ zstar_v0 := by
    dsimp [zstar0, ux0]; rw [hzs]
    have hmul : y * (u_im ^ 2 / 2) ≤ y * u_re := mul_le_mul_of_nonneg_left huy_re.le hy.le
    exact div_le_div_of_nonneg_right (by linarith only [hmul]) (by positivity)
  have hD00_le : D00 ≤ D0_v0 := by dsimp [D00]; rw [hD0_eq]; linarith only [hzstar0_le]
  have hNegD_eq : Neg_v0 * D0_v0 = Neg0 * D00 := by
    have h1 : Neg_v0 * D0_v0 = (y / (u_im + y)) * (K * y - vx0) ^ 2 / 2 := by
      rw [hNeg_eq]; field_simp [hD0_v0_pos.ne']
    have h2 : Neg0 * D00 = (y / (u_im + y)) * (K * y - vx0) ^ 2 / 2 := by
      dsimp [Neg0]; field_simp [hD00_pos.ne']
    rw [h1, h2]
  have hPosD_le : D00 * (Pos00 + Pos10) ≤ D0_v0 * (Pos0_v0 + Pos1_v0) := by
    have hu_re_pos : 0 < u_re := lt_of_le_of_lt (by positivity) huy_re
    have hK_nn : 0 ≤ K := by rw [hK]; positivity
    have hzstar_v0_pos : 0 < zstar_v0 := hzstar0_pos.trans_le hzstar0_le
    have h1 : Pos00 * D00 ≤ Pos0_v0 * D0_v0 := by
      refine mul_le_mul ?_ hD00_le hD00_pos.le ?_
      · dsimp [Pos00, ux0]; rw [hPos0_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith only [hzstar0_le, huy_re]) (div_nonneg huy.le (by positivity)))
          (by norm_num)
      · rw [hPos0_eq]; positivity
    have h2 : Pos10 * D00 ≤ Pos1_v0 * D0_v0 := by
      have ha : Pos10 * D00 = (y / (u_im + y)) * zstar0 ^ 2 / 2 := by
        dsimp [Pos10]; field_simp [hD00_pos.ne']
      have hb : Pos1_v0 * D0_v0 = (y / (u_im + y)) * zstar_v0 ^ 2 / 2 := by
        rw [hPos1_eq]; field_simp [hD0_v0_pos.ne']
      rw [ha, hb]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith only [hzstar0_pos, hzstar0_le]) hzstar0_le)
        (div_nonneg hy.le (by positivity))) (by norm_num)
    linarith only [h1, h2]
  have hpoly_nn : 0 ≤ Brl * (16 * c ^ 2 * p - 4 * c * k * p + 4 * c * k + 4 * c * p +
      4 * c + 1) - k ^ 2 * (4 * c - k) ^ 2 := by
    have hid_rl0 : polyEvalZ (polyRL0Z c100 p100 Brl100) (100 * k) =
        10 ^ 11 * (Brl * (16 * c ^ 2 * p_lo - 4 * c * k * p_lo + 4 * c * k +
          4 * c * p_lo + 4 * c + 1) - k ^ 2 * (4 * c - k) ^ 2) :=
      polyEvalZ_polyRL0Z_scaled hp_lo hc_eq hBrl_eq
    rw [hid_rl0] at hP_rl0
    have hlo : 0 ≤ Brl * (16 * c ^ 2 * p_lo - 4 * c * k * p_lo + 4 * c * k +
        4 * c * p_lo + 4 * c + 1) - k ^ 2 * (4 * c - k) ^ 2 := by linarith only [hP_rl0]
    have hdiff : (Brl * (16 * c ^ 2 * p - 4 * c * k * p + 4 * c * k + 4 * c * p + 4 * c + 1) -
          k ^ 2 * (4 * c - k) ^ 2) -
        (Brl * (16 * c ^ 2 * p_lo - 4 * c * k * p_lo + 4 * c * k + 4 * c * p_lo +
          4 * c + 1) - k ^ 2 * (4 * c - k) ^ 2) =
        Brl * (4 * c * (4 * c - k + 1) * (p - p_lo)) := by ring
    have hmono : 0 ≤ Brl * (4 * c * (4 * c - k + 1) * (p - p_lo)) :=
      mul_nonneg hBrl0.le (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hkc]))
        (sub_nonneg.mpr hp_ge))
    linarith only [hlo, hdiff, hmono]
  have hid_base : Brl * (D00 * (Pos00 + Pos10)) - Neg0 * D00 =
      (u_im ^ 4 * k / (8 * (k + 1))) *
        (Brl * (16 * c ^ 2 * p - 4 * c * k * p + 4 * c * k + 4 * c * p + 4 * c + 1) -
          k ^ 2 * (4 * c - k) ^ 2) := by
    have h1 : Brl * (D00 * (Pos00 + Pos10)) - Neg0 * D00 =
        Brl * (D00 * Pos00 + (y / (u_im + y)) * zstar0 ^ 2 / 2) -
        (y / (u_im + y)) * (K * y - vx0) ^ 2 / 2 := by
      dsimp [Pos10, Neg0]; field_simp [hD00_pos.ne']
    rw [h1]
    dsimp [D00, Pos00, zstar0, ux0]
    rw [hvx0, hK, hy_k]
    field_simp [huy.ne', hk_pos.ne', show k + 1 ≠ 0 by positivity,
      show u_im + k * u_im ≠ 0 by positivity]
    ring
  have hcore : Neg0 * D00 ≤ Brl * (D00 * (Pos00 + Pos10)) := by
    have hnn : 0 ≤ Brl * (D00 * (Pos00 + Pos10)) - Neg0 * D00 := by
      rw [hid_base]; exact mul_nonneg (by positivity) hpoly_nn
    exact sub_nonneg.mp hnn
  have hstep : Neg_v0 * D0_v0 ≤ Brl * (D0_v0 * (Pos0_v0 + Pos1_v0)) := by
    calc
      Neg_v0 * D0_v0 = Neg0 * D00 := hNegD_eq
      _ ≤ Brl * (D00 * (Pos00 + Pos10)) := hcore
      _ ≤ Brl * (D0_v0 * (Pos0_v0 + Pos1_v0)) := mul_le_mul_of_nonneg_left hPosD_le hBrl0.le
  have hv0_bd : Neg_v0 ≤ Brl * (Pos0_v0 + Pos1_v0) := by
    have h1 : Neg_v0 * D0_v0 ≤ (Brl * (Pos0_v0 + Pos1_v0)) * D0_v0 := by linarith only [hstep]
    exact le_of_mul_le_mul_right h1 hD0_v0_pos
  exact hNeg_le.trans (hv0_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hPos0_le hPos1_le)
    hBrl0.le))

private lemma ray_ar_bound
    {p p_lo c Bar y k K vx0 zstar_v0 D0_v0 Pos0_v0 Pos1_v0 Neg_v0 zstar D0 Pos0 Pos1 Neg mneg : ℝ}
    {p100 c100 Bar100 : ℤ} {u : ℂ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hc_eq : c = (c100 : ℝ) / 100)
    (hBar_eq : Bar = (Bar100 : ℝ) / 100)
    (hp_ge : p_lo ≤ p) (hp0 : 0 < p) (hc0 : 0 < c) (hBar1 : 1 ≤ Bar)
    (hP_p0 : 0 ≤ polyEvalZ (polyP0Z c100 p100 Bar100) (100 * k))
    (hP_p1 : 0 ≤ polyEvalZ (polyP1Z c100 p100 Bar100) (100 * k))
    (hP_p2 : 0 ≤ polyEvalZ (polyP2Z c100 p100 Bar100) (100 * k))
    (huy : 0 < u.im) (huy1 : u.im < 1) (huy_re : u.im ^ 2 / 2 < u.re)
    (hy : 0 < y) (hk_pos : 0 < k) (hkc : k ≤ 4 * c) (hy_k : y = k * u.im)
    (hvx0 : vx0 = y ^ 2 / 2) (hK : K = 2 * c * u.im)
    (hzs : zstar_v0 = (y * u.re + u.im * vx0) / (u.im + y))
    (hD0_eq : D0_v0 = zstar_v0 + K * y - vx0)
    (hPos0_eq : Pos0_v0 = (u.im / (u.im + y)) * (zstar_v0 + u.re + p * K * u.im) / 2)
    (hPos1_eq : Pos1_v0 = (y / (u.im + y)) * zstar_v0 ^ 2 / (2 * D0_v0))
    (hNeg_eq : Neg_v0 = (y / (u.im + y)) * (K * y - vx0) ^ 2 / (2 * D0_v0))
    (hzstar_v0_pos : 0 < zstar_v0) (hD0_v0_pos : 0 < D0_v0) (hD0_pos : 0 < D0)
    (hzstar_le : zstar_v0 ≤ zstar) (hPos0_le : Pos0_v0 ≤ Pos0) (hPos1_le : Pos1_v0 ≤ Pos1)
    (hNegD_le : Neg * D0 ≤ Neg_v0 * D0_v0) (hmneg : mneg = zstar * y / D0) :
    Neg * ‖u‖ ≤ Bar * (Pos0 + Pos1) * mneg := by
  let s : ℝ := 2 * (u.re - u.im ^ 2 / 2) / u.im ^ 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hure_s : u.re = (1 + s) * u.im ^ 2 / 2 := by
    dsimp [s]; field_simp [huy.ne']; ring
  have hnorm_u_ub : ‖u‖ ≤ u.im * (9 + 4 * s) / 8 := by
    have hns : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq : ‖u‖ ^ 2 ≤ (u.im * (9 + 4 * s) / 8) ^ 2 := by
      rw [hns, hure_s]
      have hdiff_id : (u.im * (9 + 4 * s) / 8) ^ 2 - (((1 + s) * u.im ^ 2 / 2) ^ 2 + u.im ^ 2) =
          u.im ^ 2 * ((1 / 64 + (1 - u.im ^ 2) / 4) +
            ((5 / 8) + (1 - u.im ^ 2) / 2) * s + (1 - u.im ^ 2) * s ^ 2 / 4) := by ring
      have h1u : 0 < 1 - u.im ^ 2 := by nlinarith only [huy, huy1]
      have hrhs : 0 ≤ u.im ^ 2 * ((1 / 64 + (1 - u.im ^ 2) / 4) +
          ((5 / 8) + (1 - u.im ^ 2) / 2) * s + (1 - u.im ^ 2) * s ^ 2 / 4) := by positivity
      linarith only [hdiff_id, hrhs]
    exact le_of_sq_le_sq hsq (by positivity)
  let A0 : ℝ := 16 * c ^ 2 * p - 4 * c * k * p + 4 * c * k + 4 * c * p + 4 * c + 1
  let A1 : ℝ := 4 * c * k + 2 * c * p + 2 * c + k + 1
  have hP0_nn : 0 ≤ (k + 1) ^ 3 * (8 * Bar * A0 - 9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1)) := by
    let A0_lo : ℝ := 16 * c ^ 2 * p_lo - 4 * c * k * p_lo + 4 * c * k + 4 * c * p_lo +
      4 * c + 1
    have hid : polyEvalZ (polyP0Z c100 p100 Bar100) (100 * k) =
        10 ^ 18 * ((k + 1) ^ 3 * (8 * Bar * A0_lo -
          9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1))) :=
      polyEvalZ_polyP0Z_scaled hp_lo hc_eq hBar_eq
    rw [hid] at hP_p0
    have hlo : 0 ≤ (k + 1) ^ 3 * (8 * Bar * A0_lo -
        9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1)) := by linarith only [hP_p0]
    have hA_mono : A0_lo ≤ A0 := by
      have hdiff : A0 - A0_lo = 4 * c * (4 * c - k + 1) * (p - p_lo) := by
        dsimp [A0_lo, A0]; ring
      have hk4 : 0 ≤ 4 * c - k := by linarith only [hkc]
      have hfac : 0 ≤ 4 * c * (4 * c - k + 1) * (p - p_lo) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith only [hk4])) (sub_nonneg.mpr hp_ge)
      linarith only [hdiff, hfac]
    have hpow3 : 0 ≤ (k + 1) ^ 3 := pow_nonneg (by positivity) 3
    have hstep0 : 8 * Bar * A0_lo - 9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1) ≤
        8 * Bar * A0 - 9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1) := by
      have h8B : 0 ≤ 8 * Bar := by linarith only [hBar1]
      have hmul : 8 * Bar * A0_lo ≤ 8 * Bar * A0 := mul_le_mul_of_nonneg_left hA_mono h8B
      linarith only [hmul]
    exact hlo.trans (mul_le_mul_of_nonneg_left hstep0 hpow3)
  have hP1_nn : 0 ≤ (k + 1) ^ 2 * (8 * Bar * (A0 + 2 * A1) -
      k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13)) := by
    let A0_lo : ℝ := 16 * c ^ 2 * p_lo - 4 * c * k * p_lo + 4 * c * k + 4 * c * p_lo +
      4 * c + 1
    let A1_lo : ℝ := 4 * c * k + 2 * c * p_lo + 2 * c + k + 1
    have hid : polyEvalZ (polyP1Z c100 p100 Bar100) (100 * k) =
        10 ^ 16 * ((k + 1) ^ 2 * (8 * Bar * (A0_lo + 2 * A1_lo) -
          k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13))) :=
      polyEvalZ_polyP1Z_scaled hp_lo hc_eq hBar_eq
    rw [hid] at hP_p1
    have hlo : 0 ≤ (k + 1) ^ 2 * (8 * Bar * (A0_lo + 2 * A1_lo) -
        k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13)) := by linarith only [hP_p1]
    have hA_mono : A0_lo + 2 * A1_lo ≤ A0 + 2 * A1 := by
      have hdiff : (A0 + 2 * A1) - (A0_lo + 2 * A1_lo) =
          4 * c * (4 * c - k + 2) * (p - p_lo) := by
        dsimp [A0_lo, A1_lo, A0, A1]; ring
      have hk4 : 0 ≤ 4 * c - k := by linarith only [hkc]
      have hfac : 0 ≤ 4 * c * (4 * c - k + 2) * (p - p_lo) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith only [hk4])) (sub_nonneg.mpr hp_ge)
      linarith only [hdiff, hfac]
    have hpow2 : 0 ≤ (k + 1) ^ 2 := pow_nonneg (by positivity) 2
    have hstep1 : 8 * Bar * (A0_lo + 2 * A1_lo) -
          k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13) ≤
        8 * Bar * (A0 + 2 * A1) -
          k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13) := by
      have h8B : 0 ≤ 8 * Bar := by linarith only [hBar1]
      have hmul : 8 * Bar * (A0_lo + 2 * A1_lo) ≤ 8 * Bar * (A0 + 2 * A1) :=
        mul_le_mul_of_nonneg_left hA_mono h8B
      linarith only [hmul]
    exact hlo.trans (mul_le_mul_of_nonneg_left hstep1 hpow2)
  have hP2_nn : 0 ≤ (k + 1) * (2 * Bar * (2 * A1 + (k + 1) ^ 2) -
      k * (4 * c - k) ^ 2 * (k + 1)) := by
    let A1_lo : ℝ := 4 * c * k + 2 * c * p_lo + 2 * c + k + 1
    have hid : polyEvalZ (polyP2Z c100 p100 Bar100) (100 * k) =
        10 ^ 13 * ((k + 1) * (2 * Bar * (2 * A1_lo + (k + 1) ^ 2) -
          k * (4 * c - k) ^ 2 * (k + 1))) :=
      polyEvalZ_polyP2Z_scaled hp_lo hc_eq hBar_eq
    rw [hid] at hP_p2
    have hlo : 0 ≤ (k + 1) * (2 * Bar * (2 * A1_lo + (k + 1) ^ 2) -
        k * (4 * c - k) ^ 2 * (k + 1)) := by linarith only [hP_p2]
    have hA_mono : A1_lo ≤ A1 := by
      have hdiff : A1 - A1_lo = 2 * c * (p - p_lo) := by dsimp [A1_lo, A1]; ring
      have hfac : 0 ≤ 2 * c * (p - p_lo) := mul_nonneg (by positivity) (sub_nonneg.mpr hp_ge)
      linarith only [hdiff, hfac]
    have hk1 : 0 ≤ k + 1 := by positivity
    have hstep2 : 2 * Bar * (2 * A1_lo + (k + 1) ^ 2) - k * (4 * c - k) ^ 2 * (k + 1) ≤
        2 * Bar * (2 * A1 + (k + 1) ^ 2) - k * (4 * c - k) ^ 2 * (k + 1) := by
      have h2B : 0 ≤ 2 * Bar := by linarith only [hBar1]
      have hmul : 2 * Bar * (2 * A1_lo + (k + 1) ^ 2) ≤ 2 * Bar * (2 * A1 + (k + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hA_mono]) h2B
      linarith only [hmul]
    exact hlo.trans (mul_le_mul_of_nonneg_left hstep2 hk1)
  have hid_ar : Bar * (Pos0_v0 + Pos1_v0) * zstar_v0 * y -
      Neg_v0 * D0_v0 * (u.im * (9 + 4 * s) / 8) =
      (k ^ 3 * u.im ^ 7 / (128 * (k + 1) ^ 4 * D0_v0)) *
        (((k + 1) ^ 3 * (8 * Bar * A0 - 9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1))) +
          ((k + 1) ^ 2 * (8 * Bar * (A0 + 2 * A1) -
            k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13))) * s +
          (4 * ((k + 1) * (2 * Bar * (2 * A1 + (k + 1) ^ 2) -
            k * (4 * c - k) ^ 2 * (k + 1)))) * s ^ 2 +
          (8 * Bar * (k + 1) ^ 2) * s ^ 3) :=
    ray_ar_alg huy.ne' (by linarith only [hk_pos]) hD0_v0_pos.ne'
      hy_k hure_s hvx0 hK hzs hD0_eq hPos0_eq hPos1_eq hNeg_eq rfl rfl
  have hv0_ar : Neg_v0 * D0_v0 * (u.im * (9 + 4 * s) / 8) ≤
      Bar * (Pos0_v0 + Pos1_v0) * zstar_v0 * y := by
    have hpoly_sum : 0 ≤ ((k + 1) ^ 3 * (8 * Bar * A0 -
          9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1))) +
        ((k + 1) ^ 2 * (8 * Bar * (A0 + 2 * A1) -
          k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13))) * s +
        (4 * ((k + 1) * (2 * Bar * (2 * A1 + (k + 1) ^ 2) -
          k * (4 * c - k) ^ 2 * (k + 1)))) * s ^ 2 +
        (8 * Bar * (k + 1) ^ 2) * s ^ 3 := by
      have ht1 : 0 ≤ ((k + 1) ^ 2 * (8 * Bar * (A0 + 2 * A1) -
          k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13))) * s :=
        mul_nonneg hP1_nn hs_pos.le
      have ht2 : 0 ≤ (4 * ((k + 1) * (2 * Bar * (2 * A1 + (k + 1) ^ 2) -
          k * (4 * c - k) ^ 2 * (k + 1)))) * s ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hP2_nn) (sq_nonneg s)
      have h3 : 0 ≤ (8 * Bar * (k + 1) ^ 2) * s ^ 3 := by positivity
      exact add_nonneg (add_nonneg (add_nonneg hP0_nn ht1) ht2) h3
    have hpref : 0 ≤ k ^ 3 * u.im ^ 7 / (128 * (k + 1) ^ 4 * D0_v0) := by positivity
    have hnn : 0 ≤ Bar * (Pos0_v0 + Pos1_v0) * zstar_v0 * y -
        Neg_v0 * D0_v0 * (u.im * (9 + 4 * s) / 8) := by
      rw [hid_ar]; exact mul_nonneg hpref hpoly_sum
    exact sub_nonneg.mp hnn
  have hclear : Neg * D0 * ‖u‖ ≤ Bar * (Pos0 + Pos1) * zstar * y := by
    have hNegD_nn : 0 ≤ Neg_v0 * D0_v0 := by
      have hNeg_nn : 0 ≤ Neg_v0 := by rw [hNeg_eq]; positivity
      exact mul_nonneg hNeg_nn hD0_v0_pos.le
    have hPos_nn : 0 ≤ Pos0 + Pos1 := by
      have hu_re_pos : 0 < u.re := lt_of_le_of_lt (by positivity) huy_re
      have hK_nn : 0 ≤ K := by rw [hK]; positivity
      have hP0_nn : 0 ≤ Pos0_v0 := by rw [hPos0_eq]; positivity
      have hP1_nn : 0 ≤ Pos1_v0 := by rw [hPos1_eq]; positivity
      linarith only [hP0_nn, hP1_nn, hPos0_le, hPos1_le]
    calc
      Neg * D0 * ‖u‖ ≤ (Neg_v0 * D0_v0) * (u.im * (9 + 4 * s) / 8) :=
        mul_le_mul hNegD_le hnorm_u_ub (norm_nonneg u) hNegD_nn
      _ ≤ Bar * (Pos0_v0 + Pos1_v0) * zstar_v0 * y := hv0_ar
      _ ≤ Bar * (Pos0 + Pos1) * zstar * y := by
        refine mul_le_mul_of_nonneg_right ?_ hy.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hPos0_le hPos1_le)
          (by linarith only [hBar1])) hzstar_le hzstar_v0_pos.le
          (mul_nonneg (by linarith only [hBar1]) hPos_nn)
  rw [hmneg]
  calc
    Neg * ‖u‖ = (Neg * D0 * ‖u‖) / D0 := by field_simp [hD0_pos.ne']
    _ ≤ (Bar * (Pos0 + Pos1) * zstar * y) / D0 := div_le_div_of_nonneg_right hclear hD0_pos.le
    _ = Bar * (Pos0 + Pos1) * (zstar * y / D0) := by ring

private lemma ray_pos_of_poly_certs {p p_lo c Brl Bar : ℝ}
    {p100 c100 Brl100 Bar100 : ℤ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hc_eq : c = (c100 : ℝ) / 100)
    (hBrl_eq : Brl = (Brl100 : ℝ) / 100) (hBar_eq : Bar = (Bar100 : ℝ) / 100)
    (hp_ge : p_lo ≤ p) (hp1 : p < 1) (hp0 : 0 < p) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hBrl0 : 0 < Brl) (hBrl1 : Brl ≤ 1) (hBar1 : 1 ≤ Bar)
    (hdec : Brl ^ p_lo * Bar ^ (1 - p_lo) < 1)
    (hb1 : Brl * (1 + 4 * c ^ 2) ^ ((1 - p_lo) / 2) < 1)
    (hchk : intervalPolysCheckZ p100 c100 Brl100 Bar100 = true)
    {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1)
    (huy : 0 < u.im) (hv_im : v.im < 0) (hLv : v.re < 2 * c * u.im * (-v.im)) :
    0 < (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).re +
      (2 * c * u.im) *
        (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im := by
  let y : ℝ := -v.im
  let K : ℝ := 2 * c * u.im
  have hy : 0 < y := neg_pos.mpr hv_im
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK_le : K ≤ 2 * u.im := by dsimp [K]; nlinarith only [huy, hc1]
  have hure := re_pos_of_mem_ball_one hu
  have hvre := re_pos_of_mem_ball_one hv
  have hu_sq : (u.re - 1) ^ 2 + u.im ^ 2 < 1 := ball_one_sq_lt hu
  have hv_sq : (v.re - 1) ^ 2 + y ^ 2 < 1 := by simpa [y] using ball_one_sq_lt hv
  have huy1 : u.im < 1 := by nlinarith only [hu_sq]
  have huy_re : u.im ^ 2 / 2 < u.re := by nlinarith only [hu_sq]
  have hy_re : y ^ 2 / 2 < v.re := by nlinarith only [hv_sq]
  have hk0 : 0 ≤ y / u.im := div_nonneg hy.le huy.le
  have hkc : y / u.im ≤ 4 * c := by
    rw [div_le_iff₀ huy]
    have h1 : y ^ 2 < 4 * c * u.im * y := by linarith
    have h2 : y * y < (4 * c * u.im) * y := by linarith
    exact (lt_of_mul_lt_mul_right h2 hy.le).le
  obtain ⟨hP_rl0, hP_p0, hP_p1, hP_p2⟩ :=
    intervalPolysCheckZ_sound hchk hk0 (by rwa [← hc_eq])
  let k : ℝ := y / u.im
  have hk_pos : 0 < k := div_pos hy huy
  have hy_k : y = k * u.im := by dsimp [k]; field_simp [huy.ne']
  have hsplit := ray_combo_split_lower hp0 hp1 hK hu hv huy hv_im hK_le hLv
  dsimp only at hsplit
  set zstar := (y * u.re + u.im * v.re) / (u.im + y)
  set D0 := zstar + K * y - v.re
  set Pos0 := (u.im / (u.im + y)) * (zstar + u.re + p * K * u.im) / 2
  set Pos1 := (y / (u.im + y)) * zstar ^ 2 / (2 * D0)
  set Neg := (y / (u.im + y)) * (K * y - v.re) ^ 2 / (2 * D0)
  set mneg := zstar * y / D0
  set M := max ‖u‖ (mneg * Real.sqrt (1 + K ^ 2))
  have hzstar_pos : 0 < zstar := by dsimp [zstar]; positivity
  have hD0_pos : 0 < D0 := by dsimp [D0]; linarith
  have hmneg_pos : 0 < mneg := by dsimp [mneg]; positivity
  have hPos_pos : 0 < Pos0 + Pos1 := by dsimp [Pos0, Pos1]; positivity
  have hNeg_pos : 0 < Neg := by
    have hKy : 0 < K * y - v.re := by linarith
    dsimp [Neg]; positivity
  let vx0 : ℝ := y ^ 2 / 2
  let zstar_v0 : ℝ := (y * u.re + u.im * vx0) / (u.im + y)
  let D0_v0 : ℝ := zstar_v0 + K * y - vx0
  let Pos0_v0 : ℝ := (u.im / (u.im + y)) * (zstar_v0 + u.re + p * K * u.im) / 2
  let Pos1_v0 : ℝ := (y / (u.im + y)) * zstar_v0 ^ 2 / (2 * D0_v0)
  let Neg_v0 : ℝ := (y / (u.im + y)) * (K * y - vx0) ^ 2 / (2 * D0_v0)
  have hzstar_v0_pos : 0 < zstar_v0 := by dsimp [zstar_v0, vx0]; positivity
  have hD0_v0_pos : 0 < D0_v0 := by dsimp [D0_v0, vx0]; linarith
  have hzstar_le : zstar_v0 ≤ zstar := by
    dsimp [zstar_v0, zstar, vx0]
    have hmul : u.im * (y ^ 2 / 2) ≤ u.im * v.re := mul_le_mul_of_nonneg_left hy_re.le huy.le
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hD0_le : D0 ≤ D0_v0 := by
    have heq1 : D0 = (y * u.re + K * y * (u.im + y) - y * v.re) / (u.im + y) := by
      dsimp [D0, zstar]; field_simp [show u.im + y ≠ 0 by linarith]; ring
    have heq2 : D0_v0 = (y * u.re + K * y * (u.im + y) - y * vx0) / (u.im + y) := by
      dsimp [D0_v0, zstar_v0]; field_simp [show u.im + y ≠ 0 by linarith]; ring
    rw [heq1, heq2]
    have hmul : y * vx0 ≤ y * v.re := mul_le_mul_of_nonneg_left hy_re.le hy.le
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hPos0_le : Pos0_v0 ≤ Pos0 := by
    dsimp [Pos0_v0, Pos0]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
  have hPos1_le : Pos1_v0 ≤ Pos1 := by
    dsimp [Pos1_v0, Pos1]
    refine div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hzstar_le) (by positivity))
      (by positivity) (by linarith)
  have hNeg_le : Neg ≤ Neg_v0 := by
    dsimp [Neg, Neg_v0]
    have hC0 : 0 < K * y - v.re := by linarith
    have hC1 : K * y - v.re ≤ K * y - vx0 := by linarith
    have hratio : (K * y - v.re) ^ 2 / (2 * D0) ≤ (K * y - vx0) ^ 2 / (2 * D0_v0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsub1 : D0 - (K * y - v.re) = zstar := by dsimp [D0]; ring
      have hsub2 : D0_v0 - (K * y - vx0) = zstar_v0 := by dsimp [D0_v0]; ring
      have hid : (K * y - vx0) ^ 2 * (2 * D0) - (K * y - v.re) ^ 2 * (2 * D0_v0) =
          2 * ((K * y - vx0) ^ 2 * zstar - (K * y - v.re) ^ 2 * zstar_v0 +
            (K * y - vx0) * (K * y - v.re) * ((K * y - vx0) - (K * y - v.re))) := by
        dsimp [D0, D0_v0]; ring
      have hpos : 0 ≤ (K * y - vx0) ^ 2 * zstar - (K * y - v.re) ^ 2 * zstar_v0 +
          (K * y - vx0) * (K * y - v.re) * ((K * y - vx0) - (K * y - v.re)) := by
        have ha : (K * y - v.re) ^ 2 * zstar_v0 ≤ (K * y - vx0) ^ 2 * zstar :=
          mul_le_mul (sq_le_sq' (by linarith) hC1) hzstar_le hzstar_v0_pos.le (by positivity)
        have hb : 0 ≤ (K * y - vx0) * (K * y - v.re) * ((K * y - vx0) - (K * y - v.re)) :=
          mul_nonneg (mul_nonneg (hC0.le.trans hC1) hC0.le) (by linarith)
        linarith
      linarith
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio (div_nonneg hy.le (by linarith))
  have hNegD_le : Neg * D0 ≤ Neg_v0 * D0_v0 := by
    have h1 : Neg * D0 = (y / (u.im + y)) * (K * y - v.re) ^ 2 / 2 := by
      dsimp [Neg]; field_simp [hD0_pos.ne']
    have h2 : Neg_v0 * D0_v0 = (y / (u.im + y)) * (K * y - vx0) ^ 2 / 2 := by
      dsimp [Neg_v0]; field_simp [hD0_v0_pos.ne']
    rw [h1, h2]
    have hsq : (K * y - v.re) ^ 2 ≤ (K * y - vx0) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (div_nonneg hy.le (by linarith))) (by norm_num)
  have hRL_bound : Neg ≤ Brl * (Pos0 + Pos1) :=
    ray_rl_bound hp_lo hc_eq hBrl_eq hp_ge hp0 hc0 hBrl0 hP_rl0 huy huy_re hy hk_pos hkc hy_k
      rfl rfl rfl rfl rfl rfl rfl hD0_v0_pos hPos0_le hPos1_le hNeg_le
  have hAR_bound : Neg * ‖u‖ ≤ Bar * (Pos0 + Pos1) * mneg :=
    ray_ar_bound hp_lo hc_eq hBar_eq hp_ge hp0 hc0 hBar1 hP_p0 hP_p1 hP_p2 huy huy1 huy_re hy
      hk_pos hkc hy_k rfl rfl rfl rfl rfl rfl rfl hzstar_v0_pos hD0_v0_pos hD0_pos hzstar_le
      hPos0_le hPos1_le hNegD_le rfl
  have hM_lt : mneg ^ (p - 1) * Neg < M ^ (p - 1) * (Pos0 + Pos1) := by
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
    have h1p_nn : 0 ≤ 1 - p := h1p_pos.le
    rcases le_or_gt (mneg * Real.sqrt (1 + K ^ 2)) ‖u‖ with hMu | hMz
    · have hM_eq : M = ‖u‖ := max_eq_left hMu
      have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hure (Complex.re_le_norm u)
      have hdec_p : Brl ^ p * Bar ^ (1 - p) < 1 := by
        have hratio : Brl / Bar ≤ 1 :=
          (div_le_one (by linarith only [hBar1])).mpr (hBrl1.trans hBar1)
        have hpow_le : (Brl / Bar) ^ p ≤ (Brl / Bar) ^ p_lo :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hratio hp_ge
        calc
          Brl ^ p * Bar ^ (1 - p) = (Brl / Bar) ^ p * Bar := by
            rw [Real.div_rpow hBrl0.le (by linarith only [hBar1]),
              Real.rpow_sub (by linarith only [hBar1] : 0 < Bar), Real.rpow_one]
            field_simp [(Real.rpow_pos_of_pos (by linarith only [hBar1]) p).ne']
          _ ≤ (Brl / Bar) ^ p_lo * Bar :=
            mul_le_mul_of_nonneg_right hpow_le (by linarith only [hBar1])
          _ = Brl ^ p_lo * Bar ^ (1 - p_lo) := by
            rw [Real.div_rpow hBrl0.le (by linarith only [hBar1]),
              Real.rpow_sub (by linarith only [hBar1] : 0 < Bar), Real.rpow_one]
            field_simp [(Real.rpow_pos_of_pos (by linarith only [hBar1]) p_lo).ne']
          _ < 1 := hdec
      have hpow1 := Real.rpow_le_rpow hNeg_pos.le hRL_bound hp0.le
      have hpow2 := Real.rpow_le_rpow (mul_nonneg hNeg_pos.le (norm_nonneg u)) hAR_bound h1p_nn
      have hLHS_id : Neg ^ p * (Neg * ‖u‖) ^ (1 - p) = Neg * ‖u‖ ^ (1 - p) := by
        rw [Real.mul_rpow hNeg_pos.le (norm_nonneg u), ← mul_assoc,
          ← Real.rpow_add hNeg_pos p (1 - p), add_sub_cancel, Real.rpow_one]
      have hRHS_id : (Brl * (Pos0 + Pos1)) ^ p * (Bar * (Pos0 + Pos1) * mneg) ^ (1 - p) =
          (Brl ^ p * Bar ^ (1 - p)) * (Pos0 + Pos1) * mneg ^ (1 - p) := by
        rw [Real.mul_rpow hBrl0.le hPos_pos.le, Real.mul_rpow (by positivity) hmneg_pos.le,
          Real.mul_rpow (by linarith only [hBar1] : 0 ≤ Bar) hPos_pos.le]
        have hP : (Pos0 + Pos1) ^ p * (Pos0 + Pos1) ^ (1 - p) = Pos0 + Pos1 := by
          rw [← Real.rpow_add hPos_pos p (1 - p), add_sub_cancel, Real.rpow_one]
        calc
          Brl ^ p * (Pos0 + Pos1) ^ p * (Bar ^ (1 - p) * (Pos0 + Pos1) ^ (1 - p) * mneg ^ (1 - p))
              = (Brl ^ p * Bar ^ (1 - p)) * ((Pos0 + Pos1) ^ p * (Pos0 + Pos1) ^ (1 - p)) *
                mneg ^ (1 - p) := by ring
          _ = (Brl ^ p * Bar ^ (1 - p)) * (Pos0 + Pos1) * mneg ^ (1 - p) := by rw [hP]
      have hmul := mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
      rw [hLHS_id, hRHS_id] at hmul
      have hstrict : (Brl ^ p * Bar ^ (1 - p)) * (Pos0 + Pos1) * mneg ^ (1 - p) <
          (Pos0 + Pos1) * mneg ^ (1 - p) := by
        have hm : 0 < (Pos0 + Pos1) * mneg ^ (1 - p) :=
          mul_pos hPos_pos (Real.rpow_pos_of_pos hmneg_pos _)
        rw [mul_assoc (Brl ^ p * Bar ^ (1 - p))]
        exact mul_lt_of_lt_one_left hm hdec_p
      have hlt := hmul.trans_lt hstrict
      rw [hM_eq]
      have hneg_rpow : mneg ^ (p - 1) = (mneg ^ (1 - p))⁻¹ := by
        rw [← Real.rpow_neg hmneg_pos.le]; ring_nf
      have hu_rpow : ‖u‖ ^ (p - 1) = (‖u‖ ^ (1 - p))⁻¹ := by
        rw [← Real.rpow_neg hu_pos.le]; ring_nf
      rw [hneg_rpow, hu_rpow]
      have h1 : 0 < mneg ^ (1 - p) := Real.rpow_pos_of_pos hmneg_pos _
      have h2 : 0 < ‖u‖ ^ (1 - p) := Real.rpow_pos_of_pos hu_pos _
      rw [inv_mul_lt_iff₀ h1]
      rw [show mneg ^ (1 - p) * ((‖u‖ ^ (1 - p))⁻¹ * (Pos0 + Pos1)) =
        ((Pos0 + Pos1) * mneg ^ (1 - p)) * (‖u‖ ^ (1 - p))⁻¹ by ring, lt_mul_inv_iff₀ h2]
      exact hlt
    · have hM_eq : M = mneg * Real.sqrt (1 + K ^ 2) := max_eq_right hMz.le
      have hK_bd : 1 + K ^ 2 ≤ 1 + 4 * c ^ 2 := by
        have hK2 : K ≤ 2 * c := by
          dsimp [K]
          exact mul_le_of_le_one_right (by positivity) huy1.le
        have : K ^ 2 ≤ (2 * c) ^ 2 :=
          sq_le_sq' (by linarith only [hK, hc0]) hK2
        linarith only [this]
      have hb1_p : Brl * (1 + 4 * c ^ 2) ^ ((1 - p) / 2) < 1 := by
        have h1c : (1 : ℝ) ≤ 1 + 4 * c ^ 2 := le_add_of_nonneg_right (by positivity)
        have hexp : (1 - p) / 2 ≤ (1 - p_lo) / 2 := by linarith only [hp_ge]
        have hpow : (1 + 4 * c ^ 2) ^ ((1 - p) / 2) ≤ (1 + 4 * c ^ 2) ^ ((1 - p_lo) / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1c hexp
        calc
          Brl * (1 + 4 * c ^ 2) ^ ((1 - p) / 2) ≤
              Brl * (1 + 4 * c ^ 2) ^ ((1 - p_lo) / 2) :=
            mul_le_mul_of_nonneg_left hpow hBrl0.le
          _ < 1 := hb1
      have hM_ratio : (M / mneg) ^ (1 - p) ≤ (1 + 4 * c ^ 2) ^ ((1 - p) / 2) := by
        rw [hM_eq, mul_div_cancel_left₀ _ hmneg_pos.ne', Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 - p) = (1 - p) / 2 by ring]
        exact Real.rpow_le_rpow (by positivity) hK_bd (by positivity)
      have hprod : Neg * (M / mneg) ^ (1 - p) < Pos0 + Pos1 := by
        calc
          Neg * (M / mneg) ^ (1 - p) ≤
              (Brl * (Pos0 + Pos1)) * (1 + 4 * c ^ 2) ^ ((1 - p) / 2) :=
            mul_le_mul hRL_bound hM_ratio (by positivity) (by positivity)
          _ = (Brl * (1 + 4 * c ^ 2) ^ ((1 - p) / 2)) * (Pos0 + Pos1) := by ring
          _ < 1 * (Pos0 + Pos1) := mul_lt_mul_of_pos_right hb1_p hPos_pos
          _ = Pos0 + Pos1 := one_mul _
      rw [Real.div_rpow (by positivity) hmneg_pos.le] at hprod
      have hneg_rpow : mneg ^ (p - 1) = (mneg ^ (1 - p))⁻¹ := by
        rw [← Real.rpow_neg hmneg_pos.le]; ring_nf
      have hM_rpow : M ^ (p - 1) = (M ^ (1 - p))⁻¹ := by
        have hM_pos : 0 < M := lt_of_lt_of_le (lt_trans hzstar_pos (by
          dsimp [zstar]; exact zstar_lt_norm_u hu hv huy hy
            (lt_of_lt_of_le hLv (mul_le_mul_of_nonneg_right hK_le hy.le)))) (le_max_left _ _)
        rw [← Real.rpow_neg hM_pos.le]; ring_nf
      rw [hneg_rpow, hM_rpow]
      have h1 : 0 < mneg ^ (1 - p) := Real.rpow_pos_of_pos hmneg_pos _
      have h2 : 0 < M ^ (1 - p) := Real.rpow_pos_of_pos (lt_of_lt_of_le (lt_trans hzstar_pos (by
        dsimp [zstar]; exact zstar_lt_norm_u hu hv huy hy
          (lt_of_lt_of_le hLv (mul_le_mul_of_nonneg_right hK_le hy.le)))) (le_max_left _ _)) _
      have hmul_ineq : Neg * M ^ (1 - p) < (Pos0 + Pos1) * mneg ^ (1 - p) := by
        have h' := mul_lt_mul_of_pos_right hprod h1
        rw [mul_assoc, div_mul_cancel₀ _ h1.ne'] at h'
        exact h'
      have hpos_inv : 0 < (mneg ^ (1 - p))⁻¹ * (M ^ (1 - p))⁻¹ :=
        mul_pos (inv_pos.mpr h1) (inv_pos.mpr h2)
      have hres := mul_lt_mul_of_pos_right hmul_ineq hpos_inv
      have hL : (Neg * M ^ (1 - p)) * ((mneg ^ (1 - p))⁻¹ * (M ^ (1 - p))⁻¹) =
          (mneg ^ (1 - p))⁻¹ * Neg := by
        field_simp [h1.ne', h2.ne']
      have hR : ((Pos0 + Pos1) * mneg ^ (1 - p)) * ((mneg ^ (1 - p))⁻¹ * (M ^ (1 - p))⁻¹) =
          (M ^ (1 - p))⁻¹ * (Pos0 + Pos1) := by
        field_simp [h1.ne', h2.ne']
      rwa [hL, hR] at hres
  linarith

private lemma rpow_dec_lt_one {Brl Bar : ℝ} (hBrl0 : 0 < Brl) (hBar0 : 0 < Bar)
    {a b : ℕ} (hb : 0 < b) (hab : a ≤ b)
    (hpow : Brl ^ a * Bar ^ (b - a) < 1) :
    Brl ^ ((a : ℝ) / b) * Bar ^ (1 - (a : ℝ) / b) < 1 := by
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (1 : ℝ) - (a : ℝ) / b = ((b - a : ℕ) : ℝ) / b := by
    rw [Nat.cast_sub hab]; field_simp [hb_r.ne']
  rw [h1]
  have hp : (Brl ^ ((a : ℝ) / b) * Bar ^ (((b - a : ℕ) : ℝ) / b)) ^ b =
      Brl ^ a * Bar ^ (b - a) := by
    rw [mul_pow, ← Real.rpow_natCast (Brl ^ _), ← Real.rpow_natCast (Bar ^ _),
      ← Real.rpow_mul hBrl0.le, ← Real.rpow_mul hBar0.le]
    have ha' : ((a : ℝ) / b) * b = a := by field_simp [hb_r.ne']
    have hba' : (((b - a : ℕ) : ℝ) / b) * b = (b - a : ℕ) := by field_simp [hb_r.ne']
    rw [ha', hba', Real.rpow_natCast, Real.rpow_natCast]
  rw [← hp] at hpow
  exact lt_of_pow_lt_pow_left₀ b zero_le_one (by simpa using hpow)

private lemma rpow_b1_lt_one {Brl x : ℝ} (_hBrl0 : 0 < Brl) (hx0 : 0 < x)
    {a b : ℕ} (hb : 0 < b) (hab : a ≤ b)
    (hpow : Brl ^ (2 * b) * x ^ (b - a) < 1) :
    Brl * x ^ ((1 - (a : ℝ) / b) / 2) < 1 := by
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (1 - (a : ℝ) / b) / 2 = ((b - a : ℕ) : ℝ) / (2 * b) := by
    rw [Nat.cast_sub hab]; field_simp [hb_r.ne']
  rw [h1]
  have hp : (Brl * x ^ (((b - a : ℕ) : ℝ) / (2 * b))) ^ (2 * b) = Brl ^ (2 * b) * x ^ (b - a) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]
    have hba' : (((b - a : ℕ) : ℝ) / (2 * b)) * ((2 * b : ℕ) : ℝ) = (b - a : ℕ) := by
      push_cast; field_simp [hb_r.ne']
    rw [hba', Real.rpow_natCast]
  rw [← hp] at hpow
  exact lt_of_pow_lt_pow_left₀ (2 * b) zero_le_one (by simpa using hpow)

private lemma interval_tan_margin {p p_lo p_hi u_im y0 c r : ℝ}
    (hp_lo : p_lo ≤ p) (hp_hi : p ≤ p_hi) (hp_hi1 : p_hi < 1) (hp0 : 0 < p_lo)
    (hc1 : c ≤ 1) (hy0 : 0 < y0) (h2tan : 1 ≤ 2 * u_im * Real.tan (p * Real.pi / 2))
    (hcos_sin : let x_lo : ℝ := (1 - p_hi) * (31415 / 10000 : ℝ) / 2
      0 < x_lo / 2 - (x_lo / 2) ^ 3 / 6 ∧
        2 * y0 * (1 - 2 * (x_lo / 2 - (x_lo / 2) ^ 3 / 6) ^ 2) ≤ x_lo - x_lo ^ 3 / 6)
    {a b : ℕ} (hb : 0 < b) (h1p : 1 - p_hi = (a : ℝ) / b)
    (_hr0 : 0 ≤ r) (hrpow : r ^ b ≤ (1 + y0) ^ a)
    (hmargin_r : 1 - c ≤ (1 + p_lo / 4) * (r - 1)) :
    y0 < u_im ∧ 1 - c ≤ (1 + p / 4) * ((1 + u_im) ^ (1 - p) - 1) := by
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_lt : (1 - p) * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  let x_lo : ℝ := (1 - p_hi) * (31415 / 10000 : ℝ) / 2
  have hcs : 0 < x_lo / 2 - (x_lo / 2) ^ 3 / 6 ∧
      2 * y0 * (1 - 2 * (x_lo / 2 - (x_lo / 2) ^ 3 / 6) ^ 2) ≤ x_lo - x_lo ^ 3 / 6 := hcos_sin
  have hx_lo_pos : 0 < x_lo := by dsimp [x_lo]; nlinarith
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hx_lo_le : x_lo ≤ (1 - p) * Real.pi / 2 := by
    dsimp [x_lo]; nlinarith
  have hx_lo_lt : x_lo < Real.pi / 2 := hx_lo_le.trans_lt h1p_lt
  have hsin_le : Real.sin x_lo ≤ Real.sin ((1 - p) * Real.pi / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hx_lo_lt.le⟩
      ⟨by linarith [Real.pi_pos, h1p_pos], h1p_lt.le⟩ hx_lo_le
  have hcos_le : Real.cos ((1 - p) * Real.pi / 2) ≤ Real.cos x_lo :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hx_lo_pos.le, hx_lo_lt.le.trans (half_le_self Real.pi_pos.le)⟩
      ⟨div_nonneg (mul_nonneg h1p_pos.le Real.pi_pos.le) (by norm_num),
        by linarith [Real.pi_pos]⟩ hx_lo_le
  have hsin_gt : x_lo - x_lo ^ 3 / 6 < Real.sin x_lo := Real.sin_gt_sub_cube hx_lo_pos
  have hcos_lt : Real.cos x_lo < 1 - 2 * (x_lo / 2 - (x_lo / 2) ^ 3 / 6) ^ 2 := by
    have hhalf : x_lo / 2 - (x_lo / 2) ^ 3 / 6 < Real.sin (x_lo / 2) :=
      Real.sin_gt_sub_cube (by linarith)
    have hsq : (x_lo / 2 - (x_lo / 2) ^ 3 / 6) ^ 2 < (Real.sin (x_lo / 2)) ^ 2 :=
      sq_lt_sq' (by linarith [hcs.1]) hhalf
    have hcos2 : Real.cos x_lo = 1 - 2 * (Real.sin (x_lo / 2)) ^ 2 := by
      have h := Real.cos_two_mul (x_lo / 2)
      rw [show 2 * (x_lo / 2) = x_lo by ring] at h
      linarith [Real.sin_sq_add_cos_sq (x_lo / 2)]
    linarith
  have harg_pos : 0 < (1 - p) * Real.pi / 2 :=
    div_pos (mul_pos h1p_pos Real.pi_pos) (by norm_num)
  have hsin_pos : 0 < Real.sin ((1 - p) * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos ((1 - p) * Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, harg_pos], h1p_lt⟩
  have htan_eq : Real.tan (p * Real.pi / 2) =
      Real.cos ((1 - p) * Real.pi / 2) / Real.sin ((1 - p) * Real.pi / 2) := by
    have heq : p * Real.pi / 2 = Real.pi / 2 - (1 - p) * Real.pi / 2 := by ring
    rw [heq, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have htan_bd : 2 * y0 * Real.tan (p * Real.pi / 2) < 1 := by
    rw [htan_eq, show 2 * y0 * (Real.cos ((1 - p) * Real.pi / 2) /
        Real.sin ((1 - p) * Real.pi / 2)) =
      (2 * y0 * Real.cos ((1 - p) * Real.pi / 2)) / Real.sin ((1 - p) * Real.pi / 2) by ring,
      div_lt_one hsin_pos]
    have h1 : 2 * y0 * Real.cos ((1 - p) * Real.pi / 2) <
        2 * y0 * (1 - 2 * (x_lo / 2 - (x_lo / 2) ^ 3 / 6) ^ 2) :=
      mul_lt_mul_of_pos_left (hcos_le.trans_lt hcos_lt) (by positivity)
    have h2 : x_lo - x_lo ^ 3 / 6 < Real.sin ((1 - p) * Real.pi / 2) := hsin_gt.trans_le hsin_le
    linarith [hcs.2]
  have hy0_lt : y0 < u_im := by
    by_contra hle
    push Not at hle
    have htan_pos : 0 < Real.tan (p * Real.pi / 2) := by rw [htan_eq]; positivity
    have : 2 * u_im * Real.tan (p * Real.pi / 2) ≤ 2 * y0 * Real.tan (p * Real.pi / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) htan_pos.le
    linarith
  refine ⟨hy0_lt, ?_⟩
  have h1y0 : 1 ≤ 1 + y0 := by linarith
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
  have hr_le : r ≤ (1 + y0) ^ (1 - p_hi) := by
    rw [h1p]
    have hpow : r ^ b ≤ ((1 + y0) ^ ((a : ℝ) / b)) ^ b := by
      rw [← Real.rpow_natCast ((1 + y0) ^ _), ← Real.rpow_mul (by linarith)]
      have ha' : ((a : ℝ) / b) * b = a := by field_simp [hb_r.ne']
      rwa [ha', Real.rpow_natCast]
    exact le_of_pow_le_pow_left₀ hb.ne' (Real.rpow_nonneg (by linarith) _) hpow
  have hrpow_mono : (1 + y0) ^ (1 - p_hi) ≤ (1 + u_im) ^ (1 - p) := by
    have h1 : (1 + y0) ^ (1 - p_hi) ≤ (1 + y0) ^ (1 - p) :=
      Real.rpow_le_rpow_of_exponent_le h1y0 (by linarith)
    have h2 : (1 + y0) ^ (1 - p) ≤ (1 + u_im) ^ (1 - p) :=
      Real.rpow_le_rpow (by linarith) (by linarith) h1p_pos.le
    exact h1.trans h2
  have hr_ge1 : 0 ≤ r - 1 := by
    have hc1' : 0 ≤ 1 - c := sub_nonneg.mpr hc1
    nlinarith
  have hm : (1 + p_lo / 4) * (r - 1) ≤ (1 + p / 4) * ((1 + u_im) ^ (1 - p) - 1) :=
    mul_le_mul (by linarith) (by linarith) hr_ge1 (by linarith)
  exact hmargin_r.trans hm

private lemma ray_pos_on_interval {p p_lo c Brl Bar : ℝ}
    {p100 c100 Brl100 Bar100 : ℤ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hc_eq : c = (c100 : ℝ) / 100)
    (hBrl_eq : Brl = (Brl100 : ℝ) / 100) (hBar_eq : Bar = (Bar100 : ℝ) / 100)
    (hp_ge : p_lo ≤ p) (hp1 : p < 1) (hp0 : 0 < p) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hBrl0 : 0 < Brl) (hBrl1 : Brl ≤ 1) (hBar1 : 1 ≤ Bar)
    (hdec : Brl ^ p_lo * Bar ^ (1 - p_lo) < 1)
    (hb1 : Brl * (1 + 4 * c ^ 2) ^ ((1 - p_lo) / 2) < 1)
    (hchk : intervalPolysCheckZ p100 c100 Brl100 Bar100 = true)
    {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1)
    (huy : 0 < u.im) (hv_im : v.im < 0)
    (hmargin : 1 - c ≤ (1 + p / 4) * ((1 + u.im) ^ (1 - p) - 1)) :
    0 < ((∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)) *
      star (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ))).re := by
  set N : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)
  set D : ℂ := ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)
  have hN_re : 0 < N.re := re_N_pos hp0 hp1 hu
  have hD_re : 0 < D.re := re_D_pos hp0 hp1 hu hv
  have hN_im : N.im ≤ 2 * c * u.im * N.re :=
    im_N_le_two_mul_c_mul_re_N hp0 hp1 hc0.le hc1 hu huy hmargin
  have hN_im_nn : 0 ≤ N.im := im_N_nonneg hp0 hp1 hu huy.le
  have hre_prod : (N * star D).re = N.re * D.re + N.im * D.im := by
    simp [Complex.mul_re]
  rw [hre_prod]
  rcases le_or_gt 0 D.im with hDim_nn | hDim_neg
  · nlinarith
  · have hstep : D.re + (2 * c * u.im) * D.im > 0 := by
      rcases le_or_gt (2 * c * u.im * (-v.im)) v.re with hLv_nn | hLv_neg
      · let K : ℝ := 2 * c * u.im
        have hK : 0 ≤ K := by dsimp [K]; positivity
        let z : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * u + (t : ℂ) * v
        have hure := re_pos_of_mem_ball_one hu
        have hvre := re_pos_of_mem_ball_one hv
        have hz_re : ∀ t : ℝ, (z t).re = (1 - t) * u.re + t * v.re := fun t ↦ by
          simp [z, Complex.add_re, Complex.mul_re]
        have hz_im : ∀ t : ℝ, (z t).im = (1 - t) * u.im - t * (-v.im) := fun t ↦ by
          simp only [z, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.one_im,
            Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re, zero_mul,
            sub_zero, add_zero]
          ring
        have hz_cont := continuousOn_segment_cpow hu hv p
        have hz_int := hz_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
        have hD_re_eq : D.re = ∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ)).re := by
          rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hz_int]
          exact intervalIntegral.integral_congr fun t _ ↦ by simp [z, Complex.reCLM_apply]
        have hD_im_eq : D.im = ∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ)).im := by
          rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hz_int]
          exact intervalIntegral.integral_congr fun t _ ↦ by simp [z, Complex.imCLM_apply]
        let φ : ℝ → ℝ := fun t ↦ ((z t) ^ (p : ℂ)).re + K * ((z t) ^ (p : ℂ)).im
        have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
          (Complex.reCLM.continuous.comp_continuousOn hz_cont).add
            (continuousOn_const.mul (Complex.imCLM.continuous.comp_continuousOn hz_cont))
        have hsum_eq : D.re + K * D.im = ∫ t in (0 : ℝ)..1, φ t := by
          rw [hD_re_eq, hD_im_eq, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add]
          · exact (Complex.reCLM.continuous.comp_continuousOn hz_cont).intervalIntegrable_of_Icc
              (μ := volume) zero_le_one
          · exact (continuousOn_const.mul
              (Complex.imCLM.continuous.comp_continuousOn hz_cont)).intervalIntegrable_of_Icc
              (μ := volume) zero_le_one
        rw [hsum_eq]
        refine intervalIntegral.integral_pos zero_lt_one hφ_cont ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        · intro t ht
          have hre : 0 < (z t).re := by
            rw [hz_re]
            rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · simpa using hvre
            · exact add_pos (mul_pos (sub_pos.mpr ht1) hure) (mul_pos ht.1 hvre)
          rcases le_total 0 (z t).im with him | him
          · have hcomb := cpow_comb_ge_of_nonneg hp0 hp1 hK hre him
            have hz_eq : z t = ((z t).re : ℂ) + ((z t).im : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            rw [← hz_eq] at hcomb
            exact le_trans (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)) hcomb
          · have hcomb := cpow_comb_ge_of_nonpos hp0 hp1 hK hre (neg_nonneg.mpr him)
            have hz_eq : z t = ((z t).re : ℂ) - ((-(z t).im : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            rw [← hz_eq] at hcomb
            have hlin : 0 ≤ (z t).re - K * (-(z t).im) := by
              have h1 : 0 ≤ (1 - t) * (u.re + K * u.im) :=
                mul_nonneg (sub_nonneg.mpr ht.2) (by positivity)
              have hvk : 0 ≤ v.re - K * (-v.im) := by dsimp [K]; linarith [hLv_nn]
              have h2 : 0 ≤ t * (v.re - K * (-v.im)) := mul_nonneg ht.1.le hvk
              have hid : (z t).re - K * (-(z t).im) =
                  (1 - t) * (u.re + K * u.im) + t * (v.re - K * (-v.im)) := by
                rw [hz_re, hz_im]; ring
              linarith
            exact le_trans (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hlin)
              (by simpa [φ, ← hz_eq] using hcomb)
        · have hz0 : z 0 = u := by simp [z]
          have hcomb := cpow_comb_ge_of_nonneg hp0 hp1 hK hure huy.le
          have hu_eq : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
          rw [← hu_eq] at hcomb
          have hpos : 0 < ‖u‖ ^ (p - 1) * (u.re + p * K * u.im) :=
            mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hure (Complex.re_le_norm u)) _)
              (by positivity)
          simpa [φ, hz0] using hpos.trans_le hcomb
      · exact ray_pos_of_poly_certs hp_lo hc_eq hBrl_eq hBar_eq hp_ge hp1 hp0 hc0 hc1
          hBrl0 hBrl1 hBar1 hdec hb1 hchk hu hv huy hv_im hLv_neg
    have hmul1 : (2 * c * u.im) * D.im ≤ N.im * D.im / N.re := by
      have h1 : N.im / N.re ≤ 2 * c * u.im := (div_le_iff₀ hN_re).mpr hN_im
      simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonpos_right h1 hDim_neg.le
    have hsum : 0 < D.re + N.im * D.im / N.re := by linarith
    have hres := mul_pos hN_re hsum
    rwa [mul_add, mul_div_cancel₀ _ hN_re.ne'] at hres

private lemma ray_pos_of_interval {p p_lo p_hi y0 c r : ℝ}
    {p100 c100 Brl100 Bar100 : ℤ} {a b a_lo b_lo : ℕ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hp_ab : p_lo = (a_lo : ℝ) / b_lo)
    (hc_eq : c = (c100 : ℝ) / 100) (h1p : 1 - p_hi = (a : ℝ) / b)
    (hp_ge : p_lo ≤ p) (hp_le : p ≤ p_hi) (hp_hi1 : p_hi < 1) (hp0 : 0 < p_lo)
    (hy0 : 0 < y0) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hBrl0 : 0 < (Brl100 : ℝ) / 100) (hBrl1 : (Brl100 : ℝ) / 100 ≤ 1)
    (hBar1 : 1 ≤ (Bar100 : ℝ) / 100) (hb_lo : 0 < b_lo) (hab_lo : a_lo ≤ b_lo)
    (hdec : ((Brl100 : ℝ) / 100) ^ a_lo * ((Bar100 : ℝ) / 100) ^ (b_lo - a_lo) < 1)
    (hb1 : ((Brl100 : ℝ) / 100) ^ (2 * b_lo) * (1 + 4 * c ^ 2) ^ (b_lo - a_lo) < 1)
    (hchk : intervalPolysCheckZ p100 c100 Brl100 Bar100 = true)
    (hcos_sin : let x_lo : ℝ := (1 - p_hi) * (31415 / 10000 : ℝ) / 2
      0 < x_lo / 2 - (x_lo / 2) ^ 3 / 6 ∧
        2 * y0 * (1 - 2 * (x_lo / 2 - (x_lo / 2) ^ 3 / 6) ^ 2) ≤ x_lo - x_lo ^ 3 / 6)
    (hb : 0 < b) (hr0 : 0 ≤ r) (hrpow : r ^ b ≤ (1 + y0) ^ a)
    (hmargin_r : 1 - c ≤ (1 + p_lo / 4) * (r - 1))
    {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1)
    (huy : 0 < u.im) (hv_im : v.im < 0)
    (h2tan : 1 ≤ 2 * u.im * Real.tan (p * Real.pi / 2)) :
    0 < ((∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)) *
      star (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ))).re := by
  have hp_pos : 0 < p := hp0.trans_le hp_ge
  have hp1 : p < 1 := hp_le.trans_lt hp_hi1
  have hm := interval_tan_margin hp_ge hp_le hp_hi1 hp0 hc1 hy0 h2tan hcos_sin hb h1p hr0
    hrpow hmargin_r
  have hdec' := rpow_dec_lt_one hBrl0 (by linarith) hb_lo hab_lo hdec
  have hb1' := rpow_b1_lt_one hBrl0 (by positivity) hb_lo hab_lo hb1
  rw [← hp_ab] at hdec' hb1'
  exact ray_pos_on_interval hp_lo hc_eq rfl rfl hp_ge hp1 hp_pos hc0 hc1 hBrl0 hBrl1 hBar1
    hdec' hb1' hchk hu hv huy hv_im hm.2

private lemma tan_small_ray_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u v : ℂ}
    (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1)
    (huy : 0 < u.im) (htan : 2 * u.im * Real.tan (p * Real.pi / 2) < 1) :
    0 < ((∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)) *
      star (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ))).re := by
  set N : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)
  set D : ℂ := ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)
  have hN_re : 0 < N.re := re_N_pos hp0 hp1 hu
  have hD_re : 0 < D.re := re_D_pos hp0 hp1 hu hv
  have hN_im : N.im ≤ 2 * u.im * N.re := by
    have hm := im_N_le_two_mul_c_mul_re_N (c := 1) hp0 hp1 zero_le_one le_rfl hu huy (by
      have h1u : (1 : ℝ) ≤ (1 + u.im) ^ (1 - p) :=
        Real.one_le_rpow (by linarith) (sub_nonneg.mpr hp1.le)
      nlinarith)
    linarith
  have hN_im_nn : 0 ≤ N.im := im_N_nonneg hp0 hp1 hu huy.le
  have hD_im_le : |D.im| ≤ Real.tan (p * Real.pi / 2) * D.re := by
    have hcont := continuousOn_segment_cpow hu hv p
    have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hD_re_eq : D.re = ∫ t in (0 : ℝ)..1,
        (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.reCLM_apply]
    have hD_im_eq : D.im = ∫ t in (0 : ℝ)..1,
        (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.imCLM_apply]
    have him_le : |D.im| ≤ ∫ t in (0 : ℝ)..1,
        |(((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im| := by
      rw [hD_im_eq]
      have h0 : ‖∫ t in (0 : ℝ)..1, (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im‖ ≤
          ∫ t in (0 : ℝ)..1, ‖(((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im‖ :=
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      simpa only [Real.norm_eq_abs] using h0
    have hc1 : ContinuousOn
        (fun t : ℝ ↦ (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).re) (Set.Icc 0 1) :=
      Complex.reCLM.continuous.comp_continuousOn hcont
    have hc2 : ContinuousOn
        (fun t : ℝ ↦ |(((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im|) (Set.Icc 0 1) :=
      (Complex.imCLM.continuous.comp_continuousOn hcont).abs
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((hc1.const_mul (Real.tan (p * Real.pi / 2))).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one)
      fun t ht ↦ by
        have hure := re_pos_of_mem_ball_one hu
        have hvre := re_pos_of_mem_ball_one hv
        have hre : 0 < ((1 - (t : ℂ)) * u + (t : ℂ) * v).re := by
          simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul,
            sub_zero]
          rcases eq_or_lt_of_le ht.1 with rfl | htp
          · simpa using hure
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · simpa using hvre
            · exact add_pos (mul_pos (sub_pos.mpr ht1) hure) (mul_pos htp hvre)
        exact (re_cpow_pos_and_abs_im_le_tan hp0 hp1 hre).2
    rw [intervalIntegral.integral_const_mul, ← hD_re_eq] at hmono
    exact him_le.trans hmono
  have hre_eq : (N * star D).re = N.re * D.re + N.im * D.im := by
    simp [Complex.mul_re]
  rw [hre_eq]
  have hneg : N.im * |D.im| < N.re * D.re := by
    calc
      N.im * |D.im| ≤ (2 * u.im * N.re) * (Real.tan (p * Real.pi / 2) * D.re) :=
        mul_le_mul hN_im hD_im_le (abs_nonneg _) (by positivity)
      _ = (2 * u.im * Real.tan (p * Real.pi / 2)) * (N.re * D.re) := by ring
      _ < 1 * (N.re * D.re) := mul_lt_mul_of_pos_right htan (mul_pos hN_re hD_re)
      _ = N.re * D.re := one_mul _
  linarith [neg_abs_le D.im, mul_le_mul_of_nonneg_left (neg_abs_le D.im) hN_im_nn]

private lemma re_ray_pos_of_im_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1)
    (huy : 0 ≤ u.im) :
    0 < ((∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)) *
      star (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ))).re := by
  rcases le_or_gt p (1 / 2) with hp_half | hp_gt_half
  · exact case_one_half_le hp0 hp_half hu hv
  rcases eq_or_lt_of_le huy with huy0 | huy_pos
  · set N : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)
    set D : ℂ := ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)
    have hN_re : 0 < N.re := re_N_pos hp0 hp1 hu
    have hD_re : 0 < D.re := re_D_pos hp0 hp1 hu hv
    have hN_im0 : N.im = 0 := by
      have hcont := continuousOn_rayN_cpow hu p
      have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have him_eq : N.im = ∫ t in (0 : ℝ)..1,
          t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im := by
        rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
        exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.imCLM_apply]
      rw [him_eq, intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hure := re_pos_of_mem_ball_one hu
      have hr : 0 ≤ 1 - t + t * u.re := by nlinarith [ht.1, ht.2, hure]
      have hw : (1 - (t : ℂ)) + (t : ℂ) * u = ((1 - t + t * u.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [← huy0]
      rw [hw, ← Complex.ofReal_cpow hr, Complex.ofReal_im, mul_zero]
    have hre_eq : (N * star D).re = N.re * D.re + N.im * D.im := by
      simp [Complex.mul_re]
    rw [hre_eq, hN_im0, zero_mul, add_zero]
    exact mul_pos hN_re hD_re
  rcases le_or_gt 0 v.im with hvy | hvy
  · set N : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)
    set D : ℂ := ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)
    have hN_re : 0 < N.re := re_N_pos hp0 hp1 hu
    have hD_re : 0 < D.re := re_D_pos hp0 hp1 hu hv
    have hN_im_nn : 0 ≤ N.im := im_N_nonneg hp0 hp1 hu huy_pos.le
    have hD_im_nn : 0 ≤ D.im := by
      have hcont := continuousOn_segment_cpow hu hv p
      have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have him_eq : D.im = ∫ t in (0 : ℝ)..1,
          (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im := by
        rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
        exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.imCLM_apply]
      rw [him_eq]
      refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
      set w : ℂ := (1 - (t : ℂ)) * u + (t : ℂ) * v
      have hure := re_pos_of_mem_ball_one hu
      have hvre := re_pos_of_mem_ball_one hv
      have hw_re : 0 < w.re := by
        simp only [w, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul,
          sub_zero]
        rcases eq_or_lt_of_le ht.1 with rfl | htp
        · simpa using hure
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simpa using hvre
          · exact add_pos (mul_pos (sub_pos.mpr ht1) hure) (mul_pos htp hvre)
      have hw_im : 0 ≤ w.im := by
        simp only [w, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.one_im,
          Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re, zero_mul,
          sub_zero, add_zero]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) huy_pos.le) (mul_nonneg ht.1 hvy)
      have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
      have harg0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im
      have harg_pi : w.arg < Real.pi / 2 :=
        (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))).2
      rw [cpow_im_eq hw_ne p]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg w) p)
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp0.le harg0) (by nlinarith [Real.pi_pos]))
    have hre_eq : (N * star D).re = N.re * D.re + N.im * D.im := by
      simp [Complex.mul_re]
    rw [hre_eq]
    nlinarith
  rcases lt_or_ge (2 * u.im * Real.tan (p * Real.pi / 2)) 1 with htan | htan
  · exact tan_small_ray_pos hp0 hp1 hu hv huy_pos htan
  rcases le_or_gt p (54 / 100) with hp54 | hp54
  · exact ray_pos_of_interval (p100 := 50) (c100 := 84) (Brl100 := 57) (Bar100 := 165)
      (a := 23) (b := 50) (a_lo := 1) (b_lo := 2) (p_hi := 54 / 100) (y0 := 439 / 1000)
      (r := 7 / 6) rfl (by norm_num) rfl (by norm_num) (by linarith) hp54 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intervalPolysCheckZ_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hu hv huy_pos hvy htan
  rcases le_or_gt p (58 / 100) with hp58 | hp58
  · exact ray_pos_of_interval (p100 := 54) (c100 := 86) (Brl100 := 59) (Bar100 := 168)
      (a := 21) (b := 50) (a_lo := 27) (b_lo := 50) (p_hi := 58 / 100) (y0 := 387 / 1000)
      (r := 8 / 7) rfl (by norm_num) rfl (by norm_num) hp54.le hp58 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intervalPolysCheckZ_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hu hv huy_pos hvy htan
  rcases le_or_gt p (62 / 100) with hp62 | hp62
  · exact ray_pos_of_interval (p100 := 58) (c100 := 90) (Brl100 := 64) (Bar100 := 178)
      (a := 19) (b := 50) (a_lo := 29) (b_lo := 50) (p_hi := 62 / 100) (y0 := 327 / 1000)
      (r := 10 / 9) rfl (by norm_num) rfl (by norm_num) hp58.le hp62 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intervalPolysCheckZ_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hu hv huy_pos hvy htan
  rcases le_or_gt p (68 / 100) with hp68 | hp68
  · exact ray_pos_of_interval (p100 := 62) (c100 := 92) (Brl100 := 66) (Bar100 := 180)
      (a := 8) (b := 25) (a_lo := 31) (b_lo := 50) (p_hi := 68 / 100) (y0 := 274 / 1000)
      (r := 14 / 13) rfl (by norm_num) rfl (by norm_num) hp62.le hp68 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intervalPolysCheckZ_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hu hv huy_pos hvy htan
  rcases le_or_gt p (75 / 100) with hp75 | hp75
  · exact ray_pos_of_interval (p100 := 68) (c100 := 96) (Brl100 := 70) (Bar100 := 188)
      (a := 1) (b := 4) (a_lo := 17) (b_lo := 25) (p_hi := 75 / 100) (y0 := 207 / 1000)
      (r := 22 / 21) rfl (by norm_num) rfl (by norm_num) hp68.le hp75 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intervalPolysCheckZ_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hu hv huy_pos hvy htan
  · have hdec' : ((75 : ℝ) / 100) ^ ((75 : ℝ) / 100) * ((196 : ℝ) / 100) ^ (1 - (75 : ℝ) / 100) <
        1 := by
      have h := rpow_dec_lt_one (Brl := 75 / 100) (Bar := 196 / 100) (a := 3) (b := 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      convert h using 2 <;> norm_num
    have hb1' : ((75 : ℝ) / 100) * (1 + 4 * ((100 : ℝ) / 100) ^ 2) ^ ((1 - (75 : ℝ) / 100) / 2) <
        1 := by
      have h := rpow_b1_lt_one (Brl := 75 / 100) (x := 1 + 4 * (1 : ℝ) ^ 2) (a := 3) (b := 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      convert h using 2; norm_num
    have hmargin : 1 - (100 : ℝ) / 100 ≤ (1 + p / 4) * ((1 + u.im) ^ (1 - p) - 1) := by
      have h1u : (1 : ℝ) ≤ (1 + u.im) ^ (1 - p) :=
        Real.one_le_rpow (by linarith) (sub_nonneg.mpr hp1.le)
      nlinarith
    exact ray_pos_on_interval rfl rfl rfl rfl hp75.le hp1 hp0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hdec' hb1' intervalPolysCheckZ_6 hu hv huy_pos
      hvy hmargin

/-- **Miller--Mocanu boundary-ray integral inequality**: for `0 < p ≤ 1` and `u, v ∈ ball 1 1`,
`((∫ t in 0..1, t * (1 - t + t * u)^p) * star (∫ t in 0..1, ((1 - t)*u + t*v)^p)).re > 0`. -/
lemma re_ray_integrals_mul_conj_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1) :
    0 < ((∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)) *
      star (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ))).re := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · exact case_one hu hv
  rcases le_total 0 u.im with huy | huy
  · exact re_ray_pos_of_im_nonneg hp0 hp_lt hu hv huy
  · have hure := re_pos_of_mem_ball_one hu
    have hvre := re_pos_of_mem_ball_one hv
    have hu_conj : star u ∈ Metric.ball (1 : ℂ) 1 := by
      rw [Complex.star_def, mem_ball_iff_norm, ← map_one (starRingEnd ℂ), ← map_sub,
        Complex.norm_conj]
      exact mem_ball_iff_norm.mp hu
    have hv_conj : star v ∈ Metric.ball (1 : ℂ) 1 := by
      rw [Complex.star_def, mem_ball_iff_norm, ← map_one (starRingEnd ℂ), ← map_sub,
        Complex.norm_conj]
      exact mem_ball_iff_norm.mp hv
    have huy_conj : 0 ≤ (star u).im := by simp [huy]
    have hpos := re_ray_pos_of_im_nonneg hp0 hp_lt hu_conj hv_conj huy_conj
    set N : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)
    set D : ℂ := ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)
    have hN_int :=
      (continuousOn_rayN_cpow hu p).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hD_int :=
      (continuousOn_segment_cpow hu hv p).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hN_conj : star N =
        ∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * star u) ^ (p : ℂ) := by
      let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE
      change conjL
        (∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)) = _
      rw [← conjL.intervalIntegral_comp_comm hN_int]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      set w : ℂ := (1 - (t : ℂ)) + (t : ℂ) * u
      have hw_re : 0 < w.re := by
        simp only [w, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le ht.1 with rfl | htp
        · norm_num
        · linarith [ht.2, mul_pos htp hure]
      have hw_arg : (starRingEnd ℂ w).arg ≠ Real.pi := by
        have hre : 0 < (starRingEnd ℂ w).re := by simpa using hw_re
        linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2,
          Real.pi_pos]
      have hcp := Complex.cpow_conj (starRingEnd ℂ w) (p : ℂ) hw_arg
      rw [Complex.conj_conj] at hcp
      simp only [conjL, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        Complex.conj_ofReal]
      rw [← hcp]
      simp only [w, map_add, map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.star_def]
    have hD_conj : star D =
        ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * star u + (t : ℂ) * star v) ^ (p : ℂ) := by
      let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE
      change conjL
        (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)) = _
      rw [← conjL.intervalIntegral_comp_comm hD_int]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      set w : ℂ := (1 - (t : ℂ)) * u + (t : ℂ) * v
      have hw_re : 0 < w.re := by
        simp only [w, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul,
          sub_zero]
        rcases eq_or_lt_of_le ht.1 with rfl | htp
        · simpa using hure
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simpa using hvre
          · exact add_pos (mul_pos (sub_pos.mpr ht1) hure) (mul_pos htp hvre)
      have hw_arg : (starRingEnd ℂ w).arg ≠ Real.pi := by
        have hre : 0 < (starRingEnd ℂ w).re := by simpa using hw_re
        linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2,
          Real.pi_pos]
      have hcp := Complex.cpow_conj (starRingEnd ℂ w) (p : ℂ) hw_arg
      rw [Complex.conj_conj] at hcp
      simp only [conjL, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
      rw [← hcp]
      simp only [w, map_add, map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.star_def]
    have hre_conj : (N * star D).re = (star N * star (star D)).re := by
      simp only [Complex.star_def, ← map_mul, Complex.conj_re]
    rw [hre_conj, hN_conj, hD_conj]
    exact hpos

end RayBoundary

end Papers.arxiv_2406_13328
