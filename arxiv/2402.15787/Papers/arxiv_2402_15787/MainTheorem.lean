module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Günter Rote, Moritz Rüber, Morteza
   Saghafian, "Grid Peeling of Parabolas", arXiv:2402.15787 (v1),
   https://arxiv.org/abs/2402.15787v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.CurveShortening
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2402_15787.ParabolaSpeedBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2402_15787.PeriodAsymptotics

/-!
# Main Theorem: Grid Peeling of Parabolas and Affine Curve-Shortening Flow

Formalization of Theorem 1 and its unimodular rational-axis extension
from `arXiv:2402.15787v1`:
1. The parabola `y = a x² / 2 + b x + c` (`a ≥ 0`) evolves under the planar affine
   curve-shortening flow (`Affine.IsAffineCurveShorteningFlow`) by constant vertical translation
   with velocity `a^{1/3}`, becoming `y = a x² / 2 + b x + c + T a^{1/3}` at time `T`.
2. Applying `1 / n`-grid peeling for `m = ⌊c_g T n^{4/3}⌋` steps yields a convex grid polygon
   whose uniform vertical distance to `Π^T` is `O((T a^{2/3} + a^{-2/3}) log(n / a) / n^{1/3})`
   as `n → ∞`, hence tends uniformly to `0` for fixed `T ≥ 0` and `a > 0`.
3. Any parabola whose axis has rational slope `p / q` is mapped to a vertical-axis parabola by an
   explicit integer unimodular transformation of determinant `1` preserving `ℤ × ℤ`, grid peeling
   on `1 / n`-grids, and `Affine.IsAffineCurveShorteningFlow`.

## Main declarations

* `Papers.arxiv_2402_15787.isAffineCurveShorteningFlow_parabolaACSF`,
  `Papers.arxiv_2402_15787.deriv_time_parabolaACSF`:
  ACSF soliton verification and constant vertical velocity `(0, a^{1/3})` for `parabolaACSF`.
* `Papers.arxiv_2402_15787.abs_peelCurveFine_sub_parabolaACSF_le`,
  `Papers.arxiv_2402_15787.thm_mainParabola`,
  `Papers.arxiv_2402_15787.tendsto_peelCurveFine_parabolaACSF`:
  explicit-constant, `IsBigO`, and uniform convergence statements of Theorem 1 (`main-parabola`).
* `Papers.arxiv_2402_15787.unimodularAxisEquiv`,
  `Papers.arxiv_2402_15787.unimodularAxisRealEquiv`,
  `Papers.arxiv_2402_15787.unimodularAxisEuclideanEquiv`,
  `Papers.arxiv_2402_15787.fineLatticeIn`,
  `Papers.arxiv_2402_15787.finePeelHull`,
  `Papers.arxiv_2402_15787.rationalAxisParabola_acsf_and_peeling`:
  unimodular extension to parabolas with rational-slope axis `p / q`.

## Source correspondence

* `arXiv:2402.15787v1`, Section 1 (Theorem 1  and rational-axis remark)
  and Section 5 (`Proof of Theorem~\ref{main-parabola}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set Filter

/-! ### 1. Affine Curve-Shortening Flow Evolution of Vertical-Axis Parabolas -/

/-- At time `0`, `parabolaACSF a b c 0` coincides with `parabola a b c`. -/
theorem parabolaACSF_zero (a b c x : ℝ) : parabolaACSF a b c 0 x = parabola a b c x := by
  simp [parabolaACSF_apply, parabola_apply]

/-- The time-dependent parabolic family `(t, x) ↦ (x, parabolaACSF a b c t x)` (`0 ≤ a`) is a
global solution of the planar affine curve-shortening flow on `ℝ × ℝ`. -/
theorem isAffineCurveShorteningFlow_parabolaACSF {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    Affine.IsAffineCurveShorteningFlow
      (fun t x ↦ WithLp.toLp 2 ![x, parabolaACSF a b c t x]) univ univ := by
  simpa only [parabolaACSF_apply] using Affine.isAffineCurveShorteningFlow_parabola ha b c

/-- Every point of the translating parabola flow `(t, x) ↦ (x, parabolaACSF a b c t x)` moves
vertically with constant velocity `(0, a^{1/3})`. -/
theorem deriv_time_parabolaACSF (a b c t x : ℝ) :
    deriv (fun τ ↦ (WithLp.toLp 2 ![x, parabolaACSF a b c τ x] : EuclideanSpace ℝ (Fin 2))) t =
      WithLp.toLp 2 ![0, a ^ (1 / 3 : ℝ)] := by
  simpa only [parabolaACSF_apply] using Affine.deriv_time_parabola_flow a b c t x

/-! ### 2. Explicit Bounds on `(riemannZeta 3).re` and `gridPeelingConst` -/

private theorem scaleToUnitGrid_parabola (n : ℕ) (hn : 1 ≤ n) (a b c : ℝ) :
    scaleToUnitGrid n (parabola a b c) = parabola (a / (n : ℝ)) b (c * (n : ℝ)) := by
  ext u
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [scaleToUnitGrid_apply, parabola_apply, parabola_apply]
  field_simp

private theorem riemannZeta_three_re_le : (riemannZeta 3).re ≤ 11 / 8 := by
  have h := abs_sum_Icc_inv_cube_sub_zeta_three_le (by decide : 1 ≤ 2)
  have hsum : ∑ k ∈ (Finset.Icc 1 2 : Finset ℕ), 1 / (k : ℝ) ^ 3 = 9 / 8 := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [hsum, abs_le] at h
  norm_num at h
  linarith [h.1]

private theorem alphaZero_bounds :
    1 / 8 < 2 * (riemannZeta 3).re / Real.pi ^ 2 ∧
      2 * (riemannZeta 3).re / Real.pi ^ 2 < 1 / 3 := by
  have hzeta_lo : 1 < (riemannZeta 3).re := one_lt_riemannZeta_three_re
  have hzeta_hi : (riemannZeta 3).re ≤ 11 / 8 := riemannZeta_three_re_le
  have hpi_lo : 3 < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  have hpi2_lo : 9 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < 16 := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

private theorem gridPeelingConst_cube_mul :
    gridPeelingConst ^ 3 * (2 * (riemannZeta 3).re / Real.pi ^ 2) = 1 := by
  set α₀ : ℝ := 2 * (riemannZeta 3).re / Real.pi ^ 2
  have hα₀ : 0 < α₀ := by linarith [alphaZero_bounds.1]
  have hcg : gridPeelingConst = (1 / α₀) ^ (1 / 3 : ℝ) := by
    rw [gridPeelingConst_def]
    congr 1
    dsimp [α₀]
    field_simp
  rw [hcg, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
  norm_num
  field_simp [hα₀.ne']

private theorem one_lt_gridPeelingConst_lt_two :
    1 < gridPeelingConst ∧ gridPeelingConst < 2 := by
  set α₀ : ℝ := 2 * (riemannZeta 3).re / Real.pi ^ 2
  have hα := alphaZero_bounds
  have hcg_pos : 0 < gridPeelingConst := gridPeelingConst_pos
  have hcube : gridPeelingConst ^ 3 = 1 / α₀ :=
    eq_one_div_of_mul_eq_one_left gridPeelingConst_cube_mul
  have h3_lt : 3 < gridPeelingConst ^ 3 := by
    rw [hcube, lt_div_iff₀ (by linarith [hα.1])]
    linarith [hα.2]
  have hlt_8 : gridPeelingConst ^ 3 < 8 := by
    rw [hcube, div_lt_iff₀ (by linarith [hα.1])]
    linarith [hα.1]
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hpow : gridPeelingConst ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hcg_pos.le hle 3
    linarith
  · by_contra! hge
    have hpow : 8 ≤ gridPeelingConst ^ 3 := by
      simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) hge 3
    linarith

/-! ### 3. Quantitative Finite-`n` Sandwich Estimate (Proof of Theorem 1) -/

private lemma log_three_lt_two : Real.log 3 < 2 := by
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])
  have h3lt4 : (3 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
  have hlog3 : Real.log 3 < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (by norm_num) h3lt4
  rw [Real.log_pow] at hlog3
  norm_num at hlog3
  linarith

private lemma log_gt_forty_of_ge {R : ℝ} (hR : (10 ^ 24 : ℝ) ≤ R) : 40 < Real.log R := by
  have hpow : ((2 : ℝ) ^ 79) ≤ R := by linarith [show (2 : ℝ) ^ 79 ≤ 10 ^ 24 by norm_num]
  have hlog : Real.log ((2 : ℝ) ^ 79) ≤ Real.log R := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith [Real.log_two_gt_d9]

private lemma rpow_one_sixth_ge_ten_pow_4 {R : ℝ} (hR : (10 ^ 24 : ℝ) ≤ R) :
    (10 ^ 4 : ℝ) ≤ R ^ (1 / 6 : ℝ) := by
  have hpow : ((10 ^ 4 : ℝ) ^ (6 : ℕ)) ≤ R := by
    linarith [show (10 ^ 4 : ℝ) ^ 6 = 10 ^ 24 by norm_num]
  have h := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / 6)
  rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)] at h
  norm_num at h
  simpa [show (10 ^ 4 : ℝ) = 10000 by norm_num] using h

private lemma log_le_six_rpow_one_sixth {R : ℝ} (hR : 0 < R) :
    Real.log R ≤ 6 * R ^ (1 / 6 : ℝ) := by
  have h1 : Real.log (R ^ (1 / 6 : ℝ)) ≤ R ^ (1 / 6 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR _)
  have h2 : Real.log (R ^ (1 / 6 : ℝ)) = (1 / 6 : ℝ) * Real.log R := Real.log_rpow hR _
  linarith

private lemma window_rpow_facts {R : ℝ} (hR24 : (10 ^ 24 : ℝ) ≤ R) :
    0 < R ∧ (10 ^ 4 : ℝ) ≤ R ^ (1 / 6 : ℝ) ∧
      R ^ (1 / 3 : ℝ) = (R ^ (1 / 6 : ℝ)) ^ 2 ∧
      (R ^ (1 / 3 : ℝ)) ^ 3 = R ∧
      R ^ (2 / 3 : ℝ) = (R ^ (1 / 3 : ℝ)) ^ 2 ∧
      (10 ^ 8 : ℝ) ≤ R ^ (1 / 3 : ℝ) ∧
      (10 ^ 16 : ℝ) ≤ R ^ (2 / 3 : ℝ) := by
  have hR : 0 < R := by linarith only [hR24]
  have hR6 : (10 ^ 4 : ℝ) ≤ R ^ (1 / 6 : ℝ) := rpow_one_sixth_ge_ten_pow_4 hR24
  have hR3_sq : R ^ (1 / 3 : ℝ) = (R ^ (1 / 6 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR.le]; norm_num
  have hR3_cb : (R ^ (1 / 3 : ℝ)) ^ 3 = R := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hR.le]; norm_num
  have hR23_eq : R ^ (2 / 3 : ℝ) = (R ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR.le]; norm_num
  have hR3_ge : (10 ^ 8 : ℝ) ≤ R ^ (1 / 3 : ℝ) := by rw [hR3_sq]; nlinarith only [hR6]
  have hR23_ge : (10 ^ 16 : ℝ) ≤ R ^ (2 / 3 : ℝ) := by rw [hR23_eq]; nlinarith only [hR3_ge]
  exact ⟨hR, hR6, hR3_sq, hR3_cb, hR23_eq, hR3_ge, hR23_ge⟩

private lemma window_scale_facts {R : ℝ} (hR24 : (10 ^ 24 : ℝ) ≤ R) :
    40 < Real.log R ∧ Real.log R ≤ 6 * R ^ (1 / 6 : ℝ) ∧
      R ^ (1 / 3 : ℝ) < gridPeelingConst * R ^ (1 / 3 : ℝ) ∧
      gridPeelingConst * R ^ (1 / 3 : ℝ) < 2 * R ^ (1 / 3 : ℝ) ∧
      50 * Real.log R ≤ (3 / 10 : ℝ) * R ^ (1 / 3 : ℝ) ∧
      (2 * (riemannZeta 3).re / Real.pi ^ 2) *
        (gridPeelingConst * R ^ (1 / 3 : ℝ)) ^ 3 = R := by
  obtain ⟨hR, hR6, hR3_sq, hR3_cb, -, -, -⟩ := window_rpow_facts hR24
  have hlogR40 : 40 < Real.log R := log_gt_forty_of_ge hR24
  have hlogR_le : Real.log R ≤ 6 * R ^ (1 / 6 : ℝ) := log_le_six_rpow_one_sixth hR
  have hcg := one_lt_gridPeelingConst_lt_two
  set t_star : ℝ := gridPeelingConst * R ^ (1 / 3 : ℝ)
  have ht_star_lo : R ^ (1 / 3 : ℝ) < t_star :=
    lt_mul_of_one_lt_left (Real.rpow_pos_of_pos hR _) hcg.1
  have ht_star_hi : t_star < 2 * R ^ (1 / 3 : ℝ) :=
    mul_lt_mul_of_pos_right hcg.2 (Real.rpow_pos_of_pos hR _)
  have hΔ_le : 50 * Real.log R ≤ (3 / 10 : ℝ) * R ^ (1 / 3 : ℝ) := by
    have h3 : 300 * R ^ (1 / 6 : ℝ) ≤ (3 / 10 : ℝ) * R ^ (1 / 3 : ℝ) := by
      rw [hR3_sq]; nlinarith only [hR6]
    linarith only [hlogR_le, h3]
  have ht_star_cb : (2 * (riemannZeta 3).re / Real.pi ^ 2) * t_star ^ 3 = R := by
    calc (2 * (riemannZeta 3).re / Real.pi ^ 2) * t_star ^ 3
        = (gridPeelingConst ^ 3 * (2 * (riemannZeta 3).re / Real.pi ^ 2)) *
            (R ^ (1 / 3 : ℝ)) ^ 3 := by
          dsimp [t_star]; ring
      _ = R := by rw [gridPeelingConst_cube_mul, one_mul, hR3_cb]
  exact ⟨hlogR40, hlogR_le, ht_star_lo, ht_star_hi, hΔ_le, ht_star_cb⟩

private lemma horizPeriod_window_lower {R : ℝ} (hR24 : (10 ^ 24 : ℝ) ≤ R) {t : ℕ}
    (ht_lo : (1 / 2 : ℝ) * R ^ (1 / 3 : ℝ) ≤ (t : ℝ))
    (ht_hi : (t : ℝ) ≤ 3 * R ^ (1 / 3 : ℝ)) :
    (1 / 128 : ℝ) * R ≤ (horizPeriod t : ℝ) := by
  obtain ⟨hR, hR6, hR3_sq, hR3_cb, -, hR3_ge, -⟩ := window_rpow_facts hR24
  have ht2 : 2 ≤ t := by
    have h1 : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast h1
  have hH := (abs_le.mp (abs_horizPeriod_sub_le ht2)).1
  have hlogR : Real.log R ≤ 6 * R ^ (1 / 6 : ℝ) := log_le_six_rpow_one_sixth hR
  have hlog_t : Real.log (t : ℝ) ≤ (1 / 2 : ℝ) * Real.log R := by
    have hlogR40 : 40 < Real.log R := log_gt_forty_of_ge hR24
    have hle : Real.log (t : ℝ) ≤ Real.log (3 * R ^ (1 / 3 : ℝ)) :=
      Real.log_le_log (by positivity) ht_hi
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hR _).ne', Real.log_rpow hR] at hle
    linarith [log_three_lt_two]
  have h33 : 33 * R ^ (1 / 6 : ℝ) ≤ (1 / 32 : ℝ) * R ^ (1 / 3 : ℝ) := by
    rw [hR3_sq]; nlinarith
  have h11log : 11 * Real.log (t : ℝ) ≤ (1 / 16 : ℝ) * (t : ℝ) := by linarith
  set α₀ : ℝ := 2 * (riemannZeta 3).re / Real.pi ^ 2
  have hα₀ : 1 / 8 < α₀ := alphaZero_bounds.1
  have hsq : (0 : ℝ) ≤ (t : ℝ) ^ 2 := sq_nonneg _
  have h11 : 11 * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) ≤ (1 / 16 : ℝ) * (t : ℝ) ^ 3 := by nlinarith
  have hlow : (1 / 16 : ℝ) * (t : ℝ) ^ 3 ≤ (horizPeriod t : ℝ) := by
    have hpow3_nn : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    have h1 : (1 / 8 : ℝ) * (t : ℝ) ^ 3 ≤ α₀ * (t : ℝ) ^ 3 := by nlinarith
    linarith
  have hpow3 : (1 / 8 : ℝ) * R ≤ (t : ℝ) ^ 3 := by
    calc (1 / 8 : ℝ) * R = ((1 / 2 : ℝ) * R ^ (1 / 3 : ℝ)) ^ 3 := by
          rw [mul_pow, hR3_cb]; norm_num
      _ ≤ (t : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) ht_lo 3
  linarith

private lemma sandwich_quad_gap_le {R H : ℝ} (hR24 : (10 ^ 24 : ℝ) ≤ R)
    (hHR : (1 / 128 : ℝ) * R ≤ H) (hdiff : 1 ≤ |H - R|) :
    (1 / H) ^ 2 / (2 * |1 / R - 1 / H|) ≤ 64 := by
  have hR : 0 < R := by linarith
  have hH : 0 < H := by linarith
  have habs : |1 / R - 1 / H| = |H - R| / (R * H) := by
    rw [one_div, one_div, inv_sub_inv hR.ne' hH.ne', abs_div, abs_of_pos (mul_pos hR hH)]
  rw [habs]
  have hne : |H - R| ≠ 0 := by linarith
  have hrew : (1 / H) ^ 2 / (2 * (|H - R| / (R * H))) = R / (2 * H * |H - R|) := by
    field_simp
  rw [hrew, div_le_iff₀ (by positivity)]
  have hmul : (1 / 128 : ℝ) * R ≤ H * |H - R| := by nlinarith
  linarith

private lemma peelCurveFine_upper_window {R : ℝ} (hR24 : (10 ^ 24 : ℝ) ≤ R) :
    let t_star := gridPeelingConst * R ^ (1 / 3 : ℝ)
    let t_minus : ℕ := ⌊t_star - 50 * Real.log R⌋₊
    let T_m : ℕ := 2 * (t_minus / 2) + 1
    1 ≤ t_minus ∧ (1 / 2 : ℝ) * R ^ (1 / 3 : ℝ) ≤ (t_minus : ℝ) ∧
      (t_minus : ℝ) ≤ 3 * R ^ (1 / 3 : ℝ) ∧
      (1 / 2 : ℝ) * t_star < (T_m : ℝ) ∧ t_star - (T_m : ℝ) ≤ 51 * Real.log R ∧
      (horizPeriod t_minus : ℝ) < R ∧ 1 ≤ |(horizPeriod t_minus : ℝ) - R| ∧
      40 * ((t_minus : ℝ) ^ 2 * Real.log (t_minus : ℝ)) ≤
        80 * R ^ (2 / 3 : ℝ) * Real.log R := by
  obtain ⟨hR, -, -, -, hR23_eq, hR3_ge, -⟩ := window_rpow_facts hR24
  obtain ⟨hlogR40, -, ht_star_lo, ht_star_hi, hΔ_le, ht_star_cb⟩ := window_scale_facts hR24
  set t_star : ℝ := gridPeelingConst * R ^ (1 / 3 : ℝ)
  let t_minus : ℕ := ⌊t_star - 50 * Real.log R⌋₊
  let T_m : ℕ := 2 * (t_minus / 2) + 1
  have hsub1 : t_star - 50 * Real.log R - 1 < (t_minus : ℝ) := by
    linarith only [Nat.lt_floor_add_one (t_star - 50 * Real.log R)]
  have hsub2 : (t_minus : ℝ) ≤ t_star - 50 * Real.log R :=
    Nat.floor_le (by linarith only [ht_star_lo, hΔ_le, hR3_ge])
  have ht_m_half : (1 / 2 : ℝ) * R ^ (1 / 3 : ℝ) ≤ (t_minus : ℝ) := by
    linarith only [hsub1, ht_star_lo, hΔ_le, hR3_ge]
  have ht_m_half_t : (1 / 2 : ℝ) * t_star < (t_minus : ℝ) := by
    linarith only [hsub1, ht_star_lo, hΔ_le, hR3_ge]
  have ht_m_hi : (t_minus : ℝ) ≤ 3 * R ^ (1 / 3 : ℝ) := by
    linarith only [hsub2, ht_star_hi, hlogR40, hR3_ge]
  have ht_m_2 : 2 ≤ t_minus := by
    exact_mod_cast (by linarith only [ht_m_half, hR3_ge] : (2 : ℝ) ≤ (t_minus : ℝ))
  have hTm_lo : (t_minus : ℝ) ≤ (T_m : ℝ) :=
    by dsimp [T_m]; exact_mod_cast (by omega : t_minus ≤ 2 * (t_minus / 2) + 1)
  have hTm_half : (1 / 2 : ℝ) * t_star < (T_m : ℝ) := by linarith only [ht_m_half_t, hTm_lo]
  have hdt_m : t_star - (T_m : ℝ) ≤ 51 * Real.log R := by
    linarith only [hsub1, hTm_lo, hlogR40]
  have hlog_m : Real.log (t_minus : ℝ) ≤ (1 / 2 : ℝ) * Real.log R := by
    have h1 : Real.log (t_minus : ℝ) ≤ Real.log (3 * R ^ (1 / 3 : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < t_minus)) ht_m_hi
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hR _).ne', Real.log_rpow hR] at h1
    linarith only [h1, hlogR40, log_three_lt_two]
  set α₀ : ℝ := 2 * (riemannZeta 3).re / Real.pi ^ 2
  have hα₀ : 1 / 8 < α₀ := alphaZero_bounds.1
  have hHm_bd := (abs_le.mp (abs_horizPeriod_sub_le ht_m_2)).2
  have hHm_gap : (53 / 4 : ℝ) * (t_minus : ℝ) ^ 2 * Real.log R ≤
      R - (horizPeriod t_minus : ℝ) := by
    have hm_nn : (0 : ℝ) ≤ (t_minus : ℝ) ^ 2 := sq_nonneg _
    have h11 : 11 * ((t_minus : ℝ) ^ 2 * Real.log (t_minus : ℝ)) ≤
        (11 / 2 : ℝ) * (t_minus : ℝ) ^ 2 * Real.log R := by nlinarith only [hlog_m, hm_nn]
    have hcub : t_star ^ 3 - (t_minus : ℝ) ^ 3 =
        (t_star - (t_minus : ℝ)) * (t_star ^ 2 + t_star * (t_minus : ℝ) + (t_minus : ℝ) ^ 2) := by
      ring
    have hm_lt : (t_minus : ℝ) ≤ t_star := by linarith only [hsub2, hlogR40]
    have hm_nn0 : (0 : ℝ) ≤ (t_minus : ℝ) := Nat.cast_nonneg _
    have h3sq : 3 * (t_minus : ℝ) ^ 2 ≤
        t_star ^ 2 + t_star * (t_minus : ℝ) + (t_minus : ℝ) ^ 2 := by
      nlinarith only [hm_lt, hm_nn0]
    have hdiff_lb : 50 * Real.log R ≤ t_star - (t_minus : ℝ) := by linarith only [hsub2]
    have hprod1 : (1 / 8 : ℝ) * (50 * Real.log R) ≤ α₀ * (t_star - (t_minus : ℝ)) :=
      mul_le_mul hα₀.le hdiff_lb (by linarith only [hlogR40]) (by linarith only [hα₀])
    have hcub_lb : (150 / 8 : ℝ) * (t_minus : ℝ) ^ 2 * Real.log R ≤
        R - α₀ * (t_minus : ℝ) ^ 3 := by
      conv_rhs => rw [← ht_star_cb]
      rw [show α₀ * t_star ^ 3 - α₀ * (t_minus : ℝ) ^ 3 =
        α₀ * (t_star ^ 3 - (t_minus : ℝ) ^ 3) by ring, hcub]
      calc (150 / 8 : ℝ) * (t_minus : ℝ) ^ 2 * Real.log R
          = ((1 / 8 : ℝ) * (50 * Real.log R)) * (3 * (t_minus : ℝ) ^ 2) := by ring
        _ ≤ (α₀ * (t_star - (t_minus : ℝ))) *
            (t_star ^ 2 + t_star * (t_minus : ℝ) + (t_minus : ℝ) ^ 2) :=
            mul_le_mul hprod1 h3sq (by positivity) (by linarith only [hα₀, hlogR40, hprod1])
        _ = α₀ * ((t_star - (t_minus : ℝ)) *
            (t_star ^ 2 + t_star * (t_minus : ℝ) + (t_minus : ℝ) ^ 2)) := by ring
    linarith only [hHm_bd, h11, hcub_lb]
  have hHm_lt : (horizPeriod t_minus : ℝ) < R := by
    have hm2 : (4 : ℝ) ≤ (t_minus : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (t_minus : ℝ) := by exact_mod_cast ht_m_2
      nlinarith only [this]
    have hpos : 0 < (53 / 4 : ℝ) * (t_minus : ℝ) ^ 2 * Real.log R := by
      nlinarith only [hm2, hlogR40]
    linarith only [hHm_gap, hpos]
  have hHm_diff1 : 1 ≤ |(horizPeriod t_minus : ℝ) - R| := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hHm_lt)]
    have hm2 : (4 : ℝ) ≤ (t_minus : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (t_minus : ℝ) := by exact_mod_cast ht_m_2
      nlinarith only [this]
    nlinarith only [hm2, hlogR40, hHm_gap]
  have hEm : 40 * ((t_minus : ℝ) ^ 2 * Real.log (t_minus : ℝ)) ≤
      80 * R ^ (2 / 3 : ℝ) * Real.log R := by
    have hle2 : (t_minus : ℝ) ≤ 2 * R ^ (1 / 3 : ℝ) := by
      linarith only [hsub2, ht_star_hi, hlogR40]
    have hsq : (t_minus : ℝ) ^ 2 ≤ 4 * R ^ (2 / 3 : ℝ) := by
      calc (t_minus : ℝ) ^ 2 ≤ (2 * R ^ (1 / 3 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hle2 2
        _ = 4 * R ^ (2 / 3 : ℝ) := by rw [mul_pow, hR23_eq]; ring
    have hlog_nn : 0 ≤ Real.log (t_minus : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t_minus))
    nlinarith only [hsq, hlog_m, hlog_nn, hlogR40, Real.rpow_nonneg hR.le (2 / 3 : ℝ)]
  exact ⟨by omega, ht_m_half, ht_m_hi, hTm_half, hdt_m, hHm_lt, hHm_diff1, hEm⟩

private lemma peelCurveFine_lower_window {R : ℝ} (hR24 : (10 ^ 24 : ℝ) ≤ R) :
    let t_star := gridPeelingConst * R ^ (1 / 3 : ℝ)
    let t_plus : ℕ := ⌈t_star + 50 * Real.log R⌉₊
    let T_p : ℕ := 2 * (t_plus / 2) + 1
    1 ≤ t_plus ∧ (1 / 2 : ℝ) * R ^ (1 / 3 : ℝ) ≤ (t_plus : ℝ) ∧
      (t_plus : ℝ) ≤ 3 * R ^ (1 / 3 : ℝ) ∧
      t_star < (T_p : ℝ) ∧ (T_p : ℝ) - t_star ≤ 51 * Real.log R ∧
      R < (horizPeriod t_plus : ℝ) ∧ 1 ≤ |(horizPeriod t_plus : ℝ) - R| ∧
      40 * ((t_plus : ℝ) ^ 2 * Real.log (t_plus : ℝ)) ≤
        180 * R ^ (2 / 3 : ℝ) * Real.log R := by
  obtain ⟨hR, -, -, -, hR23_eq, hR3_ge, -⟩ := window_rpow_facts hR24
  obtain ⟨hlogR40, -, ht_star_lo, ht_star_hi, hΔ_le, ht_star_cb⟩ := window_scale_facts hR24
  set t_star : ℝ := gridPeelingConst * R ^ (1 / 3 : ℝ)
  let t_plus : ℕ := ⌈t_star + 50 * Real.log R⌉₊
  let T_p : ℕ := 2 * (t_plus / 2) + 1
  have hsub1 : t_star + 50 * Real.log R ≤ (t_plus : ℝ) := Nat.le_ceil _
  have hsub2 : (t_plus : ℝ) < t_star + 50 * Real.log R + 1 :=
    Nat.ceil_lt_add_one (by linarith only [ht_star_lo, hR3_ge, hlogR40])
  have ht_p_half : (1 / 2 : ℝ) * R ^ (1 / 3 : ℝ) ≤ (t_plus : ℝ) := by
    linarith only [hsub1, ht_star_lo, hlogR40, hR3_ge]
  have ht_p_hi : (t_plus : ℝ) ≤ 3 * R ^ (1 / 3 : ℝ) := by
    linarith only [hsub2, ht_star_hi, hΔ_le, hR3_ge]
  have ht_p_2 : 2 ≤ t_plus := by
    exact_mod_cast (by linarith only [ht_p_half, hR3_ge] : (2 : ℝ) ≤ (t_plus : ℝ))
  have hTp_lo : (t_plus : ℝ) ≤ (T_p : ℝ) :=
    by dsimp [T_p]; exact_mod_cast (by omega : t_plus ≤ 2 * (t_plus / 2) + 1)
  have hTp_hi : (T_p : ℝ) ≤ (t_plus : ℝ) + 1 :=
    by dsimp [T_p]; exact_mod_cast (by omega : 2 * (t_plus / 2) + 1 ≤ t_plus + 1)
  have hTp_gt_t : t_star < (T_p : ℝ) := by linarith only [hsub1, hTp_lo, hlogR40]
  have hdt_p : (T_p : ℝ) - t_star ≤ 51 * Real.log R := by
    linarith only [hsub2, hTp_hi, hlogR40]
  have hlog_p : Real.log (t_plus : ℝ) ≤ (1 / 2 : ℝ) * Real.log R := by
    have h1 : Real.log (t_plus : ℝ) ≤ Real.log (3 * R ^ (1 / 3 : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < t_plus)) ht_p_hi
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hR _).ne', Real.log_rpow hR] at h1
    linarith only [h1, hlogR40, log_three_lt_two]
  set α₀ : ℝ := 2 * (riemannZeta 3).re / Real.pi ^ 2
  have hα₀ : 1 / 8 < α₀ := alphaZero_bounds.1
  have hHp_bd := (abs_le.mp (abs_horizPeriod_sub_le ht_p_2)).1
  have hHp_gap : (3 / 4 : ℝ) * (t_plus : ℝ) ^ 2 * Real.log R ≤
      (horizPeriod t_plus : ℝ) - R := by
    have hp_nn : (0 : ℝ) ≤ (t_plus : ℝ) ^ 2 := sq_nonneg _
    have h11 : 11 * ((t_plus : ℝ) ^ 2 * Real.log (t_plus : ℝ)) ≤
        (11 / 2 : ℝ) * (t_plus : ℝ) ^ 2 * Real.log R := by nlinarith only [hlog_p, hp_nn]
    have hcub : (t_plus : ℝ) ^ 3 - t_star ^ 3 =
        ((t_plus : ℝ) - t_star) * ((t_plus : ℝ) ^ 2 + (t_plus : ℝ) * t_star + t_star ^ 2) := by
      ring
    have hst_nn : 0 ≤ t_star := by linarith only [ht_star_lo, hR3_ge]
    have hp_nn0 : (0 : ℝ) ≤ (t_plus : ℝ) := Nat.cast_nonneg _
    have hsq : (t_plus : ℝ) ^ 2 ≤ (t_plus : ℝ) ^ 2 + (t_plus : ℝ) * t_star + t_star ^ 2 := by
      nlinarith only [hst_nn, hp_nn0]
    have hdiff_lb : 50 * Real.log R ≤ (t_plus : ℝ) - t_star := by linarith only [hsub1]
    have hprod1 : (1 / 8 : ℝ) * (50 * Real.log R) ≤ α₀ * ((t_plus : ℝ) - t_star) :=
      mul_le_mul hα₀.le hdiff_lb (by linarith only [hlogR40]) (by linarith only [hα₀])
    have hcub_lb : (50 / 8 : ℝ) * (t_plus : ℝ) ^ 2 * Real.log R ≤
        α₀ * (t_plus : ℝ) ^ 3 - R := by
      conv_rhs => rw [← ht_star_cb]
      rw [show α₀ * (t_plus : ℝ) ^ 3 - α₀ * t_star ^ 3 =
        α₀ * ((t_plus : ℝ) ^ 3 - t_star ^ 3) by ring, hcub]
      calc (50 / 8 : ℝ) * (t_plus : ℝ) ^ 2 * Real.log R
          = ((1 / 8 : ℝ) * (50 * Real.log R)) * (t_plus : ℝ) ^ 2 := by ring
        _ ≤ (α₀ * ((t_plus : ℝ) - t_star)) *
            ((t_plus : ℝ) ^ 2 + (t_plus : ℝ) * t_star + t_star ^ 2) :=
            mul_le_mul hprod1 hsq (by positivity) (by linarith only [hα₀, hlogR40, hprod1])
        _ = α₀ * (((t_plus : ℝ) - t_star) *
            ((t_plus : ℝ) ^ 2 + (t_plus : ℝ) * t_star + t_star ^ 2)) := by ring
    linarith only [hHp_bd, h11, hcub_lb]
  have hHp_gt : R < (horizPeriod t_plus : ℝ) := by
    have hp2 : (4 : ℝ) ≤ (t_plus : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (t_plus : ℝ) := by exact_mod_cast ht_p_2
      nlinarith only [this]
    have hpos : 0 < (3 / 4 : ℝ) * (t_plus : ℝ) ^ 2 * Real.log R := by
      nlinarith only [hp2, hlogR40]
    linarith only [hHp_gap, hpos]
  have hHp_diff1 : 1 ≤ |(horizPeriod t_plus : ℝ) - R| := by
    rw [abs_of_pos (sub_pos.mpr hHp_gt)]
    have hp2 : (4 : ℝ) ≤ (t_plus : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (t_plus : ℝ) := by exact_mod_cast ht_p_2
      nlinarith only [this]
    nlinarith only [hp2, hlogR40, hHp_gap]
  have hEp : 40 * ((t_plus : ℝ) ^ 2 * Real.log (t_plus : ℝ)) ≤
      180 * R ^ (2 / 3 : ℝ) * Real.log R := by
    have hsq : (t_plus : ℝ) ^ 2 ≤ 9 * R ^ (2 / 3 : ℝ) := by
      calc (t_plus : ℝ) ^ 2 ≤ (3 * R ^ (1 / 3 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) ht_p_hi 2
        _ = 9 * R ^ (2 / 3 : ℝ) := by rw [mul_pow, hR23_eq]; ring
    have hlog_nn : 0 ≤ Real.log (t_plus : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t_plus))
    nlinarith only [hsq, hlog_p, hlog_nn, hlogR40, Real.rpow_nonneg hR.le (2 / 3 : ℝ)]
  exact ⟨by omega, ht_p_half, ht_p_hi, hTp_gt_t, hdt_p, hHp_gt, hHp_diff1, hEp⟩

/-- **Explicit finite-`n` vertical distance bound** for `1 / n`-grid peeling of
`y = a x² / 2 + b x + c` against `Π^T(x) = a x² / 2 + b x + c + T a^{1/3}`, uniform across
`a > 0`, `b, c : ℝ`, `T ≥ 0`, `x : ℝ`, and all `n ≥ max 1 (10^24 * a)`. -/
theorem abs_peelCurveFine_sub_parabolaACSF_le {a : ℝ} (ha : 0 < a) (b c : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {n : ℕ} (hn1 : 1 ≤ n) (hna : (10 ^ 24 : ℝ) * a ≤ (n : ℝ)) (x : ℝ) :
    let m : ℕ := ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
    |peelCurveFine n m (parabola a b c) x - parabolaACSF a b c T x| ≤
      400 * ((T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
        (n : ℝ) ^ (1 / 3 : ℝ)) := by
  dsimp only
  set m : ℕ := ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
  set R : ℝ := (n : ℝ) / a
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hR24 : (10 ^ 24 : ℝ) ≤ R := (le_div_iff₀ ha).mpr hna
  obtain ⟨hR, -, -, -, -, hR3_ge, hR23_ge⟩ := window_rpow_facts hR24
  obtain ⟨hlogR40, -, ht_star_lo, -, -, -⟩ := window_scale_facts hR24
  have hRlog_67 : (67 : ℝ) ≤ R ^ (2 / 3 : ℝ) * Real.log R := by
    nlinarith only [hR23_ge, hlogR40]
  set t_star : ℝ := gridPeelingConst * R ^ (1 / 3 : ℝ)
  have ht_star_pos : 0 < t_star := (Real.rpow_pos_of_pos hR _).trans ht_star_lo
  -- Algebraic rescaling identities.
  have hpeel_eq : peelCurveFine n m (parabola a b c) x - parabolaACSF a b c T x =
      (peelCurve m (parabola (a / (n : ℝ)) b (c * (n : ℝ))) ((n : ℝ) * x) -
        parabola (a / (n : ℝ)) b (c * (n : ℝ)) ((n : ℝ) * x) -
        T * (n : ℝ) * a ^ (1 / 3 : ℝ)) / (n : ℝ) := by
    rw [peelCurveFine_eq_scale hn1, scaleToUnitGrid_parabola n hn1, parabolaACSF_apply]
    have hpar : parabola (a / (n : ℝ)) b (c * (n : ℝ)) ((n : ℝ) * x) =
        (n : ℝ) * parabola a b c x := by
      rw [parabola_apply, parabola_apply]; field_simp [hn_pos.ne']
    rw [hpar, parabola_apply, sub_div, sub_div, mul_div_cancel_left₀ _ hn_pos.ne',
      show T * (n : ℝ) * a ^ (1 / 3 : ℝ) / (n : ℝ) = T * a ^ (1 / 3 : ℝ) by
        field_simp [hn_pos.ne']]
    ring
  have htarget_eq : gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star =
      T * (n : ℝ) * a ^ (1 / 3 : ℝ) := by
    have hRdiv : R ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) / a ^ (1 / 3 : ℝ) :=
      Real.div_rpow hn_pos.le ha.le (1 / 3 : ℝ)
    have hnpow : (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    dsimp [t_star]
    rw [hRdiv, hnpow]
    have h1 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have h2 : (0 : ℝ) < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
    field_simp [gridPeelingConst_pos.ne', h1.ne', h2.ne']
  have hscale_div : (n : ℝ) * a ^ (1 / 3 : ℝ) / R ^ (1 / 3 : ℝ) =
      a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hRdiv : R ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) / a ^ (1 / 3 : ℝ) :=
      Real.div_rpow hn_pos.le ha.le (1 / 3 : ℝ)
    have hn_split : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have ha_split : a ^ (1 / 3 : ℝ) * a ^ (1 / 3 : ℝ) = a ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add ha]; norm_num
    have h1 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    rw [hRdiv]
    calc (n : ℝ) * a ^ (1 / 3 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ) / a ^ (1 / 3 : ℝ))
        = (n : ℝ) * (a ^ (1 / 3 : ℝ) * a ^ (1 / 3 : ℝ)) / (n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [div_div_eq_mul_div, mul_assoc]
      _ = ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) * a ^ (2 / 3 : ℝ) /
            (n : ℝ) ^ (1 / 3 : ℝ) := by rw [hn_split, ha_split]
      _ = a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
            field_simp [h1.ne']
  have hR23_div_n : R ^ (2 / 3 : ℝ) / (n : ℝ) = a ^ (-2 / 3 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hRdiv : R ^ (2 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) / a ^ (2 / 3 : ℝ) :=
      Real.div_rpow hn_pos.le ha.le (2 / 3 : ℝ)
    have hn_split : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have ha2 : (0 : ℝ) < a ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
    rw [hRdiv]
    calc ((n : ℝ) ^ (2 / 3 : ℝ) / a ^ (2 / 3 : ℝ)) / (n : ℝ)
        = (n : ℝ) ^ (2 / 3 : ℝ) / (a ^ (2 / 3 : ℝ) *
            ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) := by rw [hn_split, div_div]
      _ = (a ^ (2 / 3 : ℝ))⁻¹ / (n : ℝ) ^ (1 / 3 : ℝ) := by
            field_simp [h2.ne', ha2.ne']
      _ = a ^ (-2 / 3 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg ha.le]
  have hm_hi : (m : ℝ) ≤ gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) :=
    Nat.floor_le (mul_nonneg (mul_nonneg gridPeelingConst_pos.le hT) (by positivity))
  have hm_lo : gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) - 1 < (m : ℝ) := by
    linarith only [Nat.lt_floor_add_one (gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ))]
  -- Upper sandwich at `t_minus`.
  let t_minus : ℕ := ⌊t_star - 50 * Real.log R⌋₊
  let T_m : ℕ := 2 * (t_minus / 2) + 1
  obtain ⟨htm1, htm_half, htm_hi, hTm_half, hdt_m, hHm_lt, hHm_diff1, hEm⟩ :=
    peelCurveFine_upper_window hR24
  change 1 ≤ t_minus at htm1
  change (1 / 2 : ℝ) * R ^ (1 / 3 : ℝ) ≤ (t_minus : ℝ) at htm_half
  change (t_minus : ℝ) ≤ 3 * R ^ (1 / 3 : ℝ) at htm_hi
  change (1 / 2 : ℝ) * t_star < (T_m : ℝ) at hTm_half
  change t_star - (T_m : ℝ) ≤ 51 * Real.log R at hdt_m
  change (horizPeriod t_minus : ℝ) < R at hHm_lt
  change 1 ≤ |(horizPeriod t_minus : ℝ) - R| at hHm_diff1
  change 40 * ((t_minus : ℝ) ^ 2 * Real.log (t_minus : ℝ)) ≤
    80 * R ^ (2 / 3 : ℝ) * Real.log R at hEm
  have ha_eq : a / (n : ℝ) = 1 / R := by simp [R]
  have ha_lt_m : a / (n : ℝ) < 1 / (horizPeriod t_minus : ℝ) := by
    have hHm_pos : (0 : ℝ) < (horizPeriod t_minus : ℝ) := by exact_mod_cast horizPeriod_pos htm1
    rw [ha_eq]
    exact one_div_lt_one_div_of_lt hHm_pos hHm_lt
  have hquad_m : (1 / (horizPeriod t_minus : ℝ)) ^ 2 /
      (2 * (1 / (horizPeriod t_minus : ℝ) - a / (n : ℝ))) ≤ 64 := by
    have hpos : 0 < 1 / (horizPeriod t_minus : ℝ) - a / (n : ℝ) := sub_pos.mpr ha_lt_m
    rw [ha_eq] at hpos ⊢
    rw [← abs_of_pos hpos, abs_sub_comm]
    exact sandwich_quad_gap_le hR24 (horizPeriod_window_lower hR24 htm_half htm_hi) hHm_diff1
  have hup_sand := peelCurve_parabola_upper_sandwich (t := t_minus) htm1
    (by positivity : 0 ≤ a / (n : ℝ)) ha_lt_m b (c * (n : ℝ)) m ((n : ℝ) * x)
  dsimp only at hup_sand
  have htm_ne1 : t_minus ≠ 1 := by
    have h2 : (2 : ℝ) ≤ (t_minus : ℝ) := by linarith only [htm_half, hR3_ge]
    have h2n : 2 ≤ t_minus := by exact_mod_cast h2
    omega
  simp only [htm_ne1, ↓reduceIte] at hup_sand
  have hTm_pos : (0 : ℝ) < (T_m : ℝ) := by linarith only [hTm_half, ht_star_pos]
  have hstep_up : ((m / T_m : ℕ) : ℝ) - T * (n : ℝ) * a ^ (1 / 3 : ℝ) ≤
      102 * T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R := by
    have hdiv_le : ((m / T_m : ℕ) : ℝ) ≤ (m : ℝ) / (T_m : ℝ) :=
      (le_div_iff₀ hTm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self m T_m)
    have hdiv_le' : (m : ℝ) / (T_m : ℝ) ≤
        gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / (T_m : ℝ) :=
      div_le_div_of_nonneg_right hm_hi hTm_pos.le
    rw [← htarget_eq]
    have hdiff_id : gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / (T_m : ℝ) -
        gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star =
        (gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star) *
          ((t_star - (T_m : ℝ)) / (T_m : ℝ)) := by
      field_simp [hTm_pos.ne', ht_star_pos.ne']
    have hfrac : (t_star - (T_m : ℝ)) / (T_m : ℝ) ≤ 102 * Real.log R / t_star := by
      rw [div_le_div_iff₀ hTm_pos ht_star_pos]
      nlinarith only [hdt_m, hTm_half, hlogR40, ht_star_pos]
    have hfac : 0 ≤ T * (n : ℝ) * a ^ (1 / 3 : ℝ) := by positivity
    have hlog_star : Real.log R / t_star ≤ Real.log R / R ^ (1 / 3 : ℝ) :=
      div_le_div_of_nonneg_left (by linarith only [hlogR40])
        (Real.rpow_pos_of_pos hR _) ht_star_lo.le
    calc ((m / T_m : ℕ) : ℝ) - gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star
        ≤ gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / (T_m : ℝ) -
            gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star := by
            linarith only [hdiv_le, hdiv_le']
      _ = (T * (n : ℝ) * a ^ (1 / 3 : ℝ)) * ((t_star - (T_m : ℝ)) / (T_m : ℝ)) := by
            rw [hdiff_id, htarget_eq]
      _ ≤ (T * (n : ℝ) * a ^ (1 / 3 : ℝ)) * (102 * Real.log R / t_star) :=
            mul_le_mul_of_nonneg_left hfrac hfac
      _ ≤ (T * (n : ℝ) * a ^ (1 / 3 : ℝ)) * (102 * Real.log R / R ^ (1 / 3 : ℝ)) := by gcongr
      _ = 102 * T * ((n : ℝ) * a ^ (1 / 3 : ℝ) / R ^ (1 / 3 : ℝ)) * Real.log R := by ring
      _ = 102 * T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R := by
            rw [hscale_div]; ring
  have hup_total : peelCurve m (parabola (a / (n : ℝ)) b (c * (n : ℝ))) ((n : ℝ) * x) -
      parabola (a / (n : ℝ)) b (c * (n : ℝ)) ((n : ℝ) * x) - T * (n : ℝ) * a ^ (1 / 3 : ℝ) ≤
      102 * T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R +
        161 * R ^ (2 / 3 : ℝ) * Real.log R := by
    linarith only [hup_sand, hquad_m, hEm, hstep_up, hRlog_67]
  -- Lower sandwich at `t_plus`.
  let t_plus : ℕ := ⌈t_star + 50 * Real.log R⌉₊
  let T_p : ℕ := 2 * (t_plus / 2) + 1
  obtain ⟨htp1, htp_half, htp_hi, hTp_gt_t, hdt_p, hHp_gt, hHp_diff1, hEp⟩ :=
    peelCurveFine_lower_window hR24
  change 1 ≤ t_plus at htp1
  change (1 / 2 : ℝ) * R ^ (1 / 3 : ℝ) ≤ (t_plus : ℝ) at htp_half
  change (t_plus : ℝ) ≤ 3 * R ^ (1 / 3 : ℝ) at htp_hi
  change t_star < (T_p : ℝ) at hTp_gt_t
  change (T_p : ℝ) - t_star ≤ 51 * Real.log R at hdt_p
  change R < (horizPeriod t_plus : ℝ) at hHp_gt
  change 1 ≤ |(horizPeriod t_plus : ℝ) - R| at hHp_diff1
  change 40 * ((t_plus : ℝ) ^ 2 * Real.log (t_plus : ℝ)) ≤
    180 * R ^ (2 / 3 : ℝ) * Real.log R at hEp
  have ha_gt_p : 1 / (horizPeriod t_plus : ℝ) < a / (n : ℝ) := by
    rw [ha_eq]
    exact one_div_lt_one_div_of_lt hR hHp_gt
  have hquad_p : (1 / (horizPeriod t_plus : ℝ)) ^ 2 /
      (2 * (a / (n : ℝ) - 1 / (horizPeriod t_plus : ℝ))) ≤ 64 := by
    have hpos : 0 < a / (n : ℝ) - 1 / (horizPeriod t_plus : ℝ) := sub_pos.mpr ha_gt_p
    rw [ha_eq] at hpos ⊢
    rw [← abs_of_pos hpos]
    exact sandwich_quad_gap_le hR24 (horizPeriod_window_lower hR24 htp_half htp_hi) hHp_diff1
  have hlo_sand := peelCurve_parabola_lower_sandwich (t := t_plus) htp1 ha_gt_p b (c * (n : ℝ)) m
    ((n : ℝ) * x)
  dsimp only at hlo_sand
  have htp_ne1 : t_plus ≠ 1 := by
    have h2 : (2 : ℝ) ≤ (t_plus : ℝ) := by linarith only [htp_half, hR3_ge]
    have h2n : 2 ≤ t_plus := by exact_mod_cast h2
    omega
  simp only [htp_ne1, ↓reduceIte] at hlo_sand
  have hTp_pos : (0 : ℝ) < (T_p : ℝ) := by linarith only [hTp_gt_t, ht_star_pos]
  have hTp_ge1 : (1 : ℝ) ≤ (T_p : ℝ) := by linarith only [hTp_gt_t, ht_star_lo, hR3_ge]
  have hstep_lo : T * (n : ℝ) * a ^ (1 / 3 : ℝ) - ((m / T_p : ℕ) : ℝ) ≤
      51 * T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R + 2 := by
    have hT_p_pos_nat : 0 < T_p := by dsimp [T_p]; omega
    have hdiv_gt : (m : ℝ) / (T_p : ℝ) - 1 < ((m / T_p : ℕ) : ℝ) := by
      have hlt_R : (m : ℝ) < (((m / T_p : ℕ) : ℝ) + 1) * (T_p : ℝ) := by
        calc (m : ℝ) < ((m / T_p * T_p + T_p : ℕ) : ℝ) :=
              by exact_mod_cast Nat.lt_div_mul_add hT_p_pos_nat
          _ = (((m / T_p : ℕ) : ℝ) + 1) * (T_p : ℝ) := by push_cast; ring
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hTp_pos]
      exact hlt_R
    have hdiv_lo : (gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) - 1) / (T_p : ℝ) - 1 <
        ((m / T_p : ℕ) : ℝ) := by
      have := div_lt_div_of_pos_right hm_lo hTp_pos
      linarith only [this, hdiv_gt]
    have h1Tp : 1 / (T_p : ℝ) ≤ 1 := div_le_one_of_le₀ hTp_ge1 hTp_pos.le
    rw [← htarget_eq]
    have hdiff_id : gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star -
        gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / (T_p : ℝ) =
        (gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star) *
          (((T_p : ℝ) - t_star) / (T_p : ℝ)) := by
      field_simp [hTp_pos.ne', ht_star_pos.ne']
    have hfrac : ((T_p : ℝ) - t_star) / (T_p : ℝ) ≤ 51 * Real.log R / t_star := by
      rw [div_le_div_iff₀ hTp_pos ht_star_pos]
      nlinarith only [hdt_p, hTp_gt_t, hlogR40, ht_star_pos]
    have hfac : 0 ≤ T * (n : ℝ) * a ^ (1 / 3 : ℝ) := by positivity
    have hlog_star : Real.log R / t_star ≤ Real.log R / R ^ (1 / 3 : ℝ) :=
      div_le_div_of_nonneg_left (by linarith only [hlogR40])
        (Real.rpow_pos_of_pos hR _) ht_star_lo.le
    calc gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star - ((m / T_p : ℕ) : ℝ)
        ≤ gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star -
            ((gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) - 1) / (T_p : ℝ) - 1) :=
            by linarith only [hdiv_lo]
      _ = (gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / t_star -
            gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ) / (T_p : ℝ)) +
            (1 / (T_p : ℝ) + 1) := by ring
      _ ≤ (T * (n : ℝ) * a ^ (1 / 3 : ℝ)) * (((T_p : ℝ) - t_star) / (T_p : ℝ)) + 2 := by
            rw [hdiff_id, htarget_eq]; linarith only [h1Tp]
      _ ≤ (T * (n : ℝ) * a ^ (1 / 3 : ℝ)) * (51 * Real.log R / t_star) + 2 := by
            linarith only [mul_le_mul_of_nonneg_left hfrac hfac]
      _ ≤ (T * (n : ℝ) * a ^ (1 / 3 : ℝ)) * (51 * Real.log R / R ^ (1 / 3 : ℝ)) + 2 := by gcongr
      _ = 51 * T * ((n : ℝ) * a ^ (1 / 3 : ℝ) / R ^ (1 / 3 : ℝ)) * Real.log R + 2 := by ring
      _ = 51 * T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R + 2 := by
            rw [hscale_div]; ring
  have hlo_total : -(51 * T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R +
      361 * R ^ (2 / 3 : ℝ) * Real.log R) ≤
      peelCurve m (parabola (a / (n : ℝ)) b (c * (n : ℝ))) ((n : ℝ) * x) -
        parabola (a / (n : ℝ)) b (c * (n : ℝ)) ((n : ℝ) * x) - T * (n : ℝ) * a ^ (1 / 3 : ℝ) := by
    linarith only [hlo_sand, hquad_p, hEp, hstep_lo, hRlog_67]
  have habs_num : |peelCurve m (parabola (a / (n : ℝ)) b (c * (n : ℝ))) ((n : ℝ) * x) -
      parabola (a / (n : ℝ)) b (c * (n : ℝ)) ((n : ℝ) * x) - T * (n : ℝ) * a ^ (1 / 3 : ℝ)| ≤
      400 * (T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R +
        R ^ (2 / 3 : ℝ) * Real.log R) := by
    have hTnn : 0 ≤ T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R := by
      have : 0 ≤ T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      nlinarith only [this, hlogR40]
    have hRnn : 0 ≤ R ^ (2 / 3 : ℝ) * Real.log R := by linarith only [hRlog_67]
    rw [abs_le]
    constructor <;> linarith only [hlo_total, hup_total, hTnn, hRnn]
  rw [hpeel_eq, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  calc |peelCurve m (parabola (a / (n : ℝ)) b (c * (n : ℝ))) ((n : ℝ) * x) -
          parabola (a / (n : ℝ)) b (c * (n : ℝ)) ((n : ℝ) * x) - T * (n : ℝ) * a ^ (1 / 3 : ℝ)|
      ≤ 400 * (T * a ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log R +
          R ^ (2 / 3 : ℝ) * Real.log R) := habs_num
    _ = 400 * ((T * a ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) +
          R ^ (2 / 3 : ℝ) / (n : ℝ)) * Real.log R) * (n : ℝ) := by field_simp [hn_pos.ne']
    _ = 400 * ((T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
          (n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) := by
        have hnpow : (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = 1 / (n : ℝ) ^ (1 / 3 : ℝ) := by
          have hn_split : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have h2 : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
          calc (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)
              = (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
                  by rw [hn_split]
            _ = 1 / (n : ℝ) ^ (1 / 3 : ℝ) := by field_simp [h2.ne']
        rw [hnpow, hR23_div_n]
        ring

/-- **Affine curve-shortening flow and quantitative `1 / n`-grid peeling for parabolas**:
1. For `a > 0`, the parabola `y = a x² / 2 + b x + c` evolves under the planar affine
   curve-shortening flow as the vertical translation `parabolaACSF a b c t x = Π(x) + t a^{1/3}`
   with constant velocity `(0, a^{1/3})`.
2. For `T > 0` and `m = ⌊c_g T n^{4/3}⌋`, as `n → ∞`, the uniform vertical distance between the
   `m`-th peeled `1 / n`-grid curve of `Π` and `Π^T` is
   `O((T a^{2/3} + a^{-2/3}) log(n / a) / n^{1/3})`, with a single absolute constant `C > 0`
   valid across all `a > 0`, `b, c : ℝ`, `T > 0`, and `x : ℝ`. -/
theorem thm_mainParabola :
    (∀ {a : ℝ}, 0 < a → ∀ b c t x : ℝ,
      Affine.IsAffineCurveShorteningFlow
        (fun τ u ↦ WithLp.toLp 2 ![u, parabolaACSF a b c τ u]) univ univ ∧
        deriv (fun τ ↦ (WithLp.toLp 2 ![x, parabolaACSF a b c τ x] :
          EuclideanSpace ℝ (Fin 2))) t = WithLp.toLp 2 ![0, a ^ (1 / 3 : ℝ)]) ∧
      (∃ C > 0, ∀ {a : ℝ}, 0 < a → ∀ b c : ℝ, ∀ {T : ℝ}, 0 < T →
        (∀ᶠ n : ℕ in Filter.atTop, ∀ x : ℝ,
          |peelCurveFine n ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
              (parabola a b c) x - parabolaACSF a b c T x| ≤
            C * ((T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
              (n : ℝ) ^ (1 / 3 : ℝ))) ∧
        Asymptotics.IsBigO Filter.atTop
          (fun n : ℕ ↦ ⨆ x : ℝ,
            |peelCurveFine n ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
              (parabola a b c) x - parabolaACSF a b c T x|)
          (fun n : ℕ ↦
            (T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
              (n : ℝ) ^ (1 / 3 : ℝ))) := by
  refine ⟨fun {a} ha b c t x ↦ ⟨isAffineCurveShorteningFlow_parabolaACSF ha.le b c,
      deriv_time_parabolaACSF a b c t x⟩,
    ⟨400, by norm_num, fun {a} ha b c {T} hT ↦ ?_⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 ((10 ^ 24 : ℝ) * a))
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ∀ x : ℝ,
      |peelCurveFine n ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
          (parabola a b c) x - parabolaACSF a b c T x| ≤
        400 * ((T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
          (n : ℝ) ^ (1 / 3 : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    have hnR : max 1 ((10 ^ 24 : ℝ) * a) ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hnR
      exact_mod_cast this
    exact abs_peelCurveFine_sub_parabolaACSF_le ha b c hT.le hn1
      ((le_max_right _ _).trans hnR) x
  refine ⟨hev, Asymptotics.IsBigO.of_bound 400 ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop (max N 1)] with n hn hge
  have hnR : max 1 ((10 ^ 24 : ℝ) * a) ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast (le_max_left N 1).trans hge)
  have hna24 : (10 ^ 24 : ℝ) * a ≤ (n : ℝ) := (le_max_right _ _).trans hnR
  have hRa : (1 : ℝ) ≤ (n : ℝ) / a := (one_le_div ha).mpr (by nlinarith [ha.le])
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / a) := Real.log_nonneg hRa
  have hfac_nn : 0 ≤ (T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
      (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hsup_nn : 0 ≤ ⨆ x : ℝ,
      |peelCurveFine n ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
          (parabola a b c) x - parabolaACSF a b c T x| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nn, abs_of_nonneg hfac_nn]
  exact ciSup_le fun x ↦ hn x

/-- For fixed `a > 0`, `b, c : ℝ`, and `T ≥ 0`, the uniform distance between
`peelCurveFine n ⌊c_g T n^{4/3}⌋ (parabola a b c)` and `parabolaACSF a b c T` converges to `0`
as `n → ∞`. -/
theorem tendsto_peelCurveFine_parabolaACSF {a : ℝ} (ha : 0 < a) (b c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Filter.Tendsto
      (fun n : ℕ ↦ ⨆ x : ℝ,
        |peelCurveFine n ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
            (parabola a b c) x - parabolaACSF a b c T x|)
      Filter.atTop (nhds 0) := by
  have hlog_n : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
    exact h0.comp tendsto_natCast_atTop_atTop
  have hconst_n : Filter.Tendsto (fun n : ℕ ↦ Real.log a / (n : ℝ) ^ (1 / 3 : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  have hdiv_log : Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((n : ℝ) / a) / (n : ℝ) ^ (1 / 3 : ℝ))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) -
          Real.log a / (n : ℝ) ^ (1 / 3 : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [sub_zero] using hlog_n.sub hconst_n
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.log_div hn0.ne' ha.ne', sub_div]
  set K : ℝ := 400 * (T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ))
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ K * (Real.log ((n : ℝ) / a) / (n : ℝ) ^ (1 / 3 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hdiv_log.const_mul K
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 ((10 ^ 24 : ℝ) * a))
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hnR : max 1 ((10 ^ 24 : ℝ) * a) ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hnR
    exact_mod_cast this
  have hsup_nn : 0 ≤ ⨆ x : ℝ,
      |peelCurveFine n ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
          (parabola a b c) x - parabolaACSF a b c T x| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn]
  refine (ciSup_le fun x ↦
    abs_peelCurveFine_sub_parabolaACSF_le ha b c hT hn1 ((le_max_right _ _).trans hnR) x).trans
    (le_of_eq ?_)
  dsimp [K]; ring

/-! ### 4. Unimodular Extension to Parabolas with Rational-Slope Axis -/

/-- Lattice bijection `M(x, y) = (p x - q y, u x + v y)` induced by a Bézout identity
`p v + q u = 1`, which maps `(q, p) ↦ (0, 1)` and preserves `ℤ × ℤ`. -/
def unimodularAxisEquiv (p q u v : ℤ) (hdet : p * v + q * u = 1) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (p * z.1 - q * z.2, u * z.1 + v * z.2)
  invFun w := (v * w.1 + q * w.2, -u * w.1 + p * w.2)
  left_inv z := by
    ext <;> dsimp
    · calc _ = (p * v + q * u) * z.1 := by ring
        _ = z.1 := by rw [hdet, one_mul]
    · calc _ = (p * v + q * u) * z.2 := by ring
        _ = z.2 := by rw [hdet, one_mul]
  right_inv w := by
    ext <;> dsimp
    · calc _ = (p * v + q * u) * w.1 := by ring
        _ = w.1 := by rw [hdet, one_mul]
    · calc _ = (p * v + q * u) * w.2 := by ring
        _ = w.2 := by rw [hdet, one_mul]

@[simp] theorem unimodularAxisEquiv_apply (p q u v : ℤ) (hdet : p * v + q * u = 1) (z : ℤ × ℤ) :
    unimodularAxisEquiv p q u v hdet z = (p * z.1 - q * z.2, u * z.1 + v * z.2) := by rfl

@[simp] theorem unimodularAxisEquiv_symm_apply (p q u v : ℤ) (hdet : p * v + q * u = 1)
    (w : ℤ × ℤ) :
    (unimodularAxisEquiv p q u v hdet).symm w = (v * w.1 + q * w.2, -u * w.1 + p * w.2) := by rfl

/-- The unimodular bijection `unimodularAxisEquiv` sends the axis direction `(q, p)` to `(0, 1)`. -/
theorem unimodularAxisEquiv_axis (p q u v : ℤ) (hdet : p * v + q * u = 1) :
    unimodularAxisEquiv p q u v hdet (q, p) = (0, 1) := by
  ext <;> simp only [unimodularAxisEquiv_apply]
  · ring
  · calc u * q + v * p = p * v + q * u := by ring
      _ = 1 := hdet

/-- Real linear/affine equivalence on `ℝ × ℝ` extending `unimodularAxisEquiv`. -/
def unimodularAxisRealEquiv (p q u v : ℤ) (hdet : p * v + q * u = 1) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  ({ toFun := fun z ↦ ((p : ℝ) * z.1 - (q : ℝ) * z.2, (u : ℝ) * z.1 + (v : ℝ) * z.2)
     invFun := fun w ↦ ((v : ℝ) * w.1 + (q : ℝ) * w.2, -(u : ℝ) * w.1 + (p : ℝ) * w.2)
     map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
     map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring
     left_inv := fun z ↦ by
       have hdetR : (p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ) = 1 := by exact_mod_cast hdet
       ext <;> dsimp
       · calc _ = ((p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ)) * z.1 := by ring
           _ = z.1 := by rw [hdetR, one_mul]
       · calc _ = ((p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ)) * z.2 := by ring
           _ = z.2 := by rw [hdetR, one_mul]
     right_inv := fun w ↦ by
       have hdetR : (p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ) = 1 := by exact_mod_cast hdet
       ext <;> dsimp
       · calc _ = ((p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ)) * w.1 := by ring
           _ = w.1 := by rw [hdetR, one_mul]
       · calc _ = ((p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ)) * w.2 := by ring
           _ = w.2 := by rw [hdetR, one_mul] } : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)).toAffineEquiv

@[simp] theorem unimodularAxisRealEquiv_apply (p q u v : ℤ) (hdet : p * v + q * u = 1)
    (z : ℝ × ℝ) :
    unimodularAxisRealEquiv p q u v hdet z =
      ((p : ℝ) * z.1 - (q : ℝ) * z.2, (u : ℝ) * z.1 + (v : ℝ) * z.2) := by rfl

@[simp] theorem unimodularAxisRealEquiv_symm_apply (p q u v : ℤ) (hdet : p * v + q * u = 1)
    (w : ℝ × ℝ) :
    (unimodularAxisRealEquiv p q u v hdet).symm w =
      ((v : ℝ) * w.1 + (q : ℝ) * w.2, -(u : ℝ) * w.1 + (p : ℝ) * w.2) := by rfl

/-- Compatibility of `unimodularAxisEquiv` and `unimodularAxisRealEquiv` with the lattice
embedding `intCastPoint : ℤ × ℤ → ℝ × ℝ`. -/
theorem unimodularAxisEquiv_cast (p q u v : ℤ) (hdet : p * v + q * u = 1) (z : ℤ × ℤ) :
    intCastPoint (unimodularAxisEquiv p q u v hdet z) =
      unimodularAxisRealEquiv p q u v hdet (intCastPoint z) := by
  ext <;> simp

private noncomputable def unimodularAxisEuclideanLinearEquiv (p q u v : ℤ)
    (hdet : p * v + q * u = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![(p : ℝ) * z 0 - (q : ℝ) * z 1, (u : ℝ) * z 0 + (v : ℝ) * z 1]
  invFun w := WithLp.toLp 2 ![(v : ℝ) * w 0 + (q : ℝ) * w 1, -(u : ℝ) * w 0 + (p : ℝ) * w 1]
  map_add' _ _ := by
    ext i; fin_cases i
    · simp only [PiLp.add_apply, Fin.zero_eta, Matrix.cons_val_zero]; ring
    · simp only [PiLp.add_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  map_smul' _ _ := by
    ext i; fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.zero_eta,
        Matrix.cons_val_zero]; ring
    · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  left_inv z := by
    have hdetR : (p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ) = 1 := by exact_mod_cast hdet
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc _ = ((p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ)) * z 0 := by ring
        _ = z 0 := by rw [hdetR, one_mul]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      calc _ = ((p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ)) * z 1 := by ring
        _ = z 1 := by rw [hdetR, one_mul]
  right_inv w := by
    have hdetR : (p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ) = 1 := by exact_mod_cast hdet
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc _ = ((p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ)) * w 0 := by ring
        _ = w 0 := by rw [hdetR, one_mul]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      calc _ = ((p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ)) * w 1 := by ring
        _ = w 1 := by rw [hdetR, one_mul]

/-- Euclidean-space version of `unimodularAxisRealEquiv` with determinant `1`. -/
noncomputable def unimodularAxisEuclideanEquiv (p q u v : ℤ) (hdet : p * v + q * u = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (unimodularAxisEuclideanLinearEquiv p q u v hdet).toAffineEquiv

@[simp] theorem unimodularAxisEuclideanEquiv_apply (p q u v : ℤ) (hdet : p * v + q * u = 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    unimodularAxisEuclideanEquiv p q u v hdet z =
      WithLp.toLp 2 ![(p : ℝ) * z 0 - (q : ℝ) * z 1, (u : ℝ) * z 0 + (v : ℝ) * z 1] := by rfl

@[simp] theorem unimodularAxisEuclideanEquiv_symm_apply (p q u v : ℤ) (hdet : p * v + q * u = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (unimodularAxisEuclideanEquiv p q u v hdet).symm w =
      WithLp.toLp 2 ![(v : ℝ) * w 0 + (q : ℝ) * w 1, -(u : ℝ) * w 0 + (p : ℝ) * w 1] := by rfl

/-- The linear part of `unimodularAxisEuclideanEquiv` has determinant `1`. -/
theorem unimodularAxisEuclideanEquiv_det (p q u v : ℤ) (hdet : p * v + q * u = 1) :
    LinearMap.det ((unimodularAxisEuclideanEquiv p q u v hdet).linear :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (unimodularAxisEuclideanEquiv p q u v hdet).linear
  rw [← LinearMap.det_toMatrix b L]
  have hM : LinearMap.toMatrix b b L = Matrix.of ![![(p : ℝ), -(q : ℝ)], ![(u : ℝ), (v : ℝ)]] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hL : ∀ z : EuclideanSpace ℝ (Fin 2), L z =
        unimodularAxisEuclideanEquiv p q u v hdet z := fun _ ↦ rfl
    rw [hL, unimodularAxisEuclideanEquiv_apply]
    fin_cases i <;> fin_cases j <;> simp [b]
  rw [hM, Matrix.det_fin_two_of]
  have hdetR : (p : ℝ) * (v : ℝ) + (q : ℝ) * (u : ℝ) = 1 := by exact_mod_cast hdet
  linarith

/-- Integer index set of `1 / n`-grid points `(z.1 / n, z.2 / n)` contained in `S ⊆ ℝ × ℝ`. -/
noncomputable def fineLatticeIn (n : ℕ) (S : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  { z : ℤ × ℤ | ((z.1 : ℝ) / (n : ℝ), (z.2 : ℝ) / (n : ℝ)) ∈ S }

/-- Real convex hull of the `m`-th peeled `1 / n`-grid layer of `S ⊆ ℝ × ℝ`. -/
noncomputable def finePeelHull (n m : ℕ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ
    ((fun z : ℤ × ℤ ↦ ((z.1 : ℝ) / (n : ℝ), (z.2 : ℝ) / (n : ℝ))) '' peelIter m (fineLatticeIn n S))

/-- **Rational-axis parabola grid peeling and affine curve-shortening flow**:
Given coprime integers `p, q : ℤ` (`Nat.Coprime p.natAbs q.natAbs`, defining axis slope `p / q`),
there exist Bézout coefficients `u, v : ℤ` with `p v + q u = 1` such that the unimodular lattice
equivalence `M(x, y) = (p x - q y, u x + v y)` sends `(q, p)` to `(0, 1)` and satisfies:
1. The tilted parabolic family `Γ(t, X) = M⁻¹(X, parabolaACSF a b c t X)` solves
   `Affine.IsAffineCurveShorteningFlow` on `ℝ × ℝ`.
2. For every `n ≥ 1`, `finePeelHull n m` of the tilted parabolic epigraph equals `M⁻¹` of the
   `1 / n`-peeled hull of `parabola a b c`, and along the verticalized parameter `X` the `m`-th
   peeled boundary and `Γ(T, X)` satisfy an explicit
   `O((T a^{2/3} + a^{-2/3}) log(n / a) / n^{1/3})` distance bound. -/
theorem rationalAxisParabola_acsf_and_peeling {p q : ℤ}
    (hcop : Nat.Coprime p.natAbs q.natAbs) {a : ℝ} (ha : 0 < a) (b c : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ u v : ℤ, ∃ hdet : p * v + q * u = 1,
      let e := unimodularAxisEquiv p q u v hdet
      let eℝ := unimodularAxisRealEquiv p q u v hdet
      let Eℝ := unimodularAxisEuclideanEquiv p q u v hdet
      let S : Set (ℝ × ℝ) := { z : ℝ × ℝ | parabola a b c (eℝ z).1 ≤ (eℝ z).2 }
      let Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t X ↦
        Eℝ.symm (WithLp.toLp 2 ![X, parabolaACSF a b c t X])
      e (q, p) = (0, 1) ∧
        Affine.IsAffineCurveShorteningFlow Γ univ univ ∧
        (∀ n m : ℕ, 1 ≤ n →
          finePeelHull n m S =
            eℝ.symm '' convexHull ℝ
              ((fun z : ℤ × ℤ ↦ ((z.1 : ℝ) / (n : ℝ), (z.2 : ℝ) / (n : ℝ))) ''
                peelIter m (fineGridEpigraph n (parabola a b c)))) ∧
        (∀ n : ℕ, 1 ≤ n → (10 ^ 24 : ℝ) * a ≤ (n : ℝ) → ∀ X : ℝ,
          let m := ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
          let yDisc := peelCurveFine n m (parabola a b c) X
          ‖Eℝ.symm (WithLp.toLp 2 ![X, yDisc]) - Γ T X‖ ≤
            400 * Real.sqrt ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) *
              ((T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
                (n : ℝ) ^ (1 / 3 : ℝ))) := by
  have hgcd : Int.gcd p q = 1 := hcop
  let v : ℤ := Int.gcdA p q
  let u : ℤ := Int.gcdB p q
  have hdet : p * v + q * u = 1 := by
    have hbez := Int.gcd_eq_gcd_ab p q
    rw [hgcd] at hbez
    simpa [v, u] using hbez.symm
  refine ⟨u, v, hdet, ?_⟩
  dsimp only
  set e := unimodularAxisEquiv p q u v hdet
  set eℝ := unimodularAxisRealEquiv p q u v hdet
  set Eℝ := unimodularAxisEuclideanEquiv p q u v hdet
  set S : Set (ℝ × ℝ) := { z : ℝ × ℝ | parabola a b c (eℝ z).1 ≤ (eℝ z).2 }
  set Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t X ↦
    Eℝ.symm (WithLp.toLp 2 ![X, parabolaACSF a b c t X])
  refine ⟨unimodularAxisEquiv_axis p q u v hdet, ?_, ?_, ?_⟩
  · have hflow := isAffineCurveShorteningFlow_parabolaACSF ha.le b c
    have hcomp : (fun t X ↦ Eℝ (Γ t X)) =
        fun t X ↦ WithLp.toLp 2 ![X, parabolaACSF a b c t X] := by
      ext t X i; simp [Γ]
    rw [← (Affine.isAffineCurveShorteningFlow_affineEquiv_comp_iff (A := Eℝ)
      (unimodularAxisEuclideanEquiv_det p q u v hdet)), hcomp]
    exact hflow
  · intro n m _
    have hscale : ∀ z : ℤ × ℤ, eℝ ((z.1 : ℝ) / (n : ℝ), (z.2 : ℝ) / (n : ℝ)) =
        (((e z).1 : ℝ) / (n : ℝ), ((e z).2 : ℝ) / (n : ℝ)) := fun z ↦ by
      ext <;> simp [e, eℝ, sub_div, add_div, mul_div_assoc]
    have hlatt : fineLatticeIn n S = e.symm '' fineGridEpigraph n (parabola a b c) := by
      ext z
      simp only [fineLatticeIn, mem_ofPred_eq, S, mem_image, mem_fineGridEpigraph]
      constructor
      · intro hz
        refine ⟨e z, ?_, Equiv.symm_apply_apply e z⟩
        simpa [hscale z] using hz
      · rintro ⟨w, hw, rfl⟩
        simpa [hscale (e.symm w), Equiv.apply_symm_apply] using hw
    have hesymm : ∀ w : ℤ × ℤ, intCastPoint (e.symm w) = eℝ.symm (intCastPoint w) := by
      intro w; ext <;> simp [e, eℝ]
    have hpeel : peelIter m (fineLatticeIn n S) =
        e.symm '' peelIter m (fineGridEpigraph n (parabola a b c)) := by
      rw [hlatt, peelIter_image_equiv hesymm]
    have himg : (fun z : ℤ × ℤ ↦ ((z.1 : ℝ) / (n : ℝ), (z.2 : ℝ) / (n : ℝ))) ''
        peelIter m (fineLatticeIn n S) =
        eℝ.symm '' ((fun w : ℤ × ℤ ↦ ((w.1 : ℝ) / (n : ℝ), (w.2 : ℝ) / (n : ℝ))) ''
          peelIter m (fineGridEpigraph n (parabola a b c))) := by
      rw [hpeel, ← image_comp, ← image_comp]
      refine image_congr fun w _ ↦ ?_
      ext <;> [ (simp [e, eℝ]; ring); (simp [e, eℝ]; ring) ]
    have hcoe : (eℝ.symm.toAffineMap : (ℝ × ℝ) → (ℝ × ℝ)) = eℝ.symm := rfl
    rw [finePeelHull, himg, ← hcoe, ← eℝ.symm.toAffineMap.image_convexHull]
  · intro n hn1 hna X
    set m : ℕ := ⌊gridPeelingConst * T * (n : ℝ) ^ (4 / 3 : ℝ)⌋₊
    set yDisc : ℝ := peelCurveFine n m (parabola a b c) X
    have hdiff_vec : Eℝ.symm (WithLp.toLp 2 ![X, yDisc]) - Γ T X =
        (yDisc - parabolaACSF a b c T X) •
          (WithLp.toLp 2 ![(q : ℝ), (p : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
      unfold Γ
      ext i; fin_cases i <;> simp [Eℝ] <;> ring
    have hnorm_axis : ‖(WithLp.toLp 2 ![(q : ℝ), (p : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ =
        Real.sqrt ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hdiff_vec, norm_smul, Real.norm_eq_abs, hnorm_axis]
    have hmain := abs_peelCurveFine_sub_parabolaACSF_le ha b c hT hn1 hna X
    have hsqrt_nn : 0 ≤ Real.sqrt ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) := Real.sqrt_nonneg _
    calc |yDisc - parabolaACSF a b c T X| * Real.sqrt ((q : ℝ) ^ 2 + (p : ℝ) ^ 2)
        ≤ (400 * ((T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
            (n : ℝ) ^ (1 / 3 : ℝ))) * Real.sqrt ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hmain hsqrt_nn
      _ = 400 * Real.sqrt ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) *
            ((T * a ^ (2 / 3 : ℝ) + a ^ (-2 / 3 : ℝ)) * Real.log ((n : ℝ) / a) /
              (n : ℝ) ^ (1 / 3 : ℝ)) := by ring

end Papers.arxiv_2402_15787
