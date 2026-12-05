module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16401.Defs
public import PaperLib.Analysis.SpecialFunctions.ModifiedStruve
public import PaperLib.Analysis.SpecialFunctions.SineIntegral

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supporting Analytical Lemmas for the Continuous Kaiser–Bessel Window

Formalizes the analytic Bessel, modified Struve, sine-integral, monotonicity, and
`sinc`-difference bounds needed for the Section 5 error analysis of the continuous Kaiser–Bessel
regularized Shannon sampling formula in Kircheis, Potts, and Tasche (*Some remarks on
regularized Shannon sampling formulas*, `arXiv:2407.16401`).

## Main declarations

* `Papers.arxiv_2407_16401.besselI_zero_eq_intervalIntegral`: quarter-period hyperbolic-cosine
  integral representation of `Real.besselI 0`.
* `Papers.arxiv_2407_16401.besselI_zero_sub_modStruveL_zero_eq`,
  `Papers.arxiv_2407_16401.besselI_zero_sub_modStruveL_zero_nonneg`,
  `Papers.arxiv_2407_16401.antitoneOn_besselI_zero_sub_modStruveL_zero`,
  `Papers.arxiv_2407_16401.besselI_zero_sub_modStruveL_zero_pi_le`: integral representation,
  nonnegativity, monotonicity on `[0, ∞)`, and explicit bound at `π` for `I_0 - L_0`.
* `Papers.arxiv_2407_16401.sineIntegral_bounds_of_pi_le`,
  `Papers.arxiv_2407_16401.sineIntegral_pi_le`,
  `Papers.arxiv_2407_16401.pi_div_four_le_sineIntegral_two_pi`: alternating half-period envelope
  `Si(2π) ≤ Si(β) ≤ Si(π)` for `β ≥ π` and numerical bounds on `Si(π)` and `Si(2π)`.
* `Papers.arxiv_2407_16401.abs_besselI_sub_modStruveL_le`: the uniform bound
  `|I_0(β) - L_0(β) - 1 + (2 / π) Si(β)| ≤ 1 / 2` for `β ≥ π`.
* `Papers.arxiv_2407_16401.besselI_one_le_besselI_zero`,
  `Papers.arxiv_2407_16401.strictAntiOn_cKB_ratio`,
  `Papers.arxiv_2407_16401.exp_div_mul_besselI_zero_sub_one_lt`: comparison `I_1 ≤ I_0`,
  strict decrease of `x ↦ exp x / (x * (I_0(x) - 1))` on `[1, ∞)`, and the upper bound `< 7 / 4`
  for `β ≥ π`.
* `Papers.arxiv_2407_16401.abs_sinc_sqrt_sq_sub_one_sub_sinc_le`: Potts–Tasche `sinc`-difference
  bound `|sinc(β √(ν^2 - 1)) - sinc(β ν)| ≤ 2 / ν^2` for `β > 0` and `1 ≤ ν`.

## Source correspondence

* `arxiv.tex`:
  - Section 5 (`Lemma:abs_I0(beta)-L0(beta)`, `eq:abs_I0(beta)-L0(beta)`,
    `Lemma:monotonicity`, `eq:func_g`, and the `sinc`-difference step at lines 1041–1047).

## Formalization Notes

None in this supporting lemmas module.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2407_16401

/-! ### Integral representation and monotonicity of `I_0 - L_0` -/

/-- Quarter-period integral representation of `Real.besselI 0`:
`I_0(x) = (2 / π) * ∫ θ in 0..(π / 2), cosh (x * cos θ)`. -/
theorem besselI_zero_eq_intervalIntegral (x : ℝ) :
    Real.besselI 0 x =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (x * Real.cos θ) := by
  have hcirc := Real.integral_exp_mul_cos_mul_cos x 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hcirc
  have hcont : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ) := by fun_prop
  have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), Real.exp (x * Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun θ ↦ Real.exp (x * Real.cos θ))).symm
    rw [neg_zero] at h
    exact h.trans (intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cos_neg])
  have h0pi : ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hneg, two_mul]
  have hpi2 : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (x * Real.cos θ) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(x * Real.cos u)) := by
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
      (fun θ ↦ Real.exp (x * Real.cos θ)) Real.pi
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    exact hsub.symm.trans (intervalIntegral.integral_congr fun u _ ↦ by
      rw [Real.cos_pi_sub, mul_neg])
  have hhalf : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (x * Real.cos θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hpi2,
      ← intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(x * Real.cos u))).intervalIntegrable
          _ _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cosh_eq]; ring
  rw [h0pi, hhalf] at hcirc
  field_simp [Real.pi_ne_zero] at hcirc ⊢
  linarith

/-- Integral representation of the Bessel–Struve difference:
`I_0(x) - L_0(x) = (2 / π) * ∫ θ in 0..(π / 2), exp (-x * cos θ)`. -/
theorem besselI_zero_sub_modStruveL_zero_eq (x : ℝ) :
    Real.besselI 0 x - Real.modStruveL 0 x =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x * Real.cos θ) := by
  rw [besselI_zero_eq_intervalIntegral x, Real.modStruveL_zero_eq_intervalIntegral x, ← mul_sub]
  congr 1
  rw [← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cosh (x * Real.cos θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sinh (x * Real.cos θ)).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cosh_sub_sinh, neg_mul]

/-- Global nonnegativity `0 ≤ I_0(x) - L_0(x)` for all `x : ℝ`. -/
theorem besselI_zero_sub_modStruveL_zero_nonneg (x : ℝ) :
    0 ≤ Real.besselI 0 x - Real.modStruveL 0 x := by
  rw [besselI_zero_sub_modStruveL_zero_eq x]
  exact mul_nonneg (by positivity [Real.pi_pos])
    (intervalIntegral.integral_nonneg (by positivity [Real.pi_pos]) fun θ _ ↦ (Real.exp_pos _).le)

/-- Monotonicity: `x ↦ I_0(x) - L_0(x)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_besselI_zero_sub_modStruveL_zero :
    AntitoneOn (fun x ↦ Real.besselI 0 x - Real.modStruveL 0 x) (Set.Ici 0) := by
  intro x _ y _ hxy
  dsimp only
  rw [besselI_zero_sub_modStruveL_zero_eq y, besselI_zero_sub_modStruveL_zero_eq x]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (by positivity [Real.pi_pos])
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (-y * Real.cos θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (-x * Real.cos θ)).intervalIntegrable _ _)
      fun θ hθ ↦ ?_) (by positivity [Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma mul_sin_le_sin_on_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.pi / 4) :
    (2 * Real.sqrt 2 / Real.pi) * u ≤ Real.sin u := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  rcases hu.eq_or_lt with rfl | hu_lt
  · rw [Real.sin_pi_div_four]
    exact (show 2 * Real.sqrt 2 / Real.pi * (Real.pi / 4) = Real.sqrt 2 / 2 by
      field_simp [Real.pi_ne_zero]; ring).le
  let b : ℝ := 4 * u / Real.pi
  have hb0 : 0 < b := by positivity [Real.pi_pos]
  have hb1 : b < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
  have hconc := strictConcaveOn_sin_Icc.2 ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by positivity [Real.pi_pos] : (0 : ℝ) ≠ Real.pi / 4) (sub_pos.mpr hb1) hb0
    (sub_add_cancel 1 b)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_four] at hconc
  rw [show b * (Real.pi / 4) = u by dsimp [b]; field_simp [Real.pi_ne_zero],
    show b * (Real.sqrt 2 / 2) = (2 * Real.sqrt 2 / Real.pi) * u by
      dsimp [b]; field_simp [Real.pi_ne_zero]; ring] at hconc
  exact hconc.le

/-- Numerical upper bound `I_0(π) - L_0(π) ≤ 27 / 100`. -/
theorem besselI_zero_sub_modStruveL_zero_pi_le :
    Real.besselI 0 Real.pi - Real.modStruveL 0 Real.pi ≤ 27 / 100 := by
  rw [besselI_zero_sub_modStruveL_zero_eq Real.pi]
  have hcont_sin : Continuous fun u : ℝ ↦ Real.exp (-Real.pi * Real.sin u) := by fun_prop
  have hsubst : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-Real.pi * Real.cos θ) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-Real.pi * Real.sin u) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
      (fun θ ↦ Real.exp (-Real.pi * Real.cos θ)) (Real.pi / 2)
    rw [sub_self, sub_zero] at h
    exact h.symm.trans (intervalIntegral.integral_congr fun u _ ↦ by rw [Real.cos_pi_div_two_sub])
  have hsplit : ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-Real.pi * Real.sin u) =
      (∫ u in (0 : ℝ)..(Real.pi / 4), Real.exp (-Real.pi * Real.sin u)) +
        ∫ u in (Real.pi / 4)..(Real.pi / 2), Real.exp (-Real.pi * Real.sin u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_sin.intervalIntegrable _ _) (hcont_sin.intervalIntegrable _ _)).symm
  let c : ℝ := -2 * Real.sqrt 2
  have hc_ne : c ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpart1_le : ∫ u in (0 : ℝ)..(Real.pi / 4), Real.exp (-Real.pi * Real.sin u) ≤
      (1 - Real.exp (-(Real.pi * Real.sqrt 2 / 2))) / (2 * Real.sqrt 2) := by
    have hmono : ∫ u in (0 : ℝ)..(Real.pi / 4), Real.exp (-Real.pi * Real.sin u) ≤
        ∫ u in (0 : ℝ)..(Real.pi / 4), Real.exp (c * u) := by
      refine intervalIntegral.integral_mono_on (by positivity [Real.pi_pos])
        (hcont_sin.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (c * u)).intervalIntegrable _ _)
        fun u hu ↦ Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonpos_left (mul_sin_le_sin_on_Icc hu.1 hu.2)
        (neg_nonpos.mpr Real.pi_pos.le)
      have hrhs : -Real.pi * (2 * Real.sqrt 2 / Real.pi * u) = c * u := by
        dsimp [c]; field_simp [Real.pi_ne_zero]
      linarith
    have hftc : ∫ u in (0 : ℝ)..(Real.pi / 4), Real.exp (c * u) =
        (Real.exp (c * (Real.pi / 4)) - 1) / c := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.pi / 4)
        (f := fun u : ℝ ↦ Real.exp (c * u) / c)
        (fun u _ ↦ (((hasDerivAt_id' u).const_mul c).exp.div_const c).congr_deriv
          (by field_simp [hc_ne]))
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (c * u)).intervalIntegrable _ _)
      simpa [mul_zero, Real.exp_zero, sub_div] using h
    have heq : (Real.exp (c * (Real.pi / 4)) - 1) / c =
        (1 - Real.exp (-(Real.pi * Real.sqrt 2 / 2))) / (2 * Real.sqrt 2) := by
      rw [show c * (Real.pi / 4) = -(Real.pi * Real.sqrt 2 / 2) by dsimp [c]; ring]
      dsimp [c]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; ring
    linarith
  have hpart2_le : ∫ u in (Real.pi / 4)..(Real.pi / 2), Real.exp (-Real.pi * Real.sin u) ≤
      (Real.pi / 4) * Real.exp (-(Real.pi * Real.sqrt 2 / 2)) := by
    have hmono : ∫ u in (Real.pi / 4)..(Real.pi / 2), Real.exp (-Real.pi * Real.sin u) ≤
        ∫ _u in (Real.pi / 4)..(Real.pi / 2), Real.exp (-(Real.pi * Real.sqrt 2 / 2)) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont_sin.intervalIntegrable _ _) intervalIntegrable_const fun u hu ↦
        Real.exp_le_exp.mpr ?_
      have hsin : Real.sqrt 2 / 2 ≤ Real.sin u := by
        rw [← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu.2 hu.1
      nlinarith [Real.pi_pos]
    simpa [intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] using hmono
  let t : ℝ := Real.exp (-(Real.pi * Real.sqrt 2 / 2))
  have hcomb : (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-Real.pi * Real.cos θ) ≤
      (1 - t) / (Real.pi * Real.sqrt 2) + t / 2 := by
    rw [hsubst, hsplit]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hpart1_le hpart2_le)
      (by positivity [Real.pi_pos] : 0 ≤ 2 / Real.pi)
    have hrhs : (2 / Real.pi) * ((1 - t) / (2 * Real.sqrt 2) + (Real.pi / 4) * t) =
        (1 - t) / (Real.pi * Real.sqrt 2) + t / 2 := by
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr zero_lt_two).ne']; ring
    linarith
  have hsqrt_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hinv_hi : 1 / (Real.pi * Real.sqrt 2) < (25 / 111 : ℝ) :=
    (one_div_lt (by positivity) (by positivity)).mpr (by nlinarith)
  have hexp_lo : (8 : ℝ) < Real.exp (11 / 5) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 5) 5
    have hval : (∑ i ∈ Finset.range 5, (11 / 5 : ℝ) ^ i / (i.factorial : ℝ)) =
        125561 / 15000 := by norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have ht_hi : t < (1 / 8 : ℝ) := by
    have hle : t ≤ (Real.exp (11 / 5))⁻¹ := by
      dsimp [t]; rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hlt : (Real.exp (11 / 5))⁻¹ < 1 / 8 := by
      rw [inv_eq_one_div]; exact div_lt_div_of_pos_left zero_lt_one (by norm_num) hexp_lo
    linarith
  have hcoeff_pos : 0 ≤ 1 / 2 - 1 / (Real.pi * Real.sqrt 2) := by nlinarith
  have hlin : (1 - t) / (Real.pi * Real.sqrt 2) + t / 2 =
      1 / (Real.pi * Real.sqrt 2) + t * (1 / 2 - 1 / (Real.pi * Real.sqrt 2)) := by ring
  have hmul := mul_le_mul_of_nonneg_right ht_hi.le hcoeff_pos
  linarith

/-! ### Alternating half-period envelope and numerical bounds on `Real.sineIntegral` -/

private lemma alternating_sum_add_rem_bounds {a : ℕ → ℝ}
    (hanti : ∀ i, a (i + 1) ≤ a i) (n : ℕ) {rem : ℝ} (hrem0 : 0 ≤ rem) (hrem_le : rem ≤ a n) :
    let S := fun m : ℕ ↦ ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * a i
    0 ≤ S n + (-1 : ℝ) ^ n * rem ∧ S n + (-1 : ℝ) ^ n * rem ≤ a 0 := by
  intro S
  have hpair : ∀ m : ℕ, 0 ≤ S (2 * m) ∧ S (2 * m + 1) ≤ a 0 := by
    intro m
    induction m with
    | zero => simp [S]
    | @succ m ih =>
      have hp_ev : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hp_odd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, hp_ev, one_mul]
      have hp_ev2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [pow_succ, hp_odd, neg_mul, one_mul, neg_neg]
      have hev : S (2 * (m + 1)) = S (2 * m) + (a (2 * m) - a (2 * m + 1)) := by
        dsimp [S]
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, hp_ev, hp_odd]
        ring
      have hodd : S (2 * (m + 1) + 1) =
          S (2 * m + 1) - (a (2 * m + 1) - a (2 * m + 2)) := by
        dsimp [S]
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, hp_odd, hp_ev2]
        ring
      exact ⟨by linarith [ih.1, hanti (2 * m)], by linarith [ih.2, hanti (2 * m + 1)]⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hsign : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hstep : S (2 * m + 1) = S (2 * m) + a (2 * m) := by
      dsimp [S]; rw [Finset.sum_range_succ, hsign, one_mul]
    rw [hsign, one_mul]
    exact ⟨by linarith [(hpair m).1, hrem0], by linarith [(hpair m).2, hstep, hrem_le]⟩
  · have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hstep : S (2 * m + 2) = S (2 * m + 1) - a (2 * m + 1) := by
      dsimp [S]; rw [Finset.sum_range_succ, hsign]; ring
    have h0 := (hpair (m + 1)).1
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, hstep] at h0
    rw [hsign, neg_one_mul]
    exact ⟨by linarith, by linarith [(hpair m).2, hrem0]⟩

private lemma sineIntegral_sub_eq_sin_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.sineIntegral b - Real.sineIntegral a = ∫ v in a..b, Real.sin v / v := by
  rw [Real.sineIntegral_def, Real.sineIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable 0 a) (Real.continuous_sinc.intervalIntegrable a b),
    add_sub_cancel_left]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le hab] at hv
  exact Real.sinc_of_ne_zero (ha.trans_le hv.1).ne'

/-- Alternating half-period envelope for `Real.sineIntegral`:
`Si(2π) ≤ Si(β) ≤ Si(π)` for all `π ≤ β`. -/
theorem sineIntegral_bounds_of_pi_le {β : ℝ} (hβ : Real.pi ≤ β) :
    Real.sineIntegral (2 * Real.pi) ≤ Real.sineIntegral β ∧
      Real.sineIntegral β ≤ Real.sineIntegral Real.pi := by
  let halfInt : ℕ → ℝ := fun j ↦ ∫ u in (0 : ℝ)..Real.pi, Real.sin u / (u + (j : ℝ) * Real.pi)
  have hcont_j : ∀ j : ℕ, 1 ≤ j →
      ContinuousOn (fun u : ℝ ↦ Real.sin u / (u + (j : ℝ) * Real.pi)) (Set.Icc 0 Real.pi) :=
    fun j hj ↦ Real.continuous_sin.continuousOn.div (by fun_prop) fun u hu ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith [hu.1, Real.pi_pos, mul_le_mul_of_nonneg_right hj1 Real.pi_pos.le]
  have hhalf_step : ∀ j : ℕ, 1 ≤ j →
      Real.sineIntegral (((j + 1 : ℕ) : ℝ) * Real.pi) -
        Real.sineIntegral ((j : ℝ) * Real.pi) = (-1 : ℝ) ^ j * halfInt j := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    rw [sineIntegral_sub_eq_sin_div (mul_pos (by linarith) Real.pi_pos)
      (by push_cast; nlinarith [Real.pi_pos])]
    have hsub := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Real.pi)
      (fun v : ℝ ↦ Real.sin v / v) ((j : ℝ) * Real.pi)
    rw [zero_add, show Real.pi + (j : ℝ) * Real.pi = ((j + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [Real.sin_add_nat_mul_pi u j, mul_div_assoc]
  have hanti : ∀ i : ℕ, halfInt (i + 2) ≤ halfInt (i + 1) := fun i ↦
    intervalIntegral.integral_mono_on Real.pi_pos.le
      ((hcont_j (i + 2) (by omega)).intervalIntegrable_of_Icc Real.pi_pos.le)
      ((hcont_j (i + 1) (by omega)).intervalIntegrable_of_Icc Real.pi_pos.le) fun u hu ↦
      div_le_div_of_nonneg_left (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
        (by push_cast; linarith [hu.1, Real.pi_pos,
          mul_nonneg (i.cast_nonneg (α := ℝ)) Real.pi_pos.le])
        (by push_cast; linarith [Real.pi_pos])
  let k : ℕ := Nat.floor (β / Real.pi)
  have hk_ge : 1 ≤ k := by rw [Nat.one_le_floor_iff]; exact (one_le_div Real.pi_pos).mpr hβ
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hk_le : (k : ℝ) * Real.pi ≤ β := (le_div_iff₀ Real.pi_pos).mp
    (Nat.floor_le (div_nonneg (Real.pi_pos.le.trans hβ) Real.pi_pos.le))
  have hk_lt : β < ((k + 1 : ℕ) : ℝ) * Real.pi := by
    have hlt := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (β / Real.pi))
    push_cast at hlt ⊢; linarith
  let r : ℝ := β - (k : ℝ) * Real.pi
  have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
  have hrpi : r < Real.pi := by dsimp [r]; push_cast at hk_lt; linarith
  let rem : ℝ := ∫ u in (0 : ℝ)..r, Real.sin u / (u + (k : ℝ) * Real.pi)
  have hrem0 : 0 ≤ rem := intervalIntegral.integral_nonneg hr0 fun u hu ↦
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hrpi.le))
      (by nlinarith [hu.1, Real.pi_pos])
  have hrem_le : rem ≤ halfInt k := by
    have hI : IntervalIntegrable _ volume 0 Real.pi :=
      (hcont_j k hk_ge).intervalIntegrable_of_Icc Real.pi_pos.le
    have htail : 0 ≤ ∫ u in r..Real.pi, Real.sin u / (u + (k : ℝ) * Real.pi) :=
      intervalIntegral.integral_nonneg hrpi.le fun u hu ↦
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hr0.trans hu.1) hu.2)
          (by nlinarith [hr0, hu.1, Real.pi_pos])
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hI.mono_set (by rw [Set.uIcc_of_le hr0, Set.uIcc_of_le Real.pi_pos.le]
                       exact Set.Icc_subset_Icc_right hrpi.le))
      (hI.mono_set (by rw [Set.uIcc_of_le hrpi.le, Set.uIcc_of_le Real.pi_pos.le]
                       exact Set.Icc_subset_Icc_left hr0))
    dsimp [rem, halfInt]; linarith
  have htail_step : Real.sineIntegral β - Real.sineIntegral ((k : ℝ) * Real.pi) =
      (-1 : ℝ) ^ k * rem := by
    rw [sineIntegral_sub_eq_sin_div (mul_pos (by linarith) Real.pi_pos) hk_le]
    have hsub := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := r)
      (fun v : ℝ ↦ Real.sin v / v) ((k : ℝ) * Real.pi)
    rw [zero_add, show r + (k : ℝ) * Real.pi = β by dsimp [r]; ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [Real.sin_add_nat_mul_pi u k, mul_div_assoc]
  let n : ℕ := k - 1
  have hkn : k = n + 1 := by omega
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * halfInt (i + 1)
  have htele : ∀ m : ℕ, Real.sineIntegral (((m + 1 : ℕ) : ℝ) * Real.pi) -
      Real.sineIntegral Real.pi = -S m := by
    intro m; induction m with
    | zero => simp [S]
    | @succ m ih =>
      have hst := hhalf_step (m + 1) (by omega)
      have hpow : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
      have hS : S (m + 1) = S m + (-1 : ℝ) ^ m * halfInt (m + 1) := by
        dsimp [S]; rw [Finset.sum_range_succ]
      push_cast at ih hst ⊢; rw [hpow] at hst; linarith
  have halt := alternating_sum_add_rem_bounds (a := fun i ↦ halfInt (i + 1))
    hanti n hrem0 (by simpa [← hkn] using hrem_le)
  have hdiff_eq : Real.sineIntegral β - Real.sineIntegral Real.pi =
      -(S n + (-1 : ℝ) ^ n * rem) := by
    have hk_eq : (k : ℝ) * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi := by rw [hkn]
    have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ n) := by rw [hkn, pow_succ]; ring
    rw [hk_eq, hpow] at htail_step
    linarith [htail_step, htele n]
  have htwo_eq : Real.sineIntegral (2 * Real.pi) - Real.sineIntegral Real.pi = -halfInt 1 := by
    simpa [one_add_one_eq_two] using hhalf_step 1 le_rfl
  dsimp only at halt
  constructor <;> linarith [halt.1, halt.2, hdiff_eq, htwo_eq]

private lemma cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let g : ℝ → ℝ := fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ by
      have hdu : HasDerivAt g (Real.sin u - (u - u ^ 3 / 6)) u :=
        ((((hasDerivAt_const u 1).fun_sub ((hasDerivAt_pow 2 u).div_const 2)).fun_add
          ((hasDerivAt_pow 4 u).div_const 24)).fun_sub (Real.hasDerivAt_cos u)).congr_deriv
          (by push_cast; ring)
      rw [hdu.deriv, interior_Ici] at *; exact sub_nonneg.mpr (Real.sin_ge_sub_cube hu.le)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp [g] at h0; linarith [Real.cos_zero]

private lemma sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let h : ℝ → ℝ := fun u ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ by
      have hdu : HasDerivAt h (1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) u :=
        ((((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)).fun_add
          ((hasDerivAt_pow 5 u).div_const 120)).fun_sub (Real.hasDerivAt_sin u)).congr_deriv
          (by push_cast; ring)
      rw [hdu.deriv, interior_Ici] at *; exact sub_nonneg.mpr (cos_le_taylor4 hu.le)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp [h] at h0; linarith [Real.sin_zero]

/-- Taylor upper bound `Si(π) ≤ π - π ^ 3 / 18 + π ^ 5 / 600`. -/
theorem sineIntegral_pi_le :
    Real.sineIntegral Real.pi ≤ Real.pi - Real.pi ^ 3 / 18 + Real.pi ^ 5 / 600 := by
  rw [Real.sineIntegral_def]
  have hmono : ∫ t in (0 : ℝ)..Real.pi, Real.sinc t ≤
      ∫ t in (0 : ℝ)..Real.pi, (1 - t ^ 2 / 6 + t ^ 4 / 120) := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (Real.continuous_sinc.intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous fun t : ℝ ↦
        1 - t ^ 2 / 6 + t ^ 4 / 120).intervalIntegrable _ _) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [Real.sinc_zero]
    · rw [Real.sinc_of_ne_zero ht0.ne', div_le_iff₀ ht0]; linarith [sin_le_taylor5 ht.1]
  have heval : ∫ t in (0 : ℝ)..Real.pi, (1 - t ^ 2 / 6 + t ^ 4 / 120) =
      Real.pi - Real.pi ^ 3 / 18 + Real.pi ^ 5 / 600 := by
    have h1 := intervalIntegral.integral_const (a := (0 : ℝ)) (b := Real.pi) (1 : ℝ)
    have h2 : ∫ t in (0 : ℝ)..Real.pi, t ^ 2 / 6 = Real.pi ^ 3 / 18 := by
      rw [intervalIntegral.integral_div, integral_pow]; norm_num; ring
    have h3 : ∫ t in (0 : ℝ)..Real.pi, t ^ 4 / 120 = Real.pi ^ 5 / 600 := by
      rw [intervalIntegral.integral_div, integral_pow]; norm_num; ring
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 : ℝ) - t ^ 2 / 6).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 4 / 120).intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 / 6).intervalIntegrable 0 Real.pi)]
    simp only [sub_zero, smul_eq_mul, mul_one] at h1; linarith
  linarith

private lemma sineIntegral_pi_ge :
    Real.pi - Real.pi ^ 3 / 18 ≤ Real.sineIntegral Real.pi := by
  rw [Real.sineIntegral_def]
  have hmono : ∫ t in (0 : ℝ)..Real.pi, (1 - t ^ 2 / 6) ≤
      ∫ t in (0 : ℝ)..Real.pi, Real.sinc t := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 / 6).intervalIntegrable _ _)
      (Real.continuous_sinc.intervalIntegrable 0 Real.pi) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [Real.sinc_zero]
    · rw [Real.sinc_of_ne_zero ht0.ne', le_div_iff₀ ht0]; linarith [Real.sin_ge_sub_cube ht.1]
  have heval : ∫ t in (0 : ℝ)..Real.pi, (1 - t ^ 2 / 6) = Real.pi - Real.pi ^ 3 / 18 := by
    have h1 := intervalIntegral.integral_const (a := (0 : ℝ)) (b := Real.pi) (1 : ℝ)
    have h2 : ∫ t in (0 : ℝ)..Real.pi, t ^ 2 / 6 = Real.pi ^ 3 / 18 := by
      rw [intervalIntegral.integral_div, integral_pow]; norm_num; ring
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 / 6).intervalIntegrable 0 Real.pi)]
    simp only [sub_zero, smul_eq_mul, mul_one] at h1; linarith
  linarith

/-- Numerical lower bound `π / 4 ≤ Si(2π)`. -/
theorem pi_div_four_le_sineIntegral_two_pi : Real.pi / 4 ≤ Real.sineIntegral (2 * Real.pi) := by
  have hstep : Real.sineIntegral (2 * Real.pi) - Real.sineIntegral Real.pi =
      -∫ u in (0 : ℝ)..Real.pi, Real.sin u / (u + Real.pi) := by
    rw [sineIntegral_sub_eq_sin_div Real.pi_pos (by linarith [Real.pi_pos])]
    have hsub := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Real.pi)
      (fun v : ℝ ↦ Real.sin v / v) Real.pi
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sin_add_pi, neg_div]
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.sin u / (u + Real.pi)) (Set.Icc 0 Real.pi) :=
    Real.continuous_sin.continuousOn.div (by fun_prop) fun u hu ↦ by linarith [hu.1, Real.pi_pos]
  have hI0 : IntervalIntegrable _ volume 0 (Real.pi / 2) := (hcont.mono
    (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))).intervalIntegrable_of_Icc
    (by positivity [Real.pi_pos])
  have hI1 : IntervalIntegrable _ volume (Real.pi / 2) Real.pi := (hcont.mono
    (Set.Icc_subset_Icc_left (by positivity [Real.pi_pos]))).intervalIntegrable_of_Icc
    (by linarith [Real.pi_pos])
  have hsplit : ∫ u in (0 : ℝ)..Real.pi, Real.sin u / (u + Real.pi) =
      (∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin u / (u + Real.pi)) +
        ∫ u in (Real.pi / 2)..Real.pi, Real.sin u / (u + Real.pi) :=
    (intervalIntegral.integral_add_adjacent_intervals hI0 hI1).symm
  have h1 : ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin u / (u + Real.pi) ≤ 1 / Real.pi := by
    have hmono := intervalIntegral.integral_mono_on (by positivity [Real.pi_pos]) hI0
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.sin u / Real.pi).intervalIntegrable _ _)
      fun u hu ↦ div_le_div_of_nonneg_left
        (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_pos]))
        Real.pi_pos (by linarith [hu.1])
    have heval : ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin u / Real.pi = 1 / Real.pi := by
      rw [intervalIntegral.integral_div, integral_sin, Real.cos_zero, Real.cos_pi_div_two,
        sub_zero]
    exact hmono.trans_eq heval
  have h2 : ∫ u in (Real.pi / 2)..Real.pi, Real.sin u / (u + Real.pi) ≤ 2 / (3 * Real.pi) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hI1
      ((by fun_prop : Continuous fun u : ℝ ↦
        Real.sin u / (3 * Real.pi / 2)).intervalIntegrable _ _)
      fun u hu ↦ div_le_div_of_nonneg_left
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1, Real.pi_pos]) hu.2)
        (by positivity [Real.pi_pos]) (by linarith [hu.1])
    have heval : ∫ u in (Real.pi / 2)..Real.pi, Real.sin u / (3 * Real.pi / 2) =
        2 / (3 * Real.pi) := by
      rw [intervalIntegral.integral_div, integral_sin, Real.cos_pi_div_two, Real.cos_pi]; ring
    exact hmono.trans_eq heval
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hinv_le : 5 / (3 * Real.pi) < 5 / (3 * (3.14 : ℝ)) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hcube_lt : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hsum : 1 / Real.pi + 2 / (3 * Real.pi) = 5 / (3 * Real.pi) := by
    field_simp [Real.pi_ne_zero]; ring
  linarith [sineIntegral_pi_ge]

/-! ### Uniform Bessel–Struve–sine-integral bound (`β ≥ π`) -/

/-- For all `π ≤ β`, `|I_0(β) - L_0(β) - 1 + (2 / π) Si(β)| ≤ 1 / 2`. -/
theorem abs_besselI_sub_modStruveL_le {β : ℝ} (hβ : Real.pi ≤ β) :
    |Real.besselI 0 β - Real.modStruveL 0 β - 1 + 2 / Real.pi * Real.sineIntegral β| ≤ 1 / 2 := by
  have hh_nonneg := besselI_zero_sub_modStruveL_zero_nonneg β
  have hh_le : Real.besselI 0 β - Real.modStruveL 0 β ≤ 27 / 100 :=
    (antitoneOn_besselI_zero_sub_modStruveL_zero (Set.mem_Ici.mpr Real.pi_pos.le)
      (Set.mem_Ici.mpr (Real.pi_pos.le.trans hβ)) hβ).trans besselI_zero_sub_modStruveL_zero_pi_le
  obtain ⟨hSi_lo, hSi_hi⟩ := sineIntegral_bounds_of_pi_le hβ
  have h2pi_pos : 0 ≤ 2 / Real.pi := by positivity [Real.pi_pos]
  have hlo : -1 / 2 ≤ 2 / Real.pi * Real.sineIntegral β - 1 := by
    have h1 := mul_le_mul_of_nonneg_left
      (pi_div_four_le_sineIntegral_two_pi.trans hSi_lo) h2pi_pos
    have h2 : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hhi : 2 / Real.pi * Real.sineIntegral β - 1 ≤
      1 - Real.pi ^ 2 / 9 + Real.pi ^ 4 / 300 := by
    have h1 := mul_le_mul_of_nonneg_left (hSi_hi.trans sineIntegral_pi_le) h2pi_pos
    have h2 : 2 / Real.pi * (Real.pi - Real.pi ^ 3 / 18 + Real.pi ^ 5 / 600) =
        2 - Real.pi ^ 2 / 9 + Real.pi ^ 4 / 300 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsq_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have h4_hi : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Bessel comparison `I_1 ≤ I_0` and monotonicity of `exp x / (x (I_0(x) - 1))` -/

/-- Global comparison `I_1(x) ≤ I_0(x)` for all `x : ℝ`. -/
theorem besselI_one_le_besselI_zero (x : ℝ) : Real.besselI 1 x ≤ Real.besselI 0 x := by
  have h0 := Real.integral_exp_mul_cos_mul_cos x 0
  have h1 := Real.integral_exp_mul_cos_mul_cos x 1
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul] at h0 h1
  have hdiff : 2 * Real.pi * (Real.besselI 0 x - Real.besselI 1 x) =
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) * (1 - Real.cos θ) := by
    rw [mul_sub, ← h0, ← h1, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.exp (x * Real.cos θ) * Real.cos θ).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hnn : 0 ≤ 2 * Real.pi * (Real.besselI 0 x - Real.besselI 1 x) := by
    rw [hdiff]
    exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one θ))
  nlinarith [Real.pi_pos]

private lemma hasDerivAt_besselI_zero (x : ℝ) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
  have h0 := Real.hasDerivAt_besselI_int 0 x
  have hneg : Real.besselI ((-1 : ℤ) : ℝ) x = Real.besselI ((1 : ℤ) : ℝ) x := by
    simpa using Real.besselI_neg_int 1 x
  simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_sub, zero_add] at h0 hneg ⊢
  rwa [hneg, add_self_div_two] at h0

private lemma hasDerivAt_mul_besselI_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ y * Real.besselI 1 y) (x * Real.besselI 0 x) x := by
  have h := (Real.hasDerivAt_rpow_neg_mul_besselI (-1) hx).const_mul 2
  have heq : (fun y : ℝ ↦ 2 * ((y / 2) ^ (-(-1 : ℝ)) * Real.besselI (-1) y)) =
      fun y : ℝ ↦ y * Real.besselI 1 y := by
    ext y
    have hneg : Real.besselI (-1) y = Real.besselI 1 y := by simpa using Real.besselI_neg_int 1 y
    rw [neg_neg, Real.rpow_one, hneg]; ring
  rw [heq] at h
  refine h.congr_deriv ?_
  rw [neg_neg, Real.rpow_one, neg_add_cancel]; ring

/-- Strict monotonicity (decrease) of `x ↦ exp x / (x * (I_0(x) - 1))` on `[1, ∞)`. -/
theorem strictAntiOn_cKB_ratio :
    StrictAntiOn (fun x : ℝ ↦ Real.exp x / (x * (Real.besselI 0 x - 1))) (Set.Ici 1) := by
  let tg : ℝ → ℝ := fun x ↦ -x - x * Real.besselI 1 x + (x - 1) * Real.besselI 0 x + 1
  have hcb0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hcb1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
  have htg_anti : StrictAntiOn tg (Set.Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1) (by fun_prop) fun x hx ↦ ?_
    have hx1 : 1 < x := by simpa [interior_Ici] using hx
    have hderiv : HasDerivAt tg ((x - 1) * (Real.besselI 1 x - Real.besselI 0 x) - 1) x := by
      have hd1 := (hasDerivAt_neg x).fun_sub
        (hasDerivAt_mul_besselI_one (zero_lt_one.trans hx1).ne')
      have hd2 := ((hasDerivAt_id' x).sub_const 1).fun_mul (hasDerivAt_besselI_zero x)
      exact ((hd1.fun_add hd2).add_const 1).congr_deriv (by ring)
    rw [hderiv.deriv]
    have hle := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1.le)
      (sub_nonpos.mpr (besselI_one_le_besselI_zero x))
    linarith
  have htg_one : tg 1 < 0 := by
    rw [show tg 1 = -Real.besselI 1 1 by dsimp [tg]; ring]
    exact neg_lt_zero.mpr (Real.besselI_pos (by norm_num) zero_lt_one)
  have htg_neg : ∀ x ∈ Set.Ici (1 : ℝ), tg x < 0 := fun x hx ↦ by
    rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx1
    · exact htg_one
    · exact (htg_anti (Set.mem_Ici.mpr le_rfl) hx hx1).trans htg_one
  let denom : ℝ → ℝ := fun x ↦ x * (Real.besselI 0 x - 1)
  have hdenom_pos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < denom x := fun x hx ↦
    mul_pos (zero_lt_one.trans_le hx)
      (sub_pos.mpr (one_lt_besselI_zero (zero_lt_one.trans_le hx)))
  have hg_cont : ContinuousOn (fun x : ℝ ↦ Real.exp x / denom x) (Set.Ici 1) :=
    Real.continuous_exp.continuousOn.div (by fun_prop) fun x hx ↦ (hdenom_pos x hx).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) hg_cont fun x hx ↦ ?_
  have hx1 : 1 < x := by simpa [interior_Ici] using hx
  have hden_deriv := (hasDerivAt_id' x).fun_mul ((hasDerivAt_besselI_zero x).sub_const 1)
  have hg_deriv := (Real.hasDerivAt_exp x).fun_div hden_deriv (hdenom_pos x hx1.le).ne'
  have hnum : Real.exp x * denom x -
      Real.exp x * (1 * (Real.besselI 0 x - 1) + x * Real.besselI 1 x) = Real.exp x * tg x := by
    dsimp [denom, tg]; ring
  rw [hg_deriv.deriv, hnum]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos x) (htg_neg x hx1.le))
    (sq_pos_of_pos (hdenom_pos x hx1.le))

/-- Numerical bound `exp β / (β * (I_0(β) - 1)) < 7 / 4` for `π ≤ β`. -/
theorem exp_div_mul_besselI_zero_sub_one_lt {β : ℝ} (hβ : Real.pi ≤ β) :
    Real.exp β / (β * (Real.besselI 0 β - 1)) < 7 / 4 := by
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hanti := strictAntiOn_cKB_ratio.antitoneOn (Set.mem_Ici.mpr hpi1)
    (Set.mem_Ici.mpr (hpi1.trans hβ)) hβ
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hexp_quarter : Real.exp (Real.pi / 4) < (11 / 5 : ℝ) := by
    have h4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity [Real.pi_pos]
    have hb := Real.exp_bound' h4 (by linarith : Real.pi / 4 ≤ 1) (n := 4) (by decide)
    rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] at hb
    have hp1 : Real.pi / 4 < (63 / 80 : ℝ) := by linarith
    have hsum_le : ∑ m ∈ Finset.range 4, (Real.pi / 4) ^ m / (m.factorial : ℝ) ≤
        ∑ m ∈ Finset.range 4, (63 / 80 : ℝ) ^ m / (m.factorial : ℝ) :=
      Finset.sum_le_sum fun m _ ↦
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h4 hp1.le m) (by positivity)
    have hrem_lt : (Real.pi / 4) ^ 4 * 5 / (((4 : ℕ).factorial : ℝ) * 4) <
        (63 / 80 : ℝ) ^ 4 * 5 / (((4 : ℕ).factorial : ℝ) * 4) := by
      have hpow := pow_lt_pow_left₀ hp1 h4 (by decide : 4 ≠ 0); gcongr
    have hval : (∑ m ∈ Finset.range 4, (63 / 80 : ℝ) ^ m / (m.factorial : ℝ)) +
        (63 / 80 : ℝ) ^ 4 * 5 / (((4 : ℕ).factorial : ℝ) * 4) < (11 / 5 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_pi : Real.exp Real.pi < (11 / 5 : ℝ) ^ 4 := by
    rw [show Real.exp Real.pi = (Real.exp (Real.pi / 4)) ^ 4 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_lt_pow_left₀ hexp_quarter (Real.exp_pos _).le (by decide)
  have hI0_pi : (539 / 100 : ℝ) < Real.besselI 0 Real.pi := by
    have hpart := sum_le_hasSum (Finset.range 4) (fun j _ ↦ by positivity)
      (Real.hasSum_besselI_natCast 0 Real.pi)
    have hlow : (539 / 100 : ℝ) <
        ∑ j ∈ Finset.range 4, (157 / 100 : ℝ) ^ (2 * j) / ((j.factorial : ℝ) * j.factorial) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hmono : ∑ j ∈ Finset.range 4,
          (157 / 100 : ℝ) ^ (2 * j) / ((j.factorial : ℝ) * j.factorial) ≤
        ∑ j ∈ Finset.range 4, (Real.pi / 2) ^ (2 * j + 0) /
          (((j.factorial : ℝ) * ((j + 0).factorial : ℝ))) :=
      Finset.sum_le_sum fun j _ ↦ by
        simp only [add_zero]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by linarith : (157 / 100 : ℝ) ≤ Real.pi / 2) _)
          (by positivity)
    linarith
  have hpi_lt : Real.exp Real.pi / (Real.pi * (Real.besselI 0 Real.pi - 1)) < 7 / 4 := by
    rw [div_lt_iff₀ (mul_pos Real.pi_pos (sub_pos.mpr (one_lt_besselI_zero Real.pi_pos)))]
    have h1 : 4 * Real.exp Real.pi < 4 * (11 / 5 : ℝ) ^ 4 := by linarith
    have h2 : 7 * (3.14 : ℝ) * (539 / 100 - 1) < 7 * Real.pi * (Real.besselI 0 Real.pi - 1) := by
      nlinarith
    have h3 : 4 * (11 / 5 : ℝ) ^ 4 < 7 * (3.14 : ℝ) * (539 / 100 - 1) := by norm_num
    linarith
  exact hanti.trans_lt hpi_lt

/-! ### Potts–Tasche `sinc` difference bound -/

/-- Potts–Tasche `sinc`-difference bound: for `β > 0` and `1 ≤ ν`,
`|sinc(β √(ν^2 - 1)) - sinc(β ν)| ≤ 2 / ν^2`. -/
theorem abs_sinc_sqrt_sq_sub_one_sub_sinc_le {β ν : ℝ} (hβ : 0 < β) (hν : 1 ≤ ν) :
    |Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν)| ≤ 2 / ν ^ 2 := by
  rcases hν.eq_or_lt with rfl | hν_lt
  · simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero, Real.sinc_zero, mul_one, div_one]
    have h1 := abs_sub (1 : ℝ) (Real.sinc β)
    have h2 := Real.abs_sinc_le_one β
    rw [abs_one] at h1; linarith
  have hν_pos : 0 < ν := zero_lt_one.trans hν_lt
  have hrad_pos : 0 < ν ^ 2 - 1 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (ν ^ 2 - 1) := Real.sqrt_pos.mpr hrad_pos
  let u : ℝ := β * Real.sqrt (ν ^ 2 - 1)
  let v : ℝ := β * ν
  have hu_pos : 0 < u := mul_pos hβ hsq_pos
  have hv_pos : 0 < v := mul_pos hβ hν_pos
  have huv : u < v := mul_lt_mul_of_pos_left (by nlinarith [Real.sq_sqrt hrad_pos.le]) hβ
  have hid : Real.sinc u - Real.sinc v =
      Real.sinc u * ((v - u) / v) + (Real.sin u - Real.sin v) / v := by
    rw [Real.sinc_of_ne_zero hu_pos.ne', Real.sinc_of_ne_zero hv_pos.ne']
    field_simp [hu_pos.ne', hv_pos.ne']; ring
  have hsplit : |Real.sinc u - Real.sinc v| ≤
      |Real.sinc u| * ((v - u) / v) + |Real.sin u - Real.sin v| / v := by
    rw [hid]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv.le) hv_pos.le),
      abs_div, abs_of_pos hv_pos]
  have hterm1 : |Real.sinc u| * ((v - u) / v) ≤ (v - u) / v :=
    mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr huv.le) hv_pos.le)
      (Real.abs_sinc_le_one u)
  have hterm2 : |Real.sin u - Real.sin v| / v ≤ (v - u) / v := by
    refine div_le_div_of_nonneg_right ?_ hv_pos.le
    simpa [abs_of_nonpos (sub_nonpos.mpr huv.le)] using Real.abs_sin_sub_sin_le u v
  have hratio : (v - u) / v ≤ 1 / ν ^ 2 := by
    have hden_pos : 0 < ν + Real.sqrt (ν ^ 2 - 1) := by positivity
    have heq : (v - u) / v = 1 / (ν * (ν + Real.sqrt (ν ^ 2 - 1))) := by
      dsimp [u, v]; field_simp [hβ.ne', hν_pos.ne', hden_pos.ne']
      nlinarith [Real.sq_sqrt hrad_pos.le]
    rw [heq]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hν_pos) (by nlinarith [hsq_pos])
  have hle : |Real.sinc u - Real.sinc v| ≤ 2 * (1 / ν ^ 2) := by linarith
  rwa [mul_one_div] at hle

end Papers.arxiv_2407_16401
