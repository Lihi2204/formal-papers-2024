module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, "On Hollenbeck-Verbitsky
   conjecture for $4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$",
   arXiv:2408.17093, https://arxiv.org/abs/2408.17093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17093.LemmaOneAndFirstCase

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reverse Riesz Lemmas 3–4 and First Case (`2 < p < 4`, `0 < r ≤ 1/2`) for `arxiv:2408.17093`

Formalizes Lemma 4 (`reverseG_monotoneOn`, derivative bounds on `[5/2, 4]`, and
`25 / 2 ≤ reverseG (5 / 2)`), Lemma 3 (`hvOmega2_monotoneOn` on `[4/3, 2]`), and Section 3.1:
monotonicity of `hvF1` for `2 < p < 4`, log-convexity, convexity, and decreasingness of
`hvOmega1`, convexity of `hvPhi1` on `[4/3, 2]`, and `hvF1 r p (rieszConjExp p) ≤ 0` for
`r ∈ (0, 1/2]`.

## Main declarations

* `Papers.arxiv_2408_17093.reverseG`, `Papers.arxiv_2408_17093.reverseG_monotoneOn`,
  `Papers.arxiv_2408_17093.reverseG_deriv_nonneg`,
  `Papers.arxiv_2408_17093.reverseG_deriv_le_one`,
  `Papers.arxiv_2408_17093.reverseG_five_halves_ge`: Lemma 4.
* `Papers.arxiv_2408_17093.hvOmega2_monotoneOn`: Lemma 3.
* `Papers.arxiv_2408_17093.hvF1_monotoneOn_gt_two`,
  `Papers.arxiv_2408_17093.hvF1_half_nonpos_iff_hvPhi1_nonpos`,
  `Papers.arxiv_2408_17093.hvOmega1_log_convexOn`,
  `Papers.arxiv_2408_17093.hvOmega1_convexOn`,
  `Papers.arxiv_2408_17093.hvOmega1_antitoneOn`,
  `Papers.arxiv_2408_17093.hvPhi1_convexOn`,
  `Papers.arxiv_2408_17093.hvPhi1_nonpos`,
  `Papers.arxiv_2408_17093.hvF1_nonpos_of_mem_Ioc`: Section 3.1 results.

## Source correspondence

Corresponds to
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`
(as retrieved, `arXiv:2408.17093`), Section 3.1 (L587–652), Lemma 3 (L653–672), and Lemma 4
(L673–702), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

/-! ### Elementary Numeric, Log, Power, and Trig Helpers -/

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_eight_eq : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_six_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_five_halves_eq : Real.log (5 / 2) = Real.log 5 - Real.log 2 :=
  Real.log_div (by norm_num) (by norm_num)

private lemma four_rpow_eq_sq (s : ℝ) : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]

private lemma two_rpow_add_one (s : ℝ) : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by
  rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring

private lemma two_rpow_two_mul_add_one (s : ℝ) :
    (2 : ℝ) ^ (2 * s + 1) = 2 * ((2 : ℝ) ^ s) ^ 2 := by
  rw [Real.rpow_add zero_lt_two, Real.rpow_one,
    show (2 : ℝ) * s = s * (2 : ℕ) by ring, Real.rpow_mul zero_le_two, Real.rpow_natCast]; ring

private lemma hasDerivAt_two_rpow (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) (2 ^ s * Real.log 2) s := by
  have h := ((hasDerivAt_id s).const_mul (Real.log 2)).exp
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  · simp [Real.rpow_def_of_pos zero_lt_two, mul_comm]

private lemma hasDerivAt_pi_div_two_mul {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.pi / (2 * x)) (-Real.pi / (2 * s ^ 2)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
  exact ((hasDerivAt_const s Real.pi).div h1 (mul_ne_zero two_ne_zero hs)).congr_deriv (by ring)

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let h : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hmono : MonotoneOn h (Set.Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt h (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)
      refine (h1.sub (Real.hasDerivAt_cos t)).congr_deriv ?_
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hd t).deriv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset ht))
  have hge := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only [h] at hge
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at hge
  linarith

private lemma sqrt2_gt : 1.4142 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma sqrt2_lt : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma sqrt3_gt : 1.732 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma sqrt3_lt : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma sqrt6_gt : 2.4494 < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma sqrt6_lt : Real.sqrt 6 < 2.4495 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma two_rpow_inv_nat_gt {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0) (h : a ^ n < 2) :
    a < (2 : ℝ) ^ (1 / (n : ℝ)) := by
  have hp : 0 < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow : ((2 : ℝ) ^ (1 / (n : ℝ))) ^ n = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
  exact (pow_lt_pow_iff_left₀ ha hp.le hn).mp (by rw [hpow]; exact h)

private lemma two_rpow_inv_nat_lt {b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hn : n ≠ 0) (h : 2 < b ^ n) :
    (2 : ℝ) ^ (1 / (n : ℝ)) < b := by
  have hp : 0 < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow : ((2 : ℝ) ^ (1 / (n : ℝ))) ^ n = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
  exact (pow_lt_pow_iff_left₀ hp.le hb hn).mp (by rw [hpow]; exact h)

private lemma two_rpow_one_third_gt : (1.2599 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
  simpa using two_rpow_inv_nat_gt (a := 1.2599) (n := 3) (by norm_num) (by norm_num) (by norm_num)

private lemma two_rpow_one_third_lt : (2 : ℝ) ^ (1 / 3 : ℝ) < 1.26 := by
  simpa using two_rpow_inv_nat_lt (b := 1.26) (n := 3) (by norm_num) (by norm_num) (by norm_num)

private lemma two_rpow_one_fifth_gt : (1.1486 : ℝ) < (2 : ℝ) ^ (1 / 5 : ℝ) := by
  simpa using two_rpow_inv_nat_gt (a := 1.1486) (n := 5) (by norm_num) (by norm_num) (by norm_num)

private lemma two_rpow_one_fifth_lt : (2 : ℝ) ^ (1 / 5 : ℝ) < 1.1487 := by
  simpa using two_rpow_inv_nat_lt (b := 1.1487) (n := 5) (by norm_num) (by norm_num) (by norm_num)

private lemma two_rpow_four_thirds_eq :
    (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]

private lemma two_rpow_seven_fifths_eq :
    (2 : ℝ) ^ (7 / 5 : ℝ) = 2 * ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ 2 := by
  rw [show (7 / 5 : ℝ) = 1 + (1 / 5 : ℝ) * (2 : ℕ) by norm_num,
    Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_mul zero_le_two, Real.rpow_natCast]

private lemma two_rpow_three_halves_eq :
    (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-! ### Lemma 4: Monotonicity and Derivative Bounds for `reverseG` -/

/-- Auxiliary function `g(t)` from Lemma 4 in Section 3.1. -/
def reverseG (t : ℝ) : ℝ :=
  (t ^ 2 * (4 + Real.log 8) - 2 * t ^ 2 * Real.log t +
    Real.log (8 / t ^ 2) - t * Real.log 4 - 4) / (t - 1)

theorem reverseG_def :
    reverseG = fun t : ℝ ↦
      (t ^ 2 * (4 + Real.log 8) - 2 * t ^ 2 * Real.log t +
        Real.log (8 / t ^ 2) - t * Real.log 4 - 4) / (t - 1) := by
  ext t
  rw [reverseG]

@[simp]
theorem reverseG_apply (t : ℝ) :
    reverseG t =
      (t ^ 2 * (4 + Real.log 8) - 2 * t ^ 2 * Real.log t +
        Real.log (8 / t ^ 2) - t * Real.log 4 - 4) / (t - 1) := by
  rw [reverseG]

private def reverseGNumDeriv (t : ℝ) : ℝ :=
  t * (Real.log (t ^ 2 / 2) - 2 * (t - 2) * t * Real.log t) +
    t * (2 * (t - 3) * t + (t - 2) * t * Real.log 8 + 2) + 2

private lemma hasDerivAt_reverseG {t : ℝ} (ht : 1 < t) :
    HasDerivAt reverseG (reverseGNumDeriv t / ((t - 1) ^ 2 * t)) t := by
  have ht0 : 0 < t := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hlog : ∀ x : ℝ, 0 < x → Real.log (8 / x ^ 2) = Real.log 8 - 2 * Real.log x := fun x hx ↦ by
    rw [Real.log_div (by norm_num) (pow_pos hx 2).ne', Real.log_pow]; push_cast; ring
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (4 + Real.log 8)) (2 * t * (4 + Real.log 8)) t := by
    simpa using ((hasDerivAt_pow 2 t).mul_const (4 + Real.log 8))
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 * Real.log x)
      (4 * t * Real.log t + 2 * t) t := by
    refine (((hasDerivAt_pow 2 t).const_mul 2).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
    field_simp [ht0.ne']; ring
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.log 8 - 2 * Real.log x) (-2 / t) t := by
    refine (((Real.hasDerivAt_log ht0.ne').const_mul 2).const_sub (Real.log 8)).congr_deriv ?_
    ring
  have h4 : HasDerivAt (fun x : ℝ ↦ x * Real.log 4) (Real.log 4) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log 4)
  have hnum : HasDerivAt
      (fun x : ℝ ↦ x ^ 2 * (4 + Real.log 8) - 2 * x ^ 2 * Real.log x +
        (Real.log 8 - 2 * Real.log x) - x * Real.log 4 - 4)
      (2 * t * (4 + Real.log 8) - (4 * t * Real.log t + 2 * t) + (-2 / t) - Real.log 4) t :=
    (((h1.sub h2).add h3).sub h4).sub_const 4
  have hdiv := hnum.div ((hasDerivAt_id t).sub_const 1) ht1
  refine (hdiv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds ht0] with x hx
    simp only [reverseG_apply, Pi.div_apply, hlog x hx, id_eq]
  · dsimp only [Pi.div_apply, id_eq, reverseGNumDeriv]
    rw [Real.log_div (pow_pos ht0 2).ne' two_ne_zero, Real.log_pow, log_four_eq, log_eight_eq]
    push_cast
    field_simp [ht0.ne', ht1]; ring

private def revGPhi1 (t : ℝ) : ℝ :=
  (-6 * t ^ 2 + 8 * t + 2) * Real.log t + 4 * t ^ 2 - 8 * t + 4 +
    (9 * t ^ 2 - 12 * t - 1) * Real.log 2

private def revGPhi2 (t : ℝ) : ℝ :=
  (-12 * t + 8) * Real.log t + 2 / t + 2 * t + (18 * t - 12) * Real.log 2

private def revGPhi3 (t : ℝ) : ℝ :=
  -12 * Real.log t - 10 + 8 / t - 2 / t ^ 2 + 18 * Real.log 2

private lemma hasDerivAt_reverseGNumDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt reverseGNumDeriv (revGPhi1 t) t := by
  have h1 := ((hasDerivAt_pow 3 t).const_mul (-2) |>.add ((hasDerivAt_pow 2 t).const_mul 4) |>.add
    ((hasDerivAt_id t).const_mul 2)).mul (Real.hasDerivAt_log ht.ne')
  have h2 := ((hasDerivAt_id t).const_mul (-Real.log 2)).add
    ((hasDerivAt_pow 3 t).const_mul 2) |>.sub ((hasDerivAt_pow 2 t).const_mul 6)
  have h3 := (((hasDerivAt_pow 3 t).const_mul 3).sub
    ((hasDerivAt_pow 2 t).const_mul 6)).mul_const (Real.log 2)
  have h4 := ((hasDerivAt_id t).const_mul 2).add_const 2
  refine (((h1.add h2).add (h3.add h4)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    dsimp only [reverseGNumDeriv, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
    rw [Real.log_div (pow_pos hx 2).ne' two_ne_zero, Real.log_pow, log_eight_eq]
    push_cast; ring
  · dsimp only [revGPhi1, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
    field_simp [ht.ne']; ring

private lemma hasDerivAt_revGPhi1 {t : ℝ} (ht : 0 < t) :
    HasDerivAt revGPhi1 (revGPhi2 t) t := by
  have h1 := (((hasDerivAt_pow 2 t).const_mul (-6)).add ((hasDerivAt_id t).const_mul 8)
    |>.add_const 2).mul (Real.hasDerivAt_log ht.ne')
  have h2 := (((hasDerivAt_pow 2 t).const_mul 4).sub ((hasDerivAt_id t).const_mul 8)).add_const 4
  have h3 := (((hasDerivAt_pow 2 t).const_mul 9).sub ((hasDerivAt_id t).const_mul 12)
    |>.sub_const 1).mul_const (Real.log 2)
  refine (((h1.add h2).add h3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [revGPhi1, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
      ring)).congr_deriv ?_
  dsimp only [revGPhi2, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
  field_simp [ht.ne']; ring

private lemma hasDerivAt_revGPhi2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt revGPhi2 (revGPhi3 t) t := by
  have h1 := (((hasDerivAt_id t).const_mul (-12)).add_const 8).mul (Real.hasDerivAt_log ht.ne')
  have h2 := ((hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_id t) ht.ne').add
    ((hasDerivAt_id t).const_mul 2)
  have h3 := (((hasDerivAt_id t).const_mul 18).sub_const 12).mul_const (Real.log 2)
  refine (((h1.add h2).add h3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [revGPhi2, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id_eq]
      ring)).congr_deriv ?_
  dsimp only [revGPhi3, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp [ht.ne']; ring

private lemma hasDerivAt_revGPhi3 {t : ℝ} (ht : 0 < t) :
    HasDerivAt revGPhi3 ((-12 * t ^ 2 - 8 * t + 4) / t ^ 3) t := by
  have h1 := ((Real.hasDerivAt_log ht.ne').const_mul (-12)).sub_const 10
  have h2 := (hasDerivAt_const t (8 : ℝ)).div (hasDerivAt_id t) ht.ne'
  have h3 := (hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_pow 2 t) (pow_pos ht 2).ne'
  refine (((h1.add h2).sub h3).add_const (18 * Real.log 2)).congr_deriv ?_
  dsimp only [id_eq]; field_simp [ht.ne']; ring

private lemma revGPhi3_nonpos {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) 4) :
    revGPhi3 t ≤ 0 := by
  have hanti : AntitoneOn revGPhi3 (Set.Icc (5 / 2 : ℝ) 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hasDerivAt_revGPhi3 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_revGPhi3
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hasDerivAt_revGPhi3 (by linarith [hxm.1])).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hxm.1])
      (pow_nonneg (by linarith [hxm.1]) 3)
  have h52 : revGPhi3 (5 / 2) ≤ 0 := by
    simp only [revGPhi3, log_five_halves_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  exact le_trans (hanti ⟨le_rfl, by norm_num⟩ ht ht.1) h52

private lemma reverseGNumDeriv_nonneg {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) 4) :
    0 ≤ reverseGNumDeriv t := by
  have hneg_conv : ConvexOn ℝ (Set.Icc (5 / 2 : ℝ) 4) (fun x ↦ -revGPhi1 x) := by
    have hd : ∀ x ∈ interior (Set.Icc (5 / 2 : ℝ) 4),
        HasDerivAt (deriv (fun y ↦ -revGPhi1 y)) (-revGPhi3 x) x := fun x hx ↦ by
      rw [interior_Icc] at hx
      refine ((hasDerivAt_revGPhi2 (by linarith [hx.1])).neg).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact ((hasDerivAt_revGPhi1 (by linarith [hy.1])).neg).deriv
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (fun x hx ↦
        ((hasDerivAt_revGPhi1 (by linarith [hx.1])).neg).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hasDerivAt_revGPhi1
        (by linarith [(interior_subset hx).1])).neg).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    change 0 ≤ deriv (deriv (fun y ↦ -revGPhi1 y)) x
    rw [(hd x hx).deriv]
    exact neg_nonneg.mpr (revGPhi3_nonpos (interior_subset hx))
  have hphi1_nonneg : ∀ x ∈ Set.Icc (5 / 2 : ℝ) 4, 0 ≤ revGPhi1 x := fun x hx ↦ by
    let u : ℝ := (x - 5 / 2) / (4 - 5 / 2)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (by norm_num)
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr (by linarith [hx.2]))
    have hcomb : (1 - u) * (5 / 2 : ℝ) + u * 4 = x := by dsimp [u]; ring
    have hle := hneg_conv.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hu1 hu0 (by ring)
    simp only [smul_eq_mul, hcomb] at hle
    have ha : 0 ≤ revGPhi1 (5 / 2) := by
      simp only [revGPhi1, log_five_halves_eq]
      linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
    have hb : 0 ≤ revGPhi1 4 := by
      simp only [revGPhi1, log_four_eq]
      linarith [Real.log_two_lt_d9]
    nlinarith
  have hmono : MonotoneOn reverseGNumDeriv (Set.Icc (5 / 2 : ℝ) 4) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦
        (hasDerivAt_reverseGNumDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_reverseGNumDeriv
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hasDerivAt_reverseGNumDeriv (by linarith [(interior_subset hx).1])).deriv]
        exact hphi1_nonneg x (interior_subset hx)
  have h52 : 0 ≤ reverseGNumDeriv (5 / 2) := by
    simp only [reverseGNumDeriv]
    have hl1 : Real.log ((5 / 2 : ℝ) ^ 2 / 2) = 2 * Real.log 5 - 3 * Real.log 2 := by
      rw [show (5 / 2 : ℝ) ^ 2 / 2 = 5 ^ (2 : ℕ) / 2 ^ (3 : ℕ) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hl1, log_five_halves_eq, log_eight_eq]
    linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
  exact le_trans h52 (hmono ⟨le_rfl, by norm_num⟩ ht ht.1)

private lemma reverseGNumDeriv_le_sub {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) 4) :
    reverseGNumDeriv t ≤ (t - 1) ^ 2 * t := by
  let psi : ℝ → ℝ := fun x ↦ reverseGNumDeriv x - (x - 1) ^ 2 * x
  let psi1 : ℝ → ℝ := fun x ↦ revGPhi1 x - (3 * x ^ 2 - 4 * x + 1)
  let psi2 : ℝ → ℝ := fun x ↦ revGPhi2 x - (6 * x - 4)
  have hd_psi : ∀ x : ℝ, 0 < x → HasDerivAt psi (psi1 x) x := fun x hx ↦ by
    have hpoly : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 * y) (3 * x ^ 2 - 4 * x + 1) x := by
      have h := (((hasDerivAt_id x).sub_const 1).pow 2).mul (hasDerivAt_id x)
      refine h.congr_deriv ?_; dsimp only [Pi.pow_apply, id_eq]; ring
    exact (hasDerivAt_reverseGNumDeriv hx).sub hpoly
  have hd_psi1 : ∀ x : ℝ, 0 < x → HasDerivAt psi1 (psi2 x) x := fun x hx ↦ by
    have hpoly : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 - 4 * y + 1) (6 * x - 4) x := by
      have h :=
        (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_id x).const_mul 4)).add_const 1
      refine h.congr_deriv ?_; ring
    exact (hasDerivAt_revGPhi1 hx).sub hpoly
  have hd_psi2 : ∀ x : ℝ, 0 < x → HasDerivAt psi2 (revGPhi3 x - 6) x := fun x hx ↦ by
    have hpoly : HasDerivAt (fun y : ℝ ↦ 6 * y - 4) 6 x := by
      simpa using (((hasDerivAt_id x).const_mul 6).sub_const 4)
    exact (hasDerivAt_revGPhi2 hx).sub hpoly
  have hpsi2_anti : AntitoneOn psi2 (Set.Icc (5 / 2 : ℝ) 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hd_psi2 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd_psi2 x
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hd_psi2 x (by linarith [hxm.1])).deriv]
    linarith [revGPhi3_nonpos hxm]
  have hpsi2_52 : psi2 (5 / 2) ≤ 0 := by
    dsimp only [psi2, revGPhi2]
    rw [log_five_halves_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  have hpsi1_anti : AntitoneOn psi1 (Set.Icc (5 / 2 : ℝ) 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hd_psi1 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd_psi1 x
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hd_psi1 x (by linarith [hxm.1])).deriv]
    exact le_trans (hpsi2_anti ⟨le_rfl, by norm_num⟩ hxm hxm.1) hpsi2_52
  let tanLine : ℝ → ℝ := fun x ↦ psi x - (psi 3 + psi1 3 * (x - 3))
  have hd_tan : ∀ x : ℝ, 0 < x → HasDerivAt tanLine (psi1 x - psi1 3) x := fun x hx ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ psi 3 + psi1 3 * (y - 3)) (psi1 3) x := by
      have h := ((hasDerivAt_id x).sub_const (3 : ℝ)).const_mul (psi1 3) |>.const_add (psi 3)
      refine h.congr_deriv ?_; ring
    exact (hd_psi x hx).sub hlin
  have htan_le : tanLine t ≤ 0 := by
    by_cases ht3 : t ≤ 3
    · have hmono : MonotoneOn tanLine (Set.Icc (5 / 2 : ℝ) 3) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x hx ↦ (hd_tan x (by linarith [hx.1])).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hd_tan x
            (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        have hxm := interior_subset hx
        rw [(hd_tan x (by linarith [hxm.1])).deriv]
        exact sub_nonneg.mpr
          (hpsi1_anti ⟨hxm.1, by linarith [hxm.2]⟩ ⟨by norm_num, by norm_num⟩ hxm.2)
      have h3 : tanLine 3 = 0 := by dsimp only [tanLine]; ring
      rw [← h3]
      exact hmono ⟨ht.1, ht3⟩ ⟨by norm_num, le_rfl⟩ ht3
    · have h3t : 3 ≤ t := le_of_not_ge ht3
      have hanti : AntitoneOn tanLine (Set.Icc (3 : ℝ) 4) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x hx ↦ (hd_tan x (by linarith [hx.1])).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hd_tan x
            (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        have hxm := interior_subset hx
        rw [(hd_tan x (by linarith [hxm.1])).deriv]
        exact sub_nonpos.mpr
          (hpsi1_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hxm.1], hxm.2⟩ hxm.1)
      have h3 : tanLine 3 = 0 := by dsimp only [tanLine]; ring
      rw [← h3]
      exact hanti ⟨le_rfl, by norm_num⟩ ⟨h3t, ht.2⟩ h3t
  have hpsi1_3 : psi1 3 = 44 * Real.log 2 - 28 * Real.log 3 := by
    dsimp only [psi1, revGPhi1]; ring
  have hpsi1_3_neg : psi1 3 ≤ 0 := by
    rw [hpsi1_3]; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hpsi_3 : psi 3 = 24 * Real.log 2 - 12 * Real.log 3 - 4 := by
    dsimp only [psi, reverseGNumDeriv]
    rw [show (3 : ℝ) ^ 2 / 2 = 3 ^ (2 : ℕ) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, log_eight_eq]
    push_cast; ring
  have hlin_bound : psi 3 + psi1 3 * (t - 3) ≤ 2 * Real.log 2 + 2 * Real.log 3 - 4 := by
    have hmul : psi1 3 * (t - 3) ≤ psi1 3 * (5 / 2 - 3) := by nlinarith [ht.1]
    rw [hpsi1_3] at hmul
    rw [hpsi_3, hpsi1_3]
    linarith
  have hlog36 : 2 * Real.log 2 + 2 * Real.log 3 - 4 ≤ 0 := by
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  dsimp only [tanLine] at htan_le
  dsimp only [psi] at htan_le hlin_bound
  linarith

/-- Nonnegativity of `deriv reverseG` on `[5 / 2, 4]` (Lemma 4). -/
theorem reverseG_deriv_nonneg {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) 4) :
    0 ≤ deriv reverseG t := by
  rw [(hasDerivAt_reverseG (by linarith [ht.1])).deriv]
  have ht0 : 0 < t := by linarith [ht.1]
  exact div_nonneg (reverseGNumDeriv_nonneg ht) (by positivity)

/-- Upper bound `deriv reverseG ≤ 1` on `[5 / 2, 4]` (Lemma 4). -/
theorem reverseG_deriv_le_one {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) 4) :
    deriv reverseG t ≤ 1 := by
  rw [(hasDerivAt_reverseG (by linarith [ht.1])).deriv]
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : 0 < t - 1 := by linarith [ht.1]
  have hden : 0 < (t - 1) ^ 2 * t := by positivity
  exact (div_le_one hden).mpr (reverseGNumDeriv_le_sub ht)

/-- Monotonicity of `reverseG` on `[5 / 2, 4]` (Lemma 4). -/
theorem reverseG_monotoneOn : MonotoneOn reverseG (Set.Icc (5 / 2 : ℝ) 4) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht ↦ (hasDerivAt_reverseG (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_reverseG
      (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
    fun t ht ↦ reverseG_deriv_nonneg (interior_subset ht)

/-- Lower bound `25 / 2 ≤ reverseG (5 / 2)` (Lemma 4). -/
theorem reverseG_five_halves_ge : (25 / 2 : ℝ) ≤ reverseG (5 / 2) := by
  simp only [reverseG_apply]
  have hlog : Real.log (8 / (5 / 2 : ℝ) ^ 2) = 5 * Real.log 2 - 2 * Real.log 5 := by
    rw [show (8 : ℝ) / (5 / 2 : ℝ) ^ 2 = 2 ^ (5 : ℕ) / 5 ^ (2 : ℕ) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [log_eight_eq, log_four_eq, log_five_halves_eq, hlog,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 2 - 1)]
  linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]

/-! ### Lemma 3: Monotonicity of `hvOmega2` on `[4 / 3, 2]` -/

private def omega2Factor (t : ℝ) : ℝ := t * Real.log t / (t ^ 2 - 1)

private lemma hvOmega2_eq_neg_mul {s : ℝ} (hs : 0 < s) :
    hvOmega2 s = -(omega2Factor (2 ^ s) * reverseG (2 ^ s)) := by
  simp only [hvOmega2_apply, omega2Factor, reverseG_apply]
  have h2s_gt1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two hs
  have h2s_pos : 0 < (2 : ℝ) ^ s := by positivity
  have ht1 : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
  have ht2m1 : ((2 : ℝ) ^ s) ^ 2 - 1 ≠ 0 := by nlinarith
  have h4sp1 : (4 : ℝ) ^ (s + 1) = 4 * ((2 : ℝ) ^ s) ^ 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, four_rpow_eq_sq]; ring
  have hlog_div : Real.log (8 / ((2 : ℝ) ^ s) ^ 2) = 3 * Real.log 2 - 2 * (s * Real.log 2) := by
    rw [Real.log_div (by norm_num) (pow_pos h2s_pos 2).ne', Real.log_pow,
      Real.log_rpow zero_lt_two, log_eight_eq]
    push_cast; ring
  rw [h4sp1, four_rpow_eq_sq, two_rpow_add_one, two_rpow_two_mul_add_one,
    log_four_eq, log_eight_eq, hlog_div, Real.log_rpow zero_lt_two s]
  set t : ℝ := (2 : ℝ) ^ s
  field_simp [ht1, ht2m1]; ring

private lemma omega2Factor_pos {t : ℝ} (ht : 5 / 2 ≤ t) : 0 < omega2Factor t := by
  simp only [omega2Factor]
  have ht1 : 1 < t := by linarith
  exact div_pos (mul_pos (by linarith) (Real.log_pos ht1)) (by nlinarith)

private lemma hasDerivAt_omega2Factor {t : ℝ} (ht : 5 / 2 ≤ t) :
    HasDerivAt omega2Factor
      ((t ^ 2 * (1 - Real.log t) - 1 - Real.log t) / (t ^ 2 - 1) ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht2m1 : t ^ 2 - 1 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
    refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [ht0]
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).sub_const 1)
  exact (hnum.div hden ht2m1).congr_deriv (by ring)

private lemma omega2Factor_deriv_nonpos {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) 4) :
    (t ^ 2 * (1 - Real.log t) - 1 - Real.log t) / (t ^ 2 - 1) ^ 2 ≤ 0 := by
  have hlog52 : Real.log (5 / 2) ≤ Real.log t :=
    Real.log_le_log (by norm_num) ht.1
  have hlog52_gt : 0.916 < Real.log (5 / 2) := by
    rw [log_five_halves_eq]; linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  have hlogt_gt : 0.916 < Real.log t := lt_of_lt_of_le hlog52_gt hlog52
  have hsq : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2]
  have hmul : t ^ 2 * (1 - Real.log t) ≤ 16 * (1 - 0.916) := by
    by_cases h1 : 1 - Real.log t ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h1) (by norm_num)
    · nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private lemma omega2Prod_antitoneOn :
    AntitoneOn (fun t ↦ omega2Factor t * reverseG t) (Set.Icc (5 / 2 : ℝ) 4) := by
  let phi : ℝ → ℝ := fun t ↦ 25 * (t ^ 2 - 1) + (2 * t ^ 3 - 25 * t ^ 2 - 2 * t - 25) * Real.log t
  let phi1 : ℝ → ℝ := fun t ↦
    2 * t ^ 2 + 25 * t - 2 - 25 / t + (6 * t ^ 2 - 50 * t - 2) * Real.log t
  let phi2 : ℝ → ℝ := fun t ↦
    10 * t - 25 + 25 / t ^ 2 - 2 / t + (12 * t - 50) * Real.log t
  let phi3 : ℝ → ℝ := fun t ↦
    22 - 50 / t + 2 / t ^ 2 - 50 / t ^ 3 + 12 * Real.log t
  have hd_phi : ∀ t : ℝ, 0 < t → HasDerivAt phi (phi1 t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 25 * (x ^ 2 - 1)) (50 * t) t := by
      have h := ((hasDerivAt_pow 2 t).sub_const 1).const_mul 25
      refine h.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 - 25 * x ^ 2 - 2 * x - 25)
        (6 * t ^ 2 - 50 * t - 2) t := by
      have h := (((hasDerivAt_pow 3 t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul 25)).sub
        ((hasDerivAt_id t).const_mul 2) |>.sub_const 25
      refine h.congr_deriv ?_; ring
    refine (h1.add (h2.mul (Real.hasDerivAt_log ht.ne'))).congr_deriv ?_
    dsimp only [phi1]; field_simp [ht.ne']; ring
  have hd_phi1 : ∀ t : ℝ, 0 < t → HasDerivAt phi1 (phi2 t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 + 25 * x - 2 - 25 / x)
        (4 * t + 25 + 25 / t ^ 2) t := by
      have ha :=
        (((hasDerivAt_pow 2 t).const_mul 2).add ((hasDerivAt_id t).const_mul 25)).sub_const 2
      have hb := (hasDerivAt_const t (25 : ℝ)).div (hasDerivAt_id t) ht.ne'
      refine (ha.sub hb).congr_deriv ?_; dsimp only [id_eq]; field_simp [ht.ne']; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 2 - 50 * x - 2) (12 * t - 50) t := by
      have h :=
        ((hasDerivAt_pow 2 t).const_mul 6).sub ((hasDerivAt_id t).const_mul 50) |>.sub_const 2
      refine h.congr_deriv ?_; ring
    refine (h1.add (h2.mul (Real.hasDerivAt_log ht.ne'))).congr_deriv ?_
    dsimp only [phi2]; field_simp [ht.ne']; ring
  have hd_phi2 : ∀ t : ℝ, 0 < t → HasDerivAt phi2 (phi3 t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 10 * x - 25 + 25 / x ^ 2 - 2 / x)
        (10 - 50 / t ^ 3 + 2 / t ^ 2) t := by
      have ha := ((hasDerivAt_id t).const_mul 10).sub_const 25
      have hb := (hasDerivAt_const t (25 : ℝ)).div (hasDerivAt_pow 2 t) (pow_pos ht 2).ne'
      have hc := (hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_id t) ht.ne'
      refine ((ha.add hb).sub hc).congr_deriv ?_; dsimp only [id_eq]; field_simp [ht.ne']; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 12 * x - 50) 12 t := by
      simpa using (((hasDerivAt_id t).const_mul 12).sub_const 50)
    refine (h1.add (h2.mul (Real.hasDerivAt_log ht.ne'))).congr_deriv ?_
    dsimp only [phi3]; field_simp [ht.ne']; ring
  have hd_phi3 : ∀ t : ℝ, 0 < t →
      HasDerivAt phi3 (2 * (6 * t ^ 3 + 25 * t ^ 2 - 2 * t + 75) / t ^ 4) t := fun t ht ↦ by
    have h1 := (hasDerivAt_const t (22 : ℝ)).sub
      ((hasDerivAt_const t (50 : ℝ)).div (hasDerivAt_id t) ht.ne')
    have h2 := (hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_pow 2 t) (pow_pos ht 2).ne'
    have h3 := (hasDerivAt_const t (50 : ℝ)).div (hasDerivAt_pow 3 t) (pow_pos ht 3).ne'
    have h4 := (Real.hasDerivAt_log ht.ne').const_mul 12
    refine (((h1.add h2).sub h3).add h4).congr_deriv ?_
    dsimp only [id_eq]; field_simp [ht.ne']; ring
  have hphi3_nonneg : ∀ t ∈ Set.Icc (5 / 2 : ℝ) 4, 0 ≤ phi3 t := fun t ht ↦ by
    have hmono : MonotoneOn phi3 (Set.Icc (5 / 2 : ℝ) 4) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx ↦ (hd_phi3 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd_phi3 x
          (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      have hxm := interior_subset hx
      rw [(hd_phi3 x (by linarith [hxm.1])).deriv]
      exact div_nonneg (by nlinarith [hxm.1]) (pow_nonneg (by linarith [hxm.1]) 4)
    have h52 : 0 ≤ phi3 (5 / 2) := by
      dsimp only [phi3]; rw [log_five_halves_eq]
      linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
    exact le_trans h52 (hmono ⟨le_rfl, by norm_num⟩ ht ht.1)
  have hphi1_conv : ConvexOn ℝ (Set.Icc (5 / 2 : ℝ) 4) phi1 := by
    have hd : ∀ x ∈ interior (Set.Icc (5 / 2 : ℝ) 4), HasDerivAt (deriv phi1) (phi3 x) x :=
      fun x hx ↦ by
        rw [interior_Icc] at hx
        refine (hd_phi2 x (by linarith [hx.1])).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact (hd_phi1 y (by linarith [hy.1])).deriv
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hd_phi1 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd_phi1 x
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    change 0 ≤ deriv (deriv phi1) x
    rw [(hd x hx).deriv]
    exact hphi3_nonneg x (interior_subset hx)
  have hphi1_nonpos : ∀ t ∈ Set.Icc (5 / 2 : ℝ) 4, phi1 t ≤ 0 := fun t ht ↦ by
    let u : ℝ := (t - 5 / 2) / (4 - 5 / 2)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) (by norm_num)
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr (by linarith [ht.2]))
    have hcomb : (1 - u) * (5 / 2 : ℝ) + u * 4 = t := by dsimp [u]; ring
    have hle := hphi1_conv.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hu1 hu0 (by ring)
    simp only [smul_eq_mul, hcomb] at hle
    have ha : phi1 (5 / 2) ≤ 0 := by
      dsimp only [phi1]; rw [log_five_halves_eq]
      linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
    have hb : phi1 4 ≤ 0 := by
      dsimp only [phi1]; rw [log_four_eq]
      linarith [Real.log_two_gt_d9]
    nlinarith
  have hphi_nonpos : ∀ t ∈ Set.Icc (5 / 2 : ℝ) 4, phi t ≤ 0 := fun t ht ↦ by
    have hanti : AntitoneOn phi (Set.Icc (5 / 2 : ℝ) 4) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx ↦ (hd_phi x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd_phi x
          (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [(hd_phi x (by linarith [(interior_subset hx).1])).deriv]
          exact hphi1_nonpos x (interior_subset hx)
    have h52 : phi (5 / 2) ≤ 0 := by
      dsimp only [phi]; rw [log_five_halves_eq]
      linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
    exact le_trans (hanti ⟨le_rfl, by norm_num⟩ ht ht.1) h52
  have hd_prod : ∀ t ∈ Set.Icc (5 / 2 : ℝ) 4,
      HasDerivAt (fun x ↦ omega2Factor x * reverseG x)
        ((t ^ 2 * (1 - Real.log t) - 1 - Real.log t) / (t ^ 2 - 1) ^ 2 * reverseG t +
          omega2Factor t * (reverseGNumDeriv t / ((t - 1) ^ 2 * t))) t := fun t ht ↦
    (hasDerivAt_omega2Factor ht.1).mul (hasDerivAt_reverseG (by linarith [ht.1]))
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht ↦ (hd_prod t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd_prod t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have htm := interior_subset ht
  rw [(hd_prod t htm).deriv]
  have hf'_nonpos : (t ^ 2 * (1 - Real.log t) - 1 - Real.log t) / (t ^ 2 - 1) ^ 2 ≤ 0 :=
    omega2Factor_deriv_nonpos htm
  have hg_ge : 25 / 2 ≤ reverseG t :=
    le_trans reverseG_five_halves_ge (reverseG_monotoneOn ⟨le_rfl, by norm_num⟩ htm htm.1)
  have hg'_le : reverseGNumDeriv t / ((t - 1) ^ 2 * t) ≤ 1 := by
    rw [← (hasDerivAt_reverseG (by linarith [htm.1])).deriv]
    exact reverseG_deriv_le_one htm
  have h1 : (t ^ 2 * (1 - Real.log t) - 1 - Real.log t) / (t ^ 2 - 1) ^ 2 * reverseG t ≤
      (t ^ 2 * (1 - Real.log t) - 1 - Real.log t) / (t ^ 2 - 1) ^ 2 * (25 / 2) := by
    nlinarith
  have h2 : omega2Factor t * (reverseGNumDeriv t / ((t - 1) ^ 2 * t)) ≤ omega2Factor t * 1 :=
    mul_le_mul_of_nonneg_left hg'_le (omega2Factor_pos htm.1).le
  have hcomb_eq : (t ^ 2 * (1 - Real.log t) - 1 - Real.log t) / (t ^ 2 - 1) ^ 2 * (25 / 2) +
      omega2Factor t * 1 = phi t / (2 * (t ^ 2 - 1) ^ 2) := by
    dsimp only [omega2Factor, phi]
    have ht2m1 : t ^ 2 - 1 ≠ 0 := by nlinarith [htm.1]
    field_simp [ht2m1]; ring
  have hfrac_nonpos : phi t / (2 * (t ^ 2 - 1) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (hphi_nonpos t htm) (by positivity)
  linarith

private lemma five_halves_lt_two_rpow_four_thirds : (5 / 2 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) := by
  rw [two_rpow_four_thirds_eq]
  linarith [two_rpow_one_third_gt]

/-- Monotonicity of `hvOmega2` on `[4 / 3, 2]` (Lemma 3). -/
theorem hvOmega2_monotoneOn : MonotoneOn hvOmega2 (Set.Icc (4 / 3 : ℝ) 2) := by
  intro s₁ hs₁ s₂ hs₂ h12
  rw [hvOmega2_eq_neg_mul (by linarith [hs₁.1]), hvOmega2_eq_neg_mul (by linarith [hs₂.1])]
  have ht1_mem : (2 : ℝ) ^ s₁ ∈ Set.Icc (5 / 2 : ℝ) 4 := by
    refine ⟨le_trans five_halves_lt_two_rpow_four_thirds.le
      (Real.rpow_le_rpow_of_exponent_le one_le_two hs₁.1), ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hs₁.2).trans (by norm_num)
  have ht2_mem : (2 : ℝ) ^ s₂ ∈ Set.Icc (5 / 2 : ℝ) 4 := by
    refine ⟨le_trans five_halves_lt_two_rpow_four_thirds.le
      (Real.rpow_le_rpow_of_exponent_le one_le_two hs₂.1), ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hs₂.2).trans (by norm_num)
  exact neg_le_neg (omega2Prod_antitoneOn ht1_mem ht2_mem
    (Real.rpow_le_rpow_of_exponent_le one_le_two h12))

/-! ### Section 3.1: Monotonicity of `hvF1`, Convexity of `hvOmega1` and `hvPhi1`, and Sign -/

/-- On `(0, 1 / 2]`, `hvF1 r p (rieszConjExp p)` is monotone for `p ∈ (2, 4)` (Section 3.1). -/
theorem hvF1_monotoneOn_gt_two {p : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4) :
    MonotoneOn (fun r ↦ hvF1 r p (rieszConjExp p)) (Set.Ioc (0 : ℝ) (1 / 2)) := by
  have hs_mem := rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2
  set s : ℝ := rieszConjExp p
  have hs_ne : s ≠ 0 := by linarith [hs_mem.1]
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2)) ?_ (fun r hr ↦ ?_) fun r hr ↦ ?_
  · intro r hr
    have hrpos : 0 < r := hr.1
    have hr1 : 0 < 1 + r := by linarith
    have hrs : 0 < (1 + r ^ s) / 2 := by positivity
    simp only [hvF1_def]
    have hpow1 : ContinuousAt (fun x : ℝ ↦ ((1 + x ^ s) / 2) ^ (p / s - 1)) r :=
      (((continuousAt_const.add (continuousAt_id.rpow continuousAt_const
        (Or.inl hrpos.ne'))).div_const 2).rpow continuousAt_const
        (Or.inl (by simp only [Pi.add_apply, id_eq]; exact hrs.ne')))
    have hpow2 : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (p - 1)) r :=
      (continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (by simp only [Pi.add_apply, id_eq]; linarith))
    have hfrac : ContinuousAt (fun x : ℝ ↦ (1 - x ^ s) / (2 * (1 - x))) r :=
      (continuousAt_const.sub (continuousAt_id.rpow continuousAt_const (Or.inl hrpos.ne'))).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by linarith [hr.2])
    exact (continuousAt_const.sub ((hpow1.div hpow2
      (Real.rpow_pos_of_pos hr1 _).ne').mul hfrac)).continuousWithinAt
  · have hrm := interior_subset hr
    exact (hasDerivAt_hvF1 p hs_ne
      ⟨hrm.1, by linarith [hrm.2]⟩).differentiableAt.differentiableWithinAt
  · have hrm := interior_subset hr
    have hrpos : 0 < r := hrm.1
    have hr1 : 0 < r + 1 := by linarith
    rw [(hasDerivAt_hvF1 p hs_ne ⟨hrpos, by linarith [hrm.2]⟩).deriv]
    have hk := hvF1F2Kernel_nonneg ⟨hp.1.le, hp.2.le⟩ ⟨hs_mem.1.le, hs_mem.2.le⟩
      ⟨hrpos.le, by linarith [hrm.2]⟩
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hk) (by positivity)

/-- Equivalence of `hvF1 (1 / 2) p s ≤ 0` with `hvPhi1 s ≤ 0` for `p ∈ (2, 4)`. -/
theorem hvF1_half_nonpos_iff_hvPhi1_nonpos {p s : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4)
    (hs : s = rieszConjExp p) :
    hvF1 (1 / 2) p s ≤ 0 ↔ hvPhi1 s ≤ 0 := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hs_mem := rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2
  rw [← hs] at hs_mem
  have hs_pos : 0 < s := by linarith [hs_mem.1]
  have hs1 : 0 < s - 1 := by linarith [hs_mem.1]
  have hps_inv : p = s / (s - 1) := by
    have hinv := rieszConjExp_involutive hp1.ne'
    rw [← hs, rieszConjExp_apply] at hinv; exact hinv.symm
  have hsp_rel : (s - 1) * (p - 1) = 1 := by rw [hs]; exact rieszConjExp_sub_one_mul hp1.ne'
  have hps_div : p / s = p - 1 := by
    rw [hs]; exact div_rieszConjExp_eq_sub_one (by linarith) hp1.ne'
  have hcos_eq : Real.cos (Real.pi / (2 * p)) = Real.sin (Real.pi / (2 * s)) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; rw [hps_inv]
    field_simp [hs1.ne', hs_pos.ne']
  have h2s_gt1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two hs_pos
  have h2s_pos : 0 < (2 : ℝ) ^ s := by positivity
  have h2sm1_pos : 0 < (2 : ℝ) ^ s - 1 := by linarith
  have h2sp1_pos : 0 < (2 : ℝ) ^ s + 1 := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hs_mem.1])
  let A : ℝ := 1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)
  let B : ℝ := ((1 + (1 / 2 : ℝ) ^ s) / 2) ^ (p / s - 1) / (1 + 1 / 2 : ℝ) ^ (p - 1) *
    ((1 - (1 / 2 : ℝ) ^ s) / (2 * (1 - 1 / 2 : ℝ)))
  have hA_pos : 0 < A := by dsimp [A]; rw [hcos_eq]; positivity
  have hB_pos : 0 < B := by
    dsimp [B]
    have : (1 / 2 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs_pos
    have h1m : 0 < 1 - (1 / 2 : ℝ) ^ s := by linarith
    positivity
  have hF1 : hvF1 (1 / 2) p s = A - B := by simp only [hvF1_apply]; rfl
  have hlog_eq : (s - 1) * (Real.log A - Real.log B) = hvPhi1 s := by
    have hlogA : Real.log A = -p * Real.log (2 * Real.sin (Real.pi / (2 * s))) := by
      dsimp [A]; rw [hcos_eq, one_div, Real.log_inv,
        ← Real.mul_rpow zero_le_two hsin_pos.le, Real.log_rpow (by positivity)]; ring
    have h1p_half : (1 + (1 / 2 : ℝ) ^ s) / 2 = (2 ^ s + 1) / 2 ^ (s + 1) := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one]
      field_simp [h2s_pos.ne']
    have h1m_half : (1 - (1 / 2 : ℝ) ^ s) / (2 * (1 - 1 / 2 : ℝ)) = (2 ^ s - 1) / 2 ^ s := by
      rw [show (2 : ℝ) * (1 - 1 / 2 : ℝ) = 1 by norm_num, div_one, one_div,
        Real.inv_rpow zero_le_two]
      field_simp [h2s_pos.ne']
    have hlogB : Real.log B =
        (p - 2) * (Real.log (2 ^ s + 1) - (s + 1) * Real.log 2) -
          (p - 1) * (Real.log 3 - Real.log 2) + (Real.log (2 ^ s - 1) - s * Real.log 2) := by
      dsimp [B]
      rw [hps_div, show p - 1 - 1 = p - 2 by ring, h1p_half, h1m_half,
        show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
        Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by positivity) (by positivity),
        Real.log_rpow zero_lt_two, Real.log_rpow zero_lt_two]
    have hsp_p : (s - 1) * p = s := by nlinarith
    have hsp_2 : (s - 1) * (p - 2) = 2 - s := by nlinarith
    rw [hlogA, hlogB, hvPhi1_apply, log_six_eq]
    linear_combination (-(Real.log (2 * Real.sin (Real.pi / (2 * s))) * hsp_p) -
      (Real.log (2 ^ s + 1) - (s + 1) * Real.log 2) * hsp_2 +
      (Real.log 3 - Real.log 2) * hsp_rel)
  rw [hF1, sub_nonpos, ← Real.log_le_log_iff hA_pos hB_pos, ← sub_nonpos]
  constructor
  · intro h
    rw [← hlog_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hs1.le h
  · intro h
    rw [← hlog_eq] at h
    exact nonpos_of_mul_nonpos_right h hs1

private lemma hvOmega1_pos {s : ℝ} (hs : 1 < s) : 0 < hvOmega1 s := by
  simp only [hvOmega1_apply]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  positivity

private def hvOmega1LogDeriv (s : ℝ) : ℝ :=
  -2 / s + 2 ^ s * Real.log 2 / (2 ^ s + 1) +
    Real.pi / s ^ 2 * (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))

private def hvOmega1LogDeriv2 (s : ℝ) : ℝ :=
  (2 * s ^ 2 * (2 ^ s * s ^ 2 * Real.log 2 ^ 2 + 2 * (2 ^ s + 1) ^ 2) / (2 ^ s + 1) ^ 2 +
    Real.pi * (Real.pi - 2 * s * Real.sin (Real.pi / s)) *
      (Real.sin (Real.pi / (2 * s)))⁻¹ ^ 2) / (2 * s ^ 4)

private lemma hasDerivAt_log_hvOmega1 {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun x ↦ Real.log (hvOmega1 x)) (hvOmega1LogDeriv s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h2s_pos : 0 < (2 : ℝ) ^ s + 1 := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.pi ^ 2 / 4) - 2 * Real.log x) (-2 / s) s := by
    refine (((Real.hasDerivAt_log hs0).const_mul 2).const_sub _).congr_deriv ?_; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 ^ x + 1)) (2 ^ s * Real.log 2 / (2 ^ s + 1)) s :=
    ((hasDerivAt_two_rpow s).add_const 1).log h2s_pos.ne'
  have hsin_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / (2 * x)))
      (Real.cos (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (Real.pi / (2 * s))).comp s (hasDerivAt_pi_div_two_mul hs0)
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log (Real.sin (Real.pi / (2 * x))))
      (2 * (Real.cos (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2)) /
        Real.sin (Real.pi / (2 * s)))) s :=
    (hsin_d.log hsin_pos.ne').const_mul 2
  have hcomb := (h1.add h2).sub h3
  refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx1 : 1 < x := hx
    have hx_pos : 0 < x := by linarith
    have hsin_x : 0 < Real.sin (Real.pi / (2 * x)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hx1])
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [hvOmega1_apply, show Real.pi ^ 2 / (4 * x ^ 2) * (2 ^ x + 1) *
        (Real.sin (Real.pi / (2 * x)))⁻¹ ^ 2 =
        (Real.pi ^ 2 / 4 * (2 ^ x + 1)) / (x ^ 2 * Real.sin (Real.pi / (2 * x)) ^ 2) by ring,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (pow_pos hx_pos 2).ne' (pow_pos hsin_x 2).ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  · dsimp only [hvOmega1LogDeriv]; ring

private lemma hasDerivAt_hvOmega1LogDeriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvOmega1LogDeriv (hvOmega1LogDeriv2 s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h2sp1_pos : 0 < (2 : ℝ) ^ s + 1 := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have h1 : HasDerivAt (fun x : ℝ ↦ -2 / x) (2 / s ^ 2) s := by
    refine ((hasDerivAt_const s (-2 : ℝ)).div (hasDerivAt_id s) hs0).congr_deriv ?_
    dsimp only [id_eq]; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 ^ x * Real.log 2 / (2 ^ x + 1))
      (2 ^ s * Real.log 2 ^ 2 / (2 ^ s + 1) ^ 2) s := by
    have ha := (hasDerivAt_two_rpow s).mul_const (Real.log 2)
    have hb := (hasDerivAt_two_rpow s).add_const 1
    refine (ha.div hb h2sp1_pos.ne').congr_deriv ?_; ring
  have hpi_d := hasDerivAt_pi_div_two_mul hs0
  have hsin_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / (2 * x)))
      (Real.cos (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (Real.pi / (2 * s))).comp s hpi_d
  have hcos_d : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi / (2 * x)))
      (-Real.sin (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (Real.pi / (2 * s))).comp s hpi_d
  have hcot : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi / (2 * x)) / Real.sin (Real.pi / (2 * x)))
      (Real.pi / (2 * s ^ 2 * Real.sin (Real.pi / (2 * s)) ^ 2)) s := by
    refine (hcos_d.div hsin_d hsin_pos.ne').congr_deriv ?_
    have hsc := Real.cos_sq_add_sin_sq (Real.pi / (2 * s))
    field_simp [hs0, hsin_pos.ne']
    nlinarith [Real.pi_pos]
  have hpi_s2 : HasDerivAt (fun x : ℝ ↦ Real.pi / x ^ 2) (-2 * Real.pi / s ^ 3) s := by
    refine ((hasDerivAt_const s Real.pi).div
      (hasDerivAt_pow 2 s) (pow_pos (by linarith) 2).ne').congr_deriv ?_
    field_simp [hs0]; ring
  have h3 := hpi_s2.mul hcot
  refine ((h1.add h2).add h3).congr_deriv ?_
  dsimp only [hvOmega1LogDeriv2, Pi.div_apply]
  have h2sc : 2 * Real.sin (Real.pi / (2 * s)) * Real.cos (Real.pi / (2 * s)) =
      Real.sin (Real.pi / s) := by
    rw [← Real.sin_two_mul, show 2 * (Real.pi / (2 * s)) = Real.pi / s by field_simp [hs0]]
  field_simp [hs0, h2sp1_pos.ne', hsin_pos.ne']
  rw [← h2sc]
  ring

private lemma hvOmega1LogDeriv2_nonneg {s : ℝ} (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2) :
    0 ≤ hvOmega1LogDeriv2 s := by
  dsimp only [hvOmega1LogDeriv2]
  have hs_pos : 0 < s := by linarith [hs.1]
  have h2sp1_ne : (2 : ℝ) ^ s + 1 ≠ 0 := by positivity
  have hpart1 : 7 < 2 * s ^ 2 * (2 ^ s * s ^ 2 * Real.log 2 ^ 2 + 2 * (2 ^ s + 1) ^ 2) /
      (2 ^ s + 1) ^ 2 := by
    have hsplit : 2 * s ^ 2 * (2 ^ s * s ^ 2 * Real.log 2 ^ 2 + 2 * (2 ^ s + 1) ^ 2) /
        (2 ^ s + 1) ^ 2 =
        2 * s ^ 4 * 2 ^ s * Real.log 2 ^ 2 / (2 ^ s + 1) ^ 2 + 4 * s ^ 2 := by
      field_simp [h2sp1_ne]; ring
    rw [hsplit]
    have hnonneg : 0 ≤ 2 * s ^ 4 * 2 ^ s * Real.log 2 ^ 2 / (2 ^ s + 1) ^ 2 := by positivity
    have h7 : 7 < 4 * s ^ 2 := by nlinarith [hs.1]
    linarith
  have hpart2 : -6 ≤ Real.pi * (Real.pi - 2 * s * Real.sin (Real.pi / s)) *
      (Real.sin (Real.pi / (2 * s)))⁻¹ ^ 2 := by
    by_cases hsign : 0 ≤ Real.pi - 2 * s * Real.sin (Real.pi / s)
    · exact le_trans (by norm_num) (mul_nonneg (mul_nonneg Real.pi_pos.le hsign) (sq_nonneg _))
    · have hlt : Real.pi - 2 * s * Real.sin (Real.pi / s) < 0 := lt_of_not_ge hsign
      have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (Real.pi / (2 * s)) := by
        rw [← Real.sin_pi_div_four]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [show 0 < Real.pi / (2 * s) by positivity, Real.pi_pos],
            by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos, hs.1]⟩
          (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_pos, hs.2])
      have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
        lt_of_lt_of_le (by positivity) hsin_ge
      have hinv_sq : (Real.sin (Real.pi / (2 * s)))⁻¹ ^ 2 ≤ 2 := by
        have hsin_sq : 1 / 2 ≤ Real.sin (Real.pi / (2 * s)) ^ 2 := by
          have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
            rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
          nlinarith [pow_le_pow_left₀ (by positivity) hsin_ge 2]
        rw [inv_pow, inv_le_comm₀ (pow_pos hsin_pos 2) (by norm_num)]
        linarith
      have hsin_le1 : 2 * s * Real.sin (Real.pi / s) ≤ 4 := by
        have := Real.sin_le_one (Real.pi / s)
        nlinarith [hs.2]
      have hneg_prod : 2 * Real.pi * (Real.pi - 4) ≤
          Real.pi * (Real.pi - 2 * s * Real.sin (Real.pi / s)) *
            (Real.sin (Real.pi / (2 * s)))⁻¹ ^ 2 := by
        have h1 : (Real.pi - 4) * 2 ≤
            (Real.pi - 2 * s * Real.sin (Real.pi / s)) *
              (Real.sin (Real.pi / (2 * s)))⁻¹ ^ 2 := by
          nlinarith [sq_nonneg (Real.sin (Real.pi / (2 * s)))⁻¹]
        nlinarith [Real.pi_pos]
      have hpi_bd : -6 ≤ 2 * Real.pi * (Real.pi - 4) := by
        nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
      linarith
  exact div_nonneg (by linarith) (by positivity)

/-- Log-convexity of `hvOmega1` on `[4 / 3, 2]` (Section 3.1). -/
theorem hvOmega1_log_convexOn :
    ConvexOn ℝ (Set.Icc (4 / 3 : ℝ) 2) (fun s ↦ Real.log (hvOmega1 s)) := by
  have hd2 : ∀ s ∈ interior (Set.Icc (4 / 3 : ℝ) 2),
      HasDerivAt (deriv (fun x ↦ Real.log (hvOmega1 x))) (hvOmega1LogDeriv2 s) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    refine (hasDerivAt_hvOmega1LogDeriv (by linarith [hs.1])).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact (hasDerivAt_log_hvOmega1 (by linarith [hx.1])).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
    (fun s hs ↦ (hasDerivAt_log_hvOmega1 (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_log_hvOmega1
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  change 0 ≤ deriv (deriv (fun x ↦ Real.log (hvOmega1 x))) s
  rw [(hd2 s hs).deriv]
  exact hvOmega1LogDeriv2_nonneg (interior_subset hs)

/-- Convexity of `hvOmega1` on `[4 / 3, 2]` (Section 3.1). -/
theorem hvOmega1_convexOn : ConvexOn ℝ (Set.Icc (4 / 3 : ℝ) 2) hvOmega1 := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy_mem : a • x + b • y ∈ Set.Icc (4 / 3 : ℝ) 2 := (convex_Icc _ _) hx hy ha hb hab
  have hlog := hvOmega1_log_convexOn.2 hx hy ha hb hab
  have hexp_le := Real.exp_le_exp.mpr hlog
  have hexp_conv := _root_.convexOn_exp.2 (Set.mem_univ (Real.log (hvOmega1 x)))
    (Set.mem_univ (Real.log (hvOmega1 y))) ha hb hab
  dsimp only at hexp_le hexp_conv
  simp only [smul_eq_mul] at hxy_mem hexp_le hexp_conv ⊢
  rw [Real.exp_log (hvOmega1_pos (by linarith [hxy_mem.1]))] at hexp_le
  rw [Real.exp_log (hvOmega1_pos (by linarith [hx.1])),
    Real.exp_log (hvOmega1_pos (by linarith [hy.1]))] at hexp_conv
  exact le_trans hexp_le hexp_conv

private lemma hasDerivAt_hvOmega1 {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvOmega1 (hvOmega1 s * hvOmega1LogDeriv s) s := by
  have hd := (hasDerivAt_log_hvOmega1 hs).exp
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    exact (Real.exp_log (hvOmega1_pos hx)).symm
  · rw [Real.exp_log (hvOmega1_pos hs), mul_comm]

/-- `hvOmega1` is antitone on `[4 / 3, 3 / 2]` (Section 3.1). -/
theorem hvOmega1_antitoneOn : AntitoneOn hvOmega1 (Set.Icc (4 / 3 : ℝ) (3 / 2)) := by
  have hderiv_mono : MonotoneOn (deriv (fun s ↦ Real.log (hvOmega1 s))) (Set.Icc (4 / 3 : ℝ) 2) :=
    hvOmega1_log_convexOn.monotoneOn_deriv
      fun s hs ↦ (hasDerivAt_log_hvOmega1 (by linarith [hs.1])).differentiableAt
  have h32_neg : hvOmega1LogDeriv (3 / 2) ≤ 0 := by
    have hval : hvOmega1LogDeriv (3 / 2) =
        -4 / 3 + 4 * Real.pi / (9 * Real.sqrt 3) +
          2 * Real.sqrt 2 * Real.log 2 / (2 * Real.sqrt 2 + 1) := by
      simp only [hvOmega1LogDeriv]
      rw [two_rpow_three_halves_eq, show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      have h2sp1_ne : 2 * Real.sqrt 2 + 1 ≠ 0 := by positivity
      have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h2sp1_ne, h3_ne]; ring
    have hrat : Real.sqrt 2 / (2 * Real.sqrt 2 + 1) = (4 - Real.sqrt 2) / 7 := by
      have h2sp1_ne : 2 * Real.sqrt 2 + 1 ≠ 0 := by positivity
      field_simp [h2sp1_ne]
      nlinarith [Real.sq_sqrt zero_le_two]
    have hpi_term : 4 * Real.pi / (9 * Real.sqrt 3) < 0.8062 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_d4, sqrt3_gt]
    have hlog_term : 2 * Real.sqrt 2 * Real.log 2 / (2 * Real.sqrt 2 + 1) < 0.5122 := by
      rw [show 2 * Real.sqrt 2 * Real.log 2 / (2 * Real.sqrt 2 + 1) =
        2 * (Real.sqrt 2 / (2 * Real.sqrt 2 + 1)) * Real.log 2 by ring, hrat]
      nlinarith [sqrt2_gt, sqrt2_lt, Real.log_two_lt_d9, Real.log_two_gt_d9]
    linarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s hs ↦ (hasDerivAt_hvOmega1 (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_hvOmega1
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  have hsm := interior_subset hs
  rw [(hasDerivAt_hvOmega1 (by linarith [hsm.1])).deriv]
  have hle_log_d : hvOmega1LogDeriv s ≤ hvOmega1LogDeriv (3 / 2) := by
    have h := hderiv_mono ⟨hsm.1, by linarith [hsm.2]⟩ ⟨by norm_num, by norm_num⟩ hsm.2
    rwa [(hasDerivAt_log_hvOmega1 (by linarith [hsm.1])).deriv,
      (hasDerivAt_log_hvOmega1 (by norm_num : (1 : ℝ) < 3 / 2)).deriv] at h
  exact mul_nonpos_of_nonneg_of_nonpos (hvOmega1_pos (by linarith [hsm.1])).le
    (le_trans hle_log_d h32_neg)

private lemma hvOmega2_eq_neg_ratio {s : ℝ} (hs : 0 < s) :
    hvOmega2 s =
      -(2 ^ s * (2 ^ s + 1) * s * Real.log 2 *
        ((2 ^ s) ^ 2 * (4 + (3 - 2 * s) * Real.log 2) - 2 * 2 ^ s * Real.log 2 +
          (3 - 2 * s) * Real.log 2 - 4)) /
        ((2 ^ s) ^ 2 - 1) ^ 2 := by
  simp only [hvOmega2_apply]
  have h4sp1 : (4 : ℝ) ^ (s + 1) = 4 * ((2 : ℝ) ^ s) ^ 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, four_rpow_eq_sq]; ring
  have h2s_gt1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two hs
  have ht2m1 : ((2 : ℝ) ^ s) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [h4sp1, four_rpow_eq_sq, two_rpow_add_one, two_rpow_two_mul_add_one,
    log_four_eq, log_eight_eq]
  field_simp [ht2m1]; ring

private lemma hvOmega1_three_halves_eq :
    hvOmega1 (3 / 2) = 4 / 27 * (2 * Real.sqrt 2 + 1) * Real.pi ^ 2 := by
  simp only [hvOmega1_apply]
  rw [two_rpow_three_halves_eq, show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring,
    Real.sin_pi_div_three]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3_ne]; rw [hsq3]; ring

private lemma hvOmega2_ge_of_bounds {s a b M : ℝ}
    (hs0 : 0 < s) (hs32 : s ≤ 3 / 2) (ha : 2 < a)
    (ht_lo : a ≤ (2 : ℝ) ^ s) (ht_hi : (2 : ℝ) ^ s ≤ b) (hM0 : 0 ≤ M)
    (hpos : 0 ≤ 4 * a ^ 2 - 2 * b * 0.6931471808 - 4)
    (hM : b * (b + 1) * s * 0.6931471808 *
      (b ^ 2 * (4 + (3 - 2 * s) * 0.6931471808) - 2 * a * 0.6931471803 +
        (3 - 2 * s) * 0.6931471808 - 4) ≤ M * (a ^ 2 - 1) ^ 2) :
    -M ≤ hvOmega2 s := by
  rw [hvOmega2_eq_neg_ratio hs0]
  set t : ℝ := (2 : ℝ) ^ s
  have ht0 : 0 ≤ t := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hden_pos : 0 < (t ^ 2 - 1) ^ 2 := pow_pos (by nlinarith) 2
  rw [neg_div, neg_le_neg_iff, div_le_iff₀ hden_pos]
  have hs32' : 0 ≤ 3 - 2 * s := by linarith
  have hl : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hu : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hlog_pos : 0 ≤ Real.log 2 := by linarith
  have h1 : t * (t + 1) * s * Real.log 2 ≤ b * (b + 1) * s * 0.6931471808 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hs0.le) hu hlog_pos (by positivity)
  have h2 : t ^ 2 * (4 + (3 - 2 * s) * Real.log 2) - 2 * t * Real.log 2 +
      (3 - 2 * s) * Real.log 2 - 4 ≤
      b ^ 2 * (4 + (3 - 2 * s) * 0.6931471808) - 2 * a * 0.6931471803 +
        (3 - 2 * s) * 0.6931471808 - 4 := by
    have ht1 : t ^ 2 * (4 + (3 - 2 * s) * Real.log 2) ≤
        b ^ 2 * (4 + (3 - 2 * s) * 0.6931471808) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by nlinarith) (by positivity)
    have ht2 : a * 0.6931471803 ≤ t * Real.log 2 := mul_le_mul ht_lo hl (by norm_num) ht0
    have ht3 : (3 - 2 * s) * Real.log 2 ≤ (3 - 2 * s) * 0.6931471808 :=
      mul_le_mul_of_nonneg_left hu hs32'
    linarith
  have h2_nonneg : 0 ≤ t ^ 2 * (4 + (3 - 2 * s) * Real.log 2) - 2 * t * Real.log 2 +
      (3 - 2 * s) * Real.log 2 - 4 := by
    have h4t : 4 * a ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have htu : t * Real.log 2 ≤ b * 0.6931471808 := mul_le_mul ht_hi hu hlog_pos hb0
    have hr1 : 0 ≤ t ^ 2 * ((3 - 2 * s) * Real.log 2) :=
      mul_nonneg (sq_nonneg t) (mul_nonneg hs32' hlog_pos)
    have hr2 : 0 ≤ (3 - 2 * s) * Real.log 2 := mul_nonneg hs32' hlog_pos
    linarith
  have hprod := mul_le_mul h1 h2 h2_nonneg (by positivity)
  have hden_lb : (a ^ 2 - 1) ^ 2 ≤ (t ^ 2 - 1) ^ 2 := by
    have hsq : a ^ 2 - 1 ≤ t ^ 2 - 1 := by nlinarith
    have ha1 : 0 ≤ a ^ 2 - 1 := by nlinarith
    nlinarith
  have hden_mul : M * (a ^ 2 - 1) ^ 2 ≤ M * (t ^ 2 - 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hden_lb hM0
  linarith

/-- Endpoint check `hvOmega1 (7 / 5) + hvOmega2 (4 / 3) ≥ 0` on `[4 / 3, 7 / 5]`. -/
theorem hvOmega1_seven_fifths_add_hvOmega2_four_thirds_nonneg :
    0 ≤ hvOmega1 (7 / 5) + hvOmega2 (4 / 3) := by
  have hw1 : 5.642 ≤ hvOmega1 (7 / 5) := by
    simp only [hvOmega1_apply]
    have hsin_eq : Real.sin (Real.pi / (2 * (7 / 5 : ℝ))) = Real.cos (Real.pi / 7) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    have hcos_pos : 0 < Real.cos (Real.pi / 7) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_ub : Real.cos (Real.pi / 7) ≤ 0.901 := by
      have htay := cos_le_taylor4 (show 0 ≤ Real.pi / 7 by positivity)
      have hsq : (3.1415 / 7 : ℝ) ^ 2 ≤ (Real.pi / 7) ^ 2 := by nlinarith [Real.pi_gt_d4]
      have hq4 : (Real.pi / 7) ^ 4 ≤ (3.1416 / 7 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) 4
      linarith [show 1 - (3.1415 / 7 : ℝ) ^ 2 / 2 + (3.1416 / 7 : ℝ) ^ 4 / 24 ≤ 0.901 by norm_num]
    have hinv_sq : 1 / (0.901 : ℝ) ^ 2 ≤ (Real.sin (Real.pi / (2 * (7 / 5 : ℝ))))⁻¹ ^ 2 := by
      rw [hsin_eq, inv_pow, one_div, inv_le_inv₀ (by norm_num) (pow_pos hcos_pos 2)]
      nlinarith
    have hb_sq : 2 * (1.1486 : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (7 / 5 : ℝ) + 1 := by
      rw [two_rpow_seven_fifths_eq]; nlinarith [two_rpow_one_fifth_gt]
    have hnum_lb : 5.642 * (0.901 : ℝ) ^ 2 ≤
        Real.pi ^ 2 / (4 * (7 / 5) ^ 2) * ((2 : ℝ) ^ (7 / 5 : ℝ) + 1) := by
      have hpi_sq : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
      have hprod := mul_le_mul (div_le_div_of_nonneg_right (c := 4 * (7 / 5) ^ 2) hpi_sq
        (by norm_num)) hb_sq (by norm_num) (by positivity)
      linarith [show 5.642 * (0.901 : ℝ) ^ 2 ≤
        (3.1415 : ℝ) ^ 2 / (4 * (7 / 5) ^ 2) * (2 * (1.1486 : ℝ) ^ 2 + 1) by norm_num]
    have hbase_pos : 0 ≤ Real.pi ^ 2 / (4 * (7 / 5) ^ 2) * ((2 : ℝ) ^ (7 / 5 : ℝ) + 1) := by
      positivity
    have hmul := mul_le_mul hnum_lb hinv_sq (by norm_num) hbase_pos
    linarith [show 5.642 * (0.901 : ℝ) ^ 2 * (1 / (0.901 : ℝ) ^ 2) = 5.642 by norm_num]
  have hw2 : -5.618 ≤ hvOmega2 (4 / 3) := by
    refine hvOmega2_ge_of_bounds (a := 2.5198) (b := 2.52) (by norm_num) (by norm_num)
      (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · rw [two_rpow_four_thirds_eq]; linarith [two_rpow_one_third_gt]
    · rw [two_rpow_four_thirds_eq]; linarith [two_rpow_one_third_lt]
  linarith

/-- Endpoint check `hvOmega1 (3 / 2) + hvOmega2 (7 / 5) ≥ 0` on `[7 / 5, 3 / 2]`. -/
theorem hvOmega1_three_halves_add_hvOmega2_seven_fifths_nonneg :
    0 ≤ hvOmega1 (3 / 2) + hvOmega2 (7 / 5) := by
  have hw1 : 5.597 ≤ hvOmega1 (3 / 2) := by
    rw [hvOmega1_three_halves_eq]
    nlinarith [Real.pi_gt_d4, sqrt2_gt]
  have hw2 : -5.586 ≤ hvOmega2 (7 / 5) := by
    refine hvOmega2_ge_of_bounds (a := 2 * 1.1486 ^ 2) (b := 2 * 1.1487 ^ 2)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · rw [two_rpow_seven_fifths_eq]; nlinarith [two_rpow_one_fifth_gt]
    · rw [two_rpow_seven_fifths_eq]; nlinarith [two_rpow_one_fifth_gt, two_rpow_one_fifth_lt]
  linarith

private lemma hvOmega1_add_hvOmega2_nonneg_of_mem_three_halves_two
    {s : ℝ} (hs : s ∈ Set.Icc (3 / 2 : ℝ) 2) :
    0 ≤ hvOmega1 s + hvOmega2 s := by
  have hderiv_mono : MonotoneOn (deriv hvOmega1) (Set.Icc (4 / 3 : ℝ) 2) :=
    hvOmega1_convexOn.monotoneOn_deriv
      fun x hx ↦ (hasDerivAt_hvOmega1 (by linarith [hx.1])).differentiableAt
  have htan : hvOmega1 (3 / 2) + deriv hvOmega1 (3 / 2) * (s - 3 / 2) ≤ hvOmega1 s := by
    let g : ℝ → ℝ := fun x ↦ hvOmega1 x - deriv hvOmega1 (3 / 2) * (x - 3 / 2)
    have hd : ∀ x : ℝ, 1 < x → HasDerivAt g (deriv hvOmega1 x - deriv hvOmega1 (3 / 2)) x :=
      fun x hx ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ deriv hvOmega1 (3 / 2) * (y - 3 / 2))
            (deriv hvOmega1 (3 / 2)) x := by
          simpa using ((hasDerivAt_id x).sub_const (3 / 2 : ℝ)).const_mul (deriv hvOmega1 (3 / 2))
        have hd_x := hasDerivAt_hvOmega1 hx
        rw [← hd_x.deriv] at hd_x
        exact hd_x.sub hlin
    have hg_mono : MonotoneOn g (Set.Icc (3 / 2 : ℝ) 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx ↦ (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd x
          (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      have hxm := interior_subset hx
      rw [(hd x (by linarith [hxm.1])).deriv]
      exact sub_nonneg.mpr
        (hderiv_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hxm.1], hxm.2⟩ hxm.1)
    have hg32 := hg_mono ⟨le_rfl, by norm_num⟩ hs hs.1
    dsimp only [g] at hg32
    linarith
  have hd1_32 : deriv hvOmega1 (3 / 2) =
      8 * Real.pi ^ 2 / 729 *
        (2 * Real.pi * (Real.sqrt 3 + 2 * Real.sqrt 6) +
          9 * (-4 * Real.sqrt 2 - 2 + Real.sqrt 2 * Real.log 8)) := by
    rw [(hasDerivAt_hvOmega1 (by norm_num : (1 : ℝ) < 3 / 2)).deriv, hvOmega1_three_halves_eq]
    simp only [hvOmega1LogDeriv]
    rw [two_rpow_three_halves_eq, show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring,
      Real.cos_pi_div_three, Real.sin_pi_div_three, log_eight_eq]
    have hsqrt23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul zero_le_two 3]; norm_num
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2sp1_ne : 2 * Real.sqrt 2 + 1 ≠ 0 := by positivity
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h2sp1_ne, h3_ne]
    rw [← hsqrt23]; ring_nf; rw [hsq3]; ring
  have hd1_neg : deriv hvOmega1 (3 / 2) ≤ 0 := by
    rw [hd1_32, log_eight_eq]
    have hbrack : 2 * Real.pi * (Real.sqrt 3 + 2 * Real.sqrt 6) +
        9 * (-4 * Real.sqrt 2 - 2 + Real.sqrt 2 * (3 * Real.log 2)) ≤ 0 := by
      have h1 : 2 * Real.pi * (Real.sqrt 3 + 2 * Real.sqrt 6) <
          2 * 3.1416 * (1.7321 + 2 * 2.4495) := by
        nlinarith [Real.pi_lt_d4, sqrt3_lt, sqrt6_lt, sqrt3_gt, sqrt6_gt]
      have h2 : 9 * (-4 * Real.sqrt 2 - 2 + Real.sqrt 2 * (3 * Real.log 2)) <
          9 * (-4 * 1.4142 - 2 + 1.4143 * (3 * 0.6931471808)) := by
        nlinarith [sqrt2_gt, sqrt2_lt, Real.log_two_lt_d9]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbrack
  have htan_at_two : 5.555 ≤ hvOmega1 (3 / 2) + deriv hvOmega1 (3 / 2) * (2 - 3 / 2) := by
    have hval : hvOmega1 (3 / 2) + deriv hvOmega1 (3 / 2) * (2 - 3 / 2) =
        4 / 729 * Real.pi ^ 2 *
          (18 * Real.sqrt 2 + 2 * Real.pi * Real.sqrt 3 + 4 * Real.pi * Real.sqrt 6 +
            9 + 9 * Real.sqrt 2 * Real.log 8) := by
      rw [hvOmega1_three_halves_eq, hd1_32]; ring
    rw [hval, log_eight_eq]
    have hinner : 18 * 1.4142 + 2 * 3.1415 * 1.732 + 4 * 3.1415 * 2.4494 + 9 +
        9 * 1.4142 * (3 * 0.6931471803) ≤
        18 * Real.sqrt 2 + 2 * Real.pi * Real.sqrt 3 + 4 * Real.pi * Real.sqrt 6 +
          9 + 9 * Real.sqrt 2 * (3 * Real.log 2) := by
      nlinarith [Real.pi_gt_d4, sqrt2_gt, sqrt3_gt, sqrt6_gt, Real.log_two_gt_d9]
    have hpi_sq : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
    nlinarith
  have hw1_lb : 5.555 ≤ hvOmega1 s := by
    have hstep : hvOmega1 (3 / 2) + deriv hvOmega1 (3 / 2) * (2 - 3 / 2) ≤
        hvOmega1 (3 / 2) + deriv hvOmega1 (3 / 2) * (s - 3 / 2) := by
      nlinarith [hs.2, hd1_neg]
    linarith
  have hw2_32 : -5.534 ≤ hvOmega2 (3 / 2) := by
    rw [hvOmega2_eq_neg_ratio (by norm_num), two_rpow_three_halves_eq]
    have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt zero_le_two]
    rw [hsq2]
    have hid : -(2 * Real.sqrt 2 * (2 * Real.sqrt 2 + 1) * (3 / 2) * Real.log 2 *
        (8 * (4 + (3 - 2 * (3 / 2 : ℝ)) * Real.log 2) - 2 * (2 * Real.sqrt 2) * Real.log 2 +
          (3 - 2 * (3 / 2 : ℝ)) * Real.log 2 - 4)) / (8 - 1) ^ 2 =
        -(3 * Real.sqrt 2 * (2 * Real.sqrt 2 + 1) * Real.log 2 *
          (28 - 4 * Real.sqrt 2 * Real.log 2) / 49) := by ring
    rw [hid]
    have h1 : 3 * Real.sqrt 2 * (2 * Real.sqrt 2 + 1) * Real.log 2 ≤
        3 * 1.4143 * (2 * 1.4143 + 1) * 0.6931471808 := by
      nlinarith [sqrt2_lt, sqrt2_gt, Real.log_two_lt_d9, Real.log_two_gt_d9]
    have h2 : 28 - 4 * Real.sqrt 2 * Real.log 2 ≤ 28 - 4 * 1.4142 * 0.6931471803 := by
      nlinarith [sqrt2_gt, Real.log_two_gt_d9]
    nlinarith [sqrt2_gt, Real.log_two_gt_d9]
  have hw2_lb : -5.534 ≤ hvOmega2 s :=
    le_trans hw2_32
      (hvOmega2_monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], hs.2⟩ hs.1)
  linarith

/-- Nonnegativity of `hvOmega1 s + hvOmega2 s` on `[4 / 3, 2]` (Section 3.1). -/
theorem hvOmega1_add_hvOmega2_nonneg {s : ℝ} (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2) :
    0 ≤ hvOmega1 s + hvOmega2 s := by
  by_cases h1 : s ≤ 7 / 5
  · have hw1 := hvOmega1_antitoneOn ⟨hs.1, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1
    have hw2 := hvOmega2_monotoneOn ⟨le_rfl, by norm_num⟩ hs hs.1
    linarith [hvOmega1_seven_fifths_add_hvOmega2_four_thirds_nonneg]
  · by_cases h2 : s ≤ 3 / 2
    · have h75 : 7 / 5 ≤ s := le_of_not_ge h1
      have hw1 := hvOmega1_antitoneOn ⟨hs.1, h2⟩ ⟨by norm_num, le_rfl⟩ h2
      have hw2 := hvOmega2_monotoneOn ⟨by norm_num, by norm_num⟩ hs h75
      linarith [hvOmega1_three_halves_add_hvOmega2_seven_fifths_nonneg]
    · exact hvOmega1_add_hvOmega2_nonneg_of_mem_three_halves_two ⟨le_of_not_ge h2, hs.2⟩

/-- Convexity of `hvPhi1` on `[4 / 3, 2]` (Section 3.1). -/
theorem hvPhi1_convexOn : ConvexOn ℝ (Set.Icc (4 / 3 : ℝ) 2) hvPhi1 := by
  have hd1 : ∀ s : ℝ, 1 < s →
      HasDerivAt hvPhi1
        (-Real.log (2 ^ s - 1) - (s - 1) * (2 ^ s * Real.log 2) / (2 ^ s - 1) +
          (Real.log (2 ^ s + 1) + (s - 2) * (2 ^ s * Real.log 2) / (2 ^ s + 1)) -
          (Real.log (2 * Real.sin (Real.pi / (2 * s))) -
            Real.pi / (2 * s) *
              (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))))) s :=
    fun s hs ↦ by
      have hs_pos : 0 < s := by linarith
      have h2s_gt1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two hs_pos
      have h2sm1 : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
      have h2sp1 : (2 : ℝ) ^ s + 1 ≠ 0 := by linarith
      have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
      have h2_d := hasDerivAt_two_rpow s
      have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (2 ^ x - 1))
          (2 ^ s * Real.log 2 / (2 ^ s - 1)) s := (h2_d.sub_const 1).log h2sm1
      have hlog2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 ^ x + 1))
          (2 ^ s * Real.log 2 / (2 ^ s + 1)) s := (h2_d.add_const 1).log h2sp1
      have hsin_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / (2 * x)))
          (Real.cos (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sin (Real.pi / (2 * s))).comp s (hasDerivAt_pi_div_two_mul hs_pos.ne')
      have hlog3 : HasDerivAt (fun x : ℝ ↦ Real.log (2 * Real.sin (Real.pi / (2 * x))))
          ((-Real.pi / (2 * s ^ 2)) *
            (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))) s :=
        ((hsin_d.const_mul 2).log (by positivity)).congr_deriv (by ring)
      have hcomb := ((((hasDerivAt_id s).sub_const 1).neg.mul hlog1).add
        (((hasDerivAt_id s).sub_const 2).mul hlog2)).sub ((hasDerivAt_id s).mul hlog3)
        |>.add_const (Real.log 6)
      refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, id_eq, hvPhi1_apply]
      · simp only [Pi.neg_apply, id_eq]
        field_simp [hs_pos.ne', h2sm1, h2sp1, hsin_pos.ne']; ring
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
    (fun s hs ↦ (hd1 s (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd1 s
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hasDerivAt_deriv_hvPhi1
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  have hsm := interior_subset hs
  change 0 ≤ deriv (deriv hvPhi1) s
  rw [(hasDerivAt_deriv_hvPhi1 (by linarith [hsm.1])).deriv]
  exact div_nonneg (hvOmega1_add_hvOmega2_nonneg hsm)
    (mul_nonneg (by positivity) (by linarith [hsm.1]))

/-- Endpoint inequality `hvPhi1 (4 / 3) < 0` (Section 3.1). -/
theorem hvPhi1_four_thirds_neg : hvPhi1 (4 / 3) < 0 := by
  simp only [hvPhi1_apply]
  set c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hc_gt : 1.2599 < c := two_rpow_one_third_gt
  have hc_m1 : 0 < 2 * c - 1 := by linarith
  have h243 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * c := two_rpow_four_thirds_eq
  have hsin_sq : (2 * Real.sin (Real.pi / (2 * (4 / 3 : ℝ)))) ^ 2 = 2 + Real.sqrt 2 := by
    rw [show Real.pi / (2 * (4 / 3 : ℝ)) = Real.pi / 2 - Real.pi / 8 by ring,
      Real.sin_pi_div_two_sub]
    have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
      have h := Real.sin_sq_add_cos_sq (Real.pi / 8)
      rw [Real.sin_pi_div_eight, div_pow, Real.sq_sqrt (by linarith [sqrt2_lt])] at h
      linarith
    linarith [show (2 * Real.cos (Real.pi / 8)) ^ 2 = 4 * Real.cos (Real.pi / 8) ^ 2 by ring]
  have hsin_pos : 0 < 2 * Real.sin (Real.pi / (2 * (4 / 3 : ℝ))) := by
    have := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / (2 * (4 / 3 : ℝ)) by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
    positivity
  have hlog_trig : 4 * Real.log (2 * Real.sin (Real.pi / (2 * (4 / 3 : ℝ)))) =
      2 * Real.log (2 + Real.sqrt 2) := by
    rw [show (4 : ℝ) * Real.log (2 * Real.sin (Real.pi / (2 * (4 / 3 : ℝ)))) =
        2 * (((2 : ℕ) : ℝ) * Real.log (2 * Real.sin (Real.pi / (2 * (4 / 3 : ℝ))))) by
      norm_num; ring, ← Real.log_pow, hsin_sq]
  have hmul3 : 3 * (-(4 / 3 - 1) * Real.log (2 ^ (4 / 3 : ℝ) - 1) +
      (4 / 3 - 2) * Real.log (2 ^ (4 / 3 : ℝ) + 1) -
      4 / 3 * Real.log (2 * Real.sin (Real.pi / (2 * (4 / 3 : ℝ)))) + Real.log 6) =
      Real.log 216 - Real.log ((2 * c - 1) * (2 * c + 1) ^ 2 * (2 + Real.sqrt 2) ^ 2) := by
    have hsplit : 3 * (-(4 / 3 - 1) * Real.log (2 ^ (4 / 3 : ℝ) - 1) +
        (4 / 3 - 2) * Real.log (2 ^ (4 / 3 : ℝ) + 1) -
        4 / 3 * Real.log (2 * Real.sin (Real.pi / (2 * (4 / 3 : ℝ)))) + Real.log 6) =
        -Real.log (2 * c - 1) - 2 * Real.log (2 * c + 1) -
          4 * Real.log (2 * Real.sin (Real.pi / (2 * (4 / 3 : ℝ)))) + 3 * Real.log 6 := by
      rw [h243]; ring
    rw [hsplit, hlog_trig, show (216 : ℝ) = (6 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hprod_gt : (216 : ℝ) < (2 * c - 1) * (2 * c + 1) ^ 2 * (2 + Real.sqrt 2) ^ 2 := by
    have h1 : (2 * (1.2599 : ℝ) - 1) * (2 * 1.2599 + 1) ^ 2 < (2 * c - 1) * (2 * c + 1) ^ 2 := by
      nlinarith
    have h2 : (2 + 1.4142 : ℝ) ^ 2 < (2 + Real.sqrt 2) ^ 2 := by nlinarith [sqrt2_gt]
    nlinarith
  have hlog_lt :
      Real.log 216 < Real.log ((2 * c - 1) * (2 * c + 1) ^ 2 * (2 + Real.sqrt 2) ^ 2) :=
    Real.log_lt_log (by norm_num) hprod_gt
  linarith

/-- Nonpositivity of `hvPhi1` on `[4 / 3, 2]` (Section 3.1). -/
theorem hvPhi1_nonpos {s : ℝ} (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2) : hvPhi1 s ≤ 0 := by
  let t : ℝ := (s - 4 / 3) / (2 - 4 / 3)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs.1) (by norm_num)
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr (by linarith [hs.2]))
  have hcomb : (1 - t) * (4 / 3 : ℝ) + t * 2 = s := by dsimp [t]; ring
  have hconv := hvPhi1_convexOn.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ ht1 ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hconv
  have h43 : hvPhi1 (4 / 3) ≤ 0 := hvPhi1_four_thirds_neg.le
  rw [hvPhi1_two_eq_zero, mul_zero, add_zero] at hconv
  exact le_trans hconv (mul_nonpos_of_nonneg_of_nonpos ht1 h43)

/-- Nonpositivity of `hvF1 r p (rieszConjExp p)` for `2 < p < 4` and `r ∈ (0, 1 / 2]`. -/
theorem hvF1_nonpos_of_mem_Ioc {p r : ℝ} (hp : p ∈ Set.Ioo (2 : ℝ) 4)
    (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 2)) : hvF1 r p (rieszConjExp p) ≤ 0 := by
  have hs_mem := rieszConjExp_mem_Ioo_four_thirds_two hp.1 hp.2
  exact le_trans (hvF1_monotoneOn_gt_two hp hr ⟨by norm_num, le_rfl⟩ hr.2)
    ((hvF1_half_nonpos_iff_hvPhi1_nonpos hp rfl).mpr
      (hvPhi1_nonpos ⟨hs_mem.1.le, hs_mem.2.le⟩))

end Papers.arxiv_2408_17093

end
