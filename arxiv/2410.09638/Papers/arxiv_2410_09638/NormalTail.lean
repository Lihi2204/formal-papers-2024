module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_09638.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# High-Order Mills' Ratio Enclosures and Gaussian Tail Asymptotics

This module establishes the high-order rational bounds for `ProbabilityTheory.millsRatio` and
the one-dimensional Gaussian upper-tail integral and probability asymptotic expansions used in
Appendix C (`appendix.tex`, Section `app:normal`, Lemmas 5, 6, and 8) of El-Mahdi El-Mhamdi and
Lê-Nguyên Hoang, *"On Goodhart's law, with an application to value alignment"*
(`arXiv:2410.09638v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.09638».millsLower`, `Papers.«arxiv-2410.09638».millsUpper`,
  `Papers.«arxiv-2410.09638».millsLower_lt_millsRatio`,
  `Papers.«arxiv-2410.09638».millsRatio_lt_millsUpper`,
  `Papers.«arxiv-2410.09638».abs_millsRatio_sub_millsUpper_le`: four-term lower and three-term
  upper rational bounds for `ProbabilityTheory.millsRatio` on $(0, \infty)$, with uniform
  $O(x^{-7})$ error on $[1, \infty)$.
* `Papers.«arxiv-2410.09638».integral_Ioi_exp_neg_sq_div_eq_millsRatio`,
  `Papers.«arxiv-2410.09638».integral_Ioi_exp_neg_sq_div_asymptotic`: exact Mills-ratio formula
  and asymptotic expansion of $\int_m^\infty e^{-t^2 / (2\sigma^2)}\,dt$ (Lemma 5).
* `Papers.«arxiv-2410.09638».integral_Ioi_sq_mul_exp_neg_sq_div_eq`,
  `Papers.«arxiv-2410.09638».integral_Ioi_sq_mul_exp_neg_sq_div_asymptotic`: exact integration by
  parts identity and asymptotic expansion of $\int_m^\infty t^2 e^{-t^2 / (2\sigma^2)}\,dt$
  (Lemma 6).
* `Papers.«arxiv-2410.09638».measureReal_topQuantileEvent_gaussianReal`,
  `Papers.«arxiv-2410.09638».measureReal_topQuantileEvent_gaussianReal_asymptotic`,
  `Papers.«arxiv-2410.09638».normalMillsFactor`,
  `Papers.«arxiv-2410.09638».normalMillsFactor_eq_div_millsRatio`,
  `Papers.«arxiv-2410.09638».normalMillsFactor_asymptotic`: exact upper-tail probability,
  normalized Mills factor $\Delta = \sigma e^{-m^2 / (2\sigma^2)} / (\alpha m \sqrt{2\pi})$, and
  their asymptotic expansions (Lemma 8).

## Source correspondence

* Appendix C, Lemma 5 (`appendix.tex`, line 109) in `arXiv:2410.09638v1`:
  `integral_Ioi_exp_neg_sq_div_asymptotic`.
* Appendix C, Lemma 6 (`appendix.tex`, line 121) in `arXiv:2410.09638v1`:
  `integral_Ioi_sq_mul_exp_neg_sq_div_eq`, `integral_Ioi_sq_mul_exp_neg_sq_div_asymptotic`.
* Appendix C, Lemma 8 (`appendix.tex`, line 255, `\label{lemma:alpha_normal}`) in
  `arXiv:2410.09638v1`: `measureReal_topQuantileEvent_gaussianReal`,
  `measureReal_topQuantileEvent_gaussianReal_asymptotic`, `normalMillsFactor`,
  `normalMillsFactor_asymptotic` (with the dimensionally consistent $3\sigma^4 / m^4$
  coefficient; see `Papers.«arxiv-2410.09638».not_lemma_alpha_normal_typo` in `Normal.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2410_09638

private def nnrealSq (x : ℝ) : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩

@[simp]
private lemma coe_nnrealSq (x : ℝ) : (nnrealSq x : ℝ) = x ^ 2 := rfl

private lemma nnrealSq_ne_zero {x : ℝ} (hx : 0 < x) : nnrealSq x ≠ 0 := by
  intro h; exact (sq_pos_of_pos hx).ne' (congrArg NNReal.toReal h)

/-- Four-term asymptotic lower approximant $x^{-1} - x^{-3} + 3 x^{-5} - 15 x^{-7}$ for
Mills' ratio on $(0, \infty)$. -/
def millsLower (x : ℝ) : ℝ :=
  1 / x - 1 / x ^ 3 + 3 / x ^ 5 - 15 / x ^ 7

/-- Definitional unfolding of `millsLower`. -/
theorem millsLower_def (x : ℝ) :
    millsLower x = 1 / x - 1 / x ^ 3 + 3 / x ^ 5 - 15 / x ^ 7 := rfl

/-- Three-term asymptotic upper approximant $x^{-1} - x^{-3} + 3 x^{-5}$ for Mills' ratio on
$(0, \infty)$. -/
def millsUpper (x : ℝ) : ℝ :=
  1 / x - 1 / x ^ 3 + 3 / x ^ 5

/-- Definitional unfolding of `millsUpper`. -/
theorem millsUpper_def (x : ℝ) :
    millsUpper x = 1 / x - 1 / x ^ 3 + 3 / x ^ 5 := rfl

private lemma norm_eq_self_of_pos {x : ℝ} (hx : 0 < x) : ‖x‖ = x := by
  rw [Real.norm_eq_abs, abs_of_pos hx]

private lemma hasDerivAt_const_div_pow {c x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun t : ℝ ↦ c / t ^ n) (-(n : ℝ) * c / x ^ (n + 1)) x := by
  simp_rw [div_eq_mul_inv]
  refine ((hasDerivAt_pow n x).inv (pow_ne_zero n hx)).const_mul c |>.congr_deriv ?_
  cases n with
  | zero => omega
  | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hx]; ring

private lemma hasDerivAt_integral_Ioi_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u in Set.Ioi t, Real.exp (-u ^ 2 / 2))
      (-Real.exp (-x ^ 2 / 2)) x := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfun : (fun t : ℝ ↦ ∫ u in Set.Ioi t, Real.exp (-u ^ 2 / 2)) =
      fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * gaussianQ t := by
    ext t; rw [gaussianQ_def, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  rw [hfun]
  refine ((hasDerivAt_gaussianQ x).const_mul (Real.sqrt (2 * Real.pi))).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring, mul_neg, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

private lemma tendsto_integral_Ioi_exp_neg_sq_div_two_atTop :
    Tendsto (fun t : ℝ ↦ ∫ u in Set.Ioi t, Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h := tendsto_gaussianQ_atTop.const_mul (Real.sqrt (2 * Real.pi))
  rw [mul_zero] at h
  exact h.congr fun t ↦ by rw [gaussianQ_def, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

private lemma tendsto_mul_exp_neg_sq_div_two_atTop {P : ℝ → ℝ}
    (hP : Tendsto P atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ P t * Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm ?_ (by simpa using hP.norm)
  intro t
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))

private lemma hasDerivAt_poly_tail_diff {P P' : ℝ → ℝ}
    (hP : ∀ x > 0, HasDerivAt P (P' x) x) {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt
      (fun u : ℝ ↦ P u * Real.exp (-u ^ 2 / 2) - ∫ s in Set.Ioi u, Real.exp (-s ^ 2 / 2))
      ((P' t - t * P t + 1) * Real.exp (-t ^ 2 / 2)) t := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
    have hq : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-t) t := by
      convert (((hasDerivAt_pow 2 t).neg).div_const 2) using 1
      simp only [Nat.add_one_sub_one, pow_one]; ring
    convert hq.exp using 1; ring
  refine (((hP t ht).mul hexp).sub (hasDerivAt_integral_Ioi_exp_neg_sq_div_two t)).congr_deriv ?_
  ring

private lemma tendsto_poly_tail_diff_atTop {P : ℝ → ℝ} (hlim : Tendsto P atTop (𝓝 0)) :
    Tendsto
      (fun u : ℝ ↦ P u * Real.exp (-u ^ 2 / 2) - ∫ s in Set.Ioi u, Real.exp (-s ^ 2 / 2))
      atTop (𝓝 0) := by
  have h := (tendsto_mul_exp_neg_sq_div_two_atTop hlim).sub
    tendsto_integral_Ioi_exp_neg_sq_div_two_atTop
  rwa [sub_zero] at h

private lemma lt_millsRatio_of_deriv_pos {P P' : ℝ → ℝ}
    (hP : ∀ x > 0, HasDerivAt P (P' x) x)
    (hpos : ∀ x > 0, 0 < P' x - x * P x + 1)
    (hlim : Tendsto P atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    P x < ProbabilityTheory.millsRatio x := by
  let g : ℝ → ℝ := fun t ↦ P t * Real.exp (-t ^ 2 / 2) - ∫ u in Set.Ioi t, Real.exp (-u ^ 2 / 2)
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hasDerivAt_poly_tail_diff hP ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hasDerivAt_poly_tail_diff hP ht).deriv]
    exact mul_pos (hpos t ht) (Real.exp_pos _)
  have hgx1_le : g (x + 1) ≤ 0 := by
    refine ge_of_tendsto (tendsto_poly_tail_diff_atTop hlim) ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hg_mono.monotoneOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hy
  have hlt : P x * Real.exp (-x ^ 2 / 2) < ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) :=
    sub_neg.mp ((hg_mono (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by linarith))
      (lt_add_one x)).trans_le hgx1_le)
  rw [millsRatio_eq_exp_mul_integral]
  calc
    P x = P x * (Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2)) := by
      rw [← Real.exp_add, show -x ^ 2 / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
    _ = Real.exp (x ^ 2 / 2) * (P x * Real.exp (-x ^ 2 / 2)) := by ring
    _ < Real.exp (x ^ 2 / 2) * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) :=
      mul_lt_mul_of_pos_left hlt (Real.exp_pos _)

private lemma millsRatio_lt_of_deriv_neg {P P' : ℝ → ℝ}
    (hP : ∀ x > 0, HasDerivAt P (P' x) x)
    (hneg : ∀ x > 0, P' x - x * P x + 1 < 0)
    (hlim : Tendsto P atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.millsRatio x < P x := by
  let g : ℝ → ℝ := fun t ↦ P t * Real.exp (-t ^ 2 / 2) - ∫ u in Set.Ioi t, Real.exp (-u ^ 2 / 2)
  have hg_anti : StrictAntiOn g (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun t ht ↦ (hasDerivAt_poly_tail_diff hP ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hasDerivAt_poly_tail_diff hP ht).deriv]
    exact mul_neg_of_neg_of_pos (hneg t ht) (Real.exp_pos _)
  have hgx1_ge : 0 ≤ g (x + 1) := by
    refine le_of_tendsto (tendsto_poly_tail_diff_atTop hlim) ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hg_anti.antitoneOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hy
  have hgt : ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) < P x * Real.exp (-x ^ 2 / 2) :=
    sub_pos.mp (hgx1_ge.trans_lt
      (hg_anti (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by linarith)) (lt_add_one x)))
  rw [millsRatio_eq_exp_mul_integral]
  calc
    Real.exp (x ^ 2 / 2) * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2)
      < Real.exp (x ^ 2 / 2) * (P x * Real.exp (-x ^ 2 / 2)) :=
        mul_lt_mul_of_pos_left hgt (Real.exp_pos _)
    _ = P x * (Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2)) := by ring
    _ = P x := by
      rw [← Real.exp_add, show -x ^ 2 / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]

private lemma tendsto_const_div_pow_atTop (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ c / x ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))

private lemma hasDerivAt_millsUpper {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt millsUpper (-1 / x ^ 2 - (-3) / x ^ 4 + (-15) / x ^ 6) x := by
  have hfun : millsUpper = fun t : ℝ ↦ 1 / t ^ 1 - 1 / t ^ 3 + 3 / t ^ 5 := by
    ext t; rw [millsUpper_def, pow_one]
  rw [hfun]
  refine (((hasDerivAt_const_div_pow (c := 1) hx (n := 1) le_rfl).sub
    (hasDerivAt_const_div_pow (c := 1) hx (n := 3) (by norm_num))).add
    (hasDerivAt_const_div_pow (c := 3) hx (n := 5) (by norm_num))).congr_deriv ?_
  norm_num

private lemma hasDerivAt_millsLower {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt millsLower
      (-1 / x ^ 2 - (-3) / x ^ 4 + (-15) / x ^ 6 - (-105) / x ^ 8) x := by
  have hfun : millsLower = fun t : ℝ ↦ millsUpper t - 15 / t ^ 7 := by
    ext t; rw [millsLower_def, millsUpper_def]
  rw [hfun]
  refine ((hasDerivAt_millsUpper hx).sub
    (hasDerivAt_const_div_pow (c := 15) hx (n := 7) (by norm_num))).congr_deriv ?_
  norm_num

private lemma tendsto_millsUpper_atTop : Tendsto millsUpper atTop (𝓝 0) := by
  have hfun : millsUpper = fun t : ℝ ↦ 1 / t - 1 / t ^ 3 + 3 / t ^ 5 := funext millsUpper_def
  rw [hfun]
  simpa using ((tendsto_const_div_pow_atTop 1 le_rfl).sub
    (tendsto_const_div_pow_atTop 1 (by norm_num : 1 ≤ 3))).add
    (tendsto_const_div_pow_atTop 3 (by norm_num : 1 ≤ 5))

private lemma tendsto_millsLower_atTop : Tendsto millsLower atTop (𝓝 0) := by
  have hfun : millsLower = fun t : ℝ ↦ millsUpper t - 15 / t ^ 7 := by
    ext t; rw [millsLower_def, millsUpper_def]
  rw [hfun]
  simpa using tendsto_millsUpper_atTop.sub (tendsto_const_div_pow_atTop 15 (by norm_num : 1 ≤ 7))

/-- **Four-term lower bound for Mills' ratio**: for every $x > 0$,
$x^{-1} - x^{-3} + 3 x^{-5} - 15 x^{-7} < R(x)$. -/
theorem millsLower_lt_millsRatio {x : ℝ} (hx : 0 < x) :
    millsLower x < ProbabilityTheory.millsRatio x := by
  refine lt_millsRatio_of_deriv_pos (fun t ht ↦ hasDerivAt_millsLower ht.ne') ?_
    tendsto_millsLower_atTop hx
  intro t ht
  rw [show (-1 / t ^ 2 - (-3) / t ^ 4 + (-15) / t ^ 6 - (-105) / t ^ 8) -
    t * millsLower t + 1 = 105 / t ^ 8 by rw [millsLower_def]; field_simp [ht.ne']; ring]
  positivity

/-- **Three-term upper bound for Mills' ratio**: for every $x > 0$,
$R(x) < x^{-1} - x^{-3} + 3 x^{-5}$. -/
theorem millsRatio_lt_millsUpper {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.millsRatio x < millsUpper x := by
  refine millsRatio_lt_of_deriv_neg (fun t ht ↦ hasDerivAt_millsUpper ht.ne') ?_
    tendsto_millsUpper_atTop hx
  intro t ht
  rw [show (-1 / t ^ 2 - (-3) / t ^ 4 + (-15) / t ^ 6) - t * millsUpper t + 1 =
    -15 / t ^ 6 by rw [millsUpper_def]; field_simp [ht.ne']; ring]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos ht 6)

private lemma millsRatio_lt_millsLower_add {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.millsRatio x < millsLower x + 105 / x ^ 9 := by
  refine millsRatio_lt_of_deriv_neg
    (P := fun t : ℝ ↦ millsLower t + 105 / t ^ 9)
    (P' := fun t : ℝ ↦ (-1 / t ^ 2 - (-3) / t ^ 4 + (-15) / t ^ 6 - (-105) / t ^ 8) +
      (-945) / t ^ 10)
    (fun t ht ↦ ?_) ?_ ?_ hx
  · refine ((hasDerivAt_millsLower ht.ne').add
      (hasDerivAt_const_div_pow (c := 105) ht.ne' (n := 9) (by norm_num))).congr_deriv ?_
    norm_num
  · intro t ht
    rw [show ((-1 / t ^ 2 - (-3) / t ^ 4 + (-15) / t ^ 6 - (-105) / t ^ 8) + (-945) / t ^ 10) -
      t * (millsLower t + 105 / t ^ 9) + 1 = -945 / t ^ 10 by
      rw [millsLower_def]; field_simp [ht.ne']; ring]
    exact div_neg_of_neg_of_pos (by norm_num) (pow_pos ht 10)
  · simpa using tendsto_millsLower_atTop.add (tendsto_const_div_pow_atTop 105 (by norm_num : 1 ≤ 9))

/-- Uniform $O(x^{-7})$ error bound for the three-term Mills' ratio expansion on $[1, \infty)$:
for all $x \ge 1$, $|R(x) - (x^{-1} - x^{-3} + 3 x^{-5})| \le 105 / x^7$. -/
theorem abs_millsRatio_sub_millsUpper_le {x : ℝ} (hx : 1 ≤ x) :
    |ProbabilityTheory.millsRatio x - millsUpper x| ≤ 105 / x ^ 7 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlow := millsLower_lt_millsRatio hx0
  have hup := millsRatio_lt_millsLower_add hx0
  rw [millsLower_def, ← millsUpper_def] at hlow hup
  have h9le : 105 / x ^ 9 ≤ 105 / x ^ 7 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hx0 7) (pow_le_pow_right₀ hx (by norm_num))
  have h15_nonneg : 0 ≤ 15 / x ^ 7 := by positivity
  have h15le : 15 / x ^ 7 ≤ 105 / x ^ 7 :=
    div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hx0.le 7)
  rw [abs_le]; constructor <;> linarith

/-- Exact scaled representation of the Gaussian tail integral
$\int_m^\infty e^{-t^2 / (2\sigma^2)}\,dt = \sigma e^{-m^2 / (2\sigma^2)} R(m / \sigma)$ for
$\sigma > 0$. -/
theorem integral_Ioi_exp_neg_sq_div_eq_millsRatio {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    ∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2)) =
      σ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) * ProbabilityTheory.millsRatio (m / σ) := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))) (m / σ) hσ
  rw [mul_div_cancel₀ m hσ.ne', smul_eq_mul] at hsub
  have hcongr : (∫ x in Set.Ioi (m / σ), Real.exp (-(σ * x) ^ 2 / (2 * σ ^ 2))) =
      ∫ x in Set.Ioi (m / σ), Real.exp (-x ^ 2 / 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by congr 1; field_simp [hσ.ne']
  rw [hcongr] at hsub
  have hint : (∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
      σ * ∫ x in Set.Ioi (m / σ), Real.exp (-x ^ 2 / 2) := by
    calc
      (∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2)))
        = σ * (σ⁻¹ * ∫ x in Set.Ioi m, Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
      _ = σ * ∫ x in Set.Ioi (m / σ), Real.exp (-x ^ 2 / 2) := by rw [← hsub]
  rw [hint, millsRatio_eq_exp_mul_integral]
  have hexp : Real.exp (-m ^ 2 / (2 * σ ^ 2)) * Real.exp ((m / σ) ^ 2 / 2) = 1 := by
    rw [← Real.exp_add,
      show -m ^ 2 / (2 * σ ^ 2) + (m / σ) ^ 2 / 2 = 0 by field_simp [hσ.ne']; ring,
      Real.exp_zero]
  calc
    σ * ∫ x in Set.Ioi (m / σ), Real.exp (-x ^ 2 / 2)
      = σ * (Real.exp (-m ^ 2 / (2 * σ ^ 2)) * Real.exp ((m / σ) ^ 2 / 2)) *
          ∫ x in Set.Ioi (m / σ), Real.exp (-x ^ 2 / 2) := by rw [hexp, mul_one]
    _ = σ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
          (Real.exp ((m / σ) ^ 2 / 2) * ∫ x in Set.Ioi (m / σ), Real.exp (-x ^ 2 / 2)) := by ring

private lemma integral_Ioi_exp_neg_sq_div_sub_le {σ m : ℝ} (hσ : 0 < σ) (hm : σ ≤ m) :
    |(∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2))) -
      (σ ^ 2 / m) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
        (1 - σ ^ 2 / m ^ 2 + 3 * σ ^ 4 / m ^ 4)| ≤
      (105 * σ ^ 8) * ((1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by
  have hm0 : 0 < m := hσ.trans_le hm
  rw [integral_Ioi_exp_neg_sq_div_eq_millsRatio hσ m,
    show (σ ^ 2 / m) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
      (1 - σ ^ 2 / m ^ 2 + 3 * σ ^ 4 / m ^ 4) =
      σ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) * millsUpper (m / σ) by
      rw [millsUpper_def]; field_simp [hσ.ne', hm0.ne'],
    ← mul_sub, abs_mul, abs_of_pos (mul_pos hσ (Real.exp_pos _))]
  have hbound := abs_millsRatio_sub_millsUpper_le ((one_le_div hσ).mpr hm)
  rw [show 105 / (m / σ) ^ 7 = 105 * σ ^ 7 / m ^ 7 by field_simp [hσ.ne', hm0.ne']] at hbound
  calc
    σ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
        |ProbabilityTheory.millsRatio (m / σ) - millsUpper (m / σ)|
      ≤ σ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) * (105 * σ ^ 7 / m ^ 7) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (105 * σ ^ 8) * ((1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by ring

/-- **Gaussian tail integral asymptotic expansion** (Lemma 5): for every $\sigma > 0$, as
$m \to +\infty$,
$\int_m^\infty e^{-t^2 / (2\sigma^2)}\,dt = \frac{\sigma^2}{m} e^{-m^2 / (2\sigma^2)}
\left(1 - \frac{\sigma^2}{m^2} + \frac{3\sigma^4}{m^4}\right) +
O\left(m^{-7} e^{-m^2 / (2\sigma^2)}\right)$. -/
theorem integral_Ioi_exp_neg_sq_div_asymptotic {σ : ℝ} (hσ : 0 < σ) :
    (fun m : ℝ ↦ (∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2))) -
      (σ ^ 2 / m) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
        (1 - σ ^ 2 / m ^ 2 + 3 * σ ^ 4 / m ^ 4))
      =O[atTop] (fun m : ℝ ↦ (1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by
  refine IsBigO.of_bound (105 * σ ^ 8) ?_
  filter_upwards [eventually_ge_atTop σ] with m hm
  have hm0 : 0 < m := hσ.trans_le hm
  rw [Real.norm_eq_abs, norm_eq_self_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
  exact integral_Ioi_exp_neg_sq_div_sub_le hσ hm

/-- **Exact integration-by-parts identity for the Gaussian tail second moment**: for $\sigma > 0$
and $m \in \mathbb{R}$,
$\int_m^\infty t^2 e^{-t^2 / (2\sigma^2)}\,dt = m \sigma^2 e^{-m^2 / (2\sigma^2)} +
\sigma^2 \int_m^\infty e^{-t^2 / (2\sigma^2)}\,dt$. -/
theorem integral_Ioi_sq_mul_exp_neg_sq_div_eq {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    ∫ t in Set.Ioi m, t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) =
      m * σ ^ 2 * Real.exp (-m ^ 2 / (2 * σ ^ 2)) +
        σ ^ 2 * ∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hrewrite : ∀ t : ℝ, Real.exp (-t ^ 2 / (2 * σ ^ 2)) = Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) :=
    fun t ↦ by congr 1; ring
  have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))) (Set.Ioi m) := by
    simpa only [hrewrite] using (integrable_exp_neg_mul_sq hb).integrableOn
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) (Set.Ioi m) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)).integrableOn
      (s := Set.Ioi m)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_ofNat, (hrewrite t).symm]
  have hderiv : ∀ t ∈ Set.Ici m,
      HasDerivAt (fun u : ℝ ↦ -σ ^ 2 * u * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        (t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) - σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
    intro t _
    have hq : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * σ ^ 2)) (-t / σ ^ 2) t := by
      convert (((hasDerivAt_pow 2 t).neg).div_const (2 * σ ^ 2)) using 1
      simp only [Nat.add_one_sub_one, pow_one]; field_simp [hσ.ne']; ring
    refine (((hasDerivAt_id' t).const_mul (-σ ^ 2)).mul hq.exp).congr_deriv ?_
    field_simp [hσ.ne']; ring
  have hlim : Tendsto (fun u : ℝ ↦ -σ ^ 2 * u * Real.exp (-u ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (-(1 / 2) * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
      refine ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1).isBigO.trans_tendsto hexp0).congr'
        ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _; simp [Real.rpow_one, hrewrite]
    simpa using (h1.const_mul (-σ ^ 2)).congr fun u ↦ by ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint2.sub (hint0.const_mul (σ ^ 2))) hlim
  rw [MeasureTheory.integral_sub hint2 (hint0.const_mul (σ ^ 2)),
    MeasureTheory.integral_const_mul, zero_sub] at hftc
  linarith

/-- **Gaussian tail second-moment asymptotic expansion** (Lemma 6): for every $\sigma > 0$, as
$m \to +\infty$,
$\int_m^\infty t^2 e^{-t^2 / (2\sigma^2)}\,dt = m \sigma^2 e^{-m^2 / (2\sigma^2)}
\left(1 + \frac{\sigma^2}{m^2} - \frac{\sigma^4}{m^4}\right) +
O\left(m^{-5} e^{-m^2 / (2\sigma^2)}\right)$. -/
theorem integral_Ioi_sq_mul_exp_neg_sq_div_asymptotic {σ : ℝ} (hσ : 0 < σ) :
    (fun m : ℝ ↦ (∫ t in Set.Ioi m, t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) -
      m * σ ^ 2 * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
        (1 + σ ^ 2 / m ^ 2 - σ ^ 4 / m ^ 4))
      =O[atTop] (fun m : ℝ ↦ (1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by
  refine IsBigO.of_bound (108 * σ ^ 8) ?_
  filter_upwards [eventually_ge_atTop σ] with m hm
  have hm0 : 0 < m := hσ.trans_le hm
  rw [Real.norm_eq_abs, norm_eq_self_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
  have hsplit :
      (∫ t in Set.Ioi m, t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) -
        m * σ ^ 2 * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
          (1 + σ ^ 2 / m ^ 2 - σ ^ 4 / m ^ 4) =
      σ ^ 2 * ((∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2))) -
        (σ ^ 2 / m) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
          (1 - σ ^ 2 / m ^ 2 + 3 * σ ^ 4 / m ^ 4)) +
        3 * σ ^ 8 * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by
    rw [integral_Ioi_sq_mul_exp_neg_sq_div_eq hσ m]; field_simp [hσ.ne', hm0.ne']; ring
  have hm_sq : σ ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hσ, abs_of_pos hm0]; exact hm)
  have h7to5 : (1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) * σ ^ 2 ≤
      (1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) := by
    have hmul : (1 / m ^ 7) * σ ^ 2 ≤ 1 / m ^ 5 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hm0 7) (pow_pos hm0 5)]
      nlinarith [pow_pos hm0 5]
    calc
      (1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) * σ ^ 2
        = ((1 / m ^ 7) * σ ^ 2) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) := by ring
      _ ≤ (1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have htail := integral_Ioi_exp_neg_sq_div_sub_le hσ hm
  rw [hsplit]
  calc
    |σ ^ 2 * ((∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2))) -
        (σ ^ 2 / m) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
          (1 - σ ^ 2 / m ^ 2 + 3 * σ ^ 4 / m ^ 4)) +
        3 * σ ^ 8 * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2)))|
      ≤ σ ^ 2 * |(∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2))) -
          (σ ^ 2 / m) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
            (1 - σ ^ 2 / m ^ 2 + 3 * σ ^ 4 / m ^ 4)| +
          3 * σ ^ 8 * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hσ),
          abs_of_pos (by positivity :
            0 < 3 * σ ^ 8 * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))))]
    _ ≤ σ ^ 2 * ((105 * σ ^ 8) * ((1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * σ ^ 2)))) +
          3 * σ ^ 8 * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by gcongr
    _ = 105 * σ ^ 8 * ((1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) * σ ^ 2) +
          3 * σ ^ 8 * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by ring
    _ ≤ 105 * σ ^ 8 * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) +
          3 * σ ^ 8 * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by gcongr
    _ = (108 * σ ^ 8) * ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by ring

/-- **Exact Gaussian upper-tail probability**: if $M \sim \mathcal{N}(0, \sigma^2)$ with
$\sigma > 0$, then $\mathbb{P}[M \ge m] = Q(m / \sigma)$ for every $m \in \mathbb{R}$. -/
theorem measureReal_topQuantileEvent_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (m : ℝ) :
    P.real {ω | m ≤ M ω} = ProbabilityTheory.gaussianQ (m / σ) := by
  have hv : nnrealSq σ ≠ 0 := nnrealSq_ne_zero hσ
  have _ : NullSingletonClass (gaussianReal 0 (nnrealSq σ)) := nullSingletonClass_gaussianReal hv
  have hM' : HasLaw M (gaussianReal 0 (nnrealSq σ)) P := hM
  have h1 : P.real {ω | m ≤ M ω} = (gaussianReal 0 (nnrealSq σ)).real (Set.Ici m) :=
    hM'.measureReal_eq measurableSet_Ici
  rw [h1, measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 (nnrealSq σ))).symm,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv m, coe_nnrealSq,
    Real.sqrt_sq hσ.le, zero_sub, neg_div, gaussianQ_eq_cdf_neg]

private lemma gaussianQ_div_eq_inv_mul_integral {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    ProbabilityTheory.gaussianQ (m / σ) =
      (σ * √(2 * Real.pi))⁻¹ * ∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one,
    integral_Ioi_exp_neg_sq_div_eq_millsRatio hσ m,
    show -((m / σ) ^ 2 / 2) = -m ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']]
  field_simp [hσ.ne', hsqrt.ne']

/-- **Gaussian upper-tail asymptotic expansion** (Lemma 8): if $M \sim \mathcal{N}(0, \sigma^2)$
with $\sigma > 0$, then as $m \to +\infty$,
$\mathbb{P}[M \ge m] = \frac{\sigma e^{-m^2 / (2\sigma^2)}}{m \sqrt{2\pi}}
\left(1 - \frac{\sigma^2}{m^2} + \frac{3\sigma^4}{m^4}\right) +
O\left(m^{-7} e^{-m^2 / (2\sigma^2)}\right)$. -/
theorem measureReal_topQuantileEvent_gaussianReal_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (fun m : ℝ ↦ P.real {ω | m ≤ M ω} -
      (σ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) / (m * √(2 * Real.pi))) *
        (1 - σ ^ 2 / m ^ 2 + 3 * σ ^ 4 / m ^ 4))
      =O[atTop] (fun m : ℝ ↦ (1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine ((integral_Ioi_exp_neg_sq_div_asymptotic hσ).const_mul_left (σ * √(2 * Real.pi))⁻¹).congr'
    ?_ .rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
  rw [measureReal_topQuantileEvent_gaussianReal hσ hM m, gaussianQ_div_eq_inv_mul_integral hσ m]
  field_simp [hσ.ne', hm0.ne', hsqrt.ne']

/-- The normalized Gaussian tail-to-density ratio
$\Delta = \frac{\sigma e^{-m^2 / (2\sigma^2)}}{\alpha m \sqrt{2\pi}}$. -/
def normalMillsFactor (σ α m : ℝ) : ℝ :=
  σ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) / (α * m * √(2 * Real.pi))

/-- Definitional unfolding of `normalMillsFactor`. -/
theorem normalMillsFactor_def (σ α m : ℝ) :
    normalMillsFactor σ α m =
      σ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) / (α * m * √(2 * Real.pi)) :=
  rfl

/-- Exact representation $\Delta = \sigma / (m \, R(m / \sigma))$ when
$\alpha = \mathbb{P}[M \ge m]$ for $M \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$ and
$m \ne 0$. -/
theorem normalMillsFactor_eq_div_millsRatio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ α m : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hα : IsTopQuantileThreshold M P α m) (hm : m ≠ 0) :
    normalMillsFactor σ α m = σ / (m * ProbabilityTheory.millsRatio (m / σ)) := by
  have hsqrt : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp (-m ^ 2 / (2 * σ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hR : ProbabilityTheory.millsRatio (m / σ) ≠ 0 := (millsRatio_pos (m / σ)).ne'
  have hmeas : P.real {ω | m ≤ M ω} = α := by
    simpa only [topQuantileEvent_def] using hα.measureReal_eq
  have hα_eq : α = (√(2 * Real.pi))⁻¹ * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
      ProbabilityTheory.millsRatio (m / σ) := by
    rw [← hmeas, measureReal_topQuantileEvent_gaussianReal hσ hM m,
      gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((m / σ) ^ 2 / 2) = -m ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']]
    ring
  rw [normalMillsFactor_def, hα_eq]
  field_simp [hσ.ne', hm, hsqrt, hexp, hR]

/-- **Normalized Mills factor asymptotic expansion** (Lemma 8): for
$M \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, as $m \to +\infty$,
$\Delta(m) = 1 + \frac{\sigma^2}{m^2} - \frac{2\sigma^4}{m^4} + O(m^{-6})$. -/
theorem normalMillsFactor_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (fun m : ℝ ↦ normalMillsFactor σ (P.real {ω | m ≤ M ω}) m -
      (1 + σ ^ 2 / m ^ 2 - 2 * σ ^ 4 / m ^ 4))
      =O[atTop] (fun m : ℝ ↦ 1 / m ^ 6) := by
  refine IsBigO.of_bound (442 * σ ^ 6) ?_
  filter_upwards [eventually_ge_atTop σ] with m hm
  have hm0 : 0 < m := hσ.trans_le hm
  set x : ℝ := m / σ
  have hx1 : 1 ≤ x := (one_le_div hσ).mpr hm
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  set u : ℝ := x * ProbabilityTheory.millsRatio x
  set u₀ : ℝ := 1 - 1 / x ^ 2 + 3 / x ^ 4
  set q₀ : ℝ := 1 + 1 / x ^ 2 - 2 / x ^ 4
  have hu_ge : (1 : ℝ) / 2 ≤ u := by
    have h1 : x ^ 2 / (x ^ 2 + 1) ≤ u := by
      dsimp only [u]; rw [show x ^ 2 / (x ^ 2 + 1) = x * (x / (x ^ 2 + 1)) by ring]
      exact mul_le_mul_of_nonneg_left (div_add_one_lt_millsRatio x).le hx0.le
    have h2 : (1 : ℝ) / 2 ≤ x ^ 2 / (x ^ 2 + 1) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith
    exact h2.trans h1
  have hu_pos : 0 < u := by linarith
  have hru : |u - u₀| ≤ 105 / x ^ 6 := by
    rw [show u - u₀ = x * (ProbabilityTheory.millsRatio x - millsUpper x) by
      dsimp only [u, u₀]; rw [millsUpper_def]; field_simp [hx0.ne'], abs_mul, abs_of_pos hx0]
    calc
      x * |ProbabilityTheory.millsRatio x - millsUpper x|
        ≤ x * (105 / x ^ 7) :=
          mul_le_mul_of_nonneg_left (abs_millsRatio_sub_millsUpper_le hx1) hx0.le
      _ = 105 / x ^ 6 := by field_simp [hx0.ne']
  have hq₀_abs : |q₀| ≤ 2 := by
    have h1 : 1 / x ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hx1) (sq_nonneg x)
    have h2 : 0 ≤ 1 / x ^ 4 := by positivity
    have h3 : 1 / x ^ 4 ≤ 1 / x ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hx0)
      (pow_le_pow_right₀ hx1 (by norm_num : 2 ≤ 4))
    dsimp only [q₀]; rw [show 2 / x ^ 4 = 2 * (1 / x ^ 4) by ring, abs_le]; constructor <;> linarith
  have hpoly : 1 - q₀ * u₀ = -5 / x ^ 6 + 6 / x ^ 8 := by
    dsimp only [q₀, u₀]; field_simp [hx0.ne']; ring
  have h8to6 : 6 / x ^ 8 ≤ 6 / x ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hx0 6) (pow_le_pow_right₀ hx1 (by norm_num))
  have hnum : |1 - q₀ * u| ≤ 221 / x ^ 6 := by
    rw [show 1 - q₀ * u = (1 - q₀ * u₀) - q₀ * (u - u₀) by ring]
    have habs1 : |-5 / x ^ 6 + 6 / x ^ 8| ≤ 11 / x ^ 6 := by
      have htri : |-5 / x ^ 6 + 6 / x ^ 8| ≤ 5 / x ^ 6 + 6 / x ^ 8 :=
        (abs_add_le _ _).trans_eq (by rw [neg_div, abs_neg, abs_of_pos (by positivity),
          abs_of_pos (by positivity)])
      rw [show (11 : ℝ) / x ^ 6 = 5 / x ^ 6 + 6 / x ^ 6 by ring]
      linarith
    have habs2 : |q₀| * |u - u₀| ≤ 210 / x ^ 6 :=
      (mul_le_mul hq₀_abs hru (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [show (221 : ℝ) / x ^ 6 = 11 / x ^ 6 + 210 / x ^ 6 by ring]
    calc
      |(1 - q₀ * u₀) - q₀ * (u - u₀)| ≤ |1 - q₀ * u₀| + |q₀ * (u - u₀)| := abs_sub _ _
      _ = |-5 / x ^ 6 + 6 / x ^ 8| + |q₀| * |u - u₀| := by rw [hpoly, abs_mul]
      _ ≤ 11 / x ^ 6 + 210 / x ^ 6 := add_le_add habs1 habs2
  have hΔ : normalMillsFactor σ (P.real {ω | m ≤ M ω}) m = u⁻¹ := by
    rw [normalMillsFactor_eq_div_millsRatio hσ hM rfl hm0.ne']
    dsimp only [u, x]; field_simp [hσ.ne', hm0.ne', (millsRatio_pos (m / σ)).ne']
  have hq₀_eq : q₀ = 1 + σ ^ 2 / m ^ 2 - 2 * σ ^ 4 / m ^ 4 := by
    dsimp only [q₀, x]; field_simp [hσ.ne', hm0.ne']
  rw [Real.norm_eq_abs, norm_eq_self_of_pos (one_div_pos.mpr (pow_pos hm0 6)), hΔ, ← hq₀_eq,
    show u⁻¹ - q₀ = (1 - q₀ * u) / u by field_simp [hu_pos.ne'], abs_div, abs_of_pos hu_pos,
    show (442 * σ ^ 6) * (1 / m ^ 6) = 442 / x ^ 6 by
      dsimp only [x]; field_simp [hσ.ne', hm0.ne']]
  calc
    |1 - q₀ * u| / u ≤ (221 / x ^ 6) / (1 / 2) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hu_ge
    _ = 442 / x ^ 6 := by ring

end Papers.arxiv_2410_09638
