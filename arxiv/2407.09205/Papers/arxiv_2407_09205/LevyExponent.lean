module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Makogin, Evgeny Spodarev, "A short
   memory condition for infinitely divisible random fields", arXiv:2407.09205 (v1),
   https://arxiv.org/abs/2407.09205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09205.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Lévy Exponent Negative Definiteness, Schilling Bounds, and `Λ`-Integrability

Analytical properties of the Lévy–Khintchine cumulant exponent `levyExponent`, Schilling's
negative-definite function inequalities, Rajput–Rosiński `Λ`-integrability of moving-average
exponents, and regularity of the spectral scale and correlation functionals `sigmaSq`, `sigma`,
`rho`, and `rhoTilde` for Vitalii Makogin and Evgeny Spodarev, *A short memory condition for
infinitely divisible random fields* (`arXiv:2407.09205v1`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_09205.integrable_one_sub_cos_mul`,
  `Papers.arxiv_2407_09205.integrable_levyJumpKernel`,
  `Papers.arxiv_2407_09205.re_levyExponent_eq`,
  `Papers.arxiv_2407_09205.re_levyExponent_nonneg`,
  `Papers.arxiv_2407_09205.levyExponent_neg`,
  `Papers.arxiv_2407_09205.re_levyExponent_neg`: Lévy-measure integrability, real-part
  representation, nonnegativity, and conjugate/even symmetry of `levyExponent`.
* `Papers.arxiv_2407_09205.isNegativeDefiniteFun_levyExponent`,
  `Papers.arxiv_2407_09205.continuous_levyExponent`,
  `Papers.arxiv_2407_09205.isNegativeDefiniteFun_re_levyExponent`,
  `Papers.arxiv_2407_09205.continuous_re_levyExponent`: negative definiteness and continuity of
  `levyExponent` and its real part.
* `Papers.arxiv_2407_09205.lemma1_schilling`,
  `Papers.arxiv_2407_09205.lemma2_schilling_min`: Cauchy–Schwarz and minimum real-part bounds
  for negative definite functions on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2407_09205.integrable_levyExponent_mul`,
  `Papers.arxiv_2407_09205.integrable_levyExponent_mul_shift`,
  `Papers.arxiv_2407_09205.integrable_re_levyExponent_mul_shift`,
  `Papers.arxiv_2407_09205.integral_re_levyExponent_mul_shift_eq_sigmaSq`: spatial integrability
  and translation invariance under `IsLambdaIntegrable`.
* `Papers.arxiv_2407_09205.sigmaSq_nonneg`, `Papers.arxiv_2407_09205.sigmaSq_neg`,
  `Papers.arxiv_2407_09205.sigma_neg`, `Papers.arxiv_2407_09205.sigma_sq`,
  `Papers.arxiv_2407_09205.integral_sqrt_re_levyExponent_eq`,
  `Papers.arxiv_2407_09205.rho_le_one`, `Papers.arxiv_2407_09205.rhoTilde_nonneg`,
  `Papers.arxiv_2407_09205.rhoTilde_le_one`, `Papers.arxiv_2407_09205.continuous_rho`,
  `Papers.arxiv_2407_09205.measurable_rhoTilde`,
  `Papers.arxiv_2407_09205.measurableSet_sublevelSet`,
  `Papers.arxiv_2407_09205.measurableSet_superlevelSet`: properties of `sigmaSq`, `sigma`,
  `rho`, `rhoTilde`, and the level sets `sublevelSet`, `superlevelSet`.

## Source correspondence

* `main.tex` (`arXiv:2407.09205v1`):
  * `\label{sect:ID}`, `\label{K:def*}` — `integrable_one_sub_cos_mul`,
    `integrable_levyJumpKernel`, `re_levyExponent_eq`, `isNegativeDefiniteFun_levyExponent`,
    `continuous_levyExponent`, `integrable_levyExponent_mul`.
  * `\label{sect:Main}` — `sigmaSq_nonneg`, `rho_le_one`, `rhoTilde_le_one`, `continuous_rho`,
    `measurable_rhoTilde`, `measurableSet_sublevelSet`, `measurableSet_superlevelSet`.
  * `\label{sect:Proofs}`, `\label{lmm2}` — `lemma1_schilling`,
    `lemma2_schilling_min`.

## Formalization Notes

* In `\label{lmm0}` (`main.tex`, lines 201–202), two minor
  typographical errors appear when quoting Schilling–Song–Vondraček (2012):
  1. The `-` branch of `|\psi(x) + \psi(y) - \psi(x \pm y)| \le 2\sqrt{\Re\psi(x)}\sqrt{\Re\psi(y)}`
     requires complex conjugation `\overline{\psi(y)}` (`star (ψ y)`); without conjugation, the
     continuous negative definite function `ψ x = -i x_0` on `ℝ^1` violates the `-` branch at
     `x = 0, y = e_0` (`lemma1_schilling_sub_counterexample`).
  2. The real-part display writes `\Re\{\psi(x)\} + \Re\{\psi(x)\} - \Re\{\psi(x \pm y)\}` with a
     duplicated `x` in place of `\Re\{\psi(x)\} + \Re\{\psi(y)\}`; the continuous negative definite
     function `ψ x = x_0^2` on `ℝ^1` violates the duplicated-`x` literal at `x = e_0, y = 0`
     (`lemma1_schilling_re_typo_counterexample`).
  Both repaired inequalities hold in full generality in `lemma1_schilling`, and only the `+` sum
  branches are used downstream in `\label{lmm2}` and `\label{lmm3}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2407_09205

/-! ### Elementary trigonometric and Lévy jump kernel bounds -/

section LevyExponent

private noncomputable def unitIccInd (y : ℝ) : ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y

private noncomputable def levyJumpIntegrand (s y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) - 1 -
    Complex.I * ((s * y : ℝ) : ℂ) * ((unitIccInd y : ℝ) : ℂ)

private lemma measurable_unitIccInd : Measurable unitIccInd :=
  measurable_const.indicator measurableSet_Icc

private lemma unitIccInd_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) : unitIccInd y = 1 := by
  unfold unitIccInd
  rw [Set.indicator_of_mem (abs_le.mp hy)]
  rfl

private lemma unitIccInd_of_one_lt_abs {y : ℝ} (hy : 1 < |y|) : unitIccInd y = 0 := by
  unfold unitIccInd
  refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
  linarith [abs_le.mpr hmem]

private lemma integrable_min_sq_one {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) :
    Integrable (fun y : ℝ ↦ min (y ^ 2) 1) ν₀ := by
  have hlt := (isLevyMeasure_iff.mp hν).2
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ min (y ^ 2) 1) ν₀ :=
    ((continuous_id.pow 2).min continuous_const).measurable.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hlt
  have hnn : 0 ≤ min (y ^ 2) 1 := le_min (sq_nonneg y) zero_le_one
  rw [Real.eNorm_eq_ofReal hnn, Real.norm_eq_abs, sq_abs]

private lemma one_sub_cos_le_bound (s y : ℝ) :
    1 - Real.cos (s * y) ≤ max (s ^ 2 / 2) 2 * min (y ^ 2) 1 := by
  by_cases hy : y ^ 2 ≤ 1
  · rw [min_eq_left hy]
    have hcos : 1 - Real.cos (s * y) ≤ (s ^ 2 / 2) * y ^ 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := s * y),
        show (s * y) ^ 2 / 2 = (s ^ 2 / 2) * y ^ 2 by ring]
    exact hcos.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y))
  · push Not at hy
    rw [min_eq_right hy.le, mul_one]
    have hcos : 1 - Real.cos (s * y) ≤ 2 := by linarith [Real.neg_one_le_cos (s * y)]
    exact hcos.trans (le_max_right _ _)

private lemma norm_exp_I_sub_one_sub_I_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)‖ ≤ 3 * u ^ 2 := by
  have hexp : Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ) =
      ((Real.cos u - 1 : ℝ) : ℂ) + ((Real.sin u - u : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (u : ℂ), Complex.exp_mul_I]
    push_cast
    ring
  rw [hexp]
  have htri : ‖((Real.cos u - 1 : ℝ) : ℂ) + ((Real.sin u - u : ℝ) : ℂ) * Complex.I‖ ≤
      |Real.cos u - 1| + |Real.sin u - u| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hcos : |Real.cos u - 1| ≤ u ^ 2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one u))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
  have hsin : |Real.sin u - u| ≤ 2 * u ^ 2 := by
    by_cases hu : |u| ≤ 1
    · rw [abs_sub_comm]
      have h1 := Real.abs_sub_sin_le u
      have h2 : |u| ^ 3 / 6 ≤ 2 * u ^ 2 := by
        have hpow : |u| ^ 3 ≤ |u| ^ 2 := by
          calc |u| ^ 3 = |u| ^ 2 * |u| := by ring
            _ ≤ |u| ^ 2 * 1 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
            _ = |u| ^ 2 := mul_one _
        rw [sq_abs] at hpow
        linarith [sq_nonneg u]
      exact h1.trans h2
    · push Not at hu
      have h1 : |Real.sin u - u| ≤ 2 * |u| := by
        linarith [abs_sub (Real.sin u) u, Real.abs_sin_le_one u]
      have h2 : 2 * |u| ≤ 2 * u ^ 2 := by
        calc 2 * |u| = 2 * |u| * 1 := by ring
          _ ≤ 2 * |u| * |u| := mul_le_mul_of_nonneg_left hu.le (by positivity)
          _ = 2 * u ^ 2 := by rw [← sq_abs]; ring
      exact h1.trans h2
  linarith [sq_nonneg u]

private lemma norm_levyJumpIntegrand_le (s y : ℝ) :
    ‖levyJumpIntegrand s y‖ ≤ max (3 * s ^ 2) 2 * min (y ^ 2) 1 := by
  unfold levyJumpIntegrand
  by_cases hy : |y| ≤ 1
  · have hsq : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
    rw [unitIccInd_of_abs_le_one hy, min_eq_left hsq]
    simp only [Complex.ofReal_one, mul_one]
    calc ‖Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) - 1 - Complex.I * ((s * y : ℝ) : ℂ)‖
        ≤ 3 * (s * y) ^ 2 := norm_exp_I_sub_one_sub_I_le (s * y)
      _ = (3 * s ^ 2) * y ^ 2 := by ring
      _ ≤ max (3 * s ^ 2) 2 * y ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y)
  · push Not at hy
    have hsq : 1 ≤ y ^ 2 := by
      have h1 : 1 ^ 2 ≤ |y| ^ 2 := sq_le_sq' (by linarith) hy.le
      simpa [sq_abs] using h1
    rw [unitIccInd_of_one_lt_abs hy, min_eq_right hsq, mul_one]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero]
    have hexp : ‖Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hexp, norm_one]; norm_num
      _ ≤ max (3 * s ^ 2) 2 := le_max_right _ _

/-- Integrability of `y ↦ 1 - cos(s * y)` with respect to any Lévy measure `ν₀` on `ℝ`. -/
theorem integrable_one_sub_cos_mul {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) (s : ℝ) :
    Integrable (fun y : ℝ ↦ 1 - Real.cos (s * y)) ν₀ := by
  refine ((integrable_min_sq_one hν).const_mul (max (s ^ 2 / 2) 2)).mono' ?_ ?_
  · exact (continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one (s * y)))]
      exact one_sub_cos_le_bound s y

/-- Integrability of the Lévy–Khintchine jump kernel
`y ↦ exp(i s y) - 1 - i s y 1_{[-1, 1]}(y)` with respect to any Lévy measure `ν₀` on `ℝ`. -/
theorem integrable_levyJumpKernel {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) (s : ℝ) :
    Integrable (fun y : ℝ ↦
      Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) - 1 -
        Complex.I * ((s * y : ℝ) : ℂ) *
          (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ν₀ := by
  refine ((integrable_min_sq_one hν).const_mul (max (3 * s ^ 2) 2)).mono' ?_ ?_
  · have hlin : Measurable (fun y : ℝ ↦ ((s * y : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)
    have hexp : Measurable (fun y : ℝ ↦ Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul hlin)
    have hind : Measurable (fun y : ℝ ↦
        Complex.I * ((s * y : ℝ) : ℂ) *
          (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) :=
      (measurable_const.mul hlin).mul
        (Complex.continuous_ofReal.measurable.comp measurable_unitIccInd)
    exact ((hexp.sub measurable_const).sub hind).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y ↦ norm_levyJumpIntegrand_le s y

/-- Exact real-part representation of `levyExponent`:
`Re(K(s)) = (1/2) s² b₀ + ∫ (1 - cos(s y)) ν₀(dy)`. -/
theorem re_levyExponent_eq (a₀ b₀ : ℝ) {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) (s : ℝ) :
    (levyExponent a₀ b₀ ν₀ s).re =
      (1 / 2 : ℝ) * s ^ 2 * b₀ + ∫ y : ℝ, (1 - Real.cos (s * y)) ∂ν₀ := by
  rw [levyExponent_def]
  have hint := integrable_levyJumpKernel hν s
  have hre_int : (∫ y : ℝ,
      (Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) - 1 -
        Complex.I * ((s * y : ℝ) : ℂ) *
          (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ∂ν₀).re =
      ∫ y : ℝ, (Real.cos (s * y) - 1) ∂ν₀ := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, mul_comm Complex.I ((s * y : ℝ) : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, mul_one,
      zero_mul, add_zero, sub_zero]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, neg_zero,
    zero_add, hre_int]
  rw [sub_eq_add_neg, ← integral_neg]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)

/-- Nonnegativity of the real part of `levyExponent` for `0 ≤ b₀` and any Lévy measure `ν₀`. -/
theorem re_levyExponent_nonneg (a₀ : ℝ) {b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) (s : ℝ) :
    0 ≤ (levyExponent a₀ b₀ ν₀ s).re := by
  rw [re_levyExponent_eq a₀ b₀ hν s]
  exact add_nonneg (by positivity)
    (integral_nonneg fun y ↦ sub_nonneg.mpr (Real.cos_le_one (s * y)))

/-- Conjugate symmetry `K(-s) = star (K(s))` of `levyExponent`. -/
theorem levyExponent_neg (a₀ b₀ : ℝ) (ν₀ : Measure ℝ) (s : ℝ) :
    levyExponent a₀ b₀ ν₀ (-s) = star (levyExponent a₀ b₀ ν₀ s) := by
  rw [levyExponent_def, levyExponent_def]
  have hint_conj : (∫ y : ℝ,
      (Complex.exp (Complex.I * ((-s * y : ℝ) : ℂ)) - 1 -
        Complex.I * ((-s * y : ℝ) : ℂ) *
          (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ∂ν₀) =
      star (∫ y : ℝ,
        (Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) - 1 -
          Complex.I * ((s * y : ℝ) : ℂ) *
            (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ∂ν₀) := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have harg : Complex.I * ((-s * y : ℝ) : ℂ) = starRingEnd ℂ (Complex.I * ((s * y : ℝ) : ℂ)) := by
      simp
    rw [harg, Complex.exp_conj]
    simp
  rw [hint_conj]
  simp

/-- Evenness `Re(K(-s)) = Re(K(s))` of the real part of `levyExponent`. -/
theorem re_levyExponent_neg (a₀ b₀ : ℝ) (ν₀ : Measure ℝ) (s : ℝ) :
    (levyExponent a₀ b₀ ν₀ (-s)).re = (levyExponent a₀ b₀ ν₀ s).re := by
  rw [levyExponent_neg, Complex.star_def, Complex.conj_re]

private lemma isNegativeDefiniteFun_neg_levyJumpIntegrand (y : ℝ) :
    Complex.IsNegativeDefiniteFun (fun s : ℝ ↦ -levyJumpIntegrand s y) := by
  have h1 : Complex.IsNegativeDefiniteFun
      (fun s : ℝ ↦ (1 : ℂ) - Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) := by
    let L : ℝ →+ ℝ := AddMonoidHom.mulRight y
    have hnd : Complex.IsNegativeDefiniteFun
        (fun s : ℝ ↦ -(Complex.I * ((L s : ℝ) : ℂ))) :=
      Complex.isNegativeDefiniteFun_neg_I_mul_addMonoidHom L
    have hpd : TauCeti.IsPositiveDefiniteSub
        (fun s : ℝ ↦ Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) := by
      simpa [L] using hnd.isPositiveDefiniteSub_exp_neg_mul zero_le_one
    simpa using Complex.isNegativeDefiniteFun_const_sub_of_isPositiveDefiniteSub hpd
  have h2 : Complex.IsNegativeDefiniteFun
      (fun s : ℝ ↦ Complex.I * ((s * y : ℝ) : ℂ) * ((unitIccInd y : ℝ) : ℂ)) := by
    let L₂ : ℝ →+ ℝ := AddMonoidHom.mulRight (y * unitIccInd y)
    refine (Complex.isNegativeDefiniteFun_I_mul_addMonoidHom L₂).congr fun s ↦ ?_
    simp [L₂]
    ring
  refine (h1.add h2).congr fun s ↦ ?_
  unfold levyJumpIntegrand
  ring

private lemma isNegativeDefiniteFun_neg_integral_jump {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) :
    Complex.IsNegativeDefiniteFun (fun s : ℝ ↦ -∫ y : ℝ, levyJumpIntegrand s y ∂ν₀) := by
  rw [Complex.isNegativeDefiniteFun_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∀ y : ℝ, levyJumpIntegrand 0 y = 0 := fun y ↦ by simp [levyJumpIntegrand]
    simp [h0]
  · intro s
    have hconj : ∀ y : ℝ, -levyJumpIntegrand (-s) y = star (-levyJumpIntegrand s y) :=
      fun y ↦ (isNegativeDefiniteFun_neg_levyJumpIntegrand y).map_neg s
    simp_rw [← integral_neg, hconj, Complex.star_def, integral_conj]
  · intro n x c hc
    have hint_ij (i j : Fin n) :
        Integrable (fun y : ℝ ↦ c i * star (c j) * (-levyJumpIntegrand (x i - x j) y)) ν₀ :=
      ((integrable_levyJumpKernel hν (x i - x j)).neg).const_mul (c i * star (c j))
    have hint_j (i : Fin n) :
        Integrable (fun y : ℝ ↦
          ∑ j : Fin n, c i * star (c j) * (-levyJumpIntegrand (x i - x j) y)) ν₀ :=
      integrable_finsetSum _ fun j _ ↦ hint_ij i j
    have hint_all :
        Integrable (fun y : ℝ ↦
          ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (-levyJumpIntegrand (x i - x j) y)) ν₀ :=
      integrable_finsetSum _ fun i _ ↦ hint_j i
    have hsum_eq :
        (∑ i : Fin n, ∑ j : Fin n,
          c i * star (c j) * (-∫ y : ℝ, levyJumpIntegrand (x i - x j) y ∂ν₀)) =
        ∫ y : ℝ, (∑ i : Fin n, ∑ j : Fin n,
          c i * star (c j) * (-levyJumpIntegrand (x i - x j) y)) ∂ν₀ := by
      rw [integral_finsetSum _ fun i _ ↦ hint_j i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_neg]
    rw [hsum_eq, ← neg_nonneg, Complex.nonneg_iff]
    have hpt (y : ℝ) :
        0 ≤ -(∑ i : Fin n, ∑ j : Fin n,
          c i * star (c j) * (-levyJumpIntegrand (x i - x j) y)) :=
      neg_nonneg.mpr ((isNegativeDefiniteFun_neg_levyJumpIntegrand y).fin_sum_nonpos x hc)
    refine ⟨?_, ?_⟩
    · rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_all,
        ← integral_neg]
      exact integral_nonneg fun y ↦ (Complex.nonneg_iff.mp (hpt y)).1
    · symm
      rw [Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_all,
        ← integral_neg]
      exact integral_eq_zero_of_ae
        (Filter.Eventually.of_forall fun y ↦ ((Complex.nonneg_iff.mp (hpt y)).2).symm)

/-- The Lévy–Khintchine exponent `levyExponent a₀ b₀ ν₀` is negative definite on `ℝ`. -/
theorem isNegativeDefiniteFun_levyExponent (a₀ : ℝ) {b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) :
    Complex.IsNegativeDefiniteFun (levyExponent a₀ b₀ ν₀) := by
  have hdrift : Complex.IsNegativeDefiniteFun
      (fun s : ℝ ↦ -(Complex.I * ((s * a₀ : ℝ) : ℂ))) :=
    Complex.isNegativeDefiniteFun_neg_I_mul_addMonoidHom (AddMonoidHom.mulRight a₀)
  have hgauss : Complex.IsNegativeDefiniteFun
      (fun s : ℝ ↦ (((1 / 2 : ℝ) * s ^ 2 * b₀ : ℝ) : ℂ)) := by
    have hr : 0 ≤ (1 / 2 : ℝ) * b₀ := mul_nonneg (by positivity) hb
    refine (Complex.isNegativeDefiniteFun_sq_ofReal.smul hr).congr fun s ↦ ?_
    rw [Complex.real_smul]
    push_cast
    ring
  have hjump := isNegativeDefiniteFun_neg_integral_jump hν
  refine ((hdrift.add hgauss).add hjump).congr fun s ↦ ?_
  rw [levyExponent_def]
  unfold levyJumpIntegrand unitIccInd
  ring

/-- Continuity of `levyExponent a₀ b₀ ν₀` on `ℝ`. -/
theorem continuous_levyExponent (a₀ : ℝ) {b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) :
    Continuous (levyExponent a₀ b₀ ν₀) := by
  refine (isNegativeDefiniteFun_levyExponent a₀ hb hν).continuous_of_continuousAt_zero ?_
  have hjump0 : ContinuousAt (fun s : ℝ ↦ ∫ y : ℝ, levyJumpIntegrand s y ∂ν₀) 0 := by
    rw [ContinuousAt]
    have h0 : (∫ y : ℝ, levyJumpIntegrand 0 y ∂ν₀) = ∫ y : ℝ, (0 : ℂ) ∂ν₀ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [levyJumpIntegrand]
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ 3 * min (y ^ 2) 1) ?_ ?_ ((integrable_min_sq_one hν).const_mul 3) ?_
    · exact Filter.Eventually.of_forall fun s ↦ (integrable_levyJumpKernel hν s).1
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      have hs1 : |s| < 1 := by simpa [Real.dist_eq] using hs
      have hsq : s ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hs1]
      have hmax : max (3 * s ^ 2) 2 ≤ 3 := max_le (by linarith) (by norm_num)
      exact Filter.Eventually.of_forall fun y ↦
        (norm_levyJumpIntegrand_le s y).trans
          (mul_le_mul_of_nonneg_right hmax (le_min (sq_nonneg y) zero_le_one))
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hcont_y : Continuous (fun s : ℝ ↦ levyJumpIntegrand s y) := by
        unfold levyJumpIntegrand
        fun_prop
      simpa [levyJumpIntegrand] using hcont_y.tendsto 0
  have hdrift0 : ContinuousAt
      (fun s : ℝ ↦ -(Complex.I * ((s * a₀ : ℝ) : ℂ)) + (((1 / 2 : ℝ) * s ^ 2 * b₀ : ℝ) : ℂ)) 0 := by
    fun_prop
  have heq : levyExponent a₀ b₀ ν₀ = fun s : ℝ ↦
      (-(Complex.I * ((s * a₀ : ℝ) : ℂ)) + (((1 / 2 : ℝ) * s ^ 2 * b₀ : ℝ) : ℂ)) -
        ∫ y : ℝ, levyJumpIntegrand s y ∂ν₀ := by
    ext s
    rw [levyExponent_def]
    rfl
  rw [heq]
  exact hdrift0.sub hjump0

/-- The real part of `levyExponent`, viewed in `ℂ`, is negative definite on `ℝ`. -/
theorem isNegativeDefiniteFun_re_levyExponent (a₀ : ℝ) {b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) :
    Complex.IsNegativeDefiniteFun (fun s : ℝ ↦ (((levyExponent a₀ b₀ ν₀ s).re : ℝ) : ℂ)) :=
  (isNegativeDefiniteFun_levyExponent a₀ hb hν).re_isNegativeDefiniteFun

/-- Continuity of `s ↦ (levyExponent a₀ b₀ ν₀ s).re` on `ℝ`. -/
theorem continuous_re_levyExponent (a₀ : ℝ) {b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) :
    Continuous (fun s : ℝ ↦ (levyExponent a₀ b₀ ν₀ s).re) :=
  Complex.continuous_re.comp (continuous_levyExponent a₀ hb hν)

end LevyExponent

/-! ### Schilling's inequalities and errata counterexamples on `EuclideanSpace ℝ (Fin d)` -/

section Schilling

/-- Nonnegativity of the real part, conjugate symmetry, and Schilling's Cauchy–Schwarz inequalities
for negative definite functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem lemma1_schilling {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : Complex.IsNegativeDefiniteFun ψ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (ψ x).re ∧
      ψ x = star (ψ (-x)) ∧
      ‖ψ x + ψ y - ψ (x + y)‖ ≤ 2 * Real.sqrt (ψ x).re * Real.sqrt (ψ y).re ∧
      ‖ψ x + star (ψ y) - ψ (x - y)‖ ≤ 2 * Real.sqrt (ψ x).re * Real.sqrt (ψ y).re ∧
      |(ψ x).re + (ψ y).re - (ψ (x + y)).re| ≤ 2 * Real.sqrt (ψ x).re * Real.sqrt (ψ y).re ∧
      |(ψ x).re + (ψ y).re - (ψ (x - y)).re| ≤ 2 * Real.sqrt (ψ x).re * Real.sqrt (ψ y).re :=
  ⟨hψ.re_nonneg x, by rw [hψ.map_neg x, star_star], hψ.norm_add_sub_add_le x y,
    hψ.norm_add_star_sub_sub_le x y, hψ.abs_re_add_sub_add_le x y,
    hψ.abs_re_add_sub_sub_le x y⟩

/-- Minimum real-part lower bound `(√Re ψ(x) - √Re ψ(y))² ≤ min(Re ψ(x + y), Re ψ(x) + Re ψ(y))`
for negative definite functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem lemma2_schilling_min {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : Complex.IsNegativeDefiniteFun ψ) (x y : EuclideanSpace ℝ (Fin d)) :
    (Real.sqrt (ψ x).re - Real.sqrt (ψ y).re) ^ 2 ≤
      min (ψ (x + y)).re ((ψ x).re + (ψ y).re) := by
  simpa only [Complex.add_re] using hψ.sq_sqrt_re_sub_le_min_re x y

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` showing that omitting conjugation
on `ψ y` in the `x - y` norm bound fails for the continuous negative definite function
`ψ x = -i x₀`. -/
theorem lemma1_schilling_sub_counterexample :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) → ℂ) (x y : EuclideanSpace ℝ (Fin 1)),
      Continuous ψ ∧ Complex.IsNegativeDefiniteFun ψ ∧
        ¬ (‖ψ x + ψ y - ψ (x - y)‖ ≤ 2 * Real.sqrt (ψ x).re * Real.sqrt (ψ y).re) := by
  let L : EuclideanSpace ℝ (Fin 1) →+ ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap.toAddMonoidHom
  refine ⟨fun x ↦ -(Complex.I * ((L x : ℝ) : ℂ)), 0, EuclideanSpace.single 0 1, ?_,
    Complex.isNegativeDefiniteFun_neg_I_mul_addMonoidHom L, ?_⟩
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (0 : Fin 1)).continuous)).neg
  · dsimp only
    have hL0 : L 0 = 0 := map_zero L
    have hL1 : L (EuclideanSpace.single 0 1) = 1 := by simp [L]
    have hLsub : L (0 - EuclideanSpace.single 0 1) = -1 := by simp [L]
    rw [hL0, hL1, hLsub]
    simpa [neg_mul] using Complex.not_norm_neg_I_mul_add_sub_sub_le

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` showing that duplicating `(ψ x).re`
in place of `(ψ y).re` fails for the continuous negative definite function `ψ x = ‖x‖²`. -/
theorem lemma1_schilling_re_typo_counterexample :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) → ℂ) (x y : EuclideanSpace ℝ (Fin 1)),
      Continuous ψ ∧ Complex.IsNegativeDefiniteFun ψ ∧
        ¬ (|(ψ x).re + (ψ x).re - (ψ (x + y)).re| ≤
            2 * Real.sqrt (ψ x).re * Real.sqrt (ψ y).re) := by
  refine ⟨fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ), EuclideanSpace.single 0 1, 0,
    Complex.continuous_ofReal.comp (continuous_norm.pow 2), Complex.isNegativeDefiniteFun_norm_sq,
    ?_⟩
  simp

end Schilling

/-! ### `Λ`-integrability and properties of `sigmaSq`, `sigma`, `rho`, and `rhoTilde` -/

section LambdaAndCorrelation

private lemma min_one_mul_sq_le (c y : ℝ) :
    min (1 : ℝ) (y ^ 2 * c ^ 2) ≤ max 1 (c ^ 2) * min (y ^ 2) 1 := by
  by_cases hy : y ^ 2 ≤ 1
  · rw [min_eq_left hy]
    calc min (1 : ℝ) (y ^ 2 * c ^ 2) ≤ y ^ 2 * c ^ 2 := min_le_right _ _
      _ = c ^ 2 * y ^ 2 := mul_comm _ _
      _ ≤ max 1 (c ^ 2) * y ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg y)
  · push Not at hy
    rw [min_eq_right hy.le, mul_one]
    exact (min_le_left _ _).trans (le_max_left _ _)

private lemma integrable_min_one_mul_sq {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) (c : ℝ) :
    Integrable (fun y : ℝ ↦ min (1 : ℝ) (y ^ 2 * c ^ 2)) ν₀ := by
  refine ((integrable_min_sq_one hν).const_mul (max 1 (c ^ 2))).mono' ?_ ?_
  · exact (continuous_const.min ((continuous_id.pow 2).mul
      continuous_const)).measurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg (sq_nonneg y) (sq_nonneg c)))]
      exact min_one_mul_sq_le c y

private lemma abs_truncShift_le {u : ℝ} (hu : u ≠ 0) (y : ℝ) :
    |(unitIccInd (y * u) - unitIccInd y) * y| ≤
      (max 1 |u|⁻¹ / (min 1 |u|⁻¹) ^ 2) * min (y ^ 2) 1 := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hr_pos : 0 < min 1 |u|⁻¹ := lt_min zero_lt_one (inv_pos.mpr hu_pos)
  by_cases hy_small : |y| ≤ min 1 |u|⁻¹
  · have hy1 : |y| ≤ 1 := hy_small.trans (min_le_left _ _)
    have hyu1 : |y * u| ≤ 1 := by
      rw [abs_mul]
      calc |y| * |u| ≤ |u|⁻¹ * |u| :=
            mul_le_mul_of_nonneg_right (hy_small.trans (min_le_right _ _)) hu_pos.le
        _ = 1 := inv_mul_cancel₀ hu_pos.ne'
    rw [unitIccInd_of_abs_le_one hyu1, unitIccInd_of_abs_le_one hy1, sub_self, zero_mul, abs_zero]
    positivity
  · push Not at hy_small
    by_cases hy_large : max 1 |u|⁻¹ < |y|
    · have hy1 : 1 < |y| := (le_max_left _ _).trans_lt hy_large
      have hyu1 : 1 < |y * u| := by
        rw [abs_mul]
        calc 1 = |u|⁻¹ * |u| := (inv_mul_cancel₀ hu_pos.ne').symm
          _ < |y| * |u| :=
              mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt hy_large) hu_pos
      rw [unitIccInd_of_one_lt_abs hyu1, unitIccInd_of_one_lt_abs hy1, sub_self, zero_mul,
        abs_zero]
      positivity
    · push Not at hy_large
      have hind_le : |unitIccInd (y * u) - unitIccInd y| ≤ 1 := by
        unfold unitIccInd
        by_cases h1 : y * u ∈ Set.Icc (-1 : ℝ) 1 <;> by_cases h2 : y ∈ Set.Icc (-1 : ℝ) 1 <;>
          simp [h1, h2]
      have hmin_ge : (min 1 |u|⁻¹) ^ 2 ≤ min (y ^ 2) 1 := by
        refine le_min ?_ ?_
        · have h1 := sq_le_sq' (by linarith) hy_small.le
          simpa [sq_abs] using h1
        · have h1 : min 1 |u|⁻¹ ≤ 1 := min_le_left _ _
          nlinarith
      calc |(unitIccInd (y * u) - unitIccInd y) * y|
          = |unitIccInd (y * u) - unitIccInd y| * |y| := abs_mul _ _
        _ ≤ 1 * max 1 |u|⁻¹ := mul_le_mul hind_le hy_large (abs_nonneg _) zero_le_one
        _ = (max 1 |u|⁻¹ / (min 1 |u|⁻¹) ^ 2) * (min 1 |u|⁻¹) ^ 2 := by
            field_simp [hr_pos.ne']
        _ ≤ (max 1 |u|⁻¹ / (min 1 |u|⁻¹) ^ 2) * min (y ^ 2) 1 :=
            mul_le_mul_of_nonneg_left hmin_ge (by positivity)

private lemma integrable_truncShift {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) {u : ℝ}
    (hu : u ≠ 0) :
    Integrable (fun y : ℝ ↦ (unitIccInd (y * u) - unitIccInd y) * y) ν₀ := by
  refine ((integrable_min_sq_one hν).const_mul
      (max 1 |u|⁻¹ / (min 1 |u|⁻¹) ^ 2)).mono' ?_ ?_
  · exact (((measurable_unitIccInd.comp (measurable_id.mul_const u)).sub
      measurable_unitIccInd).mul measurable_id).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]
      exact abs_truncShift_le hu y

private lemma abs_scaleTruncShift_le {s : ℝ} (hs : s ≠ 0) (w : ℝ) :
    |(unitIccInd (s * w) - unitIccInd w) * (s * w)| ≤
      (max |s| 1 / (min 1 |s|⁻¹) ^ 2) * min (1 : ℝ) (w ^ 2) := by
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hr_pos : 0 < min 1 |s|⁻¹ := lt_min zero_lt_one (inv_pos.mpr hs_pos)
  by_cases hw_small : |w| ≤ min 1 |s|⁻¹
  · have hw1 : |w| ≤ 1 := hw_small.trans (min_le_left _ _)
    have hsw1 : |s * w| ≤ 1 := by
      rw [abs_mul]
      calc |s| * |w| ≤ |s| * |s|⁻¹ :=
            mul_le_mul_of_nonneg_left (hw_small.trans (min_le_right _ _)) hs_pos.le
        _ = 1 := mul_inv_cancel₀ hs_pos.ne'
    rw [unitIccInd_of_abs_le_one hsw1, unitIccInd_of_abs_le_one hw1, sub_self, zero_mul, abs_zero]
    positivity
  · push Not at hw_small
    by_cases hw_large : max 1 |s|⁻¹ < |w|
    · have hw1 : 1 < |w| := (le_max_left _ _).trans_lt hw_large
      have hsw1 : 1 < |s * w| := by
        rw [abs_mul]
        calc 1 = |s| * |s|⁻¹ := (mul_inv_cancel₀ hs_pos.ne').symm
          _ < |s| * |w| :=
              mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hw_large) hs_pos
      rw [unitIccInd_of_one_lt_abs hsw1, unitIccInd_of_one_lt_abs hw1, sub_self, zero_mul,
        abs_zero]
      positivity
    · push Not at hw_large
      have hind_le : |unitIccInd (s * w) - unitIccInd w| ≤ 1 := by
        unfold unitIccInd
        by_cases h1 : s * w ∈ Set.Icc (-1 : ℝ) 1 <;> by_cases h2 : w ∈ Set.Icc (-1 : ℝ) 1 <;>
          simp [h1, h2]
      have hsw_le : |s * w| ≤ max |s| 1 := by
        rw [abs_mul]
        calc |s| * |w| ≤ |s| * max 1 |s|⁻¹ := mul_le_mul_of_nonneg_left hw_large hs_pos.le
          _ = max (|s| * 1) (|s| * |s|⁻¹) := mul_max_of_nonneg 1 |s|⁻¹ hs_pos.le
          _ = max |s| 1 := by rw [mul_one, mul_inv_cancel₀ hs_pos.ne']
      have hmin_ge : (min 1 |s|⁻¹) ^ 2 ≤ min (1 : ℝ) (w ^ 2) := by
        refine le_min ?_ ?_
        · have h1 : min 1 |s|⁻¹ ≤ 1 := min_le_left _ _
          nlinarith
        · have h1 := sq_le_sq' (by linarith) hw_small.le
          simpa [sq_abs] using h1
      calc |(unitIccInd (s * w) - unitIccInd w) * (s * w)|
          = |unitIccInd (s * w) - unitIccInd w| * |s * w| := abs_mul _ _
        _ ≤ 1 * max |s| 1 := mul_le_mul hind_le hsw_le (abs_nonneg _) zero_le_one
        _ = (max |s| 1 / (min 1 |s|⁻¹) ^ 2) * (min 1 |s|⁻¹) ^ 2 := by
            field_simp [hr_pos.ne']
        _ ≤ (max |s| 1 / (min 1 |s|⁻¹) ^ 2) * min (1 : ℝ) (w ^ 2) :=
            mul_le_mul_of_nonneg_left hmin_ge (by positivity)

private lemma norm_truncJump_self_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1 -
      Complex.I * (u : ℂ) * ((unitIccInd u : ℝ) : ℂ)‖ ≤ 3 * min (1 : ℝ) (u ^ 2) := by
  by_cases hu : |u| ≤ 1
  · have hsq : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
    rw [unitIccInd_of_abs_le_one hu, min_eq_right hsq]
    simpa using norm_exp_I_sub_one_sub_I_le u
  · push Not at hu
    have hsq : 1 ≤ u ^ 2 := by
      have h1 := sq_le_sq' (by linarith) hu.le
      simpa [sq_abs] using h1
    rw [unitIccInd_of_one_lt_abs hu, min_eq_left hsq, mul_one]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero]
    have hexp : ‖Complex.exp (Complex.I * (u : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (u : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hexp, norm_one]; norm_num
      _ ≤ 3 := by norm_num

private lemma norm_levyExponent_mul_le (a₀ : ℝ) {b₀ : ℝ} (hb : 0 ≤ b₀)
    {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) {s : ℝ} (hs : s ≠ 0) (u : ℝ) :
    ‖levyExponent a₀ b₀ ν₀ (s * u)‖ ≤
      |s| * (|u| * |a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀|) +
        (1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 +
        (max |s| 1 / (min 1 |s|⁻¹) ^ 2 + 3 * max 1 (s ^ 2)) *
          ∫ y : ℝ, min (1 : ℝ) (y ^ 2 * u ^ 2) ∂ν₀ := by
  have hmin_nonneg : 0 ≤ ∫ y : ℝ, min (1 : ℝ) (y ^ 2 * u ^ 2) ∂ν₀ :=
    integral_nonneg fun y ↦ le_min zero_le_one (mul_nonneg (sq_nonneg y) (sq_nonneg u))
  by_cases hu : u = 0
  · subst hu
    simp only [mul_zero, levyExponent_zero, norm_zero, abs_zero, zero_mul, sq, add_zero]
    positivity
  · have hint_J1 := integrable_levyJumpKernel hν (s * u)
    have hint_shift1 := integrable_truncShift hν hu
    have hint_J2 : Integrable (fun y : ℝ ↦
        Complex.I * (((unitIccInd (y * u) - unitIccInd y) * (s * u * y) : ℝ) : ℂ)) ν₀ := by
      have heq : (fun y : ℝ ↦
          Complex.I * (((unitIccInd (y * u) - unitIccInd y) * (s * u * y) : ℝ) : ℂ)) =
          fun y : ℝ ↦ (Complex.I * ((s * u : ℝ) : ℂ)) *
            (((unitIccInd (y * u) - unitIccInd y) * y : ℝ) : ℂ) := by
        ext y; push_cast; ring
      rw [heq]
      exact (Complex.ofRealCLM.integrable_comp hint_shift1).const_mul _
    have hint_shift2 : Integrable (fun y : ℝ ↦
        (unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u))) ν₀ := by
      refine ((integrable_min_one_mul_sq hν u).const_mul
          (max |s| 1 / (min 1 |s|⁻¹) ^ 2)).mono' ?_ ?_
      · exact (((measurable_unitIccInd.comp
          (measurable_const.mul (measurable_id.mul_const u))).sub
            (measurable_unitIccInd.comp (measurable_id.mul_const u))).mul
              (measurable_const.mul (measurable_id.mul_const u))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          simpa [mul_pow] using abs_scaleTruncShift_le hs (y * u)
    have hint_J3 : Integrable (fun y : ℝ ↦
        Complex.I *
          (((unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) : ℝ) : ℂ)) ν₀ :=
      (Complex.ofRealCLM.integrable_comp hint_shift2).const_mul Complex.I
    have hint_rem : Integrable (fun y : ℝ ↦
        Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
          Complex.I * ((s * u * y : ℝ) : ℂ) *
            ((unitIccInd (s * u * y) : ℝ) : ℂ)) ν₀ := by
      have heq : (fun y : ℝ ↦
          Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
            Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)) =
          fun y : ℝ ↦ levyJumpIntegrand (s * u) y -
            Complex.I * (((unitIccInd (y * u) - unitIccInd y) * (s * u * y) : ℝ) : ℂ) -
            Complex.I *
              (((unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) : ℝ) : ℂ) := by
        ext y
        unfold levyJumpIntegrand
        have hmul : s * (y * u) = s * u * y := by ring
        rw [hmul]
        push_cast
        ring
      rw [heq]
      exact (hint_J1.sub hint_J2).sub hint_J3
    have hdecomp : levyExponent a₀ b₀ ν₀ (s * u) =
        (-(Complex.I * ((s * u *
            (a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀) : ℝ) : ℂ))) +
          (((1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 : ℝ) : ℂ) -
          Complex.I *
            (((∫ y : ℝ,
              (unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) ∂ν₀) : ℝ) : ℂ) -
          ∫ y : ℝ,
            (Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
              Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)) ∂ν₀ := by
      rw [levyExponent_def]
      have hJ_split : (∫ y : ℝ, levyJumpIntegrand (s * u) y ∂ν₀) =
          (∫ y : ℝ,
              (Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
                Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)) ∂ν₀) +
            (∫ y : ℝ,
              Complex.I * (((unitIccInd (y * u) - unitIccInd y) * (s * u * y) : ℝ) : ℂ) ∂ν₀) +
            ∫ y : ℝ, Complex.I *
              (((unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) : ℝ) : ℂ) ∂ν₀ := by
        have h12 : Integrable (fun y : ℝ ↦
            (Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
              Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)) +
            Complex.I * (((unitIccInd (y * u) - unitIccInd y) * (s * u * y) : ℝ) : ℂ)) ν₀ :=
          hint_rem.add hint_J2
        rw [← integral_add hint_rem hint_J2, ← integral_add h12 hint_J3]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        unfold levyJumpIntegrand
        have hmul : s * (y * u) = s * u * y := by ring
        rw [hmul]
        push_cast
        ring
      have hJ2_eq : (∫ y : ℝ,
          Complex.I * (((unitIccInd (y * u) - unitIccInd y) * (s * u * y) : ℝ) : ℂ) ∂ν₀) =
          Complex.I * ((s * u : ℝ) : ℂ) *
            (((∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀) : ℝ) : ℂ) := by
        have heq : (fun y : ℝ ↦
            Complex.I * (((unitIccInd (y * u) - unitIccInd y) * (s * u * y) : ℝ) : ℂ)) =
            fun y : ℝ ↦ (Complex.I * ((s * u : ℝ) : ℂ)) *
              Complex.ofRealCLM ((unitIccInd (y * u) - unitIccInd y) * y) := by
          ext y; simp; ring
        rw [heq, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_shift1]
        rfl
      have hJ3_eq : (∫ y : ℝ, Complex.I *
            (((unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) : ℝ) : ℂ) ∂ν₀) =
          Complex.I *
            (((∫ y : ℝ,
              (unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) ∂ν₀) : ℝ) : ℂ) := by
        have heq : (fun y : ℝ ↦ Complex.I *
              (((unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) : ℝ) : ℂ)) =
            fun y : ℝ ↦ Complex.I *
              Complex.ofRealCLM
                ((unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u))) := by
          ext y; rfl
        rw [heq, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_shift2]
        rfl
      change -(Complex.I * (((s * u) * a₀ : ℝ) : ℂ)) +
          (((1 / 2 : ℝ) * (s * u) ^ 2 * b₀ : ℝ) : ℂ) -
          (∫ y : ℝ, levyJumpIntegrand (s * u) y ∂ν₀) = _
      rw [hJ_split, hJ2_eq, hJ3_eq]
      push_cast
      ring
    rw [hdecomp]
    have h1 : ‖-(Complex.I * ((s * u *
          (a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀) : ℝ) : ℂ))‖ =
        |s| * (|u| * |a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀|) := by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, mul_assoc]
    have h2 : ‖(((1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 : ℝ) : ℂ)‖ =
        (1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖Complex.I * (((∫ y : ℝ,
          (unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) ∂ν₀) : ℝ) : ℂ)‖ ≤
        (max |s| 1 / (min 1 |s|⁻¹) ^ 2) * ∫ y : ℝ, min (1 : ℝ) (y ^ 2 * u ^ 2) ∂ν₀ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono hint_shift2.norm
        ((integrable_min_one_mul_sq hν u).const_mul _) fun y ↦ ?_
      rw [Real.norm_eq_abs]
      simpa [mul_pow] using abs_scaleTruncShift_le hs (y * u)
    have h4 : ‖∫ y : ℝ, (Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
          Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)) ∂ν₀‖ ≤
        (3 * max 1 (s ^ 2)) * ∫ y : ℝ, min (1 : ℝ) (y ^ 2 * u ^ 2) ∂ν₀ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono hint_rem.norm
        ((integrable_min_one_mul_sq hν u).const_mul _) fun y ↦ ?_
      calc ‖Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
            Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)‖
          ≤ 3 * min (1 : ℝ) ((s * u * y) ^ 2) := norm_truncJump_self_le (s * u * y)
        _ ≤ (3 * max 1 (s ^ 2)) * min (1 : ℝ) (y ^ 2 * u ^ 2) := by
            have hscale : min (1 : ℝ) ((s * u * y) ^ 2) ≤
                max 1 (s ^ 2) * min (1 : ℝ) (y ^ 2 * u ^ 2) := by
              by_cases hw : y ^ 2 * u ^ 2 ≤ 1
              · rw [min_eq_right hw]
                calc min (1 : ℝ) ((s * u * y) ^ 2) ≤ (s * u * y) ^ 2 := min_le_right _ _
                  _ = s ^ 2 * (y ^ 2 * u ^ 2) := by ring
                  _ ≤ max 1 (s ^ 2) * (y ^ 2 * u ^ 2) :=
                      mul_le_mul_of_nonneg_right (le_max_right _ _)
                        (mul_nonneg (sq_nonneg y) (sq_nonneg u))
              · push Not at hw
                rw [min_eq_left hw.le, mul_one]
                exact (min_le_left _ _).trans (le_max_left _ _)
            linarith
    calc ‖(-(Complex.I * ((s * u *
            (a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀) : ℝ) : ℂ))) +
            (((1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 : ℝ) : ℂ) -
            Complex.I * (((∫ y : ℝ,
              (unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) ∂ν₀) : ℝ) : ℂ) -
            ∫ y : ℝ, (Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
              Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)) ∂ν₀‖
        ≤ ‖(-(Complex.I * ((s * u *
              (a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀) : ℝ) : ℂ))) +
              (((1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 : ℝ) : ℂ) -
              Complex.I * (((∫ y : ℝ,
                (unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) ∂ν₀) : ℝ) : ℂ)‖ +
            ‖∫ y : ℝ, (Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
              Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)) ∂ν₀‖ :=
          norm_sub_le _ _
      _ ≤ ‖-(Complex.I * ((s * u *
              (a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀) : ℝ) : ℂ))‖ +
            ‖(((1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 : ℝ) : ℂ)‖ +
            ‖Complex.I * (((∫ y : ℝ,
              (unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) ∂ν₀) : ℝ) : ℂ)‖ +
            ‖∫ y : ℝ, (Complex.exp (Complex.I * ((s * u * y : ℝ) : ℂ)) - 1 -
              Complex.I * ((s * u * y : ℝ) : ℂ) * ((unitIccInd (s * u * y) : ℝ) : ℂ)) ∂ν₀‖ := by
          linarith [norm_sub_le (-(Complex.I * ((s * u *
              (a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀) : ℝ) : ℂ)) +
              (((1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 : ℝ) : ℂ))
            (Complex.I * (((∫ y : ℝ,
              (unitIccInd (s * (y * u)) - unitIccInd (y * u)) * (s * (y * u)) ∂ν₀) : ℝ) : ℂ)),
            norm_add_le (-(Complex.I * ((s * u *
              (a₀ + ∫ y : ℝ, (unitIccInd (y * u) - unitIccInd y) * y ∂ν₀) : ℝ) : ℂ)))
              ((((1 / 2 : ℝ) * s ^ 2 * b₀ * u ^ 2 : ℝ) : ℂ))]
      _ ≤ _ := by linarith

/-- Spatial integrability of `x ↦ levyExponent a₀ b₀ ν₀ (s * f x)` for any `Λ`-integrable kernel
`f`. -/
theorem integrable_levyExponent_mul {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (s : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ levyExponent a₀ b₀ ν₀ (s * f x)) volume := by
  by_cases hs : s = 0
  · subst hs
    simp only [zero_mul, levyExponent_zero]
    exact integrable_zero _ _ _
  · rcases (isLambdaIntegrable_def a₀ b₀ ν₀ f ▸ hf) with ⟨hf_meas, hf_drift, hf_gauss, hf_jump⟩
    have hgauss_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * s ^ 2 * b₀ * (f x) ^ 2) volume := by
      by_cases hb0 : b₀ = 0
      · subst hb0
        simp
      · have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * s ^ 2 * b₀ * (f x) ^ 2) =
            fun x ↦ ((1 / 2 : ℝ) * s ^ 2 / b₀) * (b₀ ^ 2 * (f x) ^ 2) := by
          ext x
          field_simp [hb0]
        rw [heq]
        exact hf_gauss.const_mul _
    let C : ℝ := max |s| 1 / (min 1 |s|⁻¹) ^ 2 + 3 * max 1 (s ^ 2)
    have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        |s| * (|f x| * |a₀ + ∫ y : ℝ, (unitIccInd (y * f x) - unitIccInd y) * y ∂ν₀|) +
          (1 / 2 : ℝ) * s ^ 2 * b₀ * (f x) ^ 2 +
          C * ∫ y : ℝ, min (1 : ℝ) (y ^ 2 * (f x) ^ 2) ∂ν₀) volume :=
      ((hf_drift.const_mul |s|).add hgauss_int).add (hf_jump.const_mul C)
    refine hdom.mono' ?_ ?_
    · exact ((continuous_levyExponent a₀ hb hν).measurable.comp
        (measurable_const.mul hf_meas)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x ↦ norm_levyExponent_mul_le a₀ hb hν hs (f x)

/-- Spatial integrability of the translated Moving-Average exponent
`x ↦ levyExponent a₀ b₀ ν₀ (s * f (t - x))`. -/
theorem integrable_levyExponent_mul_shift {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (t : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      levyExponent a₀ b₀ ν₀ (s * f (t - x))) volume :=
  (integrable_levyExponent_mul hb hν hf s).comp_sub_left t

/-- Spatial integrability of `x ↦ (levyExponent a₀ b₀ ν₀ (s * f (t - x))).re`. -/
theorem integrable_re_levyExponent_mul_shift {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (t : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (levyExponent a₀ b₀ ν₀ (s * f (t - x))).re) volume :=
  Complex.reCLM.integrable_comp (integrable_levyExponent_mul_shift hb hν hf t s)

/-- Translation invariance of the spatial integral of `Re(K(s * f(t - x)))`: for every shift
`t ∈ ℝ^d`, `∫ Re(K(s * f(t - x))) dx = sigmaSq a₀ b₀ ν₀ f s`. -/
theorem integral_re_levyExponent_mul_shift_eq_sigmaSq {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (levyExponent a₀ b₀ ν₀ (s * f (t - x))).re) =
      sigmaSq a₀ b₀ ν₀ f s := by
  rw [sigmaSq_def]
  have hsub (x : EuclideanSpace ℝ (Fin d)) : t - x = -(x - t) := (neg_sub x t).symm
  simp_rw [hsub]
  exact integral_sub_right_eq_self
    (fun y : EuclideanSpace ℝ (Fin d) ↦ (levyExponent a₀ b₀ ν₀ (s * f (-y))).re) t

/-- Nonnegativity of the squared scale functional `sigmaSq`. -/
theorem sigmaSq_nonneg {d : ℕ} (a₀ : ℝ) {b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    0 ≤ sigmaSq a₀ b₀ ν₀ f s := by
  rw [sigmaSq_def]
  exact integral_nonneg fun x ↦ re_levyExponent_nonneg a₀ hb hν (s * f (-x))

/-- Evenness `sigmaSq(-s) = sigmaSq(s)` of `sigmaSq`. -/
theorem sigmaSq_neg {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    sigmaSq a₀ b₀ ν₀ f (-s) = sigmaSq a₀ b₀ ν₀ f s := by
  rw [sigmaSq_def, sigmaSq_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [neg_mul, re_levyExponent_neg]

/-- Evenness `sigma(-s) = sigma(s)` of `sigma`. -/
theorem sigma_neg {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    sigma a₀ b₀ ν₀ f (-s) = sigma a₀ b₀ ν₀ f s := by
  rw [sigma_def, sigma_def, sigmaSq_neg]

/-- `sigma(s) ^ 2 = sigmaSq(s)` when `0 ≤ b₀` and `ν₀` is a Lévy measure. -/
theorem sigma_sq {d : ℕ} (a₀ : ℝ) {b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    sigma a₀ b₀ ν₀ f s ^ 2 = sigmaSq a₀ b₀ ν₀ f s := by
  rw [sigma_def, Real.sq_sqrt (sigmaSq_nonneg a₀ hb hν f s)]

/-- Spatial integrability of `√(Re K(s₁ f(t - x)) * Re K(s₂ f(-x)))` under `IsLambdaIntegrable`. -/
theorem integrable_sqrt_re_levyExponent_mul {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re)) volume := by
  have hf_meas := (isLambdaIntegrable_def a₀ b₀ ν₀ f ▸ hf).1
  have hint1 := integrable_re_levyExponent_mul_shift hb hν hf t s₁
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume := by
    simpa [zero_sub] using integrable_re_levyExponent_mul_shift hb hν hf 0 s₂
  have hsum : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re +
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume := hint1.add hint2
  refine (hsum.div_const 2).mono' ?_ ?_
  · have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re) :=
      (continuous_re_levyExponent a₀ hb hν).measurable.comp
        (measurable_const.mul (hf_meas.comp (measurable_const.sub measurable_id)))
    have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) :=
      (continuous_re_levyExponent a₀ hb hν).measurable.comp
        (measurable_const.mul (hf_meas.comp measurable_neg))
    exact (Real.continuous_sqrt.measurable.comp (hm1.mul hm2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have ha := re_levyExponent_nonneg a₀ hb hν (s₁ * f (t - x))
    have hb' := re_levyExponent_nonneg a₀ hb hν (s₂ * f (-x))
    rw [Real.sqrt_mul ha]
    have hsq := sq_nonneg (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re -
      Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re)
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb'] at hsq
    linarith

/-- Spatial integrability of `(√Re K(s₁ f(t - x)) - √Re K(s₂ f(-x)))²` under
`IsLambdaIntegrable`. -/
theorem integrable_sq_sqrt_re_levyExponent_sub {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re -
        Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) ^ 2) volume := by
  have hint1 := integrable_re_levyExponent_mul_shift hb hν hf t s₁
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume := by
    simpa [zero_sub] using integrable_re_levyExponent_mul_shift hb hν hf 0 s₂
  have hint_prod := (integrable_sqrt_re_levyExponent_mul hb hν hf t s₁ s₂).const_mul 2
  have hlin : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re +
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) -
        2 * Real.sqrt ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
          (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re)) volume := (hint1.add hint2).sub hint_prod
  refine hlin.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have ha := re_levyExponent_nonneg a₀ hb hν (s₁ * f (t - x))
  have hb' := re_levyExponent_nonneg a₀ hb hν (s₂ * f (-x))
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb', Real.sqrt_mul ha]
  ring

/-- Exact factorization `∫ √(Re K(s₁ f(t - x)) * Re K(s₂ f(-x))) dx = σ_f(s₁) σ_f(s₂) ρ_t(s₁, s₂)`,
including the degenerate case where `σ_f(s₁) = 0` or `σ_f(s₂) = 0`. -/
theorem integral_sqrt_re_levyExponent_eq {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d),
        Real.sqrt ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
          (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re)) =
      sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * rho a₀ b₀ ν₀ f t s₁ s₂ := by
  rw [rho_def]
  by_cases hprod : sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ = 0
  · rw [hprod, inv_zero, zero_mul]
    rcases mul_eq_zero.mp hprod with hs1 | hs2
    · have hsq1 : sigmaSq a₀ b₀ ν₀ f s₁ = 0 := by
        rw [← sigma_sq a₀ hb hν f s₁, hs1, sq, zero_mul]
      have hint1 := integrable_re_levyExponent_mul_shift hb hν hf t s₁
      have hint_eq : (∫ x : EuclideanSpace ℝ (Fin d),
          (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re) = 0 := by
        rw [integral_re_levyExponent_mul_shift_eq_sigmaSq, hsq1]
      have hae1 : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg
          (fun x ↦ re_levyExponent_nonneg a₀ hb hν (s₁ * f (t - x))) hint1).mp hint_eq
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae1] with x hx
      simp [hx]
    · have hsq2 : sigmaSq a₀ b₀ ν₀ f s₂ = 0 := by
        rw [← sigma_sq a₀ hb hν f s₂, hs2, sq, zero_mul]
      have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume := by
        simpa [zero_sub] using integrable_re_levyExponent_mul_shift hb hν hf 0 s₂
      have hae2 : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg
          (fun x ↦ re_levyExponent_nonneg a₀ hb hν (s₂ * f (-x))) hint2).mp
          (by simpa [sigmaSq_def] using hsq2)
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae2] with x hx
      simp [hx]
  · rw [← mul_assoc, mul_inv_cancel₀ hprod, one_mul]

/-- Exact expansion of `∫ (√Re K(s₁ f(t - x)) - √Re K(s₂ f(-x)))² dx` in terms of `sigmaSq`,
`sigma`, and `rho`. -/
theorem integral_sq_sqrt_re_levyExponent_sub_eq {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀)
    {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d),
        (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re -
          Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) ^ 2) =
      sigmaSq a₀ b₀ ν₀ f s₁ + sigmaSq a₀ b₀ ν₀ f s₂ -
        2 * (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * rho a₀ b₀ ν₀ f t s₁ s₂) := by
  have hint1 := integrable_re_levyExponent_mul_shift hb hν hf t s₁
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume := by
    simpa [zero_sub] using integrable_re_levyExponent_mul_shift hb hν hf 0 s₂
  have hsum : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re +
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume := hint1.add hint2
  have hint_prod := integrable_sqrt_re_levyExponent_mul hb hν hf t s₁ s₂
  have heq : (∫ x : EuclideanSpace ℝ (Fin d),
        (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re -
          Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re +
            (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) -
          2 * Real.sqrt ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
            (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have ha := re_levyExponent_nonneg a₀ hb hν (s₁ * f (t - x))
    have hb' := re_levyExponent_nonneg a₀ hb hν (s₂ * f (-x))
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb', Real.sqrt_mul ha]
    ring
  rw [heq, integral_sub hsum (hint_prod.const_mul 2), integral_add hint1 hint2,
    integral_const_mul, integral_re_levyExponent_mul_shift_eq_sigmaSq, ← sigmaSq_def,
    integral_sqrt_re_levyExponent_eq hb hν hf t s₁ s₂]

/-- Cauchy–Schwarz bound `rho a₀ b₀ ν₀ f t s₁ s₂ ≤ 1`. -/
theorem rho_le_one {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLambdaIntegrable a₀ b₀ ν₀ f)
    (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    rho a₀ b₀ ν₀ f t s₁ s₂ ≤ 1 := by
  by_cases hprod : sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ = 0
  · rw [rho_def, hprod, inv_zero, zero_mul]
    exact zero_le_one
  · rcases mul_ne_zero_iff.mp hprod with ⟨hs1_ne, hs2_ne⟩
    have hint1 := integrable_re_levyExponent_mul_shift hb hν hf t s₁
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume := by
      simpa [zero_sub] using integrable_re_levyExponent_mul_shift hb hν hf 0 s₂
    have hint_prod := integrable_sqrt_re_levyExponent_mul hb hν hf t s₁ s₂
    rw [rho_def, ← integral_const_mul]
    have hupper : (∫ x : EuclideanSpace ℝ (Fin d),
        ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re / sigmaSq a₀ b₀ ν₀ f s₁ +
          (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re / sigmaSq a₀ b₀ ν₀ f s₂) / 2) = 1 := by
      rw [integral_div, integral_add (hint1.div_const _) (hint2.div_const _),
        integral_div, integral_div, integral_re_levyExponent_mul_shift_eq_sigmaSq, ← sigmaSq_def]
      have hsq1 : sigmaSq a₀ b₀ ν₀ f s₁ ≠ 0 := by
        rw [← sigma_sq a₀ hb hν f s₁]
        exact pow_ne_zero 2 hs1_ne
      have hsq2 : sigmaSq a₀ b₀ ν₀ f s₂ ≠ 0 := by
        rw [← sigma_sq a₀ hb hν f s₂]
        exact pow_ne_zero 2 hs2_ne
      rw [div_self hsq1, div_self hsq2]
      norm_num
    rw [← hupper]
    refine integral_mono (hint_prod.const_mul _)
      (((hint1.div_const _).add (hint2.div_const _)).div_const 2) fun x ↦ ?_
    dsimp only
    have ha := re_levyExponent_nonneg a₀ hb hν (s₁ * f (t - x))
    have hb' := re_levyExponent_nonneg a₀ hb hν (s₂ * f (-x))
    have hsq := sq_nonneg
      (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re / sigma a₀ b₀ ν₀ f s₁ -
        Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re / sigma a₀ b₀ ν₀ f s₂)
    rw [sub_sq, div_pow, div_pow, Real.sq_sqrt ha, Real.sq_sqrt hb',
      sigma_sq a₀ hb hν f s₁, sigma_sq a₀ hb hν f s₂] at hsq
    rw [Real.sqrt_mul ha]
    have hrew : (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂)⁻¹ *
        (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
          Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) =
        (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re / sigma a₀ b₀ ν₀ f s₁) *
          (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re / sigma a₀ b₀ ν₀ f s₂) := by
      field_simp [hs1_ne, hs2_ne]
    linarith

/-- Nonnegativity of `rhoTilde a₀ b₀ ν₀ f t` under `IsLambdaIntegrable`. -/
theorem rhoTilde_nonneg {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLambdaIntegrable a₀ b₀ ν₀ f)
    (t : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rhoTilde a₀ b₀ ν₀ f t := by
  rw [rhoTilde_def]
  have hbdd : BddAbove (Set.range fun p : ℝ × ℝ ↦ rho a₀ b₀ ν₀ f t p.1 p.2) :=
    ⟨1, Set.forall_mem_range.mpr fun p ↦ rho_le_one hb hν hf t p.1 p.2⟩
  exact le_ciSup_of_le hbdd ((0 : ℝ), (0 : ℝ)) (by simp)

/-- Uniform upper bound `rhoTilde a₀ b₀ ν₀ f t ≤ 1` under `IsLambdaIntegrable`. -/
theorem rhoTilde_le_one {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLambdaIntegrable a₀ b₀ ν₀ f)
    (t : EuclideanSpace ℝ (Fin d)) :
    rhoTilde a₀ b₀ ν₀ f t ≤ 1 := by
  rw [rhoTilde_def]
  exact ciSup_le fun p ↦ rho_le_one hb hν hf t p.1 p.2

/-- Continuity of the lag map `t ↦ rho a₀ b₀ ν₀ f t s₁ s₂` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_rho {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (s₁ s₂ : ℝ) :
    Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ rho a₀ b₀ ν₀ f t s₁ s₂) := by
  have hf_meas := (isLambdaIntegrable_def a₀ b₀ ν₀ f ▸ hf).1
  let h₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (-x))).re
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re
  have hh₁_meas : AEStronglyMeasurable h₁ volume :=
    (Real.continuous_sqrt.measurable.comp
      ((continuous_re_levyExponent a₀ hb hν).measurable.comp
        (measurable_const.mul (hf_meas.comp measurable_neg)))).aestronglyMeasurable
  have hg₂_meas : AEStronglyMeasurable g₂ volume :=
    (Real.continuous_sqrt.measurable.comp
      ((continuous_re_levyExponent a₀ hb hν).measurable.comp
        (measurable_const.mul (hf_meas.comp measurable_neg)))).aestronglyMeasurable
  have hh₁_lp : MemLp h₁ 2 volume := by
    rw [memLp_two_iff_integrable_sq hh₁_meas]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (levyExponent a₀ b₀ ν₀ (s₁ * f (-x))).re) volume := by
      simpa [zero_sub] using integrable_re_levyExponent_mul_shift hb hν hf 0 s₁
    refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (Real.sq_sqrt (re_levyExponent_nonneg a₀ hb hν (s₁ * f (-x)))).symm
  have hg₂_lp : MemLp g₂ 2 volume := by
    rw [memLp_two_iff_integrable_sq hg₂_meas]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume := by
      simpa [zero_sub] using integrable_re_levyExponent_mul_shift hb hν hf 0 s₂
    refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (Real.sq_sqrt (re_levyExponent_nonneg a₀ hb hν (s₂ * f (-x)))).symm
  let u : EuclideanSpace ℝ (Fin d) → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun t ↦ Measure.translateLp volume 2 (-t) (hh₁_lp.toLp h₁)
  let v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hg₂_lp.toLp g₂
  have hu_cont : Continuous u :=
    (Measure.continuous_translateLp (by simp : (2 : ℝ≥0∞) ≠ ∞) (hh₁_lp.toLp h₁)).comp
      continuous_neg
  have hinner_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ ⟪u t, v⟫_ℝ) :=
    Continuous.inner hu_cont continuous_const
  have hrho_eq : (fun t : EuclideanSpace ℝ (Fin d) ↦ rho a₀ b₀ ν₀ f t s₁ s₂) =
      fun t ↦ (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂)⁻¹ * ⟪u t, v⟫_ℝ := by
    ext t
    rw [rho_def, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hh₁_lp.coeFn_translateLp_toLp (-t), hg₂_lp.coeFn_toLp] with x hx₁ hx₂
    change Real.sqrt ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) = v x * u t x
    rw [hx₁, hx₂, Real.sqrt_mul (re_levyExponent_nonneg a₀ hb hν (s₁ * f (t - x)))]
    have harg : -(x + -t) = t - x := by abel
    simp only [h₁, g₂, harg, mul_comm]
  rw [hrho_eq]
  exact continuous_const.mul hinner_cont

/-- Borel measurability of `t ↦ rhoTilde a₀ b₀ ν₀ f t` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_rhoTilde {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) :
    Measurable (rhoTilde a₀ b₀ ν₀ f) := by
  have hlsc : LowerSemicontinuous (rhoTilde a₀ b₀ ν₀ f) := by
    rw [show rhoTilde a₀ b₀ ν₀ f = fun t ↦ ⨆ p : ℝ × ℝ, rho a₀ b₀ ν₀ f t p.1 p.2 from
      funext fun t ↦ rhoTilde_def a₀ b₀ ν₀ f t]
    exact lowerSemicontinuous_ciSup
      (fun t ↦ ⟨1, Set.forall_mem_range.mpr fun p ↦ rho_le_one hb hν hf t p.1 p.2⟩)
      (fun p ↦ (continuous_rho hb hν hf p.1 p.2).lowerSemicontinuous)
  exact hlsc.measurable

/-- Borel measurability of `sublevelSet a₀ b₀ ν₀ f r`. -/
theorem measurableSet_sublevelSet {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (r : ℝ) :
    MeasurableSet (sublevelSet a₀ b₀ ν₀ f r) := by
  rw [sublevelSet_def]
  exact measurableSet_le (measurable_rhoTilde hb hν hf) measurable_const

/-- Borel measurability of `superlevelSet a₀ b₀ ν₀ f r`. -/
theorem measurableSet_superlevelSet {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLambdaIntegrable a₀ b₀ ν₀ f) (r : ℝ) :
    MeasurableSet (superlevelSet a₀ b₀ ν₀ f r) := by
  rw [superlevelSet_def]
  exact measurableSet_lt measurable_const (measurable_rhoTilde hb hν hf)

end LambdaAndCorrelation

end Papers.arxiv_2407_09205
