module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander G. Ramm, "On the Laplace
   transform", arXiv:2411.12932v1, https://arxiv.org/abs/2411.12932v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12932.Defs
public import Mathlib.Analysis.Analytic.Basic

import Papers.arxiv_2411_12932.BoundaryTransforms
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hypersingular Equation Laplace Quotient Bounds and Inversion (`arXiv:2411.12932`, Section 2(a))

Formalizes the analytic bounds, `Theorem1Hypotheses`, `Lemma1Hypotheses`, Bromwich inversion,
uniform boundedness, vanishing at `t ≤ 0` (including `h(0) = 0`), Laplace representation, and
`O(|p|^(-5/4))` asymptotic analysis of the Section 2(a) damped Laplace quotient
`Lh(p) = ℒ[f](p) / (1 + c₁ * p^(1/4))` with `c₁ := |Γ(-1/4)|`.

## Main declarations

- `Papers.«arxiv-2411.12932».section2a_c1_pos`,
  `Papers.«arxiv-2411.12932».section2a_denominator_norm_ge_rpow`,
  `Papers.«arxiv-2411.12932».section2a_denominator_norm_ge_one`: positivity of `c₁` and
  closed-right-half-plane denominator lower bounds.
- `Papers.«arxiv-2411.12932».section2a_quotient_norm_le`,
  `Papers.«arxiv-2411.12932».section2a_quotient_norm_le_rpow`,
  `Papers.«arxiv-2411.12932».section2a_quotient_analyticOn`,
  `Papers.«arxiv-2411.12932».section2a_quotient_theorem1Hypotheses`,
  `Papers.«arxiv-2411.12932».section2a_quotient_lemma1Hypotheses`: decay, analyticity, and
  standing-hypothesis verification for `Lh`.
- `Papers.«arxiv-2411.12932».section2a_quotient_bromwich_bounded`,
  `Papers.«arxiv-2411.12932».section2a_quotient_bromwich_eq_zero_of_nonpos`,
  `Papers.«arxiv-2411.12932».section2a_quotient_laplace_eq`: boundedness, `h(t) = 0` for `t ≤ 0`,
  and unilateral Laplace representation `Lh = ℒ[h]` under standard Lean axioms.
- `Papers.«arxiv-2411.12932».section2a_five_fourths_limit_disproof`,
  `Papers.«arxiv-2411.12932».section2a_five_fourths_tendsto_zero`,
  `Papers.«arxiv-2411.12932».section2a_zero_of_five_fourths_tendsto_zero`: refutation of
  `p^(5/4) * Lh(p) → 0` when `f(0) ≠ 0`, repair when `f(0) = 0`, and converse inference of
  `f(0) = 0` for `f ∈ C¹ ∩ W^{1,1}`.

## Source correspondence

In `main.tex`:
- Section 2(a) (`main.tex:191-199`): `section2a_c1_pos` through
  `section2a_zero_of_five_fourths_tendsto_zero`.

## Formalization notes

- On `main.tex:194-195`, the paper asserts `\lim_{|p| \to \infty} p^{5/4} L(h) = 0` for smooth
  rapidly decaying `f` without assuming `f(0) = 0`, and infers `f(0) = 0` from Lemma 1. In fact,
  for `f(t) = e⁻ᵗ` (`f(0) = 1`), `‖p‖^(5/4) * ‖L(h)(p)‖ → c₁⁻¹ ≠ 0`
  (`section2a_five_fourths_limit_disproof`). Under `f(0) = 0` with `f, f', f'' ∈ L¹`,
  `p^(5/4) * L(h)(p) → 0` (`section2a_five_fourths_tendsto_zero`), and conversely for
  `f ∈ C¹ ∩ W^{1,1}`, `p^(5/4) * L(h)(p) → 0` directly forces `f(0) = 0`
  (`section2a_zero_of_five_fourths_tendsto_zero`).
-/

public section

namespace Papers.arxiv_2411_12932

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Pointwise

/-! ### Denominator lower bounds and damped quotient decay -/

/-- The constant `c₁ := |Γ(-1/4)|` is strictly positive. -/
theorem section2a_c1_pos : 0 < |Real.Gamma (-(1 / 4 : ℝ))| := by
  refine abs_pos.mpr (Real.Gamma_ne_zero fun m hm ↦ ?_)
  rcases m with _ | m
  · norm_num at hm
  · have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    linarith

private lemma re_cpow_quarter_ge_half_norm {p : ℂ} (hp : 0 ≤ p.re) :
    (1 / 2 : ℝ) * ‖p‖ ^ (1 / 4 : ℝ) ≤ (p ^ ((1 : ℂ) / 4)).re := by
  by_cases hp0 : p = 0
  · subst hp0; rw [Complex.zero_cpow (by norm_num)]; simp [Real.zero_rpow]
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have harg : |p.arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.mpr hp
  have hre : (Complex.log p * ((1 : ℂ) / 4)).re = Real.log ‖p‖ * (1 / 4) := by
    rw [show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero, log_re]
  have him : (Complex.log p * ((1 : ℂ) / 4)).im = p.arg / 4 := by
    rw [show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, mul_im, ofReal_re, ofReal_im,
      log_im]
    ring
  rw [cpow_def_of_ne_zero hp0, Complex.exp_re, hre, him,
    ← Real.rpow_def_of_pos hp_pos (1 / 4 : ℝ), ← Real.cos_abs]
  have hcos : (1 / 2 : ℝ) ≤ Real.cos |p.arg / 4| := by
    rw [← Real.cos_pi_div_three]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [Real.pi_pos]
  nlinarith [Real.rpow_nonneg hp_pos.le (1 / 4 : ℝ)]

/-- On the closed right half-plane `0 ≤ Re(p)`, `1 + (c₁ / 2) * ‖p‖^(1/4) ≤ ‖1 + c₁ * p^(1/4)‖`
for any `c₁ > 0`. -/
theorem section2a_denominator_norm_ge_rpow {c₁ : ℝ} {p : ℂ} (hc₁ : 0 < c₁) (hp : 0 ≤ p.re) :
    1 + (c₁ / 2) * ‖p‖ ^ (1 / 4 : ℝ) ≤ ‖1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)‖ := by
  have hre : 1 + (c₁ / 2) * ‖p‖ ^ (1 / 4 : ℝ) ≤ (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)).re := by
    rw [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_left (re_cpow_quarter_ge_half_norm hp) hc₁.le]
  exact hre.trans (Complex.re_le_norm _)

/-- On the closed right half-plane `0 ≤ Re(p)`, any positive multiple `c₁ > 0` satisfies
`1 ≤ ‖1 + c₁ * p^(1/4)‖`. -/
theorem section2a_denominator_norm_ge_one {c₁ : ℝ} {p : ℂ} (hc₁ : 0 < c₁) (hp : 0 ≤ p.re) :
    1 ≤ ‖1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)‖ :=
  (le_add_of_nonneg_right (mul_nonneg (half_pos hc₁).le
    (Real.rpow_nonneg (norm_nonneg p) _))).trans (section2a_denominator_norm_ge_rpow hc₁ hp)

private lemma one_add_norm_mul_complexLaplace_le {f f' : ℝ → ℂ} {p : ℂ} (hp : 0 ≤ p.re)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume) :
    (1 + ‖p‖) * ‖LaplaceTransform.complexLaplace f p‖ ≤
      ‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖ := by
  have hf_lap := integrableOn_cexp_neg_mul_of_integrableOn hp hf_int
  have hf'_lap := integrableOn_cexp_neg_mul_of_integrableOn hp hf'_int
  have hibp := LaplaceTransform.complexLaplace_deriv_eq hcont hderiv hf_lap hf'_lap
  have hbound_lap : ∀ {g : ℝ → ℂ}, IntegrableOn g (Ioi 0) volume →
      ‖LaplaceTransform.complexLaplace g p‖ ≤ ∫ t in Ioi (0 : ℝ), ‖g t‖ := fun {g} hg ↦ by
    rw [LaplaceTransform.complexLaplace_def]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (integrableOn_cexp_neg_mul_of_integrableOn hp hg).norm hg.norm measurableSet_Ioi
      fun t ht ↦ ?_)
    rw [norm_mul, Complex.norm_exp, show (-p * (t : ℂ)).re = -p.re * t by simp]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ht.le))
  have hp_mul : ‖p‖ * ‖LaplaceTransform.complexLaplace f p‖ ≤
      ‖f 0‖ + ∫ t in Ioi (0 : ℝ), ‖f' t‖ := by
    have heq : p * LaplaceTransform.complexLaplace f p =
        LaplaceTransform.complexLaplace f' p + f 0 := by linear_combination -hibp
    rw [← norm_mul, heq]
    exact (norm_add_le _ _).trans (by linarith [hbound_lap hf'_int])
  rw [add_mul, one_mul]
  exact (add_le_add (hbound_lap hf_int) hp_mul).trans_eq (by ring)

/-- If `f : ℝ → ℂ` is continuous on `[0, ∞)` with derivative `f'` on `(0, ∞)` and both `f, f'`
are integrable on `(0, ∞)`, then for `c₁ > 0` and `0 ≤ Re(p)`, the damped Laplace quotient
satisfies `‖ℒ[f](p) / (1 + c₁ * p^(1/4))‖ ≤ (‖f 0‖ + ∫ ‖f‖ + ∫ ‖f'‖) / (1 + ‖p‖)`. -/
theorem section2a_quotient_norm_le {c₁ : ℝ} {f f' : ℝ → ℂ} {p : ℂ} (hc₁ : 0 < c₁)
    (hp : 0 ≤ p.re) (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume) :
    ‖LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))‖ ≤
      (‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖) / (1 + ‖p‖) := by
  have hden := section2a_denominator_norm_ge_one hc₁ hp
  have h1p := one_add_norm_mul_complexLaplace_le hp hcont hderiv hf_int hf'_int
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) hden).trans ((le_div_iff₀' (by positivity)).mpr h1p)

private lemma one_add_rpow_five_fourths_le {c₁ u : ℝ} (hc₁ : 0 < c₁) (hu : 0 ≤ u) :
    (min 1 (c₁ / 2) / 2) * (1 + u) ^ (5 / 4 : ℝ) ≤
      (1 + u) * (1 + (c₁ / 2) * u ^ (1 / 4 : ℝ)) := by
  set K : ℝ := min 1 (c₁ / 2)
  have hK : 0 < K := lt_min zero_lt_one (half_pos hc₁)
  have h1u : 0 < 1 + u := by linarith
  have h2_pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hq : (K / 2) * (1 + u) ^ (1 / 4 : ℝ) ≤ 1 + (c₁ / 2) * u ^ (1 / 4 : ℝ) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have hpow : (1 + u) ^ (1 / 4 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow h1u.le (by linarith) (by norm_num)).trans h2_pow
      have h1 : (K / 2) * (1 + u) ^ (1 / 4 : ℝ) ≤ K := by nlinarith
      exact h1.trans ((min_le_left 1 (c₁ / 2)).trans
        (le_add_of_nonneg_right (mul_nonneg (half_pos hc₁).le (Real.rpow_nonneg hu _))))
    · have hpow : (1 + u) ^ (1 / 4 : ℝ) ≤ 2 * u ^ (1 / 4 : ℝ) := by
        calc (1 + u) ^ (1 / 4 : ℝ) ≤ (2 * u) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow h1u.le (by linarith) (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := Real.mul_rpow zero_le_two hu
          _ ≤ 2 * u ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_pow (Real.rpow_nonneg hu _)
      have h1 : (K / 2) * (1 + u) ^ (1 / 4 : ℝ) ≤ K * u ^ (1 / 4 : ℝ) := by nlinarith
      have h2 : K * u ^ (1 / 4 : ℝ) ≤ (c₁ / 2) * u ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right 1 (c₁ / 2)) (Real.rpow_nonneg hu _)
      linarith
  have hsplit : (1 + u) ^ (5 / 4 : ℝ) = (1 + u) * (1 + u) ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h1u, Real.rpow_one]
  rw [hsplit]; nlinarith

/-- Uniform `O((1 + ‖p‖)^(-5/4))` bound on the closed right half-plane `0 ≤ Re(p)` for the damped
Laplace quotient `ℒ[f](p) / (1 + c₁ * p^(1/4))`. -/
theorem section2a_quotient_norm_le_rpow {c₁ : ℝ} {f f' : ℝ → ℂ} {p : ℂ} (hc₁ : 0 < c₁)
    (hp : 0 ≤ p.re) (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume) :
    ‖LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))‖ ≤
      (2 * (‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖) /
        min 1 (c₁ / 2)) * (1 + ‖p‖) ^ (-(5 / 4 : ℝ)) := by
  set M : ℝ := ‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖
  set K : ℝ := min 1 (c₁ / 2)
  have hK : 0 < K := lt_min zero_lt_one (half_pos hc₁)
  have hM : 0 ≤ M := by positivity
  have h1p := one_add_norm_mul_complexLaplace_le hp hcont hderiv hf_int hf'_int
  have hden := section2a_denominator_norm_ge_rpow hc₁ hp
  have hpow := one_add_rpow_five_fourths_le hc₁ (norm_nonneg p)
  have h1u : 0 < 1 + ‖p‖ := by positivity
  have hden_pos : 0 < 1 + (c₁ / 2) * ‖p‖ ^ (1 / 4 : ℝ) := by positivity
  rw [norm_div, Real.rpow_neg h1u.le, ← div_eq_mul_inv]
  calc ‖LaplaceTransform.complexLaplace f p‖ / ‖1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)‖
      ≤ ‖LaplaceTransform.complexLaplace f p‖ / (1 + (c₁ / 2) * ‖p‖ ^ (1 / 4 : ℝ)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden
    _ = ((1 + ‖p‖) * ‖LaplaceTransform.complexLaplace f p‖) /
          ((1 + ‖p‖) * (1 + (c₁ / 2) * ‖p‖ ^ (1 / 4 : ℝ))) := by
        rw [mul_div_mul_left _ _ h1u.ne']
    _ ≤ M / ((K / 2) * (1 + ‖p‖) ^ (5 / 4 : ℝ)) :=
        div_le_div₀ hM h1p (by positivity) hpow
    _ = (2 * M / K) / (1 + ‖p‖) ^ (5 / 4 : ℝ) := by
        field_simp [hK.ne', (Real.rpow_pos_of_pos h1u (5 / 4 : ℝ)).ne']

/-! ### Analyticity, Bromwich inversion, boundedness, and `h(0) = 0` -/

private lemma integrable_one_add_abs_rpow_neg_five_fourths (C : ℝ) :
    Integrable (fun y : ℝ ↦ C * (1 + |y|) ^ (-(5 / 4 : ℝ))) volume := by
  let g : ℝ → ℝ := fun y ↦ (1 + |y|) ^ (-(5 / 4 : ℝ))
  have hm : AEStronglyMeasurable g volume :=
    ((continuous_const.add continuous_abs).measurable.pow_const _).aestronglyMeasurable
  have h01 : IntegrableOn g (Ioo 0 1) volume :=
    (intervalIntegrable_const (a := (0 : ℝ)) (b := 1) (c := (1 : ℝ))).1.mono_set
      Ioo_subset_Ioc_self |>.mono' hm.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
        have h1y : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1y (by norm_num)))
  have h1 : IntegrableOn g (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) zero_lt_one).mono' hm.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ by
        have hy0 : 0 < y := zero_lt_one.trans hy
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          Real.rpow_neg (by positivity), Real.rpow_neg hy0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hy0 _)
          (Real.rpow_le_rpow hy0.le (by rw [abs_of_pos hy0]; linarith) (by norm_num)))
  let P : Set ℝ := Ioo 0 1 ∪ Ioi 1
  have hP : IntegrableOn g P volume := h01.union h1
  have hN : IntegrableOn g (-P) volume :=
    hP.comp_neg.norm.mono' hm.restrict (Eventually.of_forall fun y ↦ by
      simp [g, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + |y|) _)])
  have hS_null : volume ((-P ∪ P)ᶜ) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_)
      ((by simp : ({-1, 0, 1} : Set ℝ).Finite).measure_zero volume)
    simp only [P, mem_compl_iff, mem_union, Set.mem_neg, mem_Ioo, mem_Ioi, not_or, not_and,
      not_lt, mem_insert_iff, mem_singleton_iff] at hy ⊢
    rcases hy with ⟨⟨hn1, hn2⟩, hp1, hp2⟩
    rcases lt_trichotomy y 0 with hy0 | rfl | hpos
    · exact Or.inl (by linarith [hn1 (by linarith), hn2])
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (le_antisymm hp2 (hp1 hpos)))
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ]
    exact (hN.union hP).congr_set_ae (ae_eq_univ.mpr hS_null).symm
  exact hg_int.const_mul C

private lemma laplace_analyticOn_of_integrableOn {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume) :
    AnalyticOnNhd ℂ (LaplaceTransform.complexLaplace f) {p : ℂ | 0 < p.re} := by
  refine DifferentiableOn.analyticOnNhd (fun p₀ hp₀ ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  let r : ℝ := p₀.re / 2
  have hr : 0 < r := half_pos hp₀
  let K : ℂ → ℝ → ℂ := fun p t ↦ Complex.exp (-p * (t : ℂ)) * f t
  let K' : ℂ → ℝ → ℂ := fun p t ↦ -(t : ℂ) * Complex.exp (-p * (t : ℂ)) * f t
  have hp_re : ∀ p ∈ Metric.ball p₀ r, r ≤ p.re := fun p hp ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have h1 : -(p₀.re / 2) ≤ p.re - p₀.re := (abs_le.mp
      ((by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (p - p₀) :
        |p.re - p₀.re| ≤ ‖p - p₀‖).trans hp.le)).1
    dsimp only [r]; linarith
  have hmeas_K (p : ℂ) : AEStronglyMeasurable (K p) (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).restrict.mul hf_int.aestronglyMeasurable
  have hmeas_K' : AEStronglyMeasurable (K' p₀) (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).restrict.mul hf_int.aestronglyMeasurable
  have hbd : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ p ∈ Metric.ball p₀ r,
      ‖K' p t‖ ≤ r⁻¹ * ‖f t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht p hp
    have ht0 : 0 < t := ht
    have hmul_exp : r * t * Real.exp (-p.re * t) ≤ 1 := by
      calc r * t * Real.exp (-p.re * t)
          ≤ Real.exp (r * t) * Real.exp (-r * t) :=
            mul_le_mul (by linarith [Real.add_one_le_exp (r * t)])
              (Real.exp_le_exp.mpr (by nlinarith [hp_re p hp, ht0]))
              (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have hdiv : t * Real.exp (-p.re * t) ≤ r⁻¹ := by
      rw [← one_div, le_div_iff₀ hr]; linarith [hmul_exp]
    dsimp only [K']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      Complex.norm_exp, show (-p * (t : ℂ)).re = -p.re * t by simp]
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ p ∈ Metric.ball p₀ r,
      HasDerivAt (fun z : ℂ ↦ K z t) (K' p t) p := .of_forall fun t p _ ↦
    (((hasDerivAt_id p).neg.mul_const (t : ℂ)).cexp.mul_const (f t)).congr_deriv
      (by dsimp only [K']; simp only [Pi.neg_apply, id_eq]; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K')
    (Metric.ball_mem_nhds p₀ hr) (.of_forall hmeas_K)
    (integrableOn_cexp_neg_mul_of_integrableOn hp₀.le hf_int) hmeas_K' hbd
    (hf_int.norm.const_mul r⁻¹) hdiff).2
  rw [show LaplaceTransform.complexLaplace f = fun p ↦ ∫ t in Ioi (0 : ℝ), K p t from
    funext fun p ↦ LaplaceTransform.complexLaplace_def f p]
  exact hd.differentiableAt.differentiableWithinAt

private lemma laplace_continuousOn_re_nonneg_of_integrableOn {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume) :
    ContinuousOn (LaplaceTransform.complexLaplace f) {p : ℂ | 0 ≤ p.re} := by
  intro p₀ _
  simp only [ContinuousWithinAt, LaplaceTransform.complexLaplace_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ ‖f t‖)
    (eventually_nhdsWithin_of_forall fun p _ ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict.mul hf_int.aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun p (hp : 0 ≤ p.re) ↦
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [norm_mul, Complex.norm_exp, show (-p * (t : ℂ)).re = -p.re * t by simp]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ht.le)))
    hf_int.norm (Eventually.of_forall fun t ↦
      ((by fun_prop : ContinuousAt (fun p : ℂ ↦ Complex.exp (-p * (t : ℂ)) * f t)
        p₀).tendsto).mono_left nhdsWithin_le_nhds)

/-- For any `c₁ > 0` and `f ∈ L¹(0, ∞)`, the damped Laplace quotient
`p ↦ ℒ[f](p) / (1 + c₁ * p^(1/4))` is complex-analytic on `0 < Re(p)`. -/
theorem section2a_quotient_analyticOn {c₁ : ℝ} {f : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hf_int : IntegrableOn f (Ioi 0) volume) :
    AnalyticOnNhd ℂ
      (fun p : ℂ ↦ LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)))
      {p : ℂ | 0 < p.re} := by
  have hden_diff : DifferentiableOn ℂ (fun p : ℂ ↦ 1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))
      {p : ℂ | 0 < p.re} := fun p hp ↦
    ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_const (c₁ : ℂ)).mul
      (differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (Or.inl hp))))).differentiableWithinAt
  have hden_anal : AnalyticOnNhd ℂ (fun p : ℂ ↦ 1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))
      {p : ℂ | 0 < p.re} :=
    hden_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  exact (laplace_analyticOn_of_integrableOn hf_int).div hden_anal fun p hp ↦ fun h0 ↦ by
    have h1 := section2a_denominator_norm_ge_one hc₁ hp.le
    rw [h0, norm_zero] at h1; linarith

private lemma section2a_quotient_continuousOn {c₁ : ℝ} {f : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hf_int : IntegrableOn f (Ioi 0) volume) :
    ContinuousOn
      (fun p : ℂ ↦ LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)))
      {p : ℂ | 0 ≤ p.re} := by
  refine (laplace_continuousOn_re_nonneg_of_integrableOn hf_int).div ?_ fun p hp h0 ↦ by
    have h1 := section2a_denominator_norm_ge_one hc₁ hp
    rw [h0, norm_zero] at h1; linarith
  intro p hp
  have hcpow : ContinuousAt (fun q : ℂ ↦ q ^ ((1 : ℂ) / 4)) p :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hp) (by norm_num)
  exact (continuousAt_const.add (continuousAt_const.mul hcpow)).continuousWithinAt

/-- Under `c₁ > 0`, `f ∈ C([0, ∞))`, differentiability on `(0, ∞)`, and `f, f' ∈ L¹(0, ∞)`,
the damped Laplace quotient `Lh(p) = ℒ[f](p) / (1 + c₁ * p^(1/4))` satisfies
`Theorem1Hypotheses 0 Lh`. -/
theorem section2a_quotient_theorem1Hypotheses {c₁ : ℝ} {f f' : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume) :
    Theorem1Hypotheses 0
      (fun p : ℂ ↦ LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))) := by
  rw [theorem1Hypotheses_iff]
  refine ⟨le_rfl, section2a_quotient_analyticOn hc₁ hf_int, ?_, ?_⟩
  · rw [hasBoundaryLimitsAE_iff]
    refine .of_forall fun s ↦ ?_
    have hcw := section2a_quotient_continuousOn hc₁ hf_int ((0 : ℂ) + (s : ℂ) * I) (by simp)
    have htend : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + (s : ℂ) * I) (𝓝[>] (0 : ℝ))
        (𝓝[{p : ℂ | 0 ≤ p.re}] ((0 : ℂ) + (s : ℂ) * I)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((Complex.continuous_ofReal.continuousAt.tendsto.add tendsto_const_nhds).congr
          fun σ ↦ by simp).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun σ hσ ↦ by simpa using hσ.le⟩
    exact (hcw.tendsto.comp htend).congr (fun σ ↦ rfl)
  · rw [hasUniformHalfPlaneDecay_iff, tendsto_zero_iff_norm_tendsto_zero]
    set C : ℝ := 2 * (‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖) /
      min 1 (c₁ / 2)
    have hnorm_atTop : Tendsto (fun p : ℂ ↦ ‖p‖)
        (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 ≤ p.re}) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
    have h1p_atTop : Tendsto (fun p : ℂ ↦ 1 + ‖p‖)
        (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 ≤ p.re}) atTop :=
      tendsto_const_nhds.add_atTop hnorm_atTop
    have htend0 : Tendsto (fun p : ℂ ↦ C * (1 + ‖p‖) ^ (-(5 / 4 : ℝ)))
        (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 ≤ p.re}) (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp
        h1p_atTop).const_mul C
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
    filter_upwards [eventually_inf_principal.mpr (.of_forall fun _ hp ↦ hp)] with p hp
    exact section2a_quotient_norm_le_rpow hc₁ hp hcont hderiv hf_int hf'_int

/-- For any `1 < b < 5/4`, `c₁ > 0`, `f ∈ C([0, ∞))` differentiable on `(0, ∞)`, and
`f, f' ∈ L¹(0, ∞)`, the damped Laplace quotient satisfies `Lemma1Hypotheses b` (even without
assuming `f 0 = 0`). -/
theorem section2a_quotient_lemma1Hypotheses {b c₁ : ℝ} {f f' : ℝ → ℂ} (hb1 : 1 < b)
    (hb2 : b < 5 / 4) (hc₁ : 0 < c₁) (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume) :
    Lemma1Hypotheses b
      (fun p : ℂ ↦ LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))) := by
  let Lh : ℂ → ℂ := fun p ↦ LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))
  set C : ℝ := 2 * (‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖) /
    min 1 (c₁ / 2)
  have hK : 0 < min 1 (c₁ / 2) := lt_min zero_lt_one (half_pos hc₁)
  have hC : 0 ≤ C := by positivity
  rw [lemma1Hypotheses_iff]
  refine ⟨hb1, section2a_quotient_theorem1Hypotheses hc₁ hcont hderiv hf_int hf'_int, ?_, ?_⟩
  · have hcont_v : Continuous (fun s : ℝ ↦ Lh ((s : ℂ) * I)) :=
      (section2a_quotient_continuousOn hc₁ hf_int).comp_continuous (by fun_prop) fun _ ↦ by simp
    refine (integrable_one_add_abs_rpow_neg_five_fourths C).mono' hcont_v.aestronglyMeasurable
      (.of_forall fun s ↦ ?_)
    have hbd := section2a_quotient_norm_le_rpow hc₁ (p := (s : ℂ) * I) (by simp) hcont hderiv
      hf_int hf'_int
    have h1s : 1 + |s| ≤ 1 + ‖(s : ℂ) * I‖ := by
      simp [Complex.norm_real, Complex.norm_I]
    exact hbd.trans (mul_le_mul_of_nonneg_left (by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) h1s (by norm_num))) hC)
  · have hnorm_atTop : Tendsto (fun p : ℂ ↦ ‖p‖)
        (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
    have htend0 : Tendsto (fun p : ℂ ↦ C * ‖p‖ ^ (b - 5 / 4 : ℝ))
        (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop (sub_pos.mpr hb2)).comp hnorm_atTop).congr
        fun p ↦ by simp [neg_sub]).const_mul C
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ htend0
    filter_upwards [hnorm_atTop.eventually_gt_atTop 0,
      eventually_inf_principal.mpr (.of_forall fun _ hp ↦ hp)] with p hp_norm hp_re
    have hbd := section2a_quotient_norm_le_rpow hc₁ hp_re.le hcont hderiv hf_int hf'_int
    have hpow : (1 + ‖p‖) ^ (-(5 / 4 : ℝ)) ≤ ‖p‖ ^ (-(5 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hp_norm.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hp_norm _)
        (Real.rpow_le_rpow hp_norm.le (by linarith) (by norm_num))
    calc ‖p‖ ^ b * ‖Lh p‖
        ≤ ‖p‖ ^ b * (C * ‖p‖ ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hpow hC))
            (Real.rpow_nonneg hp_norm.le _)
      _ = C * ‖p‖ ^ (b - 5 / 4 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hp_norm, ← sub_eq_add_neg]

private lemma section2a_quotient_bromwich_props {c₁ : ℝ} {f f' : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume) :
    let Lh : ℂ → ℂ := fun p ↦
      LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))
    (∀ t : ℝ, ‖bromwichHalfPlane 0 Lh t‖ ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ,
      ‖(2 * (‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖) /
        min 1 (c₁ / 2)) * (1 + |y|) ^ (-(5 / 4 : ℝ))‖) ∧
    (∀ {t : ℝ}, t ≤ 0 → bromwichHalfPlane 0 Lh t = 0) ∧
    (∀ {p : ℂ}, 0 < p.re → Lh p = LaplaceTransform.complexLaplace (bromwichHalfPlane 0 Lh) p) := by
  intro Lh
  set C : ℝ := 2 * (‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖) /
    min 1 (c₁ / 2)
  have hK : 0 < min 1 (c₁ / 2) := lt_min zero_lt_one (half_pos hc₁)
  have hC : 0 ≤ C := by positivity
  refine bromwich_props_of_five_fourths hC (section2a_quotient_analyticOn hc₁ hf_int)
    (fun {ζ} hζ ↦ ?_) (integrable_one_add_abs_rpow_neg_five_fourths C)
    (fun {x y} hx _ ↦ ?_)
    ((theorem1Hypotheses_iff.mp
      (section2a_quotient_theorem1Hypotheses hc₁ hcont hderiv hf_int hf'_int)).2.2.1)
  · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hζ
    have hle : (1 + ‖ζ‖) ^ (-(5 / 4 : ℝ)) ≤ ‖ζ‖ ^ (-(5 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hnorm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnorm_pos _)
        (Real.rpow_le_rpow hnorm_pos.le (by linarith) (by norm_num))
    exact (section2a_quotient_norm_le_rpow hc₁ hζ.le hcont hderiv hf_int hf'_int).trans
      (mul_le_mul_of_nonneg_left hle hC)
  · have hy_le : |y| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
    have hle : (1 + ‖(x : ℂ) + (y : ℂ) * I‖) ^ (-(5 / 4 : ℝ)) ≤ (1 + |y|) ^ (-(5 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
    exact (section2a_quotient_norm_le_rpow hc₁ (by simpa using hx) hcont hderiv
      hf_int hf'_int).trans (mul_le_mul_of_nonneg_left hle hC)

/-- The Bromwich inversion `h := bromwichHalfPlane 0 Lh` of the damped Laplace quotient
`Lh(p) = ℒ[f](p) / (1 + c₁ * p^(1/4))` is uniformly bounded on `ℝ`. -/
theorem section2a_quotient_bromwich_bounded {c₁ : ℝ} {f f' : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume) :
    ∃ M : ℝ, ∀ t : ℝ, ‖bromwichHalfPlane 0 (fun p : ℂ ↦
      LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))) t‖ ≤ M :=
  ⟨_, (section2a_quotient_bromwich_props hc₁ hcont hderiv hf_int hf'_int).1⟩

/-- For all `t ≤ 0` (including `t = 0`), the Bromwich inversion `h := bromwichHalfPlane 0 Lh`
of the damped Laplace quotient vanishes. -/
theorem section2a_quotient_bromwich_eq_zero_of_nonpos {c₁ : ℝ} {f f' : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume)
    {t : ℝ} (ht : t ≤ 0) :
    bromwichHalfPlane 0 (fun p : ℂ ↦
      LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))) t = 0 :=
  (section2a_quotient_bromwich_props hc₁ hcont hderiv hf_int hf'_int).2.1 ht

/-- For every `p` with `0 < Re(p)`, the damped Laplace quotient equals the unilateral Laplace
transform of its Bromwich inversion `h := bromwichHalfPlane 0 Lh`. -/
theorem section2a_quotient_laplace_eq {c₁ : ℝ} {f f' : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume)
    {p : ℂ} (hp : 0 < p.re) :
    LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)) =
      LaplaceTransform.complexLaplace (bromwichHalfPlane 0 (fun q : ℂ ↦
        LaplaceTransform.complexLaplace f q / (1 + (c₁ : ℂ) * q ^ ((1 : ℂ) / 4)))) p :=
  (section2a_quotient_bromwich_props hc₁ hcont hderiv hf_int hf'_int).2.2 hp

/-- The damped Laplace quotient `Lh(p) = ℒ[f](p) / (1 + c₁ * p^(1/4))` satisfies
`Theorem1Conclusions 0 Lh (bromwichHalfPlane 0 Lh)`, proved via `lemma1_repaired` at
exponent `b = 9 / 8`. -/
theorem section2a_quotient_theorem1Conclusions {c₁ : ℝ} {f f' : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume) :
    Theorem1Conclusions 0
      (fun p : ℂ ↦ LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)))
      (bromwichHalfPlane 0 (fun q : ℂ ↦
        LaplaceTransform.complexLaplace f q / (1 + (c₁ : ℂ) * q ^ ((1 : ℂ) / 4)))) := by
  set C : ℝ := 2 * (‖f 0‖ + (∫ t in Ioi (0 : ℝ), ‖f t‖) + ∫ t in Ioi (0 : ℝ), ‖f' t‖) /
    min 1 (c₁ / 2)
  have hK : 0 < min 1 (c₁ / 2) := lt_min zero_lt_one (half_pos hc₁)
  have hC : 0 ≤ C := by positivity
  refine (lemma1_repaired (section2a_quotient_lemma1Hypotheses
      (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4)
      hc₁ hcont hderiv hf_int hf'_int)
    ⟨fun y : ℝ ↦ C * (1 + |y|) ^ (-(5 / 4 : ℝ)),
      integrable_one_add_abs_rpow_neg_five_fourths C, fun {x y} hx _ ↦ ?_⟩).1
  have hy_le : |y| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
  have hle : (1 + ‖(x : ℂ) + (y : ℂ) * I‖) ^ (-(5 / 4 : ℝ)) ≤ (1 + |y|) ^ (-(5 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  exact (section2a_quotient_norm_le_rpow hc₁ (by simpa using hx) hcont hderiv
    hf_int hf'_int).trans (mul_le_mul_of_nonneg_left hle hC)

/-! ### Asymptotics of `p^(5/4) * L(h)` and `f(0) = 0` -/

private lemma complexLaplace_exp_neg {p : ℂ} (hp : 0 ≤ p.re) :
    LaplaceTransform.complexLaplace (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) p = (1 + p)⁻¹ := by
  have h1p : 1 + p ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hre : 0 < (1 + p).re := by simp; linarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt
      (fun u : ℝ ↦ -(1 + p)⁻¹ * Complex.exp (-(1 + p) * (u : ℂ)))
      (Complex.exp (-p * (t : ℂ)) * Complex.exp (-(t : ℂ))) t := fun t _ ↦ by
    have hd := ((((hasDerivAt_id t).ofReal_comp).const_mul (-(1 + p))).cexp).const_mul (-(1 + p)⁻¹)
    refine hd.congr_deriv ?_
    calc -(1 + p)⁻¹ * (Complex.exp (-(1 + p) * (t : ℂ)) * (-(1 + p) * 1))
        = ((1 + p)⁻¹ * (1 + p)) * Complex.exp (-(1 + p) * (t : ℂ)) := by ring
      _ = Complex.exp (-p * (t : ℂ)) * Complex.exp (-(t : ℂ)) := by
          rw [inv_mul_cancel₀ h1p, one_mul, ← Complex.exp_add]
          congr 1; ring
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) * Complex.exp (-(t : ℂ)))
      (Ioi 0) volume := by
    refine integrableOn_cexp_neg_mul_of_integrableOn hp
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)).restrict
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by simp [Complex.norm_exp]))
  have htend : Tendsto (fun t : ℝ ↦ -(1 + p)⁻¹ * Complex.exp (-(1 + p) * (t : ℂ))) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = -(1 + p)⁻¹ * 0 by simp]
    refine tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hre_tend : Tendsto (fun t : ℝ ↦ Real.exp (-(1 + p).re * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const hre)).congr fun t ↦ by dsimp; ring)
    exact hre_tend.congr fun t ↦ by
      rw [Complex.norm_exp, show (-(1 + p) * (t : ℂ)).re = -(1 + p).re * t by simp]
  rw [LaplaceTransform.complexLaplace_def]
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop))
    hderiv hint htend
  simpa using hI

/-- Smooth rapidly decaying data `f(t) = e⁻ᵗ` (`f(0) = 1 ≠ 0`) violates the claim that
`lim_{|p| → ∞} p^(5/4) Lh(p) = 0`: instead `‖p‖^(5/4) * ‖Lh(p)‖ → c₁⁻¹ ≠ 0`, so neither
`‖p‖^(5/4) * ‖Lh(p)‖` nor `p^(5/4) * Lh(p)` tends to `0`. -/
theorem section2a_five_fourths_limit_disproof {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let f : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ))
    let Lh : ℂ → ℂ := fun p ↦
      LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))
    (Continuous f ∧ (∀ t : ℝ, HasDerivAt f (-f t) t) ∧
      IntegrableOn f (Ioi 0) volume ∧ IntegrableOn (fun t ↦ -f t) (Ioi 0) volume) ∧
    Tendsto (fun p : ℂ ↦ ‖p‖ ^ (5 / 4 : ℝ) * ‖Lh p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 c₁⁻¹) ∧
    ¬ Tendsto (fun p : ℂ ↦ p ^ ((5 : ℂ) / 4) * Lh p)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
  intro f Lh
  have hf_int : IntegrableOn f (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
        simp [f, Complex.norm_exp])
  have hf_props : Continuous f ∧ (∀ t : ℝ, HasDerivAt f (-f t) t) ∧
      IntegrableOn f (Ioi 0) volume ∧ IntegrableOn (fun t ↦ -f t) (Ioi 0) volume :=
    ⟨by fun_prop, fun t ↦ ((hasDerivAt_id t).ofReal_comp.neg.cexp).congr_deriv (by simp [f]),
      hf_int, hf_int.neg⟩
  have hnorm_atTop : Tendsto (fun p : ℂ ↦ ‖p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  have hratio1 : Tendsto (fun p : ℂ ↦ ‖p‖ / ‖1 + p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (Tendsto.inv_tendsto_atTop (tendsto_atTop_add_const_right _ (-1) hnorm_atTop))
    filter_upwards [hnorm_atTop.eventually_gt_atTop 1] with p hp
    have hden : ‖p‖ - 1 ≤ ‖1 + p‖ := by
      have := norm_sub_norm_le p (1 + p)
      have hdiff : ‖p - (1 + p)‖ = 1 := by simp
      linarith
    have h1p_pos : 0 < ‖1 + p‖ := lt_of_lt_of_le (sub_pos.mpr hp) hden
    rw [Real.norm_eq_abs, div_sub_one h1p_pos.ne', abs_div, abs_of_pos h1p_pos, ← one_div]
    exact div_le_div₀ zero_le_one (by simpa using abs_norm_sub_norm_le p (1 + p))
      (sub_pos.mpr hp) hden
  have hratio2 : Tendsto (fun p : ℂ ↦
      ‖1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)‖ / ‖p‖ ^ (1 / 4 : ℝ))
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 c₁) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend0 : Tendsto (fun p : ℂ ↦ (‖p‖ ^ (1 / 4 : ℝ))⁻¹)
        (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        hnorm_atTop)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
    filter_upwards [hnorm_atTop.eventually_gt_atTop 0] with p hp
    have hpow_pos : 0 < ‖p‖ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp _
    have hc_eq : ‖(c₁ : ℂ) * p ^ ((1 : ℂ) / 4)‖ = c₁ * ‖p‖ ^ (1 / 4 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₁.le,
        show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
    have hsub : ‖‖1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)‖ - c₁ * ‖p‖ ^ (1 / 4 : ℝ)‖ ≤ 1 := by
      rw [← hc_eq, Real.norm_eq_abs]
      simpa using abs_norm_sub_norm_le (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))
        ((c₁ : ℂ) * p ^ ((1 : ℂ) / 4))
    rw [Real.norm_eq_abs, div_sub' hpow_pos.ne', abs_div, abs_of_pos hpow_pos,
      ← Real.norm_eq_abs, mul_comm (‖p‖ ^ (1 / 4 : ℝ)) c₁]
    exact (div_le_div_of_nonneg_right hsub hpow_pos.le).trans_eq (one_div _)
  have hprod : Tendsto (fun p : ℂ ↦ ‖p‖ ^ (5 / 4 : ℝ) * ‖Lh p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 c₁⁻¹) := by
    have hinv2 := hratio2.inv₀ hc₁.ne'
    have hmul := hratio1.mul hinv2
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hnorm_atTop.eventually_gt_atTop 0,
      eventually_inf_principal.mpr (.of_forall fun _ hp ↦ hp)] with p hp_norm hp_re
    dsimp only [Lh]
    rw [complexLaplace_exp_neg hp_re.le, norm_div, norm_inv, inv_div,
      show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hp_norm, Real.rpow_one]
    ring
  refine ⟨hf_props, hprod, fun h0 ↦ ?_⟩
  have hnorm0 : Tendsto (fun p : ℂ ↦ ‖p ^ ((5 : ℂ) / 4) * Lh p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
    simpa using h0.norm
  have heq : (fun p : ℂ ↦ ‖p ^ ((5 : ℂ) / 4) * Lh p‖) =
      fun p : ℂ ↦ ‖p‖ ^ (5 / 4 : ℝ) * ‖Lh p‖ := funext fun p ↦ by
    rw [norm_mul, show ((5 : ℂ) / 4) = ((5 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  have : (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}).NeBot := cocompact_inf_halfplane_neBot
  exact (inv_ne_zero hc₁.ne') (tendsto_nhds_unique hprod (heq ▸ hnorm0))

/-- When `f(0) = 0`, `f, f' ∈ C([0, ∞))` with derivatives `f', f''` on `(0, ∞)`, and
`f, f', f'' ∈ L¹(0, ∞)`, then `p^(5/4) * Lh(p) → 0` as `|p| → ∞` in `0 < Re(p)`. -/
theorem section2a_five_fourths_tendsto_zero {c₁ : ℝ} {f f' f'' : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hf0 : f 0 = 0) (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hcont' : ContinuousOn f' (Ici 0))
    (hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume)
    (hf''_int : IntegrableOn f'' (Ioi 0) volume) :
    Tendsto (fun p : ℂ ↦ p ^ ((5 : ℂ) / 4) *
      (LaplaceTransform.complexLaplace f p / (1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4))))
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set M₂ : ℝ := ‖f' 0‖ + ∫ t in Ioi (0 : ℝ), ‖f'' t‖
  have hnorm_atTop : Tendsto (fun p : ℂ ↦ ‖p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  have htend0 : Tendsto (fun p : ℂ ↦ (2 * M₂ / c₁) * ‖p‖⁻¹)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hnorm_atTop).const_mul (2 * M₂ / c₁)
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
  filter_upwards [hnorm_atTop.eventually_gt_atTop 0,
    eventually_inf_principal.mpr (.of_forall fun _ hp ↦ hp)] with p hp_norm hp_re
  have hibp1 := LaplaceTransform.complexLaplace_deriv_eq hcont hderiv
    (integrableOn_cexp_neg_mul_of_integrableOn hp_re.le hf_int)
    (integrableOn_cexp_neg_mul_of_integrableOn hp_re.le hf'_int)
  have hibp2 := LaplaceTransform.complexLaplace_deriv_eq hcont' hderiv'
    (integrableOn_cexp_neg_mul_of_integrableOn hp_re.le hf'_int)
    (integrableOn_cexp_neg_mul_of_integrableOn hp_re.le hf''_int)
  have hsq : p ^ 2 * LaplaceTransform.complexLaplace f p =
      LaplaceTransform.complexLaplace f'' p + f' 0 := by
    linear_combination -p * hibp1 - hibp2 + p * hf0
  have hbd'' : ‖LaplaceTransform.complexLaplace f'' p‖ ≤ ∫ t in Ioi (0 : ℝ), ‖f'' t‖ := by
    rw [LaplaceTransform.complexLaplace_def]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (integrableOn_cexp_neg_mul_of_integrableOn hp_re.le hf''_int).norm hf''_int.norm
      measurableSet_Ioi fun t ht ↦ ?_)
    rw [norm_mul, Complex.norm_exp, show (-p * (t : ℂ)).re = -p.re * t by simp]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp_re.le) ht.le))
  have hnum : ‖p‖ ^ 2 * ‖LaplaceTransform.complexLaplace f p‖ ≤ M₂ := by
    rw [← norm_pow, ← norm_mul, hsq]
    exact (norm_add_le _ _).trans (by dsimp [M₂]; linarith)
  have hden : (c₁ / 2) * ‖p‖ ^ (1 / 4 : ℝ) ≤ ‖1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)‖ :=
    (le_add_of_nonneg_left zero_le_one).trans (section2a_denominator_norm_ge_rpow hc₁ hp_re.le)
  have hpow_split : ‖p‖ ^ (5 / 4 : ℝ) = ‖p‖ * ‖p‖ ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hp_norm, Real.rpow_one]
  rw [norm_mul, norm_div, show ((5 : ℂ) / 4) = ((5 / 4 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_real, hpow_split]
  have hden_pos : 0 < (c₁ / 2) * ‖p‖ ^ (1 / 4 : ℝ) :=
    mul_pos (half_pos hc₁) (Real.rpow_pos_of_pos hp_norm _)
  calc ‖p‖ * ‖p‖ ^ (1 / 4 : ℝ) *
        (‖LaplaceTransform.complexLaplace f p‖ / ‖1 + (c₁ : ℂ) * p ^ ((1 : ℂ) / 4)‖)
      ≤ ‖p‖ * ‖p‖ ^ (1 / 4 : ℝ) *
          (‖LaplaceTransform.complexLaplace f p‖ / ((c₁ / 2) * ‖p‖ ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden)
          (by positivity)
    _ = (2 / c₁) * (‖p‖ ^ 2 * ‖LaplaceTransform.complexLaplace f p‖) * ‖p‖⁻¹ := by
        field_simp [hc₁.ne', hp_norm.ne', (Real.rpow_pos_of_pos hp_norm (1 / 4 : ℝ)).ne']
    _ ≤ (2 / c₁) * M₂ * ‖p‖⁻¹ := by gcongr
    _ = (2 * M₂ / c₁) * ‖p‖⁻¹ := by ring

/-- Converse boundary vanishing: for `f ∈ C([0, ∞))` differentiable on `(0, ∞)` with
`f, f' ∈ L¹(0, ∞)`, vanishing of `σ^(5/4) * Lh(σ)` along `σ → ∞` implies `f(0) = 0`. -/
theorem section2a_zero_of_five_fourths_tendsto_zero {c₁ : ℝ} {f f' : ℝ → ℂ} (hc₁ : 0 < c₁)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf'_int : IntegrableOn f' (Ioi 0) volume)
    (hlim : Tendsto (fun σ : ℝ ↦ (σ : ℂ) ^ ((5 : ℂ) / 4) *
      (LaplaceTransform.complexLaplace f (σ : ℂ) /
        (1 + (c₁ : ℂ) * (σ : ℂ) ^ ((1 : ℂ) / 4)))) atTop (𝓝 0)) :
    f 0 = 0 := by
  have hσ_lap : Tendsto (fun σ : ℝ ↦
      (σ : ℂ) * LaplaceTransform.complexLaplace f (σ : ℂ)) atTop (𝓝 (f 0)) := by
    have hL' : Tendsto (fun σ : ℝ ↦ LaplaceTransform.complexLaplace f' (σ : ℂ)) atTop (𝓝 0) :=
      complexLaplace_tendsto_zero_atTop_of_integrableOn_exp (σ₀ := 0) (by
        have h : IntegrableOn (fun t : ℝ ↦ ‖f' t‖) (Ioi 0) volume := hf'_int.norm
        simpa using h)
    have hlim_sum := (tendsto_const_nhds (x := f 0)).add hL'
    rw [add_zero] at hlim_sum
    refine hlim_sum.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
    have hibp := LaplaceTransform.complexLaplace_deriv_eq hcont hderiv
      (integrableOn_cexp_neg_mul_of_integrableOn (p := (σ : ℂ)) (by simpa using hσ) hf_int)
      (integrableOn_cexp_neg_mul_of_integrableOn (p := (σ : ℂ)) (by simpa using hσ) hf'_int)
    linear_combination hibp
  have hinv_quarter : Tendsto (fun σ : ℝ ↦ (((σ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) + (c₁ : ℂ))⁻¹)
      atTop (𝓝 (c₁ : ℂ)⁻¹) := by
    have h0 : Tendsto (fun σ : ℝ ↦ ((σ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4))).congr fun _ ↦ rfl
    have hadd : Tendsto (fun σ : ℝ ↦ ((σ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) + (c₁ : ℂ))
        atTop (𝓝 (0 + (c₁ : ℂ))) := h0.add tendsto_const_nhds
    rw [zero_add] at hadd
    exact hadd.inv₀ (Complex.ofReal_ne_zero.mpr hc₁.ne')
  have hprod := hσ_lap.mul hinv_quarter
  have heq : (fun σ : ℝ ↦ (σ : ℂ) * LaplaceTransform.complexLaplace f (σ : ℂ) *
      (((σ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) + (c₁ : ℂ))⁻¹) =ᶠ[atTop]
      fun σ : ℝ ↦ (σ : ℂ) ^ ((5 : ℂ) / 4) *
        (LaplaceTransform.complexLaplace f (σ : ℂ) /
          (1 + (c₁ : ℂ) * (σ : ℂ) ^ ((1 : ℂ) / 4))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    have h54 : (σ : ℂ) ^ ((5 : ℂ) / 4) = ((σ ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
      rw [show ((5 : ℂ) / 4) = ((5 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hσ.le]
    have h14 : (σ : ℂ) ^ ((1 : ℂ) / 4) = ((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
      rw [show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hσ.le]
    have hpow1 : σ ^ (5 / 4 : ℝ) = σ * σ ^ (1 / 4 : ℝ) := by
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hσ, Real.rpow_one]
    have hpow2 : σ ^ (-(1 / 4 : ℝ)) * σ ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hσ, neg_add_cancel, Real.rpow_zero]
    have hsub_eq : 1 + (c₁ : ℂ) * ((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
        ((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((σ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) + (c₁ : ℂ)) := by
      calc 1 + (c₁ : ℂ) * ((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ)
          = ((σ ^ (-(1 / 4 : ℝ)) * σ ^ (1 / 4 : ℝ) : ℝ) : ℂ) +
              (c₁ : ℂ) * ((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by rw [hpow2, Complex.ofReal_one]
        _ = ((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((σ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) + (c₁ : ℂ)) := by
            push_cast; ring
    have h14c_ne : ((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hσ _).ne'
    have hmul_cancel : ((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((σ ^ (1 / 4 : ℝ) : ℝ) : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ h14c_ne
    rw [h54, h14, hpow1, Complex.ofReal_mul, hsub_eq,
      div_eq_mul_inv (LaplaceTransform.complexLaplace f (σ : ℂ)), mul_inv]
    linear_combination -(σ : ℂ) * LaplaceTransform.complexLaplace f (σ : ℂ) *
      (((σ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) + (c₁ : ℂ))⁻¹ * hmul_cancel
  have hzero : f 0 * (c₁ : ℂ)⁻¹ = 0 := tendsto_nhds_unique (hprod.congr' heq) hlim
  exact (mul_eq_zero.mp hzero).resolve_right (inv_ne_zero (Complex.ofReal_ne_zero.mpr hc₁.ne'))

end

end Papers.arxiv_2411_12932
