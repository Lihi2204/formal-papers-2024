module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Existence

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2402_01563.AppendixIntegration

/-!
# Autocovariance Function and Yule–Walker Equations for the Planar AR(1) Model

Explicit spectral integral formulas, closed-form axial autocovariances and variance, and
Yule–Walker recurrence conditions for wide-sense stationary solutions of
$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$ on $\mathbb{Z}^2$ under
standard Lean axioms:
1. Iterated complex exponential and real cosine spectral integrals for $\gamma_X(h_1, h_2)$.
2. Trigonometric slice decomposition of $g(\nu_1, \nu_2)$, inner reciprocal slice integral,
   three-branch formulas for $\alpha$ and $\beta$, closed-form axial autocovariances
   $\gamma_X(0, h_2) = \beta^{|h_2|} \sigma^2 / \sqrt{D}$ and
   $\gamma_X(h_1, 0) = \alpha^{|h_1|} \sigma^2 / \sqrt{D}$, common variance $\sigma^2 / \sqrt{D}$,
   and strict lag-$1$ bounds $|\gamma_X(1, 0)|, |\gamma_X(0, 1)| < \gamma_X(0, 0)$.
3. Fourier transfer relation for $\gamma_X(h_1, h_2) - a \gamma_X(h_1 - 1, h_2) -
   b \gamma_X(h_1, h_2 - 1) - c \gamma_X(h_1 - 1, h_2 - 1)$, half-plane vanishing of $\psi_{k,l}$,
   and the homogeneous Yule–Walker step equation.

## Source correspondence

- `\label{eq:acovf-via-integral-expl}`:
  `planarAutocov_eq_spectral_intervalIntegral_of_planarDiscriminant_pos`,
  `planarAutocov_eq_spectral_intervalIntegral_of_isPlanarARSol`,
  `planarAutocov_eq_cos_spectral_intervalIntegral_of_planarDiscriminant_pos`,
  `planarAutocov_eq_cos_spectral_intervalIntegral_of_isPlanarARSol`.
- `\label{ss:h1eq0}`,
  `\label{eq:def-auni}`: `one_add_sq_sq_sub_four_mul_sq_eq`,
  `one_add_sq_sq_sub_four_mul_sq_pos_of_planarDiscriminant_pos`,
  `planarDenom_const_term_pos_of_planarDiscriminant_pos`, `planarDenom_trig_discriminant_eq`,
  `planarDenom_trig_discriminant_pos_of_planarDiscriminant_pos`, `integral_inv_planarDenom_fst`,
  `forall_planarSlice_pos_iff`, `forall_planarSlice_neg_iff`,
  `planarBeta_eq_branches_of_planarDiscriminant_pos`,
  `planarAlpha_eq_branches_of_planarDiscriminant_pos`.
- `\label{eq:gX0h2}`, `\label{neq:g00more}`:
  `integral_exp_div_abs_planarSlice_snd`, `planarAutocov_zero_fst_of_planarDiscriminant_pos`,
  `planarAutocov_zero_fst_of_isPlanarARSol`, `planarAutocov_zero_zero_of_planarDiscriminant_pos`,
  `planarAutocov_zero_zero_of_isPlanarARSol`, `variance_eq_of_planarDiscriminant_pos`,
  `variance_eq_of_isPlanarARSol`, `planarAutocov_zero_snd_of_planarDiscriminant_pos`,
  `planarAutocov_zero_snd_of_isPlanarARSol`, `abs_planarAutocov_one_zero_lt_zero_zero`,
  `abs_planarAutocov_zero_one_lt_zero_zero`.
- `\label{eq:YW-step}`, `\label{eq:1dinte0}`:
  `planarAutocov_ar_sub_eq_mul_planarTransferCoeff`,
  `planarAutocov_ar_sub_eq_mul_planarTransferCoeff_of_isPlanarARSol`,
  `norm_add_cexp_lt_norm_one_sub_cexp_of_pos_mul`,
  `norm_one_sub_cexp_lt_norm_add_cexp_of_neg_mul`,
  `integral_exp_div_planarCharPoly_fst_eq_zero_of_pos_mul`,
  `integral_exp_div_planarCharPoly_fst_eq_zero_of_neg_mul`,
  `planarTransferCoeff_eq_zero_of_lt_zero_left_of_pos_mul`,
  `planarTransferCoeff_eq_zero_of_nonneg_left_of_neg_mul`,
  `planarTransferCoeff_eq_zero_of_lt_zero_right_of_pos_mul`,
  `planarTransferCoeff_eq_zero_of_nonneg_right_of_neg_mul`, `planarAutocov_yuleWalker_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ProbabilityTheory Real Topology

private lemma intervalIntegral_swap_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (hf : Continuous f) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2), f (x, y)) =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), ∫ x in (-1 / 2 : ℝ)..(1 / 2), f (x, y) :=
  intervalIntegral_intervalIntegral_swap ((hf.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private lemma abs_mul_cos_le (x θ : ℝ) : |x * Real.cos θ| ≤ |x| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one θ)

private lemma planarDiscriminant_swap (a b c : ℝ) :
    planarDiscriminant b a c = planarDiscriminant a b c := by
  simp only [planarDiscriminant_apply]; ring

private lemma planarBeta_swap (a b c : ℝ) : planarBeta b a c = planarAlpha a b c := by
  simp only [planarBeta_apply, planarAlpha_apply, planarDiscriminant_swap]
  rw [show 1 - b ^ 2 + a ^ 2 - c ^ 2 = 1 + a ^ 2 - b ^ 2 - c ^ 2 by ring,
    show 2 * (b * c + a) = 2 * (a + b * c) by ring]

private lemma planarCharPoly_swap (a b c ν₁ ν₂ : ℝ) :
    planarCharPoly b a c (ν₂, ν₁) = planarCharPoly a b c (ν₁, ν₂) := by
  simp only [planarCharPoly_apply]
  rw [show (ν₂ : ℂ) + (ν₁ : ℂ) = (ν₁ : ℂ) + (ν₂ : ℂ) by ring]; ring

private lemma planarDenom_swap (a b c ν₁ ν₂ : ℝ) :
    planarDenom b a c (ν₂, ν₁) = planarDenom a b c (ν₁, ν₂) := by
  simp only [planarDenom_apply, planarCharPoly_swap]

/-! ### Explicit spectral integral representation of the autocovariance function -/

section SpectralIntegrals

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- Iterated complex spectral integral formula for $\gamma_X(h_1, h_2)$ when $D > 0$. -/
theorem planarAutocov_eq_spectral_intervalIntegral_of_planarDiscriminant_pos
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ h₂ : ℤ) :
    ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
      ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        (σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) /
          (planarDenom a b c (ν₁, ν₂) : ℂ) := by
  rw [((integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos hD hε hX
    hsol).2).planarAutocov_eq_intervalIntegral h₁ h₂]
  refine intervalIntegral.integral_congr fun ν₁ _ ↦ intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
  rw [planarSpectralDensity_apply, Complex.ofReal_div]; ring

/-- Iterated complex spectral integral formula for $\gamma_X(h_1, h_2)$ when $\sigma^2 > 0$. -/
theorem planarAutocov_eq_spectral_intervalIntegral_of_isPlanarARSol
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ h₂ : ℤ) :
    ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
      ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        (σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) /
          (planarDenom a b c (ν₁, ν₂) : ℂ) :=
  planarAutocov_eq_spectral_intervalIntegral_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol h₁ h₂

/-- Real cosine spectral integral formula for $\gamma_X(h_1, h_2)$ when $D > 0$. -/
theorem planarAutocov_eq_cos_spectral_intervalIntegral_of_planarDiscriminant_pos
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) =
      ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        σSq * Real.cos (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) / planarDenom a b c (ν₁, ν₂) := by
  rw [((integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos hD hε hX
    hsol).2).planarAutocov_eq_cos_intervalIntegral h₁ h₂]
  refine intervalIntegral.integral_congr fun ν₁ _ ↦ intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
  rw [planarSpectralDensity_apply]; ring

/-- Real cosine spectral integral formula for $\gamma_X(h_1, h_2)$ when $\sigma^2 > 0$. -/
theorem planarAutocov_eq_cos_spectral_intervalIntegral_of_isPlanarARSol
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) =
      ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        σSq * Real.cos (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) / planarDenom a b c (ν₁, ν₂) :=
  planarAutocov_eq_cos_spectral_intervalIntegral_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol h₁ h₂

end SpectralIntegrals

/-! ### Axial autocovariances ($h_1 = 0$ and $h_2 = 0$), variance, and lag-$1$ bounds -/

/-- Sum-of-squares factorization
$(1 + a^2 + b^2 + c^2)^2 - 4(a c - b)^2 = ((a - c)^2 + (b + 1)^2)((a + c)^2 + (b - 1)^2)$. -/
theorem one_add_sq_sq_sub_four_mul_sq_eq (a b c : ℝ) :
    (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 4 * (a * c - b) ^ 2 =
      ((a - c) ^ 2 + (b + 1) ^ 2) * ((a + c) ^ 2 + (b - 1) ^ 2) := by ring

/-- Strict positivity of $(1 + a^2 + b^2 + c^2)^2 - 4(a c - b)^2$ when $D > 0$. -/
theorem one_add_sq_sq_sub_four_mul_sq_pos_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    0 < (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 4 * (a * c - b) ^ 2 := by
  have hrel : (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 4 * (a * c - b) ^ 2 =
      planarDiscriminant a b c + 4 * ((a + b * c) ^ 2 + (a * b + c) ^ 2) := by
    simp only [planarDiscriminant_apply]; ring
  nlinarith [sq_nonneg (a + b * c), sq_nonneg (a * b + c)]

/-- When $D > 0$, $A(\nu_2) = 1 + a^2 + b^2 + c^2 + 2(a c - b)\cos(2\pi \nu_2) > 0$. -/
theorem planarDenom_const_term_pos_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (ν₂ : ℝ) :
    0 < 1 + a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * c - b) * Real.cos (2 * Real.pi * ν₂) := by
  have hpos := one_add_sq_sq_sub_four_mul_sq_pos_of_planarDiscriminant_pos hD
  have habs : |2 * (a * c - b)| < 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
    simpa [abs_of_pos (by positivity : 0 < 1 + a ^ 2 + b ^ 2 + c ^ 2)] using
      sq_lt_sq.mp (by linarith : (2 * (a * c - b)) ^ 2 < (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2)
  linarith [abs_mul_cos_le (2 * (a * c - b)) (2 * Real.pi * ν₂),
    neg_abs_le (2 * (a * c - b) * Real.cos (2 * Real.pi * ν₂))]

/-- Trigonometric identity $A(\nu_2)^2 - B(\nu_2)^2 - C(\nu_2)^2 =
(1 - a^2 + b^2 - c^2 - 2(a c + b)\cos(2\pi \nu_2))^2$ for the slice coefficients of $g$. -/
theorem planarDenom_trig_discriminant_eq (a b c ν₂ : ℝ) :
    (1 + a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * c - b) * Real.cos (2 * Real.pi * ν₂)) ^ 2 -
        (2 * ((b * c - a) + (a * b - c) * Real.cos (2 * Real.pi * ν₂))) ^ 2 -
        (2 * (a * b + c) * Real.sin (2 * Real.pi * ν₂)) ^ 2 =
      (1 - a ^ 2 + b ^ 2 - c ^ 2 - 2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂)) ^ 2 := by
  linear_combination -4 * (a * b + c) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * ν₂)

private lemma two_mul_abs_lt_abs_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    |2 * (a * c + b)| < |1 - a ^ 2 + b ^ 2 - c ^ 2| := by
  have hident := sq_sub_four_mul_sq_eq_planarDiscriminant_second a b c
  exact sq_lt_sq.mp (by linarith)

/-- Strict positivity of $(1 - a^2 + b^2 - c^2 - 2(a c + b)\cos(2\pi \nu_2))^2$ when $D > 0$. -/
theorem planarDenom_trig_discriminant_pos_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (ν₂ : ℝ) :
    0 < (1 - a ^ 2 + b ^ 2 - c ^ 2 - 2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂)) ^ 2 := by
  have habs := two_mul_abs_lt_abs_of_planarDiscriminant_pos hD
  have hcos := abs_mul_cos_le (2 * (a * c + b)) (2 * Real.pi * ν₂)
  exact sq_pos_of_ne_zero fun h0 ↦ by linarith [congrArg abs (sub_eq_zero.mp h0)]

/-- Inner slice integral evaluation
$\int_{-1/2}^{1/2} g(\nu_1, \nu_2)^{-1} \, d\nu_1 =
|1 - a^2 + b^2 - c^2 - 2(a c + b)\cos(2\pi \nu_2)|^{-1}$ when $D > 0$. -/
theorem integral_inv_planarDenom_fst {a b c : ℝ} (hD : 0 < planarDiscriminant a b c)
    (ν₂ : ℝ) :
    ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), (planarDenom a b c (ν₁, ν₂))⁻¹ =
      |1 - a ^ 2 + b ^ 2 - c ^ 2 - 2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂)|⁻¹ := by
  set A := 1 + a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * c - b) * Real.cos (2 * Real.pi * ν₂)
  set B := 2 * ((b * c - a) + (a * b - c) * Real.cos (2 * Real.pi * ν₂))
  set C := 2 * (a * b + c) * Real.sin (2 * Real.pi * ν₂)
  have hpt (ν₁ : ℝ) : planarDenom a b c (ν₁, ν₂) =
      A + B * Real.cos (2 * Real.pi * ν₁) + C * Real.sin (2 * Real.pi * ν₁) := by
    rw [planarDenom_eq_trig]; dsimp only [A, B, C]; ring
  have hA : 0 < A := planarDenom_const_term_pos_of_planarDiscriminant_pos hD ν₂
  have hdisc := planarDenom_trig_discriminant_eq a b c ν₂
  have hpos := planarDenom_trig_discriminant_pos_of_planarDiscriminant_pos hD ν₂
  simp_rw [hpt]
  rw [integral_inv_add_cos_add_sin hA (by dsimp only [A, B, C]; linarith)]
  dsimp only [A, B, C]; rw [hdisc, Real.sqrt_sq_eq_abs]

/-- When $D > 0$, $g_2(\nu_2) > 0$ for all $\nu_2$ if and only if $1 - a^2 + b^2 - c^2 > 0$. -/
theorem forall_planarSlice_pos_iff {a b c : ℝ} (hD : 0 < planarDiscriminant a b c) :
    (∀ ν₂ : ℝ, 0 < 1 - a ^ 2 + b ^ 2 - c ^ 2 - 2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂)) ↔
      0 < 1 - a ^ 2 + b ^ 2 - c ^ 2 := by
  refine ⟨fun h ↦ ?_, fun hu ν₂ ↦ ?_⟩
  · have h1 := h (1 / 4)
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h1; linarith
  · have habs := abs_of_pos hu ▸ two_mul_abs_lt_abs_of_planarDiscriminant_pos hD
    linarith [abs_mul_cos_le (2 * (a * c + b)) (2 * Real.pi * ν₂),
      le_abs_self (2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂))]

/-- When $D > 0$, $g_2(\nu_2) < 0$ for all $\nu_2$ if and only if $1 - a^2 + b^2 - c^2 < 0$. -/
theorem forall_planarSlice_neg_iff {a b c : ℝ} (hD : 0 < planarDiscriminant a b c) :
    (∀ ν₂ : ℝ, 1 - a ^ 2 + b ^ 2 - c ^ 2 - 2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂) < 0) ↔
      1 - a ^ 2 + b ^ 2 - c ^ 2 < 0 := by
  refine ⟨fun h ↦ ?_, fun hu ν₂ ↦ ?_⟩
  · have h1 := h (1 / 4)
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h1; linarith
  · have habs := abs_of_neg hu ▸ two_mul_abs_lt_abs_of_planarDiscriminant_pos hD
    linarith [abs_mul_cos_le (2 * (a * c + b)) (2 * Real.pi * ν₂),
      neg_abs_le (2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂))]

private lemma two_mul_div_add_sign_sqrt_eq_branches {u v D : ℝ}
    (hD : 0 < D) (hident : u ^ 2 - 4 * v ^ 2 = D) :
    2 * v / (u + Real.sign u * Real.sqrt D) =
      if v = 0 then 0
      else if 0 < u then (u - Real.sqrt D) / (2 * v)
      else (u + Real.sqrt D) / (2 * v) := by
  have hu_ne : u ≠ 0 := by intro h0; subst h0; nlinarith
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  split_ifs with hv hu
  · simp [hv]
  · rw [Real.sign_of_pos hu, one_mul,
      div_eq_div_iff (by positivity) (mul_ne_zero two_ne_zero hv)]; nlinarith
  · have hun : u < 0 := lt_of_le_of_ne (not_lt.mp hu) hu_ne
    have hden_neg : u + -1 * Real.sqrt D < 0 := by linarith
    rw [Real.sign_of_neg hun, div_eq_div_iff hden_neg.ne (mul_ne_zero two_ne_zero hv)]; nlinarith

/-- Three-branch characterization of the vertical decay ratio $\beta$ when $D > 0$. -/
theorem planarBeta_eq_branches_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    planarBeta a b c =
      if a * c + b = 0 then 0
      else if 0 < 1 - a ^ 2 + b ^ 2 - c ^ 2 then
        (1 - a ^ 2 + b ^ 2 - c ^ 2 - Real.sqrt (planarDiscriminant a b c)) / (2 * (a * c + b))
      else
        (1 - a ^ 2 + b ^ 2 - c ^ 2 + Real.sqrt (planarDiscriminant a b c)) / (2 * (a * c + b)) :=
  two_mul_div_add_sign_sqrt_eq_branches hD
    (sq_sub_four_mul_sq_eq_planarDiscriminant_second a b c)

/-- Three-branch characterization of the horizontal decay ratio $\alpha$ when $D > 0$. -/
theorem planarAlpha_eq_branches_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    planarAlpha a b c =
      if a + b * c = 0 then 0
      else if 0 < 1 + a ^ 2 - b ^ 2 - c ^ 2 then
        (1 + a ^ 2 - b ^ 2 - c ^ 2 - Real.sqrt (planarDiscriminant a b c)) / (2 * (a + b * c))
      else
        (1 + a ^ 2 - b ^ 2 - c ^ 2 + Real.sqrt (planarDiscriminant a b c)) / (2 * (a + b * c)) :=
  two_mul_div_add_sign_sqrt_eq_branches hD
    (sq_sub_four_mul_sq_eq_planarDiscriminant_first a b c)

private lemma abs_planarSlice_eq_add_cos {a b c : ℝ} (hD : 0 < planarDiscriminant a b c) :
    let u := 1 - a ^ 2 + b ^ 2 - c ^ 2; let v := a * c + b
    let A₂ := |u|; let B₂ := -2 * Real.sign u * v
    |B₂| < A₂ ∧ A₂ ^ 2 - B₂ ^ 2 = planarDiscriminant a b c ∧
      -B₂ / (A₂ + Real.sqrt (A₂ ^ 2 - B₂ ^ 2)) = planarBeta a b c ∧
      ∀ ν₂ : ℝ, |u - 2 * v * Real.cos (2 * Real.pi * ν₂)| =
        A₂ + B₂ * Real.cos (2 * Real.pi * ν₂) := by
  intro u v A₂ B₂
  have hu_ne := one_sub_sq_add_sq_sub_sq_ne_zero_of_planarDiscriminant_pos hD
  have hident := sq_sub_four_mul_sq_eq_planarDiscriminant_second a b c
  have habs_uv := two_mul_abs_lt_abs_of_planarDiscriminant_pos hD
  have hsqrt_pos : 0 < Real.sqrt (planarDiscriminant a b c) := Real.sqrt_pos.mpr hD
  rcases lt_or_gt_of_ne hu_ne with hun | hup
  · have hs : Real.sign u = -1 := Real.sign_of_neg hun
    have hA₂ : A₂ = -u := abs_of_neg hun
    have hB₂ : B₂ = 2 * v := by dsimp only [B₂]; rw [hs]; ring
    have hsq : A₂ ^ 2 - B₂ ^ 2 = planarDiscriminant a b c := by rw [hA₂, hB₂]; linarith
    refine ⟨by rwa [hB₂], hsq, ?_, fun ν₂ ↦ ?_⟩
    · rw [hsq, hA₂, hB₂, planarBeta_apply]
      change -(2 * v) / (-u + _) = 2 * v / (u + Real.sign u * _)
      rw [hs, div_eq_div_iff (by linarith) (by linarith)]; ring
    · rw [abs_of_neg ((forall_planarSlice_neg_iff hD).mpr hun ν₂), hA₂, hB₂]; dsimp [u, v]; ring
  · have hs : Real.sign u = 1 := Real.sign_of_pos hup
    have hA₂ : A₂ = u := abs_of_pos hup
    have hB₂ : B₂ = -(2 * v) := by dsimp only [B₂]; rw [hs]; ring
    have hsq : A₂ ^ 2 - B₂ ^ 2 = planarDiscriminant a b c := by rw [hA₂, hB₂]; linarith
    refine ⟨by rwa [hB₂, abs_neg], hsq, ?_, fun ν₂ ↦ ?_⟩
    · rw [hsq, hA₂, hB₂, planarBeta_apply]
      change -(-(2 * v)) / (u + _) = 2 * v / (u + Real.sign u * _); rw [hs, one_mul, neg_neg]
    · rw [abs_of_pos ((forall_planarSlice_pos_iff hD).mpr hup ν₂), hA₂, hB₂]; dsimp [u, v]; ring

/-- Outer Fourier slice integral evaluation
$\int_{-1/2}^{1/2} \exp(2\pi \mathrm{i} h_2 \nu_2) / |g_2(\nu_2)| \, d\nu_2 =
\beta^{|h_2|} / \sqrt{D}$ when $D > 0$. -/
theorem integral_exp_div_abs_planarSlice_snd {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (h₂ : ℤ) :
    ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * h₂ * ν₂) /
        ((|1 - a ^ 2 + b ^ 2 - c ^ 2 -
          2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂)| : ℝ) : ℂ) =
      ((((planarBeta a b c) ^ h₂.natAbs / Real.sqrt (planarDiscriminant a b c) : ℝ) : ℂ)) := by
  obtain ⟨hBA, hsq, hroot, hpt⟩ := abs_planarSlice_eq_add_cos hD
  simp_rw [hpt]; rw [integral_exp_div_add_cos hBA h₂, hroot, hsq]

private lemma integral_cos_div_abs_planarSlice_snd {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (h₂ : ℤ) :
    ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
      Real.cos (2 * Real.pi * h₂ * ν₂) /
        |1 - a ^ 2 + b ^ 2 - c ^ 2 - 2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂)| =
      (planarBeta a b c) ^ h₂.natAbs / Real.sqrt (planarDiscriminant a b c) := by
  obtain ⟨hBA, hsq, hroot, hpt⟩ := abs_planarSlice_eq_add_cos hD
  simp_rw [hpt]; rw [integral_cos_div_add_cos hBA h₂, hroot, hsq]

section AxialAutocov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- Vertical autocovariance $\gamma_X(0, h_2) = \beta^{|h_2|} \sigma^2 / \sqrt{D}$ when $D > 0$. -/
theorem planarAutocov_zero_fst_of_planarDiscriminant_pos
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₂ : ℤ) :
    planarAutocov X P (0, h₂) =
      (planarBeta a b c) ^ h₂.natAbs * σSq / Real.sqrt (planarDiscriminant a b c) := by
  rw [planarAutocov_eq_cos_spectral_intervalIntegral_of_planarDiscriminant_pos hD hε hX hsol 0 h₂,
    intervalIntegral_swap_symm
      (fun q : ℝ × ℝ ↦ σSq * Real.cos (2 * Real.pi * ((0 : ℤ) * q.1 + h₂ * q.2)) /
        planarDenom a b c q)
      (Continuous.div (by fun_prop) (continuous_planarDenom a b c)
        fun q ↦ (planarDenom_pos_of_planarDiscriminant_pos hD q).ne')]
  have hinner (ν₂ : ℝ) :
      (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
        σSq * Real.cos (2 * Real.pi * ((0 : ℤ) * ν₁ + h₂ * ν₂)) / planarDenom a b c (ν₁, ν₂)) =
      σSq * (Real.cos (2 * Real.pi * h₂ * ν₂) /
        |1 - a ^ 2 + b ^ 2 - c ^ 2 - 2 * (a * c + b) * Real.cos (2 * Real.pi * ν₂)|) := by
    have hpt (ν₁ : ℝ) :
        σSq * Real.cos (2 * Real.pi * ((0 : ℤ) * ν₁ + h₂ * ν₂)) / planarDenom a b c (ν₁, ν₂) =
          (σSq * Real.cos (2 * Real.pi * h₂ * ν₂)) * (planarDenom a b c (ν₁, ν₂))⁻¹ := by
      rw [Int.cast_zero, zero_mul, zero_add, show 2 * Real.pi * ((h₂ : ℝ) * ν₂) =
        2 * Real.pi * h₂ * ν₂ by ring, div_eq_mul_inv]
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_inv_planarDenom_fst hD ν₂]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_cos_div_abs_planarSlice_snd hD h₂]; ring

/-- Vertical autocovariance $\gamma_X(0, h_2) = \beta^{|h_2|} \sigma^2 / \sqrt{D}$ when
$\sigma^2 > 0$. -/
theorem planarAutocov_zero_fst_of_isPlanarARSol
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₂ : ℤ) :
    planarAutocov X P (0, h₂) =
      (planarBeta a b c) ^ h₂.natAbs * σSq / Real.sqrt (planarDiscriminant a b c) :=
  planarAutocov_zero_fst_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol h₂

/-- Zero-lag autocovariance $\gamma_X(0, 0) = \sigma^2 / \sqrt{D}$ when $D > 0$. -/
theorem planarAutocov_zero_zero_of_planarDiscriminant_pos
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    planarAutocov X P (0, 0) = σSq / Real.sqrt (planarDiscriminant a b c) := by
  simpa using planarAutocov_zero_fst_of_planarDiscriminant_pos hD hε hX hsol 0

/-- Zero-lag autocovariance $\gamma_X(0, 0) = \sigma^2 / \sqrt{D}$ when $\sigma^2 > 0$. -/
theorem planarAutocov_zero_zero_of_isPlanarARSol
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    planarAutocov X P (0, 0) = σSq / Real.sqrt (planarDiscriminant a b c) :=
  planarAutocov_zero_zero_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol

/-- Common variance $\mathrm{Var}_P(X_p) = \sigma^2 / \sqrt{D}$ when $D > 0$. -/
theorem variance_eq_of_planarDiscriminant_pos
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (p : ℤ × ℤ) :
    Var[X p; P] = σSq / Real.sqrt (planarDiscriminant a b c) := by
  rw [← hX.planarAutocov_zero_eq_variance p,
    planarAutocov_zero_zero_of_planarDiscriminant_pos hD hε hX hsol]

/-- Common variance $\mathrm{Var}_P(X_p) = \sigma^2 / \sqrt{D}$ when $\sigma^2 > 0$. -/
theorem variance_eq_of_isPlanarARSol
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (p : ℤ × ℤ) :
    Var[X p; P] = σSq / Real.sqrt (planarDiscriminant a b c) :=
  variance_eq_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol p

/-- Horizontal autocovariance $\gamma_X(h_1, 0) = \alpha^{|h_1|} \sigma^2 / \sqrt{D}$ when
$D > 0$. -/
theorem planarAutocov_zero_snd_of_planarDiscriminant_pos
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ : ℤ) :
    planarAutocov X P (h₁, 0) =
      (planarAlpha a b c) ^ h₁.natAbs * σSq / Real.sqrt (planarDiscriminant a b c) := by
  have hD' : 0 < planarDiscriminant b a c := by rwa [planarDiscriminant_swap]
  rw [planarAutocov_eq_cos_spectral_intervalIntegral_of_planarDiscriminant_pos hD hε hX hsol h₁ 0]
  have hinner (ν₁ : ℝ) :
      (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        σSq * Real.cos (2 * Real.pi * (h₁ * ν₁ + (0 : ℤ) * ν₂)) / planarDenom a b c (ν₁, ν₂)) =
      σSq * (Real.cos (2 * Real.pi * h₁ * ν₁) /
        |1 - b ^ 2 + a ^ 2 - c ^ 2 - 2 * (b * c + a) * Real.cos (2 * Real.pi * ν₁)|) := by
    have hpt (ν₂ : ℝ) :
        σSq * Real.cos (2 * Real.pi * (h₁ * ν₁ + (0 : ℤ) * ν₂)) / planarDenom a b c (ν₁, ν₂) =
          (σSq * Real.cos (2 * Real.pi * h₁ * ν₁)) * (planarDenom b a c (ν₂, ν₁))⁻¹ := by
      rw [planarDenom_swap, Int.cast_zero, zero_mul, add_zero,
        show 2 * Real.pi * ((h₁ : ℝ) * ν₁) = 2 * Real.pi * h₁ * ν₁ by ring, div_eq_mul_inv]
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_inv_planarDenom_fst hD' ν₁]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_cos_div_abs_planarSlice_snd hD' h₁,
    planarBeta_swap, planarDiscriminant_swap]; ring

/-- Horizontal autocovariance $\gamma_X(h_1, 0) = \alpha^{|h_1|} \sigma^2 / \sqrt{D}$ when
$\sigma^2 > 0$. -/
theorem planarAutocov_zero_snd_of_isPlanarARSol
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ : ℤ) :
    planarAutocov X P (h₁, 0) =
      (planarAlpha a b c) ^ h₁.natAbs * σSq / Real.sqrt (planarDiscriminant a b c) :=
  planarAutocov_zero_snd_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol h₁

/-- Strict horizontal lag-$1$ bound $|\gamma_X(1, 0)| < \gamma_X(0, 0)$ when $\sigma^2 > 0$. -/
theorem abs_planarAutocov_one_zero_lt_zero_zero
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    |planarAutocov X P (1, 0)| < planarAutocov X P (0, 0) := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  rw [planarAutocov_zero_snd_of_planarDiscriminant_pos hD hε hX hsol 1,
    planarAutocov_zero_zero_of_planarDiscriminant_pos hD hε hX hsol]
  have hpos : 0 < σSq / Real.sqrt (planarDiscriminant a b c) := div_pos hσ (Real.sqrt_pos.mpr hD)
  simp only [Int.natAbs_one, pow_one, mul_div_assoc, abs_mul, abs_of_pos hpos]
  exact mul_lt_of_lt_one_left hpos (abs_planarAlpha_lt_one_of_planarDiscriminant_pos hD)

/-- Strict vertical lag-$1$ bound $|\gamma_X(0, 1)| < \gamma_X(0, 0)$ when $\sigma^2 > 0$. -/
theorem abs_planarAutocov_zero_one_lt_zero_zero
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    |planarAutocov X P (0, 1)| < planarAutocov X P (0, 0) := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  rw [planarAutocov_zero_fst_of_planarDiscriminant_pos hD hε hX hsol 1,
    planarAutocov_zero_zero_of_planarDiscriminant_pos hD hε hX hsol]
  have hpos : 0 < σSq / Real.sqrt (planarDiscriminant a b c) := div_pos hσ (Real.sqrt_pos.mpr hD)
  simp only [Int.natAbs_one, pow_one, mul_div_assoc, abs_mul, abs_of_pos hpos]
  exact mul_lt_of_lt_one_left hpos (abs_planarBeta_lt_one_of_planarDiscriminant_pos hD)

end AxialAutocov

/-! ### Yule–Walker recurrence identity and Fourier transfer-coefficient vanishing -/

private lemma intervalIntegral_sub_three {f₀ f₁ f₂ f₃ : ℝ → ℂ} {u v : ℝ}
    (a b c : ℂ) (h₀ : IntervalIntegrable f₀ volume u v) (h₁ : IntervalIntegrable f₁ volume u v)
    (h₂ : IntervalIntegrable f₂ volume u v) (h₃ : IntervalIntegrable f₃ volume u v) :
    (∫ x in u..v, f₀ x) - a * (∫ x in u..v, f₁ x) -
        b * (∫ x in u..v, f₂ x) - c * (∫ x in u..v, f₃ x) =
      ∫ x in u..v, (f₀ x - a * f₁ x - b * f₂ x - c * f₃ x) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub h₀ (h₁.const_mul a),
    ← intervalIntegral.integral_sub (h₀.sub (h₁.const_mul a)) (h₂.const_mul b),
    ← intervalIntegral.integral_sub
      ((h₀.sub (h₁.const_mul a)).sub (h₂.const_mul b)) (h₃.const_mul c)]

private lemma sub_three_div (w d a b c e₁ e₂ e₃ : ℂ) :
    w / d - a * (w * e₁ / d) - b * (w * e₂ / d) - c * (w * e₃ / d) =
      w * (1 - a * e₁ - b * e₂ - c * e₃) / d := by ring

section ARDifference

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- General autoregressive autocovariance difference identity when $D > 0$:
$\gamma_X(h_1, h_2) - a \gamma_X(h_1 - 1, h_2) - b \gamma_X(h_1, h_2 - 1) -
c \gamma_X(h_1 - 1, h_2 - 1) = \sigma^2 \psi_{-h_1, -h_2}$. -/
theorem planarAutocov_ar_sub_eq_mul_planarTransferCoeff
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) - a * planarAutocov X P (h₁ - 1, h₂) -
        b * planarAutocov X P (h₁, h₂ - 1) - c * planarAutocov X P (h₁ - 1, h₂ - 1) =
      σSq * planarTransferCoeff a b c (-h₁) (-h₂) := by
  apply Complex.ofReal_inj.mp; push_cast
  simp only [planarAutocov_eq_spectral_intervalIntegral_of_planarDiscriminant_pos hD hε hX hsol,
    ofReal_planarTransferCoeff_eq_integral]
  let F (r s : ℤ) (ν₁ ν₂ : ℝ) : ℂ :=
    (σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r * ν₁ + s * ν₂)) /
      (planarDenom a b c (ν₁, ν₂) : ℂ)
  have hF_cont (r s : ℤ) : Continuous (Function.uncurry (F r s)) := by
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp (continuous_planarDenom a b c))
      fun q ↦ Complex.ofReal_ne_zero.mpr (planarDenom_pos_of_planarDiscriminant_pos hD q).ne'
    exact (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      (σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r * q.1 + s * q.2)))
  have hF_in (r s : ℤ) (ν₁ : ℝ) : IntervalIntegrable (F r s ν₁) volume (-1 / 2) (1 / 2) :=
    ((hF_cont r s).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hF_out (r s : ℤ) :
      IntervalIntegrable (fun ν₁ : ℝ ↦ ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), F r s ν₁ ν₂)
        volume (-1 / 2) (1 / 2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hF_cont r s) (-1 / 2) (1 / 2)).intervalIntegrable _ _
  let I2 (f : ℝ → ℝ → ℂ) := ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), f ν₁ ν₂
  change I2 (F h₁ h₂) - (a : ℂ) * I2 (F (h₁ - 1) h₂) -
    (b : ℂ) * I2 (F h₁ (h₂ - 1)) - (c : ℂ) * I2 (F (h₁ - 1) (h₂ - 1)) = _
  dsimp only [I2]
  rw [intervalIntegral_sub_three (a : ℂ) (b : ℂ) (c : ℂ) (hF_out h₁ h₂) (hF_out (h₁ - 1) h₂)
      (hF_out h₁ (h₂ - 1)) (hF_out (h₁ - 1) (h₂ - 1)), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
  rw [intervalIntegral_sub_three (a : ℂ) (b : ℂ) (c : ℂ) (hF_in h₁ h₂ ν₁) (hF_in (h₁ - 1) h₂ ν₁)
      (hF_in h₁ (h₂ - 1) ν₁) (hF_in (h₁ - 1) (h₂ - 1) ν₁), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
  dsimp only [F]; set z := planarCharPoly a b c (ν₁, ν₂)
  have hz_ne : z ≠ 0 :=
    planarDenom_eq_zero_iff.not.mp (planarDenom_pos_of_planarDiscriminant_pos hD (ν₁, ν₂)).ne'
  have hconj_ne : conj z ≠ 0 := star_ne_zero.mpr hz_ne
  have hdenom : (planarDenom a b c (ν₁, ν₂) : ℂ) = z * conj z := by
    rw [planarDenom_apply, Complex.sq_norm, ← Complex.mul_conj]
  have hshift (r s : ℤ) (δ : ℂ)
      (hδ : ((r : ℂ) * ν₁ + (s : ℂ) * ν₂) = ((h₁ : ℂ) * ν₁ + (h₂ : ℂ) * ν₂) + δ) :
      Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * ν₁ + (s : ℂ) * ν₂)) =
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) *
          Complex.exp (2 * Real.pi * Complex.I * δ) := by
    rw [hδ, mul_add, Complex.exp_add]
  have hconj_z : 1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-ν₁ : ℝ) : ℂ)) -
      (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-ν₂ : ℝ) : ℂ)) -
      (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-ν₁ : ℝ) : ℂ) + ((-ν₂ : ℝ) : ℂ))) =
        conj z := by
    have hc := conj_planarCharPoly a b c (ν₁, ν₂)
    rw [Prod.neg_mk, planarCharPoly_apply] at hc; exact hc.symm
  have hexp_neg : Complex.exp (2 * Real.pi * Complex.I * ((h₁ : ℂ) * ν₁ + (h₂ : ℂ) * ν₂)) =
      Complex.exp (-2 * Real.pi * Complex.I * (((-h₁ : ℤ) : ℂ) * ν₁ + ((-h₂ : ℤ) : ℂ) * ν₂)) := by
    congr 1; push_cast; ring
  rw [hshift (h₁ - 1) h₂ ((-ν₁ : ℝ) : ℂ) (by push_cast; ring),
    hshift h₁ (h₂ - 1) ((-ν₂ : ℝ) : ℂ) (by push_cast; ring),
    hshift (h₁ - 1) (h₂ - 1) (((-ν₁ : ℝ) : ℂ) + ((-ν₂ : ℝ) : ℂ)) (by push_cast; ring),
    hdenom, ← mul_assoc (σSq : ℂ), ← mul_assoc (σSq : ℂ), ← mul_assoc (σSq : ℂ), sub_three_div,
    hconj_z, mul_div_mul_right _ _ hconj_ne, hexp_neg, mul_div_assoc]

/-- Autoregressive autocovariance difference identity when $\sigma^2 > 0$. -/
theorem planarAutocov_ar_sub_eq_mul_planarTransferCoeff_of_isPlanarARSol
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) - a * planarAutocov X P (h₁ - 1, h₂) -
        b * planarAutocov X P (h₁, h₂ - 1) - c * planarAutocov X P (h₁ - 1, h₂ - 1) =
      σSq * planarTransferCoeff a b c (-h₁) (-h₂) :=
  planarAutocov_ar_sub_eq_mul_planarTransferCoeff
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol h₁ h₂

end ARDifference

private lemma norm_sq_sub_norm_sq_slice_eq (a b c ν₂ : ℝ) :
    ‖(1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ ^ 2 -
      ‖(a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ ^ 2 =
      (1 + Real.cos (2 * Real.pi * ν₂)) / 2 * (planarFactor1 a b c * planarFactor3 a b c) +
        (1 - Real.cos (2 * Real.pi * ν₂)) / 2 * (planarFactor2 a b c * planarFactor4 a b c) := by
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ν₂ : ℂ)) =
      (Real.cos (2 * Real.pi * ν₂) : ℂ) + (Real.sin (2 * Real.pi * ν₂) : ℂ) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (ν₂ : ℂ) =
      ((2 * Real.pi * ν₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hexp]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.add_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
    planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  linear_combination (b ^ 2 - c ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * ν₂)

private lemma convex_cos_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (θ : ℝ) :
    0 < (1 + Real.cos θ) / 2 * x + (1 - Real.cos θ) / 2 * y := by
  have hw1 : 0 ≤ (1 + Real.cos θ) / 2 := by linarith [Real.neg_one_le_cos θ]
  have hw2 : 0 ≤ (1 - Real.cos θ) / 2 := by linarith [Real.cos_le_one θ]
  rcases eq_or_lt_of_le hw1 with hw1_0 | hw1_pos
  · linarith [mul_nonneg hw1 hx.le, mul_pos (by linarith : 0 < (1 - Real.cos θ) / 2) hy]
  · linarith [mul_pos hw1_pos hx, mul_nonneg hw2 hy.le]

/-- Slice modulus bound $\|a + c e^{2\pi \mathrm{i}\nu_2}\| < \|1 - b e^{2\pi \mathrm{i}\nu_2}\|$
when $f_1 f_3 > 0$ and $f_2 f_4 > 0$. -/
theorem norm_add_cexp_lt_norm_one_sub_cexp_of_pos_mul {a b c : ℝ}
    (h13 : 0 < planarFactor1 a b c * planarFactor3 a b c)
    (h24 : 0 < planarFactor2 a b c * planarFactor4 a b c) (ν₂ : ℝ) :
    ‖(a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ <
      ‖(1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ := by
  have hdiff := convex_cos_pos h13 h24 (2 * Real.pi * ν₂)
  rw [← norm_sq_sub_norm_sq_slice_eq] at hdiff
  nlinarith [norm_nonneg ((a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)),
    norm_nonneg ((1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂))]

/-- Slice modulus bound $\|1 - b e^{2\pi \mathrm{i}\nu_2}\| < \|a + c e^{2\pi \mathrm{i}\nu_2}\|$
when $f_1 f_3 < 0$ and $f_2 f_4 < 0$. -/
theorem norm_one_sub_cexp_lt_norm_add_cexp_of_neg_mul {a b c : ℝ}
    (h13 : planarFactor1 a b c * planarFactor3 a b c < 0)
    (h24 : planarFactor2 a b c * planarFactor4 a b c < 0) (ν₂ : ℝ) :
    ‖(1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ <
      ‖(a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ := by
  have hpos := convex_cos_pos (neg_pos.mpr h13) (neg_pos.mpr h24) (2 * Real.pi * ν₂)
  have hsq := norm_sq_sub_norm_sq_slice_eq a b c ν₂
  nlinarith [norm_nonneg ((a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)),
    norm_nonneg ((1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂))]

private lemma planarCharPoly_eq_slice_fst (a b c ν₁ ν₂ : ℝ) :
    planarCharPoly a b c (ν₁, ν₂) =
      ((1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)) -
        ((a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)) *
          Complex.exp (2 * Real.pi * Complex.I * ν₁) := by
  rw [planarCharPoly_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((ν₁ : ℂ) + (ν₂ : ℂ)) =
    2 * Real.pi * Complex.I * ν₁ + 2 * Real.pi * Complex.I * ν₂ by ring, Complex.exp_add]; ring

/-- Vanishing of $\int_{-1/2}^{1/2} \exp(2\pi \mathrm{i} h_1 \nu_1) / g_1(\nu_1, \nu_2) \, d\nu_1$
when $f_1 f_3 > 0$, $f_2 f_4 > 0$, and $h_1 \ge 1$. -/
theorem integral_exp_div_planarCharPoly_fst_eq_zero_of_pos_mul {a b c : ℝ}
    (h13 : 0 < planarFactor1 a b c * planarFactor3 a b c)
    (h24 : 0 < planarFactor2 a b c * planarFactor4 a b c)
    {h₁ : ℤ} (hh₁ : 1 ≤ h₁) (ν₂ : ℝ) :
    ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * h₁ * ν₁) / planarCharPoly a b c (ν₁, ν₂) = 0 := by
  have hBA := norm_add_cexp_lt_norm_one_sub_cexp_of_pos_mul h13 h24 ν₂
  simp_rw [planarCharPoly_eq_slice_fst]
  rw [integral_exp_div_sub_mul_exp hBA.ne' h₁]; simp [show ¬ (h₁ ≤ 0) by omega, hBA]

/-- Vanishing of $\int_{-1/2}^{1/2} \exp(2\pi \mathrm{i} h_1 \nu_1) / g_1(\nu_1, \nu_2) \, d\nu_1$
when $f_1 f_3 < 0$, $f_2 f_4 < 0$, and $h_1 \le 0$. -/
theorem integral_exp_div_planarCharPoly_fst_eq_zero_of_neg_mul {a b c : ℝ}
    (h13 : planarFactor1 a b c * planarFactor3 a b c < 0)
    (h24 : planarFactor2 a b c * planarFactor4 a b c < 0)
    {h₁ : ℤ} (hh₁ : h₁ ≤ 0) (ν₂ : ℝ) :
    ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * h₁ * ν₁) / planarCharPoly a b c (ν₁, ν₂) = 0 := by
  have hAB := norm_one_sub_cexp_lt_norm_add_cexp_of_neg_mul h13 h24 ν₂
  simp_rw [planarCharPoly_eq_slice_fst]
  rw [integral_exp_div_sub_mul_exp hAB.ne h₁]; simp [hh₁, not_lt_of_ge hAB.le]

private lemma planarDiscriminant_eq_mul_13_24 (a b c : ℝ) :
    planarDiscriminant a b c =
      (planarFactor1 a b c * planarFactor3 a b c) * (planarFactor2 a b c * planarFactor4 a b c) :=
  by simp only [planarDiscriminant_def]; ring

private lemma planarDiscriminant_eq_mul_12_34 (a b c : ℝ) :
    planarDiscriminant a b c =
      (planarFactor1 a b c * planarFactor2 a b c) * (planarFactor3 a b c * planarFactor4 a b c) :=
  by simp only [planarDiscriminant_def]; ring

private lemma planarFactor13_swap (a b c : ℝ) :
    planarFactor1 b a c * planarFactor3 b a c = planarFactor1 a b c * planarFactor2 a b c := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply]; ring

private lemma planarFactor24_swap (a b c : ℝ) :
    planarFactor2 b a c * planarFactor4 b a c = planarFactor3 a b c * planarFactor4 a b c := by
  simp only [planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]; ring

private lemma ofReal_planarTransferCoeff_eq_swapped_integral {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (k l : ℤ) :
    ((planarTransferCoeff a b c k l : ℝ) : ℂ) =
      ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * l * ν₂) *
        ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (-k : ℤ) * ν₁) /
            planarCharPoly a b c (ν₁, ν₂) := by
  rw [ofReal_planarTransferCoeff_eq_integral, intervalIntegral_swap_symm
    (fun q : ℝ × ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k * q.1 + l * q.2)) /
      planarCharPoly a b c q)
    (Continuous.div (by fun_prop) (continuous_planarCharPoly a b c)
      fun q ↦ planarDenom_eq_zero_iff.not.mp (planarDenom_pos_of_planarDiscriminant_pos hD q).ne')]
  refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
  rw [← mul_div_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma planarTransferCoeff_swap_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (k l : ℤ) :
    planarTransferCoeff a b c k l = planarTransferCoeff b a c l k := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_planarTransferCoeff_eq_swapped_integral hD k l, ofReal_planarTransferCoeff_eq_integral]
  refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
  rw [← planarCharPoly_swap, ← mul_div_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- When $f_1 f_3 > 0$ and $f_2 f_4 > 0$, $\psi_{k,l} = 0$ for $k < 0$ and $l \in \mathbb{Z}$. -/
theorem planarTransferCoeff_eq_zero_of_lt_zero_left_of_pos_mul {a b c : ℝ}
    (h13 : 0 < planarFactor1 a b c * planarFactor3 a b c)
    (h24 : 0 < planarFactor2 a b c * planarFactor4 a b c) {k : ℤ} (hk : k < 0) (l : ℤ) :
    planarTransferCoeff a b c k l = 0 := by
  have hD := (planarDiscriminant_eq_mul_13_24 a b c).symm ▸ mul_pos h13 h24
  refine Complex.ofReal_inj.mp ((ofReal_planarTransferCoeff_eq_swapped_integral hD k l).trans ?_)
  simp only [integral_exp_div_planarCharPoly_fst_eq_zero_of_pos_mul h13 h24 (by omega : 1 ≤ -k),
    mul_zero, intervalIntegral.integral_zero, Complex.ofReal_zero]

/-- When $f_1 f_3 < 0$ and $f_2 f_4 < 0$, $\psi_{k,l} = 0$ for $k \ge 0$ and $l \in \mathbb{Z}$. -/
theorem planarTransferCoeff_eq_zero_of_nonneg_left_of_neg_mul {a b c : ℝ}
    (h13 : planarFactor1 a b c * planarFactor3 a b c < 0)
    (h24 : planarFactor2 a b c * planarFactor4 a b c < 0) {k : ℤ} (hk : 0 ≤ k) (l : ℤ) :
    planarTransferCoeff a b c k l = 0 := by
  have hD := (planarDiscriminant_eq_mul_13_24 a b c).symm ▸ mul_pos_of_neg_of_neg h13 h24
  refine Complex.ofReal_inj.mp ((ofReal_planarTransferCoeff_eq_swapped_integral hD k l).trans ?_)
  simp only [integral_exp_div_planarCharPoly_fst_eq_zero_of_neg_mul h13 h24 (by omega : -k ≤ 0),
    mul_zero, intervalIntegral.integral_zero, Complex.ofReal_zero]

/-- When $f_1 f_2 > 0$ and $f_3 f_4 > 0$, $\psi_{k,l} = 0$ for $k \in \mathbb{Z}$ and $l < 0$. -/
theorem planarTransferCoeff_eq_zero_of_lt_zero_right_of_pos_mul {a b c : ℝ}
    (h12 : 0 < planarFactor1 a b c * planarFactor2 a b c)
    (h34 : 0 < planarFactor3 a b c * planarFactor4 a b c) (k : ℤ) {l : ℤ} (hl : l < 0) :
    planarTransferCoeff a b c k l = 0 := by
  have hD := (planarDiscriminant_eq_mul_12_34 a b c).symm ▸ mul_pos h12 h34
  rw [planarTransferCoeff_swap_of_planarDiscriminant_pos hD k l]
  exact planarTransferCoeff_eq_zero_of_lt_zero_left_of_pos_mul
    ((planarFactor13_swap a b c).symm ▸ h12) ((planarFactor24_swap a b c).symm ▸ h34) hl k

/-- When $f_1 f_2 < 0$ and $f_3 f_4 < 0$, $\psi_{k,l} = 0$ for $k \in \mathbb{Z}$ and $l \ge 0$. -/
theorem planarTransferCoeff_eq_zero_of_nonneg_right_of_neg_mul {a b c : ℝ}
    (h12 : planarFactor1 a b c * planarFactor2 a b c < 0)
    (h34 : planarFactor3 a b c * planarFactor4 a b c < 0) (k : ℤ) {l : ℤ} (hl : 0 ≤ l) :
    planarTransferCoeff a b c k l = 0 := by
  have hD := (planarDiscriminant_eq_mul_12_34 a b c).symm ▸ mul_pos_of_neg_of_neg h12 h34
  rw [planarTransferCoeff_swap_of_planarDiscriminant_pos hD k l]
  exact planarTransferCoeff_eq_zero_of_nonneg_left_of_neg_mul
    ((planarFactor13_swap a b c).symm ▸ h12) ((planarFactor24_swap a b c).symm ▸ h34) hl k

/-- **Homogeneous Yule–Walker step equation.** For any wide-sense stationary field $X$ solving the
planar AR(1) equation driven by planar white noise $\epsilon$, the homogeneous recurrence
$\gamma_X(h_1, h_2) = a \gamma_X(h_1 - 1, h_2) + b \gamma_X(h_1, h_2 - 1) +
c \gamma_X(h_1 - 1, h_2 - 1)$ holds under each of the four lag and factor-product conditions. -/
theorem planarAutocov_yuleWalker_step
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) {h₁ h₂ : ℤ}
    (hcond :
      (1 ≤ h₁ ∧ 0 < planarFactor1 a b c * planarFactor3 a b c ∧
          0 < planarFactor2 a b c * planarFactor4 a b c) ∨
        (h₁ ≤ 0 ∧ planarFactor1 a b c * planarFactor3 a b c < 0 ∧
          planarFactor2 a b c * planarFactor4 a b c < 0) ∨
        (1 ≤ h₂ ∧ 0 < planarFactor1 a b c * planarFactor2 a b c ∧
          0 < planarFactor3 a b c * planarFactor4 a b c) ∨
        (h₂ ≤ 0 ∧ planarFactor1 a b c * planarFactor2 a b c < 0 ∧
          planarFactor3 a b c * planarFactor4 a b c < 0)) :
    planarAutocov X P (h₁, h₂) =
      a * planarAutocov X P (h₁ - 1, h₂) + b * planarAutocov X P (h₁, h₂ - 1) +
        c * planarAutocov X P (h₁ - 1, h₂ - 1) := by
  suffices planarTransferCoeff a b c (-h₁) (-h₂) = 0 ∧ 0 < planarDiscriminant a b c by
    have hsub := planarAutocov_ar_sub_eq_mul_planarTransferCoeff this.2 hε hX hsol h₁ h₂
    rw [this.1, mul_zero] at hsub; linarith
  rcases hcond with ⟨hh₁, h13, h24⟩ | ⟨hh₁, h13, h24⟩ | ⟨hh₂, h12, h34⟩ | ⟨hh₂, h12, h34⟩
  · exact ⟨planarTransferCoeff_eq_zero_of_lt_zero_left_of_pos_mul h13 h24 (by omega) (-h₂),
      (planarDiscriminant_eq_mul_13_24 a b c).symm ▸ mul_pos h13 h24⟩
  · exact ⟨planarTransferCoeff_eq_zero_of_nonneg_left_of_neg_mul h13 h24 (by omega) (-h₂),
      (planarDiscriminant_eq_mul_13_24 a b c).symm ▸ mul_pos_of_neg_of_neg h13 h24⟩
  · exact ⟨planarTransferCoeff_eq_zero_of_lt_zero_right_of_pos_mul h12 h34 (-h₁) (by omega),
      (planarDiscriminant_eq_mul_12_34 a b c).symm ▸ mul_pos h12 h34⟩
  · exact ⟨planarTransferCoeff_eq_zero_of_nonneg_right_of_neg_mul h12 h34 (-h₁) (by omega),
      (planarDiscriminant_eq_mul_12_34 a b c).symm ▸ mul_pos_of_neg_of_neg h12 h34⟩

end Papers.arxiv_2402_01563
