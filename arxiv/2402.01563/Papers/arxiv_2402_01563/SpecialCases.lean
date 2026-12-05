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
public import Papers.arxiv_2402_01563.Causality

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2402_01563.AppendixIntegration
import Papers.arxiv_2402_01563.Autocovariance
import Papers.arxiv_2402_01563.CausalAutocovariance
import Papers.arxiv_2402_01563.SpectralMeasure

/-!
# Special Cases of the First-Order Planar Autoregressive Model

Characterization of the separable symmetric regime $a b + c = 0$ and the uncorrelated-transect
regime $a = -b c$ for wide-sense stationary solutions of
$$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$$
on $\mathbb{Z}^2$, together with the benchmark autocovariance grid at
$(a, b, c, \sigma^2) = (-1/10, 1/2, 1/5, 72/100)$, proved under standard Lean axioms.

## Main declarations

- `planarAutocov_even_fst_iff_mul_add_eq_zero`, `planarAutocov_even_snd_iff_mul_add_eq_zero`,
  `planarAutocov_even_each_iff_mul_add_eq_zero`: separate coordinate evenness iff $a b + c = 0$.
- `planarDiscriminant_neg_mul_pos_iff`, `sqrt_planarDiscriminant_neg_mul`,
  `exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_neg_mul_iff`,
  `exists_isPlanarStationary_sol_of_whiteNoise_neg_mul_iff`, `planarDenom_neg_mul`,
  `planarSpectralDensity_neg_mul`, `integral_exp_div_norm_one_sub_mul_exp_sq`,
  `planarAlpha_neg_mul`, `planarBeta_neg_mul`, `planarAutocov_neg_mul`,
  `planarAutocov_mul_zero_zero_eq_of_neg_mul`, `planarAutocov_mul_zero_zero_eq_of_mul_add_eq_zero`,
  `isPlanarCausal_neg_mul_iff`: existence, separable spectral density and autocovariance,
  multiplicative identity, and causality for $c = -a b$.
- `planarDiscriminant_neg_mul_left`, `planarDiscriminant_neg_mul_left_pos_iff`,
  `sqrt_planarDiscriminant_neg_mul_left`,
  `exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_neg_mul_left_iff`,
  `exists_isPlanarStationary_sol_of_whiteNoise_neg_mul_left_iff`, `planarAlpha_neg_mul_left`,
  `planarBeta_neg_mul_left`, `planarAutocov_zero_snd_neg_mul_left`,
  `planarAutocov_zero_fst_neg_mul_left`, `isPlanarCausal_neg_mul_left_iff`: transect case
  $a = -b c$.
- `variance_transect_benchmark`, `planarAutocov_transect_benchmark_zero_fst`,
  `planarAutocov_transect_benchmark_eq_zero_of_mul_nonpos`,
  `planarAutocov_transect_benchmark_grid`, `exists_gaussian_transect_benchmark`: benchmark
  autocovariance grid and Gaussian witness.

## Source correspondence

- Section 5.1.1, Proposition 9: `planarAutocov_even_fst_iff_mul_add_eq_zero`,
  `planarAutocov_even_snd_iff_mul_add_eq_zero`, `planarAutocov_even_each_iff_mul_add_eq_zero`.
- Section 5.1.1, Proposition 10:
  `exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_neg_mul_iff`,
  `exists_isPlanarStationary_sol_of_whiteNoise_neg_mul_iff`, `planarDenom_neg_mul`,
  `planarSpectralDensity_neg_mul`, `integral_exp_div_norm_one_sub_mul_exp_sq`,
  `planarAlpha_neg_mul`, `planarBeta_neg_mul`, `planarAutocov_neg_mul`,
  `planarAutocov_mul_zero_zero_eq_of_neg_mul`, `isPlanarCausal_neg_mul_iff`.
- Section 5.1.2, Proposition 11: `planarDiscriminant_neg_mul_left`,
  `exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_neg_mul_left_iff`,
  `exists_isPlanarStationary_sol_of_whiteNoise_neg_mul_left_iff`, `planarAlpha_neg_mul_left`,
  `planarBeta_neg_mul_left`, `planarAutocov_zero_snd_neg_mul_left`,
  `planarAutocov_zero_fst_neg_mul_left`, `isPlanarCausal_neg_mul_left_iff`.
- Section 5.1.2, Table 1: `variance_transect_benchmark`,
  `planarAutocov_transect_benchmark_zero_fst`,
  `planarAutocov_transect_benchmark_eq_zero_of_mul_nonpos`,
  `planarAutocov_transect_benchmark_grid`, `exists_gaussian_transect_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Separate coordinate evenness of the autocovariance function ($a b + c = 0$) -/

/-- When $a b + c = 0$, the spectral denominator $g(\nu_1, \nu_2)$ is even in $\nu_1$. -/
theorem planarDenom_neg_fst_of_mul_add_eq_zero {a b c : ℝ} (habc : a * b + c = 0)
    (ν₁ ν₂ : ℝ) :
    planarDenom a b c (-ν₁, ν₂) = planarDenom a b c (ν₁, ν₂) := by
  rw [planarDenom_eq_trig, planarDenom_eq_trig]
  simp only [habc, mul_zero, zero_mul, add_zero,
    show 2 * Real.pi * -ν₁ = -(2 * Real.pi * ν₁) by ring, Real.cos_neg]

/-- When $a b + c = 0$, the candidate spectral density $f_X(\nu_1, \nu_2)$ is even in $\nu_1$. -/
theorem planarSpectralDensity_neg_fst_of_mul_add_eq_zero {a b c σSq : ℝ}
    (habc : a * b + c = 0) (ν₁ ν₂ : ℝ) :
    planarSpectralDensity a b c σSq (-ν₁, ν₂) = planarSpectralDensity a b c σSq (ν₁, ν₂) := by
  simp only [planarSpectralDensity_apply, planarDenom_neg_fst_of_mul_add_eq_zero habc]

private lemma planarDenom_quarter_sub_neg_quarter (a b c : ℝ) :
    planarDenom a b c (1 / 4, 1 / 4) - planarDenom a b c (-1 / 4, 1 / 4) =
      4 * (a * b + c) := by
  rw [planarDenom_eq_trig, planarDenom_eq_trig]
  have hp : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have hn : 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) := by ring
  simp only [hp, hn, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma eq_at_quarter_of_ae_eq_Icc_prod {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hae : f₁ =ᵐ[volume.restrict
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))] f₂) :
    f₁ (1 / 4, 1 / 4) = f₂ (1 / 4, 1 / 4) := by
  by_contra hne
  let B : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let V : Set (ℝ × ℝ) :=
    {ν | f₁ ν ≠ f₂ ν} ∩ (Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  have hV_open : IsOpen V :=
    (isClosed_eq hf₁ hf₂).isOpen_compl.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hp : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ V := ⟨hne, by norm_num, by norm_num⟩
  have hnull : volume {ν | ¬ (ν ∈ B → f₁ ν = f₂ ν)} = 0 :=
    mem_ae_iff.mp ((ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mp hae)
  have hsub : V ⊆ {ν | ¬ (ν ∈ B → f₁ ν = f₂ ν)} := fun ν hν himp ↦
    hν.1 (himp ⟨Set.Ioo_subset_Icc_self hν.2.1, Set.Ioo_subset_Icc_self hν.2.2⟩)
  exact (hV_open.measure_pos volume ⟨_, hp⟩).ne' (measure_mono_null hsub hnull)

section CoordinateEvenness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- **First-coordinate evenness of $\gamma_X$ iff $a b + c = 0$.** Let $\sigma^2 > 0$, $\epsilon$
be planar white noise with variance $\sigma^2$, and $X$ be a wide-sense stationary solution to
`IsPlanarARSol a b c ε X P`. Then $\gamma_X(-h_1, h_2) = \gamma_X(h_1, h_2)$ for all
$h_1, h_2 \in \mathbb{Z}$ if and only if $a b + c = 0$. -/
theorem planarAutocov_even_fst_iff_mul_add_eq_zero
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    (∀ h₁ h₂ : ℤ, planarAutocov X P (-h₁, h₂) = planarAutocov X P (h₁, h₂)) ↔
      a * b + c = 0 := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  have hsd := (integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos
    hD hε hX hsol).2
  set f := planarSpectralDensity a b c σSq
  have hf_cont : Continuous f := Continuous.div continuous_const (continuous_planarDenom a b c)
    fun ν ↦ (planarDenom_pos_of_planarDiscriminant_pos hD ν).ne'
  constructor
  · intro heven
    let B : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    let fFlip : ℝ × ℝ → ℝ := fun ν ↦ f (-ν.1, ν.2)
    have hfFlip_cont : Continuous fFlip :=
      hf_cont.comp (continuous_fst.neg.prodMk continuous_snd)
    have hfFlip_int : IntegrableOn fFlip B volume :=
      hfFlip_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hmom (h₁ h₂ : ℤ) :
        ∫ ν in B, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f ν : ℂ) =
          ∫ ν in B, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) *
            (fFlip ν : ℂ) := by
      rw [← hsd.2 h₁ h₂, ← heven h₁ h₂, hsd.planarAutocov_eq_intervalIntegral (-h₁) h₂]
      have hg_cont : Continuous (fun ν : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (fFlip ν : ℂ)) :=
        Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp hfFlip_cont)
      have hint : IntegrableOn
          (fun ν : ℝ × ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (fFlip ν : ℂ))
          B volume :=
        hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [show (∫ ν in B, Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) *
            (fFlip ν : ℂ)) =
          ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) * (f (-ν₁, ν₂) : ℂ) by
        rw [Measure.volume_eq_prod ℝ ℝ,
          setIntegral_prod _ (by rwa [← Measure.volume_eq_prod ℝ ℝ]),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
        refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]]
      have hcomp := intervalIntegral.integral_comp_neg
        (fun ν₁ : ℝ ↦ ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * ((-h₁ : ℤ) * ν₁ + h₂ * ν₂)) * (f (ν₁, ν₂) : ℂ))
        (a := -1 / 2) (b := 1 / 2)
      rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun ν₁ _ ↦
        intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
      congr 2; push_cast; ring
    have hae := ae_eq_of_forall_planarFourier_integral_eq hsd.1 hfFlip_int hmom
    have hq := eq_at_quarter_of_ae_eq_Icc_prod hf_cont hfFlip_cont hae
    dsimp only [f, fFlip, planarSpectralDensity_apply] at hq
    have hd1 := (planarDenom_pos_of_planarDiscriminant_pos hD (1 / 4, 1 / 4)).ne'
    have hd2 := (planarDenom_pos_of_planarDiscriminant_pos hD (-1 / 4, 1 / 4)).ne'
    have hden_eq : planarDenom a b c (1 / 4, 1 / 4) = planarDenom a b c (-1 / 4, 1 / 4) := by
      have hmul := (div_eq_div_iff hd1 hd2).mp (by simpa [neg_div] using hq)
      exact mul_left_cancel₀ hσ.ne' (by linarith)
    linarith [planarDenom_quarter_sub_neg_quarter a b c]
  · intro habc h₁ h₂
    rw [hsd.planarAutocov_eq_cos_intervalIntegral (-h₁) h₂,
      hsd.planarAutocov_eq_cos_intervalIntegral h₁ h₂]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun ν₁ : ℝ ↦ ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Real.cos (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) * f (ν₁, ν₂))
      (a := -1 / 2) (b := 1 / 2)
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun ν₁ _ ↦
      intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
    rw [show f (-ν₁, ν₂) = f (ν₁, ν₂) from planarSpectralDensity_neg_fst_of_mul_add_eq_zero
      habc ν₁ ν₂]
    congr 2; push_cast; ring

/-- **Second-coordinate evenness of $\gamma_X$ iff $a b + c = 0$.** For $\sigma^2 > 0$,
$\gamma_X(h_1, -h_2) = \gamma_X(h_1, h_2)$ for all $h_1, h_2 \in \mathbb{Z}$ if and only if
$a b + c = 0$. -/
theorem planarAutocov_even_snd_iff_mul_add_eq_zero
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    (∀ h₁ h₂ : ℤ, planarAutocov X P (h₁, -h₂) = planarAutocov X P (h₁, h₂)) ↔
      a * b + c = 0 := by
  rw [← planarAutocov_even_fst_iff_mul_add_eq_zero hσ hε hX hsol]
  constructor <;> intro h h₁ h₂
  · rw [hX.planarAutocov_flip_fst_eq_flip_snd (h₁, h₂), h h₁ h₂]
  · rw [← hX.planarAutocov_flip_fst_eq_flip_snd (h₁, h₂), h h₁ h₂]

/-- **Separate coordinate evenness of $\gamma_X$ iff $a b + c = 0$.** Let $\sigma^2 > 0$, $\epsilon$
be planar white noise with variance $\sigma^2$, and $X$ be a wide-sense stationary solution to
`IsPlanarARSol a b c ε X P`. Then $\gamma_X(h_1, h_2) = \gamma_X(-h_1, h_2) = \gamma_X(h_1, -h_2)$
for all $h_1, h_2 \in \mathbb{Z}$ if and only if $a b + c = 0$. -/
theorem planarAutocov_even_each_iff_mul_add_eq_zero
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    (∀ h₁ h₂ : ℤ,
      planarAutocov X P (h₁, h₂) = planarAutocov X P (-h₁, h₂) ∧
        planarAutocov X P (-h₁, h₂) = planarAutocov X P (h₁, -h₂)) ↔
      a * b + c = 0 := by
  rw [← planarAutocov_even_fst_iff_mul_add_eq_zero hσ hε hX hsol]
  exact ⟨fun h h₁ h₂ ↦ (h h₁ h₂).1.symm,
    fun h h₁ h₂ ↦ ⟨(h h₁ h₂).symm, hX.planarAutocov_flip_fst_eq_flip_snd (h₁, h₂)⟩⟩

end CoordinateEvenness

/-! ### Separable symmetric case $c = -a b$ -/

private lemma one_sub_sq_ne_zero_iff {r : ℝ} : 1 - r ^ 2 ≠ 0 ↔ |r| ≠ 1 := by
  rw [ne_eq, sub_eq_zero, eq_comm, sq_eq_one_iff, ← abs_eq (by positivity : (0 : ℝ) ≤ 1)]

private lemma sign_mul_pos_mul_abs {p q : ℝ} (hp : 0 < p) :
    Real.sign (p * q) * |q| = q := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hp hq), abs_of_neg hq]; ring
  · simp
  · rw [Real.sign_of_pos (mul_pos hp hq), abs_of_pos hq, one_mul]

private lemma two_mul_div_one_add_sq_add_abs_one_sub_sq (r : ℝ) :
    2 * r / (1 + r ^ 2 + |1 - r ^ 2|) = if |r| < 1 then r else r⁻¹ := by
  split_ifs with hr
  · have h1 : 0 < 1 - r ^ 2 := by
      have : r ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hr)
      linarith
    rw [abs_of_pos h1]; ring
  · have hr1 : 1 ≤ |r| := not_lt.mp hr
    have hr2 : 1 ≤ r ^ 2 := by
      have : 1 ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by simpa using hr1)
      linarith
    have hr_ne : r ≠ 0 := fun h0 ↦ by subst h0; norm_num at hr1
    have hden : 2 * r ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_ne)
    rw [abs_of_nonpos (by linarith), show 1 + r ^ 2 + -(1 - r ^ 2) = 2 * r ^ 2 by ring,
      div_eq_iff hden, inv_mul_eq_div, eq_div_iff hr_ne]
    ring

private lemma planar_ratio_cancel {r s : ℝ} (hs : |s| ≠ 1) :
    2 * (r * (1 - s ^ 2)) /
        ((1 + r ^ 2) * (1 - s ^ 2) +
          Real.sign ((1 + r ^ 2) * (1 - s ^ 2)) * (|1 - r ^ 2| * |1 - s ^ 2|)) =
      if |r| < 1 then r else r⁻¹ := by
  have hs2 : 1 - s ^ 2 ≠ 0 := one_sub_sq_ne_zero_iff.mpr hs
  rw [show Real.sign ((1 + r ^ 2) * (1 - s ^ 2)) * (|1 - r ^ 2| * |1 - s ^ 2|) =
      |1 - r ^ 2| * (Real.sign ((1 + r ^ 2) * (1 - s ^ 2)) * |1 - s ^ 2|) by ring,
    sign_mul_pos_mul_abs (by positivity : 0 < 1 + r ^ 2),
    show 2 * (r * (1 - s ^ 2)) = (2 * r) * (1 - s ^ 2) by ring,
    show (1 + r ^ 2) * (1 - s ^ 2) + |1 - r ^ 2| * (1 - s ^ 2) =
      (1 + r ^ 2 + |1 - r ^ 2|) * (1 - s ^ 2) by ring,
    mul_div_mul_right _ _ hs2]
  exact two_mul_div_one_add_sq_add_abs_one_sub_sq r

private lemma four_prod_pos_iff_abs_lt_one {x y : ℝ} :
    (0 < (1 - x) * (1 - y) ∧ 0 < (1 - x) * (1 + y) ∧
        0 < (1 + x) * (1 - y) ∧ 0 < (1 + x) * (1 + y)) ↔
      |x| < 1 ∧ |y| < 1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨hx, hy⟩
    rw [abs_lt] at hx hy
    exact ⟨mul_pos (by linarith) (by linarith), mul_pos (by linarith) (by linarith),
      mul_pos (by linarith) (by linarith), mul_pos (by linarith) (by linarith)⟩

/-- In the symmetric case $c = -a b$, the discriminant $D(a, b, -a b)$ is strictly positive if and
only if $|a| \ne 1$ and $|b| \ne 1$. -/
theorem planarDiscriminant_neg_mul_pos_iff {a b : ℝ} :
    0 < planarDiscriminant a b (-a * b) ↔ |a| ≠ 1 ∧ |b| ≠ 1 := by
  rw [planarDiscriminant_neg_mul, ← mul_pow, sq_pos_iff, mul_ne_zero_iff,
    one_sub_sq_ne_zero_iff, one_sub_sq_ne_zero_iff]

/-- Square root $\sqrt{D(a, b, -a b)} = |1 - a^2| |1 - b^2|$ in the symmetric case $c = -a b$. -/
theorem sqrt_planarDiscriminant_neg_mul (a b : ℝ) :
    Real.sqrt (planarDiscriminant a b (-a * b)) = |1 - a ^ 2| * |1 - b ^ 2| := by
  rw [planarDiscriminant_neg_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]

/-- **Existence criterion in the symmetric case $c = -a b$ (constructed probability space).** For
$\sigma^2 > 0$, there exist a probability space $(\Omega, P)$, planar white noise $\epsilon$ with
variance $\sigma^2$, and a wide-sense stationary field $X$ satisfying
`IsPlanarARSol a b (-a * b) ε X P` if and only if $|a| \ne 1$ and $|b| \ne 1$. -/
theorem exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_neg_mul_iff {a b σSq : ℝ}
    (hσ : 0 < σSq) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε X : ℤ × ℤ → Ω → ℝ),
      IsPlanarWhiteNoise ε σSq P ∧ IsPlanarStationary X P ∧
        IsPlanarARSol a b (-a * b) ε X P) ↔
      |a| ≠ 1 ∧ |b| ≠ 1 :=
  (exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_iff hσ).trans
    planarDiscriminant_neg_mul_pos_iff

/-- Horizontal decay ratio $\alpha = \text{`if |a| < 1 then a else a⁻¹`}$ when $c = -a b$ and
$|b| \ne 1$. -/
theorem planarAlpha_neg_mul {a b : ℝ} (hb : |b| ≠ 1) :
    planarAlpha a b (-a * b) = if |a| < 1 then a else a⁻¹ := by
  rw [planarAlpha_apply, sqrt_planarDiscriminant_neg_mul,
    show a + b * (-a * b) = a * (1 - b ^ 2) by ring,
    show 1 + a ^ 2 - b ^ 2 - (-a * b) ^ 2 = (1 + a ^ 2) * (1 - b ^ 2) by ring]
  exact planar_ratio_cancel hb

/-- Vertical decay ratio $\beta = \text{`if |b| < 1 then b else b⁻¹`}$ when $c = -a b$ and
$|a| \ne 1$. -/
theorem planarBeta_neg_mul {a b : ℝ} (ha : |a| ≠ 1) :
    planarBeta a b (-a * b) = if |b| < 1 then b else b⁻¹ := by
  rw [planarBeta_apply, sqrt_planarDiscriminant_neg_mul, mul_comm |1 - a ^ 2|,
    show a * (-a * b) + b = b * (1 - a ^ 2) by ring,
    show 1 - a ^ 2 + b ^ 2 - (-a * b) ^ 2 = (1 + b ^ 2) * (1 - a ^ 2) by ring]
  exact planar_ratio_cancel ha

/-- Multiplicative factorization of the spectral denominator $g(\nu_1, \nu_2)$ when $c = -a b$. -/
theorem planarDenom_neg_mul (a b ν₁ ν₂ : ℝ) :
    planarDenom a b (-a * b) (ν₁, ν₂) =
      ‖(1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ ^ 2 *
        ‖(1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ ^ 2 := by
  rw [planarDenom_apply, planarCharPoly_apply]
  dsimp only
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((ν₁ : ℂ) + (ν₂ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ν₁) *
        Complex.exp (2 * Real.pi * Complex.I * ν₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hfac :
      (1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁) -
          (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂) -
          ((-a * b : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((ν₁ : ℂ) + (ν₂ : ℂ))) =
        ((1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)) *
          ((1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)) := by
    rw [hexp]; push_cast; ring
  rw [hfac, norm_mul, mul_pow]

/-- Product decomposition of `planarSpectralDensity` in the separable symmetric case $c = -a b$. -/
theorem planarSpectralDensity_neg_mul (a b σSq ν₁ ν₂ : ℝ) :
    planarSpectralDensity a b (-a * b) σSq (ν₁, ν₂) =
      (‖(1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ ^ 2)⁻¹ *
        (σSq / ‖(1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ ^ 2) := by
  rw [planarSpectralDensity_apply, planarDenom_neg_mul]; ring

private lemma norm_one_sub_mul_exp_sq_eq_trig (r ν : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)‖ ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos (2 * Real.pi * ν) := by
  have h := planarDenom_eq_trig r 0 0 (ν, 0)
  rw [planarDenom_apply, planarCharPoly_apply] at h
  dsimp only at h
  simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using h

/-- One-dimensional Poisson--Fourier integral
$\int_{-1/2}^{1/2} \exp(2\pi\mathrm{i} h \nu) / |1 - r e^{2\pi\mathrm{i}\nu}|^2 \, d\nu =
(r^{\pm 1})^{|h|} / |1 - r^2|$ for $|r| \ne 1$ and $h \in \mathbb{Z}$. -/
theorem integral_exp_div_norm_one_sub_mul_exp_sq {r : ℝ} (hr : |r| ≠ 1) (h : ℤ) :
    ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * h * ν) /
        ((‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)‖ ^ 2 : ℝ) : ℂ) =
      ((((if |r| < 1 then r else r⁻¹) ^ h.natAbs / |1 - r ^ 2| : ℝ) : ℂ)) := by
  have hr2 : 1 - r ^ 2 ≠ 0 := one_sub_sq_ne_zero_iff.mpr hr
  have hdiff : (1 + r ^ 2) ^ 2 - (-2 * r) ^ 2 = (1 - r ^ 2) ^ 2 := by ring
  have hBA : |-2 * r| < 1 + r ^ 2 := by
    rw [← abs_of_pos (by positivity : 0 < 1 + r ^ 2), ← sq_lt_sq]
    have : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_ne_zero hr2
    linarith
  have hpt (ν : ℝ) :
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)‖ ^ 2 =
        (1 + r ^ 2) + (-2 * r) * Real.cos (2 * Real.pi * ν) := by
    rw [norm_one_sub_mul_exp_sq_eq_trig]; ring
  simp_rw [hpt]
  rw [integral_exp_div_add_cos hBA h, hdiff, Real.sqrt_sq_eq_abs,
    show -(-2 * r) = 2 * r by ring, two_mul_div_one_add_sq_add_abs_one_sub_sq r]

section SeparableSymmetric

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- **Existence criterion in the symmetric case $c = -a b$ (given white-noise space).** Given a
probability space $(\Omega, P)$ carrying planar white noise $\epsilon$ with variance $\sigma^2 > 0$,
there exists a wide-sense stationary field $X$ solving `IsPlanarARSol a b (-a * b) ε X P` if and
only if $|a| \ne 1$ and $|b| \ne 1$. -/
theorem exists_isPlanarStationary_sol_of_whiteNoise_neg_mul_iff
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) :
    (∃ X : ℤ × ℤ → Ω → ℝ, IsPlanarStationary X P ∧ IsPlanarARSol a b (-a * b) ε X P) ↔
      |a| ≠ 1 ∧ |b| ≠ 1 :=
  (exists_isPlanarStationary_sol_of_whiteNoise_iff hσ hε).trans
    planarDiscriminant_neg_mul_pos_iff

/-- **Separable closed-form autocovariance in the symmetric case $c = -a b$.** For $|a| \ne 1$ and
$|b| \ne 1$, any wide-sense stationary solution $X$ of `IsPlanarARSol a b (-a * b) ε X P` driven by
planar white noise $\epsilon$ with variance $\sigma^2$ has autocovariance
$\gamma_X(h_1, h_2) = (a^{\pm 1})^{|h_1|} (b^{\pm 1})^{|h_2|} \sigma^2 / (|1 - a^2| |1 - b^2|)$. -/
theorem planarAutocov_neg_mul
    (ha : |a| ≠ 1) (hb : |b| ≠ 1) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b (-a * b) ε X P)
    (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) =
      (if |a| < 1 then a else a⁻¹) ^ h₁.natAbs *
        (if |b| < 1 then b else b⁻¹) ^ h₂.natAbs * σSq /
        (|1 - a ^ 2| * |1 - b ^ 2|) := by
  have hD : 0 < planarDiscriminant a b (-a * b) :=
    planarDiscriminant_neg_mul_pos_iff.mpr ⟨ha, hb⟩
  have hC := planarAutocov_eq_spectral_intervalIntegral_of_planarDiscriminant_pos
    hD hε hX hsol h₁ h₂
  have hsplit (ν₁ ν₂ : ℝ) :
      (σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) /
          (planarDenom a b (-a * b) (ν₁, ν₂) : ℂ) =
        ((σSq : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * h₁ * ν₁) /
            ((‖(1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ ^ 2 : ℝ) : ℂ))) *
          (Complex.exp (2 * Real.pi * Complex.I * h₂ * ν₂) /
            ((‖(1 : ℂ) - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [planarDenom_neg_mul, Complex.ofReal_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * ((h₁ : ℂ) * ν₁ + (h₂ : ℂ) * ν₂) =
        2 * Real.pi * Complex.I * h₁ * ν₁ + 2 * Real.pi * Complex.I * h₂ * ν₂ by ring,
      Complex.exp_add]
    ring
  simp_rw [hsplit, intervalIntegral.integral_const_mul,
    integral_exp_div_norm_one_sub_mul_exp_sq hb h₂, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_exp_div_norm_one_sub_mul_exp_sq ha h₁] at hC
  apply Complex.ofReal_inj.mp
  rw [hC]; push_cast; ring

/-- Global multiplicative autocovariance identity
$\gamma_X(h_1, h_2) \gamma_X(0, 0) = \gamma_X(h_1, 0) \gamma_X(0, h_2)$ for all
$h_1, h_2 \in \mathbb{Z}$ in the symmetric case $c = -a b$ ($|a| \ne 1$, $|b| \ne 1$). -/
theorem planarAutocov_mul_zero_zero_eq_of_neg_mul
    (ha : |a| ≠ 1) (hb : |b| ≠ 1) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b (-a * b) ε X P)
    (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) * planarAutocov X P (0, 0) =
      planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) := by
  rw [planarAutocov_neg_mul ha hb hε hX hsol h₁ h₂,
    planarAutocov_neg_mul ha hb hε hX hsol 0 0,
    planarAutocov_neg_mul ha hb hε hX hsol h₁ 0,
    planarAutocov_neg_mul ha hb hε hX hsol 0 h₂]
  simp only [Int.natAbs_zero, pow_zero, one_mul, mul_one]; ring

/-- Global multiplicative autocovariance identity
$\gamma_X(h_1, h_2) \gamma_X(0, 0) = \gamma_X(h_1, 0) \gamma_X(0, h_2)$ for all
$h_1, h_2 \in \mathbb{Z}$ whenever $D(a, b, c) > 0$ and $a b + c = 0$. -/
theorem planarAutocov_mul_zero_zero_eq_of_mul_add_eq_zero
    (hD : 0 < planarDiscriminant a b c) (habc : a * b + c = 0)
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) * planarAutocov X P (0, 0) =
      planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) := by
  have hc : c = -a * b := by linarith
  subst hc
  obtain ⟨ha, hb⟩ := planarDiscriminant_neg_mul_pos_iff.mp hD
  exact planarAutocov_mul_zero_zero_eq_of_neg_mul ha hb hε hX hsol h₁ h₂

/-- **Causality criterion in the symmetric case $c = -a b$.** For $\sigma^2 > 0$, a wide-sense
stationary solution $X$ of `IsPlanarARSol a b (-a * b) ε X P` driven by planar white noise
$\epsilon$ with variance $\sigma^2$ is causal with respect to $\epsilon$ if and only if $|a| < 1$
and $|b| < 1$. -/
theorem isPlanarCausal_neg_mul_iff
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b (-a * b) ε X P) :
    IsPlanarCausal ε X P ↔ |a| < 1 ∧ |b| < 1 := by
  rw [isPlanarCausal_iff_planarFactors_pos hσ hε hX hsol, planarFactor1_apply, planarFactor2_apply,
    planarFactor3_apply, planarFactor4_apply,
    show 1 - a - b - -a * b = (1 - a) * (1 - b) by ring,
    show 1 - a + b + -a * b = (1 - a) * (1 + b) by ring,
    show 1 + a - b + -a * b = (1 + a) * (1 - b) by ring,
    show 1 + a + b - -a * b = (1 + a) * (1 + b) by ring]
  exact four_prod_pos_iff_abs_lt_one

end SeparableSymmetric

/-! ### Transect case $a = -b c$: uncorrelated observations along the horizontal axis -/

/-- Factorization $D(-b c, b, c) = (1 - b^2)^2 (1 - c^2)^2$ in the transect case $a = -b c$. -/
theorem planarDiscriminant_neg_mul_left (b c : ℝ) :
    planarDiscriminant (-b * c) b c = (1 - b ^ 2) ^ 2 * (1 - c ^ 2) ^ 2 := by
  rw [planarDiscriminant_apply]; ring

/-- In the transect case $a = -b c$, the discriminant $D(-b c, b, c)$ is strictly positive if and
only if $|b| \ne 1$ and $|c| \ne 1$. -/
theorem planarDiscriminant_neg_mul_left_pos_iff {b c : ℝ} :
    0 < planarDiscriminant (-b * c) b c ↔ |b| ≠ 1 ∧ |c| ≠ 1 := by
  rw [planarDiscriminant_neg_mul_left, ← mul_pow, sq_pos_iff, mul_ne_zero_iff,
    one_sub_sq_ne_zero_iff, one_sub_sq_ne_zero_iff]

/-- Square root $\sqrt{D(-b c, b, c)} = |1 - b^2| |1 - c^2|$ in the transect case $a = -b c$. -/
theorem sqrt_planarDiscriminant_neg_mul_left (b c : ℝ) :
    Real.sqrt (planarDiscriminant (-b * c) b c) = |1 - b ^ 2| * |1 - c ^ 2| := by
  rw [planarDiscriminant_neg_mul_left, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]

/-- **Existence criterion in the transect case $a = -b c$ (constructed probability space).** For
$\sigma^2 > 0$, there exist a probability space $(\Omega, P)$, planar white noise $\epsilon$ with
variance $\sigma^2$, and a wide-sense stationary field $X$ satisfying
`IsPlanarARSol (-b * c) b c ε X P` if and only if $|b| \ne 1$ and $|c| \ne 1$. -/
theorem exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_neg_mul_left_iff {b c σSq : ℝ}
    (hσ : 0 < σSq) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε X : ℤ × ℤ → Ω → ℝ),
      IsPlanarWhiteNoise ε σSq P ∧ IsPlanarStationary X P ∧
        IsPlanarARSol (-b * c) b c ε X P) ↔
      |b| ≠ 1 ∧ |c| ≠ 1 :=
  (exists_isPlanarWhiteNoise_and_isPlanarStationary_sol_iff hσ).trans
    planarDiscriminant_neg_mul_left_pos_iff

/-- Identical vanishing $\alpha(-b c, b, c) = 0$ of the horizontal decay ratio in the transect
case $a = -b c$. -/
theorem planarAlpha_neg_mul_left (b c : ℝ) : planarAlpha (-b * c) b c = 0 := by
  simp [planarAlpha_apply]

/-- Vertical decay ratio $\beta(-b c, b, c) = \text{`if |b| < 1 then b else b⁻¹`}$ when $|c| \ne 1$
in the transect case $a = -b c$. -/
theorem planarBeta_neg_mul_left {b c : ℝ} (hc : |c| ≠ 1) :
    planarBeta (-b * c) b c = if |b| < 1 then b else b⁻¹ := by
  rw [planarBeta_apply, sqrt_planarDiscriminant_neg_mul_left,
    show (-b * c) * c + b = b * (1 - c ^ 2) by ring,
    show 1 - (-b * c) ^ 2 + b ^ 2 - c ^ 2 = (1 + b ^ 2) * (1 - c ^ 2) by ring]
  exact planar_ratio_cancel hc

section Transect

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- **Existence criterion in the transect case $a = -b c$ (given white-noise space).** Given a
probability space $(\Omega, P)$ carrying planar white noise $\epsilon$ with variance $\sigma^2 > 0$,
there exists a wide-sense stationary field $X$ solving `IsPlanarARSol (-b * c) b c ε X P` if and
only if $|b| \ne 1$ and $|c| \ne 1$. -/
theorem exists_isPlanarStationary_sol_of_whiteNoise_neg_mul_left_iff
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) :
    (∃ X : ℤ × ℤ → Ω → ℝ, IsPlanarStationary X P ∧ IsPlanarARSol (-b * c) b c ε X P) ↔
      |b| ≠ 1 ∧ |c| ≠ 1 :=
  (exists_isPlanarStationary_sol_of_whiteNoise_iff hσ hε).trans
    planarDiscriminant_neg_mul_left_pos_iff

/-- **Uncorrelated horizontal transect $\gamma_X(h_1, 0) = 0$ ($h_1 \ne 0$) for $a = -b c$.** For
$|b| \ne 1$ and $|c| \ne 1$, any wide-sense stationary solution $X$ of
`IsPlanarARSol (-b * c) b c ε X P` satisfies $\gamma_X(h_1, 0) = 0$ for every nonzero horizontal
lag $h_1 \ne 0$. -/
theorem planarAutocov_zero_snd_neg_mul_left
    (hb : |b| ≠ 1) (hc : |c| ≠ 1) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol (-b * c) b c ε X P)
    {h₁ : ℤ} (hh₁ : h₁ ≠ 0) :
    planarAutocov X P (h₁, 0) = 0 := by
  have hD : 0 < planarDiscriminant (-b * c) b c :=
    planarDiscriminant_neg_mul_left_pos_iff.mpr ⟨hb, hc⟩
  rw [planarAutocov_zero_snd_of_planarDiscriminant_pos hD hε hX hsol h₁,
    planarAlpha_neg_mul_left, zero_pow (Int.natAbs_ne_zero.mpr hh₁), zero_mul, zero_div]

/-- **Vertical autocovariance $\gamma_X(0, h_2)$ in the transect case $a = -b c$.** For $|b| \ne 1$
and $|c| \ne 1$, any wide-sense stationary solution $X$ of `IsPlanarARSol (-b * c) b c ε X P`
satisfies $\gamma_X(0, h_2) = (b^{\pm 1})^{|h_2|} \sigma^2 / (|1 - b^2| |1 - c^2|)$ for all
$h_2 \in \mathbb{Z}$. -/
theorem planarAutocov_zero_fst_neg_mul_left
    (hb : |b| ≠ 1) (hc : |c| ≠ 1) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol (-b * c) b c ε X P) (h₂ : ℤ) :
    planarAutocov X P (0, h₂) =
      (if |b| < 1 then b else b⁻¹) ^ h₂.natAbs * σSq / (|1 - b ^ 2| * |1 - c ^ 2|) := by
  have hD : 0 < planarDiscriminant (-b * c) b c :=
    planarDiscriminant_neg_mul_left_pos_iff.mpr ⟨hb, hc⟩
  rw [planarAutocov_zero_fst_of_planarDiscriminant_pos hD hε hX hsol h₂,
    planarBeta_neg_mul_left hc, sqrt_planarDiscriminant_neg_mul_left]

/-- **Causality criterion in the transect case $a = -b c$.** For $\sigma^2 > 0$, a wide-sense
stationary solution $X$ of `IsPlanarARSol (-b * c) b c ε X P` driven by planar white noise
$\epsilon$ with variance $\sigma^2$ is causal with respect to $\epsilon$ if and only if $|b| < 1$
and $|c| < 1$. -/
theorem isPlanarCausal_neg_mul_left_iff
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol (-b * c) b c ε X P) :
    IsPlanarCausal ε X P ↔ |b| < 1 ∧ |c| < 1 := by
  rw [isPlanarCausal_iff_planarFactors_pos hσ hε hX hsol, planarFactor1_apply, planarFactor2_apply,
    planarFactor3_apply, planarFactor4_apply,
    show 1 - -b * c - b - c = (1 - b) * (1 - c) by ring,
    show 1 - -b * c + b + c = (1 + b) * (1 + c) by ring,
    show 1 + -b * c - b + c = (1 - b) * (1 + c) by ring,
    show 1 + -b * c + b - c = (1 + b) * (1 - c) by ring,
    ← four_prod_pos_iff_abs_lt_one]
  tauto

end Transect

/-! ### Benchmark autocovariance grid at $(a, b, c, \sigma^2) = (-1/10, 1/2, 1/5, 72/100)$ -/

private lemma transect_benchmark_factors_pos :
    0 < planarFactor1 (-1 / 10) (1 / 2) (1 / 5) ∧
      0 < planarFactor2 (-1 / 10) (1 / 2) (1 / 5) ∧
      0 < planarFactor3 (-1 / 10) (1 / 2) (1 / 5) ∧
      0 < planarFactor4 (-1 / 10) (1 / 2) (1 / 5) := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  norm_num

section TransectBenchmark

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ε X : ℤ × ℤ → Ω → ℝ}

/-- Common unit variance $\mathrm{Var}_P(X_p) = 1$ for any wide-sense stationary solution $X$ of
the causal transect benchmark $(a, b, c, \sigma^2) = (-1/10, 1/2, 1/5, 72/100)$. -/
theorem variance_transect_benchmark
    (hε : IsPlanarWhiteNoise ε (72 / 100) P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol (-1 / 10) (1 / 2) (1 / 5) ε X P) (p : ℤ × ℤ) :
    Var[X p; P] = 1 := by
  rw [variance_eq_of_isPlanarARSol (by norm_num : (0 : ℝ) < 72 / 100) hε hX hsol p,
    show (-1 / 10 : ℝ) = -(1 / 2) * (1 / 5) by norm_num, sqrt_planarDiscriminant_neg_mul_left]
  norm_num

/-- Vertical geometric-decay profile $\gamma_X(0, h_2) = (1/2)^{|h_2|}$ along $h_1 = 0$ for the
transect benchmark $(a, b, c, \sigma^2) = (-1/10, 1/2, 1/5, 72/100)$. -/
theorem planarAutocov_transect_benchmark_zero_fst
    (hε : IsPlanarWhiteNoise ε (72 / 100) P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol (-1 / 10) (1 / 2) (1 / 5) ε X P) (h₂ : ℤ) :
    planarAutocov X P (0, h₂) = (1 / 2 : ℝ) ^ h₂.natAbs := by
  have hsol' : IsPlanarARSol (-(1 / 2) * (1 / 5)) (1 / 2) (1 / 5) ε X P := by
    convert hsol using 1; norm_num
  rw [planarAutocov_zero_fst_neg_mul_left (by norm_num) (by norm_num) hε hX hsol' h₂]
  have hlt : |(1 / 2 : ℝ)| < 1 := by norm_num
  rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
  norm_num

/-- Anti-diagonal and horizontal-axis vanishing $\gamma_X(h_1, h_2) = 0$ whenever $h_1 \ne 0$ and
$h_1 h_2 \le 0$ for the transect benchmark $(a, b, c, \sigma^2) = (-1/10, 1/2, 1/5, 72/100)$. -/
theorem planarAutocov_transect_benchmark_eq_zero_of_mul_nonpos
    (hε : IsPlanarWhiteNoise ε (72 / 100) P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol (-1 / 10) (1 / 2) (1 / 5) ε X P)
    {h₁ h₂ : ℤ} (hh₁ : h₁ ≠ 0) (hh : h₁ * h₂ ≤ 0) :
    planarAutocov X P (h₁, h₂) = 0 := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := transect_benchmark_factors_pos
  rw [planarAutocov_eq_mul_pow_of_mul_nonpos hf₁ hf₂ hf₃ hf₄ hX hε hsol hh,
    show planarAlpha (-1 / 10) (1 / 2) (1 / 5) = 0 by rw [planarAlpha_apply]; norm_num,
    zero_pow (Int.natAbs_ne_zero.mpr hh₁), zero_mul, zero_mul, zero_div]

private lemma transect_benchmark_step
    (hε : IsPlanarWhiteNoise ε (72 / 100) P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol (-1 / 10) (1 / 2) (1 / 5) ε X P) {h₁ : ℤ} (hh₁ : 0 ≤ h₁) (h₂ : ℤ) :
    planarAutocov X P (h₁ + 1, h₂ + 1) =
      (-1 / 10) * planarAutocov X P (h₁, h₂ + 1) +
        (1 / 2) * planarAutocov X P (h₁ + 1, h₂) +
        (1 / 5) * planarAutocov X P (h₁, h₂) := by
  have hs := planarAutocov_yuleWalker_step hX hε hsol (h₁ := h₁ + 1) (h₂ := h₂ + 1)
    (Or.inl ⟨by omega,
      by rw [planarFactor1_apply, planarFactor3_apply]; norm_num,
      by rw [planarFactor2_apply, planarFactor4_apply]; norm_num⟩)
  simpa only [add_sub_cancel_right] using hs

/-- **Complete $42$-entry benchmark autocovariance grid.** At
$(a, b, c, \sigma^2) = (-1/10, 1/2, 1/5, 72/100)$, verifies $\mathrm{Var}_P(X_p) = 1$ together with
all seven rows $h_2 \in \{-3, -2, -1, 0, 1, 2, 3\}$ across $h_1 \in \{-2, -1, 0, 1, 2, 3\}$. -/
theorem planarAutocov_transect_benchmark_grid
    (hε : IsPlanarWhiteNoise ε (72 / 100) P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol (-1 / 10) (1 / 2) (1 / 5) ε X P) :
    (∀ p : ℤ × ℤ, Var[X p; P] = 1) ∧
      (planarAutocov X P (-2, 3) = 0 ∧ planarAutocov X P (-1, 3) = 0 ∧
        planarAutocov X P (0, 3) = 1 / 8 ∧ planarAutocov X P (1, 3) = 9 / 80 ∧
        planarAutocov X P (2, 3) = 9 / 400 ∧ planarAutocov X P (3, 3) = -9 / 4000) ∧
      (planarAutocov X P (-2, 2) = 0 ∧ planarAutocov X P (-1, 2) = 0 ∧
        planarAutocov X P (0, 2) = 1 / 4 ∧ planarAutocov X P (1, 2) = 3 / 20 ∧
        planarAutocov X P (2, 2) = 3 / 400 ∧ planarAutocov X P (3, 2) = -3 / 1000) ∧
      (planarAutocov X P (-2, 1) = 0 ∧ planarAutocov X P (-1, 1) = 0 ∧
        planarAutocov X P (0, 1) = 1 / 2 ∧ planarAutocov X P (1, 1) = 3 / 20 ∧
        planarAutocov X P (2, 1) = -3 / 200 ∧ planarAutocov X P (3, 1) = 3 / 2000) ∧
      (planarAutocov X P (-2, 0) = 0 ∧ planarAutocov X P (-1, 0) = 0 ∧
        planarAutocov X P (0, 0) = 1 ∧ planarAutocov X P (1, 0) = 0 ∧
        planarAutocov X P (2, 0) = 0 ∧ planarAutocov X P (3, 0) = 0) ∧
      (planarAutocov X P (-2, -1) = -3 / 200 ∧ planarAutocov X P (-1, -1) = 3 / 20 ∧
        planarAutocov X P (0, -1) = 1 / 2 ∧ planarAutocov X P (1, -1) = 0 ∧
        planarAutocov X P (2, -1) = 0 ∧ planarAutocov X P (3, -1) = 0) ∧
      (planarAutocov X P (-2, -2) = 3 / 400 ∧ planarAutocov X P (-1, -2) = 3 / 20 ∧
        planarAutocov X P (0, -2) = 1 / 4 ∧ planarAutocov X P (1, -2) = 0 ∧
        planarAutocov X P (2, -2) = 0 ∧ planarAutocov X P (3, -2) = 0) ∧
      (planarAutocov X P (-2, -3) = 9 / 400 ∧ planarAutocov X P (-1, -3) = 9 / 80 ∧
        planarAutocov X P (0, -3) = 1 / 8 ∧ planarAutocov X P (1, -3) = 0 ∧
        planarAutocov X P (2, -3) = 0 ∧ planarAutocov X P (3, -3) = 0) := by
  have hz := fun {h₁ h₂ : ℤ} (h1 : h₁ ≠ 0) (h2 : h₁ * h₂ ≤ 0) ↦
    planarAutocov_transect_benchmark_eq_zero_of_mul_nonpos hε hX hsol h1 h2
  have hv (h₂ : ℤ) := planarAutocov_transect_benchmark_zero_fst hε hX hsol h₂
  have h00 : planarAutocov X P (0, 0) = 1 := by rw [hv 0]; norm_num
  have h01 : planarAutocov X P (0, 1) = 1 / 2 := by rw [hv 1]; norm_num
  have h02 : planarAutocov X P (0, 2) = 1 / 4 := by rw [hv 2]; norm_num
  have h03 : planarAutocov X P (0, 3) = 1 / 8 := by rw [hv 3]; norm_num
  have h0n1 : planarAutocov X P (0, -1) = 1 / 2 := by rw [hv (-1)]; norm_num
  have h0n2 : planarAutocov X P (0, -2) = 1 / 4 := by rw [hv (-2)]; norm_num
  have h0n3 : planarAutocov X P (0, -3) = 1 / 8 := by rw [hv (-3)]; norm_num
  have h10 : planarAutocov X P (1, 0) = 0 := hz (by omega) (by omega)
  have h20 : planarAutocov X P (2, 0) = 0 := hz (by omega) (by omega)
  have h30 : planarAutocov X P (3, 0) = 0 := hz (by omega) (by omega)
  have hstep {h₁ : ℤ} (hh₁ : 0 ≤ h₁) (h₂ : ℤ) := transect_benchmark_step hε hX hsol hh₁ h₂
  have h11 : planarAutocov X P (1, 1) = 3 / 20 := by
    have hs := hstep (h₁ := 0) le_rfl 0; norm_num only at hs; linarith
  have h12 : planarAutocov X P (1, 2) = 3 / 20 := by
    have hs := hstep (h₁ := 0) le_rfl 1; norm_num only at hs; linarith
  have h13 : planarAutocov X P (1, 3) = 9 / 80 := by
    have hs := hstep (h₁ := 0) le_rfl 2; norm_num only at hs; linarith
  have h21 : planarAutocov X P (2, 1) = -3 / 200 := by
    have hs := hstep (h₁ := 1) (by omega) 0; norm_num only at hs; linarith
  have h22 : planarAutocov X P (2, 2) = 3 / 400 := by
    have hs := hstep (h₁ := 1) (by omega) 1; norm_num only at hs; linarith
  have h23 : planarAutocov X P (2, 3) = 9 / 400 := by
    have hs := hstep (h₁ := 1) (by omega) 2; norm_num only at hs; linarith
  have h31 : planarAutocov X P (3, 1) = 3 / 2000 := by
    have hs := hstep (h₁ := 2) (by omega) 0; norm_num only at hs; linarith
  have h32 : planarAutocov X P (3, 2) = -3 / 1000 := by
    have hs := hstep (h₁ := 2) (by omega) 1; norm_num only at hs; linarith
  have h33 : planarAutocov X P (3, 3) = -9 / 4000 := by
    have hs := hstep (h₁ := 2) (by omega) 2; norm_num only at hs; linarith
  exact ⟨variance_transect_benchmark hε hX hsol,
    ⟨hz (by omega) (by omega), hz (by omega) (by omega), h03, h13, h23, h33⟩,
    ⟨hz (by omega) (by omega), hz (by omega) (by omega), h02, h12, h22, h32⟩,
    ⟨hz (by omega) (by omega), hz (by omega) (by omega), h01, h11, h21, h31⟩,
    ⟨hz (by omega) (by omega), hz (by omega) (by omega), h00, h10, h20, h30⟩,
    ⟨(hX.planarAutocov_neg (2, 1)).trans h21, (hX.planarAutocov_neg (1, 1)).trans h11, h0n1,
      hz (by omega) (by omega), hz (by omega) (by omega), hz (by omega) (by omega)⟩,
    ⟨(hX.planarAutocov_neg (2, 2)).trans h22, (hX.planarAutocov_neg (1, 2)).trans h12, h0n2,
      hz (by omega) (by omega), hz (by omega) (by omega), hz (by omega) (by omega)⟩,
    ⟨(hX.planarAutocov_neg (2, 3)).trans h23, (hX.planarAutocov_neg (1, 3)).trans h13, h0n3,
      hz (by omega) (by omega), hz (by omega) (by omega), hz (by omega) (by omega)⟩⟩

end TransectBenchmark

/-- Existence of a genuine Gaussian wide-sense stationary causal planar random field realizing the
transect benchmark $(a, b, c, \sigma^2) = (-1/10, 1/2, 1/5, 72/100)$ with unit variance. -/
theorem exists_gaussian_transect_benchmark :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε X : ℤ × ℤ → Ω → ℝ),
      IsGaussianProcess X P ∧ IsPlanarWhiteNoise ε (72 / 100) P ∧
        IsPlanarStationary X P ∧ IsPlanarARSol (-1 / 10) (1 / 2) (1 / 5) ε X P ∧
        IsPlanarCausal ε X P ∧ ∀ p : ℤ × ℤ, Var[X p; P] = 1 := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := transect_benchmark_factors_pos
  have hD : 0 < planarDiscriminant (-1 / 10) (1 / 2) (1 / 5) := by
    rw [planarDiscriminant_apply]; norm_num
  obtain ⟨Ω, mΩ, P, hP, ε, X, hε, hX, hsol, _, _, hgp_sum, _⟩ :=
    exists_jointly_gaussian_stationary_planarARSol
      (a := -1 / 10) (b := 1 / 2) (c := 1 / 5) (σSq := 72 / 100) (by norm_num) hD
  have hgp_X : IsGaussianProcess X P := hgp_sum.of_isGaussianProcess fun p ↦
    ⟨{Sum.inl p}, ContinuousLinearMap.proj (R := ℝ) ⟨Sum.inl p, Finset.mem_singleton_self _⟩,
      fun _ ↦ rfl⟩
  exact ⟨Ω, mΩ, P, hP, ε, X, hgp_X, hε, hX, hsol,
    isPlanarCausal_of_planarFactors_pos hε hX hsol hf₁ hf₂ hf₃ hf₄,
    variance_transect_benchmark hε hX hsol⟩

end Papers.arxiv_2402_01563
