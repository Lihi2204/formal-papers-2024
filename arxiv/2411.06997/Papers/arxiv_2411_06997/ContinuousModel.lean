module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio Ceseri, Roberto Natalini, Mario
   Pezzella, "An Integro-Differential Model of Cadmium Yellow Photodegradation",
   arXiv:2411.06997v2, https://arxiv.org/abs/2411.06997v2, DOI: https://doi.org/10.1137/24m1709704.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06997.DimensionalModel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Dimensionless Photodegradation Model and Volterra Formulation

Wavelength-integrated photodegradation rate, the implicit Volterra integral equation, its exact
equivalence with the dimensionless integro-differential equation, unconditional strict positivity,
and time-monotonicity from Sections 2.1 and 3 of Maurizio Ceseri, Roberto Natalini, and Mario
Pezzella, *An Integro-differential Model of Cadmium Yellow Photodegradation* (`arXiv:2411.06997`,
`Ceseri_Natalini_Pezzella_Preprint.tex`).

## Main declarations

- **Wavelength-integrated photodegradation rate**: `wavelengthRate`, `wavelengthRate_def`,
  `wavelengthRate_zero_depth`, `wavelengthRate_zero_mu`, `abs_wavelengthRate_le_one`,
  `wavelengthRate_le_one`, `wavelengthRate_nonneg`, `wavelengthRate_mem_Icc`,
  `continuous_wavelengthRate`, `abs_adimIntensity_sub_le_of_bounds`,
  `abs_wavelengthRate_sub_le_of_bounds`, `exists_wavelengthRate_lipschitz_m_on`,
  `exists_wavelengthRate_lipschitz_m`.
- **Volterra integral equation and PDE equivalence**: `IsVIESolution`, `isVIESolution_def`,
  `IsVIESolutionOn`, `isVIESolutionOn_def`, `isContinuousSolution_iff_isVIESolution`,
  `isVIESolution_exp_witness`, `not_isVIESolution_const_one`, `isVIESolutionOn_exp_witness`,
  `not_isVIESolutionOn_const_one`, `IsVIESolution.pos`, `IsVIESolution.init`,
  `IsVIESolution.eq_one_of_water_eq_zero`, `IsVIESolution.surface_eq`,
  `IsVIESolution.exp_bounds`, `IsVIESolution.le_one`, `IsVIESolution.mem_Ioc`,
  `IsVIESolution.anti_time`.

## Source correspondence

- Subsection 2.1 (`\label{subsec:Adim_Model}`, `lines 206–215`) and Section 3
  (`\label{sec:Num_Method}`, `lines 219–224`): dimensionless PDE (`IsContinuousSolution`) and
  implicit Volterra integral equation (`IsVIESolution`, `isContinuousSolution_iff_isVIESolution`),
  positivity, and time-monotonicity (`IsVIESolution.pos`, `IsVIESolution.anti_time`).

-/

@[expose] public section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology

namespace Papers.arxiv_2411_06997

noncomputable section

/-! ### Wavelength-Integrated Photodegradation Rate -/

/-- Dimensionless wavelength-integrated photodegradation rate
$\int_0^1 F(\hat{I}(\lambda, z, m))\,d\lambda$ at depth `z` and cumulative pigment mass `m`. -/
def wavelengthRate (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (z m : ℝ) : ℝ :=
  ∫ l in (0 : ℝ)..1, eilersPeeters (adimIntensity μ I ε_ν ε_g l z m)

theorem wavelengthRate_def (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (z m : ℝ) :
    wavelengthRate μ I ε_ν ε_g z m =
      ∫ l in (0 : ℝ)..1, eilersPeeters (adimIntensity μ I ε_ν ε_g l z m) := rfl

@[simp, grind =]
theorem wavelengthRate_zero_depth (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) :
    wavelengthRate μ I ε_ν ε_g 0 0 = ∫ l in (0 : ℝ)..1, eilersPeeters (I l) := by
  simp_rw [wavelengthRate_def, adimIntensity_zero_depth]

@[simp, grind =]
theorem wavelengthRate_zero_mu (I ε_ν ε_g : ℝ → ℝ) (z m : ℝ) :
    wavelengthRate 0 I ε_ν ε_g z m = ∫ l in (0 : ℝ)..1, eilersPeeters (I l) := by
  simp_rw [wavelengthRate_def, adimIntensity_zero_mu]

/-- `wavelengthRate` has absolute value at most $1$ unconditionally. -/
theorem abs_wavelengthRate_le_one (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (z m : ℝ) :
    |wavelengthRate μ I ε_ν ε_g z m| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun l ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g l z m))
    (fun l _ ↦ by simpa only [Real.norm_eq_abs] using abs_eilersPeeters_le_one _)
  simpa [wavelengthRate_def] using h

/-- `wavelengthRate` never exceeds $1$ unconditionally. -/
theorem wavelengthRate_le_one (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (z m : ℝ) :
    wavelengthRate μ I ε_ν ε_g z m ≤ 1 :=
  (le_abs_self _).trans (abs_wavelengthRate_le_one μ I ε_ν ε_g z m)

/-- `wavelengthRate` is nonnegative whenever the surface irradiance `I` is nonnegative on
$[0, 1]$. -/
theorem wavelengthRate_nonneg {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} (hI : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    (z m : ℝ) : 0 ≤ wavelengthRate μ I ε_ν ε_g z m := by
  rw [wavelengthRate_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun l hl ↦
    eilersPeeters_nonneg_iff.mpr (adimIntensity_nonneg (hI l hl))

/-- When `I` is nonnegative on $[0, 1]$, `wavelengthRate` takes values in $[0, 1]$. -/
theorem wavelengthRate_mem_Icc {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} (hI : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    (z m : ℝ) : wavelengthRate μ I ε_ν ε_g z m ∈ Icc 0 1 :=
  ⟨wavelengthRate_nonneg hI z m, wavelengthRate_le_one μ I ε_ν ε_g z m⟩

private def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampUnit_eq_self {x : ℝ} (hx : x ∈ Icc 0 1) : clampUnit x = x := by
  simp only [clampUnit, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_extUnit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Continuous (fun x ↦ f (clampUnit x)) :=
  hf.comp_continuous continuous_clampUnit clampUnit_mem_Icc

private lemma continuousOn_extSquare {c : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1)) :
    Continuous (fun p : ℝ × ℝ ↦ c (clampUnit p.1) (clampUnit p.2)) :=
  hc.comp_continuous
    ((continuous_clampUnit.comp continuous_fst).prodMk (continuous_clampUnit.comp continuous_snd))
    (fun p ↦ ⟨clampUnit_mem_Icc p.1, clampUnit_mem_Icc p.2⟩)

private lemma continuousOn_extBox {L_s : ℝ} (hL : 0 ≤ L_s) {c : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry c) (Icc 0 L_s ×ˢ Icc 0 1)) :
    Continuous (fun p : ℝ × ℝ ↦ c (max 0 (min L_s p.1)) (clampUnit p.2)) :=
  hc.comp_continuous
    (((continuous_const.max (continuous_const.min continuous_fst))).prodMk
      (continuous_clampUnit.comp continuous_snd))
    (fun p ↦ ⟨⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩, clampUnit_mem_Icc p.2⟩)

/-- Joint continuity of `(z, m) ↦ wavelengthRate μ I ε_ν ε_g z m` on $\mathbb{R}^2$ whenever
`I`, `ε_ν`, and `ε_g` are continuous on $[0, 1]$. -/
theorem continuous_wavelengthRate (μ : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    Continuous (Function.uncurry (wavelengthRate μ I ε_ν ε_g)) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    eilersPeeters (adimIntensity μ (fun l ↦ I (clampUnit l))
      (fun l ↦ ε_ν (clampUnit l)) (fun l ↦ ε_g (clampUnit l)) p.2 p.1.1 p.1.2)
  have hf_cont : Continuous f := by
    refine continuous_eilersPeeters.comp ?_
    simp_rw [adimIntensity_def]
    exact ((continuous_extUnit hI).comp continuous_snd).mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((((continuous_extUnit hε_ν).comp continuous_snd).mul
          (continuous_snd.comp continuous_fst)).add
          ((continuous_fst.comp continuous_fst).mul
            ((continuous_extUnit hε_g).comp continuous_snd)))))
  have hint : ContDiff ℝ (0 : ℕ∞) (fun x : ℝ × ℝ ↦ ∫ l in (0 : ℝ)..1, f (x, l)) :=
    (contDiff_zero.mpr hf_cont).parametric_intervalIntegral
  refine (contDiff_zero.mp hint).congr fun p ↦ ?_
  dsimp only [Function.uncurry]
  rw [wavelengthRate_def]
  refine intervalIntegral.integral_congr fun l hl ↦ ?_
  rw [uIcc_of_le zero_le_one] at hl
  dsimp only [f]
  rw [adimIntensity_def, adimIntensity_def, clampUnit_eq_self hl]

private lemma abs_exp_sub_exp_le {u v B : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |Real.exp u - Real.exp v| ≤ Real.exp B * |u - v| := by
  have hB : -B ≤ B := by linarith [abs_nonneg u]
  have hderiv : ∀ x ∈ Icc (-B) B, HasDerivWithinAt Real.exp (Real.exp x) (Icc (-B) B) x :=
    fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc (-B) B, ‖Real.exp x‖ ≤ Real.exp B := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  have hmvt := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (abs_le.mp hv) (abs_le.mp hu)
  simpa only [Real.norm_eq_abs] using hmvt

/-- Explicit Lipschitz bound for `adimIntensity` in the cumulative mass argument `m` on
$[-R, R]$ for depth $|z| \le Z$. -/
theorem abs_adimIntensity_sub_le_of_bounds {μ M_I M_ν M_g Z R : ℝ} {I ε_ν ε_g : ℝ → ℝ}
    {l z m₁ m₂ : ℝ} (hI : |I l| ≤ M_I) (hν : |ε_ν l| ≤ M_ν) (hg : |ε_g l| ≤ M_g)
    (hz : |z| ≤ Z) (hm₁ : |m₁| ≤ R) (hm₂ : |m₂| ≤ R) :
    |adimIntensity μ I ε_ν ε_g l z m₁ - adimIntensity μ I ε_ν ε_g l z m₂| ≤
      M_I * Real.exp (|μ| * (M_ν * R + Z * M_g)) * |μ| * M_ν * |m₁ - m₂| := by
  have hM_I : 0 ≤ M_I := (abs_nonneg _).trans hI
  have hM_ν : 0 ≤ M_ν := (abs_nonneg _).trans hν
  have hZ : 0 ≤ Z := (abs_nonneg _).trans hz
  set B := |μ| * (M_ν * R + Z * M_g)
  have hexp_bdd : ∀ m : ℝ, |m| ≤ R → |-μ * (ε_ν l * m + z * ε_g l)| ≤ B := fun m hm ↦ by
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg μ)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hν hm (abs_nonneg _) hM_ν
    · rw [abs_mul]; exact mul_le_mul hz hg (abs_nonneg _) hZ
  rw [adimIntensity_def, adimIntensity_def, ← mul_sub, abs_mul]
  have hexp := abs_exp_sub_exp_le (hexp_bdd m₁ hm₁) (hexp_bdd m₂ hm₂)
  have harg : |-μ * (ε_ν l * m₁ + z * ε_g l) - (-μ * (ε_ν l * m₂ + z * ε_g l))| ≤
      |μ| * M_ν * |m₁ - m₂| := by
    rw [show -μ * (ε_ν l * m₁ + z * ε_g l) - (-μ * (ε_ν l * m₂ + z * ε_g l)) =
      -μ * ε_ν l * (m₁ - m₂) by ring, abs_mul, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν (abs_nonneg μ)) (abs_nonneg _)
  calc |I l| * |Real.exp (-μ * (ε_ν l * m₁ + z * ε_g l)) -
        Real.exp (-μ * (ε_ν l * m₂ + z * ε_g l))|
      ≤ M_I * (Real.exp B * |-μ * (ε_ν l * m₁ + z * ε_g l) -
          (-μ * (ε_ν l * m₂ + z * ε_g l))|) :=
        mul_le_mul hI hexp (abs_nonneg _) hM_I
    _ ≤ M_I * (Real.exp B * (|μ| * M_ν * |m₁ - m₂|)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left harg (Real.exp_pos B).le) hM_I
    _ = M_I * Real.exp B * |μ| * M_ν * |m₁ - m₂| := by ring

/-- Explicit Lipschitz bound for `wavelengthRate` in the cumulative mass argument `m` on
$[-R, R]$ for depth $|z| \le Z$. -/
theorem abs_wavelengthRate_sub_le_of_bounds {μ M_I M_ν M_g Z R : ℝ} {I ε_ν ε_g : ℝ → ℝ}
    (hI_cont : ContinuousOn I (Icc 0 1)) (hν_cont : ContinuousOn ε_ν (Icc 0 1))
    (hg_cont : ContinuousOn ε_g (Icc 0 1))
    (hI : ∀ l ∈ Icc 0 1, |I l| ≤ M_I) (hν : ∀ l ∈ Icc 0 1, |ε_ν l| ≤ M_ν)
    (hg : ∀ l ∈ Icc 0 1, |ε_g l| ≤ M_g)
    {z m₁ m₂ : ℝ} (hz : |z| ≤ Z) (hm₁ : |m₁| ≤ R) (hm₂ : |m₂| ≤ R) :
    |wavelengthRate μ I ε_ν ε_g z m₁ - wavelengthRate μ I ε_ν ε_g z m₂| ≤
      2 * M_I * Real.exp (|μ| * (M_ν * R + Z * M_g)) * |μ| * M_ν * |m₁ - m₂| := by
  have hint : ∀ m : ℝ,
      IntervalIntegrable (fun l ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g l z m)) volume 0 1 := by
    intro m
    refine (continuous_eilersPeeters.comp_continuousOn ?_).intervalIntegrable_of_Icc zero_le_one
    simp_rw [adimIntensity_def]
    exact hI_cont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((hν_cont.mul continuousOn_const).add
        (continuousOn_const.mul hg_cont))))
  rw [wavelengthRate_def, wavelengthRate_def, ← intervalIntegral.integral_sub (hint m₁) (hint m₂)]
  have hpt : ∀ l ∈ uIoc (0 : ℝ) 1,
      ‖eilersPeeters (adimIntensity μ I ε_ν ε_g l z m₁) -
        eilersPeeters (adimIntensity μ I ε_ν ε_g l z m₂)‖ ≤
        2 * M_I * Real.exp (|μ| * (M_ν * R + Z * M_g)) * |μ| * M_ν * |m₁ - m₂| := by
    intro l hl
    have hl_cc : l ∈ Icc 0 1 := by
      have h1 := uIoc_subset_uIcc hl
      rwa [uIcc_of_le (zero_le_one' ℝ)] at h1
    rw [Real.norm_eq_abs]
    calc |eilersPeeters (adimIntensity μ I ε_ν ε_g l z m₁) -
          eilersPeeters (adimIntensity μ I ε_ν ε_g l z m₂)|
        ≤ 2 * |adimIntensity μ I ε_ν ε_g l z m₁ - adimIntensity μ I ε_ν ε_g l z m₂| :=
          abs_eilersPeeters_sub_le _ _
      _ ≤ 2 * (M_I * Real.exp (|μ| * (M_ν * R + Z * M_g)) * |μ| * M_ν * |m₁ - m₂|) :=
          mul_le_mul_of_nonneg_left
            (abs_adimIntensity_sub_le_of_bounds (hI l hl_cc) (hν l hl_cc) (hg l hl_cc) hz hm₁ hm₂)
            zero_le_two
      _ = 2 * M_I * Real.exp (|μ| * (M_ν * R + Z * M_g)) * |μ| * M_ν * |m₁ - m₂| := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

private lemma exists_abs_le_on_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.abs
  exact ⟨|f x₀|, abs_nonneg _, fun x hx ↦ hmax hx⟩

/-- Uniform Lipschitz continuity of `wavelengthRate` in `m ∈ [-R, R]` uniformly over `z ∈ [0, Z]`.
-/
theorem exists_wavelengthRate_lipschitz_m_on (μ Z R : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ L_m : ℝ, 0 ≤ L_m ∧ ∀ z ∈ Icc 0 Z, ∀ m₁ ∈ Icc (-R) R, ∀ m₂ ∈ Icc (-R) R,
      |wavelengthRate μ I ε_ν ε_g z m₁ - wavelengthRate μ I ε_ν ε_g z m₂| ≤ L_m * |m₁ - m₂| := by
  obtain ⟨M_I, hMI_nn, hMI⟩ := exists_abs_le_on_Icc zero_le_one hI
  obtain ⟨M_ν, hMν_nn, hMν⟩ := exists_abs_le_on_Icc zero_le_one hε_ν
  obtain ⟨M_g, _, hMg⟩ := exists_abs_le_on_Icc zero_le_one hε_g
  refine ⟨2 * M_I * Real.exp (|μ| * (M_ν * |R| + |Z| * M_g)) * |μ| * M_ν, by positivity, ?_⟩
  intro z hz m₁ hm₁ m₂ hm₂
  have hz_abs : |z| ≤ |Z| := (abs_of_nonneg hz.1).trans_le ( hz.2.trans (le_abs_self Z) )
  have hm₁_abs : |m₁| ≤ |R| := abs_le.mpr ⟨( neg_le_neg (le_abs_self R) ).trans hm₁.1,
    hm₁.2.trans (le_abs_self R)⟩
  have hm₂_abs : |m₂| ≤ |R| := abs_le.mpr ⟨( neg_le_neg (le_abs_self R) ).trans hm₂.1,
    hm₂.2.trans (le_abs_self R)⟩
  exact abs_wavelengthRate_sub_le_of_bounds hI hε_ν hε_g hMI hMν hMg hz_abs hm₁_abs hm₂_abs

/-- Uniform Lipschitz continuity of `wavelengthRate` in `m ∈ [-R, R]` uniformly over `z ∈ [0, 1]`.
-/
theorem exists_wavelengthRate_lipschitz_m (μ R : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ L_m : ℝ, 0 ≤ L_m ∧ ∀ z ∈ Icc 0 1, ∀ m₁ ∈ Icc (-R) R, ∀ m₂ ∈ Icc (-R) R,
      |wavelengthRate μ I ε_ν ε_g z m₁ - wavelengthRate μ I ε_ν ε_g z m₂| ≤ L_m * |m₁ - m₂| :=
  exists_wavelengthRate_lipschitz_m_on μ 1 R hI hε_ν hε_g

/-! ### Implicit Volterra Integral Equation and Equivalence with the PDE -/

/-- Classical solution predicate for the dimensionless Volterra integral equation on
$[0, 1] \times [0, 1]$. -/
def IsVIESolution (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1) ∧
  ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
    c z t = Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t,
      wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ))

theorem isVIESolution_def {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ} :
    IsVIESolution ξ μ w I ε_ν ε_g c ↔
      ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
        c z t = Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t,
          wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)) := Iff.rfl

/-- Joint space-time continuity of a Volterra integral equation solution on $[0, 1]^2$. -/
theorem IsVIESolution.continuousOn {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsVIESolution ξ μ w I ε_ν ε_g c) :
    ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1) := h.1

/-- Exponential Volterra representation of `c z t` on $[0, 1]^2$. -/
theorem IsVIESolution.eq_exp {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsVIESolution ξ μ w I ε_ν ε_g c) {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c z t = Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t,
      wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)) := h.2 z hz t ht

/-- Localized Volterra integral equation solution predicate on a depth prefix
$[0, L_s] \times [0, 1]$. -/
def IsVIESolutionOn (L_s ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry c) (Icc 0 L_s ×ˢ Icc 0 1) ∧
  ∀ z ∈ Icc 0 L_s, ∀ t ∈ Icc 0 1,
    c z t = Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t,
      wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ))

theorem isVIESolutionOn_def {L_s ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ} :
    IsVIESolutionOn L_s ξ μ w I ε_ν ε_g c ↔
      ContinuousOn (Function.uncurry c) (Icc 0 L_s ×ˢ Icc 0 1) ∧
      ∀ z ∈ Icc 0 L_s, ∀ t ∈ Icc 0 1,
        c z t = Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t,
          wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)) := Iff.rfl

theorem IsVIESolutionOn.continuousOn {L_s ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsVIESolutionOn L_s ξ μ w I ε_ν ε_g c) :
    ContinuousOn (Function.uncurry c) (Icc 0 L_s ×ˢ Icc 0 1) := h.1

theorem IsVIESolutionOn.eq_exp {L_s ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsVIESolutionOn L_s ξ μ w I ε_ν ε_g c) {z t : ℝ}
    (hz : z ∈ Icc 0 L_s) (ht : t ∈ Icc 0 1) :
    c z t = Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t,
      wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)) := h.2 z hz t ht

@[simp, grind =]
theorem isVIESolutionOn_one (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) :
    IsVIESolutionOn 1 ξ μ w I ε_ν ε_g c ↔ IsVIESolution ξ μ w I ε_ν ε_g c := Iff.rfl

/-- Every global `IsVIESolution` restricts to `IsVIESolutionOn L_s` for $L_s \le 1$. -/
theorem IsVIESolution.isVIESolutionOn {L_s ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsVIESolution ξ μ w I ε_ν ε_g c) (hL : L_s ≤ 1) :
    IsVIESolutionOn L_s ξ μ w I ε_ν ε_g c :=
  ⟨h.1.mono (prod_mono (Icc_subset_Icc_right hL) Subset.rfl),
    fun z hz t ht ↦ h.2 z ⟨hz.1, hz.2.trans hL⟩ t ht⟩

private lemma continuous_upper_integral {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in a..p.2, F (p.1, s)) := by
  have hsub : ∀ p : ℝ × ℝ,
      (∫ s in a..p.2, F (p.1, s)) = (p.2 - a) * ∫ u in (0 : ℝ)..1, F (p.1, a + (p.2 - a) * u) := by
    intro p
    have hcomp := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ F (p.1, s)) (p.2 - a) a
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
    exact hcomp.symm
  simp_rw [hsub]
  have hinner : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1, a + (q.1.2 - a) * q.2)) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_const.add (((continuous_snd.comp continuous_fst).sub continuous_const).mul
        continuous_snd)))
  have hparam : ContDiff ℝ (0 : ℕ∞)
      (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, F (p.1, a + (p.2 - a) * u)) :=
    (contDiff_zero.mpr hinner).parametric_intervalIntegral
  exact (continuous_snd.sub continuous_const).mul (contDiff_zero.mp hparam)

private lemma hasDerivWithinAt_vie_time_integral (μ : ℝ) {I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hc : ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1))
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt
      (fun u ↦ ∫ τ in (0 : ℝ)..u, wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ))
      (wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ t)) (Icc 0 1) t := by
  let c_ext : ℝ × ℝ → ℝ := fun q ↦ c (clampUnit q.1) (clampUnit q.2)
  have hc_ext : Continuous c_ext := continuousOn_extSquare hc
  let M : ℝ → ℝ := fun τ ↦ ∫ ζ in (0 : ℝ)..z, c_ext (ζ, τ)
  have hM_cont : Continuous M := by
    have hswap : Continuous (fun q : ℝ × ℝ ↦ c_ext (q.2, q.1)) :=
      hc_ext.comp (continuous_snd.prodMk continuous_fst)
    exact (continuous_upper_integral hswap 0).comp (continuous_id.prodMk continuous_const)
  let G : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (M τ)
  have hG_cont : Continuous G :=
    (continuous_wavelengthRate μ hI hε_ν hε_g).comp (continuous_const.prodMk hM_cont)
  have hM_eq : ∀ τ ∈ Icc 0 1, M τ = ∫ ζ in (0 : ℝ)..z, c ζ τ := fun τ hτ ↦ by
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [uIcc_of_le hz.1] at hζ
    have hζ_cc : ζ ∈ Icc 0 1 := ⟨hζ.1, hζ.2.trans hz.2⟩
    dsimp only [c_ext]
    rw [clampUnit_eq_self hζ_cc, clampUnit_eq_self hτ]
  have hd : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, G τ) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 t)
      (hG_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hG_cont.continuousAt
  have hG_t : G t = wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ t) := by
    dsimp only [G]; rw [hM_eq t ht]
  rw [← hG_t]
  refine hd.hasDerivWithinAt.congr (fun u hu ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hu.1] at hτ
    dsimp only [G]
    rw [hM_eq τ ⟨hτ.1, hτ.2.trans hu.2⟩]
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    dsimp only [G]
    rw [hM_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩]

/-- Exact equivalence between classical solutions of the dimensionless photodegradation PDE
(`IsContinuousSolution`) and solutions of the implicit Volterra integral equation
(`IsVIESolution`). -/
theorem isContinuousSolution_iff_isVIESolution {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    IsContinuousSolution ξ μ w I ε_ν ε_g c ↔ IsVIESolution ξ μ w I ε_ν ε_g c := by
  constructor
  · intro hc
    refine ⟨hc.continuousOn, fun z hz t ht ↦ ?_⟩
    let g : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)
    let J : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, g τ
    let P : ℝ → ℝ := fun u ↦ c z u * Real.exp (ξ * w z * J u)
    have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hP_deriv : ∀ u ∈ Icc 0 1, HasDerivWithinAt P 0 (Icc 0 1) u := fun u hu ↦ by
      have hc_u := hc.hasDerivWithinAt hz hu
      rw [← wavelengthRate_def] at hc_u
      have hJ_u : HasDerivWithinAt J (g u) (Icc 0 1) u :=
        hasDerivWithinAt_vie_time_integral μ hI hε_ν hε_g hc.continuousOn hz hu
      have hexp_u : HasDerivWithinAt (fun s ↦ Real.exp (ξ * w z * J s))
          (Real.exp (ξ * w z * J u) * (ξ * w z * g u)) (Icc 0 1) u :=
        (hJ_u.const_mul (ξ * w z)).exp
      exact (hc_u.mul hexp_u).congr_deriv (by dsimp only [g]; ring)
    have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hP_deriv (C := 0) (fun _ _ ↦ by simp) h0_mem ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    have hP0 : P 0 = 1 := by
      dsimp only [P, J]
      rw [hc.init hz, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
    have hPt : c z t * Real.exp (ξ * w z * J t) = 1 := hnorm.trans hP0
    calc c z t
        = c z t * Real.exp (ξ * w z * J t) * Real.exp (-ξ * w z * J t) := by
          rw [mul_assoc, ← Real.exp_add, show ξ * w z * J t + -ξ * w z * J t = 0 by ring,
            Real.exp_zero, mul_one]
      _ = Real.exp (-ξ * w z * J t) := by rw [hPt, one_mul]
  · intro hc
    rw [isContinuousSolution_def]
    refine ⟨hc.continuousOn, fun z hz ↦ ?_, fun z hz t ht ↦ ?_⟩
    · rw [hc.eq_exp hz ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, mul_zero,
        Real.exp_zero]
    · rw [← wavelengthRate_def]
      have hJ_t := hasDerivWithinAt_vie_time_integral μ hI hε_ν hε_g hc.continuousOn hz ht
      have hexp := (hJ_t.const_mul (-ξ * w z)).exp
      refine (hexp.congr (fun u hu ↦ hc.eq_exp hz hu) (hc.eq_exp hz ht)).congr_deriv ?_
      rw [← hc.eq_exp hz ht]
      ring

/-- Positive non-vacuity witness for `IsVIESolution` on $[0, 1]^2$. -/
theorem isVIESolution_exp_witness :
    IsVIESolution 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun z t ↦ Real.exp (-(1 - z) * t)) :=
  (isContinuousSolution_iff_isVIESolution continuousOn_const continuousOn_const
    continuousOn_const).mp isContinuousSolution_exp_witness

/-- Negative non-vacuity witness for `IsVIESolution` on $[0, 1]^2$. -/
theorem not_isVIESolution_const_one :
    ¬ IsVIESolution 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 1) :=
  mt (isContinuousSolution_iff_isVIESolution continuousOn_const continuousOn_const
    continuousOn_const).mpr not_isContinuousSolution_const_one

/-- Positive non-vacuity witness for `IsVIESolutionOn` on $[0, 1]^2$. -/
theorem isVIESolutionOn_exp_witness :
    IsVIESolutionOn 1 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun z t ↦ Real.exp (-(1 - z) * t)) :=
  isVIESolution_exp_witness

/-- Negative non-vacuity witness for `IsVIESolutionOn` on $[0, 1]^2$. -/
theorem not_isVIESolutionOn_const_one :
    ¬ IsVIESolutionOn 1 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 1) :=
  not_isVIESolution_const_one

/-! ### Qualitative Properties of Volterra and PDE Solutions -/

/-- Unconditional strict positivity $0 < c(z, t)$ of any `IsVIESolution` on $[0, 1]^2$. -/
theorem IsVIESolution.pos {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    0 < c z t := by
  rw [hc.eq_exp hz ht]
  exact Real.exp_pos _

/-- Unit initial value $c(z, 0) = 1$ of any `IsVIESolution` for $z \in [0, 1]$. -/
theorem IsVIESolution.init {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {z : ℝ} (hz : z ∈ Icc 0 1) :
    c z 0 = 1 := by
  rw [hc.eq_exp hz ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, mul_zero, Real.exp_zero]

/-- At any impermeable depth ($w(z) = 0$), a Volterra solution remains identically equal to $1$. -/
theorem IsVIESolution.eq_one_of_water_eq_zero {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {z t : ℝ}
    (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hw : w z = 0) :
    c z t = 1 := by
  rw [hc.eq_exp hz ht, hw, mul_zero, zero_mul, Real.exp_zero]

/-- Closed-form exponential decay at the illuminated surface $z = 0$ for any `IsVIESolution`. -/
theorem IsVIESolution.surface_eq {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {t : ℝ} (ht : t ∈ Icc 0 1) :
    c 0 t = Real.exp (-ξ * w 0 * (∫ l in (0 : ℝ)..1, eilersPeeters (I l)) * t) := by
  rw [hc.eq_exp ⟨le_rfl, zero_le_one⟩ ht]
  simp_rw [intervalIntegral.integral_same, wavelengthRate_zero_depth,
    intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  ring

/-- Unconditional exponential growth bounds
$\exp(-|\xi w(z)| t) \le c(z, t) \le \exp(|\xi w(z)| t)$ for any `IsVIESolution`. -/
theorem IsVIESolution.exp_bounds {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    Real.exp (-|ξ * w z| * t) ≤ c z t ∧ c z t ≤ Real.exp (|ξ * w z| * t) := by
  have hint : |∫ τ in (0 : ℝ)..t, wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)| ≤ t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := 1)
      (f := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ))
      (fun τ _ ↦ by simpa only [Real.norm_eq_abs] using abs_wavelengthRate_le_one _ _ _ _ _ _)
    simpa [abs_of_nonneg ht.1] using h
  have habs : |-ξ * w z * ∫ τ in (0 : ℝ)..t,
      wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)| ≤ |ξ * w z| * t := by
    rw [show -ξ * w z = -(ξ * w z) by ring, neg_mul, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hint (abs_nonneg _)
  rw [hc.eq_exp hz ht, Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩

/-- Upper bound $c(z, t) \le 1$ whenever $0 \le \xi w(z)$ and the surface irradiance `I` is
nonnegative on $[0, 1]$. -/
theorem IsVIESolution.le_one {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hξw : 0 ≤ ξ * w z) (hI : ∀ l ∈ Icc 0 1, 0 ≤ I l) :
    c z t ≤ 1 := by
  rw [hc.eq_exp hz ht, Real.exp_le_one_iff]
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t,
      wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ) :=
    intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ wavelengthRate_nonneg hI _ _
  nlinarith

/-- Every `IsVIESolution` takes values in $(0, 1]$ when $0 \le \xi w(z)$ and $0 \le I$ on
$[0, 1]$. -/
theorem IsVIESolution.mem_Ioc {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hξw : 0 ≤ ξ * w z) (hI : ∀ l ∈ Icc 0 1, 0 ≤ I l) :
    c z t ∈ Ioc 0 1 :=
  ⟨hc.pos hz ht, hc.le_one hz ht hξw hI⟩

/-- Time antitonicity $t_1 \le t_2 \implies c(z, t_2) \le c(z, t_1)$ for any `IsVIESolution` under
$0 \le \xi w(z)$ and nonnegative continuous optical data. -/
theorem IsVIESolution.anti_time {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hI_cont : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l) {z t₁ t₂ : ℝ}
    (hz : z ∈ Icc 0 1) (ht₁ : t₁ ∈ Icc 0 1) (ht₂ : t₂ ∈ Icc 0 1)
    (hξw : 0 ≤ ξ * w z) (htt : t₁ ≤ t₂) :
    c z t₂ ≤ c z t₁ := by
  let g : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    let c_ext : ℝ × ℝ → ℝ := fun q ↦ c (clampUnit q.1) (clampUnit q.2)
    have hswap : Continuous (fun q : ℝ × ℝ ↦ c_ext (q.2, q.1)) :=
      (continuousOn_extSquare hc.continuousOn).comp (continuous_snd.prodMk continuous_fst)
    have hM : Continuous (fun τ ↦ ∫ ζ in (0 : ℝ)..z, c_ext (ζ, τ)) :=
      (continuous_upper_integral hswap 0).comp (continuous_id.prodMk continuous_const)
    refine ((continuous_wavelengthRate μ hI_cont hε_ν hε_g).comp
      ((continuous_const (y := z)).prodMk hM)).continuousOn.congr fun τ hτ ↦ ?_
    dsimp only [g, Function.comp_apply, Function.uncurry]
    congr 1
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [uIcc_of_le hz.1] at hζ
    dsimp only [c_ext]
    rw [clampUnit_eq_self ⟨hζ.1, hζ.2.trans hz.2⟩, clampUnit_eq_self hτ]
  have hint1 : IntervalIntegrable g volume 0 t₁ :=
    (hg_cont.mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
  have hint2 : IntervalIntegrable g volume t₁ t₂ :=
    (hg_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc htt
  have hsplit : (∫ τ in (0 : ℝ)..t₂, g τ) = (∫ τ in (0 : ℝ)..t₁, g τ) + ∫ τ in t₁..t₂, g τ :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have htail : 0 ≤ ∫ τ in t₁..t₂, g τ :=
    intervalIntegral.integral_nonneg htt fun τ _ ↦ wavelengthRate_nonneg hI_nn _ _
  rw [hc.eq_exp hz ht₂, hc.eq_exp hz ht₁, Real.exp_le_exp]
  change -ξ * w z * ∫ τ in (0 : ℝ)..t₂, g τ ≤ -ξ * w z * ∫ τ in (0 : ℝ)..t₁, g τ
  rw [hsplit]
  nlinarith


end

end Papers.arxiv_2411_06997
