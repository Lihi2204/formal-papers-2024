module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Shah, R. K. Shishir, Manjaree, Shreya
   Pithva, T. Y. Booritth Balaji, Rahul Agarwal Singh, "Non Gaussian statistics in static and
   dynamic Galton boards", arXiv:2404.19478 (v2), https://arxiv.org/abs/2404.19478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2404_19478.Dynamic1D
public import Papers.arxiv_2404_19478.Dynamic2D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Probability.Density

/-!
# Dynamic Galton Board: 2D Characteristic Function, Cumulant-Generating Function, and Cumulants

This module completes Section 4.4 (`main.tex:327–350`, Eqs. (30)–(32)), Section 5
(`main.tex:351–356`), and Appendix B (`main.tex:392–410`, Eqs. (B.2)–(B.3)) of `arXiv:2404.19478v2`
(*Non-Gaussian statistics in static and dynamic Galton Boards*).

## Main declarations

- `Papers.«arxiv-2404.19478».charFun2DFirstOrder`,
  `Papers.«arxiv-2404.19478».charFun2DFirstOrder_eq_bessel`,
  `Papers.«arxiv-2404.19478».charFun2DFirstOrder_zero`: normalized first-order 2D characteristic
  function against `phaseDensity2D Γ δ` and its closed-form evaluation in terms of `Real.besselJ 0`
  and `Real.besselJ 2`.
- `Papers.«arxiv-2404.19478».cgf2DRe`, `Papers.«arxiv-2404.19478».cgf2DIm`,
  `Papers.«arxiv-2404.19478».cgf2D`, `Papers.«arxiv-2404.19478».exp_cgf2D_zero_beta2`,
  `Papers.«arxiv-2404.19478».hasDerivAt_exp_cgf2D_beta2_zero`,
  `Papers.«arxiv-2404.19478».norm_exp_cgf2D_sub_charFun2DFirstOrder_le`: repaired first-order 2D
  cumulant-generating function $C(k)$ (Eq. (31)), exact first-order agreement in $\beta_2$ with
  `charFun2DFirstOrder`, and explicit quadratic $O(\beta_2^2)$ remainder bound.
- `Papers.«arxiv-2404.19478».iteratedDeriv_cgf2D_one`,
  `Papers.«arxiv-2404.19478».iteratedDeriv_cgf2D_two`,
  `Papers.«arxiv-2404.19478».iteratedDeriv_cgf2D_three`,
  `Papers.«arxiv-2404.19478».cumulant3_2D_eq_cos_sub_cos`,
  `Papers.«arxiv-2404.19478».iteratedDeriv_cgf2D_four`: genuine iterated-derivative cumulant
  evaluations $(-i)^n C^{(n)}(0)$ for $n = 1, 2, 3, 4$ (repaired Eq. (32)).
- `Papers.«arxiv-2404.19478».dynamicBoard2DMeasure`,
  `Papers.«arxiv-2404.19478».isProbabilityMeasure_dynamicBoard2DMeasure`,
  `Papers.«arxiv-2404.19478».dynamicBoard2DFirstOrderRV`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoard2DFirstOrderRV_one`, and concrete counterexamples
  `Papers.«arxiv-2404.19478».exists_cumulant2D_one_ne_paper`,
  `Papers.«arxiv-2404.19478».exists_cumulant2D_three_ne_paper`,
  `Papers.«arxiv-2404.19478».exists_cumulant2D_four_ne_paper`: genuine product probability space
  $\mathcal{N}(0, 2 D' y) \otimes \mathrm{phaseMeasure2D}(\Gamma, \delta)$, first cumulant
  `ProbabilityTheory.cumulant` matching `(-I)^1 * iteratedDeriv 1 (cgf2D ...) 0`, and non-vacuous
  disproofs of the printed prefactors/signs in Eq. (32) (lines 1, 3, 4).
- `Papers.«arxiv-2404.19478».cgf2D_zero_sigma2`,
  `Papers.«arxiv-2404.19478».iteratedDeriv_cgf2D_one_zero_sigma2`,
  `Papers.«arxiv-2404.19478».iteratedDeriv_cgf2D_three_zero_sigma2`,
  `Papers.«arxiv-2404.19478».integral_elliptical_cumulant1_period`,
  `Papers.«arxiv-2404.19478».integral_elliptical_cumulant3_period`,
  `Papers.«arxiv-2404.19478».integral_elliptical_cumulant3_eq_zero_iff`: 1D reduction at
  $\omega_2 = 0$ ($\sigma_2 = 0$) and full-period height averages for elliptical
  ($\omega_1 = \omega_2$) 2D forcing (`main.tex:346–350`).

## Source correspondence

- `main.tex` (`arXiv:2404.19478v2`):
  - Section 4.4 (`main.tex:327–350`), Eqs. (30)–(32): `charFun2DFirstOrder`,
    `charFun2DFirstOrder_eq_bessel`, `cgf2D`, `iteratedDeriv_cgf2D_one`,
    `iteratedDeriv_cgf2D_two`, `iteratedDeriv_cgf2D_three`, `cumulant3_2D_eq_cos_sub_cos`,
    `iteratedDeriv_cgf2D_four`, `cumulant_dynamicBoard2DFirstOrderRV_one`, `cgf2D_zero_sigma2`,
    `integral_elliptical_cumulant1_period`, `integral_elliptical_cumulant3_period`,
    `integral_elliptical_cumulant3_eq_zero_iff`.
  - Appendix B (`main.tex:404–410`), Eq. (B.3): `charFun2DFirstOrder_eq_bessel`,
    `hasDerivAt_exp_cgf2D_beta2_zero`, `norm_exp_cgf2D_sub_charFun2DFirstOrder_le`.
  - Normalization and sign adjustments: Appendix B Eq. (B.3) (`main.tex:406`) and Section 4.4
    Eq. (31) and Eq. (32) (lines 1 and 3, `main.tex:333–341`) carry an extra factor of $\pi$ inside
    $d = \frac{1}{2}\pi\sigma_1\beta_2\beta_1\sin(\sigma_2 y/2)$ together with sign/factor
    propagation in $\kappa_1$ and $\kappa_3$; Eq. (32) (line 4, `main.tex:342`) prints
    $+6[\beta_1\sin(\sigma_1 y/2)]^4$ instead of $-6[\beta_1\sin(\sigma_1 y/2)]^4$. Repaired
    forms and non-vacuous counterexamples (`exists_cumulant2D_one_ne_paper`,
    `exists_cumulant2D_three_ne_paper`, `exists_cumulant2D_four_ne_paper`) are proved below
    (see also `README.md`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2404_19478

/-! ### 1. Normalized First-Order 2D Characteristic Function (Eqs. (30) & (B.3)) -/

/-- Normalized first-order 2D characteristic function $\widetilde{\mathbb{P}}(k, y)$ obtained by
averaging the single-trajectory Fourier factor against the normalized phase correlation density
`phaseDensity2D Γ δ` on $[-\pi, \pi]^2$ (Eq. (30) & Appendix B Eq. (B.1)). -/
noncomputable def charFun2DFirstOrder (D' Γ σ₁ σ₂ β₁ β₂ δ k y : ℝ) : ℂ :=
  Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ)) *
    ∫ φ in (-Real.pi)..Real.pi, ∫ ψ in (-Real.pi)..Real.pi,
      (phaseDensity2D Γ δ (φ, ψ) : ℂ) *
        Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y))))

/-- Unfolds `charFun2DFirstOrder` to its defining double integral. -/
theorem charFun2DFirstOrder_def (D' Γ σ₁ σ₂ β₁ β₂ δ k y : ℝ) :
    charFun2DFirstOrder D' Γ σ₁ σ₂ β₁ β₂ δ k y =
      Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ)) *
        ∫ φ in (-Real.pi)..Real.pi, ∫ ψ in (-Real.pi)..Real.pi,
          (phaseDensity2D Γ δ (φ, ψ) : ℂ) *
            Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
            (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
              (Real.sin ψ - Real.sin (ψ + σ₂ * y)))) := rfl

/-- Exact evaluation of `charFun2DFirstOrder` in terms of `Real.besselJ 0` and `Real.besselJ 2`
(repaired Appendix B Eq. (B.3), free of the spurious factor of $\pi$ from $2\pi$
double-counting). -/
theorem charFun2DFirstOrder_eq_bessel (D' Γ σ₁ σ₂ β₁ β₂ δ k y : ℝ) :
    let v := 2 * β₁ * Real.sin (σ₁ * y / 2)
    charFun2DFirstOrder D' Γ σ₁ σ₂ β₁ β₂ δ k y =
      Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ)) *
        ((Real.besselJ 0 (k * v) : ℂ) -
          Complex.I * (k * Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
            ((Real.besselJ 0 (k * v) : ℂ) * Real.sin (δ + (σ₁ - σ₂ / 2) * y) -
              (Real.besselJ 2 (k * v) : ℂ) * Real.sin (δ - σ₂ / 2 * y))) := by
  dsimp only
  rw [charFun2DFirstOrder_def]
  let g0r : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let G₀ : ℂ := (g0r : ℂ)
  let h : ℝ := g0r * Γ
  have hg0r : g0r ≠ 0 := inv_ne_zero (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hG₀ : G₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hg0r
  have hΓ_eq : (Γ : ℂ) = (h : ℂ) / G₀ := by
    dsimp only [h, G₀]
    push_cast
    rw [mul_comm (g0r : ℂ) (Γ : ℂ), mul_div_cancel_right₀ _ hG₀]
  have hcongr : (∫ φ in (-Real.pi)..Real.pi, ∫ ψ in (-Real.pi)..Real.pi,
      (phaseDensity2D Γ δ (φ, ψ) : ℂ) *
        Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y))))) =
      ∫ φ in (-Real.pi)..Real.pi, ∫ ψ in (-Real.pi)..Real.pi,
        phaseKernel2D G₀ ((h : ℂ) * Complex.exp (Complex.I * δ))
            ((h : ℂ) * Complex.exp (-Complex.I * δ)) φ ψ *
          Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
          (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
            (Real.sin ψ - Real.sin (ψ + σ₂ * y)))) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ intervalIntegral.integral_congr fun ψ _ ↦ ?_
    have hk := phaseKernel2D_eq_phaseDensity2D Γ δ φ ψ
    dsimp only at hk
    have hh_eq : (h : ℂ) = (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * (Γ : ℂ) := by
      dsimp only [h, g0r]; push_cast; rfl
    rw [hh_eq]
    dsimp only [G₀, g0r]
    rw [hk]
  rw [hcongr, integral_phaseKernel2D_firstOrder G₀ h δ Γ σ₁ σ₂ β₁ β₂ k y hG₀ hΓ_eq]
  have hnorm : (2 * (Real.pi : ℂ)) ^ 2 * G₀ = 1 := by
    dsimp only [G₀, g0r]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero 2 h2pi)
  rw [hnorm, one_mul]
  ring

/-- Normalization $\widetilde{\mathbb{P}}(0, y) = 1$ at wavenumber $k = 0$. -/
@[simp]
theorem charFun2DFirstOrder_zero (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) :
    charFun2DFirstOrder D' Γ σ₁ σ₂ β₁ β₂ δ 0 y = 1 := by
  rw [charFun2DFirstOrder_eq_bessel]
  simp

/-! ### 2. Repaired 2D Cumulant-Generating Function (Eq. (31)) and $O(\beta_2^2)$ Bridge -/

/-- Even (real) part $-D' y k^2 + \ln(G_0 J_0(k v))$ of the first-order 2D cumulant-generating
function (Eq. (31), `main.tex:333`), with $v = 2 \beta_1 \sin(\sigma_1 y / 2)$. -/
noncomputable def cgf2DRe (G₀ D' σ₁ β₁ y k : ℝ) : ℝ :=
  -(D' * y) * k ^ 2 + Real.log (G₀ * Real.besselJ 0 (k * (2 * β₁ * Real.sin (σ₁ * y / 2))))

/-- Odd (imaginary-coefficient) part of the repaired first-order 2D cumulant-generating function
(Eq. (31), `main.tex:333`), induced by vertical forcing $\beta_2$ and phase correlation $\Gamma$. -/
noncomputable def cgf2DIm (Γ σ₁ σ₂ β₁ β₂ δ y k : ℝ) : ℝ :=
  let v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  k * Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2) *
    (Real.sin (δ + (σ₁ - σ₂ / 2) * y) -
      (Real.besselJ 2 (k * v) / Real.besselJ 0 (k * v)) * Real.sin (δ - σ₂ / 2 * y))

/-- Repaired first-order 2D cumulant-generating function
$C(k) = C_{\mathrm{re}}(k) - i\,C_{\mathrm{im}}(k)$ (Eq. (31), `main.tex:333`). -/
noncomputable def cgf2D (G₀ D' Γ σ₁ σ₂ β₁ β₂ δ y k : ℝ) : ℂ :=
  (cgf2DRe G₀ D' σ₁ β₁ y k : ℂ) - Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ)

theorem cgf2D_def (G₀ D' Γ σ₁ σ₂ β₁ β₂ δ y k : ℝ) :
    cgf2D G₀ D' Γ σ₁ σ₂ β₁ β₂ δ y k =
      (cgf2DRe G₀ D' σ₁ β₁ y k : ℂ) - Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ) := rfl

private lemma exp_cgf2D_one_eq {D' Γ σ₁ σ₂ β₁ β₂ δ y k : ℝ}
    (hJ0 : 0 < Real.besselJ 0 (k * (2 * β₁ * Real.sin (σ₁ * y / 2)))) :
    Complex.exp (cgf2D 1 D' Γ σ₁ σ₂ β₁ β₂ δ y k) =
      Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ)) *
        (Real.besselJ 0 (k * (2 * β₁ * Real.sin (σ₁ * y / 2))) : ℂ) *
        Complex.exp (-Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ)) := by
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  rw [cgf2D_def, sub_eq_add_neg, Complex.exp_add]
  have hre : Complex.exp (cgf2DRe 1 D' σ₁ β₁ y k : ℂ) =
      Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ)) * (Real.besselJ 0 (k * v) : ℂ) := by
    rw [cgf2DRe, one_mul, ← Complex.ofReal_exp, Real.exp_add, Real.exp_log hJ0, Complex.ofReal_mul,
      Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hre, ← neg_mul]

private lemma charFun2DFirstOrder_eq_mul_one_sub {D' Γ σ₁ σ₂ β₁ β₂ δ k y : ℝ}
    (hJ0 : Real.besselJ 0 (k * (2 * β₁ * Real.sin (σ₁ * y / 2))) ≠ 0) :
    charFun2DFirstOrder D' Γ σ₁ σ₂ β₁ β₂ δ k y =
      Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ)) *
        (Real.besselJ 0 (k * (2 * β₁ * Real.sin (σ₁ * y / 2))) : ℂ) *
        (1 - Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ)) := by
  have hb := charFun2DFirstOrder_eq_bessel D' Γ σ₁ σ₂ β₁ β₂ δ k y
  dsimp only at hb
  rw [hb]
  unfold cgf2DIm
  dsimp only
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  have hJ0C : (Real.besselJ 0 (k * v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ0
  push_cast
  field_simp [hJ0C]

/-- At $\beta_2 = 0$, $\exp(C(k))$ with $G_0 = 1$ equals `charFun2DFirstOrder` on the positivity
region $J_0(k v) > 0$. -/
theorem exp_cgf2D_zero_beta2 {D' Γ σ₁ σ₂ β₁ δ y k : ℝ}
    (hJ0 : 0 < Real.besselJ 0 (k * (2 * β₁ * Real.sin (σ₁ * y / 2)))) :
    Complex.exp (cgf2D 1 D' Γ σ₁ σ₂ β₁ 0 δ y k) =
      charFun2DFirstOrder D' Γ σ₁ σ₂ β₁ 0 δ k y := by
  rw [exp_cgf2D_one_eq hJ0, charFun2DFirstOrder_eq_mul_one_sub hJ0.ne']
  simp [cgf2DIm]

/-- Exact first-order agreement in $\beta_2$ at $\beta_2 = 0$: $\beta_2 \mapsto \exp(C(k))$ and
$\beta_2 \mapsto \widetilde{\mathbb{P}}(k, y)$ have identical $\beta_2$-derivatives at $\beta_2 = 0$
whenever $J_0(k v) > 0$. -/
theorem hasDerivAt_exp_cgf2D_beta2_zero {D' Γ σ₁ σ₂ β₁ δ y k : ℝ}
    (hJ0 : 0 < Real.besselJ 0 (k * (2 * β₁ * Real.sin (σ₁ * y / 2)))) :
    let v := 2 * β₁ * Real.sin (σ₁ * y / 2)
    let slope : ℂ := -Complex.I * Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ)) *
      (k * Γ * σ₁ * β₁ * Real.sin (σ₂ * y / 2)) *
        ((Real.besselJ 0 (k * v) : ℂ) * Real.sin (δ + (σ₁ - σ₂ / 2) * y) -
          (Real.besselJ 2 (k * v) : ℂ) * Real.sin (δ - σ₂ / 2 * y))
    HasDerivAt (fun β₂ : ℝ ↦ Complex.exp (cgf2D 1 D' Γ σ₁ σ₂ β₁ β₂ δ y k)) slope 0 ∧
      HasDerivAt (fun β₂ : ℝ ↦ charFun2DFirstOrder D' Γ σ₁ σ₂ β₁ β₂ δ k y) slope 0 := by
  dsimp only
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  set E : ℂ := Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ))
  set J0 : ℝ := Real.besselJ 0 (k * v)
  set J2 : ℝ := Real.besselJ 2 (k * v)
  set c : ℝ := k * Γ * σ₁ * β₁ * Real.sin (σ₂ * y / 2) *
    (Real.sin (δ + (σ₁ - σ₂ / 2) * y) - (J2 / J0) * Real.sin (δ - σ₂ / 2 * y))
  have him : ∀ β₂ : ℝ, cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k = c * β₂ := fun β₂ ↦ by
    dsimp only [cgf2DIm, c, J0, J2, v]; ring
  have hslope_eq : -Complex.I * E * (k * Γ * σ₁ * β₁ * Real.sin (σ₂ * y / 2)) *
      ((J0 : ℂ) * Real.sin (δ + (σ₁ - σ₂ / 2) * y) -
        (J2 : ℂ) * Real.sin (δ - σ₂ / 2 * y)) = E * (J0 : ℂ) * (-Complex.I * (c : ℂ)) := by
    have hJ0C : (J0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ0.ne'
    dsimp only [c]
    push_cast
    field_simp [hJ0C]
  rw [hslope_eq]
  have hlin : HasDerivAt (fun β₂ : ℝ ↦ -Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ))
      (-Complex.I * (c : ℂ)) 0 := by
    simp_rw [him]
    have h1 : HasDerivAt (fun β₂ : ℝ ↦ ((c * β₂ : ℝ) : ℂ)) (c : ℂ) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul c).congr_deriv (mul_one c)).ofReal_comp
    exact h1.const_mul (-Complex.I)
  constructor
  · have heq : (fun β₂ : ℝ ↦ Complex.exp (cgf2D 1 D' Γ σ₁ σ₂ β₁ β₂ δ y k)) =
        fun β₂ : ℝ ↦ E * (J0 : ℂ) *
          Complex.exp (-Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ)) := by
      ext β₂; exact exp_cgf2D_one_eq hJ0
    rw [heq]
    have hexp := hlin.cexp
    rw [him 0, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hexp
    exact hexp.const_mul (E * (J0 : ℂ))
  · have heq : (fun β₂ : ℝ ↦ charFun2DFirstOrder D' Γ σ₁ σ₂ β₁ β₂ δ k y) =
        fun β₂ : ℝ ↦ E * (J0 : ℂ) * (1 - Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ)) := by
      ext β₂; exact charFun2DFirstOrder_eq_mul_one_sub hJ0.ne'
    rw [heq]
    have hsub' : HasDerivAt (fun β₂ : ℝ ↦ (1 : ℂ) - Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ))
        (-Complex.I * (c : ℂ)) 0 := by
      refine (((hasDerivAt_const (0 : ℝ) (1 : ℂ)).add hlin).congr_deriv
        (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun β₂ ↦ ?_)
      dsimp only [Pi.add_apply]
      ring
    exact hsub'.const_mul (E * (J0 : ℂ))

private lemma norm_exp_neg_I_sub_one_sub_le (α : ℝ) :
    ‖Complex.exp (-Complex.I * (α : ℂ)) - (1 - Complex.I * (α : ℂ))‖ ≤ α ^ 2 := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ)) - (1 - Complex.I * (t : ℂ))
  have hd : ∀ t ∈ segment ℝ 0 α, HasDerivWithinAt g
      (-Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) - 1)) (segment ℝ 0 α) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - Complex.I * (s : ℂ)) (-Complex.I) t := by
      refine (((hasDerivAt_const t (1 : ℂ)).add h1).congr_deriv (zero_add _)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)
      dsimp only [Pi.add_apply]
      ring
    exact ((h1.cexp.sub h2).congr_deriv (by ring)).hasDerivWithinAt
  have hlip : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
    intro t
    have hd0 : ∀ s ∈ segment ℝ 0 t, HasDerivWithinAt
        (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ)))
        (Complex.exp (-Complex.I * (s : ℂ)) * (-Complex.I)) (segment ℝ 0 t) s := by
      intro s _
      have hs1 : HasDerivAt (fun u : ℝ ↦ -Complex.I * (u : ℂ)) (-Complex.I) s := by
        simpa using (hasDerivAt_id s).ofReal_comp.const_mul (-Complex.I)
      exact hs1.cexp.hasDerivWithinAt
    have hb0 : ∀ s ∈ segment ℝ 0 t,
        ‖Complex.exp (-Complex.I * (s : ℂ)) * (-Complex.I)‖ ≤ 1 := by
      intro s _
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one,
        show -Complex.I * (s : ℂ) = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hm0 := (convex_segment 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd0 hb0 (left_mem_segment ℝ 0 t) (right_mem_segment ℝ 0 t)
    simpa [Real.norm_eq_abs] using hm0
  have hbound : ∀ t ∈ segment ℝ 0 α,
      ‖-Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) - 1)‖ ≤ |α| := by
    intro t ht
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    obtain ⟨a, b, _, hb, hab, rfl⟩ := ht
    have hle : |a • (0 : ℝ) + b • α| ≤ |α| := by
      rw [smul_zero, zero_add, smul_eq_mul, abs_mul, abs_of_nonneg hb]
      nlinarith [abs_nonneg α]
    exact (hlip _).trans hle
  have hmvt := (convex_segment 0 α).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (left_mem_segment ℝ 0 α) (right_mem_segment ℝ 0 α)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  calc ‖g α‖ ≤ |α| * |α| := hmvt
    _ = α ^ 2 := by rw [← sq, sq_abs]

/-- Explicit $O(\beta_2^2)$ quadratic remainder bound between $\exp(C(k))$ (with $G_0 = 1$) and
`charFun2DFirstOrder` on $J_0(k v) > 0$. -/
theorem norm_exp_cgf2D_sub_charFun2DFirstOrder_le {D' Γ σ₁ σ₂ β₁ β₂ δ y k : ℝ}
    (hJ0 : 0 < Real.besselJ 0 (k * (2 * β₁ * Real.sin (σ₁ * y / 2)))) :
    let v := 2 * β₁ * Real.sin (σ₁ * y / 2)
    ‖Complex.exp (cgf2D 1 D' Γ σ₁ σ₂ β₁ β₂ δ y k) -
        charFun2DFirstOrder D' Γ σ₁ σ₂ β₁ β₂ δ k y‖ ≤
      Real.exp (-D' * k ^ 2 * y) * Real.besselJ 0 (k * v) *
        (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k) ^ 2 := by
  dsimp only
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  rw [exp_cgf2D_one_eq hJ0, charFun2DFirstOrder_eq_mul_one_sub hJ0.ne', ← mul_sub]
  rw [norm_mul, norm_mul,
    show -(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ) = ((-D' * k ^ 2 * y : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJ0]
  exact mul_le_mul_of_nonneg_left (norm_exp_neg_I_sub_one_sub_le _) (by positivity)

/-! ### 3. Bessel Derivatives at Zero and Smoothness of `log J_0` and `J_2 / J_0` -/

private lemma contDiff_besselJ_zero : ContDiff ℝ ∞ (Real.besselJ 0) := by
  simpa using Real.contDiff_besselJ_int 0

private lemma contDiff_besselJ_two : ContDiff ℝ ∞ (Real.besselJ 2) := by
  simpa using Real.contDiff_besselJ_int 2

private lemma continuous_besselJ_zero : Continuous (Real.besselJ 0) :=
  contDiff_besselJ_zero.continuous

private lemma deriv_besselJ_int_fun (n : ℤ) :
    deriv (Real.besselJ (n : ℝ)) = fun x ↦
      (1 / 2 : ℝ) * Real.besselJ ((n - 1 : ℤ) : ℝ) x -
        (1 / 2 : ℝ) * Real.besselJ ((n + 1 : ℤ) : ℝ) x := by
  ext x
  rw [Real.deriv_besselJ_int_eq_sub_div n x]
  have hm : (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) := by push_cast; ring
  have hp : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hm, hp]
  ring

private lemma iteratedDeriv_succ_besselJ_int (k : ℕ) (n : ℤ) (x : ℝ) :
    iteratedDeriv (k + 1) (Real.besselJ (n : ℝ)) x =
      (1 / 2 : ℝ) * iteratedDeriv k (Real.besselJ ((n - 1 : ℤ) : ℝ)) x -
        (1 / 2 : ℝ) * iteratedDeriv k (Real.besselJ ((n + 1 : ℤ) : ℝ)) x := by
  rw [iteratedDeriv_succ', deriv_besselJ_int_fun n]
  have h1 : ContDiffAt ℝ k (fun y ↦ (1 / 2 : ℝ) * Real.besselJ ((n - 1 : ℤ) : ℝ) y) x :=
    ((contDiff_const.mul (Real.contDiff_besselJ_int (n - 1))).of_le (by simp)).contDiffAt
  have h2 : ContDiffAt ℝ k (fun y ↦ (1 / 2 : ℝ) * Real.besselJ ((n + 1 : ℤ) : ℝ) y) x :=
    ((contDiff_const.mul (Real.contDiff_besselJ_int (n + 1))).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private lemma iteratedDeriv_one_besselJ_int_zero (n : ℤ) :
    iteratedDeriv 1 (Real.besselJ (n : ℝ)) 0 =
      (1 / 2 : ℝ) * (if n - 1 = 0 then 1 else 0) -
        (1 / 2 : ℝ) * (if n + 1 = 0 then 1 else 0) := by
  rw [iteratedDeriv_one, deriv_besselJ_int_fun n]
  dsimp only
  simp only [Real.besselJ_zero, Int.cast_eq_zero]

private lemma iteratedDeriv_two_besselJ_int_zero (n : ℤ) :
    iteratedDeriv 2 (Real.besselJ (n : ℝ)) 0 =
      (1 / 2 : ℝ) * iteratedDeriv 1 (Real.besselJ ((n - 1 : ℤ) : ℝ)) 0 -
        (1 / 2 : ℝ) * iteratedDeriv 1 (Real.besselJ ((n + 1 : ℤ) : ℝ)) 0 :=
  iteratedDeriv_succ_besselJ_int 1 n 0

private lemma iteratedDeriv_three_besselJ_int_zero (n : ℤ) :
    iteratedDeriv 3 (Real.besselJ (n : ℝ)) 0 =
      (1 / 2 : ℝ) * iteratedDeriv 2 (Real.besselJ ((n - 1 : ℤ) : ℝ)) 0 -
        (1 / 2 : ℝ) * iteratedDeriv 2 (Real.besselJ ((n + 1 : ℤ) : ℝ)) 0 :=
  iteratedDeriv_succ_besselJ_int 2 n 0

private lemma deriv_besselJ_zero_at_zero : deriv (Real.besselJ 0) 0 = 0 := by
  have h := iteratedDeriv_one_besselJ_int_zero 0
  rw [iteratedDeriv_one, Int.cast_zero] at h
  norm_num at h
  exact h

private lemma iteratedDeriv_two_besselJ_zero_at_zero :
    iteratedDeriv 2 (Real.besselJ 0) 0 = -1 / 2 := by
  have h := iteratedDeriv_two_besselJ_int_zero 0
  rw [Int.cast_zero, iteratedDeriv_one_besselJ_int_zero, iteratedDeriv_one_besselJ_int_zero] at h
  norm_num at h
  linarith

private lemma iteratedDeriv_three_besselJ_zero_at_zero :
    iteratedDeriv 3 (Real.besselJ 0) 0 = 0 := by
  have h := iteratedDeriv_three_besselJ_int_zero 0
  rw [Int.cast_zero, iteratedDeriv_two_besselJ_int_zero, iteratedDeriv_two_besselJ_int_zero,
    iteratedDeriv_one_besselJ_int_zero, iteratedDeriv_one_besselJ_int_zero,
    iteratedDeriv_one_besselJ_int_zero, iteratedDeriv_one_besselJ_int_zero] at h
  norm_num at h
  exact h

private lemma iteratedDeriv_four_besselJ_zero_at_zero :
    iteratedDeriv 4 (Real.besselJ 0) 0 = 3 / 8 := by
  have h := iteratedDeriv_succ_besselJ_int 3 0 0
  rw [Int.cast_zero, iteratedDeriv_three_besselJ_int_zero, iteratedDeriv_three_besselJ_int_zero,
    iteratedDeriv_two_besselJ_int_zero, iteratedDeriv_two_besselJ_int_zero,
    iteratedDeriv_two_besselJ_int_zero, iteratedDeriv_two_besselJ_int_zero,
    iteratedDeriv_one_besselJ_int_zero, iteratedDeriv_one_besselJ_int_zero,
    iteratedDeriv_one_besselJ_int_zero, iteratedDeriv_one_besselJ_int_zero,
    iteratedDeriv_one_besselJ_int_zero, iteratedDeriv_one_besselJ_int_zero,
    iteratedDeriv_one_besselJ_int_zero, iteratedDeriv_one_besselJ_int_zero] at h
  norm_num at h
  exact h

private lemma besselJ_two_at_zero : Real.besselJ 2 0 = 0 := by
  rw [Real.besselJ_zero]; norm_num

private lemma deriv_besselJ_two_at_zero : deriv (Real.besselJ 2) 0 = 0 := by
  have h := iteratedDeriv_one_besselJ_int_zero 2
  rw [iteratedDeriv_one, Int.cast_ofNat] at h
  norm_num at h
  exact h

private lemma iteratedDeriv_two_besselJ_two_at_zero :
    iteratedDeriv 2 (Real.besselJ 2) 0 = 1 / 4 := by
  have h := iteratedDeriv_two_besselJ_int_zero 2
  rw [Int.cast_ofNat, iteratedDeriv_one_besselJ_int_zero, iteratedDeriv_one_besselJ_int_zero] at h
  norm_num at h
  exact h

private lemma contDiffOn_iteratedDeriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen hU (by simp)

private lemma contDiff_iteratedDeriv_besselJ_zero (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k (Real.besselJ 0)) :=
  contDiffOn_univ.mp (contDiffOn_iteratedDeriv_of_isOpen isOpen_univ
    contDiff_besselJ_zero.contDiffOn k)

private lemma contDiff_iteratedDeriv_besselJ_two (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k (Real.besselJ 2)) :=
  contDiffOn_univ.mp (contDiffOn_iteratedDeriv_of_isOpen isOpen_univ
    contDiff_besselJ_two.contDiffOn k)

private lemma hasDerivAt_besselJ_zero (u : ℝ) :
    HasDerivAt (Real.besselJ 0) (deriv (Real.besselJ 0) u) u :=
  (contDiff_besselJ_zero.contDiffAt.differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_deriv_besselJ_zero (u : ℝ) :
    HasDerivAt (deriv (Real.besselJ 0)) (iteratedDeriv 2 (Real.besselJ 0) u) u := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiff_iteratedDeriv_besselJ_zero 1).contDiffAt.differentiableAt (by simp)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ congrFun iteratedDeriv_one.symm _)
    ).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_two_besselJ_zero (u : ℝ) :
    HasDerivAt (iteratedDeriv 2 (Real.besselJ 0)) (iteratedDeriv 3 (Real.besselJ 0) u) u := by
  rw [show iteratedDeriv 3 (Real.besselJ 0) u = deriv (iteratedDeriv 2 (Real.besselJ 0)) u from
    congrFun (iteratedDeriv_succ (n := 2)) u]
  exact ((contDiff_iteratedDeriv_besselJ_zero 2).contDiffAt.differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three_besselJ_zero (u : ℝ) :
    HasDerivAt (iteratedDeriv 3 (Real.besselJ 0)) (iteratedDeriv 4 (Real.besselJ 0) u) u := by
  rw [show iteratedDeriv 4 (Real.besselJ 0) u = deriv (iteratedDeriv 3 (Real.besselJ 0)) u from
    congrFun (iteratedDeriv_succ (n := 3)) u]
  exact ((contDiff_iteratedDeriv_besselJ_zero 3).contDiffAt.differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_besselJ_two (u : ℝ) :
    HasDerivAt (Real.besselJ 2) (deriv (Real.besselJ 2) u) u :=
  (contDiff_besselJ_two.contDiffAt.differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_deriv_besselJ_two (u : ℝ) :
    HasDerivAt (deriv (Real.besselJ 2)) (iteratedDeriv 2 (Real.besselJ 2) u) u := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiff_iteratedDeriv_besselJ_two 1).contDiffAt.differentiableAt (by simp)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ congrFun iteratedDeriv_one.symm _)
    ).hasDerivAt

private lemma iteratedDeriv_comp_const_mul_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (a : ℝ) (n : ℕ) {t : ℝ} (ht : a * t ∈ U) :
    iteratedDeriv n (fun s ↦ f (a * s)) t = a ^ n * iteratedDeriv n f (a * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun s ↦ f (a * s)) =ᶠ[𝓝 t]
        fun s ↦ a ^ n * iteratedDeriv n f (a * s) := by
      have hmem : ∀ᶠ s in 𝓝 t, a * s ∈ U :=
        (continuous_const_mul a).continuousAt.eventually (hU.mem_nhds ht)
      filter_upwards [hmem] with s hs using ih hs
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (a * t) :=
      ((contDiffOn_iteratedDeriv_of_isOpen hU hf n).contDiffAt (hU.mem_nhds ht)).differentiableAt
        (by simp)
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field,
      ← Function.comp_def (iteratedDeriv n f) (fun s ↦ a * s),
      deriv_comp t hdiff (differentiableAt_id.const_mul a),
      deriv_const_mul_field, deriv_id'', mul_one, ← iteratedDeriv_succ]
    ring

private noncomputable def logBesselJ0 (u : ℝ) : ℝ := Real.log (Real.besselJ 0 u)

private noncomputable def besselRatio20 (u : ℝ) : ℝ := Real.besselJ 2 u / Real.besselJ 0 u

private lemma isOpen_pos_besselJ0 : IsOpen {u : ℝ | 0 < Real.besselJ 0 u} :=
  isOpen_lt continuous_const continuous_besselJ_zero

private lemma zero_mem_pos_besselJ0 : (0 : ℝ) ∈ {u : ℝ | 0 < Real.besselJ 0 u} := by
  simp

private lemma contDiffOn_logBesselJ0 :
    ContDiffOn ℝ ∞ logBesselJ0 {u : ℝ | 0 < Real.besselJ 0 u} :=
  contDiff_besselJ_zero.contDiffOn.log fun _ hu ↦ ne_of_gt hu

private lemma contDiffOn_besselRatio20 :
    ContDiffOn ℝ ∞ besselRatio20 {u : ℝ | 0 < Real.besselJ 0 u} :=
  contDiff_besselJ_two.contDiffOn.div contDiff_besselJ_zero.contDiffOn fun _ hu ↦ ne_of_gt hu

private lemma logBesselJ0_even (u : ℝ) : logBesselJ0 (-u) = logBesselJ0 u := by
  simp [logBesselJ0, Real.even_besselJ_zero u]

private lemma besselRatio20_even (u : ℝ) : besselRatio20 (-u) = besselRatio20 u := by
  unfold besselRatio20
  have h2 := Real.besselJ_int_neg 2 u
  have h0 := Real.besselJ_int_neg 0 u
  norm_num at h2 h0
  rw [h2, h0]

private lemma odd_iteratedDeriv_zero_of_even {f : ℝ → ℝ} (hf : ∀ u, f (-u) = f u)
    {m : ℕ} (hm : Odd m) : iteratedDeriv m f 0 = 0 := by
  have h := iteratedDeriv_comp_neg m f 0
  have hfun : (fun u ↦ f (-u)) = f := funext hf
  rw [hfun, neg_zero, hm.neg_one_pow, neg_one_smul] at h
  linarith

private lemma iteratedDeriv_one_logBesselJ0_zero : iteratedDeriv 1 logBesselJ0 0 = 0 :=
  odd_iteratedDeriv_zero_of_even logBesselJ0_even ⟨0, rfl⟩

private lemma iteratedDeriv_three_logBesselJ0_zero : iteratedDeriv 3 logBesselJ0 0 = 0 :=
  odd_iteratedDeriv_zero_of_even logBesselJ0_even ⟨1, rfl⟩

private lemma deriv_logBesselJ0_eventuallyEq :
    deriv logBesselJ0 =ᶠ[𝓝 0] fun u ↦ deriv (Real.besselJ 0) u / Real.besselJ 0 u := by
  filter_upwards [isOpen_pos_besselJ0.mem_nhds zero_mem_pos_besselJ0] with u hu
  exact ((hasDerivAt_besselJ_zero u).log (ne_of_gt hu)).deriv

private lemma iteratedDeriv_two_logBesselJ0_eventuallyEq :
    iteratedDeriv 2 logBesselJ0 =ᶠ[𝓝 0] fun u ↦
      iteratedDeriv 2 (Real.besselJ 0) u / Real.besselJ 0 u -
        (deriv (Real.besselJ 0) u / Real.besselJ 0 u) ^ 2 := by
  have hev1 := deriv_logBesselJ0_eventuallyEq.deriv
  rw [show deriv (deriv logBesselJ0) = iteratedDeriv 2 logBesselJ0 by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at hev1
  refine hev1.trans ?_
  filter_upwards [isOpen_pos_besselJ0.mem_nhds zero_mem_pos_besselJ0] with u hu
  have hne : Real.besselJ 0 u ≠ 0 := ne_of_gt hu
  have hq := (hasDerivAt_deriv_besselJ_zero u).div (hasDerivAt_besselJ_zero u) hne
  have hq' : HasDerivAt (fun x ↦ deriv (Real.besselJ 0) x / Real.besselJ 0 x) _ u :=
    hq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hq'.deriv]
  field_simp [hne]

private lemma iteratedDeriv_two_logBesselJ0_zero : iteratedDeriv 2 logBesselJ0 0 = -1 / 2 := by
  rw [iteratedDeriv_two_logBesselJ0_eventuallyEq.eq_of_nhds,
    iteratedDeriv_two_besselJ_zero_at_zero, deriv_besselJ_zero_at_zero, Real.besselJ_zero_zero]
  norm_num

private lemma iteratedDeriv_three_logBesselJ0_eventuallyEq :
    iteratedDeriv 3 logBesselJ0 =ᶠ[𝓝 0] fun u ↦
      iteratedDeriv 3 (Real.besselJ 0) u / Real.besselJ 0 u -
        3 * (iteratedDeriv 2 (Real.besselJ 0) u / Real.besselJ 0 u) *
          (deriv (Real.besselJ 0) u / Real.besselJ 0 u) +
        2 * (deriv (Real.besselJ 0) u / Real.besselJ 0 u) ^ 3 := by
  have hev2 := iteratedDeriv_two_logBesselJ0_eventuallyEq.deriv
  rw [show deriv (iteratedDeriv 2 logBesselJ0) = iteratedDeriv 3 logBesselJ0 from
    (iteratedDeriv_succ (n := 2)).symm] at hev2
  refine hev2.trans ?_
  filter_upwards [isOpen_pos_besselJ0.mem_nhds zero_mem_pos_besselJ0] with u hu
  have hne : Real.besselJ 0 u ≠ 0 := ne_of_gt hu
  have hq1 := (hasDerivAt_deriv_besselJ_zero u).div (hasDerivAt_besselJ_zero u) hne
  have hq2 := (hasDerivAt_iteratedDeriv_two_besselJ_zero u).div (hasDerivAt_besselJ_zero u) hne
  have hcomb : HasDerivAt
      (fun x ↦ iteratedDeriv 2 (Real.besselJ 0) x / Real.besselJ 0 x -
        (deriv (Real.besselJ 0) x / Real.besselJ 0 x) ^ 2) _ u :=
    (hq2.sub (hq1.pow 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hcomb.deriv]
  dsimp only [Pi.div_apply, Nat.reduceSub, pow_one]
  field_simp [hne]
  ring

private lemma iteratedDeriv_four_logBesselJ0_zero : iteratedDeriv 4 logBesselJ0 0 = -3 / 8 := by
  have hev3 := iteratedDeriv_three_logBesselJ0_eventuallyEq.deriv_eq
  rw [show deriv (iteratedDeriv 3 logBesselJ0) 0 = iteratedDeriv 4 logBesselJ0 0 from
    congrFun (iteratedDeriv_succ (n := 3)).symm 0] at hev3
  rw [hev3]
  have hj0 : Real.besselJ 0 0 ≠ 0 := by rw [Real.besselJ_zero_zero]; norm_num
  have hq1 := (hasDerivAt_deriv_besselJ_zero 0).div (hasDerivAt_besselJ_zero 0) hj0
  have hq2 := (hasDerivAt_iteratedDeriv_two_besselJ_zero 0).div (hasDerivAt_besselJ_zero 0) hj0
  have hq3 := (hasDerivAt_iteratedDeriv_three_besselJ_zero 0).div (hasDerivAt_besselJ_zero 0) hj0
  have hcomb : HasDerivAt
      (fun x ↦ iteratedDeriv 3 (Real.besselJ 0) x / Real.besselJ 0 x -
        3 * (iteratedDeriv 2 (Real.besselJ 0) x / Real.besselJ 0 x) *
          (deriv (Real.besselJ 0) x / Real.besselJ 0 x) +
        2 * (deriv (Real.besselJ 0) x / Real.besselJ 0 x) ^ 3) _ 0 :=
    ((hq3.sub ((hq2.const_mul 3).mul hq1)).add
      ((hq1.pow 3).const_mul 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply])
  rw [hcomb.deriv]
  dsimp only [Pi.div_apply]
  rw [Real.besselJ_zero_zero, deriv_besselJ_zero_at_zero,
    iteratedDeriv_two_besselJ_zero_at_zero, iteratedDeriv_three_besselJ_zero_at_zero,
    iteratedDeriv_four_besselJ_zero_at_zero]
  norm_num

private lemma besselRatio20_zero : besselRatio20 0 = 0 := by
  rw [besselRatio20, besselJ_two_at_zero, zero_div]

private lemma iteratedDeriv_one_besselRatio20_zero : iteratedDeriv 1 besselRatio20 0 = 0 :=
  odd_iteratedDeriv_zero_of_even besselRatio20_even ⟨0, rfl⟩

private lemma iteratedDeriv_three_besselRatio20_zero : iteratedDeriv 3 besselRatio20 0 = 0 :=
  odd_iteratedDeriv_zero_of_even besselRatio20_even ⟨1, rfl⟩

private lemma deriv_besselRatio20_eventuallyEq :
    deriv besselRatio20 =ᶠ[𝓝 0] fun u ↦
      (deriv (Real.besselJ 2) u * Real.besselJ 0 u -
        Real.besselJ 2 u * deriv (Real.besselJ 0) u) / Real.besselJ 0 u ^ 2 := by
  filter_upwards [isOpen_pos_besselJ0.mem_nhds zero_mem_pos_besselJ0] with u hu
  exact ((hasDerivAt_besselJ_two u).div (hasDerivAt_besselJ_zero u) (ne_of_gt hu)).deriv

private lemma iteratedDeriv_two_besselRatio20_zero : iteratedDeriv 2 besselRatio20 0 = 1 / 4 := by
  rw [show iteratedDeriv 2 besselRatio20 0 = deriv (iteratedDeriv 1 besselRatio20) 0 from
    congrFun (iteratedDeriv_succ (n := 1)) 0,
    iteratedDeriv_one, deriv_besselRatio20_eventuallyEq.deriv_eq]
  have hden_ne : Real.besselJ 0 0 ^ 2 ≠ 0 := by rw [Real.besselJ_zero_zero]; norm_num
  have hnum := ((hasDerivAt_deriv_besselJ_two 0).mul (hasDerivAt_besselJ_zero 0)).sub
    ((hasDerivAt_besselJ_two 0).mul (hasDerivAt_deriv_besselJ_zero 0))
  have hden := (hasDerivAt_besselJ_zero 0).pow 2
  have hcomb : HasDerivAt
      (fun u ↦ (deriv (Real.besselJ 2) u * Real.besselJ 0 u -
        Real.besselJ 2 u * deriv (Real.besselJ 0) u) / Real.besselJ 0 u ^ 2) _ 0 :=
    (hnum.div hden hden_ne).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hcomb.deriv]
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [Real.besselJ_zero_zero, besselJ_two_at_zero, deriv_besselJ_zero_at_zero,
    deriv_besselJ_two_at_zero, iteratedDeriv_two_besselJ_zero_at_zero,
    iteratedDeriv_two_besselJ_two_at_zero]
  norm_num

/-! ### 4. Iterated-Derivative Cumulants $\kappa_1, \kappa_2, \kappa_3, \kappa_4$ of `cgf2D` -/

private lemma cgf2DRe_eventuallyEq {G₀ : ℝ} (hG₀ : 0 < G₀) (D' σ₁ β₁ y : ℝ) :
    cgf2DRe G₀ D' σ₁ β₁ y =ᶠ[𝓝 0] fun k ↦
      Real.log G₀ + (-(D' * y) * k ^ 2 +
        logBesselJ0 ((2 * β₁ * Real.sin (σ₁ * y / 2)) * k)) := by
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  have hmem : ∀ᶠ k in 𝓝 (0 : ℝ), k * v ∈ {u : ℝ | 0 < Real.besselJ 0 u} :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (isOpen_pos_besselJ0.mem_nhds (by simp))
  filter_upwards [hmem] with k hk
  dsimp only [cgf2DRe, logBesselJ0]
  rw [Real.log_mul hG₀.ne' (ne_of_gt hk), mul_comm k v]
  ring

private lemma contDiffAt_cgf2DRe {G₀ : ℝ} (hG₀ : 0 < G₀) (D' σ₁ β₁ y : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (cgf2DRe G₀ D' σ₁ β₁ y) 0 := by
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  have hlin : ContDiffAt ℝ ∞ (fun k : ℝ ↦ v * k) 0 :=
    (contDiff_const.mul (contDiff_id (𝕜 := ℝ) (E := ℝ))).contDiffAt
  have hlog : ContDiffAt ℝ n (fun k : ℝ ↦ logBesselJ0 (v * k)) 0 := by
    have hf : ContDiffAt ℝ ∞ logBesselJ0 (v * 0) := by
      rw [mul_zero]
      exact contDiffOn_logBesselJ0.contDiffAt (isOpen_pos_besselJ0.mem_nhds zero_mem_pos_besselJ0)
    exact (hf.comp 0 hlin).of_le (by simp)
  have hpoly : ContDiffAt ℝ n (fun k : ℝ ↦ Real.log G₀ + -(D' * y) * k ^ 2) 0 := by
    fun_prop
  refine (hpoly.add hlog).congr_of_eventuallyEq ?_
  filter_upwards [cgf2DRe_eventuallyEq hG₀ D' σ₁ β₁ y] with k hk
  rw [hk]
  exact (add_assoc _ _ _).symm

private lemma iteratedDeriv_cgf2DRe_zero {G₀ : ℝ} (hG₀ : 0 < G₀) (D' σ₁ β₁ y : ℝ)
    {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (cgf2DRe G₀ D' σ₁ β₁ y) 0 =
      -(D' * y) * iteratedDeriv n (fun k : ℝ ↦ k ^ 2) 0 +
        (2 * β₁ * Real.sin (σ₁ * y / 2)) ^ n * iteratedDeriv n logBesselJ0 0 := by
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  rw [(cgf2DRe_eventuallyEq hG₀ D' σ₁ β₁ y).iteratedDeriv_eq n,
    iteratedDeriv_const_add hn (Real.log G₀)]
  have h1 : ContDiffAt ℝ n (fun k : ℝ ↦ -(D' * y) * k ^ 2) 0 := by fun_prop
  have hlin : ContDiffAt ℝ n (fun k : ℝ ↦ v * k) 0 := by fun_prop
  have h2 : ContDiffAt ℝ n (fun k : ℝ ↦ logBesselJ0 (v * k)) 0 :=
    ((contDiffOn_logBesselJ0.contDiffAt
      (isOpen_pos_besselJ0.mem_nhds (by simp))).of_le (by simp)).comp 0 hlin
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul_of_contDiffOn isOpen_pos_besselJ0 contDiffOn_logBesselJ0 v n
      (by simp), mul_zero]

private lemma contDiffAt_cgf2DIm (Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y) 0 := by
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  have hmul : ContDiffAt ℝ n (fun k : ℝ ↦ k * v) 0 := by fun_prop
  have hrat : ContDiffAt ℝ n (fun k : ℝ ↦ besselRatio20 (k * v)) 0 := by
    have hf : ContDiffAt ℝ ∞ besselRatio20 (0 * v) := by
      rw [zero_mul]
      exact contDiffOn_besselRatio20.contDiffAt (isOpen_pos_besselJ0.mem_nhds zero_mem_pos_besselJ0)
    exact (hf.of_le (by simp)).comp 0 hmul
  have hlin : ContDiffAt ℝ n (fun k : ℝ ↦ k * Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) 0 := by
    fun_prop
  have hinner : ContDiffAt ℝ n (fun k : ℝ ↦
      Real.sin (δ + (σ₁ - σ₂ / 2) * y) -
        besselRatio20 (k * v) * Real.sin (δ - σ₂ / 2 * y)) 0 :=
    contDiffAt_const.sub (hrat.mul contDiffAt_const)
  exact hlin.mul hinner

private lemma iteratedDeriv_mul_id_zero {g : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hg : ContDiffAt ℝ n g 0) :
    iteratedDeriv n (fun k : ℝ ↦ k * g k) 0 = (n : ℝ) * iteratedDeriv (n - 1) g 0 := by
  have hid : ContDiffAt ℝ n (fun k : ℝ ↦ k) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hid hg]
  have hsum : ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * iteratedDeriv i (fun a : ℝ ↦ a) 0 * iteratedDeriv (n - i) g 0 =
      (n.choose 1 : ℝ) * 1 * iteratedDeriv (n - 1) g 0 := by
    rw [Finset.sum_eq_single 1]
    · simp [iteratedDeriv_fun_id_zero]
    · intro i _ hi1
      simp [iteratedDeriv_fun_id_zero, hi1]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hsum, Nat.choose_one_right, mul_one]

private lemma iteratedDeriv_cgf2DIm_zero (Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let v := 2 * β₁ * Real.sin (σ₁ * y / 2)
    iteratedDeriv n (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y) 0 =
      Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2) *
        (Real.sin (δ + (σ₁ - σ₂ / 2) * y) * iteratedDeriv n (fun k : ℝ ↦ k) 0 -
          Real.sin (δ - σ₂ / 2 * y) *
            ((n : ℝ) * v ^ (n - 1) * iteratedDeriv (n - 1) besselRatio20 0)) := by
  dsimp only
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  set A := Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)
  set S₀ := Real.sin (δ + (σ₁ - σ₂ / 2) * y)
  set S₂ := Real.sin (δ - σ₂ / 2 * y)
  have heq : cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y = fun k ↦
      A * (S₀ * k - S₂ * (k * besselRatio20 (v * k))) := by
    ext k
    dsimp only [cgf2DIm, besselRatio20, A, S₀, S₂, v]
    rw [mul_comm k v]
    ring
  have hlin : ContDiffAt ℝ n (fun k : ℝ ↦ v * k) 0 := by fun_prop
  have hrat : ContDiffAt ℝ n (fun k : ℝ ↦ besselRatio20 (v * k)) 0 :=
    ((contDiffOn_besselRatio20.contDiffAt
      (isOpen_pos_besselJ0.mem_nhds (by simp))).of_le (by simp)).comp 0 hlin
  have h1 : ContDiffAt ℝ n (fun k : ℝ ↦ S₀ * k) 0 := contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ n (fun k : ℝ ↦ S₂ * (k * besselRatio20 (v * k))) 0 :=
    contDiffAt_const.mul (contDiffAt_id.mul hrat)
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub h1 h2,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_mul_id_zero hn hrat,
    iteratedDeriv_comp_const_mul_of_contDiffOn isOpen_pos_besselJ0 contDiffOn_besselRatio20 v
      (n - 1) (by simp), mul_zero]
  ring

private lemma iteratedDeriv_cgf2D_split {G₀ : ℝ} (hG₀ : 0 < G₀)
    (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) (n : ℕ) :
    iteratedDeriv n (cgf2D G₀ D' Γ σ₁ σ₂ β₁ β₂ δ y) (0 : ℝ) =
      ((iteratedDeriv n (cgf2DRe G₀ D' σ₁ β₁ y) (0 : ℝ) : ℝ) : ℂ) -
        Complex.I * ((iteratedDeriv n (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y) (0 : ℝ) : ℝ) : ℂ) := by
  have hclm : ContDiffAt ℝ (n : WithTop ℕ∞) Complex.ofRealCLM
      (cgf2DRe G₀ D' σ₁ β₁ y 0) := Complex.ofRealCLM.contDiff.contDiffAt
  have hclm2 : ContDiffAt ℝ (n : WithTop ℕ∞) Complex.ofRealCLM
      (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y 0) := Complex.ofRealCLM.contDiff.contDiffAt
  have hre_c : ContDiffAt ℝ n (fun k : ℝ ↦ (cgf2DRe G₀ D' σ₁ β₁ y k : ℂ)) 0 :=
    hclm.comp 0 (contDiffAt_cgf2DRe hG₀ D' σ₁ β₁ y n)
  have him_c : ContDiffAt ℝ n (fun k : ℝ ↦ (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ)) 0 :=
    hclm2.comp 0 (contDiffAt_cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y n)
  have him_mul : ContDiffAt ℝ n (fun k : ℝ ↦ Complex.I * (cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y k : ℂ)) 0 :=
    contDiffAt_const.mul him_c
  unfold cgf2D
  rw [iteratedDeriv_fun_sub hre_c him_mul, iteratedDeriv_const_mul_field]
  have h1 := Complex.ofRealCLM.iteratedDeriv_comp_left
    (contDiffAt_cgf2DRe hG₀ D' σ₁ β₁ y n) le_rfl
  have h2 := Complex.ofRealCLM.iteratedDeriv_comp_left
    (contDiffAt_cgf2DIm Γ σ₁ σ₂ β₁ β₂ δ y n) le_rfl
  simpa [Function.comp_def] using congrArg₂ (fun a b : ℂ ↦ a - Complex.I * b) h1 h2

/-- **First cumulant $\kappa_1 = (-i) C'(0)$ of the 2D dynamic Galton board** (repaired Eq. (32),
line 1, `main.tex:339`):
$\langle x \rangle_c = -\Gamma \sigma_1 \beta_1 \beta_2 \sin(\sigma_2 y / 2)
\sin(\delta + (\sigma_1 - \sigma_2 / 2) y)$. -/
theorem iteratedDeriv_cgf2D_one {G₀ : ℝ} (hG₀ : 0 < G₀) (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) :
    (-Complex.I) ^ 1 * iteratedDeriv 1 (cgf2D G₀ D' Γ σ₁ σ₂ β₁ β₂ δ y) 0 =
      ((-Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2) *
        Real.sin (δ + (σ₁ - σ₂ / 2) * y) : ℝ) : ℂ) := by
  rw [iteratedDeriv_cgf2D_split hG₀, iteratedDeriv_cgf2DRe_zero hG₀ D' σ₁ β₁ y (by decide),
    iteratedDeriv_cgf2DIm_zero Γ σ₁ σ₂ β₁ β₂ δ y (by decide)]
  simp only [iteratedDeriv_fun_pow_zero, iteratedDeriv_one_logBesselJ0_zero,
    iteratedDeriv_fun_id_zero, Nat.reduceSub, iteratedDeriv_zero, besselRatio20_zero]
  norm_num
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Second cumulant $\kappa_2 = (-i)^2 C''(0)$ of the 2D dynamic Galton board** (Eq. (32),
line 2, `main.tex:340`): $\langle x^2 \rangle_c = 2 D' y + 2 \beta_1^2 \sin^2(\sigma_1 y / 2)$. -/
theorem iteratedDeriv_cgf2D_two {G₀ : ℝ} (hG₀ : 0 < G₀) (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) :
    (-Complex.I) ^ 2 * iteratedDeriv 2 (cgf2D G₀ D' Γ σ₁ σ₂ β₁ β₂ δ y) 0 =
      ((2 * D' * y + 2 * β₁ ^ 2 * Real.sin (σ₁ * y / 2) ^ 2 : ℝ) : ℂ) := by
  rw [iteratedDeriv_cgf2D_split hG₀, iteratedDeriv_cgf2DRe_zero hG₀ D' σ₁ β₁ y (by decide),
    iteratedDeriv_cgf2DIm_zero Γ σ₁ σ₂ β₁ β₂ δ y (by decide)]
  simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte, Nat.factorial,
    iteratedDeriv_two_logBesselJ0_zero, iteratedDeriv_fun_id_zero, Nat.reduceSub,
    iteratedDeriv_one_besselRatio20_zero]
  norm_num
  ring

/-- **Third cumulant $\kappa_3 = (-i)^3 C'''(0)$ of the 2D dynamic Galton board** (repaired
Eq. (32), line 3, `main.tex:341`):
$\langle x^3 \rangle_c = -3 \Gamma \sigma_1 \beta_1^3 \beta_2 \sin^2(\sigma_1 y / 2)
\sin(\sigma_2 y / 2) \sin(\delta - \sigma_2 y / 2)$. -/
theorem iteratedDeriv_cgf2D_three {G₀ : ℝ} (hG₀ : 0 < G₀) (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) :
    (-Complex.I) ^ 3 * iteratedDeriv 3 (cgf2D G₀ D' Γ σ₁ σ₂ β₁ β₂ δ y) 0 =
      ((-3 * Γ * σ₁ * β₁ ^ 3 * β₂ * Real.sin (σ₁ * y / 2) ^ 2 *
        Real.sin (σ₂ * y / 2) * Real.sin (δ - σ₂ / 2 * y) : ℝ) : ℂ) := by
  rw [iteratedDeriv_cgf2D_split hG₀, iteratedDeriv_cgf2DRe_zero hG₀ D' σ₁ β₁ y (by decide),
    iteratedDeriv_cgf2DIm_zero Γ σ₁ σ₂ β₁ β₂ δ y (by decide)]
  simp only [iteratedDeriv_fun_pow_zero, iteratedDeriv_three_logBesselJ0_zero,
    iteratedDeriv_fun_id_zero, Nat.reduceSub, iteratedDeriv_two_besselRatio20_zero]
  have hI3 : (-Complex.I) ^ 3 = Complex.I := by
    calc (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
      _ = Complex.I := by rw [neg_sq, Complex.I_sq]; ring
  rw [hI3]
  norm_num
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Trigonometric cosine-difference form of the third cumulant matching the structure of Eq. (32)
(line 3):
$-3 \Gamma \sigma_1 \beta_1^3 \beta_2 \sin^2(\sigma_1 y / 2) \sin(\sigma_2 y / 2)
\sin(\delta - \sigma_2 y / 2) = \frac{3}{2} \Gamma \sigma_1 \beta_1^3 \beta_2
\sin^2(\sigma_1 y / 2) (\cos \delta - \cos(\delta - \sigma_2 y))$. -/
theorem cumulant3_2D_eq_cos_sub_cos (Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) :
    -3 * Γ * σ₁ * β₁ ^ 3 * β₂ * Real.sin (σ₁ * y / 2) ^ 2 *
        Real.sin (σ₂ * y / 2) * Real.sin (δ - σ₂ / 2 * y) =
      (3 / 2) * Γ * σ₁ * β₁ ^ 3 * β₂ * Real.sin (σ₁ * y / 2) ^ 2 *
        (Real.cos δ - Real.cos (δ - σ₂ * y)) := by
  set a := δ - σ₂ / 2 * y
  set b := σ₂ * y / 2
  have htrig : Real.cos δ - Real.cos (δ - σ₂ * y) = -2 * Real.sin b * Real.sin a := by
    calc Real.cos δ - Real.cos (δ - σ₂ * y)
        = Real.cos (a + b) - Real.cos (a - b) := by
            congr 1
            · congr 1; dsimp only [a, b]; ring
            · congr 1; dsimp only [a, b]; ring
      _ = -2 * Real.sin b * Real.sin a := by
          rw [Real.cos_add a b, Real.cos_sub a b]; ring
  rw [htrig]; ring

/-- **Fourth cumulant $\kappa_4 = (-i)^4 C^{(4)}(0)$ of the 2D dynamic Galton board** (repaired
Eq. (32), line 4, `main.tex:342`): $\langle x^4 \rangle_c = -6 (\beta_1 \sin(\sigma_1 y / 2))^4$. -/
theorem iteratedDeriv_cgf2D_four {G₀ : ℝ} (hG₀ : 0 < G₀) (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ) :
    (-Complex.I) ^ 4 * iteratedDeriv 4 (cgf2D G₀ D' Γ σ₁ σ₂ β₁ β₂ δ y) 0 =
      ((-6 * (β₁ * Real.sin (σ₁ * y / 2)) ^ 4 : ℝ) : ℂ) := by
  rw [iteratedDeriv_cgf2D_split hG₀, iteratedDeriv_cgf2DRe_zero hG₀ D' σ₁ β₁ y (by decide),
    iteratedDeriv_cgf2DIm_zero Γ σ₁ σ₂ β₁ β₂ δ y (by decide)]
  simp only [iteratedDeriv_fun_pow_zero, iteratedDeriv_four_logBesselJ0_zero,
    iteratedDeriv_fun_id_zero, Nat.reduceSub, iteratedDeriv_three_besselRatio20_zero]
  have hI4 : (-Complex.I) ^ 4 = 1 := by
    calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [neg_sq, Complex.I_sq]; norm_num
  rw [hI4]
  norm_num
  ring

/-! ### 5. Product Probability Measure, `ProbabilityTheory.cumulant` Verification, & Disproofs -/

/-- Joint probability measure
$\mathcal{N}(0, \max(2 D' y, 0)) \otimes \mathrm{phaseMeasure2D}(\Gamma, \delta)$
on $\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$ for the 2D dynamic Galton board. -/
noncomputable def dynamicBoard2DMeasure (D' y Γ δ : ℝ) : Measure (ℝ × (ℝ × ℝ)) :=
  (gaussianReal 0 (Real.toNNReal (2 * D' * y))).prod (phaseMeasure2D Γ δ)

/-- For $|\Gamma| \le 1 / 2$, `dynamicBoard2DMeasure D' y Γ δ` is a probability measure. -/
theorem isProbabilityMeasure_dynamicBoard2DMeasure (D' y : ℝ) {Γ : ℝ} (hΓ : |Γ| ≤ 1 / 2)
    (δ : ℝ) : IsProbabilityMeasure (dynamicBoard2DMeasure D' y Γ δ) := by
  unfold dynamicBoard2DMeasure
  exact @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
    inferInstance (isProbabilityMeasure_phaseMeasure2D hΓ δ)

/-- First-order 2D horizontal displacement random variable
$X_{2\mathrm{D}}(z, (\varphi, \psi)) = z + \Delta x^{(1)}(\varphi, \psi; y)$ on
`dynamicBoard2DMeasure D' y Γ δ`. -/
noncomputable def dynamicBoard2DFirstOrderRV (σ₁ σ₂ β₁ β₂ y : ℝ)
    (q : ℝ × (ℝ × ℝ)) : ℝ :=
  q.1 + phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ q.2.1 q.2.2 y

private lemma abs_phaseShiftFirstOrder_le (σ₁ σ₂ β₁ β₂ φ ψ y : ℝ) :
    |phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ φ ψ y| ≤ 2 * |β₁| + 2 * |σ₁ * β₁ * β₂| := by
  rw [phaseShiftFirstOrder_def]
  have h1 : |β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y))| ≤ 2 * |β₁| := by
    rw [abs_mul]
    have hc : |Real.cos φ - Real.cos (φ + σ₁ * y)| ≤ 2 := by
      calc |Real.cos φ - Real.cos (φ + σ₁ * y)|
          ≤ |Real.cos φ| + |Real.cos (φ + σ₁ * y)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    nlinarith [abs_nonneg β₁]
  have h2 : |σ₁ * β₁ * β₂ * Real.sin (φ + σ₁ * y) *
      (Real.sin ψ - Real.sin (ψ + σ₂ * y))| ≤ 2 * |σ₁ * β₁ * β₂| := by
    rw [abs_mul, abs_mul]
    have hs1 : |Real.sin (φ + σ₁ * y)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin ψ - Real.sin (ψ + σ₂ * y)| ≤ 2 := by
      calc |Real.sin ψ - Real.sin (ψ + σ₂ * y)|
          ≤ |Real.sin ψ| + |Real.sin (ψ + σ₂ * y)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    calc |σ₁ * β₁ * β₂| * |Real.sin (φ + σ₁ * y)| * |Real.sin ψ - Real.sin (ψ + σ₂ * y)|
        ≤ |σ₁ * β₁ * β₂| * 1 * 2 := by gcongr
      _ = 2 * |σ₁ * β₁ * β₂| := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma cumulant_one_gaussian_prod_add_snd {ν : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ν] (D' y : ℝ) {g : (ℝ × ℝ) → ℝ}
    (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ p, |g p| ≤ C) :
    ProbabilityTheory.cumulant
        (fun q : ℝ × (ℝ × ℝ) ↦ q.1 + g q.2) 1
        ((gaussianReal 0 (Real.toNNReal (2 * D' * y))).prod ν) =
      ∫ p, g p ∂ν := by
  let μG := gaussianReal 0 (Real.toNNReal (2 * D' * y))
  have hindep : IndepFun (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (fun q ↦ g q.2) (μG.prod ν) :=
    indepFun_prod measurable_id hg_meas
  have hid_fst : IdentDistrib (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) id (μG.prod ν) μG :=
    { aemeasurable_fst := measurable_fst.aemeasurable
      aemeasurable_snd := aemeasurable_id
      map_eq := by rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id] }
  have hid_snd : IdentDistrib (fun q : ℝ × (ℝ × ℝ) ↦ g q.2) g (μG.prod ν) ν :=
    ({ aemeasurable_fst := measurable_snd.aemeasurable
       aemeasurable_snd := aemeasurable_id
       map_eq := by rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]
     } : IdentDistrib Prod.snd id (μG.prod ν) ν).comp hg_meas
  have hint1 : 0 ∈ interior (integrableExpSet (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (μG.prod ν)) := by
    have hmgf : mgf (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (μG.prod ν) = mgf id μG := by
      ext s
      rw [← mgf_id_map measurable_fst.aemeasurable, hid_fst.map_eq, Measure.map_id]
    rw [integrableExpSet_eq_of_mgf hmgf, integrableExpSet_id_gaussianReal, interior_univ]
    trivial
  have hint2 : 0 ∈ interior (integrableExpSet (fun q : ℝ × (ℝ × ℝ) ↦ g q.2) (μG.prod ν)) :=
    zero_mem_interior_integrableExpSet_of_bounded (hg_meas.comp measurable_snd).aemeasurable
      fun q ↦ hg_bdd q.2
  have hint_g : 0 ∈ interior (integrableExpSet g ν) :=
    zero_mem_interior_integrableExpSet_of_bounded hg_meas.aemeasurable hg_bdd
  rw [hindep.cumulant_fun_add hint1 hint2 1,
    cumulant_congr_identDistrib hid_fst 1, cumulant_id_gaussianReal_one, zero_add,
    cumulant_congr_identDistrib hid_snd 1, cumulant_one_eq_integral hint_g]

/-- Direct measure-theoretic first cumulant (`ProbabilityTheory.cumulant ... 1`) of
`dynamicBoard2DFirstOrderRV` under `dynamicBoard2DMeasure D' y Γ δ` for $|\Gamma| \le 1 / 2$,
independently confirming `iteratedDeriv_cgf2D_one` without passing through `cgf2D`. -/
theorem cumulant_dynamicBoard2DFirstOrderRV_one (D' y : ℝ) {Γ : ℝ} (hΓ : |Γ| ≤ 1 / 2)
    (σ₁ σ₂ β₁ β₂ δ : ℝ) :
    ProbabilityTheory.cumulant (dynamicBoard2DFirstOrderRV σ₁ σ₂ β₁ β₂ y) 1
        (dynamicBoard2DMeasure D' y Γ δ) =
      -Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2) *
        Real.sin (δ + (σ₁ - σ₂ / 2) * y) := by
  have hm_g : Measurable (fun p : ℝ × ℝ ↦ phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ p.1 p.2 y) := by
    simp_rw [phaseShiftFirstOrder_def]; fun_prop
  unfold dynamicBoard2DFirstOrderRV dynamicBoard2DMeasure
  rw [@cumulant_one_gaussian_prod_add_snd (phaseMeasure2D Γ δ)
    (isProbabilityMeasure_phaseMeasure2D hΓ δ) D' y _ hm_g _
    (fun p ↦ abs_phaseShiftFirstOrder_le σ₁ σ₂ β₁ β₂ p.1 p.2 y)]
  let S : Set ℝ := Ioc (-Real.pi) Real.pi
  let μS : Measure (ℝ × ℝ) := volume.restrict (S ×ˢ S)
  have hm_dens : Measurable (phaseDensity2D Γ δ) := by
    change Measurable fun p : ℝ × ℝ ↦ phaseDensity2D Γ δ p
    simp_rw [phaseDensity2D_def]
    fun_prop
  rw [phaseMeasure2D_def, TauCeti.Probability.integral_withDensity_ofReal hm_dens.aemeasurable
    (Eventually.of_forall fun p ↦ phaseDensity2D_nonneg hΓ δ p)]
  simp_rw [smul_eq_mul]
  have hμS_prod : μS = (volume.restrict S).prod (volume.restrict S) := by
    dsimp only [μS]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hfin_SS : (volume : Measure (ℝ × ℝ)) (S ×ˢ S) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      phaseDensity2D Γ δ p * phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ p.1 p.2 y) μS := by
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦
        phaseDensity2D Γ δ p * phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ p.1 p.2 y) := hm_dens.mul hm_g
    refine (integrableOn_const (hs := hfin_SS)
      (C := ((2 * Real.pi) ^ 2)⁻¹ * 2 * (2 * |β₁| + 2 * |σ₁ * β₁ * β₂|))).mono'
      hm_prod.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phaseDensity2D_nonneg hΓ δ p)]
    have hdens_le : phaseDensity2D Γ δ p ≤ ((2 * Real.pi) ^ 2)⁻¹ * 2 := by
      rw [phaseDensity2D_def]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : |2 * Γ * Real.cos (p.1 - p.2 - δ)| ≤ 1 := by
        rw [abs_mul, abs_mul, Nat.abs_ofNat]
        calc 2 * |Γ| * |Real.cos (p.1 - p.2 - δ)|
            ≤ 2 * |Γ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ ≤ 2 * (1 / 2) := by linarith
          _ = 1 := by norm_num
      linarith [(abs_le.mp h1).2]
    exact mul_le_mul hdens_le (abs_phaseShiftFirstOrder_le σ₁ σ₂ β₁ β₂ p.1 p.2 y)
      (abs_nonneg _) (by positivity)
  change (∫ p : ℝ × ℝ, phaseDensity2D Γ δ p * phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ p.1 p.2 y ∂μS) = _
  rw [hμS_prod, MeasureTheory.integral_prod _ (by rwa [← hμS_prod])]
  dsimp only [S]
  simp_rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hsin_zero_int (c : ℝ) : (∫ θ in (-Real.pi)..Real.pi, Real.sin (θ + c)) = 0 := by
    have hd : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) * Real.cos (t + c)) (Real.sin (θ + c)) θ := fun θ _ ↦ by
      refine ((((hasDerivAt_id θ).add_const c).cos).const_mul (-1 : ℝ)).congr_deriv ?_
      dsimp only [id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (θ + c)).intervalIntegrable _ _)]
    rw [show Real.pi + c = (-Real.pi + c) + 2 * Real.pi by ring, Real.cos_add_two_pi, sub_self]
  have hcos_zero_int (c : ℝ) : (∫ θ in (-Real.pi)..Real.pi, Real.cos (θ + c)) = 0 := by
    have hd : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin (t + c)) (Real.cos (θ + c)) θ := fun θ _ ↦ by
      simpa using ((hasDerivAt_id θ).add_const c).sin
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (θ + c)).intervalIntegrable _ _)]
    rw [show Real.pi + c = (-Real.pi + c) + 2 * Real.pi by ring, Real.sin_add_two_pi, sub_self]
  have h2sin (c : ℝ) : (∫ θ in (-Real.pi)..Real.pi, Real.sin (2 * θ + c)) = 0 := by
    have hd : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.cos (2 * t + c))
          (Real.sin (2 * θ + c)) θ := fun θ _ ↦ by
      refine ((((hasDerivAt_id θ).const_mul 2).add_const c).cos.const_mul
        (-(1 / 2 : ℝ))).congr_deriv ?_
      dsimp only [id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (2 * θ + c)).intervalIntegrable _ _)]
    rw [show 2 * Real.pi + c = (2 * (-Real.pi) + c) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, sub_self]
  have h2cos (c : ℝ) : (∫ θ in (-Real.pi)..Real.pi, Real.cos (2 * θ + c)) = 0 := by
    have hd : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * t + c))
          (Real.cos (2 * θ + c)) θ := fun θ _ ↦ by
      refine ((((hasDerivAt_id θ).const_mul 2).add_const c).sin.const_mul
        (1 / 2 : ℝ)).congr_deriv ?_
      dsimp only [id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (2 * θ + c)).intervalIntegrable _ _)]
    rw [show 2 * Real.pi + c = (2 * (-Real.pi) + c) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, sub_self]
  have hinner : ∀ φ : ℝ,
      (∫ ψ in (-Real.pi)..Real.pi,
        phaseDensity2D Γ δ (φ, ψ) * phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ φ ψ y) =
      (2 * Real.pi)⁻¹ * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)) -
        Real.pi⁻¹ * (Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
          (Real.sin (φ + σ₁ * y) * Real.cos (φ - δ + σ₂ * y / 2)) := by
    intro φ
    have hpsi_id : ∀ ψ : ℝ,
        phaseDensity2D Γ δ (φ, ψ) * phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ φ ψ y =
          phaseDensity2D Γ δ (φ, ψ) * (β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y))) +
          ((2 * Real.pi) ^ 2)⁻¹ * σ₁ * β₁ * β₂ * Real.sin (φ + σ₁ * y) *
            ((Real.sin (ψ + 0) - Real.sin (ψ + σ₂ * y)) -
              2 * Γ * Real.sin (σ₂ * y / 2) *
                (Real.cos (2 * ψ + (σ₂ * y / 2 - φ + δ)) +
                  Real.cos (φ - δ + σ₂ * y / 2))) := by
      intro ψ
      rw [phaseDensity2D_def, phaseShiftFirstOrder_def, add_zero]
      dsimp only
      let a1 := ψ + σ₂ * y / 2
      let b1 := σ₂ * y / 2
      have hdiff : Real.sin ψ - Real.sin (ψ + σ₂ * y) = -2 * Real.sin b1 * Real.cos a1 := by
        calc Real.sin ψ - Real.sin (ψ + σ₂ * y)
            = Real.sin (a1 - b1) - Real.sin (a1 + b1) := by
                congr 1
                · congr 1; dsimp only [a1, b1]; ring
                · congr 1; dsimp only [a1, b1]; ring
          _ = -2 * Real.sin b1 * Real.cos a1 := by
              rw [Real.sin_sub a1 b1, Real.sin_add a1 b1]; ring
      let c1 := φ - ψ - δ
      have hprod_cos : 2 * Real.cos c1 * Real.cos a1 =
          Real.cos (2 * ψ + (σ₂ * y / 2 - φ + δ)) + Real.cos (φ - δ + σ₂ * y / 2) := by
        calc 2 * Real.cos c1 * Real.cos a1
            = Real.cos (a1 - c1) + Real.cos (a1 + c1) := by
                rw [Real.cos_sub a1 c1, Real.cos_add a1 c1]; ring
          _ = _ := by
              congr 1
              · congr 1; dsimp only [a1, c1]; ring
              · congr 1; dsimp only [a1, c1]; ring
      dsimp only [a1, b1, c1] at hdiff hprod_cos
      rw [hdiff]
      linear_combination -2 * ((2 * Real.pi) ^ 2)⁻¹ * σ₁ * β₁ * β₂ * Real.sin (φ + σ₁ * y) *
        Γ * Real.sin (σ₂ * y / 2) * hprod_cos
    simp_rw [hpsi_id]
    have hiA : IntervalIntegrable
        (fun ψ : ℝ ↦ phaseDensity2D Γ δ (φ, ψ) * (β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y))))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      simp_rw [phaseDensity2D_def]
      fun_prop
    have hiB : IntervalIntegrable (fun ψ : ℝ ↦
        ((2 * Real.pi) ^ 2)⁻¹ * σ₁ * β₁ * β₂ * Real.sin (φ + σ₁ * y) *
          ((Real.sin (ψ + 0) - Real.sin (ψ + σ₂ * y)) -
            2 * Γ * Real.sin (σ₂ * y / 2) *
              (Real.cos (2 * ψ + (σ₂ * y / 2 - φ + δ)) + Real.cos (φ - δ + σ₂ * y / 2))))
        volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_mul_const,
      (phaseDensity2D_marginals Γ δ φ 0).2, intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun ψ : ℝ ↦ Real.sin (ψ + 0) - Real.sin (ψ + σ₂ * y))
        volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ψ : ℝ ↦ 2 * Γ * Real.sin (σ₂ * y / 2) *
        (Real.cos (2 * ψ + (σ₂ * y / 2 - φ + δ)) + Real.cos (φ - δ + σ₂ * y / 2)))
        volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      hsin_zero_int 0, hsin_zero_int (σ₂ * y), sub_self,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intervalIntegrable_const,
      h2cos, zero_add, intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  simp_rw [hinner]
  have hphi_id : ∀ φ : ℝ,
      (2 * Real.pi)⁻¹ * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)) -
        Real.pi⁻¹ * (Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
          (Real.sin (φ + σ₁ * y) * Real.cos (φ - δ + σ₂ * y / 2)) =
      (2 * Real.pi)⁻¹ * β₁ * (Real.cos (φ + 0) - Real.cos (φ + σ₁ * y)) -
        (2 * Real.pi)⁻¹ * (Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
          (Real.sin (2 * φ + (σ₁ * y - δ + σ₂ * y / 2)) +
            Real.sin (δ + (σ₁ - σ₂ / 2) * y)) := by
    intro φ
    let a2 := φ + σ₁ * y
    let b2 := φ - δ + σ₂ * y / 2
    have hprod_sc : 2 * Real.sin a2 * Real.cos b2 =
        Real.sin (2 * φ + (σ₁ * y - δ + σ₂ * y / 2)) + Real.sin (δ + (σ₁ - σ₂ / 2) * y) := by
      calc 2 * Real.sin a2 * Real.cos b2
          = Real.sin (a2 + b2) + Real.sin (a2 - b2) := by
              rw [Real.sin_add a2 b2, Real.sin_sub a2 b2]; ring
        _ = _ := by
            congr 1
            · congr 1; dsimp only [a2, b2]; ring
            · congr 1; dsimp only [a2, b2]; ring
    dsimp only [a2, b2] at hprod_sc
    rw [add_zero, show (2 * Real.pi)⁻¹ = (1 / 2 : ℝ) * Real.pi⁻¹ by rw [mul_inv_rev]; ring]
    linear_combination -(1 / 2 : ℝ) * Real.pi⁻¹ *
      (Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) * hprod_sc
  simp_rw [hphi_id]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    hcos_zero_int 0, hcos_zero_int (σ₁ * y), sub_self, mul_zero, zero_sub,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intervalIntegrable_const,
    h2sin, zero_add, intervalIntegral.integral_const, smul_eq_mul,
    show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Non-vacuous counterexample to the printed Eq. (32) (line 1, `main.tex:339`) on a genuine
physical
parameter tuple with $|\Gamma| \le 1 / 2$: the printed $+\pi \Gamma \sigma_1 \beta_1 \beta_2 \dots$
differs from the true first cumulant (`ProbabilityTheory.cumulant` and `(-I) * C'(0)`) by a factor
of $-\pi$. -/
theorem exists_cumulant2D_one_ne_paper :
    ∃ (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ),
      0 < D' ∧ 0 < y ∧ |Γ| ≤ 1 / 2 ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
        ProbabilityTheory.cumulant (dynamicBoard2DFirstOrderRV σ₁ σ₂ β₁ β₂ y) 1
            (dynamicBoard2DMeasure D' y Γ δ) ≠
          Real.pi * Γ * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2) *
            Real.sin (δ + (σ₁ - σ₂ / 2) * y) := by
  refine ⟨1, 1 / 4, 1, 1, 1, 1 / 4, 0, Real.pi,
    by norm_num, Real.pi_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [cumulant_dynamicBoard2DFirstOrderRV_one 1 Real.pi (by norm_num)]
  rw [show 1 * Real.pi / 2 = Real.pi / 2 by ring,
    show (0 : ℝ) + (1 - 1 / 2) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
  intro h
  have h' : (-1 / 16 : ℝ) = (1 / 16 : ℝ) * Real.pi := by linear_combination h
  linarith [Real.pi_pos]

/-- Non-vacuous counterexample to the printed Eq. (32) (line 3, `main.tex:341`) on a genuine
physical
parameter tuple with $|\Gamma| \le 1 / 2$ and $G_0 = 1$: the printed formula omits $\sigma_1$,
carries a spurious factor of $\pi / 2$, and flips $-\sigma_2 y$ to $+\sigma_2 y$. -/
theorem exists_cumulant2D_three_ne_paper :
    ∃ (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ),
      0 < D' ∧ 0 < y ∧ |Γ| ≤ 1 / 2 ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
        ((-Complex.I) ^ 3 * iteratedDeriv 3 (cgf2D 1 D' Γ σ₁ σ₂ β₁ β₂ δ y) 0).re ≠
          (3 / 4) * Γ * Real.pi * β₁ ^ 3 * β₂ * Real.sin (σ₁ * y / 2) ^ 2 *
            (Real.cos δ - Real.cos (δ + σ₂ * y)) := by
  refine ⟨1, 1 / 4, 1, 1, 1, 1 / 4, Real.pi / 2, Real.pi / 2,
    by norm_num, half_pos Real.pi_pos, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  rw [iteratedDeriv_cgf2D_three zero_lt_one, Complex.ofReal_re]
  rw [show 1 * (Real.pi / 2) / 2 = Real.pi / 4 by ring,
    show Real.pi / 2 - 1 / 2 * (Real.pi / 2) = Real.pi / 4 by ring,
    show Real.pi / 2 + 1 * (Real.pi / 2) = Real.pi by ring,
    Real.sin_pi_div_four, Real.cos_pi_div_two, Real.cos_pi]
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  intro h
  have hlhs : -3 * (1 / 4 : ℝ) * 1 * 1 ^ 3 * (1 / 4) * (Real.sqrt 2 / 2) ^ 2 *
      (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = -3 / 64 := by
    calc -3 * (1 / 4 : ℝ) * 1 * 1 ^ 3 * (1 / 4) * (Real.sqrt 2 / 2) ^ 2 *
          (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
        = (-3 / 16 : ℝ) * (Real.sqrt 2 / 2) ^ 2 * (Real.sqrt 2 / 2) ^ 2 := by ring
      _ = -3 / 64 := by rw [hsq2]; norm_num
  have hrhs : (3 / 4 : ℝ) * (1 / 4) * Real.pi * 1 ^ 3 * (1 / 4) * (Real.sqrt 2 / 2) ^ 2 *
      (0 - -1) = (3 / 128 : ℝ) * Real.pi := by
    rw [hsq2]; ring
  rw [hlhs, hrhs] at h
  linarith [Real.pi_pos]

/-- Non-vacuous counterexample to the printed Eq. (32) (line 4, `main.tex:342`): the fourth cumulant
$(-i)^4 C^{(4)}(0) = -6 (\beta_1 \sin(\sigma_1 y / 2))^4$ is strictly negative whenever
$\beta_1 \sin(\sigma_1 y / 2) \ne 0$, refuting $+6 (\beta_1 \sin(\sigma_1 y / 2))^4$. -/
theorem exists_cumulant2D_four_ne_paper :
    ∃ (D' Γ σ₁ σ₂ β₁ β₂ δ y : ℝ),
      0 < D' ∧ 0 < y ∧ |Γ| ≤ 1 / 2 ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
        ((-Complex.I) ^ 4 * iteratedDeriv 4 (cgf2D 1 D' Γ σ₁ σ₂ β₁ β₂ δ y) 0).re ≠
          6 * (β₁ * Real.sin (σ₁ * y / 2)) ^ 4 := by
  refine ⟨1, 1 / 4, 1, 1, 1, 1 / 4, 0, Real.pi,
    by norm_num, Real.pi_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [iteratedDeriv_cgf2D_four zero_lt_one, Complex.ofReal_re,
    show 1 * Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-! ### 6. 1D Reduction ($\omega_2 = 0$) and Elliptical Period Averages ($\omega_1 = \omega_2$) -/

/-- At $\sigma_2 = 0$ ($\omega_2 = 0$), the imaginary part of `cgf2D` vanishes identically and
`cgf2D` reduces to the 1D horizontal-forcing cumulant-generating function (`main.tex:346`). -/
theorem cgf2D_zero_sigma2 (G₀ D' Γ σ₁ β₁ β₂ δ y k : ℝ) :
    cgf2D G₀ D' Γ σ₁ 0 β₁ β₂ δ y k = (cgf2DRe G₀ D' σ₁ β₁ y k : ℂ) := by
  simp [cgf2D, cgf2DIm]

/-- At $\sigma_2 = 0$, the first cumulant vanishes (`main.tex:346`). -/
theorem iteratedDeriv_cgf2D_one_zero_sigma2 {G₀ : ℝ} (hG₀ : 0 < G₀) (D' Γ σ₁ β₁ β₂ δ y : ℝ) :
    (-Complex.I) ^ 1 * iteratedDeriv 1 (cgf2D G₀ D' Γ σ₁ 0 β₁ β₂ δ y) 0 = 0 := by
  rw [iteratedDeriv_cgf2D_one hG₀]; simp

/-- At $\sigma_2 = 0$, the third cumulant (skewness) vanishes (`main.tex:346`). -/
theorem iteratedDeriv_cgf2D_three_zero_sigma2 {G₀ : ℝ} (hG₀ : 0 < G₀) (D' Γ σ₁ β₁ β₂ δ y : ℝ) :
    (-Complex.I) ^ 3 * iteratedDeriv 3 (cgf2D G₀ D' Γ σ₁ 0 β₁ β₂ δ y) 0 = 0 := by
  rw [iteratedDeriv_cgf2D_three hG₀]; simp

/-- Full-period height integral of the first cumulant $\kappa_1(y)$ over one vertical forcing cycle
$y \in [0, 2\pi / \sigma]$ in the equal-frequency regime $\sigma_1 = \sigma_2 = \sigma \ne 0$:
$\int_0^{2\pi / \sigma} \kappa_1(y)\,\mathrm{d}y = -\pi \Gamma \beta_1 \beta_2 \cos \delta$. -/
theorem integral_elliptical_cumulant1_period (Γ σ β₁ β₂ δ : ℝ) (hσ : σ ≠ 0) :
    ∫ y in (0 : ℝ)..(2 * Real.pi / σ),
      (-Γ * σ * β₁ * β₂ * Real.sin (σ * y / 2) * Real.sin (δ + (σ - σ / 2) * y)) =
      -Real.pi * Γ * β₁ * β₂ * Real.cos δ := by
  have htrig : ∀ y : ℝ,
      -Γ * σ * β₁ * β₂ * Real.sin (σ * y / 2) * Real.sin (δ + (σ - σ / 2) * y) =
        -(1 / 2 : ℝ) * Γ * σ * β₁ * β₂ * Real.cos δ +
          (1 / 2 : ℝ) * Γ * σ * β₁ * β₂ * Real.cos (σ * y + δ) := by
    intro y
    set a := δ + (σ - σ / 2) * y
    set b := σ * y / 2
    have hprod : 2 * Real.sin b * Real.sin a = Real.cos δ - Real.cos (σ * y + δ) := by
      calc 2 * Real.sin b * Real.sin a
          = Real.cos (a - b) - Real.cos (a + b) := by
              rw [Real.cos_sub a b, Real.cos_add a b]; ring
        _ = Real.cos δ - Real.cos (σ * y + δ) := by
            congr 1
            · congr 1; dsimp only [a, b]; ring
            · congr 1; dsimp only [a, b]; ring
    dsimp only [a, b] at hprod
    linear_combination -(1 / 2 : ℝ) * Γ * σ * β₁ * β₂ * hprod
  simp_rw [htrig]
  have hcos_int : (∫ y in (0 : ℝ)..(2 * Real.pi / σ), Real.cos (σ * y + δ)) = 0 := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) (2 * Real.pi / σ),
        HasDerivAt (fun t : ℝ ↦ σ⁻¹ * Real.sin (σ * t + δ)) (Real.cos (σ * y + δ)) y :=
      fun y _ ↦ by
        refine ((((hasDerivAt_id y).const_mul σ).add_const δ).sin.const_mul σ⁻¹).congr_deriv ?_
        dsimp only [id]
        field_simp [hσ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [mul_div_cancel₀ _ hσ, mul_zero, zero_add, add_comm (2 * Real.pi) δ, Real.sin_add_two_pi,
      sub_self]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos_int, mul_zero,
    add_zero, smul_eq_mul, sub_zero]
  field_simp [hσ]

/-- Full-period height integral of the third cumulant $\kappa_3(y)$ over one cycle
$y \in [0, 2\pi / \sigma]$ in the equal-frequency regime $\sigma_1 = \sigma_2 = \sigma \ne 0$
(`main.tex:349`): $\int_0^{2\pi / \sigma} \kappa_3(y)\,\mathrm{d}y =
\frac{9}{4}\pi \Gamma \beta_1^3 \beta_2 \cos\delta$. -/
theorem integral_elliptical_cumulant3_period (Γ σ β₁ β₂ δ : ℝ) (hσ : σ ≠ 0) :
    ∫ y in (0 : ℝ)..(2 * Real.pi / σ),
      (-3 * Γ * σ * β₁ ^ 3 * β₂ * Real.sin (σ * y / 2) ^ 2 *
        Real.sin (σ * y / 2) * Real.sin (δ - σ / 2 * y)) =
      (9 / 4 : ℝ) * Real.pi * Γ * β₁ ^ 3 * β₂ * Real.cos δ := by
  let F : ℝ → ℝ := fun y ↦
    Γ * β₁ ^ 3 * β₂ *
      ((9 / 8 : ℝ) * σ * Real.cos δ * y -
        (3 / 2 : ℝ) * Real.sin δ * Real.sin (σ * y / 2) ^ 4 -
        (3 / 2 : ℝ) * Real.cos δ * Real.sin (σ * y) +
        (3 / 16 : ℝ) * Real.cos δ * Real.sin (2 * σ * y))
  have hd : ∀ y ∈ uIcc (0 : ℝ) (2 * Real.pi / σ), HasDerivAt F
      (-3 * Γ * σ * β₁ ^ 3 * β₂ * Real.sin (σ * y / 2) ^ 2 *
        Real.sin (σ * y / 2) * Real.sin (δ - σ / 2 * y)) y := by
    intro y _
    have hy_lin : HasDerivAt (fun t : ℝ ↦ (9 / 8 : ℝ) * σ * Real.cos δ * t)
        ((9 / 8 : ℝ) * σ * Real.cos δ * 1) y :=
      (hasDerivAt_id y).const_mul _
    have hs_half : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.sin δ * Real.sin (σ * t / 2) ^ 4)
        ((3 / 2 : ℝ) * Real.sin δ *
          (((4 : ℕ) : ℝ) * Real.sin (σ * y / 2) ^ (4 - 1) *
            (Real.cos (σ * y / 2) * (σ * 1 / 2)))) y :=
      (((((hasDerivAt_id y).const_mul σ).div_const 2).sin).pow 4).const_mul
        ((3 / 2 : ℝ) * Real.sin δ)
    have hs1 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.cos δ * Real.sin (σ * t))
        ((3 / 2 : ℝ) * Real.cos δ * (Real.cos (σ * y) * (σ * 1))) y :=
      ((((hasDerivAt_id y).const_mul σ).sin).const_mul ((3 / 2 : ℝ) * Real.cos δ))
    have hs2 : HasDerivAt (fun t : ℝ ↦ (3 / 16 : ℝ) * Real.cos δ * Real.sin (2 * σ * t))
        ((3 / 16 : ℝ) * Real.cos δ * (Real.cos (2 * σ * y) * (2 * σ * 1))) y :=
      ((((hasDerivAt_id y).const_mul (2 * σ)).sin).const_mul ((3 / 16 : ℝ) * Real.cos δ))
    have hcomb := (((hy_lin.sub hs_half).sub hs1).add hs2).const_mul (Γ * β₁ ^ 3 * β₂)
    refine hcomb.congr_deriv ?_
    let u := σ * y / 2
    have h1a : σ * y = 2 * u := by dsimp only [u]; ring
    have h2a : 2 * σ * y = 4 * u := by dsimp only [u]; ring
    have h1c : δ - σ / 2 * y = δ - u := by dsimp only [u]; ring
    have hhalf : 2 * u / 2 = u := by ring
    rw [h2a, h1a, h1c, hhalf]
    have hdu : Real.sin (δ - u) = Real.sin δ * Real.cos u -
        Real.cos δ * Real.sin u := Real.sin_sub _ _
    have hc4 : Real.cos (4 * u) = 2 * Real.cos (2 * u) ^ 2 - 1 := by
      rw [show 4 * u = 2 * (2 * u) by ring, Real.cos_two_mul]
    have hc2u : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
      rw [Real.cos_two_mul]
      linear_combination (Real.sin_sq_add_cos_sq u) * 2
    rw [hdu, hc4, hc2u]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  dsimp only [F]
  have h2pi_1 : σ * (2 * Real.pi / σ) = 2 * Real.pi := mul_div_cancel₀ _ hσ
  have h2pi_half : σ * (2 * Real.pi / σ) / 2 = Real.pi := by rw [h2pi_1]; ring
  have h2pi_double : 2 * σ * (2 * Real.pi / σ) = (2 : ℕ) * (2 * Real.pi) := by
    calc 2 * σ * (2 * Real.pi / σ) = 2 * (σ * (2 * Real.pi / σ)) := by ring
      _ = (2 : ℕ) * (2 * Real.pi) := by rw [h2pi_1]; push_cast; ring
  rw [h2pi_half, h2pi_double, h2pi_1, Real.sin_pi, Real.sin_two_pi,
    show Real.sin ((2 : ℕ) * (2 * Real.pi)) = Real.sin (0 + (2 : ℕ) * (2 * Real.pi)) by
      rw [zero_add],
    Real.sin_add_nat_mul_two_pi]
  simp only [mul_zero, zero_div, Real.sin_zero]
  field_simp [hσ]
  ring

/-- Exact vanishing characterization of the cycle-averaged skewness for
$\sigma_1 = \sigma_2 = \sigma \ne 0$: the $y$-period integral of $\kappa_3(y)$ vanishes if and only
if $\Gamma = 0$, $\beta_1 = 0$, $\beta_2 = 0$, or $\cos \delta = 0$. Since
$f_x = f_1 \sin(\omega_1 t + \varphi)$ and $f_y = f_2 \cos(\omega_2 t + \psi)$ already have a
$\pi / 2$ phase offset, $\delta = 0$ ($\cos \delta = 1$) corresponds to an unrotated ellipse in
phase quadrature (with non-zero cycle-averaged skewness $\frac{9}{4}\pi\Gamma\beta_1^3\beta_2$
when $\Gamma, \beta_1, \beta_2 \ne 0$, contrary to `main.tex:349`), whereas $\cos \delta = 0$
($\delta = \pm \pi / 2$) corresponds to collinear forcing. -/
theorem integral_elliptical_cumulant3_eq_zero_iff (Γ σ β₁ β₂ δ : ℝ) (hσ : σ ≠ 0) :
    (∫ y in (0 : ℝ)..(2 * Real.pi / σ),
      (-3 * Γ * σ * β₁ ^ 3 * β₂ * Real.sin (σ * y / 2) ^ 2 *
        Real.sin (σ * y / 2) * Real.sin (δ - σ / 2 * y))) = 0 ↔
      Γ = 0 ∨ β₁ = 0 ∨ β₂ = 0 ∨ Real.cos δ = 0 := by
  rw [integral_elliptical_cumulant3_period Γ σ β₁ β₂ δ hσ]
  have hconst : (9 / 4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | hcos
    · rcases mul_eq_zero.mp h1 with h2 | hβ₂
      · rcases mul_eq_zero.mp h2 with h3 | hβ₁3
        · rcases mul_eq_zero.mp h3 with hc | hΓ
          · exact absurd hc hconst
          · exact Or.inl hΓ
        · rcases eq_or_ne β₁ 0 with rfl | hβ₁
          · exact Or.inr (Or.inl rfl)
          · exact absurd hβ₁3 (pow_ne_zero 3 hβ₁)
      · exact Or.inr (Or.inr (Or.inl hβ₂))
    · exact Or.inr (Or.inr (Or.inr hcos))
  · rintro (rfl | rfl | rfl | hcos)
    · ring
    · ring
    · ring
    · rw [hcos]; ring

end Papers.arxiv_2404_19478
