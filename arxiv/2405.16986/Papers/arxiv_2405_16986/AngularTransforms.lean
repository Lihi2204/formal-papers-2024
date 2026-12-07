module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Baysazan, Tolga Birkandan, Ismail
   Eyuphan Unver, "Analysis of scalar fields with series convolution", arXiv:2405.16986 (v2),
   https://arxiv.org/abs/2405.16986, DOI: https://doi.org/10.1140/epjc/s10052-024-13312-5.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexLinear.DiskContinuation
public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.RingTheory.PowerSeries.OpenDiscCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Papers.arxiv_2405_16986.DCHSeries
public import Papers.arxiv_2405_16986.DDCHSeries
public import Papers.arxiv_2405_16986.NGKMetric
public import Papers.arxiv_2405_16986.RadialTransforms

import PaperLib.Analysis.Calculus.AbsolutelyMonotone.Analytic
import PaperLib.Analysis.SpecialFunctions.ComplexArctan
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Angular NGK-to-DCH Transformations, Singularity Limits, Radius Sharpness, and Global Solutions

Formalization of the angular coordinate transformations, $2\pi$-periodicity (`L75`), DCH/DDCH
Poincaré rank-1 irregular singularity structure (`L112`, `L308`), $\alpha = 0$ five-term recurrence
reduction (`L139`), convergence-radius refutations and sharpness (`L147`, `L356`), and
global separated Klein–Gordon solutions (`L88–95`, `L312`) of Baysazan, Birkandan, and Ünver
(`arXiv:2405.16986v2`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_16986

open Filter Metric PowerSeries Set
open scoped BigOperators ENNReal NNReal PowerSeries Topology

/-! ### 1. Angular NGK ↔ DCH (`α = 0`) and `2π`-Periodicity -/

section AngularTransforms

/-- Angular DCH parameter `β(a, m₂, λ) = a² m₂² - λ`. -/
def ngkAngularDCHBeta (a m₂ : ℝ) (lam : ℂ) : ℂ :=
  (a : ℂ) ^ 2 * (m₂ : ℂ) ^ 2 - lam

/-- Definitional unfolding of `ngkAngularDCHBeta`. -/
theorem ngkAngularDCHBeta_def (a m₂ : ℝ) (lam : ℂ) :
    ngkAngularDCHBeta a m₂ lam = (a : ℂ) ^ 2 * (m₂ : ℂ) ^ 2 - lam := by rfl

/-- Angular DCH parameter `γ(a, m₁, m₂) = 2 i a² m₁ m₂`. -/
def ngkAngularDCHGamma (a m₁ m₂ : ℝ) : ℂ :=
  2 * Complex.I * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ)

/-- Definitional unfolding of `ngkAngularDCHGamma`. -/
theorem ngkAngularDCHGamma_def (a m₁ m₂ : ℝ) :
    ngkAngularDCHGamma a m₁ m₂ = 2 * Complex.I * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ) := by rfl

/-- Angular DCH parameter `δ(a, m₁, λ) = λ - a² m₁²`. -/
def ngkAngularDCHDelta (a m₁ : ℝ) (lam : ℂ) : ℂ :=
  lam - (a : ℂ) ^ 2 * (m₁ : ℂ) ^ 2

/-- Definitional unfolding of `ngkAngularDCHDelta`. -/
theorem ngkAngularDCHDelta_def (a m₁ : ℝ) (lam : ℂ) :
    ngkAngularDCHDelta a m₁ lam = lam - (a : ℂ) ^ 2 * (m₁ : ℂ) ^ 2 := by rfl

/-- Angular DCH coordinate map `u(θ) = i tan θ`. -/
noncomputable def ngkAngularDCHCoord (θ : ℂ) : ℂ :=
  Complex.I * Complex.tan θ

/-- Definitional unfolding of `ngkAngularDCHCoord`. -/
theorem ngkAngularDCHCoord_def (θ : ℂ) :
    ngkAngularDCHCoord θ = Complex.I * Complex.tan θ := by rfl

/-- `2π`-periodicity of `ngkSeparatedAnsatz` in the Killing coordinate `y` (`x 3`) for integer
mode number `m₁ = (k₁ : ℤ)` (`L75`). -/
theorem ngkSeparatedAnsatz_periodic_y (ω : ℝ) (k₁ : ℤ) (m₂ : ℝ) (R S : ℝ → ℂ)
    (x : Fin 5 → ℝ) :
    ngkSeparatedAnsatz ω (k₁ : ℝ) m₂ R S (Function.update x 3 (x 3 + 2 * Real.pi)) =
      ngkSeparatedAnsatz ω (k₁ : ℝ) m₂ R S x := by
  simp only [ngkSeparatedAnsatz_def, Function.update_apply]
  have h3 : Complex.exp (Complex.I * ((k₁ : ℤ) : ℂ) * ((x 3 + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((k₁ : ℤ) : ℂ) * (x 3 : ℂ)) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add, Complex.exp_add]
    have hper : Complex.exp (Complex.I * (k₁ : ℂ) * (2 * Real.pi : ℂ)) = 1 := by
      rw [show Complex.I * (k₁ : ℂ) * (2 * Real.pi : ℂ) =
          (k₁ : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k₁
    rw [hper, mul_one]
  simpa using congrArg (fun z : ℂ ↦
    Complex.exp (-Complex.I * (ω : ℂ) * (x 0 : ℂ)) * z *
      Complex.exp (Complex.I * (m₂ : ℂ) * (x 4 : ℂ)) * R (x 1) * S (x 2)) h3

/-- `2π`-periodicity of `ngkSeparatedAnsatz` in the Killing coordinate `z` (`x 4`) for integer
mode number `m₂ = (k₂ : ℤ)` (`L75`). -/
theorem ngkSeparatedAnsatz_periodic_z (ω m₁ : ℝ) (k₂ : ℤ) (R S : ℝ → ℂ)
    (x : Fin 5 → ℝ) :
    ngkSeparatedAnsatz ω m₁ (k₂ : ℝ) R S (Function.update x 4 (x 4 + 2 * Real.pi)) =
      ngkSeparatedAnsatz ω m₁ (k₂ : ℝ) R S x := by
  simp only [ngkSeparatedAnsatz_def, Function.update_apply]
  have h4 : Complex.exp (Complex.I * ((k₂ : ℤ) : ℂ) * ((x 4 + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((k₂ : ℤ) : ℂ) * (x 4 : ℂ)) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add, Complex.exp_add]
    have hper : Complex.exp (Complex.I * (k₂ : ℂ) * (2 * Real.pi : ℂ)) = 1 := by
      rw [show Complex.I * (k₂ : ℂ) * (2 * Real.pi : ℂ) =
          (k₂ : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k₂
    rw [hper, mul_one]
  simpa using congrArg (fun z : ℂ ↦
    Complex.exp (-Complex.I * (ω : ℂ) * (x 0 : ℂ)) *
      Complex.exp (Complex.I * (m₁ : ℂ) * (x 3 : ℂ)) * z * R (x 1) * S (x 2)) h4

/-- `2π`-periodicity of `ngkMetricMatrix` in the angular coordinate `θ` (`x 2`) (`L75`). -/
theorem ngkMetricMatrix_periodic_theta (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkMetricMatrix a c₂ (Function.update x 2 (x 2 + 2 * Real.pi)) = ngkMetricMatrix a c₂ x := by
  have hs2 : Real.sin (2 * (x 2 + 2 * Real.pi)) = Real.sin (2 * x 2) := by
    rw [show 2 * (x 2 + 2 * Real.pi) = 2 * x 2 + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ngkMetricMatrix_def, Real.sin_add_two_pi, Real.cos_add_two_pi, hs2]

/-- Complex holomorphic solution predicate for the NGK angular ODE on `U ⊆ ℂ`:
$S''(\theta) - [a^2 (m_1 \cos \theta + m_2 \sin \theta)^2 - \lambda] S(\theta) = 0$. -/
def IsNGKAngularComplexODESolOn (a m₁ m₂ : ℝ) (lam : ℂ) (S : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
    (fun θ ↦ -((a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 - lam))
    S U

/-- Definitional unfolding of `IsNGKAngularComplexODESolOn`. -/
theorem isNGKAngularComplexODESolOn_def (a m₁ m₂ : ℝ) (lam : ℂ) (S : ℂ → ℂ) (U : Set ℂ) :
    IsNGKAngularComplexODESolOn a m₁ m₂ lam S U =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
        (fun θ ↦ -((a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 -
          lam)) S U := by rfl

/-- Pointwise characterization of `IsNGKAngularComplexODESolOn`. -/
@[simp, grind =]
theorem isNGKAngularComplexODESolOn_iff (a m₁ m₂ : ℝ) (lam : ℂ) (S : ℂ → ℂ) (U : Set ℂ) :
    IsNGKAngularComplexODESolOn a m₁ m₂ lam S U ↔
      ∀ θ ∈ U, DifferentiableAt ℂ S θ ∧ DifferentiableAt ℂ (deriv S) θ ∧
        deriv (deriv S) θ -
          ((a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 - lam) *
            S θ = 0 := by
  rw [isNGKAngularComplexODESolOn_def, ODE.isSecondOrderLinearODESolOn_iff]
  refine forall₂_congr fun θ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [one_mul, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

/-- Domain monotonicity for `IsNGKAngularComplexODESolOn`. -/
theorem IsNGKAngularComplexODESolOn.mono {a m₁ m₂ : ℝ} {lam : ℂ} {S : ℂ → ℂ} {U V : Set ℂ}
    (hS : IsNGKAngularComplexODESolOn a m₁ m₂ lam S V) (hUV : U ⊆ V) :
    IsNGKAngularComplexODESolOn a m₁ m₂ lam S U :=
  ODE.IsSecondOrderLinearODESolOn.mono hS hUV

private lemma one_sub_I_mul_tan_sq {θ : ℂ} (hcos : Complex.cos θ ≠ 0) :
    1 - (Complex.I * Complex.tan θ) ^ 2 = 1 / Complex.cos θ ^ 2 := by
  rw [Complex.tan_eq_sin_div_cos]
  have h1 := Complex.sin_sq_add_cos_sq θ
  field_simp [hcos]
  rw [Complex.I_sq]
  linear_combination h1

private lemma I_mul_tan_ne_pm_one {θ : ℂ} (hcos : Complex.cos θ ≠ 0) :
    Complex.I * Complex.tan θ ≠ 1 ∧ Complex.I * Complex.tan θ ≠ -1 := by
  have hne : 1 - (Complex.I * Complex.tan θ) ^ 2 ≠ 0 := by
    rw [one_sub_I_mul_tan_sq hcos]
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 hcos)
  exact ⟨fun h ↦ hne (by rw [h]; ring), fun h ↦ hne (by rw [h]; ring)⟩

private lemma angular_potential_of_tan (a m₁ m₂ : ℝ) (lam : ℂ) {θ : ℂ}
    (hcos : Complex.cos θ ≠ 0) :
    let u := Complex.I * Complex.tan θ
    (ngkAngularDCHBeta a m₂ lam * u ^ 2 + ngkAngularDCHGamma a m₁ m₂ * u +
        ngkAngularDCHDelta a m₁ lam) * Complex.cos θ ^ 2 =
      lam - (a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 := by
  intro u
  rw [ngkAngularDCHBeta_def, ngkAngularDCHGamma_def, ngkAngularDCHDelta_def]
  have hu : u * Complex.cos θ = Complex.I * Complex.sin θ := by
    dsimp [u]
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hcos]
  have hu2 : u ^ 2 * Complex.cos θ ^ 2 = -Complex.sin θ ^ 2 := by
    calc u ^ 2 * Complex.cos θ ^ 2 = (u * Complex.cos θ) ^ 2 := by ring
      _ = (Complex.I * Complex.sin θ) ^ 2 := by rw [hu]
      _ = -Complex.sin θ ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  have hgu : ngkAngularDCHGamma a m₁ m₂ * u * Complex.cos θ ^ 2 =
      -2 * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ) * Complex.sin θ * Complex.cos θ := by
    rw [ngkAngularDCHGamma_def]
    calc (2 * Complex.I * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ)) * u * Complex.cos θ ^ 2
        = 2 * Complex.I * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ) *
            (u * Complex.cos θ) * Complex.cos θ := by ring
      _ = 2 * Complex.I * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ) *
            (Complex.I * Complex.sin θ) * Complex.cos θ := by rw [hu]
      _ = -2 * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ) * Complex.sin θ * Complex.cos θ := by
            linear_combination 2 * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ) * Complex.sin θ *
              Complex.cos θ * Complex.I_sq
  have h1 := Complex.sin_sq_add_cos_sq θ
  calc (ngkAngularDCHBeta a m₂ lam * u ^ 2 + ngkAngularDCHGamma a m₁ m₂ * u +
        ngkAngularDCHDelta a m₁ lam) * Complex.cos θ ^ 2
      = (((a : ℂ) ^ 2 * (m₂ : ℂ) ^ 2 - lam) * u ^ 2 +
          (2 * Complex.I * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ)) * u +
          (lam - (a : ℂ) ^ 2 * (m₁ : ℂ) ^ 2)) * Complex.cos θ ^ 2 := by
            rw [ngkAngularDCHBeta_def, ngkAngularDCHGamma_def, ngkAngularDCHDelta_def]
    _ = ((a : ℂ) ^ 2 * (m₂ : ℂ) ^ 2 - lam) * (u ^ 2 * Complex.cos θ ^ 2) +
          (2 * Complex.I * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ)) *
            (u * Complex.cos θ) * Complex.cos θ +
          (lam - (a : ℂ) ^ 2 * (m₁ : ℂ) ^ 2) * Complex.cos θ ^ 2 := by ring
    _ = ((a : ℂ) ^ 2 * (m₂ : ℂ) ^ 2 - lam) * (-Complex.sin θ ^ 2) +
          (2 * Complex.I * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ)) *
            (Complex.I * Complex.sin θ) * Complex.cos θ +
          (lam - (a : ℂ) ^ 2 * (m₁ : ℂ) ^ 2) * Complex.cos θ ^ 2 := by rw [hu2, hu]
    _ = lam - (a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 := by
          linear_combination lam * h1 +
            2 * (a : ℂ) ^ 2 * (m₁ : ℂ) * (m₂ : ℂ) * Complex.sin θ * Complex.cos θ * Complex.I_sq

private lemma angular_dch_algebra {a m₁ m₂ : ℝ} {lam : ℂ} {θ : ℂ} (hcos : Complex.cos θ ≠ 0)
    (dH ddH Hval : ℂ)
    (hode : ddH +
      (2 * (Complex.I * Complex.tan θ) ^ 5 - 0 * (Complex.I * Complex.tan θ) ^ 4 -
          4 * (Complex.I * Complex.tan θ) ^ 3 + 2 * (Complex.I * Complex.tan θ) + 0) /
          (((Complex.I * Complex.tan θ) - 1) ^ 3 *
            ((Complex.I * Complex.tan θ) + 1) ^ 3) * dH +
        (ngkAngularDCHBeta a m₂ lam * (Complex.I * Complex.tan θ) ^ 2 +
            (ngkAngularDCHGamma a m₁ m₂ + 2 * 0) * (Complex.I * Complex.tan θ) +
            ngkAngularDCHDelta a m₁ lam) /
          (((Complex.I * Complex.tan θ) - 1) ^ 3 *
            ((Complex.I * Complex.tan θ) + 1) ^ 3) * Hval = 0) :
    ddH * (Complex.I * (1 - (Complex.I * Complex.tan θ) ^ 2)) *
        (Complex.I * (1 - (Complex.I * Complex.tan θ) ^ 2)) +
      dH * (2 * (Complex.I * Complex.tan θ) * (1 - (Complex.I * Complex.tan θ) ^ 2)) -
      ((a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 - lam) *
        Hval = 0 := by
  let u := Complex.I * Complex.tan θ
  have hne := I_mul_tan_ne_pm_one hcos
  have hp1 : (2 * u ^ 5 - 0 * u ^ 4 - 4 * u ^ 3 + 2 * u + 0) / ((u - 1) ^ 3 * (u + 1) ^ 3) =
      2 * u / (u ^ 2 - 1) := by
    rw [zero_mul, sub_zero, add_zero]
    exact dch_alpha_zero_p1_eq hne.1 hne.2
  change ddH + (2 * u ^ 5 - 0 * u ^ 4 - 4 * u ^ 3 + 2 * u + 0) /
      ((u - 1) ^ 3 * (u + 1) ^ 3) * dH + (ngkAngularDCHBeta a m₂ lam * u ^ 2 +
      (ngkAngularDCHGamma a m₁ m₂ + 2 * 0) * u + ngkAngularDCHDelta a m₁ lam) /
      ((u - 1) ^ 3 * (u + 1) ^ 3) * Hval = 0 at hode
  rw [hp1] at hode
  simp only [mul_zero, add_zero] at hode
  have h1u : 1 - u ^ 2 ≠ 0 := by
    rw [show 1 - u ^ 2 = -(u - 1) * (u + 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne.1))
      (fun h ↦ hne.2 (eq_neg_of_add_eq_zero_left h))
  have hpot := angular_potential_of_tan a m₁ m₂ lam hcos
  dsimp only at hpot
  have hcos_sq : Complex.cos θ ^ 2 * (1 - u ^ 2) = 1 := by
    dsimp [u]
    rw [one_sub_I_mul_tan_sq hcos, mul_one_div_cancel (pow_ne_zero 2 hcos)]
  have hpot2 : ngkAngularDCHBeta a m₂ lam * u ^ 2 + ngkAngularDCHGamma a m₁ m₂ * u +
      ngkAngularDCHDelta a m₁ lam =
      (lam - (a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2) *
        (1 - u ^ 2) := by
    calc ngkAngularDCHBeta a m₂ lam * u ^ 2 + ngkAngularDCHGamma a m₁ m₂ * u +
          ngkAngularDCHDelta a m₁ lam
        = (ngkAngularDCHBeta a m₂ lam * u ^ 2 + ngkAngularDCHGamma a m₁ m₂ * u +
            ngkAngularDCHDelta a m₁ lam) * (Complex.cos θ ^ 2 * (1 - u ^ 2)) := by
              rw [hcos_sq, mul_one]
      _ = ((ngkAngularDCHBeta a m₂ lam * u ^ 2 + ngkAngularDCHGamma a m₁ m₂ * u +
            ngkAngularDCHDelta a m₁ lam) * Complex.cos θ ^ 2) * (1 - u ^ 2) := by ring
      _ = _ := by rw [hpot]
  have hfac_eq :
      ddH * (Complex.I * (1 - u ^ 2)) * (Complex.I * (1 - u ^ 2)) +
        dH * (2 * u * (1 - u ^ 2)) -
        ((a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 - lam) *
          Hval =
      -(1 - u ^ 2) ^ 2 * (ddH + 2 * u / (u ^ 2 - 1) * dH +
        (ngkAngularDCHBeta a m₂ lam * u ^ 2 + ngkAngularDCHGamma a m₁ m₂ * u +
          ngkAngularDCHDelta a m₁ lam) / ((u - 1) ^ 3 * (u + 1) ^ 3) * Hval) := by
    have hI : ddH * (Complex.I * (1 - u ^ 2)) * (Complex.I * (1 - u ^ 2)) =
        -ddH * (1 - u ^ 2) ^ 2 := by
      linear_combination ddH * (1 - u ^ 2) ^ 2 * Complex.I_sq
    rw [hI, hpot2, show (u - 1) ^ 3 * (u + 1) ^ 3 = -(1 - u ^ 2) ^ 3 by ring,
      show u ^ 2 - 1 = -(1 - u ^ 2) by ring]
    field_simp [h1u]
    ring
  rw [hfac_eq, hode, mul_zero]

/-- **Angular pullback from DCH (`α = 0`) (`L93`, `L97`, `L182`, `L436`)**: if `H` solves the
complex DCH equation with `α = 0` on a set `U ⊆ ℂ` and `θ ↦ i tan θ` maps an open real
set `T ⊆ ℝ` (where `cos θ ≠ 0`) into `U`, then `θ ↦ H (i tan θ)` solves `IsNGKAngularODESolOn`
on `T`. -/
theorem isNGKAngularODESolOn_of_isDCHODESolOn_zero {a m₁ m₂ : ℝ} {lam : ℂ} {H : ℂ → ℂ}
    {T : Set ℝ} (hT : IsOpen T) {U : Set ℂ}
    (hcos : ∀ θ ∈ T, Real.cos θ ≠ 0)
    (hTU : ∀ θ ∈ T, Complex.I * Complex.tan (θ : ℂ) ∈ U)
    (hH : IsDCHODESolOn 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
      (ngkAngularDCHDelta a m₁ lam) H U) :
    IsNGKAngularODESolOn a m₁ m₂ lam (fun θ : ℝ ↦ H (Complex.I * Complex.tan (θ : ℂ))) T := by
  rw [isNGKAngularODESolOn_iff]
  rw [isDCHODESolOn_iff] at hH
  let u : ℝ → ℂ := fun t ↦ Complex.I * Complex.tan (t : ℂ)
  have hu_deriv : ∀ t ∈ T, HasDerivAt u (Complex.I * (1 - u t ^ 2)) t := fun t ht ↦ by
    have hct : Complex.cos (t : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cos]
      exact Complex.ofReal_ne_zero.mpr (hcos t ht)
    have htan : HasDerivAt (fun s : ℝ ↦ Complex.tan (s : ℂ)) (1 / Complex.cos (t : ℂ) ^ 2) t :=
      (Complex.hasDerivAt_tan hct).comp_ofReal
    refine (htan.const_mul Complex.I).congr_deriv ?_
    dsimp [u]
    rw [one_sub_I_mul_tan_sq hct]
  have hd_eq : ∀ t ∈ T,
      deriv (fun s : ℝ ↦ H (u s)) t = deriv H (u t) * (Complex.I * (1 - u t ^ 2)) :=
    fun t ht ↦ ((hH (u t) (hTU t ht)).1.hasDerivAt.comp t (hu_deriv t ht)).deriv
  intro θ hθ
  have hct : Complex.cos (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (hcos θ hθ)
  obtain ⟨hdH1, hdH2, hode⟩ := hH (u θ) (hTU θ hθ)
  have hd1 : HasDerivAt (fun s : ℝ ↦ H (u s))
      (deriv H (u θ) * (Complex.I * (1 - u θ ^ 2))) θ :=
    hdH1.hasDerivAt.comp θ (hu_deriv θ hθ)
  have hev : deriv (fun s : ℝ ↦ H (u s)) =ᶠ[𝓝 θ]
      fun s ↦ deriv H (u s) * (Complex.I * (1 - u s ^ 2)) :=
    Filter.eventually_of_mem (hT.mem_nhds hθ) hd_eq
  have hd_derivH : HasDerivAt (fun s : ℝ ↦ deriv H (u s))
      (deriv (deriv H) (u θ) * (Complex.I * (1 - u θ ^ 2))) θ :=
    hdH2.hasDerivAt.comp θ (hu_deriv θ hθ)
  have hd_fac : HasDerivAt (fun s : ℝ ↦ Complex.I * (1 - u s ^ 2))
      (2 * u θ * (1 - u θ ^ 2)) θ := by
    have hsq := ((hu_deriv θ hθ).pow 2).const_sub (1 : ℂ) |>.const_mul Complex.I
    refine hsq.congr_deriv ?_
    linear_combination -2 * u θ * (1 - u θ ^ 2) * Complex.I_sq
  have hprod : HasDerivAt (fun s ↦ deriv H (u s) * (Complex.I * (1 - u s ^ 2)))
      (deriv (deriv H) (u θ) * (Complex.I * (1 - u θ ^ 2)) * (Complex.I * (1 - u θ ^ 2)) +
        deriv H (u θ) * (2 * u θ * (1 - u θ ^ 2))) θ :=
    hd_derivH.mul hd_fac
  have hd2 : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ H (u s))) θ :=
    hprod.differentiableAt.congr_of_eventuallyEq hev
  refine ⟨hd1.differentiableAt, hd2, ?_⟩
  rw [hev.deriv_eq, hprod.deriv]
  push_cast
  exact angular_dch_algebra hct _ _ _ hode

private lemma isOpen_angularStrip : IsOpen {θ : ℂ | |θ.re| < Real.pi / 4} :=
  isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_re)

private lemma cos_ne_zero_of_abs_re_lt_pi_div_four {θ : ℂ} (hθ : |θ.re| < Real.pi / 4) :
    Complex.cos θ ≠ 0 := by
  have h1 : -(Real.pi / 2) < θ.re := by linarith [(abs_lt.mp hθ).1, Real.pi_pos]
  have h2 : θ.re ≤ Real.pi / 2 := by linarith [(abs_lt.mp hθ).2, Real.pi_pos]
  have h0 : θ ≠ (Real.pi / 2 : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.ofReal_re] at hre
    linarith [(abs_lt.mp hθ).2, Real.pi_pos]
  exact Complex.cos_ne_zero_of_arctan_bounds h0 h1 h2

private lemma I_mul_tan_mem_ball_of_abs_re_lt {θ : ℂ} (hθ : |θ.re| < Real.pi / 4) :
    Complex.I * Complex.tan θ ∈ Metric.ball (0 : ℂ) 1 := by
  have hcos : Complex.cos θ ≠ 0 := cos_ne_zero_of_abs_re_lt_pi_div_four hθ
  let w : ℂ := Complex.exp (2 * θ * Complex.I)
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [Complex.exp_re]
    have him : (2 * θ * Complex.I).im = 2 * θ.re := by simp [Complex.mul_im]
    rw [him]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h := abs_lt.mp hθ
    exact ⟨by linarith, by linarith⟩
  have hw1 : w + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hw_sq : w = (Complex.cos θ + Complex.sin θ * Complex.I) ^ 2 := by
    dsimp [w]
    rw [← Complex.exp_mul_I, ← Complex.exp_nat_mul]
    congr 1; ring
  have htan : Complex.I * Complex.tan θ = (w - 1) / (w + 1) := by
    rw [Complex.tan_eq_sin_div_cos, mul_div_assoc', div_eq_div_iff hcos hw1, hw_sq]
    have hw_plus : (Complex.cos θ + Complex.sin θ * Complex.I) ^ 2 + 1 =
        2 * Complex.cos θ * (Complex.cos θ + Complex.sin θ * Complex.I) := by
      linear_combination -(Complex.sin_sq_add_cos_sq θ) + Complex.sin θ ^ 2 * Complex.I_sq
    have hw_minus : (Complex.cos θ + Complex.sin θ * Complex.I) ^ 2 - 1 =
        2 * Complex.I * Complex.sin θ * (Complex.cos θ + Complex.sin θ * Complex.I) := by
      linear_combination Complex.sin_sq_add_cos_sq θ - Complex.sin θ ^ 2 * Complex.I_sq
    rw [hw_plus, hw_minus]
    ring
  have hsq_lt : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, sub_zero, add_zero]
    linarith
  have hnorm_lt : ‖w - 1‖ < ‖w + 1‖ := by nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
  rw [Metric.mem_ball, dist_zero_right, htan, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hw1)).mpr hnorm_lt

private lemma neg_I_mul_mem_arctanSlitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -Complex.I * z ∈ Complex.arctanSlitPlane := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Complex.mem_arctanSlitPlane_iff]
  right
  calc |(-Complex.I * z).im| ≤ ‖-Complex.I * z‖ := Complex.abs_im_le_norm _
    _ = ‖z‖ := by simp
    _ < 1 := hz

private lemma abs_re_arctan_neg_I_mul_lt {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    |(Complex.arctan (-Complex.I * z)).re| < Real.pi / 4 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h1z : 1 - z ≠ 0 := fun h ↦ by
    have : z = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hz
    exact lt_irrefl 1 hz
  have hq_eq : (1 + (-Complex.I * z) * Complex.I) / (1 - (-Complex.I * z) * Complex.I) =
      (1 + z) / (1 - z) := by
    have hi : (-Complex.I * z) * Complex.I = z := by
      linear_combination -z * Complex.I_sq
    rw [hi]
  have hq_re : 0 < ((1 + z) / (1 - z)).re := by
    rw [Complex.div_re, ← add_div]
    have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re,
        Complex.one_im]
      ring
    rw [hnum]
    exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr h1z)
  have harg : |((1 + z) / (1 - z)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re)
  have hre : (Complex.arctan (-Complex.I * z)).re = ((1 + z) / (1 - z)).arg / 2 := by
    rw [Complex.arctan, hq_eq, Complex.log]
    simp only [neg_div, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re, Complex.I_re,
      zero_div, neg_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.I_im,
      mul_one, Complex.ofReal_im, mul_zero, add_zero, zero_mul, sub_zero, Complex.neg_im,
      Complex.div_ofNat_im, Complex.add_im, zero_add]
    ring
  rw [hre, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith

private lemma arctan_neg_I_mul_tan {θ : ℂ} (hθ : |θ.re| < Real.pi / 4) :
    Complex.arctan (-Complex.I * (Complex.I * Complex.tan θ)) = θ := by
  have hi : -Complex.I * (Complex.I * Complex.tan θ) = Complex.tan θ := by
    linear_combination -Complex.tan θ * Complex.I_sq
  rw [hi]
  refine Complex.arctan_tan ?_ ?_ ?_
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.ofReal_re] at this
    linarith [(abs_lt.mp hθ).2, Real.pi_pos]
  · linarith [(abs_lt.mp hθ).1, Real.pi_pos]
  · linarith [(abs_lt.mp hθ).2, Real.pi_pos]

private lemma I_mul_tan_arctan_neg_I_mul {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.I * Complex.tan (Complex.arctan (-Complex.I * z)) = z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hne1 : -Complex.I * z ≠ Complex.I := fun h ↦ by
    have := congrArg norm h
    simp [norm_neg, Complex.norm_I] at this
    linarith
  have hne2 : -Complex.I * z ≠ -Complex.I := fun h ↦ by
    have := congrArg norm h
    simp [norm_neg, Complex.norm_I] at this
    linarith
  rw [Complex.tan_arctan hne1 hne2]
  linear_combination -z * Complex.I_sq

/-- Forward complex pullback from DCH (`α = 0`) on `Metric.ball 0 1` to the NGK angular ODE on
the vertical strip `{θ : ℂ | |θ.re| < π / 4}`. -/
theorem isNGKAngularComplexODESolOn_of_isDCHODESolOn_zero {a m₁ m₂ : ℝ} {lam : ℂ} {H : ℂ → ℂ}
    (hH : IsDCHODESolOn 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
      (ngkAngularDCHDelta a m₁ lam) H (Metric.ball 0 1)) :
    IsNGKAngularComplexODESolOn a m₁ m₂ lam
      (fun θ : ℂ ↦ H (Complex.I * Complex.tan θ)) {θ : ℂ | |θ.re| < Real.pi / 4} := by
  rw [isNGKAngularComplexODESolOn_iff]
  rw [isDCHODESolOn_iff] at hH
  let u : ℂ → ℂ := fun θ ↦ Complex.I * Complex.tan θ
  have hu_deriv : ∀ θ ∈ {θ : ℂ | |θ.re| < Real.pi / 4},
      HasDerivAt u (Complex.I * (1 - u θ ^ 2)) θ := fun θ hθ ↦ by
    have hct := cos_ne_zero_of_abs_re_lt_pi_div_four hθ
    refine ((Complex.hasDerivAt_tan hct).const_mul Complex.I).congr_deriv ?_
    dsimp [u]
    rw [one_sub_I_mul_tan_sq hct]
  have hd_eq : ∀ θ ∈ {θ : ℂ | |θ.re| < Real.pi / 4},
      deriv (fun w ↦ H (u w)) θ = deriv H (u θ) * (Complex.I * (1 - u θ ^ 2)) :=
    fun θ hθ ↦ ((hH (u θ) (I_mul_tan_mem_ball_of_abs_re_lt hθ)).1.hasDerivAt.comp θ
      (hu_deriv θ hθ)).deriv
  intro θ hθ
  have hct := cos_ne_zero_of_abs_re_lt_pi_div_four hθ
  obtain ⟨hdH1, hdH2, hode⟩ := hH (u θ) (I_mul_tan_mem_ball_of_abs_re_lt hθ)
  have hd1 : HasDerivAt (fun w ↦ H (u w)) (deriv H (u θ) * (Complex.I * (1 - u θ ^ 2))) θ :=
    hdH1.hasDerivAt.comp θ (hu_deriv θ hθ)
  have hev : deriv (fun w ↦ H (u w)) =ᶠ[𝓝 θ]
      fun w ↦ deriv H (u w) * (Complex.I * (1 - u w ^ 2)) :=
    Filter.eventually_of_mem (isOpen_angularStrip.mem_nhds hθ) hd_eq
  have hd_derivH : HasDerivAt (fun w ↦ deriv H (u w))
      (deriv (deriv H) (u θ) * (Complex.I * (1 - u θ ^ 2))) θ :=
    hdH2.hasDerivAt.comp θ (hu_deriv θ hθ)
  have hd_fac : HasDerivAt (fun w ↦ Complex.I * (1 - u w ^ 2)) (2 * u θ * (1 - u θ ^ 2)) θ := by
    have hsq := ((hu_deriv θ hθ).pow 2).const_sub (1 : ℂ) |>.const_mul Complex.I
    refine hsq.congr_deriv ?_
    linear_combination -2 * u θ * (1 - u θ ^ 2) * Complex.I_sq
  have hprod : HasDerivAt (fun w ↦ deriv H (u w) * (Complex.I * (1 - u w ^ 2)))
      (deriv (deriv H) (u θ) * (Complex.I * (1 - u θ ^ 2)) * (Complex.I * (1 - u θ ^ 2)) +
        deriv H (u θ) * (2 * u θ * (1 - u θ ^ 2))) θ :=
    hd_derivH.mul hd_fac
  have hd2 : DifferentiableAt ℂ (deriv (fun w ↦ H (u w))) θ :=
    hprod.differentiableAt.congr_of_eventuallyEq hev
  refine ⟨hd1.differentiableAt, hd2, ?_⟩
  rw [hev.deriv_eq, hprod.deriv]
  exact angular_dch_algebra hct _ _ _ hode

/-- **Complex angular to DCH (`α = 0`) transform on `Metric.ball 0 1`**: if `S : ℂ → ℂ` solves the
complex NGK angular ODE on a domain `W` containing `{θ : ℂ | |θ.re| < π / 4}`, then
`z ↦ S (arctan (-i z))` solves `IsDCHODESolOn 0` on `Metric.ball 0 1`. -/
theorem isDCHODESolOn_zero_of_isNGKAngularComplexODESolOn {a m₁ m₂ : ℝ} {lam : ℂ}
    {S : ℂ → ℂ} {W : Set ℂ} (hW : {θ : ℂ | |θ.re| < Real.pi / 4} ⊆ W)
    (hS : IsNGKAngularComplexODESolOn a m₁ m₂ lam S W) :
    IsDCHODESolOn 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
      (ngkAngularDCHDelta a m₁ lam) (fun z : ℂ ↦ S (Complex.arctan (-Complex.I * z)))
      (Metric.ball 0 1) := by
  have hS' := (isNGKAngularComplexODESolOn_iff a m₁ m₂ lam S _).mp (hS.mono hW)
  rw [isDCHODESolOn_iff]
  let φ : ℂ → ℂ := fun z ↦ Complex.arctan (-Complex.I * z)
  have hφ_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, |((φ z).re)| < Real.pi / 4 := fun z hz ↦
    abs_re_arctan_neg_I_mul_lt hz
  have hφ_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt φ (-Complex.I / (1 - z ^ 2)) z := by
    intro z hz
    have hslit := neg_I_mul_mem_arctanSlitPlane hz
    have hd_in : HasDerivAt (fun w : ℂ ↦ -Complex.I * w) (-Complex.I) z := by
      simpa using (hasDerivAt_id z).const_mul (-Complex.I)
    have hcomp := (Complex.hasDerivAt_arctan_of_mem_arctanSlitPlane hslit).comp z hd_in
    refine hcomp.congr_deriv ?_
    have hsq : 1 + (-Complex.I * z) ^ 2 = 1 - z ^ 2 := by
      linear_combination z ^ 2 * Complex.I_sq
    rw [hsq]
    ring
  have hd_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun w ↦ S (φ w)) z = deriv S (φ z) * (-Complex.I / (1 - z ^ 2)) := fun z hz ↦
    ((hS' (φ z) (hφ_mem z hz)).1.hasDerivAt.comp z (hφ_deriv z hz)).deriv
  intro z hz
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz_ne1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz_norm
  have hz_ne_neg1 : z ≠ -1 := fun h ↦ by subst h; norm_num at hz_norm
  have h1z : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = -(z - 1) * (z + 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hz_ne1))
      (fun h ↦ hz_ne_neg1 (eq_neg_of_add_eq_zero_left h))
  obtain ⟨hdS1, hdS2, hode⟩ := hS' (φ z) (hφ_mem z hz)
  have hd1 : HasDerivAt (fun w ↦ S (φ w)) (deriv S (φ z) * (-Complex.I / (1 - z ^ 2))) z :=
    hdS1.hasDerivAt.comp z (hφ_deriv z hz)
  have hev : deriv (fun w ↦ S (φ w)) =ᶠ[𝓝 z]
      fun w ↦ deriv S (φ w) * (-Complex.I / (1 - w ^ 2)) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hd_eq
  have hd_derivS : HasDerivAt (fun w ↦ deriv S (φ w))
      (deriv (deriv S) (φ z) * (-Complex.I / (1 - z ^ 2))) z :=
    hdS2.hasDerivAt.comp z (hφ_deriv z hz)
  have hd_fac : HasDerivAt (fun w ↦ -Complex.I / (1 - w ^ 2))
      (-(2 * Complex.I * z) / (1 - z ^ 2) ^ 2) z := by
    have hpoly : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
      simpa using ((hasDerivAt_pow 2 z).const_sub (1 : ℂ))
    refine ((hasDerivAt_const z (-Complex.I)).div hpoly h1z).congr_deriv ?_
    ring
  have hprod : HasDerivAt (fun w ↦ deriv S (φ w) * (-Complex.I / (1 - w ^ 2)))
      (deriv (deriv S) (φ z) * (-Complex.I / (1 - z ^ 2)) * (-Complex.I / (1 - z ^ 2)) +
        deriv S (φ z) * (-(2 * Complex.I * z) / (1 - z ^ 2) ^ 2)) z :=
    hd_derivS.mul hd_fac
  have hd2 : DifferentiableAt ℂ (deriv (fun w ↦ S (φ w))) z :=
    hprod.differentiableAt.congr_of_eventuallyEq hev
  refine ⟨hd1.differentiableAt, hd2, ?_⟩
  have hd1' : deriv (fun w ↦ S (Complex.arctan (-Complex.I * w))) z =
      deriv S (φ z) * (-Complex.I / (1 - z ^ 2)) := hd_eq z hz
  rw [hev.deriv_eq, hprod.deriv, hd1']
  have hp1 : (2 * z ^ 5 - 0 * z ^ 4 - 4 * z ^ 3 + 2 * z + 0) / ((z - 1) ^ 3 * (z + 1) ^ 3) =
      2 * z / (z ^ 2 - 1) := by
    rw [zero_mul, sub_zero, add_zero]
    exact dch_alpha_zero_p1_eq hz_ne1 hz_ne_neg1
  rw [hp1]
  simp only [mul_zero, add_zero]
  have hcos : Complex.cos (φ z) ≠ 0 := cos_ne_zero_of_abs_re_lt_pi_div_four (hφ_mem z hz)
  have hu : Complex.I * Complex.tan (φ z) = z := I_mul_tan_arctan_neg_I_mul hz
  have hpot := angular_potential_of_tan a m₁ m₂ lam hcos
  dsimp only at hpot
  rw [hu] at hpot
  have hcos_sq : Complex.cos (φ z) ^ 2 * (1 - z ^ 2) = 1 := by
    have hcs : Complex.cos (φ z) ^ 2 * (1 - (Complex.I * Complex.tan (φ z)) ^ 2) = 1 := by
      rw [one_sub_I_mul_tan_sq hcos, mul_one_div_cancel (pow_ne_zero 2 hcos)]
    rwa [hu] at hcs
  have hpot2 : (ngkAngularDCHBeta a m₂ lam * z ^ 2 + ngkAngularDCHGamma a m₁ m₂ * z +
      ngkAngularDCHDelta a m₁ lam) =
      (lam - (a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos (φ z) +
        (m₂ : ℂ) * Complex.sin (φ z)) ^ 2) * (1 - z ^ 2) := by
    calc ngkAngularDCHBeta a m₂ lam * z ^ 2 + ngkAngularDCHGamma a m₁ m₂ * z +
          ngkAngularDCHDelta a m₁ lam
        = (ngkAngularDCHBeta a m₂ lam * z ^ 2 + ngkAngularDCHGamma a m₁ m₂ * z +
            ngkAngularDCHDelta a m₁ lam) * (Complex.cos (φ z) ^ 2 * (1 - z ^ 2)) := by
              rw [hcos_sq, mul_one]
      _ = ((ngkAngularDCHBeta a m₂ lam * z ^ 2 + ngkAngularDCHGamma a m₁ m₂ * z +
            ngkAngularDCHDelta a m₁ lam) * Complex.cos (φ z) ^ 2) * (1 - z ^ 2) := by ring
      _ = _ := by rw [hpot]
  have hcomb :
      (deriv (deriv S) (φ z) * (-Complex.I / (1 - z ^ 2)) * (-Complex.I / (1 - z ^ 2)) +
          deriv S (φ z) * (-(2 * Complex.I * z) / (1 - z ^ 2) ^ 2)) +
        2 * z / (z ^ 2 - 1) * (deriv S (φ z) * (-Complex.I / (1 - z ^ 2))) +
        (ngkAngularDCHBeta a m₂ lam * z ^ 2 + ngkAngularDCHGamma a m₁ m₂ * z +
          ngkAngularDCHDelta a m₁ lam) / ((z - 1) ^ 3 * (z + 1) ^ 3) * S (φ z) =
      -((1 - z ^ 2) ^ 2)⁻¹ *
        (deriv (deriv S) (φ z) -
          ((a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos (φ z) +
            (m₂ : ℂ) * Complex.sin (φ z)) ^ 2 - lam) * S (φ z)) := by
    have hI : deriv (deriv S) (φ z) * (-Complex.I / (1 - z ^ 2)) *
        (-Complex.I / (1 - z ^ 2)) = -deriv (deriv S) (φ z) / (1 - z ^ 2) ^ 2 := by
      field_simp [h1z]
      linear_combination deriv (deriv S) (φ z) * Complex.I_sq
    rw [hI, hpot2, show (z - 1) ^ 3 * (z + 1) ^ 3 = -(1 - z ^ 2) ^ 3 by ring,
      show z ^ 2 - 1 = -(1 - z ^ 2) by ring]
    field_simp [h1z]
    ring
  change (deriv (deriv S) (φ z) * (-Complex.I / (1 - z ^ 2)) * (-Complex.I / (1 - z ^ 2)) +
        deriv S (φ z) * (-(2 * Complex.I * z) / (1 - z ^ 2) ^ 2)) +
      2 * z / (z ^ 2 - 1) * (deriv S (φ z) * (-Complex.I / (1 - z ^ 2))) +
      (ngkAngularDCHBeta a m₂ lam * z ^ 2 + ngkAngularDCHGamma a m₁ m₂ * z +
        ngkAngularDCHDelta a m₁ lam) / ((z - 1) ^ 3 * (z + 1) ^ 3) * S (φ z) = 0
  rw [hcomb, hode, mul_zero]

/-- **Complex angular ↔ DCH (`α = 0`) equivalence**: `S` solves the complex NGK angular ODE on
the strip `{θ : ℂ | |θ.re| < π / 4}` if and only if `z ↦ S (arctan (-i z))` solves
`IsDCHODESolOn 0` on `Metric.ball 0 1`. -/
theorem isNGKAngularComplexODESolOn_iff_isDCHODESolOn_zero (a m₁ m₂ : ℝ) (lam : ℂ)
    (S : ℂ → ℂ) :
    IsNGKAngularComplexODESolOn a m₁ m₂ lam S {θ : ℂ | |θ.re| < Real.pi / 4} ↔
      IsDCHODESolOn 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
        (ngkAngularDCHDelta a m₁ lam) (fun z : ℂ ↦ S (Complex.arctan (-Complex.I * z)))
        (Metric.ball 0 1) := by
  refine ⟨fun hS ↦ isDCHODESolOn_zero_of_isNGKAngularComplexODESolOn Subset.rfl hS, fun hH ↦ ?_⟩
  have hcomp := isNGKAngularComplexODESolOn_of_isDCHODESolOn_zero hH
  rw [isNGKAngularComplexODESolOn_def] at hcomp ⊢
  refine hcomp.congr isOpen_angularStrip fun θ hθ ↦ ?_
  rw [arctan_neg_I_mul_tan hθ]

/-- Local DCH power-series solution to the NGK angular ODE for `θ ∈ (-π / 4, π / 4)` (`L182`,
`L436`). -/
noncomputable def ngkAngularLocalDCHSol (a m₁ m₂ : ℝ) (lam b₀ b₁ : ℂ) (θ : ℝ) : ℂ :=
  (dchSeries 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
    (ngkAngularDCHDelta a m₁ lam) b₀ b₁).evalSeries (Complex.I * Complex.tan (θ : ℂ))

/-- Definitional unfolding of `ngkAngularLocalDCHSol`. -/
theorem ngkAngularLocalDCHSol_def (a m₁ m₂ : ℝ) (lam b₀ b₁ : ℂ) (θ : ℝ) :
    ngkAngularLocalDCHSol a m₁ m₂ lam b₀ b₁ θ =
      (dchSeries 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
        (ngkAngularDCHDelta a m₁ lam) b₀ b₁).evalSeries (Complex.I * Complex.tan (θ : ℂ)) := by
  rfl

/-- `ngkAngularLocalDCHSol` solves `IsNGKAngularODESolOn` on `Set.Ioo (-Real.pi / 4) (Real.pi / 4)`.
-/
theorem isNGKAngularODESolOn_ngkAngularLocalDCHSol (a m₁ m₂ : ℝ) (lam b₀ b₁ : ℂ) :
    IsNGKAngularODESolOn a m₁ m₂ lam (ngkAngularLocalDCHSol a m₁ m₂ lam b₀ b₁)
      (Set.Ioo (-Real.pi / 4) (Real.pi / 4)) := by
  have hstrip : ∀ θ ∈ Set.Ioo (-Real.pi / 4) (Real.pi / 4),
      |(θ : ℂ).re| < Real.pi / 4 := fun θ hθ ↦ by
    rw [Complex.ofReal_re, abs_lt]
    exact ⟨by linarith [hθ.1], hθ.2⟩
  have hcos : ∀ θ ∈ Set.Ioo (-Real.pi / 4) (Real.pi / 4), Real.cos θ ≠ 0 := fun θ hθ ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩).ne'
  have hball : ∀ θ ∈ Set.Ioo (-Real.pi / 4) (Real.pi / 4),
      Complex.I * Complex.tan (θ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun θ hθ ↦
    I_mul_tan_mem_ball_of_abs_re_lt (hstrip θ hθ)
  have hsol := isNGKAngularODESolOn_of_isDCHODESolOn_zero (a := a) (m₁ := m₁) (m₂ := m₂)
    (lam := lam) isOpen_Ioo hcos hball
    (dchSeries_evalSeries_isDCHODESolOn 0 (ngkAngularDCHBeta a m₂ lam)
      (ngkAngularDCHGamma a m₁ m₂) (ngkAngularDCHDelta a m₁ lam) b₀ b₁)
  have heq : (fun θ : ℝ ↦
      (dchSeries 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
        (ngkAngularDCHDelta a m₁ lam) b₀ b₁).evalSeries (Complex.I * Complex.tan (θ : ℂ))) =
      ngkAngularLocalDCHSol a m₁ m₂ lam b₀ b₁ :=
    funext fun θ ↦ (ngkAngularLocalDCHSol_def a m₁ m₂ lam b₀ b₁ θ).symm
  rwa [heq] at hsol

end AngularTransforms

/-! ### 2. DCH/DDCH Singularity Structure, Recurrence, and Radius Theorems -/

section SingularityAndRadius

/-- Partial fraction identity for the DCH first-derivative rational coefficient (`L112`, `L270`,
`L291`): away from `u = ±1`,
`(2u⁵ - αu⁴ - 4u³ + 2u + α) / ((u - 1)³(u + 1)³) = 2u/(u² - 1) - α(u² + 1)/(u² - 1)²`. -/
theorem dch_p1_eq_partial_fraction {𝕜 : Type*} [Field 𝕜] (α : 𝕜) {u : 𝕜}
    (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    (2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) / ((u - 1) ^ 3 * (u + 1) ^ 3) =
      2 * u / (u ^ 2 - 1) - α * (u ^ 2 + 1) / (u ^ 2 - 1) ^ 2 := by
  have h1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
  have hu21 : u ^ 2 - 1 ≠ 0 := by
    rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring]
    exact mul_ne_zero h1 h2
  have hden : (u - 1) ^ 3 * (u + 1) ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 h1) (pow_ne_zero 3 h2)
  field_simp [hu21, hden]
  ring

private lemma eventually_ne_pm_one_at_one :
    ∀ᶠ u : ℂ in 𝓝[≠] (1 : ℂ), u ≠ 1 ∧ u ≠ -1 := by
  have h1 : ∀ᶠ u : ℂ in 𝓝[≠] (1 : ℂ), u ≠ 1 := self_mem_nhdsWithin
  have h2 : ∀ᶠ u : ℂ in 𝓝[≠] (1 : ℂ), u ≠ -1 :=
    nhdsWithin_le_nhds ((isOpen_ne (x := (-1 : ℂ))).mem_nhds (by norm_num : (1 : ℂ) ≠ -1))
  exact h1.and h2

private lemma eventually_ne_pm_one_at_neg_one :
    ∀ᶠ u : ℂ in 𝓝[≠] (-1 : ℂ), u ≠ 1 ∧ u ≠ -1 := by
  have h1 : ∀ᶠ u : ℂ in 𝓝[≠] (-1 : ℂ), u ≠ 1 :=
    nhdsWithin_le_nhds ((isOpen_ne (x := (1 : ℂ))).mem_nhds (by norm_num : (-1 : ℂ) ≠ 1))
  have h2 : ∀ᶠ u : ℂ in 𝓝[≠] (-1 : ℂ), u ≠ -1 := self_mem_nhdsWithin
  exact h1.and h2

/-- Poincaré rank-1 irregular singularity limits for the DCH equation at `u = 1` (`L112`):
`(u - 1)² p₁(u) → -α / 2`, `(u - 1)³ p₀(u) → (β + γ + 2α + δ) / 8`, and
`(u - 1)⁴ p₀(u) → 0` as `u → 1` (`u ≠ 1`). -/
theorem dch_poincare_rank_one_at_one (α β γ δ : ℂ) :
    Tendsto (fun u : ℂ ↦
        (u - 1) ^ 2 * ((2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) /
          ((u - 1) ^ 3 * (u + 1) ^ 3))) (𝓝[≠] 1) (𝓝 (-α / 2)) ∧
      Tendsto (fun u : ℂ ↦
        (u - 1) ^ 3 * ((β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3)))
        (𝓝[≠] 1) (𝓝 ((β + γ + 2 * α + δ) / 8)) ∧
      Tendsto (fun u : ℂ ↦
        (u - 1) ^ 4 * ((β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3)))
        (𝓝[≠] 1) (𝓝 0) := by
  have hid : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun u : ℂ ↦ 2 * u * (u - 1) / (u + 1) - α * (u ^ 2 + 1) / (u + 1) ^ 2)
      (𝓝[≠] (1 : ℂ)) (𝓝 (-α / 2)) := by
    have hcont : Tendsto (fun u : ℂ ↦ 2 * u * (u - 1) / (u + 1) - α * (u ^ 2 + 1) / (u + 1) ^ 2)
        (𝓝[≠] (1 : ℂ))
        (𝓝 (2 * 1 * (1 - 1) / (1 + 1) - α * (1 ^ 2 + 1) / (1 + 1) ^ 2)) :=
      (((tendsto_const_nhds.mul hid).mul (hid.sub tendsto_const_nhds)).div
        (hid.add tendsto_const_nhds) (by norm_num)).sub
        (((tendsto_const_nhds.mul ((hid.pow 2).add tendsto_const_nhds))).div
          ((hid.add tendsto_const_nhds).pow 2) (by norm_num))
    convert hcont using 2
    ring
  have hlim2 : Tendsto (fun u : ℂ ↦ (β * u ^ 2 + (γ + 2 * α) * u + δ) / (u + 1) ^ 3)
      (𝓝[≠] (1 : ℂ)) (𝓝 ((β + γ + 2 * α + δ) / 8)) := by
    have hcont : Tendsto (fun u : ℂ ↦ (β * u ^ 2 + (γ + 2 * α) * u + δ) / (u + 1) ^ 3)
        (𝓝[≠] (1 : ℂ)) (𝓝 ((β * 1 ^ 2 + (γ + 2 * α) * 1 + δ) / (1 + 1) ^ 3)) :=
      (((tendsto_const_nhds.mul (hid.pow 2)).add (tendsto_const_nhds.mul hid)).add
        tendsto_const_nhds).div ((hid.add tendsto_const_nhds).pow 3) (by norm_num)
    convert hcont using 2
    ring
  have hlim3 : Tendsto (fun u : ℂ ↦ (u - 1) * ((β * u ^ 2 + (γ + 2 * α) * u + δ) / (u + 1) ^ 3))
      (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    simpa using (hid.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul hlim2
  refine ⟨hlim1.congr' ?_, hlim2.congr' ?_, hlim3.congr' ?_⟩
  · filter_upwards [eventually_ne_pm_one_at_one] with u ⟨hu1, hu2⟩
    have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
    field_simp [sub_ne_zero.mpr hu1, h2]; ring
  · filter_upwards [eventually_ne_pm_one_at_one] with u ⟨hu1, hu2⟩
    have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
    field_simp [sub_ne_zero.mpr hu1, h2]
  · filter_upwards [eventually_ne_pm_one_at_one] with u ⟨hu1, hu2⟩
    have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
    field_simp [sub_ne_zero.mpr hu1, h2]

/-- Poincaré rank-1 irregular singularity limits for the DCH equation at `u = -1` (`L112`):
`(u + 1)² p₁(u) → -α / 2`, `(u + 1)³ p₀(u) → (γ + 2α - β - δ) / 8`, and
`(u + 1)⁴ p₀(u) → 0` as `u → -1` (`u ≠ -1`). -/
theorem dch_poincare_rank_one_at_neg_one (α β γ δ : ℂ) :
    Tendsto (fun u : ℂ ↦
        (u + 1) ^ 2 * ((2 * u ^ 5 - α * u ^ 4 - 4 * u ^ 3 + 2 * u + α) /
          ((u - 1) ^ 3 * (u + 1) ^ 3))) (𝓝[≠] (-1)) (𝓝 (-α / 2)) ∧
      Tendsto (fun u : ℂ ↦
        (u + 1) ^ 3 * ((β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3)))
        (𝓝[≠] (-1)) (𝓝 ((γ + 2 * α - β - δ) / 8)) ∧
      Tendsto (fun u : ℂ ↦
        (u + 1) ^ 4 * ((β * u ^ 2 + (γ + 2 * α) * u + δ) / ((u - 1) ^ 3 * (u + 1) ^ 3)))
        (𝓝[≠] (-1)) (𝓝 0) := by
  have hid : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] (-1 : ℂ)) (𝓝 (-1)) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun u : ℂ ↦ 2 * u * (u + 1) / (u - 1) - α * (u ^ 2 + 1) / (u - 1) ^ 2)
      (𝓝[≠] (-1 : ℂ)) (𝓝 (-α / 2)) := by
    have hcont : Tendsto (fun u : ℂ ↦ 2 * u * (u + 1) / (u - 1) - α * (u ^ 2 + 1) / (u - 1) ^ 2)
        (𝓝[≠] (-1 : ℂ))
        (𝓝 (2 * (-1) * (-1 + 1) / (-1 - 1) - α * ((-1) ^ 2 + 1) / (-1 - 1) ^ 2)) :=
      (((tendsto_const_nhds.mul hid).mul (hid.add tendsto_const_nhds)).div
        (hid.sub tendsto_const_nhds) (by norm_num)).sub
        (((tendsto_const_nhds.mul ((hid.pow 2).add tendsto_const_nhds))).div
          ((hid.sub tendsto_const_nhds).pow 2) (by norm_num))
    convert hcont using 2
    ring
  have hlim2 : Tendsto (fun u : ℂ ↦ (β * u ^ 2 + (γ + 2 * α) * u + δ) / (u - 1) ^ 3)
      (𝓝[≠] (-1 : ℂ)) (𝓝 ((γ + 2 * α - β - δ) / 8)) := by
    have hcont : Tendsto (fun u : ℂ ↦ (β * u ^ 2 + (γ + 2 * α) * u + δ) / (u - 1) ^ 3)
        (𝓝[≠] (-1 : ℂ)) (𝓝 ((β * (-1) ^ 2 + (γ + 2 * α) * (-1) + δ) / (-1 - 1) ^ 3)) :=
      (((tendsto_const_nhds.mul (hid.pow 2)).add (tendsto_const_nhds.mul hid)).add
        tendsto_const_nhds).div ((hid.sub tendsto_const_nhds).pow 3) (by norm_num)
    convert hcont using 2
    ring
  have hlim3 : Tendsto (fun u : ℂ ↦ (u + 1) * ((β * u ^ 2 + (γ + 2 * α) * u + δ) / (u - 1) ^ 3))
      (𝓝[≠] (-1 : ℂ)) (𝓝 0) := by
    simpa using (hid.add (tendsto_const_nhds (x := (1 : ℂ)))).mul hlim2
  refine ⟨hlim1.congr' ?_, hlim2.congr' ?_, hlim3.congr' ?_⟩
  · filter_upwards [eventually_ne_pm_one_at_neg_one] with u ⟨hu1, hu2⟩
    have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
    field_simp [sub_ne_zero.mpr hu1, h2]; ring
  · filter_upwards [eventually_ne_pm_one_at_neg_one] with u ⟨hu1, hu2⟩
    have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
    field_simp [sub_ne_zero.mpr hu1, h2]
  · filter_upwards [eventually_ne_pm_one_at_neg_one] with u ⟨hu1, hu2⟩
    have h2 : u + 1 ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_left h)
    field_simp [sub_ne_zero.mpr hu1, h2]

private lemma eventually_Ioo_nhdsLT_one : ∀ᶠ u : ℝ in 𝓝[<] (1 : ℝ), u ∈ Set.Ioo (-1 : ℝ) 1 :=
  Filter.eventually_and.mpr
    ⟨nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 1)),
      self_mem_nhdsWithin⟩

private lemma eventually_Ioo_nhdsGT_neg_one :
    ∀ᶠ u : ℝ in 𝓝[>] (-1 : ℝ), u ∈ Set.Ioo (-1 : ℝ) 1 :=
  Filter.eventually_and.mpr
    ⟨self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 1))⟩

private lemma tendsto_one_sub_rpow_third_mul_artanh :
    Tendsto (fun u : ℝ ↦ (1 - u) ^ (1 / 3 : ℝ) * Real.artanh u) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h1u : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 (1 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (continuous_id.continuousAt (x := (1 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
      exact sub_pos.mpr hu
  have hlog : Tendsto (fun u : ℝ ↦ (1 - u) ^ (1 / 3 : ℝ) * Real.log (1 - u))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hr := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 3)).comp h1u
    refine hr.congr fun u ↦ mul_comm _ _
  have h1pu : Tendsto (fun u : ℝ ↦ (1 - u) ^ (1 / 3 : ℝ) * Real.log (1 + u))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hlim_pow : Tendsto (fun u : ℝ ↦ (1 - u) ^ (1 / 3 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (1 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      rw [← h0]
      exact (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (by norm_num)).tendsto.comp
        (h1u.mono_right nhdsWithin_le_nhds)
    have hlim_log : Tendsto (fun u : ℝ ↦ Real.log (1 + u)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.log 2)) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ Real.log (1 + u)) 1 :=
        (Real.continuousAt_log (by norm_num : (1 + 1 : ℝ) ≠ 0)).comp
          (continuous_const.add continuous_id).continuousAt
      have hlim : Tendsto (fun u : ℝ ↦ Real.log (1 + u)) (𝓝 (1 : ℝ)) (𝓝 (Real.log 2)) := by
        simpa [one_add_one_eq_two] using hcont.tendsto
      exact hlim.mono_left nhdsWithin_le_nhds
    simpa using hlim_pow.mul hlim_log
  have hdiff : Tendsto (fun u : ℝ ↦
      (1 / 2 : ℝ) * ((1 - u) ^ (1 / 3 : ℝ) * Real.log (1 + u)) -
        (1 / 2 : ℝ) * ((1 - u) ^ (1 / 3 : ℝ) * Real.log (1 - u))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h1pu).sub
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog)
  refine hdiff.congr' ?_
  filter_upwards [eventually_Ioo_nhdsLT_one] with u hu
  rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hu),
    Real.log_div (by linarith [hu.1]) (by linarith [hu.2])]
  ring

private lemma tendsto_one_sub_mul_artanh_pow {k : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    Tendsto (fun u : ℝ ↦ (1 - u) * Real.artanh u ^ k) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h1u : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_id.continuousAt (x := (1 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hrpow : ∀ r : ℝ, 0 < r →
      Tendsto (fun u : ℝ ↦ (1 - u) ^ r) (𝓝[<] (1 : ℝ)) (𝓝 0) := fun r hr ↦ by
    have h0 : (0 : ℝ) ^ r = 0 := Real.zero_rpow hr.ne'
    rw [← h0]
    exact (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.comp h1u
  have hcore := tendsto_one_sub_rpow_third_mul_artanh
  have h_eq : ∀ (r : ℝ) (hr : r + (k : ℝ) * (1 / 3 : ℝ) = 1) (u : ℝ), u ∈ Set.Ioo (-1 : ℝ) 1 →
      (1 - u) ^ r * ((1 - u) ^ (1 / 3 : ℝ) * Real.artanh u) ^ k =
        (1 - u) * Real.artanh u ^ k := fun r hr u hu ↦ by
    have hpos : 0 < 1 - u := by linarith [hu.2]
    rw [mul_pow, ← Real.rpow_natCast ((1 - u) ^ (1 / 3 : ℝ)) k,
      ← Real.rpow_mul hpos.le, ← mul_assoc, ← Real.rpow_add hpos, mul_comm (1 / 3 : ℝ) (k : ℝ),
      hr, Real.rpow_one]
  interval_cases k
  · have ht : Tendsto (fun u : ℝ ↦
        (1 - u) ^ (2 / 3 : ℝ) * ((1 - u) ^ (1 / 3 : ℝ) * Real.artanh u) ^ 1)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using (hrpow (2 / 3) (by norm_num)).mul (hcore.pow 1)
    refine ht.congr' ?_
    filter_upwards [eventually_Ioo_nhdsLT_one] with u hu
    exact h_eq (2 / 3) (by norm_num) u hu
  · have ht : Tendsto (fun u : ℝ ↦
        (1 - u) ^ (1 / 3 : ℝ) * ((1 - u) ^ (1 / 3 : ℝ) * Real.artanh u) ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using (hrpow (1 / 3) (by norm_num)).mul (hcore.pow 2)
    refine ht.congr' ?_
    filter_upwards [eventually_Ioo_nhdsLT_one] with u hu
    exact h_eq (1 / 3) (by norm_num) u hu
  · have ht : Tendsto (fun u : ℝ ↦ ((1 - u) ^ (1 / 3 : ℝ) * Real.artanh u) ^ 3)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using hcore.pow 3
    refine ht.congr' ?_
    filter_upwards [eventually_Ioo_nhdsLT_one] with u hu
    simpa using h_eq 0 (by norm_num) u hu

private lemma real_artanh_neg_eq_of_mem {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.artanh (-u) = -Real.artanh u := by
  have hu' : -u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h : (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ := by rw [inv_div]; ring
  rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hu),
    Real.artanh_eq_half_log (Ioo_subset_Icc_self hu'), h, Real.log_inv]
  ring

/-- Irregular rank-1 singularity limits for the DDCH equation (`L308`):
1. `(1 - u) artanh u → 0` as `u → 1⁻` and `(1 + u) artanh u → 0` as `u → -1⁺`.
2. `(u - 1)⁴ p₀,DDCH(u) → 0` as `u → 1⁻` and `(u + 1)⁴ p₀,DDCH(u) → 0` as `u → -1⁺`.
3. `(u - 1)² p₁(0, u) → 0`, `(u - 1) p₁(0, u) → 1` as `u → 1⁻`, and
   `(u + 1)² p₁(0, u) → 0`, `(u + 1) p₁(0, u) → 1` as `u → -1⁺`. -/
theorem ddch_irregular_rank_one_limits (A₁ A₂ A₃ A₄ A₅ A₆ : ℝ) :
    Tendsto (fun u : ℝ ↦ (1 - u) * Real.artanh u) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦ (1 + u) * Real.artanh u) (𝓝[>] (-1)) (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦
        (u - 1) ^ 4 * (((A₁ * u ^ 2 + A₂ * u + A₃) +
          (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u) /
          ((u - 1) ^ 3 * (u + 1) ^ 3))) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦
        (u + 1) ^ 4 * (((A₁ * u ^ 2 + A₂ * u + A₃) +
          (A₄ * (Real.artanh u) ^ 3 + A₅ * (Real.artanh u) ^ 2 + A₆ * Real.artanh u) * u) /
          ((u - 1) ^ 3 * (u + 1) ^ 3))) (𝓝[>] (-1)) (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦
        (u - 1) ^ 2 * ((2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3)))
        (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦
        (u - 1) * ((2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3)))
        (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun u : ℝ ↦
        (u + 1) ^ 2 * ((2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3)))
        (𝓝[>] (-1)) (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦
        (u + 1) * ((2 * u ^ 5 - 4 * u ^ 3 + 2 * u) / ((u - 1) ^ 3 * (u + 1) ^ 3)))
        (𝓝[>] (-1)) (𝓝 1) := by
  have h_art1 : Tendsto (fun u : ℝ ↦ (1 - u) * Real.artanh u) (𝓝[<] 1) (𝓝 0) := by
    simpa using tendsto_one_sub_mul_artanh_pow (k := 1) le_rfl (by norm_num)
  have h_art2 : Tendsto (fun u : ℝ ↦ (1 - u) * Real.artanh u ^ 2) (𝓝[<] 1) (𝓝 0) :=
    tendsto_one_sub_mul_artanh_pow (k := 2) (by norm_num) (by norm_num)
  have h_art3 : Tendsto (fun u : ℝ ↦ (1 - u) * Real.artanh u ^ 3) (𝓝[<] 1) (𝓝 0) :=
    tendsto_one_sub_mul_artanh_pow (k := 3) (by norm_num) le_rfl
  have hneg : Tendsto (fun u : ℝ ↦ -u) (𝓝[>] (-1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun u : ℝ ↦ -u) (𝓝 (-1 : ℝ)) (𝓝 1) := by
        simpa using continuous_neg.continuousAt (x := (-1 : ℝ)).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : -1 < u)
      exact show -u < 1 by linarith
  have h_neg_k : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      Tendsto (fun u : ℝ ↦ (1 + u) * Real.artanh u ^ k) (𝓝[>] (-1)) (𝓝 0) := by
    intro k hk1 hk3
    have h0 := (tendsto_one_sub_mul_artanh_pow hk1 hk3).comp hneg
    have h1 : Tendsto (fun u : ℝ ↦ (-1 : ℝ) ^ k * ((1 - -u) * Real.artanh (-u) ^ k))
        (𝓝[>] (-1)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ((-1 : ℝ) ^ k))).mul h0
    refine h1.congr' ?_
    filter_upwards [eventually_Ioo_nhdsGT_neg_one] with u hu
    rw [real_artanh_neg_eq_of_mem hu, neg_pow]
    ring_nf
    simp
  have h_neg1 : Tendsto (fun u : ℝ ↦ (1 + u) * Real.artanh u) (𝓝[>] (-1)) (𝓝 0) := by
    simpa using h_neg_k 1 le_rfl (by norm_num)
  have h_neg2 := h_neg_k 2 (by norm_num) (by norm_num)
  have h_neg3 := h_neg_k 3 (by norm_num) le_rfl
  have hid1 : Tendsto (fun u : ℝ ↦ u) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hid2 : Tendsto (fun u : ℝ ↦ u) (𝓝[>] (-1 : ℝ)) (𝓝 (-1)) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp0_1 : Tendsto (fun u : ℝ ↦
      ((u - 1) * (A₁ * u ^ 2 + A₂ * u + A₃) -
        (A₄ * ((1 - u) * Real.artanh u ^ 3) + A₅ * ((1 - u) * Real.artanh u ^ 2) +
          A₆ * ((1 - u) * Real.artanh u)) * u) / (u + 1) ^ 3) (𝓝[<] 1) (𝓝 0) := by
    have hnum : Tendsto (fun u : ℝ ↦
        (u - 1) * (A₁ * u ^ 2 + A₂ * u + A₃) -
          (A₄ * ((1 - u) * Real.artanh u ^ 3) + A₅ * ((1 - u) * Real.artanh u ^ 2) +
            A₆ * ((1 - u) * Real.artanh u)) * u) (𝓝[<] 1) (𝓝 0) := by
      have hpoly : Tendsto (fun u : ℝ ↦ (u - 1) * (A₁ * u ^ 2 + A₂ * u + A₃)) (𝓝[<] 1) (𝓝 0) := by
        simpa using (hid1.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
          ((((tendsto_const_nhds (x := A₁)).mul (hid1.pow 2)).add
            ((tendsto_const_nhds (x := A₂)).mul hid1)).add (tendsto_const_nhds (x := A₃)))
      have hdef : Tendsto (fun u : ℝ ↦
          (A₄ * ((1 - u) * Real.artanh u ^ 3) + A₅ * ((1 - u) * Real.artanh u ^ 2) +
            A₆ * ((1 - u) * Real.artanh u)) * u) (𝓝[<] 1) (𝓝 0) := by
        simpa using ((((tendsto_const_nhds (x := A₄)).mul h_art3).add
          ((tendsto_const_nhds (x := A₅)).mul h_art2)).add
          ((tendsto_const_nhds (x := A₆)).mul h_art1)).mul hid1
      simpa using hpoly.sub hdef
    have hden : Tendsto (fun u : ℝ ↦ (u + 1) ^ 3) (𝓝[<] 1) (𝓝 ((1 + 1) ^ 3)) :=
      (hid1.add (tendsto_const_nhds (x := (1 : ℝ)))).pow 3
    have hdiv : Tendsto (fun u : ℝ ↦
        ((u - 1) * (A₁ * u ^ 2 + A₂ * u + A₃) -
          (A₄ * ((1 - u) * Real.artanh u ^ 3) + A₅ * ((1 - u) * Real.artanh u ^ 2) +
            A₆ * ((1 - u) * Real.artanh u)) * u) / (u + 1) ^ 3)
        (𝓝[<] 1) (𝓝 (0 / (1 + 1) ^ 3)) := hnum.div hden (by norm_num)
    rwa [zero_div] at hdiv
  have hp0_neg1 : Tendsto (fun u : ℝ ↦
      ((u + 1) * (A₁ * u ^ 2 + A₂ * u + A₃) +
        (A₄ * ((1 + u) * Real.artanh u ^ 3) + A₅ * ((1 + u) * Real.artanh u ^ 2) +
          A₆ * ((1 + u) * Real.artanh u)) * u) / (u - 1) ^ 3) (𝓝[>] (-1)) (𝓝 0) := by
    have hnum : Tendsto (fun u : ℝ ↦
        (u + 1) * (A₁ * u ^ 2 + A₂ * u + A₃) +
          (A₄ * ((1 + u) * Real.artanh u ^ 3) + A₅ * ((1 + u) * Real.artanh u ^ 2) +
            A₆ * ((1 + u) * Real.artanh u)) * u) (𝓝[>] (-1)) (𝓝 0) := by
      have hpoly : Tendsto (fun u : ℝ ↦ (u + 1) * (A₁ * u ^ 2 + A₂ * u + A₃))
          (𝓝[>] (-1)) (𝓝 0) := by
        simpa using (hid2.add (tendsto_const_nhds (x := (1 : ℝ)))).mul
          ((((tendsto_const_nhds (x := A₁)).mul (hid2.pow 2)).add
            ((tendsto_const_nhds (x := A₂)).mul hid2)).add (tendsto_const_nhds (x := A₃)))
      have hdef : Tendsto (fun u : ℝ ↦
          (A₄ * ((1 + u) * Real.artanh u ^ 3) + A₅ * ((1 + u) * Real.artanh u ^ 2) +
            A₆ * ((1 + u) * Real.artanh u)) * u) (𝓝[>] (-1)) (𝓝 0) := by
        simpa using ((((tendsto_const_nhds (x := A₄)).mul h_neg3).add
          ((tendsto_const_nhds (x := A₅)).mul h_neg2)).add
          ((tendsto_const_nhds (x := A₆)).mul h_neg1)).mul hid2
      simpa using hpoly.add hdef
    have hden : Tendsto (fun u : ℝ ↦ (u - 1) ^ 3) (𝓝[>] (-1)) (𝓝 ((-1 - 1) ^ 3)) :=
      (hid2.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 3
    have hdiv : Tendsto (fun u : ℝ ↦
        ((u + 1) * (A₁ * u ^ 2 + A₂ * u + A₃) +
          (A₄ * ((1 + u) * Real.artanh u ^ 3) + A₅ * ((1 + u) * Real.artanh u ^ 2) +
            A₆ * ((1 + u) * Real.artanh u)) * u) / (u - 1) ^ 3)
        (𝓝[>] (-1)) (𝓝 (0 / (-1 - 1) ^ 3)) := hnum.div hden (by norm_num)
    rwa [zero_div] at hdiv
  have hp1_1_1 : Tendsto (fun u : ℝ ↦ 2 * u / (u + 1)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hid1).div
      (hid1.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    convert h using 2; norm_num
  have hp1_2_1 : Tendsto (fun u : ℝ ↦ (u - 1) * (2 * u / (u + 1))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (hid1.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hp1_1_1
  have hp1_1_neg1 : Tendsto (fun u : ℝ ↦ 2 * u / (u - 1)) (𝓝[>] (-1 : ℝ)) (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hid2).div
      (hid2.sub (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    convert h using 2; norm_num
  have hp1_2_neg1 : Tendsto (fun u : ℝ ↦ (u + 1) * (2 * u / (u - 1))) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    simpa using (hid2.add (tendsto_const_nhds (x := (1 : ℝ)))).mul hp1_1_neg1
  refine ⟨h_art1, h_neg1, hp0_1.congr' ?_, hp0_neg1.congr' ?_, hp1_2_1.congr' ?_,
      hp1_1_1.congr' ?_, hp1_2_neg1.congr' ?_, hp1_1_neg1.congr' ?_⟩
  · filter_upwards [eventually_Ioo_nhdsLT_one] with u hu
    field_simp [(by linarith [hu.2] : u - 1 ≠ 0), (by linarith [hu.1] : u + 1 ≠ 0)]; ring
  · filter_upwards [eventually_Ioo_nhdsGT_neg_one] with u hu
    field_simp [(by linarith [hu.2] : u - 1 ≠ 0), (by linarith [hu.1] : u + 1 ≠ 0)]; ring
  · filter_upwards [eventually_Ioo_nhdsLT_one] with u hu
    field_simp [(by linarith [hu.2] : u - 1 ≠ 0), (by linarith [hu.1] : u + 1 ≠ 0)]; ring
  · filter_upwards [eventually_Ioo_nhdsLT_one] with u hu
    field_simp [(by linarith [hu.2] : u - 1 ≠ 0), (by linarith [hu.1] : u + 1 ≠ 0)]; ring
  · filter_upwards [eventually_Ioo_nhdsGT_neg_one] with u hu
    field_simp [(by linarith [hu.2] : u - 1 ≠ 0), (by linarith [hu.1] : u + 1 ≠ 0)]; ring
  · filter_upwards [eventually_Ioo_nhdsGT_neg_one] with u hu
    field_simp [(by linarith [hu.2] : u - 1 ≠ 0), (by linarith [hu.1] : u + 1 ≠ 0)]; ring

/-- **5-term DCH recurrence when `α = 0` (`L139`)**: the `b (n + 1)` and `b (n + 5)` terms drop
out, leaving only `b n, b (n + 2), b (n + 3), b (n + 4), b (n + 6)`. -/
theorem dchCoeff_zero_add_six {𝕜 : Type*} [Field 𝕜] (β γ δ b₀ b₁ : 𝕜) (n : ℕ) :
    dchCoeff (0 : 𝕜) β γ δ b₀ b₁ (n + 6) =
      ((n : 𝕜) * (n + 1) * dchCoeff (0 : 𝕜) β γ δ b₀ b₁ n -
        ((n + 2) * (3 * n + 7) - β) * dchCoeff (0 : 𝕜) β γ δ b₀ b₁ (n + 2) +
        γ * dchCoeff (0 : 𝕜) β γ δ b₀ b₁ (n + 3) +
        ((n + 4) * (3 * n + 11) + δ) * dchCoeff (0 : 𝕜) β γ δ b₀ b₁ (n + 4)) /
        (((n : 𝕜) + 5) * ((n : 𝕜) + 6)) := by
  rw [dchCoeff_add_six]
  simp only [zero_mul, mul_zero, sub_zero, add_zero]
  simp only [zero_add]

/-- **5-term DCH recurrence equivalence when `α = 0` (`L139`)**: `dchDiffOp 0 β γ δ H = 0` if
and only if `coeff k H` satisfies the four initial equations and the 5-term recurrence relation
involving only `coeff n H, coeff (n+2) H, coeff (n+3) H, coeff (n+4) H, coeff (n+6) H`. -/
theorem dchDiffOp_zero_alpha_eq_zero_iff_five_term {R : Type*} [CommRing R] (β γ δ : R)
    (H : R⟦X⟧) :
    dchDiffOp (0 : R) β γ δ H = 0 ↔
      (δ * coeff 0 H - 2 * coeff 2 H = 0) ∧
      (γ * coeff 0 H + (δ + 2) * coeff 1 H - 6 * coeff 3 H = 0) ∧
      (β * coeff 0 H + γ * coeff 1 H + (δ + 10) * coeff 2 H - 12 * coeff 4 H = 0) ∧
      ((β - 4) * coeff 1 H + γ * coeff 2 H + (δ + 24) * coeff 3 H - 20 * coeff 5 H = 0) ∧
      ∀ n : ℕ,
        (n : R) * (n + 1) * coeff n H - ((n + 2) * (3 * n + 7) - β) * coeff (n + 2) H +
          γ * coeff (n + 3) H + ((n + 4) * (3 * n + 11) + δ) * coeff (n + 4) H -
          (n + 5) * (n + 6) * coeff (n + 6) H = 0 := by
  rw [dchDiffOp_eq_zero_iff_recurrence]
  simp only [zero_mul, mul_zero, sub_zero, add_zero]
  simp only [zero_add]

/-- **Source-erratum refutation witness for `L147`**: for
`(α, β, γ, δ, b₀, b₁) = (0, 0, 0, 0, 1, 0)`, the unique DCH solution is the constant series `1`. -/
theorem dchSeries_zero_params_eq_one : dchSeries (0 : ℂ) 0 0 0 1 0 = 1 := by
  symm
  refine eq_dchSeries_of_dchDiffOp_eq_zero ?_ (by simp) (by simp)
  rw [dchDiffOp_apply]
  simp

/-- **Source-erratum refutation of `L147`**: the DCH series `dchSeries 0 0 0 0 1 0 = 1` has
infinite radius of convergence `⊤`, refuting the literal claim in `L147` that every local DCH
solution has convergence radius `R = 1`. -/
theorem dchSeries_zero_params_radius_eq_top : (dchSeries (0 : ℂ) 0 0 0 1 0).radius = ⊤ := by
  rw [dchSeries_zero_params_eq_one, ← Polynomial.coe_one, PowerSeries.radius_coe]

/-- For `(α, β, γ, δ, b₀, b₁) = (0, 0, 0, 0, 0, 1)`, the DCH series equals `PowerSeries.artanh ℂ`.
-/
theorem dchSeries_zero_params_artanh :
    dchSeries (0 : ℂ) 0 0 0 0 1 = PowerSeries.artanh ℂ := by
  symm
  refine eq_dchSeries_of_dchDiffOp_eq_zero ?_ (by simp) (by simp)
  rw [dchDiffOp_apply, ← dchPolyP2_def, ← dchPolyP1_def, ← dchPolyP0_def,
    dchPolyP2_eq_expanded, dchPolyP1_def, dchPolyP0_def]
  have hfac : ((X : ℂ⟦X⟧) ^ 6 - C 3 * X ^ 4 + C 3 * X ^ 2 - 1) =
      -((1 - (X : ℂ⟦X⟧) ^ 2) ^ 2) * (1 - (X : ℂ⟦X⟧) ^ 2) := by
    simp only [map_ofNat]
    ring
  have hfac1 : (C 2 * X ^ 5 - C (0 : ℂ) * X ^ 4 - C 4 * X ^ 3 + C 2 * X + C 0) =
      -((1 - (X : ℂ⟦X⟧) ^ 2) ^ 2) * (-(2 * (X : ℂ⟦X⟧))) := by
    simp only [map_zero, zero_mul, sub_zero, add_zero, map_ofNat]
    ring
  have hp0 : (C (0 : ℂ) * X ^ 2 + C (0 + 2 * 0) * X + C 0 : ℂ⟦X⟧) = 0 := by simp
  rw [hfac, hfac1, hp0, zero_mul, add_zero]
  have hode := PowerSeries.secondOrderODE_artanh ℂ
  linear_combination -((1 - (X : ℂ⟦X⟧) ^ 2) ^ 2) * hode

/-- **Sharpness of `R = 1` in `L147`**: for `(α, β, γ, δ, b₀, b₁) = (0, 0, 0, 0, 0, 1)`, the
convergence radius of `dchSeries 0 0 0 0 0 1 = PowerSeries.artanh ℂ` equals `1` exactly. -/
theorem dchSeries_zero_params_artanh_radius_eq_one :
    (dchSeries (0 : ℂ) 0 0 0 0 1).radius = 1 := by
  refine le_antisymm ?_ (dchSeries_one_le_radius 0 0 0 0 0 1)
  rw [dchSeries_zero_params_artanh]
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨r, h1r, hr_rad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have h1r_real : (1 : ℝ) < (r : ℝ) := by
    have : ((1 : ℝ≥0) : ℝ≥0∞) < r := by simpa using h1r
    exact NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp this)
  have hon : (PowerSeries.artanh ℂ).OnOpenDisc (r : ℝ) :=
    PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc.mp
      (by simpa [ENNReal.ofReal_coe_nnreal] using hr_rad.le)
  have hsum_c : Summable fun n : ℕ ↦ coeff n (PowerSeries.artanh ℂ) * (1 : ℂ) ^ n :=
    hon.summable_coeff_mul_pow (t := (1 : ℂ)) (by simpa using h1r_real)
  have hsum_re : Summable fun n : ℕ ↦ (coeff n (PowerSeries.artanh ℂ)).re := by
    simpa only [one_pow, mul_one, Complex.reCLM_apply] using Complex.reCLM.summable hsum_c
  have hsum_odd : Summable fun k : ℕ ↦ (1 / (2 * k + 1 : ℝ)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
      dsimp at h; omega
    refine (hsum_re.comp_injective hinj).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [PowerSeries.coeff_two_mul_add_one_artanh,
      show algebraMap ℚ ℂ (1 / (2 * (k : ℚ) + 1)) = (((1 / (2 * k + 1 : ℝ)) : ℝ) : ℂ) by simp,
      Complex.ofReal_re]
  have hsum_succ : Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ)) := by
    have hle : Summable fun k : ℕ ↦ (1 / (2 * (k + 1) : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        gcongr; norm_cast; omega) hsum_odd
    refine (hle.mul_left (2 : ℝ)).congr fun k ↦ ?_
    field_simp
  have hsum_nat : Summable fun n : ℕ ↦ (1 / (n : ℝ)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsum_succ)
  exact Real.not_summable_one_div_natCast hsum_nat

/-- **Source-erratum refutation of `L356`**: for every parameter tuple `(A₁, ..., A₆, b₀, b₁ : ℂ)`,
the convergence radius of `ddchSeries` exceeds `4 / 5 = 0.8` (since `1 ≤ radius`), and at
`z = 9 / 10` (where `4 / 5 < ‖z‖ < 1`), the series converges absolutely, its partial sums tend to
`(ddchSeries ...).evalSeries (9 / 10)`, and `(ddchSeries ...).evalSeries` solves
`IsDDCHComplexODESolOn` at `9 / 10`. -/
theorem ddchSeries_converges_beyond_point_eight (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : ℂ) :
    (4 / 5 : ℝ≥0∞) < (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).radius ∧
      (4 / 5 : ℝ) < ‖(9 / 10 : ℂ)‖ ∧ ‖(9 / 10 : ℂ)‖ < 1 ∧
      (Summable fun n ↦ ‖ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * (9 / 10 : ℂ) ^ n‖) ∧
      Tendsto
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range N, ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ n * (9 / 10 : ℂ) ^ n)
        atTop (𝓝 ((ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries (9 / 10))) ∧
      IsDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆
        (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries {(9 / 10 : ℂ)} := by
  have hlt_one : (4 / 5 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hrad : (4 / 5 : ℝ≥0∞) < (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).radius :=
    lt_of_lt_of_le hlt_one (ddchSeries_one_le_radius A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁)
  have hnorm : ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) := by
    rw [show (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have h45 : (4 / 5 : ℝ) < ‖(9 / 10 : ℂ)‖ := by rw [hnorm]; norm_num
  have h910 : ‖(9 / 10 : ℂ)‖ < 1 := by rw [hnorm]; norm_num
  obtain ⟨habs, _, htend, _, _⟩ :=
    ddchSeries_partialSum_tendsto_and_cauchySeq A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ h910
  have hode : IsDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆
      (ddchSeries A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).evalSeries {(9 / 10 : ℂ)} :=
    (ddchSeries_evalSeries_isDDCHComplexODESolOn A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).mono
      (Set.singleton_subset_iff.mpr (by simpa [Metric.mem_ball, dist_zero_right] using h910))
  exact ⟨hrad, h45, h910, habs, htend, hode⟩

end SingularityAndRadius

/-! ### 3. Global 5D NGK Klein–Gordon Separated Solutions -/

section GlobalSolutions

/-- Radial DDCH series solution evaluated at `u = r / √(a² + r²)` (`L88–95`, `L312`). -/
noncomputable def ngkRadialSeriesSol (a c₂ q μ ω m₁ m₂ lam b₀ b₁ r : ℝ) : ℝ :=
  (ddchSeries (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
    (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω) b₀ b₁).evalAt
    (r / Real.sqrt (a ^ 2 + r ^ 2))

/-- Definitional unfolding of `ngkRadialSeriesSol`. -/
theorem ngkRadialSeriesSol_def (a c₂ q μ ω m₁ m₂ lam b₀ b₁ r : ℝ) :
    ngkRadialSeriesSol a c₂ q μ ω m₁ m₂ lam b₀ b₁ r =
      (ddchSeries (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
        (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω) b₀ b₁).evalAt
        (r / Real.sqrt (a ^ 2 + r ^ 2)) := by rfl

/-- For `a > 0`, `r ↦ (ngkRadialSeriesSol ... r : ℂ)` solves the radial NGK Klein–Gordon ODE on
`Set.Ioi 0`. -/
theorem isNGKRadialODESolOn_ngkRadialSeriesSol {a : ℝ} (ha : 0 < a) (c₂ q μ ω m₁ m₂ lam b₀ b₁ : ℝ) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ)
      (fun r ↦ (ngkRadialSeriesSol a c₂ q μ ω m₁ m₂ lam b₀ b₁ r : ℂ)) (Set.Ioi 0) := by
  have hddch := (ddchSeries_evalAt_isDDCHODESolOn
    (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
    (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω) b₀ b₁).1.mono
    (fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩ : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (-1 : ℝ) 1)
  simpa only [ngkRadialSeriesSol_def] using isNGKRadialODESolOn_of_isDDCHODESolOn ha hddch

/-- In the uncharged limit `c₂ = 0`, `ngkRadialSeriesSol` reduces to the DCH (`α = 0`) series
evaluation (`L97`, `L281-287`, `L310`). -/
theorem ngkRadialSeriesSol_zero_c₂_eq_dchSeries (a q μ ω m₁ m₂ lam b₀ b₁ r : ℝ) :
    ngkRadialSeriesSol a 0 q μ ω m₁ m₂ lam b₀ b₁ r =
      (dchSeries 0 (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam) b₀ b₁).evalAt
        (r / Real.sqrt (a ^ 2 + r ^ 2)) := by
  rw [ngkRadialSeriesSol_def, ngkDDCHA₄_zero_c₂, ngkDDCHA₅_zero_c₂, ngkDDCHA₆_zero_c₂,
    ddchSeries_of_A4_A5_A6_eq_zero]

/-- **Global existence and local DCH-series identification for the NGK angular equation**:
for any `a, m₁, m₂ : ℝ` and `lam, s₀, s₁ : ℂ`, there exists an entire function `S : ℂ → ℂ` with
`S 0 = s₀`, `deriv S 0 = s₁`, solving `IsNGKAngularComplexODESolOn` on `Set.univ` and
`IsNGKAngularODESolOn` on `Set.univ`, and coinciding with `ngkAngularLocalDCHSol a m₁ m₂ lam s₀
(-i * s₁) θ` for every `θ ∈ (-π / 4, π / 4)`. -/
theorem exists_ngkAngularGlobalSol (a m₁ m₂ : ℝ) (lam s₀ s₁ : ℂ) :
    ∃ S : ℂ → ℂ,
      AnalyticOnNhd ℂ S Set.univ ∧
      S 0 = s₀ ∧
      deriv S 0 = s₁ ∧
      IsNGKAngularComplexODESolOn a m₁ m₂ lam S Set.univ ∧
      IsNGKAngularODESolOn a m₁ m₂ lam (fun θ : ℝ ↦ S θ) Set.univ ∧
      ∀ θ ∈ Set.Ioo (-Real.pi / 4) (Real.pi / 4),
        S (θ : ℂ) = ngkAngularLocalDCHSol a m₁ m₂ lam s₀ (-Complex.I * s₁) θ := by
  let odeCoeff : Fin 2 → ℂ → ℂ := ![
    fun θ ↦ -((a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 - lam),
    fun _ ↦ 0]
  have ha : ∀ j : Fin 2, AnalyticOnNhd ℂ (odeCoeff j) Set.univ := fun j ↦ by
    fin_cases j
    · exact (((analyticOnNhd_const.mul
        (((analyticOnNhd_const.mul Complex.analyticOnNhd_cos).add
          (analyticOnNhd_const.mul Complex.analyticOnNhd_sin)).pow 2)).sub
        analyticOnNhd_const)).neg
    · exact analyticOnNhd_const
  obtain ⟨S, ⟨hS_ana, hS_init, hS_ode⟩, _⟩ :=
    PaperLib.ODE.existsUnique_analyticOnNhd_univ_scalar_linear_ode
      (by decide : 1 ≤ 2) ha 0 ![s₀, s₁]
  have hS0 : S 0 = s₀ := by simpa using hS_init 0
  have hdS0 : deriv S 0 = s₁ := by simpa using hS_init 1
  have hS_cplx : IsNGKAngularComplexODESolOn a m₁ m₂ lam S Set.univ := by
    rw [isNGKAngularComplexODESolOn_def, ODE.isSecondOrderLinearODESolOn_iff]
    intro θ _
    have hana := hS_ana θ (Set.mem_univ θ)
    have hode := hS_ode θ
    rw [Fin.sum_univ_two, iteratedDeriv_succ, iteratedDeriv_one] at hode
    simp only [odeCoeff, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      iteratedDeriv_zero, iteratedDeriv_one, zero_mul, add_zero] at hode
    refine ⟨hana.differentiableAt, hana.deriv.differentiableAt, ?_⟩
    simpa only [one_mul, zero_mul, add_zero] using hode
  have hS_real : IsNGKAngularODESolOn a m₁ m₂ lam (fun θ : ℝ ↦ S θ) Set.univ := by
    rw [isNGKAngularComplexODESolOn_def] at hS_cplx
    exact isNGKAngularODESolOn_of_complexODE isOpen_univ (fun _ _ ↦ Set.mem_univ _) hS_cplx
  let H : ℂ → ℂ := fun w ↦ S (Complex.arctan (-Complex.I * w))
  have hH_dch : IsDCHODESolOn 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
      (ngkAngularDCHDelta a m₁ lam) H (Metric.ball 0 1) :=
    isDCHODESolOn_zero_of_isNGKAngularComplexODESolOn (Set.subset_univ _) hS_cplx
  have hH_clr : IsClearedDCHODESolOn 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
      (ngkAngularDCHDelta a m₁ lam) H (Metric.ball 0 1) :=
    (isDCHODESolOn_iff_isClearedDCHODESolOn fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact ⟨fun h ↦ by subst h; norm_num at hz, fun h ↦ by subst h; norm_num at hz⟩).mp hH_dch
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := by
    intro w hw
    have hslit := neg_I_mul_mem_arctanSlitPlane hw
    have hd_in : HasDerivAt (fun y : ℂ ↦ -Complex.I * y) (-Complex.I) w := by
      simpa using (hasDerivAt_id w).const_mul (-Complex.I)
    have hd_arc := ((Complex.hasDerivAt_arctan_of_mem_arctanSlitPlane hslit).comp w
      hd_in).differentiableAt
    exact ((hS_ana _ (Set.mem_univ _)).differentiableAt.comp w hd_arc).differentiableWithinAt
  have hH_ana : AnalyticOnNhd ℂ H (Metric.ball 0 1) :=
    hH_diff.analyticOnNhd Metric.isOpen_ball
  have hH_eval : ODE.IsSecondOrderLinearODESolOn (dchPolyP2 ℂ).evalSeries
      (dchPolyP1 (0 : ℂ)).evalSeries
      (dchPolyP0 (0 : ℂ) (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
        (ngkAngularDCHDelta a m₁ lam)).evalSeries H (Metric.ball 0 1) := by
    rw [ODE.isSecondOrderLinearODESolOn_iff]
    intro z hz
    obtain ⟨hd1, hd2, heq⟩ := (isClearedDCHODESolOn_iff _ _ _ _ H _).mp hH_clr z hz
    refine ⟨hd1, hd2, ?_⟩
    have hz1 : ‖z‖ < ‖z‖ + 1 := lt_add_one _
    have hp2 : (dchPolyP2 ℂ).evalSeries z = (z - 1) ^ 3 * (z + 1) ^ 3 := by
      rw [dchPolyP2_def]
      have h1 := (onOpenDisc_X.sub (onOpenDisc_C (1 : ℂ))).pow 3 (R₀ := ‖z‖ + 1)
      have h2 := (onOpenDisc_X.add (onOpenDisc_C (1 : ℂ))).pow 3 (R₀ := ‖z‖ + 1)
      rw [h1.evalSeries_mul h2 hz1, (onOpenDisc_X.sub (onOpenDisc_C 1)).evalSeries_pow 3 hz1,
        (onOpenDisc_X.add (onOpenDisc_C 1)).evalSeries_pow 3 hz1,
        onOpenDisc_X.evalSeries_sub (onOpenDisc_C 1) hz1,
        onOpenDisc_X.evalSeries_add (onOpenDisc_C 1) hz1]
      simp only [evalSeries_X, evalSeries_C]
    have hp1 : (dchPolyP1 (0 : ℂ)).evalSeries z =
        2 * z ^ 5 - 0 * z ^ 4 - 4 * z ^ 3 + 2 * z + 0 := by
      rw [dchPolyP1_def]
      have h5 := (onOpenDisc_C (2 : ℂ)).mul (onOpenDisc_X.pow 5) (R₀ := ‖z‖ + 1)
      have h4 := (onOpenDisc_C (0 : ℂ)).mul (onOpenDisc_X.pow 4) (R₀ := ‖z‖ + 1)
      have h3 := (onOpenDisc_C (4 : ℂ)).mul (onOpenDisc_X.pow 3) (R₀ := ‖z‖ + 1)
      have h1 := (onOpenDisc_C (2 : ℂ)).mul onOpenDisc_X (R₀ := ‖z‖ + 1)
      have h0 := onOpenDisc_C (0 : ℂ) (R₀ := ‖z‖ + 1)
      rw [(((h5.sub h4).sub h3).add h1).evalSeries_add h0 hz1,
        ((h5.sub h4).sub h3).evalSeries_add h1 hz1, (h5.sub h4).evalSeries_sub h3 hz1,
        h5.evalSeries_sub h4 hz1, (onOpenDisc_C 2).evalSeries_mul (onOpenDisc_X.pow 5) hz1,
        (onOpenDisc_C 0).evalSeries_mul (onOpenDisc_X.pow 4) hz1,
        (onOpenDisc_C 4).evalSeries_mul (onOpenDisc_X.pow 3) hz1,
        (onOpenDisc_C 2).evalSeries_mul onOpenDisc_X hz1,
        onOpenDisc_X.evalSeries_pow 5 hz1, onOpenDisc_X.evalSeries_pow 4 hz1,
        onOpenDisc_X.evalSeries_pow 3 hz1]
      simp only [evalSeries_X, evalSeries_C]
    have hp0 : (dchPolyP0 (0 : ℂ) (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
        (ngkAngularDCHDelta a m₁ lam)).evalSeries z =
        ngkAngularDCHBeta a m₂ lam * z ^ 2 +
          (ngkAngularDCHGamma a m₁ m₂ + 2 * 0) * z + ngkAngularDCHDelta a m₁ lam := by
      rw [dchPolyP0_def]
      have h2 := (onOpenDisc_C (ngkAngularDCHBeta a m₂ lam)).mul (onOpenDisc_X.pow 2)
        (R₀ := ‖z‖ + 1)
      have h1 := (onOpenDisc_C (ngkAngularDCHGamma a m₁ m₂ + 2 * 0)).mul onOpenDisc_X
        (R₀ := ‖z‖ + 1)
      have h0 := onOpenDisc_C (ngkAngularDCHDelta a m₁ lam) (R₀ := ‖z‖ + 1)
      rw [(h2.add h1).evalSeries_add h0 hz1, h2.evalSeries_add h1 hz1,
        (onOpenDisc_C _).evalSeries_mul (onOpenDisc_X.pow 2) hz1,
        (onOpenDisc_C _).evalSeries_mul onOpenDisc_X hz1, onOpenDisc_X.evalSeries_pow 2 hz1]
      simp only [evalSeries_X, evalSeries_C]
    rw [hp2, hp1, hp0]
    exact heq
  have hp2_disc : (dchPolyP2 ℂ).OnOpenDisc 1 := by
    rw [dchPolyP2_def]
    exact ((onOpenDisc_X.sub (onOpenDisc_C 1)).pow 3).mul
      ((onOpenDisc_X.add (onOpenDisc_C 1)).pow 3)
  have hp1_disc : (dchPolyP1 (0 : ℂ)).OnOpenDisc 1 := by
    rw [dchPolyP1_def]
    exact ((((onOpenDisc_C 2).mul (onOpenDisc_X.pow 5)).sub
      ((onOpenDisc_C 0).mul (onOpenDisc_X.pow 4))).sub
      ((onOpenDisc_C 4).mul (onOpenDisc_X.pow 3))).add
      ((onOpenDisc_C 2).mul onOpenDisc_X) |>.add (onOpenDisc_C 0)
  have hp0_disc : (dchPolyP0 (0 : ℂ) (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
      (ngkAngularDCHDelta a m₁ lam)).OnOpenDisc 1 := by
    rw [dchPolyP0_def]
    exact (((onOpenDisc_C _).mul (onOpenDisc_X.pow 2)).add
      ((onOpenDisc_C _).mul onOpenDisc_X)).add (onOpenDisc_C _)
  have hode_tay := (PowerSeries.isSecondOrderLinearODESolOn_taylorAtZero_iff zero_lt_one
    hp2_disc hp1_disc hp0_disc hH_ana).mp hH_eval
  have hdch_tay : dchDiffOp 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
      (ngkAngularDCHDelta a m₁ lam) (PowerSeries.taylorAtZero H) = 0 := by
    rw [dchDiffOp_apply, ← dchPolyP2_def, ← dchPolyP1_def, ← dchPolyP0_def]
    exact hode_tay
  have hH0 : coeff 0 (PowerSeries.taylorAtZero H) = s₀ := by
    simp only [coeff_taylorAtZero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    simp [H, hS0]
  have hH1 : coeff 1 (PowerSeries.taylorAtZero H) = -Complex.I * s₁ := by
    simp only [coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hd_arc : HasDerivAt (fun w : ℂ ↦ Complex.arctan (-Complex.I * w)) (-Complex.I) 0 := by
      have hd_in : HasDerivAt (fun w : ℂ ↦ -Complex.I * w) (-Complex.I) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-Complex.I)
      have h0 : (-Complex.I * (0 : ℂ)) ∈ Complex.arctanSlitPlane := by
        rw [mul_zero]
        exact Complex.zero_mem_arctanSlitPlane
      exact ((Complex.hasDerivAt_arctan_of_mem_arctanSlitPlane h0).comp (0 : ℂ) hd_in).congr_deriv
        (by simp)
    have hdH0 : HasDerivAt H (deriv S 0 * -Complex.I) 0 := by
      have heq0 : Complex.arctan (-Complex.I * 0) = 0 := by simp
      have hs : HasDerivAt S (deriv S 0) (Complex.arctan (-Complex.I * 0)) := by
        rw [heq0]
        exact (hS_ana 0 (Set.mem_univ 0)).differentiableAt.hasDerivAt
      exact hs.comp (0 : ℂ) hd_arc
    rw [hdH0.deriv, hdS0]
    ring
  have htay_eq : PowerSeries.taylorAtZero H =
      dchSeries 0 (ngkAngularDCHBeta a m₂ lam) (ngkAngularDCHGamma a m₁ m₂)
        (ngkAngularDCHDelta a m₁ lam) s₀ (-Complex.I * s₁) :=
    eq_dchSeries_of_dchDiffOp_eq_zero hdch_tay hH0 hH1
  refine ⟨S, hS_ana, hS0, hdS0, hS_cplx, hS_real, fun θ hθ ↦ ?_⟩
  have hθc : |(θ : ℂ).re| < Real.pi / 4 := by
    rw [Complex.ofReal_re, abs_lt]
    exact ⟨by linarith [hθ.1], hθ.2⟩
  have hw := I_mul_tan_mem_ball_of_abs_re_lt hθc
  have heval := PowerSeries.evalSeries_taylorAtZero_of_analyticOnNhd zero_lt_one hH_ana hw
  rw [htay_eq] at heval
  rw [ngkAngularLocalDCHSol_def, heval]
  dsimp only [H]
  rw [arctan_neg_I_mul_tan hθc]

/-- **Global non-degenerate separated solution of the 5D charged massive Klein–Gordon equation**:
for all `a > 0`, `c₂ ≥ 0`, and `q, μ, ω, m₁, m₂, lam : ℝ`, there exist genuine radial and angular
solutions `R, S : ℝ → ℂ` solving `IsNGKRadialODESolOn` on `(0, ∞)`, `IsNGKAngularODESolOn` on `ℝ`,
and `ngkKleinGordonOp a c₂ q μ (ngkSeparatedAnsatz ω m₁ m₂ R S) x = 0` everywhere on `ngkDomain`,
with `ngkSeparatedAnsatz ω m₁ m₂ R S x₀ ≠ 0` at a point `x₀ ∈ ngkDomain`. -/
theorem exists_ngkKleinGordon_separated_solution {a c₂ : ℝ} (ha : 0 < a) (hc₂ : 0 ≤ c₂)
    (q μ ω m₁ m₂ lam : ℝ) :
    ∃ R S : ℝ → ℂ,
      IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ) R (Set.Ioi 0) ∧
      IsNGKAngularODESolOn a m₁ m₂ (lam : ℂ) S Set.univ ∧
      (∀ x ∈ ngkDomain,
        ngkKleinGordonOp a c₂ q μ (ngkSeparatedAnsatz ω m₁ m₂ R S) x = 0) ∧
      ∃ x₀ ∈ ngkDomain, ngkSeparatedAnsatz ω m₁ m₂ R S x₀ ≠ 0 := by
  let R : ℝ → ℂ := fun r ↦ (ngkRadialSeriesSol a c₂ q μ ω m₁ m₂ lam 1 0 r : ℂ)
  obtain ⟨Sℂ, _, hS0, _, _, hS_real, _⟩ := exists_ngkAngularGlobalSol a m₁ m₂ (lam : ℂ) 1 0
  let S : ℝ → ℂ := fun θ ↦ Sℂ (θ : ℂ)
  have hR : IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ) R (Set.Ioi 0) :=
    isNGKRadialODESolOn_ngkRadialSeriesSol ha c₂ q μ ω m₁ m₂ lam 1 0
  have hKG : ∀ x ∈ ngkDomain,
      ngkKleinGordonOp a c₂ q μ (ngkSeparatedAnsatz ω m₁ m₂ R S) x = 0 := fun x hx ↦
    ngkKleinGordonOp_separatedAnsatz_eq_zero ha hc₂ hR hS_real hx
  let f : ℝ⟦X⟧ := ddchSeries (ngkDDCHA₁ a m₁ m₂ lam) (ngkDDCHA₂ a q μ ω) (ngkDDCHA₃ lam)
    (ngkDDCHA₄ a c₂ ω) (ngkDDCHA₅ a c₂ q ω) (ngkDDCHA₆ a c₂ q μ ω) 1 0
  have hf_disc : f.OnOpenDisc 1 := ddchSeries_onOpenDisc_one_real _ _ _ _ _ _ 1 0
  have hf_cont : ContinuousAt f.evalAt (0 : ℝ) :=
    ((PaperLib.PowerSeries.OnOpenDisc.analyticOnNhd_evalAt_Ioo hf_disc).continuousOn).continuousAt
      (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1))
  have hf_at0 : f.evalAt (0 : ℝ) = 1 := by
    rw [PowerSeries.evalAt_at_zero, ← coeff_zero_eq_constantCoeff]
    simp [f]
  have hf_nhds : ∀ᶠ u in 𝓝 (0 : ℝ), f.evalAt u ≠ 0 := by
    have hmem : {y : ℝ | y ≠ 0} ∈ 𝓝 (f.evalAt (0 : ℝ)) := by
      rw [hf_at0]
      exact isOpen_ne.mem_nhds one_ne_zero
    exact hf_cont.tendsto hmem
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hf_nhds
  let r₀ : ℝ := a * min (δ / 2) (1 / 2)
  have hr₀_pos : 0 < r₀ := mul_pos ha (lt_min (by positivity) (by positivity))
  let u₀ : ℝ := r₀ / Real.sqrt (a ^ 2 + r₀ ^ 2)
  have hu₀_nonneg : 0 ≤ u₀ := div_nonneg hr₀_pos.le (Real.sqrt_nonneg _)
  have hu₀_lt : u₀ < δ := by
    have hsqrt_ge : a ≤ Real.sqrt (a ^ 2 + r₀ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq ha.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r₀])
    have hu₀_le : u₀ ≤ r₀ / a := div_le_div_of_nonneg_left hr₀_pos.le ha hsqrt_ge
    have hr₀a : r₀ / a ≤ δ / 2 := by
      dsimp [r₀]
      rw [mul_div_cancel_left₀ _ ha.ne']
      exact min_le_left _ _
    linarith
  have hu₀_ball : u₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hu₀_nonneg]
    exact hu₀_lt
  have hRu₀ : R r₀ ≠ 0 := by
    have hne := hδ hu₀_ball
    dsimp only [R]
    rw [ngkRadialSeriesSol_def]
    exact Complex.ofReal_ne_zero.mpr hne
  let x₀ : Fin 5 → ℝ := ![0, r₀, 0, 0, 0]
  have hx₀_dom : x₀ ∈ ngkDomain := by
    simpa [mem_ngkDomain_iff, x₀] using hr₀_pos
  have hx₀_ne : ngkSeparatedAnsatz ω m₁ m₂ R S x₀ ≠ 0 := by
    rw [ngkSeparatedAnsatz_def]
    have hx01 : x₀ 1 = r₀ := rfl
    have hx02 : x₀ 2 = 0 := rfl
    rw [hx01, hx02]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) hRu₀) ?_
    simpa [S, Complex.ofReal_zero] using (by rw [hS0]; exact one_ne_zero)
  exact ⟨R, S, hR, hS_real, hKG, x₀, hx₀_dom, hx₀_ne⟩

end GlobalSolutions

end Papers.arxiv_2405_16986
