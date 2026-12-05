module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrina Agaoglou, Michal Feckan, Michal
   Pospisil, Vassilis M. Rothos, Alexander F. Vakakis, "Periodically Forced Nonlinear
   Oscillatory Acoustic Vacuum", arXiv:2401.14227 (v1), https://arxiv.org/abs/2401.14227v1, DOI:
   https://doi.org/10.3390/axioms7040069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14227/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2401_14227.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Melnikov Integrals, Time-Reversal Symmetry, and Asymptotic Bifurcation Analysis

Formalizes the Melnikov integral reductions, exact finite-amplitude time-reversal factorization,
`ρ → ∞` asymptotic evaluation via dominated convergence, and asymptotic bifurcation Jacobian
analysis for the two-mode periodically forced nonlinear acoustic vacuum (`arXiv:2401.14227v1`,
Section 4).

## Main declarations

* `deriv_firstIntegral_unpertOrbit_rho`, `melnikovM1_eq_integral`,
  `melnikovM_zero_iff_melnikovBar_zero`, `melnikovBar1_eq_linear`, `melnikovBar2_eq_linear`,
  `melnikovBar11_eq_explicit`, `melnikovBar12_eq_explicit`: Melnikov reductions and explicit
  desingularized integrands.
* `melnikovA₁₁`, `melnikovB₁₂`, `melnikovA₂₁`, `melnikovB₂₂`, `melnikovBar11_eq_mul_cos`,
  `melnikovBar12_eq_mul_sin`, `melnikovBar21_eq_mul_cos`, `melnikovBar22_eq_mul_sin`,
  `melnikovTilde_eq_mul_sin_two`: exact finite-`ρ` phase factorization via time-reversal symmetry.
* `tendstoUniformlyOn_unpertTheta_atTop`, `tendsto_unpertTheta_atTop`,
  `tendsto_unpertDelta_atTop`, `tendsto_deriv_unpertTheta_atTop`,
  `tendsto_deriv_unpertDelta_atTop`: `ρ → ∞` limits of the unperturbed profiles and their
  `ρ`-derivatives.
* `integral_asymp_M11`, `integral_asymp_M12`, `integral_asymp_M21`, `integral_asymp_M22`,
  `tendsto_melnikovBar11_atTop`, `tendsto_melnikovBar12_atTop`, `tendsto_melnikovBar21_atTop`,
  `tendsto_melnikovBar22_atTop`, `asympMelnikovTilde_eq`, `tendsto_melnikovTilde_atTop`,
  `tendsto_melnikovAmplitudeDet_atTop`, `eventually_melnikovAmplitudeDet_ne_zero`: exact asymptotic
  Melnikov evaluations and non-vanishing amplitude determinant for large `ρ`.
* `asympBifMap`, `asympBif_det_eq`, `asympBif_det_ne_zero`, `asympBif_solutions_iff`,
  `asympBif_jacobianDet_branch1`, `asympBif_jacobianDet_branch2`,
  `erratum_printed_bif2_jacobian_branch2`: asymptotic bifurcation solutions, Jacobian determinants,
  and verification of the copy-paste erratum in the printed branch-2 Jacobian matrix.

## Source correspondence

* `P7.tex` (`arXiv:2401.14227v1`), Section 4 (`m1`, `m2`, `m4`,
  `eq.34d`, `bif2`, lines 386–559).

## Axioms

All results are proved under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14227

open Real Filter Topology MeasureTheory

/-! ### Private Helpers on the Unperturbed Action-Angle Profiles -/

private lemma abs_sqrt_one_sub_sq_mul_cos_lt_one {I : ℝ} (hI : I ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ) :
    |Real.sqrt (1 - I ^ 2) * Real.cos φ| < 1 := by
  have hs_lt : Real.sqrt (1 - I ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [hI.1, hI.2]
  have hs_nn : 0 ≤ Real.sqrt (1 - I ^ 2) := Real.sqrt_nonneg _
  rw [abs_mul, abs_of_nonneg hs_nn]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hs_nn (Real.abs_cos_le_one φ)) hs_lt

private lemma aaTheta_mem_Ioo {I : ℝ} (hI : I ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ) :
    aaTheta I φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have habs := abs_lt.mp (abs_sqrt_one_sub_sq_mul_cos_lt_one hI φ)
  rw [aaTheta_def]
  exact ⟨by linarith [Real.arccos_pos.mpr habs.2], by linarith [Real.arccos_lt_pi.mpr habs.1]⟩

private lemma sin_unpertTheta_pos {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) (τ : ℝ) :
    0 < Real.sin (unpertTheta k P ρ τ) := by
  have hmem := aaTheta_mem_Ioo (resonantK_mem_Ioo hk hP hρ) (P * τ)
  rw [unpertTheta_def]
  exact Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])

private lemma cos_unpertTheta_pos {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) (τ : ℝ) :
    0 < Real.cos (unpertTheta k P ρ τ) := by
  have hmem := aaTheta_mem_Ioo (resonantK_mem_Ioo hk hP hρ) (P * τ)
  rw [unpertTheta_def]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩

private lemma firstIntegral_aaOrbit {I : ℝ} (hI : I ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ) :
    firstIntegral (aaTheta I φ) (aaDelta I φ) = I := by
  have hI0 : 0 < I := hI.1
  have h1 : 0 ≤ 1 - I ^ 2 := by nlinarith [hI.1, hI.2]
  have hsin2 : Real.sin (2 * aaTheta I φ) =
      Real.sqrt (1 - (Real.sqrt (1 - I ^ 2) * Real.cos φ) ^ 2) := by
    rw [aaTheta_def, show 2 * ((1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ)) =
        Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ) by ring, Real.sin_arccos]
  have hrad : 1 - (Real.sqrt (1 - I ^ 2) * Real.cos φ) ^ 2 =
      I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1,
      show Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]; ring
  have hrad_pos : 0 < I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2 := by positivity
  have hsinDelta : Real.sin (aaDelta I φ) =
      1 / Real.sqrt (1 + ((Real.sqrt (1 - I ^ 2) / I) * Real.sin φ) ^ 2) := by
    rw [aaDelta_def, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp [Real.cos_arctan]
  have hu : 1 + ((Real.sqrt (1 - I ^ 2) / I) * Real.sin φ) ^ 2 =
      (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) / I ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt h1]; field_simp [hI0.ne']
  rw [firstIntegral_def, hsin2, hrad, hsinDelta, hu, Real.sqrt_div hrad_pos.le,
    Real.sqrt_sq hI0.le]
  have hne : Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad_pos).ne'
  field_simp [hne, hI0.ne']

private lemma firstIntegral_unpertOrbit {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) (τ : ℝ) :
    firstIntegral (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) = resonantK k P ρ := by
  rw [unpertTheta_def, unpertDelta_def]
  exact firstIntegral_aaOrbit (resonantK_mem_Ioo hk hP hρ) (P * τ)

private lemma continuous_unpertTheta (k : ℕ) (P ρ : ℝ) :
    Continuous (fun τ ↦ unpertTheta k P ρ τ) := by
  have heq : (fun τ ↦ unpertTheta k P ρ τ) =
      fun τ ↦ (1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) :=
    funext fun τ ↦ by rw [unpertTheta_def, aaTheta_def]
  rw [heq]; fun_prop

private lemma continuous_unpertDelta (k : ℕ) (P ρ : ℝ) :
    Continuous (fun τ ↦ unpertDelta k P ρ τ) := by
  have heq : (fun τ ↦ unpertDelta k P ρ τ) =
      fun τ ↦ Real.pi / 2 +
        Real.arctan ((Real.sqrt (1 - resonantK k P ρ ^ 2) / resonantK k P ρ) * Real.sin (P * τ)) :=
    funext fun τ ↦ by rw [unpertDelta_def, aaDelta_def]
  rw [heq]; fun_prop

private lemma unpertTheta_symm (k : ℕ) {P : ℝ} (hP : P ≠ 0) (ρ τ : ℝ) :
    unpertTheta k P ρ (forcingPeriod P - τ) = unpertTheta k P ρ τ := by
  rw [unpertTheta_def, unpertTheta_def, aaTheta_def, aaTheta_def,
    show P * (forcingPeriod P - τ) = 2 * Real.pi - P * τ by
      rw [forcingPeriod_def]; field_simp [hP], Real.cos_two_pi_sub]

private lemma unpertDelta_symm (k : ℕ) {P : ℝ} (hP : P ≠ 0) (ρ τ : ℝ) :
    unpertDelta k P ρ (forcingPeriod P - τ) = Real.pi - unpertDelta k P ρ τ := by
  rw [unpertDelta_def, unpertDelta_def, aaDelta_def, aaDelta_def,
    show P * (forcingPeriod P - τ) = 2 * Real.pi - P * τ by
      rw [forcingPeriod_def]; field_simp [hP], Real.sin_two_pi_sub, mul_neg, Real.arctan_neg]
  ring

private lemma intervalIntegral_add_const_mul {a b c₁ c₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    ∫ τ in a..b, (c₁ * f₁ τ + c₂ * f₂ τ) =
      c₁ * (∫ τ in a..b, f₁ τ) + c₂ * (∫ τ in a..b, f₂ τ) := by
  rw [intervalIntegral.integral_add
      ((h₁.intervalIntegrable a b).const_mul c₁)
      ((h₂.intervalIntegrable a b).const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma hasDerivAt_resonantK (k : ℕ) (P : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (resonantK k P) (-(8 * (k : ℝ) ^ 3 * P ^ 4) / ρ ^ 3) ρ := by
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
  have hmul : HasDerivAt (resonantK k P)
      (4 * (k : ℝ) ^ 3 * P ^ 4 * (-(2 * ρ) / (ρ ^ 2) ^ 2)) ρ :=
    ((hpow.inv (pow_ne_zero 2 hρ)).const_mul (4 * (k : ℝ) ^ 3 * P ^ 4)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by rw [resonantK_def, div_eq_mul_inv]; rfl)
  convert hmul using 1
  field_simp [hρ]; ring

private lemma hasDerivAt_sqrt_one_sub_K_sq {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) :
    HasDerivAt (fun r ↦ Real.sqrt (1 - resonantK k P r ^ 2))
      (-(resonantK k P ρ * (-(8 * (k : ℝ) ^ 3 * P ^ 4) / ρ ^ 3)) /
        Real.sqrt (1 - resonantK k P ρ ^ 2)) ρ := by
  have hK := resonantK_mem_Ioo hk hP hρ
  have hρ_pos : 0 < ρ := (rhoThreshold_pos hk hP).trans hρ
  have h1 : 0 < 1 - resonantK k P ρ ^ 2 := by nlinarith [hK.1, hK.2]
  have hs1 : Real.sqrt (1 - resonantK k P ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have h1K : HasDerivAt (fun r ↦ 1 - resonantK k P r ^ 2)
      (-(2 * resonantK k P ρ * (-(8 * (k : ℝ) ^ 3 * P ^ 4) / ρ ^ 3))) ρ := by
    have hsub := ((hasDerivAt_const ρ (1 : ℝ)).sub
      ((hasDerivAt_resonantK k P hρ_pos.ne').pow 2)).congr_of_eventuallyEq
      (f₁ := fun r ↦ 1 - resonantK k P r ^ 2) (Eventually.of_forall fun _ ↦ rfl)
    convert hsub using 1; ring
  have hcomp := ((Real.hasDerivAt_sqrt h1.ne').comp ρ h1K).congr_of_eventuallyEq
    (f₁ := fun r ↦ Real.sqrt (1 - resonantK k P r ^ 2)) (Eventually.of_forall fun _ ↦ rfl)
  convert hcomp using 1
  field_simp [hs1]

private lemma hasDerivAt_unpertTheta {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) (τ : ℝ) :
    HasDerivAt (fun r ↦ unpertTheta k P r τ)
      (resonantK k P ρ * (-(8 * (k : ℝ) ^ 3 * P ^ 4) / ρ ^ 3) * Real.cos (P * τ) /
        (2 * Real.sqrt (1 - resonantK k P ρ ^ 2) *
          Real.sqrt (1 - (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) ^ 2))) ρ := by
  have hK := resonantK_mem_Ioo hk hP hρ
  have h1 : 0 < 1 - resonantK k P ρ ^ 2 := by nlinarith [hK.1, hK.2]
  have habs := abs_lt.mp (abs_sqrt_one_sub_sq_mul_cos_lt_one hK (P * τ))
  have harg := (hasDerivAt_sqrt_one_sub_K_sq hk hP hρ).mul_const (Real.cos (P * τ))
  have hfull : HasDerivAt (fun r ↦ unpertTheta k P r τ) _ ρ :=
    (((Real.hasDerivAt_arccos habs.1.ne' habs.2.ne).comp ρ harg).const_mul
      (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp only; rw [unpertTheta_def, aaTheta_def]; rfl)
  convert hfull using 1
  have hs1 : Real.sqrt (1 - resonantK k P ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (1 - (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [habs.1, habs.2])).ne'
  field_simp [hs1, hs2]

private lemma hasDerivAt_unpertDelta {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) (τ : ℝ) :
    HasDerivAt (fun r ↦ unpertDelta k P r τ)
      (-(-(8 * (k : ℝ) ^ 3 * P ^ 4) / ρ ^ 3) * Real.sin (P * τ) /
        (Real.sqrt (1 - resonantK k P ρ ^ 2) *
          (resonantK k P ρ ^ 2 + (1 - resonantK k P ρ ^ 2) * Real.sin (P * τ) ^ 2))) ρ := by
  have hK := resonantK_mem_Ioo hk hP hρ
  have hKpos : 0 < resonantK k P ρ := hK.1
  have hρ_pos : 0 < ρ := (rhoThreshold_pos hk hP).trans hρ
  have h1 : 0 < 1 - resonantK k P ρ ^ 2 := by nlinarith [hK.1, hK.2]
  have hs1 : Real.sqrt (1 - resonantK k P ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hdiv' : HasDerivAt (fun r ↦ Real.sqrt (1 - resonantK k P r ^ 2) / resonantK k P r)
      (-(-(8 * (k : ℝ) ^ 3 * P ^ 4) / ρ ^ 3) /
        (resonantK k P ρ ^ 2 * Real.sqrt (1 - resonantK k P ρ ^ 2))) ρ := by
    have hdiv := ((hasDerivAt_sqrt_one_sub_K_sq hk hP hρ).div
      (hasDerivAt_resonantK k P hρ_pos.ne') hKpos.ne').congr_of_eventuallyEq
      (f₁ := fun r ↦ Real.sqrt (1 - resonantK k P r ^ 2) / resonantK k P r)
      (Eventually.of_forall fun _ ↦ rfl)
    convert hdiv using 1
    have hsq := Real.sq_sqrt h1.le
    field_simp [hs1, hKpos.ne']; nlinarith [hsq]
  have hfull : HasDerivAt (fun r ↦ unpertDelta k P r τ) _ ρ :=
    ((hasDerivAt_const ρ (Real.pi / 2)).add ((Real.hasDerivAt_arctan _).comp ρ
      (hdiv'.mul_const (Real.sin (P * τ))))).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp only; rw [unpertDelta_def, aaDelta_def]; rfl)
  convert hfull using 1
  have hden : 0 < resonantK k P ρ ^ 2 + (1 - resonantK k P ρ ^ 2) * Real.sin (P * τ) ^ 2 := by
    positivity
  have h1u : 1 + (Real.sqrt (1 - resonantK k P ρ ^ 2) / resonantK k P ρ * Real.sin (P * τ)) ^ 2 =
      (resonantK k P ρ ^ 2 + (1 - resonantK k P ρ ^ 2) * Real.sin (P * τ) ^ 2) /
        resonantK k P ρ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt h1.le]; field_simp [hKpos.ne']
  rw [h1u]; field_simp [hs1, hKpos.ne', hden.ne']; ring

/-! ### Section 1: Melnikov Reductions and Explicit Integrands -/

/-- Differentiating `I(θ(ρ, τ), Δ(ρ, τ)) = K(ρ)` with respect to `ρ` yields the chain-rule
identity `(∂I/∂θ)(∂θ/∂ρ) + (∂I/∂Δ)(∂Δ/∂ρ) = K'(ρ)` independently of `τ`. -/
theorem deriv_firstIntegral_unpertOrbit_rho {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) (τ : ℝ) :
    dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        deriv (fun r ↦ unpertTheta k P r τ) ρ +
      dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        deriv (fun r ↦ unpertDelta k P r τ) ρ =
      deriv (resonantK k P) ρ := by
  have hθ' := (hasDerivAt_unpertTheta hk hP hρ τ).differentiableAt.hasDerivAt
  have hΔ' := (hasDerivAt_unpertDelta hk hP hρ τ).differentiableAt.hasDerivAt
  have hI : HasDerivAt (fun r ↦ firstIntegral (unpertTheta k P r τ) (unpertDelta k P r τ))
      (dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
          deriv (fun r ↦ unpertTheta k P r τ) ρ +
        dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
          deriv (fun r ↦ unpertDelta k P r τ) ρ) ρ := by
    have hmul := ((hθ'.const_mul 2).sin.mul hΔ'.sin).congr_of_eventuallyEq
      (f₁ := fun r ↦ firstIntegral (unpertTheta k P r τ) (unpertDelta k P r τ))
      (Eventually.of_forall fun r ↦ firstIntegral_def _ _)
    convert hmul using 1; rw [dFirstIntegral_dTheta_def, dFirstIntegral_dDelta_def]; ring
  have hev : (fun r ↦ firstIntegral (unpertTheta k P r τ) (unpertDelta k P r τ)) =ᶠ[𝓝 ρ]
      resonantK k P := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr; exact firstIntegral_unpertOrbit hk hP hr τ
  have hK' := (hasDerivAt_resonantK k P ((rhoThreshold_pos hk hP).trans hρ).ne').differentiableAt
    |>.hasDerivAt
  exact (hI.congr_of_eventuallyEq hev.symm).unique hK'

private lemma continuous_melnikov11_integrand {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    Continuous (fun τ ↦
      dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g11 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
      dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g21 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by
  have hθc := continuous_unpertTheta k P ρ
  have hΔc := continuous_unpertDelta k P ρ
  have hsin_ne : ∀ τ, Real.sin (unpertTheta k P ρ τ) ≠ 0 :=
    fun τ ↦ (sin_unpertTheta_pos hk hP hρ τ).ne'
  simp_rw [dFirstIntegral_dTheta_def, dFirstIntegral_dDelta_def, g11_def, g21_def]
  fun_prop (disch := assumption)

private lemma continuous_melnikov12_integrand {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    Continuous (fun τ ↦
      dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g12 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
      dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g22 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by
  have hθc := continuous_unpertTheta k P ρ
  have hΔc := continuous_unpertDelta k P ρ
  have hcos_ne : ∀ τ, Real.cos (unpertTheta k P ρ τ) ≠ 0 :=
    fun τ ↦ (cos_unpertTheta_pos hk hP hρ τ).ne'
  simp_rw [dFirstIntegral_dTheta_def, dFirstIntegral_dDelta_def, g12_def, g22_def]
  fun_prop (disch := assumption)

private lemma continuous_g31_unpert (k : ℕ) (P β₁ ρ : ℝ) :
    Continuous (fun τ ↦ g31 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by
  have hθc := continuous_unpertTheta k P ρ; simp_rw [g31_def]; fun_prop

private lemma continuous_g32_unpert (k : ℕ) (P β₁ ρ : ℝ) :
    Continuous (fun τ ↦ g32 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by
  have hθc := continuous_unpertTheta k P ρ; have hΔc := continuous_unpertDelta k P ρ
  simp_rw [g32_def]; fun_prop

/-- The first Melnikov component `M₁(β₁, ρ)` equals the full period integral involving the
`ρ`-derivatives of the unperturbed orbit `(θ(ρ, τ), Δ(ρ, τ))`. -/
theorem melnikovM1_eq_integral {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (μ₁ μ₂ β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    melnikovM1 k P μ₁ μ₂ β₁ ρ =
      ∫ τ in (0 : ℝ)..(forcingPeriod P),
        (dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            (ρ⁻¹ * g1 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) +
          dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            (ρ⁻¹ * g2 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) -
          dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            deriv (fun r ↦ unpertTheta k P r τ) ρ *
            g3 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ -
          dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            deriv (fun r ↦ unpertDelta k P r τ) ρ *
            g3 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by
  have hf1 : Continuous (fun τ ↦
      dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g1 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
      dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g2 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by
    exact (((continuous_const (y := μ₁)).mul (continuous_melnikov11_integrand hk hP β₁ hρ)).add
      ((continuous_const (y := μ₂)).mul (continuous_melnikov12_integrand hk hP β₁ hρ))).congr
      fun τ ↦ by simp only [Pi.add_apply, Pi.mul_apply, g1_def, g2_def]; ring
  have hf2 : Continuous (fun τ ↦
      g3 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) :=
    (((continuous_const (y := μ₁)).mul (continuous_g31_unpert k P β₁ ρ)).add
      ((continuous_const (y := μ₂)).mul (continuous_g32_unpert k P β₁ ρ))).congr
      fun τ ↦ by simp only [Pi.add_apply, Pi.mul_apply, g3_def]
  rw [melnikovM1_def, melnikovBar1_def, melnikovBar2_def,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      ((hf1.intervalIntegrable _ _).const_mul _) ((hf2.intervalIntegrable _ _).const_mul _)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← deriv_firstIntegral_unpertOrbit_rho hk hP hρ τ]; ring

/-- For nonzero `ρ`, the original Melnikov vector `(M₁, M₂)` vanishes if and only if the
reduced Melnikov vector `(\bar M₁, \bar M₂)` vanishes. -/
theorem melnikovM_zero_iff_melnikovBar_zero (k : ℕ) (P μ₁ μ₂ β₁ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (melnikovM1 k P μ₁ μ₂ β₁ ρ = 0 ∧ melnikovM2 k P μ₁ μ₂ β₁ ρ = 0) ↔
      (melnikovBar1 k P μ₁ μ₂ β₁ ρ = 0 ∧ melnikovBar2 k P μ₁ μ₂ β₁ ρ = 0) := by
  rw [melnikovM1_def, melnikovM2_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h2, mul_zero, sub_zero, mul_eq_zero, inv_eq_zero] at h1
    exact h1.resolve_left hρ
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; ring, h2⟩

/-- The reduced first Melnikov function is linear in `(μ₁, μ₂)`:
`\bar M₁ = μ₁ \bar M₁₁ + μ₂ \bar M₁₂`. -/
theorem melnikovBar1_eq_linear {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (μ₁ μ₂ β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    melnikovBar1 k P μ₁ μ₂ β₁ ρ =
      μ₁ * melnikovBar11 k P β₁ ρ + μ₂ * melnikovBar12 k P β₁ ρ := by
  rw [melnikovBar1_def, melnikovBar11_def, melnikovBar12_def,
    ← intervalIntegral_add_const_mul
      (continuous_melnikov11_integrand hk hP β₁ hρ)
      (continuous_melnikov12_integrand hk hP β₁ hρ)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [g1_def, g2_def]; ring

/-- The reduced second Melnikov function is linear in `(μ₁, μ₂)`:
`\bar M₂ = μ₁ \bar M₂₁ + μ₂ \bar M₂₂`. -/
theorem melnikovBar2_eq_linear (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) :
    melnikovBar2 k P μ₁ μ₂ β₁ ρ =
      μ₁ * melnikovBar21 k P β₁ ρ + μ₂ * melnikovBar22 k P β₁ ρ := by
  rw [melnikovBar2_def, melnikovBar21_def, melnikovBar22_def,
    ← intervalIntegral_add_const_mul
      (continuous_g31_unpert k P β₁ ρ) (continuous_g32_unpert k P β₁ ρ)]
  exact intervalIntegral.integral_congr fun τ _ ↦ g3_def ..

/-- Explicit trigonometric integral form of `\bar M₁₁(β₁, ρ)` after cancelling `sin θ` against
`sin (2θ) = 2 sin θ cos θ`. -/
theorem melnikovBar11_eq_explicit {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    melnikovBar11 k P β₁ ρ =
      -(∫ τ in (0 : ℝ)..(forcingPeriod P),
        (2 * Real.cos (2 * unpertTheta k P ρ τ) * Real.sin (unpertDelta k P ρ τ) *
            Real.cos (unpertTheta k P ρ τ) * Real.cos (P * τ) *
            Real.cos ((k : ℝ) * P * τ + β₁) +
          2 * Real.cos (unpertTheta k P ρ τ) * Real.cos (unpertDelta k P ρ τ) *
            Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ + β₁))) := by
  rw [melnikovBar11_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hsin_ne : Real.sin (unpertTheta k P ρ τ) ≠ 0 := (sin_unpertTheta_pos hk hP hρ τ).ne'
  rw [dFirstIntegral_dTheta_def, dFirstIntegral_dDelta_def, g11_def, g21_def, Real.sin_two_mul]
  field_simp [hsin_ne]; ring

/-- Explicit trigonometric integral form of `\bar M₁₂(β₁, ρ)` after cancelling `cos θ` against
`sin (2θ) = 2 sin θ cos θ`. -/
theorem melnikovBar12_eq_explicit {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    melnikovBar12 k P β₁ ρ =
      ∫ τ in (0 : ℝ)..(forcingPeriod P),
        (2 * Real.cos (2 * unpertTheta k P ρ τ) * Real.sin (unpertDelta k P ρ τ) *
            Real.sin (unpertTheta k P ρ τ) * Real.cos (P * τ) *
            Real.cos ((k : ℝ) * P * τ + unpertDelta k P ρ τ + β₁) +
          2 * Real.sin (unpertTheta k P ρ τ) * Real.cos (unpertDelta k P ρ τ) *
            Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ + unpertDelta k P ρ τ + β₁)) := by
  rw [melnikovBar12_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hcos_ne : Real.cos (unpertTheta k P ρ τ) ≠ 0 := (cos_unpertTheta_pos hk hP hρ τ).ne'
  rw [dFirstIntegral_dTheta_def, dFirstIntegral_dDelta_def, g12_def, g22_def, Real.sin_two_mul]
  field_simp [hcos_ne]

/-! ### Section 2: Exact Finite-Amplitude Time-Reversal Factorization -/

/-- Phase-zero Melnikov amplitude `A₁₁(ρ) = \bar M₁₁(0, ρ)`. -/
def melnikovA₁₁ (k : ℕ) (P ρ : ℝ) : ℝ := melnikovBar11 k P 0 ρ

theorem melnikovA₁₁_def (k : ℕ) (P ρ : ℝ) : melnikovA₁₁ k P ρ = melnikovBar11 k P 0 ρ := by rfl

/-- Quarter-period Melnikov amplitude `B₁₂(ρ) = \bar M₁₂(π / 2, ρ)`. -/
def melnikovB₁₂ (k : ℕ) (P ρ : ℝ) : ℝ := melnikovBar12 k P (Real.pi / 2) ρ

theorem melnikovB₁₂_def (k : ℕ) (P ρ : ℝ) :
    melnikovB₁₂ k P ρ = melnikovBar12 k P (Real.pi / 2) ρ := by rfl

/-- Phase-zero Melnikov amplitude `A₂₁(ρ) = \bar M₂₁(0, ρ)`. -/
def melnikovA₂₁ (k : ℕ) (P ρ : ℝ) : ℝ := melnikovBar21 k P 0 ρ

theorem melnikovA₂₁_def (k : ℕ) (P ρ : ℝ) : melnikovA₂₁ k P ρ = melnikovBar21 k P 0 ρ := by rfl

/-- Quarter-period Melnikov amplitude `B₂₂(ρ) = \bar M₂₂(π / 2, ρ)`. -/
def melnikovB₂₂ (k : ℕ) (P ρ : ℝ) : ℝ := melnikovBar22 k P (Real.pi / 2) ρ

theorem melnikovB₂₂_def (k : ℕ) (P ρ : ℝ) :
    melnikovB₂₂ k P ρ = melnikovBar22 k P (Real.pi / 2) ρ := by rfl

private lemma integral_eq_zero_of_symm_neg {T : ℝ} {f : ℝ → ℝ} (hf : ∀ τ, f (T - τ) = -f τ) :
    ∫ τ in (0 : ℝ)..T, f τ = 0 := by
  have h1 := intervalIntegral.integral_comp_sub_left f T (a := 0) (b := T)
  simp only [sub_self, sub_zero] at h1
  have h2 : (∫ τ in (0 : ℝ)..T, f (T - τ)) = -(∫ τ in (0 : ℝ)..T, f τ) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun τ _ ↦ hf τ
  linarith

private lemma cos_kP_symm (k : ℕ) {P : ℝ} (hP : P ≠ 0) (τ : ℝ) :
    Real.cos ((k : ℝ) * P * (forcingPeriod P - τ)) = Real.cos ((k : ℝ) * P * τ) := by
  rw [show (k : ℝ) * P * (forcingPeriod P - τ) =
      -((k : ℝ) * P * τ) + (k : ℕ) * (2 * Real.pi) by rw [forcingPeriod_def]; field_simp [hP]; ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_neg]

private lemma sin_kP_symm (k : ℕ) {P : ℝ} (hP : P ≠ 0) (τ : ℝ) :
    Real.sin ((k : ℝ) * P * (forcingPeriod P - τ)) = -Real.sin ((k : ℝ) * P * τ) := by
  rw [show (k : ℝ) * P * (forcingPeriod P - τ) =
      -((k : ℝ) * P * τ) + (k : ℕ) * (2 * Real.pi) by rw [forcingPeriod_def]; field_simp [hP]; ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_neg]

private lemma cos_kP_add_delta_symm (k : ℕ) {P : ℝ} (hP : P ≠ 0) (ρ τ : ℝ) :
    Real.cos ((k : ℝ) * P * (forcingPeriod P - τ) + unpertDelta k P ρ (forcingPeriod P - τ)) =
      -Real.cos ((k : ℝ) * P * τ + unpertDelta k P ρ τ) := by
  rw [unpertDelta_symm k hP ρ τ,
    show (k : ℝ) * P * (forcingPeriod P - τ) + (Real.pi - unpertDelta k P ρ τ) =
      (Real.pi - ((k : ℝ) * P * τ + unpertDelta k P ρ τ)) + (k : ℕ) * (2 * Real.pi) by
        rw [forcingPeriod_def]; field_simp [hP]; ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]

private lemma sin_kP_add_delta_symm (k : ℕ) {P : ℝ} (hP : P ≠ 0) (ρ τ : ℝ) :
    Real.sin ((k : ℝ) * P * (forcingPeriod P - τ) + unpertDelta k P ρ (forcingPeriod P - τ)) =
      Real.sin ((k : ℝ) * P * τ + unpertDelta k P ρ τ) := by
  rw [unpertDelta_symm k hP ρ τ,
    show (k : ℝ) * P * (forcingPeriod P - τ) + (Real.pi - unpertDelta k P ρ τ) =
      (Real.pi - ((k : ℝ) * P * τ + unpertDelta k P ρ τ)) + (k : ℕ) * (2 * Real.pi) by
        rw [forcingPeriod_def]; field_simp [hP]; ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]

/-- Exact time-reversal factorization `\bar M₁₁(β₁, ρ) = A₁₁(ρ) cos β₁` for all finite `ρ` above
threshold. -/
theorem melnikovBar11_eq_mul_cos {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    melnikovBar11 k P β₁ ρ = melnikovA₁₁ k P ρ * Real.cos β₁ := by
  have hθc := continuous_unpertTheta k P ρ; have hΔc := continuous_unpertDelta k P ρ
  let fC : ℝ → ℝ := fun τ ↦
    2 * Real.cos (2 * unpertTheta k P ρ τ) * Real.sin (unpertDelta k P ρ τ) *
        Real.cos (unpertTheta k P ρ τ) * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ) +
      2 * Real.cos (unpertTheta k P ρ τ) * Real.cos (unpertDelta k P ρ τ) *
        Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ)
  let fS : ℝ → ℝ := fun τ ↦
    -(2 * Real.cos (2 * unpertTheta k P ρ τ) * Real.sin (unpertDelta k P ρ τ) *
        Real.cos (unpertTheta k P ρ τ) * Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ)) +
      2 * Real.cos (unpertTheta k P ρ τ) * Real.cos (unpertDelta k P ρ τ) *
        Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ)
  have hfC : Continuous fC := by dsimp only [fC]; fun_prop
  have hfS : Continuous fS := by dsimp only [fS]; fun_prop
  have hzero : ∫ τ in (0 : ℝ)..(forcingPeriod P), fS τ = 0 := by
    refine integral_eq_zero_of_symm_neg fun τ ↦ ?_; dsimp only [fS]
    rw [unpertTheta_symm k hP.ne' ρ τ, unpertDelta_symm k hP.ne' ρ τ,
      show P * (forcingPeriod P - τ) = 2 * Real.pi - P * τ by
        rw [forcingPeriod_def]; field_simp [hP.ne'],
      Real.cos_two_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub,
      cos_kP_symm k hP.ne' τ, sin_kP_symm k hP.ne' τ]; ring
  have hsplit : ∀ b : ℝ, melnikovBar11 k P b ρ =
      -(Real.cos b * ∫ τ in (0 : ℝ)..(forcingPeriod P), fC τ) := fun b ↦ by
    rw [melnikovBar11_eq_explicit hk hP b hρ,
      intervalIntegral.integral_congr fun τ _ ↦ show _ = Real.cos b * fC τ + Real.sin b * fS τ by
        dsimp only [fC, fS]; rw [Real.cos_add ((k : ℝ) * P * τ) b,
          Real.sin_add ((k : ℝ) * P * τ) b]; ring,
      intervalIntegral_add_const_mul hfC hfS, hzero, mul_zero, add_zero]
  rw [melnikovA₁₁_def, hsplit β₁, hsplit 0, Real.cos_zero]; ring

/-- Exact time-reversal factorization `\bar M₁₂(β₁, ρ) = B₁₂(ρ) sin β₁` for all finite `ρ` above
threshold. -/
theorem melnikovBar12_eq_mul_sin {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    melnikovBar12 k P β₁ ρ = melnikovB₁₂ k P ρ * Real.sin β₁ := by
  have hθc := continuous_unpertTheta k P ρ; have hΔc := continuous_unpertDelta k P ρ
  let fC : ℝ → ℝ := fun τ ↦
    2 * Real.cos (2 * unpertTheta k P ρ τ) * Real.sin (unpertDelta k P ρ τ) *
        Real.sin (unpertTheta k P ρ τ) * Real.cos (P * τ) *
        Real.cos ((k : ℝ) * P * τ + unpertDelta k P ρ τ) +
      2 * Real.sin (unpertTheta k P ρ τ) * Real.cos (unpertDelta k P ρ τ) *
        Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ + unpertDelta k P ρ τ)
  let fS : ℝ → ℝ := fun τ ↦
    -(2 * Real.cos (2 * unpertTheta k P ρ τ) * Real.sin (unpertDelta k P ρ τ) *
        Real.sin (unpertTheta k P ρ τ) * Real.cos (P * τ) *
        Real.sin ((k : ℝ) * P * τ + unpertDelta k P ρ τ)) +
      2 * Real.sin (unpertTheta k P ρ τ) * Real.cos (unpertDelta k P ρ τ) *
        Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + unpertDelta k P ρ τ)
  have hfC : Continuous fC := by dsimp only [fC]; fun_prop
  have hfS : Continuous fS := by dsimp only [fS]; fun_prop
  have hzero : ∫ τ in (0 : ℝ)..(forcingPeriod P), fC τ = 0 := by
    refine integral_eq_zero_of_symm_neg fun τ ↦ ?_; dsimp only [fC]
    rw [unpertTheta_symm k hP.ne' ρ τ, cos_kP_add_delta_symm k hP.ne' ρ τ,
      sin_kP_add_delta_symm k hP.ne' ρ τ, unpertDelta_symm k hP.ne' ρ τ,
      show P * (forcingPeriod P - τ) = 2 * Real.pi - P * τ by
        rw [forcingPeriod_def]; field_simp [hP.ne'],
      Real.cos_two_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub]; ring
  have hsplit : ∀ b : ℝ, melnikovBar12 k P b ρ =
      Real.sin b * ∫ τ in (0 : ℝ)..(forcingPeriod P), fS τ := fun b ↦ by
    rw [melnikovBar12_eq_explicit hk hP b hρ,
      intervalIntegral.integral_congr fun τ _ ↦ show _ = Real.cos b * fC τ + Real.sin b * fS τ by
        dsimp only [fC, fS]
        rw [Real.cos_add ((k : ℝ) * P * τ + unpertDelta k P ρ τ) b,
          Real.sin_add ((k : ℝ) * P * τ + unpertDelta k P ρ τ) b]; ring,
      intervalIntegral_add_const_mul hfC hfS, hzero, mul_zero, zero_add]
  rw [melnikovB₁₂_def, hsplit β₁, hsplit (Real.pi / 2), Real.sin_pi_div_two]; ring

/-- Exact time-reversal factorization `\bar M₂₁(β₁, ρ) = A₂₁(ρ) cos β₁`. -/
theorem melnikovBar21_eq_mul_cos {k : ℕ} {P : ℝ} (hP : 0 < P) (β₁ ρ : ℝ) :
    melnikovBar21 k P β₁ ρ = melnikovA₂₁ k P ρ * Real.cos β₁ := by
  have hθc := continuous_unpertTheta k P ρ
  let fC : ℝ → ℝ := fun τ ↦
    -Real.sin (unpertTheta k P ρ τ) * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ)
  let fS : ℝ → ℝ := fun τ ↦
    Real.sin (unpertTheta k P ρ τ) * Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ)
  have hfC : Continuous fC := by dsimp only [fC]; fun_prop
  have hfS : Continuous fS := by dsimp only [fS]; fun_prop
  have hzero : ∫ τ in (0 : ℝ)..(forcingPeriod P), fS τ = 0 := by
    refine integral_eq_zero_of_symm_neg fun τ ↦ ?_; dsimp only [fS]
    rw [unpertTheta_symm k hP.ne' ρ τ,
      show P * (forcingPeriod P - τ) = 2 * Real.pi - P * τ by
        rw [forcingPeriod_def]; field_simp [hP.ne'],
      Real.cos_two_pi_sub, sin_kP_symm k hP.ne' τ]; ring
  have hsplit : ∀ b : ℝ, melnikovBar21 k P b ρ =
      Real.cos b * ∫ τ in (0 : ℝ)..(forcingPeriod P), fC τ := fun b ↦ by
    rw [melnikovBar21_def,
      intervalIntegral.integral_congr fun τ _ ↦ show _ = Real.cos b * fC τ + Real.sin b * fS τ by
        dsimp only [fC, fS]; rw [g31_def, Real.cos_add ((k : ℝ) * P * τ) b]; ring,
      intervalIntegral_add_const_mul hfC hfS, hzero, mul_zero, add_zero]
  rw [melnikovA₂₁_def, hsplit β₁, hsplit 0, Real.cos_zero]; ring

/-- Exact time-reversal factorization `\bar M₂₂(β₁, ρ) = B₂₂(ρ) sin β₁`. -/
theorem melnikovBar22_eq_mul_sin {k : ℕ} {P : ℝ} (hP : 0 < P) (β₁ ρ : ℝ) :
    melnikovBar22 k P β₁ ρ = melnikovB₂₂ k P ρ * Real.sin β₁ := by
  have hθc := continuous_unpertTheta k P ρ; have hΔc := continuous_unpertDelta k P ρ
  let fC : ℝ → ℝ := fun τ ↦
    -Real.cos (unpertTheta k P ρ τ) * Real.cos (P * τ) *
      Real.cos ((k : ℝ) * P * τ + unpertDelta k P ρ τ)
  let fS : ℝ → ℝ := fun τ ↦
    Real.cos (unpertTheta k P ρ τ) * Real.cos (P * τ) *
      Real.sin ((k : ℝ) * P * τ + unpertDelta k P ρ τ)
  have hfC : Continuous fC := by dsimp only [fC]; fun_prop
  have hfS : Continuous fS := by dsimp only [fS]; fun_prop
  have hzero : ∫ τ in (0 : ℝ)..(forcingPeriod P), fC τ = 0 := by
    refine integral_eq_zero_of_symm_neg fun τ ↦ ?_; dsimp only [fC]
    rw [unpertTheta_symm k hP.ne' ρ τ,
      show P * (forcingPeriod P - τ) = 2 * Real.pi - P * τ by
        rw [forcingPeriod_def]; field_simp [hP.ne'],
      Real.cos_two_pi_sub, cos_kP_add_delta_symm k hP.ne' ρ τ]; ring
  have hsplit : ∀ b : ℝ, melnikovBar22 k P b ρ =
      Real.sin b * ∫ τ in (0 : ℝ)..(forcingPeriod P), fS τ := fun b ↦ by
    rw [melnikovBar22_def,
      intervalIntegral.integral_congr fun τ _ ↦ show _ = Real.cos b * fC τ + Real.sin b * fS τ by
        dsimp only [fC, fS]
        rw [g32_def, Real.cos_add ((k : ℝ) * P * τ + unpertDelta k P ρ τ) b]; ring,
      intervalIntegral_add_const_mul hfC hfS, hzero, mul_zero, zero_add]
  rw [melnikovB₂₂_def, hsplit β₁, hsplit (Real.pi / 2), Real.sin_pi_div_two]; ring

/-- Exact finite-amplitude factorization of the scalar Melnikov determinant:
`\tilde M(β₁, ρ) = ((A₁₁ B₂₂ - B₁₂ A₂₁) / 2) sin(2 β₁)`. -/
theorem melnikovTilde_eq_mul_sin_two {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    (β₁ : ℝ) {ρ : ℝ} (hρ : rhoThreshold k P < ρ) :
    melnikovTilde k P β₁ ρ =
      ((melnikovA₁₁ k P ρ * melnikovB₂₂ k P ρ -
          melnikovB₁₂ k P ρ * melnikovA₂₁ k P ρ) / 2) * Real.sin (2 * β₁) := by
  rw [melnikovTilde_def,
    melnikovBar11_eq_mul_cos hk hP β₁ hρ, melnikovBar12_eq_mul_sin hk hP β₁ hρ,
    melnikovBar21_eq_mul_cos hP β₁ ρ, melnikovBar22_eq_mul_sin hP β₁ ρ,
    Real.sin_two_mul]; ring

/-! ### Section 3: Asymptotic Limits as `ρ → ∞` -/

private lemma tendsto_resonantK_atTop (k : ℕ) (P : ℝ) :
    Tendsto (resonantK k P) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (4 * (k : ℝ) ^ 3 * P ^ 4)
  rw [mul_zero] at h
  exact h.congr fun ρ ↦ by rw [resonantK_def, div_eq_mul_inv]; rfl

private lemma tendsto_sqrt_one_sub_resonantK_sq (k : ℕ) (P : ℝ) :
    Tendsto (fun ρ ↦ Real.sqrt (1 - resonantK k P ρ ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun ρ ↦ 1 - resonantK k P ρ ^ 2) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_resonantK_atTop k P).pow 2)
    rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h
    exact h.congr fun _ ↦ rfl
  have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at h2
  exact h2.congr fun _ ↦ rfl

private lemma tendsto_sqrt_div_resonantK_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    Tendsto (fun ρ ↦ Real.sqrt (1 - resonantK k P ρ ^ 2) / resonantK k P ρ) atTop atTop := by
  have hK0 : Tendsto (resonantK k P) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_resonantK_atTop k P)
      (by filter_upwards [eventually_gt_atTop (rhoThreshold k P)] with ρ hρ
          exact (resonantK_mem_Ioo hk hP hρ).1)
  simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop (by norm_num)
    (tendsto_sqrt_one_sub_resonantK_sq k P) (tendsto_inv_nhdsGT_zero.comp hK0)

private lemma asympTheta_eq_half_arccos_cos {P τ : ℝ} (hP : 0 < P)
    (hτ : τ ∈ Set.Icc (0 : ℝ) (forcingPeriod P)) :
    asympTheta P τ = (1 / 2 : ℝ) * Real.arccos (Real.cos (P * τ)) := by
  rw [asympTheta_def]
  split_ifs with hle
  · have hpi : P * τ ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left hle hP.le; rwa [mul_div_cancel₀ _ hP.ne'] at this
    rw [Real.arccos_cos (mul_nonneg hP.le hτ.1) hpi]; ring
  · push Not at hle
    have h2pi : P * τ ≤ 2 * Real.pi := by
      have hτ2 : τ ≤ 2 * Real.pi / P := by simpa [forcingPeriod_def] using hτ.2
      have := mul_le_mul_of_nonneg_left hτ2 hP.le; rwa [mul_div_cancel₀ _ hP.ne'] at this
    have hpi : Real.pi < P * τ := by
      have := mul_lt_mul_of_pos_left hle hP; rwa [mul_div_cancel₀ _ hP.ne'] at this
    rw [← Real.cos_two_pi_sub (P * τ), Real.arccos_cos (by linarith) (by linarith)]; ring

/-- The unperturbed `θ`-profile converges uniformly to `asympTheta P` on `[0, 2π / P]` as
`ρ → ∞`. -/
theorem tendstoUniformlyOn_unpertTheta_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    ∀ ε > 0, ∃ R, ∀ ρ ≥ R, ∀ τ ∈ Set.Icc (0 : ℝ) (forcingPeriod P),
      |unpertTheta k P ρ τ - asympTheta P τ| < ε := by
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (Real.continuous_arccos.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (2 * ε) (by linarith)
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (tendsto_sqrt_one_sub_resonantK_sq k P) δ hδ
  refine ⟨max R₁ (rhoThreshold k P + 1), fun ρ hρ τ hτ ↦ ?_⟩
  have hρgt : rhoThreshold k P < ρ := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hρ)
  have habs := abs_lt.mp (abs_sqrt_one_sub_sq_mul_cos_lt_one (resonantK_mem_Ioo hk hP hρgt) (P * τ))
  have hdist : dist (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ))
      (Real.cos (P * τ)) < δ := by
    rw [Real.dist_eq,
      show Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ) - Real.cos (P * τ) =
        (Real.sqrt (1 - resonantK k P ρ ^ 2) - 1) * Real.cos (P * τ) by ring, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (by simpa [Real.dist_eq] using hR₁ ρ (le_trans (le_max_left _ _) hρ))
  have harc := hδ_prop _ ⟨habs.1.le, habs.2.le⟩ _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hdist
  rw [Real.dist_eq] at harc
  rw [unpertTheta_def, aaTheta_def, asympTheta_eq_half_arccos_cos hP hτ,
    show (1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) -
        (1 / 2 : ℝ) * Real.arccos (Real.cos (P * τ)) =
      (1 / 2 : ℝ) * (Real.arccos (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) -
        Real.arccos (Real.cos (P * τ))) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- Pointwise convergence `θ(ρ, τ) → θ(∞, τ)` as `ρ → ∞` for `τ ∈ [0, 2π / P]`. -/
theorem tendsto_unpertTheta_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) (forcingPeriod P)) :
    Tendsto (fun ρ ↦ unpertTheta k P ρ τ) atTop (𝓝 (asympTheta P τ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := tendstoUniformlyOn_unpertTheta_atTop hk hP ε hε
  exact ⟨R, fun ρ hρ ↦ by simpa [Real.dist_eq] using hR ρ hρ τ hτ⟩

/-- Pointwise convergence `Δ(ρ, τ) → Δ(∞, τ)` as `ρ → ∞` for `τ ∈ [0, 2π / P]`. -/
theorem tendsto_unpertDelta_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) (forcingPeriod P)) :
    Tendsto (fun ρ ↦ unpertDelta k P ρ τ) atTop (𝓝 (asympDelta P τ)) := by
  have heq : (fun ρ ↦ unpertDelta k P ρ τ) =
      fun ρ ↦ Real.pi / 2 +
        Real.arctan ((Real.sqrt (1 - resonantK k P ρ ^ 2) / resonantK k P ρ) * Real.sin (P * τ)) :=
    funext fun ρ ↦ by rw [unpertDelta_def, aaDelta_def]
  rw [heq, asympDelta_def]
  split_ifs with h1 h2
  · have hsin : 0 < Real.sin (P * τ) := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hP h1.1) ?_
      have := mul_lt_mul_of_pos_left h1.2 hP; rwa [mul_div_cancel₀ _ hP.ne'] at this
    have harc := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      ((tendsto_sqrt_div_resonantK_atTop hk hP).atTop_mul_const hsin)).congr fun _ ↦ rfl
    have hadd := ((tendsto_const_nhds (x := Real.pi / 2)).add harc).congr fun _ ↦ rfl
    rwa [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hadd
  · have hsin : Real.sin (P * τ) < 0 := by
      have hgt : Real.pi < P * τ := by
        have := mul_lt_mul_of_pos_left h2.1 hP; rwa [mul_div_cancel₀ _ hP.ne'] at this
      have hlt : P * τ < 2 * Real.pi := by
        have := mul_lt_mul_of_pos_left h2.2 hP; rwa [mul_div_cancel₀ _ hP.ne'] at this
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < P * τ - Real.pi) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    have harc := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      ((tendsto_sqrt_div_resonantK_atTop hk hP).atTop_mul_const_of_neg hsin)).congr fun _ ↦ rfl
    have hadd := ((tendsto_const_nhds (x := Real.pi / 2)).add harc).congr fun _ ↦ rfl
    rwa [show Real.pi / 2 + -(Real.pi / 2) = 0 by ring] at hadd
  · have hτ2 : τ ≤ 2 * Real.pi / P := by simpa [forcingPeriod_def] using hτ.2
    have hsin0 : Real.sin (P * τ) = 0 := by
      have hcases : τ = 0 ∨ τ = Real.pi / P ∨ τ = 2 * Real.pi / P := by
        by_contra hne; push Not at hne
        rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
        · exact h1 ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne.1), hlt⟩
        · exact h2 ⟨hgt, lt_of_le_of_ne hτ2 hne.2.2⟩
      rcases hcases with rfl | rfl | rfl
      · simp
      · rw [mul_div_cancel₀ _ hP.ne', Real.sin_pi]
      · rw [mul_div_cancel₀ _ hP.ne', Real.sin_two_pi]
    simp [hsin0]

/-- For every `τ : ℝ`, the partial derivative `∂θ/∂ρ` vanishes as `ρ → ∞`. -/
theorem tendsto_deriv_unpertTheta_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) (τ : ℝ) :
    Tendsto (fun ρ ↦ deriv (fun r ↦ unpertTheta k P r τ) ρ) atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hbound : ∀ᶠ ρ in atTop,
      |deriv (fun r ↦ unpertTheta k P r τ) ρ| ≤
        (4 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 3) / Real.sqrt (1 - resonantK k P ρ ^ 2) := by
    filter_upwards [eventually_gt_atTop (rhoThreshold k P)] with ρ hρ
    have hK := resonantK_mem_Ioo hk hP hρ
    have hKpos : 0 < resonantK k P ρ := hK.1
    have hρ_pos : 0 < ρ := (rhoThreshold_pos hk hP).trans hρ
    have h1 : 0 < 1 - resonantK k P ρ ^ 2 := by nlinarith [hK.1, hK.2]
    rw [(hasDerivAt_unpertTheta hk hP hρ τ).deriv]
    have hrad : 1 - (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) ^ 2 =
        resonantK k P ρ ^ 2 + (1 - resonantK k P ρ ^ 2) * Real.sin (P * τ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1.le,
        show Real.cos (P * τ) ^ 2 = 1 - Real.sin (P * τ) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (P * τ)]]; ring
    have hsqrt_ge : resonantK k P ρ ≤
        Real.sqrt (1 - (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) ^ 2) := by
      refine le_trans (le_of_eq (Real.sqrt_sq hKpos.le).symm) ?_
      rw [hrad]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin (P * τ))])
    have hs1_pos : 0 < Real.sqrt (1 - resonantK k P ρ ^ 2) := Real.sqrt_pos.mpr h1
    have hs2_pos : 0 < Real.sqrt
        (1 - (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) ^ 2) :=
      lt_of_lt_of_le hKpos hsqrt_ge
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (1 - resonantK k P ρ ^ 2) *
        Real.sqrt (1 - (Real.sqrt (1 - resonantK k P ρ ^ 2) * Real.cos (P * τ)) ^ 2)),
      abs_mul, abs_mul, abs_of_pos hKpos, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 8 * (k : ℝ) ^ 3 * P ^ 4),
      abs_of_pos (by positivity : 0 < ρ ^ 3)]
    refine le_trans (div_le_div₀ (by positivity)
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      (by positivity) (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity))) (le_of_eq ?_)
    field_simp [hKpos.ne', hs1_pos.ne', hρ_pos.ne']; ring
  have hpow : Tendsto (fun ρ : ℝ ↦ 4 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 3) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0))).const_mul (4 * (k : ℝ) ^ 3 * P ^ 4)
    rw [mul_zero] at h
    exact h.congr fun ρ ↦ by rw [div_eq_mul_inv]; rfl
  have hlim_top : Tendsto (fun ρ : ℝ ↦ (4 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 3) /
      Real.sqrt (1 - resonantK k P ρ ^ 2)) atTop (𝓝 0) := by
    have hd := hpow.div (tendsto_sqrt_one_sub_resonantK_sq k P) one_ne_zero
    rw [zero_div] at hd
    exact hd.congr fun _ ↦ rfl
  exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbound) hlim_top

/-- For every `τ : ℝ`, the partial derivative `∂Δ/∂ρ` vanishes as `ρ → ∞`. -/
theorem tendsto_deriv_unpertDelta_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) (τ : ℝ) :
    Tendsto (fun ρ ↦ deriv (fun r ↦ unpertDelta k P r τ) ρ) atTop (𝓝 0) := by
  by_cases hsin : Real.sin (P * τ) = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (rhoThreshold k P)] with ρ hρ
    rw [(hasDerivAt_unpertDelta hk hP hρ τ).deriv, hsin]; simp
  · have hev : (fun ρ ↦
        (8 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 3) * Real.sin (P * τ) /
          (Real.sqrt (1 - resonantK k P ρ ^ 2) *
            (resonantK k P ρ ^ 2 + (1 - resonantK k P ρ ^ 2) * Real.sin (P * τ) ^ 2))) =ᶠ[atTop]
        fun ρ ↦ deriv (fun r ↦ unpertDelta k P r τ) ρ := by
      filter_upwards [eventually_gt_atTop (rhoThreshold k P)] with ρ hρ
      rw [(hasDerivAt_unpertDelta hk hP hρ τ).deriv]; ring
    refine Tendsto.congr' hev ?_
    have hnum : Tendsto (fun ρ : ℝ ↦ (8 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 3) * Real.sin (P * τ))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun ρ : ℝ ↦ 8 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 3) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (by norm_num : 3 ≠ 0))).const_mul (8 * (k : ℝ) ^ 3 * P ^ 4)
        rw [mul_zero] at h
        exact h.congr fun ρ ↦ by rw [div_eq_mul_inv]; rfl
      have hmul := hdiv.mul_const (Real.sin (P * τ))
      rw [zero_mul] at hmul
      exact hmul
    have hden : Tendsto (fun ρ : ℝ ↦ Real.sqrt (1 - resonantK k P ρ ^ 2) *
        (resonantK k P ρ ^ 2 + (1 - resonantK k P ρ ^ 2) * Real.sin (P * τ) ^ 2))
        atTop (𝓝 (Real.sin (P * τ) ^ 2)) := by
      have h1K : Tendsto (fun ρ ↦ 1 - resonantK k P ρ ^ 2) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_resonantK_atTop k P).pow 2)
        rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h
        exact h.congr fun _ ↦ rfl
      have hd := (tendsto_sqrt_one_sub_resonantK_sq k P).mul
        (((tendsto_resonantK_atTop k P).pow 2).add (h1K.mul_const (Real.sin (P * τ) ^ 2)))
      rw [zero_pow (by norm_num : 2 ≠ 0), one_mul, zero_add, one_mul] at hd
      exact hd.congr fun _ ↦ rfl
    have hquot := hnum.div hden (pow_ne_zero 2 hsin)
    rw [zero_div] at hquot
    exact hquot.congr fun _ ↦ rfl

/-! ### Exact Evaluation of the Four Asymptotic Integrals -/

private lemma halfInt_ne_zero (m : ℤ) : ((m : ℝ) + 1 / 2 : ℝ) ≠ 0 := by
  intro h
  have h1 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (m : ℝ) + 1 : ℝ) = 0)
  omega

private lemma integral_sin_halfInt (m : ℤ) {P : ℝ} (hP : P ≠ 0) (β₁ : ℝ) :
    ∫ τ in (0 : ℝ)..(forcingPeriod P), Real.sin (((m : ℝ) + 1 / 2) * P * τ + β₁) =
      (2 * Real.cos β₁ / ((m : ℝ) + 1 / 2)) / P := by
  set a : ℝ := ((m : ℝ) + 1 / 2) * P
  have ha : a ≠ 0 := mul_ne_zero (halfInt_ne_zero m) hP
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (forcingPeriod P),
      HasDerivAt (fun t ↦ -Real.cos (a * t + β₁) / a) (Real.sin (a * τ + β₁)) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun t ↦ a * t + β₁) a τ := by
      simpa using ((hasDerivAt_id τ).const_mul a).add_const β₁
    convert (hlin.cos.neg).div_const a using 1; field_simp [ha]
  have hint : IntervalIntegrable (fun τ ↦ Real.sin (a * τ + β₁)) volume 0 (forcingPeriod P) :=
    (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show a * forcingPeriod P + β₁ = (β₁ + Real.pi) + (m : ℤ) * (2 * Real.pi) by
      dsimp only [a]; rw [forcingPeriod_def]; field_simp [hP]; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_pi, mul_zero, zero_add]
  dsimp only [a]; rw [div_div]; ring

private lemma integral_cos_halfInt (m : ℤ) {P : ℝ} (hP : P ≠ 0) (β₁ : ℝ) :
    ∫ τ in (0 : ℝ)..(forcingPeriod P), Real.cos (((m : ℝ) + 1 / 2) * P * τ + β₁) =
      (-(2 * Real.sin β₁) / ((m : ℝ) + 1 / 2)) / P := by
  set a : ℝ := ((m : ℝ) + 1 / 2) * P
  have ha : a ≠ 0 := mul_ne_zero (halfInt_ne_zero m) hP
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (forcingPeriod P),
      HasDerivAt (fun t ↦ Real.sin (a * t + β₁) / a) (Real.cos (a * τ + β₁)) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun t ↦ a * t + β₁) a τ := by
      simpa using ((hasDerivAt_id τ).const_mul a).add_const β₁
    convert hlin.sin.div_const a using 1; field_simp [ha]
  have hint : IntervalIntegrable (fun τ ↦ Real.cos (a * τ + β₁)) volume 0 (forcingPeriod P) :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show a * forcingPeriod P + β₁ = (β₁ + Real.pi) + (m : ℤ) * (2 * Real.pi) by
      dsimp only [a]; rw [forcingPeriod_def]; field_simp [hP]; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_add_pi, mul_zero, zero_add]
  dsimp only [a]; rw [div_div]; ring

private lemma two_mul_cos_half_mul_cos (x : ℝ) :
    2 * Real.cos (x / 2) * Real.cos x = Real.cos (3 * x / 2) + Real.cos (x / 2) := by
  have h1 := Real.cos_add x (x / 2); have h2 := Real.cos_sub x (x / 2)
  rw [show x + x / 2 = 3 * x / 2 by ring] at h1
  rw [show x - x / 2 = x / 2 by ring] at h2; linarith

private lemma two_mul_sin_half_mul_cos (x : ℝ) :
    2 * Real.sin (x / 2) * Real.cos x = Real.sin (3 * x / 2) - Real.sin (x / 2) := by
  have h1 := Real.sin_add x (x / 2); have h2 := Real.sin_sub x (x / 2)
  rw [show x + x / 2 = 3 * x / 2 by ring] at h1
  rw [show x - x / 2 = x / 2 by ring] at h2; linarith

private lemma four_halfInt_ne_zero (k : ℕ) :
    ((k : ℝ) + 3 / 2 ≠ 0) ∧ ((k : ℝ) - 3 / 2 ≠ 0) ∧
    ((k : ℝ) + 1 / 2 ≠ 0) ∧ ((k : ℝ) - 1 / 2 ≠ 0) :=
  ⟨fun h ↦ halfInt_ne_zero ((k : ℤ) + 1) (by push_cast; linarith),
   fun h ↦ halfInt_ne_zero ((k : ℤ) - 2) (by push_cast; linarith),
   fun h ↦ halfInt_ne_zero (k : ℤ) (by push_cast; linarith),
   fun h ↦ halfInt_ne_zero ((k : ℤ) - 1) (by push_cast; linarith)⟩

private lemma sum_inv_four_halfInts (k : ℕ) :
    1 / ((k : ℝ) + 3 / 2) + 1 / ((k : ℝ) - 3 / 2) +
        1 / ((k : ℝ) + 1 / 2) + 1 / ((k : ℝ) - 1 / 2) =
      16 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) / (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) := by
  obtain ⟨h1, h2, h3, h4⟩ := four_halfInt_ne_zero k
  rw [div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) h3,
    div_add_div _ _ (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) (denom_poly_ne_zero k)]
  ring

private lemma alt_inv_four_halfInts (k : ℕ) :
    1 / ((k : ℝ) - 3 / 2) - 1 / ((k : ℝ) + 3 / 2) -
        1 / ((k : ℝ) - 1 / 2) + 1 / ((k : ℝ) + 1 / 2) =
      8 * (4 * (k : ℝ) ^ 2 + 3) / (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) := by
  obtain ⟨h1, h2, h3, h4⟩ := four_halfInt_ne_zero k
  rw [div_sub_div _ _ h2 h1, div_sub_div _ _ (mul_ne_zero h2 h1) h4,
    div_add_div _ _ (mul_ne_zero (mul_ne_zero h2 h1) h4) h3,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h1) h4) h3) (denom_poly_ne_zero k)]
  ring

private lemma integral_four_halfInt (k : ℕ) {P : ℝ} (β₁ s c : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∀ m : ℤ, ∫ τ in (0 : ℝ)..(forcingPeriod P), g (((m : ℝ) + 1 / 2) * P * τ + β₁) =
      (c / ((m : ℝ) + 1 / 2)) / P) :
    ∫ τ in (0 : ℝ)..(forcingPeriod P),
        (g (((k : ℝ) + 3 / 2) * P * τ + β₁) + s * g (((k : ℝ) - 3 / 2) * P * τ + β₁) +
          s * g (((k : ℝ) + 1 / 2) * P * τ + β₁) + g (((k : ℝ) - 1 / 2) * P * τ + β₁)) =
      (c / P) * (1 / ((k : ℝ) + 3 / 2) + s / ((k : ℝ) - 3 / 2) +
        s / ((k : ℝ) + 1 / 2) + 1 / ((k : ℝ) - 1 / 2)) := by
  have hi : ∀ a : ℝ, IntervalIntegrable (fun τ ↦ g (a * P * τ + β₁))
      volume 0 (forcingPeriod P) := fun a ↦ (hg.comp (by fun_prop)).intervalIntegrable _ _
  have h1 := hint ((k : ℤ) + 1); have h2 := hint ((k : ℤ) - 2)
  have h3 := hint (k : ℤ); have h4 := hint ((k : ℤ) - 1)
  push_cast at h1 h2 h3 h4
  rw [show (k : ℝ) + 1 + 1 / 2 = (k : ℝ) + 3 / 2 by ring] at h1
  rw [show (k : ℝ) - 2 + 1 / 2 = (k : ℝ) - 3 / 2 by ring] at h2
  rw [show (k : ℝ) - 1 + 1 / 2 = (k : ℝ) - 1 / 2 by ring] at h4
  rw [intervalIntegral.integral_add
        (((hi _).add ((hi _).const_mul s)).add ((hi _).const_mul s)) (hi _),
    intervalIntegral.integral_add ((hi _).add ((hi _).const_mul s)) ((hi _).const_mul s),
    intervalIntegral.integral_add (hi _) ((hi _).const_mul s),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2, h3, h4]
  ring

private lemma trig_prod_four_halfInt (k : ℕ) (P τ β₁ : ℝ) :
    (2 * Real.cos (P * τ / 2) * Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ + β₁) =
      (1 / 2 : ℝ) * (Real.sin (((k : ℝ) + 3 / 2) * P * τ + β₁) +
        1 * Real.sin (((k : ℝ) - 3 / 2) * P * τ + β₁) +
        1 * Real.sin (((k : ℝ) + 1 / 2) * P * τ + β₁) +
        Real.sin (((k : ℝ) - 1 / 2) * P * τ + β₁))) ∧
    (2 * Real.sin (P * τ / 2) * Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ + β₁) =
      (-(1 / 2 : ℝ)) * (Real.cos (((k : ℝ) + 3 / 2) * P * τ + β₁) +
        (-1) * Real.cos (((k : ℝ) - 3 / 2) * P * τ + β₁) +
        (-1) * Real.cos (((k : ℝ) + 1 / 2) * P * τ + β₁) +
        Real.cos (((k : ℝ) - 1 / 2) * P * τ + β₁))) ∧
    (Real.sin (P * τ / 2) * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁) =
      (1 / 4 : ℝ) * (Real.sin (((k : ℝ) + 3 / 2) * P * τ + β₁) +
        (-1) * Real.sin (((k : ℝ) - 3 / 2) * P * τ + β₁) +
        (-1) * Real.sin (((k : ℝ) + 1 / 2) * P * τ + β₁) +
        Real.sin (((k : ℝ) - 1 / 2) * P * τ + β₁))) ∧
    (Real.cos (P * τ / 2) * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁) =
      (1 / 4 : ℝ) * (Real.cos (((k : ℝ) + 3 / 2) * P * τ + β₁) +
        1 * Real.cos (((k : ℝ) - 3 / 2) * P * τ + β₁) +
        1 * Real.cos (((k : ℝ) + 1 / 2) * P * τ + β₁) +
        Real.cos (((k : ℝ) - 1 / 2) * P * τ + β₁))) := by
  set u := P * τ; set v := (k : ℝ) * P * τ + β₁
  have ha : ((k : ℝ) + 3 / 2) * P * τ + β₁ = v + 3 * u / 2 := by dsimp only [u, v]; ring
  have hb : ((k : ℝ) - 3 / 2) * P * τ + β₁ = v - 3 * u / 2 := by dsimp only [u, v]; ring
  have hc : ((k : ℝ) + 1 / 2) * P * τ + β₁ = v + u / 2 := by dsimp only [u, v]; ring
  have hd : ((k : ℝ) - 1 / 2) * P * τ + β₁ = v - u / 2 := by dsimp only [u, v]; ring
  rw [ha, hb, hc, hd]
  have hcc := two_mul_cos_half_mul_cos u; have hsc := two_mul_sin_half_mul_cos u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcc, add_mul]
    linarith [Real.sin_add v (3 * u / 2), Real.sin_sub v (3 * u / 2),
      Real.sin_add v (u / 2), Real.sin_sub v (u / 2)]
  · rw [hsc, sub_mul]
    linarith [Real.cos_add v (3 * u / 2), Real.cos_sub v (3 * u / 2),
      Real.cos_add v (u / 2), Real.cos_sub v (u / 2)]
  · rw [show Real.sin (u / 2) * Real.cos u = (Real.sin (3 * u / 2) - Real.sin (u / 2)) / 2 by
      linarith, div_mul_eq_mul_div, sub_mul]
    linarith [Real.sin_add v (3 * u / 2), Real.sin_sub v (3 * u / 2),
      Real.sin_add v (u / 2), Real.sin_sub v (u / 2)]
  · rw [show Real.cos (u / 2) * Real.cos u = (Real.cos (3 * u / 2) + Real.cos (u / 2)) / 2 by
      linarith, div_mul_eq_mul_div, add_mul]
    linarith [Real.cos_add v (3 * u / 2), Real.cos_sub v (3 * u / 2),
      Real.cos_add v (u / 2), Real.cos_sub v (u / 2)]

/-- Exact closed-form evaluation of the asymptotic Melnikov integral `\bar M₁₁(β₁, ∞)`. -/
theorem integral_asymp_M11 (k : ℕ) {P : ℝ} (hP : 0 < P) (β₁ : ℝ) :
    ∫ τ in (0 : ℝ)..(forcingPeriod P),
        2 * Real.cos (P * τ / 2) * Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ + β₁) =
      asympMelnikovBar11 k P β₁ := by
  rw [intervalIntegral.integral_congr fun τ _ ↦ (trig_prod_four_halfInt k P τ β₁).1,
    intervalIntegral.integral_const_mul,
    integral_four_halfInt k β₁ 1 (2 * Real.cos β₁) Real.continuous_sin
      (fun m ↦ integral_sin_halfInt m hP.ne' β₁), asympMelnikovBar11_def,
    sum_inv_four_halfInts k, show (1 / 2 : ℝ) * (2 * Real.cos β₁ / P *
        (16 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) / (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9))) =
      (Real.cos β₁ / P) * (16 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) /
        (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9)) by ring, div_mul_div_comm]; ring

/-- Exact closed-form evaluation of the asymptotic Melnikov integral `\bar M₁₂(β₁, ∞)`. -/
theorem integral_asymp_M12 (k : ℕ) {P : ℝ} (hP : 0 < P) (β₁ : ℝ) :
    ∫ τ in (0 : ℝ)..(forcingPeriod P),
        2 * Real.sin (P * τ / 2) * Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ + β₁) =
      asympMelnikovBar12 k P β₁ := by
  rw [intervalIntegral.integral_congr fun τ _ ↦ (trig_prod_four_halfInt k P τ β₁).2.1,
    intervalIntegral.integral_const_mul,
    integral_four_halfInt k β₁ (-1) (-(2 * Real.sin β₁)) Real.continuous_cos
      (fun m ↦ integral_cos_halfInt m hP.ne' β₁), asympMelnikovBar12_def,
    show (-(1 / 2 : ℝ)) * (-(2 * Real.sin β₁) / P * (1 / ((k : ℝ) + 3 / 2) +
        (-1) / ((k : ℝ) - 3 / 2) + (-1) / ((k : ℝ) + 1 / 2) + 1 / ((k : ℝ) - 1 / 2))) =
      (-(Real.sin β₁) / P) * (1 / ((k : ℝ) - 3 / 2) - 1 / ((k : ℝ) + 3 / 2) -
        1 / ((k : ℝ) - 1 / 2) + 1 / ((k : ℝ) + 1 / 2)) by ring,
    alt_inv_four_halfInts k, div_mul_div_comm]; ring

/-- Exact closed-form evaluation of the asymptotic Melnikov integral `\bar M₂₁(β₁, ∞)`. -/
theorem integral_asymp_M21 (k : ℕ) {P : ℝ} (hP : 0 < P) (β₁ : ℝ) :
    -(∫ τ in (0 : ℝ)..(forcingPeriod P),
        Real.sin (P * τ / 2) * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁)) =
      asympMelnikovBar21 k P β₁ := by
  rw [intervalIntegral.integral_congr fun τ _ ↦ (trig_prod_four_halfInt k P τ β₁).2.2.1,
    intervalIntegral.integral_const_mul,
    integral_four_halfInt k β₁ (-1) (2 * Real.cos β₁) Real.continuous_sin
      (fun m ↦ integral_sin_halfInt m hP.ne' β₁), asympMelnikovBar21_def,
    show -((1 / 4 : ℝ) * (2 * Real.cos β₁ / P * (1 / ((k : ℝ) + 3 / 2) +
        (-1) / ((k : ℝ) - 3 / 2) + (-1) / ((k : ℝ) + 1 / 2) + 1 / ((k : ℝ) - 1 / 2)))) =
      ((Real.cos β₁ / 2) / P) * (1 / ((k : ℝ) - 3 / 2) - 1 / ((k : ℝ) + 3 / 2) -
        1 / ((k : ℝ) - 1 / 2) + 1 / ((k : ℝ) + 1 / 2)) by ring,
    alt_inv_four_halfInts k, div_mul_div_comm]; ring

/-- Exact closed-form evaluation of the asymptotic Melnikov integral `\bar M₂₂(β₁, ∞)`. -/
theorem integral_asymp_M22 (k : ℕ) {P : ℝ} (hP : 0 < P) (β₁ : ℝ) :
    ∫ τ in (0 : ℝ)..(forcingPeriod P),
        Real.cos (P * τ / 2) * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁) =
      asympMelnikovBar22 k P β₁ := by
  rw [intervalIntegral.integral_congr fun τ _ ↦ (trig_prod_four_halfInt k P τ β₁).2.2.2,
    intervalIntegral.integral_const_mul,
    integral_four_halfInt k β₁ 1 (-(2 * Real.sin β₁)) Real.continuous_cos
      (fun m ↦ integral_cos_halfInt m hP.ne' β₁), asympMelnikovBar22_def,
    sum_inv_four_halfInts k, show (1 / 4 : ℝ) * (-(2 * Real.sin β₁) / P *
        (16 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) / (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9))) =
      ((-(Real.sin β₁) / 2) / P) * (16 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) /
        (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9)) by ring, div_mul_div_comm]; ring

/-! ### Dominated Convergence of the Melnikov Components as `ρ → ∞` -/

private lemma abs_mul_le_of_le_one {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ 1) :
    |a * b| ≤ c := by
  rw [abs_mul]; exact le_trans (mul_le_of_le_one_right (abs_nonneg a) hb) ha

private lemma abs_two_mul_five_le {a b c d e : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) (he : |e| ≤ 1) :
    |2 * a * b * c * d * e| ≤ 2 :=
  abs_mul_le_of_le_one (abs_mul_le_of_le_one (abs_mul_le_of_le_one (abs_mul_le_of_le_one
    (abs_mul_le_of_le_one (by norm_num) ha) hb) hc) hd) he

private lemma abs_two_mul_four_le {a b c d : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |2 * a * b * c * d| ≤ 2 :=
  abs_mul_le_of_le_one (abs_mul_le_of_le_one (abs_mul_le_of_le_one
    (abs_mul_le_of_le_one (by norm_num) ha) hb) hc) hd

private lemma mem_Icc_of_split {P τ : ℝ} (hP : 0 < P)
    (hτ : (0 < τ ∧ τ < Real.pi / P) ∨ (Real.pi / P < τ ∧ τ < forcingPeriod P)) :
    τ ∈ Set.Icc (0 : ℝ) (forcingPeriod P) := by
  rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨h1.le, h2.le.trans ?_⟩
    rw [forcingPeriod_def]; exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hP.le
  · exact ⟨(div_pos Real.pi_pos hP).le.trans h1.le, h2.le⟩

private lemma ae_mem_Ioo_split (P : ℝ) :
    ∀ᵐ τ ∂(volume.restrict (Set.Ioc (0 : ℝ) (forcingPeriod P))),
      (0 < τ ∧ τ < Real.pi / P) ∨ (Real.pi / P < τ ∧ τ < forcingPeriod P) := by
  have hfin : volume ({Real.pi / P, forcingPeriod P} : Set ℝ) = 0 :=
    (Set.toFinite _).measure_zero volume
  have hrest : (volume.restrict (Set.Ioc (0 : ℝ) (forcingPeriod P)))
      ({Real.pi / P, forcingPeriod P} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (Set.toFinite _).measurableSet]
    exact measure_mono_null Set.inter_subset_left hfin
  filter_upwards [ae_restrict_mem measurableSet_Ioc, compl_mem_ae_iff.mpr hrest] with τ hτ hnot
  have hne1 : τ ≠ Real.pi / P := fun h ↦ hnot (by simp [h])
  have hne2 : τ ≠ forcingPeriod P := fun h ↦ hnot (by simp [h])
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · exact Or.inl ⟨hτ.1, hlt⟩
  · exact Or.inr ⟨hgt, lt_of_le_of_ne hτ.2 hne2⟩

private lemma tendsto_intervalIntegral_of_dominated {P C : ℝ} (hP : 0 < P)
    {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hF_cont : ∀ ρ, Continuous (F ρ))
    (h_bound : ∀ ρ τ, |F ρ τ| ≤ C)
    (h_lim : ∀ τ, (0 < τ ∧ τ < Real.pi / P) ∨ (Real.pi / P < τ ∧ τ < forcingPeriod P) →
      Tendsto (fun ρ ↦ F ρ τ) atTop (𝓝 (f τ))) :
    Tendsto (fun ρ ↦ ∫ τ in (0 : ℝ)..(forcingPeriod P), F ρ τ) atTop
      (𝓝 (∫ τ in (0 : ℝ)..(forcingPeriod P), f τ)) := by
  simp_rw [intervalIntegral.integral_of_le (forcingPeriod_pos hP).le]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Eventually.of_forall fun ρ ↦ (hF_cont ρ).aestronglyMeasurable)
    (Eventually.of_forall fun ρ ↦ Eventually.of_forall fun τ ↦ by
      simpa [Real.norm_eq_abs] using h_bound ρ τ) (integrable_const C) ?_
  filter_upwards [ae_mem_Ioo_split P] with τ hτ; exact h_lim τ hτ

private lemma tendsto_unpert_pair_comp {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    {G : ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ} (hG : ∀ τ, Continuous (G τ))
    (h1 : ∀ τ, G τ (P * τ / 2, Real.pi) = f τ)
    (h2 : ∀ τ, G τ (Real.pi - P * τ / 2, 0) = f τ)
    (τ : ℝ) (hτ : (0 < τ ∧ τ < Real.pi / P) ∨ (Real.pi / P < τ ∧ τ < forcingPeriod P)) :
    Tendsto (fun ρ ↦ G τ (unpertTheta k P ρ τ, unpertDelta k P ρ τ)) atTop (𝓝 (f τ)) := by
  have hIcc := mem_Icc_of_split hP hτ
  have hlim := (((hG τ).tendsto (asympTheta P τ, asympDelta P τ)).comp
    ((tendsto_unpertTheta_atTop hk hP hIcc).prodMk_nhds
      (tendsto_unpertDelta_atTop hk hP hIcc))).congr fun _ ↦ rfl
  have hval : G τ (asympTheta P τ, asympDelta P τ) = f τ := by
    rw [asympTheta_def, asympDelta_def]
    rcases hτ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [hb.le, ↓reduceIte, ha, hb, and_self]; exact h1 τ
    · have hnle : ¬(τ ≤ Real.pi / P) := not_le.mpr ha
      have h2pi : τ < 2 * Real.pi / P := by simpa [forcingPeriod_def] using hb
      have hnot1 : ¬(0 < τ ∧ τ < Real.pi / P) := fun h ↦ hnle h.2.le
      simp only [hnle, ↓reduceIte, hnot1, ha, h2pi, and_self]; exact h2 τ
  rwa [hval] at hlim

/-- Dominated convergence `\bar M₁₁(β₁, ρ) → \bar M₁₁(β₁, ∞)` as `ρ → ∞`. -/
theorem tendsto_melnikovBar11_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) (β₁ : ℝ) :
    Tendsto (melnikovBar11 k P β₁) atTop (𝓝 (asympMelnikovBar11 k P β₁)) := by
  let G : ℝ → ℝ × ℝ → ℝ := fun τ p ↦
    -(2 * Real.cos (2 * p.1) * Real.sin p.2 * Real.cos p.1 * Real.cos (P * τ) *
        Real.cos ((k : ℝ) * P * τ + β₁) +
      2 * Real.cos p.1 * Real.cos p.2 * Real.cos (P * τ) * Real.sin ((k : ℝ) * P * τ + β₁))
  have hev : (fun ρ ↦ ∫ τ in (0 : ℝ)..(forcingPeriod P),
      G τ (unpertTheta k P ρ τ, unpertDelta k P ρ τ)) =ᶠ[atTop] melnikovBar11 k P β₁ := by
    filter_upwards [eventually_gt_atTop (rhoThreshold k P)] with ρ hρ
    rw [melnikovBar11_eq_explicit hk hP β₁ hρ, ← intervalIntegral.integral_neg]
  rw [← integral_asymp_M11 k hP β₁]
  refine Tendsto.congr' hev (tendsto_intervalIntegral_of_dominated (C := 4) hP
    (fun ρ ↦ by have := continuous_unpertTheta k P ρ; have := continuous_unpertDelta k P ρ
                dsimp only [G]; fun_prop)
    (fun ρ τ ↦ by
      dsimp only [G]; rw [abs_neg]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 2 + 2 := add_le_add
          (abs_two_mul_five_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
            (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
          (abs_two_mul_four_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
        _ = 4 := by norm_num)
    (tendsto_unpert_pair_comp hk hP (fun τ ↦ by dsimp only [G]; fun_prop)
      (fun τ ↦ by dsimp only [G]; simp [Real.sin_pi, Real.cos_pi])
      (fun τ ↦ by dsimp only [G]; simp [Real.cos_pi_sub])))

/-- Dominated convergence `\bar M₁₂(β₁, ρ) → \bar M₁₂(β₁, ∞)` as `ρ → ∞`. -/
theorem tendsto_melnikovBar12_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) (β₁ : ℝ) :
    Tendsto (melnikovBar12 k P β₁) atTop (𝓝 (asympMelnikovBar12 k P β₁)) := by
  let G : ℝ → ℝ × ℝ → ℝ := fun τ p ↦
    2 * Real.cos (2 * p.1) * Real.sin p.2 * Real.sin p.1 * Real.cos (P * τ) *
        Real.cos ((k : ℝ) * P * τ + p.2 + β₁) +
      2 * Real.sin p.1 * Real.cos p.2 * Real.cos (P * τ) *
        Real.sin ((k : ℝ) * P * τ + p.2 + β₁)
  have hev : (fun ρ ↦ ∫ τ in (0 : ℝ)..(forcingPeriod P),
      G τ (unpertTheta k P ρ τ, unpertDelta k P ρ τ)) =ᶠ[atTop] melnikovBar12 k P β₁ := by
    filter_upwards [eventually_gt_atTop (rhoThreshold k P)] with ρ hρ
    exact (melnikovBar12_eq_explicit hk hP β₁ hρ).symm
  rw [← integral_asymp_M12 k hP β₁]
  refine Tendsto.congr' hev (tendsto_intervalIntegral_of_dominated (C := 4) hP
    (fun ρ ↦ by have := continuous_unpertTheta k P ρ; have := continuous_unpertDelta k P ρ
                dsimp only [G]; fun_prop)
    (fun ρ τ ↦ by
      dsimp only [G]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 2 + 2 := add_le_add
          (abs_two_mul_five_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
            (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
          (abs_two_mul_four_le (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
            (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
        _ = 4 := by norm_num)
    (tendsto_unpert_pair_comp hk hP (fun τ ↦ by dsimp only [G]; fun_prop)
      (fun τ ↦ by
        dsimp only [G]
        have hsp : Real.sin ((k : ℝ) * P * τ + Real.pi + β₁) =
            -Real.sin ((k : ℝ) * P * τ + β₁) := by
          rw [show (k : ℝ) * P * τ + Real.pi + β₁ = ((k : ℝ) * P * τ + β₁) + Real.pi by ring,
            Real.sin_add_pi]
        simp [Real.sin_pi, Real.cos_pi, hsp])
      (fun τ ↦ by dsimp only [G]; simp [Real.sin_pi_sub])))

/-- Dominated convergence `\bar M₂₁(β₁, ρ) → \bar M₂₁(β₁, ∞)` as `ρ → ∞`. -/
theorem tendsto_melnikovBar21_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) (β₁ : ℝ) :
    Tendsto (melnikovBar21 k P β₁) atTop (𝓝 (asympMelnikovBar21 k P β₁)) := by
  let G : ℝ → ℝ × ℝ → ℝ := fun τ p ↦
    -Real.sin p.1 * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁)
  have heq : melnikovBar21 k P β₁ = fun ρ ↦ ∫ τ in (0 : ℝ)..(forcingPeriod P),
      G τ (unpertTheta k P ρ τ, unpertDelta k P ρ τ) := by
    ext ρ; rw [melnikovBar21_def]; exact intervalIntegral.integral_congr fun τ _ ↦ g31_def ..
  rw [heq, ← integral_asymp_M21 k hP β₁, ← intervalIntegral.integral_neg]
  refine tendsto_intervalIntegral_of_dominated (C := 1) hP
    (fun ρ ↦ by have := continuous_unpertTheta k P ρ; dsimp only [G]; fun_prop)
    (fun ρ τ ↦ by
      dsimp only [G]
      exact abs_mul_le_of_le_one (abs_mul_le_of_le_one
        (by rw [abs_neg]; exact Real.abs_sin_le_one _) (Real.abs_cos_le_one _))
        (Real.abs_cos_le_one _))
    (tendsto_unpert_pair_comp hk hP (fun τ ↦ by dsimp only [G]; fun_prop)
      (fun τ ↦ by dsimp only [G]; ring)
      (fun τ ↦ by dsimp only [G]; rw [Real.sin_pi_sub]; ring))

/-- Dominated convergence `\bar M₂₂(β₁, ρ) → \bar M₂₂(β₁, ∞)` as `ρ → ∞`. -/
theorem tendsto_melnikovBar22_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) (β₁ : ℝ) :
    Tendsto (melnikovBar22 k P β₁) atTop (𝓝 (asympMelnikovBar22 k P β₁)) := by
  let G : ℝ → ℝ × ℝ → ℝ := fun τ p ↦
    -Real.cos p.1 * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + p.2 + β₁)
  have heq : melnikovBar22 k P β₁ = fun ρ ↦ ∫ τ in (0 : ℝ)..(forcingPeriod P),
      G τ (unpertTheta k P ρ τ, unpertDelta k P ρ τ) := by
    ext ρ; rw [melnikovBar22_def]; exact intervalIntegral.integral_congr fun τ _ ↦ g32_def ..
  rw [heq, ← integral_asymp_M22 k hP β₁]
  refine tendsto_intervalIntegral_of_dominated (C := 1) hP
    (fun ρ ↦ by have := continuous_unpertTheta k P ρ; have := continuous_unpertDelta k P ρ
                dsimp only [G]; fun_prop)
    (fun ρ τ ↦ by
      dsimp only [G]
      exact abs_mul_le_of_le_one (abs_mul_le_of_le_one
        (by rw [abs_neg]; exact Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
        (Real.abs_cos_le_one _))
    (tendsto_unpert_pair_comp hk hP (fun τ ↦ by dsimp only [G]; fun_prop)
      (fun τ ↦ by
        dsimp only [G]
        have hcp : Real.cos ((k : ℝ) * P * τ + Real.pi + β₁) =
            -Real.cos ((k : ℝ) * P * τ + β₁) := by
          rw [show (k : ℝ) * P * τ + Real.pi + β₁ = ((k : ℝ) * P * τ + β₁) + Real.pi by ring,
            Real.cos_add_pi]
        simp [hcp])
      (fun τ ↦ by dsimp only [G]; simp [Real.cos_pi_sub]))

private lemma asymp_det_identity (k : ℕ) {P : ℝ} (hP : P ≠ 0) :
    asympMelnikovBar11 k P 0 * asympMelnikovBar22 k P (Real.pi / 2) -
      asympMelnikovBar12 k P (Real.pi / 2) * asympMelnikovBar21 k P 0 =
    -(32 : ℝ) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) := by
  rw [asympMelnikovBar11_def, asympMelnikovBar12_def, asympMelnikovBar21_def,
    asympMelnikovBar22_def, Real.cos_zero, Real.sin_pi_div_two]
  have hd : ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P) ≠ 0 :=
    mul_ne_zero (denom_poly_ne_zero k) hP
  have hd2 : ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) ≠ 0 :=
    mul_ne_zero (four_mul_sq_sub_nine_ne_zero k) (pow_ne_zero 2 hP)
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff (mul_ne_zero hd hd) hd2]; ring

/-- Algebraic simplification of the asymptotic scalar Melnikov determinant. -/
theorem asympMelnikovTilde_eq (k : ℕ) {P : ℝ} (hP : P ≠ 0) (β₁ : ℝ) :
    asympMelnikovBar11 k P β₁ * asympMelnikovBar22 k P β₁ -
      asympMelnikovBar12 k P β₁ * asympMelnikovBar21 k P β₁ =
    asympMelnikovTilde k P β₁ := by
  have hfac : asympMelnikovBar11 k P β₁ * asympMelnikovBar22 k P β₁ -
      asympMelnikovBar12 k P β₁ * asympMelnikovBar21 k P β₁ =
      (asympMelnikovBar11 k P 0 * asympMelnikovBar22 k P (Real.pi / 2) -
        asympMelnikovBar12 k P (Real.pi / 2) * asympMelnikovBar21 k P 0) *
      (Real.sin β₁ * Real.cos β₁) := by
    rw [asympMelnikovBar11_def, asympMelnikovBar12_def, asympMelnikovBar21_def,
      asympMelnikovBar22_def, asympMelnikovBar11_def, asympMelnikovBar12_def,
      asympMelnikovBar21_def, asympMelnikovBar22_def, Real.cos_zero, Real.sin_pi_div_two]; ring
  rw [hfac, asymp_det_identity k hP, asympMelnikovTilde_def, Real.sin_two_mul]; ring

/-- Convergence `\tilde M(β₁, ρ) → \tilde M(β₁, ∞)` as `ρ → ∞`. -/
theorem tendsto_melnikovTilde_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) (β₁ : ℝ) :
    Tendsto (melnikovTilde k P β₁) atTop (𝓝 (asympMelnikovTilde k P β₁)) := by
  have heq : melnikovTilde k P β₁ = fun ρ ↦
      melnikovBar11 k P β₁ ρ * melnikovBar22 k P β₁ ρ -
        melnikovBar12 k P β₁ ρ * melnikovBar21 k P β₁ ρ :=
    funext fun ρ ↦ melnikovTilde_def ..
  rw [heq, ← asympMelnikovTilde_eq k hP.ne' β₁]
  exact ((tendsto_melnikovBar11_atTop hk hP β₁).mul (tendsto_melnikovBar22_atTop hk hP β₁)).sub
    ((tendsto_melnikovBar12_atTop hk hP β₁).mul (tendsto_melnikovBar21_atTop hk hP β₁))

/-- Limit of the finite-`ρ` Melnikov amplitude determinant `A₁₁ B₂₂ - B₁₂ A₂₁` as `ρ → ∞`. -/
theorem tendsto_melnikovAmplitudeDet_atTop {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    Tendsto (fun ρ ↦ melnikovA₁₁ k P ρ * melnikovB₂₂ k P ρ -
        melnikovB₁₂ k P ρ * melnikovA₂₁ k P ρ)
      atTop (𝓝 (-(32 : ℝ) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2))) := by
  rw [← asymp_det_identity k hP.ne']
  have hlim := ((tendsto_melnikovBar11_atTop hk hP 0).mul
      (tendsto_melnikovBar22_atTop hk hP (Real.pi / 2))).sub
    ((tendsto_melnikovBar12_atTop hk hP (Real.pi / 2)).mul
      (tendsto_melnikovBar21_atTop hk hP 0))
  simpa only [melnikovA₁₁_def, melnikovB₁₂_def, melnikovA₂₁_def, melnikovB₂₂_def] using hlim

/-- For all sufficiently large `ρ`, the finite-amplitude Melnikov determinant
`A₁₁(ρ) B₂₂(ρ) - B₁₂(ρ) A₂₁(ρ)` is nonzero. -/
theorem eventually_melnikovAmplitudeDet_ne_zero {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    ∀ᶠ ρ in atTop,
      melnikovA₁₁ k P ρ * melnikovB₂₂ k P ρ - melnikovB₁₂ k P ρ * melnikovA₂₁ k P ρ ≠ 0 :=
  (tendsto_melnikovAmplitudeDet_atTop hk hP).eventually_ne
    (div_ne_zero (by norm_num)
      (mul_ne_zero (four_mul_sq_sub_nine_ne_zero k) (pow_ne_zero 2 hP.ne')))

/-! ### Section 4: Asymptotic Bifurcation Algebra and Jacobian Erratum -/

/-- The `ρ = ∞, ε = 0` bifurcation map `(Γ, β₁) ↦ (sin Γ \bar M_{11} + cos Γ \bar M_{12},
sin Γ \bar M_{21} + cos Γ \bar M_{22})`. -/
def asympBifMap (k : ℕ) (P : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin q.1 * asympMelnikovBar11 k P q.2 + Real.cos q.1 * asympMelnikovBar12 k P q.2,
   Real.sin q.1 * asympMelnikovBar21 k P q.2 + Real.cos q.1 * asympMelnikovBar22 k P q.2)

theorem asympBifMap_def (k : ℕ) (P : ℝ) (q : ℝ × ℝ) :
    asympBifMap k P q =
      (Real.sin q.1 * asympMelnikovBar11 k P q.2 + Real.cos q.1 * asympMelnikovBar12 k P q.2,
       Real.sin q.1 * asympMelnikovBar21 k P q.2 + Real.cos q.1 * asympMelnikovBar22 k P q.2) :=
  by rfl

/-- The determinant of the `2 × 2` coefficient matrix of the asymptotic bifurcation system equals
`-32 / ((4 k² - 9) P²)`. -/
theorem asympBif_det_eq (k : ℕ) {P : ℝ} (hP : P ≠ 0) :
    Matrix.det !![asympMelnikovBar11 k P 0, asympMelnikovBar12 k P (Real.pi / 2);
        asympMelnikovBar21 k P 0, asympMelnikovBar22 k P (Real.pi / 2)] =
      -(32 : ℝ) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) := by
  rw [Matrix.det_fin_two_of]; exact asymp_det_identity k hP

/-- The determinant of the `2 × 2` coefficient matrix of the asymptotic bifurcation system is
nonzero for every `k : ℕ` and `P ≠ 0`. -/
theorem asympBif_det_ne_zero (k : ℕ) {P : ℝ} (hP : P ≠ 0) :
    Matrix.det !![asympMelnikovBar11 k P 0, asympMelnikovBar12 k P (Real.pi / 2);
        asympMelnikovBar21 k P 0, asympMelnikovBar22 k P (Real.pi / 2)] ≠ 0 := by
  rw [asympBif_det_eq k hP]
  exact div_ne_zero (by norm_num) (mul_ne_zero (four_mul_sq_sub_nine_ne_zero k) (pow_ne_zero 2 hP))

/-- Exact characterization of the solutions of the asymptotic bifurcation equations:
either `sin Γ = sin β₁ = 0` or `cos Γ = cos β₁ = 0`. -/
theorem asympBif_solutions_iff (k : ℕ) {P : ℝ} (hP : P ≠ 0) (Γ β₁ : ℝ) :
    (Real.sin Γ * asympMelnikovBar11 k P β₁ + Real.cos Γ * asympMelnikovBar12 k P β₁ = 0 ∧
      Real.sin Γ * asympMelnikovBar21 k P β₁ + Real.cos Γ * asympMelnikovBar22 k P β₁ = 0) ↔
    (Real.sin Γ = 0 ∧ Real.sin β₁ = 0) ∨ (Real.cos Γ = 0 ∧ Real.cos β₁ = 0) := by
  set c11 := asympMelnikovBar11 k P 0; set c12 := asympMelnikovBar12 k P (Real.pi / 2)
  set c21 := asympMelnikovBar21 k P 0; set c22 := asympMelnikovBar22 k P (Real.pi / 2)
  have h11 : asympMelnikovBar11 k P β₁ = c11 * Real.cos β₁ := by
    dsimp only [c11]; rw [asympMelnikovBar11_def, asympMelnikovBar11_def, Real.cos_zero]; ring
  have h12 : asympMelnikovBar12 k P β₁ = c12 * Real.sin β₁ := by
    dsimp only [c12]; rw [asympMelnikovBar12_def, asympMelnikovBar12_def, Real.sin_pi_div_two]; ring
  have h21 : asympMelnikovBar21 k P β₁ = c21 * Real.cos β₁ := by
    dsimp only [c21]; rw [asympMelnikovBar21_def, asympMelnikovBar21_def, Real.cos_zero]; ring
  have h22 : asympMelnikovBar22 k P β₁ = c22 * Real.sin β₁ := by
    dsimp only [c22]; rw [asympMelnikovBar22_def, asympMelnikovBar22_def, Real.sin_pi_div_two]; ring
  rw [h11, h12, h21, h22]
  constructor
  · rintro ⟨e1, e2⟩
    have hdet : c11 * c22 - c12 * c21 ≠ 0 := by
      simpa [c11, c12, c21, c22, Matrix.det_fin_two_of] using asympBif_det_ne_zero k hP
    have hsc : Real.sin Γ * Real.cos β₁ = 0 := (mul_eq_zero.mp (show (c11 * c22 - c12 * c21) *
        (Real.sin Γ * Real.cos β₁) = 0 by
      calc _ = c22 * (Real.sin Γ * (c11 * Real.cos β₁) + Real.cos Γ * (c12 * Real.sin β₁)) -
          c12 * (Real.sin Γ * (c21 * Real.cos β₁) + Real.cos Γ * (c22 * Real.sin β₁)) := by ring
        _ = 0 := by rw [e1, e2]; ring)).resolve_left hdet
    have hcs : Real.cos Γ * Real.sin β₁ = 0 := (mul_eq_zero.mp (show (c11 * c22 - c12 * c21) *
        (Real.cos Γ * Real.sin β₁) = 0 by
      calc _ = c11 * (Real.sin Γ * (c21 * Real.cos β₁) + Real.cos Γ * (c22 * Real.sin β₁)) -
          c21 * (Real.sin Γ * (c11 * Real.cos β₁) + Real.cos Γ * (c12 * Real.sin β₁)) := by ring
        _ = 0 := by rw [e1, e2]; ring)).resolve_left hdet
    rcases mul_eq_zero.mp hsc with hsΓ | hcβ
    · left; exact ⟨hsΓ, (mul_eq_zero.mp hcs).resolve_left fun hc ↦ by
        have := Real.sin_sq_add_cos_sq Γ; rw [hsΓ, hc] at this; norm_num at this⟩
    · right; exact ⟨(mul_eq_zero.mp hcs).resolve_right fun hs ↦ by
        have := Real.sin_sq_add_cos_sq β₁; rw [hs, hcβ] at this; norm_num at this, hcβ⟩
  · rintro (⟨hsΓ, hsβ⟩ | ⟨hcΓ, hcβ⟩)
    · rw [hsΓ, hsβ]; simp
    · rw [hcΓ, hcβ]; simp

private lemma fderiv_trig_bilinear (c₁ c₂ Γ β₁ : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ c₁ * (Real.sin q.1 * Real.cos q.2) +
        c₂ * (Real.cos q.1 * Real.sin q.2)) (Γ, β₁) v =
      (c₁ * Real.cos Γ * Real.cos β₁ - c₂ * Real.sin Γ * Real.sin β₁) * v.1 +
        (-(c₁ * Real.sin Γ * Real.sin β₁) + c₂ * Real.cos Γ * Real.cos β₁) * v.2 := by
  have h1 := (Real.hasDerivAt_sin Γ).comp_hasFDerivAt (Γ, β₁) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 := (Real.hasDerivAt_cos β₁).comp_hasFDerivAt (Γ, β₁) (hasFDerivAt_snd (𝕜 := ℝ))
  have h3 := (Real.hasDerivAt_cos Γ).comp_hasFDerivAt (Γ, β₁) (hasFDerivAt_fst (𝕜 := ℝ))
  have h4 := (Real.hasDerivAt_sin β₁).comp_hasFDerivAt (Γ, β₁) (hasFDerivAt_snd (𝕜 := ℝ))
  have hfull := (((h1.mul h2).const_mul c₁).add ((h3.mul h4).const_mul c₂)).congr_of_eventuallyEq
    (f₁ := fun q : ℝ × ℝ ↦ c₁ * (Real.sin q.1 * Real.cos q.2) +
      c₂ * (Real.cos q.1 * Real.sin q.2)) (Eventually.of_forall fun _ ↦ rfl)
  rw [hfull.fderiv]
  simp [Function.comp_apply]
  ring

private lemma asympBif_jacobianDet_general (k : ℕ) {P : ℝ} (hP : P ≠ 0) (Γ β₁ : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).1) (Γ, β₁) (1, 0) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).2) (Γ, β₁) (0, 1) -
      fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).1) (Γ, β₁) (0, 1) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).2) (Γ, β₁) (1, 0) =
      -(32 * (Real.cos Γ ^ 2 * Real.cos β₁ ^ 2 - Real.sin Γ ^ 2 * Real.sin β₁ ^ 2)) /
        ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) := by
  have hfst : (fun q : ℝ × ℝ ↦ (asympBifMap k P q).1) =
      fun q : ℝ × ℝ ↦ asympMelnikovBar11 k P 0 * (Real.sin q.1 * Real.cos q.2) +
        asympMelnikovBar12 k P (Real.pi / 2) * (Real.cos q.1 * Real.sin q.2) := by
    ext q; rw [asympBifMap_def, asympMelnikovBar11_def, asympMelnikovBar12_def,
      asympMelnikovBar11_def, asympMelnikovBar12_def, Real.cos_zero, Real.sin_pi_div_two]; ring
  have hsnd : (fun q : ℝ × ℝ ↦ (asympBifMap k P q).2) =
      fun q : ℝ × ℝ ↦ asympMelnikovBar21 k P 0 * (Real.sin q.1 * Real.cos q.2) +
        asympMelnikovBar22 k P (Real.pi / 2) * (Real.cos q.1 * Real.sin q.2) := by
    ext q; rw [asympBifMap_def, asympMelnikovBar21_def, asympMelnikovBar22_def,
      asympMelnikovBar21_def, asympMelnikovBar22_def, Real.cos_zero, Real.sin_pi_div_two]; ring
  rw [hfst, hsnd, fderiv_trig_bilinear, fderiv_trig_bilinear, fderiv_trig_bilinear,
    fderiv_trig_bilinear]
  calc _ = (asympMelnikovBar11 k P 0 * asympMelnikovBar22 k P (Real.pi / 2) -
          asympMelnikovBar12 k P (Real.pi / 2) * asympMelnikovBar21 k P 0) *
        (Real.cos Γ ^ 2 * Real.cos β₁ ^ 2 - Real.sin Γ ^ 2 * Real.sin β₁ ^ 2) := by ring
    _ = -(32 : ℝ) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) *
        (Real.cos Γ ^ 2 * Real.cos β₁ ^ 2 - Real.sin Γ ^ 2 * Real.sin β₁ ^ 2) := by
          rw [asymp_det_identity k hP]
    _ = _ := by ring

/-- Jacobian determinant of `asympBifMap` at any branch-1 zero (`sin Γ = sin β₁ = 0`), together
with its non-vanishing. -/
theorem asympBif_jacobianDet_branch1 (k : ℕ) {P : ℝ} (hP : P ≠ 0) {Γ β₁ : ℝ}
    (hΓ : Real.sin Γ = 0) (hβ : Real.sin β₁ = 0) :
    let F₁ : ℝ × ℝ → ℝ := fun q ↦ (asympBifMap k P q).1
    let F₂ : ℝ × ℝ → ℝ := fun q ↦ (asympBifMap k P q).2
    (fderiv ℝ F₁ (Γ, β₁) (1, 0) * fderiv ℝ F₂ (Γ, β₁) (0, 1) -
        fderiv ℝ F₁ (Γ, β₁) (0, 1) * fderiv ℝ F₂ (Γ, β₁) (1, 0) =
      -(32 * Real.cos Γ ^ 2 * Real.cos β₁ ^ 2) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2)) ∧
    (fderiv ℝ F₁ (Γ, β₁) (1, 0) * fderiv ℝ F₂ (Γ, β₁) (0, 1) -
        fderiv ℝ F₁ (Γ, β₁) (0, 1) * fderiv ℝ F₂ (Γ, β₁) (1, 0) ≠ 0) := by
  have hdet : fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).1) (Γ, β₁) (1, 0) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).2) (Γ, β₁) (0, 1) -
      fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).1) (Γ, β₁) (0, 1) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).2) (Γ, β₁) (1, 0) =
      -(32 * Real.cos Γ ^ 2 * Real.cos β₁ ^ 2) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) := by
    rw [asympBif_jacobianDet_general k hP Γ β₁, hΓ, hβ]; ring
  refine ⟨hdet, ?_⟩
  rw [hdet, show Real.cos Γ ^ 2 = 1 by linarith [Real.sin_sq_add_cos_sq Γ, sq_eq_zero_iff.mpr hΓ],
    show Real.cos β₁ ^ 2 = 1 by linarith [Real.sin_sq_add_cos_sq β₁, sq_eq_zero_iff.mpr hβ]]
  exact div_ne_zero (by norm_num) (mul_ne_zero (four_mul_sq_sub_nine_ne_zero k) (pow_ne_zero 2 hP))

/-- Jacobian determinant of `asympBifMap` at any branch-2 zero (`cos Γ = cos β₁ = 0`), together
with its non-vanishing. -/
theorem asympBif_jacobianDet_branch2 (k : ℕ) {P : ℝ} (hP : P ≠ 0) {Γ β₁ : ℝ}
    (hΓ : Real.cos Γ = 0) (hβ : Real.cos β₁ = 0) :
    let F₁ : ℝ × ℝ → ℝ := fun q ↦ (asympBifMap k P q).1
    let F₂ : ℝ × ℝ → ℝ := fun q ↦ (asympBifMap k P q).2
    (fderiv ℝ F₁ (Γ, β₁) (1, 0) * fderiv ℝ F₂ (Γ, β₁) (0, 1) -
        fderiv ℝ F₁ (Γ, β₁) (0, 1) * fderiv ℝ F₂ (Γ, β₁) (1, 0) =
      (32 * Real.sin Γ ^ 2 * Real.sin β₁ ^ 2) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2)) ∧
    (fderiv ℝ F₁ (Γ, β₁) (1, 0) * fderiv ℝ F₂ (Γ, β₁) (0, 1) -
        fderiv ℝ F₁ (Γ, β₁) (0, 1) * fderiv ℝ F₂ (Γ, β₁) (1, 0) ≠ 0) := by
  have hdet : fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).1) (Γ, β₁) (1, 0) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).2) (Γ, β₁) (0, 1) -
      fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).1) (Γ, β₁) (0, 1) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ (asympBifMap k P q).2) (Γ, β₁) (1, 0) =
      (32 * Real.sin Γ ^ 2 * Real.sin β₁ ^ 2) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) := by
    rw [asympBif_jacobianDet_general k hP Γ β₁, hΓ, hβ]; ring
  refine ⟨hdet, ?_⟩
  rw [hdet, show Real.sin Γ ^ 2 = 1 by linarith [Real.sin_sq_add_cos_sq Γ, sq_eq_zero_iff.mpr hΓ],
    show Real.sin β₁ ^ 2 = 1 by linarith [Real.sin_sq_add_cos_sq β₁, sq_eq_zero_iff.mpr hβ]]
  exact div_ne_zero (by norm_num) (mul_ne_zero (four_mul_sq_sub_nine_ne_zero k) (pow_ne_zero 2 hP))

/-- Counterexample showing that the literal printed branch-2 Jacobian matrix (containing a
spurious factor `cos β₁` in the `(2, 2)` entry) disagrees with the claimed determinant value at
`k = 1, P = 1, Γ = π / 2, β₁ = π / 2` (yielding `128 / 225` instead of `-32 / 5`). -/
theorem erratum_printed_bif2_jacobian_branch2 :
    let k : ℕ := 1
    let P : ℝ := 1
    let Γ : ℝ := Real.pi / 2
    let β₁ : ℝ := Real.pi / 2
    let D : ℝ := (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P
    let Mprinted : Matrix (Fin 2) (Fin 2) ℝ :=
      !![8 * (4 * (k : ℝ) ^ 2 + 3) / D * Real.sin Γ * Real.sin β₁,
         -(16 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5)) / D * Real.sin Γ * Real.sin β₁;
         8 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) / D * Real.sin Γ * Real.sin β₁,
         -(4 * (4 * (k : ℝ) ^ 2 + 3) * Real.cos β₁) / D * Real.sin Γ * Real.sin β₁]
    Matrix.det Mprinted = 128 / 225 ∧
    (32 * Real.sin Γ ^ 2 * Real.sin β₁ ^ 2) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) = -(32 / 5) ∧
    Matrix.det Mprinted ≠
      (32 * Real.sin Γ ^ 2 * Real.sin β₁ ^ 2) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) := by
  dsimp only
  rw [Matrix.det_fin_two_of, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

end Papers.arxiv_2401_14227

end
