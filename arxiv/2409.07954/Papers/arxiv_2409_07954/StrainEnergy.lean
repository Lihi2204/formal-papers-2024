module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2409_07954.SemiInverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Punctured Strain Energy, Boundary-Flux Decomposition, and Origin Singularity Asymptotics

This module formalizes under standard Lean axioms the strain-energy analysis on `\Omega_a(c_2, c_1)`
and `\Omega = \Omega(1, R)`: the 2D Lebesgue strain energy, Hooke quadratic-form positivity,
divergence reduction to four outward boundary flux integrals, closed-form circular and ball-arc
evaluations, `E_a(c_2, c_1) - (2 k / a)(c_1 - c_2) \to 0` as `a \to 0^+`, and the strong-ellipticity
dichotomy between `k = 0` and `k \ge 4 R^2`.

## Main declarations

* `strainEnergyDensity`, `strainEnergy`, `strainEnergyDensity_eq_quadraticForm`,
  `strainEnergyDensity_pos_lensRegion`, `strainEnergy_pos`: strain-energy density, 2D Lebesgue
  volume integral, Hooke quadratic form, and strict positivity for `4 c_1^2 \le k`.
* `mechanicalPowerVec`, `energyFluxOuter`, `energyFluxInner`, `energyFluxUpperBall`,
  `energyFluxLowerBall`, `two_mul_strainEnergy_eq_flux_sum`: mechanical-power vector field and
  divergence decomposition `2 E_a(c_2, c_1) = V_1 + V_2 + W_2 + W_1`.
* `energyFluxOuter_eq`, `energyFluxInner_eq`, `energyFluxOuter_ne_paperEnc1`,
  `energyFluxInner_ne_paperEnc2`, `tendsto_energyFluxCircle_sub`,
  `tendsto_abs_energyFluxCircle_sub`: circular flux forms, counterexamples, and asymptotics.
* `mechanicalPowerVec_dot_ballOutwardNormal`, `ballLogCosIntegral`, `energyFluxBall_eq`,
  `energyFluxBall_ne_paperBallfin`, `thetaA_sub_thetaD_le`, `tendsto_ballLogCosIntegral`,
  `tendsto_energyFluxBall`: ball-arc integrands, integration by parts, counterexample, `W \to 0`.
* `tendsto_abs_strainEnergy_sub`, `isBigO_strainEnergy_inv`, `isTheta_strainEnergy_inv`,
  `tendsto_strainEnergy_atTop`, `strainEnergy_add`, `strainEnergy_zero_dichotomy`,
  `strainEnergy_stronglyElliptic_dichotomy`: origin asymptotics, scaling, additivity, and dichotomy.

## Source correspondence

* Section 7 (`\label{gense}`, lines 1222–1521 of `main.tex` in `arXiv:2409.07954v2`):
  `\eqref{gensepreg}`–`\eqref{vwdef}`, `\eqref{uen1}`–`\eqref{Vlimexp}`,
  `\eqref{F1b}`–`\eqref{Wlim}`, and `\eqref{enk0}`–`\eqref{toten}`.

## Formalization Notes

* Finite-`a` circular flux sign (`\eqref{enc1}`, `\eqref{enc2}`, `\eqref{21V}`, `main.tex` lines
  1344, 1356, 1362): the outward integrand times `2 c₁` is `-4 c₁² cos(2θ) - 2 k + k / cos² θ`,
  giving `V_1 = -4 c_1^2 \sin(2\theta_A) - 4 k \theta_A + 2 k \tan\theta_A` and `V_2 = +4 c_2^2
  \sin(2\theta_D) + 4 k \theta_D - 2 k \tan\theta_D` (`energyFluxOuter_ne_paperEnc1`,
  `energyFluxInner_ne_paperEnc2`); `\eqref{Vlimexp}` holds unchanged as `a \to 0^+`.
* Finite-`a` ball-arc sign (`\eqref{ballev}`, `\eqref{ballfin}`, `main.tex` lines 1441–1448,
  1472–1476, plus missing factor `2` in line 1445): for `k \ge 0` the outward integrand is strictly
  positive, so `W_1 + W_2` is the negative of `\eqref{ballfin}` (`energyFluxBall_ne_paperBallfin`);
  all terms vanish as `a \to 0^+`, leaving `\eqref{Wlim}` and `\eqref{enk0}`–`\eqref{toten}` intact.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Strain Energy Density, Hooke Quadratic Form, and Punctured Volume Integral -/

/-- Pointwise strain-energy density `\sum_{\alpha,\beta} \sigma_{\alpha\beta}(x) e_{\alpha\beta}(x)`
pairing `airyStress (realAiryChi k)` with `linearStrain adDisplacement`. -/
def strainEnergyDensity (k : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ α : Fin 2, ∑ β : Fin 2, airyStress (realAiryChi k) x α β * linearStrain adDisplacement x α β
theorem strainEnergyDensity_def (k : ℝ) (x : ℝ × ℝ) : strainEnergyDensity k x =
    ∑ α : Fin 2, ∑ β : Fin 2,
      airyStress (realAiryChi k) x α β * linearStrain adDisplacement x α β := by rfl
private theorem contDiffOn_strainEnergyDensity (k : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (strainEnergyDensity k) {x : ℝ × ℝ | 0 < x.1} := by
  have hU : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hu : ContDiffOn ℝ ω adDisplacement {x : ℝ × ℝ | 0 < x.1} :=
    contDiffOn_adDisplacement_rightHalfPlane
  refine ContDiffOn.sum fun α _ ↦ ContDiffOn.sum fun β _ ↦
    (contDiffOn_airyStress_realAiryChi k α β).mul ?_
  have hp1 := contDiffOn_partialDeriv_of_isOpen (m := n) (contDiffOn_vecComp_comp hu α) hU le_top β
  have hp2 := contDiffOn_partialDeriv_of_isOpen (m := n) (contDiffOn_vecComp_comp hu β) hU le_top α
  simpa only [linearStrain_apply] using (hp1.add hp2).div_const 2
/-- Hooke quadratic form `\sigma : e = 4 \mu e_{12}^2 + (\lambda + 2 \mu) e_{22}^2` (`0 < x_1`). -/
theorem strainEnergyDensity_eq_quadraticForm (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    strainEnergyDensity k x = 4 * semiInverseMu k x * linearStrain adDisplacement x 0 1 ^ 2 +
      (semiInverseLambda k x + 2 * semiInverseMu k x) * linearStrain adDisplacement x 1 1 ^ 2 := by
  rw [strainEnergyDensity_def]; simp only [Fin.sum_univ_two, Fin.isValue,
    ← isotropicDisplacementStress_semiInverse_eq_airyStress k hx₁,
    isotropicDisplacementStress_apply, isotropicStress_zero_one, isotropicStress_one_zero,
    isotropicStress_one_one, linearStrain_adDisplacement_zero_zero,
    linearStrain_symm adDisplacement x 1 0, mul_zero, zero_add]; ring
/-- Strict pointwise positivity of `strainEnergyDensity k` on `lensRegion c₂ c₁` (`4 c₁² ≤ k`). -/
theorem strainEnergyDensity_pos_lensRegion {c₂ c₁ k : ℝ} {x : ℝ × ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (hk : 4 * c₁ ^ 2 ≤ k) (hx : x ∈ lensRegion c₂ c₁) : 0 < strainEnergyDensity k x := by
  have hx₁ := fst_pos_of_mem_lensRegion hc₂ hc hx
  have hmu := semiInverseMu_pos (k := k) (by nlinarith [sq_nonneg c₁]) hx₁
  have hlong := semiInverseLambda_add_two_mu_pos_lensRegion hc₂ hc hk hx
  have hsq : 0 < linearStrain adDisplacement x 0 1 ^ 2 + linearStrain adDisplacement x 1 1 ^ 2 := by
    rw [linearStrain_adDisplacement_zero_one hx₁.ne', linearStrain_adDisplacement_one_one hx₁.ne']
    by_cases hx₂ : x.2 = 0
    · have hq : (x.1 ^ 2 - 0 ^ 2) / (4 * x.1 ^ 2) = (1 : ℝ) / 4 := by field_simp [hx₁.ne']; ring
      rw [hx₂, hq, zero_div]; norm_num
    · have hpos := sq_pos_of_ne_zero (div_ne_zero hx₂ hx₁.ne'); positivity
  rw [strainEnergyDensity_eq_quadraticForm k hx₁]
  by_cases he : linearStrain adDisplacement x 0 1 = 0
  · rw [he] at hsq ⊢; have he11 : 0 < linearStrain adDisplacement x 1 1 ^ 2 := by linarith
    positivity
  · have he01 := sq_pos_of_ne_zero he; positivity
/-- Two-dimensional Lebesgue strain energy `(1 / 2) \int_{\Omega_a(c_2, c_1)} \sigma : e \, dx`. -/
def strainEnergy (c₂ c₁ k a : ℝ) : ℝ :=
  (1 / 2) * ∫ x in omegaPunctured c₂ c₁ a, strainEnergyDensity k x
theorem strainEnergy_def (c₂ c₁ k a : ℝ) : strainEnergy c₂ c₁ k a =
    (1 / 2) * ∫ x in omegaPunctured c₂ c₁ a, strainEnergyDensity k x := by rfl
/-- Twice `strainEnergy c₂ c₁ k a` equals the volume integral of `strainEnergyDensity k`. -/
theorem two_mul_strainEnergy (c₂ c₁ k a : ℝ) :
    2 * strainEnergy c₂ c₁ k a = ∫ x in omegaPunctured c₂ c₁ a, strainEnergyDensity k x := by
  rw [strainEnergy_def]; ring
private theorem integrableOn_strainEnergyDensity_omegaPunctured {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (k : ℝ) :
    IntegrableOn (strainEnergyDensity k) (omegaPunctured c₂ c₁ a) volume := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  let K : Set (ℝ × ℝ) := closedLens c₂ c₁ \ {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < a ^ 2}
  have hK_cl : IsClosed K :=
    (isClosed_closedLens c₂ c₁).sdiff (isOpen_lt (by fun_prop) continuous_const)
  have hK_ball : K ⊆ Metric.closedBall (c₁, (0 : ℝ)) c₁ := fun x ⟨hx_lens, _⟩ ↦ by
    have h₁ : (x.1 - c₁) ^ 2 + x.2 ^ 2 ≤ c₁ ^ 2 := by
      have hle := hx_lens.2; rwa [circlePsi_def, div_le_iff₀ (by positivity), one_mul] at hle
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]; simpa [Real.dist_eq] using
      ⟨by nlinarith [sq_abs (x.1 - c₁), sq_nonneg x.2, abs_nonneg (x.1 - c₁)],
        by nlinarith [sq_abs x.2, sq_nonneg (x.1 - c₁), abs_nonneg x.2]⟩
  have hK_cpct := (isCompact_closedBall (c₁, (0 : ℝ)) c₁).of_isClosed_subset hK_cl hK_ball
  have hK_right : K ⊆ {x : ℝ × ℝ | 0 < x.1} := fun x ⟨hx_lens, hx_out⟩ ↦
    (fst_pos_and_circleParam_mem_Icc_of_mem_closedLens_diff_zero hc₂ hc
      ⟨hx_lens, by rintro rfl; exact hx_out (by simpa using sq_pos_of_pos ha)⟩).1
  exact (((contDiffOn_strainEnergyDensity k (n := 0)).continuousOn.mono hK_right
    ).integrableOn_compact hK_cpct).mono_set fun x hx ↦
      ⟨⟨(mem_omegaPunctured.mp hx).1.1.le, (mem_omegaPunctured.mp hx).1.2.le⟩,
        not_lt.mpr (mem_omegaPunctured.mp hx).2.le⟩
/-- Strict positivity `0 < strainEnergy c₂ c₁ k a` (`0 < c₂ < c₁`, `0 < a < 2 c₂`, `4 c₁² ≤ k`). -/
theorem strainEnergy_pos {c₂ c₁ k a : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a)
    (hac₂ : a < 2 * c₂) (hk : 4 * c₁ ^ 2 ≤ k) : 0 < strainEnergy c₂ c₁ k a := by
  have hint := integrableOn_strainEnergyDensity_omegaPunctured hc₂ hc ha k
  have hpos : ∀ x ∈ omegaPunctured c₂ c₁ a, 0 < strainEnergyDensity k x := fun x hx ↦
    strainEnergyDensity_pos_lensRegion hc₂ hc hk (mem_omegaPunctured.mp hx).1
  have hae : 0 ≤ᵐ[volume.restrict (omegaPunctured c₂ c₁ a)] strainEnergyDensity k :=
    (ae_restrict_iff' (isOpen_omegaPunctured c₂ c₁ a).measurableSet).mpr
      (Eventually.of_forall fun x hx ↦ (hpos x hx).le)
  have hne : (omegaPunctured c₂ c₁ a).Nonempty :=
    ⟨(c₂ + c₁, 0), mem_omegaPunctured.mpr ⟨add_zero_mem_lensRegion hc₂ hc, by nlinarith⟩⟩
  have hint_pos : 0 < ∫ x in omegaPunctured c₂ c₁ a, strainEnergyDensity k x :=
    (setIntegral_pos_iff_support_of_nonneg_ae hae hint).mpr <| by
      rw [inter_eq_self_of_subset_right fun x hx ↦ (hpos x hx).ne']
      exact (isOpen_omegaPunctured c₂ c₁ a).measure_pos volume hne
  rw [strainEnergy_def]; linarith

/-! ### 2. Mechanical-Power Vector Field and Boundary-Flux Divergence Decomposition -/

/-- Mechanical-power vector field `(u_1 \sigma_{11} + u_2 \sigma_{21}, u_1 \sigma_{12} +
u_2 \sigma_{22})` for `adDisplacement` and `airyStress (realAiryChi k)`. -/
def mechanicalPowerVec (k : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((adDisplacement x).1 * airyStress (realAiryChi k) x 0 0 +
      (adDisplacement x).2 * airyStress (realAiryChi k) x 1 0,
    (adDisplacement x).1 * airyStress (realAiryChi k) x 0 1 +
      (adDisplacement x).2 * airyStress (realAiryChi k) x 1 1)
@[simp, grind =] theorem mechanicalPowerVec_fst (k : ℝ) (x : ℝ × ℝ) : (mechanicalPowerVec k x).1 =
    (adDisplacement x).1 * airyStress (realAiryChi k) x 0 0 +
      (adDisplacement x).2 * airyStress (realAiryChi k) x 1 0 := by rfl
@[simp, grind =] theorem mechanicalPowerVec_snd (k : ℝ) (x : ℝ × ℝ) : (mechanicalPowerVec k x).2 =
    (adDisplacement x).1 * airyStress (realAiryChi k) x 0 1 +
      (adDisplacement x).2 * airyStress (realAiryChi k) x 1 1 := by rfl
/-- Divergence identity `\mathrm{div}(u_\alpha \sigma_{\alpha\beta}) = \sigma : e` on `0 < x_1`. -/
theorem planarDiv_mechanicalPowerVec (k : ℝ) {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    planarDiv (mechanicalPowerVec k) x = strainEnergyDensity k x :=
  planarDiv_mechanicalPower_eq_strainEnergyDensity (isOpen_lt continuous_const continuous_fst)
    (contDiffOn_airyStress_realAiryChi k) (fun y _ ↦ airyStress_isSymm (realAiryChi k) y)
    (isInEquilibrium_airyStress_realAiryChi k) contDiffOn_adDisplacement_rightHalfPlane hx₁
/-- Outward-normal mechanical-power flux line integral `V_1` along `\partial \Omega_a^{c_1}`. -/
def energyFluxOuter (k c₁ a : ℝ) : ℝ := ∫ θ in thetaB c₁ a..thetaA c₁ a,
  ((mechanicalPowerVec k (circleCurve c₁ θ)).1 * (circleOutwardNormal c₁ (circleCurve c₁ θ)).1 +
    (mechanicalPowerVec k (circleCurve c₁ θ)).2 * (circleOutwardNormal c₁ (circleCurve c₁ θ)).2) *
    (2 * c₁)
/-- Outward-normal mechanical-power flux line integral `V_2` along `\partial \Omega_a^{c_2}`. -/
def energyFluxInner (k c₂ a : ℝ) : ℝ := ∫ θ in thetaC c₂ a..thetaD c₂ a,
  ((mechanicalPowerVec k (circleCurve c₂ θ)).1 *
      (innerCircleOutwardNormal c₂ (circleCurve c₂ θ)).1 +
    (mechanicalPowerVec k (circleCurve c₂ θ)).2 *
      (innerCircleOutwardNormal c₂ (circleCurve c₂ θ)).2) * (2 * c₂)
/-- Outward-normal mechanical-power flux line integral `W_2` along `\partial_{DA} B(0, a)`. -/
def energyFluxUpperBall (k c₂ c₁ a : ℝ) : ℝ := ∫ θ in thetaD c₂ a..thetaA c₁ a,
  ((mechanicalPowerVec k (ballCurve a θ)).1 * (ballOutwardNormal a (ballCurve a θ)).1 +
    (mechanicalPowerVec k (ballCurve a θ)).2 * (ballOutwardNormal a (ballCurve a θ)).2) * a
/-- Outward-normal mechanical-power flux line integral `W_1` along `\partial_{BC} B(0, a)`. -/
def energyFluxLowerBall (k c₂ c₁ a : ℝ) : ℝ := ∫ θ in thetaB c₁ a..thetaC c₂ a,
  ((mechanicalPowerVec k (ballCurve a θ)).1 * (ballOutwardNormal a (ballCurve a θ)).1 +
    (mechanicalPowerVec k (ballCurve a θ)).2 * (ballOutwardNormal a (ballCurve a θ)).2) * a
/-- Divergence decomposition `2 E_a = V_1 + V_2 + W_2 + W_1` (`0 < c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem two_mul_strainEnergy_eq_flux_sum {c₂ c₁ a : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a)
    (hac₂ : a < 2 * c₂) (k : ℝ) : 2 * strainEnergy c₂ c₁ k a = energyFluxOuter k c₁ a +
      energyFluxInner k c₂ a + energyFluxUpperBall k c₂ c₁ a + energyFluxLowerBall k c₂ c₁ a := by
  have hU : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hX : ContDiffOn ℝ 1 (mechanicalPowerVec k) {x : ℝ × ℝ | 0 < x.1} :=
    contDiffOn_mechanicalPower (contDiffOn_airyStress_realAiryChi k)
      contDiffOn_adDisplacement_rightHalfPlane
  have hcongr : EqOn (strainEnergyDensity k) (fun x ↦ (fderiv ℝ (mechanicalPowerVec k) x (1, 0)).1 +
      (fderiv ℝ (mechanicalPowerVec k) x (0, 1)).2) (omegaPunctured c₂ c₁ a) := fun x hx ↦ by
    have hx₁ := fst_pos_of_mem_lensRegion hc₂ hc (mem_omegaPunctured.mp hx).1
    have hdiff := (hX.contDiffAt (hU.mem_nhds hx₁)).differentiableAt one_ne_zero
    have h0 := partialDeriv_vecComp_comp hdiff 0 0; have h1 := partialDeriv_vecComp_comp hdiff 1 1
    simp only [vecComp_zero, vecComp_one] at h0 h1
    rw [← planarDiv_mechanicalPowerVec k hx₁, planarDiv_def, h0, h1, partialDeriv_def,
      partialDeriv_def, basisVec_zero, basisVec_one]
  rw [two_mul_strainEnergy, setIntegral_congr_fun (isOpen_omegaPunctured c₂ c₁ a).measurableSet
    hcongr, integral_planarDiv_omegaPunctured hc₂ hc ha hac₂ hX, energyFluxOuter, energyFluxInner,
    energyFluxUpperBall, energyFluxLowerBall]

/-! ### 3. Circular Boundary Integrals `V₁`, `V₂`, Counterexamples, and `a → 0⁺` Asymptotics -/

private theorem polarRadius_circleCurve {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    polarRadius (circleCurve c θ) = 2 * c * Real.cos θ := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  rw [polarRadius_def, congrArg Prod.fst (circleCurve_eq_two_mul_cos c θ),
    congrArg Prod.snd (circleCurve_eq_two_mul_cos c θ)]
  have hsq : (2 * c * Real.cos θ ^ 2) ^ 2 + (2 * c * Real.cos θ * Real.sin θ) ^ 2 =
      (2 * c * Real.cos θ) ^ 2 := by
    linear_combination (2 * c * Real.cos θ) ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_sq (by positivity)]
private theorem polarAngle_circleCurve {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : polarAngle (circleCurve c θ) = θ := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  rw [polarAngle_def, congrArg Prod.fst (circleCurve_eq_two_mul_cos c θ),
    congrArg Prod.snd (circleCurve_eq_two_mul_cos c θ)]
  have hdiv : 2 * c * Real.cos θ * Real.sin θ / (2 * c * Real.cos θ ^ 2) = Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc.ne', hcos]
  rw [hdiv, Real.arctan_tan hθ.1 hθ.2]
private theorem circleFlux_integrand_closed (k : ℝ) {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ((mechanicalPowerVec k (circleCurve c θ)).1 * (circleOutwardNormal c (circleCurve c θ)).1 +
      (mechanicalPowerVec k (circleCurve c θ)).2 * (circleOutwardNormal c (circleCurve c θ)).2) *
        (2 * c) = -4 * c ^ 2 * Real.cos (2 * θ) - 2 * k + k / Real.cos θ ^ 2 := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hx₁ : 0 < (circleCurve c θ).1 := by
    rw [congrArg Prod.fst (circleCurve_eq_two_mul_cos c θ)]; positivity
  rw [mechanicalPowerVec_fst, mechanicalPowerVec_snd, adDisplacement_circleCurve hc hθ,
    circleOutwardNormal_circleCurve hc.ne' θ, airyStress_realAiryChi_zero_zero k hx₁,
    airyStress_realAiryChi_one_one k hx₁, airyStress_realAiryChi_zero_one k hx₁,
    airyStress_realAiryChi_one_zero k hx₁, polarRadius_circleCurve hc hθ,
    polarAngle_circleCurve hc hθ]
  dsimp only; set q := ((2 * c * Real.cos θ) ^ 2 + k) / (2 * c * Real.cos θ) ^ 2
  have h1 : ((c * Real.sin (2 * θ) * (-2 * (2 * θ + q * Real.sin (2 * θ))) +
      -c * Real.cos (2 * θ) * (2 * q * Real.cos (2 * θ))) * Real.cos (2 * θ) +
      (c * Real.sin (2 * θ) * (2 * q * Real.cos (2 * θ)) +
      -c * Real.cos (2 * θ) * (2 * (-2 * θ + q * Real.sin (2 * θ)))) * Real.sin (2 * θ)) *
      (2 * c) = -4 * c ^ 2 * q * Real.cos (2 * θ) := by
    linear_combination -4 * c ^ 2 * q * Real.cos (2 * θ) * Real.cos_sq_add_sin_sq (2 * θ)
  rw [h1]; dsimp only [q]; have hcos_ne := hcos.ne'; have hc_ne := hc.ne'
  rw [Real.cos_two_mul]; field_simp [hc_ne, hcos_ne]; ring
private theorem hasDerivAt_circleFlux_antideriv (k c : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ -2 * c ^ 2 * Real.sin (2 * t) - 2 * k * t + k * Real.tan t)
      (-4 * c ^ 2 * Real.cos (2 * θ) - 2 * k + k / Real.cos θ ^ 2) θ := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
  have h1 := (((Real.hasDerivAt_sin (2 * θ)).comp θ hlin).const_mul (-2 * c ^ 2)).congr_deriv
    (by ring : -2 * c ^ 2 * (Real.cos (2 * θ) * 2) = -4 * c ^ 2 * Real.cos (2 * θ))
  have h2 : HasDerivAt (fun t ↦ 2 * k * t) (2 * k) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * k)
  have h3 : HasDerivAt (fun t ↦ k * Real.tan t) (k / Real.cos θ ^ 2) θ := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_tan hcos).const_mul k
  exact (h1.sub h2).add h3
/-- Closed form `energyFluxOuter k c₁ a = -4 c₁² sin(2 θ_A) - 4 k θ_A + 2 k tan θ_A`. -/
theorem energyFluxOuter_eq (k : ℝ) {c₁ a : ℝ} (ha : 0 < a) (hac₁ : a < 2 * c₁) :
    energyFluxOuter k c₁ a = -4 * c₁ ^ 2 * Real.sin (2 * thetaA c₁ a) -
      4 * k * thetaA c₁ a + 2 * k * Real.tan (thetaA c₁ a) := by
  have hc₁ : 0 < c₁ := by linarith
  have hθA := thetaIntersect_mem_Ioo ha hac₁; rw [← thetaA_def] at hθA
  have hsub : uIcc (thetaB c₁ a) (thetaA c₁ a) ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [thetaB_eq_neg_thetaA, uIcc_of_le (by linarith [hθA.1])]
    exact fun θ hθ ↦ ⟨by linarith [hθ.1, hθA.2], by linarith [hθ.2, hθA.2]⟩
  have hcongr := intervalIntegral.integral_congr (μ := volume) (a := thetaB c₁ a) (b := thetaA c₁ a)
    fun θ hθ ↦ circleFlux_integrand_closed k hc₁ (hsub hθ)
  have hint : IntervalIntegrable (fun θ ↦ -4 * c₁ ^ 2 * Real.cos (2 * θ) - 2 * k +
      k / Real.cos θ ^ 2) volume (thetaB c₁ a) (thetaA c₁ a) :=
    (((continuousOn_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousOn).sub continuousOn_const).add
      (continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn fun θ hθ ↦
        pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne')).intervalIntegrable
  rw [energyFluxOuter, hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ ↦ hasDerivAt_circleFlux_antideriv k c₁ (hsub hθ)) hint,
    thetaB_eq_neg_thetaA, mul_neg, Real.sin_neg, Real.tan_neg]; ring
/-- Closed form `energyFluxInner k c₂ a = 4 c₂² sin(2 θ_D) + 4 k θ_D - 2 k tan θ_D`. -/
theorem energyFluxInner_eq (k : ℝ) {c₂ a : ℝ} (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    energyFluxInner k c₂ a = 4 * c₂ ^ 2 * Real.sin (2 * thetaD c₂ a) +
      4 * k * thetaD c₂ a - 2 * k * Real.tan (thetaD c₂ a) := by
  have hc₂ : 0 < c₂ := by linarith
  have heq : energyFluxInner k c₂ a = -energyFluxOuter k c₂ a := by
    rw [energyFluxInner, energyFluxOuter, thetaC_def, thetaD_def, thetaB_def, thetaA_def,
      ← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [innerCircleOutwardNormal_circleCurve hc₂.ne', circleOutwardNormal_circleCurve hc₂.ne']; ring
  rw [heq, energyFluxOuter_eq k ha hac₂, thetaA_def, ← thetaD_def]; ring
/-- Combined circular boundary flux `V_1 + V_2` for `0 < c_2 < c_1` and `0 < a < 2 c_2`. -/
theorem energyFluxOuter_add_energyFluxInner (k : ℝ) {c₂ c₁ a : ℝ} (hc : c₂ < c₁) (ha : 0 < a)
    (hac₂ : a < 2 * c₂) : energyFluxOuter k c₁ a + energyFluxInner k c₂ a =
      -4 * c₁ ^ 2 * Real.sin (2 * thetaA c₁ a) + 4 * c₂ ^ 2 * Real.sin (2 * thetaD c₂ a) -
        4 * k * (thetaA c₁ a - thetaD c₂ a) +
        2 * k * (Real.tan (thetaA c₁ a) - Real.tan (thetaD c₂ a)) := by
  rw [energyFluxOuter_eq k ha (by linarith), energyFluxInner_eq k ha hac₂]; ring
private theorem thetaA_two_two : thetaA 2 2 = Real.pi / 3 := by
  rw [thetaA_def, thetaIntersect_def, show (2 : ℝ) / (2 * 2) = 1 / 2 by norm_num,
    ← Real.cos_pi_div_three]; exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
private theorem sin_two_mul_pi_div_three : Real.sin (2 * (Real.pi / 3)) = √3 / 2 := by
  rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]
/-- Counterexample at `c₁ = 2, a = 2`: `energyFluxOuter 0 2 2 = -8 \sqrt{3}` vs `+8 \sqrt{3}`, and
at `k = 16` (`4 c₁² \le k`) the flipped-sign expression equals neither `+V_1` nor `-V_1`. -/
theorem energyFluxOuter_ne_paperEnc1 :
    energyFluxOuter 0 2 2 = -8 * √3 ∧
      4 * (2 : ℝ) ^ 2 * Real.sin (2 * thetaA 2 2) - 4 * 0 * thetaA 2 2 +
        2 * 0 * Real.tan (thetaA 2 2) = 8 * √3 ∧
      energyFluxOuter 0 2 2 ≠ 4 * (2 : ℝ) ^ 2 * Real.sin (2 * thetaA 2 2) -
        4 * 0 * thetaA 2 2 + 2 * 0 * Real.tan (thetaA 2 2) ∧
      energyFluxOuter 16 2 2 ≠ 4 * (2 : ℝ) ^ 2 * Real.sin (2 * thetaA 2 2) -
        4 * 16 * thetaA 2 2 + 2 * 16 * Real.tan (thetaA 2 2) ∧
      -energyFluxOuter 16 2 2 ≠ 4 * (2 : ℝ) ^ 2 * Real.sin (2 * thetaA 2 2) -
        4 * 16 * thetaA 2 2 + 2 * 16 * Real.tan (thetaA 2 2) := by
  have hs3 : 0 < (√3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := energyFluxOuter_eq 0 (c₁ := 2) (a := 2) (by norm_num) (by norm_num)
  have h16 := energyFluxOuter_eq 16 (c₁ := 2) (a := 2) (by norm_num) (by norm_num)
  rw [thetaA_two_two, sin_two_mul_pi_div_three, Real.tan_pi_div_three] at h0 h16 ⊢
  exact ⟨by linarith, by ring, by linarith, by linarith, fun _ ↦ by nlinarith [Real.pi_gt_three]⟩
/-- Counterexample for `V_2` at `c₂ = 2, a = 2`: `energyFluxInner 0 2 2 = 8 \sqrt{3}`, and at
`k = 16` (`4 c₂² \le k`) `-4 c₂² \sin(2\theta_D) + 4 k \theta_D - 2 k \tan\theta_D \ne \pm V_2`. -/
theorem energyFluxInner_ne_paperEnc2 :
    energyFluxInner 0 2 2 = 8 * √3 ∧
      energyFluxInner 0 2 2 ≠ -4 * (2 : ℝ) ^ 2 * Real.sin (2 * thetaD 2 2) +
        4 * 0 * thetaD 2 2 - 2 * 0 * Real.tan (thetaD 2 2) ∧
      energyFluxInner 16 2 2 ≠ -4 * (2 : ℝ) ^ 2 * Real.sin (2 * thetaD 2 2) +
        4 * 16 * thetaD 2 2 - 2 * 16 * Real.tan (thetaD 2 2) ∧
      -energyFluxInner 16 2 2 ≠ -4 * (2 : ℝ) ^ 2 * Real.sin (2 * thetaD 2 2) +
        4 * 16 * thetaD 2 2 - 2 * 16 * Real.tan (thetaD 2 2) := by
  have hs3 : 0 < (√3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hθD : thetaD 2 2 = Real.pi / 3 := thetaA_two_two
  have h0 := energyFluxInner_eq 0 (c₂ := 2) (a := 2) (by norm_num) (by norm_num)
  have h16 := energyFluxInner_eq 16 (c₂ := 2) (a := 2) (by norm_num) (by norm_num)
  rw [hθD, sin_two_mul_pi_div_three, Real.tan_pi_div_three] at h0 h16 ⊢
  exact ⟨by linarith, by linarith, by linarith, fun _ ↦ by nlinarith [Real.pi_gt_three]⟩
/-- Signed `a \to 0^+` asymptotic `(V_1 + V_2) - (4 k / a)(c_1 - c_2) \to 0` (`0 < c_2 < c_1`). -/
theorem tendsto_energyFluxCircle_sub {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (k : ℝ) :
    Tendsto (fun a ↦ (energyFluxOuter k c₁ a + energyFluxInner k c₂ a) - (4 * k / a) * (c₁ - c₂))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have hsin : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun a ↦ Real.sin (2 * thetaIntersect c a)) (𝓝[>] 0) (𝓝 0) :=
    fun {c} hc_pos ↦ by
      have h2 : Tendsto (fun a ↦ 2 * thetaIntersect c a) (𝓝[>] 0) (𝓝 Real.pi) := by
        simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using
          (tendsto_thetaIntersect_nhdsWithin_zero hc_pos).const_mul 2
      simpa only [Function.comp_def, Real.sin_pi] using
        (Real.continuous_sin.tendsto Real.pi).comp h2
  have hθ : Tendsto (fun a ↦ thetaA c₁ a - thetaD c₂ a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_thetaA hc₁).sub (tendsto_thetaD hc₂)
  have hcomb := ((((hsin hc₁).const_mul (-4 * c₁ ^ 2)).add ((hsin hc₂).const_mul (4 * c₂ ^ 2))).sub
    (hθ.const_mul (4 * k))).add (((tendsto_tan_thetaIntersect_sub_nhdsWithin_zero hc₁).sub
      (tendsto_tan_thetaIntersect_sub_nhdsWithin_zero hc₂)).const_mul (2 * k))
  simp only [mul_zero, add_zero, sub_zero] at hcomb; refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c₂)] with a ha
  rw [energyFluxOuter_add_energyFluxInner k hc ha.1 ha.2, thetaA_def, thetaD_def]
  have ha_ne := ha.1.ne'; field_simp [ha_ne]; ring
/-- Absolute-value asymptotic `|V_1 + V_2| - (4 k / a) |c_1 - c_2| \to 0` (`0 \le k`). -/
theorem tendsto_abs_energyFluxCircle_sub {c₂ c₁ k : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hk : 0 ≤ k) :
    Tendsto (fun a ↦ |energyFluxOuter k c₁ a + energyFluxInner k c₂ a| - (4 * k / a) * |c₁ - c₂|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsub := (tendsto_energyFluxCircle_sub hc₂ hc k).abs; rw [abs_zero] at hsub
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hsub
      (Eventually.of_forall fun a ↦ norm_nonneg
        (|energyFluxOuter k c₁ a + energyFluxInner k c₂ a| - (4 * k / a) * |c₁ - c₂|)) ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  have hpos : 0 ≤ (4 * k / a) * (c₁ - c₂) :=
    mul_nonneg (div_nonneg (by positivity) ha.le) (sub_nonneg.mpr hc.le)
  calc ‖|energyFluxOuter k c₁ a + energyFluxInner k c₂ a| - (4 * k / a) * |c₁ - c₂|‖
      = abs (|energyFluxOuter k c₁ a + energyFluxInner k c₂ a| - |(4 * k / a) * (c₁ - c₂)|) := by
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hc), abs_of_nonneg hpos]
    _ ≤ |(energyFluxOuter k c₁ a + energyFluxInner k c₂ a) - (4 * k / a) * (c₁ - c₂)| :=
        abs_abs_sub_abs_le_abs_sub _ _

/-! ### 4. Ball-Arc Integrands, Integration by Parts, Counterexample, and `W₁ + W₂ → 0` -/

private theorem polarRadius_ballCurve {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    polarRadius (ballCurve a θ) = a := by
  rw [polarRadius_def, ballCurve_fst, ballCurve_snd]
  have hsq : (a * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2 = a ^ 2 := by
    linear_combination a ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_sq ha.le]
private theorem polarAngle_ballCurve {a θ : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : polarAngle (ballCurve a θ) = θ := by
  rw [polarAngle_def, ballCurve_fst, ballCurve_snd, mul_div_mul_left _ _ ha.ne',
    ← Real.tan_eq_sin_div_cos, Real.arctan_tan hθ.1 hθ.2]
private theorem thetaD_thetaA_uIcc_sub_Ioo {c₂ c₁ a : ℝ} (hc : c₂ < c₁) (ha : 0 < a)
    (hac₂ : a < 2 * c₂) :
    uIcc (thetaD c₂ a) (thetaA c₁ a) ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hord := thetaD_thetaA_order ha hac₂ hc; rw [uIcc_of_le hord.2.1.le]
  exact fun θ hθ ↦ ⟨by linarith [hθ.1, hord.1, Real.pi_pos], by linarith [hθ.2, hord.2.2]⟩
/-- Horizontal mechanical-power component along `ballCurve a θ` (`0 < a`, `|\theta| < \pi / 2`). -/
theorem mechanicalPowerVec_ballCurve_fst (k : ℝ) {a θ : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : (mechanicalPowerVec k (ballCurve a θ)).1 =
      -4 * a * θ * Real.sin θ - a * (1 + k / a ^ 2) / Real.cos θ := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ; have hx₁ : 0 < (ballCurve a θ).1 := mul_pos ha hcos
  rw [mechanicalPowerVec_fst, adDisplacement_ballCurve ha.ne' hcos.ne',
    airyStress_realAiryChi_zero_zero k hx₁, airyStress_realAiryChi_one_zero k hx₁,
    polarRadius_ballCurve ha θ, polarAngle_ballCurve ha hθ]
  have ha_ne := ha.ne'; have hcos_ne := hcos.ne'
  have htrig : 2 * Real.sin θ * Real.sin (2 * θ) * Real.cos θ + Real.cos (2 * θ) ^ 2 = 1 := by
    rw [Real.sin_two_mul, Real.cos_two_mul']
    linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * Real.cos_sq_add_sin_sq θ
  dsimp only; field_simp [ha_ne, hcos_ne]; linear_combination -(a ^ 2 + k) * htrig
/-- Vertical mechanical-power component along `ballCurve a θ` (`0 < a`, `|\theta| < \pi / 2`). -/
theorem mechanicalPowerVec_ballCurve_snd (k : ℝ) {a θ : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (mechanicalPowerVec k (ballCurve a θ)).2 = 2 * a * θ * Real.cos (2 * θ) / Real.cos θ := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ; have hx₁ : 0 < (ballCurve a θ).1 := mul_pos ha hcos
  rw [mechanicalPowerVec_snd, adDisplacement_ballCurve ha.ne' hcos.ne',
    airyStress_realAiryChi_zero_one k hx₁, airyStress_realAiryChi_one_one k hx₁,
    polarRadius_ballCurve ha θ, polarAngle_ballCurve ha hθ, Real.sin_two_mul]
  have ha_ne := ha.ne'; have hcos_ne := hcos.ne'; dsimp only; field_simp [ha_ne, hcos_ne]; ring
/-- Outward-normal contraction `2 a \theta \tan\theta + a(1 + k / a^2)` along `ballCurve a θ`. -/
theorem mechanicalPowerVec_dot_ballOutwardNormal (k : ℝ) {a θ : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (mechanicalPowerVec k (ballCurve a θ)).1 * (ballOutwardNormal a (ballCurve a θ)).1 +
        (mechanicalPowerVec k (ballCurve a θ)).2 * (ballOutwardNormal a (ballCurve a θ)).2 =
      2 * a * θ * Real.tan θ + a * (1 + k / a ^ 2) := by
  have hcos_ne := (Real.cos_pos_of_mem_Ioo hθ).ne'
  rw [mechanicalPowerVec_ballCurve_fst k ha hθ, mechanicalPowerVec_ballCurve_snd k ha hθ,
    ballOutwardNormal_ballCurve ha.ne' θ, Real.tan_eq_sin_div_cos, Real.cos_two_mul]
  dsimp only; field_simp [hcos_ne]; ring
/-- Integral of `\log(\cos\theta)` over `[\theta_D, \theta_A]` and `[\theta_B, \theta_C]`. -/
def ballLogCosIntegral (c₂ c₁ a : ℝ) : ℝ :=
  (∫ θ in thetaD c₂ a..thetaA c₁ a, Real.log (Real.cos θ)) +
    (∫ θ in thetaB c₁ a..thetaC c₂ a, Real.log (Real.cos θ))
theorem ballLogCosIntegral_def (c₂ c₁ a : ℝ) : ballLogCosIntegral c₂ c₁ a =
    (∫ θ in thetaD c₂ a..thetaA c₁ a, Real.log (Real.cos θ)) +
      (∫ θ in thetaB c₁ a..thetaC c₂ a, Real.log (Real.cos θ)) := by rfl
/-- Reflection symmetry doubling `ballLogCosIntegral c₂ c₁ a` over `[\theta_D, \theta_A]`. -/
theorem ballLogCosIntegral_eq_two_mul (c₂ c₁ a : ℝ) :
    ballLogCosIntegral c₂ c₁ a = 2 * ∫ θ in thetaD c₂ a..thetaA c₁ a, Real.log (Real.cos θ) := by
  rw [ballLogCosIntegral_def, thetaB_eq_neg_thetaA, thetaC_eq_neg_thetaD]
  have heven : (∫ θ in -thetaA c₁ a..-thetaD c₂ a, Real.log (Real.cos θ)) =
      ∫ θ in thetaD c₂ a..thetaA c₁ a, Real.log (Real.cos θ) := by
    simpa [Real.cos_neg] using intervalIntegral.integral_comp_neg
      (f := fun θ ↦ Real.log (Real.cos θ)) (a := -thetaA c₁ a) (b := -thetaD c₂ a)
  rw [heven]; ring
/-- Antiderivative `\frac{d}{d\theta}(-\log(\cos\theta)) = \tan\theta` on `(-\pi / 2, \pi / 2)`. -/
theorem hasDerivAt_neg_log_cos {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ -Real.log (Real.cos t)) (Real.tan θ) θ := by
  refine ((Real.hasDerivAt_log (Real.cos_pos_of_mem_Ioo hθ).ne').comp θ
    (Real.hasDerivAt_cos θ)).neg.congr_deriv ?_; rw [Real.tan_eq_sin_div_cos]; ring
/-- Reflection equality `energyFluxLowerBall k c₂ c₁ a = energyFluxUpperBall k c₂ c₁ a`. -/
theorem energyFluxLowerBall_eq_energyFluxUpperBall (k : ℝ) {c₂ c₁ a : ℝ} (hc : c₂ < c₁)
    (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    energyFluxLowerBall k c₂ c₁ a = energyFluxUpperBall k c₂ c₁ a := by
  have hord := thetaD_thetaA_order ha hac₂ hc; have hup := thetaD_thetaA_uIcc_sub_Ioo hc ha hac₂
  let g : ℝ → ℝ := fun θ ↦ (2 * a * θ * Real.tan θ + a * (1 + k / a ^ 2)) * a
  have hlow : uIcc (thetaB c₁ a) (thetaC c₂ a) ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [thetaB_eq_neg_thetaA, thetaC_eq_neg_thetaD, uIcc_of_le (by linarith [hord.2.1])]
    exact fun θ hθ ↦ ⟨by linarith [hθ.1, hord.2.2], by linarith [hθ.2, hord.1, Real.pi_pos]⟩
  rw [energyFluxLowerBall, energyFluxUpperBall,
    intervalIntegral.integral_congr (a := thetaD c₂ a) (b := thetaA c₁ a) fun θ hθ ↦ by
      rw [mechanicalPowerVec_dot_ballOutwardNormal k ha (hup hθ)],
    intervalIntegral.integral_congr (a := thetaB c₁ a) (b := thetaC c₂ a) fun θ hθ ↦ by
      rw [mechanicalPowerVec_dot_ballOutwardNormal k ha (hlow hθ)],
    thetaB_eq_neg_thetaA, thetaC_eq_neg_thetaD]
  have hge : ∀ θ, g (-θ) = g θ := fun θ ↦ by dsimp [g]; rw [Real.tan_neg]; ring
  simpa only [hge, neg_neg] using intervalIntegral.integral_comp_neg (f := g)
    (a := -thetaA c₁ a) (b := -thetaD c₂ a)
/-- Integration-by-parts closed form for `W_2 + W_1` (`0 < c_2 < c_1`, `0 < a < 2 c_2`). -/
theorem energyFluxBall_eq (k : ℝ) {c₂ c₁ a : ℝ} (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    energyFluxUpperBall k c₂ c₁ a + energyFluxLowerBall k c₂ c₁ a =
      2 * a ^ 2 * ballLogCosIntegral c₂ c₁ a -
        4 * a ^ 2 * (thetaA c₁ a * Real.log (Real.cos (thetaA c₁ a)) -
          thetaD c₂ a * Real.log (Real.cos (thetaD c₂ a))) +
        2 * (a ^ 2 + k) * (thetaA c₁ a - thetaD c₂ a) := by
  have hsub := thetaD_thetaA_uIcc_sub_Ioo hc ha hac₂
  have hcos_ne : ∀ θ ∈ uIcc (thetaD c₂ a) (thetaA c₁ a), Real.cos θ ≠ 0 := fun θ hθ ↦
    (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hder : ∀ θ ∈ uIcc (thetaD c₂ a) (thetaA c₁ a), HasDerivAt
      (fun t ↦ t * (-Real.log (Real.cos t))) (-Real.log (Real.cos θ) + θ * Real.tan θ) θ :=
    fun θ hθ ↦ by simpa only [id_eq, one_mul] using
      (hasDerivAt_id θ).fun_mul (hasDerivAt_neg_log_cos (hsub hθ))
  have hint_log : IntervalIntegrable (fun θ ↦ -Real.log (Real.cos θ)) volume (thetaD c₂ a)
      (thetaA c₁ a) :=
    ((Real.continuousOn_log.comp Real.continuous_cos.continuousOn hcos_ne).neg).intervalIntegrable
  have hint_tan : IntervalIntegrable (fun θ ↦ θ * Real.tan θ) volume (thetaD c₂ a) (thetaA c₁ a) :=
    (continuousOn_id.mul (Real.continuousOn_tan.mono hcos_ne)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hint_log.add hint_tan)
  rw [intervalIntegral.integral_add hint_log hint_tan, intervalIntegral.integral_neg] at hftc
  have ha_ne := ha.ne'
  have hup : energyFluxUpperBall k c₂ c₁ a =
      ∫ θ in thetaD c₂ a..thetaA c₁ a, (2 * a ^ 2 * (θ * Real.tan θ) + (a ^ 2 + k)) := by
    rw [energyFluxUpperBall]; exact intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [mechanicalPowerVec_dot_ballOutwardNormal k ha (hsub hθ)]; field_simp [ha_ne]
  rw [energyFluxLowerBall_eq_energyFluxUpperBall k hc ha hac₂, hup,
    intervalIntegral.integral_add (hint_tan.const_mul (2 * a ^ 2)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    ballLogCosIntegral_eq_two_mul]; linear_combination 4 * a ^ 2 * hftc
/-- Strict positivity `0 < W_2 + W_1` for `0 < c_2 < c_1`, `0 < a < 2 c_2`, and `0 \le k`. -/
theorem energyFluxBall_pos {c₂ c₁ k a : ℝ} (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂)
    (hk : 0 ≤ k) : 0 < energyFluxUpperBall k c₂ c₁ a + energyFluxLowerBall k c₂ c₁ a := by
  have hord := thetaD_thetaA_order ha hac₂ hc; have hsub := thetaD_thetaA_uIcc_sub_Ioo hc ha hac₂
  let g : ℝ → ℝ := fun θ ↦ (2 * a * θ * Real.tan θ + a * (1 + k / a ^ 2)) * a
  have hg_cont : ContinuousOn g (Set.Icc (thetaD c₂ a) (thetaA c₁ a)) :=
    ((((continuousOn_const.mul continuousOn_id).mul (Real.continuousOn_tan.mono fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub (uIcc_of_le hord.2.1.le ▸ hθ))).ne')).add
      continuousOn_const).mul continuousOn_const)
  have hg_pos : ∀ θ ∈ Set.Icc (thetaD c₂ a) (thetaA c₁ a), 0 < g θ := fun θ hθ ↦ by
    have hθ0 : 0 < θ := by linarith [hθ.1, hord.1]
    have htan := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 (by linarith [hθ.2, hord.2.2])
    dsimp [g]; positivity
  have hup_eq : energyFluxUpperBall k c₂ c₁ a = ∫ θ in thetaD c₂ a..thetaA c₁ a, g θ := by
    rw [energyFluxUpperBall]; exact intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [mechanicalPowerVec_dot_ballOutwardNormal k ha (hsub hθ)]
  have hpos_int := intervalIntegral.integral_pos hord.2.1 hg_cont
    (fun θ hθ ↦ (hg_pos θ ⟨hθ.1.le, hθ.2⟩).le)
    ⟨thetaD c₂ a, left_mem_Icc.mpr hord.2.1.le, hg_pos _ (left_mem_Icc.mpr hord.2.1.le)⟩
  rw [energyFluxLowerBall_eq_energyFluxUpperBall k hc ha hac₂, hup_eq]; linarith
/-- Counterexample at `c₂ = 1, c₁ = 2, a = 1`: for `k = 0` and `k = 16` (`4 c₁² \le k`),
`W_2 + W_1 > 0`, whereas the negated expression is `< 0` and hence unequal to `W_2 + W_1`. -/
theorem energyFluxBall_ne_paperBallfin :
    0 < energyFluxUpperBall 0 1 2 1 + energyFluxLowerBall 0 1 2 1 ∧
      -2 * (1 : ℝ) ^ 2 * ballLogCosIntegral 1 2 1 + 4 * (1 : ℝ) ^ 2 *
        (thetaA 2 1 * Real.log (Real.cos (thetaA 2 1)) -
          thetaD 1 1 * Real.log (Real.cos (thetaD 1 1))) +
        2 * (1 : ℝ) ^ 2 * (1 + 0 / (1 : ℝ) ^ 2) * (thetaD 1 1 - thetaA 2 1) < 0 ∧
      energyFluxUpperBall 0 1 2 1 + energyFluxLowerBall 0 1 2 1 ≠
        -2 * (1 : ℝ) ^ 2 * ballLogCosIntegral 1 2 1 + 4 * (1 : ℝ) ^ 2 *
          (thetaA 2 1 * Real.log (Real.cos (thetaA 2 1)) -
            thetaD 1 1 * Real.log (Real.cos (thetaD 1 1))) +
          2 * (1 : ℝ) ^ 2 * (1 + 0 / (1 : ℝ) ^ 2) * (thetaD 1 1 - thetaA 2 1) ∧
      energyFluxUpperBall 16 1 2 1 + energyFluxLowerBall 16 1 2 1 ≠
        -2 * (1 : ℝ) ^ 2 * ballLogCosIntegral 1 2 1 + 4 * (1 : ℝ) ^ 2 *
          (thetaA 2 1 * Real.log (Real.cos (thetaA 2 1)) -
            thetaD 1 1 * Real.log (Real.cos (thetaD 1 1))) +
          2 * (1 : ℝ) ^ 2 * (1 + 16 / (1 : ℝ) ^ 2) * (thetaD 1 1 - thetaA 2 1) := by
  have h12 : (1 : ℝ) < 2 := one_lt_two; have h10 : (0 : ℝ) < 1 := zero_lt_one
  have hp0 := energyFluxBall_pos h12 h10 (by norm_num) (le_refl 0)
  have hp16 := energyFluxBall_pos h12 h10 (by norm_num) (by norm_num : (0 : ℝ) ≤ 16)
  have heq0 := energyFluxBall_eq 0 h12 h10 (by norm_num)
  have heq16 := energyFluxBall_eq 16 h12 h10 (by norm_num)
  exact ⟨hp0, by linarith, by linarith, by linarith⟩
/-- Mean-value bound `0 \le \theta_A - \theta_D \le a / c_2` (`0 < c_2 < c_1`, `0 < a \le c_2`). -/
theorem thetaA_sub_thetaD_le {c₂ c₁ a : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a)
    (hac₂ : a ≤ c₂) : 0 ≤ thetaA c₁ a - thetaD c₂ a ∧ thetaA c₁ a - thetaD c₂ a ≤ a / c₂ := by
  have hc₁ := hc₂.trans hc; have hlt := thetaD_lt_thetaA ha (by linarith) hc
  refine ⟨by linarith, ?_⟩; let s : Set ℝ := Set.Icc 0 (1 / 2)
  have hx₁ : a / (2 * c₁) ∈ s :=
    ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  have hx₂ : a / (2 * c₂) ∈ s :=
    ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  have hder : ∀ t ∈ s, HasDerivWithinAt Real.arccos (-(1 / √(1 - t ^ 2))) s t := fun t ht ↦
    (Real.hasDerivAt_arccos (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt
  have hbound : ∀ t ∈ s, ‖-(1 / √(1 - t ^ 2))‖ ≤ (2 : ℝ) := fun t ht ↦ by
    have hsq : (1 / 2 : ℝ) ≤ √(1 - t ^ 2) := by
      simpa using Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_Icc 0 (1 / 2)) hx₂ hx₁
  rw [← thetaIntersect_def, ← thetaA_def, ← thetaIntersect_def, ← thetaD_def,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hmvt
  have hdiff : 0 < a / (2 * c₂) - a / (2 * c₁) :=
    sub_pos.mpr (div_lt_div_of_pos_left ha (by positivity) (by linarith))
  rw [abs_sub_comm, abs_of_pos hdiff] at hmvt; have hpos : 0 ≤ a / c₁ := by positivity
  linarith [show 2 * (a / (2 * c₂) - a / (2 * c₁)) = a / c₂ - a / c₁ by ring]
private theorem tendsto_id_nhdsGT_zero : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds
private theorem tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun a : ℝ ↦ a * Real.log a) (𝓝[>] 0) (𝓝 0) := by
  refine (isLittleO_log_rpow_nhdsGT_zero (by norm_num : (-1 : ℝ) < 0)).tendsto_div_nhds_zero.congr'
    ?_; filter_upwards [self_mem_nhdsWithin] with a (_ : 0 < a)
  rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
private theorem tendsto_sq_mul_log_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ ↦ a ^ 2 * Real.log (a / (2 * c))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun a ↦ a * (a * Real.log a) - a ^ 2 * Real.log (2 * c)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id_nhdsGT_zero.mul tendsto_mul_log_nhdsGT_zero).sub
      ((tendsto_id_nhdsGT_zero.pow 2).mul_const (Real.log (2 * c)))
  refine h1.congr' ?_; filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [Real.log_div ha.ne' (by positivity)]; ring
/-- Vanishing `a \to 0^+` limit of `ballLogCosIntegral c₂ c₁ a` (`0 < c_2 < c_1`). -/
theorem tendsto_ballLogCosIntegral {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Tendsto (ballLogCosIntegral c₂ c₁) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc₁ := hc₂.trans hc
  have hmaj : Tendsto (fun a ↦ (2 / c₂) * (|a * Real.log a| + a * |Real.log (2 * c₁)|))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_mul_log_nhdsGT_zero.abs).add
      (tendsto_id_nhdsGT_zero.mul_const |Real.log (2 * c₁)|)).const_mul (2 / c₂)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hmaj
      (Eventually.of_forall fun a ↦ norm_nonneg (ballLogCosIntegral c₂ c₁ a)) ?_
  filter_upwards [Ioo_mem_nhdsGT hc₂] with a ⟨ha_pos, ha_lt⟩
  have hac₂ : a < 2 * c₂ := by linarith
  have hac₁ : a < 2 * c₁ := by linarith
  have hord := thetaD_thetaA_order ha_pos hac₂ hc
  have hbound : ∀ θ ∈ Set.uIoc (thetaD c₂ a) (thetaA c₁ a),
      ‖Real.log (Real.cos θ)‖ ≤ |Real.log (a / (2 * c₁))| := fun θ hθ ↦ by
    rw [Set.uIoc_of_le hord.2.1.le] at hθ
    have hcos_ge : a / (2 * c₁) ≤ Real.cos θ := by
      rw [← (trig_thetaA_thetaB ha_pos hac₁).1]; exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hθ.1, hord.1], by linarith [hθ.2, hord.2.2, Real.pi_pos]⟩
        ⟨by linarith [hord.1, hord.2.1], by linarith [hord.2.2, Real.pi_pos]⟩ hθ.2
    have hdiv_pos : 0 < a / (2 * c₁) := by positivity
    have hlog_le := Real.log_le_log hdiv_pos hcos_ge
    have hlog_np := Real.log_nonpos (hdiv_pos.le.trans hcos_ge) (Real.cos_le_one θ)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_np, abs_of_nonpos (hlog_le.trans hlog_np)]; linarith
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_pos (sub_pos.mpr hord.2.1)] at hint_norm
  rw [ballLogCosIntegral_eq_two_mul, norm_mul, Real.norm_ofNat]
  have hlog_tri : a * |Real.log (a / (2 * c₁))| ≤ |a * Real.log a| + a * |Real.log (2 * c₁)| := by
    rw [Real.log_div ha_pos.ne' (by positivity), sub_eq_add_neg]
    have h1 := mul_le_mul_of_nonneg_left (abs_add_le (Real.log a) (-Real.log (2 * c₁))) ha_pos.le
    rw [abs_neg] at h1; rw [abs_mul, abs_of_pos ha_pos]
    linarith [show a * (|Real.log a| + |Real.log (2 * c₁)|) =
      a * |Real.log a| + a * |Real.log (2 * c₁)| by ring]
  have hstep : 2 * ‖∫ θ in thetaD c₂ a..thetaA c₁ a, Real.log (Real.cos θ)‖ ≤
      (2 / c₂) * (a * |Real.log (a / (2 * c₁))|) := by
    linarith [mul_le_mul_of_nonneg_left hint_norm zero_le_two,
      mul_le_mul_of_nonneg_left (thetaA_sub_thetaD_le hc₂ hc ha_pos ha_lt.le).2
        (abs_nonneg (Real.log (a / (2 * c₁)))),
      show 2 * (|Real.log (a / (2 * c₁))| * (a / c₂)) =
        (2 / c₂) * (a * |Real.log (a / (2 * c₁))|) by ring]
  exact hstep.trans (mul_le_mul_of_nonneg_left hlog_tri (by positivity))
/-- Vanishing `a \to 0^+` limit `W_2 + W_1 \to 0` for all `0 < c_2 < c_1` and `k : \mathbb{R}`. -/
theorem tendsto_energyFluxBall {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (k : ℝ) :
    Tendsto (fun a ↦ energyFluxUpperBall k c₂ c₁ a + energyFluxLowerBall k c₂ c₁ a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc₁ := hc₂.trans hc
  have ht1 : Tendsto (fun a ↦ 2 * a ^ 2 * ballLogCosIntegral c₂ c₁ a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id_nhdsGT_zero.pow 2).const_mul 2).mul (tendsto_ballLogCosIntegral hc₂ hc)
  have ht2 : Tendsto (fun a ↦ 4 * (thetaA c₁ a * (a ^ 2 * Real.log (a / (2 * c₁))) -
      thetaD c₂ a * (a ^ 2 * Real.log (a / (2 * c₂))))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_thetaA hc₁).mul (tendsto_sq_mul_log_div_nhdsGT_zero hc₁)).sub
      ((tendsto_thetaD hc₂).mul (tendsto_sq_mul_log_div_nhdsGT_zero hc₂))).const_mul 4
  have ht3 : Tendsto (fun a ↦ 2 * (a ^ 2 + k) * (thetaA c₁ a - thetaD c₂ a)) (𝓝[>] 0) (𝓝 0) := by
    have hθ : Tendsto (fun a ↦ thetaA c₁ a - thetaD c₂ a) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_thetaA hc₁).sub (tendsto_thetaD hc₂)
    simpa using (((tendsto_id_nhdsGT_zero.pow 2).add tendsto_const_nhds).const_mul 2).mul hθ
  have hcomb := (ht1.sub ht2).add ht3; simp only [sub_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c₂)] with a ha
  rw [energyFluxBall_eq k hc ha.1 ha.2, (trig_thetaA_thetaB ha.1 (by linarith [ha.2])).1,
    (trig_thetaD_thetaC ha.1 ha.2).1]; ring

/-! ### 5. Origin Singularity Asymptotics, Domain Additivity, and Strong-Ellipticity Dichotomy -/

/-- Signed `a \to 0^+` asymptotic `E_a(c_2, c_1) - (2 k / a)(c_1 - c_2) \to 0` (`0 < c_2 < c_1`). -/
theorem tendsto_strainEnergy_sub {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (k : ℝ) :
    Tendsto (fun a ↦ strainEnergy c₂ c₁ k a - (2 * k / a) * (c₁ - c₂))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := ((tendsto_energyFluxCircle_sub hc₂ hc k).add
    (tendsto_energyFluxBall hc₂ hc k)).const_mul (1 / 2 : ℝ)
  simp only [add_zero, mul_zero] at h; refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c₂)] with a ha
  linarith [two_mul_strainEnergy_eq_flux_sum hc₂ hc ha.1 ha.2 k,
    show (1 / 2 : ℝ) * ((4 * k / a) * (c₁ - c₂)) = (2 * k / a) * (c₁ - c₂) by ring]
/-- Absolute-value `a \to 0^+` asymptotic `|E_a(c_2, c_1) - (2 k / a)(c_1 - c_2)| \to 0`. -/
theorem tendsto_abs_strainEnergy_sub {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (k : ℝ) :
    Tendsto (fun a ↦ |strainEnergy c₂ c₁ k a - (2 * k / a) * (c₁ - c₂)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa using (tendsto_strainEnergy_sub hc₂ hc k).abs
/-- Rescaled limit `a * E_a(c_2, c_1) \to 2 k (c_1 - c_2)` as `a \to 0^+` (`0 < c_2 < c_1`). -/
theorem tendsto_mul_strainEnergy {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (k : ℝ) :
    Tendsto (fun a ↦ a * strainEnergy c₂ c₁ k a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * k * (c₁ - c₂))) := by
  have h := (tendsto_id_nhdsGT_zero.mul (tendsto_strainEnergy_sub hc₂ hc k)).add
    (tendsto_const_nhds (x := 2 * k * (c₁ - c₂)))
  simp only [mul_zero, zero_add] at h; refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a); field_simp [ha.ne']; ring
/-- Big-O bound `E_a(c_2, c_1) = O(a^{-1})` as `a \to 0^+` (`0 < c_2 < c_1`). -/
theorem isBigO_strainEnergy_inv {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (k : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (strainEnergy c₂ c₁ k) (fun a ↦ a⁻¹) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 + |2 * k * (c₁ - c₂)|, ?_⟩
  have hrem := (tendsto_abs_strainEnergy_sub hc₂ hc k).eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hrem] with a ha hle
  have hainv_pos := inv_pos.mpr ha.1; have h1_le := (one_le_inv₀ ha.1).mpr ha.2.le
  have hlead : |(2 * k / a) * (c₁ - c₂)| = |2 * k * (c₁ - c₂)| * a⁻¹ := by
    rw [show (2 * k / a) * (c₁ - c₂) = (2 * k * (c₁ - c₂)) * a⁻¹ by ring,
      abs_mul, abs_of_pos hainv_pos]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hainv_pos]
  have htri := abs_add_le (strainEnergy c₂ c₁ k a - (2 * k / a) * (c₁ - c₂))
    ((2 * k / a) * (c₁ - c₂)); rw [sub_add_cancel] at htri
  have hstep : |strainEnergy c₂ c₁ k a| ≤ 1 + |2 * k * (c₁ - c₂)| * a⁻¹ :=
    htri.trans (by linarith [hle, hlead])
  nlinarith
/-- Sharp order `E_a(c_2, c_1) = \Theta(a^{-1})` as `a \to 0^+` (`0 < c_2 < c_1`, `k \neq 0`). -/
theorem isTheta_strainEnergy_inv {c₂ c₁ k : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hk : k ≠ 0) :
    Asymptotics.IsTheta (nhdsWithin 0 (Set.Ioi 0)) (strainEnergy c₂ c₁ k) (fun a ↦ a⁻¹) := by
  refine ⟨isBigO_strainEnergy_inv hc₂ hc k, ?_⟩; let C : ℝ := |2 * k * (c₁ - c₂)|
  have hC : 0 < C := abs_pos.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hk) (sub_ne_zero.mpr hc.ne'))
  refine Asymptotics.isBigO_iff.mpr ⟨2 / C, ?_⟩
  have hlim := (tendsto_mul_strainEnergy hc₂ hc k).abs.eventually (Ici_mem_nhds (half_lt_self hC))
  filter_upwards [self_mem_nhdsWithin, hlim] with a (ha : 0 < a) (hge : C / 2 ≤ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  rw [abs_mul, abs_of_pos ha] at hge; refine (inv_le_iff_one_le_mul₀' ha).mpr ?_
  have hmul : (C / 2) * (2 / C) = 1 := by field_simp [hC.ne']
  nlinarith
/-- Divergence `E_a(c_2, c_1) \to +\infty` as `a \to 0^+` whenever `0 < c_2 < c_1` and `0 < k`. -/
theorem tendsto_strainEnergy_atTop {c₂ c₁ k : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hk : 0 < k) :
    Tendsto (strainEnergy c₂ c₁ k) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlead := Tendsto.const_mul_atTop (mul_pos (by positivity) (sub_pos.mpr hc) :
    0 < 2 * k * (c₁ - c₂)) tendsto_inv_nhdsGT_zero
  exact ((tendsto_strainEnergy_sub hc₂ hc k).add_atTop hlead).congr fun a ↦ by ring
/-- Nested-lens additivity `E_a(c_3, c_2) + E_a(c_2, c_1) = E_a(c_3, c_1)` (`0 < a < 2 c_3`). -/
theorem strainEnergy_add {c₃ c₂ c₁ a : ℝ} (hc₃ : 0 < c₃) (hc₃₂ : c₃ < c₂) (hc₂₁ : c₂ < c₁)
    (ha : 0 < a) (hac₃ : a < 2 * c₃) (k : ℝ) :
    strainEnergy c₃ c₂ k a + strainEnergy c₂ c₁ k a = strainEnergy c₃ c₁ k a := by
  have hc₂ := hc₃.trans hc₃₂; have hc₃₁ := hc₃₂.trans hc₂₁; have hac₂ : a < 2 * c₂ := by linarith
  have hA_eq_D : thetaA c₂ a = thetaD c₂ a := rfl
  have hint : ∀ b d : ℝ, b < d → a < 2 * b →
      IntervalIntegrable (fun θ ↦ Real.log (Real.cos θ)) volume (thetaD b a) (thetaA d a) :=
    fun b d hbd hab ↦ (Real.continuousOn_log.comp Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (thetaD_thetaA_uIcc_sub_Ioo hbd ha hab hθ)).ne').intervalIntegrable
  have hlog_add : ballLogCosIntegral c₃ c₂ a + ballLogCosIntegral c₂ c₁ a =
      ballLogCosIntegral c₃ c₁ a := by
    have h₁ := hint c₃ c₂ hc₃₂ hac₃; rw [hA_eq_D] at h₁
    rw [ballLogCosIntegral_eq_two_mul, ballLogCosIntegral_eq_two_mul,
      ballLogCosIntegral_eq_two_mul, hA_eq_D, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals h₁ (hint c₂ c₁ hc₂₁ hac₂)]
  have he1 := two_mul_strainEnergy_eq_flux_sum hc₃ hc₃₂ ha hac₃ k
  have he2 := two_mul_strainEnergy_eq_flux_sum hc₂ hc₂₁ ha hac₂ k
  have he3 := two_mul_strainEnergy_eq_flux_sum hc₃ hc₃₁ ha hac₃ k
  rw [add_assoc (energyFluxOuter _ _ _ + energyFluxInner _ _ _),
    energyFluxOuter_add_energyFluxInner k hc₃₂ ha hac₃, energyFluxBall_eq k hc₃₂ ha hac₃,
    hA_eq_D] at he1
  rw [add_assoc (energyFluxOuter _ _ _ + energyFluxInner _ _ _),
    energyFluxOuter_add_energyFluxInner k hc₂₁ ha hac₂, energyFluxBall_eq k hc₂₁ ha hac₂] at he2
  rw [add_assoc (energyFluxOuter _ _ _ + energyFluxInner _ _ _),
    energyFluxOuter_add_energyFluxInner k hc₃₁ ha hac₃, energyFluxBall_eq k hc₃₁ ha hac₃] at he3
  linear_combination (he1 + he2 - he3) / 2 + a ^ 2 * hlog_add
/-- Total strain-energy origin asymptotic `|E_a(1, R) - (2 k / a)(R - 1)| \to 0` (`1 < R`). -/
theorem tendsto_abs_strainEnergy_one {R : ℝ} (hR : 1 < R) (k : ℝ) :
    Tendsto (fun a ↦ |strainEnergy 1 R k a - (2 * k / a) * (R - 1)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_abs_strainEnergy_sub zero_lt_one hR k
/-- Non-strongly-elliptic `k = 0` branch on `\Omega(1, R)` (`1 < R`): strong ellipticity fails on
`omegaDomain R` and `E_a(1, R) \to 0` as `a \to 0^+`. -/
theorem strainEnergy_zero_dichotomy {R : ℝ} (hR : 1 < R) :
    ¬ IsStronglyEllipticOn (semiInverseLambda 0) (semiInverseMu 0) (omegaDomain R) ∧
      Tendsto (strainEnergy 1 R 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  ⟨not_isStronglyEllipticOn_semiInverse_zero_omegaDomain hR, by
    simpa using tendsto_strainEnergy_sub zero_lt_one hR 0⟩
/-- Strongly elliptic `4 R² \le k` branch on `\Omega(1, R)` (`1 < R`): strong ellipticity holds on
`omegaDomain R`, `0 < E_a(1, R)` for `a \in (0, 2)`, `|E_a(1, R) - (2 k / a)(R - 1)| \to 0`,
`E_a(1, R) = \Theta(a^{-1})`, and `E_a(1, R) \to +\infty` as `a \to 0^+`. -/
theorem strainEnergy_stronglyElliptic_dichotomy {R k : ℝ} (hR : 1 < R) (hk : 4 * R ^ 2 ≤ k) :
    IsStronglyEllipticOn (semiInverseLambda k) (semiInverseMu k) (omegaDomain R) ∧
      (∀ a ∈ Set.Ioo 0 2, 0 < strainEnergy 1 R k a) ∧
      Tendsto (fun a ↦ |strainEnergy 1 R k a - (2 * k / a) * (R - 1)|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Asymptotics.IsTheta (nhdsWithin 0 (Set.Ioi 0)) (strainEnergy 1 R k) (fun a ↦ a⁻¹) ∧
      Tendsto (strainEnergy 1 R k) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hk_pos : 0 < k := by nlinarith
  exact ⟨isStronglyEllipticOn_semiInverse_omegaDomain hR hk,
    fun a ha ↦ strainEnergy_pos zero_lt_one hR ha.1 (by linarith [ha.2]) hk,
    tendsto_abs_strainEnergy_one hR k, isTheta_strainEnergy_inv zero_lt_one hR hk_pos.ne',
    tendsto_strainEnergy_atTop zero_lt_one hR hk_pos⟩

end Papers.arxiv_2409_07954

end
