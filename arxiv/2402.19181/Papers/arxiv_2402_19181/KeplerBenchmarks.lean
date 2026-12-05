module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.PeriodicOrbitSymmetry

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Circular and Eccentric Rotating-Frame Keplerian CR3BP Benchmarks

This module constructs genuine non-constant periodic CR3BP solutions at `μ = 0` in the rotating
frame—both a circular orbit of radius `1 / 4` and an eccentric Keplerian orbit (`e = 1 / 4`) via
inversion of Kepler's equation—and proves half-period symmetry and strict positivity of the
inertial quadrupole integral (`arXiv:2402.19181`, Sections 3.2 and 4).

## Main declarations

- **Circular Keplerian CR3BP benchmark**: `keplerCircPos`, `keplerCircVel`,
  `isCr3bpSolution_keplerCirc`, `periodic_keplerCircPos`, `keplerCircPos_nonconstant`,
  `isHalfPeriodSymmetric_keplerCirc`.
- **Eccentric Keplerian CR3BP benchmark and quadrupole positivity**: `keplerSemiMajor`,
  `keplerTimeMap`, `keplerAnomalyEquiv`, `keplerEccAnomaly`, `hasDerivAt_keplerEccAnomaly`,
  `keplerInertialX`, `keplerInertialY`, `keplerInertialVelX`, `keplerInertialVelY`,
  `keplerEccPos`, `keplerEccVel`, `isCr3bpSolution_keplerEcc`, `periodic_keplerEccPos`,
  `isHalfPeriodSymmetric_keplerEcc`, `keplerEccPos_nonconstant`, `keplerEccPos_zero_ne_pi`,
  `integral_keplerEcc_quadrupole_eq`, `integral_keplerEcc_quadrupole_pos`.

## Source correspondence

- `3_2_PHMF.tex`: non-constant resonant half-period symmetric
  periodic CR3BP orbits.
- `4_POMR.tex`: 1:1 and resonant periodic-orbit families from the
  CR3BP limit.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### 4. Circular Rotating-Frame Kepler Periodic CR3BP Benchmark at `μ = 0` -/

/-- Position trajectory `τ ↦ (1 / 4) • (cos (7 τ), sin (7 τ), 0)` of a circular Keplerian orbit of
radius `1 / 4` (inertial mean motion `8`, synodic frequency `7`) in the rotating CR3BP frame at
`μ = 0`. -/
def keplerCircPos (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 4 : ℝ) • !₂[Real.cos (7 * τ), Real.sin (7 * τ), 0]

lemma keplerCircPos_def (τ : ℝ) :
    keplerCircPos τ = (1 / 4 : ℝ) • !₂[Real.cos (7 * τ), Real.sin (7 * τ), 0] := by rfl
@[simp] lemma keplerCircPos_apply_zero (τ : ℝ) :
    keplerCircPos τ 0 = (1 / 4 : ℝ) * Real.cos (7 * τ) := by simp [keplerCircPos_def]
@[simp] lemma keplerCircPos_apply_one (τ : ℝ) :
    keplerCircPos τ 1 = (1 / 4 : ℝ) * Real.sin (7 * τ) := by simp [keplerCircPos_def]
@[simp] lemma keplerCircPos_apply_two (τ : ℝ) : keplerCircPos τ 2 = 0 := by simp [keplerCircPos_def]

/-- Velocity trajectory `τ ↦ (7 / 4) • (-sin (7 τ), cos (7 τ), 0)` of `keplerCircPos`. -/
def keplerCircVel (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (7 / 4 : ℝ) • !₂[-Real.sin (7 * τ), Real.cos (7 * τ), 0]

lemma keplerCircVel_def (τ : ℝ) :
    keplerCircVel τ = (7 / 4 : ℝ) • !₂[-Real.sin (7 * τ), Real.cos (7 * τ), 0] := by rfl
@[simp] lemma keplerCircVel_apply_zero (τ : ℝ) :
    keplerCircVel τ 0 = -(7 / 4 : ℝ) * Real.sin (7 * τ) := by
  simp only [keplerCircVel_def, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
@[simp] lemma keplerCircVel_apply_one (τ : ℝ) :
    keplerCircVel τ 1 = (7 / 4 : ℝ) * Real.cos (7 * τ) := by simp [keplerCircVel_def]
@[simp] lemma keplerCircVel_apply_two (τ : ℝ) : keplerCircVel τ 2 = 0 := by simp [keplerCircVel_def]

@[simp] lemma norm_keplerCircPos (τ : ℝ) : ‖keplerCircPos τ‖ = 1 / 4 := by
  have hsq : ‖keplerCircPos τ‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [keplerCircPos_apply_zero, keplerCircPos_apply_one, keplerCircPos_apply_two]
    linear_combination (1 / 16 : ℝ) * Real.cos_sq_add_sin_sq (7 * τ)
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma hasDerivAt_planar_vec3 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ τ : ℝ}
    (h₀ : HasDerivAt f₀ d₀ τ) (h₁ : HasDerivAt f₁ d₁ τ) :
    HasDerivAt (fun t ↦ (!₂[f₀ t, f₁ t, 0] : EuclideanSpace ℝ (Fin 3))) !₂[d₀, d₁, 0] τ := by
  have hlin : (fun t ↦ (!₂[f₀ t, f₁ t, 0] : EuclideanSpace ℝ (Fin 3))) =
      fun t ↦ f₀ t • iHat + f₁ t • jHat := by ext t i; fin_cases i <;> simp
  rw [hlin]
  refine ((h₀.smul_const iHat).add (h₁.smul_const jHat)).congr_deriv ?_
  ext i; fin_cases i <;> simp

/-- The rational-radius circular Keplerian orbit `(keplerCircPos, keplerCircVel)` is an exact
collision-free global CR3BP solution at `μ = 0`. -/
theorem isCr3bpSolution_keplerCirc : IsCr3bpSolution 0 keplerCircPos keplerCircVel := by
  rw [isCr3bpSolution_def]; intro τ
  have hv1 : cr3bpPrimaryVec1 0 (keplerCircPos τ) = keplerCircPos τ := by
    ext i; fin_cases i <;> simp
  have h1 : cr3bpPrimaryVec1 0 (keplerCircPos τ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hv1, norm_keplerCircPos]; norm_num
  have h2 : cr3bpPrimaryVec2 0 (keplerCircPos τ) ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0
    simp only [cr3bpPrimaryVec2_apply_zero, keplerCircPos_apply_zero, PiLp.zero_apply] at hc
    linarith [Real.cos_le_one (7 * τ)]
  have h7 : HasDerivAt (fun t : ℝ ↦ 7 * t) 7 τ :=
    ((hasDerivAt_id' τ).const_mul (7 : ℝ)).congr_deriv (by ring)
  have hcos := ((Real.hasDerivAt_cos (7 * τ)).comp τ h7).congr_deriv (show _ = -7 * _ by ring)
  have hsin := ((Real.hasDerivAt_sin (7 * τ)).comp τ h7).congr_deriv (show _ = 7 * _ by ring)
  have hr : HasDerivAt keplerCircPos (keplerCircVel τ) τ := by
    refine ((hasDerivAt_planar_vec3 (hcos.const_mul (1 / 4 : ℝ))
      (hsin.const_mul (1 / 4 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp <;> ring
  have hv : HasDerivAt keplerCircVel (cr3bpAccel 0 (keplerCircPos τ, keplerCircVel τ)) τ := by
    refine ((hasDerivAt_planar_vec3 (hsin.const_mul (-(7 / 4 : ℝ)))
      (hcos.const_mul (7 / 4 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, cr3bpAccel_apply_zero,
          cr3bpGradPotential_apply_zero, hv1, norm_keplerCircPos, keplerCircPos_apply_zero,
          keplerCircVel_apply_one]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, cr3bpAccel_apply_one,
          cr3bpGradPotential_apply_one, hv1, norm_keplerCircPos, keplerCircPos_apply_one,
          keplerCircVel_apply_zero]; ring
      · simp
  exact ⟨h1, h2, hr, hv⟩

/-- `keplerCircPos` is periodic with minimal synodic period `2 * π / 7`. -/
theorem periodic_keplerCircPos : Function.Periodic keplerCircPos (2 * Real.pi / 7) := fun τ ↦ by
  have harg : 7 * (τ + 2 * Real.pi / 7) = 7 * τ + 2 * Real.pi := by ring
  ext i; fin_cases i <;> simp [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `keplerCircPos` is non-constant (`keplerCircPos 0 ≠ keplerCircPos (π / 7)`). -/
theorem keplerCircPos_nonconstant : keplerCircPos 0 ≠ keplerCircPos (Real.pi / 7) := fun heq ↦ by
  have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) heq
  have harg : 7 * (Real.pi / 7) = Real.pi := by ring
  simp only [keplerCircPos_apply_zero, mul_zero, Real.cos_zero, harg, Real.cos_pi] at hc
  norm_num at hc

/-- `keplerCircPos` and `keplerCircVel` satisfy `IsHalfPeriodSymmetric` on `[0, π / 7]` at `s = 0`.
-/
theorem isHalfPeriodSymmetric_keplerCirc :
    IsHalfPeriodSymmetric keplerCircPos keplerCircVel (2 * Real.pi / 7) 0 := by
  refine (isHalfPeriodSymmetric_planarReflect_pos
    isCr3bpSolution_keplerCirc.hasDerivAt_pos periodic_keplerCircPos fun t ↦ ?_).1
  ext i; fin_cases i <;> simp

/-! ### 5. Eccentric Rotating-Frame Kepler Periodic CR3BP Benchmark and Quadrupole Positivity -/

/-- Semi-major axis `A_K = 4 ^ (-1 / 3)` of the `2 : 1` resonant Keplerian ellipse (`n_K = 2`,
`A_K ^ 3 = 1 / 4`). -/
def keplerSemiMajor : ℝ := (4 : ℝ) ^ (-(1 : ℝ) / 3)

lemma keplerSemiMajor_def : keplerSemiMajor = (4 : ℝ) ^ (-(1 : ℝ) / 3) := by rfl

/-- Positivity of the resonant semi-major axis `keplerSemiMajor`. -/
theorem keplerSemiMajor_pos : 0 < keplerSemiMajor := Real.rpow_pos_of_pos (by norm_num) _

/-- Kepler's third law `keplerSemiMajor ^ 3 = 1 / 4` for mean motion `n_K = 2`. -/
theorem keplerSemiMajor_cube : keplerSemiMajor ^ 3 = 1 / 4 := by
  rw [keplerSemiMajor_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private lemma keplerSemiMajor_lt_four_fifths : keplerSemiMajor < 4 / 5 := by
  by_contra! hle
  have hpow : (4 / 5 : ℝ) ^ 3 ≤ keplerSemiMajor ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
  rw [keplerSemiMajor_cube] at hpow; norm_num at hpow

/-- Kepler time map `E ↦ (E - (1 / 4) sin E) / 2` for eccentricity `e = 1 / 4` and mean motion
`n_K = 2`. -/
def keplerTimeMap (E : ℝ) : ℝ := (E - (1 / 4 : ℝ) * Real.sin E) / 2

lemma keplerTimeMap_def (E : ℝ) : keplerTimeMap E = (E - (1 / 4 : ℝ) * Real.sin E) / 2 := by rfl

/-- Exact derivative `(1 - (1 / 4) cos E) / 2` of `keplerTimeMap` at `E`. -/
theorem hasDerivAt_keplerTimeMap (E : ℝ) :
    HasDerivAt keplerTimeMap ((1 - (1 / 4 : ℝ) * Real.cos E) / 2) E :=
  (((hasDerivAt_id' E).fun_sub
    ((Real.hasDerivAt_sin E).const_mul (1 / 4 : ℝ))).div_const 2).congr_deriv (by ring)

private lemma keplerDenom_pos (E : ℝ) : 0 < 1 - (1 / 4 : ℝ) * Real.cos E := by
  linarith [Real.cos_le_one E]

private lemma keplerDenom_ne_zero (E : ℝ) : 1 - (1 / 4 : ℝ) * Real.cos E ≠ 0 :=
  ne_of_gt (keplerDenom_pos E)

/-- `keplerTimeMap` is strictly increasing on `ℝ`. -/
theorem strictMono_keplerTimeMap : StrictMono keplerTimeMap :=
  strictMono_of_deriv_pos fun E ↦ by
    rw [(hasDerivAt_keplerTimeMap E).deriv]; linarith [keplerDenom_pos E]

/-- `keplerTimeMap` is surjective onto `ℝ`. -/
theorem surjective_keplerTimeMap : Function.Surjective keplerTimeMap := fun y ↦ by
  have hcont : Continuous keplerTimeMap :=
    Differentiable.continuous fun E ↦ (hasDerivAt_keplerTimeMap E).differentiableAt
  have hlo : keplerTimeMap (2 * y - 1) ≤ y := by
    rw [keplerTimeMap_def]; linarith [Real.neg_one_le_sin (2 * y - 1)]
  have hhi : y ≤ keplerTimeMap (2 * y + 1) := by
    rw [keplerTimeMap_def]; linarith [Real.sin_le_one (2 * y + 1)]
  obtain ⟨E, _, hE⟩ := intermediate_value_Icc (by linarith : 2 * y - 1 ≤ 2 * y + 1)
    hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨E, hE⟩

/-- Order isomorphism `ℝ ≃o ℝ` induced by the strictly monotone bijection `keplerTimeMap`. -/
def keplerAnomalyEquiv : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective keplerTimeMap strictMono_keplerTimeMap surjective_keplerTimeMap

@[simp] lemma keplerAnomalyEquiv_apply (E : ℝ) : keplerAnomalyEquiv E = keplerTimeMap E := by rfl

/-- Eccentric anomaly `τ ↦ keplerAnomalyEquiv.symm τ` solving `(E - (1 / 4) sin E) / 2 = τ`. -/
def keplerEccAnomaly (τ : ℝ) : ℝ := keplerAnomalyEquiv.symm τ

lemma keplerEccAnomaly_def (τ : ℝ) : keplerEccAnomaly τ = keplerAnomalyEquiv.symm τ := by rfl
@[simp] lemma keplerTimeMap_keplerEccAnomaly (τ : ℝ) : keplerTimeMap (keplerEccAnomaly τ) = τ :=
  keplerAnomalyEquiv.apply_symm_apply τ
@[simp] lemma keplerEccAnomaly_keplerTimeMap (E : ℝ) : keplerEccAnomaly (keplerTimeMap E) = E :=
  keplerAnomalyEquiv.symm_apply_apply E

@[simp] lemma keplerEccAnomaly_zero : keplerEccAnomaly 0 = 0 := keplerAnomalyEquiv.injective (by
  rw [keplerAnomalyEquiv_apply, keplerAnomalyEquiv_apply, keplerTimeMap_keplerEccAnomaly]
  simp [keplerTimeMap_def])

private lemma keplerEccAnomaly_pi_div_two : keplerEccAnomaly (Real.pi / 2) = Real.pi :=
  keplerAnomalyEquiv.injective (by
    rw [keplerAnomalyEquiv_apply, keplerAnomalyEquiv_apply, keplerTimeMap_keplerEccAnomaly]
    simp [keplerTimeMap_def])

/-- `keplerEccAnomaly` is continuous on `ℝ`. -/
theorem continuous_keplerEccAnomaly : Continuous keplerEccAnomaly :=
  keplerAnomalyEquiv.symm.toHomeomorph.continuous

/-- Exact derivative `2 / (1 - (1 / 4) cos (keplerEccAnomaly τ))` of `keplerEccAnomaly`. -/
theorem hasDerivAt_keplerEccAnomaly (τ : ℝ) :
    HasDerivAt keplerEccAnomaly (2 / (1 - (1 / 4 : ℝ) * Real.cos (keplerEccAnomaly τ))) τ := by
  have hd_pos : 0 < (1 - (1 / 4 : ℝ) * Real.cos (keplerEccAnomaly τ)) / 2 :=
    half_pos (keplerDenom_pos _)
  exact (HasDerivAt.of_local_left_inverse continuous_keplerEccAnomaly.continuousAt
    (hasDerivAt_keplerTimeMap (keplerEccAnomaly τ)) (ne_of_gt hd_pos)
    (Filter.Eventually.of_forall keplerTimeMap_keplerEccAnomaly)).congr_deriv (inv_div _ 2)

/-- Advancing time by `π` advances `keplerEccAnomaly` by `2 * π` (one full Keplerian revolution). -/
theorem keplerEccAnomaly_add_pi (τ : ℝ) :
    keplerEccAnomaly (τ + Real.pi) = keplerEccAnomaly τ + 2 * Real.pi :=
  keplerAnomalyEquiv.injective (by
    rw [keplerAnomalyEquiv_apply, keplerAnomalyEquiv_apply, keplerTimeMap_keplerEccAnomaly]
    conv_lhs => rw [← keplerTimeMap_keplerEccAnomaly τ]
    simp only [keplerTimeMap_def, Real.sin_add_two_pi]; ring)

/-- Advancing time by `2 * π` advances `keplerEccAnomaly` by `4 * π` (two Keplerian revolutions). -/
theorem keplerEccAnomaly_add_two_pi (τ : ℝ) :
    keplerEccAnomaly (τ + 2 * Real.pi) = keplerEccAnomaly τ + 4 * Real.pi := by
  rw [show τ + 2 * Real.pi = (τ + Real.pi) + Real.pi by ring,
    keplerEccAnomaly_add_pi, keplerEccAnomaly_add_pi]; ring

/-- Odd symmetry `keplerEccAnomaly (-τ) = -keplerEccAnomaly τ` of the eccentric anomaly. -/
@[simp] theorem keplerEccAnomaly_neg (τ : ℝ) : keplerEccAnomaly (-τ) = -keplerEccAnomaly τ :=
  keplerAnomalyEquiv.injective (by
    rw [keplerAnomalyEquiv_apply, keplerAnomalyEquiv_apply, keplerTimeMap_keplerEccAnomaly]
    conv_lhs => rw [← keplerTimeMap_keplerEccAnomaly τ]
    simp only [keplerTimeMap_def, Real.sin_neg]; ring)

/-- Inertial `X`-coordinate `A_K (cos E(τ) - 1 / 4)` of the eccentric Keplerian benchmark. -/
def keplerInertialX (τ : ℝ) : ℝ := keplerSemiMajor * (Real.cos (keplerEccAnomaly τ) - 1 / 4)
lemma keplerInertialX_def (τ : ℝ) :
    keplerInertialX τ = keplerSemiMajor * (Real.cos (keplerEccAnomaly τ) - 1 / 4) := by rfl

/-- Inertial `Y`-coordinate `A_K √(15 / 16) sin E(τ)` of the eccentric Keplerian benchmark. -/
def keplerInertialY (τ : ℝ) : ℝ :=
  keplerSemiMajor * Real.sqrt (15 / 16) * Real.sin (keplerEccAnomaly τ)
lemma keplerInertialY_def (τ : ℝ) :
    keplerInertialY τ =
      keplerSemiMajor * Real.sqrt (15 / 16) * Real.sin (keplerEccAnomaly τ) := by rfl

/-- Inertial `X`-velocity `-2 A_K sin E(τ) / (1 - (1 / 4) cos E(τ))` of the eccentric benchmark. -/
def keplerInertialVelX (τ : ℝ) : ℝ :=
  -2 * keplerSemiMajor * Real.sin (keplerEccAnomaly τ) /
    (1 - (1 / 4 : ℝ) * Real.cos (keplerEccAnomaly τ))
lemma keplerInertialVelX_def (τ : ℝ) :
    keplerInertialVelX τ = -2 * keplerSemiMajor * Real.sin (keplerEccAnomaly τ) /
      (1 - (1 / 4 : ℝ) * Real.cos (keplerEccAnomaly τ)) := by rfl

/-- Inertial `Y`-velocity `2 A_K √(15 / 16) cos E(τ) / (1 - (1 / 4) cos E(τ))` of the eccentric
benchmark. -/
def keplerInertialVelY (τ : ℝ) : ℝ :=
  2 * keplerSemiMajor * Real.sqrt (15 / 16) * Real.cos (keplerEccAnomaly τ) /
    (1 - (1 / 4 : ℝ) * Real.cos (keplerEccAnomaly τ))
lemma keplerInertialVelY_def (τ : ℝ) :
    keplerInertialVelY τ = 2 * keplerSemiMajor * Real.sqrt (15 / 16) *
      Real.cos (keplerEccAnomaly τ) / (1 - (1 / 4 : ℝ) * Real.cos (keplerEccAnomaly τ)) := by rfl

/-- Rotating-frame position trajectory of the `e = 1 / 4`, `2 : 1` resonant Keplerian ellipse in the
autonomous CR3BP at `μ = 0`. -/
def keplerEccPos (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[keplerInertialX τ * Real.cos τ + keplerInertialY τ * Real.sin τ,
    -keplerInertialX τ * Real.sin τ + keplerInertialY τ * Real.cos τ, 0]

lemma keplerEccPos_def (τ : ℝ) :
    keplerEccPos τ = !₂[keplerInertialX τ * Real.cos τ + keplerInertialY τ * Real.sin τ,
      -keplerInertialX τ * Real.sin τ + keplerInertialY τ * Real.cos τ, 0] := by rfl
@[simp] lemma keplerEccPos_apply_zero (τ : ℝ) :
    keplerEccPos τ 0 = keplerInertialX τ * Real.cos τ + keplerInertialY τ * Real.sin τ := by rfl
@[simp] lemma keplerEccPos_apply_one (τ : ℝ) :
    keplerEccPos τ 1 = -keplerInertialX τ * Real.sin τ + keplerInertialY τ * Real.cos τ := by rfl
@[simp] lemma keplerEccPos_apply_two (τ : ℝ) : keplerEccPos τ 2 = 0 := by rfl

/-- Rotating-frame velocity trajectory of `keplerEccPos`. -/
def keplerEccVel (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(keplerInertialVelX τ * Real.cos τ + keplerInertialVelY τ * Real.sin τ) + keplerEccPos τ 1,
    (-keplerInertialVelX τ * Real.sin τ + keplerInertialVelY τ * Real.cos τ) - keplerEccPos τ 0, 0]

lemma keplerEccVel_def (τ : ℝ) :
    keplerEccVel τ =
      !₂[(keplerInertialVelX τ * Real.cos τ + keplerInertialVelY τ * Real.sin τ) + keplerEccPos τ 1,
        (-keplerInertialVelX τ * Real.sin τ + keplerInertialVelY τ * Real.cos τ) -
          keplerEccPos τ 0, 0] := by rfl
@[simp] lemma keplerEccVel_apply_zero (τ : ℝ) :
    keplerEccVel τ 0 = (keplerInertialVelX τ * Real.cos τ + keplerInertialVelY τ * Real.sin τ) +
      keplerEccPos τ 1 := by rfl
@[simp] lemma keplerEccVel_apply_one (τ : ℝ) :
    keplerEccVel τ 1 = (-keplerInertialVelX τ * Real.sin τ + keplerInertialVelY τ * Real.cos τ) -
      keplerEccPos τ 0 := by rfl
@[simp] lemma keplerEccVel_apply_two (τ : ℝ) : keplerEccVel τ 2 = 0 := by rfl

private lemma norm_keplerEccPos_eq (τ : ℝ) :
    ‖keplerEccPos τ‖ = keplerSemiMajor * (1 - (1 / 4 : ℝ) * Real.cos (keplerEccAnomaly τ)) := by
  let E := keplerEccAnomaly τ
  have hpos : 0 ≤ keplerSemiMajor * (1 - (1 / 4 : ℝ) * Real.cos E) :=
    mul_nonneg keplerSemiMajor_pos.le (keplerDenom_pos E).le
  have hsq_in : keplerInertialX τ ^ 2 + keplerInertialY τ ^ 2 =
      (keplerSemiMajor * (1 - (1 / 4 : ℝ) * Real.cos E)) ^ 2 := by
    rw [keplerInertialX_def, keplerInertialY_def, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 16)]
    linear_combination (15 / 16 : ℝ) * keplerSemiMajor ^ 2 * Real.sin_sq_add_cos_sq E
  have hsq : ‖keplerEccPos τ‖ ^ 2 = (keplerSemiMajor * (1 - (1 / 4 : ℝ) * Real.cos E)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, keplerEccPos_apply_zero,
      keplerEccPos_apply_one, keplerEccPos_apply_two, ← hsq_in]
    linear_combination (keplerInertialX τ ^ 2 + keplerInertialY τ ^ 2) * Real.cos_sq_add_sin_sq τ
  exact (sq_eq_sq₀ (norm_nonneg _) hpos).mp hsq

private lemma norm_keplerEccPos_pos (τ : ℝ) : 0 < ‖keplerEccPos τ‖ := by
  rw [norm_keplerEccPos_eq]; exact mul_pos keplerSemiMajor_pos (keplerDenom_pos _)

private lemma norm_keplerEccPos_lt_one (τ : ℝ) : ‖keplerEccPos τ‖ < 1 := by
  rw [norm_keplerEccPos_eq]
  have hd : 1 - (1 / 4 : ℝ) * Real.cos (keplerEccAnomaly τ) ≤ 5 / 4 := by
    linarith [Real.neg_one_le_cos (keplerEccAnomaly τ)]
  exact (mul_le_mul_of_nonneg_left hd keplerSemiMajor_pos.le).trans_lt
    ((mul_lt_mul_of_pos_right keplerSemiMajor_lt_four_fifths (by norm_num)).trans_eq (by norm_num))

private lemma hasDerivAt_keplerInertialX (τ : ℝ) :
    HasDerivAt keplerInertialX (keplerInertialVelX τ) τ :=
  ((((Real.hasDerivAt_cos (keplerEccAnomaly τ)).comp τ (hasDerivAt_keplerEccAnomaly τ)).sub_const
    (1 / 4 : ℝ)).const_mul keplerSemiMajor).congr_deriv (by rw [keplerInertialVelX_def]; ring)

private lemma hasDerivAt_keplerInertialY (τ : ℝ) :
    HasDerivAt keplerInertialY (keplerInertialVelY τ) τ :=
  (((Real.hasDerivAt_sin (keplerEccAnomaly τ)).comp τ (hasDerivAt_keplerEccAnomaly τ)).const_mul
    (keplerSemiMajor * Real.sqrt (15 / 16))).congr_deriv (by rw [keplerInertialVelY_def]; ring)

private lemma hasDerivAt_keplerDenom (E : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - (1 / 4 : ℝ) * Real.cos u) ((1 / 4 : ℝ) * Real.sin E) E :=
  ((hasDerivAt_const E (1 : ℝ)).fun_sub
    ((Real.hasDerivAt_cos E).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_keplerInertialVelX (τ : ℝ) :
    HasDerivAt keplerInertialVelX (-keplerInertialX τ / ‖keplerEccPos τ‖ ^ 3) τ := by
  let E := keplerEccAnomaly τ
  have hd_ne : 1 - (1 / 4 : ℝ) * Real.cos E ≠ 0 := keplerDenom_ne_zero E
  have hA_ne : keplerSemiMajor ≠ 0 := ne_of_gt keplerSemiMajor_pos
  have hquotE : HasDerivAt (fun u : ℝ ↦ Real.sin u / (1 - (1 / 4 : ℝ) * Real.cos u))
      ((Real.cos E - 1 / 4) / (1 - (1 / 4 : ℝ) * Real.cos E) ^ 2) E := by
    refine ((Real.hasDerivAt_sin E).div (hasDerivAt_keplerDenom E) hd_ne).congr_deriv ?_
    congr 1; linear_combination -(1 / 4 : ℝ) * Real.cos_sq_add_sin_sq E
  have hcomp := (hquotE.const_mul (-2 * keplerSemiMajor)).comp τ (hasDerivAt_keplerEccAnomaly τ)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp; rw [keplerInertialVelX_def]; ring
  · rw [norm_keplerEccPos_eq, keplerInertialX_def]; dsimp only [E]
    rw [mul_pow, keplerSemiMajor_cube]; field_simp [hd_ne, hA_ne]; ring

private lemma hasDerivAt_keplerInertialVelY (τ : ℝ) :
    HasDerivAt keplerInertialVelY (-keplerInertialY τ / ‖keplerEccPos τ‖ ^ 3) τ := by
  let E := keplerEccAnomaly τ
  have hd_ne : 1 - (1 / 4 : ℝ) * Real.cos E ≠ 0 := keplerDenom_ne_zero E
  have hA_ne : keplerSemiMajor ≠ 0 := ne_of_gt keplerSemiMajor_pos
  have hquotE : HasDerivAt (fun u : ℝ ↦ Real.cos u / (1 - (1 / 4 : ℝ) * Real.cos u))
      (-Real.sin E / (1 - (1 / 4 : ℝ) * Real.cos E) ^ 2) E := by
    refine ((Real.hasDerivAt_cos E).div (hasDerivAt_keplerDenom E) hd_ne).congr_deriv ?_
    congr 1; ring
  have hcomp := (hquotE.const_mul (2 * keplerSemiMajor * Real.sqrt (15 / 16))).comp τ
    (hasDerivAt_keplerEccAnomaly τ)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp; rw [keplerInertialVelY_def]; ring
  · rw [norm_keplerEccPos_eq, keplerInertialY_def]; dsimp only [E]
    rw [mul_pow, keplerSemiMajor_cube]; field_simp [hd_ne, hA_ne]; ring

private lemma hasDerivAt_rot_combo {f g : ℝ → ℝ} {df dg τ : ℝ}
    (hf : HasDerivAt f df τ) (hg : HasDerivAt g dg τ) :
    HasDerivAt (fun t ↦ f t * Real.cos t + g t * Real.sin t)
      ((df * Real.cos τ + dg * Real.sin τ) + (-f τ * Real.sin τ + g τ * Real.cos τ)) τ ∧
    HasDerivAt (fun t ↦ -f t * Real.sin t + g t * Real.cos t)
      ((-df * Real.sin τ + dg * Real.cos τ) - (f τ * Real.cos τ + g τ * Real.sin τ)) τ :=
  ⟨((hf.mul (Real.hasDerivAt_cos τ)).fun_add (hg.mul (Real.hasDerivAt_sin τ))).congr_deriv
      (by ring),
    ((hf.fun_neg.mul (Real.hasDerivAt_sin τ)).fun_add (hg.mul (Real.hasDerivAt_cos τ))).congr_deriv
      (by ring)⟩

/-- The eccentric `2 : 1` resonant Keplerian trajectory `(keplerEccPos, keplerEccVel)` is an exact
collision-free global CR3BP solution at `μ = 0`. -/
theorem isCr3bpSolution_keplerEcc : IsCr3bpSolution 0 keplerEccPos keplerEccVel := by
  rw [isCr3bpSolution_def]
  intro τ
  have hv1_eq : cr3bpPrimaryVec1 0 (keplerEccPos τ) = keplerEccPos τ := by
    ext i; fin_cases i <;> simp
  have h1 : cr3bpPrimaryVec1 0 (keplerEccPos τ) ≠ 0 := by
    rw [hv1_eq, ← norm_ne_zero_iff]; exact ne_of_gt (norm_keplerEccPos_pos τ)
  have h2 : cr3bpPrimaryVec2 0 (keplerEccPos τ) ≠ 0 := by
    intro h0
    have heq : keplerEccPos τ = iHat := by
      ext i; have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) h0
      fin_cases i <;> simp at hc ⊢ <;> linarith
    have hnorm := norm_keplerEccPos_lt_one τ
    rw [heq, norm_iHat] at hnorm; exact lt_irrefl 1 hnorm
  obtain ⟨hr0, hr1⟩ := hasDerivAt_rot_combo (hasDerivAt_keplerInertialX τ)
    (hasDerivAt_keplerInertialY τ)
  have hr : HasDerivAt keplerEccPos (keplerEccVel τ) τ := hasDerivAt_planar_vec3 hr0 hr1
  obtain ⟨hu0, hu1⟩ := hasDerivAt_rot_combo (hasDerivAt_keplerInertialVelX τ)
    (hasDerivAt_keplerInertialVelY τ)
  have hv0 : HasDerivAt (fun t ↦ keplerEccVel t 0)
      (cr3bpAccel 0 (keplerEccPos τ, keplerEccVel τ) 0) τ := by
    refine (hu0.fun_add hr1).congr_deriv ?_
    simp only [cr3bpAccel_apply_zero, cr3bpGradPotential_apply_zero, hv1_eq,
      keplerEccPos_apply_zero, keplerEccVel_apply_one]; ring
  have hv1 : HasDerivAt (fun t ↦ keplerEccVel t 1)
      (cr3bpAccel 0 (keplerEccPos τ, keplerEccVel τ) 1) τ := by
    refine (hu1.fun_sub hr0).congr_deriv ?_
    simp only [cr3bpAccel_apply_one, cr3bpGradPotential_apply_one, hv1_eq,
      keplerEccPos_apply_one, keplerEccVel_apply_zero]; ring
  have hv : HasDerivAt keplerEccVel (cr3bpAccel 0 (keplerEccPos τ, keplerEccVel τ)) τ := by
    refine (hasDerivAt_planar_vec3 hv0 hv1).congr_deriv ?_; ext i; fin_cases i <;> simp
  exact ⟨h1, h2, hr, hv⟩

/-- `keplerEccPos` is `2 * π`-periodic in the rotating frame. -/
theorem periodic_keplerEccPos : Function.Periodic keplerEccPos (2 * Real.pi) := fun τ ↦ by
  have hper : keplerEccAnomaly (τ + 2 * Real.pi) =
      keplerEccAnomaly τ + (2 : ℤ) * (2 * Real.pi) := by
    rw [keplerEccAnomaly_add_two_pi]; push_cast; ring
  have hX : keplerInertialX (τ + 2 * Real.pi) = keplerInertialX τ := by
    rw [keplerInertialX_def, keplerInertialX_def, hper, Real.cos_add_int_mul_two_pi]
  have hY : keplerInertialY (τ + 2 * Real.pi) = keplerInertialY τ := by
    rw [keplerInertialY_def, keplerInertialY_def, hper, Real.sin_add_int_mul_two_pi]
  ext i; fin_cases i <;> simp [hX, hY, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `keplerEccPos` and `keplerEccVel` satisfy `IsHalfPeriodSymmetric` with period `2 * π` at
`s = 0`. -/
theorem isHalfPeriodSymmetric_keplerEcc :
    IsHalfPeriodSymmetric keplerEccPos keplerEccVel (2 * Real.pi) 0 := by
  refine (isHalfPeriodSymmetric_planarReflect_pos
    isCr3bpSolution_keplerEcc.hasDerivAt_pos periodic_keplerEccPos fun t ↦ ?_).1
  have hX : keplerInertialX (-t) = keplerInertialX t := by simp [keplerInertialX_def]
  have hY : keplerInertialY (-t) = -keplerInertialY t := by
    simp only [keplerInertialY_def, keplerEccAnomaly_neg, Real.sin_neg]; ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, mul_zero, zero_sub, keplerEccPos_apply_zero,
      planarReflectPos_apply_zero, hX, hY, Real.cos_neg, Real.sin_neg]; ring
  · simp only [Fin.mk_one, mul_zero, zero_sub, keplerEccPos_apply_one,
      planarReflectPos_apply_one, hX, hY, Real.cos_neg, Real.sin_neg]; ring
  · simp

/-- `keplerEccPos` is non-constant (`keplerEccPos 0 ≠ keplerEccPos (π / 2)`). -/
theorem keplerEccPos_nonconstant : keplerEccPos 0 ≠ keplerEccPos (Real.pi / 2) := fun heq ↦ by
  have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) heq
  simp only [keplerEccPos_apply_zero, keplerInertialX_def, keplerInertialY_def,
    keplerEccAnomaly_zero, keplerEccAnomaly_pi_div_two, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi] at hc
  linarith [keplerSemiMajor_pos]

/-- `keplerEccPos` takes opposite nonzero `x`-coordinates at `τ = 0` and `τ = π`. -/
theorem keplerEccPos_zero_ne_pi : keplerEccPos 0 ≠ keplerEccPos Real.pi := fun heq ↦ by
  have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) heq
  have hE : keplerEccAnomaly Real.pi = 2 * Real.pi := by simpa using keplerEccAnomaly_add_pi 0
  simp only [keplerEccPos_apply_zero, keplerInertialX_def, keplerInertialY_def,
    keplerEccAnomaly_zero, hE, Real.cos_zero, Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi,
    Real.cos_pi, Real.sin_pi] at hc
  linarith [keplerSemiMajor_pos]

private def keplerQuadPrimitive (E : ℝ) : ℝ :=
  (5 / 64 : ℝ) * E - (9 / 64 : ℝ) * Real.sin E + (33 / 64 : ℝ) * (Real.sin E * Real.cos E) -
    (31 / 128 : ℝ) * (Real.sin E - (1 / 3 : ℝ) * Real.sin E ^ 3)

private lemma hasDerivAt_keplerQuadPrimitive (E : ℝ) :
    HasDerivAt keplerQuadPrimitive
      (((Real.cos E - 1 / 4) ^ 2 - (15 / 16 : ℝ) * Real.sin E ^ 2) *
        (1 - (1 / 4 : ℝ) * Real.cos E) / 2) E := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (5 / 64 : ℝ) * u) (5 / 64 : ℝ) E :=
    ((hasDerivAt_id' E).const_mul (5 / 64 : ℝ)).congr_deriv (by ring)
  have h2 := (Real.hasDerivAt_sin E).const_mul (9 / 64 : ℝ)
  have h3 := ((Real.hasDerivAt_sin E).mul (Real.hasDerivAt_cos E)).const_mul (33 / 64 : ℝ)
  have hpow3 := (hasDerivAt_pow 3 (Real.sin E)).comp E (Real.hasDerivAt_sin E)
  have h4 :=
    ((Real.hasDerivAt_sin E).fun_sub (hpow3.const_mul (1 / 3 : ℝ))).const_mul (31 / 128 : ℝ)
  refine (((h1.fun_sub h2).fun_add h3).fun_sub h4).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  linear_combination (-(3 / 64 : ℝ) + (1 / 8 : ℝ) * Real.cos E) * Real.sin_sq_add_cos_sq E

/-- Exact closed-form evaluation `(5 / 16) * π * keplerSemiMajor ^ 2` of the tidal quadrupole
integral along `keplerEccPos` over `[0, 2 * π]`. -/
theorem integral_keplerEcc_quadrupole_eq :
    (∫ τ in (0 : ℝ)..(2 * Real.pi),
      ((keplerEccPos τ 0 * Real.cos τ - keplerEccPos τ 1 * Real.sin τ) ^ 2 -
        (keplerEccPos τ 0 * Real.sin τ + keplerEccPos τ 1 * Real.cos τ) ^ 2)) =
      (5 / 16 : ℝ) * Real.pi * keplerSemiMajor ^ 2 := by
  let f : ℝ → ℝ := fun τ ↦ (keplerEccPos τ 0 * Real.cos τ - keplerEccPos τ 1 * Real.sin τ) ^ 2 -
    (keplerEccPos τ 0 * Real.sin τ + keplerEccPos τ 1 * Real.cos τ) ^ 2
  let F : ℝ → ℝ := fun τ ↦ keplerSemiMajor ^ 2 * keplerQuadPrimitive (keplerEccAnomaly τ)
  have hf_eq : ∀ τ : ℝ, f τ = keplerSemiMajor ^ 2 * ((Real.cos (keplerEccAnomaly τ) - 1 / 4) ^ 2 -
      (15 / 16 : ℝ) * Real.sin (keplerEccAnomaly τ) ^ 2) := fun τ ↦ by
    have hx : keplerEccPos τ 0 * Real.cos τ - keplerEccPos τ 1 * Real.sin τ = keplerInertialX τ :=
      by simp only [keplerEccPos_apply_zero, keplerEccPos_apply_one]
         linear_combination keplerInertialX τ * Real.cos_sq_add_sin_sq τ
    have hy : keplerEccPos τ 0 * Real.sin τ + keplerEccPos τ 1 * Real.cos τ = keplerInertialY τ :=
      by simp only [keplerEccPos_apply_zero, keplerEccPos_apply_one]
         linear_combination keplerInertialY τ * Real.sin_sq_add_cos_sq τ
    dsimp [f]; rw [hx, hy, keplerInertialX_def, keplerInertialY_def, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 16)]; ring
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (f τ) τ := fun τ _ ↦ by
    have hd_ne := keplerDenom_ne_zero (keplerEccAnomaly τ)
    have hcancel : ∀ x d : ℝ, d ≠ 0 → x * d / 2 * (2 / d) = x := fun x d hd ↦ by field_simp [hd]
    exact (((hasDerivAt_keplerQuadPrimitive (keplerEccAnomaly τ)).comp τ
      (hasDerivAt_keplerEccAnomaly τ)).const_mul (keplerSemiMajor ^ 2)).congr_deriv
      ((congr_arg _ (hcancel _ _ hd_ne)).trans (hf_eq τ).symm)
  have hcont : Continuous f := by rw [funext hf_eq]; have h := continuous_keplerEccAnomaly; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hE2 : keplerEccAnomaly (2 * Real.pi) = 4 * Real.pi := by
    simpa using keplerEccAnomaly_add_two_pi 0
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = 0 + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  simp only [F, keplerQuadPrimitive, hE2, keplerEccAnomaly_zero, hsin4, Real.sin_zero]; ring

/-- Strict positivity of the rotating-to-inertial tidal quadrupole integral over `[0, 2 * π]` along
the eccentric periodic CR3BP orbit `keplerEccPos`. -/
theorem integral_keplerEcc_quadrupole_pos :
    0 < ∫ τ in (0 : ℝ)..(2 * Real.pi),
      ((keplerEccPos τ 0 * Real.cos τ - keplerEccPos τ 1 * Real.sin τ) ^ 2 -
        (keplerEccPos τ 0 * Real.sin τ + keplerEccPos τ 1 * Real.cos τ) ^ 2) := by
  rw [integral_keplerEcc_quadrupole_eq]; have hA := keplerSemiMajor_pos; positivity

end Papers.arxiv_2402_19181

end

end
