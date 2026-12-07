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

public import Papers.arxiv_2409_07954.Preliminaries
public import Papers.arxiv_2409_07954.PuncturedLens
public import Papers.arxiv_2409_07954.WirtingerAiry

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Hausdorff

/-!
# Unit Tangent Vector Field and Properties of the Artstein–Dafermos Displacement Field

This module formalizes in Lean under standard Lean axioms the unit tangent vector field to the
contiguous family of circles touching at the origin and the kinematic, geometric, asymptotic,
polar-strain, and elastostatic obstruction properties of the time-independent Artstein–Dafermos
planar displacement vector field `u(x₁, x₂) = (x₂, (x₂² - x₁²) / (2 x₁))`.

## Main declarations

* `Papers.arxiv_2409_07954.unitTangent`: clockwise unit tangent vector field
  `(x₂ / c, (c - x₁) / c)` to `circleSet c`, with level-set gradient identities, common vertical
  tangent `(0, 1)` at the origin, unit norm on `circleSet c`, orthogonality to
  `circleOutwardNormal`, trigonometric evaluation on `circleCurve`, and rational identity
  `(x₂² - x₁²) / (2 c x₁)` away from the origin.
* `Papers.arxiv_2409_07954.adDisplacement`, `Papers.arxiv_2409_07954.circleDisplacement`:
  the Artstein–Dafermos displacement field `(x₂, (x₂² - x₁²) / (2 x₁))` and its single-circle
  counterpart `(x₂, c - x₁)`, related via `circleParam`, `unitTangent`, `circleCurve`, `ballCurve`,
  and the outward boundary normals `circleOutwardNormal` and `innerCircleOutwardNormal`.
* `Papers.arxiv_2409_07954.contDiffOn_adDisplacement`,
  `Papers.arxiv_2409_07954.linearStrain_adDisplacement_one_one`,
  `Papers.arxiv_2409_07954.linearStrain_adDisplacement_zero_one`,
  `Papers.arxiv_2409_07954.dilatation_adDisplacement`,
  `Papers.arxiv_2409_07954.strainRatioLambda_adDisplacement`:
  `C^n` smoothness away from `{x₁ = 0}`, Cartesian and polar gradient/strain formulas, dilatation
  sign in the upper and lower right quadrants, strain ratio `Λ`, and real-to-complex bridge theorems
  to `complexStrain₁₁`, `complexStrain₂₂`, `complexStrain₁₂`, and `complexLambda`.
* `Papers.arxiv_2409_07954.circlePolarCoord`, `Papers.arxiv_2409_07954.polarRadialComp`,
  `Papers.arxiv_2409_07954.polarTangentialComp`,
  `Papers.arxiv_2409_07954.circleDisplacement_eq_rigidBody`,
  `Papers.arxiv_2409_07954.linearStrain_circleDisplacement`:
  circle-centred polar components `(u_ρ, u_φ) = (0, -c)`, constant magnitude `c` on each punctured
  circle, rigid-body decomposition, and zero infinitesimal strain of each single-circle motion.
* `Papers.arxiv_2409_07954.nhdsWithin_zero_circleSet_diff_neBot`,
  `Papers.arxiv_2409_07954.nhdsWithin_zero_omegaDomain_neBot`,
  `Papers.arxiv_2409_07954.tendsto_adDisplacement_circleSet`,
  `Papers.arxiv_2409_07954.not_exists_tendsto_adDisplacement_snd_omegaDomain`,
  `Papers.arxiv_2409_07954.not_exists_common_seq_limit_adDisplacement_snd`,
  `Papers.arxiv_2409_07954.adDisplacement_snd_origin_indeterminate`,
  `Papers.arxiv_2409_07954.originLowerLimit`, `Papers.arxiv_2409_07954.originUpperLimit`,
  `Papers.arxiv_2409_07954.adDisplacement_origin_jump`:
  filter `NeBot` non-vacuity at the double cusp, circle-dependent origin limits `(0, c)`,
  non-existence of a common limit across circles or on `omegaDomain R`, `0 / 0` origin
  indeterminacy, and branch jump `L⁻(c₁) - L⁺(c₂) = c₁ - c₂`.
* `Papers.arxiv_2409_07954.polarDispR`, `Papers.arxiv_2409_07954.polarDispTheta`,
  `Papers.arxiv_2409_07954.polarStrainRR`, `Papers.arxiv_2409_07954.polarStrainThetaTheta`,
  `Papers.arxiv_2409_07954.polarStrainRTheta`, `Papers.arxiv_2409_07954.polarDilatation`:
  origin-based polar displacement components `(c sin θ, -r + c cos θ)` and vanishing polar strain
  and dilatation (circlewise isochoricity) of `circleDisplacement c`.
* `Papers.arxiv_2409_07954.homogNavierOperator_adDisplacement_zero`,
  `Papers.arxiv_2409_07954.homogNavierOperator_adDisplacement_one`,
  `Papers.arxiv_2409_07954.homogNavierOperator_adDisplacement_eq_zero_iff`,
  `Papers.arxiv_2409_07954.isInEquilibrium_homog_adDisplacement_omegaDomain_iff`:
  explicit evaluation of the homogeneous Navier operator on `adDisplacement` and proof that no
  nontrivial (or strongly elliptic) homogeneous isotropic elastic body admits `adDisplacement` in
  zero-body-force equilibrium on `omegaDomain R`.

## Source correspondence

* Section 1 (`\label{intro}`, lines 64–81 of `main.tex` in `arXiv:2409.07954v2`):
  Cartesian displacement components `(1.1)`–`(1.2)` (`\eqref{u1}`–`\eqref{u2}`) and non-homogeneity
  requirement.
* Section 3 (`\label{props}`, lines 318–360): unit tangent components `(3.2)`–`(3.3)`
  (`\eqref{t1}`–`\eqref{t2}`), common tangent `(0, 1)` at the origin, and rational identity `(3.4)`
  (`\eqref{t22def}`).
* Section 4 (`\label{base}`, lines 362–620): circle-parallel displacement `(4.1)`–`(4.3)`
  (`\eqref{u111}`–`\eqref{u222}`), Cartesian gradient `(4.4)`–`(4.6)` and linear strain
  `(4.7)`–`(4.8)`, circle-centred polar components `(4.14)`–`(4.15)` (`\eqref{rad}`, `\eqref{tan}`),
  rigid-body representation `(4.16)` (`\eqref{rigid}`), Proposition 4.1 (`\label{u2nonuniq}`,
  `\eqref{limu22}`), jump discontinuity `(4.18)` (`\eqref{jump}`), and origin-based polar components
  and circlewise isochoricity `(4.19)`–`(4.20)`.
* Section 5 (`\label{asf}`, lines 628, 642–655, and 708–713): homogeneous Navier obstruction,
  complex strain components `(5.4)`–`(5.6)` (`\eqref{come11}`–`\eqref{come12}`), complex ratio `Λ`
  `(5.7)` (`\eqref{comLam}`), and polar strain formulas `(5.13)`–`(5.15)`
  (`\eqref{stra11}`–`\eqref{stra12}`).
* Section 6.2 (`\eqref{n1c1}`–`\eqref{n2c2}`, lines 1071–1083) and Section 7
  (`\eqref{uen1}`–`\eqref{uenb2}`, lines 1298–1311): boundary normal and curve evaluations of `u`.

## Formalization Notes

None in Sections 3 and 4.
-/

public section
noncomputable section

open Filter Set
open scoped Real Topology ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Unit Tangent Vector Field to the Contiguous Circle Family (Section 3) -/

/-- Clockwise unit tangent vector field `(x₂ / c, (c - x₁) / c)` associated with `circlePsi c`. -/
def unitTangent (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.2 / c, (c - x.1) / c)

theorem unitTangent_def (c : ℝ) (x : ℝ × ℝ) :
    unitTangent c x = (x.2 / c, (c - x.1) / c) := by rfl

@[simp, grind =] theorem unitTangent_fst (c : ℝ) (x : ℝ × ℝ) :
    (unitTangent c x).1 = x.2 / c := by rfl

@[simp, grind =] theorem unitTangent_snd (c : ℝ) (x : ℝ × ℝ) :
    (unitTangent c x).2 = (c - x.1) / c := by rfl

/-- First-coordinate partial derivative of `circlePsi c` for `c ≠ 0`. -/
theorem partialDeriv_zero_circlePsi {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ) :
    partialDeriv 0 (circlePsi c) x = 2 * (x.1 - c) / c ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hfun : circlePsi c = fun y : ℝ × ℝ ↦ (c ^ 2)⁻¹ * ((y.1 - c) ^ 2 + y.2 ^ 2) := by
    ext y; rw [circlePsi_def, div_eq_inv_mul]
  have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 - c) x :=
    differentiable_fst.differentiableAt.sub (differentiableAt_const c)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 ^ 2) x :=
    differentiable_snd.differentiableAt.fun_pow 2
  rw [hfun, partialDeriv_const_mul, partialDeriv_add (hd1.fun_pow 2) hd2 0,
    partialDeriv_pow hd1 2 0, partialDeriv_pow differentiable_snd.differentiableAt 2 0,
    partialDeriv_sub differentiable_fst.differentiableAt (differentiableAt_const c) 0,
    partialDeriv_zero_fst, partialDeriv_const, partialDeriv_zero_snd]
  field_simp [hc2]; ring

/-- Second-coordinate partial derivative of `circlePsi c` for `c ≠ 0`. -/
theorem partialDeriv_one_circlePsi {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ) :
    partialDeriv 1 (circlePsi c) x = 2 * x.2 / c ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hfun : circlePsi c = fun y : ℝ × ℝ ↦ (c ^ 2)⁻¹ * ((y.1 - c) ^ 2 + y.2 ^ 2) := by
    ext y; rw [circlePsi_def, div_eq_inv_mul]
  have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 - c) x :=
    differentiable_fst.differentiableAt.sub (differentiableAt_const c)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 ^ 2) x :=
    differentiable_snd.differentiableAt.fun_pow 2
  rw [hfun, partialDeriv_const_mul, partialDeriv_add (hd1.fun_pow 2) hd2 1,
    partialDeriv_pow hd1 2 1, partialDeriv_pow differentiable_snd.differentiableAt 2 1,
    partialDeriv_sub differentiable_fst.differentiableAt (differentiableAt_const c) 1,
    partialDeriv_one_fst, partialDeriv_const, partialDeriv_one_snd]
  field_simp [hc2]; ring

/-- Level-set gradient formula `t₁(x) = (c / 2) ∂₂ ψ_c(x)` for `c ≠ 0`. -/
theorem unitTangent_fst_eq_partialDeriv_circlePsi {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ) :
    (unitTangent c x).1 = (c / 2) * partialDeriv 1 (circlePsi c) x := by
  rw [unitTangent_fst, partialDeriv_one_circlePsi hc]; field_simp [hc]

/-- Level-set gradient formula `t₂(x) = -(c / 2) ∂₁ ψ_c(x)` for `c ≠ 0`. -/
theorem unitTangent_snd_eq_neg_partialDeriv_circlePsi {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ) :
    (unitTangent c x).2 = -(c / 2) * partialDeriv 0 (circlePsi c) x := by
  rw [unitTangent_snd, partialDeriv_zero_circlePsi hc]; field_simp [hc]; ring

/-- At the origin, every nonzero circle in the family shares the common unit tangent `(0, 1)`. -/
@[simp] theorem unitTangent_zero {c : ℝ} (hc : c ≠ 0) : unitTangent c (0, 0) = (0, 1) := by
  ext <;> simp [unitTangent_def, hc]

/-- Common tangent at the origin expressed in terms of `basisVec 1`. -/
theorem unitTangent_zero_eq_basisVec_one {c : ℝ} (hc : c ≠ 0) :
    unitTangent c (0, 0) = basisVec 1 := by
  rw [unitTangent_zero hc, basisVec_one]

/-- Any inhabited circle `circleSet c` has a nonzero radius parameter `c ≠ 0`. -/
theorem ne_zero_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ circleSet c) : c ≠ 0 := by
  rintro rfl; rw [mem_circleSet, circlePsi_def] at hx; norm_num at hx

/-- Squared Euclidean norm of `unitTangent c x` equals `circlePsi c x` everywhere on `ℝ × ℝ`. -/
theorem unitTangent_norm_sq_eq_circlePsi (c : ℝ) (x : ℝ × ℝ) :
    (unitTangent c x).1 ^ 2 + (unitTangent c x).2 ^ 2 = circlePsi c x := by
  rw [unitTangent_fst, unitTangent_snd, circlePsi_def]; ring

/-- On `circleSet c`, `unitTangent c x` has unit Euclidean length squared. -/
theorem unitTangent_norm_sq_eq_one {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ circleSet c) :
    (unitTangent c x).1 ^ 2 + (unitTangent c x).2 ^ 2 = 1 := by
  rw [unitTangent_norm_sq_eq_circlePsi, mem_circleSet.mp hx]

/-- On `circleSet c`, `unitTangent c x` has unit Euclidean norm. -/
theorem sqrt_unitTangent_norm_sq_eq_one {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ circleSet c) :
    √((unitTangent c x).1 ^ 2 + (unitTangent c x).2 ^ 2) = 1 := by
  rw [unitTangent_norm_sq_eq_one hx, Real.sqrt_one]

/-- Pointwise orthogonality of `unitTangent c x` and `circleOutwardNormal c x`. -/
theorem unitTangent_dot_circleOutwardNormal (c : ℝ) (x : ℝ × ℝ) :
    (unitTangent c x).1 * (circleOutwardNormal c x).1 +
      (unitTangent c x).2 * (circleOutwardNormal c x).2 = 0 := by
  rw [unitTangent_fst, unitTangent_snd, circleOutwardNormal_def]; ring

/-- Pointwise orthogonality of `unitTangent c x` and `innerCircleOutwardNormal c x`. -/
theorem unitTangent_dot_innerCircleOutwardNormal (c : ℝ) (x : ℝ × ℝ) :
    (unitTangent c x).1 * (innerCircleOutwardNormal c x).1 +
      (unitTangent c x).2 * (innerCircleOutwardNormal c x).2 = 0 := by
  rw [unitTangent_fst, unitTangent_snd, innerCircleOutwardNormal_def]; ring

/-- Trigonometric evaluation of `unitTangent c` along `circleCurve c θ` (`c ≠ 0`). -/
@[simp] theorem unitTangent_circleCurve {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    unitTangent c (circleCurve c θ) = (Real.sin (2 * θ), -Real.cos (2 * θ)) := by
  ext
  · simp only [unitTangent_fst, circleCurve_snd]; field_simp [hc]
  · simp only [unitTangent_snd, circleCurve_fst]; field_simp [hc]; ring

/-- On `circleSet c`, `x.1 ≠ 0` holds if and only if `x ≠ (0, 0)`. -/
theorem mem_circleSet_fst_ne_zero_iff {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ circleSet c) :
    x.1 ≠ 0 ↔ x ≠ (0, 0) := by
  have hc : c ≠ 0 := ne_zero_of_mem_circleSet hx
  refine ⟨fun hx₁ h0 ↦ hx₁ (by rw [h0]), fun hx0 hx₁ ↦ ?_⟩
  have hcirc := (mem_circleSet_iff hc).mp hx
  rw [hx₁] at hcirc
  exact hx0 (Prod.ext hx₁ (by nlinarith))

/-- Rational formula `(x₂² - x₁²) / (2 c x₁)` for `(unitTangent c x).2` on `circleSet c` when
`x₁ ≠ 0`. -/
theorem unitTangent_snd_eq_div {c : ℝ} {x : ℝ × ℝ}
    (hc : c ≠ 0) (hx : x ∈ circleSet c) (hx₁ : x.1 ≠ 0) :
    (unitTangent c x).2 = (x.2 ^ 2 - x.1 ^ 2) / (2 * c * x.1) := by
  have hcirc : x.1 ^ 2 - 2 * c * x.1 + x.2 ^ 2 = 0 := (mem_circleSet_iff hc).mp hx
  rw [unitTangent_snd]; field_simp [hc, hx₁]; linarith

/-- Rational formula `(x₂² - x₁²) / (2 c x₁)` for `(unitTangent c x).2` at any nonzero point of
`circleSet c`. -/
theorem unitTangent_snd_eq_div_of_ne_zero {c : ℝ} {x : ℝ × ℝ}
    (hc : c ≠ 0) (hx : x ∈ circleSet c) (hx0 : x ≠ (0, 0)) :
    (unitTangent c x).2 = (x.2 ^ 2 - x.1 ^ 2) / (2 * c * x.1) :=
  unitTangent_snd_eq_div hc hx ((mem_circleSet_fst_ne_zero_iff hx).mpr hx0)

/-! ### 2. Artstein–Dafermos Displacement Field, Smoothness, Gradient, Strain, and Complex Bridge -/

/-- Time-independent Artstein–Dafermos planar displacement vector field
`u(x₁, x₂) = (x₂, (x₂² - x₁²) / (2 x₁))`. -/
def adDisplacement (x : ℝ × ℝ) : ℝ × ℝ := (x.2, (x.2 ^ 2 - x.1 ^ 2) / (2 * x.1))

theorem adDisplacement_def (x : ℝ × ℝ) :
    adDisplacement x = (x.2, (x.2 ^ 2 - x.1 ^ 2) / (2 * x.1)) := by rfl

@[simp, grind =] theorem adDisplacement_fst (x : ℝ × ℝ) : (adDisplacement x).1 = x.2 := by rfl

@[simp, grind =] theorem adDisplacement_snd (x : ℝ × ℝ) :
    (adDisplacement x).2 = (x.2 ^ 2 - x.1 ^ 2) / (2 * x.1) := by rfl

/-- Single-circle displacement field `(x₂, c - x₁)` obtained by scaling `unitTangent c` by `c`. -/
def circleDisplacement (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.2, c - x.1)

theorem circleDisplacement_def (c : ℝ) (x : ℝ × ℝ) :
    circleDisplacement c x = (x.2, c - x.1) := by rfl

@[simp, grind =] theorem circleDisplacement_fst (c : ℝ) (x : ℝ × ℝ) :
    (circleDisplacement c x).1 = x.2 := by rfl

@[simp, grind =] theorem circleDisplacement_snd (c : ℝ) (x : ℝ × ℝ) :
    (circleDisplacement c x).2 = c - x.1 := by rfl

/-- For `c ≠ 0`, `circleDisplacement c x` equals `c • unitTangent c x`. -/
theorem circleDisplacement_eq_smul_unitTangent {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ) :
    circleDisplacement c x = c • unitTangent c x := by
  ext
  · simp only [circleDisplacement_fst, Prod.smul_fst, unitTangent_fst, smul_eq_mul]; field_simp [hc]
  · simp only [circleDisplacement_snd, Prod.smul_snd, unitTangent_snd, smul_eq_mul]; field_simp [hc]

/-- Away from `x₁ = 0`, `adDisplacement x` coincides with `circleDisplacement (circleParam x) x`. -/
theorem adDisplacement_eq_circleDisplacement_circleParam {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    adDisplacement x = circleDisplacement (circleParam x) x := by
  ext
  · rfl
  · rw [adDisplacement_snd, circleDisplacement_snd, circleParam_def]; field_simp [hx₁]; ring

/-- On `circleSet c \ {(0, 0)}` (`c ≠ 0`), `adDisplacement x` coincides with
`circleDisplacement c x = (x₂, c - x₁)`. -/
theorem adDisplacement_eq_circleDisplacement {c : ℝ} {x : ℝ × ℝ}
    (hc : c ≠ 0) (hx : x ∈ circleSet c \ {(0, 0)}) :
    adDisplacement x = circleDisplacement c x := by
  have hx₁ : x.1 ≠ 0 := (mem_circleSet_fst_ne_zero_iff hx.1).mpr hx.2
  have hcirc : x.1 ^ 2 - 2 * c * x.1 + x.2 ^ 2 = 0 := (mem_circleSet_iff hc).mp hx.1
  ext
  · rfl
  · rw [adDisplacement_snd, circleDisplacement_snd]; field_simp [hx₁]; linarith

/-- On `circleSet c \ {(0, 0)}` (`c ≠ 0`), `(adDisplacement x).2 = c - x₁`. -/
theorem adDisplacement_snd_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ}
    (hc : c ≠ 0) (hx : x ∈ circleSet c \ {(0, 0)}) :
    (adDisplacement x).2 = c - x.1 :=
  congrArg Prod.snd (adDisplacement_eq_circleDisplacement hc hx)

/-- On `circleSet c \ {(0, 0)}` (`c ≠ 0`), `adDisplacement x = c • unitTangent c x`. -/
theorem adDisplacement_eq_smul_unitTangent {c : ℝ} {x : ℝ × ℝ}
    (hc : c ≠ 0) (hx : x ∈ circleSet c \ {(0, 0)}) :
    adDisplacement x = c • unitTangent c x := by
  rw [adDisplacement_eq_circleDisplacement hc hx, circleDisplacement_eq_smul_unitTangent hc]

/-- Trigonometric evaluation of `circleDisplacement c` along `circleCurve c θ`. -/
@[simp] theorem circleDisplacement_circleCurve (c θ : ℝ) :
    circleDisplacement c (circleCurve c θ) = (c * Real.sin (2 * θ), -c * Real.cos (2 * θ)) := by
  ext
  · rfl
  · rw [circleDisplacement_snd, circleCurve_fst]; ring

/-- Trigonometric evaluation of `adDisplacement` along `circleCurve c θ` whenever `c ≠ 0` and
`cos θ ≠ 0`. -/
theorem adDisplacement_circleCurve_of_cos_ne_zero {c θ : ℝ}
    (hc : c ≠ 0) (hcos : Real.cos θ ≠ 0) :
    adDisplacement (circleCurve c θ) = (c * Real.sin (2 * θ), -c * Real.cos (2 * θ)) := by
  have hx₁ : (circleCurve c θ).1 ≠ 0 := by
    rw [congrArg Prod.fst (circleCurve_eq_two_mul_cos c θ)]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (pow_ne_zero 2 hcos)
  have hmem : circleCurve c θ ∈ circleSet c \ {(0, 0)} :=
    ⟨circleCurve_mem_circleSet hc θ,
      (mem_circleSet_fst_ne_zero_iff (circleCurve_mem_circleSet hc θ)).mp hx₁⟩
  rw [adDisplacement_eq_circleDisplacement hc hmem, circleDisplacement_circleCurve]

/-- Trigonometric evaluation of `adDisplacement` along `circleCurve c θ` for `0 < c` and
`θ ∈ (-π / 2, π / 2)`. -/
theorem adDisplacement_circleCurve {c θ : ℝ}
    (hc : 0 < c) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    adDisplacement (circleCurve c θ) = (c * Real.sin (2 * θ), -c * Real.cos (2 * θ)) :=
  adDisplacement_circleCurve_of_cos_ne_zero hc.ne' (Real.cos_pos_of_mem_Ioo hθ).ne'

/-- Trigonometric evaluation of `adDisplacement` along `ballCurve a θ` for `a ≠ 0` and
`cos θ ≠ 0`. -/
theorem adDisplacement_ballCurve {a θ : ℝ} (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0) :
    adDisplacement (ballCurve a θ) =
      (a * Real.sin θ, -a * Real.cos (2 * θ) / (2 * Real.cos θ)) := by
  ext
  · rfl
  · rw [adDisplacement_snd, ballCurve_fst, ballCurve_snd, Real.cos_two_mul']
    field_simp [ha, hcos]; ring

/-- Along `circleSet c \ {(0, 0)}` (`0 < c`), the outer circle outward normal equals
`(-(adDisplacement x).2 / c, (adDisplacement x).1 / c)`. -/
theorem circleOutwardNormal_eq_adDisplacement {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    circleOutwardNormal c x = (-(adDisplacement x).2 / c, (adDisplacement x).1 / c) := by
  rw [adDisplacement_eq_circleDisplacement hc.ne' hx]
  ext
  · simp only [circleOutwardNormal_def, circleDisplacement_def]; ring
  · simp only [circleOutwardNormal_def, circleDisplacement_def]

/-- Along `circleSet c \ {(0, 0)}` (`0 < c`), the inner circle outward normal equals
`((adDisplacement x).2 / c, -(adDisplacement x).1 / c)`. -/
theorem innerCircleOutwardNormal_eq_adDisplacement {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    innerCircleOutwardNormal c x = ((adDisplacement x).2 / c, -(adDisplacement x).1 / c) := by
  rw [adDisplacement_eq_circleDisplacement hc.ne' hx]
  ext
  · simp only [innerCircleOutwardNormal_def, circleDisplacement_def]; ring
  · simp only [innerCircleOutwardNormal_def, circleDisplacement_def]

/-- The Artstein–Dafermos displacement field is `C^n` on `{x : ℝ × ℝ | x.1 ≠ 0}` for every
`n : ℕ∞ω`. -/
theorem contDiffOn_adDisplacement {n : ℕ∞ω} :
    ContDiffOn ℝ n adDisplacement {x : ℝ × ℝ | x.1 ≠ 0} :=
  contDiffOn_snd.prodMk <|
    ContDiffOn.div ((contDiffOn_snd.pow 2).sub (contDiffOn_fst.pow 2))
      (contDiffOn_const.mul contDiffOn_fst) fun _ hx ↦ mul_ne_zero two_ne_zero hx

/-- Smoothness (`C^n`) of `adDisplacement` on the open right half-plane `{x | 0 < x.1}`. -/
theorem contDiffOn_adDisplacement_rightHalfPlane {n : ℕ∞ω} :
    ContDiffOn ℝ n adDisplacement {x : ℝ × ℝ | 0 < x.1} :=
  contDiffOn_adDisplacement.mono fun _ hx ↦ ne_of_gt hx

/-- Smoothness (`C^n`) of `adDisplacement` on `lensRegion c₂ c₁` (`0 < c₂ < c₁`). -/
theorem contDiffOn_adDisplacement_lensRegion {n : ℕ∞ω} {c₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    ContDiffOn ℝ n adDisplacement (lensRegion c₂ c₁) :=
  contDiffOn_adDisplacement_rightHalfPlane.mono fun _ hx ↦ fst_pos_of_mem_lensRegion hc₂ hc hx

/-- Smoothness (`C^n`) of `adDisplacement` on `omegaDomain R` (`1 < R`). -/
theorem contDiffOn_adDisplacement_omegaDomain {n : ℕ∞ω} {R : ℝ} (hR : 1 < R) :
    ContDiffOn ℝ n adDisplacement (omegaDomain R) :=
  contDiffOn_adDisplacement_lensRegion zero_lt_one hR

/-- Pointwise `C^n` germ smoothness of `adDisplacement` away from `x₁ = 0`. -/
theorem contDiffAt_adDisplacement {n : ℕ∞ω} {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    ContDiffAt ℝ n adDisplacement x :=
  contDiffOn_adDisplacement.contDiffAt ((isOpen_ne.preimage continuous_fst).mem_nhds hx₁)

/-- Fréchet differentiability of `adDisplacement` at every point with `x₁ ≠ 0`. -/
theorem differentiableAt_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    DifferentiableAt ℝ adDisplacement x :=
  (contDiffAt_adDisplacement (n := 1) hx₁).differentiableAt one_ne_zero

/-- First partial derivative `u_{1,1}(x) = 0` of `adDisplacement`. -/
@[simp, grind =] theorem partialDeriv_zero_fst_adDisplacement (x : ℝ × ℝ) :
    partialDeriv 0 (Prod.fst ∘ adDisplacement) x = 0 :=
  partialDeriv_zero_snd x

/-- First partial derivative `u_{1,2}(x) = 1` of `adDisplacement`. -/
@[simp, grind =] theorem partialDeriv_one_fst_adDisplacement (x : ℝ × ℝ) :
    partialDeriv 1 (Prod.fst ∘ adDisplacement) x = 1 :=
  partialDeriv_one_snd x

/-- First partial derivative `u_{2,1}(x) = -(x₁² + x₂²) / (2 x₁²)` of `adDisplacement` for
`x₁ ≠ 0`. -/
theorem partialDeriv_zero_snd_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv 0 (Prod.snd ∘ adDisplacement) x = -(x.1 ^ 2 + x.2 ^ 2) / (2 * x.1 ^ 2) := by
  have hf : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 ^ 2 - y.1 ^ 2) x :=
    (differentiable_snd.differentiableAt.fun_pow 2).sub
      (differentiable_fst.differentiableAt.fun_pow 2)
  have hg : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * y.1) x :=
    differentiable_fst.differentiableAt.const_mul 2
  change partialDeriv 0 (fun y : ℝ × ℝ ↦ (y.2 ^ 2 - y.1 ^ 2) / (2 * y.1)) x = _
  rw [partialDeriv_div hf hg (mul_ne_zero two_ne_zero hx₁) 0,
    partialDeriv_sub (differentiable_snd.differentiableAt.fun_pow 2)
      (differentiable_fst.differentiableAt.fun_pow 2) 0,
    partialDeriv_pow differentiable_snd.differentiableAt 2 0,
    partialDeriv_pow differentiable_fst.differentiableAt 2 0,
    partialDeriv_const_mul 0 2 Prod.fst x, partialDeriv_zero_fst, partialDeriv_zero_snd]
  field_simp [hx₁]; ring

/-- First partial derivative `u_{2,2}(x) = x₂ / x₁` of `adDisplacement` for `x₁ ≠ 0`. -/
theorem partialDeriv_one_snd_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv 1 (Prod.snd ∘ adDisplacement) x = x.2 / x.1 := by
  have hf : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 ^ 2 - y.1 ^ 2) x :=
    (differentiable_snd.differentiableAt.fun_pow 2).sub
      (differentiable_fst.differentiableAt.fun_pow 2)
  have hg : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * y.1) x :=
    differentiable_fst.differentiableAt.const_mul 2
  change partialDeriv 1 (fun y : ℝ × ℝ ↦ (y.2 ^ 2 - y.1 ^ 2) / (2 * y.1)) x = _
  rw [partialDeriv_div hf hg (mul_ne_zero two_ne_zero hx₁) 1,
    partialDeriv_sub (differentiable_snd.differentiableAt.fun_pow 2)
      (differentiable_fst.differentiableAt.fun_pow 2) 1,
    partialDeriv_pow differentiable_snd.differentiableAt 2 1,
    partialDeriv_pow differentiable_fst.differentiableAt 2 1,
    partialDeriv_const_mul 1 2 Prod.fst x, partialDeriv_one_fst, partialDeriv_one_snd]
  field_simp [hx₁]; ring

/-- Horizontal normal linear strain `e_{11}(x) = 0` of `adDisplacement`. -/
theorem linearStrain_adDisplacement_zero_zero (x : ℝ × ℝ) :
    linearStrain adDisplacement x 0 0 = 0 := by
  rw [linearStrain_zero_zero, partialDeriv_zero_fst_adDisplacement]

/-- Vertical normal linear strain `e_{22}(x) = x₂ / x₁` of `adDisplacement` for `x₁ ≠ 0`. -/
theorem linearStrain_adDisplacement_one_one {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    linearStrain adDisplacement x 1 1 = x.2 / x.1 := by
  rw [linearStrain_one_one, partialDeriv_one_snd_adDisplacement hx₁]

/-- Shear linear strain `e_{12}(x) = (x₁² - x₂²) / (4 x₁²)` of `adDisplacement` for `x₁ ≠ 0`. -/
theorem linearStrain_adDisplacement_zero_one {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    linearStrain adDisplacement x 0 1 = (x.1 ^ 2 - x.2 ^ 2) / (4 * x.1 ^ 2) := by
  rw [linearStrain_zero_one, partialDeriv_one_fst_adDisplacement,
    partialDeriv_zero_snd_adDisplacement hx₁]
  field_simp [hx₁]; ring

/-- Symmetric shear linear strain `e_{21}(x) = (x₁² - x₂²) / (4 x₁²)` of `adDisplacement` for
`x₁ ≠ 0`. -/
theorem linearStrain_adDisplacement_one_zero {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    linearStrain adDisplacement x 1 0 = (x.1 ^ 2 - x.2 ^ 2) / (4 * x.1 ^ 2) := by
  rw [linearStrain_symm, linearStrain_adDisplacement_zero_one hx₁]

/-- Planar divergence `u_{1,1} + u_{2,2} = x₂ / x₁` of `adDisplacement` for `x₁ ≠ 0`. -/
theorem planarDiv_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    planarDiv adDisplacement x = x.2 / x.1 := by
  rw [planarDiv_def, partialDeriv_zero_fst_adDisplacement,
    partialDeriv_one_snd_adDisplacement hx₁, zero_add]

/-- Volumetric dilatation `δV(x) = e_{11}(x) + e_{22}(x) = x₂ / x₁` of `adDisplacement` for
`x₁ ≠ 0`. -/
theorem dilatation_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    dilatation adDisplacement x = x.2 / x.1 := by
  rw [dilatation_eq_planarDiv, planarDiv_adDisplacement hx₁]

/-- In `{0 < x₁ ∧ 0 < x₂}`, the infinitesimal area element is in tension/extension (`δV > 0`). -/
theorem dilatation_adDisplacement_pos {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) :
    0 < dilatation adDisplacement x := by
  rw [dilatation_adDisplacement hx₁.ne']; exact div_pos hx₂ hx₁

/-- In `{0 < x₁ ∧ x₂ < 0}`, the infinitesimal area element is in compression (`δV < 0`). -/
theorem dilatation_adDisplacement_neg {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : x.2 < 0) :
    dilatation adDisplacement x < 0 := by
  rw [dilatation_adDisplacement hx₁.ne']; exact div_neg_of_neg_of_pos hx₂ hx₁

/-- Extension sign characterization of `dilatation adDisplacement` on `0 < x₁`. -/
theorem dilatation_adDisplacement_pos_iff {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    0 < dilatation adDisplacement x ↔ 0 < x.2 := by
  rw [dilatation_adDisplacement hx₁.ne', div_pos_iff_of_pos_right hx₁]

/-- Compression sign characterization of `dilatation adDisplacement` on `0 < x₁`. -/
theorem dilatation_adDisplacement_neg_iff {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    dilatation adDisplacement x < 0 ↔ x.2 < 0 := by
  rw [dilatation_adDisplacement hx₁.ne', div_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.left, fun hx₂ ↦ Or.inr ⟨hx₂, hx₁⟩⟩

/-- Polar formula `e_{22}(x) = tan(polarAngle x)` on the open right half-plane `0 < x₁`. -/
theorem linearStrain_adDisplacement_one_one_polar {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    linearStrain adDisplacement x 1 1 = Real.tan (polarAngle x) := by
  rw [linearStrain_adDisplacement_one_one hx₁.ne', polarAngle_def, Real.tan_arctan]

/-- Polar formula `e_{12}(x) = cos(2 polarAngle x) / (4 cos²(polarAngle x))` on `0 < x₁`. -/
theorem linearStrain_adDisplacement_zero_one_polar {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    linearStrain adDisplacement x 0 1 =
      Real.cos (2 * polarAngle x) / (4 * Real.cos (polarAngle x) ^ 2) := by
  have hcos : Real.cos (polarAngle x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using polarAngle_mem_Ioo x)).ne'
  have htan : Real.tan (polarAngle x) = x.2 / x.1 := by rw [polarAngle_def, Real.tan_arctan]
  rw [linearStrain_adDisplacement_zero_one hx₁.ne', Real.cos_two_mul',
    show Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2 =
      Real.cos (polarAngle x) ^ 2 * (1 - Real.tan (polarAngle x) ^ 2) by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos],
    htan]
  field_simp [hx₁.ne', hcos]

/-- Polar formula `e_{21}(x) = cos(2 polarAngle x) / (4 cos²(polarAngle x))` on `0 < x₁`. -/
theorem linearStrain_adDisplacement_one_zero_polar {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    linearStrain adDisplacement x 1 0 =
      Real.cos (2 * polarAngle x) / (4 * Real.cos (polarAngle x) ^ 2) := by
  rw [linearStrain_symm, linearStrain_adDisplacement_zero_one_polar hx₁]

/-- Cartesian formula for the Lamé-independent strain ratio
`Λ(x) = (e_{11}(x) - e_{22}(x)) / e_{12}(x) = -4 x₁ x₂ / (x₁² - x₂²)` away from `x₁ = 0` and
`x₁² = x₂²`. -/
theorem strainRatioLambda_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) (hsq : x.1 ^ 2 ≠ x.2 ^ 2) :
    strainRatioLambda (linearStrain adDisplacement) x = -4 * x.1 * x.2 / (x.1 ^ 2 - x.2 ^ 2) := by
  have hsub : x.1 ^ 2 - x.2 ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  rw [strainRatioLambda_def, linearStrain_adDisplacement_zero_zero,
    linearStrain_adDisplacement_one_one hx₁, linearStrain_adDisplacement_zero_one hx₁]
  field_simp [hx₁, hsub]; ring

/-- Real-to-complex strain bridge for `e_{11}` at `z = Complex.equivRealProd.symm x`. -/
theorem ofReal_linearStrain_adDisplacement_zero_zero (x : ℝ × ℝ) :
    ((linearStrain adDisplacement x 0 0 : ℝ) : ℂ) =
      complexStrain₁₁ (Complex.equivRealProd.symm x) := by
  rw [linearStrain_adDisplacement_zero_zero, complexStrain₁₁_eq_zero]

/-- Real-to-complex strain bridge for `e_{22}` at `z = Complex.equivRealProd.symm x` (`x₁ ≠ 0`). -/
theorem ofReal_linearStrain_adDisplacement_one_one {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    ((linearStrain adDisplacement x 1 1 : ℝ) : ℂ) =
      complexStrain₂₂ (Complex.equivRealProd.symm x) := by
  have hz : (Complex.equivRealProd.symm x).re ≠ 0 := by simpa using hx₁
  rw [linearStrain_adDisplacement_one_one hx₁, complexStrain₂₂_eq_im_div_re hz]; simp

/-- Real-to-complex strain bridge for `e_{12}` at `z = Complex.equivRealProd.symm x` (`x₁ ≠ 0`). -/
theorem ofReal_linearStrain_adDisplacement_zero_one {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    ((linearStrain adDisplacement x 0 1 : ℝ) : ℂ) =
      complexStrain₁₂ (Complex.equivRealProd.symm x) := by
  have hz : (Complex.equivRealProd.symm x).re ≠ 0 := by simpa using hx₁
  rw [linearStrain_adDisplacement_zero_one hx₁, complexStrain₁₂_eq_re_sq_sub_im_sq_div hz]; simp

/-- Real-to-complex strain bridge for `e_{21}` at `z = Complex.equivRealProd.symm x` (`x₁ ≠ 0`). -/
theorem ofReal_linearStrain_adDisplacement_one_zero {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    ((linearStrain adDisplacement x 1 0 : ℝ) : ℂ) =
      complexStrain₁₂ (Complex.equivRealProd.symm x) := by
  rw [linearStrain_symm, ofReal_linearStrain_adDisplacement_zero_one hx₁]

/-- Real-to-complex bridge for the Lamé-independent ratio `Λ` at `z = Complex.equivRealProd.symm x`
away from `x₁ = 0` and `x₁² = x₂²`. -/
theorem ofReal_strainRatioLambda_adDisplacement {x : ℝ × ℝ}
    (hx₁ : x.1 ≠ 0) (hsq : x.1 ^ 2 ≠ x.2 ^ 2) :
    ((strainRatioLambda (linearStrain adDisplacement) x : ℝ) : ℂ) =
      complexLambda (Complex.equivRealProd.symm x) := by
  let z : ℂ := Complex.equivRealProd.symm x
  have hz_re : z.re = x.1 := by simp [z]
  have hz_im : z.im = x.2 := by simp [z]
  have hz_sq : z ^ 2 + (starRingEnd ℂ z) ^ 2 ≠ 0 := by
    intro h0
    have hre : (z ^ 2 + (starRingEnd ℂ z) ^ 2).re = 0 := by rw [h0, Complex.zero_re]
    have hcalc : (z ^ 2 + (starRingEnd ℂ z) ^ 2).re = 2 * (z.re ^ 2 - z.im ^ 2) := by
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hz_re, hz_im] at hcalc
    exact hsq (by linarith)
  rw [strainRatioLambda_adDisplacement hx₁ hsq, complexLambda_eq_neg_four_re_mul_im_div hz_sq]
  simp [z]

/-! ### 3. Circle-Centred Polar Coordinates `(ρ, φ)` and Rigid-Body Boundary Motions -/

/-- Circle-centred polar map `(ρ, φ) ↦ (c + ρ cos φ, ρ sin φ)` with origin at `(c, 0)`. -/
def circlePolarCoord (c ρ φ : ℝ) : ℝ × ℝ := (c + ρ * Real.cos φ, ρ * Real.sin φ)

theorem circlePolarCoord_def (c ρ φ : ℝ) :
    circlePolarCoord c ρ φ = (c + ρ * Real.cos φ, ρ * Real.sin φ) := by rfl

@[simp, grind =] theorem circlePolarCoord_fst (c ρ φ : ℝ) :
    (circlePolarCoord c ρ φ).1 = c + ρ * Real.cos φ := by rfl

@[simp, grind =] theorem circlePolarCoord_snd (c ρ φ : ℝ) :
    (circlePolarCoord c ρ φ).2 = ρ * Real.sin φ := by rfl

/-- On `ρ = c` with `φ = 2 θ`, `circlePolarCoord c c (2 * θ)` coincides with `circleCurve c θ`. -/
theorem circlePolarCoord_self_two_mul (c θ : ℝ) :
    circlePolarCoord c c (2 * θ) = circleCurve c θ := by
  ext
  · simp only [circlePolarCoord_def, circleCurve_def]; ring
  · simp only [circlePolarCoord_def, circleCurve_def]

/-- Radial component `u₁(x) cos φ + u₂(x) sin φ` of a planar vector field `u` along angle `φ`. -/
def polarRadialComp (u : ℝ × ℝ → ℝ × ℝ) (φ : ℝ) (x : ℝ × ℝ) : ℝ :=
  (u x).1 * Real.cos φ + (u x).2 * Real.sin φ

theorem polarRadialComp_def (u : ℝ × ℝ → ℝ × ℝ) (φ : ℝ) (x : ℝ × ℝ) :
    polarRadialComp u φ x = (u x).1 * Real.cos φ + (u x).2 * Real.sin φ := by rfl

/-- Tangential component `-u₁(x) sin φ + u₂(x) cos φ` of a planar vector field `u` perpendicular
to angle `φ`. -/
def polarTangentialComp (u : ℝ × ℝ → ℝ × ℝ) (φ : ℝ) (x : ℝ × ℝ) : ℝ :=
  -(u x).1 * Real.sin φ + (u x).2 * Real.cos φ

theorem polarTangentialComp_def (u : ℝ × ℝ → ℝ × ℝ) (φ : ℝ) (x : ℝ × ℝ) :
    polarTangentialComp u φ x = -(u x).1 * Real.sin φ + (u x).2 * Real.cos φ := by rfl

/-- Evaluation of `circleDisplacement c` at `(c + c cos φ, c sin φ)`. -/
@[simp] theorem circleDisplacement_circlePolarCoord_self (c φ : ℝ) :
    circleDisplacement c (circlePolarCoord c c φ) = (c * Real.sin φ, -c * Real.cos φ) := by
  ext
  · simp only [circleDisplacement_def, circlePolarCoord_def]
  · simp only [circleDisplacement_def, circlePolarCoord_def]; ring

/-- Vanishing circle-centred radial component `u_ρ(c, φ) = 0` of `circleDisplacement c` at
`(c + c cos φ, c sin φ)`. -/
@[simp, grind =] theorem polarRadialComp_circleDisplacement_circlePolarCoord (c φ : ℝ) :
    polarRadialComp (circleDisplacement c) φ (circlePolarCoord c c φ) = 0 := by
  rw [polarRadialComp_def, circleDisplacement_circlePolarCoord_self]; ring

/-- Constant clockwise circle-centred tangential component `u_φ(c, φ) = -c` of
`circleDisplacement c` at `(c + c cos φ, c sin φ)`. -/
@[simp, grind =] theorem polarTangentialComp_circleDisplacement_circlePolarCoord (c φ : ℝ) :
    polarTangentialComp (circleDisplacement c) φ (circlePolarCoord c c φ) = -c := by
  rw [polarTangentialComp_def, circleDisplacement_circlePolarCoord_self]
  linear_combination -c * Real.cos_sq_add_sin_sq φ

private theorem circlePolarCoord_mem_circleSet_diff {c φ : ℝ}
    (hc : c ≠ 0) (hφ : 1 + Real.cos φ ≠ 0) :
    circlePolarCoord c c φ ∈ circleSet c \ {(0, 0)} := by
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [mem_circleSet, circlePsi_def, circlePolarCoord_fst, circlePolarCoord_snd,
      div_eq_iff (pow_ne_zero 2 hc), one_mul]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  · have hf := congrArg Prod.fst h0
    simp only [circlePolarCoord_fst] at hf
    exact mul_ne_zero hc hφ (by linarith)

/-- Vanishing circle-centred radial component `u_ρ = 0` of `adDisplacement` at
`(c + c cos φ, c sin φ)` whenever `c ≠ 0` and `1 + cos φ ≠ 0`. -/
theorem polarRadialComp_adDisplacement_circlePolarCoord {c φ : ℝ}
    (hc : c ≠ 0) (hφ : 1 + Real.cos φ ≠ 0) :
    polarRadialComp adDisplacement φ (circlePolarCoord c c φ) = 0 := by
  rw [polarRadialComp_def,
    adDisplacement_eq_circleDisplacement hc (circlePolarCoord_mem_circleSet_diff hc hφ),
    ← polarRadialComp_def, polarRadialComp_circleDisplacement_circlePolarCoord]

/-- Constant circle-centred tangential component `u_φ = -c` of `adDisplacement` at
`(c + c cos φ, c sin φ)` whenever `c ≠ 0` and `1 + cos φ ≠ 0`. -/
theorem polarTangentialComp_adDisplacement_circlePolarCoord {c φ : ℝ}
    (hc : c ≠ 0) (hφ : 1 + Real.cos φ ≠ 0) :
    polarTangentialComp adDisplacement φ (circlePolarCoord c c φ) = -c := by
  rw [polarTangentialComp_def,
    adDisplacement_eq_circleDisplacement hc (circlePolarCoord_mem_circleSet_diff hc hφ),
    ← polarTangentialComp_def, polarTangentialComp_circleDisplacement_circlePolarCoord]

/-- Along `circleSet c \ {(0, 0)}` (`0 < c`) with circle-centred angle `φ = 2 polarAngle x`, the
radial component `u₁ cos φ + u₂ sin φ` of `adDisplacement` vanishes identically. -/
theorem polarRadialComp_adDisplacement_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    (adDisplacement x).1 * Real.cos (2 * polarAngle x) +
      (adDisplacement x).2 * Real.sin (2 * polarAngle x) = 0 := by
  have had : adDisplacement x =
      (c * Real.sin (2 * polarAngle x), -c * Real.cos (2 * polarAngle x)) := by
    conv_lhs => rw [eq_circleCurve_polarAngle_of_mem_circleSet hc hx]
    exact adDisplacement_circleCurve hc (by simpa [neg_div] using polarAngle_mem_Ioo x)
  rw [had]; ring

/-- Along `circleSet c \ {(0, 0)}` (`0 < c`) with circle-centred angle `φ = 2 polarAngle x`, the
tangential component `-u₁ sin φ + u₂ cos φ` of `adDisplacement` equals `-c`. -/
theorem polarTangentialComp_adDisplacement_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    -(adDisplacement x).1 * Real.sin (2 * polarAngle x) +
      (adDisplacement x).2 * Real.cos (2 * polarAngle x) = -c := by
  have had : adDisplacement x =
      (c * Real.sin (2 * polarAngle x), -c * Real.cos (2 * polarAngle x)) := by
    conv_lhs => rw [eq_circleCurve_polarAngle_of_mem_circleSet hc hx]
    exact adDisplacement_circleCurve hc (by simpa [neg_div] using polarAngle_mem_Ioo x)
  rw [had]; linear_combination -c * Real.cos_sq_add_sin_sq (2 * polarAngle x)

/-- Squared Euclidean magnitude of `adDisplacement x` equals `c²` on `circleSet c \ {(0, 0)}`
(`c ≠ 0`). -/
theorem adDisplacement_norm_sq_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ}
    (hc : c ≠ 0) (hx : x ∈ circleSet c \ {(0, 0)}) :
    (adDisplacement x).1 ^ 2 + (adDisplacement x).2 ^ 2 = c ^ 2 := by
  have hcirc : x.1 ^ 2 - 2 * c * x.1 + x.2 ^ 2 = 0 := (mem_circleSet_iff hc).mp hx.1
  rw [adDisplacement_eq_circleDisplacement hc hx, circleDisplacement_fst, circleDisplacement_snd]
  linarith

/-- Constant Euclidean magnitude `√(u₁(x)² + u₂(x)²) = c` of `adDisplacement` along each punctured
circle `circleSet c \ {(0, 0)}` (`0 < c`). -/
theorem sqrt_adDisplacement_norm_sq_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    √((adDisplacement x).1 ^ 2 + (adDisplacement x).2 ^ 2) = c := by
  rw [adDisplacement_norm_sq_of_mem_circleSet hc.ne' hx, Real.sqrt_sq hc.le]

/-- Rigid-body decomposition `u(x) = c e₂ + (x₂ e₁ - x₁ e₂)` of `circleDisplacement c`. -/
theorem circleDisplacement_eq_rigidBody (c : ℝ) (x : ℝ × ℝ) :
    circleDisplacement c x = c • basisVec 1 + (x.2 • basisVec 0 - x.1 • basisVec 1) := by
  ext <;> simp [circleDisplacement_def, sub_eq_add_neg]

/-- Rigid-body decomposition `adDisplacement x = c e₂ + (x₂ e₁ - x₁ e₂)` on every punctured circle
`circleSet c \ {(0, 0)}` (`c ≠ 0`). -/
theorem adDisplacement_eq_rigidBody {c : ℝ} {x : ℝ × ℝ}
    (hc : c ≠ 0) (hx : x ∈ circleSet c \ {(0, 0)}) :
    adDisplacement x = c • basisVec 1 + (x.2 • basisVec 0 - x.1 • basisVec 1) := by
  rw [adDisplacement_eq_circleDisplacement hc hx, circleDisplacement_eq_rigidBody]

/-- Rigid-body boundary condition on the inner boundary circle `circleSet 1 \ {(0, 0)}`. -/
theorem adDisplacement_eq_rigidBody_inner {x : ℝ × ℝ} (hx : x ∈ circleSet 1 \ {(0, 0)}) :
    adDisplacement x = basisVec 1 + (x.2 • basisVec 0 - x.1 • basisVec 1) := by
  simpa using adDisplacement_eq_rigidBody one_ne_zero hx

/-- Rigid-body boundary condition on the outer boundary circle `circleSet R \ {(0, 0)}`
(`R ≠ 0`). -/
theorem adDisplacement_eq_rigidBody_outer {R : ℝ} (hR : R ≠ 0)
    {x : ℝ × ℝ} (hx : x ∈ circleSet R \ {(0, 0)}) :
    adDisplacement x = R • basisVec 1 + (x.2 • basisVec 0 - x.1 • basisVec 1) :=
  adDisplacement_eq_rigidBody hR hx

/-- Every single-circle rigid-body displacement `circleDisplacement c` has identically zero
infinitesimal linear strain tensor. -/
@[simp, grind =] theorem linearStrain_circleDisplacement (c : ℝ) (x : ℝ × ℝ) :
    linearStrain (circleDisplacement c) x = 0 := by
  have h00 : partialDeriv 0 (Prod.fst ∘ circleDisplacement c) x = 0 := partialDeriv_zero_snd x
  have h10 : partialDeriv 1 (Prod.fst ∘ circleDisplacement c) x = 1 := partialDeriv_one_snd x
  have h01 : partialDeriv 0 (Prod.snd ∘ circleDisplacement c) x = -1 := by
    change partialDeriv 0 (fun y : ℝ × ℝ ↦ c - y.1) x = -1
    rw [partialDeriv_sub (differentiableAt_const c) differentiable_fst.differentiableAt 0,
      partialDeriv_const, partialDeriv_zero_fst]; ring
  have h11 : partialDeriv 1 (Prod.snd ∘ circleDisplacement c) x = 0 := by
    change partialDeriv 1 (fun y : ℝ × ℝ ↦ c - y.1) x = 0
    rw [partialDeriv_sub (differentiableAt_const c) differentiable_fst.differentiableAt 1,
      partialDeriv_const, partialDeriv_one_fst, sub_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linearStrain_zero_zero, linearStrain_zero_one, linearStrain_one_zero,
      linearStrain_one_one, h00, h10, h01, h11]

/-- Every single-circle rigid-body displacement `circleDisplacement c` has zero volumetric
dilatation. -/
theorem dilatation_circleDisplacement (c : ℝ) (x : ℝ × ℝ) :
    dilatation (circleDisplacement c) x = 0 := by
  rw [dilatation_def, linearStrain_circleDisplacement]; simp

/-! ### 4. Double-Cusp Filter Non-Vacuity, Ambiguous Origin Limits, and Jump Discontinuity -/

private theorem intersectPointPos_mem_circleSet_pos {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    intersectPointPos c a ∈ {x ∈ circleSet c | 0 < x.2} := by
  have hmem : intersectPointPos c a ∈ {x ∈ ballCircle a ∩ circleSet c | 0 < x.2} := by
    rw [ballCircle_inter_circleSet_pos ha hac]; rfl
  exact ⟨hmem.1.2, hmem.2⟩

private theorem intersectPointNeg_mem_circleSet_neg {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    intersectPointNeg c a ∈ {x ∈ circleSet c | x.2 < 0} := by
  have hmem : intersectPointNeg c a ∈ {x ∈ ballCircle a ∩ circleSet c | x.2 < 0} := by
    rw [ballCircle_inter_circleSet_neg ha hac]; rfl
  exact ⟨hmem.1.2, hmem.2⟩

/-- Non-vacuity (`NeBot`) of the upper-branch punctured-circle neighbourhood filter at `(0, 0)` for
`0 < c`. -/
theorem nhdsWithin_zero_circleSet_pos_neBot {c : ℝ} (hc : 0 < c) :
    (nhdsWithin (0, 0) {x ∈ circleSet c | 0 < x.2}).NeBot := by
  have htend : Tendsto (intersectPointPos c) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (0, 0) {x ∈ circleSet c | 0 < x.2}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_intersectPointPos_nhdsWithin_zero hc, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c)] with a ha
    exact intersectPointPos_mem_circleSet_pos ha.1 ha.2
  exact htend.neBot

/-- Non-vacuity (`NeBot`) of the lower-branch punctured-circle neighbourhood filter at `(0, 0)` for
`0 < c`. -/
theorem nhdsWithin_zero_circleSet_neg_neBot {c : ℝ} (hc : 0 < c) :
    (nhdsWithin (0, 0) {x ∈ circleSet c | x.2 < 0}).NeBot := by
  have htend : Tendsto (intersectPointNeg c) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (0, 0) {x ∈ circleSet c | x.2 < 0}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_intersectPointNeg_nhdsWithin_zero hc, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c)] with a ha
    exact intersectPointNeg_mem_circleSet_neg ha.1 ha.2
  exact htend.neBot

/-- Non-vacuity (`NeBot`) of the full punctured-circle neighbourhood filter at `(0, 0)` for
`0 < c`. -/
theorem nhdsWithin_zero_circleSet_diff_neBot {c : ℝ} (hc : 0 < c) :
    (nhdsWithin (0, 0) (circleSet c \ {(0, 0)})).NeBot := by
  refine (nhdsWithin_zero_circleSet_pos_neBot hc).mono (nhdsWithin_mono (0, 0) ?_)
  rintro x ⟨hx_circ, hx_pos⟩
  refine ⟨hx_circ, ?_⟩
  rintro rfl
  exact lt_irrefl (0 : ℝ) hx_pos

private theorem circleSet_diff_zero_subset_lensRegion {c₂ c₁ c : ℝ}
    (hc₂ : 0 < c₂) (hc_gt : c₂ < c) (hc_lt : c < c₁) :
    circleSet c \ {(0, 0)} ⊆ lensRegion c₂ c₁ := by
  have hc_pos : 0 < c := hc₂.trans hc_gt
  have hc₁_lt : c₂ < c₁ := hc_gt.trans hc_lt
  intro x hx
  rcases (mem_circleSet_iff_circleParam hx.2 hc_pos).mp hx.1 with ⟨hx₁, hparam⟩
  exact (mem_lensRegion_iff_circleParam hc₂ hc₁_lt).mpr ⟨hx₁, hparam ▸ hc_gt, hparam ▸ hc_lt⟩

/-- Non-vacuity (`NeBot`) of the open lens neighbourhood filter at `(0, 0)` whenever
`0 < c₂ < c₁`. -/
theorem nhdsWithin_zero_lensRegion_neBot {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    (nhdsWithin (0, 0) (lensRegion c₂ c₁)).NeBot := by
  let c : ℝ := (c₂ + c₁) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hsub : circleSet c \ {(0, 0)} ⊆ lensRegion c₂ c₁ :=
    circleSet_diff_zero_subset_lensRegion hc₂ (by dsimp [c]; linarith) (by dsimp [c]; linarith)
  exact (nhdsWithin_zero_circleSet_diff_neBot hc_pos).mono (nhdsWithin_mono (0, 0) hsub)

/-- Non-vacuity (`NeBot`) of `nhdsWithin (0, 0) (omegaDomain R)` for `1 < R`. -/
theorem nhdsWithin_zero_omegaDomain_neBot {R : ℝ} (hR : 1 < R) :
    (nhdsWithin (0, 0) (omegaDomain R)).NeBot :=
  nhdsWithin_zero_lensRegion_neBot zero_lt_one hR

/-- Along any punctured circle `circleSet c \ {(0, 0)}` (`0 < c`), `adDisplacement x` converges to
`(0, c)` as `x → (0, 0)`. -/
theorem tendsto_adDisplacement_circleSet {c : ℝ} (hc : 0 < c) :
    Tendsto adDisplacement (nhdsWithin (0, 0) (circleSet c \ {(0, 0)})) (nhds (0, c)) := by
  have hcont : Continuous (circleDisplacement c) := by unfold circleDisplacement; fun_prop
  have hval : circleDisplacement c (0, 0) = (0, c) := by ext <;> simp [circleDisplacement_def]
  refine ((hval ▸ hcont.tendsto (0, 0)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (adDisplacement_eq_circleDisplacement hc.ne' hx).symm

/-- Along any punctured circle `circleSet c \ {(0, 0)}` (`0 < c`), `(adDisplacement x).2` converges
to `c` as `x → (0, 0)`. -/
theorem tendsto_adDisplacement_snd_circleSet {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ (adDisplacement x).2)
      (nhdsWithin (0, 0) (circleSet c \ {(0, 0)})) (nhds c) :=
  continuous_snd.continuousAt.tendsto.comp (tendsto_adDisplacement_circleSet hc)

/-- Circle-dependent origin limit `(adDisplacement x).2 → c` along `circleSet c \ {(0, 0)}` for any
`c ∈ [1, R]`. -/
theorem tendsto_adDisplacement_snd_circleSet_of_mem_Icc {R c : ℝ} (hc : c ∈ Set.Icc 1 R) :
    Tendsto (fun x ↦ (adDisplacement x).2)
      (nhdsWithin (0, 0) (circleSet c \ {(0, 0)})) (nhds c) :=
  tendsto_adDisplacement_snd_circleSet (zero_lt_one.trans_le hc.1)

private def circleSeq (c : ℝ) (n : ℕ) : ℝ × ℝ :=
  intersectPointPos c (c / ((n : ℝ) + 1))

private theorem circleSeq_spec {c : ℝ} (hc : 0 < c) :
    (∀ n, circleSeq c n ∈ circleSet c \ {(0, 0)}) ∧
      Tendsto (circleSeq c) atTop (nhds (0, 0)) ∧
      Tendsto (fun n ↦ adDisplacement (circleSeq c n)) atTop (nhds (0, c)) := by
  let a : ℕ → ℝ := fun n ↦ c / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hc (by positivity)
  have ha_lt : ∀ n, a n < 2 * c := fun n ↦ by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have ha_lim : Tendsto a atTop (nhds (0 : ℝ)) := by
    simpa [a] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_tend : Tendsto a atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_lim, Eventually.of_forall ha_pos⟩
  have hx_circ : ∀ n, circleSeq c n ∈ circleSet c \ {(0, 0)} := fun n ↦ by
    have hm := intersectPointPos_mem_circleSet_pos (ha_pos n) (ha_lt n)
    refine ⟨hm.1, fun h0 ↦ ?_⟩
    have h2 : (intersectPointPos c (a n)).2 = 0 := congrArg Prod.snd h0
    linarith [hm.2]
  have hx_lim : Tendsto (circleSeq c) atTop (nhds (0, 0)) :=
    (tendsto_intersectPointPos_nhdsWithin_zero hc).comp ha_tend
  have hx_nhds : Tendsto (circleSeq c) atTop (nhdsWithin (0, 0) (circleSet c \ {(0, 0)})) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall hx_circ⟩
  exact ⟨hx_circ, hx_lim, (tendsto_adDisplacement_circleSet hc).comp hx_nhds⟩

/-- Sequential witness in `omegaDomain R`: for every `c` with `1 < c < R`, there exists a sequence
in `omegaDomain R ∩ (circleSet c \ {(0, 0)})` converging to `(0, 0)` along which `adDisplacement`
converges to `(0, c)`. -/
theorem exists_seq_omegaDomain_tendsto_adDisplacement {R c : ℝ} (hc1 : 1 < c) (hcR : c < R) :
    ∃ x : ℕ → ℝ × ℝ,
      (∀ n, x n ∈ omegaDomain R ∧ x n ∈ circleSet c \ {(0, 0)}) ∧
        Tendsto x atTop (nhds (0, 0)) ∧
        Tendsto (fun n ↦ adDisplacement (x n)) atTop (nhds (0, c)) := by
  rcases circleSeq_spec (zero_lt_one.trans hc1) with ⟨hx_circ, hx_lim, hu_lim⟩
  have hsub : circleSet c \ {(0, 0)} ⊆ omegaDomain R :=
    circleSet_diff_zero_subset_lensRegion zero_lt_one hc1 hcR
  exact ⟨circleSeq c, fun n ↦ ⟨hsub (hx_circ n), hx_circ n⟩, hx_lim, hu_lim⟩

/-- Sequential witness in `closedLens 1 R \ {(0, 0)}`: for `1 < R` and every `c ∈ [1, R]`, there
exists a sequence in `(closedLens 1 R \ {(0, 0)}) ∩ (circleSet c \ {(0, 0)})` converging to `(0, 0)`
along which `adDisplacement` converges to `(0, c)`. -/
theorem exists_seq_closedLens_tendsto_adDisplacement {R c : ℝ}
    (hR : 1 < R) (hc : c ∈ Set.Icc 1 R) :
    ∃ x : ℕ → ℝ × ℝ,
      (∀ n, x n ∈ closedLens 1 R \ {(0, 0)} ∧ x n ∈ circleSet c \ {(0, 0)}) ∧
        Tendsto x atTop (nhds (0, 0)) ∧
        Tendsto (fun n ↦ adDisplacement (x n)) atTop (nhds (0, c)) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc.1
  rcases circleSeq_spec hc_pos with ⟨hx_circ, hx_lim, hu_lim⟩
  refine ⟨circleSeq c, fun n ↦ ⟨?_, hx_circ n⟩, hx_lim, hu_lim⟩
  rcases (mem_circleSet_iff_circleParam (hx_circ n).2 hc_pos).mp (hx_circ n).1 with ⟨hx₁, hp⟩
  exact (mem_closedLens_diff_zero_iff zero_lt_one hR).mpr
    ⟨hx₁, by rw [hp]; exact hc.1, by rw [hp]; exact hc.2⟩

/-- For `1 < R`, `(adDisplacement ·).2` has no limit at `(0, 0)` within `omegaDomain R`. -/
theorem not_exists_tendsto_adDisplacement_snd_omegaDomain {R : ℝ} (hR : 1 < R) :
    ¬ ∃ L : ℝ,
      Tendsto (fun x ↦ (adDisplacement x).2) (nhdsWithin (0, 0) (omegaDomain R)) (nhds L) := by
  rintro ⟨L, hL⟩
  let c₁ : ℝ := (2 + R) / 3
  let c₂ : ℝ := (1 + 2 * R) / 3
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; linarith
  have hsub₁ : circleSet c₁ \ {(0, 0)} ⊆ omegaDomain R :=
    circleSet_diff_zero_subset_lensRegion zero_lt_one (by dsimp [c₁]; linarith)
      (by dsimp [c₁]; linarith)
  have hsub₂ : circleSet c₂ \ {(0, 0)} ⊆ omegaDomain R :=
    circleSet_diff_zero_subset_lensRegion zero_lt_one (by dsimp [c₂]; linarith)
      (by dsimp [c₂]; linarith)
  have hne₁ : (nhdsWithin (0, 0) (circleSet c₁ \ {(0, 0)})).NeBot :=
    nhdsWithin_zero_circleSet_diff_neBot hc₁_pos
  have hne₂ : (nhdsWithin (0, 0) (circleSet c₂ \ {(0, 0)})).NeBot :=
    nhdsWithin_zero_circleSet_diff_neBot hc₂_pos
  have hL₁ : L = c₁ := tendsto_nhds_unique (hL.mono_left (nhdsWithin_mono (0, 0) hsub₁))
    (tendsto_adDisplacement_snd_circleSet hc₁_pos)
  have hL₂ : L = c₂ := tendsto_nhds_unique (hL.mono_left (nhdsWithin_mono (0, 0) hsub₂))
    (tendsto_adDisplacement_snd_circleSet hc₂_pos)
  have hne : c₁ ≠ c₂ := by dsimp [c₁, c₂]; linarith
  exact hne (hL₁.symm.trans hL₂)

/-- For `1 < R`, `adDisplacement` has no limit at `(0, 0)` within `omegaDomain R`. -/
theorem not_exists_tendsto_adDisplacement_omegaDomain {R : ℝ} (hR : 1 < R) :
    ¬ ∃ w : ℝ × ℝ, Tendsto adDisplacement (nhdsWithin (0, 0) (omegaDomain R)) (nhds w) := by
  rintro ⟨w, hw⟩
  exact not_exists_tendsto_adDisplacement_snd_omegaDomain hR
    ⟨w.2, continuous_snd.continuousAt.tendsto.comp hw⟩

/-- Algebraic `0 / 0` indeterminacy of the numerator `x₂² - x₁²` and denominator `2 x₁` of
`(adDisplacement x).2` at `x = (0, 0)`. -/
theorem adDisplacement_snd_origin_indeterminate :
    ((0, 0) : ℝ × ℝ).2 ^ 2 - ((0, 0) : ℝ × ℝ).1 ^ 2 = 0 ∧ 2 * ((0, 0) : ℝ × ℝ).1 = 0 := by
  simp

/-- For every `0 < c` and every sequence `x : ℕ → ℝ × ℝ` in `circleSet c \ {(0, 0)}` converging to
`(0, 0)`, `(adDisplacement (x n)).2` converges to `c`. -/
theorem tendsto_seq_circleSet_adDisplacement_snd {c : ℝ} (hc : 0 < c) {x : ℕ → ℝ × ℝ}
    (hx_mem : ∀ n, x n ∈ circleSet c \ {(0, 0)})
    (hx_lim : Tendsto x atTop (nhds (0, 0))) :
    Tendsto (fun n ↦ (adDisplacement (x n)).2) atTop (nhds c) := by
  have hx_nhds : Tendsto x atTop (nhdsWithin (0, 0) (circleSet c \ {(0, 0)})) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall hx_mem⟩
  exact (tendsto_adDisplacement_snd_circleSet hc).comp hx_nhds

/-- Sequential form of `(4.15)` (`\eqref{limu22}`): for every `c ∈ [1, R]` and every sequence
`x : ℕ → ℝ × ℝ` in `circleSet c \ {(0, 0)}` converging to `(0, 0)`, `(adDisplacement (x n)).2`
converges to `c`. -/
theorem tendsto_seq_circleSet_adDisplacement_snd_of_mem_Icc {R c : ℝ}
    (hc : c ∈ Set.Icc 1 R) {x : ℕ → ℝ × ℝ}
    (hx_mem : ∀ n, x n ∈ circleSet c \ {(0, 0)})
    (hx_lim : Tendsto x atTop (nhds (0, 0))) :
    Tendsto (fun n ↦ (adDisplacement (x n)).2) atTop (nhds c) :=
  tendsto_seq_circleSet_adDisplacement_snd (zero_lt_one.trans_le hc.1) hx_mem hx_lim

/-- Proposition 4.1: for `1 < R`, no single real value `L` serves as the
sequential limit of `(adDisplacement (x n)).2` as `x n → (0, 0)` across all circles
`c ∈ [1, R]`. -/
theorem not_exists_common_seq_limit_adDisplacement_snd {R : ℝ} (hR : 1 < R) :
    ¬ ∃ L : ℝ, ∀ c ∈ Set.Icc 1 R, ∀ x : ℕ → ℝ × ℝ,
      (∀ n, x n ∈ circleSet c \ {(0, 0)}) →
        Tendsto x atTop (nhds (0, 0)) →
        Tendsto (fun n ↦ (adDisplacement (x n)).2) atTop (nhds L) := by
  rintro ⟨L, hL⟩
  rcases circleSeq_spec zero_lt_one with ⟨hx₁, hlim₁, hu₁⟩
  rcases circleSeq_spec (zero_lt_one.trans hR) with ⟨hxR, hlimR, huR⟩
  have h1 : L = 1 := tendsto_nhds_unique
    (hL 1 ⟨le_rfl, hR.le⟩ (circleSeq 1) hx₁ hlim₁)
    (continuous_snd.continuousAt.tendsto.comp hu₁)
  have hR_eq : L = R := tendsto_nhds_unique
    (hL R ⟨hR.le, le_rfl⟩ (circleSeq R) hxR hlimR)
    (continuous_snd.continuousAt.tendsto.comp huR)
  exact hR.ne (h1.symm.trans hR_eq)

/-- Lower-branch limit `lim_{x → (0, 0), x ∈ circleSet c, x₂ < 0} f(x)` approaching `(0, 0)` along
the lower half of `circleSet c`. -/
def originLowerLimit (f : ℝ × ℝ → ℝ) (c : ℝ) : ℝ :=
  limUnder (nhdsWithin (0, 0) {x ∈ circleSet c | x.2 < 0}) f

theorem originLowerLimit_def (f : ℝ × ℝ → ℝ) (c : ℝ) :
    originLowerLimit f c = limUnder (nhdsWithin (0, 0) {x ∈ circleSet c | x.2 < 0}) f := by rfl

/-- Upper-branch limit `lim_{x → (0, 0), x ∈ circleSet c, 0 < x₂} f(x)` approaching `(0, 0)` along
the upper half of `circleSet c`. -/
def originUpperLimit (f : ℝ × ℝ → ℝ) (c : ℝ) : ℝ :=
  limUnder (nhdsWithin (0, 0) {x ∈ circleSet c | 0 < x.2}) f

theorem originUpperLimit_def (f : ℝ × ℝ → ℝ) (c : ℝ) :
    originUpperLimit f c = limUnder (nhdsWithin (0, 0) {x ∈ circleSet c | 0 < x.2}) f := by rfl

/-- Lower-branch `Tendsto` limit `(adDisplacement x).2 → c₁` along `{x ∈ circleSet c₁ | x₂ < 0}`
(`0 < c₁`). -/
theorem tendsto_adDisplacement_snd_circleSet_neg {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun x ↦ (adDisplacement x).2)
      (nhdsWithin (0, 0) {x ∈ circleSet c₁ | x.2 < 0}) (nhds c₁) := by
  refine (tendsto_adDisplacement_snd_circleSet hc₁).mono_left (nhdsWithin_mono (0, 0) ?_)
  rintro x ⟨hx_circ, hx_neg⟩
  refine ⟨hx_circ, ?_⟩
  rintro rfl
  exact lt_irrefl (0 : ℝ) hx_neg

/-- Upper-branch `Tendsto` limit `(adDisplacement x).2 → c₂` along `{x ∈ circleSet c₂ | 0 < x₂}`
(`0 < c₂`). -/
theorem tendsto_adDisplacement_snd_circleSet_pos {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (fun x ↦ (adDisplacement x).2)
      (nhdsWithin (0, 0) {x ∈ circleSet c₂ | 0 < x.2}) (nhds c₂) := by
  refine (tendsto_adDisplacement_snd_circleSet hc₂).mono_left (nhdsWithin_mono (0, 0) ?_)
  rintro x ⟨hx_circ, hx_pos⟩
  refine ⟨hx_circ, ?_⟩
  rintro rfl
  exact lt_irrefl (0 : ℝ) hx_pos

/-- Evaluation `L⁻(c₁) = c₁` of the lower-branch limit of `(adDisplacement ·).2` for `0 < c₁`. -/
theorem originLowerLimit_adDisplacement_snd {c₁ : ℝ} (hc₁ : 0 < c₁) :
    originLowerLimit (fun x ↦ (adDisplacement x).2) c₁ = c₁ := by
  have hne : (nhdsWithin (0, 0) {x ∈ circleSet c₁ | x.2 < 0}).NeBot :=
    nhdsWithin_zero_circleSet_neg_neBot hc₁
  exact (tendsto_adDisplacement_snd_circleSet_neg hc₁).limUnder_eq

/-- Evaluation `L⁺(c₂) = c₂` of the upper-branch limit of `(adDisplacement ·).2` for `0 < c₂`. -/
theorem originUpperLimit_adDisplacement_snd {c₂ : ℝ} (hc₂ : 0 < c₂) :
    originUpperLimit (fun x ↦ (adDisplacement x).2) c₂ = c₂ := by
  have hne : (nhdsWithin (0, 0) {x ∈ circleSet c₂ | 0 < x.2}).NeBot :=
    nhdsWithin_zero_circleSet_pos_neBot hc₂
  exact (tendsto_adDisplacement_snd_circleSet_pos hc₂).limUnder_eq

/-- Ambiguous origin jump formula `[u₂] = L⁻(c₁) - L⁺(c₂) = c₁ - c₂` between the lower branch of
`circleSet c₁` and the upper branch of `circleSet c₂` (`0 < c₁`, `0 < c₂`). -/
theorem adDisplacement_origin_jump {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    originLowerLimit (fun x ↦ (adDisplacement x).2) c₁ -
      originUpperLimit (fun x ↦ (adDisplacement x).2) c₂ = c₁ - c₂ := by
  rw [originLowerLimit_adDisplacement_snd hc₁, originUpperLimit_adDisplacement_snd hc₂]

/-- Along any single positive circle `c₁ = c₂ = c`, the upper-to-lower branch jump vanishes. -/
theorem adDisplacement_origin_jump_self {c : ℝ} (hc : 0 < c) :
    originLowerLimit (fun x ↦ (adDisplacement x).2) c -
      originUpperLimit (fun x ↦ (adDisplacement x).2) c = 0 := by
  rw [adDisplacement_origin_jump hc hc, sub_self]

/-- Between any two distinct positive circles `c₁ ≠ c₂`, the branch jump `L⁻(c₁) - L⁺(c₂)` is
nonzero. -/
theorem adDisplacement_origin_jump_ne_zero {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hne : c₁ ≠ c₂) :
    originLowerLimit (fun x ↦ (adDisplacement x).2) c₁ -
      originUpperLimit (fun x ↦ (adDisplacement x).2) c₂ ≠ 0 := by
  rw [adDisplacement_origin_jump hc₁ hc₂]; exact sub_ne_zero.mpr hne

/-! ### 5. Origin-Based Polar Strain and Circlewise Isochoricity -/

/-- Origin-based radial displacement component
`u_r(r, θ) = u₁(r cos θ, r sin θ) cos θ + u₂(r cos θ, r sin θ) sin θ`. -/
def polarDispR (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) : ℝ :=
  (u (r * Real.cos θ, r * Real.sin θ)).1 * Real.cos θ +
    (u (r * Real.cos θ, r * Real.sin θ)).2 * Real.sin θ

theorem polarDispR_def (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) :
    polarDispR u r θ =
      (u (r * Real.cos θ, r * Real.sin θ)).1 * Real.cos θ +
        (u (r * Real.cos θ, r * Real.sin θ)).2 * Real.sin θ := by rfl

/-- Origin-based transverse displacement component
`u_θ(r, θ) = -u₁(r cos θ, r sin θ) sin θ + u₂(r cos θ, r sin θ) cos θ`. -/
def polarDispTheta (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) : ℝ :=
  -(u (r * Real.cos θ, r * Real.sin θ)).1 * Real.sin θ +
    (u (r * Real.cos θ, r * Real.sin θ)).2 * Real.cos θ

theorem polarDispTheta_def (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) :
    polarDispTheta u r θ =
      -(u (r * Real.cos θ, r * Real.sin θ)).1 * Real.sin θ +
        (u (r * Real.cos θ, r * Real.sin θ)).2 * Real.cos θ := by rfl

/-- Radial linear strain component `e_{rr}(r, θ) = ∂_r u_r(r, θ)` in origin-based polar
coordinates. -/
def polarStrainRR (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) : ℝ := deriv (fun ρ ↦ polarDispR u ρ θ) r

theorem polarStrainRR_def (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) :
    polarStrainRR u r θ = deriv (fun ρ ↦ polarDispR u ρ θ) r := by rfl

/-- Circumferential linear strain component `e_{θθ}(r, θ) = r⁻¹ (∂_θ u_θ(r, θ) + u_r(r, θ))` in
origin-based polar coordinates. -/
def polarStrainThetaTheta (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) : ℝ :=
  r⁻¹ * (deriv (fun φ ↦ polarDispTheta u r φ) θ + polarDispR u r θ)

theorem polarStrainThetaTheta_def (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) :
    polarStrainThetaTheta u r θ =
      r⁻¹ * (deriv (fun φ ↦ polarDispTheta u r φ) θ + polarDispR u r θ) := by rfl

/-- Shear linear strain component
`e_{rθ}(r, θ) = (1 / 2) (∂_r u_θ(r, θ) - r⁻¹ u_θ(r, θ) + r⁻¹ ∂_θ u_r(r, θ))` in origin-based polar
coordinates. -/
def polarStrainRTheta (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) : ℝ :=
  (1 / 2) * (deriv (fun ρ ↦ polarDispTheta u ρ θ) r - r⁻¹ * polarDispTheta u r θ +
    r⁻¹ * deriv (fun φ ↦ polarDispR u r φ) θ)

theorem polarStrainRTheta_def (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) :
    polarStrainRTheta u r θ =
      (1 / 2) * (deriv (fun ρ ↦ polarDispTheta u ρ θ) r - r⁻¹ * polarDispTheta u r θ +
        r⁻¹ * deriv (fun φ ↦ polarDispR u r φ) θ) := by rfl

/-- Polar volumetric dilatation `∂_r u_r + u_r / r + r⁻¹ ∂_θ u_θ`. -/
def polarDilatation (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun ρ ↦ polarDispR u ρ θ) r + polarDispR u r θ / r +
    r⁻¹ * deriv (fun φ ↦ polarDispTheta u r φ) θ

theorem polarDilatation_def (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) :
    polarDilatation u r θ =
      deriv (fun ρ ↦ polarDispR u ρ θ) r + polarDispR u r θ / r +
        r⁻¹ * deriv (fun φ ↦ polarDispTheta u r φ) θ := by rfl

/-- Polar dilatation equals the trace `e_{rr} + e_{θθ}` of the polar strain components. -/
theorem polarDilatation_eq_add_polarStrain (u : ℝ × ℝ → ℝ × ℝ) (r θ : ℝ) :
    polarDilatation u r θ = polarStrainRR u r θ + polarStrainThetaTheta u r θ := by
  rw [polarDilatation_def, polarStrainRR_def, polarStrainThetaTheta_def, div_eq_inv_mul]; ring

/-- Origin-based radial component `u_r(r, θ) = c sin θ` of `circleDisplacement c`. -/
@[simp, grind =] theorem polarDispR_circleDisplacement (c r θ : ℝ) :
    polarDispR (circleDisplacement c) r θ = c * Real.sin θ := by
  rw [polarDispR_def, circleDisplacement_fst, circleDisplacement_snd]; ring

/-- Origin-based transverse component `u_θ(r, θ) = -r + c cos θ` of `circleDisplacement c`. -/
@[simp, grind =] theorem polarDispTheta_circleDisplacement (c r θ : ℝ) :
    polarDispTheta (circleDisplacement c) r θ = -r + c * Real.cos θ := by
  rw [polarDispTheta_def, circleDisplacement_fst, circleDisplacement_snd]
  linear_combination -r * Real.cos_sq_add_sin_sq θ

/-- Along `circleSet c \ {(0, 0)}` (`0 < c`), the origin-based polar components of
`adDisplacement` at `(polarRadius x, polarAngle x)` equal `(c sin θ, -r + c cos θ)`. -/
theorem polarDisp_adDisplacement_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    polarDispR adDisplacement (polarRadius x) (polarAngle x) = c * Real.sin (polarAngle x) ∧
      polarDispTheta adDisplacement (polarRadius x) (polarAngle x) =
        -polarRadius x + c * Real.cos (polarAngle x) := by
  have hx₁ : 0 < x.1 := ((mem_circleSet_iff_circleParam hx.2 hc).mp hx.1).1
  have hpt : (polarRadius x * Real.cos (polarAngle x),
      polarRadius x * Real.sin (polarAngle x)) = x :=
    Prod.ext (polarRadius_mul_cos_polarAngle hx₁) (polarRadius_mul_sin_polarAngle hx₁)
  have had : adDisplacement (polarRadius x * Real.cos (polarAngle x),
      polarRadius x * Real.sin (polarAngle x)) =
      circleDisplacement c (polarRadius x * Real.cos (polarAngle x),
        polarRadius x * Real.sin (polarAngle x)) := by
    rw [hpt]; exact adDisplacement_eq_circleDisplacement hc.ne' hx
  rw [polarDispR_def, polarDispTheta_def, had, ← polarDispR_def, ← polarDispTheta_def,
    polarDispR_circleDisplacement, polarDispTheta_circleDisplacement]
  exact ⟨rfl, rfl⟩

/-- Vanishing radial polar strain `e_{rr} = 0` of `circleDisplacement c` for fixed `c`. -/
@[simp, grind =] theorem polarStrainRR_circleDisplacement (c r θ : ℝ) :
    polarStrainRR (circleDisplacement c) r θ = 0 := by
  rw [polarStrainRR_def]; simp only [polarDispR_circleDisplacement, deriv_const]

/-- Vanishing circumferential polar strain `e_{θθ} = 0` of `circleDisplacement c` for `r ≠ 0` and
fixed `c`. -/
theorem polarStrainThetaTheta_circleDisplacement (c : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarStrainThetaTheta (circleDisplacement c) r θ = 0 := by
  have hd : HasDerivAt (fun φ ↦ -r + c * Real.cos φ) (0 + c * (-Real.sin θ)) θ :=
    (hasDerivAt_const θ (-r)).add ((Real.hasDerivAt_cos θ).const_mul c)
  rw [polarStrainThetaTheta_def]
  simp only [polarDispTheta_circleDisplacement, polarDispR_circleDisplacement, hd.deriv]
  rw [inv_mul_eq_div, div_eq_iff hr]
  ring

/-- Vanishing shear polar strain `e_{rθ} = 0` of `circleDisplacement c` for `r ≠ 0` and fixed
`c`. -/
theorem polarStrainRTheta_circleDisplacement (c : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarStrainRTheta (circleDisplacement c) r θ = 0 := by
  have hdr : HasDerivAt (fun ρ ↦ -ρ + c * Real.cos θ) (-1 + 0) r :=
    (hasDerivAt_id r).neg.add (hasDerivAt_const r (c * Real.cos θ))
  have hdθ : HasDerivAt (fun φ ↦ c * Real.sin φ) (c * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul c
  rw [polarStrainRTheta_def]
  simp only [polarDispTheta_circleDisplacement, polarDispR_circleDisplacement, hdr.deriv, hdθ.deriv]
  field_simp [hr]; ring

/-- Circlewise isochoricity: the polar dilatation `∂_r u_r + u_r / r + r⁻¹ ∂_θ u_θ` of
`circleDisplacement c` vanishes for `r ≠ 0`. -/
theorem polarDilatation_circleDisplacement (c : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarDilatation (circleDisplacement c) r θ = 0 := by
  rw [polarDilatation_eq_add_polarStrain, polarStrainRR_circleDisplacement,
    polarStrainThetaTheta_circleDisplacement c hr θ, add_zero]

/-- Combined vanishing of all polar strain components and polar dilatation of
`circleDisplacement c` for `r ≠ 0`. -/
theorem polarStrain_and_dilatation_circleDisplacement (c : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarStrainRR (circleDisplacement c) r θ = 0 ∧
      polarStrainThetaTheta (circleDisplacement c) r θ = 0 ∧
      polarStrainRTheta (circleDisplacement c) r θ = 0 ∧
      polarDilatation (circleDisplacement c) r θ = 0 :=
  ⟨polarStrainRR_circleDisplacement c r θ, polarStrainThetaTheta_circleDisplacement c hr θ,
    polarStrainRTheta_circleDisplacement c hr θ, polarDilatation_circleDisplacement c hr θ⟩

/-! ### 6. Impossibility of Homogeneous Isotropic Elastostatic Equilibrium -/

/-- All second partial derivatives of `(adDisplacement ·).1` vanish. -/
@[simp] theorem partialDeriv₂nd_fst_adDisplacement (α β : Fin 2) (x : ℝ × ℝ) :
    partialDeriv₂nd α β (Prod.fst ∘ adDisplacement) x = 0 := by
  rw [partialDeriv₂nd_def]
  fin_cases α
  · simp [show partialDeriv 0 (Prod.fst ∘ adDisplacement) = fun _ ↦ (0 : ℝ) from
      funext partialDeriv_zero_fst_adDisplacement]
  · simp [show partialDeriv 1 (Prod.fst ∘ adDisplacement) = fun _ ↦ (1 : ℝ) from
      funext partialDeriv_one_fst_adDisplacement]

/-- Pure second partial derivative `u_{2,11}(x) = x₂² / x₁³` of `adDisplacement` for `x₁ ≠ 0`. -/
theorem partialDeriv₂nd_zero_zero_snd_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv₂nd 0 0 (Prod.snd ∘ adDisplacement) x = x.2 ^ 2 / x.1 ^ 3 := by
  have hev : partialDeriv 0 (Prod.snd ∘ adDisplacement) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ -(y.1 ^ 2 + y.2 ^ 2) / (2 * y.1 ^ 2) := by
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx₁] with y hy
    exact partialDeriv_zero_snd_adDisplacement hy
  have hf : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ -(y.1 ^ 2 + y.2 ^ 2)) x :=
    ((differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)).neg
  have hg : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * y.1 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).const_mul 2
  rw [partialDeriv₂nd_def, partialDeriv_congr_of_eventuallyEq hev 0,
    partialDeriv_div hf hg (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx₁)) 0, partialDeriv_neg,
    partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
      (differentiable_snd.differentiableAt.fun_pow 2) 0,
    partialDeriv_const_mul 0 2 (fun y : ℝ × ℝ ↦ y.1 ^ 2) x,
    partialDeriv_pow differentiable_fst.differentiableAt 2 0,
    partialDeriv_pow differentiable_snd.differentiableAt 2 0,
    partialDeriv_zero_fst, partialDeriv_zero_snd]
  field_simp [hx₁]; ring

/-- Mixed second partial derivative `u_{2,12}(x) = -x₂ / x₁²` of `adDisplacement` for `x₁ ≠ 0`. -/
theorem partialDeriv₂nd_zero_one_snd_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv₂nd 0 1 (Prod.snd ∘ adDisplacement) x = -x.2 / x.1 ^ 2 := by
  have hev : partialDeriv 0 (Prod.snd ∘ adDisplacement) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ -(y.1 ^ 2 + y.2 ^ 2) / (2 * y.1 ^ 2) := by
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx₁] with y hy
    exact partialDeriv_zero_snd_adDisplacement hy
  have hf : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ -(y.1 ^ 2 + y.2 ^ 2)) x :=
    ((differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)).neg
  have hg : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 2 * y.1 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).const_mul 2
  rw [partialDeriv₂nd_def, partialDeriv_congr_of_eventuallyEq hev 1,
    partialDeriv_div hf hg (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx₁)) 1, partialDeriv_neg,
    partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
      (differentiable_snd.differentiableAt.fun_pow 2) 1,
    partialDeriv_const_mul 1 2 (fun y : ℝ × ℝ ↦ y.1 ^ 2) x,
    partialDeriv_pow differentiable_fst.differentiableAt 2 1,
    partialDeriv_pow differentiable_snd.differentiableAt 2 1,
    partialDeriv_one_fst, partialDeriv_one_snd]
  field_simp [hx₁]; ring

/-- Mixed second partial derivative `u_{2,21}(x) = -x₂ / x₁²` of `adDisplacement` for `x₁ ≠ 0`. -/
theorem partialDeriv₂nd_one_zero_snd_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv₂nd 1 0 (Prod.snd ∘ adDisplacement) x = -x.2 / x.1 ^ 2 := by
  have hcd : ContDiffAt ℝ 2 (Prod.snd ∘ adDisplacement) x := by
    simpa only [vecComp_one] using
      contDiffAt_vecComp_comp (contDiffAt_adDisplacement (n := 2) hx₁) 1
  rw [← partialDeriv₂nd_comm hcd, partialDeriv₂nd_zero_one_snd_adDisplacement hx₁]

/-- Pure second partial derivative `u_{2,22}(x) = 1 / x₁` of `adDisplacement` for `x₁ ≠ 0`. -/
theorem partialDeriv₂nd_one_one_snd_adDisplacement {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    partialDeriv₂nd 1 1 (Prod.snd ∘ adDisplacement) x = 1 / x.1 := by
  have hev : partialDeriv 1 (Prod.snd ∘ adDisplacement) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ y.2 / y.1 := by
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx₁] with y hy
    exact partialDeriv_one_snd_adDisplacement hy
  rw [partialDeriv₂nd_def, partialDeriv_congr_of_eventuallyEq hev 1,
    partialDeriv_div differentiable_snd.differentiableAt differentiable_fst.differentiableAt hx₁ 1,
    partialDeriv_one_snd, partialDeriv_one_fst]
  field_simp [hx₁]; ring

/-- Horizontal component (`α = 0`) of `homogNavierOperator lam₀ mu₀ adDisplacement x` for `x₁ ≠ 0`:
`-(λ₀ + μ₀) x₂ / x₁²`. -/
theorem homogNavierOperator_adDisplacement_zero (lam₀ mu₀ : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    homogNavierOperator lam₀ mu₀ adDisplacement x 0 = -(lam₀ + mu₀) * x.2 / x.1 ^ 2 := by
  simp only [homogNavierOperator_def, vecComp_zero, partialDeriv₂nd_fst_adDisplacement,
    partialDeriv₂nd_one_zero_snd_adDisplacement hx₁]
  ring

/-- Vertical component (`α = 1`) of `homogNavierOperator lam₀ mu₀ adDisplacement x` for `x₁ ≠ 0`:
`(μ₀ (x₁² + x₂²) + (λ₀ + μ₀) x₁²) / x₁³`. -/
theorem homogNavierOperator_adDisplacement_one (lam₀ mu₀ : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    homogNavierOperator lam₀ mu₀ adDisplacement x 1 =
      (mu₀ * (x.1 ^ 2 + x.2 ^ 2) + (lam₀ + mu₀) * x.1 ^ 2) / x.1 ^ 3 := by
  rw [homogNavierOperator_def, vecComp_one, partialDeriv₂nd_zero_zero_snd_adDisplacement hx₁,
    partialDeriv₂nd_one_one_snd_adDisplacement hx₁, partialDeriv₂nd_fst_adDisplacement]
  field_simp [hx₁]; ring

/-- On any nonempty open subset `U ⊆ {x : ℝ × ℝ | x.1 ≠ 0}`, `adDisplacement` satisfies the
homogeneous isotropic Navier equations everywhere on `U` if and only if `λ₀ = 0` and `μ₀ = 0`. -/
theorem homogNavierOperator_adDisplacement_eq_zero_iff {lam₀ mu₀ : ℝ} {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ {x : ℝ × ℝ | x.1 ≠ 0}) :
    (∀ x ∈ U, ∀ α : Fin 2, homogNavierOperator lam₀ mu₀ adDisplacement x α = 0) ↔
      lam₀ = 0 ∧ mu₀ = 0 := by
  constructor
  · intro hnav
    rcases hU_ne with ⟨x₀, hx₀⟩
    rcases Metric.isOpen_iff.mp hU_open x₀ hx₀ with ⟨ε, hε, hball⟩
    have hy_ex : ∃ y ∈ U, y.2 ≠ 0 := by
      by_cases hx₀₂ : x₀.2 = 0
      · refine ⟨(x₀.1, ε / 2), hball ?_, by positivity⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        simp only [dist_self, Real.dist_eq, hx₀₂, sub_zero, abs_of_pos (half_pos hε)]
        exact ⟨hε, half_lt_self hε⟩
      · exact ⟨x₀, hx₀, hx₀₂⟩
    rcases hy_ex with ⟨y, hyU, hy₂⟩
    have hy₁ : y.1 ≠ 0 := hU_sub hyU
    have h0 := hnav y hyU 0
    rw [homogNavierOperator_adDisplacement_zero lam₀ mu₀ hy₁, div_eq_zero_iff] at h0
    have hsum : lam₀ + mu₀ = 0 := by
      rcases h0 with hnum | hden
      · exact (mul_eq_zero.mp hnum).elim (fun hneg ↦ by linarith) fun hz ↦ (hy₂ hz).elim
      · exact (pow_ne_zero 2 hy₁ hden).elim
    have h1 := hnav y hyU 1
    rw [homogNavierOperator_adDisplacement_one lam₀ mu₀ hy₁, hsum, zero_mul, add_zero,
      div_eq_zero_iff] at h1
    have hmu : mu₀ = 0 := by
      rcases h1 with hnum | hden
      · have hsq_pos : 0 < y.1 ^ 2 + y.2 ^ 2 :=
          add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy₁) (sq_nonneg y.2)
        exact (mul_eq_zero.mp hnum).resolve_right hsq_pos.ne'
      · exact (pow_ne_zero 3 hy₁ hden).elim
    exact ⟨by linarith, hmu⟩
  · rintro ⟨rfl, rfl⟩ x _ α
    simp [homogNavierOperator_def]

/-- On `omegaDomain R` (`1 < R`), `adDisplacement` satisfies the homogeneous Navier equations if
and only if `λ₀ = 0` and `μ₀ = 0`. -/
theorem homogNavierOperator_adDisplacement_omegaDomain_iff {lam₀ mu₀ R : ℝ} (hR : 1 < R) :
    (∀ x ∈ omegaDomain R, ∀ α : Fin 2, homogNavierOperator lam₀ mu₀ adDisplacement x α = 0) ↔
      lam₀ = 0 ∧ mu₀ = 0 :=
  homogNavierOperator_adDisplacement_eq_zero_iff (isOpen_lensRegion 1 R)
    (lensRegion_nonempty zero_lt_one hR)
    fun _ hx ↦ (fst_pos_of_mem_lensRegion zero_lt_one hR hx).ne'

/-- On any nonempty open subset `U ⊆ {x : ℝ × ℝ | x.1 ≠ 0}`, the homogeneous isotropic stress
tensor generated by `adDisplacement` is in zero-body-force equilibrium if and only if
`λ₀ = 0 ∧ μ₀ = 0`. -/
theorem isInEquilibrium_homog_adDisplacement_iff {lam₀ mu₀ : ℝ} {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ {x : ℝ × ℝ | x.1 ≠ 0}) :
    IsInEquilibrium
        (isotropicDisplacementStress (fun _ ↦ lam₀) (fun _ ↦ mu₀) adDisplacement) U ↔
      lam₀ = 0 ∧ mu₀ = 0 := by
  rw [isInEquilibrium_homog_isotropicDisplacementStress_iff lam₀ mu₀ hU_open
    (contDiffOn_adDisplacement.mono hU_sub)]
  exact homogNavierOperator_adDisplacement_eq_zero_iff hU_open hU_ne hU_sub

/-- On `omegaDomain R` (`1 < R`), the homogeneous isotropic stress tensor generated by
`adDisplacement` is in zero-body-force equilibrium if and only if `λ₀ = 0 ∧ μ₀ = 0`. -/
theorem isInEquilibrium_homog_adDisplacement_omegaDomain_iff {lam₀ mu₀ R : ℝ} (hR : 1 < R) :
    IsInEquilibrium
        (isotropicDisplacementStress (fun _ ↦ lam₀) (fun _ ↦ mu₀) adDisplacement)
        (omegaDomain R) ↔
      lam₀ = 0 ∧ mu₀ = 0 :=
  isInEquilibrium_homog_adDisplacement_iff (isOpen_lensRegion 1 R)
    (lensRegion_nonempty zero_lt_one hR)
    fun _ hx ↦ (fst_pos_of_mem_lensRegion zero_lt_one hR hx).ne'

/-- No nontrivial homogeneous isotropic elastic body (`λ₀ ≠ 0 ∨ μ₀ ≠ 0`) admits `adDisplacement` in
zero-body-force equilibrium on `omegaDomain R` (`1 < R`). -/
theorem not_isInEquilibrium_homog_adDisplacement_of_nontrivial {lam₀ mu₀ R : ℝ}
    (hR : 1 < R) (hne : lam₀ ≠ 0 ∨ mu₀ ≠ 0) :
    ¬ IsInEquilibrium
        (isotropicDisplacementStress (fun _ ↦ lam₀) (fun _ ↦ mu₀) adDisplacement)
        (omegaDomain R) := by
  rw [isInEquilibrium_homog_adDisplacement_omegaDomain_iff hR]
  rintro ⟨rfl, rfl⟩
  rcases hne with h | h <;> exact h rfl

/-- No strongly elliptic homogeneous isotropic elastic body admits `adDisplacement` in
zero-body-force equilibrium on `omegaDomain R` (`1 < R`). -/
theorem not_isInEquilibrium_homog_adDisplacement_of_stronglyElliptic {lam₀ mu₀ R : ℝ}
    (hR : 1 < R)
    (hse : IsStronglyEllipticOn (fun _ ↦ lam₀) (fun _ ↦ mu₀) (omegaDomain R)) :
    ¬ IsInEquilibrium
        (isotropicDisplacementStress (fun _ ↦ lam₀) (fun _ ↦ mu₀) adDisplacement)
        (omegaDomain R) := by
  rcases lensRegion_nonempty zero_lt_one hR with ⟨x₀, hx₀⟩
  have hpos : 0 < mu₀ * (lam₀ + 2 * mu₀) :=
    (isStronglyEllipticAt_iff _ _ _).mp ((isStronglyEllipticOn_iff _ _ _).mp hse x₀ hx₀)
  have hmu : mu₀ ≠ 0 := fun h ↦ by simp [h] at hpos
  exact not_isInEquilibrium_homog_adDisplacement_of_nontrivial hR (Or.inr hmu)

end Papers.arxiv_2409_07954

end
