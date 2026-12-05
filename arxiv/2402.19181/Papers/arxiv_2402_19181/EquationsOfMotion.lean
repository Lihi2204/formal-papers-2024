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

public import Papers.arxiv_2402_19181.AutonomousLimit
public import Papers.arxiv_2402_19181.HillVariationOrbit

import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_2402_19181.HillVariationAsymptotics

/-!
# Equations of Motion and Autonomous Limit of the HR4BP

This module formalizes the rotating-frame primary relative position vectors, effective potential,
Euclidean potential gradient, equations of motion, `m → 0` CR3BP reduction, and positive-`m`
equilibrium solutions of the Hill Restricted Four-Body Problem (`arXiv:2402.19181`).

## Main declarations

- **Primary relative vectors**: `hr4bpPrimaryVec1`, `hr4bpPrimaryVec2`, `hr4bpPrimaryVec1_zero_m`,
  `hr4bpPrimaryVec2_zero_m`, `tendsto_hr4bpPrimaryVec1_zero`, `tendsto_hr4bpPrimaryVec2_zero`.
- **Effective potential and gradient**: `hr4bpPotential`, `hr4bpPotential_zero_m`,
  `tendsto_hr4bpPotential_zero`, `hr4bpGradPotential`, `hr4bpGradPotential_zero_m`,
  `tendsto_hr4bpGradPotential_zero`, `hasFDerivAt_hr4bpPotential`.
- **Acceleration, vector field, and trajectories**: `hr4bpAccel`, `hr4bpAccel_zero_m`,
  `tendsto_hr4bpAccel_zero`, `hr4bpVectorField`, `IsHr4bpSolution`, `isHr4bpSolution_zero_m_iff`,
  `eventually_isHr4bpSolution_zero_half_mu`, `exists_pos_m_isHr4bpSolution`.

## Source correspondence

- `2_1_H4EM.tex`: `\label{eqn:EOMS1}`, CR3BP reduction as `m → 0` (line 97).
- `A1_HEOM.tex`: `\label{eqn:EOMD2Vr}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### 1. Primary Relative Position Vectors -/

/-- Relative position vector $\bm{R}_{1-\mu} = \bm{r} + \mu(\hat{\bm{\imath}}_m + \bar{\bm{\rho}})$
from primary $P_1$ of mass $1 - \mu$ to the test body $P_3$ in the rotating $\mathcal{B}$-frame. -/
def hr4bpPrimaryVec1 (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  r + μ • (iHat + hillVariationOrbit τ m)

lemma hr4bpPrimaryVec1_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ m τ r = r + μ • (iHat + hillVariationOrbit τ m) := by rfl
@[simp] lemma hr4bpPrimaryVec1_apply_zero (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ m τ r 0 = r 0 + μ * (1 + hillVariationOrbit τ m 0) := by
  simp only [hr4bpPrimaryVec1_def, PiLp.add_apply, PiLp.smul_apply, iHat_apply_zero, smul_eq_mul]
@[simp] lemma hr4bpPrimaryVec1_apply_one (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ m τ r 1 = r 1 + μ * hillVariationOrbit τ m 1 := by simp [hr4bpPrimaryVec1]
@[simp] lemma hr4bpPrimaryVec1_apply_two (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ m τ r 2 = r 2 := by simp [hr4bpPrimaryVec1]

/-- At $m = 0$, the HR4BP primary vector $\bm{R}_{1 - \mu}$ reduces to `cr3bpPrimaryVec1`. -/
@[simp] theorem hr4bpPrimaryVec1_zero_m (μ τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ 0 τ r = cr3bpPrimaryVec1 μ r := by
  simp [hr4bpPrimaryVec1_def, cr3bpPrimaryVec1_def]

/-- Relative position vector $\bm{R}_\mu = \bm{r} - (1-\mu)(\hat{\bm{\imath}}_m + \bar{\bm{\rho}})$
from primary $P_2$ of mass $\mu$ to the test body $P_3$ in the rotating $\mathcal{B}$-frame. -/
def hr4bpPrimaryVec2 (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  r - (1 - μ) • (iHat + hillVariationOrbit τ m)

lemma hr4bpPrimaryVec2_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec2 μ m τ r = r - (1 - μ) • (iHat + hillVariationOrbit τ m) := by rfl
@[simp] lemma hr4bpPrimaryVec2_apply_zero (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec2 μ m τ r 0 = r 0 - (1 - μ) * (1 + hillVariationOrbit τ m 0) := by
  simp only [hr4bpPrimaryVec2_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    iHat_apply_zero, smul_eq_mul]
@[simp] lemma hr4bpPrimaryVec2_apply_one (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec2 μ m τ r 1 = r 1 - (1 - μ) * hillVariationOrbit τ m 1 := by
  simp [hr4bpPrimaryVec2]
@[simp] lemma hr4bpPrimaryVec2_apply_two (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec2 μ m τ r 2 = r 2 := by simp [hr4bpPrimaryVec2]

/-- At $m = 0$, the HR4BP primary vector $\bm{R}_\mu$ reduces to `cr3bpPrimaryVec2`. -/
@[simp] theorem hr4bpPrimaryVec2_zero_m (μ τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec2 μ 0 τ r = cr3bpPrimaryVec2 μ r := by
  simp [hr4bpPrimaryVec2_def, cr3bpPrimaryVec2_def]

/-- Instantaneous primary displacement $\bm{R}_{1-\mu} - \bm{R}_\mu =
\hat{\bm{\imath}}_m + \bar{\bm{\rho}}(\tau, m)$. -/
@[simp] theorem hr4bpPrimaryVec1_sub_hr4bpPrimaryVec2 (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ m τ r - hr4bpPrimaryVec2 μ m τ r = iHat + hillVariationOrbit τ m := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.add_apply, hr4bpPrimaryVec1_apply_zero,
      hr4bpPrimaryVec2_apply_zero, iHat_apply_zero]; ring
  · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.add_apply, hr4bpPrimaryVec1_apply_one,
      hr4bpPrimaryVec2_apply_one, iHat_apply_one]; ring
  · simp

/-! ### 2. Effective Potential, Gradient, Acceleration, and Solutions -/

/-- Effective potential $V$ of the HR4BP in the rotating $\mathcal{B}$-frame, formulated with the
smooth mass-scale ratio `hvoMassScaleRatio m` so that $m = 0$ evaluates cleanly without division by
$a_0(0)^3 = 0$. -/
def hr4bpPotential (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (r 0 ^ 2 + r 1 ^ 2) -
    (1 / 2 : ℝ) * m ^ 2 * r 2 ^ 2 +
    (3 / 4 : ℝ) * m ^ 2 *
      ((r 0 ^ 2 - r 1 ^ 2) * Real.cos (2 * τ) - 2 * r 0 * r 1 * Real.sin (2 * τ)) +
    hvoMassScaleRatio m * ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ + μ / ‖hr4bpPrimaryVec2 μ m τ r‖)

lemma hr4bpPotential_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPotential μ m τ r =
      (1 / 2 : ℝ) * (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (r 0 ^ 2 + r 1 ^ 2) -
        (1 / 2 : ℝ) * m ^ 2 * r 2 ^ 2 +
        (3 / 4 : ℝ) * m ^ 2 *
          ((r 0 ^ 2 - r 1 ^ 2) * Real.cos (2 * τ) - 2 * r 0 * r 1 * Real.sin (2 * τ)) +
        hvoMassScaleRatio m *
          ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ + μ / ‖hr4bpPrimaryVec2 μ m τ r‖) := by rfl

/-- For $0 < m < 3$, `hr4bpPotential` equals the literal $m^2 / a_0(m)^3$ effective potential
formula. -/
theorem hr4bpPotential_eq_div_hvoScaleA0_cube {μ m τ : ℝ} (hm0 : 0 < m) (hm3 : m < 3)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPotential μ m τ r =
      (1 / 2 : ℝ) * (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (r 0 ^ 2 + r 1 ^ 2) -
        (1 / 2 : ℝ) * m ^ 2 * r 2 ^ 2 +
        (3 / 4 : ℝ) * m ^ 2 *
          ((r 0 ^ 2 - r 1 ^ 2) * Real.cos (2 * τ) - 2 * r 0 * r 1 * Real.sin (2 * τ)) +
        (m ^ 2 / (hvoScaleA0 m) ^ 3) *
          ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ + μ / ‖hr4bpPrimaryVec2 μ m τ r‖) := by
  rw [hr4bpPotential_def, div_hvoScaleA0_cube_eq_hvoMassScaleRatio hm0 hm3]

/-- At $m = 0$, the HR4BP effective potential reduces identically to `cr3bpPotential`. -/
@[simp] theorem hr4bpPotential_zero_m (μ τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPotential μ 0 τ r = cr3bpPotential μ r := by
  simp only [hr4bpPotential_def, cr3bpPotential_def, hr4bpPrimaryVec1_zero_m,
    hr4bpPrimaryVec2_zero_m, hvoMassScaleRatio_zero]; ring

/-- Away from the two CR3BP primaries, `hr4bpPotential μ m τ r` converges to `cr3bpPotential μ r`
as $m \to 0$. -/
theorem tendsto_hr4bpPotential_zero_m {μ τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h1 : cr3bpPrimaryVec1 μ r ≠ 0) (h2 : cr3bpPrimaryVec2 μ r ≠ 0) :
    Filter.Tendsto (fun m ↦ hr4bpPotential μ m τ r) (nhds 0) (nhds (cr3bpPotential μ r)) := by
  have hρ := tendsto_hillVariationOrbit_zero τ
  have hR1 : Filter.Tendsto (fun m ↦ ‖hr4bpPrimaryVec1 μ m τ r‖) (nhds 0)
      (nhds ‖cr3bpPrimaryVec1 μ r‖) := by
    refine Filter.Tendsto.norm ?_
    simpa [hr4bpPrimaryVec1_def, cr3bpPrimaryVec1_def] using
      tendsto_const_nhds.add ((tendsto_const_nhds.add hρ).const_smul μ)
  have hR2 : Filter.Tendsto (fun m ↦ ‖hr4bpPrimaryVec2 μ m τ r‖) (nhds 0)
      (nhds ‖cr3bpPrimaryVec2 μ r‖) := by
    refine Filter.Tendsto.norm ?_
    simpa [hr4bpPrimaryVec2_def, cr3bpPrimaryVec2_def] using
      tendsto_const_nhds.sub ((tendsto_const_nhds.add hρ).const_smul (1 - μ))
  have hq : ContinuousAt
      (fun m : ℝ ↦ (1 / 2 : ℝ) * (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (r 0 ^ 2 + r 1 ^ 2) -
        (1 / 2 : ℝ) * m ^ 2 * r 2 ^ 2 + (3 / 4 : ℝ) * m ^ 2 *
          ((r 0 ^ 2 - r 1 ^ 2) * Real.cos (2 * τ) - 2 * r 0 * r 1 * Real.sin (2 * τ))) 0 := by
    fun_prop
  have hgrav := continuousAt_hvoMassScaleRatio_zero.tendsto.mul
    (((tendsto_const_nhds (x := 1 - μ)).div hR1 (norm_ne_zero_iff.mpr h1)).add
      ((tendsto_const_nhds (x := μ)).div hR2 (norm_ne_zero_iff.mpr h2)))
  simpa [← hr4bpPotential_zero_m μ τ r, hr4bpPotential_def] using hq.tendsto.add hgrav

/-- Spatial Euclidean gradient $\nabla V(\bm{r})$ of the HR4BP effective potential. -/
def hr4bpGradPotential (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 0 +
      (3 / 2 : ℝ) * m ^ 2 * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)),
    (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 1 -
      (3 / 2 : ℝ) * m ^ 2 * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)),
    -(m ^ 2) * r 2] -
    hvoMassScaleRatio m •
      (((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3) • hr4bpPrimaryVec1 μ m τ r +
        (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3) • hr4bpPrimaryVec2 μ m τ r)

lemma hr4bpGradPotential_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotential μ m τ r =
      !₂[(1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 0 +
          (3 / 2 : ℝ) * m ^ 2 * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)),
        (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 1 -
          (3 / 2 : ℝ) * m ^ 2 * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)),
        -(m ^ 2) * r 2] -
        hvoMassScaleRatio m •
          (((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3) • hr4bpPrimaryVec1 μ m τ r +
            (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3) • hr4bpPrimaryVec2 μ m τ r) := by rfl
@[simp] lemma hr4bpGradPotential_apply_zero (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotential μ m τ r 0 =
      (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 0 +
        (3 / 2 : ℝ) * m ^ 2 * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)) -
        hvoMassScaleRatio m *
          (((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3) * hr4bpPrimaryVec1 μ m τ r 0 +
            (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3) * hr4bpPrimaryVec2 μ m τ r 0) := by
  simp only [hr4bpGradPotential_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    Matrix.cons_val_zero, smul_eq_mul]
@[simp] lemma hr4bpGradPotential_apply_one (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotential μ m τ r 1 =
      (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 1 -
        (3 / 2 : ℝ) * m ^ 2 * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)) -
        hvoMassScaleRatio m *
          (((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3) * hr4bpPrimaryVec1 μ m τ r 1 +
            (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3) * hr4bpPrimaryVec2 μ m τ r 1) := by
  simp only [hr4bpGradPotential_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
@[simp] lemma hr4bpGradPotential_apply_two (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotential μ m τ r 2 =
      -(m ^ 2) * r 2 - hvoMassScaleRatio m *
        (((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3) * r 2 +
          (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3) * r 2) := by
  simp only [hr4bpGradPotential_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    Matrix.cons_val, hr4bpPrimaryVec1_apply_two, hr4bpPrimaryVec2_apply_two, smul_eq_mul]

/-- For $0 < m < 3$, `hr4bpGradPotential` equals the literal $m^2 / a_0(m)^3$ gradient formula. -/
theorem hr4bpGradPotential_eq_div_hvoScaleA0_cube {μ m τ : ℝ} (hm0 : 0 < m) (hm3 : m < 3)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotential μ m τ r =
      !₂[(1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 0 +
          (3 / 2 : ℝ) * m ^ 2 * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)),
        (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 1 -
          (3 / 2 : ℝ) * m ^ 2 * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)),
        -(m ^ 2) * r 2] -
        (m ^ 2 / (hvoScaleA0 m) ^ 3) •
          (((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3) • hr4bpPrimaryVec1 μ m τ r +
            (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3) • hr4bpPrimaryVec2 μ m τ r) := by
  rw [hr4bpGradPotential_def, div_hvoScaleA0_cube_eq_hvoMassScaleRatio hm0 hm3]

/-- At $m = 0$, `hr4bpGradPotential` reduces identically to `cr3bpGradPotential`. -/
@[simp] theorem hr4bpGradPotential_zero_m (μ τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotential μ 0 τ r = cr3bpGradPotential μ r := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, hr4bpGradPotential_apply_zero, cr3bpGradPotential_apply_zero,
      hr4bpPrimaryVec1_zero_m, hr4bpPrimaryVec2_zero_m, cr3bpPrimaryVec1_apply_zero,
      cr3bpPrimaryVec2_apply_zero, hvoMassScaleRatio_zero]; ring
  · simp only [Fin.mk_one, hr4bpGradPotential_apply_one, cr3bpGradPotential_apply_one,
      hr4bpPrimaryVec1_zero_m, hr4bpPrimaryVec2_zero_m, cr3bpPrimaryVec1_apply_one,
      cr3bpPrimaryVec2_apply_one, hvoMassScaleRatio_zero]; ring
  · simp only [Fin.reduceFinMk, hr4bpGradPotential_apply_two, cr3bpGradPotential_apply_two,
      hr4bpPrimaryVec1_zero_m, hr4bpPrimaryVec2_zero_m, hvoMassScaleRatio_zero]; ring

private lemma hasFDerivAt_hr4bpPotential_quad (m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (x 0 ^ 2 + x 1 ^ 2) -
          (1 / 2 : ℝ) * m ^ 2 * x 2 ^ 2 + (3 / 4 : ℝ) * m ^ 2 *
            ((x 0 ^ 2 - x 1 ^ 2) * Real.cos (2 * τ) - 2 * x 0 * x 1 * Real.sin (2 * τ)))
      (innerSL ℝ !₂[(1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 0 +
          (3 / 2 : ℝ) * m ^ 2 * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)),
        (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 1 -
          (3 / 2 : ℝ) * m ^ 2 * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)),
        -(m ^ 2) * r 2]) r := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := r)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := r)
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := r)
  have hsq0 := (hasDerivAt_pow 2 (r 0)).comp_hasFDerivAt r hp0
  have hsq1 := (hasDerivAt_pow 2 (r 1)).comp_hasFDerivAt r hp1
  have hsq2 := (hasDerivAt_pow 2 (r 2)).comp_hasFDerivAt r hp2
  have hmul01 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * x 0 * x 1)
      (((2 : ℝ) * r 0) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        r 1 • ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0)) r := (hp0.const_mul (2 : ℝ)).mul hp1
  have hq := (((hsq0.add hsq1).const_mul ((1 / 2 : ℝ) * (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2))).sub
      (hsq2.const_mul ((1 / 2 : ℝ) * m ^ 2))).add
    ((((hsq0.sub hsq1).mul_const (Real.cos (2 * τ))).sub
      (hmul01.mul_const (Real.sin (2 * τ)))).const_mul ((3 / 4 : ℝ) * m ^ 2))
  refine hq.congr_fderiv ?_
  ext w; rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]; dsimp
  simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    conj_trivial]; ring

/-- Away from the two primaries, `hr4bpPotential μ m τ` is Fréchet-differentiable at `r` with
derivative `innerSL ℝ (hr4bpGradPotential μ m τ r)`. -/
theorem hasFDerivAt_hr4bpPotential {μ m τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h1 : hr4bpPrimaryVec1 μ m τ r ≠ 0) (h2 : hr4bpPrimaryVec2 μ m τ r ≠ 0) :
    HasFDerivAt (hr4bpPotential μ m τ) (innerSL ℝ (hr4bpGradPotential μ m τ r)) r := by
  have hg1 : HasFDerivAt (fun x ↦ (1 - μ) / ‖hr4bpPrimaryVec1 μ m τ x‖)
      ((1 - μ) • (-(‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3)⁻¹ • innerSL ℝ (hr4bpPrimaryVec1 μ m τ r))) r :=
    ((hasFDerivAt_inv_norm_add_const h1).const_mul (1 - μ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv (1 - μ) _)
  have hg2 : HasFDerivAt (fun x ↦ μ / ‖hr4bpPrimaryVec2 μ m τ x‖)
      (μ • (-(‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)⁻¹ • innerSL ℝ (hr4bpPrimaryVec2 μ m τ r))) r :=
    ((hasFDerivAt_inv_norm_sub_const h2).const_mul μ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv μ _)
  have htot := (hasFDerivAt_hr4bpPotential_quad m τ r).add
    ((hg1.add hg2).const_mul (hvoMassScaleRatio m))
  refine htot.congr_fderiv ?_
  ext w
  simp only [hr4bpGradPotential_def, map_sub, map_add, map_smul, add_apply, sub_apply, smul_apply,
    smul_eq_mul, div_eq_mul_inv]; ring

/-- Rotating-frame HR4BP acceleration $-2(1 + m) \bm{\Omega} \times \bm{v} + \nabla V(\bm{r})$ at
state $X = (\bm{r}, \bm{v})$. -/
def hr4bpAccel (μ m τ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(2 * (1 + m)) • euclidCross omegaVec X.2 + hr4bpGradPotential μ m τ X.1

lemma hr4bpAccel_def (μ m τ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ m τ X =
      -(2 * (1 + m)) • euclidCross omegaVec X.2 + hr4bpGradPotential μ m τ X.1 := by rfl
@[simp] lemma hr4bpAccel_apply_zero (μ m τ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ m τ X 0 = 2 * (1 + m) * X.2 1 + hr4bpGradPotential μ m τ X.1 0 := by
  simp [hr4bpAccel_def, euclidCross_omegaVec]
@[simp] lemma hr4bpAccel_apply_one (μ m τ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ m τ X 1 = -(2 * (1 + m) * X.2 0) + hr4bpGradPotential μ m τ X.1 1 := by
  simp [hr4bpAccel_def, euclidCross_omegaVec]
@[simp] lemma hr4bpAccel_apply_two (μ m τ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ m τ X 2 = hr4bpGradPotential μ m τ X.1 2 := by
  simp [hr4bpAccel_def, euclidCross_omegaVec]

/-- At $m = 0$, `hr4bpAccel` reduces identically to `cr3bpAccel`. -/
@[simp] theorem hr4bpAccel_zero_m (μ τ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ 0 τ X = cr3bpAccel μ X := by simp [hr4bpAccel_def, cr3bpAccel_def]

/-- Because the Coriolis force is orthogonal to velocity, the instantaneous power of `hr4bpAccel`
equals `inner ℝ (hr4bpGradPotential μ m τ r) v`. -/
@[simp] theorem inner_hr4bpAccel_vel (μ m τ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (hr4bpAccel μ m τ (r, v)) v = inner ℝ (hr4bpGradPotential μ m τ r) v := by
  simp [hr4bpAccel_def, inner_add_left, inner_smul_left]

/-- Six-dimensional HR4BP phase-space vector field $X = (\bm{r}, \bm{v}) \mapsto (\bm{v}, \bm{r}'')$
on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`. -/
def hr4bpVectorField (μ m τ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (X.2, hr4bpAccel μ m τ X)

lemma hr4bpVectorField_def (μ m τ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpVectorField μ m τ X = (X.2, hr4bpAccel μ m τ X) := by rfl
@[simp] lemma hr4bpVectorField_fst (μ m τ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (hr4bpVectorField μ m τ X).1 = X.2 := by rfl
@[simp] lemma hr4bpVectorField_snd (μ m τ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (hr4bpVectorField μ m τ X).2 = hr4bpAccel μ m τ X := by rfl

/-- At $m = 0$, `hr4bpVectorField` reduces identically to `cr3bpVectorField`. -/
@[simp] theorem hr4bpVectorField_zero_m (μ τ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpVectorField μ 0 τ X = cr3bpVectorField μ X := by ext <;> simp

/-- Predicate that `(r, v)` is a collision-free global trajectory of the HR4BP. -/
def IsHr4bpSolution (μ m : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ τ, hr4bpPrimaryVec1 μ m τ (r τ) ≠ 0 ∧ hr4bpPrimaryVec2 μ m τ (r τ) ≠ 0 ∧
    HasDerivAt r (v τ) τ ∧ HasDerivAt v (hr4bpAccel μ m τ (r τ, v τ)) τ

lemma isHr4bpSolution_def (μ m : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsHr4bpSolution μ m r v ↔
      ∀ τ, hr4bpPrimaryVec1 μ m τ (r τ) ≠ 0 ∧ hr4bpPrimaryVec2 μ m τ (r τ) ≠ 0 ∧
        HasDerivAt r (v τ) τ ∧ HasDerivAt v (hr4bpAccel μ m τ (r τ, v τ)) τ := by rfl
lemma IsHr4bpSolution.primaryVec1_ne_zero {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ : ℝ) : hr4bpPrimaryVec1 μ m τ (r τ) ≠ 0 := by
  exact (hsol τ).1
lemma IsHr4bpSolution.primaryVec2_ne_zero {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ : ℝ) : hr4bpPrimaryVec2 μ m τ (r τ) ≠ 0 := by
  exact (hsol τ).2.1
lemma IsHr4bpSolution.hasDerivAt_pos {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ : ℝ) : HasDerivAt r (v τ) τ := by exact (hsol τ).2.2.1
lemma IsHr4bpSolution.hasDerivAt_vel {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ : ℝ) :
    HasDerivAt v (hr4bpAccel μ m τ (r τ, v τ)) τ := by exact (hsol τ).2.2.2

/-- Position along any HR4BP trajectory is continuous. -/
theorem IsHr4bpSolution.continuous_pos {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) : Continuous r :=
  Differentiable.continuous fun τ ↦ (hsol.hasDerivAt_pos τ).differentiableAt

/-- Velocity along any HR4BP trajectory is continuous. -/
theorem IsHr4bpSolution.continuous_vel {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) : Continuous v :=
  Differentiable.continuous fun τ ↦ (hsol.hasDerivAt_vel τ).differentiableAt

/-- If the position trajectory `r` of an HR4BP solution is `T`-periodic, then its velocity
trajectory `v` is also `T`-periodic. -/
theorem IsHr4bpSolution.periodic_vel {μ m T : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (hr : Function.Periodic r T) : Function.Periodic v T := by
  intro τ
  have hshift : HasDerivAt (fun t ↦ r (t + T)) (v (τ + T)) τ := by
    have h1 := (hsol.hasDerivAt_pos (τ + T)).scomp τ ((hasDerivAt_id' τ).add_const T)
    rwa [one_smul] at h1
  rw [show (fun t ↦ r (t + T)) = r from funext hr] at hshift
  exact hshift.unique (hsol.hasDerivAt_pos τ)

/-- At $m = 0$, `IsHr4bpSolution` is equivalent to `IsCr3bpSolution`. -/
@[simp] theorem isHr4bpSolution_zero_m (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsHr4bpSolution μ 0 r v ↔ IsCr3bpSolution μ r v := by
  simp [isHr4bpSolution_def, isCr3bpSolution_def]

/-- Stationary equilibrium at `lagrangePointL4 μ` is a global HR4BP solution at $m = 0$ for every
mass ratio $\mu$. -/
theorem isHr4bpSolution_lagrangePointL4_zero_m (μ : ℝ) :
    IsHr4bpSolution μ 0 (fun _ ↦ lagrangePointL4 μ) (fun _ ↦ 0) :=
  (isHr4bpSolution_zero_m μ _ _).mpr (isCr3bpSolution_lagrangePointL4 μ)

/-- Near $m = 0$ (including strictly positive $m > 0$), for equal primary masses $\mu = 1 / 2$, the
barycentric origin $(\bm{r}, \bm{v}) = (0, 0)$ is a collision-free global HR4BP solution. -/
theorem eventually_isHr4bpSolution_zero_half_mu :
    ∀ᶠ m in nhds 0, IsHr4bpSolution (1 / 2) m (fun _ ↦ 0) (fun _ ↦ 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_hillVariationOrbit_sub_le
  have hm1 : ∀ᶠ m in nhds (0 : ℝ), |m| < 1 / 4 :=
    (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by norm_num))
  have hm2 : ∀ᶠ m in nhds (0 : ℝ), C * m ^ 4 < 1 / 4 := by
    have hc : ContinuousAt (fun m : ℝ ↦ C * m ^ 4) 0 := by fun_prop
    exact hc.tendsto.eventually (gt_mem_nhds (by simp))
  filter_upwards [hC, hm1, hm2] with m hmC hm_abs hm_err τ
  have hx_pos : 0 < 1 + hillVariationOrbit τ m 0 := by
    let u := m ^ 2 • (!₂[-Real.cos (2 * τ), (11 / 8 : ℝ) * Real.sin (2 * τ), 0] :
        EuclideanSpace ℝ (Fin 3)) +
      m ^ 3 • !₂[-(7 / 6 : ℝ) * Real.cos (2 * τ), (13 / 6 : ℝ) * Real.sin (2 * τ), 0]
    have hdiff0 : |hillVariationOrbit τ m 0 - u 0| ≤ C * m ^ 4 := by
      have hproj : |hillVariationOrbit τ m 0 - u 0| ≤ ‖hillVariationOrbit τ m - u‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (hillVariationOrbit τ m - u) 0
      exact hproj.trans (hmC τ)
    have hu0 : |u 0| ≤ 1 / 4 := by
      have hu_eq : u 0 = -(m ^ 2 * Real.cos (2 * τ)) - (7 / 6 : ℝ) * m ^ 3 * Real.cos (2 * τ) := by
        simp only [u, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
      have h1 : |m ^ 2 * Real.cos (2 * τ)| ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (by positivity)
          (Real.abs_cos_le_one _)).trans (pow_le_pow_left₀ (abs_nonneg m) hm_abs.le 2)
      have h2 : |(7 / 6 : ℝ) * m ^ 3 * Real.cos (2 * τ)| ≤ (7 / 6 : ℝ) * (1 / 4 : ℝ) ^ 3 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 6)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg m) hm_abs.le 3) (by norm_num))
      have htri : |u 0| ≤ |m ^ 2 * Real.cos (2 * τ)| +
          |(7 / 6 : ℝ) * m ^ 3 * Real.cos (2 * τ)| := by
        rw [hu_eq, sub_eq_add_neg, ← abs_neg (m ^ 2 * Real.cos (2 * τ)),
          ← abs_neg ((7 / 6 : ℝ) * m ^ 3 * Real.cos (2 * τ))]; exact abs_add_le _ _
      linarith
    have htri : |hillVariationOrbit τ m 0| ≤ |hillVariationOrbit τ m 0 - u 0| + |u 0| := by
      simpa using abs_add_le (hillVariationOrbit τ m 0 - u 0) (u 0)
    linarith [(abs_lt.mp (show |hillVariationOrbit τ m 0| < 1 / 2 by linarith)).1]
  have h1 : hr4bpPrimaryVec1 (1 / 2) m τ 0 ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0
    simp only [hr4bpPrimaryVec1_apply_zero, PiLp.zero_apply] at hc; linarith
  have h2 : hr4bpPrimaryVec2 (1 / 2) m τ 0 ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0
    simp only [hr4bpPrimaryVec2_apply_zero, PiLp.zero_apply] at hc; linarith
  have hvec_neg : hr4bpPrimaryVec2 (1 / 2) m τ 0 = -hr4bpPrimaryVec1 (1 / 2) m τ 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.neg_apply, hr4bpPrimaryVec1_apply_zero,
        hr4bpPrimaryVec2_apply_zero, PiLp.zero_apply]; ring
    · simp only [Fin.mk_one, PiLp.neg_apply, hr4bpPrimaryVec1_apply_one,
        hr4bpPrimaryVec2_apply_one, PiLp.zero_apply]; ring
    · simp
  have hgrad0 : hr4bpGradPotential (1 / 2) m τ 0 = 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, hr4bpGradPotential_apply_zero, PiLp.zero_apply, hvec_neg,
        norm_neg, PiLp.neg_apply]; ring
    · simp only [Fin.mk_one, hr4bpGradPotential_apply_one, PiLp.zero_apply, hvec_neg,
        norm_neg, PiLp.neg_apply]; ring
    · simp only [Fin.reduceFinMk, hr4bpGradPotential_apply_two, PiLp.zero_apply]; ring
  have haccel0 : hr4bpAccel (1 / 2) m τ (0, 0) = 0 := by rw [hr4bpAccel_def, hgrad0]; simp
  refine ⟨h1, h2, hasDerivAt_const τ 0, ?_⟩
  rw [haccel0]; exact hasDerivAt_const τ 0

/-- Existence of a strictly positive solar perturbation parameter $m > 0$ admitting an exact
collision-free global HR4BP solution. -/
theorem exists_pos_m_isHr4bpSolution :
    ∃ m > 0, m ≤ 1 / 2 ∧ IsHr4bpSolution (1 / 2) m (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hev : ∀ᶠ m in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < m ∧ m ≤ 1 / 2 ∧ IsHr4bpSolution (1 / 2) m (fun _ ↦ 0) (fun _ ↦ 0) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_isHr4bpSolution_zero_half_mu.filter_mono nhdsWithin_le_nhds] with m hm hsol
    exact ⟨hm.1, hm.2.le, hsol⟩
  exact hev.exists

end Papers.arxiv_2402_19181

end

end
