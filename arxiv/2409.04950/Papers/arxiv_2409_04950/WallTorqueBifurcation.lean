module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Brown, Shawn D. Ryan,
   Mykhailo Potomkin, "Boundary accumulations of active rods in microchannels with elliptical
   cross-section", arXiv:2409.04950 (v1), https://arxiv.org/abs/2409.04950v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2409_04950.EllipticLakeDistribution
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wall-Torque Angle System, Circular Pitchfork Bifurcation, and Elliptic Trapping

Formalization of Supplementary Information Section 3.2 (lines 698–784, eqs. (SI-16)–(SI-26)) and
the pitchfork bifurcation, linear stability exchange, planar limit, and elliptic trapping/clearing
region analysis in Section 4 (lines 434–440, eq. (15)) of Chase Brown, Shawn D. Ryan, and
Mykhailo Potomkin, *Boundary accumulations of active rods in microchannels with elliptical
cross-section* (`arXiv:2409.04950v1`), proved under standard Lean axioms.

## Main declarations

* `lakeOrientationVec`, `lakeAzimuthVec`, `orthProj2D`: 2D active-rod orientation vector
  $\boldsymbol{p}(\varphi) = (\cos\varphi, \sin\varphi)^T$, orthogonal unit vector
  $\boldsymbol{e}_\varphi(\varphi) = (-\sin\varphi, \cos\varphi)^T$, and 2D orthogonal
  projection $(I - \boldsymbol{u}\boldsymbol{u}^T)\boldsymbol{v}$.
* `lakeWallPositionOde_iff`, `lakeWallOrientationOde_iff`, `boundaryAngle_rate_eq`,
  `orientationAngle2D_rate_eq`: equivalence between eqs. (SI-16) and (SI-17) and derivation of
  the wall-position and orientation angle ODEs (SI-18) and (SI-20).
* `cos_relAngle_eq_inner`, `sin_relAngle_eq_inner`, `relAngle_rate_eq_of_cos_eq_inner`,
  `coupledWallAngleSystem_of_odes`: relative wall angle $\psi$ (eq. (SI-21)), Frenet
  angular relation $\dot{\psi} = \dot{\varphi} - \frac{ab}{J^2}\dot{\alpha}$ (eq. (SI-24)),
  and the coupled $(\alpha, \psi)$ wall-torque system (eq. (SI-25)).
* `circularWallAngleRhs`, `circularWallAngleOde_of_elliptic`: decoupled circular-lake ODE
  $\dot{\psi} = \frac{6v_{\mathrm{prop}}}{\ell}\sin\psi(\mathcal{T}\cos\psi - \frac{\ell}{6R})$
  (eq. (15) / eq. (SI-26)).
* `criticalWallTorque`, `pitchforkEquilibriumAngle`, `circularWallAngleRhs_eq_zero_iff`,
  `circularWallAngleRhs_deriv_zero_neg_of_lt`, `circularWallAngleRhs_deriv_zero_pos_of_gt`,
  `circularWallAngleRhs_deriv_pitchfork_neg`: pitchfork bifurcation at
  $\mathcal{T}_{\mathrm{crit}} = \ell / (6R)$, equilibrium classification on $(-\pi, \pi)$, and
  linear stability exchange.
* `tendsto_criticalWallTorque_atTop`, `tendsto_pitchforkEquilibriumAngle_atTop`: planar limit
  $R \to +\infty$ ($\mathcal{T}_{\mathrm{crit}} \to 0$ and $\psi_* \to \pi/2$).
* `ellipticCriticalTorque`, `ellipticTrapping_and_clearing_regions`: local critical torque
  $\mathcal{T}_{\mathrm{crit}}(\alpha) = \frac{ab\ell}{6J(\alpha)^3}$ on an ellipse, establishing
  coexistence of high-curvature trapping regions and low-curvature clearing regions.

## Source correspondence

* `main.tex` (Section 4, lines 434–440; SI Section 3.2,
  lines 698–784):
  - Eqs. (SI-16)–(SI-17) (`main.tex:705-721`): `orthProj2D_ellipseNormal_eq_smul_tangent`,
    `orthProj2D_lakeOrientationVec_eq_smul_azimuth`, `lakeWallPositionOde_iff`,
    `lakeWallOrientationOde_iff`.
  - Eqs. (SI-18)–(SI-20) (`main.tex:727-741`): `boundaryAngle_rate_eq`,
    `orientationAngle2D_rate_eq`.
  - Eqs. (SI-21)–(SI-25) (`main.tex:751-778`): `cos_relAngle_eq_inner`,
    `sin_relAngle_eq_inner`, `hasDerivAt_ellipseNormal_comp`,
    `relAngle_rate_eq_of_cos_eq_inner`, `coupledWallAngleSystem_of_odes`.
  - Eq. (15) / Eq. (SI-26) (`main.tex:437, 782`): `circularWallAngleRhs`,
    `circularWallAngleOde_of_elliptic`.
  - Pitchfork bifurcation, linear stability, planar limit, and elliptic trapping regions
    (`main.tex:434-440`): `criticalWallTorque`, `pitchforkEquilibriumAngle`,
    `circularWallAngleRhs_eq_zero_iff`, `circularWallAngleRhs_deriv_zero_neg_of_lt`,
    `circularWallAngleRhs_deriv_zero_pos_of_gt`, `circularWallAngleRhs_deriv_pitchfork_neg`,
    `tendsto_criticalWallTorque_atTop`, `tendsto_pitchforkEquilibriumAngle_atTop`,
    `ellipticCriticalTorque`, `ellipticTrapping_and_clearing_regions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_04950

open Filter Set
open scoped InnerProductSpace Real Topology

/-! ### Section 1: 2D Orientation Frame and Wall-Attached System `(SI-16)–(SI-20)` -/

section PlanarWallFrame

private lemma inner_planar2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma planar2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma hasDerivAt_planar2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ EuclideanGeometry.planarPoint (f s) (g s))
      (EuclideanGeometry.planarPoint f' g') t := by
  have heq : ∀ x y, EuclideanGeometry.planarPoint x y =
      x • EuclideanGeometry.planarPoint 1 0 + y • EuclideanGeometry.planarPoint 0 1 := by
    intro x y
    apply planar2_ext <;> simp
  have hd := (hf.smul_const (EuclideanGeometry.planarPoint 1 0)).add
    (hg.smul_const (EuclideanGeometry.planarPoint 0 1))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ heq (f s) (g s))).congr_deriv
    (heq f' g').symm

/-- 2D active-rod unit orientation vector $\boldsymbol{p}(\varphi) = (\cos\varphi, \sin\varphi)^T$
(`main.tex:700`). -/
noncomputable def lakeOrientationVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.unitDir φ

/-- Definitional unfolding of `lakeOrientationVec`. -/
theorem lakeOrientationVec_def (φ : ℝ) :
    lakeOrientationVec φ = EuclideanGeometry.unitDir φ := by
  rfl

/-- First coordinate of `lakeOrientationVec`. -/
@[simp]
theorem lakeOrientationVec_apply_zero (φ : ℝ) : lakeOrientationVec φ 0 = Real.cos φ := by
  simp [lakeOrientationVec_def]

/-- Second coordinate of `lakeOrientationVec`. -/
@[simp]
theorem lakeOrientationVec_apply_one (φ : ℝ) : lakeOrientationVec φ 1 = Real.sin φ := by
  simp [lakeOrientationVec_def]

/-- Unit norm `‖lakeOrientationVec φ‖ = 1`. -/
theorem norm_lakeOrientationVec (φ : ℝ) : ‖lakeOrientationVec φ‖ = 1 :=
  EuclideanGeometry.norm_unitDir φ

/-- 2D unit vector $\boldsymbol{e}_\varphi(\varphi) = (-\sin\varphi, \cos\varphi)^T$ orthogonal to
$\boldsymbol{p}(\varphi)$ (`main.tex:713, 731`). -/
noncomputable def lakeAzimuthVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint (-Real.sin φ) (Real.cos φ)

/-- Definitional unfolding of `lakeAzimuthVec`. -/
theorem lakeAzimuthVec_def (φ : ℝ) :
    lakeAzimuthVec φ = EuclideanGeometry.planarPoint (-Real.sin φ) (Real.cos φ) := by
  rfl

/-- First coordinate of `lakeAzimuthVec`. -/
@[simp]
theorem lakeAzimuthVec_apply_zero (φ : ℝ) : lakeAzimuthVec φ 0 = -Real.sin φ := by
  simp [lakeAzimuthVec_def]

/-- Second coordinate of `lakeAzimuthVec`. -/
@[simp]
theorem lakeAzimuthVec_apply_one (φ : ℝ) : lakeAzimuthVec φ 1 = Real.cos φ := by
  simp [lakeAzimuthVec_def]

/-- Unit norm `‖lakeAzimuthVec φ‖ = 1`. -/
theorem norm_lakeAzimuthVec (φ : ℝ) : ‖lakeAzimuthVec φ‖ = 1 := by
  have hsq : ‖lakeAzimuthVec φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_planar2]
    simp only [lakeAzimuthVec_apply_zero, lakeAzimuthVec_apply_one]
    linear_combination Real.sin_sq_add_cos_sq φ
  nlinarith [norm_nonneg (lakeAzimuthVec φ)]

/-- Orthogonality $\langle \boldsymbol{p}(\varphi), \boldsymbol{e}_\varphi(\varphi) \rangle = 0$. -/
theorem inner_lakeOrientationVec_lakeAzimuthVec (φ : ℝ) :
    ⟪lakeOrientationVec φ, lakeAzimuthVec φ⟫_ℝ = 0 := by
  rw [inner_planar2]
  simp [mul_comm]

/-- Angular derivative $\partial_\varphi \boldsymbol{p}(\varphi) = \boldsymbol{e}_\varphi(\varphi)$
(`main.tex:713, 729`). -/
theorem hasDerivAt_lakeOrientationVec (φ : ℝ) :
    HasDerivAt lakeOrientationVec (lakeAzimuthVec φ) φ := by
  have hcos : HasDerivAt Real.cos (-Real.sin φ) φ := Real.hasDerivAt_cos φ
  have hsin : HasDerivAt Real.sin (Real.cos φ) φ := Real.hasDerivAt_sin φ
  refine (hasDerivAt_planar2 hcos hsin).congr_deriv ?_
  rfl

/-- 2D orthogonal projection $(I - \boldsymbol{u}\boldsymbol{u}^T)\boldsymbol{v} =
\boldsymbol{v} - \langle \boldsymbol{u}, \boldsymbol{v}\rangle \boldsymbol{u}$. -/
noncomputable def orthProj2D (u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v - ⟪u, v⟫_ℝ • u

/-- Definitional unfolding of `orthProj2D`. -/
theorem orthProj2D_def (u v : EuclideanSpace ℝ (Fin 2)) :
    orthProj2D u v = v - ⟪u, v⟫_ℝ • u := by
  rfl

/-- Coordinate evaluation of `orthProj2D`. -/
@[simp]
theorem orthProj2D_apply (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    orthProj2D u v i = v i - ⟪u, v⟫_ℝ * u i := by
  rfl

/-- Orthonormal basis decomposition $(I - \boldsymbol{n}\boldsymbol{n}^T)\boldsymbol{p} =
\langle \boldsymbol{p}, \boldsymbol{\tau}\rangle \boldsymbol{\tau}$ along the ellipse boundary
(`main.tex:713`). -/
theorem orthProj2D_ellipseNormal_eq_smul_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (α φ : ℝ) :
    orthProj2D (ellipseNormal a b α) (lakeOrientationVec φ) =
      ⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ • ellipseTangent a b α := by
  have hJ := ellipseSpeed_ne_zero ha hb α
  have hJ2 := ellipseSpeed_sq a b α
  apply planar2_ext
  · simp only [orthProj2D_apply, inner_planar2, ellipseNormal_apply_zero, ellipseNormal_apply_one,
      ellipseTangent_apply_zero, ellipseTangent_apply_one, lakeOrientationVec_apply_zero,
      lakeOrientationVec_apply_one, PiLp.smul_apply, smul_eq_mul]
    field_simp [hJ]
    rw [hJ2]
    ring
  · simp only [orthProj2D_apply, inner_planar2, ellipseNormal_apply_zero, ellipseNormal_apply_one,
      ellipseTangent_apply_zero, ellipseTangent_apply_one, lakeOrientationVec_apply_zero,
      lakeOrientationVec_apply_one, PiLp.smul_apply, smul_eq_mul]
    field_simp [hJ]
    rw [hJ2]
    ring

/-- Orthonormal basis decomposition $(I - \boldsymbol{p}\boldsymbol{p}^T)\boldsymbol{n} =
\langle \boldsymbol{n}, \boldsymbol{e}_\varphi\rangle \boldsymbol{e}_\varphi$
(`main.tex:713`). -/
theorem orthProj2D_lakeOrientationVec_eq_smul_azimuth (φ : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    orthProj2D (lakeOrientationVec φ) n =
      ⟪n, lakeAzimuthVec φ⟫_ℝ • lakeAzimuthVec φ := by
  have hcs := Real.cos_sq_add_sin_sq φ
  apply planar2_ext
  · simp only [orthProj2D_apply, inner_planar2, lakeOrientationVec_apply_zero,
      lakeOrientationVec_apply_one, lakeAzimuthVec_apply_zero, lakeAzimuthVec_apply_one,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination -n 0 * hcs
  · simp only [orthProj2D_apply, inner_planar2, lakeOrientationVec_apply_zero,
      lakeOrientationVec_apply_one, lakeAzimuthVec_apply_zero, lakeAzimuthVec_apply_one,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination -n 1 * hcs

/-- Equivalence between the wall position equations in eqs. (SI-16) and (SI-17)
(`main.tex:707, 717`). -/
theorem lakeWallPositionOde_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v_prop α φ : ℝ) (rDot : EuclideanSpace ℝ (Fin 2)) :
    rDot = v_prop • orthProj2D (ellipseNormal a b α) (lakeOrientationVec φ) ↔
      rDot = (v_prop * ⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ) • ellipseTangent a b α := by
  rw [orthProj2D_ellipseNormal_eq_smul_tangent ha hb α φ, smul_smul]

/-- Equivalence between the wall orientation equations in eqs. (SI-16) and (SI-17)
(`main.tex:709, 719`). -/
theorem lakeWallOrientationOde_iff (T_wall v_prop ℓ φ : ℝ)
    (n pDot : EuclideanSpace ℝ (Fin 2)) :
    pDot = -((T_wall * (6 * v_prop / ℓ) * ⟪n, lakeOrientationVec φ⟫_ℝ) •
        orthProj2D (lakeOrientationVec φ) n) ↔
      pDot = -((T_wall * (6 * v_prop / ℓ) * ⟪n, lakeOrientationVec φ⟫_ℝ *
          ⟪n, lakeAzimuthVec φ⟫_ℝ) • lakeAzimuthVec φ) := by
  rw [orthProj2D_lakeOrientationVec_eq_smul_azimuth φ n, smul_smul]

/-- Derivation of eq. (SI-18): if $\boldsymbol{r}(t) = \boldsymbol{r}_W(\alpha(t))$ satisfies
$\dot{\boldsymbol{r}} = V_{\mathrm{prop}}\langle \boldsymbol{p}, \boldsymbol{\tau}\rangle
\boldsymbol{\tau}$, then $\dot{\alpha} = V_{\mathrm{prop}} J(\alpha)^{-1}
\langle \boldsymbol{p}, \boldsymbol{\tau}\rangle$ (`main.tex:727`). -/
theorem boundaryAngle_rate_eq {a b v_prop α αDot φ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {rDot : EuclideanSpace ℝ (Fin 2)}
    (hr_chain : rDot = (αDot * ellipseSpeed a b α) • ellipseTangent a b α)
    (hr_ode : rDot =
      (v_prop * ⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ) • ellipseTangent a b α) :
    αDot = v_prop * (ellipseSpeed a b α)⁻¹ *
      ⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ := by
  have hτ : ⟪ellipseTangent a b α, ellipseTangent a b α⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_ellipseTangent ha hb α, one_pow]
  have hdot := congrArg (fun v ↦ ⟪v, ellipseTangent a b α⟫_ℝ) (hr_chain.symm.trans hr_ode)
  simp only [inner_smul_left, RCLike.conj_to_real, hτ, mul_one] at hdot
  have hJ := ellipseSpeed_ne_zero ha hb α
  field_simp [hJ]
  linarith

/-- Derivation of eq. (SI-20): if $\dot{\boldsymbol{p}} = \dot{\varphi}\boldsymbol{e}_\varphi$
satisfies eq. (SI-17), then
$\dot{\varphi} = -\mathcal{T}\frac{6V_{\mathrm{prop}}}{\ell}\langle \boldsymbol{p}, \boldsymbol{n}
\rangle\langle \boldsymbol{n}, \boldsymbol{e}_\varphi\rangle$ (`main.tex:740`). -/
theorem orientationAngle2D_rate_eq {T_wall v_prop ℓ φ φDot : ℝ}
    {n pDot : EuclideanSpace ℝ (Fin 2)}
    (hp_chain : pDot = φDot • lakeAzimuthVec φ)
    (hp_ode : pDot = -((T_wall * (6 * v_prop / ℓ) *
        ⟪lakeOrientationVec φ, n⟫_ℝ * ⟪n, lakeAzimuthVec φ⟫_ℝ) • lakeAzimuthVec φ)) :
    φDot = -(T_wall * (6 * v_prop / ℓ) *
      ⟪lakeOrientationVec φ, n⟫_ℝ * ⟪n, lakeAzimuthVec φ⟫_ℝ) := by
  have he : ⟪lakeAzimuthVec φ, lakeAzimuthVec φ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_lakeAzimuthVec φ, one_pow]
  have hdot := congrArg (fun v ↦ ⟪v, lakeAzimuthVec φ⟫_ℝ) (hp_chain.symm.trans hp_ode)
  simp only [inner_neg_left, inner_smul_left, RCLike.conj_to_real, he, mul_one] at hdot
  exact hdot

end PlanarWallFrame

/-! ### Section 2: Relative Wall Angle `ψ` and Coupled System `(SI-21)–(SI-25)` -/

section RelativeWallAngle

/-- First relation in eq. (SI-21): for $\psi = \varphi - \varphi_{\boldsymbol{n}}(\alpha)$,
$\cos\psi = \langle \boldsymbol{p}(\varphi), \boldsymbol{n}(\alpha)\rangle$ (`main.tex:751`). -/
theorem cos_relAngle_eq_inner {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α φ : ℝ) :
    Real.cos (φ - normalAngleMap a b α) =
      ⟪lakeOrientationVec φ, ellipseNormal a b α⟫_ℝ := by
  rw [Real.cos_sub, cos_normalAngleMap ha hb α, sin_normalAngleMap ha hb α, inner_planar2]
  simp only [lakeOrientationVec_apply_zero, lakeOrientationVec_apply_one,
    ellipseNormal_apply_zero, ellipseNormal_apply_one]

/-- Second relation in eq. (SI-21): for $\psi = \varphi - \varphi_{\boldsymbol{n}}(\alpha)$,
$\sin\psi = \langle \boldsymbol{p}(\varphi), \boldsymbol{\tau}(\alpha)\rangle$ (`main.tex:752`). -/
theorem sin_relAngle_eq_inner {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α φ : ℝ) :
    Real.sin (φ - normalAngleMap a b α) =
      ⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ := by
  rw [Real.sin_sub, cos_normalAngleMap ha hb α, sin_normalAngleMap ha hb α, inner_planar2]
  simp only [lakeOrientationVec_apply_zero, lakeOrientationVec_apply_one,
    ellipseTangent_apply_zero, ellipseTangent_apply_one]
  ring

/-- Skew-symmetry identity $\langle \boldsymbol{p}(\varphi), \boldsymbol{\tau}(\alpha)\rangle =
-\langle \boldsymbol{e}_\varphi(\varphi), \boldsymbol{n}(\alpha)\rangle$ (`main.tex:767`). -/
theorem inner_lakeOrientationVec_tangent_eq_neg_inner (a b α φ : ℝ) :
    ⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ =
      -⟪lakeAzimuthVec φ, ellipseNormal a b α⟫_ℝ := by
  rw [inner_planar2, inner_planar2]
  simp only [lakeOrientationVec_apply_zero, lakeOrientationVec_apply_one,
    ellipseTangent_apply_zero, ellipseTangent_apply_one,
    lakeAzimuthVec_apply_zero, lakeAzimuthVec_apply_one,
    ellipseNormal_apply_zero, ellipseNormal_apply_one]
  ring

/-- Chain-rule derivative of the outward normal along $\alpha(t)$ (eq. (SI-22), `main.tex:760`):
$\frac{d}{dt}\boldsymbol{n}(\alpha(t)) = \frac{ab}{J(\alpha(t))^2}\dot{\alpha}(t)
\boldsymbol{\tau}(\alpha(t))$. -/
theorem hasDerivAt_ellipseNormal_comp {a b t αDot : ℝ} (ha : 0 < a) (hb : 0 < b)
    {α : ℝ → ℝ} (hα : HasDerivAt α αDot t) :
    HasDerivAt (fun s ↦ ellipseNormal a b (α s))
      ((a * b / ellipseSpeed a b (α t) ^ 2 * αDot) • ellipseTangent a b (α t)) t := by
  have hcomp := (hasDerivAt_ellipseNormal ha hb (α t)).scomp t hα
  exact hcomp.congr_deriv (by rw [smul_smul, mul_comm αDot])

/-- Differentiation of $\cos\psi(t) = \langle \boldsymbol{p}(\varphi(t)), \boldsymbol{n}(\alpha(t))
\rangle$ yields eq. (SI-23) and, whenever $\sin\psi(t) \neq 0$, eq. (SI-24)
$\dot{\psi} = \dot{\varphi} - \frac{ab}{J^2}\dot{\alpha}$ (`main.tex:764-769`). -/
theorem relAngle_rate_eq_of_cos_eq_inner {a b t αDot φDot ψDot : ℝ}
    (ha : 0 < a) (hb : 0 < b) {α φ ψ : ℝ → ℝ}
    (hα : HasDerivAt α αDot t) (hφ : HasDerivAt φ φDot t) (hψ : HasDerivAt ψ ψDot t)
    (hcos_eq : ∀ s, Real.cos (ψ s) =
      ⟪lakeOrientationVec (φ s), ellipseNormal a b (α s)⟫_ℝ)
    (hsin_eq : Real.sin (ψ t) =
      ⟪lakeOrientationVec (φ t), ellipseTangent a b (α t)⟫_ℝ)
    (hsin_ne : Real.sin (ψ t) ≠ 0) :
    ψDot = φDot - (a * b / ellipseSpeed a b (α t) ^ 2) * αDot := by
  have hd_lhs : HasDerivAt (fun s ↦ Real.cos (ψ s)) (-Real.sin (ψ t) * ψDot) t :=
    ((Real.hasDerivAt_cos (ψ t)).comp t hψ).congr_deriv (by ring)
  have hd_p : HasDerivAt (fun s ↦ lakeOrientationVec (φ s))
      (φDot • lakeAzimuthVec (φ t)) t :=
    (hasDerivAt_lakeOrientationVec (φ t)).scomp t hφ
  have hd_n := hasDerivAt_ellipseNormal_comp ha hb hα
  have hd_rhs : HasDerivAt (fun s ↦ ⟪lakeOrientationVec (φ s), ellipseNormal a b (α s)⟫_ℝ)
      (⟪lakeOrientationVec (φ t),
          (a * b / ellipseSpeed a b (α t) ^ 2 * αDot) • ellipseTangent a b (α t)⟫_ℝ +
        ⟪φDot • lakeAzimuthVec (φ t), ellipseNormal a b (α t)⟫_ℝ) t :=
    hd_p.inner ℝ hd_n
  have hd_rhs' : HasDerivAt (fun s ↦ Real.cos (ψ s))
      (⟪lakeOrientationVec (φ t),
          (a * b / ellipseSpeed a b (α t) ^ 2 * αDot) • ellipseTangent a b (α t)⟫_ℝ +
        ⟪φDot • lakeAzimuthVec (φ t), ellipseNormal a b (α t)⟫_ℝ) t :=
    hd_rhs.congr_of_eventuallyEq (Eventually.of_forall hcos_eq)
  have heq_deriv := hd_lhs.unique hd_rhs'
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real] at heq_deriv
  rw [hsin_eq, inner_lakeOrientationVec_tangent_eq_neg_inner] at heq_deriv
  have hne : ⟪lakeAzimuthVec (φ t), ellipseNormal a b (α t)⟫_ℝ ≠ 0 := by
    intro h0
    apply hsin_ne
    rw [hsin_eq, inner_lakeOrientationVec_tangent_eq_neg_inner, h0, neg_zero]
  have hlin : ⟪lakeAzimuthVec (φ t), ellipseNormal a b (α t)⟫_ℝ * ψDot =
      ⟪lakeAzimuthVec (φ t), ellipseNormal a b (α t)⟫_ℝ *
        (φDot - (a * b / ellipseSpeed a b (α t) ^ 2) * αDot) := by
    linear_combination heq_deriv
  exact mul_left_cancel₀ hne hlin

/-- Unconditional derivative of $\psi(t) = \varphi(t) - \varphi_{\boldsymbol{n}}(\alpha(t))$
away from $\cos\alpha(t) = -1$:
$\dot{\psi} = \dot{\varphi} - \frac{ab}{J(\alpha(t))^2}\dot{\alpha}$ (`main.tex:769`). -/
theorem hasDerivAt_relAngle_sub {a b t αDot φDot : ℝ} (ha : 0 < a) (hb : 0 < b)
    {α φ : ℝ → ℝ} (hα : HasDerivAt α αDot t) (hφ : HasDerivAt φ φDot t)
    (hcos : Real.cos (α t) ≠ -1) :
    HasDerivAt (fun s ↦ φ s - normalAngleMap a b (α s))
      (φDot - (a * b / ellipseSpeed a b (α t) ^ 2) * αDot) t := by
  have hd_n : HasDerivAt (fun s ↦ normalAngleMap a b (α s))
      ((a * b / ellipseSpeed a b (α t) ^ 2) * αDot) t := by
    have hc := HasDerivAt.comp t (hasDerivAt_normalAngleMap ha hb hcos) hα
    rw [← ellipseSpeed_sq a b (α t)] at hc
    exact hc
  exact hφ.sub hd_n

/-- Coupled $(\alpha, \psi)$ wall-torque ODE system (eq. (SI-25), `main.tex:773-778`):
$\dot{\alpha} = V_{\mathrm{prop}} J(\alpha)^{-1}\sin\psi$ and
$\dot{\psi} = \frac{6 V_{\mathrm{prop}}}{\ell}\sin\psi\left(\mathcal{T}\cos\psi -
\frac{ab\ell}{6 J(\alpha)^3}\right)$. -/
theorem coupledWallAngleSystem_of_odes {a b v_prop ℓ T_wall α φ ψ αDot φDot ψDot : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hℓ : ℓ ≠ 0)
    (hcos_psi : Real.cos ψ = ⟪lakeOrientationVec φ, ellipseNormal a b α⟫_ℝ)
    (hsin_psi : Real.sin ψ = ⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ)
    (hα_ode : αDot = v_prop * (ellipseSpeed a b α)⁻¹ *
      ⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ)
    (hφ_ode : φDot = -(T_wall * (6 * v_prop / ℓ) *
      ⟪lakeOrientationVec φ, ellipseNormal a b α⟫_ℝ *
      ⟪ellipseNormal a b α, lakeAzimuthVec φ⟫_ℝ))
    (hψ_rel : ψDot = φDot - (a * b / ellipseSpeed a b α ^ 2) * αDot) :
    αDot = v_prop * (ellipseSpeed a b α)⁻¹ * Real.sin ψ ∧
      ψDot = (6 * v_prop / ℓ) * Real.sin ψ *
        (T_wall * Real.cos ψ - a * b * ℓ / (6 * ellipseSpeed a b α ^ 3)) := by
  have hJ := ellipseSpeed_ne_zero ha hb α
  have hne_symm : ⟪ellipseNormal a b α, lakeAzimuthVec φ⟫_ℝ =
      -⟪lakeOrientationVec φ, ellipseTangent a b α⟫_ℝ := by
    rw [real_inner_comm, inner_lakeOrientationVec_tangent_eq_neg_inner, neg_neg]
  refine ⟨by rw [hα_ode, hsin_psi], ?_⟩
  rw [hψ_rel, hφ_ode, hα_ode, hne_symm, ← hcos_psi, ← hsin_psi]
  field_simp [hℓ, hJ]

end RelativeWallAngle

/-! ### Section 3: Circular Lake Bifurcation, Planar Limit, and Elliptic Trapping -/

section CircularBifurcationAndTrapping

/-- Right-hand side of the decoupled circular-lake orientation ODE (eq. (15) / eq. (SI-26),
`main.tex:437, 782`):
$\frac{6 v_{\mathrm{prop}}}{\ell}\sin\psi\left(\mathcal{T}\cos\psi - \frac{\ell}{6R}\right)$. -/
noncomputable def circularWallAngleRhs (v_prop ℓ R T_wall ψ : ℝ) : ℝ :=
  (6 * v_prop / ℓ) * Real.sin ψ * (T_wall * Real.cos ψ - ℓ / (6 * R))

/-- Definitional unfolding of `circularWallAngleRhs`. -/
theorem circularWallAngleRhs_def (v_prop ℓ R T_wall ψ : ℝ) :
    circularWallAngleRhs v_prop ℓ R T_wall ψ =
      (6 * v_prop / ℓ) * Real.sin ψ * (T_wall * Real.cos ψ - ℓ / (6 * R)) := by
  rfl

/-- Circular specialization $a = b = R > 0$ reducing eq. (SI-25) to eq. (SI-26) / eq. (15)
(`main.tex:780-783`). -/
theorem circularWallAngleOde_of_elliptic {v_prop ℓ R T_wall α ψ : ℝ} (hR : 0 < R) :
    (6 * v_prop / ℓ) * Real.sin ψ *
        (T_wall * Real.cos ψ - R * R * ℓ / (6 * ellipseSpeed R R α ^ 3)) =
      circularWallAngleRhs v_prop ℓ R T_wall ψ := by
  rw [circularWallAngleRhs_def, ellipseSpeed_circle hR.le]
  congr 2
  field_simp [hR.ne']

/-- Critical wall-torque threshold $\mathcal{T}_{\mathrm{crit}} = \ell / (6R)$ for a circular
boundary of radius $R$ (`main.tex:439`). -/
noncomputable def criticalWallTorque (ℓ R : ℝ) : ℝ :=
  ℓ / (6 * R)

/-- Definitional unfolding of `criticalWallTorque`. -/
theorem criticalWallTorque_def (ℓ R : ℝ) :
    criticalWallTorque ℓ R = ℓ / (6 * R) := by
  rfl

/-- Supercritical non-trivial equilibrium angle $\psi_* = \arccos(\ell / (6 R \mathcal{T}))$
(`main.tex:439`). -/
noncomputable def pitchforkEquilibriumAngle (ℓ R T_wall : ℝ) : ℝ :=
  Real.arccos (ℓ / (6 * R * T_wall))

/-- Definitional unfolding of `pitchforkEquilibriumAngle`. -/
theorem pitchforkEquilibriumAngle_def (ℓ R T_wall : ℝ) :
    pitchforkEquilibriumAngle ℓ R T_wall = Real.arccos (ℓ / (6 * R * T_wall)) := by
  rfl

/-- $\psi = 0$ is always an equilibrium of `circularWallAngleRhs` (`main.tex:435`). -/
theorem circularWallAngleRhs_zero (v_prop ℓ R T_wall : ℝ) :
    circularWallAngleRhs v_prop ℓ R T_wall 0 = 0 := by
  simp [circularWallAngleRhs_def]

/-- For $\mathcal{T} > \mathcal{T}_{\mathrm{crit}} > 0$, $\psi_* \in (0, \pi / 2)$. -/
theorem pitchforkEquilibriumAngle_mem_Ioo {ℓ R T_wall : ℝ} (hℓ : 0 < ℓ) (hR : 0 < R)
    (hT : criticalWallTorque ℓ R < T_wall) :
    pitchforkEquilibriumAngle ℓ R T_wall ∈ Ioo 0 (Real.pi / 2) := by
  rw [criticalWallTorque_def] at hT
  have hT_pos : 0 < T_wall := lt_trans (by positivity) hT
  have harg_pos : 0 < ℓ / (6 * R * T_wall) := by positivity
  have harg_lt_one : ℓ / (6 * R * T_wall) < 1 := by
    rw [div_lt_one (by positivity)]
    have hlt := (div_lt_iff₀ (by positivity : 0 < 6 * R)).mp hT
    linarith
  rw [pitchforkEquilibriumAngle_def]
  exact ⟨Real.arccos_pos.mpr harg_lt_one, Real.arccos_lt_pi_div_two.mpr harg_pos⟩

/-- $+\psi_*$ is an equilibrium in the supercritical regime
$\mathcal{T} > \mathcal{T}_{\mathrm{crit}}$. -/
theorem circularWallAngleRhs_pos_pitchfork {v_prop ℓ R T_wall : ℝ} (hℓ : 0 < ℓ) (hR : 0 < R)
    (hT : criticalWallTorque ℓ R < T_wall) :
    circularWallAngleRhs v_prop ℓ R T_wall (pitchforkEquilibriumAngle ℓ R T_wall) = 0 := by
  rw [criticalWallTorque_def] at hT
  have hT_pos : 0 < T_wall := lt_trans (by positivity) hT
  have harg_nonneg : 0 ≤ ℓ / (6 * R * T_wall) := by positivity
  have harg_le_one : ℓ / (6 * R * T_wall) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hlt := (div_lt_iff₀ (by positivity : 0 < 6 * R)).mp hT
    linarith
  rw [circularWallAngleRhs_def, pitchforkEquilibriumAngle_def,
    Real.cos_arccos (by linarith) harg_le_one]
  have hzero : T_wall * (ℓ / (6 * R * T_wall)) - ℓ / (6 * R) = 0 := by
    field_simp [hR.ne', hT_pos.ne']
    ring
  rw [hzero, mul_zero]

/-- $-\psi_*$ is an equilibrium in the supercritical regime
$\mathcal{T} > \mathcal{T}_{\mathrm{crit}}$. -/
theorem circularWallAngleRhs_neg_pitchfork {v_prop ℓ R T_wall : ℝ} (hℓ : 0 < ℓ) (hR : 0 < R)
    (hT : criticalWallTorque ℓ R < T_wall) :
    circularWallAngleRhs v_prop ℓ R T_wall (-pitchforkEquilibriumAngle ℓ R T_wall) = 0 := by
  have h0 := circularWallAngleRhs_pos_pitchfork (v_prop := v_prop) hℓ hR hT
  rw [circularWallAngleRhs_def] at h0 ⊢
  rw [Real.sin_neg, Real.cos_neg]
  linear_combination -h0

/-- Complete equilibrium classification on $(-\pi, \pi)$ (`main.tex:439`):
- For $0 \le \mathcal{T} \le \mathcal{T}_{\mathrm{crit}}$, $\psi = 0$ is the unique equilibrium.
- For $\mathcal{T} > \mathcal{T}_{\mathrm{crit}}$, the equilibria are precisely
  $\{0, +\psi_*, -\psi_*\}$. -/
theorem circularWallAngleRhs_eq_zero_iff {v_prop ℓ R T_wall ψ : ℝ}
    (hv : 0 < v_prop) (hℓ : 0 < ℓ) (hR : 0 < R) (hT0 : 0 ≤ T_wall)
    (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
    circularWallAngleRhs v_prop ℓ R T_wall ψ = 0 ↔
      ψ = 0 ∨ (criticalWallTorque ℓ R < T_wall ∧
        (ψ = pitchforkEquilibriumAngle ℓ R T_wall ∨
          ψ = -pitchforkEquilibriumAngle ℓ R T_wall)) := by
  constructor
  · intro h
    rw [circularWallAngleRhs_def] at h
    have hc_ne : 6 * v_prop / ℓ ≠ 0 := by positivity
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1' | hsin
      · exact False.elim (hc_ne h1')
      · left
        rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
        have hk_gt : (-1 : ℤ) < k := by
          exact_mod_cast (by nlinarith [Real.pi_pos, hψ.1] : (-1 : ℝ) < k)
        have hk_lt : k < 1 := by
          exact_mod_cast (by nlinarith [Real.pi_pos, hψ.2] : (k : ℝ) < 1)
        have hk0 : k = 0 := by omega
        subst hk0
        simpa using hk.symm
    · by_cases hψ0 : ψ = 0
      · exact Or.inl hψ0
      · have hcos_eq : T_wall * Real.cos ψ = ℓ / (6 * R) := sub_eq_zero.mp h2
        have hT_pos : 0 < T_wall := by
          rcases eq_or_lt_of_le hT0 with rfl | hp
          · simp only [zero_mul] at hcos_eq
            linarith [show 0 < ℓ / (6 * R) by positivity]
          · exact hp
        have hcos_val : Real.cos ψ = ℓ / (6 * R * T_wall) := by
          rw [eq_div_iff (by positivity)]
          have hmul := congrArg (fun x ↦ 6 * R * x) hcos_eq
          field_simp [hR.ne'] at hmul
          linarith
        have hT_crit : criticalWallTorque ℓ R < T_wall := by
          rw [criticalWallTorque_def]
          have hsin_ne : Real.sin ψ ≠ 0 := by
            rcases lt_or_gt_of_ne hψ0 with hneg | hpos
            · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hψ.1).ne
            · exact (Real.sin_pos_of_pos_of_lt_pi hpos hψ.2).ne'
          have hlt1 : Real.cos ψ < 1 := by
            have hcs := Real.cos_sq_add_sin_sq ψ
            have hsin_sq : 0 < Real.sin ψ ^ 2 := sq_pos_of_ne_zero hsin_ne
            nlinarith [Real.cos_le_one ψ]
          rw [hcos_val, div_lt_one (by positivity)] at hlt1
          rw [div_lt_iff₀ (by positivity)]
          linarith
        right
        refine ⟨hT_crit, ?_⟩
        rcases le_or_gt 0 ψ with hnonneg | hneg
        · left
          have hle_pi : ψ ≤ Real.pi := le_of_lt hψ.2
          rw [pitchforkEquilibriumAngle_def, ← hcos_val, Real.arccos_cos hnonneg hle_pi]
        · right
          have hlo : 0 ≤ -ψ := neg_nonneg.mpr hneg.le
          have hhi : -ψ ≤ Real.pi := (neg_lt.mp hψ.1).le
          rw [pitchforkEquilibriumAngle_def, ← hcos_val, ← Real.cos_neg,
            Real.arccos_cos hlo hhi, neg_neg]
  · rintro (rfl | ⟨hT, rfl | rfl⟩)
    · exact circularWallAngleRhs_zero v_prop ℓ R T_wall
    · exact circularWallAngleRhs_pos_pitchfork hℓ hR hT
    · exact circularWallAngleRhs_neg_pitchfork hℓ hR hT

/-- Derivative of `circularWallAngleRhs v_prop ℓ R T_wall` at any angle `ψ`. -/
theorem hasDerivAt_circularWallAngleRhs (v_prop ℓ R T_wall ψ : ℝ) :
    HasDerivAt (circularWallAngleRhs v_prop ℓ R T_wall)
      ((6 * v_prop / ℓ) *
        (Real.cos ψ * (T_wall * Real.cos ψ - ℓ / (6 * R)) -
          T_wall * Real.sin ψ ^ 2)) ψ := by
  have hd1 : HasDerivAt (fun x ↦ (6 * v_prop / ℓ) * Real.sin x)
      ((6 * v_prop / ℓ) * Real.cos ψ) ψ :=
    (Real.hasDerivAt_sin ψ).const_mul (6 * v_prop / ℓ)
  have hd2 : HasDerivAt (fun x ↦ T_wall * Real.cos x - ℓ / (6 * R))
      (T_wall * (-Real.sin ψ)) ψ :=
    ((Real.hasDerivAt_cos ψ).const_mul T_wall).sub_const (ℓ / (6 * R))
  refine (hd1.mul hd2).congr_deriv ?_
  ring

/-- Derivative at $\psi = 0$ equals $\frac{6v_{\mathrm{prop}}}{\ell}(\mathcal{T} -
\mathcal{T}_{\mathrm{crit}})$. -/
theorem hasDerivAt_circularWallAngleRhs_zero (v_prop ℓ R T_wall : ℝ) :
    HasDerivAt (circularWallAngleRhs v_prop ℓ R T_wall)
      ((6 * v_prop / ℓ) * (T_wall - criticalWallTorque ℓ R)) 0 := by
  convert hasDerivAt_circularWallAngleRhs v_prop ℓ R T_wall 0 using 1
  simp [criticalWallTorque_def]

/-- Linear stability of $\psi = 0$ in the subcritical regime $\mathcal{T} <
\mathcal{T}_{\mathrm{crit}}$ (`main.tex:439`). -/
theorem circularWallAngleRhs_deriv_zero_neg_of_lt {v_prop ℓ R T_wall : ℝ}
    (hv : 0 < v_prop) (hℓ : 0 < ℓ) (hT : T_wall < criticalWallTorque ℓ R) :
    (6 * v_prop / ℓ) * (T_wall - criticalWallTorque ℓ R) < 0 :=
  mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hT)

/-- Linear instability of $\psi = 0$ in the supercritical regime $\mathcal{T} >
\mathcal{T}_{\mathrm{crit}}$ (`main.tex:439`). -/
theorem circularWallAngleRhs_deriv_zero_pos_of_gt {v_prop ℓ R T_wall : ℝ}
    (hv : 0 < v_prop) (hℓ : 0 < ℓ) (hT : criticalWallTorque ℓ R < T_wall) :
    0 < (6 * v_prop / ℓ) * (T_wall - criticalWallTorque ℓ R) :=
  mul_pos (by positivity) (sub_pos.mpr hT)

/-- Linear stability of the supercritical branches $\pm\psi_*$ for $\mathcal{T} >
\mathcal{T}_{\mathrm{crit}}$ (`main.tex:439`). -/
theorem circularWallAngleRhs_deriv_pitchfork_neg {v_prop ℓ R T_wall : ℝ}
    (hv : 0 < v_prop) (hℓ : 0 < ℓ) (hR : 0 < R) (hT : criticalWallTorque ℓ R < T_wall) :
    HasDerivAt (circularWallAngleRhs v_prop ℓ R T_wall)
      (-((6 * v_prop / ℓ) * T_wall * Real.sin (pitchforkEquilibriumAngle ℓ R T_wall) ^ 2))
      (pitchforkEquilibriumAngle ℓ R T_wall) ∧
    -((6 * v_prop / ℓ) * T_wall * Real.sin (pitchforkEquilibriumAngle ℓ R T_wall) ^ 2) < 0 := by
  have hmem := pitchforkEquilibriumAngle_mem_Ioo hℓ hR hT
  have hsin_pos : 0 < Real.sin (pitchforkEquilibriumAngle ℓ R T_wall) :=
    Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_trans hmem.2 (half_lt_self Real.pi_pos))
  have hT_pos : 0 < T_wall := lt_trans (by rw [criticalWallTorque_def]; positivity) hT
  have h0 := circularWallAngleRhs_pos_pitchfork (v_prop := v_prop) hℓ hR hT
  rw [circularWallAngleRhs_def] at h0
  have hfac : T_wall * Real.cos (pitchforkEquilibriumAngle ℓ R T_wall) - ℓ / (6 * R) = 0 := by
    have hne : (6 * v_prop / ℓ) * Real.sin (pitchforkEquilibriumAngle ℓ R T_wall) ≠ 0 := by
      positivity
    exact (mul_eq_zero.mp h0).resolve_left hne
  refine ⟨?_, ?_⟩
  · convert hasDerivAt_circularWallAngleRhs v_prop ℓ R T_wall
      (pitchforkEquilibriumAngle ℓ R T_wall) using 1
    rw [hfac]
    ring
  · exact neg_lt_zero.mpr (by positivity)

/-- Phase-portrait restoring sign in the subcritical and critical regimes
$0 \le \mathcal{T} \le \mathcal{T}_{\mathrm{crit}}$ (`main.tex:439`): for every
$\psi \in (-\pi, \pi) \setminus \{0\}$, $\psi \cdot g(\psi) < 0$, so trajectories are strictly
attracted toward $\psi = 0$. -/
theorem circularWallAngleRhs_restoring_of_le_crit {v_prop ℓ R T_wall ψ : ℝ}
    (hv : 0 < v_prop) (hℓ : 0 < ℓ) (hR : 0 < R) (hT0 : 0 ≤ T_wall)
    (hT : T_wall ≤ criticalWallTorque ℓ R) (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) (hψ0 : ψ ≠ 0) :
    ψ * circularWallAngleRhs v_prop ℓ R T_wall ψ < 0 := by
  rw [circularWallAngleRhs_def, criticalWallTorque_def] at *
  have hsin_mul : 0 < ψ * Real.sin ψ := by
    rcases lt_or_gt_of_ne hψ0 with hneg | hpos
    · exact mul_pos_of_neg_of_neg hneg (Real.sin_neg_of_neg_of_neg_pi_lt hneg hψ.1)
    · exact mul_pos hpos (Real.sin_pos_of_pos_of_lt_pi hpos hψ.2)
  have hfac_neg : T_wall * Real.cos ψ - ℓ / (6 * R) < 0 := by
    rcases eq_or_lt_of_le hT0 with rfl | hTp
    · simp only [zero_mul, zero_sub, Left.neg_neg_iff]
      positivity
    · have hcs := Real.cos_sq_add_sin_sq ψ
      have hsin_sq : 0 < Real.sin ψ ^ 2 := by
        have hsn : Real.sin ψ ≠ 0 := by
          rcases lt_or_gt_of_ne hψ0 with hneg | hpos
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hψ.1).ne
          · exact (Real.sin_pos_of_pos_of_lt_pi hpos hψ.2).ne'
        exact sq_pos_of_ne_zero hsn
      have hcos_lt : Real.cos ψ < 1 := by nlinarith [Real.cos_le_one ψ]
      nlinarith
  have hc : 0 < 6 * v_prop / ℓ := by positivity
  have heq : ψ * ((6 * v_prop / ℓ) * Real.sin ψ * (T_wall * Real.cos ψ - ℓ / (6 * R))) =
      (6 * v_prop / ℓ) * (ψ * Real.sin ψ) * (T_wall * Real.cos ψ - ℓ / (6 * R)) := by ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (mul_pos hc hsin_mul) hfac_neg

/-- Phase-portrait attraction signs in the supercritical regime
$\mathcal{T} > \mathcal{T}_{\mathrm{crit}}$ (`main.tex:439`): on $(0, \pi)$, $g(\psi) > 0$ for
$\psi \in (0, \psi_*)$ and $g(\psi) < 0$ for $\psi \in (\psi_*, \pi)$, attracting trajectories
toward $+\psi_* = +\arccos(\ell / (6 R \mathcal{T}))$. -/
theorem circularWallAngleRhs_supercritical_pos_signs {v_prop ℓ R T_wall ψ : ℝ}
    (hv : 0 < v_prop) (hℓ : 0 < ℓ) (hR : 0 < R)
    (hT : criticalWallTorque ℓ R < T_wall) (hψ0 : 0 < ψ) (hψpi : ψ < Real.pi) :
    (ψ < pitchforkEquilibriumAngle ℓ R T_wall →
      0 < circularWallAngleRhs v_prop ℓ R T_wall ψ) ∧
    (pitchforkEquilibriumAngle ℓ R T_wall < ψ →
      circularWallAngleRhs v_prop ℓ R T_wall ψ < 0) := by
  have hT_pos : 0 < T_wall := lt_trans (by rw [criticalWallTorque_def]; positivity) hT
  have hmem := pitchforkEquilibriumAngle_mem_Ioo hℓ hR hT
  have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 hψpi
  have hcStar : Real.cos (pitchforkEquilibriumAngle ℓ R T_wall) = ℓ / (6 * R * T_wall) := by
    have hle1 : ℓ / (6 * R * T_wall) ≤ 1 := by
      rw [div_le_one (by positivity)]
      rw [criticalWallTorque_def, div_lt_iff₀ (by positivity)] at hT
      linarith
    have hnonneg : 0 ≤ ℓ / (6 * R * T_wall) := by positivity
    rw [pitchforkEquilibriumAngle_def, Real.cos_arccos (by linarith) hle1]
  have hfac_eq : T_wall * Real.cos ψ - ℓ / (6 * R) =
      T_wall * (Real.cos ψ - Real.cos (pitchforkEquilibriumAngle ℓ R T_wall)) := by
    rw [hcStar]
    field_simp [hR.ne', hT_pos.ne']
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [circularWallAngleRhs_def, hfac_eq]
    have hcos_gt : Real.cos (pitchforkEquilibriumAngle ℓ R T_wall) < Real.cos ψ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hψ0.le
        (le_trans (le_of_lt hmem.2) (half_le_self Real.pi_pos.le)) hlt
    exact mul_pos (mul_pos (by positivity) hsin_pos) (mul_pos hT_pos (sub_pos.mpr hcos_gt))
  · rw [circularWallAngleRhs_def, hfac_eq]
    have hcos_lt : Real.cos ψ < Real.cos (pitchforkEquilibriumAngle ℓ R T_wall) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hmem.1.le hψpi.le hgt
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) hsin_pos)
      (mul_neg_of_pos_of_neg hT_pos (sub_neg.mpr hcos_lt))

/-- Planar limit $R \to +\infty$ (`main.tex:439`): the critical wall torque
$\mathcal{T}_{\mathrm{crit}}(R) = \ell / (6R) \to 0$. -/
theorem tendsto_criticalWallTorque_atTop (ℓ : ℝ) :
    Tendsto (criticalWallTorque ℓ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ ↦ 6 * R) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have h0 : Tendsto (fun R : ℝ ↦ ℓ * (6 * R)⁻¹) atTop (𝓝 (ℓ * 0)) :=
    (tendsto_inv_atTop_zero.comp hlim).const_mul ℓ
  rw [mul_zero] at h0
  exact h0.congr fun R ↦ by rw [criticalWallTorque_def, div_eq_mul_inv]

/-- Planar limit $R \to +\infty$ (`main.tex:439`): for any fixed $\mathcal{T} > 0$, the
supercritical equilibrium angle $\psi_*(R) = \arccos(\ell / (6 R \mathcal{T})) \to \pi / 2$
(tangential swimming along a flat wall). -/
theorem tendsto_pitchforkEquilibriumAngle_atTop (ℓ : ℝ) {T_wall : ℝ} (hT : 0 < T_wall) :
    Tendsto (fun R ↦ pitchforkEquilibriumAngle ℓ R T_wall) atTop (𝓝 (Real.pi / 2)) := by
  have hlim : Tendsto (fun R : ℝ ↦ 6 * R * T_wall) atTop atTop :=
    Tendsto.atTop_mul_const hT (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
  have harg0 : Tendsto (fun R : ℝ ↦ ℓ * (6 * R * T_wall)⁻¹) atTop (𝓝 (ℓ * 0)) :=
    (tendsto_inv_atTop_zero.comp hlim).const_mul ℓ
  rw [mul_zero] at harg0
  have harg : Tendsto (fun R : ℝ ↦ ℓ / (6 * R * T_wall)) atTop (𝓝 0) :=
    harg0.congr fun R ↦ (div_eq_mul_inv _ _).symm
  have hcomp := (Real.continuous_arccos.tendsto 0).comp harg
  rw [Real.arccos_zero] at hcomp
  exact hcomp.congr fun R ↦ (pitchforkEquilibriumAngle_def ℓ R T_wall).symm

/-- Local critical wall torque $\mathcal{T}_{\mathrm{crit}}(\alpha) =
\frac{\ell \kappa(\alpha)}{6} = \frac{ab\ell}{6 J(\alpha)^3}$ along an elliptical boundary
(`main.tex:439-440, 776`). -/
noncomputable def ellipticCriticalTorque (a b ℓ α : ℝ) : ℝ :=
  ℓ * ellipseCurvature a b α / 6

/-- Definitional unfolding of `ellipticCriticalTorque`. -/
theorem ellipticCriticalTorque_def (a b ℓ α : ℝ) :
    ellipticCriticalTorque a b ℓ α = ℓ * ellipseCurvature a b α / 6 := by
  rfl

/-- Explicit speed-factor formula $\mathcal{T}_{\mathrm{crit}}(\alpha) =
\frac{ab\ell}{6 J(\alpha)^3}$ matching eq. (SI-25) (`main.tex:776`). -/
theorem ellipticCriticalTorque_eq_div_speed_cube (a b ℓ α : ℝ) :
    ellipticCriticalTorque a b ℓ α = a * b * ℓ / (6 * ellipseSpeed a b α ^ 3) := by
  rw [ellipticCriticalTorque_def, ellipseCurvature_def]
  ring

/-- Global bounds $\frac{b\ell}{6a^2} \le \mathcal{T}_{\mathrm{crit}}(\alpha) \le
\frac{a\ell}{6b^2}$ for an ellipse with $a > b > 0$ and $\ell > 0$ (`main.tex:439-440`). -/
theorem ellipticCriticalTorque_bounds {a b ℓ : ℝ} (hb : 0 < b) (hba : b < a) (hℓ : 0 < ℓ)
    (α : ℝ) :
    b * ℓ / (6 * a ^ 2) ≤ ellipticCriticalTorque a b ℓ α ∧
      ellipticCriticalTorque a b ℓ α ≤ a * ℓ / (6 * b ^ 2) := by
  rw [ellipticCriticalTorque_def]
  have hlo := ellipseCurvature_ge_min hb hba α
  have hhi := ellipseCurvature_le_max hb hba α
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hlo hℓ.le
    linarith [show ℓ * (b / a ^ 2) / 6 = b * ℓ / (6 * a ^ 2) by ring]
  · have hmul := mul_le_mul_of_nonneg_left hhi hℓ.le
    linarith [show ℓ * (a / b ^ 2) / 6 = a * ℓ / (6 * b ^ 2) by ring]

/-- Maximum local critical torque $\mathcal{T}_{\mathrm{crit}}(0) = \mathcal{T}_{\mathrm{crit}}(\pi)
= \frac{a\ell}{6b^2}$ at the high-curvature vertices (`main.tex:439-440`). -/
theorem ellipticCriticalTorque_vertices {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipticCriticalTorque a b ℓ 0 = a * ℓ / (6 * b ^ 2) ∧
      ellipticCriticalTorque a b ℓ Real.pi = a * ℓ / (6 * b ^ 2) := by
  rw [ellipticCriticalTorque_def, ellipticCriticalTorque_def,
    ellipseCurvature_zero ha hb, ellipseCurvature_pi ha hb]
  exact ⟨by ring, by ring⟩

/-- Minimum local critical torque $\mathcal{T}_{\mathrm{crit}}(\pi/2) =
\mathcal{T}_{\mathrm{crit}}(3\pi/2) = \frac{b\ell}{6a^2}$ at the low-curvature co-vertices
(`main.tex:439-440`). -/
theorem ellipticCriticalTorque_covertices {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipticCriticalTorque a b ℓ (Real.pi / 2) = b * ℓ / (6 * a ^ 2) ∧
      ellipticCriticalTorque a b ℓ (3 * Real.pi / 2) = b * ℓ / (6 * a ^ 2) := by
  rw [ellipticCriticalTorque_def, ellipticCriticalTorque_def,
    ellipseCurvature_pi_div_two ha hb, ellipseCurvature_three_pi_div_two ha hb]
  exact ⟨by ring, by ring⟩

/-- Coexistence of high-curvature trapping regions and low-curvature clearing regions on an
elliptical boundary (`main.tex:439-440`): for $a > b > 0$, $\ell > 0$, and any wall torque
$\mathcal{T} \in \left(\frac{b\ell}{6a^2}, \frac{a\ell}{6b^2}\right)$, there exist open
neighborhoods $U_{\mathrm{trap}}$ of the high-curvature vertices $\{0, \pi\}$ where
$\mathcal{T} < \mathcal{T}_{\mathrm{crit}}(\alpha)$ (local trapping: $\psi = 0$ is linearly
stable) and open neighborhoods $U_{\mathrm{clear}}$ of the low-curvature co-vertices
$\{\pi/2, 3\pi/2\}$ where $\mathcal{T} > \mathcal{T}_{\mathrm{crit}}(\alpha)$ (clearing:
$\psi = 0$ is linearly unstable). -/
theorem ellipticTrapping_and_clearing_regions {a b ℓ T_wall : ℝ}
    (hb : 0 < b) (hba : b < a)
    (hT_lo : b * ℓ / (6 * a ^ 2) < T_wall) (hT_hi : T_wall < a * ℓ / (6 * b ^ 2)) :
    ∃ (U_trap U_clear : Set ℝ),
      IsOpen U_trap ∧ (0 : ℝ) ∈ U_trap ∧ Real.pi ∈ U_trap ∧
      IsOpen U_clear ∧ (Real.pi / 2 : ℝ) ∈ U_clear ∧ (3 * Real.pi / 2 : ℝ) ∈ U_clear ∧
      (∀ α ∈ U_trap, T_wall < ellipticCriticalTorque a b ℓ α) ∧
      (∀ α ∈ U_clear, ellipticCriticalTorque a b ℓ α < T_wall) := by
  have ha : 0 < a := lt_trans hb hba
  have hcont : Continuous (ellipticCriticalTorque a b ℓ) := by
    have hJ : Continuous (ellipseSpeed a b) := by
      have hfunJ : ellipseSpeed a b =
          fun α ↦ Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2) := by
        ext α; exact ellipseSpeed_def a b α
      rw [hfunJ]
      exact ((continuous_const.mul (Real.continuous_cos.pow 2)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt
    have hfun : ellipticCriticalTorque a b ℓ =
        fun α ↦ a * b * ℓ / (6 * ellipseSpeed a b α ^ 3) := by
      ext α; exact ellipticCriticalTorque_eq_div_speed_cube a b ℓ α
    rw [hfun]
    exact continuous_const.div (continuous_const.mul (hJ.pow 3))
      fun α ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 (ellipseSpeed_ne_zero ha hb α))
  obtain ⟨hv0, hvpi⟩ := ellipticCriticalTorque_vertices (ℓ := ℓ) ha hb
  obtain ⟨hc1, hc2⟩ := ellipticCriticalTorque_covertices (ℓ := ℓ) ha hb
  refine ⟨{α | T_wall < ellipticCriticalTorque a b ℓ α},
    {α | ellipticCriticalTorque a b ℓ α < T_wall},
    isOpen_lt continuous_const hcont, by simpa [hv0] using hT_hi,
    by simpa [hvpi] using hT_hi,
    isOpen_lt hcont continuous_const, by simpa [hc1] using hT_lo,
    by simpa [hc2] using hT_lo,
    fun _ h ↦ h, fun _ h ↦ h⟩

end CircularBifurcationAndTrapping

end Papers.arxiv_2409_04950
