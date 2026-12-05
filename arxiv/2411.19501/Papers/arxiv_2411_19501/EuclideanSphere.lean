module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A Characterization of Curves
   that Lie on a Totally Umbilical Surface of a Space Form", arXiv:2411.19501,
   https://arxiv.org/abs/2411.19501. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.Lancret

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Classical Characterizations of Planar and Spherical Curves in $\mathbb{R}^3$

This module formalizes the classical Euclidean characterizations of planar curves and spherical
curves in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$), proved under standard Lean axioms on
top of the Frenet–Serret framework in `PaperLib.Geometry.DifferentialGeometry.FrenetSerret`
and `PaperLib.Geometry.DifferentialGeometry.Lancret`:

1. Standing Euclidean Frenet curves (`IsEuclideanFrenetCurveOn α I`): curves parametrized by arc
   length on an open connected set $I \subseteq \mathbb{R}$, of class $C^4$, with strictly positive
   Frenet curvature $\kappa_\alpha > 0$. We establish $C^2$ regularity of $\kappa_\alpha$, $C^1$
   regularity of $\kappa'_\alpha$ and $\tau_\alpha$, and $C^1$ regularity of the binormal
   coefficient $\kappa'_\alpha / (\kappa_\alpha^2 \tau_\alpha)$ when $\tau_\alpha \neq 0$.
2. Planarity (`euclidean_planar_iff_torsion_eq_zero`): $\alpha(I)$ lies in an affine plane if and
   only if $\tau_\alpha = 0$ identically on $I$.
3. Fixed-radius spheres (`euclideanOsculatingCenter`, `euclidean_sphere_eq_es`,
   `euclidean_mem_sphere_of_es`): if $\alpha(I)$ lies on a sphere of radius $R > 0$ with
   $\tau_\alpha \neq 0$, the center agrees with the osculating sphere center and
   $1 / \kappa_\alpha^2 + (\kappa'_\alpha)^2 / (\kappa_\alpha^4 \tau_\alpha^2) = R^2$;
   conversely, this identity implies $\alpha(I)$ lies on a sphere of radius $R$ provided
   $\kappa'_\alpha \neq 0$.
4. Unknown-radius spheres (`euclidean_spherical_iff_es2`): with $\tau_\alpha \neq 0$ (and without
   assuming $\kappa'_\alpha \neq 0$), $\alpha(I)$ lies on some sphere in $\mathbb{R}^3$ if and
   only if $\tau_\alpha / \kappa_\alpha - (\kappa'_\alpha / (\kappa_\alpha^2 \tau_\alpha))' = 0$.
5. Explicit witnesses: a unit-speed circular helix (`unitSpeedHelix`) showing sharpness of
   $\kappa'_\alpha \neq 0$ in `euclidean_mem_sphere_of_es`, the unit circle as a planar spherical
   curve (`isEuclideanFrenetCurveOn_planarUnitCircle`), and a unit-speed spherical loxodrome
   (`sphericalLoxodrome`) witnessing non-vacuity of both spherical characterizations.

## Main declarations

- `IsEuclideanFrenetCurveOn`, `isEuclideanFrenetCurveOn_def`, `isEuclideanFrenetCurveOn_iff`:
  standing unit-speed $C^4$ Frenet curve predicate on an open connected domain $I \subseteq
  \mathbb{R}$ and its unfolding API.
- `IsEuclideanFrenetCurveOn.contDiffOn_frenetCurvature`,
  `IsEuclideanFrenetCurveOn.differentiableOn_frenetCurvature`,
  `IsEuclideanFrenetCurveOn.contDiffOn_deriv_frenetCurvature`,
  `IsEuclideanFrenetCurveOn.differentiableOn_deriv_frenetCurvature`,
  `IsEuclideanFrenetCurveOn.contDiffOn_frenetTorsion`,
  `IsEuclideanFrenetCurveOn.differentiableOn_frenetTorsion`,
  `IsEuclideanFrenetCurveOn.contDiffOn_osculatingBinormalCoeff`,
  `IsEuclideanFrenetCurveOn.differentiableOn_osculatingBinormalCoeff`: higher regularity of
  $\kappa_\alpha$, $\kappa'_\alpha$, $\tau_\alpha$, and $\kappa'_\alpha / (\kappa_\alpha^2
  \tau_\alpha)$ on $I$.
- `euclidean_planar_iff_torsion_eq_zero`: planar curve characterization on $I$.
- `euclideanOsculatingCenter`, `euclideanOsculatingCenter_def`,
  `hasDerivAt_euclideanOsculatingCenter`, `deriv_euclideanOsculatingCenter`: osculating sphere
  center and its derivative along a nonvanishing-torsion Frenet curve.
- `euclidean_eq_osculatingCenter_of_mem_sphere`, `euclidean_sphere_eq_es`,
  `euclidean_mem_sphere_of_es`: fixed-radius spherical curve characterization and converse.
- `euclidean_spherical_iff_es2`: unknown-radius spherical curve characterization.
- `unitSpeedHelix`, `exists_not_mem_sphere_of_es_without_deriv_ne_zero`,
  `isEuclideanFrenetCurveOn_planarUnitCircle`, `sphericalLoxodrome`,
  `sphericalLoxodrome_mem_sphere`, `isEuclideanFrenetCurveOn_sphericalLoxodrome`,
  `frenetTorsion_sphericalLoxodrome_pos`, `sphericalLoxodrome_satisfies_es2`,
  `deriv_frenetCurvature_sphericalLoxodrome_pos`: circular helix sharpness witness, planar circle
  witness, and spherical loxodrome witness.

## Source correspondence

- Section 1 (standing assumptions, lines 82 and 88): `IsEuclideanFrenetCurveOn`.
- Section 1, item 1 (planar curves, line 92): `euclidean_planar_iff_torsion_eq_zero`.
- Section 1, item 2, equation `\eqref{es}` (lines 93–97): `euclideanOsculatingCenter`,
  `euclidean_eq_osculatingCenter_of_mem_sphere`, `euclidean_sphere_eq_es`,
  `euclidean_mem_sphere_of_es`.
- Section 1, item 2, equation `\eqref{es2}` (lines 97–100): `euclidean_spherical_iff_es2`.

## Formalization Notes

None.
-/

public section

open Set WithLp
open scoped ContDiff Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_19501

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Standing Predicate and Regularity of Frenet Invariants -/

/-- A curve $\alpha : \mathbb{R} \to \mathbb{R}^3$ is a standing Euclidean Frenet curve on
$I \subseteq \mathbb{R}$ if $I$ is open and connected, $\alpha$ is $C^4$ on $I$, $\alpha$ is
parametrized by arc length ($\|\alpha'(s)\| = 1$ on $I$), and its Frenet curvature is strictly
positive ($\kappa_\alpha(s) > 0$ on $I$). -/
def IsEuclideanFrenetCurveOn (α : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 4 α I ∧ (∀ s ∈ I, ‖deriv α s‖ = 1) ∧
    ∀ s ∈ I, 0 < InnerProductGeometry.frenetCurvature α s

/-- Definitional unfolding of `IsEuclideanFrenetCurveOn`. -/
lemma isEuclideanFrenetCurveOn_def (α : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) :
    IsEuclideanFrenetCurveOn α I =
      (IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 4 α I ∧ (∀ s ∈ I, ‖deriv α s‖ = 1) ∧
        ∀ s ∈ I, 0 < InnerProductGeometry.frenetCurvature α s) := by
  rfl

/-- Logical characterization of `IsEuclideanFrenetCurveOn`. -/
@[simp, grind =]
lemma isEuclideanFrenetCurveOn_iff {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    IsEuclideanFrenetCurveOn α I ↔
      IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 4 α I ∧ (∀ s ∈ I, ‖deriv α s‖ = 1) ∧
        ∀ s ∈ I, 0 < InnerProductGeometry.frenetCurvature α s := by
  rfl

namespace IsEuclideanFrenetCurveOn

/-- The parameter domain $I$ of a standing Euclidean Frenet curve is open. -/
lemma isOpen {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) : IsOpen I :=
  hα.1

/-- The parameter domain $I$ of a standing Euclidean Frenet curve is connected. -/
lemma isConnected {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) : IsConnected I :=
  hα.2.1

/-- The parameter domain $I$ of a standing Euclidean Frenet curve is preconnected. -/
lemma isPreconnected {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) :
    IsPreconnected I :=
  hα.isConnected.isPreconnected

/-- The parameter domain $I$ of a standing Euclidean Frenet curve is nonempty. -/
lemma nonempty {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) : I.Nonempty :=
  hα.isConnected.nonempty

/-- A standing Euclidean Frenet curve is $C^4$ on its domain $I$. -/
lemma contDiffOn {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) :
    ContDiffOn ℝ 4 α I :=
  hα.2.2.1

/-- A standing Euclidean Frenet curve is unit-speed on its domain $I$. -/
lemma unitSpeed {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ}
    (hs : s ∈ I) : ‖deriv α s‖ = 1 :=
  hα.2.2.2.1 s hs

/-- A standing Euclidean Frenet curve has strictly positive curvature on its domain $I$. -/
lemma curvature_pos {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ}
    (hs : s ∈ I) : 0 < InnerProductGeometry.frenetCurvature α s :=
  hα.2.2.2.2 s hs

/-- At every parameter $s \in I$, $\alpha$ is $C^4$ in a neighborhood of $s$. -/
lemma contDiffAt {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ}
    (hs : s ∈ I) : ContDiffAt ℝ 4 α s :=
  hα.contDiffOn.contDiffAt (hα.isOpen.mem_nhds hs)

/-- At every parameter $s \in I$, the velocity $\alpha'(s)$ is nonzero. -/
lemma deriv_ne_zero {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ}
    (hs : s ∈ I) : deriv α s ≠ 0 := by
  rw [← norm_ne_zero_iff, hα.unitSpeed hs]
  exact one_ne_zero

/-- At every parameter $s \in I$, the normal acceleration $(\alpha''(s))^\perp$ is nonzero. -/
lemma curveNormalAccel_ne_zero {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I)
    {s : ℝ} (hs : s ∈ I) : InnerProductGeometry.curveNormalAccel α s ≠ 0 :=
  (InnerProductGeometry.frenetCurvature_pos_iff.mp (hα.curvature_pos hs)).2

/-- Along a unit-speed curve on $I$, the unit tangent equals $\alpha'(s)$. -/
lemma curveTangent_eq_deriv {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ}
    (hs : s ∈ I) : InnerProductGeometry.curveTangent α s = deriv α s := by
  rw [InnerProductGeometry.curveTangent_def, hα.unitSpeed hs, inv_one, one_smul]

/-- Along a unit-speed curve on $I$, the Frenet curvature equals $\|\alpha''(s)\|$. -/
lemma frenetCurvature_eq_norm_deriv_deriv {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ} (hs : s ∈ I) :
    InnerProductGeometry.frenetCurvature α s = ‖deriv (deriv α) s‖ :=
  InnerProductGeometry.frenetCurvature_of_unitSpeed
    ((hα.contDiffAt hs).of_le (by norm_num))
    (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ hu ↦ hα.unitSpeed hu)

private lemma contDiffOn_cross {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {I : Set ℝ}
    (hf : ContDiffOn ℝ n f I) (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ n (fun s ↦ toLp 2 (ofLp (f s) ⨯₃ ofLp (g s))) I := by
  have hfi := contDiffOn_euclidean.mp hf
  have hgi := contDiffOn_euclidean.mp hg
  refine contDiffOn_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, cross_apply, Matrix.cons_val_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · dsimp only [Fin.mk_one, Fin.isValue, cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · dsimp only [Fin.reduceFinMk, Fin.isValue, cross_apply, Matrix.cons_val]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma contDiffOn_deriv1 {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) :
    ContDiffOn ℝ 3 (deriv α) I :=
  hα.contDiffOn.deriv_of_isOpen hα.isOpen (by norm_num)

private lemma contDiffOn_deriv2 {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) :
    ContDiffOn ℝ 2 (deriv (deriv α)) I :=
  (contDiffOn_deriv1 hα).deriv_of_isOpen hα.isOpen (by norm_num)

private lemma contDiffOn_deriv3 {α : ℝ → ℝ³} {I : Set ℝ} (hα : IsEuclideanFrenetCurveOn α I) :
    ContDiffOn ℝ 1 (deriv (deriv (deriv α))) I :=
  (contDiffOn_deriv2 hα).deriv_of_isOpen hα.isOpen (by norm_num)

/-- For a standing Euclidean Frenet curve on $I$, the curvature $\kappa_\alpha$ is $C^2$ on
$I$. -/
theorem contDiffOn_frenetCurvature {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) :
    ContDiffOn ℝ 2 (InnerProductGeometry.frenetCurvature α) I := by
  have hnorm : ContDiffOn ℝ 2 (fun s ↦ ‖deriv (deriv α) s‖) I := by
    refine (contDiffOn_deriv2 hα).norm ℝ fun s hs h0 ↦ ?_
    have hκ := hα.curvature_pos hs
    rw [hα.frenetCurvature_eq_norm_deriv_deriv hs, h0, norm_zero] at hκ
    exact lt_irrefl 0 hκ
  exact hnorm.congr fun s hs ↦ hα.frenetCurvature_eq_norm_deriv_deriv hs

/-- For a standing Euclidean Frenet curve on $I$, the curvature $\kappa_\alpha$ is differentiable
on $I$. -/
theorem differentiableOn_frenetCurvature {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) :
    DifferentiableOn ℝ (InnerProductGeometry.frenetCurvature α) I :=
  hα.contDiffOn_frenetCurvature.differentiableOn (by norm_num)

/-- For a standing Euclidean Frenet curve on $I$, the derivative $\kappa'_\alpha$ is $C^1$ on
$I$. -/
theorem contDiffOn_deriv_frenetCurvature {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) :
    ContDiffOn ℝ 1 (deriv (InnerProductGeometry.frenetCurvature α)) I :=
  hα.contDiffOn_frenetCurvature.deriv_of_isOpen hα.isOpen (by norm_num)

/-- For a standing Euclidean Frenet curve on $I$, the derivative $\kappa'_\alpha$ is
differentiable on $I$. -/
theorem differentiableOn_deriv_frenetCurvature {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) :
    DifferentiableOn ℝ (deriv (InnerProductGeometry.frenetCurvature α)) I :=
  hα.contDiffOn_deriv_frenetCurvature.differentiableOn one_ne_zero

/-- For a standing Euclidean Frenet curve on $I$, the torsion $\tau_\alpha$ is $C^1$ on $I$. -/
theorem contDiffOn_frenetTorsion {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) :
    ContDiffOn ℝ 1 (InnerProductGeometry.frenetTorsion α) I := by
  let W : ℝ → ℝ³ := fun s ↦ toLp 2 (ofLp (deriv α s) ⨯₃ ofLp (deriv (deriv α) s))
  have hW : ContDiffOn ℝ 1 W I :=
    contDiffOn_cross ((contDiffOn_deriv1 hα).of_le (by norm_num))
      ((contDiffOn_deriv2 hα).of_le (by norm_num))
  have hW_ne : ∀ s ∈ I, W s ≠ 0 := fun s hs ↦
    (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero
      (hα.deriv_ne_zero hs)).mp (hα.curveNormalAccel_ne_zero hs)
  have hnum : ContDiffOn ℝ 1 (fun s ↦ ⟪W s, deriv (deriv (deriv α)) s⟫_ℝ) I :=
    hW.inner ℝ (contDiffOn_deriv3 hα)
  have hden : ContDiffOn ℝ 1 (fun s ↦ ‖W s‖ ^ 2) I := hW.norm_sq ℝ
  have hquot : ContDiffOn ℝ 1 (fun s ↦ ⟪W s, deriv (deriv (deriv α)) s⟫_ℝ / ‖W s‖ ^ 2) I :=
    hnum.div hden fun s hs ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hW_ne s hs))
  refine hquot.congr fun s hs ↦ ?_
  exact InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div
    ((hα.contDiffAt hs).of_le (by norm_num)) (hα.deriv_ne_zero hs)
    (hα.curveNormalAccel_ne_zero hs)

/-- For a standing Euclidean Frenet curve on $I$, the torsion $\tau_\alpha$ is differentiable on
$I$. -/
theorem differentiableOn_frenetTorsion {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) :
    DifferentiableOn ℝ (InnerProductGeometry.frenetTorsion α) I :=
  hα.contDiffOn_frenetTorsion.differentiableOn one_ne_zero

/-- When $\tau_\alpha$ has no zeros on $I$, the osculating binormal coefficient
$\kappa'_\alpha / (\kappa_\alpha^2 \tau_\alpha)$ is $C^1$ on $I$. -/
theorem contDiffOn_osculatingBinormalCoeff {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I)
    (hτ : ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s ≠ 0) :
    ContDiffOn ℝ 1
      (fun s ↦ deriv (InnerProductGeometry.frenetCurvature α) s /
        (InnerProductGeometry.frenetCurvature α s ^ 2 *
          InnerProductGeometry.frenetTorsion α s)) I := by
  have hκ1 : ContDiffOn ℝ 1 (InnerProductGeometry.frenetCurvature α) I :=
    hα.contDiffOn_frenetCurvature.of_le (by norm_num)
  have hden : ContDiffOn ℝ 1 (fun s ↦
      InnerProductGeometry.frenetCurvature α s ^ 2 *
        InnerProductGeometry.frenetTorsion α s) I :=
    (hκ1.pow 2).mul hα.contDiffOn_frenetTorsion
  refine hα.contDiffOn_deriv_frenetCurvature.div hden fun s hs ↦ ?_
  exact mul_ne_zero (pow_ne_zero 2 (hα.curvature_pos hs).ne') (hτ s hs)

/-- When $\tau_\alpha$ has no zeros on $I$, the osculating binormal coefficient
$\kappa'_\alpha / (\kappa_\alpha^2 \tau_\alpha)$ is differentiable on $I$. -/
theorem differentiableOn_osculatingBinormalCoeff {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I)
    (hτ : ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s ≠ 0) :
    DifferentiableOn ℝ
      (fun s ↦ deriv (InnerProductGeometry.frenetCurvature α) s /
        (InnerProductGeometry.frenetCurvature α s ^ 2 *
          InnerProductGeometry.frenetTorsion α s)) I :=
  (hα.contDiffOn_osculatingBinormalCoeff hτ).differentiableOn one_ne_zero

end IsEuclideanFrenetCurveOn

private lemma hasDerivAt_curveTangent_unitSpeed {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (InnerProductGeometry.curveTangent α)
      (InnerProductGeometry.frenetCurvature α s • InnerProductGeometry.principalNormal α s) s := by
  simpa [hα.unitSpeed hs] using
    InnerProductGeometry.hasDerivAt_curveTangent ((hα.contDiffAt hs).of_le (by norm_num))
      (hα.deriv_ne_zero hs)

private lemma hasDerivAt_principalNormal_unitSpeed {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (InnerProductGeometry.principalNormal α)
      (-(InnerProductGeometry.frenetCurvature α s) • InnerProductGeometry.curveTangent α s +
        InnerProductGeometry.frenetTorsion α s • InnerProductGeometry.curveBinormal α s) s := by
  simpa [hα.unitSpeed hs] using
    InnerProductGeometry.hasDerivAt_principalNormal ((hα.contDiffAt hs).of_le (by norm_num))
      (hα.deriv_ne_zero hs) (hα.curveNormalAccel_ne_zero hs)

private lemma hasDerivAt_curveBinormal_unitSpeed {α : ℝ → ℝ³} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (InnerProductGeometry.curveBinormal α)
      (-(InnerProductGeometry.frenetTorsion α s) • InnerProductGeometry.principalNormal α s) s := by
  simpa [hα.unitSpeed hs] using
    InnerProductGeometry.hasDerivAt_curveBinormal ((hα.contDiffAt hs).of_le (by norm_num))
      (hα.deriv_ne_zero hs) (hα.curveNormalAccel_ne_zero hs)

/-! ### Planar Curve Characterization -/

/-- **Planar curve characterization in $\mathbb{R}^3$**: a standing Euclidean Frenet curve
$\alpha : \mathbb{R} \to \mathbb{R}^3$ on an open connected domain $I$ lies in an affine plane
$\{p \in \mathbb{R}^3 : \langle p, u \rangle = c\}$ (with $\|u\| = 1$) if and only if its
torsion $\tau_\alpha$ vanishes identically on $I$. -/
theorem euclidean_planar_iff_torsion_eq_zero {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I) :
    (∃ (u : EuclideanSpace ℝ (Fin 3)) (c : ℝ), ‖u‖ = 1 ∧ ∀ s ∈ I, ⟪α s, u⟫_ℝ = c) ↔
      ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s = 0 := by
  refine ⟨fun ⟨u, c, hu1, hplane⟩ s hs ↦ ?_, fun hτ ↦ ?_⟩
  · have hd1 : ∀ r ∈ I, ⟪InnerProductGeometry.curveTangent α r, u⟫_ℝ = 0 := fun r hr ↦ by
      have hαr : HasDerivAt α (deriv α r) r :=
        ((hα.contDiffAt hr).differentiableAt (by norm_num)).hasDerivAt
      have hin : HasDerivAt (fun t ↦ ⟪α t, u⟫_ℝ) ⟪deriv α r, u⟫_ℝ r := by
        simpa using hαr.inner ℝ (hasDerivAt_const r u)
      have h0 := hin.unique ((hasDerivAt_const r c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hα.isOpen.mem_nhds hr) hplane))
      rwa [hα.curveTangent_eq_deriv hr]
    have hd2 : ∀ r ∈ I, ⟪InnerProductGeometry.principalNormal α r, u⟫_ℝ = 0 := fun r hr ↦ by
      have hTr := hasDerivAt_curveTangent_unitSpeed hα hr
      have hin : HasDerivAt (fun t ↦ ⟪InnerProductGeometry.curveTangent α t, u⟫_ℝ)
          (InnerProductGeometry.frenetCurvature α r *
            ⟪InnerProductGeometry.principalNormal α r, u⟫_ℝ) r := by
        simpa [real_inner_smul_left] using hTr.inner ℝ (hasDerivAt_const r u)
      have h0 := hin.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hα.isOpen.mem_nhds hr) hd1))
      exact (mul_eq_zero.mp h0).resolve_left (hα.curvature_pos hr).ne'
    have hNs := hasDerivAt_principalNormal_unitSpeed hα hs
    have hin : HasDerivAt (fun t ↦ ⟪InnerProductGeometry.principalNormal α t, u⟫_ℝ)
        (-InnerProductGeometry.frenetCurvature α s *
            ⟪InnerProductGeometry.curveTangent α s, u⟫_ℝ +
          InnerProductGeometry.frenetTorsion α s *
            ⟪InnerProductGeometry.curveBinormal α s, u⟫_ℝ) s := by
      simpa [inner_add_left, real_inner_smul_left] using hNs.inner ℝ (hasDerivAt_const s u)
    have h0 := hin.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hd2))
    rw [hd1 s hs, mul_zero, zero_add] at h0
    have hreg := hα.deriv_ne_zero hs
    have hacc := hα.curveNormalAccel_ne_zero hs
    have hu_eq : u = ⟪InnerProductGeometry.curveBinormal α s, u⟫_ℝ •
        InnerProductGeometry.curveBinormal α s := by
      simpa [← InnerProductGeometry.curveBinormal_def, hd2 s hs] using
        ((TauCeti.cross_orthonormal (InnerProductGeometry.norm_curveTangent hreg)
          (InnerProductGeometry.norm_principalNormal hacc)
          (InnerProductGeometry.inner_curveTangent_principalNormal α s)).2.2.2 u).mp
          (hd1 s hs)
    have hBu_ne : ⟪InnerProductGeometry.curveBinormal α s, u⟫_ℝ ≠ 0 := fun hzero ↦ by
      rw [hzero, zero_smul] at hu_eq
      rw [hu_eq, norm_zero] at hu1
      exact one_ne_zero hu1.symm
    exact (mul_eq_zero.mp h0).resolve_right hBu_ne
  · have hB_has : ∀ s ∈ I, HasDerivAt (InnerProductGeometry.curveBinormal α) 0 s := fun s hs ↦ by
      simpa [hτ s hs] using hasDerivAt_curveBinormal_unitSpeed hα hs
    obtain ⟨u, hu⟩ := hα.isOpen.exists_is_const_of_deriv_eq_zero hα.isPreconnected
      (fun s hs ↦ (hB_has s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hB_has s hs).deriv)
    obtain ⟨s₀, hs₀⟩ := hα.nonempty
    have hu1 : ‖u‖ = 1 := by
      rw [← hu s₀ hs₀]
      exact InnerProductGeometry.norm_curveBinormal (hα.deriv_ne_zero hs₀)
        (hα.curveNormalAccel_ne_zero hs₀)
    have hf_has : ∀ s ∈ I, HasDerivAt (fun t ↦ ⟪α t, u⟫_ℝ) 0 s := fun s hs ↦ by
      have hαs : HasDerivAt α (deriv α s) s :=
        ((hα.contDiffAt hs).differentiableAt (by norm_num)).hasDerivAt
      refine (hαs.inner ℝ (hasDerivAt_const s u)).congr_deriv ?_
      rw [inner_zero_right, zero_add, ← hu s hs, ← hα.curveTangent_eq_deriv hs,
        InnerProductGeometry.inner_curveTangent_curveBinormal]
    obtain ⟨c, hc⟩ := hα.isOpen.exists_is_const_of_deriv_eq_zero hα.isPreconnected
      (fun s hs ↦ (hf_has s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hf_has s hs).deriv)
    exact ⟨u, c, hu1, hc⟩

/-! ### Osculating Sphere Center and Fixed-Radius Sphere Characterization -/

/-- The Euclidean osculating sphere center along a space curve $\alpha : \mathbb{R} \to
\mathbb{R}^3$ at parameter $s$:
$$\beta(s) = \alpha(s) + \frac{1}{\kappa(s)} N(s) -
\frac{\kappa'(s)}{\kappa(s)^2 \tau(s)} B(s).$$ -/
noncomputable def euclideanOsculatingCenter (α : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  α s + (InnerProductGeometry.frenetCurvature α s)⁻¹ • InnerProductGeometry.principalNormal α s -
    (deriv (InnerProductGeometry.frenetCurvature α) s /
      (InnerProductGeometry.frenetCurvature α s ^ 2 *
        InnerProductGeometry.frenetTorsion α s)) •
      InnerProductGeometry.curveBinormal α s

/-- Definitional unfolding of `euclideanOsculatingCenter`. -/
lemma euclideanOsculatingCenter_def (α : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    euclideanOsculatingCenter α s =
      α s +
        (InnerProductGeometry.frenetCurvature α s)⁻¹ • InnerProductGeometry.principalNormal α s -
        (deriv (InnerProductGeometry.frenetCurvature α) s /
          (InnerProductGeometry.frenetCurvature α s ^ 2 *
            InnerProductGeometry.frenetTorsion α s)) •
          InnerProductGeometry.curveBinormal α s := by
  rfl

/-- Derivative formula (`HasDerivAt`) for `euclideanOsculatingCenter` along a standing
Euclidean Frenet curve with nonvanishing torsion. -/
theorem hasDerivAt_euclideanOsculatingCenter {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I)
    (hτ : ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s ≠ 0) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (euclideanOsculatingCenter α)
      ((InnerProductGeometry.frenetTorsion α s / InnerProductGeometry.frenetCurvature α s -
          deriv (fun u ↦ deriv (InnerProductGeometry.frenetCurvature α) u /
            (InnerProductGeometry.frenetCurvature α u ^ 2 *
              InnerProductGeometry.frenetTorsion α u)) s) •
        InnerProductGeometry.curveBinormal α s) s := by
  let κ := InnerProductGeometry.frenetCurvature α
  let τ := InnerProductGeometry.frenetTorsion α
  let T := InnerProductGeometry.curveTangent α
  let N := InnerProductGeometry.principalNormal α
  let B := InnerProductGeometry.curveBinormal α
  let ρ : ℝ → ℝ := fun u ↦ deriv κ u / (κ u ^ 2 * τ u)
  have hκ0 : κ s ≠ 0 := (hα.curvature_pos hs).ne'
  have hτ0 : τ s ≠ 0 := hτ s hs
  have hα_has : HasDerivAt α (T s) s := by
    change HasDerivAt α (InnerProductGeometry.curveTangent α s) s
    rw [hα.curveTangent_eq_deriv hs]
    exact ((hα.contDiffAt hs).differentiableAt (by norm_num)).hasDerivAt
  have hκ_has : HasDerivAt κ (deriv κ s) s :=
    (hα.differentiableOn_frenetCurvature.differentiableAt (hα.isOpen.mem_nhds hs)).hasDerivAt
  have hκinv_has : HasDerivAt (fun u ↦ (κ u)⁻¹) (-deriv κ s / κ s ^ 2) s :=
    hκ_has.inv hκ0
  have hN_has : HasDerivAt N (-κ s • T s + τ s • B s) s :=
    hasDerivAt_principalNormal_unitSpeed hα hs
  have hρ_has : HasDerivAt ρ (deriv ρ s) s :=
    ((hα.differentiableOn_osculatingBinormalCoeff hτ).differentiableAt
      (hα.isOpen.mem_nhds hs)).hasDerivAt
  have hB_has : HasDerivAt B (-τ s • N s) s := hasDerivAt_curveBinormal_unitSpeed hα hs
  have hcenter_has := (hα_has.add (hκinv_has.smul hN_has)).sub (hρ_has.smul hB_has)
  change HasDerivAt (fun u ↦ α u + (κ u)⁻¹ • N u - ρ u • B u) _ s
  refine hcenter_has.congr_deriv ?_
  have hT_coeff : (1 : ℝ) + (κ s)⁻¹ * (-κ s) = 0 := by field_simp [hκ0]; ring
  have hN_coeff : (-deriv κ s / κ s ^ 2) - ρ s * (-τ s) = 0 := by
    dsimp [ρ]; field_simp [hκ0, hτ0]; ring
  have hB_coeff : (κ s)⁻¹ * τ s - deriv ρ s = τ s / κ s - deriv ρ s := by ring
  rw [smul_add, smul_smul, smul_smul, smul_smul]
  calc
    T s + (((κ s)⁻¹ * (-κ s)) • T s + ((κ s)⁻¹ * τ s) • B s + (-deriv κ s / κ s ^ 2) • N s) -
        ((ρ s * (-τ s)) • N s + deriv ρ s • B s)
      = ((1 : ℝ) + (κ s)⁻¹ * (-κ s)) • T s +
          ((-deriv κ s / κ s ^ 2) - ρ s * (-τ s)) • N s +
          ((κ s)⁻¹ * τ s - deriv ρ s) • B s := by module
    _ = (τ s / κ s - deriv ρ s) • B s := by
      rw [hT_coeff, hN_coeff, hB_coeff, zero_smul, zero_smul, zero_add, zero_add]

/-- Derivative formula (`deriv`) for `euclideanOsculatingCenter` along a standing Euclidean
Frenet curve with nonvanishing torsion. -/
theorem deriv_euclideanOsculatingCenter {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I)
    (hτ : ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s ≠ 0) {s : ℝ} (hs : s ∈ I) :
    deriv (euclideanOsculatingCenter α) s =
      (InnerProductGeometry.frenetTorsion α s / InnerProductGeometry.frenetCurvature α s -
          deriv (fun u ↦ deriv (InnerProductGeometry.frenetCurvature α) u /
            (InnerProductGeometry.frenetCurvature α u ^ 2 *
              InnerProductGeometry.frenetTorsion α u)) s) •
        InnerProductGeometry.curveBinormal α s :=
  (hasDerivAt_euclideanOsculatingCenter hα hτ hs).deriv

/-- If a standing Euclidean Frenet curve $\alpha$ with $\tau_\alpha \neq 0$ lies on the sphere
`Metric.sphere c₀ R`, then $c_0$ equals `euclideanOsculatingCenter α s` at every $s \in I$. -/
theorem euclidean_eq_osculatingCenter_of_mem_sphere {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} {c₀ : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hα : IsEuclideanFrenetCurveOn α I)
    (hτ : ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s ≠ 0)
    (hsph : ∀ s ∈ I, α s ∈ Metric.sphere c₀ R) {s : ℝ} (hs : s ∈ I) :
    c₀ = euclideanOsculatingCenter α s := by
  let κ := InnerProductGeometry.frenetCurvature α
  let τ := InnerProductGeometry.frenetTorsion α
  let T := InnerProductGeometry.curveTangent α
  let N := InnerProductGeometry.principalNormal α
  let B := InnerProductGeometry.curveBinormal α
  have hsq : ∀ r ∈ I, ‖α r - c₀‖ ^ 2 = R ^ 2 := fun r hr ↦ by
    rw [← dist_eq_norm, Metric.mem_sphere.mp (hsph r hr)]
  have hT_inner : ∀ r ∈ I, ⟪α r - c₀, T r⟫_ℝ = 0 := fun r hr ↦ by
    have hαr : HasDerivAt (fun t ↦ α t - c₀) (T r) r := by
      change HasDerivAt (fun t ↦ α t - c₀) (InnerProductGeometry.curveTangent α r) r
      rw [hα.curveTangent_eq_deriv hr]
      exact (((hα.contDiffAt hr).differentiableAt (by norm_num)).hasDerivAt).sub_const c₀
    have h0 := hαr.norm_sq.unique ((hasDerivAt_const r (R ^ 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hα.isOpen.mem_nhds hr) hsq))
    linarith
  have hN_inner : ∀ r ∈ I, ⟪α r - c₀, N r⟫_ℝ = -(κ r)⁻¹ := fun r hr ↦ by
    have hαr : HasDerivAt (fun t ↦ α t - c₀) (T r) r := by
      change HasDerivAt (fun t ↦ α t - c₀) (InnerProductGeometry.curveTangent α r) r
      rw [hα.curveTangent_eq_deriv hr]
      exact (((hα.contDiffAt hr).differentiableAt (by norm_num)).hasDerivAt).sub_const c₀
    have hTr := hasDerivAt_curveTangent_unitSpeed hα hr
    have h0 := (hαr.inner ℝ hTr).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hα.isOpen.mem_nhds hr) hT_inner))
    have hTT : ⟪T r, T r⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, InnerProductGeometry.norm_curveTangent (hα.deriv_ne_zero hr),
        one_pow]
    rw [real_inner_smul_right, hTT] at h0
    have hκr : κ r ≠ 0 := (hα.curvature_pos hr).ne'
    field_simp [hκr]
    linarith
  have hB_inner : ⟪α s - c₀, B s⟫_ℝ = deriv κ s / (κ s ^ 2 * τ s) := by
    have hαs : HasDerivAt (fun t ↦ α t - c₀) (T s) s := by
      change HasDerivAt (fun t ↦ α t - c₀) (InnerProductGeometry.curveTangent α s) s
      rw [hα.curveTangent_eq_deriv hs]
      exact (((hα.contDiffAt hs).differentiableAt (by norm_num)).hasDerivAt).sub_const c₀
    have hNs := hasDerivAt_principalNormal_unitSpeed hα hs
    have hlhs : HasDerivAt (fun t ↦ ⟪α t - c₀, N t⟫_ℝ) (τ s * ⟪α s - c₀, B s⟫_ℝ) s := by
      refine (hαs.inner ℝ hNs).congr_deriv ?_
      rw [InnerProductGeometry.inner_curveTangent_principalNormal, add_zero, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, hT_inner s hs]
      ring
    have hκs_has : HasDerivAt κ (deriv κ s) s :=
      (hα.differentiableOn_frenetCurvature.differentiableAt
        (hα.isOpen.mem_nhds hs)).hasDerivAt
    have hrhs : HasDerivAt (fun t ↦ -(κ t)⁻¹) (deriv κ s / κ s ^ 2) s := by
      simpa [neg_div, neg_neg] using (hκs_has.fun_inv (hα.curvature_pos hs).ne').fun_neg
    have heq := hlhs.unique (hrhs.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hN_inner))
    have hτ0 : τ s ≠ 0 := hτ s hs
    calc
      ⟪α s - c₀, B s⟫_ℝ = (τ s * ⟪α s - c₀, B s⟫_ℝ) / τ s := by
        rw [mul_div_cancel_left₀ _ hτ0]
      _ = (deriv κ s / κ s ^ 2) / τ s := by rw [heq]
      _ = deriv κ s / (κ s ^ 2 * τ s) := by ring
  let b := InnerProductGeometry.frenetOrthonormalBasis (hα.deriv_ne_zero hs)
    (hα.curveNormalAccel_ne_zero hs)
  have hrepr : c₀ - α s =
      ⟪T s, c₀ - α s⟫_ℝ • T s + ⟪N s, c₀ - α s⟫_ℝ • N s + ⟪B s, c₀ - α s⟫_ℝ • B s := by
    simpa [b, Fin.sum_univ_three, add_assoc] using (b.sum_repr' (c₀ - α s)).symm
  have hTc : ⟪T s, c₀ - α s⟫_ℝ = 0 := by
    rw [real_inner_comm, ← neg_sub (α s) c₀, inner_neg_left, hT_inner s hs, neg_zero]
  have hNc : ⟪N s, c₀ - α s⟫_ℝ = (κ s)⁻¹ := by
    rw [real_inner_comm, ← neg_sub (α s) c₀, inner_neg_left, hN_inner s hs, neg_neg]
  have hBc : ⟪B s, c₀ - α s⟫_ℝ = -(deriv κ s / (κ s ^ 2 * τ s)) := by
    rw [real_inner_comm, ← neg_sub (α s) c₀, inner_neg_left, hB_inner]
  rw [hTc, hNc, hBc, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg] at hrepr
  dsimp only [κ, τ, N, B] at hrepr
  rw [euclideanOsculatingCenter_def, add_sub_assoc, ← hrepr]
  abel

private lemma norm_sq_osculatingOffset (α : ℝ → ℝ³) (s : ℝ) (hreg : deriv α s ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α s ≠ 0) :
    ‖(InnerProductGeometry.frenetCurvature α s)⁻¹ • InnerProductGeometry.principalNormal α s -
      (deriv (InnerProductGeometry.frenetCurvature α) s /
        (InnerProductGeometry.frenetCurvature α s ^ 2 *
          InnerProductGeometry.frenetTorsion α s)) •
        InnerProductGeometry.curveBinormal α s‖ ^ 2 =
      1 / InnerProductGeometry.frenetCurvature α s ^ 2 +
        deriv (InnerProductGeometry.frenetCurvature α) s ^ 2 /
          (InnerProductGeometry.frenetCurvature α s ^ 4 *
            InnerProductGeometry.frenetTorsion α s ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    InnerProductGeometry.norm_principalNormal hacc,
    InnerProductGeometry.norm_curveBinormal hreg hacc,
    InnerProductGeometry.inner_principalNormal_curveBinormal,
    InnerProductGeometry.inner_curveBinormal_principalNormal]
  ring

/-- **Fixed-radius sphere necessity**: if a standing Euclidean Frenet curve $\alpha$ with
nonvanishing torsion $\tau_\alpha \neq 0$ lies on a sphere of center $c_0$ and radius $R > 0$,
then along $I$ it satisfies
$$\frac{1}{\kappa_\alpha^2} + \frac{(\kappa'_\alpha)^2}{\kappa_\alpha^4 \tau_\alpha^2} = R^2.$$ -/
theorem euclidean_sphere_eq_es {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    {c₀ : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hα : IsEuclideanFrenetCurveOn α I)
    (hτ : ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s ≠ 0)
    (hR : 0 < R) (hsph : ∀ s ∈ I, α s ∈ Metric.sphere c₀ R) :
    ∀ s ∈ I,
      1 / InnerProductGeometry.frenetCurvature α s ^ 2 +
        deriv (InnerProductGeometry.frenetCurvature α) s ^ 2 /
          (InnerProductGeometry.frenetCurvature α s ^ 4 *
            InnerProductGeometry.frenetTorsion α s ^ 2) = R ^ 2 := by
  intro s hs
  have hc₀ := euclidean_eq_osculatingCenter_of_mem_sphere hα hτ hsph hs
  have hdist_eq : ‖euclideanOsculatingCenter α s - α s‖ = R := by
    rw [← hc₀, norm_sub_rev, ← dist_eq_norm, Metric.mem_sphere.mp (hsph s hs)]
  have hdist : ‖euclideanOsculatingCenter α s - α s‖ ^ 2 = R ^ 2 :=
    (sq_eq_sq₀ (norm_nonneg _) hR.le).mpr hdist_eq
  have hoff : euclideanOsculatingCenter α s - α s =
      (InnerProductGeometry.frenetCurvature α s)⁻¹ • InnerProductGeometry.principalNormal α s -
        (deriv (InnerProductGeometry.frenetCurvature α) s /
          (InnerProductGeometry.frenetCurvature α s ^ 2 *
            InnerProductGeometry.frenetTorsion α s)) •
          InnerProductGeometry.curveBinormal α s := by
    rw [euclideanOsculatingCenter_def]; abel
  rw [hoff, norm_sq_osculatingOffset α s (hα.deriv_ne_zero hs)
    (hα.curveNormalAccel_ne_zero hs)] at hdist
  exact hdist

/-- **Fixed-radius sphere converse under $\kappa' \neq 0$**: if a standing Euclidean Frenet curve
$\alpha$ on $I$ has $\tau_\alpha \neq 0$, $\kappa'_\alpha \neq 0$, and satisfies
$\frac{1}{\kappa_\alpha^2} + \frac{(\kappa'_\alpha)^2}{\kappa_\alpha^4 \tau_\alpha^2} = R^2$
for some $R > 0$, then $\alpha(I)$ lies on a sphere of radius $R$. -/
theorem euclidean_mem_sphere_of_es {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {R : ℝ}
    (hα : IsEuclideanFrenetCurveOn α I)
    (hτ : ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (InnerProductGeometry.frenetCurvature α) s ≠ 0)
    (hR : 0 < R)
    (hes : ∀ s ∈ I,
      1 / InnerProductGeometry.frenetCurvature α s ^ 2 +
        deriv (InnerProductGeometry.frenetCurvature α) s ^ 2 /
          (InnerProductGeometry.frenetCurvature α s ^ 4 *
            InnerProductGeometry.frenetTorsion α s ^ 2) = R ^ 2) :
    ∃ c₀ : EuclideanSpace ℝ (Fin 3), ∀ s ∈ I, α s ∈ Metric.sphere c₀ R := by
  let κ := InnerProductGeometry.frenetCurvature α
  let τ := InnerProductGeometry.frenetTorsion α
  let ρ : ℝ → ℝ := fun u ↦ deriv κ u / (κ u ^ 2 * τ u)
  have hβ_has : ∀ s ∈ I, HasDerivAt (euclideanOsculatingCenter α) 0 s := fun s hs ↦ by
    have hκ0 : κ s ≠ 0 := (hα.curvature_pos hs).ne'
    have hτ0 : τ s ≠ 0 := hτ s hs
    have hκ_has : HasDerivAt κ (deriv κ s) s :=
      (hα.differentiableOn_frenetCurvature.differentiableAt
        (hα.isOpen.mem_nhds hs)).hasDerivAt
    have hρ_has : HasDerivAt ρ (deriv ρ s) s :=
      ((hα.differentiableOn_osculatingBinormalCoeff hτ).differentiableAt
        (hα.isOpen.mem_nhds hs)).hasDerivAt
    have hterm1 : HasDerivAt (fun u ↦ 1 / κ u ^ 2) (-2 * deriv κ s / κ s ^ 3) s := by
      have hsq : HasDerivAt (fun u ↦ κ u ^ 2) (2 * κ s * deriv κ s) s := by
        simpa [mul_assoc] using hκ_has.fun_pow 2
      simpa [one_div] using (hsq.fun_inv (pow_ne_zero 2 hκ0)).congr_deriv (by field_simp [hκ0])
    have hterm2 : HasDerivAt (fun u ↦ ρ u ^ 2) (2 * ρ s * deriv ρ s) s := by
      simpa [mul_assoc] using hρ_has.fun_pow 2
    have hsum_eq : ∀ u ∈ I, 1 / κ u ^ 2 + ρ u ^ 2 = R ^ 2 := fun u hu ↦ by
      calc
        1 / κ u ^ 2 + ρ u ^ 2 = 1 / κ u ^ 2 + deriv κ u ^ 2 / (κ u ^ 4 * τ u ^ 2) := by
          dsimp [ρ]; ring
        _ = R ^ 2 := hes u hu
    have h0 := (hterm1.add hterm2).unique ((hasDerivAt_const s (R ^ 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hsum_eq))
    have hfactor : 2 * ρ s * (deriv ρ s - τ s / κ s) = 0 := by
      dsimp [ρ] at h0 ⊢
      calc
        2 * (deriv κ s / (κ s ^ 2 * τ s)) * (deriv ρ s - τ s / κ s)
          = -2 * deriv κ s / κ s ^ 3 + 2 * (deriv κ s / (κ s ^ 2 * τ s)) * deriv ρ s := by
          field_simp [hκ0, hτ0]; ring
        _ = 0 := h0
    have hρ0 : 2 * ρ s ≠ 0 := by
      dsimp [ρ]
      exact mul_ne_zero two_ne_zero
        (div_ne_zero (hκ' s hs) (mul_ne_zero (pow_ne_zero 2 hκ0) hτ0))
    have hes2 : τ s / κ s - deriv ρ s = 0 := by
      linarith [(mul_eq_zero.mp hfactor).resolve_left hρ0]
    simpa [κ, τ, ρ, hes2] using hasDerivAt_euclideanOsculatingCenter hα hτ hs
  obtain ⟨c₀, hc₀⟩ := hα.isOpen.exists_is_const_of_deriv_eq_zero hα.isPreconnected
    (fun s hs ↦ (hβ_has s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hβ_has s hs).deriv)
  refine ⟨c₀, fun s hs ↦ ?_⟩
  rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hR.le, norm_sub_rev,
    ← hc₀ s hs]
  have hoff : euclideanOsculatingCenter α s - α s =
      (κ s)⁻¹ • InnerProductGeometry.principalNormal α s -
        ρ s • InnerProductGeometry.curveBinormal α s := by
    rw [euclideanOsculatingCenter_def]; abel
  rw [hoff, norm_sq_osculatingOffset α s (hα.deriv_ne_zero hs)
    (hα.curveNormalAccel_ne_zero hs)]
  exact hes s hs

/-! ### Unknown-Radius Spherical Curve Characterization -/

/-- **Unknown-radius spherical curve characterization**: a standing Euclidean Frenet curve
$\alpha : \mathbb{R} \to \mathbb{R}^3$ on an open connected domain $I$ with nonvanishing torsion
$\tau_\alpha \neq 0$ lies on some sphere of positive radius in $\mathbb{R}^3$ if and only if
$$\frac{\tau_\alpha}{\kappa_\alpha} -
\left(\frac{\kappa'_\alpha}{\kappa_\alpha^2 \tau_\alpha}\right)' = 0$$
identically on $I$ (with no nonvanishing assumption on $\kappa'_\alpha$). -/
theorem euclidean_spherical_iff_es2 {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hα : IsEuclideanFrenetCurveOn α I)
    (hτ : ∀ s ∈ I, InnerProductGeometry.frenetTorsion α s ≠ 0) :
    (∃ (c₀ : EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 < R ∧ ∀ s ∈ I, α s ∈ Metric.sphere c₀ R) ↔
      ∀ s ∈ I,
        InnerProductGeometry.frenetTorsion α s / InnerProductGeometry.frenetCurvature α s -
          deriv (fun u ↦ deriv (InnerProductGeometry.frenetCurvature α) u /
            (InnerProductGeometry.frenetCurvature α u ^ 2 *
              InnerProductGeometry.frenetTorsion α u)) s = 0 := by
  refine ⟨fun ⟨c₀, _, _, hsph⟩ s hs ↦ ?_, fun hes2 ↦ ?_⟩
  · have hc₀ : ∀ r ∈ I, euclideanOsculatingCenter α r = c₀ := fun r hr ↦
      (euclidean_eq_osculatingCenter_of_mem_sphere hα hτ hsph hr).symm
    have hβ_has := hasDerivAt_euclideanOsculatingCenter hα hτ hs
    have h0 := hβ_has.unique ((hasDerivAt_const s c₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hc₀))
    have hB_ne : InnerProductGeometry.curveBinormal α s ≠ 0 := by
      rw [← norm_ne_zero_iff]
      rw [InnerProductGeometry.norm_curveBinormal (hα.deriv_ne_zero hs)
        (hα.curveNormalAccel_ne_zero hs)]
      exact one_ne_zero
    exact smul_eq_zero.mp h0 |>.resolve_right hB_ne
  · have hβ_has : ∀ s ∈ I, HasDerivAt (euclideanOsculatingCenter α) 0 s := fun s hs ↦ by
      simpa [hes2 s hs] using hasDerivAt_euclideanOsculatingCenter hα hτ hs
    obtain ⟨c₀, hc₀⟩ := hα.isOpen.exists_is_const_of_deriv_eq_zero hα.isPreconnected
      (fun s hs ↦ (hβ_has s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hβ_has s hs).deriv)
    have hperp : ∀ s ∈ I, ⟪α s - c₀, InnerProductGeometry.curveTangent α s⟫_ℝ = 0 := fun s hs ↦ by
      have hdiff : α s - c₀ =
          -((InnerProductGeometry.frenetCurvature α s)⁻¹ •
              InnerProductGeometry.principalNormal α s) +
            (deriv (InnerProductGeometry.frenetCurvature α) s /
              (InnerProductGeometry.frenetCurvature α s ^ 2 *
                InnerProductGeometry.frenetTorsion α s)) •
              InnerProductGeometry.curveBinormal α s := by
        rw [← hc₀ s hs, euclideanOsculatingCenter_def]; abel
      rw [hdiff, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
        InnerProductGeometry.inner_principalNormal_curveTangent,
        InnerProductGeometry.inner_curveBinormal_curveTangent]
      ring
    have hdist_has : ∀ s ∈ I, HasDerivAt (fun t ↦ ‖α t - c₀‖ ^ 2) 0 s := fun s hs ↦ by
      have hαs : HasDerivAt (fun t ↦ α t - c₀) (InnerProductGeometry.curveTangent α s) s := by
        rw [hα.curveTangent_eq_deriv hs]
        exact (((hα.contDiffAt hs).differentiableAt (by norm_num)).hasDerivAt).sub_const c₀
      simpa [hperp s hs] using hαs.norm_sq
    obtain ⟨Rsq, hRsq⟩ := hα.isOpen.exists_is_const_of_deriv_eq_zero hα.isPreconnected
      (fun s hs ↦ (hdist_has s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdist_has s hs).deriv)
    obtain ⟨s₀, hs₀⟩ := hα.nonempty
    have hRsq_pos : 0 < Rsq := by
      have hoff : euclideanOsculatingCenter α s₀ - α s₀ =
          (InnerProductGeometry.frenetCurvature α s₀)⁻¹ •
              InnerProductGeometry.principalNormal α s₀ -
            (deriv (InnerProductGeometry.frenetCurvature α) s₀ /
              (InnerProductGeometry.frenetCurvature α s₀ ^ 2 *
                InnerProductGeometry.frenetTorsion α s₀)) •
              InnerProductGeometry.curveBinormal α s₀ := by
        rw [euclideanOsculatingCenter_def]; abel
      have heq : Rsq =
          1 / InnerProductGeometry.frenetCurvature α s₀ ^ 2 +
            deriv (InnerProductGeometry.frenetCurvature α) s₀ ^ 2 /
              (InnerProductGeometry.frenetCurvature α s₀ ^ 4 *
                InnerProductGeometry.frenetTorsion α s₀ ^ 2) := by
        rw [← hRsq s₀ hs₀, norm_sub_rev, ← hc₀ s₀ hs₀, hoff,
          norm_sq_osculatingOffset α s₀ (hα.deriv_ne_zero hs₀)
            (hα.curveNormalAccel_ne_zero hs₀)]
      rw [heq]
      have h1 : 0 < 1 / InnerProductGeometry.frenetCurvature α s₀ ^ 2 :=
        div_pos one_pos (pow_pos (hα.curvature_pos hs₀) 2)
      have h2 : 0 ≤ deriv (InnerProductGeometry.frenetCurvature α) s₀ ^ 2 /
          (InnerProductGeometry.frenetCurvature α s₀ ^ 4 *
            InnerProductGeometry.frenetTorsion α s₀ ^ 2) := by positivity
      linarith
    refine ⟨c₀, √Rsq, Real.sqrt_pos.mpr hRsq_pos, fun s hs ↦ ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt hRsq_pos.le, hRsq s hs]

/-! ### Explicit Witnesses: Circular Helix Sharpness, Planar Circle, and Spherical Loxodrome -/

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫_ℝ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]
  ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The unit-speed circular helix
$s \mapsto (\cos(s/\sqrt{2}), \sin(s/\sqrt{2}), s/\sqrt{2})$ in $\mathbb{R}^3$. -/
noncomputable def unitSpeedHelix (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  InnerProductGeometry.circularHelix 1 1 (s / √2)

/-- Definitional unfolding of `unitSpeedHelix`. -/
lemma unitSpeedHelix_def (s : ℝ) :
    unitSpeedHelix s = InnerProductGeometry.circularHelix 1 1 (s / √2) := by
  rfl

/-- First coordinate of `unitSpeedHelix`. -/
@[simp, grind =]
lemma unitSpeedHelix_apply_zero (s : ℝ) : (unitSpeedHelix s).ofLp 0 = Real.cos (s / √2) := by
  simp [unitSpeedHelix_def]

/-- Second coordinate of `unitSpeedHelix`. -/
@[simp, grind =]
lemma unitSpeedHelix_apply_one (s : ℝ) : (unitSpeedHelix s).ofLp 1 = Real.sin (s / √2) := by
  simp [unitSpeedHelix_def]

/-- Third coordinate of `unitSpeedHelix`. -/
@[simp, grind =]
lemma unitSpeedHelix_apply_two (s : ℝ) : (unitSpeedHelix s).ofLp 2 = s / √2 := by
  simp [unitSpeedHelix_def]

private lemma unitSpeedHelix_eq_vec3 (s : ℝ) :
    unitSpeedHelix s = toLp 2 ![Real.cos (s / √2), Real.sin (s / √2), s / √2] := by
  rw [unitSpeedHelix_def, InnerProductGeometry.circularHelix_def]
  simp

private lemma deriv_unitSpeedHelix (s : ℝ) :
    deriv unitSpeedHelix s =
      toLp 2 ![-Real.sin (s / √2) / √2, Real.cos (s / √2) / √2, 1 / √2] := by
  rw [funext unitSpeedHelix_eq_vec3]
  have hid : HasDerivAt (fun u : ℝ ↦ u / √2) (1 / √2) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' s).div_const √2
  exact (hasDerivAt_vec3 ((hid.cos).congr_deriv (by ring)) ((hid.sin).congr_deriv (by ring))
    hid).deriv

private lemma deriv_deriv_unitSpeedHelix (s : ℝ) :
    deriv (deriv unitSpeedHelix) s =
      toLp 2 ![-Real.cos (s / √2) / 2, -Real.sin (s / √2) / 2, 0] := by
  rw [funext deriv_unitSpeedHelix]
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hid : HasDerivAt (fun u : ℝ ↦ u / √2) (1 / √2) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' s).div_const √2
  refine (hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const s (1 / √2))).deriv
  · refine ((hid.sin.neg).div_const √2).congr_deriv ?_
    calc
      -(Real.cos (s / √2) * (1 / √2)) / √2 = -Real.cos (s / √2) * ((1 / √2) / √2) := by ring
      _ = -Real.cos (s / √2) / 2 := by rw [div_div, hsq2]; ring
  · refine ((hid.cos).div_const √2).congr_deriv ?_
    calc
      -Real.sin (s / √2) * (1 / √2) / √2 = -Real.sin (s / √2) * ((1 / √2) / √2) := by ring
      _ = -Real.sin (s / √2) / 2 := by rw [div_div, hsq2]; ring

private lemma deriv3_unitSpeedHelix (s : ℝ) :
    deriv (deriv (deriv unitSpeedHelix)) s =
      toLp 2 ![Real.sin (s / √2) / (2 * √2), -Real.cos (s / √2) / (2 * √2), 0] := by
  rw [funext deriv_deriv_unitSpeedHelix]
  have hid : HasDerivAt (fun u : ℝ ↦ u / √2) (1 / √2) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' s).div_const √2
  refine (hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const s (0 : ℝ))).deriv
  · refine ((hid.cos.neg).div_const 2).congr_deriv ?_
    ring
  · refine ((hid.sin.neg).div_const 2).congr_deriv ?_
    ring

private lemma norm_deriv_unitSpeedHelix (s : ℝ) : ‖deriv unitSpeedHelix s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, deriv_unitSpeedHelix, norm_sq_toLp_vec3]
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  calc
    (-Real.sin (s / √2) / √2) ^ 2 + (Real.cos (s / √2) / √2) ^ 2 + (1 / √2) ^ 2
      = (Real.sin (s / √2) ^ 2 + Real.cos (s / √2) ^ 2 + 1) / √2 ^ 2 := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, hsq2]; norm_num

/-- The unit-speed circular helix `unitSpeedHelix` has constant curvature $1/2$. -/
@[simp, grind =]
theorem frenetCurvature_unitSpeedHelix (s : ℝ) :
    InnerProductGeometry.frenetCurvature unitSpeedHelix s = 1 / 2 := by
  have hc : ContDiff ℝ 4 unitSpeedHelix := by
    rw [funext unitSpeedHelix_def]
    exact (InnerProductGeometry.contDiff_circularHelix 1 1).comp (contDiff_id.div_const √2)
  rw [InnerProductGeometry.frenetCurvature_of_unitSpeed (hc.of_le (by norm_num)).contDiffAt
    (Filter.Eventually.of_forall norm_deriv_unitSpeedHelix)]
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [deriv_deriv_unitSpeedHelix, norm_sq_toLp_vec3]
  linear_combination (1 / 4 : ℝ) * Real.cos_sq_add_sin_sq (s / √2)

/-- The unit-speed circular helix `unitSpeedHelix` is a standing Euclidean Frenet curve on all
of $\mathbb{R}$. -/
theorem isEuclideanFrenetCurveOn_unitSpeedHelix :
    IsEuclideanFrenetCurveOn unitSpeedHelix Set.univ := by
  refine ⟨isOpen_univ, isConnected_univ, ?_, fun s _ ↦ norm_deriv_unitSpeedHelix s,
    fun s _ ↦ ?_⟩
  · rw [funext unitSpeedHelix_def]
    exact ((InnerProductGeometry.contDiff_circularHelix 1 1).comp
      (contDiff_id.div_const √2)).contDiffOn
  · rw [frenetCurvature_unitSpeedHelix]; norm_num

/-- The unit-speed circular helix `unitSpeedHelix` has constant torsion $1/2$. -/
@[simp, grind =]
theorem frenetTorsion_unitSpeedHelix (s : ℝ) :
    InnerProductGeometry.frenetTorsion unitSpeedHelix s = 1 / 2 := by
  have hα := isEuclideanFrenetCurveOn_unitSpeedHelix
  let W := toLp 2 (ofLp (deriv unitSpeedHelix s) ⨯₃ ofLp (deriv (deriv unitSpeedHelix) s))
  have hW_eq : W = toLp 2 ![Real.sin (s / √2) / (2 * √2), -Real.cos (s / √2) / (2 * √2),
      1 / (2 * √2)] := by
    dsimp [W]
    rw [deriv_unitSpeedHelix, deriv_deriv_unitSpeedHelix]
    ext i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
    · dsimp only [Fin.mk_one, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
    · dsimp only [Fin.reduceFinMk, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]
      linear_combination (1 / (2 * √2)) * Real.sin_sq_add_cos_sq (s / √2)
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hW_sq : ‖W‖ ^ 2 = 1 / 4 := by
    rw [hW_eq, norm_sq_toLp_vec3]
    calc
      (Real.sin (s / √2) / (2 * √2)) ^ 2 + (-Real.cos (s / √2) / (2 * √2)) ^ 2 +
          (1 / (2 * √2)) ^ 2
        = (Real.sin (s / √2) ^ 2 + Real.cos (s / √2) ^ 2 + 1) / (4 * √2 ^ 2) := by ring
      _ = 1 / 4 := by rw [Real.sin_sq_add_cos_sq, hsq2]; norm_num
  rw [InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div
    ((hα.contDiffAt (mem_univ s)).of_le (by norm_num)) (hα.deriv_ne_zero (mem_univ s))
    (hα.curveNormalAccel_ne_zero (mem_univ s))]
  change ⟪W, deriv (deriv (deriv unitSpeedHelix)) s⟫_ℝ / ‖W‖ ^ 2 = 1 / 2
  rw [hW_sq, hW_eq, deriv3_unitSpeedHelix, inner_toLp_vec3]
  calc
    (Real.sin (s / √2) / (2 * √2) * (Real.sin (s / √2) / (2 * √2)) +
        -Real.cos (s / √2) / (2 * √2) * (-Real.cos (s / √2) / (2 * √2)) +
        1 / (2 * √2) * 0) / (1 / 4)
      = ((Real.sin (s / √2) ^ 2 + Real.cos (s / √2) ^ 2) / (4 * √2 ^ 2)) / (1 / 4) := by ring
    _ = 1 / 2 := by rw [Real.sin_sq_add_cos_sq, hsq2]; norm_num

/-- The unit-speed circular helix `unitSpeedHelix` satisfies the constant-radius differential
relation with $R = 2$. -/
theorem unitSpeedHelix_satisfies_es (s : ℝ) :
    1 / InnerProductGeometry.frenetCurvature unitSpeedHelix s ^ 2 +
      deriv (InnerProductGeometry.frenetCurvature unitSpeedHelix) s ^ 2 /
        (InnerProductGeometry.frenetCurvature unitSpeedHelix s ^ 4 *
          InnerProductGeometry.frenetTorsion unitSpeedHelix s ^ 2) = (2 : ℝ) ^ 2 := by
  have hκfn : InnerProductGeometry.frenetCurvature unitSpeedHelix = fun _ ↦ (1 / 2 : ℝ) :=
    funext frenetCurvature_unitSpeedHelix
  have hκ' : deriv (InnerProductGeometry.frenetCurvature unitSpeedHelix) s = 0 := by
    rw [hκfn]; simp
  rw [frenetCurvature_unitSpeedHelix, frenetTorsion_unitSpeedHelix, hκ']
  norm_num

/-- **Sharpness of $\kappa' \neq 0$ in the fixed-radius sphere converse**: there exists a
standing Euclidean Frenet curve on $\mathbb{R}$ with nonvanishing torsion satisfying the
fixed-radius differential identity for $R = 2$ that is not contained in any sphere of
$\mathbb{R}^3$. -/
theorem exists_not_mem_sphere_of_es_without_deriv_ne_zero :
    ∃ (α : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsEuclideanFrenetCurveOn α Set.univ ∧
      (∀ s : ℝ, InnerProductGeometry.frenetTorsion α s ≠ 0) ∧
      (∀ s : ℝ,
        1 / InnerProductGeometry.frenetCurvature α s ^ 2 +
          deriv (InnerProductGeometry.frenetCurvature α) s ^ 2 /
            (InnerProductGeometry.frenetCurvature α s ^ 4 *
              InnerProductGeometry.frenetTorsion α s ^ 2) = (2 : ℝ) ^ 2) ∧
      ¬ ∃ (c₀ : EuclideanSpace ℝ (Fin 3)) (R : ℝ), ∀ s : ℝ, α s ∈ Metric.sphere c₀ R := by
  refine ⟨unitSpeedHelix, isEuclideanFrenetCurveOn_unitSpeedHelix,
    fun s ↦ by rw [frenetTorsion_unitSpeedHelix]; norm_num, unitSpeedHelix_satisfies_es, ?_⟩
  rintro ⟨c₀, R, hsph⟩
  let s : ℝ := √2 * (c₀.ofLp 2 + |R| + 1)
  have hdist : dist (unitSpeedHelix s) c₀ = R := Metric.mem_sphere.mp (hsph s)
  have hle : ‖(unitSpeedHelix s - c₀).ofLp 2‖ ≤ ‖unitSpeedHelix s - c₀‖ :=
    PiLp.norm_apply_le (unitSpeedHelix s - c₀) 2
  have h2 : (unitSpeedHelix s - c₀).ofLp 2 = |R| + 1 := by
    have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    simp only [PiLp.sub_apply, unitSpeedHelix_apply_two, s]
    field_simp [hsqrt_pos.ne']
    ring
  rw [← dist_eq_norm, hdist, h2, Real.norm_of_nonneg (by positivity)] at hle
  linarith [le_abs_self R]

/-- The planar unit circle `InnerProductGeometry.circularHelix 1 0` is a standing Euclidean
Frenet curve on $\mathbb{R}$ with zero torsion lying on both the unit sphere and the horizontal
plane $z = 0$. -/
theorem isEuclideanFrenetCurveOn_planarUnitCircle :
    IsEuclideanFrenetCurveOn (InnerProductGeometry.circularHelix 1 0) Set.univ ∧
      (∀ s : ℝ, InnerProductGeometry.frenetTorsion (InnerProductGeometry.circularHelix 1 0) s = 0) ∧
      (∀ s : ℝ, InnerProductGeometry.circularHelix 1 0 s ∈ Metric.sphere 0 1) ∧
      (∃ (u : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
        ‖u‖ = 1 ∧ ∀ s : ℝ, ⟪InnerProductGeometry.circularHelix 1 0 s, u⟫_ℝ = c) := by
  have hα : IsEuclideanFrenetCurveOn (InnerProductGeometry.circularHelix 1 0) Set.univ := by
    refine ⟨isOpen_univ, isConnected_univ,
      (InnerProductGeometry.contDiff_circularHelix 1 0).contDiffOn, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
    · have hc : InnerProductGeometry.circularHelix 1 0 =
          fun t ↦ (toLp 2 ![Real.cos t, Real.sin t, (0 : ℝ)] : ℝ³) := by
        ext t i; fin_cases i <;> simp [InnerProductGeometry.circularHelix_def]
      have hd : deriv (InnerProductGeometry.circularHelix 1 0) s =
          toLp 2 ![-Real.sin s, Real.cos s, 0] := by
        rw [hc]
        exact (hasDerivAt_vec3 ((Real.hasDerivAt_cos s).congr_deriv (by ring))
          (Real.hasDerivAt_sin s) (hasDerivAt_const s (0 : ℝ))).deriv
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, hd, norm_sq_toLp_vec3]
      linear_combination Real.sin_sq_add_cos_sq s
    · rw [InnerProductGeometry.frenetCurvature_circularHelix zero_lt_one]
      norm_num
  refine ⟨hα, fun s ↦ ?_, fun s ↦ ?_, ?_⟩
  · rw [InnerProductGeometry.frenetTorsion_circularHelix zero_lt_one]; ring
  · rw [Metric.mem_sphere, dist_zero_right]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, InnerProductGeometry.circularHelix_def, norm_sq_toLp_vec3]
    linear_combination Real.cos_sq_add_sin_sq s
  · refine ⟨toLp 2 ![0, 0, 1], 0, ?_, fun s ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, norm_sq_toLp_vec3]; norm_num
    · rw [InnerProductGeometry.circularHelix_def, inner_toLp_vec3]; ring

private noncomputable def loxodromePhi (s : ℝ) : ℝ := (3 / 5 : ℝ) * s

private noncomputable def loxodromeTheta (s : ℝ) : ℝ :=
  (4 / 3 : ℝ) *
    (Real.log (1 + Real.sin (loxodromePhi s)) - Real.log (Real.cos (loxodromePhi s)))

/-- A unit-speed spherical loxodrome on `Ioo (-1) 1` lying in the unit sphere of $\mathbb{R}^3$
with latitude angle $\varphi(s) = \frac{3}{5} s$ and longitude
$\theta(s) = \frac{4}{3} \log\frac{1 + \sin \varphi(s)}{\cos \varphi(s)}$. -/
noncomputable def sphericalLoxodrome (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2
    ![Real.cos (loxodromePhi s) * Real.cos (loxodromeTheta s),
      Real.cos (loxodromePhi s) * Real.sin (loxodromeTheta s),
      Real.sin (loxodromePhi s)]

/-- Definitional unfolding of `sphericalLoxodrome`. -/
lemma sphericalLoxodrome_def (s : ℝ) :
    sphericalLoxodrome s =
      toLp 2
        ![Real.cos ((3 / 5 : ℝ) * s) *
            Real.cos ((4 / 3 : ℝ) *
              (Real.log (1 + Real.sin ((3 / 5 : ℝ) * s)) -
                Real.log (Real.cos ((3 / 5 : ℝ) * s)))),
          Real.cos ((3 / 5 : ℝ) * s) *
            Real.sin ((4 / 3 : ℝ) *
              (Real.log (1 + Real.sin ((3 / 5 : ℝ) * s)) -
                Real.log (Real.cos ((3 / 5 : ℝ) * s)))),
          Real.sin ((3 / 5 : ℝ) * s)] := by
  rfl

private lemma sphericalLoxodrome_eq_lox (s : ℝ) :
    sphericalLoxodrome s =
      toLp 2
        ![Real.cos (loxodromePhi s) * Real.cos (loxodromeTheta s),
          Real.cos (loxodromePhi s) * Real.sin (loxodromeTheta s),
          Real.sin (loxodromePhi s)] := by
  rfl

/-- Every point of `sphericalLoxodrome` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem sphericalLoxodrome_mem_sphere (s : ℝ) : sphericalLoxodrome s ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, sphericalLoxodrome_eq_lox, norm_sq_toLp_vec3]
  calc
    (Real.cos (loxodromePhi s) * Real.cos (loxodromeTheta s)) ^ 2 +
        (Real.cos (loxodromePhi s) * Real.sin (loxodromeTheta s)) ^ 2 +
        Real.sin (loxodromePhi s) ^ 2
      = Real.cos (loxodromePhi s) ^ 2 *
          (Real.cos (loxodromeTheta s) ^ 2 + Real.sin (loxodromeTheta s) ^ 2) +
          Real.sin (loxodromePhi s) ^ 2 := by ring
    _ = Real.cos (loxodromePhi s) ^ 2 + Real.sin (loxodromePhi s) ^ 2 := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = 1 := Real.cos_sq_add_sin_sq _

private lemma loxodrome_cos_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.cos (loxodromePhi s) := by
  refine Real.cos_pos_of_mem_Ioo ?_
  constructor <;> dsimp [loxodromePhi] <;> linarith [Real.two_le_pi, hs.1, hs.2]

private lemma loxodrome_one_add_sin_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 + Real.sin (loxodromePhi s) := by
  have hcos2 : 0 < Real.cos (loxodromePhi s) ^ 2 := pow_pos (loxodrome_cos_pos hs) 2
  have h1 : (1 + Real.sin (loxodromePhi s)) * (1 - Real.sin (loxodromePhi s)) =
      Real.cos (loxodromePhi s) ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq (loxodromePhi s)
  nlinarith [Real.sin_le_one (loxodromePhi s)]

private lemma hasDerivAt_loxodromePhi (s : ℝ) :
    HasDerivAt loxodromePhi (3 / 5) s := by
  change HasDerivAt (fun u ↦ (3 / 5 : ℝ) * u) (3 / 5) s
  simpa using (hasDerivAt_id' s).const_mul (3 / 5 : ℝ)

private lemma hasDerivAt_loxodromeTheta {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt loxodromeTheta ((4 / 5 : ℝ) / Real.cos (loxodromePhi s)) s := by
  have hcos : Real.cos (loxodromePhi s) ≠ 0 := (loxodrome_cos_pos hs).ne'
  have hsin1 : 1 + Real.sin (loxodromePhi s) ≠ 0 := (loxodrome_one_add_sin_pos hs).ne'
  have hφ := hasDerivAt_loxodromePhi s
  have h1 : HasDerivAt (fun u ↦ Real.log (1 + Real.sin (loxodromePhi u)))
      (Real.cos (loxodromePhi s) * (3 / 5) / (1 + Real.sin (loxodromePhi s))) s :=
    (((hasDerivAt_const s (1 : ℝ)).add hφ.sin).congr_deriv (by ring)).log hsin1
  have h2 : HasDerivAt (fun u ↦ Real.log (Real.cos (loxodromePhi u)))
      (-Real.sin (loxodromePhi s) * (3 / 5) / Real.cos (loxodromePhi s)) s :=
    hφ.cos.log hcos
  have hcs : Real.cos (loxodromePhi s) ^ 2 = 1 - Real.sin (loxodromePhi s) ^ 2 :=
    Real.cos_sq' (loxodromePhi s)
  change HasDerivAt
    (fun u ↦ (4 / 3 : ℝ) *
      (Real.log (1 + Real.sin (loxodromePhi u)) - Real.log (Real.cos (loxodromePhi u)))) _ s
  refine ((h1.sub h2).const_mul (4 / 3 : ℝ)).congr_deriv ?_
  field_simp [hcos, hsin1]
  rw [hcs]
  ring

private noncomputable def loxETheta (s : ℝ) : ℝ³ :=
  toLp 2 ![-Real.sin (loxodromeTheta s), Real.cos (loxodromeTheta s), 0]

private noncomputable def loxEPhi (s : ℝ) : ℝ³ :=
  toLp 2 ![-Real.sin (loxodromePhi s) * Real.cos (loxodromeTheta s),
    -Real.sin (loxodromePhi s) * Real.sin (loxodromeTheta s), Real.cos (loxodromePhi s)]

private noncomputable def loxTan (s : ℝ) : ℝ³ :=
  (3 / 5 : ℝ) • loxEPhi s + (4 / 5 : ℝ) • loxETheta s

private noncomputable def loxNormal (s : ℝ) : ℝ³ :=
  (4 / 5 : ℝ) • loxEPhi s - (3 / 5 : ℝ) • loxETheta s

private noncomputable def loxKappaG (s : ℝ) : ℝ :=
  (4 / 5 : ℝ) * (Real.sin (loxodromePhi s) / Real.cos (loxodromePhi s))

private lemma hasDerivAt_loxodrome {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt sphericalLoxodrome (loxTan s) s := by
  have hφ := hasDerivAt_loxodromePhi s
  have hθ := hasDerivAt_loxodromeTheta hs
  have hcos : Real.cos (loxodromePhi s) ≠ 0 := (loxodrome_cos_pos hs).ne'
  rw [funext sphericalLoxodrome_eq_lox]
  refine (hasDerivAt_vec3 (hφ.cos.mul hθ.cos) (hφ.cos.mul hθ.sin) hφ.sin).congr_deriv ?_
  ext i
  fin_cases i
  · dsimp [loxTan, loxEPhi, loxETheta]
    field_simp [hcos]
  · dsimp [loxTan, loxEPhi, loxETheta]
    field_simp [hcos]
  · dsimp [loxTan, loxEPhi, loxETheta]
    ring

private lemma hasDerivAt_loxETheta {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt loxETheta (-(4 / 5 : ℝ) • sphericalLoxodrome s + loxKappaG s • loxEPhi s) s := by
  have hθ := hasDerivAt_loxodromeTheta hs
  have hcos : Real.cos (loxodromePhi s) ≠ 0 := (loxodrome_cos_pos hs).ne'
  have hcs : Real.cos (loxodromePhi s) ^ 2 = 1 - Real.sin (loxodromePhi s) ^ 2 :=
    Real.cos_sq' (loxodromePhi s)
  rw [funext fun u ↦ (rfl : loxETheta u = _)]
  refine (hasDerivAt_vec3 hθ.sin.neg hθ.cos (hasDerivAt_const s (0 : ℝ))).congr_deriv ?_
  ext i
  fin_cases i
  · dsimp [sphericalLoxodrome, loxKappaG, loxEPhi]
    field_simp [hcos]; rw [hcs]; ring
  · dsimp [sphericalLoxodrome, loxKappaG, loxEPhi]
    field_simp [hcos]; rw [hcs]; ring
  · dsimp [sphericalLoxodrome, loxKappaG, loxEPhi]
    field_simp [hcos]; ring

private lemma hasDerivAt_loxEPhi {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt loxEPhi (-(3 / 5 : ℝ) • sphericalLoxodrome s - loxKappaG s • loxETheta s) s := by
  have hφ := hasDerivAt_loxodromePhi s
  have hθ := hasDerivAt_loxodromeTheta hs
  have hcos : Real.cos (loxodromePhi s) ≠ 0 := (loxodrome_cos_pos hs).ne'
  rw [funext fun u ↦ (rfl : loxEPhi u = _)]
  refine (hasDerivAt_vec3 (hφ.sin.neg.mul hθ.cos) (hφ.sin.neg.mul hθ.sin) hφ.cos).congr_deriv ?_
  ext i
  fin_cases i
  · dsimp [sphericalLoxodrome, loxKappaG, loxETheta]
    field_simp [hcos]; ring
  · dsimp [sphericalLoxodrome, loxKappaG, loxETheta]
    field_simp [hcos]; ring
  · dsimp [sphericalLoxodrome, loxKappaG, loxETheta]
    ring

private lemma hasDerivAt_loxTan {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt loxTan (-sphericalLoxodrome s + loxKappaG s • loxNormal s) s := by
  have h1 := (hasDerivAt_loxEPhi hs).const_smul (3 / 5 : ℝ)
  have h2 := (hasDerivAt_loxETheta hs).const_smul (4 / 5 : ℝ)
  change HasDerivAt (fun u ↦ (3 / 5 : ℝ) • loxEPhi u + (4 / 5 : ℝ) • loxETheta u) _ s
  refine (h1.add h2).congr_deriv ?_
  dsimp [loxNormal]
  module

private lemma hasDerivAt_loxNormal {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt loxNormal (-loxKappaG s • loxTan s) s := by
  have h1 := (hasDerivAt_loxEPhi hs).const_smul (4 / 5 : ℝ)
  have h2 := (hasDerivAt_loxETheta hs).const_smul (3 / 5 : ℝ)
  change HasDerivAt (fun u ↦ (4 / 5 : ℝ) • loxEPhi u - (3 / 5 : ℝ) • loxETheta u) _ s
  refine (h1.sub h2).congr_deriv ?_
  dsimp [loxTan]
  module

private lemma hasDerivAt_loxKappaG {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt loxKappaG ((12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2) s := by
  have hφ := hasDerivAt_loxodromePhi s
  have hcos : Real.cos (loxodromePhi s) ≠ 0 := (loxodrome_cos_pos hs).ne'
  have hcs : Real.cos (loxodromePhi s) ^ 2 = 1 - Real.sin (loxodromePhi s) ^ 2 :=
    Real.cos_sq' (loxodromePhi s)
  change HasDerivAt
    (fun u ↦ (4 / 5 : ℝ) * (Real.sin (loxodromePhi u) / Real.cos (loxodromePhi u))) _ s
  refine ((hφ.sin.div hφ.cos hcos).const_mul (4 / 5 : ℝ)).congr_deriv ?_
  field_simp [hcos]
  rw [hcs]
  ring

private lemma loxFrame_orthonormal (s : ℝ) :
    ‖sphericalLoxodrome s‖ = 1 ∧ ‖loxTan s‖ = 1 ∧ ‖loxNormal s‖ = 1 ∧
      ⟪sphericalLoxodrome s, loxTan s⟫_ℝ = 0 ∧ ⟪sphericalLoxodrome s, loxNormal s⟫_ℝ = 0 ∧
      ⟪loxTan s, loxNormal s⟫_ℝ = 0 := by
  have hcsθ := Real.cos_sq_add_sin_sq (loxodromeTheta s)
  have her_norm : ‖sphericalLoxodrome s‖ = 1 := by
    have hm := sphericalLoxodrome_mem_sphere s
    rwa [Metric.mem_sphere, dist_zero_right] at hm
  have heθ_norm : ‖loxETheta s‖ ^ 2 = 1 := by
    rw [loxETheta, norm_sq_toLp_vec3]; linear_combination hcsθ
  have heφ_norm : ‖loxEPhi s‖ ^ 2 = 1 := by
    rw [loxEPhi, norm_sq_toLp_vec3]
    calc
      (-Real.sin (loxodromePhi s) * Real.cos (loxodromeTheta s)) ^ 2 +
          (-Real.sin (loxodromePhi s) * Real.sin (loxodromeTheta s)) ^ 2 +
          Real.cos (loxodromePhi s) ^ 2
        = Real.sin (loxodromePhi s) ^ 2 *
            (Real.cos (loxodromeTheta s) ^ 2 + Real.sin (loxodromeTheta s) ^ 2) +
            Real.cos (loxodromePhi s) ^ 2 := by ring
      _ = 1 := by rw [hcsθ, mul_one, Real.sin_sq_add_cos_sq]
  have hrθ : ⟪sphericalLoxodrome s, loxETheta s⟫_ℝ = 0 := by
    rw [sphericalLoxodrome_eq_lox, loxETheta, inner_toLp_vec3]; ring
  have hrφ : ⟪sphericalLoxodrome s, loxEPhi s⟫_ℝ = 0 := by
    rw [sphericalLoxodrome_eq_lox, loxEPhi, inner_toLp_vec3]
    linear_combination -Real.cos (loxodromePhi s) * Real.sin (loxodromePhi s) * hcsθ
  have hθφ : ⟪loxETheta s, loxEPhi s⟫_ℝ = 0 := by
    rw [loxETheta, loxEPhi, inner_toLp_vec3]; ring
  have hφθ : ⟪loxEPhi s, loxETheta s⟫_ℝ = 0 := by rw [real_inner_comm, hθφ]
  have hT_sq : ‖loxTan s‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, loxTan]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heφ_norm, heθ_norm, hφθ, hθφ]
    norm_num
  have hN_sq : ‖loxNormal s‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, loxNormal]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heφ_norm, heθ_norm, hφθ, hθφ]
    norm_num
  refine ⟨her_norm, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow, hT_sq])
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow, hN_sq])
  · rw [loxTan, inner_add_right, real_inner_smul_right, real_inner_smul_right, hrφ, hrθ]
    ring
  · rw [loxNormal, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hrφ, hrθ]
    ring
  · rw [loxTan, loxNormal]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heφ_norm, heθ_norm, hφθ, hθφ]
    norm_num

private lemma contDiffOn_sphericalLoxodrome :
    ContDiffOn ℝ 4 sphericalLoxodrome (Ioo (-1 : ℝ) 1) := by
  have hφ : ContDiffOn ℝ 4 loxodromePhi (Ioo (-1 : ℝ) 1) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hθ : ContDiffOn ℝ 4 loxodromeTheta (Ioo (-1 : ℝ) 1) := by
    refine contDiffOn_const.mul (ContDiffOn.sub ?_ ?_)
    · exact (contDiffOn_const.add hφ.sin).log fun s hs ↦ (loxodrome_one_add_sin_pos hs).ne'
    · exact hφ.cos.log fun s hs ↦ (loxodrome_cos_pos hs).ne'
  rw [funext sphericalLoxodrome_eq_lox]
  refine contDiffOn_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact hφ.cos.mul hθ.cos
  · exact hφ.cos.mul hθ.sin
  · exact hφ.sin

private lemma loxodrome_deriv1_eq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    deriv sphericalLoxodrome s = loxTan s :=
  (hasDerivAt_loxodrome hs).deriv

private lemma loxodrome_deriv2_eq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv sphericalLoxodrome) s = -sphericalLoxodrome s + loxKappaG s • loxNormal s := by
  have hev : deriv sphericalLoxodrome =ᶠ[nhds s] loxTan := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact loxodrome_deriv1_eq hu
  exact ((hasDerivAt_loxTan hs).congr_of_eventuallyEq hev).deriv

private lemma loxodrome_deriv3_eq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv (deriv sphericalLoxodrome)) s =
      -(1 + loxKappaG s ^ 2) • loxTan s +
        ((12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2) • loxNormal s := by
  have hev : deriv (deriv sphericalLoxodrome) =ᶠ[nhds s]
      fun u ↦ -sphericalLoxodrome u + loxKappaG u • loxNormal u := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact loxodrome_deriv2_eq hu
  have hsmul : HasDerivAt (fun u ↦ loxKappaG u • loxNormal u)
      (((12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2) • loxNormal s +
        loxKappaG s • (-loxKappaG s • loxTan s)) s :=
    ((hasDerivAt_loxKappaG hs).fun_smul (hasDerivAt_loxNormal hs)).congr_deriv (add_comm _ _)
  have hsum : HasDerivAt (fun u ↦ -sphericalLoxodrome u + loxKappaG u • loxNormal u)
      (-loxTan s + (((12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2) • loxNormal s +
        loxKappaG s • (-loxKappaG s • loxTan s))) s :=
    (hasDerivAt_loxodrome hs).neg.add hsmul
  refine ((hsum.congr_of_eventuallyEq hev).congr_deriv ?_).deriv
  module

private lemma frenetCurvature_sphericalLoxodrome {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    InnerProductGeometry.frenetCurvature sphericalLoxodrome s = √(1 + loxKappaG s ^ 2) := by
  have h4 : ContDiffAt ℝ 2 sphericalLoxodrome s :=
    (contDiffOn_sphericalLoxodrome.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hunit : ∀ᶠ u in nhds s, ‖deriv sphericalLoxodrome u‖ = 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    rw [loxodrome_deriv1_eq hu]
    exact (loxFrame_orthonormal u).2.1
  rw [InnerProductGeometry.frenetCurvature_of_unitSpeed h4 hunit, loxodrome_deriv2_eq hs]
  obtain ⟨her, _, hN, _, hrN, _⟩ := loxFrame_orthonormal s
  have hNr : ⟪loxNormal s, sphericalLoxodrome s⟫_ℝ = 0 := by rw [real_inner_comm]; exact hrN
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, her, hN, hrN, hNr]
  ring

/-- The spherical loxodrome `sphericalLoxodrome` is a standing Euclidean Frenet curve on the open
interval `Ioo (-1) 1`. -/
theorem isEuclideanFrenetCurveOn_sphericalLoxodrome :
    IsEuclideanFrenetCurveOn sphericalLoxodrome (Ioo (-1 : ℝ) 1) := by
  refine ⟨isOpen_Ioo, isConnected_Ioo (by norm_num), contDiffOn_sphericalLoxodrome, ?_, ?_⟩
  · intro s hs
    rw [loxodrome_deriv1_eq hs]
    exact (loxFrame_orthonormal s).2.1
  · intro s hs
    rw [frenetCurvature_sphericalLoxodrome hs]
    exact Real.sqrt_pos.mpr (by positivity)

private lemma loxCross_deriv {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    toLp 2 (ofLp (deriv sphericalLoxodrome s) ⨯₃ ofLp (deriv (deriv sphericalLoxodrome) s)) =
      loxNormal s + loxKappaG s • sphericalLoxodrome s := by
  rw [loxodrome_deriv1_eq hs, loxodrome_deriv2_eq hs]
  have hcross1 : toLp 2 (ofLp (loxTan s) ⨯₃ ofLp (sphericalLoxodrome s)) = -loxNormal s := by
    have hcsφ := Real.cos_sq_add_sin_sq (loxodromePhi s)
    have hcsθ := Real.cos_sq_add_sin_sq (loxodromeTheta s)
    ext i
    fin_cases i
    · dsimp [loxTan, loxNormal, loxEPhi, loxETheta, sphericalLoxodrome, cross_apply]
      linear_combination -(3 / 5 : ℝ) * Real.sin (loxodromeTheta s) * hcsφ
    · dsimp [loxTan, loxNormal, loxEPhi, loxETheta, sphericalLoxodrome, cross_apply]
      linear_combination (3 / 5 : ℝ) * Real.cos (loxodromeTheta s) * hcsφ
    · dsimp [loxTan, loxNormal, loxEPhi, loxETheta, sphericalLoxodrome, cross_apply]
      linear_combination -(4 / 5 : ℝ) * Real.cos (loxodromePhi s) * hcsθ
  have hcross2 : toLp 2 (ofLp (loxTan s) ⨯₃ ofLp (loxNormal s)) = sphericalLoxodrome s := by
    have hcsθ := Real.cos_sq_add_sin_sq (loxodromeTheta s)
    ext i
    fin_cases i
    · dsimp [loxTan, loxNormal, loxEPhi, loxETheta, sphericalLoxodrome, cross_apply]
      linear_combination Real.cos (loxodromePhi s) * Real.cos (loxodromeTheta s) *
        (by norm_num : (9 / 25 : ℝ) + 16 / 25 = 1)
    · dsimp [loxTan, loxNormal, loxEPhi, loxETheta, sphericalLoxodrome, cross_apply]
      linear_combination Real.cos (loxodromePhi s) * Real.sin (loxodromeTheta s) *
        (by norm_num : (9 / 25 : ℝ) + 16 / 25 = 1)
    · dsimp [loxTan, loxNormal, loxEPhi, loxETheta, sphericalLoxodrome, cross_apply]
      linear_combination Real.sin (loxodromePhi s) * hcsθ
  ext i
  have hcomp := congrFun (congrArg ofLp hcross1) i
  have hcomp2 := congrFun (congrArg ofLp hcross2) i
  simp only [ofLp_add, ofLp_neg, ofLp_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    map_add, LinearMap.map_neg, map_smul] at hcomp hcomp2 ⊢
  rw [hcomp, hcomp2]
  ring

/-- The spherical loxodrome `sphericalLoxodrome` has strictly positive torsion on `Ioo (-1) 1`. -/
theorem frenetTorsion_sphericalLoxodrome_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    0 < InnerProductGeometry.frenetTorsion sphericalLoxodrome s := by
  have hα := isEuclideanFrenetCurveOn_sphericalLoxodrome
  rw [InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div
    ((hα.contDiffAt hs).of_le (by norm_num)) (hα.deriv_ne_zero hs)
    (hα.curveNormalAccel_ne_zero hs), loxCross_deriv hs, loxodrome_deriv3_eq hs]
  obtain ⟨her, _, hN, hrT, hrN, hTN⟩ := loxFrame_orthonormal s
  have hNT : ⟪loxNormal s, loxTan s⟫_ℝ = 0 := by rw [real_inner_comm]; exact hTN
  have hNr : ⟪loxNormal s, sphericalLoxodrome s⟫_ℝ = 0 := by rw [real_inner_comm]; exact hrN
  have hnum : ⟪loxNormal s + loxKappaG s • sphericalLoxodrome s,
      -(1 + loxKappaG s ^ 2) • loxTan s +
        ((12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2) • loxNormal s⟫_ℝ =
      (12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, hN, hNT, hrT, hrN]
    ring
  have hden_pos : 0 < ‖loxNormal s + loxKappaG s • sphericalLoxodrome s‖ ^ 2 := by
    have hnorm : ‖loxNormal s + loxKappaG s • sphericalLoxodrome s‖ ^ 2 = 1 + loxKappaG s ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, her, hN, hrN, hNr]
      ring
    rw [hnorm]; positivity
  rw [hnum]
  exact div_pos (div_pos (by norm_num) (pow_pos (loxodrome_cos_pos hs) 2)) hden_pos

/-- The spherical loxodrome `sphericalLoxodrome` satisfies the fourth-order spherical curve
differential equation on `Ioo (-1) 1` (including across $s = 0$, where $\kappa' = 0$). -/
theorem sphericalLoxodrome_satisfies_es2 {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    InnerProductGeometry.frenetTorsion sphericalLoxodrome s /
        InnerProductGeometry.frenetCurvature sphericalLoxodrome s -
      deriv (fun u ↦ deriv (InnerProductGeometry.frenetCurvature sphericalLoxodrome) u /
        (InnerProductGeometry.frenetCurvature sphericalLoxodrome u ^ 2 *
          InnerProductGeometry.frenetTorsion sphericalLoxodrome u)) s = 0 :=
  (euclidean_spherical_iff_es2 isEuclideanFrenetCurveOn_sphericalLoxodrome
    (fun _ hu ↦ (frenetTorsion_sphericalLoxodrome_pos hu).ne')).mp
    ⟨0, 1, one_pos, fun _ _ ↦ sphericalLoxodrome_mem_sphere _⟩ s hs

/-- On `Ioo 0 1`, the curvature derivative of `sphericalLoxodrome` is strictly positive, so all
hypotheses of `euclidean_mem_sphere_of_es` are jointly satisfied on a genuine non-planar spherical
curve. -/
theorem deriv_frenetCurvature_sphericalLoxodrome_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (InnerProductGeometry.frenetCurvature sphericalLoxodrome) s := by
  have hs1 : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hev : InnerProductGeometry.frenetCurvature sphericalLoxodrome =ᶠ[nhds s]
      fun u ↦ √(1 + loxKappaG u ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs1] with u hu
    exact frenetCurvature_sphericalLoxodrome hu
  have harg : HasDerivAt (fun u ↦ 1 + loxKappaG u ^ 2)
      (2 * loxKappaG s * ((12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2)) s := by
    simpa [mul_assoc] using ((hasDerivAt_loxKappaG hs1).fun_pow 2).const_add 1
  have hsqrt : HasDerivAt (fun u ↦ √(1 + loxKappaG u ^ 2))
      ((2 * loxKappaG s * ((12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2)) /
        (2 * √(1 + loxKappaG s ^ 2))) s :=
    harg.sqrt (by positivity)
  rw [(hsqrt.congr_of_eventuallyEq hev).deriv]
  have hcos_pos : 0 < Real.cos (loxodromePhi s) := loxodrome_cos_pos hs1
  have hsin_pos : 0 < Real.sin (loxodromePhi s) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · dsimp [loxodromePhi]; linarith [hs.1]
    · dsimp [loxodromePhi]; linarith [Real.two_le_pi, hs.2]
  have hk_pos : 0 < loxKappaG s := by
    dsimp [loxKappaG]
    exact mul_pos (by norm_num) (div_pos hsin_pos hcos_pos)
  have hk'_pos : 0 < (12 / 25 : ℝ) / Real.cos (loxodromePhi s) ^ 2 :=
    div_pos (by norm_num) (pow_pos hcos_pos 2)
  exact div_pos (mul_pos (mul_pos two_pos hk_pos) hk'_pos)
    (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))

end Papers.arxiv_2411_19501
