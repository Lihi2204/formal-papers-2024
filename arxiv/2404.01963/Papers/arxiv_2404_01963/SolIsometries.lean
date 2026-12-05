module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Montaldo, Andrea Ratto,
   "Triharmonic curves in the 3-dimensional Sol space", arXiv:2404.01963,
   https://arxiv.org/abs/2404.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.MagneticCurve
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent
public import TauCeti.Geometry.Manifold.Riemannian.Sol.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sol.Isotropy

import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Isometries, Global Orthonormal Frame, and Orientation of the 3-Dimensional Sol Space

This module formalizes the explicit isometry families, global orthonormal frame
$\{E_1, E_2, E_3\}$, canonical orientation, and Riemannian cross product on the 3-dimensional
solvable Lie group $\mathrm{Sol} = (\mathbb{R}^3, e^{2z}\,dx^2 + e^{-2z}\,dy^2 + dz^2)$ over
`TauCeti.Sol` for `arXiv:2404.01963` (v1).

## Main declarations

* **Explicit isometry families**: `xTransIsom`, `yTransIsom`, `zDilatIsom`, `xReflIsom`,
  `yReflIsom`, `xyNegIsom`, `xyNegSwapIsom`, together with the statement-discrepancy witness
  `switchedLeftMul` and `not_inner_mfderiv_switchedLeftMul`.
* **Global orthonormal frame and coordinates**: `e1`, `e2`, `e3`, `orthonormal_solFrame`,
  `frameOrthonormalBasis`, `frameCoord1`, `frameCoord2`, `frameCoord3`, `eq_frameCoord_smul`,
  `ext_frameCoord`, `inner_eq_frameCoord`, and `norm_sq_eq_frameCoord_sq`.
* **Canonical orientation, cross product, and isometry action**: `solOrientation`,
  `riemannianCross_sol_eq`, frame differential laws `mfderiv_toIsom_e1` through
  `mfderiv_xReflIsom_e3`, and orientation preservation/reversal results.

## Source correspondence

* `\label{sec-preliminaries}` (`main.tex`, Section 2):
  - `\label{isometries-SOL}`: `xTransIsom`, `yTransIsom`, `zDilatIsom`.
  - `\label{isometries-bis-SOL}`: `xReflIsom`, `yReflIsom`, `xyNegIsom`, `xyNegSwapIsom`.
  - Global orthonormal frame (`main.tex`, lines 188--191): `e1`, `e2`, `e3`,
    `orthonormal_solFrame`, `frameOrthonormalBasis`.

## Formalization notes

* In Section 2 (`main.tex`, line 167), the unnumbered group-law display writes
  $(x, y, z) \cdot (x', y', z') = (e^z x' + x,\, e^{-z} y' + y,\, z' + z)$, switching the signs
  in the horizontal exponential factors relative to $g_{\mathrm{Sol}} = e^{2z}\,dx^2 + e^{-2z}\,dy^2
  + dz^2$. Left multiplication by $(0, 0, 1)$ in that display sends $(x', y', z') \mapsto
  (e x', e^{-1} y', z' + 1)$ and scales $e^{2z}\,dx^2$ by $e^4$, whereas `\label{isometries-SOL}`
  (line 174) states the true left-translation isometry $(x, y, z) \mapsto (e^{-c} x, e^c y, z + c)$.
  This is witnessed by `switchedLeftMul` and `not_inner_mfderiv_switchedLeftMul`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Real TauCeti TauCeti.Sol
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01963

/-- Model coordinate space $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ of `TauCeti.Sol`. -/
abbrev SolModel := ℝ × ℝ × ℝ

/-- Standard model-with-corners on `SolModel`. -/
abbrev solModelWithCorners : ModelWithCorners ℝ SolModel SolModel := 𝓘(ℝ, SolModel)

/-- Levi-Civita connection on `TauCeti.Sol`. -/
abbrev solLeviCivita := leviCivitaConnection solModelWithCorners Sol

private def coordX : SolModel →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def coordY : SolModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def coordZ : SolModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-! ### 1. Explicit Riemannian isometry families and left-invariance check -/

/-- Horizontal translation $(x, y, z) \mapsto (x + c, y, z)$ as a Riemannian isometry of `Sol`. -/
def xTransIsom (c : ℝ) : Isom solModelWithCorners Sol := toIsom (mk c 0 0)

theorem xTransIsom_def (c : ℝ) : xTransIsom c = toIsom (mk c 0 0) := (rfl)
theorem xTransIsom_apply (c : ℝ) (p : Sol) : xTransIsom c p = mk (p.x + c) p.y p.z := by
  ext <;> simp [xTransIsom_def]
@[simp, grind =] theorem x_xTransIsom (c : ℝ) (p : Sol) : (xTransIsom c p).x = p.x + c := by
  simp [xTransIsom_def]
@[simp, grind =] theorem y_xTransIsom (c : ℝ) (p : Sol) : (xTransIsom c p).y = p.y := by
  simp [xTransIsom_def]
@[simp, grind =] theorem z_xTransIsom (c : ℝ) (p : Sol) : (xTransIsom c p).z = p.z := by
  simp [xTransIsom_def]

/-- Horizontal translation $(x, y, z) \mapsto (x, y + c, z)$ as a Riemannian isometry of `Sol`. -/
def yTransIsom (c : ℝ) : Isom solModelWithCorners Sol := toIsom (mk 0 c 0)

theorem yTransIsom_def (c : ℝ) : yTransIsom c = toIsom (mk 0 c 0) := (rfl)
theorem yTransIsom_apply (c : ℝ) (p : Sol) : yTransIsom c p = mk p.x (p.y + c) p.z := by
  ext <;> simp [yTransIsom_def]
@[simp, grind =] theorem x_yTransIsom (c : ℝ) (p : Sol) : (yTransIsom c p).x = p.x := by
  simp [yTransIsom_def]
@[simp, grind =] theorem y_yTransIsom (c : ℝ) (p : Sol) : (yTransIsom c p).y = p.y + c := by
  simp [yTransIsom_def]
@[simp, grind =] theorem z_yTransIsom (c : ℝ) (p : Sol) : (yTransIsom c p).z = p.z := by
  simp [yTransIsom_def]

/-- Anosov height translation $(x, y, z) \mapsto (e^{-c} x, e^c y, z + c)$ as a Riemannian isometry
of `Sol`. -/
def zDilatIsom (c : ℝ) : Isom solModelWithCorners Sol := toIsom (mk 0 0 c)

theorem zDilatIsom_def (c : ℝ) : zDilatIsom c = toIsom (mk 0 0 c) := (rfl)
theorem zDilatIsom_apply (c : ℝ) (p : Sol) :
    zDilatIsom c p = mk (exp (-c) * p.x) (exp c * p.y) (p.z + c) := by
  ext <;> simp [zDilatIsom_def, add_comm]
@[simp, grind =] theorem x_zDilatIsom (c : ℝ) (p : Sol) : (zDilatIsom c p).x = exp (-c) * p.x := by
  simp [zDilatIsom_def]
@[simp, grind =] theorem y_zDilatIsom (c : ℝ) (p : Sol) : (zDilatIsom c p).y = exp c * p.y := by
  simp [zDilatIsom_def]
@[simp, grind =] theorem z_zDilatIsom (c : ℝ) (p : Sol) : (zDilatIsom c p).z = p.z + c := by
  simp [zDilatIsom_def, add_comm]

/-- The switched-exponent operation $(x, y, z) \cdot (x', y', z') = (e^z x' + x, e^{-z} y' + y,
z' + z)$, witnessing that switching the signs in the horizontal exponential factors breaks
left-invariance of the metric $e^{2z}\,dx^2 + e^{-2z}\,dy^2 + dz^2$. -/
def switchedLeftMul (p q : Sol) : Sol :=
  mk (exp p.z * q.x + p.x) (exp (-p.z) * q.y + p.y) (q.z + p.z)

theorem switchedLeftMul_def (p q : Sol) :
    switchedLeftMul p q = mk (exp p.z * q.x + p.x) (exp (-p.z) * q.y + p.y) (q.z + p.z) := (rfl)
@[simp, grind =] theorem x_switchedLeftMul (p q : Sol) :
    (switchedLeftMul p q).x = exp p.z * q.x + p.x := by rw [switchedLeftMul_def, x_mk]
@[simp, grind =] theorem y_switchedLeftMul (p q : Sol) :
    (switchedLeftMul p q).y = exp (-p.z) * q.y + p.y := by rw [switchedLeftMul_def, y_mk]
@[simp, grind =] theorem z_switchedLeftMul (p q : Sol) :
    (switchedLeftMul p q).z = q.z + p.z := by rw [switchedLeftMul_def, z_mk]

/-- Left translation under `switchedLeftMul` by `mk 0 0 1` fails to preserve the Riemannian inner
product of `Sol` at the identity along the unit first-coordinate tangent vector. -/
theorem not_inner_mfderiv_switchedLeftMul :
    let p : Sol := mk 0 0 1
    let v : TangentSpace solModelWithCorners (1 : Sol) :=
      (tangentSpaceCastModel solModelWithCorners (1 : Sol)).symm (1, 0, 0)
    ⟪mfderiv solModelWithCorners solModelWithCorners (switchedLeftMul p) 1 v,
      mfderiv solModelWithCorners solModelWithCorners (switchedLeftMul p) 1 v⟫ ≠ ⟪v, v⟫ := by
  dsimp only
  let p : Sol := mk 0 0 1
  let v : TangentSpace solModelWithCorners (1 : Sol) :=
    (tangentSpaceCastModel solModelWithCorners (1 : Sol)).symm (1, 0, 0)
  let L : SolModel →L[ℝ] SolModel := (exp 1 • coordX).prod ((exp (-1) • coordY).prod coordZ)
  have hΨ : ∀ q : Sol, switchedLeftMul p q = toProd.symm (L (toProd q) + toProd p) := fun q ↦ by
    ext <;> simp [p, switchedLeftMul_def, L, coordX, coordY, coordZ]
  have hf : MDifferentiable solModelWithCorners solModelWithCorners toProd := by
    simpa only [coe_toProdDiffeomorph] using toProdDiffeomorph.mdifferentiable (by simp)
  have hg : MDifferentiable solModelWithCorners solModelWithCorners toProd.symm := by
    simpa only [coe_toProdDiffeomorph_symm] using toProdDiffeomorph.symm.mdifferentiable (by simp)
  let aff : SolModel → SolModel := fun r ↦ L r + toProd p
  have haff : HasMFDerivAt solModelWithCorners solModelWithCorners aff (toProd (1 : Sol)) L :=
    (L.hasFDerivAt.add_const (toProd p)).hasMFDerivAt
  have heq_map : switchedLeftMul p = toProd.symm ∘ aff ∘ toProd := funext hΨ
  have hd : tangentSpaceCastModel solModelWithCorners (switchedLeftMul p 1)
      (mfderiv solModelWithCorners solModelWithCorners (switchedLeftMul p) 1 v) =
      (exp 1, 0, 0) := by
    rw [heq_map, mfderiv_comp_apply 1 (hg _) (haff.mdifferentiableAt.comp 1 (hf 1))]
    simp only [Function.comp_apply]
    rw [tangentSpaceCastModel_mfderiv_toProd_symm,
      mfderiv_comp_apply 1 haff.mdifferentiableAt (hf 1), haff.mfderiv, mfderiv_toProd_apply]
    have hv : tangentSpaceCastModel solModelWithCorners 1 v = (1, 0, 0) :=
      (tangentSpaceCastModel solModelWithCorners 1).apply_symm_apply _
    rw [hv]
    change L ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = _
    dsimp only [L]
    rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply]
    simp [coordX, coordY, coordZ]
  rw [inner_def, inner_def, hd]
  simp only [z_switchedLeftMul, z_one, z_mk, zero_add, mul_one,
    ContinuousLinearEquiv.apply_symm_apply, mul_zero, add_zero]
  rw [← exp_add, ← exp_add]
  norm_num

/-- Reflection $(x, y, z) \mapsto (x, -y, z)$ across the $xz$-plane as a Riemannian isometry of
`Sol`. -/
def yReflIsom : Isom solModelWithCorners Sol := reflection

theorem yReflIsom_def : yReflIsom = reflection := (rfl)
theorem yReflIsom_apply (p : Sol) : yReflIsom p = mk p.x (-p.y) p.z := by
  rw [yReflIsom_def, reflection_apply]
@[simp, grind =] theorem x_yReflIsom (p : Sol) : (yReflIsom p).x = p.x := by simp [yReflIsom_def]
@[simp, grind =] theorem y_yReflIsom (p : Sol) : (yReflIsom p).y = -p.y := by simp [yReflIsom_def]
@[simp, grind =] theorem z_yReflIsom (p : Sol) : (yReflIsom p).z = p.z := by simp [yReflIsom_def]

/-- Reflection $(x, y, z) \mapsto (-x, y, z)$ across the $yz$-plane as a Riemannian isometry of
`Sol`. -/
def xReflIsom : Isom solModelWithCorners Sol := axisSwap * reflection * axisSwap

theorem xReflIsom_def : xReflIsom = axisSwap * reflection * axisSwap := (rfl)
theorem xReflIsom_apply (p : Sol) : xReflIsom p = mk (-p.x) p.y p.z := by
  simp [xReflIsom_def, RiemannianIsometry.mul_apply]
@[simp, grind =] theorem x_xReflIsom (p : Sol) : (xReflIsom p).x = -p.x := by
  rw [xReflIsom_apply, x_mk]
@[simp, grind =] theorem y_xReflIsom (p : Sol) : (xReflIsom p).y = p.y := by
  rw [xReflIsom_apply, y_mk]
@[simp, grind =] theorem z_xReflIsom (p : Sol) : (xReflIsom p).z = p.z := by
  rw [xReflIsom_apply, z_mk]

/-- Horizontal half-turn $(x, y, z) \mapsto (-x, -y, z)$ as a Riemannian isometry of `Sol`. -/
def xyNegIsom : Isom solModelWithCorners Sol := xReflIsom * yReflIsom

theorem xyNegIsom_def : xyNegIsom = xReflIsom * yReflIsom := (rfl)
theorem xyNegIsom_apply (p : Sol) : xyNegIsom p = mk (-p.x) (-p.y) p.z := by
  ext <;> simp [xyNegIsom_def, RiemannianIsometry.mul_apply]
@[simp, grind =] theorem x_xyNegIsom (p : Sol) : (xyNegIsom p).x = -p.x := by
  simp [xyNegIsom_def, RiemannianIsometry.mul_apply]
@[simp, grind =] theorem y_xyNegIsom (p : Sol) : (xyNegIsom p).y = -p.y := by
  simp [xyNegIsom_def, RiemannianIsometry.mul_apply]
@[simp, grind =] theorem z_xyNegIsom (p : Sol) : (xyNegIsom p).z = p.z := by
  simp [xyNegIsom_def, RiemannianIsometry.mul_apply]

/-- Dihedral involution $(x, y, z) \mapsto (-y, -x, -z)$ as a Riemannian isometry of `Sol`. -/
def xyNegSwapIsom : Isom solModelWithCorners Sol := xyNegIsom * axisSwap

theorem xyNegSwapIsom_def : xyNegSwapIsom = xyNegIsom * axisSwap := (rfl)
theorem xyNegSwapIsom_apply (p : Sol) : xyNegSwapIsom p = mk (-p.y) (-p.x) (-p.z) := by
  ext <;> simp [xyNegSwapIsom_def, RiemannianIsometry.mul_apply]
@[simp, grind =] theorem x_xyNegSwapIsom (p : Sol) : (xyNegSwapIsom p).x = -p.y := by
  simp [xyNegSwapIsom_def, RiemannianIsometry.mul_apply]
@[simp, grind =] theorem y_xyNegSwapIsom (p : Sol) : (xyNegSwapIsom p).y = -p.x := by
  simp [xyNegSwapIsom_def, RiemannianIsometry.mul_apply]
@[simp, grind =] theorem z_xyNegSwapIsom (p : Sol) : (xyNegSwapIsom p).z = -p.z := by
  simp [xyNegSwapIsom_def, RiemannianIsometry.mul_apply]

/-! ### 2. Global orthonormal frame `{e1, e2, e3}` and canonical orientation `solOrientation` -/

/-- First global orthonormal frame vector field $E_1 = e^{-z}\partial_x$ on `Sol`. -/
def e1 (p : Sol) : TangentSpace solModelWithCorners p :=
  (tangentSpaceCastModel solModelWithCorners p).symm (exp (-p.z), 0, 0)

/-- Second global orthonormal frame vector field $E_2 = e^z\partial_y$ on `Sol`. -/
def e2 (p : Sol) : TangentSpace solModelWithCorners p :=
  (tangentSpaceCastModel solModelWithCorners p).symm (0, exp p.z, 0)

/-- Third global orthonormal frame vector field $E_3 = \partial_z$ on `Sol`. -/
def e3 (p : Sol) : TangentSpace solModelWithCorners p :=
  (tangentSpaceCastModel solModelWithCorners p).symm (0, 0, 1)

theorem e1_def (p : Sol) :
    e1 p = (tangentSpaceCastModel solModelWithCorners p).symm (exp (-p.z), 0, 0) := (rfl)
theorem e2_def (p : Sol) :
    e2 p = (tangentSpaceCastModel solModelWithCorners p).symm (0, exp p.z, 0) := (rfl)
theorem e3_def (p : Sol) :
    e3 p = (tangentSpaceCastModel solModelWithCorners p).symm (0, 0, 1) := (rfl)

@[simp, grind =] theorem tangentSpaceCastModel_e1 (p : Sol) :
    tangentSpaceCastModel solModelWithCorners p (e1 p) = (exp (-p.z), 0, 0) :=
  (tangentSpaceCastModel solModelWithCorners p).apply_symm_apply _

@[simp, grind =] theorem tangentSpaceCastModel_e2 (p : Sol) :
    tangentSpaceCastModel solModelWithCorners p (e2 p) = (0, exp p.z, 0) :=
  (tangentSpaceCastModel solModelWithCorners p).apply_symm_apply _

@[simp, grind =] theorem tangentSpaceCastModel_e3 (p : Sol) :
    tangentSpaceCastModel solModelWithCorners p (e3 p) = (0, 0, 1) :=
  (tangentSpaceCastModel solModelWithCorners p).apply_symm_apply _

/-- Rewrite `e1` as a height-dependent scalar multiple of the constant coordinate field
`(1, 0, 0)`. -/
theorem e1_eq_smul_constantField :
    e1 = (fun p : Sol ↦ exp (-1 * p.z)) • constantField (1, 0, 0) := by
  funext p; apply (tangentSpaceCastModel solModelWithCorners p).injective
  simp [tangentSpaceCastModel_e1, constantField_apply]

/-- Rewrite `e2` as a height-dependent scalar multiple of the constant coordinate field
`(0, 1, 0)`. -/
theorem e2_eq_smul_constantField :
    e2 = (fun p : Sol ↦ exp (1 * p.z)) • constantField (0, 1, 0) := by
  funext p; apply (tangentSpaceCastModel solModelWithCorners p).injective
  simp [tangentSpaceCastModel_e2, constantField_apply]

/-- Rewrite `e3` as the constant coordinate field `(0, 0, 1)`. -/
theorem e3_eq_constantField : e3 = constantField (0, 0, 1) := by
  funext p; rw [e3_def, constantField_apply]

/-- Smoothness of `p ↦ exp (c * p.z)` on `Sol`. -/
theorem contMDiff_exp_height (c : ℝ) :
    ContMDiff solModelWithCorners 𝓘(ℝ) ∞ (fun p : Sol ↦ exp (c * p.z)) := by
  have heq : (fun p : Sol ↦ exp (c * p.z)) =
      (fun r : SolModel ↦ exp (c * r.2.2)) ∘ toProdDiffeomorph :=
    funext fun p ↦ by simp
  rw [heq]
  exact ((by fun_prop : ContDiff ℝ ∞ fun r : SolModel ↦ exp (c * r.2.2))).contMDiff.comp
    toProdDiffeomorph.contMDiff

/-- The first global orthonormal frame field `e1` is smooth. -/
theorem contMDiff_e1 : ContMDiff solModelWithCorners (solModelWithCorners.prod solModelWithCorners)
    ∞ (T% e1) := by
  rw [e1_eq_smul_constantField]
  exact (contMDiff_exp_height (-1)).smul_section (contMDiff_constantField (1, 0, 0))

/-- The second global orthonormal frame field `e2` is smooth. -/
theorem contMDiff_e2 : ContMDiff solModelWithCorners (solModelWithCorners.prod solModelWithCorners)
    ∞ (T% e2) := by
  rw [e2_eq_smul_constantField]
  exact (contMDiff_exp_height 1).smul_section (contMDiff_constantField (0, 1, 0))

/-- The third global orthonormal frame field `e3` is smooth. -/
theorem contMDiff_e3 : ContMDiff solModelWithCorners (solModelWithCorners.prod solModelWithCorners)
    ∞ (T% e3) := by
  rw [e3_eq_constantField]; exact contMDiff_constantField (0, 0, 1)

/-- Pointwise differentiability of `e1`. -/
theorem mdifferentiableAt_e1 (p : Sol) :
    MDifferentiableAt solModelWithCorners
      (solModelWithCorners.prod solModelWithCorners) (T% e1) p :=
  (contMDiff_e1 p).mdifferentiableAt (by simp)

/-- Pointwise differentiability of `e2`. -/
theorem mdifferentiableAt_e2 (p : Sol) :
    MDifferentiableAt solModelWithCorners
      (solModelWithCorners.prod solModelWithCorners) (T% e2) p :=
  (contMDiff_e2 p).mdifferentiableAt (by simp)

/-- Pointwise differentiability of `e3`. -/
theorem mdifferentiableAt_e3 (p : Sol) :
    MDifferentiableAt solModelWithCorners
      (solModelWithCorners.prod solModelWithCorners) (T% e3) p :=
  (contMDiff_e3 p).mdifferentiableAt (by simp)

/-- Unit inner product `⟪e1 p, e1 p⟫ = 1`. -/
@[grind =] theorem inner_e1_self (p : Sol) : ⟪e1 p, e1 p⟫ = 1 := by
  rw [inner_def, tangentSpaceCastModel_e1]; simp only [mul_zero, add_zero]
  rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero
/-- Unit inner product `⟪e2 p, e2 p⟫ = 1`. -/
@[grind =] theorem inner_e2_self (p : Sol) : ⟪e2 p, e2 p⟫ = 1 := by
  rw [inner_def, tangentSpaceCastModel_e2]; simp only [mul_zero, zero_add, add_zero]
  rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero
/-- Unit inner product `⟪e3 p, e3 p⟫ = 1`. -/
@[grind =] theorem inner_e3_self (p : Sol) : ⟪e3 p, e3 p⟫ = 1 := by
  rw [inner_def, tangentSpaceCastModel_e3]; norm_num
@[simp, grind =] theorem norm_e1 (p : Sol) : ‖e1 p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e1_self, Real.sqrt_one]
@[simp, grind =] theorem norm_e2 (p : Sol) : ‖e2 p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e2_self, Real.sqrt_one]
@[simp, grind =] theorem norm_e3 (p : Sol) : ‖e3 p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e3_self, Real.sqrt_one]
/-- Orthogonality `⟪e1 p, e2 p⟫ = 0`. -/
@[grind =] theorem inner_e1_e2 (p : Sol) : ⟪e1 p, e2 p⟫ = 0 := by simp [inner_def]
/-- Orthogonality `⟪e2 p, e1 p⟫ = 0`. -/
@[grind =] theorem inner_e2_e1 (p : Sol) : ⟪e2 p, e1 p⟫ = 0 := by simp [inner_def]
/-- Orthogonality `⟪e1 p, e3 p⟫ = 0`. -/
@[grind =] theorem inner_e1_e3 (p : Sol) : ⟪e1 p, e3 p⟫ = 0 := by simp [inner_def]
/-- Orthogonality `⟪e3 p, e1 p⟫ = 0`. -/
@[grind =] theorem inner_e3_e1 (p : Sol) : ⟪e3 p, e1 p⟫ = 0 := by simp [inner_def]
/-- Orthogonality `⟪e2 p, e3 p⟫ = 0`. -/
@[grind =] theorem inner_e2_e3 (p : Sol) : ⟪e2 p, e3 p⟫ = 0 := by simp [inner_def]
/-- Orthogonality `⟪e3 p, e2 p⟫ = 0`. -/
@[grind =] theorem inner_e3_e2 (p : Sol) : ⟪e3 p, e2 p⟫ = 0 := by simp [inner_def]

/-- The triple `![e1 p, e2 p, e3 p]` is orthonormal at every point `p : Sol`. -/
theorem orthonormal_solFrame (p : Sol) : Orthonormal ℝ ![e1 p, e2 p, e3 p] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp

private theorem finrank_model_three : Module.finrank ℝ SolModel = 3 := by
  simp [Module.finrank_prod, Module.finrank_self]
private theorem card_fin_eq_finrank_model : Fintype.card (Fin 3) = Module.finrank ℝ SolModel := by
  rw [Fintype.card_fin, finrank_model_three]

/-- Dimension of `TangentSpace solModelWithCorners p` is `3`. -/
theorem finrank_tangentSpace_sol (p : Sol) :
    Module.finrank ℝ (TangentSpace solModelWithCorners p) = 3 :=
  (tangentSpaceCastModel solModelWithCorners p).toLinearEquiv.finrank_eq.trans finrank_model_three

/-- The global frame `{e1 p, e2 p, e3 p}` as an `OrthonormalBasis (Fin 3)` of
`TangentSpace solModelWithCorners p`. -/
def frameOrthonormalBasis (p : Sol) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace solModelWithCorners p) :=
  let _ : FiniteDimensional ℝ (TangentSpace solModelWithCorners p) :=
    LinearEquiv.finiteDimensional (tangentSpaceCastModel solModelWithCorners p).symm.toLinearEquiv
  OrthonormalBasis.mk (orthonormal_solFrame p)
    ((orthonormal_solFrame p).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace_sol p])).ge

/-- Underlying function of `frameOrthonormalBasis p`. -/
theorem coe_frameOrthonormalBasis (p : Sol) : ⇑(frameOrthonormalBasis p) = ![e1 p, e2 p, e3 p] := by
  rw [frameOrthonormalBasis, OrthonormalBasis.coe_mk]
@[simp, grind =] theorem frameOrthonormalBasis_zero (p : Sol) : frameOrthonormalBasis p 0 = e1 p :=
  by rw [coe_frameOrthonormalBasis]; rfl
@[simp, grind =] theorem frameOrthonormalBasis_one (p : Sol) : frameOrthonormalBasis p 1 = e2 p :=
  by rw [coe_frameOrthonormalBasis]; rfl
@[simp, grind =] theorem frameOrthonormalBasis_two (p : Sol) : frameOrthonormalBasis p 2 = e3 p :=
  by rw [coe_frameOrthonormalBasis]; rfl

/-- First coordinate of a tangent vector `v` in the global orthonormal frame `{e1, e2, e3}`. -/
def frameCoord1 (p : Sol) (v : TangentSpace solModelWithCorners p) : ℝ := ⟪v, e1 p⟫
/-- Second coordinate of a tangent vector `v` in the global orthonormal frame `{e1, e2, e3}`. -/
def frameCoord2 (p : Sol) (v : TangentSpace solModelWithCorners p) : ℝ := ⟪v, e2 p⟫
/-- Third coordinate of a tangent vector `v` in the global orthonormal frame `{e1, e2, e3}`. -/
def frameCoord3 (p : Sol) (v : TangentSpace solModelWithCorners p) : ℝ := ⟪v, e3 p⟫
theorem frameCoord1_def (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord1 p v = ⟪v, e1 p⟫ := (rfl)
theorem frameCoord2_def (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord2 p v = ⟪v, e2 p⟫ := (rfl)
theorem frameCoord3_def (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord3 p v = ⟪v, e3 p⟫ := (rfl)

theorem frameCoord1_eq (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord1 p v = exp p.z * (tangentSpaceCastModel solModelWithCorners p v).1 := by
  rw [frameCoord1_def, inner_def, tangentSpaceCastModel_e1]; simp only [mul_zero, add_zero]
  have hexp : exp (2 * p.z) * exp (-p.z) = exp p.z := by rw [← exp_add]; ring_nf
  linear_combination (tangentSpaceCastModel solModelWithCorners p v).1 * hexp

theorem frameCoord2_eq (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord2 p v = exp (-p.z) * (tangentSpaceCastModel solModelWithCorners p v).2.1 := by
  rw [frameCoord2_def, inner_def, tangentSpaceCastModel_e2]
  simp only [mul_zero, zero_add, add_zero]
  have hexp : exp (-2 * p.z) * exp p.z = exp (-p.z) := by rw [← exp_add]; ring_nf
  linear_combination (tangentSpaceCastModel solModelWithCorners p v).2.1 * hexp

theorem frameCoord3_eq (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord3 p v = (tangentSpaceCastModel solModelWithCorners p v).2.2 := by
  simp [frameCoord3_def, inner_def]

@[simp, grind =] theorem frameCoord1_symm (p : Sol) (u : SolModel) :
    frameCoord1 p ((tangentSpaceCastModel solModelWithCorners p).symm u) = exp p.z * u.1 := by
  rw [frameCoord1_eq, ContinuousLinearEquiv.apply_symm_apply]
@[simp, grind =] theorem frameCoord2_symm (p : Sol) (u : SolModel) :
    frameCoord2 p ((tangentSpaceCastModel solModelWithCorners p).symm u) = exp (-p.z) * u.2.1 := by
  rw [frameCoord2_eq, ContinuousLinearEquiv.apply_symm_apply]
@[simp, grind =] theorem frameCoord3_symm (p : Sol) (u : SolModel) :
    frameCoord3 p ((tangentSpaceCastModel solModelWithCorners p).symm u) = u.2.2 := by
  rw [frameCoord3_eq, ContinuousLinearEquiv.apply_symm_apply]

@[simp, grind =] theorem frameCoord1_e1 (p : Sol) : frameCoord1 p (e1 p) = 1 := inner_e1_self p
@[simp, grind =] theorem frameCoord1_e2 (p : Sol) : frameCoord1 p (e2 p) = 0 := inner_e2_e1 p
@[simp, grind =] theorem frameCoord1_e3 (p : Sol) : frameCoord1 p (e3 p) = 0 := inner_e3_e1 p
@[simp, grind =] theorem frameCoord2_e1 (p : Sol) : frameCoord2 p (e1 p) = 0 := inner_e1_e2 p
@[simp, grind =] theorem frameCoord2_e2 (p : Sol) : frameCoord2 p (e2 p) = 1 := inner_e2_self p
@[simp, grind =] theorem frameCoord2_e3 (p : Sol) : frameCoord2 p (e3 p) = 0 := inner_e3_e2 p
@[simp, grind =] theorem frameCoord3_e1 (p : Sol) : frameCoord3 p (e1 p) = 0 := inner_e1_e3 p
@[simp, grind =] theorem frameCoord3_e2 (p : Sol) : frameCoord3 p (e2 p) = 0 := inner_e2_e3 p
@[simp, grind =] theorem frameCoord3_e3 (p : Sol) : frameCoord3 p (e3 p) = 1 := inner_e3_self p

@[simp, grind =] theorem frameCoord1_zero (p : Sol) : frameCoord1 p 0 = 0 := inner_zero_left _
@[simp, grind =] theorem frameCoord2_zero (p : Sol) : frameCoord2 p 0 = 0 := inner_zero_left _
@[simp, grind =] theorem frameCoord3_zero (p : Sol) : frameCoord3 p 0 = 0 := inner_zero_left _
@[simp, grind =] theorem frameCoord1_add (p : Sol) (u v : TangentSpace solModelWithCorners p) :
    frameCoord1 p (u + v) = frameCoord1 p u + frameCoord1 p v := inner_add_left _ _ _
@[simp, grind =] theorem frameCoord2_add (p : Sol) (u v : TangentSpace solModelWithCorners p) :
    frameCoord2 p (u + v) = frameCoord2 p u + frameCoord2 p v := inner_add_left _ _ _
@[simp, grind =] theorem frameCoord3_add (p : Sol) (u v : TangentSpace solModelWithCorners p) :
    frameCoord3 p (u + v) = frameCoord3 p u + frameCoord3 p v := inner_add_left _ _ _
@[simp, grind =] theorem frameCoord1_sub (p : Sol) (u v : TangentSpace solModelWithCorners p) :
    frameCoord1 p (u - v) = frameCoord1 p u - frameCoord1 p v := inner_sub_left _ _ _
@[simp, grind =] theorem frameCoord2_sub (p : Sol) (u v : TangentSpace solModelWithCorners p) :
    frameCoord2 p (u - v) = frameCoord2 p u - frameCoord2 p v := inner_sub_left _ _ _
@[simp, grind =] theorem frameCoord3_sub (p : Sol) (u v : TangentSpace solModelWithCorners p) :
    frameCoord3 p (u - v) = frameCoord3 p u - frameCoord3 p v := inner_sub_left _ _ _
@[simp, grind =] theorem frameCoord1_neg (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord1 p (-v) = -frameCoord1 p v := inner_neg_left _ _
@[simp, grind =] theorem frameCoord2_neg (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord2 p (-v) = -frameCoord2 p v := inner_neg_left _ _
@[simp, grind =] theorem frameCoord3_neg (p : Sol) (v : TangentSpace solModelWithCorners p) :
    frameCoord3 p (-v) = -frameCoord3 p v := inner_neg_left _ _
@[simp, grind =] theorem frameCoord1_smul (p : Sol) (c : ℝ)
    (v : TangentSpace solModelWithCorners p) :
    frameCoord1 p (c • v) = c * frameCoord1 p v := inner_smul_left _ _ _
@[simp, grind =] theorem frameCoord2_smul (p : Sol) (c : ℝ)
    (v : TangentSpace solModelWithCorners p) :
    frameCoord2 p (c • v) = c * frameCoord2 p v := inner_smul_left _ _ _
@[simp, grind =] theorem frameCoord3_smul (p : Sol) (c : ℝ)
    (v : TangentSpace solModelWithCorners p) :
    frameCoord3 p (c • v) = c * frameCoord3 p v := inner_smul_left _ _ _

/-- Decomposition of any tangent vector in the global orthonormal frame `{e1 p, e2 p, e3 p}`. -/
theorem eq_frameCoord_smul (p : Sol) (v : TangentSpace solModelWithCorners p) :
    v = frameCoord1 p v • e1 p + frameCoord2 p v • e2 p + frameCoord3 p v • e3 p := by
  have h := (frameOrthonormalBasis p).sum_repr' v
  rw [Fin.sum_univ_three] at h
  simp only [frameOrthonormalBasis_zero, frameOrthonormalBasis_one, frameOrthonormalBasis_two] at h
  rw [real_inner_comm v (e1 p), real_inner_comm v (e2 p), real_inner_comm v (e3 p),
    ← frameCoord1_def, ← frameCoord2_def, ← frameCoord3_def] at h
  exact h.symm

/-- Two tangent vectors at `p : Sol` are equal when their three frame coordinates agree. -/
theorem ext_frameCoord {p : Sol} {u v : TangentSpace solModelWithCorners p}
    (h1 : frameCoord1 p u = frameCoord1 p v) (h2 : frameCoord2 p u = frameCoord2 p v)
    (h3 : frameCoord3 p u = frameCoord3 p v) : u = v := by
  rw [eq_frameCoord_smul p u, eq_frameCoord_smul p v, h1, h2, h3]

theorem tangentSpaceCastModel_eq_frameCoord (p : Sol) (v : TangentSpace solModelWithCorners p) :
    tangentSpaceCastModel solModelWithCorners p v =
      (exp (-p.z) * frameCoord1 p v, exp p.z * frameCoord2 p v, frameCoord3 p v) := by
  conv_lhs => rw [eq_frameCoord_smul p v]
  simp only [map_add, map_smul, tangentSpaceCastModel_e1, tangentSpaceCastModel_e2,
    tangentSpaceCastModel_e3]
  ext <;> simp [mul_comm]

/-- Inner product of two tangent vectors on `Sol` in terms of their frame coordinates. -/
theorem inner_eq_frameCoord (p : Sol) (u v : TangentSpace solModelWithCorners p) :
    ⟪u, v⟫ =
      frameCoord1 p u * frameCoord1 p v +
        frameCoord2 p u * frameCoord2 p v +
        frameCoord3 p u * frameCoord3 p v := by
  conv_lhs => rw [eq_frameCoord_smul p u]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm v (e1 p), real_inner_comm v (e2 p), real_inner_comm v (e3 p),
    ← frameCoord1_def, ← frameCoord2_def, ← frameCoord3_def]

/-- Squared Riemannian norm of a tangent vector on `Sol` in terms of its frame coordinates. -/
theorem norm_sq_eq_frameCoord_sq (p : Sol) (v : TangentSpace solModelWithCorners p) :
    ‖v‖ ^ 2 = frameCoord1 p v ^ 2 + frameCoord2 p v ^ 2 + frameCoord3 p v ^ 2 := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, inner_eq_frameCoord]; ring

private theorem repr_frameOrthonormalBasis_zero (p : Sol)
    (v : TangentSpace solModelWithCorners p) :
    (frameOrthonormalBasis p).toBasis.repr v 0 = frameCoord1 p v := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    frameOrthonormalBasis_zero, real_inner_comm, frameCoord1_def]

private theorem repr_frameOrthonormalBasis_one (p : Sol)
    (v : TangentSpace solModelWithCorners p) :
    (frameOrthonormalBasis p).toBasis.repr v 1 = frameCoord2 p v := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    frameOrthonormalBasis_one, real_inner_comm, frameCoord2_def]

private theorem repr_frameOrthonormalBasis_two (p : Sol)
    (v : TangentSpace solModelWithCorners p) :
    (frameOrthonormalBasis p).toBasis.repr v 2 = frameCoord3 p v := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    frameOrthonormalBasis_two, real_inner_comm, frameCoord3_def]

private def stdModelBasis : Module.Basis (Fin 3) ℝ SolModel :=
  (frameOrthonormalBasis 1).toBasis.map (tangentSpaceCastModel solModelWithCorners 1).toLinearEquiv

private theorem stdModelBasis_repr_zero (u : SolModel) : stdModelBasis.repr u 0 = u.1 := by
  rw [stdModelBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    repr_frameOrthonormalBasis_zero]; simp [frameCoord1_symm]

private theorem stdModelBasis_repr_one (u : SolModel) : stdModelBasis.repr u 1 = u.2.1 := by
  rw [stdModelBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    repr_frameOrthonormalBasis_one]; simp [frameCoord2_symm]

private theorem stdModelBasis_repr_two (u : SolModel) : stdModelBasis.repr u 2 = u.2.2 := by
  rw [stdModelBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    repr_frameOrthonormalBasis_two]; simp [frameCoord3_symm]

private def modelStdOrientation :
    TauCeti.Manifold.Orientation solModelWithCorners SolModel (Fin 3) :=
  TauCeti.Manifold.Orientation.model (I := solModelWithCorners)
    stdModelBasis.orientation card_fin_eq_finrank_model

private theorem contMDiff_one_toProd :
    ContMDiff solModelWithCorners solModelWithCorners 1 toProd := by
  simpa only [coe_toProdDiffeomorph] using toProdDiffeomorph.contMDiff.of_le (by simp)

private theorem isInvertible_mfderiv_toProd (p : Sol) :
    (mfderiv solModelWithCorners solModelWithCorners toProd p).IsInvertible :=
  ⟨tangentSpaceCastModel solModelWithCorners p,
    ContinuousLinearMap.ext fun v ↦ (mfderiv_toProd_apply p v).symm⟩

/-- Canonical global orientation of `Sol` in which `{e1 p, e2 p, e3 p}` is positively oriented at
every point `p : Sol`. -/
def solOrientation : TauCeti.Manifold.Orientation solModelWithCorners Sol (Fin 3) :=
  TauCeti.Manifold.Orientation.pullback modelStdOrientation contMDiff_one_toProd
    isInvertible_mfderiv_toProd card_fin_eq_finrank_model

/-- At every point `p : Sol`, the global orthonormal frame `{e1 p, e2 p, e3 p}` induces the
canonical tangent-space orientation `solOrientation.orientationAt p`. -/
@[simp, grind =]
theorem orientation_frameOrthonormalBasis (p : Sol) :
    (frameOrthonormalBasis p).toBasis.orientation = solOrientation.orientationAt p := by
  apply (_root_.Orientation.map (Fin 3)
    (tangentSpaceCastModel solModelWithCorners p).toLinearEquiv).injective
  have hpull := TauCeti.Manifold.Orientation.map_orientationAt_pullback modelStdOrientation
    contMDiff_one_toProd isInvertible_mfderiv_toProd card_fin_eq_finrank_model p
    (tangentSpaceCastModel solModelWithCorners p)
    (ContinuousLinearMap.ext fun v ↦ (mfderiv_toProd_apply p v).symm)
  rw [← Module.Basis.orientation_map]
  refine Eq.trans ?_ hpull.symm
  rw [modelStdOrientation, TauCeti.Manifold.Orientation.orientationAt_model, eq_comm]
  refine (Module.Basis.orientation_eq_iff_det_pos stdModelBasis _).mpr ?_
  rw [Module.Basis.det_apply]
  have hmat : stdModelBasis.toMatrix
      ((frameOrthonormalBasis p).toBasis.map
        (tangentSpaceCastModel solModelWithCorners p).toLinearEquiv) =
      Matrix.diagonal ![exp (-p.z), exp p.z, 1] := by
    ext i j; rw [Module.Basis.toMatrix_apply]
    fin_cases j <;> fin_cases i <;>
      simp [stdModelBasis_repr_zero, stdModelBasis_repr_one, stdModelBasis_repr_two]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one]
  rw [← exp_add, neg_add_cancel, exp_zero]; exact zero_lt_one

/-- The Riemannian volume form of `solOrientation` evaluates to `1` on `{e1 p, e2 p, e3 p}`. -/
@[grind =]
theorem riemannianVolumeForm_solOrientation_frame (p : Sol) :
    riemannianVolumeForm solOrientation p (frameOrthonormalBasis p) = 1 :=
  riemannianVolumeForm_apply_orthonormal solOrientation p (frameOrthonormalBasis p)
    (orientation_frameOrthonormalBasis p)

/-- Explicit formula for the Riemannian cross product on `(Sol, solOrientation)` in the global
orthonormal frame `{e1 p, e2 p, e3 p}`. -/
theorem riemannianCross_sol_eq (p : Sol) (u v : TangentSpace solModelWithCorners p) :
    TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation p u v =
      (frameCoord2 p u * frameCoord3 p v - frameCoord3 p u * frameCoord2 p v) • e1 p +
        (frameCoord3 p u * frameCoord1 p v - frameCoord1 p u * frameCoord3 p v) • e2 p +
        (frameCoord1 p u * frameCoord2 p v - frameCoord2 p u * frameCoord1 p v) • e3 p := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [TauCeti.Manifold.inner_riemannianCross,
    ContinuousAlternatingMap.apply_eq_det_mul (riemannianVolumeForm solOrientation p)
      (frameOrthonormalBasis p).toBasis ![u, v, w]]
  have hvol : riemannianVolumeForm solOrientation p (frameOrthonormalBasis p).toBasis = 1 := by
    simpa only [OrthonormalBasis.coe_toBasis] using riemannianVolumeForm_solOrientation_frame p
  rw [hvol, mul_one, Module.Basis.det_apply, Matrix.det_fin_three, inner_eq_frameCoord]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, repr_frameOrthonormalBasis_zero,
    repr_frameOrthonormalBasis_one, repr_frameOrthonormalBasis_two, frameCoord1_add,
    frameCoord2_add, frameCoord3_add, frameCoord1_smul, frameCoord2_smul, frameCoord3_smul,
    frameCoord1_e1, frameCoord1_e2, frameCoord1_e3, frameCoord2_e1, frameCoord2_e2, frameCoord2_e3,
    frameCoord3_e1, frameCoord3_e2, frameCoord3_e3]
  ring

@[simp, grind =] theorem riemannianCross_e1_e2 (p : Sol) :
    TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation p (e1 p) (e2 p) = e3 p := by
  rw [riemannianCross_sol_eq]; simp
@[simp, grind =] theorem riemannianCross_e2_e1 (p : Sol) :
    TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation p (e2 p) (e1 p) =
      -e3 p := by
  rw [riemannianCross_sol_eq]; simp
@[simp, grind =] theorem riemannianCross_e2_e3 (p : Sol) :
    TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation p (e2 p) (e3 p) = e1 p := by
  rw [riemannianCross_sol_eq]; simp
@[simp, grind =] theorem riemannianCross_e3_e2 (p : Sol) :
    TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation p (e3 p) (e2 p) =
      -e1 p := by
  rw [riemannianCross_sol_eq]; simp
@[simp, grind =] theorem riemannianCross_e3_e1 (p : Sol) :
    TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation p (e3 p) (e1 p) = e2 p := by
  rw [riemannianCross_sol_eq]; simp
@[simp, grind =] theorem riemannianCross_e1_e3 (p : Sol) :
    TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation p (e1 p) (e3 p) =
      -e2 p := by
  rw [riemannianCross_sol_eq]; simp

/-! ### 3. Orientation behavior and frame action of basic Sol isometries -/

private theorem tangentSpaceCastModel_mfderiv_toIsom (q p : Sol)
    (v : TangentSpace solModelWithCorners p) :
    tangentSpaceCastModel solModelWithCorners (toIsom q p)
        (mfderiv solModelWithCorners solModelWithCorners (toIsom q) p v) =
      (exp (-q.z) * (tangentSpaceCastModel solModelWithCorners p v).1,
        exp q.z * (tangentSpaceCastModel solModelWithCorners p v).2.1,
        (tangentSpaceCastModel solModelWithCorners p v).2.2) := by
  let L : SolModel →L[ℝ] SolModel :=
    (exp (-q.z) • coordX).prod ((exp q.z • coordY).prod coordZ)
  have hmap : ((toProd ∘ ⇑(toIsom q)) ∘ toProd.symm) = fun r : SolModel ↦ L r + toProd q := by
    funext r; ext <;> simp [L, coordX, coordY, coordZ, add_comm]
  rw [← fderiv_toProd_isometry_apply (toIsom q) p v, hmap,
    (L.hasFDerivAt.add_const (toProd q)).fderiv]
  simp [L, coordX, coordY, coordZ]

@[simp, grind =] theorem mfderiv_toIsom_e1 (q p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners (toIsom q) p (e1 p) = e1 (toIsom q p) := by
  apply (tangentSpaceCastModel solModelWithCorners (toIsom q p)).injective
  rw [tangentSpaceCastModel_mfderiv_toIsom, tangentSpaceCastModel_e1, tangentSpaceCastModel_e1]
  simp [← exp_add, neg_add_rev, add_comm]

@[simp, grind =] theorem mfderiv_toIsom_e2 (q p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners (toIsom q) p (e2 p) = e2 (toIsom q p) := by
  apply (tangentSpaceCastModel solModelWithCorners (toIsom q p)).injective
  rw [tangentSpaceCastModel_mfderiv_toIsom, tangentSpaceCastModel_e2, tangentSpaceCastModel_e2]
  simp [← exp_add]

@[simp, grind =] theorem mfderiv_toIsom_e3 (q p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners (toIsom q) p (e3 p) = e3 (toIsom q p) := by
  apply (tangentSpaceCastModel solModelWithCorners (toIsom q p)).injective
  rw [tangentSpaceCastModel_mfderiv_toIsom, tangentSpaceCastModel_e3, tangentSpaceCastModel_e3]
  simp

private theorem tangentSpaceCastModel_mfderiv_axisSwap (p : Sol)
    (v : TangentSpace solModelWithCorners p) :
    tangentSpaceCastModel solModelWithCorners (axisSwap p)
        (mfderiv solModelWithCorners solModelWithCorners axisSwap p v) =
      ((tangentSpaceCastModel solModelWithCorners p v).2.1,
        (tangentSpaceCastModel solModelWithCorners p v).1,
        -(tangentSpaceCastModel solModelWithCorners p v).2.2) := by
  let L : SolModel →L[ℝ] SolModel := coordY.prod (coordX.prod (-coordZ))
  have hΨ : ∀ q : Sol, axisSwap q = toProd.symm (L (toProd q)) := fun q ↦ by
    ext <;> simp [L, coordX, coordY, coordZ]
  simpa [L, coordX, coordY, coordZ] using
    tangentSpaceCastModel_mfderiv_of_eq_linear axisSwap L hΨ p v

@[simp, grind =] theorem mfderiv_axisSwap_e1 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners axisSwap p (e1 p) = e2 (axisSwap p) := by
  apply (tangentSpaceCastModel solModelWithCorners (axisSwap p)).injective
  rw [tangentSpaceCastModel_mfderiv_axisSwap, tangentSpaceCastModel_e1, tangentSpaceCastModel_e2]
  simp

@[simp, grind =] theorem mfderiv_axisSwap_e2 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners axisSwap p (e2 p) = e1 (axisSwap p) := by
  apply (tangentSpaceCastModel solModelWithCorners (axisSwap p)).injective
  rw [tangentSpaceCastModel_mfderiv_axisSwap, tangentSpaceCastModel_e2, tangentSpaceCastModel_e1]
  simp

@[simp, grind =] theorem mfderiv_axisSwap_e3 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners axisSwap p (e3 p) = -e3 (axisSwap p) := by
  apply (tangentSpaceCastModel solModelWithCorners (axisSwap p)).injective
  rw [tangentSpaceCastModel_mfderiv_axisSwap, tangentSpaceCastModel_e3, map_neg,
    tangentSpaceCastModel_e3]; simp

private theorem tangentSpaceCastModel_mfderiv_reflection (p : Sol)
    (v : TangentSpace solModelWithCorners p) :
    tangentSpaceCastModel solModelWithCorners (reflection p)
        (mfderiv solModelWithCorners solModelWithCorners reflection p v) =
      ((tangentSpaceCastModel solModelWithCorners p v).1,
        -(tangentSpaceCastModel solModelWithCorners p v).2.1,
        (tangentSpaceCastModel solModelWithCorners p v).2.2) := by
  let L : SolModel →L[ℝ] SolModel := coordX.prod ((-coordY).prod coordZ)
  have hΨ : ∀ q : Sol, reflection q = toProd.symm (L (toProd q)) := fun q ↦ by
    ext <;> simp [L, coordX, coordY, coordZ]
  simpa [L, coordX, coordY, coordZ] using
    tangentSpaceCastModel_mfderiv_of_eq_linear reflection L hΨ p v

@[simp, grind =] theorem mfderiv_yReflIsom_e1 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners yReflIsom p (e1 p) = e1 (yReflIsom p) := by
  rw [yReflIsom_def]; apply (tangentSpaceCastModel solModelWithCorners (reflection p)).injective
  rw [tangentSpaceCastModel_mfderiv_reflection, tangentSpaceCastModel_e1, tangentSpaceCastModel_e1]
  simp

@[simp, grind =] theorem mfderiv_yReflIsom_e2 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners yReflIsom p (e2 p) = -e2 (yReflIsom p) := by
  rw [yReflIsom_def]; apply (tangentSpaceCastModel solModelWithCorners (reflection p)).injective
  rw [tangentSpaceCastModel_mfderiv_reflection, tangentSpaceCastModel_e2, map_neg,
    tangentSpaceCastModel_e2]; simp

@[simp, grind =] theorem mfderiv_yReflIsom_e3 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners yReflIsom p (e3 p) = e3 (yReflIsom p) := by
  rw [yReflIsom_def]; apply (tangentSpaceCastModel solModelWithCorners (reflection p)).injective
  rw [tangentSpaceCastModel_mfderiv_reflection, tangentSpaceCastModel_e3, tangentSpaceCastModel_e3]
  simp

private theorem tangentSpaceCastModel_mfderiv_xReflIsom (p : Sol)
    (v : TangentSpace solModelWithCorners p) :
    tangentSpaceCastModel solModelWithCorners (xReflIsom p)
        (mfderiv solModelWithCorners solModelWithCorners xReflIsom p v) =
      (-(tangentSpaceCastModel solModelWithCorners p v).1,
        (tangentSpaceCastModel solModelWithCorners p v).2.1,
        (tangentSpaceCastModel solModelWithCorners p v).2.2) := by
  let L : SolModel →L[ℝ] SolModel := (-coordX).prod (coordY.prod coordZ)
  have hΨ : ∀ q : Sol, xReflIsom q = toProd.symm (L (toProd q)) := fun q ↦ by
    ext <;> simp [L, coordX, coordY, coordZ]
  simpa [L, coordX, coordY, coordZ] using
    tangentSpaceCastModel_mfderiv_of_eq_linear xReflIsom L hΨ p v

@[simp, grind =] theorem mfderiv_xReflIsom_e1 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners xReflIsom p (e1 p) = -e1 (xReflIsom p) := by
  apply (tangentSpaceCastModel solModelWithCorners (xReflIsom p)).injective
  rw [tangentSpaceCastModel_mfderiv_xReflIsom, tangentSpaceCastModel_e1, map_neg,
    tangentSpaceCastModel_e1]; simp

@[simp, grind =] theorem mfderiv_xReflIsom_e2 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners xReflIsom p (e2 p) = e2 (xReflIsom p) := by
  apply (tangentSpaceCastModel solModelWithCorners (xReflIsom p)).injective
  rw [tangentSpaceCastModel_mfderiv_xReflIsom, tangentSpaceCastModel_e2, tangentSpaceCastModel_e2]
  simp

@[simp, grind =] theorem mfderiv_xReflIsom_e3 (p : Sol) :
    mfderiv solModelWithCorners solModelWithCorners xReflIsom p (e3 p) = e3 (xReflIsom p) := by
  apply (tangentSpaceCastModel solModelWithCorners (xReflIsom p)).injective
  rw [tangentSpaceCastModel_mfderiv_xReflIsom, tangentSpaceCastModel_e3, tangentSpaceCastModel_e3]
  simp

/-- Left translation `toIsom q` preserves `solOrientation` at every point `p : Sol`. -/
theorem isOrientationPreserving_toIsom (q p : Sol) :
    solOrientation.IsOrientationPreservingAt solOrientation (toIsom q) p := by
  refine (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (frameOrthonormalBasis p).toBasis (frameOrthonormalBasis (toIsom q p)).toBasis ?_).mpr ?_
  · intro i; fin_cases i <;> simp
  · rw [orientation_frameOrthonormalBasis, orientation_frameOrthonormalBasis]
    exact iff_of_true rfl rfl

/-- The dihedral involution `axisSwap` preserves `solOrientation` at every point `p : Sol`. -/
theorem isOrientationPreserving_axisSwap (p : Sol) :
    solOrientation.IsOrientationPreservingAt solOrientation axisSwap p := by
  let b' := (frameOrthonormalBasis p).toBasis.map
    (axisSwap.mfderivToLinearIsometryEquiv p).toLinearEquiv
  refine (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (frameOrthonormalBasis p).toBasis b' (fun i ↦ by simp [b'])).mpr ?_
  rw [orientation_frameOrthonormalBasis p, iff_true_left rfl,
    ← orientation_frameOrthonormalBasis (axisSwap p), eq_comm]
  refine (Module.Basis.orientation_eq_iff_det_pos
    (frameOrthonormalBasis (axisSwap p)).toBasis b').mpr ?_
  rw [Module.Basis.det_apply]
  have hmat : (frameOrthonormalBasis (axisSwap p)).toBasis.toMatrix b' =
      Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [b', OrthonormalBasis.repr_apply_apply]
  rw [hmat, Matrix.det_fin_three]
  norm_num

/-- Reflection `yReflIsom` reverses `solOrientation` at every point `p : Sol`. -/
theorem isOrientationReversing_yReflIsom (p : Sol) :
    solOrientation.IsOrientationReversingAt solOrientation yReflIsom p := by
  let b' := (frameOrthonormalBasis p).toBasis.map
    (yReflIsom.mfderivToLinearIsometryEquiv p).toLinearEquiv
  refine (TauCeti.Manifold.Orientation.isOrientationReversingAt_iff_of_basis
    (frameOrthonormalBasis p).toBasis b' (fun i ↦ by simp [b'])).mpr ?_
  rw [orientation_frameOrthonormalBasis p, iff_true_left rfl,
    ← orientation_frameOrthonormalBasis (yReflIsom p),
    ← Module.Basis.orientation_ne_iff_eq_neg, ne_comm, Ne,
    Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply]
  have hmat : (frameOrthonormalBasis (yReflIsom p)).toBasis.toMatrix b' =
      Matrix.diagonal ![1, -1, 1] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [b', OrthonormalBasis.repr_apply_apply]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

/-- Reflection `xReflIsom` reverses `solOrientation` at every point `p : Sol`. -/
theorem isOrientationReversing_xReflIsom (p : Sol) :
    solOrientation.IsOrientationReversingAt solOrientation xReflIsom p := by
  have hcoe : (xReflIsom : Sol → Sol) = axisSwap ∘ yReflIsom ∘ axisSwap := by
    funext q; simp [xReflIsom_def, yReflIsom_def, RiemannianIsometry.mul_apply]
  rw [hcoe]
  exact (isOrientationPreserving_axisSwap _).comp_reversing
    ((isOrientationReversing_yReflIsom _).comp_preserving (isOrientationPreserving_axisSwap p))

/-- The differential of `yReflIsom` negates `solOrientation.orientationAt p`. -/
@[simp, grind =]
theorem map_orientationAt_yReflIsom (p : Sol) :
    _root_.Orientation.map (Fin 3)
        (yReflIsom.mfderivToLinearIsometryEquiv p).toLinearEquiv
        (solOrientation.orientationAt p) = -solOrientation.orientationAt (yReflIsom p) := by
  let _ : FiniteDimensional ℝ (TangentSpace solModelWithCorners p) :=
    LinearEquiv.finiteDimensional (tangentSpaceCastModel solModelWithCorners p).symm.toLinearEquiv
  let e : TangentSpace solModelWithCorners p ≃L[ℝ] TangentSpace solModelWithCorners (yReflIsom p) :=
    (yReflIsom.mfderivToLinearIsometryEquiv p).toLinearEquiv.toContinuousLinearEquiv
  have he : (e : TangentSpace solModelWithCorners p →L[ℝ]
      TangentSpace solModelWithCorners (yReflIsom p)) =
      mfderiv solModelWithCorners solModelWithCorners yReflIsom p :=
    ContinuousLinearMap.ext (RiemannianIsometry.mfderivToLinearIsometryEquiv_apply yReflIsom p)
  exact (TauCeti.Manifold.Orientation.isOrientationReversingAt_iff_of_coe_eq solOrientation
    solOrientation yReflIsom p e he).mp (isOrientationReversing_yReflIsom p)

/-- The differential of `xReflIsom` negates `solOrientation.orientationAt p`. -/
@[simp, grind =]
theorem map_orientationAt_xReflIsom (p : Sol) :
    _root_.Orientation.map (Fin 3)
        (xReflIsom.mfderivToLinearIsometryEquiv p).toLinearEquiv
        (solOrientation.orientationAt p) = -solOrientation.orientationAt (xReflIsom p) := by
  let _ : FiniteDimensional ℝ (TangentSpace solModelWithCorners p) :=
    LinearEquiv.finiteDimensional (tangentSpaceCastModel solModelWithCorners p).symm.toLinearEquiv
  let e : TangentSpace solModelWithCorners p ≃L[ℝ] TangentSpace solModelWithCorners (xReflIsom p) :=
    (xReflIsom.mfderivToLinearIsometryEquiv p).toLinearEquiv.toContinuousLinearEquiv
  have he : (e : TangentSpace solModelWithCorners p →L[ℝ]
      TangentSpace solModelWithCorners (xReflIsom p)) =
      mfderiv solModelWithCorners solModelWithCorners xReflIsom p :=
    ContinuousLinearMap.ext (RiemannianIsometry.mfderivToLinearIsometryEquiv_apply xReflIsom p)
  exact (TauCeti.Manifold.Orientation.isOrientationReversingAt_iff_of_coe_eq solOrientation
    solOrientation xReflIsom p e he).mp (isOrientationReversing_xReflIsom p)

/-- Horizontal half-turn `xyNegIsom` preserves `solOrientation` at every point `p : Sol`. -/
theorem isOrientationPreserving_xyNegIsom (p : Sol) :
    solOrientation.IsOrientationPreservingAt solOrientation xyNegIsom p := by
  have hcoe : (xyNegIsom : Sol → Sol) = xReflIsom ∘ yReflIsom := by
    funext q; simp [xyNegIsom_def, RiemannianIsometry.mul_apply]
  rw [hcoe]; exact (isOrientationReversing_xReflIsom _).comp (isOrientationReversing_yReflIsom p)

/-- Dihedral involution `xyNegSwapIsom` preserves `solOrientation` at every point `p : Sol`. -/
theorem isOrientationPreserving_xyNegSwapIsom (p : Sol) :
    solOrientation.IsOrientationPreservingAt solOrientation xyNegSwapIsom p := by
  have hcoe : (xyNegSwapIsom : Sol → Sol) = xyNegIsom ∘ axisSwap := by
    funext q; simp [xyNegSwapIsom_def, RiemannianIsometry.mul_apply]
  rw [hcoe]; exact (isOrientationPreserving_xyNegIsom _).comp (isOrientationPreserving_axisSwap p)

end Papers.arxiv_2404_01963
