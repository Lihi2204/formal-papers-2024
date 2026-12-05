module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05997.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strain–Displacement Relations and Kirchhoff–Love Layer Strains

This module formalizes the strain–displacement relations, tangent compatibility equations, and
linear Kirchhoff–Love thin-shell kinematics of Yoshiki Jikumaru, *Symmetries in the linear theory
of the deformation of thin shells*, `arXiv:2406.05997v2`, in Lean with standard Lean axioms:

1. **Deformed middle surface and strain–displacement relations (Section 4, eqs. (12)–(14))**:
   displacement vector $\Delta = u \mathbf{e}_1 + v \mathbf{e}_2 + w \mathbf{N}$, deformed
   surface $\mathbf{R} = \mathbf{r} + \Delta$, strains $\varepsilon_1, \varepsilon_2, \omega_1,
   \omega_2, \omega = \omega_1 + \omega_2$, deflection angles $\vartheta, \psi$, deformed tangent
   formulas for $\mathbf{R}_\alpha, \mathbf{R}_\beta$, and $C^1$ regularity for $C^2$
   displacements.
2. **Tangent compatibility and quantities $P, Q$ (Lemma 4.1, Remark 4.2, eqs. (15)–(18))**:
   general three-component equivalence for $(\mathbf{R}_\alpha)_\beta = (\mathbf{R}_\beta)_\alpha$,
   vanishing of the normal component for $C^2$ displacements, the repaired twist identity, and the
   strain identities for $P$ and $Q$.
3. **Linear thin-shell kinematics and Kirchhoff–Love parallel layers (Section 5, eqs. (19)–(24))**:
   linearized metric coefficients $A_1', A_2'$, frame matrix $\Omega$, skew-symmetry criterion
   $\omega_1 + \omega_2 = 0$, first-order derivative justifications of
   $A_i' = A_i(1 + \varepsilon_i)$ and $\Phi' = \Phi(E + \Omega)$, curvature changes and twist
   $k_1, k_2, \tau$, parallel-surface metric/connection/Weingarten invariance, and the exact
   Kirchhoff–Love layer strain formulas for $\varepsilon_1^{(z)}, \varepsilon_2^{(z)},
   \omega^{(z)}$.

## Main declarations

- Section 4: `displacementVec`, `deformedSurface`, `strainEps1`, `strainEps2`, `strainOmega1`,
  `strainOmega2`, `strainOmega`, `deflectTheta`, `deflectPsi`, `eps1`, `eps2`, `omega1`, `omega2`,
  `shearOmega`, `thetaDefl`, `psiDefl`, `paramTangent_deformedSurface_zero`,
  `paramTangent_deformedSurface_one`, `deformedTanField_compat_iff`, `lemma_4_1_compat_iff`,
  `remark_4_2_third_component`, `remark_4_2_twist_identity`, `strainP`, `strainQ`,
  `strainP_eq_neg_partialX_omega1_add`, `strainQ_eq_neg_partialY_omega2_add`.
- Section 5: `deformedA1`, `deformedA2`, `omegaMat`, `deformedFramePhi`,
  `omegaMat_transpose_eq_neg_iff`, `scaledDeformedFrame`, `hasDerivAt_scaledDeformedFrame`,
  `curvChangeK1`, `curvChangeK2`, `twistTau1`, `twistTau2`, `shellK1`, `shellK2`, `shellTau1`,
  `shellTau2`, `shellTau1_eq_shellTau2`, `parallelSurface`, `layerDispU`, `layerDispV`,
  `layerDispW`, `metricA1_parallelSurface`, `metricA2_parallelSurface`, `coeffP_parallelSurface`,
  `coeffQ_parallelSurface`, `eps1_parallelSurface_layer`, `eps2_parallelSurface_layer`,
  `shearOmega_parallelSurface_layer`.

## Source correspondence

Corresponds to Section 4 (*The strain-displacement relations*, eqs. (12)–(18)) and Section 5
(*The linear theory of thin shells and the hypothesis of Kirchhoff-Love*, eqs. (19)–(24)) of
`arXiv:2406.05997v2`.

## Formalization Notes

Two minor typographical slips in `arXiv:2406.05997v2` are repaired here:
1. In Remark 4.2 (`\eqref{eq:compati_R3}`), the first numerator is printed as
   $\psi_\alpha - p \psi$ instead of $\psi_\alpha - p \vartheta$ (eq. (24) uses the correct
   $\psi_\alpha - p \vartheta$).
2. In Section 5, eq. (23), the layer shear strain numerator is printed with
   $2(1 + z \mathcal{H}) z \tau$ instead of $2(1 - z \mathcal{H}) z \tau$ (since
   $1/R_1 + 1/R_2 = -2\mathcal{H}$, matching the denominator
   $1 - 2\mathcal{H} z + \mathcal{K} z^2$).
-/

public section

open Matrix Set WithLp
open scoped EuclideanSpace Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private differentiability helpers -/

private lemma diffAt_metricA1 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) : DifferentiableAt ℝ (metricA1 r) x :=
  (hr.contDiffOn_metricA1.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
private lemma diffAt_metricA2 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) : DifferentiableAt ℝ (metricA2 r) x :=
  (hr.contDiffOn_metricA2.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
private lemma diffAt_unitTan1 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) : DifferentiableAt ℝ (unitTan1 r) x :=
  (hr.contDiffOn_unitTan1.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
private lemma diffAt_unitTan2 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) : DifferentiableAt ℝ (unitTan2 r) x :=
  (hr.contDiffOn_unitTan2.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
private lemma diffAt_unitNormal {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) : DifferentiableAt ℝ (ParametricSurface.unitNormal r) x :=
  (hr.contDiffOn_unitNormal.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
private lemma diffAt_coeffH0 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) : DifferentiableAt ℝ (coeffH0 r) x :=
  (hr.contDiffOn_coeffH0.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero
private lemma diffAt_coeffK0 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    {x : ℝ²} (hx : x ∈ U) : DifferentiableAt ℝ (coeffK0 r) x :=
  (hr.contDiffOn_coeffK0.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero
private lemma contDiffOn_inv_metricA1 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 1 (fun x ↦ 1 / metricA1 r x) U :=
  contDiffOn_const.div (hr.contDiffOn_metricA1.of_le (by norm_num))
    fun _ hx ↦ (hr.metricA1_pos hx).ne'
private lemma contDiffOn_inv_metricA2 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U) :
    ContDiffOn ℝ 1 (fun x ↦ 1 / metricA2 r x) U :=
  contDiffOn_const.div (hr.contDiffOn_metricA2.of_le (by norm_num))
    fun _ hx ↦ (hr.metricA2_pos hx).ne'

/-! ### 1. Section 4: Displacement vector, deformed surface, and strain–displacement relations -/

section StrainDisplacement

/-- Displacement vector $\Delta = u \mathbf{e}_1 + v \mathbf{e}_2 + w \mathbf{N}$ (eq. (12)). -/
def displacementVec (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) : ℝ³ :=
  u x • unitTan1 r x + v x • unitTan2 r x + w x • ParametricSurface.unitNormal r x

/-- Deformed middle surface $\mathbf{R} = \mathbf{r} + \Delta$ (eq. (12)). -/
def deformedSurface (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) : ℝ³ :=
  r x + displacementVec r u v w x

theorem displacementVec_def (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) :
    displacementVec r u v w = fun x ↦
      u x • unitTan1 r x + v x • unitTan2 r x + w x • ParametricSurface.unitNormal r x := by rfl
@[simp, grind =] theorem displacementVec_apply (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    displacementVec r u v w x =
      u x • unitTan1 r x + v x • unitTan2 r x + w x • ParametricSurface.unitNormal r x := by rfl
theorem deformedSurface_def (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) :
    deformedSurface r u v w = fun x ↦ r x + displacementVec r u v w x := by rfl
@[simp, grind =] theorem deformedSurface_apply (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    deformedSurface r u v w x = r x + displacementVec r u v w x := by rfl

/-- Intrinsic first normal strain $\varepsilon_1 = A_1^{-1}(u_\alpha + p v + H_\circ w)$
(eq. (14)). -/
def strainEps1 (A₁ p H0 u v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 / A₁ x) * (MinimalSurface.partialX u x + p x * v x + H0 x * w x)
/-- Intrinsic second normal strain $\varepsilon_2 = A_2^{-1}(v_\beta + q u + K_\circ w)$
(eq. (14)). -/
def strainEps2 (A₂ q K0 u v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 / A₂ x) * (MinimalSurface.partialY v x + q x * u x + K0 x * w x)
/-- Intrinsic first shear component $\omega_1 = A_1^{-1}(v_\alpha - p u)$ (eq. (14)). -/
def strainOmega1 (A₁ p u v : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 / A₁ x) * (MinimalSurface.partialX v x - p x * u x)
/-- Intrinsic second shear component $\omega_2 = A_2^{-1}(u_\beta - q v)$ (eq. (14)). -/
def strainOmega2 (A₂ q u v : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 / A₂ x) * (MinimalSurface.partialY u x - q x * v x)
/-- Intrinsic shear strain $\omega = \omega_1 + \omega_2$ (eq. (14)). -/
def strainOmega (A₁ A₂ p q u v : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  strainOmega1 A₁ p u v x + strainOmega2 A₂ q u v x
/-- Intrinsic first deflection angle $\vartheta = A_1^{-1}(-w_\alpha + H_\circ u)$ (eq. (14)). -/
def deflectTheta (A₁ H0 u w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 / A₁ x) * (-MinimalSurface.partialX w x + H0 x * u x)
/-- Intrinsic second deflection angle $\psi = A_2^{-1}(-w_\beta + K_\circ v)$ (eq. (14)). -/
def deflectPsi (A₂ K0 v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 / A₂ x) * (-MinimalSurface.partialY w x + K0 x * v x)

theorem strainEps1_def (A₁ p H0 u v w : ℝ² → ℝ) :
    strainEps1 A₁ p H0 u v w =
      fun x ↦ (1 / A₁ x) * (MinimalSurface.partialX u x + p x * v x + H0 x * w x) := by rfl
@[simp, grind =] theorem strainEps1_apply (A₁ p H0 u v w : ℝ² → ℝ) (x : ℝ²) :
    strainEps1 A₁ p H0 u v w x =
      (1 / A₁ x) * (MinimalSurface.partialX u x + p x * v x + H0 x * w x) := by rfl
theorem strainEps2_def (A₂ q K0 u v w : ℝ² → ℝ) :
    strainEps2 A₂ q K0 u v w =
      fun x ↦ (1 / A₂ x) * (MinimalSurface.partialY v x + q x * u x + K0 x * w x) := by rfl
@[simp, grind =] theorem strainEps2_apply (A₂ q K0 u v w : ℝ² → ℝ) (x : ℝ²) :
    strainEps2 A₂ q K0 u v w x =
      (1 / A₂ x) * (MinimalSurface.partialY v x + q x * u x + K0 x * w x) := by rfl
theorem strainOmega1_def (A₁ p u v : ℝ² → ℝ) :
    strainOmega1 A₁ p u v = fun x ↦ (1 / A₁ x) * (MinimalSurface.partialX v x - p x * u x) := by rfl
@[simp, grind =] theorem strainOmega1_apply (A₁ p u v : ℝ² → ℝ) (x : ℝ²) :
    strainOmega1 A₁ p u v x = (1 / A₁ x) * (MinimalSurface.partialX v x - p x * u x) := by rfl
theorem strainOmega2_def (A₂ q u v : ℝ² → ℝ) :
    strainOmega2 A₂ q u v = fun x ↦ (1 / A₂ x) * (MinimalSurface.partialY u x - q x * v x) := by rfl
@[simp, grind =] theorem strainOmega2_apply (A₂ q u v : ℝ² → ℝ) (x : ℝ²) :
    strainOmega2 A₂ q u v x = (1 / A₂ x) * (MinimalSurface.partialY u x - q x * v x) := by rfl
theorem strainOmega_def (A₁ A₂ p q u v : ℝ² → ℝ) :
    strainOmega A₁ A₂ p q u v = fun x ↦ strainOmega1 A₁ p u v x + strainOmega2 A₂ q u v x := by rfl
@[simp, grind =] theorem strainOmega_apply (A₁ A₂ p q u v : ℝ² → ℝ) (x : ℝ²) :
    strainOmega A₁ A₂ p q u v x = strainOmega1 A₁ p u v x + strainOmega2 A₂ q u v x := by rfl
theorem deflectTheta_def (A₁ H0 u w : ℝ² → ℝ) :
    deflectTheta A₁ H0 u w = fun x ↦ (1 / A₁ x) * (-MinimalSurface.partialX w x + H0 x * u x) := by
  rfl
@[simp, grind =] theorem deflectTheta_apply (A₁ H0 u w : ℝ² → ℝ) (x : ℝ²) :
    deflectTheta A₁ H0 u w x = (1 / A₁ x) * (-MinimalSurface.partialX w x + H0 x * u x) := by rfl
theorem deflectPsi_def (A₂ K0 v w : ℝ² → ℝ) :
    deflectPsi A₂ K0 v w = fun x ↦ (1 / A₂ x) * (-MinimalSurface.partialY w x + K0 x * v x) := by
  rfl
@[simp, grind =] theorem deflectPsi_apply (A₂ K0 v w : ℝ² → ℝ) (x : ℝ²) :
    deflectPsi A₂ K0 v w x = (1 / A₂ x) * (-MinimalSurface.partialY w x + K0 x * v x) := by rfl

/-- First normal strain $\varepsilon_1$ on a parametrized surface `r` (eq. (14)). -/
def eps1 (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  strainEps1 (metricA1 r) (coeffP r) (coeffH0 r) u v w x
/-- Second normal strain $\varepsilon_2$ on a parametrized surface `r` (eq. (14)). -/
def eps2 (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  strainEps2 (metricA2 r) (coeffQ r) (coeffK0 r) u v w x
/-- First shear component $\omega_1$ on a parametrized surface `r` (eq. (14)). -/
def omega1 (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  strainOmega1 (metricA1 r) (coeffP r) u v x
/-- Second shear component $\omega_2$ on a parametrized surface `r` (eq. (14)). -/
def omega2 (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  strainOmega2 (metricA2 r) (coeffQ r) u v x
/-- Total shear strain $\omega = \omega_1 + \omega_2$ on a parametrized surface `r` (eq. (14)). -/
def shearOmega (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  omega1 r u v x + omega2 r u v x
/-- First deflection angle $\vartheta$ on a parametrized surface `r` (eq. (14)). -/
def thetaDefl (r : ℝ² → ℝ³) (u w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  deflectTheta (metricA1 r) (coeffH0 r) u w x
/-- Second deflection angle $\psi$ on a parametrized surface `r` (eq. (14)). -/
def psiDefl (r : ℝ² → ℝ³) (v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  deflectPsi (metricA2 r) (coeffK0 r) v w x

theorem eps1_def (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) :
    eps1 r u v w = strainEps1 (metricA1 r) (coeffP r) (coeffH0 r) u v w := by rfl
@[simp, grind =] theorem eps1_apply (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    eps1 r u v w x = (1 / metricA1 r x) *
      (MinimalSurface.partialX u x + coeffP r x * v x + coeffH0 r x * w x) := by rfl
theorem eps2_def (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) :
    eps2 r u v w = strainEps2 (metricA2 r) (coeffQ r) (coeffK0 r) u v w := by rfl
@[simp, grind =] theorem eps2_apply (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    eps2 r u v w x = (1 / metricA2 r x) *
      (MinimalSurface.partialY v x + coeffQ r x * u x + coeffK0 r x * w x) := by rfl
theorem omega1_def (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) :
    omega1 r u v = strainOmega1 (metricA1 r) (coeffP r) u v := by rfl
@[simp, grind =] theorem omega1_apply (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) (x : ℝ²) :
    omega1 r u v x = (1 / metricA1 r x) * (MinimalSurface.partialX v x - coeffP r x * u x) := by rfl
theorem omega2_def (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) :
    omega2 r u v = strainOmega2 (metricA2 r) (coeffQ r) u v := by rfl
@[simp, grind =] theorem omega2_apply (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) (x : ℝ²) :
    omega2 r u v x = (1 / metricA2 r x) * (MinimalSurface.partialY u x - coeffQ r x * v x) := by rfl
theorem shearOmega_def (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) :
    shearOmega r u v = fun x ↦ omega1 r u v x + omega2 r u v x := by rfl
@[simp, grind =] theorem shearOmega_apply (r : ℝ² → ℝ³) (u v : ℝ² → ℝ) (x : ℝ²) :
    shearOmega r u v x = omega1 r u v x + omega2 r u v x := by rfl
theorem thetaDefl_def (r : ℝ² → ℝ³) (u w : ℝ² → ℝ) :
    thetaDefl r u w = deflectTheta (metricA1 r) (coeffH0 r) u w := by rfl
@[simp, grind =] theorem thetaDefl_apply (r : ℝ² → ℝ³) (u w : ℝ² → ℝ) (x : ℝ²) :
    thetaDefl r u w x = (1 / metricA1 r x) *
      (-MinimalSurface.partialX w x + coeffH0 r x * u x) := by rfl
theorem psiDefl_def (r : ℝ² → ℝ³) (v w : ℝ² → ℝ) :
    psiDefl r v w = deflectPsi (metricA2 r) (coeffK0 r) v w := by rfl
@[simp, grind =] theorem psiDefl_apply (r : ℝ² → ℝ³) (v w : ℝ² → ℝ) (x : ℝ²) :
    psiDefl r v w x = (1 / metricA2 r x) *
      (-MinimalSurface.partialY w x + coeffK0 r x * v x) := by rfl

private lemma paramTangent_deformedSurface_expand {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x)
    (i : Fin 2) :
    ParametricSurface.paramTangent (deformedSurface r u v w) x i =
      ParametricSurface.paramTangent r x i +
        (ParametricSurface.paramTangent (fun y ↦ u y • unitTan1 r y) x i +
          ParametricSurface.paramTangent (fun y ↦ v y • unitTan2 r y) x i +
          ParametricSurface.paramTangent (fun y ↦ w y • ParametricSurface.unitNormal r y) x i) := by
  have hr_d : DifferentiableAt ℝ r x := (hr.contDiffAt hx).differentiableAt (by norm_num)
  have h1 : DifferentiableAt ℝ (fun y ↦ u y • unitTan1 r y) x := hu.smul (diffAt_unitTan1 hr hx)
  have h2 : DifferentiableAt ℝ (fun y ↦ v y • unitTan2 r y) x := hv.smul (diffAt_unitTan2 hr hx)
  have h3 : DifferentiableAt ℝ (fun y ↦ w y • ParametricSurface.unitNormal r y) x :=
    hw.smul (diffAt_unitNormal hr hx)
  have h12 : DifferentiableAt ℝ (fun y ↦ u y • unitTan1 r y + v y • unitTan2 r y) x := h1.add h2
  have hdisp : DifferentiableAt ℝ (displacementVec r u v w) x := by
    rw [displacementVec_def]; exact h12.add h3
  rw [deformedSurface_def, paramTangent_add hr_d hdisp i, displacementVec_def,
    paramTangent_add h12 h3 i, paramTangent_add h1 h2 i]

/-- First tangent vector of the deformed surface $\mathbf{R}_\alpha$ (multiplied-through form of
`\eqref{eq:deform_tangent}`). -/
theorem paramTangent_deformedSurface_zero {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    ParametricSurface.paramTangent (deformedSurface r u v w) x 0 =
      metricA1 r x •
        ((1 + eps1 r u v w x) • unitTan1 r x + omega1 r u v x • unitTan2 r x -
          thetaDefl r u w x • ParametricSurface.unitNormal r x) := by
  rw [paramTangent_deformedSurface_expand hr hx hu hv hw 0, hr.paramTangent_zero_eq hx,
    paramTangent_smul_zero hu (diffAt_unitTan1 hr hx),
    paramTangent_smul_zero hv (diffAt_unitTan2 hr hx),
    paramTangent_smul_zero hw (diffAt_unitNormal hr hx),
    hr.paramTangent_unitTan1_zero hx, hr.paramTangent_unitTan2_zero hx,
    hr.paramTangent_unitNormal_zero hx]
  have hA1 : metricA1 r x ≠ 0 := (hr.metricA1_pos hx).ne'
  have hc1 : metricA1 r x * (1 + eps1 r u v w x) =
      metricA1 r x + MinimalSurface.partialX u x + coeffP r x * v x + coeffH0 r x * w x := by
    rw [eps1_apply]; field_simp [hA1]; ring
  have hc2 : metricA1 r x * omega1 r u v x = MinimalSurface.partialX v x - coeffP r x * u x := by
    rw [omega1_apply]; field_simp [hA1]
  have hc3 : -(metricA1 r x * thetaDefl r u w x) =
      MinimalSurface.partialX w x - coeffH0 r x * u x := by
    rw [thetaDefl_apply]; field_simp [hA1]; ring
  have hR : metricA1 r x •
      ((1 + eps1 r u v w x) • unitTan1 r x + omega1 r u v x • unitTan2 r x -
        thetaDefl r u w x • ParametricSurface.unitNormal r x) =
      (metricA1 r x + MinimalSurface.partialX u x + coeffP r x * v x + coeffH0 r x * w x) •
          unitTan1 r x + (MinimalSurface.partialX v x - coeffP r x * u x) • unitTan2 r x +
        (MinimalSurface.partialX w x - coeffH0 r x * u x) • ParametricSurface.unitNormal r x := by
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, hc1, hc2, sub_eq_add_neg,
      ← neg_smul, hc3]
  rw [hR]; simp only [smul_sub, smul_smul, neg_smul, add_smul, sub_smul]; module

/-- Second tangent vector of the deformed surface $\mathbf{R}_\beta$ (multiplied-through form of
`\eqref{eq:deform_tangent}`). -/
theorem paramTangent_deformedSurface_one {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    ParametricSurface.paramTangent (deformedSurface r u v w) x 1 =
      metricA2 r x •
        (omega2 r u v x • unitTan1 r x + (1 + eps2 r u v w x) • unitTan2 r x -
          psiDefl r v w x • ParametricSurface.unitNormal r x) := by
  rw [paramTangent_deformedSurface_expand hr hx hu hv hw 1, hr.paramTangent_one_eq hx,
    paramTangent_smul_one hu (diffAt_unitTan1 hr hx),
    paramTangent_smul_one hv (diffAt_unitTan2 hr hx),
    paramTangent_smul_one hw (diffAt_unitNormal hr hx),
    hr.paramTangent_unitTan1_one hx, hr.paramTangent_unitTan2_one hx,
    hr.paramTangent_unitNormal_one hx]
  have hA2 : metricA2 r x ≠ 0 := (hr.metricA2_pos hx).ne'
  have hc1 : metricA2 r x * omega2 r u v x = MinimalSurface.partialY u x - coeffQ r x * v x := by
    rw [omega2_apply]; field_simp [hA2]
  have hc2 : metricA2 r x * (1 + eps2 r u v w x) =
      metricA2 r x + MinimalSurface.partialY v x + coeffQ r x * u x + coeffK0 r x * w x := by
    rw [eps2_apply]; field_simp [hA2]; ring
  have hc3 : -(metricA2 r x * psiDefl r v w x) =
      MinimalSurface.partialY w x - coeffK0 r x * v x := by
    rw [psiDefl_apply]; field_simp [hA2]; ring
  have hR : metricA2 r x •
      (omega2 r u v x • unitTan1 r x + (1 + eps2 r u v w x) • unitTan2 r x -
        psiDefl r v w x • ParametricSurface.unitNormal r x) =
      (MinimalSurface.partialY u x - coeffQ r x * v x) • unitTan1 r x +
        (metricA2 r x + MinimalSurface.partialY v x + coeffQ r x * u x + coeffK0 r x * w x) •
          unitTan2 r x +
        (MinimalSurface.partialY w x - coeffK0 r x * v x) • ParametricSurface.unitNormal r x := by
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, hc1, hc2, sub_eq_add_neg,
      ← neg_smul, hc3]
  rw [hR]; simp only [smul_sub, smul_smul, neg_smul, add_smul, sub_smul]; module

/-- Normalized first tangent vector $A_1^{-1} \mathbf{R}_\alpha$ (`\eqref{eq:deform_tangent}`). -/
theorem inv_metricA1_smul_paramTangent_deformedSurface_zero {r : ℝ² → ℝ³} {U : Set ℝ²}
    {u v w : ℝ² → ℝ} (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    (1 / metricA1 r x) • ParametricSurface.paramTangent (deformedSurface r u v w) x 0 =
      (1 + eps1 r u v w x) • unitTan1 r x + omega1 r u v x • unitTan2 r x -
        thetaDefl r u w x • ParametricSurface.unitNormal r x := by
  rw [paramTangent_deformedSurface_zero hr hx hu hv hw, smul_smul, one_div,
    inv_mul_cancel₀ (hr.metricA1_pos hx).ne', one_smul]

/-- Normalized second tangent vector $A_2^{-1} \mathbf{R}_\beta$ (`\eqref{eq:deform_tangent}`). -/
theorem inv_metricA2_smul_paramTangent_deformedSurface_one {r : ℝ² → ℝ³} {U : Set ℝ²}
    {u v w : ℝ² → ℝ} (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    (1 / metricA2 r x) • ParametricSurface.paramTangent (deformedSurface r u v w) x 1 =
      omega2 r u v x • unitTan1 r x + (1 + eps2 r u v w x) • unitTan2 r x -
        psiDefl r v w x • ParametricSurface.unitNormal r x := by
  rw [paramTangent_deformedSurface_one hr hx hu hv hw, smul_smul, one_div,
    inv_mul_cancel₀ (hr.metricA2_pos hx).ne', one_smul]

/-! #### Smoothness of the deformed surface and strain–displacement quantities -/

/-- For $C^2$ displacements $u, v, w$ on `U`, `deformedSurface r u v w` is $C^2$ on `U`. -/
theorem contDiffOn_deformedSurface {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 2 (deformedSurface r u v w) U := by
  rw [deformedSurface_def, displacementVec_def]
  exact (hr.2.1.of_le (by norm_num)).add
    (((hu.smul hr.contDiffOn_unitTan1).add (hv.smul hr.contDiffOn_unitTan2)).add
      (hw.smul hr.contDiffOn_unitNormal))

/-- For $C^2$ displacements on `U`, `eps1 r u v w` is $C^1$ on `U`. -/
theorem contDiffOn_eps1 {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ} (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 1 (eps1 r u v w) U := by
  rw [eps1_def, strainEps1_def]
  exact (contDiffOn_inv_metricA1 hr).mul
    ((((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hu (m := (1 : WithTop ℕ∞))
      (by norm_num)).1).add (hr.contDiffOn_coeffP.mul (hv.of_le (by norm_num)))).add
      (hr.contDiffOn_coeffH0.mul (hw.of_le (by norm_num))))

/-- For $C^2$ displacements on `U`, `eps2 r u v w` is $C^1$ on `U`. -/
theorem contDiffOn_eps2 {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ} (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 1 (eps2 r u v w) U := by
  rw [eps2_def, strainEps2_def]
  exact (contDiffOn_inv_metricA2 hr).mul
    ((((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hv (m := (1 : WithTop ℕ∞))
      (by norm_num)).2).add (hr.contDiffOn_coeffQ.mul (hu.of_le (by norm_num)))).add
      (hr.contDiffOn_coeffK0.mul (hw.of_le (by norm_num))))

/-- For $C^2$ displacements on `U`, `omega1 r u v` is $C^1$ on `U`. -/
theorem contDiffOn_omega1 {r : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ² → ℝ} (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 1 (omega1 r u v) U := by
  rw [omega1_def, strainOmega1_def]
  exact (contDiffOn_inv_metricA1 hr).mul
    (((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hv (m := (1 : WithTop ℕ∞))
      (by norm_num)).1).sub (hr.contDiffOn_coeffP.mul (hu.of_le (by norm_num))))

/-- For $C^2$ displacements on `U`, `omega2 r u v` is $C^1$ on `U`. -/
theorem contDiffOn_omega2 {r : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ² → ℝ} (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 1 (omega2 r u v) U := by
  rw [omega2_def, strainOmega2_def]
  exact (contDiffOn_inv_metricA2 hr).mul
    (((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hu (m := (1 : WithTop ℕ∞))
      (by norm_num)).2).sub (hr.contDiffOn_coeffQ.mul (hv.of_le (by norm_num))))

/-- For $C^2$ displacements on `U`, `shearOmega r u v` is $C^1$ on `U`. -/
theorem contDiffOn_shearOmega {r : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 1 (shearOmega r u v) U := by
  rw [shearOmega_def]
  exact (contDiffOn_omega1 hr hu hv).add (contDiffOn_omega2 hr hu hv)

/-- For $C^2$ displacements on `U`, `thetaDefl r u w` is $C^1$ on `U`. -/
theorem contDiffOn_thetaDefl {r : ℝ² → ℝ³} {U : Set ℝ²} {u w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) (hu : ContDiffOn ℝ 2 u U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 1 (thetaDefl r u w) U := by
  rw [thetaDefl_def, deflectTheta_def]
  exact (contDiffOn_inv_metricA1 hr).mul
    (((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hw (m := (1 : WithTop ℕ∞))
      (by norm_num)).1).neg.add (hr.contDiffOn_coeffH0.mul (hu.of_le (by norm_num))))

/-- For $C^2$ displacements on `U`, `psiDefl r v w` is $C^1$ on `U`. -/
theorem contDiffOn_psiDefl {r : ℝ² → ℝ³} {U : Set ℝ²} {v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 1 (psiDefl r v w) U := by
  rw [psiDefl_def, deflectPsi_def]
  exact (contDiffOn_inv_metricA2 hr).mul
    (((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hw (m := (1 : WithTop ℕ∞))
      (by norm_num)).2).neg.add (hr.contDiffOn_coeffK0.mul (hv.of_le (by norm_num))))

end StrainDisplacement

/-! ### 2. Lemma 4.1, Remark 4.2, and quantities `P` and `Q` (eqs. (15)–(18)) -/

section CompatibilityPQ

/-- General first deformed tangent field
$A_1 ((1 + \varepsilon_1)\mathbf{e}_1 + \omega_1 \mathbf{e}_2 - \vartheta \mathbf{N})$
(eq. (13)). -/
def deformedTanField1 (r : ℝ² → ℝ³) (ε₁ ω₁ ϑ : ℝ² → ℝ) (x : ℝ²) : ℝ³ :=
  metricA1 r x •
    ((1 + ε₁ x) • unitTan1 r x + ω₁ x • unitTan2 r x - ϑ x • ParametricSurface.unitNormal r x)

/-- General second deformed tangent field
$A_2 (\omega_2 \mathbf{e}_1 + (1 + \varepsilon_2)\mathbf{e}_2 - \psi \mathbf{N})$ (eq. (13)). -/
def deformedTanField2 (r : ℝ² → ℝ³) (ε₂ ω₂ ψ : ℝ² → ℝ) (x : ℝ²) : ℝ³ :=
  metricA2 r x •
    (ω₂ x • unitTan1 r x + (1 + ε₂ x) • unitTan2 r x - ψ x • ParametricSurface.unitNormal r x)

theorem deformedTanField1_def (r : ℝ² → ℝ³) (ε₁ ω₁ ϑ : ℝ² → ℝ) :
    deformedTanField1 r ε₁ ω₁ ϑ = fun x ↦ metricA1 r x •
      ((1 + ε₁ x) • unitTan1 r x + ω₁ x • unitTan2 r x -
        ϑ x • ParametricSurface.unitNormal r x) := by rfl
@[simp, grind =] theorem deformedTanField1_apply (r : ℝ² → ℝ³) (ε₁ ω₁ ϑ : ℝ² → ℝ) (x : ℝ²) :
    deformedTanField1 r ε₁ ω₁ ϑ x = metricA1 r x •
      ((1 + ε₁ x) • unitTan1 r x + ω₁ x • unitTan2 r x -
        ϑ x • ParametricSurface.unitNormal r x) := by rfl
theorem deformedTanField2_def (r : ℝ² → ℝ³) (ε₂ ω₂ ψ : ℝ² → ℝ) :
    deformedTanField2 r ε₂ ω₂ ψ = fun x ↦ metricA2 r x •
      (ω₂ x • unitTan1 r x + (1 + ε₂ x) • unitTan2 r x -
        ψ x • ParametricSurface.unitNormal r x) := by rfl
@[simp, grind =] theorem deformedTanField2_apply (r : ℝ² → ℝ³) (ε₂ ω₂ ψ : ℝ² → ℝ) (x : ℝ²) :
    deformedTanField2 r ε₂ ω₂ ψ x = metricA2 r x •
      (ω₂ x • unitTan1 r x + (1 + ε₂ x) • unitTan2 r x -
        ψ x • ParametricSurface.unitNormal r x) := by rfl

private lemma frame_eq_zero_iff {e₁ e₂ N : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 e₁ e₂ N) (a b c : ℝ) :
    a • e₁ + b • e₂ + c • N = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have ha := congrArg (inner ℝ e₁) h
    have hb := congrArg (inner ℝ e₂) h
    have hc := congrArg (inner ℝ N) h
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b,
      hf.inner_b_t, hf.inner_b_n, hf.inner_b_b, mul_one, mul_zero, add_zero, zero_add] at ha hb hc
    exact ⟨ha, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp

/-- General three-component compatibility equivalence for deformed tangent fields
$(\mathbf{R}_\alpha)_\beta = (\mathbf{R}_\beta)_\alpha$ at a point $x \in U$. -/
theorem deformedTanField_compat_iff {r : ℝ² → ℝ³} {U : Set ℝ²}
    {ε₁ ε₂ ω₁ ω₂ ϑ ψ : ℝ² → ℝ} (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hε₁ : DifferentiableAt ℝ ε₁ x) (hε₂ : DifferentiableAt ℝ ε₂ x)
    (hω₁ : DifferentiableAt ℝ ω₁ x) (hω₂ : DifferentiableAt ℝ ω₂ x)
    (hϑ : DifferentiableAt ℝ ϑ x) (hψ : DifferentiableAt ℝ ψ x) :
    ParametricSurface.paramTangent (deformedTanField1 r ε₁ ω₁ ϑ) x 1 =
        ParametricSurface.paramTangent (deformedTanField2 r ε₂ ω₂ ψ) x 0 ↔
      (MinimalSurface.partialY (fun y ↦ metricA1 r y * ε₁ y) x -
          MinimalSurface.partialX (fun y ↦ metricA2 r y * (ω₁ y + ω₂ y)) x -
          ε₂ x * MinimalSurface.partialY (metricA1 r) x =
        -(MinimalSurface.partialX ω₁ x + coeffH0 r x * ψ x) * metricA2 r x) ∧
      (MinimalSurface.partialX (fun y ↦ metricA2 r y * ε₂ y) x -
          MinimalSurface.partialY (fun y ↦ metricA1 r y * (ω₁ y + ω₂ y)) x -
          ε₁ x * MinimalSurface.partialX (metricA2 r) x =
        -(MinimalSurface.partialY ω₂ x + coeffK0 r x * ϑ x) * metricA1 r x) ∧
      (MinimalSurface.partialY (fun y ↦ metricA1 r y * ϑ y) x -
          MinimalSurface.partialX (fun y ↦ metricA2 r y * ψ y) x +
          (ω₁ x / curvRadius2 r x - ω₂ x / curvRadius1 r x) *
            metricA1 r x * metricA2 r x = 0) := by
  have hA1 := diffAt_metricA1 hr hx; have hA2 := diffAt_metricA2 hr hx
  have he1 := diffAt_unitTan1 hr hx; have he2 := diffAt_unitTan2 hr hx
  have hN := diffAt_unitNormal hr hx
  have hA1e1 := hA1.fun_mul hε₁; have hA1w1 := hA1.fun_mul hω₁; have hA1t := hA1.fun_mul hϑ
  have hA2w2 := hA2.fun_mul hω₂; have hA2e2 := hA2.fun_mul hε₂; have hA2p := hA2.fun_mul hψ
  have hd1 : ParametricSurface.paramTangent (deformedTanField1 r ε₁ ω₁ ϑ) x 1 =
      (MinimalSurface.partialY (metricA1 r) x +
          MinimalSurface.partialY (fun y ↦ metricA1 r y * ε₁ y) x -
          coeffQ r x * (metricA1 r x * ω₁ x)) • unitTan1 r x +
        (MinimalSurface.partialY (fun y ↦ metricA1 r y * ω₁ y) x +
          coeffQ r x * (metricA1 r x + metricA1 r x * ε₁ x) -
          coeffK0 r x * (metricA1 r x * ϑ x)) • unitTan2 r x +
        (-MinimalSurface.partialY (fun y ↦ metricA1 r y * ϑ y) x -
          coeffK0 r x * (metricA1 r x * ω₁ x)) • ParametricSurface.unitNormal r x := by
    have hf1 : deformedTanField1 r ε₁ ω₁ ϑ =
        fun y ↦ (metricA1 r y + metricA1 r y * ε₁ y) • unitTan1 r y +
          (metricA1 r y * ω₁ y) • unitTan2 r y -
          (metricA1 r y * ϑ y) • ParametricSurface.unitNormal r y := by
      funext y; simp only [deformedTanField1_apply, smul_sub, smul_add, smul_smul, mul_add, mul_one]
    have d1 : DifferentiableAt ℝ (fun y ↦ (metricA1 r y + metricA1 r y * ε₁ y) • unitTan1 r y) x :=
      (hA1.fun_add hA1e1).smul he1
    have d2 : DifferentiableAt ℝ (fun y ↦ (metricA1 r y * ω₁ y) • unitTan2 r y) x := hA1w1.smul he2
    have d3 : DifferentiableAt ℝ
        (fun y ↦ (metricA1 r y * ϑ y) • ParametricSurface.unitNormal r y) x := hA1t.smul hN
    rw [hf1, paramTangent_sub (d1.fun_add d2) d3 1, paramTangent_add d1 d2 1,
      paramTangent_smul_one (hA1.fun_add hA1e1) he1, paramTangent_smul_one hA1w1 he2,
      paramTangent_smul_one hA1t hN, MinimalSurface.partialY_add hA1 hA1e1,
      hr.paramTangent_unitTan1_one hx, hr.paramTangent_unitTan2_one hx,
      hr.paramTangent_unitNormal_one hx]
    simp only [smul_sub, smul_smul, neg_smul, add_smul, sub_smul]; module
  have hd2 : ParametricSurface.paramTangent (deformedTanField2 r ε₂ ω₂ ψ) x 0 =
      (MinimalSurface.partialX (fun y ↦ metricA2 r y * ω₂ y) x +
          coeffP r x * (metricA2 r x + metricA2 r x * ε₂ x) -
          coeffH0 r x * (metricA2 r x * ψ x)) • unitTan1 r x +
        (MinimalSurface.partialX (metricA2 r) x +
          MinimalSurface.partialX (fun y ↦ metricA2 r y * ε₂ y) x -
          coeffP r x * (metricA2 r x * ω₂ x)) • unitTan2 r x +
        (-MinimalSurface.partialX (fun y ↦ metricA2 r y * ψ y) x -
          coeffH0 r x * (metricA2 r x * ω₂ x)) • ParametricSurface.unitNormal r x := by
    have hf2 : deformedTanField2 r ε₂ ω₂ ψ =
        fun y ↦ (metricA2 r y * ω₂ y) • unitTan1 r y +
          (metricA2 r y + metricA2 r y * ε₂ y) • unitTan2 r y -
          (metricA2 r y * ψ y) • ParametricSurface.unitNormal r y := by
      funext y; simp only [deformedTanField2_apply, smul_sub, smul_add, smul_smul, mul_add, mul_one]
    have d1 : DifferentiableAt ℝ (fun y ↦ (metricA2 r y * ω₂ y) • unitTan1 r y) x := hA2w2.smul he1
    have d2 : DifferentiableAt ℝ (fun y ↦ (metricA2 r y + metricA2 r y * ε₂ y) • unitTan2 r y) x :=
      (hA2.fun_add hA2e2).smul he2
    have d3 : DifferentiableAt ℝ
        (fun y ↦ (metricA2 r y * ψ y) • ParametricSurface.unitNormal r y) x := hA2p.smul hN
    rw [hf2, paramTangent_sub (d1.fun_add d2) d3 0, paramTangent_add d1 d2 0,
      paramTangent_smul_zero hA2w2 he1, paramTangent_smul_zero (hA2.fun_add hA2e2) he2,
      paramTangent_smul_zero hA2p hN, MinimalSurface.partialX_add hA2 hA2e2,
      hr.paramTangent_unitTan1_zero hx, hr.paramTangent_unitTan2_zero hx,
      hr.paramTangent_unitNormal_zero hx]
    simp only [smul_sub, smul_smul, neg_smul, add_smul, sub_smul]; module
  rw [← sub_eq_zero, hd1, hd2]
  have hsub : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ),
      (a₁ • unitTan1 r x + b₁ • unitTan2 r x + c₁ • ParametricSurface.unitNormal r x) -
        (a₂ • unitTan1 r x + b₂ • unitTan2 r x + c₂ • ParametricSurface.unitNormal r x) =
      (a₁ - a₂) • unitTan1 r x + (b₁ - b₂) • unitTan2 r x +
        (c₁ - c₂) • ParametricSurface.unitNormal r x := fun _ _ _ _ _ _ ↦ by module
  rw [hsub, frame_eq_zero_iff (hr.isRightHandedFrame3 hx)]
  have hp := hr.partialY_metricA1 hx; have hq := hr.partialX_metricA2 hx
  have hprod1 : MinimalSurface.partialX (fun y ↦ metricA2 r y * (ω₁ y + ω₂ y)) x =
      MinimalSurface.partialX (metricA2 r) x * ω₁ x + metricA2 r x * MinimalSurface.partialX ω₁ x +
        MinimalSurface.partialX (fun y ↦ metricA2 r y * ω₂ y) x := by
    rw [show (fun y ↦ metricA2 r y * (ω₁ y + ω₂ y)) =
        fun y ↦ metricA2 r y * ω₁ y + metricA2 r y * ω₂ y by funext y; ring,
      MinimalSurface.partialX_add (hA2.fun_mul hω₁) hA2w2, partialX_mul hA2 hω₁]
  have hprod2 : MinimalSurface.partialY (fun y ↦ metricA1 r y * (ω₁ y + ω₂ y)) x =
      MinimalSurface.partialY (fun y ↦ metricA1 r y * ω₁ y) x +
        MinimalSurface.partialY (metricA1 r) x * ω₂ x +
        metricA1 r x * MinimalSurface.partialY ω₂ x := by
    rw [show (fun y ↦ metricA1 r y * (ω₁ y + ω₂ y)) =
        fun y ↦ metricA1 r y * ω₁ y + metricA1 r y * ω₂ y by funext y; ring,
      MinimalSurface.partialY_add hA1w1 (hA1.fun_mul hω₂), partialY_mul hA1 hω₂]; ring
  have hR1 := hr.coeffH0_eq_div_curvRadius1 hx
  have hR2 := hr.coeffK0_eq_div_curvRadius2 hx
  rw [hprod1, hprod2, hp, hq, hR1, hR2]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination -h2, by linear_combination -h3⟩

/-- **Lemma 4.1 (`\eqref{eq:compati_R12}`)**: Given scalar fields satisfying the third (normal)
component of compatibility (Remark 4.2, eq. (16)), $(\mathbf{R}_\alpha)_\beta =
(\mathbf{R}_\beta)_\alpha$ holds if and only if the two tangential compatibility equations
`\eqref{eq:compati_R12}` are satisfied. -/
theorem lemma_4_1_compat_iff {r : ℝ² → ℝ³} {U : Set ℝ²}
    {ε₁ ε₂ ω₁ ω₂ ϑ ψ : ℝ² → ℝ} (hr : IsCurvatureLineOn r U) {x : ℝ²} (hx : x ∈ U)
    (hε₁ : DifferentiableAt ℝ ε₁ x) (hε₂ : DifferentiableAt ℝ ε₂ x)
    (hω₁ : DifferentiableAt ℝ ω₁ x) (hω₂ : DifferentiableAt ℝ ω₂ x)
    (hϑ : DifferentiableAt ℝ ϑ x) (hψ : DifferentiableAt ℝ ψ x)
    (h3 : MinimalSurface.partialY (fun y ↦ metricA1 r y * ϑ y) x -
        MinimalSurface.partialX (fun y ↦ metricA2 r y * ψ y) x +
        (ω₁ x / curvRadius2 r x - ω₂ x / curvRadius1 r x) *
          metricA1 r x * metricA2 r x = 0) :
    ParametricSurface.paramTangent (deformedTanField1 r ε₁ ω₁ ϑ) x 1 =
        ParametricSurface.paramTangent (deformedTanField2 r ε₂ ω₂ ψ) x 0 ↔
      (MinimalSurface.partialY (fun y ↦ metricA1 r y * ε₁ y) x -
          MinimalSurface.partialX (fun y ↦ metricA2 r y * (ω₁ y + ω₂ y)) x -
          ε₂ x * MinimalSurface.partialY (metricA1 r) x =
        -(MinimalSurface.partialX ω₁ x + coeffH0 r x * ψ x) * metricA2 r x) ∧
      (MinimalSurface.partialX (fun y ↦ metricA2 r y * ε₂ y) x -
          MinimalSurface.partialY (fun y ↦ metricA1 r y * (ω₁ y + ω₂ y)) x -
          ε₁ x * MinimalSurface.partialX (metricA2 r) x =
        -(MinimalSurface.partialY ω₂ x + coeffK0 r x * ϑ x) * metricA1 r x) := by
  rw [deformedTanField_compat_iff hr hx hε₁ hε₂ hω₁ hω₂ hϑ hψ]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- For $C^2$ displacement fields $u, v, w$ on `U`, $(\mathbf{R}_\alpha)_\beta =
(\mathbf{R}_\beta)_\alpha$ holds by Schwarz symmetry, so all three compatibility equations hold
identically at every $x \in U$. -/
theorem deformedSurface_compat_eqs {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    {x : ℝ²} (hx : x ∈ U) :
    (MinimalSurface.partialY (fun y ↦ metricA1 r y * eps1 r u v w y) x -
        MinimalSurface.partialX (fun y ↦ metricA2 r y * shearOmega r u v y) x -
        eps2 r u v w x * MinimalSurface.partialY (metricA1 r) x =
      -(MinimalSurface.partialX (omega1 r u v) x + coeffH0 r x * psiDefl r v w x) *
        metricA2 r x) ∧
    (MinimalSurface.partialX (fun y ↦ metricA2 r y * eps2 r u v w y) x -
        MinimalSurface.partialY (fun y ↦ metricA1 r y * shearOmega r u v y) x -
        eps1 r u v w x * MinimalSurface.partialX (metricA2 r) x =
      -(MinimalSurface.partialY (omega2 r u v) x + coeffK0 r x * thetaDefl r u w x) *
        metricA1 r x) ∧
    (MinimalSurface.partialY (fun y ↦ metricA1 r y * thetaDefl r u w y) x -
        MinimalSurface.partialX (fun y ↦ metricA2 r y * psiDefl r v w y) x +
        (omega1 r u v x / curvRadius2 r x - omega2 r u v x / curvRadius1 r x) *
          metricA1 r x * metricA2 r x = 0) := by
  have hcomm := ParametricSurface.paramSecondDeriv_comm
    ((contDiffOn_deformedSurface hr hu hv hw).contDiffAt (hr.1.mem_nhds hx)) 1 0
  have hev0 : (fun y ↦ ParametricSurface.paramTangent (deformedSurface r u v w) y 0) =ᶠ[𝓝 x]
      deformedTanField1 r (eps1 r u v w) (omega1 r u v) (thetaDefl r u w) :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ paramTangent_deformedSurface_zero hr hy
      ((hu.contDiffAt (hr.1.mem_nhds hy)).differentiableAt (by norm_num))
      ((hv.contDiffAt (hr.1.mem_nhds hy)).differentiableAt (by norm_num))
      ((hw.contDiffAt (hr.1.mem_nhds hy)).differentiableAt (by norm_num))
  have hev1 : (fun y ↦ ParametricSurface.paramTangent (deformedSurface r u v w) y 1) =ᶠ[𝓝 x]
      deformedTanField2 r (eps2 r u v w) (omega2 r u v) (psiDefl r v w) :=
    Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦ paramTangent_deformedSurface_one hr hy
      ((hu.contDiffAt (hr.1.mem_nhds hy)).differentiableAt (by norm_num))
      ((hv.contDiffAt (hr.1.mem_nhds hy)).differentiableAt (by norm_num))
      ((hw.contDiffAt (hr.1.mem_nhds hy)).differentiableAt (by norm_num))
  have htan_eq :
      ParametricSurface.paramTangent
          (deformedTanField1 r (eps1 r u v w) (omega1 r u v) (thetaDefl r u w)) x 1 =
        ParametricSurface.paramTangent
          (deformedTanField2 r (eps2 r u v w) (omega2 r u v) (psiDefl r v w)) x 0 := by
    rw [← paramTangent_congr_nhds hev0 1, ← paramTangent_congr_nhds hev1 0]
    simpa only [ParametricSurface.paramSecondDeriv_def, ParametricSurface.paramTangent_def]
      using hcomm
  have d1 : ∀ {f : ℝ² → ℝ}, ContDiffOn ℝ 1 f U → DifferentiableAt ℝ f x :=
    fun hf ↦ (hf.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero
  simpa only [shearOmega_apply] using
    (deformedTanField_compat_iff hr hx (d1 (contDiffOn_eps1 hr hu hv hw))
      (d1 (contDiffOn_eps2 hr hu hv hw)) (d1 (contDiffOn_omega1 hr hu hv))
      (d1 (contDiffOn_omega2 hr hu hv)) (d1 (contDiffOn_thetaDefl hr hu hw))
      (d1 (contDiffOn_psiDefl hr hv hw))).mp htan_eq

/-- **Remark 4.2 (eq. (16))**: The third (normal) component of
$(\mathbf{R}_\alpha)_\beta = (\mathbf{R}_\beta)_\alpha$ holds identically for all $C^2$
displacement fields $u, v, w$ on `U`. -/
theorem remark_4_2_third_component {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    {x : ℝ²} (hx : x ∈ U) :
    MinimalSurface.partialY (fun y ↦ metricA1 r y * thetaDefl r u w y) x -
      MinimalSurface.partialX (fun y ↦ metricA2 r y * psiDefl r v w y) x +
      (omega1 r u v x / curvRadius2 r x - omega2 r u v x / curvRadius1 r x) *
        metricA1 r x * metricA2 r x = 0 :=
  (deformedSurface_compat_eqs hr hu hv hw hx).2.2

/-- **Remark 4.2 (repaired `\eqref{eq:compati_R3}`)**: Dividing eq. (16) by $A_1 A_2$ yields
$(\psi_\alpha - p \vartheta) / A_1 + \omega_2 / R_1 =
(\vartheta_\beta - q \psi) / A_2 + \omega_1 / R_2$. -/
theorem remark_4_2_twist_identity {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    {x : ℝ²} (hx : x ∈ U) :
    (MinimalSurface.partialX (psiDefl r v w) x - coeffP r x * thetaDefl r u w x) /
        metricA1 r x + omega2 r u v x / curvRadius1 r x =
      (MinimalSurface.partialY (thetaDefl r u w) x - coeffQ r x * psiDefl r v w x) /
        metricA2 r x + omega1 r u v x / curvRadius2 r x := by
  have h3 := remark_4_2_third_component hr hu hv hw hx
  have hϑ := ((contDiffOn_thetaDefl hr hu hw).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hψ := ((contDiffOn_psiDefl hr hv hw).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  rw [partialY_mul (diffAt_metricA1 hr hx) hϑ, partialX_mul (diffAt_metricA2 hr hx) hψ,
    hr.partialY_metricA1 hx, hr.partialX_metricA2 hx] at h3
  have hA1 : metricA1 r x ≠ 0 := (hr.metricA1_pos hx).ne'
  have hA2 : metricA2 r x ≠ 0 := (hr.metricA2_pos hx).ne'
  field_simp [hA1, hA2]
  linear_combination -h3

/-- Intrinsic strain-based quantity $P$ (`\eqref{eq:deformed_PQ}`):
$P = A_2^{-1}((A_1 \varepsilon_1)_\beta - (A_2 \omega)_\alpha - \varepsilon_2 (A_1)_\beta)$. -/
def strainP (A₁ A₂ ε₁ ε₂ ω : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 / A₂ x) *
    (MinimalSurface.partialY (fun y ↦ A₁ y * ε₁ y) x -
      MinimalSurface.partialX (fun y ↦ A₂ y * ω y) x - ε₂ x * MinimalSurface.partialY A₁ x)

/-- Intrinsic strain-based quantity $Q$ (`\eqref{eq:deformed_PQ}`):
$Q = A_1^{-1}((A_2 \varepsilon_2)_\alpha - (A_1 \omega)_\beta - \varepsilon_1 (A_2)_\alpha)$. -/
def strainQ (A₁ A₂ ε₁ ε₂ ω : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 / A₁ x) *
    (MinimalSurface.partialX (fun y ↦ A₂ y * ε₂ y) x -
      MinimalSurface.partialY (fun y ↦ A₁ y * ω y) x - ε₁ x * MinimalSurface.partialX A₂ x)

theorem strainP_def (A₁ A₂ ε₁ ε₂ ω : ℝ² → ℝ) :
    strainP A₁ A₂ ε₁ ε₂ ω = fun x ↦ (1 / A₂ x) *
      (MinimalSurface.partialY (fun y ↦ A₁ y * ε₁ y) x -
        MinimalSurface.partialX (fun y ↦ A₂ y * ω y) x -
        ε₂ x * MinimalSurface.partialY A₁ x) := by rfl
@[simp, grind =] theorem strainP_apply (A₁ A₂ ε₁ ε₂ ω : ℝ² → ℝ) (x : ℝ²) :
    strainP A₁ A₂ ε₁ ε₂ ω x = (1 / A₂ x) *
      (MinimalSurface.partialY (fun y ↦ A₁ y * ε₁ y) x -
        MinimalSurface.partialX (fun y ↦ A₂ y * ω y) x -
        ε₂ x * MinimalSurface.partialY A₁ x) := by rfl
theorem strainQ_def (A₁ A₂ ε₁ ε₂ ω : ℝ² → ℝ) :
    strainQ A₁ A₂ ε₁ ε₂ ω = fun x ↦ (1 / A₁ x) *
      (MinimalSurface.partialX (fun y ↦ A₂ y * ε₂ y) x -
        MinimalSurface.partialY (fun y ↦ A₁ y * ω y) x -
        ε₁ x * MinimalSurface.partialX A₂ x) := by rfl
@[simp, grind =] theorem strainQ_apply (A₁ A₂ ε₁ ε₂ ω : ℝ² → ℝ) (x : ℝ²) :
    strainQ A₁ A₂ ε₁ ε₂ ω x = (1 / A₁ x) *
      (MinimalSurface.partialX (fun y ↦ A₂ y * ε₂ y) x -
        MinimalSurface.partialY (fun y ↦ A₁ y * ω y) x -
        ε₁ x * MinimalSurface.partialX A₂ x) := by rfl

/-- First identity of `\eqref{eq:deformed_PQ}`: for $C^2$ displacements on `U`,
$P = -((\omega_1)_\alpha + H_\circ \psi)$. -/
theorem strainP_eq_neg_partialX_omega1_add {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    {x : ℝ²} (hx : x ∈ U) :
    strainP (metricA1 r) (metricA2 r) (eps1 r u v w) (eps2 r u v w) (shearOmega r u v) x =
      -(MinimalSurface.partialX (omega1 r u v) x + coeffH0 r x * psiDefl r v w x) := by
  rw [strainP_apply, (deformedSurface_compat_eqs hr hu hv hw hx).1]
  have hA2 : metricA2 r x ≠ 0 := (hr.metricA2_pos hx).ne'
  field_simp [hA2]

/-- Second identity of `\eqref{eq:deformed_PQ}`: for $C^2$ displacements on `U`,
$Q = -((\omega_2)_\beta + K_\circ \vartheta)$. -/
theorem strainQ_eq_neg_partialY_omega2_add {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    {x : ℝ²} (hx : x ∈ U) :
    strainQ (metricA1 r) (metricA2 r) (eps1 r u v w) (eps2 r u v w) (shearOmega r u v) x =
      -(MinimalSurface.partialY (omega2 r u v) x + coeffK0 r x * thetaDefl r u w x) := by
  rw [strainQ_apply, (deformedSurface_compat_eqs hr hu hv hw hx).2.1]
  have hA1 : metricA1 r x ≠ 0 := (hr.metricA1_pos hx).ne'
  field_simp [hA1]

end CompatibilityPQ

/-! ### 3. Section 5: Linear theory of thin shells and Kirchhoff–Love hypothesis -/

section LinearShellTheory

/-- First linearized metric coefficient $A_1' = A_1 (1 + \varepsilon_1)$ (eq. (19)). -/
def deformedA1 (A₁ ε₁ : ℝ² → ℝ) (x : ℝ²) : ℝ := A₁ x * (1 + ε₁ x)

/-- Second linearized metric coefficient $A_2' = A_2 (1 + \varepsilon_2)$ (eq. (19)). -/
def deformedA2 (A₂ ε₂ : ℝ² → ℝ) (x : ℝ²) : ℝ := A₂ x * (1 + ε₂ x)

theorem deformedA1_def (A₁ ε₁ : ℝ² → ℝ) :
    deformedA1 A₁ ε₁ = fun x ↦ A₁ x * (1 + ε₁ x) := by rfl
@[simp, grind =] theorem deformedA1_apply (A₁ ε₁ : ℝ² → ℝ) (x : ℝ²) :
    deformedA1 A₁ ε₁ x = A₁ x * (1 + ε₁ x) := by rfl
theorem deformedA2_def (A₂ ε₂ : ℝ² → ℝ) :
    deformedA2 A₂ ε₂ = fun x ↦ A₂ x * (1 + ε₂ x) := by rfl
@[simp, grind =] theorem deformedA2_apply (A₂ ε₂ : ℝ² → ℝ) (x : ℝ²) :
    deformedA2 A₂ ε₂ x = A₂ x * (1 + ε₂ x) := by rfl

/-- Frame perturbation matrix
$\Omega(\omega_1, \omega_2, \vartheta, \psi) =
\begin{pmatrix} 0 & \omega_2 & \vartheta \\ \omega_1 & 0 & \psi \\ -\vartheta & -\psi & 0
\end{pmatrix}$ (eq. (21)). -/
def omegaMat (ω₁ ω₂ ϑ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, ω₂, ϑ], ![ω₁, 0, ψ], ![-ϑ, -ψ, 0]]

/-- Linearized deformed frame matrix $\Phi' = \Phi (E + \Omega)$ (eq. (21)). -/
def deformedFramePhi (Φ Ω : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Φ * (1 + Ω)

theorem omegaMat_def (ω₁ ω₂ ϑ ψ : ℝ) :
    omegaMat ω₁ ω₂ ϑ ψ = Matrix.of ![![0, ω₂, ϑ], ![ω₁, 0, ψ], ![-ϑ, -ψ, 0]] := by rfl
theorem deformedFramePhi_def (Φ Ω : Matrix (Fin 3) (Fin 3) ℝ) :
    deformedFramePhi Φ Ω = Φ * (1 + Ω) := by rfl
@[simp, grind =] theorem deformedFramePhi_apply (Φ Ω : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    deformedFramePhi Φ Ω i j = (Φ * (1 + Ω)) i j := by rfl

@[simp, grind =] theorem omegaMat_zero_zero (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 0 0 = 0 := by rfl
@[simp, grind =] theorem omegaMat_zero_one (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 0 1 = ω₂ := by rfl
@[simp, grind =] theorem omegaMat_zero_two (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 0 2 = ϑ := by rfl
@[simp, grind =] theorem omegaMat_one_zero (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 1 0 = ω₁ := by rfl
@[simp, grind =] theorem omegaMat_one_one (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 1 1 = 0 := by rfl
@[simp, grind =] theorem omegaMat_one_two (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 1 2 = ψ := by rfl
@[simp, grind =] theorem omegaMat_two_zero (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 2 0 = -ϑ := by rfl
@[simp, grind =] theorem omegaMat_two_one (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 2 1 = -ψ := by rfl
@[simp, grind =] theorem omegaMat_two_two (ω₁ ω₂ ϑ ψ : ℝ) : omegaMat ω₁ ω₂ ϑ ψ 2 2 = 0 := by rfl

/-- Skew-symmetry criterion for $\Omega$: $\Omega^\top = -\Omega$ if and only if
$\omega = \omega_1 + \omega_2 = 0$ (Section 5, eq. (21)). -/
theorem omegaMat_transpose_eq_neg_iff (ω₁ ω₂ ϑ ψ : ℝ) :
    (omegaMat ω₁ ω₂ ϑ ψ)ᵀ = -omegaMat ω₁ ω₂ ϑ ψ ↔ ω₁ + ω₂ = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply, omegaMat_one_zero,
      omegaMat_zero_one] at h01
    linarith
  · intro h; ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

private lemma hasDerivAt_sqrt_quad (a b c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ √((1 + t * a) ^ 2 + (t * b) ^ 2 + (t * c) ^ 2)) a 0 := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t * a) ^ 2) (2 * a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).fun_pow 2
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t * b) ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).fun_pow 2
  have hd3 : HasDerivAt (fun t : ℝ ↦ (t * c) ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).fun_pow 2
  have hsum : HasDerivAt (fun t : ℝ ↦ (1 + t * a) ^ 2 + (t * b) ^ 2 + (t * c) ^ 2) (2 * a) 0 := by
    simpa using (hd1.fun_add hd2).fun_add hd3
  have hval : (1 + (0 : ℝ) * a) ^ 2 + (0 * b) ^ 2 + (0 * c) ^ 2 = 1 := by norm_num
  refine (hsum.sqrt (by rw [hval]; norm_num)).congr_deriv ?_
  rw [hval, Real.sqrt_one]; ring

private lemma norm_frame_combo {e₁ e₂ N : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 e₁ e₂ N) (a b c : ℝ) :
    ‖a • e₁ + b • e₂ - c • N‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; congr 1
  simp only [sub_eq_add_neg, ← neg_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_t_b,
    hf.inner_n_t, hf.inner_n_n, hf.inner_n_b, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
  ring

/-- First-order justification of $A_1' = A_1 (1 + \varepsilon_1)$ (eq. (19)): scaling the
displacement by $t \in \mathbb{R}$, the exact deformed tangent length has derivative
$A_1 \varepsilon_1$ at $t = 0$. -/
theorem hasDerivAt_norm_scaledDeformedTan1 {e₁ e₂ N : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 e₁ e₂ N) (A₁ ε₁ ω₁ ϑ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ A₁ * ‖(1 + t * ε₁) • e₁ + (t * ω₁) • e₂ - (t * ϑ) • N‖)
      (A₁ * ε₁) 0 := by
  have hfun : (fun t : ℝ ↦ A₁ * ‖(1 + t * ε₁) • e₁ + (t * ω₁) • e₂ - (t * ϑ) • N‖) =
      fun t ↦ A₁ * √((1 + t * ε₁) ^ 2 + (t * ω₁) ^ 2 + (t * ϑ) ^ 2) := by
    funext t; rw [norm_frame_combo hf]
  rw [hfun]; exact (hasDerivAt_sqrt_quad ε₁ ω₁ ϑ).const_mul A₁

/-- First-order justification of $A_2' = A_2 (1 + \varepsilon_2)$ (eq. (19)): scaling the
displacement by $t \in \mathbb{R}$, the exact deformed tangent length has derivative
$A_2 \varepsilon_2$ at $t = 0$. -/
theorem hasDerivAt_norm_scaledDeformedTan2 {e₁ e₂ N : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 e₁ e₂ N) (A₂ ε₂ ω₂ ψ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ A₂ * ‖(t * ω₂) • e₁ + (1 + t * ε₂) • e₂ - (t * ψ) • N‖)
      (A₂ * ε₂) 0 := by
  have hfun : (fun t : ℝ ↦ A₂ * ‖(t * ω₂) • e₁ + (1 + t * ε₂) • e₂ - (t * ψ) • N‖) =
      fun t ↦ A₂ * √((1 + t * ε₂) ^ 2 + (t * ω₂) ^ 2 + (t * ψ) ^ 2) := by
    funext t; rw [norm_frame_combo hf]; congr 2; ring
  rw [hfun]; exact (hasDerivAt_sqrt_quad ε₂ ω₂ ψ).const_mul A₂

/-- Nonlinear scaled first deformed unit tangent $\mathbf{e}_1'(t)$ (eq. (20)). -/
def scaledDeformedTan1 (e₁ e₂ N : ℝ³) (ε₁ ω₁ ϑ t : ℝ) : ℝ³ :=
  (1 + t * ε₁)⁻¹ • ((1 + t * ε₁) • e₁ + (t * ω₁) • e₂ - (t * ϑ) • N)

/-- Nonlinear scaled second deformed unit tangent $\mathbf{e}_2'(t)$ (eq. (20)). -/
def scaledDeformedTan2 (e₁ e₂ N : ℝ³) (ε₂ ω₂ ψ t : ℝ) : ℝ³ :=
  (1 + t * ε₂)⁻¹ • ((t * ω₂) • e₁ + (1 + t * ε₂) • e₂ - (t * ψ) • N)

/-- Nonlinear scaled deformed frame matrix
$\Phi_{\mathrm{nl}}(t) = (\mathbf{e}_1'(t), \mathbf{e}_2'(t), \mathbf{e}_1'(t) \times
\mathbf{e}_2'(t))$ (eq. (20)). -/
def scaledDeformedFrame (r : ℝ² → ℝ³) (ε₁ ε₂ ω₁ ω₂ ϑ ψ : ℝ² → ℝ) (x : ℝ²) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let e₁' := scaledDeformedTan1 (unitTan1 r x) (unitTan2 r x) (ParametricSurface.unitNormal r x)
    (ε₁ x) (ω₁ x) (ϑ x) t
  let e₂' := scaledDeformedTan2 (unitTan1 r x) (unitTan2 r x) (ParametricSurface.unitNormal r x)
    (ε₂ x) (ω₂ x) (ψ x) t
  Matrix.of fun i j ↦ match j with
    | 0 => e₁'.ofLp i
    | 1 => e₂'.ofLp i
    | 2 => (InnerProductGeometry.cross3 e₁' e₂').ofLp i

theorem scaledDeformedTan1_def (e₁ e₂ N : ℝ³) (ε₁ ω₁ ϑ : ℝ) :
    scaledDeformedTan1 e₁ e₂ N ε₁ ω₁ ϑ =
      fun t ↦ (1 + t * ε₁)⁻¹ • ((1 + t * ε₁) • e₁ + (t * ω₁) • e₂ - (t * ϑ) • N) := by rfl
@[simp, grind =] theorem scaledDeformedTan1_apply (e₁ e₂ N : ℝ³) (ε₁ ω₁ ϑ t : ℝ) :
    scaledDeformedTan1 e₁ e₂ N ε₁ ω₁ ϑ t =
      (1 + t * ε₁)⁻¹ • ((1 + t * ε₁) • e₁ + (t * ω₁) • e₂ - (t * ϑ) • N) := by rfl
theorem scaledDeformedTan2_def (e₁ e₂ N : ℝ³) (ε₂ ω₂ ψ : ℝ) :
    scaledDeformedTan2 e₁ e₂ N ε₂ ω₂ ψ =
      fun t ↦ (1 + t * ε₂)⁻¹ • ((t * ω₂) • e₁ + (1 + t * ε₂) • e₂ - (t * ψ) • N) := by rfl
@[simp, grind =] theorem scaledDeformedTan2_apply (e₁ e₂ N : ℝ³) (ε₂ ω₂ ψ t : ℝ) :
    scaledDeformedTan2 e₁ e₂ N ε₂ ω₂ ψ t =
      (1 + t * ε₂)⁻¹ • ((t * ω₂) • e₁ + (1 + t * ε₂) • e₂ - (t * ψ) • N) := by rfl
theorem scaledDeformedFrame_def (r : ℝ² → ℝ³) (ε₁ ε₂ ω₁ ω₂ ϑ ψ : ℝ² → ℝ) (x : ℝ²) (t : ℝ) :
    scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t =
      Matrix.of fun i j ↦ match j with
        | 0 => (scaledDeformedTan1 (unitTan1 r x) (unitTan2 r x)
            (ParametricSurface.unitNormal r x) (ε₁ x) (ω₁ x) (ϑ x) t).ofLp i
        | 1 => (scaledDeformedTan2 (unitTan1 r x) (unitTan2 r x)
            (ParametricSurface.unitNormal r x) (ε₂ x) (ω₂ x) (ψ x) t).ofLp i
        | 2 => (InnerProductGeometry.cross3
            (scaledDeformedTan1 (unitTan1 r x) (unitTan2 r x)
              (ParametricSurface.unitNormal r x) (ε₁ x) (ω₁ x) (ϑ x) t)
            (scaledDeformedTan2 (unitTan1 r x) (unitTan2 r x)
              (ParametricSurface.unitNormal r x) (ε₂ x) (ω₂ x) (ψ x) t)).ofLp i := by rfl

/-- At $t = 0$, `scaledDeformedFrame` reduces to the undeformed Darboux frame `framePhi r x`. -/
theorem scaledDeformedFrame_zero {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    (ε₁ ε₂ ω₁ ω₂ ϑ ψ : ℝ² → ℝ) {x : ℝ²} (hx : x ∈ U) :
    scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x 0 = framePhi r x := by
  ext i j; rw [scaledDeformedFrame_def]; fin_cases j <;> simp [hr.unitNormal_eq_cross3 hx]

private lemma hasDerivAt_inv_lin (a b c d e f : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t * a)⁻¹ * ((1 + t * a) * b + (t * c) * d - (t * e) * f))
      (c * d - e * f) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + t * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1
  have hinv : HasDerivAt (fun t : ℝ ↦ (1 + t * a)⁻¹) (-a) 0 := by
    simpa using hd.fun_inv (by norm_num : (1 + (0 : ℝ) * a) ≠ 0)
  have hnum : HasDerivAt (fun t : ℝ ↦ (1 + t * a) * b + (t * c) * d - (t * e) * f)
      (a * b + c * d - e * f) 0 := by
    have h1 := hd.mul_const b
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const c).mul_const d
    have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const e).mul_const f
    simpa using (h1.fun_add h2).fun_sub h3
  exact (hinv.fun_mul hnum).congr_deriv (by ring)

private lemma hasDerivAt_cross3_coord {u v : ℝ → ℝ³} {u' v' : ℝ³}
    (hu : ∀ k : Fin 3, HasDerivAt (fun t ↦ (u t).ofLp k) (u'.ofLp k) 0)
    (hv : ∀ k : Fin 3, HasDerivAt (fun t ↦ (v t).ofLp k) (v'.ofLp k) 0) (i : Fin 3) :
    HasDerivAt (fun t ↦ (InnerProductGeometry.cross3 (u t) (v t)).ofLp i)
      ((InnerProductGeometry.cross3 u' (v 0) + InnerProductGeometry.cross3 (u 0) v').ofLp i) 0 := by
  fin_cases i
  · change HasDerivAt (fun t ↦ (InnerProductGeometry.cross3 (u t) (v t)).ofLp 0) _ 0
    rw [show (fun t ↦ (InnerProductGeometry.cross3 (u t) (v t)).ofLp 0) =
        fun t ↦ (u t).ofLp 1 * (v t).ofLp 2 - (u t).ofLp 2 * (v t).ofLp 1 from
        funext fun t ↦ InnerProductGeometry.cross3_apply_zero _ _]
    exact (((hu 1).fun_mul (hv 2)).fun_sub ((hu 2).fun_mul (hv 1))).congr_deriv
      (by simp [InnerProductGeometry.cross3_apply_zero]; ring)
  · change HasDerivAt (fun t ↦ (InnerProductGeometry.cross3 (u t) (v t)).ofLp 1) _ 0
    rw [show (fun t ↦ (InnerProductGeometry.cross3 (u t) (v t)).ofLp 1) =
        fun t ↦ (u t).ofLp 2 * (v t).ofLp 0 - (u t).ofLp 0 * (v t).ofLp 2 from
        funext fun t ↦ InnerProductGeometry.cross3_apply_one _ _]
    exact (((hu 2).fun_mul (hv 0)).fun_sub ((hu 0).fun_mul (hv 2))).congr_deriv
      (by simp [InnerProductGeometry.cross3_apply_one]; ring)
  · change HasDerivAt (fun t ↦ (InnerProductGeometry.cross3 (u t) (v t)).ofLp 2) _ 0
    rw [show (fun t ↦ (InnerProductGeometry.cross3 (u t) (v t)).ofLp 2) =
        fun t ↦ (u t).ofLp 0 * (v t).ofLp 1 - (u t).ofLp 1 * (v t).ofLp 0 from
        funext fun t ↦ InnerProductGeometry.cross3_apply_two _ _]
    exact (((hu 0).fun_mul (hv 1)).fun_sub ((hu 1).fun_mul (hv 0))).congr_deriv
      (by simp [InnerProductGeometry.cross3_apply_two]; ring)

/-- Entrywise first-order justification of $\Phi' = \Phi (E + \Omega)$ (eqs. (20)–(21)):
differentiating `scaledDeformedFrame` at $t = 0$ yields $\Phi \Omega$. -/
theorem hasDerivAt_scaledDeformedFrame_entry {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (ε₁ ε₂ ω₁ ω₂ ϑ ψ : ℝ² → ℝ)
    {x : ℝ²} (hx : x ∈ U) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t i j)
      ((framePhi r x * omegaMat (ω₁ x) (ω₂ x) (ϑ x) (ψ x)) i j) 0 := by
  set e₁ := unitTan1 r x; set e₂ := unitTan2 r x; set N := ParametricSurface.unitNormal r x
  have hf := hr.isRightHandedFrame3 hx
  have h1 : ∀ k, HasDerivAt
      (fun t : ℝ ↦ (scaledDeformedTan1 e₁ e₂ N (ε₁ x) (ω₁ x) (ϑ x) t).ofLp k)
      ((ω₁ x • e₂ - ϑ x • N).ofLp k) 0 := fun k ↦ by
    have hfun : (fun t : ℝ ↦ (scaledDeformedTan1 e₁ e₂ N (ε₁ x) (ω₁ x) (ϑ x) t).ofLp k) =
        fun t ↦ (1 + t * ε₁ x)⁻¹ *
          ((1 + t * ε₁ x) * e₁.ofLp k + (t * ω₁ x) * e₂.ofLp k - (t * ϑ x) * N.ofLp k) := by
      funext t; simp [scaledDeformedTan1_apply]
    rw [hfun]; simpa using hasDerivAt_inv_lin (ε₁ x) (e₁.ofLp k) (ω₁ x) (e₂.ofLp k) (ϑ x) (N.ofLp k)
  have h2 : ∀ k, HasDerivAt
      (fun t : ℝ ↦ (scaledDeformedTan2 e₁ e₂ N (ε₂ x) (ω₂ x) (ψ x) t).ofLp k)
      ((ω₂ x • e₁ - ψ x • N).ofLp k) 0 := fun k ↦ by
    have hfun : (fun t : ℝ ↦ (scaledDeformedTan2 e₁ e₂ N (ε₂ x) (ω₂ x) (ψ x) t).ofLp k) =
        fun t ↦ (1 + t * ε₂ x)⁻¹ *
          ((1 + t * ε₂ x) * e₂.ofLp k + (t * ω₂ x) * e₁.ofLp k - (t * ψ x) * N.ofLp k) := by
      funext t; rw [scaledDeformedTan2_apply]
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
    rw [hfun]; simpa using hasDerivAt_inv_lin (ε₂ x) (e₂.ofLp k) (ω₂ x) (e₁.ofLp k) (ψ x) (N.ofLp k)
  fin_cases j
  · change HasDerivAt (fun t : ℝ ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t i 0)
      ((framePhi r x * omegaMat (ω₁ x) (ω₂ x) (ϑ x) (ψ x)) i 0) 0
    rw [show (fun t : ℝ ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t i 0) =
        fun t ↦ (scaledDeformedTan1 e₁ e₂ N (ε₁ x) (ω₁ x) (ϑ x) t).ofLp i from
        funext fun t ↦ by rw [scaledDeformedFrame_def]; rfl]
    refine (h1 i).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, framePhi_col0, framePhi_col1, framePhi_col2,
      omegaMat_zero_zero, omegaMat_one_zero, omegaMat_two_zero, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, e₂, N]; ring
  · change HasDerivAt (fun t : ℝ ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t i 1)
      ((framePhi r x * omegaMat (ω₁ x) (ω₂ x) (ϑ x) (ψ x)) i 1) 0
    rw [show (fun t : ℝ ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t i 1) =
        fun t ↦ (scaledDeformedTan2 e₁ e₂ N (ε₂ x) (ω₂ x) (ψ x) t).ofLp i from
        funext fun t ↦ by rw [scaledDeformedFrame_def]; rfl]
    refine (h2 i).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, framePhi_col0, framePhi_col1, framePhi_col2,
      omegaMat_zero_one, omegaMat_one_one, omegaMat_two_one, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, e₁, N]; ring
  · change HasDerivAt (fun t : ℝ ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t i 2)
      ((framePhi r x * omegaMat (ω₁ x) (ω₂ x) (ϑ x) (ψ x)) i 2) 0
    rw [show (fun t : ℝ ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t i 2) =
        fun t ↦ (InnerProductGeometry.cross3
          (scaledDeformedTan1 e₁ e₂ N (ε₁ x) (ω₁ x) (ϑ x) t)
          (scaledDeformedTan2 e₁ e₂ N (ε₂ x) (ω₂ x) (ψ x) t)).ofLp i from
        funext fun t ↦ by rw [scaledDeformedFrame_def]; rfl]
    have hvec : InnerProductGeometry.cross3 (ω₁ x • e₂ - ϑ x • N) e₂ +
        InnerProductGeometry.cross3 e₁ (ω₂ x • e₁ - ψ x • N) = ϑ x • e₁ + ψ x • e₂ := by
      have hN_e2 : InnerProductGeometry.cross3 N e₂ = -e₁ := by
        rw [InnerProductGeometry.cross3_anticomm, hf.cross3_n_b]
      have he1_N : InnerProductGeometry.cross3 e₁ N = -e₂ := by
        rw [InnerProductGeometry.cross3_anticomm, hf.cross3_b_t]
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul,
        InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_right,
        InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_left,
        InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_right,
        InnerProductGeometry.cross3_self, InnerProductGeometry.cross3_self, hN_e2, he1_N]
      simp only [smul_zero, zero_add, smul_neg, neg_smul, neg_neg]
    refine (hasDerivAt_cross3_coord h1 h2 i).congr_deriv ?_
    rw [show scaledDeformedTan1 e₁ e₂ N (ε₁ x) (ω₁ x) (ϑ x) 0 = e₁ by simp,
      show scaledDeformedTan2 e₁ e₂ N (ε₂ x) (ω₂ x) (ψ x) 0 = e₂ by simp, hvec]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, framePhi_col0, framePhi_col1, framePhi_col2,
      omegaMat_zero_two, omegaMat_one_two, omegaMat_two_two, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e₁, e₂]; ring

private def matOfCLM' : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 3 fun f ↦ by
      have hsup : ((Finset.univ : Finset (Fin 3)).sup fun i ↦ ∑ j : Fin 3, ‖f i j‖₊) ≤
          (3 : NNReal) * ‖f‖₊ := Finset.sup_le fun i _ ↦ by
        calc ∑ j : Fin 3, ‖f i j‖₊ ≤ ∑ _j : Fin 3, ‖f‖₊ :=
              Finset.sum_le_sum fun j _ ↦
                (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)
          _ = (3 : NNReal) * ‖f‖₊ := by simp
      change ‖Matrix.of f‖ ≤ (3 : ℝ) * ‖f‖; rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup

private lemma matOfCLM'_apply (f : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    matOfCLM' f i j = f i j := rfl

/-- Matrix-valued first-order justification of $\Phi' = \Phi (E + \Omega)$ (eqs. (20)–(21)):
$\left.\frac{d}{dt}\right|_{t=0} \Phi_{\mathrm{nl}}(t) = \Phi \Omega$. -/
theorem hasDerivAt_scaledDeformedFrame {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (ε₁ ε₂ ω₁ ω₂ ϑ ψ : ℝ² → ℝ)
    {x : ℝ²} (hx : x ∈ U) :
    HasDerivAt (fun t : ℝ ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t)
      (framePhi r x * omegaMat (ω₁ x) (ω₂ x) (ϑ x) (ψ x)) 0 := by
  have hpi : HasFDerivAt (fun t : ℝ ↦ fun i j ↦ scaledDeformedFrame r ε₁ ε₂ ω₁ ω₂ ϑ ψ x t i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        (1 : ℝ →L[ℝ] ℝ).smulRight
          ((framePhi r x * omegaMat (ω₁ x) (ω₂ x) (ϑ x) (ψ x)) i j)) 0 :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
      (hasDerivAt_scaledDeformedFrame_entry hr ε₁ ε₂ ω₁ ω₂ ϑ ψ hx i j).hasFDerivAt
  refine (matOfCLM'.hasFDerivAt.comp 0 hpi).hasDerivAt.congr_deriv ?_
  ext i j; simp [matOfCLM'_apply]

/-! #### Curvature changes and twist `k₁, k₂, τ` (eq. (24)) -/

/-- Intrinsic first curvature change $k_1 = -(\vartheta_\alpha + p \psi) / A_1$ (eq. (24)). -/
def curvChangeK1 (A₁ p ϑ ψ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  -(MinimalSurface.partialX ϑ x + p x * ψ x) / A₁ x

/-- Intrinsic second curvature change $k_2 = -(\psi_\beta + q \vartheta) / A_2$ (eq. (24)). -/
def curvChangeK2 (A₂ q ϑ ψ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  -(MinimalSurface.partialY ψ x + q x * ϑ x) / A₂ x

/-- Intrinsic twist (first representation)
$\tau = (\psi_\alpha - p \vartheta) / A_1 + (H_\circ / A_1) \omega_2$ (eq. (24)). -/
def twistTau1 (A₁ H0 p ω₂ ϑ ψ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (MinimalSurface.partialX ψ x - p x * ϑ x) / A₁ x + (H0 x / A₁ x) * ω₂ x

/-- Intrinsic twist (second representation)
$\tau = (\vartheta_\beta - q \psi) / A_2 + (K_\circ / A_2) \omega_1$ (eq. (24)). -/
def twistTau2 (A₂ K0 q ω₁ ϑ ψ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (MinimalSurface.partialY ϑ x - q x * ψ x) / A₂ x + (K0 x / A₂ x) * ω₁ x

theorem curvChangeK1_def (A₁ p ϑ ψ : ℝ² → ℝ) :
    curvChangeK1 A₁ p ϑ ψ = fun x ↦ -(MinimalSurface.partialX ϑ x + p x * ψ x) / A₁ x := by rfl
@[simp, grind =] theorem curvChangeK1_apply (A₁ p ϑ ψ : ℝ² → ℝ) (x : ℝ²) :
    curvChangeK1 A₁ p ϑ ψ x = -(MinimalSurface.partialX ϑ x + p x * ψ x) / A₁ x := by rfl
theorem curvChangeK2_def (A₂ q ϑ ψ : ℝ² → ℝ) :
    curvChangeK2 A₂ q ϑ ψ = fun x ↦ -(MinimalSurface.partialY ψ x + q x * ϑ x) / A₂ x := by rfl
@[simp, grind =] theorem curvChangeK2_apply (A₂ q ϑ ψ : ℝ² → ℝ) (x : ℝ²) :
    curvChangeK2 A₂ q ϑ ψ x = -(MinimalSurface.partialY ψ x + q x * ϑ x) / A₂ x := by rfl
theorem twistTau1_def (A₁ H0 p ω₂ ϑ ψ : ℝ² → ℝ) :
    twistTau1 A₁ H0 p ω₂ ϑ ψ =
      fun x ↦ (MinimalSurface.partialX ψ x - p x * ϑ x) / A₁ x + (H0 x / A₁ x) * ω₂ x := by rfl
@[simp, grind =] theorem twistTau1_apply (A₁ H0 p ω₂ ϑ ψ : ℝ² → ℝ) (x : ℝ²) :
    twistTau1 A₁ H0 p ω₂ ϑ ψ x =
      (MinimalSurface.partialX ψ x - p x * ϑ x) / A₁ x + (H0 x / A₁ x) * ω₂ x := by rfl
theorem twistTau2_def (A₂ K0 q ω₁ ϑ ψ : ℝ² → ℝ) :
    twistTau2 A₂ K0 q ω₁ ϑ ψ =
      fun x ↦ (MinimalSurface.partialY ϑ x - q x * ψ x) / A₂ x + (K0 x / A₂ x) * ω₁ x := by rfl
@[simp, grind =] theorem twistTau2_apply (A₂ K0 q ω₁ ϑ ψ : ℝ² → ℝ) (x : ℝ²) :
    twistTau2 A₂ K0 q ω₁ ϑ ψ x =
      (MinimalSurface.partialY ϑ x - q x * ψ x) / A₂ x + (K0 x / A₂ x) * ω₁ x := by rfl

/-- First curvature change $k_1$ for displacement $(u, v, w)$ on surface `r` (eq. (24)). -/
def shellK1 (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  curvChangeK1 (metricA1 r) (coeffP r) (thetaDefl r u w) (psiDefl r v w) x

/-- Second curvature change $k_2$ for displacement $(u, v, w)$ on surface `r` (eq. (24)). -/
def shellK2 (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  curvChangeK2 (metricA2 r) (coeffQ r) (thetaDefl r u w) (psiDefl r v w) x

/-- First twist formula $\tau$ for displacement $(u, v, w)$ on surface `r` (eq. (24)). -/
def shellTau1 (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  twistTau1 (metricA1 r) (coeffH0 r) (coeffP r) (omega2 r u v) (thetaDefl r u w)
    (psiDefl r v w) x

/-- Second twist formula $\tau$ for displacement $(u, v, w)$ on surface `r` (eq. (24)). -/
def shellTau2 (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  twistTau2 (metricA2 r) (coeffK0 r) (coeffQ r) (omega1 r u v) (thetaDefl r u w)
    (psiDefl r v w) x

theorem shellK1_def (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) :
    shellK1 r u v w =
      curvChangeK1 (metricA1 r) (coeffP r) (thetaDefl r u w) (psiDefl r v w) := by rfl
@[simp, grind =] theorem shellK1_apply (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    shellK1 r u v w x =
      -(MinimalSurface.partialX (thetaDefl r u w) x + coeffP r x * psiDefl r v w x) /
        metricA1 r x := by rfl
theorem shellK2_def (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) :
    shellK2 r u v w =
      curvChangeK2 (metricA2 r) (coeffQ r) (thetaDefl r u w) (psiDefl r v w) := by rfl
@[simp, grind =] theorem shellK2_apply (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    shellK2 r u v w x =
      -(MinimalSurface.partialY (psiDefl r v w) x + coeffQ r x * thetaDefl r u w x) /
        metricA2 r x := by rfl
theorem shellTau1_def (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) :
    shellTau1 r u v w = twistTau1 (metricA1 r) (coeffH0 r) (coeffP r) (omega2 r u v)
      (thetaDefl r u w) (psiDefl r v w) := by rfl
@[simp, grind =] theorem shellTau1_apply (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    shellTau1 r u v w x =
      (MinimalSurface.partialX (psiDefl r v w) x - coeffP r x * thetaDefl r u w x) /
          metricA1 r x + (coeffH0 r x / metricA1 r x) * omega2 r u v x := by rfl
theorem shellTau2_def (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) :
    shellTau2 r u v w = twistTau2 (metricA2 r) (coeffK0 r) (coeffQ r) (omega1 r u v)
      (thetaDefl r u w) (psiDefl r v w) := by rfl
@[simp, grind =] theorem shellTau2_apply (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    shellTau2 r u v w x =
      (MinimalSurface.partialY (thetaDefl r u w) x - coeffQ r x * psiDefl r v w x) /
          metricA2 r x + (coeffK0 r x / metricA2 r x) * omega1 r u v x := by rfl

/-- First twist formula written in terms of curvature radius $R_1$ (eq. (24)). -/
theorem shellTau1_eq_div_curvRadius1 (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    shellTau1 r u v w x =
      (MinimalSurface.partialX (psiDefl r v w) x - coeffP r x * thetaDefl r u w x) /
          metricA1 r x + omega2 r u v x / curvRadius1 r x := by
  rw [shellTau1_apply, curvRadius1_def, div_eq_mul_inv (omega2 r u v x), inv_div]; ring

/-- Second twist formula written in terms of curvature radius $R_2$ (eq. (24)). -/
theorem shellTau2_eq_div_curvRadius2 (r : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (x : ℝ²) :
    shellTau2 r u v w x =
      (MinimalSurface.partialY (thetaDefl r u w) x - coeffQ r x * psiDefl r v w x) /
          metricA2 r x + omega1 r u v x / curvRadius2 r x := by
  rw [shellTau2_apply, curvRadius2_def, div_eq_mul_inv (omega1 r u v x), inv_div]; ring

/-- Equality of the two twist representations in eq. (24) for all $C^2$ displacement fields on `U`.
-/
theorem shellTau1_eq_shellTau2 {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    {x : ℝ²} (hx : x ∈ U) :
    shellTau1 r u v w x = shellTau2 r u v w x := by
  rw [shellTau1_eq_div_curvRadius1, shellTau2_eq_div_curvRadius2]
  exact remark_4_2_twist_identity hr hu hv hw hx

/-! #### Parallel surfaces and Kirchhoff–Love layer strains (eqs. (22)–(23)) -/

/-- Parallel surface $\mathbf{r}^{(z)} = \mathbf{r} + z \mathbf{N}$ at height $z$ (Section 4–5). -/
def parallelSurface (r : ℝ² → ℝ³) (z : ℝ) (x : ℝ²) : ℝ³ :=
  r x + z • ParametricSurface.unitNormal r x

/-- Kirchhoff–Love layer displacement $u_{(z)} = u + z \vartheta$ (eq. (22)). -/
def layerDispU (u ϑ : ℝ² → ℝ) (z : ℝ) (x : ℝ²) : ℝ := u x + z * ϑ x

/-- Kirchhoff–Love layer displacement $v_{(z)} = v + z \psi$ (eq. (22)). -/
def layerDispV (v ψ : ℝ² → ℝ) (z : ℝ) (x : ℝ²) : ℝ := v x + z * ψ x

/-- Kirchhoff–Love layer displacement $w_{(z)} = w$ (eq. (22)). -/
def layerDispW (w : ℝ² → ℝ) (_z : ℝ) (x : ℝ²) : ℝ := w x

theorem parallelSurface_def (r : ℝ² → ℝ³) (z : ℝ) :
    parallelSurface r z = fun x ↦ r x + z • ParametricSurface.unitNormal r x := by rfl
@[simp, grind =] theorem parallelSurface_apply (r : ℝ² → ℝ³) (z : ℝ) (x : ℝ²) :
    parallelSurface r z x = r x + z • ParametricSurface.unitNormal r x := by rfl
theorem layerDispU_def (u ϑ : ℝ² → ℝ) (z : ℝ) :
    layerDispU u ϑ z = fun x ↦ u x + z * ϑ x := by rfl
@[simp, grind =] theorem layerDispU_apply (u ϑ : ℝ² → ℝ) (z : ℝ) (x : ℝ²) :
    layerDispU u ϑ z x = u x + z * ϑ x := by rfl
theorem layerDispV_def (v ψ : ℝ² → ℝ) (z : ℝ) :
    layerDispV v ψ z = fun x ↦ v x + z * ψ x := by rfl
@[simp, grind =] theorem layerDispV_apply (v ψ : ℝ² → ℝ) (z : ℝ) (x : ℝ²) :
    layerDispV v ψ z x = v x + z * ψ x := by rfl
theorem layerDispW_def (w : ℝ² → ℝ) (z : ℝ) : layerDispW w z = fun x ↦ w x := by rfl
@[simp, grind =] theorem layerDispW_apply (w : ℝ² → ℝ) (z : ℝ) (x : ℝ²) :
    layerDispW w z x = w x := by rfl

/-- First tangent vector of the parallel surface:
$\mathbf{r}^{(z)}_\alpha = A_1 (1 + z / R_1) \mathbf{e}_1$. -/
theorem paramTangent_parallelSurface_zero {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (parallelSurface r z) x 0 =
      (metricA1 r x * (1 + z / curvRadius1 r x)) • unitTan1 r x := by
  have hr_d : DifferentiableAt ℝ r x := (hr.contDiffAt hx).differentiableAt (by norm_num)
  have hN := diffAt_unitNormal hr hx
  have hzN : DifferentiableAt ℝ (fun y ↦ z • ParametricSurface.unitNormal r y) x :=
    (differentiableAt_const z).smul hN
  rw [parallelSurface_def, paramTangent_add hr_d hzN 0,
    paramTangent_smul_zero (differentiableAt_const z) hN, MinimalSurface.partialX_const,
    zero_smul, zero_add, hr.paramTangent_zero_eq hx, hr.paramTangent_unitNormal_zero hx,
    smul_smul, ← add_smul, hr.coeffH0_eq_div_curvRadius1 hx]
  congr 1; ring

/-- Second tangent vector of the parallel surface:
$\mathbf{r}^{(z)}_\beta = A_2 (1 + z / R_2) \mathbf{e}_2$. -/
theorem paramTangent_parallelSurface_one {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U) :
    ParametricSurface.paramTangent (parallelSurface r z) x 1 =
      (metricA2 r x * (1 + z / curvRadius2 r x)) • unitTan2 r x := by
  have hr_d : DifferentiableAt ℝ r x := (hr.contDiffAt hx).differentiableAt (by norm_num)
  have hN := diffAt_unitNormal hr hx
  have hzN : DifferentiableAt ℝ (fun y ↦ z • ParametricSurface.unitNormal r y) x :=
    (differentiableAt_const z).smul hN
  rw [parallelSurface_def, paramTangent_add hr_d hzN 1,
    paramTangent_smul_one (differentiableAt_const z) hN, MinimalSurface.partialY_const,
    zero_smul, zero_add, hr.paramTangent_one_eq hx, hr.paramTangent_unitNormal_one hx,
    smul_smul, ← add_smul, hr.coeffK0_eq_div_curvRadius2 hx]
  congr 1; ring

/-- First metric coefficient of the parallel surface: $A_1^{(z)} = A_1 (1 + z / R_1)$. -/
theorem metricA1_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) :
    metricA1 (parallelSurface r z) x = metricA1 r x * (1 + z / curvRadius1 r x) := by
  rw [metricA1_def, paramTangent_parallelSurface_zero hr z hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (hr.metricA1_pos hx) h1), hr.norm_unitTan1 hx, mul_one]

/-- Second metric coefficient of the parallel surface: $A_2^{(z)} = A_2 (1 + z / R_2)$. -/
theorem metricA2_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h2 : 0 < 1 + z / curvRadius2 r x) :
    metricA2 (parallelSurface r z) x = metricA2 r x * (1 + z / curvRadius2 r x) := by
  rw [metricA2_def, paramTangent_parallelSurface_one hr z hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (hr.metricA2_pos hx) h2), hr.norm_unitTan2 hx, mul_one]

/-- First unit tangent invariance on the parallel surface: $\mathbf{e}_1^{(z)} = \mathbf{e}_1$. -/
theorem unitTan1_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) :
    unitTan1 (parallelSurface r z) x = unitTan1 r x := by
  rw [unitTan1_def, metricA1_parallelSurface hr z hx h1,
    paramTangent_parallelSurface_zero hr z hx, smul_smul,
    inv_mul_cancel₀ (mul_pos (hr.metricA1_pos hx) h1).ne', one_smul]

/-- Second unit tangent invariance on the parallel surface: $\mathbf{e}_2^{(z)} = \mathbf{e}_2$. -/
theorem unitTan2_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h2 : 0 < 1 + z / curvRadius2 r x) :
    unitTan2 (parallelSurface r z) x = unitTan2 r x := by
  rw [unitTan2_def, metricA2_parallelSurface hr z hx h2,
    paramTangent_parallelSurface_one hr z hx, smul_smul,
    inv_mul_cancel₀ (mul_pos (hr.metricA2_pos hx) h2).ne', one_smul]

/-- Unit normal invariance on the parallel surface: $\mathbf{N}^{(z)} = \mathbf{N}$. -/
theorem unitNormal_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    ParametricSurface.unitNormal (parallelSurface r z) x = ParametricSurface.unitNormal r x := by
  have hc1 := mul_pos (hr.metricA1_pos hx) h1
  have hc2 := mul_pos (hr.metricA2_pos hx) h2
  have hcross : ParametricSurface.normalCross (parallelSurface r z) x =
      (metricA1 r x * (1 + z / curvRadius1 r x) *
        (metricA2 r x * (1 + z / curvRadius2 r x))) • ParametricSurface.unitNormal r x := by
    rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def,
      paramTangent_parallelSurface_zero hr z hx, paramTangent_parallelSurface_one hr z hx,
      InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
      smul_smul, ← hr.unitNormal_eq_cross3 hx]
  rw [ParametricSurface.unitNormal_def, hcross, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos hc1 hc2), (hr.isRightHandedFrame3 hx).norm_b, mul_one, smul_smul,
    inv_mul_cancel₀ (mul_pos hc1 hc2).ne', one_smul]

private lemma eventually_pos_factor1 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    (z : ℝ) {x : ℝ²} (hx : x ∈ U) (h1 : 0 < 1 + z / curvRadius1 r x) :
    ∀ᶠ y in 𝓝 x, y ∈ U ∧ 0 < 1 + z / curvRadius1 r y := by
  have hcont : ContinuousAt (fun y ↦ 1 + z * (coeffH0 r y / metricA1 r y)) x :=
    continuousAt_const.add (continuousAt_const.mul ((diffAt_coeffH0 hr hx).continuousAt.div
      (diffAt_metricA1 hr hx).continuousAt (hr.metricA1_pos hx).ne'))
  have hval : 0 < 1 + z * (coeffH0 r x / metricA1 r x) := by
    rwa [← inv_div, ← curvRadius1_def, ← div_eq_mul_inv]
  filter_upwards [hr.1.mem_nhds hx, hcont.eventually (lt_mem_nhds hval)] with y hy hpos
  exact ⟨hy, by rwa [div_eq_mul_inv, curvRadius1_def, inv_div]⟩

private lemma eventually_pos_factor2 {r : ℝ² → ℝ³} {U : Set ℝ²} (hr : IsCurvatureLineOn r U)
    (z : ℝ) {x : ℝ²} (hx : x ∈ U) (h2 : 0 < 1 + z / curvRadius2 r x) :
    ∀ᶠ y in 𝓝 x, y ∈ U ∧ 0 < 1 + z / curvRadius2 r y := by
  have hcont : ContinuousAt (fun y ↦ 1 + z * (coeffK0 r y / metricA2 r y)) x :=
    continuousAt_const.add (continuousAt_const.mul ((diffAt_coeffK0 hr hx).continuousAt.div
      (diffAt_metricA2 hr hx).continuousAt (hr.metricA2_pos hx).ne'))
  have hval : 0 < 1 + z * (coeffK0 r x / metricA2 r x) := by
    rwa [← inv_div, ← curvRadius2_def, ← div_eq_mul_inv]
  filter_upwards [hr.1.mem_nhds hx, hcont.eventually (lt_mem_nhds hval)] with y hy hpos
  exact ⟨hy, by rwa [div_eq_mul_inv, curvRadius2_def, inv_div]⟩

private lemma eventually_unitNormal_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    ParametricSurface.unitNormal (parallelSurface r z) =ᶠ[𝓝 x] ParametricSurface.unitNormal r := by
  filter_upwards [eventually_pos_factor1 hr z hx h1,
    eventually_pos_factor2 hr z hx h2] with y ⟨hy, h1y⟩ ⟨_, h2y⟩
  exact unitNormal_parallelSurface hr z hy h1y h2y

/-- Connection coefficient invariance on the parallel surface: $p^{(z)} = p$ (via the
Mainardi–Codazzi equation $(H_\circ)_\beta = p K_\circ$). -/
theorem coeffP_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    coeffP (parallelSurface r z) x = coeffP r x := by
  have hev : metricA1 (parallelSurface r z) =ᶠ[𝓝 x] fun y ↦ metricA1 r y + z * coeffH0 r y := by
    filter_upwards [eventually_pos_factor1 hr z hx h1] with y ⟨hy, h1y⟩
    rw [metricA1_parallelSurface hr z hy h1y, hr.coeffH0_eq_div_curvRadius1 hy]; ring
  rw [coeffP_def, ffP_def, MinimalSurface.partialY_congr_nhds hev,
    MinimalSurface.partialY_add (diffAt_metricA1 hr hx) ((diffAt_coeffH0 hr hx).const_mul z),
    MinimalSurface.partialY_const_mul, hr.partialY_metricA1 hx, hr.isGMCSystemOn.2.1 x hx,
    metricA2_parallelSurface hr z hx h2, hr.coeffK0_eq_div_curvRadius2 hx]
  rw [show coeffP r x * metricA2 r x + z * (coeffP r x * (metricA2 r x / curvRadius2 r x)) =
      coeffP r x * (metricA2 r x * (1 + z / curvRadius2 r x)) by ring]
  exact mul_div_cancel_right₀ _ (mul_pos (hr.metricA2_pos hx) h2).ne'

/-- Connection coefficient invariance on the parallel surface: $q^{(z)} = q$ (via the
Mainardi–Codazzi equation $(K_\circ)_\alpha = q H_\circ$). -/
theorem coeffQ_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    coeffQ (parallelSurface r z) x = coeffQ r x := by
  have hev : metricA2 (parallelSurface r z) =ᶠ[𝓝 x] fun y ↦ metricA2 r y + z * coeffK0 r y := by
    filter_upwards [eventually_pos_factor2 hr z hx h2] with y ⟨hy, h2y⟩
    rw [metricA2_parallelSurface hr z hy h2y, hr.coeffK0_eq_div_curvRadius2 hy]; ring
  rw [coeffQ_def, ffQ_def, MinimalSurface.partialX_congr_nhds hev,
    MinimalSurface.partialX_add (diffAt_metricA2 hr hx) ((diffAt_coeffK0 hr hx).const_mul z),
    MinimalSurface.partialX_const_mul, hr.partialX_metricA2 hx, hr.isGMCSystemOn.2.2 x hx,
    metricA1_parallelSurface hr z hx h1, hr.coeffH0_eq_div_curvRadius1 hx]
  rw [show coeffQ r x * metricA1 r x + z * (coeffQ r x * (metricA1 r x / curvRadius1 r x)) =
      coeffQ r x * (metricA1 r x * (1 + z / curvRadius1 r x)) by ring]
  exact mul_div_cancel_right₀ _ (mul_pos (hr.metricA1_pos hx) h1).ne'

/-- First Weingarten coefficient invariance on the parallel surface: $H_\circ^{(z)} = H_\circ$. -/
theorem coeffH0_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    coeffH0 (parallelSurface r z) x = coeffH0 r x := by
  rw [coeffH0_def, coeffH0_def,
    paramTangent_congr_nhds (eventually_unitNormal_parallelSurface hr z hx h1 h2) 0,
    unitTan1_parallelSurface hr z hx h1]

/-- Second Weingarten coefficient invariance on the parallel surface: $K_\circ^{(z)} = K_\circ$. -/
theorem coeffK0_parallelSurface {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    coeffK0 (parallelSurface r z) x = coeffK0 r x := by
  rw [coeffK0_def, coeffK0_def,
    paramTangent_congr_nhds (eventually_unitNormal_parallelSurface hr z hx h1 h2) 1,
    unitTan2_parallelSurface hr z hx h2]

/-- **Kirchhoff–Love first normal layer strain** (eq. (23)):
$\varepsilon_1^{(z)} = (\varepsilon_1 - z k_1) / (1 + z / R_1)$. -/
theorem eps1_parallelSurface_layer {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) (hu : ContDiffOn ℝ 2 u U) (hw : ContDiffOn ℝ 2 w U)
    (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    eps1 (parallelSurface r z)
        (layerDispU u (thetaDefl r u w) z) (layerDispV v (psiDefl r v w) z)
        (layerDispW w z) x =
      (eps1 r u v w x - z * shellK1 r u v w x) / (1 + z / curvRadius1 r x) := by
  have hu_d := (hu.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
  have hϑ_d := ((contDiffOn_thetaDefl hr hu hw).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  rw [eps1_apply, metricA1_parallelSurface hr z hx h1, coeffP_parallelSurface hr z hx h1 h2,
    coeffH0_parallelSurface hr z hx h1 h2, layerDispU_def,
    MinimalSurface.partialX_add hu_d (hϑ_d.const_mul z), MinimalSurface.partialX_const_mul,
    layerDispV_apply, layerDispW_apply, eps1_apply, shellK1_apply]
  have hA1 : metricA1 r x ≠ 0 := (hr.metricA1_pos hx).ne'
  have hf1 : 1 + z / curvRadius1 r x ≠ 0 := h1.ne'
  field_simp [hA1, hf1]; ring

/-- **Kirchhoff–Love second normal layer strain** (eq. (23)):
$\varepsilon_2^{(z)} = (\varepsilon_2 - z k_2) / (1 + z / R_2)$. -/
theorem eps2_parallelSurface_layer {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    eps2 (parallelSurface r z)
        (layerDispU u (thetaDefl r u w) z) (layerDispV v (psiDefl r v w) z)
        (layerDispW w z) x =
      (eps2 r u v w x - z * shellK2 r u v w x) / (1 + z / curvRadius2 r x) := by
  have hv_d := (hv.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
  have hψ_d := ((contDiffOn_psiDefl hr hv hw).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  rw [eps2_apply, metricA2_parallelSurface hr z hx h2, coeffQ_parallelSurface hr z hx h1 h2,
    coeffK0_parallelSurface hr z hx h1 h2, layerDispV_def,
    MinimalSurface.partialY_add hv_d (hψ_d.const_mul z), MinimalSurface.partialY_const_mul,
    layerDispU_apply, layerDispW_apply, eps2_apply, shellK2_apply]
  have hA2 : metricA2 r x ≠ 0 := (hr.metricA2_pos hx).ne'
  have hf2 : 1 + z / curvRadius2 r x ≠ 0 := h2.ne'
  field_simp [hA2, hf2]; ring

/-- **Kirchhoff–Love layer shear strain** (repaired eq. (23)):
$\omega^{(z)} = ((1 - z^2 \mathcal{K}) \omega + 2(1 - z \mathcal{H}) z \tau) /
(1 - 2 \mathcal{H} z + \mathcal{K} z^2)$, where $\mathcal{H}$ and $\mathcal{K}$ are the mean and
Gauss curvatures of `r`. -/
theorem shearOmega_parallelSurface_layer {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    (z : ℝ) {x : ℝ²} (hx : x ∈ U)
    (h1 : 0 < 1 + z / curvRadius1 r x) (h2 : 0 < 1 + z / curvRadius2 r x) :
    shearOmega (parallelSurface r z)
        (layerDispU u (thetaDefl r u w) z) (layerDispV v (psiDefl r v w) z) x =
      ((1 - z ^ 2 * ParametricSurface.gaussCurvature r x) * shearOmega r u v x +
          2 * (1 - z * ParametricSurface.meanCurvature r x) * z * shellTau1 r u v w x) /
        (1 - 2 * ParametricSurface.meanCurvature r x * z +
          ParametricSurface.gaussCurvature r x * z ^ 2) := by
  have hu_d := (hu.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
  have hv_d := (hv.contDiffAt (hr.1.mem_nhds hx)).differentiableAt (by norm_num)
  have hϑ_d := ((contDiffOn_thetaDefl hr hu hw).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hψ_d := ((contDiffOn_psiDefl hr hv hw).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hA1 : metricA1 r x ≠ 0 := (hr.metricA1_pos hx).ne'
  have hA2 : metricA2 r x ≠ 0 := (hr.metricA2_pos hx).ne'
  have hf1 : 1 + z / curvRadius1 r x ≠ 0 := h1.ne'
  have hf2 : 1 + z / curvRadius2 r x ≠ 0 := h2.ne'
  have htau1 : (MinimalSurface.partialX (psiDefl r v w) x - coeffP r x * thetaDefl r u w x) /
      metricA1 r x = shellTau1 r u v w x - omega2 r u v x / curvRadius1 r x := by
    have h := shellTau1_eq_div_curvRadius1 r u v w x; linarith
  have htau2 : (MinimalSurface.partialY (thetaDefl r u w) x - coeffQ r x * psiDefl r v w x) /
      metricA2 r x = shellTau1 r u v w x - omega1 r u v x / curvRadius2 r x := by
    have h := (shellTau1_eq_shellTau2 hr hu hv hw hx).trans (shellTau2_eq_div_curvRadius2 r u v w x)
    linarith
  have hw1 : omega1 (parallelSurface r z)
      (layerDispU u (thetaDefl r u w) z) (layerDispV v (psiDefl r v w) z) x =
      (omega1 r u v x + z * (shellTau1 r u v w x - omega2 r u v x / curvRadius1 r x)) /
        (1 + z / curvRadius1 r x) := by
    rw [omega1_apply, metricA1_parallelSurface hr z hx h1, coeffP_parallelSurface hr z hx h1 h2,
      layerDispV_def, MinimalSurface.partialX_add hv_d (hψ_d.const_mul z),
      MinimalSurface.partialX_const_mul, layerDispU_apply, ← htau1, omega1_apply]
    field_simp [hA1, hf1]; ring
  have hw2 : omega2 (parallelSurface r z)
      (layerDispU u (thetaDefl r u w) z) (layerDispV v (psiDefl r v w) z) x =
      (omega2 r u v x + z * (shellTau1 r u v w x - omega1 r u v x / curvRadius2 r x)) /
        (1 + z / curvRadius2 r x) := by
    rw [omega2_apply, metricA2_parallelSurface hr z hx h2, coeffQ_parallelSurface hr z hx h1 h2,
      layerDispU_def, MinimalSurface.partialY_add hu_d (hϑ_d.const_mul z),
      MinimalSurface.partialY_const_mul, layerDispV_apply, ← htau2, omega2_apply]
    field_simp [hA2, hf2]; ring
  have hH := hr.meanCurvature_eq_neg_half_inv_curvRadius_add hx
  have hK := hr.gaussCurvature_eq_inv_curvRadius_mul hx
  have hden_eq : 1 - 2 * ParametricSurface.meanCurvature r x * z +
      ParametricSurface.gaussCurvature r x * z ^ 2 =
      (1 + z / curvRadius1 r x) * (1 + z / curvRadius2 r x) := by rw [hH, hK]; ring
  rw [shearOmega_apply, hw1, hw2, hden_eq, shearOmega_apply, hH, hK]
  field_simp [hf1, hf2]; ring

end LinearShellTheory

end Papers.arxiv_2406_05997
