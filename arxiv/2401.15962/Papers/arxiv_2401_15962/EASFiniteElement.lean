module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Areias, Charles dos Santos, Rui Melicio,
   and Nuno Silvestre, "An implicit staggered algorithm for CPFEM-based analysis of aluminum",
   arXiv:2401.15962 (v1), https://arxiv.org/abs/2401.15962. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Enhanced Assumed Strain (EAS) Finite Element Formulation

Formalization of the 3D 8-node hexahedral enhanced assumed strain (EAS) finite element formulation
in Section 4 of Pedro Areias, Charles dos Santos, Rui Melicio, and Nuno Silvestre,
*An implicit staggered algorithm for CPFEM-based analysis of aluminum* (`arXiv:2401.15962v1`).

We formalize:
1. **Green–Lagrange strain kinematics and first variation**: symmetry, relation to the right
   Cauchy–Green deformation tensor
   $2\boldsymbol{E}_u + \boldsymbol{I} =
   (\boldsymbol{I} + \boldsymbol{H})^T (\boldsymbol{I} + \boldsymbol{H})$,
   frame indifference (objectivity) under $\mathrm{O}(3)$, positive definiteness of
   $2\boldsymbol{E}_u + \boldsymbol{I}$ for invertible deformation gradients, vanishing on rigid
   rotations, and the exact Fréchet derivative $\delta\boldsymbol{E}_u$.
2. **12-mode 3D hexahedral EAS shape modes and physical pushforward**: the $6 \times 12$ Voigt
   mode matrix $\widetilde{\boldsymbol{E}}_\alpha^{\mathrm{voigt}}(\boldsymbol{\xi})$, its
   symmetric $3 \times 3$ parent-domain strain tensor
   $\widetilde{\boldsymbol{E}}_\alpha(\boldsymbol{\xi})$, the Simo–Armero / Andelfinger–Ramm
   centroidal Jacobian transformation
   $\boldsymbol{E}_\alpha = (\overline{J}/J) \overline{\boldsymbol{J}}^{-T}
   \widetilde{\boldsymbol{E}}_\alpha \overline{\boldsymbol{J}}^{-1}$,
   symmetry, linearity in $\boldsymbol{\alpha}$, and linear independence (injectivity) of the 12
   internal modes on the parent cube $[-1, 1]^3$.
3. **Simo–Rifai / Andelfinger–Ramm patch test**: exact iterated `intervalIntegral` vanishing of all
   parent-domain EAS strain components over $[-1, 1]^3$, exact $L^2$-orthogonality of physical EAS
   strains against arbitrary constant stress tensors $\boldsymbol{S}_0$ for arbitrary non-vanishing
   Jacobian determinant fields $J(\boldsymbol{\xi})$, and a quantitative sharpness counterexample
   showing that omitting the $\overline{J}/J$ factor yields a nonzero patch-test residual ($4/3$)
   on a non-uniform Jacobian field.
4. **Weak-form virtual work and block Newton static condensation**: the internal virtual work
   density $\boldsymbol{S} : (\delta\boldsymbol{E}_u + \delta\boldsymbol{E}_\alpha)$, Piola
   traction vector $\overline{\boldsymbol{T}} = \boldsymbol{F}\boldsymbol{S}\boldsymbol{N}$,
   additive splitting of virtual work, and exact Schur-complement static condensation of the
   $2 \times 2$ block Newton tangent system preserving symmetry and positive definiteness.

## Main declarations

- `CrystalPlasticity.greenLagrangeStrain`: Green–Lagrange strain tensor
  $\boldsymbol{E}_u(\boldsymbol{H}) =
  \tfrac{1}{2}(\boldsymbol{H} + \boldsymbol{H}^T + \boldsymbol{H}^T\boldsymbol{H})$.
- `CrystalPlasticity.greenLagrangeStrain_isSymm`: symmetry
  $\boldsymbol{E}_u(\boldsymbol{H})^T = \boldsymbol{E}_u(\boldsymbol{H})$.
- `CrystalPlasticity.two_smul_greenLagrangeStrain_add_one`: algebraic identity
  $2\boldsymbol{E}_u(\boldsymbol{H}) + \boldsymbol{I} =
  (\boldsymbol{I} + \boldsymbol{H})^T(\boldsymbol{I} + \boldsymbol{H})$.
- `CrystalPlasticity.greenLagrangeStrain_frame_indifferent`: objectivity under orthogonal
  transformations $\boldsymbol{Q}^T\boldsymbol{Q} = \boldsymbol{I}$.
- `CrystalPlasticity.two_smul_greenLagrangeStrain_add_one_posDef`: positive definiteness of
  $2\boldsymbol{E}_u(\boldsymbol{H}) + \boldsymbol{I}$ when
  $\det(\boldsymbol{I} + \boldsymbol{H})$ is a unit.
- `CrystalPlasticity.greenLagrangeStrain_sub_one_of_orthogonal`: vanishing of
  $\boldsymbol{E}_u(\boldsymbol{Q} - \boldsymbol{I})$ on orthogonal matrices $\boldsymbol{Q}$.
- `CrystalPlasticity.greenLagrangeStrainFDeriv`: continuous linear Fréchet derivative operator
  $\delta\boldsymbol{H} \mapsto \tfrac{1}{2}((\boldsymbol{I}+\boldsymbol{H})^T\delta\boldsymbol{H} +
  \delta\boldsymbol{H}^T(\boldsymbol{I}+\boldsymbol{H}))$.
- `CrystalPlasticity.hasFDerivAt_greenLagrangeStrain`: exact Fréchet differentiability of
  `greenLagrangeStrain`.
- `CrystalPlasticity.greenLagrangeStrainFDeriv_isSymm`: symmetry of the first variation
  $\delta\boldsymbol{E}_u$.
- `CrystalPlasticity.easModeMatrix`: $6 \times 12$ hexahedral EAS Voigt interpolation matrix on
  parent coordinates $\boldsymbol{\xi} \in \mathbb{R}^3$.
- `CrystalPlasticity.easParentStrainVoigt`: 6-component Voigt enhanced strain vector in the parent
  domain.
- `CrystalPlasticity.easParentStrainTensor`: symmetric $3 \times 3$ parent-domain enhanced strain
  tensor $\widetilde{\boldsymbol{E}}_\alpha(\boldsymbol{\xi})$.
- `CrystalPlasticity.easPhysicalStrain`: physical-domain enhanced strain tensor
  $\boldsymbol{E}_\alpha = (\overline{J}/J) \overline{\boldsymbol{J}}^{-T}
  \widetilde{\boldsymbol{E}}_\alpha \overline{\boldsymbol{J}}^{-1}$.
- `CrystalPlasticity.easParentStrainTensor_isSymm`, `CrystalPlasticity.easPhysicalStrain_isSymm`:
  symmetry of parent and physical EAS tensors.
- `CrystalPlasticity.easPhysicalStrain_add`, `CrystalPlasticity.easPhysicalStrain_smul`: linearity
  of $\boldsymbol{E}_\alpha$ with respect to internal parameters
  $\boldsymbol{\alpha} \in \mathbb{R}^{12}$.
- `CrystalPlasticity.easParentStrainVoigt_injective_on_cube`: linear independence of the 12 EAS
  modes on $[-1, 1]^3$.
- `CrystalPlasticity.integral_easParentStrainVoigt_cube`,
  `CrystalPlasticity.integral_easParentStrainTensor_cube`: zero mean of parent-domain EAS strains
  over $[-1, 1]^3$.
- `CrystalPlasticity.eas_patch_test_orthogonality`: main Simo–Rifai / Andelfinger–Ramm constant
  stress patch test theorem over $[-1, 1]^3$.
- `CrystalPlasticity.nonUniformJacobian_pos`, `CrystalPlasticity.eas_unscaled_patch_test_failure`,
  `CrystalPlasticity.eas_unscaled_patch_test_ne_zero`: sharpness theorems demonstrating failure of
  the patch test (residual $4/3 \neq 0$) on $J(\boldsymbol{\xi}) = 1 + \tfrac{1}{2}\xi_1 > 0$ when
  the $\overline{J}/J$ scaling is omitted.
- `CrystalPlasticity.internalVirtualWorkIntegrand`, `CrystalPlasticity.piolaTraction`,
  `CrystalPlasticity.internalVirtualWorkIntegrand_eq_add`: weak-form internal virtual work density,
  Piola traction vector, and additive decomposition.
- `CrystalPlasticity.condensedTangent`: Schur-complement static condensation matrix
  $\boldsymbol{K}_{uu} -
  \boldsymbol{K}_{u\alpha}\boldsymbol{K}_{\alpha\alpha}^{-1}\boldsymbol{K}_{\alpha u}$.
- `CrystalPlasticity.blockNewton_static_condensation`: equivalence between the coupled $2 \times 2$
  block Newton system and the statically condensed displacement system plus local
  $\Delta\boldsymbol{\alpha}$ recovery.
- `CrystalPlasticity.condensedTangent_isSymm`, `CrystalPlasticity.condensedTangent_posDef`:
  symmetry and positive-definiteness preservation under static condensation.

## Source correspondence

- Section 4 (`\label{secfiniteelementformulation}`, lines 710–790 of `main_preprint.tex` in
  `arXiv:2401.15962v1`):
  - `eq:edecomp` (Eq. 29): additive Green–Lagrange strain decomposition
    $\boldsymbol{E} = \boldsymbol{E}_u + \boldsymbol{E}_\alpha$, reflected in
    `internalVirtualWorkIntegrand` and `internalVirtualWorkIntegrand_eq_add`.
  - `eq:eu` (Eq. 30): displacement-compatible Green–Lagrange strain `greenLagrangeStrain` and its
    variation `hasFDerivAt_greenLagrangeStrain`.
  - `eq:eeas` (Eq. 31) and lines 748–764: 12-mode Voigt EAS interpolation `easModeMatrix`,
    `easParentStrainVoigt`, `easParentStrainTensor`, `easPhysicalStrain`, mode independence
    `easParentStrainVoigt_injective_on_cube`, and patch-test satisfaction
    `eas_patch_test_orthogonality` (with sharpness witness `eas_unscaled_patch_test_failure`).
  - `eq:se` (Eq. 32) and lines 772–777: weak-form integrand `internalVirtualWorkIntegrand` and
    Piola traction `piolaTraction`.
  - `eq:wei` (Eq. 33): linearized coupled block Newton system and element-level static condensation
    `condensedTangent`, `blockNewton_static_condensation`, `condensedTangent_isSymm`, and
    `condensedTangent_posDef`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2401_15962.CrystalPlasticity

/-! ### 1. Green–Lagrange Strain Tensor and Its First Variation -/

/-- The displacement-derived Green–Lagrange strain tensor
$\boldsymbol{E}_u(\boldsymbol{H}) =
\tfrac{1}{2}(\boldsymbol{H} + \boldsymbol{H}^T + \boldsymbol{H}^T\boldsymbol{H})$
associated with a $3 \times 3$ displacement gradient $\boldsymbol{H} = \nabla\boldsymbol{u}$. -/
noncomputable def greenLagrangeStrain (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (H + Hᵀ + Hᵀ * H)

/-- Explicit unfolding formula for `greenLagrangeStrain`. -/
theorem greenLagrangeStrain_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    greenLagrangeStrain H = (1 / 2 : ℝ) • (H + Hᵀ + Hᵀ * H) := by
  rfl

@[simp, grind =]
theorem greenLagrangeStrain_zero :
    greenLagrangeStrain 0 = 0 := by
  simp [greenLagrangeStrain]

/-- The Green–Lagrange strain tensor $\boldsymbol{E}_u(\boldsymbol{H})$ is symmetric for every
displacement gradient $\boldsymbol{H}$. -/
theorem greenLagrangeStrain_isSymm (H : Matrix (Fin 3) (Fin 3) ℝ) :
    (greenLagrangeStrain H).IsSymm := by
  rw [Matrix.IsSymm, greenLagrangeStrain, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, add_comm Hᵀ H]

/-- Algebraic relation between the Green–Lagrange strain tensor and the right Cauchy–Green
deformation tensor:
$2\boldsymbol{E}_u(\boldsymbol{H}) + \boldsymbol{I} =
(\boldsymbol{I} + \boldsymbol{H})^T(\boldsymbol{I} + \boldsymbol{H})$. -/
theorem two_smul_greenLagrangeStrain_add_one (H : Matrix (Fin 3) (Fin 3) ℝ) :
    (2 : ℝ) • greenLagrangeStrain H + 1 = (1 + H)ᵀ * (1 + H) := by
  rw [greenLagrangeStrain, smul_smul]
  norm_num
  simp only [add_mul, mul_add, one_mul, mul_one]
  abel

/-- Frame indifference (objectivity) of the Green–Lagrange strain tensor: superimposing a rigid
orthogonal transformation $\boldsymbol{Q} \in \mathrm{O}(3)$
($\boldsymbol{Q}^T\boldsymbol{Q} = \boldsymbol{I}$) on the deformation gradient
$\boldsymbol{F} = \boldsymbol{I} + \boldsymbol{H}$ leaves the Green–Lagrange strain invariant. -/
theorem greenLagrangeStrain_frame_indifferent {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    greenLagrangeStrain (Q * (1 + H) - 1) = greenLagrangeStrain H := by
  have htwo : (2 : ℝ) • greenLagrangeStrain (Q * (1 + H) - 1) + 1 =
      (2 : ℝ) • greenLagrangeStrain H + 1 := by
    rw [two_smul_greenLagrangeStrain_add_one, two_smul_greenLagrangeStrain_add_one,
      add_sub_cancel, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ,
      one_mul]
  have hsmul : (2 : ℝ) • greenLagrangeStrain (Q * (1 + H) - 1) =
      (2 : ℝ) • greenLagrangeStrain H := add_right_cancel htwo
  simpa [smul_smul] using congrArg ((1 / 2 : ℝ) • ·) hsmul

/-- Positive definiteness of the right Cauchy–Green tensor
$2\boldsymbol{E}_u(\boldsymbol{H}) + \boldsymbol{I}$ whenever the deformation gradient
$\boldsymbol{I} + \boldsymbol{H}$ has invertible determinant. -/
theorem two_smul_greenLagrangeStrain_add_one_posDef {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : IsUnit (1 + H).det) :
    ((2 : ℝ) • greenLagrangeStrain H + 1).PosDef := by
  rw [two_smul_greenLagrangeStrain_add_one]
  have hinj : Function.Injective (1 + H).mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (1 + H) hinj

/-- The Green–Lagrange strain tensor vanishes identically on any rigid rotation or reflection
$\boldsymbol{H} = \boldsymbol{Q} - \boldsymbol{I}$ with
$\boldsymbol{Q}^T\boldsymbol{Q} = \boldsymbol{I}$. -/
theorem greenLagrangeStrain_sub_one_of_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) :
    greenLagrangeStrain (Q - 1) = 0 := by
  simpa using greenLagrangeStrain_frame_indifferent hQ 0

/-- The continuous linear Fréchet derivative (first variation operator) of `greenLagrangeStrain`
at $\boldsymbol{H}$, mapping
$\delta\boldsymbol{H} \mapsto \tfrac{1}{2}((\boldsymbol{I}+\boldsymbol{H})^T\delta\boldsymbol{H} +
\delta\boldsymbol{H}^T(\boldsymbol{I}+\boldsymbol{H}))$. -/
noncomputable def greenLagrangeStrainFDeriv (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun δH := (1 / 2 : ℝ) • ((1 + H)ᵀ * δH + δHᵀ * (1 + H))
  map_add' δH₁ δH₂ := by
    simp only [mul_add, Matrix.transpose_add, add_mul]
    rw [← smul_add]
    congr 1
    abel
  map_smul' c δH := by
    simp only [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, smul_add,
      RingHom.id_apply]
    rw [smul_comm c (1 / 2 : ℝ) ((1 + H)ᵀ * δH), smul_comm c (1 / 2 : ℝ) (δHᵀ * (1 + H))]
  cont := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    fun_prop

@[simp, grind =]
theorem greenLagrangeStrainFDeriv_apply (H δH : Matrix (Fin 3) (Fin 3) ℝ) :
    greenLagrangeStrainFDeriv H δH = (1 / 2 : ℝ) • ((1 + H)ᵀ * δH + δHᵀ * (1 + H)) := by
  rfl

private noncomputable def matrixTransposeCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _
  cont := continuous_id.matrix_transpose

/-- Exact Fréchet derivative of the Green–Lagrange strain tensor at an arbitrary displacement
gradient $\boldsymbol{H} \in \mathbb{R}^{3 \times 3}$. -/
theorem hasFDerivAt_greenLagrangeStrain (H : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt greenLagrangeStrain (greenLagrangeStrainFDeriv H) H := by
  have hid : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ X)
      (ContinuousLinearMap.id ℝ (Matrix (Fin 3) (Fin 3) ℝ)) H := hasFDerivAt_id H
  have htr : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ Xᵀ) matrixTransposeCLM H :=
    matrixTransposeCLM.hasFDerivAt
  have hmul := htr.mul' hid
  have hfull := ((hid.add htr).add hmul).const_smul (1 / 2 : ℝ)
  refine hfull.congr_fderiv (ContinuousLinearMap.ext fun δH ↦ ?_)
  change (1 / 2 : ℝ) • ((δH + δHᵀ) + (Hᵀ * δH + δHᵀ * H)) =
    (1 / 2 : ℝ) • ((1 + H)ᵀ * δH + δHᵀ * (1 + H))
  congr 1
  simp only [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, one_mul, mul_one]
  abel

/-- The first variation
$\delta\boldsymbol{E}_u = D\boldsymbol{E}_u(\boldsymbol{H})[\delta\boldsymbol{H}]$ is symmetric for
all $\boldsymbol{H}$ and $\delta\boldsymbol{H}$. -/
theorem greenLagrangeStrainFDeriv_isSymm (H δH : Matrix (Fin 3) (Fin 3) ℝ) :
    (greenLagrangeStrainFDeriv H δH).IsSymm := by
  rw [Matrix.IsSymm, greenLagrangeStrainFDeriv_apply, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, add_comm]

/-! ### 2. 12-Mode 3D Hexahedral EAS Parent-Domain Shape Matrix and Pushforward -/

/-- The $6 \times 12$ Voigt interpolation matrix $\boldsymbol{M}(\boldsymbol{\xi})$ for the 12
internal enhanced assumed strain modes of the 8-node 3D hexahedral element on parent coordinates
$\boldsymbol{\xi} = (\xi_0, \xi_1, \xi_2) \in [-1, 1]^3$ (corresponding to $1$-indexed
$(\xi_1, \xi_2, \xi_3)$ in the source paper). -/
def easModeMatrix (ξ : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 12) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => ξ 1
    | 0, 1 => ξ 2
    | 0, 2 => ξ 1 * ξ 2
    | 1, 3 => ξ 0
    | 1, 4 => ξ 2
    | 1, 5 => ξ 0 * ξ 2
    | 2, 6 => ξ 0
    | 2, 7 => ξ 1
    | 2, 8 => ξ 0 * ξ 1
    | 3, 9 => ξ 2
    | 4, 10 => ξ 1
    | 5, 11 => ξ 0
    | _, _ => 0

/-- Explicit unfolding formula for `easModeMatrix`. -/
theorem easModeMatrix_def (ξ : Fin 3 → ℝ) :
    easModeMatrix ξ = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => ξ 1
      | 0, 1 => ξ 2
      | 0, 2 => ξ 1 * ξ 2
      | 1, 3 => ξ 0
      | 1, 4 => ξ 2
      | 1, 5 => ξ 0 * ξ 2
      | 2, 6 => ξ 0
      | 2, 7 => ξ 1
      | 2, 8 => ξ 0 * ξ 1
      | 3, 9 => ξ 2
      | 4, 10 => ξ 1
      | 5, 11 => ξ 0
      | _, _ => 0 := by
  rfl

/-- The 6-component Voigt enhanced strain vector
$\widetilde{\boldsymbol{E}}_\alpha^{\mathrm{voigt}}(\boldsymbol{\xi}) =
\boldsymbol{M}(\boldsymbol{\xi})\boldsymbol{\alpha}$ in parent coordinates. -/
def easParentStrainVoigt (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) : Fin 6 → ℝ :=
  (easModeMatrix ξ).mulVec α

/-- Explicit unfolding formula for `easParentStrainVoigt`. -/
theorem easParentStrainVoigt_def (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainVoigt ξ α = (easModeMatrix ξ).mulVec α := by
  rfl

@[simp, grind =]
theorem easParentStrainVoigt_zero (ξ : Fin 3 → ℝ) :
    easParentStrainVoigt ξ 0 = 0 := by
  simp [easParentStrainVoigt]

@[simp, grind =]
theorem easParentStrainVoigt_add (ξ : Fin 3 → ℝ) (α β : Fin 12 → ℝ) :
    easParentStrainVoigt ξ (α + β) = easParentStrainVoigt ξ α + easParentStrainVoigt ξ β :=
  Matrix.mulVec_add _ _ _

@[simp, grind =]
theorem easParentStrainVoigt_smul (ξ : Fin 3 → ℝ) (c : ℝ) (α : Fin 12 → ℝ) :
    easParentStrainVoigt ξ (c • α) = c • easParentStrainVoigt ξ α :=
  Matrix.mulVec_smul _ _ _

private lemma sum_univ_twelve {f : Fin 12 → ℝ} :
    ∑ k : Fin 12, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [show (Finset.univ : Finset (Fin 12)) =
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma easParentStrainVoigt_zero_apply (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainVoigt ξ α 0 = α 0 * ξ 1 + α 1 * ξ 2 + α 2 * (ξ 1 * ξ 2) := by
  rw [easParentStrainVoigt, Matrix.mulVec, dotProduct, sum_univ_twelve]
  change ξ 1 * α 0 + ξ 2 * α 1 + (ξ 1 * ξ 2) * α 2 +
    0 * α 3 + 0 * α 4 + 0 * α 5 + 0 * α 6 + 0 * α 7 + 0 * α 8 +
    0 * α 9 + 0 * α 10 + 0 * α 11 = _
  ring

private lemma easParentStrainVoigt_one_apply (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainVoigt ξ α 1 = α 3 * ξ 0 + α 4 * ξ 2 + α 5 * (ξ 0 * ξ 2) := by
  rw [easParentStrainVoigt, Matrix.mulVec, dotProduct, sum_univ_twelve]
  change 0 * α 0 + 0 * α 1 + 0 * α 2 +
    ξ 0 * α 3 + ξ 2 * α 4 + (ξ 0 * ξ 2) * α 5 +
    0 * α 6 + 0 * α 7 + 0 * α 8 + 0 * α 9 + 0 * α 10 + 0 * α 11 = _
  ring

private lemma easParentStrainVoigt_two_apply (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainVoigt ξ α 2 = α 6 * ξ 0 + α 7 * ξ 1 + α 8 * (ξ 0 * ξ 1) := by
  rw [easParentStrainVoigt, Matrix.mulVec, dotProduct, sum_univ_twelve]
  change 0 * α 0 + 0 * α 1 + 0 * α 2 + 0 * α 3 + 0 * α 4 + 0 * α 5 +
    ξ 0 * α 6 + ξ 1 * α 7 + (ξ 0 * ξ 1) * α 8 +
    0 * α 9 + 0 * α 10 + 0 * α 11 = _
  ring

private lemma easParentStrainVoigt_three_apply (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainVoigt ξ α 3 = α 9 * ξ 2 := by
  rw [easParentStrainVoigt, Matrix.mulVec, dotProduct, sum_univ_twelve]
  change 0 * α 0 + 0 * α 1 + 0 * α 2 + 0 * α 3 + 0 * α 4 + 0 * α 5 +
    0 * α 6 + 0 * α 7 + 0 * α 8 + ξ 2 * α 9 + 0 * α 10 + 0 * α 11 = _
  ring

private lemma easParentStrainVoigt_four_apply (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainVoigt ξ α 4 = α 10 * ξ 1 := by
  rw [easParentStrainVoigt, Matrix.mulVec, dotProduct, sum_univ_twelve]
  change 0 * α 0 + 0 * α 1 + 0 * α 2 + 0 * α 3 + 0 * α 4 + 0 * α 5 +
    0 * α 6 + 0 * α 7 + 0 * α 8 + 0 * α 9 + ξ 1 * α 10 + 0 * α 11 = _
  ring

private lemma easParentStrainVoigt_five_apply (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainVoigt ξ α 5 = α 11 * ξ 0 := by
  rw [easParentStrainVoigt, Matrix.mulVec, dotProduct, sum_univ_twelve]
  change 0 * α 0 + 0 * α 1 + 0 * α 2 + 0 * α 3 + 0 * α 4 + 0 * α 5 +
    0 * α 6 + 0 * α 7 + 0 * α 8 + 0 * α 9 + 0 * α 10 + ξ 0 * α 11 = _
  ring

/-- The symmetric $3 \times 3$ enhanced strain tensor
$\widetilde{\boldsymbol{E}}_\alpha(\boldsymbol{\xi})$ in parent coordinates reconstructed from the
Voigt vector `easParentStrainVoigt ξ α` (with engineering shear factors $1/2$ on off-diagonal
components $(1,2)$, $(0,2)$, and $(0,1)$). -/
noncomputable def easParentStrainTensor (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let v := easParentStrainVoigt ξ α
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => v 0
    | 1, 1 => v 1
    | 2, 2 => v 2
    | 1, 2 => v 3 / 2
    | 2, 1 => v 3 / 2
    | 0, 2 => v 4 / 2
    | 2, 0 => v 4 / 2
    | 0, 1 => v 5 / 2
    | 1, 0 => v 5 / 2
    | _, _ => 0

/-- Explicit unfolding formula for `easParentStrainTensor`. -/
theorem easParentStrainTensor_def (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => easParentStrainVoigt ξ α 0
        | 1, 1 => easParentStrainVoigt ξ α 1
        | 2, 2 => easParentStrainVoigt ξ α 2
        | 1, 2 => easParentStrainVoigt ξ α 3 / 2
        | 2, 1 => easParentStrainVoigt ξ α 3 / 2
        | 0, 2 => easParentStrainVoigt ξ α 4 / 2
        | 2, 0 => easParentStrainVoigt ξ α 4 / 2
        | 0, 1 => easParentStrainVoigt ξ α 5 / 2
        | 1, 0 => easParentStrainVoigt ξ α 5 / 2
        | _, _ => 0 := by
  rfl

private lemma easParentStrainTensor_00 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 0 0 = easParentStrainVoigt ξ α 0 := rfl

private lemma easParentStrainTensor_11 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 1 1 = easParentStrainVoigt ξ α 1 := rfl

private lemma easParentStrainTensor_22 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 2 2 = easParentStrainVoigt ξ α 2 := rfl

private lemma easParentStrainTensor_12 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 1 2 = easParentStrainVoigt ξ α 3 / 2 := rfl

private lemma easParentStrainTensor_21 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 2 1 = easParentStrainVoigt ξ α 3 / 2 := rfl

private lemma easParentStrainTensor_02 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 0 2 = easParentStrainVoigt ξ α 4 / 2 := rfl

private lemma easParentStrainTensor_20 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 2 0 = easParentStrainVoigt ξ α 4 / 2 := rfl

private lemma easParentStrainTensor_01 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 0 1 = easParentStrainVoigt ξ α 5 / 2 := rfl

private lemma easParentStrainTensor_10 (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ α 1 0 = easParentStrainVoigt ξ α 5 / 2 := rfl

@[simp, grind =]
theorem easParentStrainTensor_zero (ξ : Fin 3 → ℝ) :
    easParentStrainTensor ξ 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [easParentStrainTensor]

@[simp, grind =]
theorem easParentStrainTensor_add (ξ : Fin 3 → ℝ) (α β : Fin 12 → ℝ) :
    easParentStrainTensor ξ (α + β) = easParentStrainTensor ξ α + easParentStrainTensor ξ β := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [easParentStrainTensor, add_div]

@[simp, grind =]
theorem easParentStrainTensor_smul (ξ : Fin 3 → ℝ) (c : ℝ) (α : Fin 12 → ℝ) :
    easParentStrainTensor ξ (c • α) = c • easParentStrainTensor ξ α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [easParentStrainTensor, mul_div_assoc]

/-- The physical-domain enhanced assumed strain tensor
$\boldsymbol{E}_\alpha = (\overline{J}/J)\overline{\boldsymbol{J}}^{-T}
\widetilde{\boldsymbol{E}}_\alpha(\boldsymbol{\xi})\overline{\boldsymbol{J}}^{-1}$,
pushing forward the parent-domain enhanced strain via the centroidal Jacobian matrix `JBar` and
local Jacobian determinant `J`. -/
noncomputable def easPhysicalStrain (JBar : Matrix (Fin 3) (Fin 3) ℝ) (J : ℝ)
    (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (JBar.det / J) • (JBarᵀ⁻¹ * easParentStrainTensor ξ α * JBar⁻¹)

/-- Explicit unfolding formula for `easPhysicalStrain`. -/
theorem easPhysicalStrain_def (JBar : Matrix (Fin 3) (Fin 3) ℝ) (J : ℝ)
    (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    easPhysicalStrain JBar J ξ α =
      (JBar.det / J) • (JBarᵀ⁻¹ * easParentStrainTensor ξ α * JBar⁻¹) := by
  rfl

@[simp, grind =]
theorem easPhysicalStrain_zero (JBar : Matrix (Fin 3) (Fin 3) ℝ) (J : ℝ) (ξ : Fin 3 → ℝ) :
    easPhysicalStrain JBar J ξ 0 = 0 := by
  simp [easPhysicalStrain]

/-- The parent-domain enhanced strain tensor $\widetilde{\boldsymbol{E}}_\alpha(\boldsymbol{\xi})$
is symmetric for all parent coordinates $\boldsymbol{\xi}$ and internal parameters
$\boldsymbol{\alpha}$. -/
theorem easParentStrainTensor_isSymm (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    (easParentStrainTensor ξ α).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The physical-domain enhanced strain tensor $\boldsymbol{E}_\alpha$ is symmetric for all
centroidal Jacobians `JBar`, local determinants `J`, parent coordinates `ξ`, and mode parameters
`α`. -/
theorem easPhysicalStrain_isSymm (JBar : Matrix (Fin 3) (Fin 3) ℝ) (J : ℝ)
    (ξ : Fin 3 → ℝ) (α : Fin 12 → ℝ) :
    (easPhysicalStrain JBar J ξ α).IsSymm := by
  rw [Matrix.IsSymm, easPhysicalStrain, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, (easParentStrainTensor_isSymm ξ α).eq, Matrix.transpose_nonsing_inv,
    Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Additivity of the physical EAS strain tensor with respect to the 12 internal mode parameters
$\boldsymbol{\alpha}$. -/
@[simp, grind =]
theorem easPhysicalStrain_add (JBar : Matrix (Fin 3) (Fin 3) ℝ) (J : ℝ) (ξ : Fin 3 → ℝ)
    (α β : Fin 12 → ℝ) :
    easPhysicalStrain JBar J ξ (α + β) =
      easPhysicalStrain JBar J ξ α + easPhysicalStrain JBar J ξ β := by
  simp [easPhysicalStrain, mul_add, add_mul, smul_add]

/-- Scalar homogeneity of the physical EAS strain tensor with respect to the 12 internal mode
parameters $\boldsymbol{\alpha}$. -/
@[simp, grind =]
theorem easPhysicalStrain_smul (JBar : Matrix (Fin 3) (Fin 3) ℝ) (J : ℝ) (ξ : Fin 3 → ℝ)
    (c : ℝ) (α : Fin 12 → ℝ) :
    easPhysicalStrain JBar J ξ (c • α) = c • easPhysicalStrain JBar J ξ α := by
  simp only [easPhysicalStrain, easParentStrainTensor_smul, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_comm (JBar.det / J) c _

private lemma bilinear_mode_zero_of_cube {a b c : ℝ}
    (h10 : a * 1 + b * 0 + c * (1 * 0) = 0)
    (h01 : a * 0 + b * 1 + c * (0 * 1) = 0)
    (h11 : a * 1 + b * 1 + c * (1 * 1) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Full column rank / linear independence of the 12 hexahedral EAS modes on the parent cube
$[-1, 1]^3$: if two internal parameter vectors
$\boldsymbol{\alpha}, \boldsymbol{\beta} \in \mathbb{R}^{12}$ induce the same Voigt enhanced strain
field throughout $[-1, 1]^3$, then $\boldsymbol{\alpha} = \boldsymbol{\beta}$. -/
theorem easParentStrainVoigt_injective_on_cube {α β : Fin 12 → ℝ}
    (h : ∀ ξ : Fin 3 → ℝ, (∀ k : Fin 3, ξ k ∈ Set.Icc (-1 : ℝ) 1) →
      easParentStrainVoigt ξ α = easParentStrainVoigt ξ β) :
    α = β := by
  set δ := α - β
  have hδ : ∀ ξ : Fin 3 → ℝ, (∀ k : Fin 3, ξ k ∈ Set.Icc (-1 : ℝ) 1) →
      easParentStrainVoigt ξ δ = 0 := by
    intro ξ hξ
    change easParentStrainVoigt ξ (α + -β) = 0
    rw [easParentStrainVoigt_add, show -β = (-1 : ℝ) • β by simp, easParentStrainVoigt_smul,
      h ξ hξ]
    simp
  have hmem (x y z : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) (hz : -1 ≤ z ∧ z ≤ 1) :
      ∀ k : Fin 3, (![x, y, z] : Fin 3 → ℝ) k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    fin_cases k <;> simpa [Set.mem_Icc]
  have hp100 := hδ ![1, 0, 0] (hmem 1 0 0 (by norm_num) (by norm_num) (by norm_num))
  have hp010 := hδ ![0, 1, 0] (hmem 0 1 0 (by norm_num) (by norm_num) (by norm_num))
  have hp001 := hδ ![0, 0, 1] (hmem 0 0 1 (by norm_num) (by norm_num) (by norm_num))
  have hp011 := hδ ![0, 1, 1] (hmem 0 1 1 (by norm_num) (by norm_num) (by norm_num))
  have hp101 := hδ ![1, 0, 1] (hmem 1 0 1 (by norm_num) (by norm_num) (by norm_num))
  have hp110 := hδ ![1, 1, 0] (hmem 1 1 0 (by norm_num) (by norm_num) (by norm_num))
  have hrow0 := bilinear_mode_zero_of_cube
    (by simpa [easParentStrainVoigt_zero_apply] using congrFun hp010 0)
    (by simpa [easParentStrainVoigt_zero_apply] using congrFun hp001 0)
    (by simpa [easParentStrainVoigt_zero_apply] using congrFun hp011 0)
  have hrow1 := bilinear_mode_zero_of_cube
    (by simpa [easParentStrainVoigt_one_apply] using congrFun hp100 1)
    (by simpa [easParentStrainVoigt_one_apply] using congrFun hp001 1)
    (by simpa [easParentStrainVoigt_one_apply] using congrFun hp101 1)
  have hrow2 := bilinear_mode_zero_of_cube
    (by simpa [easParentStrainVoigt_two_apply] using congrFun hp100 2)
    (by simpa [easParentStrainVoigt_two_apply] using congrFun hp010 2)
    (by simpa [easParentStrainVoigt_two_apply] using congrFun hp110 2)
  have h9 : δ 9 = 0 := by simpa [easParentStrainVoigt_three_apply] using congrFun hp001 3
  have h10 : δ 10 = 0 := by simpa [easParentStrainVoigt_four_apply] using congrFun hp010 4
  have h11 : δ 11 = 0 := by simpa [easParentStrainVoigt_five_apply] using congrFun hp100 5
  ext k
  suffices δ k = 0 from sub_eq_zero.mp this
  fin_cases k
  · exact hrow0.1
  · exact hrow0.2.1
  · exact hrow0.2.2
  · exact hrow1.1
  · exact hrow1.2.1
  · exact hrow1.2.2
  · exact hrow2.1
  · exact hrow2.2.1
  · exact hrow2.2.2
  · exact h9
  · exact h10
  · exact h11

/-! ### 3. Simo–Rifai / Andelfinger–Ramm Patch Test Theorem and Sharpness -/

private lemma vec3_two (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl

private lemma integral_id_symm_unit : ∫ x in (-1 : ℝ)..1, x = 0 := by
  rw [integral_id]
  norm_num

private lemma integral_const_unit (c : ℝ) : ∫ _ in (-1 : ℝ)..1, c = 2 * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_affine_unit (a b : ℝ) :
    (∫ x in (-1 : ℝ)..1, (a + b * x)) = 2 * a := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ b * x) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint, integral_const_unit,
    intervalIntegral.integral_const_mul, integral_id_symm_unit]
  ring

private lemma integral_voigt_0_inner (α : Fin 12 → ℝ) (ξ₀ ξ₁ : ℝ) :
    (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 0) = (2 * α 0) * ξ₁ := by
  have hr : (fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 0) =
      fun ξ₂ : ℝ ↦ α 0 * ξ₁ + (α 1 + α 2 * ξ₁) * ξ₂ := by
    ext ξ₂
    rw [easParentStrainVoigt_zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero, vec3_two]
    ring
  rw [hr, integral_affine_unit]
  ring

private lemma integral_voigt_1_inner (α : Fin 12 → ℝ) (ξ₀ ξ₁ : ℝ) :
    (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 1) = (2 * α 3) * ξ₀ := by
  have hr : (fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 1) =
      fun ξ₂ : ℝ ↦ α 3 * ξ₀ + (α 4 + α 5 * ξ₀) * ξ₂ := by
    ext ξ₂
    rw [easParentStrainVoigt_one_apply, Matrix.cons_val_zero, vec3_two]
    ring
  rw [hr, integral_affine_unit]
  ring

private lemma integral_voigt_2_inner (α : Fin 12 → ℝ) (ξ₀ ξ₁ : ℝ) :
    (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 2) =
      2 * α 6 * ξ₀ + (2 * α 7 + 2 * α 8 * ξ₀) * ξ₁ := by
  have hr : (fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 2) =
      fun _ ↦ α 6 * ξ₀ + α 7 * ξ₁ + α 8 * (ξ₀ * ξ₁) := by
    ext ξ₂
    rw [easParentStrainVoigt_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  rw [hr, integral_const_unit]
  ring

private lemma integral_voigt_3_inner (α : Fin 12 → ℝ) (ξ₀ ξ₁ : ℝ) :
    (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3) = 0 := by
  have hr : (fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3) = fun ξ₂ ↦ α 9 * ξ₂ := by
    ext ξ₂
    rw [easParentStrainVoigt_three_apply, vec3_two]
  rw [hr, intervalIntegral.integral_const_mul, integral_id_symm_unit, mul_zero]

private lemma integral_voigt_4_inner (α : Fin 12 → ℝ) (ξ₀ ξ₁ : ℝ) :
    (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4) = (2 * α 10) * ξ₁ := by
  have hr : (fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4) = fun _ ↦ α 10 * ξ₁ := by
    ext ξ₂
    rw [easParentStrainVoigt_four_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hr, integral_const_unit]
  ring

private lemma integral_voigt_5_inner (α : Fin 12 → ℝ) (ξ₀ ξ₁ : ℝ) :
    (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5) = (2 * α 11) * ξ₀ := by
  have hr : (fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5) = fun _ ↦ α 11 * ξ₀ := by
    ext ξ₂
    rw [easParentStrainVoigt_five_apply, Matrix.cons_val_zero]
  rw [hr, integral_const_unit]
  ring

/-- Every component of the parent-domain Voigt enhanced strain vector
$\widetilde{\boldsymbol{E}}_\alpha^{\mathrm{voigt}}(\boldsymbol{\xi})$ integrates to zero over the
reference cube $[-1, 1]^3$. -/
theorem integral_easParentStrainVoigt_cube (α : Fin 12 → ℝ) (i : Fin 6) :
    (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α i) = 0 := by
  fin_cases i
  · change (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 0) = 0
    simp_rw [integral_voigt_0_inner]
    have h₁ : (∫ ξ₁ in (-1 : ℝ)..1, 2 * α 0 * ξ₁) = 0 := by
      rw [intervalIntegral.integral_const_mul, integral_id_symm_unit, mul_zero]
    simp_rw [h₁, intervalIntegral.integral_zero]
  · change (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 1) = 0
    simp_rw [integral_voigt_1_inner, integral_const_unit]
    have hr : (fun ξ₀ : ℝ ↦ 2 * (2 * α 3 * ξ₀)) = fun ξ₀ : ℝ ↦ (4 * α 3) * ξ₀ := by
      ext ξ₀; ring
    rw [hr, intervalIntegral.integral_const_mul, integral_id_symm_unit, mul_zero]
  · change (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 2) = 0
    simp_rw [integral_voigt_2_inner, integral_affine_unit]
    have hr : (fun ξ₀ : ℝ ↦ 2 * (2 * α 6 * ξ₀)) = fun ξ₀ : ℝ ↦ (4 * α 6) * ξ₀ := by
      ext ξ₀; ring
    rw [hr, intervalIntegral.integral_const_mul, integral_id_symm_unit, mul_zero]
  · change (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3) = 0
    simp_rw [integral_voigt_3_inner, intervalIntegral.integral_zero]
  · change (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4) = 0
    simp_rw [integral_voigt_4_inner]
    have h₁ : (∫ ξ₁ in (-1 : ℝ)..1, 2 * α 10 * ξ₁) = 0 := by
      rw [intervalIntegral.integral_const_mul, integral_id_symm_unit, mul_zero]
    simp_rw [h₁, intervalIntegral.integral_zero]
  · change (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5) = 0
    simp_rw [integral_voigt_5_inner, integral_const_unit]
    have hr : (fun ξ₀ : ℝ ↦ 2 * (2 * α 11 * ξ₀)) = fun ξ₀ : ℝ ↦ (4 * α 11) * ξ₀ := by
      ext ξ₀; ring
    rw [hr, intervalIntegral.integral_const_mul, integral_id_symm_unit, mul_zero]

/-- Every matrix entry of the parent-domain enhanced strain tensor
$\widetilde{\boldsymbol{E}}_\alpha(\boldsymbol{\xi})$ integrates to zero over $[-1, 1]^3$. -/
theorem integral_easParentStrainTensor_cube (α : Fin 12 → ℝ) (i j : Fin 3) :
    (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α i j) = 0 := by
  have hdiv (k : Fin 6) :
      (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
        easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α k / 2) = 0 := by
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const,
      integral_easParentStrainVoigt_cube, zero_mul]
  fin_cases i <;> fin_cases j
  · exact integral_easParentStrainVoigt_cube α 0
  · exact hdiv 5
  · exact hdiv 4
  · exact hdiv 5
  · exact integral_easParentStrainVoigt_cube α 1
  · exact hdiv 3
  · exact hdiv 4
  · exact hdiv 3
  · exact integral_easParentStrainVoigt_cube α 2

private lemma easParentStrainTensor_inner_integral_affine (α : Fin 12 → ℝ) (j i : Fin 3)
    (ξ₀ : ℝ) :
    ∃ a b : ℝ, ∀ ξ₁ : ℝ,
      (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i) = a + b * ξ₁ := by
  fin_cases j <;> fin_cases i
  · refine ⟨0, 2 * α 0, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 0) = _
    rw [integral_voigt_0_inner]; ring
  · refine ⟨α 11 * ξ₀, 0, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [integral_voigt_5_inner]; ring
  · refine ⟨0, α 10, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [integral_voigt_4_inner]; ring
  · refine ⟨α 11 * ξ₀, 0, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [integral_voigt_5_inner]; ring
  · refine ⟨2 * α 3 * ξ₀, 0, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 1) = _
    rw [integral_voigt_1_inner]; ring
  · refine ⟨0, 0, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [integral_voigt_3_inner]; ring
  · refine ⟨0, α 10, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [integral_voigt_4_inner]; ring
  · refine ⟨0, 0, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [integral_voigt_3_inner]; ring
  · refine ⟨2 * α 6 * ξ₀, 2 * α 7 + 2 * α 8 * ξ₀, fun ξ₁ ↦ ?_⟩
    change (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 2) = _
    rw [integral_voigt_2_inner]

private lemma easParentStrainTensor_mid_integral_linear (α : Fin 12 → ℝ) (j i : Fin 3) :
    ∃ c : ℝ, ∀ ξ₀ : ℝ,
      (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
        easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i) = c * ξ₀ := by
  fin_cases j <;> fin_cases i
  · refine ⟨0, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 0) = _
    simp_rw [integral_voigt_0_inner]
    rw [intervalIntegral.integral_const_mul, integral_id_symm_unit]; ring
  · refine ⟨2 * α 11, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_voigt_5_inner]
    rw [integral_const_unit]; ring
  · refine ⟨0, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_voigt_4_inner]
    rw [intervalIntegral.integral_const_mul, integral_id_symm_unit]; ring
  · refine ⟨2 * α 11, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_voigt_5_inner]
    rw [integral_const_unit]; ring
  · refine ⟨4 * α 3, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 1) = _
    simp_rw [integral_voigt_1_inner]
    rw [integral_const_unit]; ring
  · refine ⟨0, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_voigt_3_inner, zero_mul,
      intervalIntegral.integral_zero, zero_mul]
  · refine ⟨0, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_voigt_4_inner]
    rw [intervalIntegral.integral_const_mul, integral_id_symm_unit]; ring
  · refine ⟨0, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3 / 2) = _
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_voigt_3_inner, zero_mul,
      intervalIntegral.integral_zero, zero_mul]
  · refine ⟨4 * α 6, fun ξ₀ ↦ ?_⟩
    change (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 2) = _
    simp_rw [integral_voigt_2_inner, integral_affine_unit]; ring

private lemma intervalIntegrable_finset_sum_apply {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume (-1) 1) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) MeasureTheory.volume (-1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Simo–Rifai / Andelfinger–Ramm Patch Test Theorem**: for any constant second Piola–Kirchhoff
stress tensor $\boldsymbol{S}_0$, any centroidal Jacobian matrix $\overline{\boldsymbol{J}}$, any
Jacobian determinant field $J(\boldsymbol{\xi})$ that is non-zero everywhere on $[-1, 1]^3$, and
any internal EAS mode vector $\boldsymbol{\alpha} \in \mathbb{R}^{12}$, the physical-domain
internal virtual work of the enhanced strain over the element vanishes identically:
$$\int_{-1}^1 \int_{-1}^1 \int_{-1}^1
  \mathrm{tr}\!\bigl(\boldsymbol{S}_0^T \boldsymbol{E}_\alpha(\boldsymbol{\xi})\bigr)\,
  J(\boldsymbol{\xi})\,\mathrm{d}\xi_3\,\mathrm{d}\xi_2\,\mathrm{d}\xi_1 = 0.$$ -/
theorem eas_patch_test_orthogonality (S₀ JBar : Matrix (Fin 3) (Fin 3) ℝ)
    (J : (Fin 3 → ℝ) → ℝ)
    (hJ : ∀ ξ₀ ∈ Set.Icc (-1 : ℝ) 1, ∀ ξ₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ ξ₂ ∈ Set.Icc (-1 : ℝ) 1,
      J ![ξ₀, ξ₁, ξ₂] ≠ 0)
    (α : Fin 12 → ℝ) :
    (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      Matrix.trace (S₀ᵀ * easPhysicalStrain JBar (J ![ξ₀, ξ₁, ξ₂]) ![ξ₀, ξ₁, ξ₂] α) *
        J ![ξ₀, ξ₁, ξ₂]) = 0 := by
  set B : Matrix (Fin 3) (Fin 3) ℝ := JBar⁻¹ * S₀ᵀ * JBarᵀ⁻¹
  set M : Matrix (Fin 3) (Fin 3) ℝ := JBar.det • B
  have hpoint : ∀ ξ₀ ∈ Set.uIcc (-1 : ℝ) 1, ∀ ξ₁ ∈ Set.uIcc (-1 : ℝ) 1,
      ∀ ξ₂ ∈ Set.uIcc (-1 : ℝ) 1,
      Matrix.trace (S₀ᵀ * easPhysicalStrain JBar (J ![ξ₀, ξ₁, ξ₂]) ![ξ₀, ξ₁, ξ₂] α) *
        J ![ξ₀, ξ₁, ξ₂] =
      ∑ i : Fin 3, ∑ j : Fin 3, M i j * easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i := by
    have huIcc : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 :=
      Set.uIcc_of_le (by norm_num)
    rw [huIcc]
    intro ξ₀ hξ₀ ξ₁ hξ₁ ξ₂ hξ₂
    have hne := hJ ξ₀ hξ₀ ξ₁ hξ₁ ξ₂ hξ₂
    rw [easPhysicalStrain, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_right_comm,
      div_mul_cancel₀ _ hne]
    have hcyc :
        (S₀ᵀ * (JBarᵀ⁻¹ * easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α * JBar⁻¹)).trace =
          (B * easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α).trace := by
      calc (S₀ᵀ * (JBarᵀ⁻¹ * easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α * JBar⁻¹)).trace
          = ((S₀ᵀ * JBarᵀ⁻¹) * easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α * JBar⁻¹).trace := by
            simp only [Matrix.mul_assoc]
        _ = (B * easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α).trace := by
            rw [Matrix.trace_mul_cycle (S₀ᵀ * JBarᵀ⁻¹)
              (easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α) JBar⁻¹]
            simp only [B, Matrix.mul_assoc]
    rw [hcyc, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul]
    change (M * easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hint_term (i j : Fin 3) (ξ₀ ξ₁ : ℝ) :
      IntervalIntegrable (fun ξ₂ : ℝ ↦ easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i)
        MeasureTheory.volume (-1) 1 := by
    have hcont : Continuous fun ξ₂ : ℝ ↦ easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i := by
      fin_cases j <;> fin_cases i
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 0
        simp_rw [easParentStrainVoigt_zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          vec3_two]; fun_prop
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5 / 2
        simp_rw [easParentStrainVoigt_five_apply, Matrix.cons_val_zero]; fun_prop
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4 / 2
        simp_rw [easParentStrainVoigt_four_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        fun_prop
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 5 / 2
        simp_rw [easParentStrainVoigt_five_apply, Matrix.cons_val_zero]; fun_prop
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 1
        simp_rw [easParentStrainVoigt_one_apply, Matrix.cons_val_zero, vec3_two]; fun_prop
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3 / 2
        simp_rw [easParentStrainVoigt_three_apply, vec3_two]; fun_prop
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 4 / 2
        simp_rw [easParentStrainVoigt_four_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        fun_prop
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 3 / 2
        simp_rw [easParentStrainVoigt_three_apply, vec3_two]; fun_prop
      · change Continuous fun ξ₂ : ℝ ↦ easParentStrainVoigt ![ξ₀, ξ₁, ξ₂] α 2
        simp_rw [easParentStrainVoigt_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero]; fun_prop
    exact hcont.intervalIntegrable _ _
  have hinner (ξ₀ : ℝ) (hξ₀ : ξ₀ ∈ Set.uIcc (-1 : ℝ) 1)
      (ξ₁ : ℝ) (hξ₁ : ξ₁ ∈ Set.uIcc (-1 : ℝ) 1) :
      (∫ ξ₂ in (-1 : ℝ)..1,
        Matrix.trace (S₀ᵀ * easPhysicalStrain JBar (J ![ξ₀, ξ₁, ξ₂]) ![ξ₀, ξ₁, ξ₂] α) *
          J ![ξ₀, ξ₁, ξ₂]) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        M i j * (∫ ξ₂ in (-1 : ℝ)..1, easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i) := by
    rw [intervalIntegral.integral_congr fun ξ₂ hξ₂ ↦ hpoint ξ₀ hξ₀ ξ₁ hξ₁ ξ₂ hξ₂,
      intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
      · exact fun j _ ↦ (hint_term i j ξ₀ ξ₁).const_mul _
    · exact fun i _ ↦ intervalIntegrable_finset_sum_apply _ fun j _ ↦
        (hint_term i j ξ₀ ξ₁).const_mul _
  have hint_mid (i j : Fin 3) (ξ₀ : ℝ) :
      IntervalIntegrable
        (fun ξ₁ : ℝ ↦ ∫ ξ₂ in (-1 : ℝ)..1, easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i)
        MeasureTheory.volume (-1) 1 := by
    obtain ⟨a, b, hab⟩ := easParentStrainTensor_inner_integral_affine α j i ξ₀
    simp_rw [hab]
    exact (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hmid (ξ₀ : ℝ) (hξ₀ : ξ₀ ∈ Set.uIcc (-1 : ℝ) 1) :
      (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
        Matrix.trace (S₀ᵀ * easPhysicalStrain JBar (J ![ξ₀, ξ₁, ξ₂]) ![ξ₀, ξ₁, ξ₂] α) *
          J ![ξ₀, ξ₁, ξ₂]) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        M i j * (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
          easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i) := by
    rw [intervalIntegral.integral_congr fun ξ₁ hξ₁ ↦ hinner ξ₀ hξ₀ ξ₁ hξ₁,
      intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
      · exact fun j _ ↦ (hint_mid i j ξ₀).const_mul _
    · exact fun i _ ↦ intervalIntegrable_finset_sum_apply _ fun j _ ↦
        (hint_mid i j ξ₀).const_mul _
  have hint_outer (i j : Fin 3) :
      IntervalIntegrable
        (fun ξ₀ : ℝ ↦ ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
          easParentStrainTensor ![ξ₀, ξ₁, ξ₂] α j i)
        MeasureTheory.volume (-1) 1 := by
    obtain ⟨c, hc⟩ := easParentStrainTensor_mid_integral_linear α j i
    simp_rw [hc]
    exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr hmid, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_easParentStrainTensor_cube, mul_zero]
    · exact fun j _ ↦ (hint_outer i j).const_mul _
  · exact fun i _ ↦ intervalIntegrable_finset_sum_apply _ fun j _ ↦
      (hint_outer i j).const_mul _

/-- Strict positivity on $[-1, 1]^3$ of the non-uniform benchmark Jacobian determinant field
$J(\boldsymbol{\xi}) = 1 + \tfrac{1}{2}\xi_1$ used to prove necessity of the $\overline{J}/J$
scaling in `easPhysicalStrain`. -/
theorem nonUniformJacobian_pos {ξ : Fin 3 → ℝ}
    (hξ : ∀ k : Fin 3, ξ k ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 + (1 / 2 : ℝ) * ξ 1 := by
  have h1 := (Set.mem_Icc.mp (hξ 1)).1
  linarith

/-- **Sharpness / necessity of the $\overline{J}/J$ scaling in the EAS pushforward**: if the
$\overline{J}/J$ factor is omitted on a distorted element with strictly positive Jacobian
determinant $J(\boldsymbol{\xi}) = 1 + \tfrac{1}{2}\xi_1$ on $[-1, 1]^3$, then for the constant
uniaxial stress $\boldsymbol{S}_0 = \boldsymbol{e}_0 \otimes \boldsymbol{e}_0$
(`Matrix.single 0 0 1`) and the first EAS mode $\boldsymbol{\alpha} = \boldsymbol{e}_0$
(`Pi.single 0 1`), the element virtual work equals $4/3 \neq 0$, violating the constant-stress
patch test. -/
theorem eas_unscaled_patch_test_failure :
    (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      Matrix.trace ((Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ))ᵀ *
        easParentStrainTensor ![ξ₀, ξ₁, ξ₂] (Pi.single 0 1)) *
        (1 + (1 / 2 : ℝ) * ξ₁)) = 4 / 3 := by
  have htrace (ξ₀ ξ₁ ξ₂ : ℝ) :
      Matrix.trace ((Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ))ᵀ *
        easParentStrainTensor ![ξ₀, ξ₁, ξ₂] (Pi.single 0 1)) *
        (1 + (1 / 2 : ℝ) * ξ₁) = ξ₁ + (1 / 2 : ℝ) * ξ₁ ^ 2 := by
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.single]
    dsimp
    rw [easParentStrainTensor_00, easParentStrainVoigt_zero_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, vec3_two]
    have h0 : (Pi.single (M := fun _ : Fin 12 ↦ ℝ) 0 1) 0 = 1 := Pi.single_eq_same 0 1
    have h1 : (Pi.single (M := fun _ : Fin 12 ↦ ℝ) 0 1) 1 = 0 :=
      Pi.single_eq_of_ne (by decide : (1 : Fin 12) ≠ 0) 1
    have h2 : (Pi.single (M := fun _ : Fin 12 ↦ ℝ) 0 1) 2 = 0 :=
      Pi.single_eq_of_ne (by decide : (2 : Fin 12) ≠ 0) 1
    rw [h0, h1, h2]
    ring
  simp_rw [htrace, integral_const_unit]
  have h₁ : (∫ ξ₁ in (-1 : ℝ)..1, 2 * (ξ₁ + (1 / 2 : ℝ) * ξ₁ ^ 2)) = 2 / 3 := by
    have hr : (fun ξ₁ : ℝ ↦ 2 * (ξ₁ + (1 / 2 : ℝ) * ξ₁ ^ 2)) =
        fun ξ₁ : ℝ ↦ 2 * ξ₁ + ξ₁ ^ 2 := by ext ξ₁; ring
    have hint1 : IntervalIntegrable (fun ξ₁ : ℝ ↦ 2 * ξ₁) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun ξ₁ : ℝ ↦ ξ₁ ^ 2) MeasureTheory.volume (-1) 1 :=
      (continuous_id.pow 2).intervalIntegrable _ _
    rw [hr, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, integral_id_symm_unit, integral_pow]
    norm_num
  rw [h₁]
  norm_num

/-- Corollary of `eas_unscaled_patch_test_failure`: omitting $\overline{J}/J$ produces a strictly
nonzero residual on the constant-stress patch test. -/
theorem eas_unscaled_patch_test_ne_zero :
    (∫ ξ₀ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
      Matrix.trace ((Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ))ᵀ *
        easParentStrainTensor ![ξ₀, ξ₁, ξ₂] (Pi.single 0 1)) *
        (1 + (1 / 2 : ℝ) * ξ₁)) ≠ 0 := by
  rw [eas_unscaled_patch_test_failure]
  norm_num

/-! ### 4. Weak-Form Virtual Work and Block Newton Static Condensation -/

/-- The internal virtual work density per unit undeformed volume
$\boldsymbol{S} : (\delta\boldsymbol{E}_u + \delta\boldsymbol{E}_\alpha) =
\mathrm{tr}(\boldsymbol{S}^T(\delta\boldsymbol{E}_u + \delta\boldsymbol{E}_\alpha))$
in the reference configuration $\Omega_0$. -/
def internalVirtualWorkIntegrand (S δEu δEα : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Matrix.trace (Sᵀ * (δEu + δEα))

/-- Explicit unfolding formula for `internalVirtualWorkIntegrand`. -/
theorem internalVirtualWorkIntegrand_def (S δEu δEα : Matrix (Fin 3) (Fin 3) ℝ) :
    internalVirtualWorkIntegrand S δEu δEα = Matrix.trace (Sᵀ * (δEu + δEα)) := by
  rfl

/-- The nominal (first Piola–Kirchhoff) boundary traction vector
$\overline{\boldsymbol{T}} = \boldsymbol{F}\boldsymbol{S}\boldsymbol{N}$ on $\partial\Omega_0$,
where $\boldsymbol{F}$ is the deformation gradient, $\boldsymbol{S}$ is the second Piola–Kirchhoff
stress, and $\boldsymbol{N}$ is the unit outward normal to $\partial\Omega_0$. -/
def piolaTraction (F S : Matrix (Fin 3) (Fin 3) ℝ) (N : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (F * S).mulVec N

/-- Explicit unfolding formula for `piolaTraction`. -/
theorem piolaTraction_def (F S : Matrix (Fin 3) (Fin 3) ℝ) (N : Fin 3 → ℝ) :
    piolaTraction F S N = (F * S).mulVec N := by
  rfl

@[simp, grind =]
theorem piolaTraction_zero_right (F S : Matrix (Fin 3) (Fin 3) ℝ) :
    piolaTraction F S 0 = 0 := by
  simp [piolaTraction]

/-- Additive splitting of the internal virtual work integrand into compatible displacement virtual
work $\boldsymbol{S} : \delta\boldsymbol{E}_u$ and enhanced virtual work
$\boldsymbol{S} : \delta\boldsymbol{E}_\alpha$. -/
@[simp, grind =]
theorem internalVirtualWorkIntegrand_eq_add (S δEu δEα : Matrix (Fin 3) (Fin 3) ℝ) :
    internalVirtualWorkIntegrand S δEu δEα =
      Matrix.trace (Sᵀ * δEu) + Matrix.trace (Sᵀ * δEα) := by
  rw [internalVirtualWorkIntegrand, mul_add, Matrix.trace_add]

/-- The statically condensed (Schur-complement) displacement tangent stiffness matrix
$\boldsymbol{K}_{\mathrm{cond}} = \boldsymbol{K}_{uu} -
\boldsymbol{K}_{u\alpha}\boldsymbol{K}_{\alpha\alpha}^{-1}\boldsymbol{K}_{\alpha u}$
obtained by eliminating the $m$ element-local EAS degrees of freedom from the coupled
$(n + m) \times (n + m)$ Newton tangent system (specializing to $n = 24$, $m = 12$ for the 8-node
hexahedron). -/
noncomputable def condensedTangent {n m : ℕ}
    (Kuu : Matrix (Fin n) (Fin n) ℝ) (Kuα : Matrix (Fin n) (Fin m) ℝ)
    (Kαu : Matrix (Fin m) (Fin n) ℝ) (Kαα : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Kuu - Kuα * Kαα⁻¹ * Kαu

/-- Explicit unfolding formula for `condensedTangent`. -/
theorem condensedTangent_def {n m : ℕ}
    (Kuu : Matrix (Fin n) (Fin n) ℝ) (Kuα : Matrix (Fin n) (Fin m) ℝ)
    (Kαu : Matrix (Fin m) (Fin n) ℝ) (Kαα : Matrix (Fin m) (Fin m) ℝ) :
    condensedTangent Kuu Kuα Kαu Kαα = Kuu - Kuα * Kαα⁻¹ * Kαu := by
  rfl

/-- **Exact static condensation of the $2 \times 2$ block Newton system**: whenever the internal
EAS tangent block $\boldsymbol{K}_{\alpha\alpha}$ has invertible determinant, a pair
$(\Delta\boldsymbol{u}, \Delta\boldsymbol{\alpha})$ solves the coupled linearized weak-form system
$\boldsymbol{K}_{uu}\Delta\boldsymbol{u} +
\boldsymbol{K}_{u\alpha}\Delta\boldsymbol{\alpha} = \boldsymbol{R}_u$ and
$\boldsymbol{K}_{\alpha u}\Delta\boldsymbol{u} +
\boldsymbol{K}_{\alpha\alpha}\Delta\boldsymbol{\alpha} = \boldsymbol{R}_\alpha$
if and only if $\Delta\boldsymbol{u}$ solves the condensed displacement system with effective
residual
$\boldsymbol{R}_u - \boldsymbol{K}_{u\alpha}\boldsymbol{K}_{\alpha\alpha}^{-1}\boldsymbol{R}_\alpha$
and local recovery $\Delta\boldsymbol{\alpha} = \boldsymbol{K}_{\alpha\alpha}^{-1}
(\boldsymbol{R}_\alpha - \boldsymbol{K}_{\alpha u}\Delta\boldsymbol{u})$. -/
theorem blockNewton_static_condensation {n m : ℕ}
    (Kuu : Matrix (Fin n) (Fin n) ℝ) (Kuα : Matrix (Fin n) (Fin m) ℝ)
    (Kαu : Matrix (Fin m) (Fin n) ℝ) (Kαα : Matrix (Fin m) (Fin m) ℝ)
    (hKαα : IsUnit Kαα.det)
    (Δu Ru : Fin n → ℝ) (Δα Rα : Fin m → ℝ) :
    (Kuu.mulVec Δu + Kuα.mulVec Δα = Ru ∧ Kαu.mulVec Δu + Kαα.mulVec Δα = Rα) ↔
      (condensedTangent Kuu Kuα Kαu Kαα).mulVec Δu = Ru - Kuα.mulVec (Kαα⁻¹.mulVec Rα) ∧
        Δα = Kαα⁻¹.mulVec (Rα - Kαu.mulVec Δu) := by
  have hinv_left : Kαα⁻¹ * Kαα = 1 := Matrix.nonsing_inv_mul Kαα hKαα
  have hinv_right : Kαα * Kαα⁻¹ = 1 := Matrix.mul_nonsing_inv Kαα hKαα
  constructor
  · rintro ⟨hu, hα⟩
    have hΔα : Δα = Kαα⁻¹.mulVec (Rα - Kαu.mulVec Δu) := by
      have hsub : Kαα.mulVec Δα = Rα - Kαu.mulVec Δu := eq_sub_of_add_eq' hα
      calc Δα = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec Δα := (Matrix.one_mulVec Δα).symm
        _ = (Kαα⁻¹ * Kαα).mulVec Δα := by rw [hinv_left]
        _ = Kαα⁻¹.mulVec (Kαα.mulVec Δα) := (Matrix.mulVec_mulVec Δα Kαα⁻¹ Kαα).symm
        _ = Kαα⁻¹.mulVec (Rα - Kαu.mulVec Δu) := by rw [hsub]
    refine ⟨?_, hΔα⟩
    have htriple :
        (Kuα * Kαα⁻¹ * Kαu).mulVec Δu = Kuα.mulVec (Kαα⁻¹.mulVec (Kαu.mulVec Δu)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [condensedTangent, Matrix.sub_mulVec, htriple]
    rw [hΔα, Matrix.mulVec_sub, Matrix.mulVec_sub] at hu
    calc Kuu.mulVec Δu - Kuα.mulVec (Kαα⁻¹.mulVec (Kαu.mulVec Δu))
        = (Kuu.mulVec Δu + (Kuα.mulVec (Kαα⁻¹.mulVec Rα) -
            Kuα.mulVec (Kαα⁻¹.mulVec (Kαu.mulVec Δu)))) -
            Kuα.mulVec (Kαα⁻¹.mulVec Rα) := by abel
      _ = Ru - Kuα.mulVec (Kαα⁻¹.mulVec Rα) := by rw [hu]
  · rintro ⟨hcond, hΔα⟩
    have hα : Kαu.mulVec Δu + Kαα.mulVec Δα = Rα := by
      rw [hΔα, Matrix.mulVec_mulVec, hinv_right, Matrix.one_mulVec, add_sub_cancel]
    refine ⟨?_, hα⟩
    have htriple :
        (Kuα * Kαα⁻¹ * Kαu).mulVec Δu = Kuα.mulVec (Kαα⁻¹.mulVec (Kαu.mulVec Δu)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [condensedTangent, Matrix.sub_mulVec, htriple] at hcond
    rw [hΔα, Matrix.mulVec_sub, Matrix.mulVec_sub]
    calc Kuu.mulVec Δu + (Kuα.mulVec (Kαα⁻¹.mulVec Rα) -
            Kuα.mulVec (Kαα⁻¹.mulVec (Kαu.mulVec Δu)))
        = (Kuu.mulVec Δu - Kuα.mulVec (Kαα⁻¹.mulVec (Kαu.mulVec Δu))) +
            Kuα.mulVec (Kαα⁻¹.mulVec Rα) := by abel
      _ = (Ru - Kuα.mulVec (Kαα⁻¹.mulVec Rα)) + Kuα.mulVec (Kαα⁻¹.mulVec Rα) := by rw [hcond]
      _ = Ru := sub_add_cancel _ _

/-- Symmetry preservation of static condensation: when $\boldsymbol{K}_{uu}$ and
$\boldsymbol{K}_{\alpha\alpha}$ are symmetric,
$\boldsymbol{K}_{\alpha u} = \boldsymbol{K}_{u\alpha}^T$, and $\det\boldsymbol{K}_{\alpha\alpha}$ is
invertible, the condensed tangent stiffness $\boldsymbol{K}_{\mathrm{cond}}$ is symmetric. -/
theorem condensedTangent_isSymm {n m : ℕ}
    {Kuu : Matrix (Fin n) (Fin n) ℝ} {Kuα : Matrix (Fin n) (Fin m) ℝ}
    {Kαu : Matrix (Fin m) (Fin n) ℝ} {Kαα : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.IsSymm) (hKαα : Kαα.IsSymm) (hKαu : Kαu = Kuαᵀ) (hdet : IsUnit Kαα.det) :
    (condensedTangent Kuu Kuα Kαu Kαα).IsSymm := by
  have hinv_eq : Kαα⁻¹ᵀ = Kαα⁻¹ := by
    have hleft : Kαα⁻¹ * Kαα = 1 := Matrix.nonsing_inv_mul Kαα hdet
    have hright : Kαα * Kαα⁻¹ = 1 := Matrix.mul_nonsing_inv Kαα hdet
    have hleft_tr : Kαα * Kαα⁻¹ᵀ = 1 := by
      have ht := congrArg Matrix.transpose hleft
      rwa [Matrix.transpose_mul, hKαα.eq, Matrix.transpose_one] at ht
    calc Kαα⁻¹ᵀ = 1 * Kαα⁻¹ᵀ := (Matrix.one_mul _).symm
      _ = (Kαα⁻¹ * Kαα) * Kαα⁻¹ᵀ := by rw [hleft]
      _ = Kαα⁻¹ * (Kαα * Kαα⁻¹ᵀ) := Matrix.mul_assoc _ _ _
      _ = Kαα⁻¹ * (Kαα * Kαα⁻¹) := by rw [hleft_tr, hright]
      _ = Kαα⁻¹ := by rw [hright, Matrix.mul_one]
  rw [Matrix.IsSymm, condensedTangent, hKαu, Matrix.transpose_sub, hKuu.eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_eq,
    Matrix.mul_assoc]

/-- Positive-definiteness preservation of static condensation: if the coupled symmetric $2 \times 2$
block tangent matrix `Matrix.fromBlocks Kuu Kuα Kuαᵀ Kαα` is positive definite, then
$\boldsymbol{K}_{\alpha\alpha}$ has invertible determinant and the statically condensed tangent
matrix $\boldsymbol{K}_{uu} -
\boldsymbol{K}_{u\alpha}\boldsymbol{K}_{\alpha\alpha}^{-1}\boldsymbol{K}_{u\alpha}^T$
is positive definite. -/
theorem condensedTangent_posDef {n m : ℕ}
    {Kuu : Matrix (Fin n) (Fin n) ℝ} {Kuα : Matrix (Fin n) (Fin m) ℝ}
    {Kαα : Matrix (Fin m) (Fin m) ℝ}
    (hpos : (Matrix.fromBlocks Kuu Kuα Kuαᵀ Kαα).PosDef) :
    IsUnit Kαα.det ∧ (condensedTangent Kuu Kuα Kuαᵀ Kαα).PosDef := by
  have hKαα_pos : Kαα.PosDef := by
    have hsub := hpos.submatrix (e := Sum.inr) Sum.inr_injective
    have heq : (Matrix.fromBlocks Kuu Kuα Kuαᵀ Kαα).submatrix Sum.inr Sum.inr = Kαα := by
      ext i j
      rfl
    rwa [heq] at hsub
  have hKαα_unit : IsUnit Kαα := hKαα_pos.isUnit
  have hdet : IsUnit Kαα.det := (Matrix.isUnit_iff_isUnit_det Kαα).mp hKαα_unit
  refine ⟨hdet, ?_⟩
  let hInv : Invertible Kαα := hKαα_unit.invertible
  have hpsd_block : (Matrix.fromBlocks Kuu Kuα Kuαᴴ Kαα).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpos.posSemidef
  have hpsd_cond : (condensedTangent Kuu Kuα Kuαᵀ Kαα).PosSemidef := by
    have hiff := (Matrix.PosDef.fromBlocks₂₂ Kuu Kuα hKαα_pos).mp hpsd_block
    simpa only [condensedTangent, Matrix.conjTranspose_eq_transpose_of_trivial] using hiff
  rw [hpsd_cond.posDef_iff_det_ne_zero]
  have hdet_block : 0 < (Matrix.fromBlocks Kuu Kuα Kuαᵀ Kαα).det := hpos.det_pos
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv] at hdet_block
  intro hzero
  rw [condensedTangent] at hzero
  rw [hzero, mul_zero] at hdet_block
  exact lt_irrefl 0 hdet_block

end Papers.arxiv_2401_15962.CrystalPlasticity

end
