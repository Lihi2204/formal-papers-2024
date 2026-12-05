module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "Mid-surface scaling
   invariance of some bending strain measures", arXiv:2403.00779,
   https://arxiv.org/abs/2403.00779v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00779.ConvectedKinematics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonlinear Pure Bending Strain Measures and Convected Dyadic Expansions

This module formalizes all five nonlinear pure bending strain measures from Section 2 of Amit
Acharya, *Mid-surface scaling invariance of some bending strain measures* (`arXiv:2403.00779`),
under standard Lean axioms on parametrized mid-surfaces $\mathbf{X}, \mathbf{x} : \mathbb{R}^2
\to \mathbb{R}^3$:

1. **Symmetrization operator `symPart`**: $(A)_{\mathrm{sym}} = \frac{1}{2}(A + A^T)$ on
   finite-dimensional real inner product space endomorphisms, with linearity, adjoint, symmetry,
   idempotence, and bilinear pairing identities.
2. **Intrinsic tangent-plane bending strain measures**:
   - Unsymmetric generalized Koiter–Sanders–Budiansky (KSB) bending measure
     `unsymBendingStrain` ($\widetilde{\mathbf{K}} = \mathbf{f}^T\cdot\mathbf{b}\cdot\mathbf{f} -
     \mathbf{U}\cdot\mathbf{B}$),
   - Symmetric generalized KSB bending measure `symBendingStrain` ($\check{\mathbf{K}} =
     \mathbf{f}^T\cdot\mathbf{b}\cdot\mathbf{f} - (\mathbf{U}\cdot\mathbf{B})_{\mathrm{sym}}$),
   - Polar-rotation pure bending measure `polarBendingStrain` ($\overline{\mathbf{K}} =
     \mathbf{r}^T\cdot\mathbf{b}\cdot\mathbf{f} - \mathbf{B}$),
   together with the factorization $\widetilde{\mathbf{K}} = \mathbf{U}\cdot\overline{\mathbf{K}}$
   and symmetry $\check{\mathbf{K}} = (\widetilde{\mathbf{K}})_{\mathrm{sym}}$ at $C^2$ regular
   deformed points.
3. **Convected-dyadic component identities and ambient tensors**: exact $\mathbf{E}^\alpha \otimes
   \mathbf{E}^\beta$ expansions of $\widetilde{\mathbf{K}}$, $\check{\mathbf{K}}$, and
   $\overline{\mathbf{K}}$ matching equations `(1a)`–`(1c)`, the second-fundamental-form bridge
   $\mathbf{E}_\alpha \cdot \mathbf{U} \cdot \mathbf{r}^T \cdot \mathbf{n}_{,\beta} =
   \mathbf{x}_{,\alpha} \cdot \mathbf{n}_{,\beta} = -II_{\mathbf{x},\beta\alpha}$, and compatible
   ambient `ℝ³ →ₗ[ℝ] ℝ³` dyadic tensors `ambientUnsymBendingStrain`, `ambientSymBendingStrain`, and
   `ambientPolarBendingStrain`.
4. **Modified scaling-invariant bending strain measures**: `modUnsymBendingStrain`
   ($\widetilde{\mathbf{K}}_{\mathrm{mod}} = |\mathbf{U}|^{-1}\widetilde{\mathbf{K}}$) and
   `modSymBendingStrain` ($\check{\mathbf{K}}_{\mathrm{mod}} =
   |\mathbf{U}|^{-1}\check{\mathbf{K}}$), their ambient counterparts, symmetry of
   $\check{\mathbf{K}}_{\mathrm{mod}}$, and both the $|\mathbf{U}|^{-1}$ and
   $(\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2}$ dyadic expansions of `(2a)` and `(2b)`.
5. **Pure-bending sanity properties & curved-shell benchmark**: exact vanishing of all five
   bending strain measures when $\mathbf{x} = \mathbf{X}$, under pure ambient translations
   $\mathbf{x} = \mathbf{X} + \mathbf{c}$, under cross-product-preserving linear isometries
   $\mathbf{x} = \mathbf{Q}\circ\mathbf{X}$, and under combined Euclidean rigid motions
   $\mathbf{x} = \mathbf{Q}\circ\mathbf{X} + \mathbf{c}$, contrasted with strict non-vanishing for
   the flat plane deformed into the parabolic cylinder at $\xi = 0$.

## Main declarations

- `Papers.arxiv_2403_00779.symPart`, `Papers.arxiv_2403_00779.isSymmetric_symPart`,
  `Papers.arxiv_2403_00779.inner_symPart_apply`.
- `Papers.arxiv_2403_00779.unsymBendingStrain`, `Papers.arxiv_2403_00779.symBendingStrain`,
  `Papers.arxiv_2403_00779.polarBendingStrain`,
  `Papers.arxiv_2403_00779.unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain`,
  `Papers.arxiv_2403_00779.symBendingStrain_eq_symPart_unsymBendingStrain`,
  `Papers.arxiv_2403_00779.isSymmetric_symBendingStrain`.
- `Papers.arxiv_2403_00779.unsymBendingStrain_eq_sum_dyad`,
  `Papers.arxiv_2403_00779.symBendingStrain_eq_sum_dyad`,
  `Papers.arxiv_2403_00779.polarBendingStrain_eq_sum_dyad`,
  `Papers.arxiv_2403_00779.ambientUnsymBendingStrain`,
  `Papers.arxiv_2403_00779.ambientSymBendingStrain`,
  `Papers.arxiv_2403_00779.ambientPolarBendingStrain`.
- `Papers.arxiv_2403_00779.modUnsymBendingStrain`,
  `Papers.arxiv_2403_00779.modSymBendingStrain`,
  `Papers.arxiv_2403_00779.modUnsymBendingStrain_eq_inv_stretchNorm_smul_sum_dyad`,
  `Papers.arxiv_2403_00779.modUnsymBendingStrain_eq_rpow_trace_smul_sum_dyad`,
  `Papers.arxiv_2403_00779.modSymBendingStrain_eq_inv_stretchNorm_smul_sum_dyad`,
  `Papers.arxiv_2403_00779.modSymBendingStrain_eq_rpow_trace_smul_sum_dyad`.
- `Papers.arxiv_2403_00779.unsymBendingStrain_rigidMotion`,
  `Papers.arxiv_2403_00779.symBendingStrain_rigidMotion`,
  `Papers.arxiv_2403_00779.polarBendingStrain_rigidMotion`,
  `Papers.arxiv_2403_00779.modUnsymBendingStrain_rigidMotion`,
  `Papers.arxiv_2403_00779.modSymBendingStrain_rigidMotion`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2403.00779v1`):
- Equations `(1a)`, `(1b)`, and `(1c)`: `unsymBendingStrain`, `symBendingStrain`,
  `polarBendingStrain`, their
  dyadic expansions, and ambient dyadic counterparts.
- Equations `(2a)` and `(2b)`:
  `modUnsymBendingStrain`, `modSymBendingStrain`, and both displayed forms in lines 116–119.

## Formalization Notes

None.
-/

public section

open Function Matrix WithLp
open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2403_00779

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Symmetrization operator `(·)_{sym}` on Hilbert-space endomorphisms -/

section Symmetrization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The symmetric part $(A)_{\mathrm{sym}} = \frac{1}{2}(A + A^T)$ of a real linear
endomorphism on a finite-dimensional inner product space. -/
def symPart (A : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  (1 / 2 : ℝ) • (A + A.adjoint)

/-- Defining formula for `symPart`. -/
theorem symPart_def (A : E →ₗ[ℝ] E) :
    symPart A = (1 / 2 : ℝ) • (A + A.adjoint) := by rfl

/-- Pointwise evaluation of `symPart`. -/
@[simp, grind =]
theorem symPart_apply (A : E →ₗ[ℝ] E) (v : E) :
    symPart A v = (1 / 2 : ℝ) • (A v + A.adjoint v) := by rfl

private theorem adjoint_smul_real (c : ℝ) (A : E →ₗ[ℝ] E) :
    (c • A).adjoint = c • A.adjoint := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  simp [real_inner_smul_left]

/-- `symPart A` is self-adjoint. -/
@[simp]
theorem adjoint_symPart (A : E →ₗ[ℝ] E) :
    (symPart A).adjoint = symPart A := by
  rw [symPart_def, adjoint_smul_real, map_add, LinearMap.adjoint_adjoint, add_comm]

/-- `symPart A` is a symmetric linear operator on `E`. -/
theorem isSymmetric_symPart (A : E →ₗ[ℝ] E) :
    (symPart A).IsSymmetric := by
  intro u v
  rw [← LinearMap.adjoint_inner_right, adjoint_symPart]

/-- A symmetric endomorphism equals its own symmetric part. -/
theorem symPart_of_isSymmetric {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) :
    symPart A = A := by
  ext v
  simp only [symPart_apply, hA.adjoint_eq]
  module

@[simp]
theorem symPart_zero : symPart (0 : E →ₗ[ℝ] E) = 0 := by
  ext v; simp

theorem symPart_neg (A : E →ₗ[ℝ] E) : symPart (-A) = -symPart A := by
  ext v; simp [map_neg]; module

theorem symPart_add (A B : E →ₗ[ℝ] E) : symPart (A + B) = symPart A + symPart B := by
  ext v; simp [map_add]; module

theorem symPart_sub (A B : E →ₗ[ℝ] E) : symPart (A - B) = symPart A - symPart B := by
  ext v; simp [map_sub]; module

theorem symPart_smul (c : ℝ) (A : E →ₗ[ℝ] E) : symPart (c • A) = c • symPart A := by
  ext v; simp; module

@[simp]
theorem symPart_idem (A : E →ₗ[ℝ] E) : symPart (symPart A) = symPart A :=
  symPart_of_isSymmetric (isSymmetric_symPart A)

@[simp]
theorem symPart_id : symPart (LinearMap.id : E →ₗ[ℝ] E) = LinearMap.id :=
  symPart_of_isSymmetric fun _ _ ↦ rfl

/-- Bilinear pairing against `symPart A`:
$\langle u, (A)_{\mathrm{sym}} v\rangle = \frac{1}{2}(\langle u, A v\rangle + \langle v,
A u\rangle)$. -/
theorem inner_symPart_apply (A : E →ₗ[ℝ] E) (u v : E) :
    ⟪u, symPart A v⟫_ℝ = (1 / 2 : ℝ) * (⟪u, A v⟫_ℝ + ⟪v, A u⟫_ℝ) := by
  rw [symPart_apply, real_inner_smul_right, inner_add_right, LinearMap.adjoint_inner_right,
    real_inner_comm (A u) v]

end Symmetrization

/-! ### Intrinsic tangent-plane bending strain measures $\widetilde{\mathbf{K}}$,
$\check{\mathbf{K}}$, and $\overline{\mathbf{K}}$ -/

section IntrinsicBendingMeasures

/-- The unsymmetric generalized Koiter–Sanders–Budiansky pure bending strain measure
$\widetilde{\mathbf{K}} = \mathbf{f}^T \cdot \mathbf{b} \cdot \mathbf{f} - \mathbf{U} \cdot
\mathbf{B}$ on $T_{\mathbf{X}}$. -/
def unsymBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ :=
  ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))) -
    (rightStretch X x ξ).comp (curvatureTensor X ξ)

/-- Defining formula for `unsymBendingStrain`. -/
theorem unsymBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    unsymBendingStrain X x ξ =
      ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))) -
        (rightStretch X x ξ).comp (curvatureTensor X ξ) := by rfl

/-- Pointwise evaluation of `unsymBendingStrain`. -/
@[grind =]
theorem unsymBendingStrain_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    unsymBendingStrain X x ξ v =
      (defGrad X x ξ).adjoint (curvatureTensor x ξ (defGrad X x ξ v)) -
        rightStretch X x ξ (curvatureTensor X ξ v) := by rfl

/-- The symmetric generalized Koiter–Sanders–Budiansky pure bending strain measure
$\check{\mathbf{K}} = \mathbf{f}^T \cdot \mathbf{b} \cdot \mathbf{f} - (\mathbf{U} \cdot
\mathbf{B})_{\mathrm{sym}}$ on $T_{\mathbf{X}}$. -/
def symBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ :=
  ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))) -
    symPart ((rightStretch X x ξ).comp (curvatureTensor X ξ))

/-- Defining formula for `symBendingStrain`. -/
theorem symBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    symBendingStrain X x ξ =
      ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))) -
        symPart ((rightStretch X x ξ).comp (curvatureTensor X ξ)) := by rfl

/-- Pointwise evaluation of `symBendingStrain`. -/
@[grind =]
theorem symBendingStrain_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    symBendingStrain X x ξ v =
      (defGrad X x ξ).adjoint (curvatureTensor x ξ (defGrad X x ξ v)) -
        symPart ((rightStretch X x ξ).comp (curvatureTensor X ξ)) v := by rfl

/-- The polar-rotation pure bending strain measure $\overline{\mathbf{K}} = \mathbf{r}^T \cdot
\mathbf{b} \cdot \mathbf{f} - \mathbf{B}$ on $T_{\mathbf{X}}$. -/
def polarBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ :=
  ((polarRotation X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))) -
    curvatureTensor X ξ

/-- Defining formula for `polarBendingStrain`. -/
theorem polarBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    polarBendingStrain X x ξ =
      ((polarRotation X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))) -
        curvatureTensor X ξ := by rfl

/-- Pointwise evaluation of `polarBendingStrain`. -/
@[grind =]
theorem polarBendingStrain_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    polarBendingStrain X x ξ v =
      (polarRotation X x ξ).adjoint (curvatureTensor x ξ (defGrad X x ξ v)) -
        curvatureTensor X ξ v := by rfl

/-- Factorization $\widetilde{\mathbf{K}} = \mathbf{U} \cdot \overline{\mathbf{K}}$ relating the
unsymmetric generalized KSB measure and the polar-rotation bending measure. -/
theorem unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    unsymBendingStrain X x ξ = (rightStretch X x ξ).comp (polarBendingStrain X x ξ) := by
  ext1 v
  simp only [unsymBendingStrain_apply, polarBendingStrain_apply, LinearMap.comp_apply,
    rightStretch_adjoint_polarRotation_apply, map_sub]

/-- Pointwise factorization $\widetilde{\mathbf{K}}\mathbf{v} =
\mathbf{U}(\overline{\mathbf{K}}\mathbf{v})$. -/
theorem unsymBendingStrain_apply_eq_rightStretch_polarBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²)
    (v : tangentPlane X ξ) :
    unsymBendingStrain X x ξ v = rightStretch X x ξ (polarBendingStrain X x ξ v) := by
  rw [unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain, LinearMap.comp_apply]

/-- At a $C^2$ regular deformed point, the pulled-back curvature operator $\mathbf{f}^T \cdot
\mathbf{b} \cdot \mathbf{f}$ is symmetric on $T_{\mathbf{X}}$. -/
theorem isSymmetric_adjoint_defGrad_comp_curvatureTensor_comp_defGrad
    {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))).IsSymmetric := by
  intro u v
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  exact isSymmetric_curvatureTensor hx_c2 hx (defGrad X x ξ u) (defGrad X x ξ v)

/-- At a $C^2$ regular deformed point,
$\check{\mathbf{K}} = (\widetilde{\mathbf{K}})_{\mathrm{sym}}$. -/
theorem symBendingStrain_eq_symPart_unsymBendingStrain {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    symBendingStrain X x ξ = symPart (unsymBendingStrain X x ξ) := by
  rw [unsymBendingStrain_def, symPart_sub,
    symPart_of_isSymmetric (isSymmetric_adjoint_defGrad_comp_curvatureTensor_comp_defGrad
      hx_c2 hx),
    symBendingStrain_def]

/-- At a $C^2$ regular deformed point, `symBendingStrain X x ξ` is a symmetric operator on
`tangentPlane X ξ`. -/
theorem isSymmetric_symBendingStrain {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (symBendingStrain X x ξ).IsSymmetric := by
  rw [symBendingStrain_eq_symPart_unsymBendingStrain hx_c2 hx]
  exact isSymmetric_symPart _

/-- Self-adjointness $\check{\mathbf{K}}^T = \check{\mathbf{K}}$ at a $C^2$ regular deformed
point. -/
theorem adjoint_symBendingStrain {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (symBendingStrain X x ξ).adjoint = symBendingStrain X x ξ :=
  (isSymmetric_symBendingStrain hx_c2 hx).adjoint_eq

end IntrinsicBendingMeasures

/-! ### Convected dyadic component identities and ambient tensor representations -/

section ConvectedDyadicExpansions

/-- **General convected dyadic expansion.** At a regular reference point, every endomorphism $L$ on
`tangentPlane X ξ` expands in the contravariant dyadic basis $\mathbf{E}^\alpha \otimes
\mathbf{E}^\beta$ as $\sum_{\alpha,\beta} \langle \mathbf{E}_\alpha, L \mathbf{E}_\beta\rangle
\,\mathbf{E}^\alpha \otimes \mathbf{E}^\beta$. -/
theorem eq_sum_dyad_dualTangentVec {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (L : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ) :
    L = ∑ α : Fin 2, ∑ β : Fin 2,
      ⟪tangentBasisVec X ξ α, L (tangentBasisVec X ξ β)⟫_ℝ •
        dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  ext1 v
  have hv : v = ∑ β : Fin 2, ⟪dualTangentVec X ξ β, v⟫_ℝ • tangentBasisVec X ξ β :=
    eq_sum_inner_dualTangentVec_smul_tangentBasisVec hX v
  have hLv : L v = ∑ β : Fin 2, ⟪dualTangentVec X ξ β, v⟫_ℝ • L (tangentBasisVec X ξ β) := by
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul]
  conv_lhs => rw [eq_sum_inner_tangentBasisVec_smul_dualTangentVec hX (L v)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, dyad_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hLv, inner_sum]
  simp only [real_inner_smul_right, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_comm (⟪dualTangentVec X ξ β, v⟫_ℝ)]

/-- Orthogonal projection of an ambient vector onto `tangentPlane σ ξ` preserves inner products
against any coordinate tangent vector `tangentBasisVec σ ξ α`. -/
theorem inner_tangentBasisVec_orthogonalProjectionOnto (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2)
    (w : ℝ³) :
    ⟪tangentBasisVec σ ξ α, (tangentPlane σ ξ).orthogonalProjectionOnto w⟫_ℝ =
      ⟪ParametricSurface.paramTangent σ ξ α, w⟫_ℝ := by
  have hw : w - ((tangentPlane σ ξ).orthogonalProjectionOnto w : ℝ³) ∈ (tangentPlane σ ξ)ᗮ := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.sub_starProjection_mem_orthogonal w
  have horth := (Submodule.mem_orthogonal' _ _).mp hw _ (paramTangent_mem_tangentPlane σ ξ α)
  rw [real_inner_comm, inner_sub_right, sub_eq_zero] at horth
  rw [Submodule.coe_inner, coe_tangentBasisVec]
  exact horth.symm

/-- At a regular point, `curvatureTensor σ ξ (tangentBasisVec σ ξ β)` equals the orthogonal
projection of `unitNormalDeriv σ ξ β` onto `tangentPlane σ ξ`. -/
theorem curvatureTensor_tangentBasisVec_of_regular {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (β : Fin 2) :
    curvatureTensor σ ξ (tangentBasisVec σ ξ β) =
      (tangentPlane σ ξ).orthogonalProjectionOnto (unitNormalDeriv σ ξ β) := by
  rw [curvatureTensor_apply, Fin.sum_univ_two]
  simp only [inner_dualTangentVec_tangentBasisVec hnc]
  fin_cases β <;> simp

/-- At a regular point, `⟪E_α, B E_β⟫ = ⟪σ_{,α}, N_{,β}⟫`. -/
theorem inner_tangentBasisVec_curvatureTensor_tangentBasisVec_eq_paramTangent
    {σ : ℝ² → ℝ³} {ξ : ℝ²} (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪tangentBasisVec σ ξ α, curvatureTensor σ ξ (tangentBasisVec σ ξ β)⟫_ℝ =
      ⟪ParametricSurface.paramTangent σ ξ α, unitNormalDeriv σ ξ β⟫_ℝ := by
  rw [curvatureTensor_tangentBasisVec_of_regular hnc β,
    inner_tangentBasisVec_orthogonalProjectionOnto]

/-- Projection form of the first-term pairing:
$\langle \mathbf{E}_\alpha, \mathbf{U}(\mathbf{r}^T P_{T_{\mathbf{x}}} \mathbf{n}_{,\beta})\rangle
= \langle \mathbf{x}_{,\alpha}, \mathbf{n}_{,\beta}\rangle$ at regular `(X, x)`. -/
theorem inner_tangentBasisVec_rightStretch_adjoint_polarRotation_orthogonalProjectionOnto
    {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (α β : Fin 2) :
    ⟪tangentBasisVec X ξ α,
        rightStretch X x ξ ((polarRotation X x ξ).adjoint
          ((tangentPlane x ξ).orthogonalProjectionOnto (unitNormalDeriv x ξ β)))⟫_ℝ =
      ⟪ParametricSurface.paramTangent x ξ α, unitNormalDeriv x ξ β⟫_ℝ := by
  rw [rightStretch_adjoint_polarRotation_apply, inner_tangentBasisVec_adjoint_defGrad hX,
    inner_tangentBasisVec_orthogonalProjectionOnto]

/-- **First-term pairing identity.** At regular reference `X` and $C^2$ regular deformed `x`,
$\mathbf{E}_\alpha \cdot \mathbf{U} \cdot \mathbf{r}^T \cdot \mathbf{n}_{,\beta} =
\mathbf{x}_{,\alpha} \cdot \mathbf{n}_{,\beta}$. -/
theorem inner_tangentBasisVec_rightStretch_adjoint_polarRotation_unitNormalDeriv
    {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) (α β : Fin 2) :
    ⟪tangentBasisVec X ξ α,
        rightStretch X x ξ ((polarRotation X x ξ).adjoint
          ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩)⟫_ℝ =
      ⟪ParametricSurface.paramTangent x ξ α, unitNormalDeriv x ξ β⟫_ℝ := by
  rw [rightStretch_adjoint_polarRotation_apply, inner_tangentBasisVec_adjoint_defGrad hX,
    Submodule.coe_inner, coe_tangentBasisVec]

/-- Second-fundamental-form form of the first-term pairing:
$\mathbf{E}_\alpha \cdot \mathbf{U} \cdot \mathbf{r}^T \cdot \mathbf{n}_{,\beta} =
-II_{\mathbf{x},\beta\alpha}$. -/
theorem inner_tangentBasisVec_rightStretch_adjoint_polarRotation_unitNormalDeriv_eq_neg_II
    {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) (α β : Fin 2) :
    ⟪tangentBasisVec X ξ α,
        rightStretch X x ξ ((polarRotation X x ξ).adjoint
          ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩)⟫_ℝ =
      -ParametricSurface.secondFundFormMat x ξ β α := by
  rw [inner_tangentBasisVec_rightStretch_adjoint_polarRotation_unitNormalDeriv hX hx_c2 hx,
    inner_paramTangent_unitNormalDeriv hx_c2 hx]

/-- Component identity for $\mathbf{f}^T \cdot \mathbf{b} \cdot \mathbf{f}$ in terms of
$\mathbf{E}_\alpha \cdot \mathbf{U} \cdot \mathbf{r}^T \cdot \mathbf{n}_{,\beta}$. -/
theorem inner_tangentBasisVec_adjoint_defGrad_comp_curvatureTensor_comp_defGrad
    {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) (α β : Fin 2) :
    ⟪tangentBasisVec X ξ α,
        ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ)))
          (tangentBasisVec X ξ β)⟫_ℝ =
      ⟪tangentBasisVec X ξ α,
        rightStretch X x ξ ((polarRotation X x ξ).adjoint
          ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩)⟫_ℝ := by
  simp only [LinearMap.comp_apply, defGrad_tangentBasisVec hX,
    curvatureTensor_tangentBasisVec_eq hx_c2 hx, rightStretch_adjoint_polarRotation_apply]

/-- Component identity for $\mathbf{f}^T \cdot \mathbf{b} \cdot \mathbf{f}$ in terms of
$\mathbf{x}_{,\alpha} \cdot \mathbf{n}_{,\beta}$. -/
theorem inner_tangentBasisVec_adjoint_defGrad_comp_curvatureTensor_comp_defGrad_eq_paramTangent
    {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) (α β : Fin 2) :
    ⟪tangentBasisVec X ξ α,
        ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ)))
          (tangentBasisVec X ξ β)⟫_ℝ =
      ⟪ParametricSurface.paramTangent x ξ α, unitNormalDeriv x ξ β⟫_ℝ := by
  rw [inner_tangentBasisVec_adjoint_defGrad_comp_curvatureTensor_comp_defGrad hX hx_c2 hx,
    inner_tangentBasisVec_rightStretch_adjoint_polarRotation_unitNormalDeriv hX hx_c2 hx]

/-- **Component dyadic expansion of $\widetilde{\mathbf{K}}$.** At $C^2$ regular reference and
deformed configurations, `unsymBendingStrain X x ξ` equals the convected dyadic sum with
coefficients $\mathbf{E}_\alpha \cdot \mathbf{U} \cdot \mathbf{r}^T \cdot \mathbf{n}_{,\beta} -
\mathbf{E}_\alpha \cdot \mathbf{U} \cdot \mathbf{N}_{,\beta}$. -/
theorem unsymBendingStrain_eq_sum_dyad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    unsymBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪tangentBasisVec X ξ α,
            rightStretch X x ξ ((polarRotation X x ξ).adjoint
              ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩)⟫_ℝ -
          ⟪tangentBasisVec X ξ α,
            rightStretch X x ξ
              ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ) •
        dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  conv_lhs => rw [eq_sum_dyad_dualTangentVec hX (unsymBendingStrain X x ξ)]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [unsymBendingStrain_apply, inner_sub_right, defGrad_tangentBasisVec hX,
    curvatureTensor_tangentBasisVec_eq hx_c2 hx, ← rightStretch_adjoint_polarRotation_apply,
    curvatureTensor_tangentBasisVec_eq hX_c2 hX]

/-- Deformed-tangent form of the dyadic expansion of $\widetilde{\mathbf{K}}$ using
$\mathbf{x}_{,\alpha} \cdot \mathbf{n}_{,\beta}$. -/
theorem unsymBendingStrain_eq_sum_dyad_paramTangent {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    unsymBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪ParametricSurface.paramTangent x ξ α, unitNormalDeriv x ξ β⟫_ℝ -
          ⟪tangentBasisVec X ξ α,
            rightStretch X x ξ
              ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ) •
        dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  rw [unsymBendingStrain_eq_sum_dyad hX_c2 hX hx_c2 hx]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [inner_tangentBasisVec_rightStretch_adjoint_polarRotation_unitNormalDeriv hX hx_c2 hx]

/-- **Component dyadic expansion of $\check{\mathbf{K}}$.** At $C^2$ regular reference and
deformed configurations, `symBendingStrain X x ξ` equals the convected dyadic sum with
coefficients $\mathbf{E}_\alpha \cdot \mathbf{U} \cdot \mathbf{r}^T \cdot \mathbf{n}_{,\beta} -
\frac{1}{2}(\mathbf{E}_\alpha \cdot \mathbf{U} \cdot \mathbf{N}_{,\beta} +
\mathbf{E}_\beta \cdot \mathbf{U} \cdot \mathbf{N}_{,\alpha})$. -/
theorem symBendingStrain_eq_sum_dyad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    symBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪tangentBasisVec X ξ α,
            rightStretch X x ξ ((polarRotation X x ξ).adjoint
              ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩)⟫_ℝ -
          (1 / 2 : ℝ) *
            (⟪tangentBasisVec X ξ α,
                rightStretch X x ξ
                  ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ +
              ⟪tangentBasisVec X ξ β,
                rightStretch X x ξ
                  ⟨unitNormalDeriv X ξ α, unitNormalDeriv_mem_tangentPlane hX_c2 hX α⟩⟫_ℝ)) •
        dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  conv_lhs => rw [eq_sum_dyad_dualTangentVec hX (symBendingStrain X x ξ)]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [symBendingStrain_apply, inner_sub_right, defGrad_tangentBasisVec hX,
    curvatureTensor_tangentBasisVec_eq hx_c2 hx, ← rightStretch_adjoint_polarRotation_apply,
    inner_symPart_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    curvatureTensor_tangentBasisVec_eq hX_c2 hX β,
    curvatureTensor_tangentBasisVec_eq hX_c2 hX α]

/-- Deformed-tangent form of the dyadic expansion of $\check{\mathbf{K}}$ using
$\mathbf{x}_{,\alpha} \cdot \mathbf{n}_{,\beta}$. -/
theorem symBendingStrain_eq_sum_dyad_paramTangent {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    symBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪ParametricSurface.paramTangent x ξ α, unitNormalDeriv x ξ β⟫_ℝ -
          (1 / 2 : ℝ) *
            (⟪tangentBasisVec X ξ α,
                rightStretch X x ξ
                  ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ +
              ⟪tangentBasisVec X ξ β,
                rightStretch X x ξ
                  ⟨unitNormalDeriv X ξ α, unitNormalDeriv_mem_tangentPlane hX_c2 hX α⟩⟫_ℝ)) •
        dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  rw [symBendingStrain_eq_sum_dyad hX_c2 hX hx_c2 hx]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [inner_tangentBasisVec_rightStretch_adjoint_polarRotation_unitNormalDeriv hX hx_c2 hx]

/-- **Component dyadic expansion of $\overline{\mathbf{K}}$.** At $C^2$ regular reference and
deformed configurations, `polarBendingStrain X x ξ` equals the convected dyadic sum with
coefficients $\mathbf{E}_\alpha \cdot \mathbf{r}^T \cdot \mathbf{n}_{,\beta} -
\mathbf{E}_\alpha \cdot \mathbf{N}_{,\beta}$. -/
theorem polarBendingStrain_eq_sum_dyad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    polarBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪tangentBasisVec X ξ α,
            (polarRotation X x ξ).adjoint
              ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩⟫_ℝ -
          ⟪tangentBasisVec X ξ α,
            ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ) •
        dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  conv_lhs => rw [eq_sum_dyad_dualTangentVec hX (polarBendingStrain X x ξ)]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [polarBendingStrain_apply, inner_sub_right, defGrad_tangentBasisVec hX,
    curvatureTensor_tangentBasisVec_eq hx_c2 hx, curvatureTensor_tangentBasisVec_eq hX_c2 hX]

/-- Reference-tangent pairing variant of the dyadic expansion of $\overline{\mathbf{K}}$. -/
theorem polarBendingStrain_eq_sum_dyad_paramTangent {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    polarBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪tangentBasisVec X ξ α,
            (polarRotation X x ξ).adjoint
              ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩⟫_ℝ -
          ⟪ParametricSurface.paramTangent X ξ α, unitNormalDeriv X ξ β⟫_ℝ) •
        dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  rw [polarBendingStrain_eq_sum_dyad hX_c2 hX hx_c2 hx]
  simp only [Submodule.coe_inner, coe_tangentBasisVec]

/-! #### Ambient `ℝ³ →ₗ[ℝ] ℝ³` dyadic representations -/

/-- Ambient dyadic representation $\widetilde{\mathbf{K}}_{\mathrm{amb}} : \mathbb{R}^3
\to_{\mathbb{R}} \mathbb{R}^3$ of `unsymBendingStrain` in terms of $\mathbf{E}^\alpha \otimes
\mathbf{E}^\beta$. -/
def ambientUnsymBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) : ℝ³ →ₗ[ℝ] ℝ³ :=
  ∑ α : Fin 2, ∑ β : Fin 2,
    (⟪tangentBasisVec X ξ α,
        rightStretch X x ξ ((polarRotation X x ξ).adjoint
          ((tangentPlane x ξ).orthogonalProjectionOnto (unitNormalDeriv x ξ β)))⟫_ℝ -
      ⟪tangentBasisVec X ξ α,
        rightStretch X x ξ
          ((tangentPlane X ξ).orthogonalProjectionOnto (unitNormalDeriv X ξ β))⟫_ℝ) •
    dyad (dualTangent X ξ α) (dualTangent X ξ β)

/-- Defining formula for `ambientUnsymBendingStrain`. -/
theorem ambientUnsymBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientUnsymBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪tangentBasisVec X ξ α,
            rightStretch X x ξ ((polarRotation X x ξ).adjoint
              ((tangentPlane x ξ).orthogonalProjectionOnto (unitNormalDeriv x ξ β)))⟫_ℝ -
          ⟪tangentBasisVec X ξ α,
            rightStretch X x ξ
              ((tangentPlane X ξ).orthogonalProjectionOnto (unitNormalDeriv X ξ β))⟫_ℝ) •
        dyad (dualTangent X ξ α) (dualTangent X ξ β) := by rfl

/-- Ambient dyadic representation $\check{\mathbf{K}}_{\mathrm{amb}} : \mathbb{R}^3
\to_{\mathbb{R}} \mathbb{R}^3$ of `symBendingStrain` in terms of $\mathbf{E}^\alpha \otimes
\mathbf{E}^\beta$. -/
def ambientSymBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) : ℝ³ →ₗ[ℝ] ℝ³ :=
  ∑ α : Fin 2, ∑ β : Fin 2,
    (⟪tangentBasisVec X ξ α,
        rightStretch X x ξ ((polarRotation X x ξ).adjoint
          ((tangentPlane x ξ).orthogonalProjectionOnto (unitNormalDeriv x ξ β)))⟫_ℝ -
      (1 / 2 : ℝ) *
        (⟪tangentBasisVec X ξ α,
            rightStretch X x ξ
              ((tangentPlane X ξ).orthogonalProjectionOnto (unitNormalDeriv X ξ β))⟫_ℝ +
          ⟪tangentBasisVec X ξ β,
            rightStretch X x ξ
              ((tangentPlane X ξ).orthogonalProjectionOnto (unitNormalDeriv X ξ α))⟫_ℝ)) •
    dyad (dualTangent X ξ α) (dualTangent X ξ β)

/-- Defining formula for `ambientSymBendingStrain`. -/
theorem ambientSymBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientSymBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪tangentBasisVec X ξ α,
            rightStretch X x ξ ((polarRotation X x ξ).adjoint
              ((tangentPlane x ξ).orthogonalProjectionOnto (unitNormalDeriv x ξ β)))⟫_ℝ -
          (1 / 2 : ℝ) *
            (⟪tangentBasisVec X ξ α,
                rightStretch X x ξ
                  ((tangentPlane X ξ).orthogonalProjectionOnto (unitNormalDeriv X ξ β))⟫_ℝ +
              ⟪tangentBasisVec X ξ β,
                rightStretch X x ξ
                  ((tangentPlane X ξ).orthogonalProjectionOnto (unitNormalDeriv X ξ α))⟫_ℝ)) •
        dyad (dualTangent X ξ α) (dualTangent X ξ β) := by rfl

/-- Ambient dyadic representation $\overline{\mathbf{K}}_{\mathrm{amb}} : \mathbb{R}^3
\to_{\mathbb{R}} \mathbb{R}^3$ of `polarBendingStrain` in terms of $\mathbf{E}^\alpha \otimes
\mathbf{E}^\beta$. -/
def ambientPolarBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) : ℝ³ →ₗ[ℝ] ℝ³ :=
  ∑ α : Fin 2, ∑ β : Fin 2,
    (⟪tangentBasisVec X ξ α,
        (polarRotation X x ξ).adjoint
          ((tangentPlane x ξ).orthogonalProjectionOnto (unitNormalDeriv x ξ β))⟫_ℝ -
      ⟪tangentBasisVec X ξ α,
        (tangentPlane X ξ).orthogonalProjectionOnto (unitNormalDeriv X ξ β)⟫_ℝ) •
    dyad (dualTangent X ξ α) (dualTangent X ξ β)

/-- Defining formula for `ambientPolarBendingStrain`. -/
theorem ambientPolarBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientPolarBendingStrain X x ξ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪tangentBasisVec X ξ α,
            (polarRotation X x ξ).adjoint
              ((tangentPlane x ξ).orthogonalProjectionOnto (unitNormalDeriv x ξ β))⟫_ℝ -
          ⟪tangentBasisVec X ξ α,
            (tangentPlane X ξ).orthogonalProjectionOnto (unitNormalDeriv X ξ β)⟫_ℝ) •
        dyad (dualTangent X ξ α) (dualTangent X ξ β) := by rfl

private theorem coe_eq_sum_dyad_dualTangent_apply {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (L : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ) (v : tangentPlane X ξ) :
    (L v : ℝ³) =
      (∑ α : Fin 2, ∑ β : Fin 2,
        ⟪tangentBasisVec X ξ α, L (tangentBasisVec X ξ β)⟫_ℝ •
          dyad (dualTangent X ξ α) (dualTangent X ξ β)) v.1 := by
  conv_lhs => rw [eq_sum_dyad_dualTangentVec hX L]
  simp [LinearMap.smul_apply, dyad_apply]

theorem ambientUnsymBendingStrain_mem_tangentPlane (X x : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    ambientUnsymBendingStrain X x ξ w ∈ tangentPlane X ξ := by
  rw [ambientUnsymBendingStrain_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, dyad_apply]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun β _ ↦
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (dualTangent_mem_tangentPlane X ξ α))

theorem ambientSymBendingStrain_mem_tangentPlane (X x : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    ambientSymBendingStrain X x ξ w ∈ tangentPlane X ξ := by
  rw [ambientSymBendingStrain_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, dyad_apply]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun β _ ↦
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (dualTangent_mem_tangentPlane X ξ α))

theorem ambientPolarBendingStrain_mem_tangentPlane (X x : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    ambientPolarBendingStrain X x ξ w ∈ tangentPlane X ξ := by
  rw [ambientPolarBendingStrain_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, dyad_apply]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun β _ ↦
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (dualTangent_mem_tangentPlane X ξ α))

@[simp]
theorem ambientUnsymBendingStrain_unitNormal (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientUnsymBendingStrain X x ξ (ParametricSurface.unitNormal X ξ) = 0 := by
  simp [ambientUnsymBendingStrain_def]

@[simp]
theorem ambientSymBendingStrain_unitNormal (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientSymBendingStrain X x ξ (ParametricSurface.unitNormal X ξ) = 0 := by
  simp [ambientSymBendingStrain_def]

@[simp]
theorem ambientPolarBendingStrain_unitNormal (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientPolarBendingStrain X x ξ (ParametricSurface.unitNormal X ξ) = 0 := by
  simp [ambientPolarBendingStrain_def]

/-- Ambient compatibility of `unsymBendingStrain` with `ambientUnsymBendingStrain` at regular
pairs. -/
theorem coe_unsymBendingStrain_apply {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx : ParametricSurface.normalCross x ξ ≠ 0) (v : tangentPlane X ξ) :
    (unsymBendingStrain X x ξ v : ℝ³) = ambientUnsymBendingStrain X x ξ v.1 := by
  rw [coe_eq_sum_dyad_dualTangent_apply hX, ambientUnsymBendingStrain_def]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [unsymBendingStrain_apply, inner_sub_right, defGrad_tangentBasisVec hX,
    curvatureTensor_tangentBasisVec_of_regular hx β,
    curvatureTensor_tangentBasisVec_of_regular hX β, ← rightStretch_adjoint_polarRotation_apply]

/-- Ambient compatibility of `symBendingStrain` with `ambientSymBendingStrain` at regular
pairs. -/
theorem coe_symBendingStrain_apply {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx : ParametricSurface.normalCross x ξ ≠ 0) (v : tangentPlane X ξ) :
    (symBendingStrain X x ξ v : ℝ³) = ambientSymBendingStrain X x ξ v.1 := by
  rw [coe_eq_sum_dyad_dualTangent_apply hX, ambientSymBendingStrain_def]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [symBendingStrain_apply, inner_sub_right, defGrad_tangentBasisVec hX,
    curvatureTensor_tangentBasisVec_of_regular hx β, inner_symPart_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, curvatureTensor_tangentBasisVec_of_regular hX β,
    curvatureTensor_tangentBasisVec_of_regular hX α, ← rightStretch_adjoint_polarRotation_apply]

/-- Ambient compatibility of `polarBendingStrain` with `ambientPolarBendingStrain` at regular
pairs. -/
theorem coe_polarBendingStrain_apply {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx : ParametricSurface.normalCross x ξ ≠ 0) (v : tangentPlane X ξ) :
    (polarBendingStrain X x ξ v : ℝ³) = ambientPolarBendingStrain X x ξ v.1 := by
  rw [coe_eq_sum_dyad_dualTangent_apply hX, ambientPolarBendingStrain_def]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [polarBendingStrain_apply, inner_sub_right, defGrad_tangentBasisVec hX,
    curvatureTensor_tangentBasisVec_of_regular hx β,
    curvatureTensor_tangentBasisVec_of_regular hX β]

end ConvectedDyadicExpansions

/-! ### Modified scaling-invariant bending strain measures $\widetilde{\mathbf{K}}_{\mathrm{mod}}$
and $\check{\mathbf{K}}_{\mathrm{mod}}$ -/

section ModifiedBendingMeasures

/-- The modified scaling-invariant unsymmetric KSB bending strain measure
$\widetilde{\mathbf{K}}_{\mathrm{mod}} = \frac{1}{|\mathbf{U}|}\widetilde{\mathbf{K}}$ on
$T_{\mathbf{X}}$. -/
def modUnsymBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ :=
  (stretchNorm X x ξ)⁻¹ • unsymBendingStrain X x ξ

/-- Defining formula for `modUnsymBendingStrain`. -/
theorem modUnsymBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    modUnsymBendingStrain X x ξ = (stretchNorm X x ξ)⁻¹ • unsymBendingStrain X x ξ := by rfl

/-- Pointwise evaluation of `modUnsymBendingStrain`. -/
@[grind =]
theorem modUnsymBendingStrain_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    modUnsymBendingStrain X x ξ v = (stretchNorm X x ξ)⁻¹ • unsymBendingStrain X x ξ v := by rfl

/-- The modified scaling-invariant symmetric KSB bending strain measure
$\check{\mathbf{K}}_{\mathrm{mod}} = \frac{1}{|\mathbf{U}|}\check{\mathbf{K}}$ on
$T_{\mathbf{X}}$. -/
def modSymBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ :=
  (stretchNorm X x ξ)⁻¹ • symBendingStrain X x ξ

/-- Defining formula for `modSymBendingStrain`. -/
theorem modSymBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    modSymBendingStrain X x ξ = (stretchNorm X x ξ)⁻¹ • symBendingStrain X x ξ := by rfl

/-- Pointwise evaluation of `modSymBendingStrain`. -/
@[grind =]
theorem modSymBendingStrain_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    modSymBendingStrain X x ξ v = (stretchNorm X x ξ)⁻¹ • symBendingStrain X x ξ v := by rfl

/-- Ambient dyadic representation $\widetilde{\mathbf{K}}_{\mathrm{mod,amb}} =
|\mathbf{U}|^{-1}\widetilde{\mathbf{K}}_{\mathrm{amb}}$ on $\mathbb{R}^3$. -/
def ambientModUnsymBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) : ℝ³ →ₗ[ℝ] ℝ³ :=
  (stretchNorm X x ξ)⁻¹ • ambientUnsymBendingStrain X x ξ

/-- Defining formula for `ambientModUnsymBendingStrain`. -/
theorem ambientModUnsymBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientModUnsymBendingStrain X x ξ =
      (stretchNorm X x ξ)⁻¹ • ambientUnsymBendingStrain X x ξ := by rfl

/-- Ambient dyadic representation $\check{\mathbf{K}}_{\mathrm{mod,amb}} =
|\mathbf{U}|^{-1}\check{\mathbf{K}}_{\mathrm{amb}}$ on $\mathbb{R}^3$. -/
def ambientModSymBendingStrain (X x : ℝ² → ℝ³) (ξ : ℝ²) : ℝ³ →ₗ[ℝ] ℝ³ :=
  (stretchNorm X x ξ)⁻¹ • ambientSymBendingStrain X x ξ

/-- Defining formula for `ambientModSymBendingStrain`. -/
theorem ambientModSymBendingStrain_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientModSymBendingStrain X x ξ =
      (stretchNorm X x ξ)⁻¹ • ambientSymBendingStrain X x ξ := by rfl

/-- Ambient compatibility of `modUnsymBendingStrain` with `ambientModUnsymBendingStrain`. -/
theorem coe_modUnsymBendingStrain_apply {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx : ParametricSurface.normalCross x ξ ≠ 0) (v : tangentPlane X ξ) :
    (modUnsymBendingStrain X x ξ v : ℝ³) = ambientModUnsymBendingStrain X x ξ v.1 := by
  rw [modUnsymBendingStrain_apply, SetLike.val_smul, coe_unsymBendingStrain_apply hX hx,
    ambientModUnsymBendingStrain_def, LinearMap.smul_apply]

/-- Ambient compatibility of `modSymBendingStrain` with `ambientModSymBendingStrain`. -/
theorem coe_modSymBendingStrain_apply {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx : ParametricSurface.normalCross x ξ ≠ 0) (v : tangentPlane X ξ) :
    (modSymBendingStrain X x ξ v : ℝ³) = ambientModSymBendingStrain X x ξ v.1 := by
  rw [modSymBendingStrain_apply, SetLike.val_smul, coe_symBendingStrain_apply hX hx,
    ambientModSymBendingStrain_def, LinearMap.smul_apply]

/-- At a $C^2$ regular deformed point, $\check{\mathbf{K}}_{\mathrm{mod}} =
(\widetilde{\mathbf{K}}_{\mathrm{mod}})_{\mathrm{sym}}$. -/
theorem modSymBendingStrain_eq_symPart_modUnsymBendingStrain {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    modSymBendingStrain X x ξ = symPart (modUnsymBendingStrain X x ξ) := by
  rw [modSymBendingStrain_def, modUnsymBendingStrain_def, symPart_smul,
    symBendingStrain_eq_symPart_unsymBendingStrain hx_c2 hx]

/-- At a $C^2$ regular deformed point, `modSymBendingStrain X x ξ` is symmetric on
`tangentPlane X ξ`. -/
theorem isSymmetric_modSymBendingStrain {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (modSymBendingStrain X x ξ).IsSymmetric := by
  rw [modSymBendingStrain_eq_symPart_modUnsymBendingStrain hx_c2 hx]
  exact isSymmetric_symPart _

/-- Self-adjointness $\check{\mathbf{K}}_{\mathrm{mod}}^T = \check{\mathbf{K}}_{\mathrm{mod}}$ at
a $C^2$ regular deformed point. -/
theorem adjoint_modSymBendingStrain {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (modSymBendingStrain X x ξ).adjoint = modSymBendingStrain X x ξ :=
  (isSymmetric_modSymBendingStrain hx_c2 hx).adjoint_eq

/-- Equivalence between $|\mathbf{U}|^{-1}$ and $(\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2}$. -/
theorem inv_stretchNorm_eq_rpow_trace (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    1 / stretchNorm X x ξ =
      (LinearMap.trace ℝ (tangentPlane X ξ)
        ((defGrad X x ξ).adjoint.comp (defGrad X x ξ))) ^ (-(1 / 2 : ℝ)) := by
  have htr_nonneg :
      0 ≤ LinearMap.trace ℝ (tangentPlane X ξ)
        ((defGrad X x ξ).adjoint.comp (defGrad X x ξ)) := by
    rw [← stretchNorm_sq_eq_trace_adjoint_defGrad_comp_defGrad]
    exact sq_nonneg _
  rw [one_div, stretchNorm_eq_sqrt_trace_adjoint_defGrad_comp_defGrad, Real.sqrt_eq_rpow,
    Real.rpow_neg htr_nonneg]

/-- **Modified unsymmetric KSB expansion (stretch-norm form).** At $C^2$ regular reference and
deformed configurations, $\widetilde{\mathbf{K}}_{\mathrm{mod}}$ equals $|\mathbf{U}|^{-1}$ times
the convected dyadic sum of $\widetilde{\mathbf{K}}$. -/
theorem modUnsymBendingStrain_eq_inv_stretchNorm_smul_sum_dyad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    modUnsymBendingStrain X x ξ =
      (1 / stretchNorm X x ξ) •
        ∑ α : Fin 2, ∑ β : Fin 2,
          (⟪tangentBasisVec X ξ α,
              rightStretch X x ξ ((polarRotation X x ξ).adjoint
                ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩)⟫_ℝ -
            ⟪tangentBasisVec X ξ α,
              rightStretch X x ξ
                ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ) •
          dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  rw [modUnsymBendingStrain_def, one_div, unsymBendingStrain_eq_sum_dyad hX_c2 hX hx_c2 hx]

/-- **Modified unsymmetric KSB expansion (trace-power form).** At $C^2$ regular reference and
deformed configurations, $\widetilde{\mathbf{K}}_{\mathrm{mod}}$ equals
$(\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2} \sum_{\alpha,\beta} (\mathbf{x}_{,\alpha}\cdot
\mathbf{n}_{,\beta} - \mathbf{E}_\alpha\cdot\mathbf{U}\cdot\mathbf{N}_{,\beta})
\mathbf{E}^\alpha\otimes\mathbf{E}^\beta$. -/
theorem modUnsymBendingStrain_eq_rpow_trace_smul_sum_dyad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    modUnsymBendingStrain X x ξ =
      (LinearMap.trace ℝ (tangentPlane X ξ)
          ((defGrad X x ξ).adjoint.comp (defGrad X x ξ))) ^ (-(1 / 2 : ℝ)) •
        ∑ α : Fin 2, ∑ β : Fin 2,
          (⟪ParametricSurface.paramTangent x ξ α, unitNormalDeriv x ξ β⟫_ℝ -
            ⟪tangentBasisVec X ξ α,
              rightStretch X x ξ
                ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ) •
          dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  rw [modUnsymBendingStrain_def, ← one_div, inv_stretchNorm_eq_rpow_trace,
    unsymBendingStrain_eq_sum_dyad_paramTangent hX_c2 hX hx_c2 hx]

/-- **Modified symmetric KSB expansion (stretch-norm form).** At $C^2$ regular reference and
deformed configurations, $\check{\mathbf{K}}_{\mathrm{mod}}$ equals $|\mathbf{U}|^{-1}$ times the
convected dyadic sum of $\check{\mathbf{K}}$. -/
theorem modSymBendingStrain_eq_inv_stretchNorm_smul_sum_dyad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    modSymBendingStrain X x ξ =
      (1 / stretchNorm X x ξ) •
        ∑ α : Fin 2, ∑ β : Fin 2,
          (⟪tangentBasisVec X ξ α,
              rightStretch X x ξ ((polarRotation X x ξ).adjoint
                ⟨unitNormalDeriv x ξ β, unitNormalDeriv_mem_tangentPlane hx_c2 hx β⟩)⟫_ℝ -
            (1 / 2 : ℝ) *
              (⟪tangentBasisVec X ξ α,
                  rightStretch X x ξ
                    ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ +
                ⟪tangentBasisVec X ξ β,
                  rightStretch X x ξ
                    ⟨unitNormalDeriv X ξ α, unitNormalDeriv_mem_tangentPlane hX_c2 hX α⟩⟫_ℝ)) •
          dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  rw [modSymBendingStrain_def, one_div, symBendingStrain_eq_sum_dyad hX_c2 hX hx_c2 hx]

/-- **Modified symmetric KSB expansion (trace-power form).** At $C^2$ regular reference and
deformed configurations, $\check{\mathbf{K}}_{\mathrm{mod}}$ equals
$(\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2} \sum_{\alpha,\beta} (\mathbf{x}_{,\alpha}\cdot
\mathbf{n}_{,\beta} - \frac{1}{2}(\mathbf{E}_\alpha\cdot\mathbf{U}\cdot\mathbf{N}_{,\beta} +
\mathbf{E}_\beta\cdot\mathbf{U}\cdot\mathbf{N}_{,\alpha}))
\mathbf{E}^\alpha\otimes\mathbf{E}^\beta$. -/
theorem modSymBendingStrain_eq_rpow_trace_smul_sum_dyad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx_c2 : ContDiffAt ℝ 2 x ξ) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    modSymBendingStrain X x ξ =
      (LinearMap.trace ℝ (tangentPlane X ξ)
          ((defGrad X x ξ).adjoint.comp (defGrad X x ξ))) ^ (-(1 / 2 : ℝ)) •
        ∑ α : Fin 2, ∑ β : Fin 2,
          (⟪ParametricSurface.paramTangent x ξ α, unitNormalDeriv x ξ β⟫_ℝ -
            (1 / 2 : ℝ) *
              (⟪tangentBasisVec X ξ α,
                  rightStretch X x ξ
                    ⟨unitNormalDeriv X ξ β, unitNormalDeriv_mem_tangentPlane hX_c2 hX β⟩⟫_ℝ +
                ⟪tangentBasisVec X ξ β,
                  rightStretch X x ξ
                    ⟨unitNormalDeriv X ξ α, unitNormalDeriv_mem_tangentPlane hX_c2 hX α⟩⟫_ℝ)) •
          dyad (dualTangentVec X ξ α) (dualTangentVec X ξ β) := by
  rw [modSymBendingStrain_def, ← one_div, inv_stretchNorm_eq_rpow_trace,
    symBendingStrain_eq_sum_dyad_paramTangent hX_c2 hX hx_c2 hx]

end ModifiedBendingMeasures

/-! ### Pure-bending invariance on rigid motions and identical surfaces -/

section PureBendingAndRigidMotion

private theorem fderiv_linearIsometry_comp_add_const (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (f : ℝ² → ℝ³) (q : ℝ²) :
    fderiv ℝ (fun p ↦ Q (f p) + c) q = Q.toContinuousLinearMap.comp (fderiv ℝ f q) := by
  let Qeq : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := Q.toLinearIsometryEquiv rfl
  rw [fderiv_add_const]
  by_cases hf : DifferentiableAt ℝ f q
  · exact (Q.toContinuousLinearMap.hasFDerivAt.comp q hf.hasFDerivAt).fderiv
  · have hQf : ¬ DifferentiableAt ℝ (fun p ↦ Q (f p)) q := by
      intro hd
      have hback : DifferentiableAt ℝ (fun p ↦ Qeq.symm (Q (f p))) q :=
        Qeq.symm.toContinuousLinearMap.differentiableAt.comp q hd
      have hfun : (fun p ↦ Qeq.symm (Q (f p))) = f := by
        funext p
        exact Qeq.symm_apply_apply (f p)
      rw [hfun] at hback
      exact hf hback
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hQf,
      ContinuousLinearMap.comp_zero]

private theorem paramTangent_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (X : ℝ² → ℝ³) (q : ℝ²) (i : Fin 2) :
    ParametricSurface.paramTangent (fun p ↦ Q (X p) + c) q i =
      Q (ParametricSurface.paramTangent X q i) := by
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    fderiv_linearIsometry_comp_add_const]
  rfl

private theorem normalCross_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) (X : ℝ² → ℝ³) (q : ℝ²) :
    ParametricSurface.normalCross (fun p ↦ Q (X p) + c) q =
      Q (ParametricSurface.normalCross X q) := by
  rw [ParametricSurface.normalCross_def, ParametricSurface.normalCross_def,
    paramTangent_rigidMotion, paramTangent_rigidMotion, hQ]

private theorem unitNormal_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) (X : ℝ² → ℝ³) (q : ℝ²) :
    ParametricSurface.unitNormal (fun p ↦ Q (X p) + c) q =
      Q (ParametricSurface.unitNormal X q) := by
  rw [ParametricSurface.unitNormal_def, ParametricSurface.unitNormal_def,
    normalCross_rigidMotion Q hQ c X q, Q.norm_map, map_smul]

private theorem unitNormalDeriv_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) (X : ℝ² → ℝ³) (ξ : ℝ²) (β : Fin 2) :
    unitNormalDeriv (fun p ↦ Q (X p) + c) ξ β = Q (unitNormalDeriv X ξ β) := by
  have hfn : ParametricSurface.unitNormal (fun p ↦ Q (X p) + c) =
      fun p ↦ Q (ParametricSurface.unitNormal X p) + 0 := by
    funext p
    rw [unitNormal_rigidMotion Q hQ c X p, add_zero]
  rw [unitNormalDeriv_def, unitNormalDeriv_def, hfn, fderiv_linearIsometry_comp_add_const]
  rfl

private theorem firstFundForm_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (X : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.firstFundForm (fun p ↦ Q (X p) + c) ξ =
      ParametricSurface.firstFundForm X ξ := by
  ext i j
  rw [ParametricSurface.firstFundForm_apply, ParametricSurface.firstFundForm_apply,
    paramTangent_rigidMotion, paramTangent_rigidMotion, Q.inner_map_map]

private theorem dualTangent_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (X : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    dualTangent (fun p ↦ Q (X p) + c) ξ α = Q (dualTangent X ξ α) := by
  rw [dualTangent_def, dualTangent_def, ParametricSurface.invFirstFundForm_def,
    ParametricSurface.invFirstFundForm_def, firstFundForm_rigidMotion, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, paramTangent_rigidMotion]

private def rigidTangentIso (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³) (X : ℝ² → ℝ³) (ξ : ℝ²) :
    tangentPlane X ξ ≃ₗᵢ[ℝ] tangentPlane (fun p ↦ Q (X p) + c) ξ :=
  let Qeq : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := Q.toLinearIsometryEquiv rfl
  let x : ℝ² → ℝ³ := fun p ↦ Q (X p) + c
  { toFun := fun v ↦
      ⟨Q v.1, by
        rcases v.2 with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        change (fderiv ℝ x ξ : ℝ² →ₗ[ℝ] ℝ³) w = Q v.1
        rw [fderiv_linearIsometry_comp_add_const]
        exact congrArg Q hw⟩
    invFun := fun w ↦
      ⟨Qeq.symm w.1, by
        rcases w.2 with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        change (fderiv ℝ X ξ : ℝ² →ₗ[ℝ] ℝ³) u = Qeq.symm w.1
        have hu' : Q ((fderiv ℝ X ξ : ℝ² →ₗ[ℝ] ℝ³) u) = w.1 := by
          change (fderiv ℝ x ξ : ℝ² →ₗ[ℝ] ℝ³) u = w.1 at hu
          rw [fderiv_linearIsometry_comp_add_const] at hu
          exact hu
        rw [← hu']
        exact (Qeq.symm_apply_apply _).symm⟩
    left_inv := fun v ↦ Subtype.ext (Qeq.symm_apply_apply v.1)
    right_inv := fun w ↦ Subtype.ext (Qeq.apply_symm_apply w.1)
    map_add' := fun u v ↦ Subtype.ext (Q.map_add u.1 v.1)
    map_smul' := fun r v ↦ Subtype.ext (Q.map_smul r v.1)
    norm_map' := fun v ↦ Q.norm_map v.1 }

private theorem rigidTangentIso_tangentBasisVec (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (X : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    rigidTangentIso Q c X ξ (tangentBasisVec X ξ α) =
      tangentBasisVec (fun p ↦ Q (X p) + c) ξ α := by
  apply Subtype.ext
  change Q (tangentBasisVec X ξ α : ℝ³) = (tangentBasisVec (fun p ↦ Q (X p) + c) ξ α : ℝ³)
  rw [coe_tangentBasisVec, coe_tangentBasisVec]
  exact (paramTangent_rigidMotion Q c X ξ α).symm

private theorem rigidTangentIso_dualTangentVec (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (X : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    rigidTangentIso Q c X ξ (dualTangentVec X ξ α) =
      dualTangentVec (fun p ↦ Q (X p) + c) ξ α := by
  apply Subtype.ext
  change Q (dualTangentVec X ξ α : ℝ³) = (dualTangentVec (fun p ↦ Q (X p) + c) ξ α : ℝ³)
  rw [coe_dualTangentVec, coe_dualTangentVec]
  exact (dualTangent_rigidMotion Q c X ξ α).symm

private theorem orthogonalProjectionOnto_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (X : ℝ² → ℝ³) (ξ : ℝ²) (u : ℝ³) :
    (tangentPlane (fun p ↦ Q (X p) + c) ξ).orthogonalProjectionOnto (Q u) =
      rigidTangentIso Q c X ξ ((tangentPlane X ξ).orthogonalProjectionOnto u) := by
  let x : ℝ² → ℝ³ := fun p ↦ Q (X p) + c
  let Qtan := rigidTangentIso Q c X ξ
  let p₁ := (tangentPlane x ξ).orthogonalProjectionOnto (Q u)
  let p₂ := Qtan ((tangentPlane X ξ).orthogonalProjectionOnto u)
  have hp₁ : Q u - p₁.1 ∈ (tangentPlane x ξ)ᗮ := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.sub_starProjection_mem_orthogonal (Q u)
  have hp₂ : Q u - p₂.1 ∈ (tangentPlane x ξ)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    let v : tangentPlane X ξ := Qtan.symm ⟨w, hw⟩
    have hv : w = Q v.1 := by
      have hv_eq := congrArg Subtype.val (Qtan.apply_symm_apply ⟨w, hw⟩)
      exact hv_eq.symm
    have hpu : u - ((tangentPlane X ξ).orthogonalProjectionOnto u : ℝ³) ∈ (tangentPlane X ξ)ᗮ := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.sub_starProjection_mem_orthogonal u
    have horth := (Submodule.mem_orthogonal' _ _).mp hpu v.1 v.2
    have hp2_coe : p₂.1 = Q ((tangentPlane X ξ).orthogonalProjectionOnto u : ℝ³) := rfl
    rw [hv, hp2_coe, ← map_sub, Q.inner_map_map, horth]
  have hdiff_mem : p₁.1 - p₂.1 ∈ tangentPlane x ξ := Submodule.sub_mem _ p₁.2 p₂.2
  have hdiff_orth : p₁.1 - p₂.1 ∈ (tangentPlane x ξ)ᗮ := by
    have hsub : (Q u - p₂.1) - (Q u - p₁.1) = p₁.1 - p₂.1 := by abel
    rw [← hsub]
    exact Submodule.sub_mem _ hp₂ hp₁
  have hdiff_zero : p₁.1 - p₂.1 = 0 :=
    (Submodule.eq_bot_iff _).mp (Submodule.inf_orthogonal_eq_bot (tangentPlane x ξ)) _
      ⟨hdiff_mem, hdiff_orth⟩
  exact Subtype.ext (sub_eq_zero.mp hdiff_zero)

private theorem defGrad_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    defGrad X (fun p ↦ Q (X p) + c) ξ = (rigidTangentIso Q c X ξ).toLinearMap := by
  apply (convectedBasis hX).ext
  intro α
  simp only [convectedBasis_apply, defGrad_tangentBasisVec hX]
  exact (rigidTangentIso_tangentBasisVec Q c X ξ α).symm

private theorem polarRotation_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    polarRotation X (fun p ↦ Q (X p) + c) ξ = (rigidTangentIso Q c X ξ).toLinearMap ∧
      rightStretch X (fun p ↦ Q (X p) + c) ξ = LinearMap.id := by
  let x : ℝ² → ℝ³ := fun p ↦ Q (X p) + c
  have hx : ParametricSurface.normalCross x ξ ≠ 0 := by
    rw [normalCross_rigidMotion Q hQ c X ξ]
    exact fun h0 ↦ hX (Q.injective (by rwa [map_zero]))
  have hId_pos : (LinearMap.id : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ).IsPositive :=
    ⟨fun _ _ ↦ rfl, fun v ↦ by simp⟩
  have hcomp :
      (rigidTangentIso Q c X ξ).toLinearIsometry.toLinearMap.comp LinearMap.id =
        defGrad X x ξ := by
    rw [LinearMap.comp_id]
    exact (defGrad_rigidMotion Q c hX).symm
  have huniq := right_polar_unique hX hx hId_pos (rigidTangentIso Q c X ξ).toLinearIsometry hcomp
  exact ⟨huniq.1.symm, huniq.2.symm⟩

private theorem curvatureTensor_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) (X : ℝ² → ℝ³) (ξ : ℝ²) :
    curvatureTensor (fun p ↦ Q (X p) + c) ξ =
      (rigidTangentIso Q c X ξ).toLinearMap.comp
        ((curvatureTensor X ξ).comp (rigidTangentIso Q c X ξ).symm.toLinearMap) := by
  let Qtan := rigidTangentIso Q c X ξ
  ext1 v
  rw [curvatureTensor_apply, LinearMap.comp_apply, LinearMap.comp_apply, curvatureTensor_apply,
    map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, unitNormalDeriv_rigidMotion Q hQ c X ξ β, orthogonalProjectionOnto_rigidMotion,
    ← rigidTangentIso_dualTangentVec Q c X ξ β]
  congr 1
  change ⟪Qtan (dualTangentVec X ξ β), v⟫_ℝ = ⟪dualTangentVec X ξ β, Qtan.symm v⟫_ℝ
  rw [← Qtan.inner_map_map (dualTangentVec X ξ β) (Qtan.symm v), Qtan.apply_symm_apply]

/-- **Pure-bending invariance under Euclidean rigid motions.** Under any orientation-preserving
rigid motion $\mathbf{x} = \mathbf{Q}\circ\mathbf{X} + \mathbf{c}$ (where $\mathbf{Q}$ is a
cross-product-preserving linear isometry of $\mathbb{R}^3$), `polarBendingStrain` vanishes
identically at every regular point of $\mathbf{X}$. -/
theorem polarBendingStrain_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    polarBendingStrain X (fun p ↦ Q (X p) + c) ξ = 0 := by
  let Qtan := rigidTangentIso Q c X ξ
  have hr := (polarRotation_rigidMotion Q hQ c hX).1
  have hf := defGrad_rigidMotion Q c hX
  have hb := curvatureTensor_rigidMotion Q hQ c X ξ
  rw [polarBendingStrain_def, hr, hf, hb, Qtan.adjoint_toLinearMap_eq_symm]
  ext1 v
  change Qtan.symm (Qtan (curvatureTensor X ξ (Qtan.symm (Qtan v)))) - curvatureTensor X ξ v = 0
  simp

/-- **Pure-bending invariance under Euclidean rigid motions.** `unsymBendingStrain` vanishes
identically under any cross-product-preserving rigid motion
$\mathbf{x} = \mathbf{Q}\circ\mathbf{X} + \mathbf{c}$ at every regular point of $\mathbf{X}$. -/
theorem unsymBendingStrain_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    unsymBendingStrain X (fun p ↦ Q (X p) + c) ξ = 0 := by
  rw [unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain,
    polarBendingStrain_rigidMotion Q hQ c hX, LinearMap.comp_zero]

/-- **Pure-bending invariance under Euclidean rigid motions.** `modUnsymBendingStrain` vanishes
identically under any cross-product-preserving rigid motion
$\mathbf{x} = \mathbf{Q}\circ\mathbf{X} + \mathbf{c}$ at every regular point of $\mathbf{X}$. -/
theorem modUnsymBendingStrain_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modUnsymBendingStrain X (fun p ↦ Q (X p) + c) ξ = 0 := by
  rw [modUnsymBendingStrain_def, unsymBendingStrain_rigidMotion Q hQ c hX, smul_zero]

/-- **Pure-bending invariance under Euclidean rigid motions.** `symBendingStrain` vanishes
identically under any cross-product-preserving rigid motion
$\mathbf{x} = \mathbf{Q}\circ\mathbf{X} + \mathbf{c}$ at every $C^2$ regular point of
$\mathbf{X}$. -/
theorem symBendingStrain_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    symBendingStrain X (fun p ↦ Q (X p) + c) ξ = 0 := by
  have hQx : ContDiffAt ℝ 2 (fun p ↦ Q (X p)) ξ :=
    Q.toContinuousLinearMap.contDiff.contDiffAt.comp ξ hX_c2
  have hx_c2 : ContDiffAt ℝ 2 (fun p ↦ Q (X p) + c) ξ :=
    hQx.add contDiffAt_const
  have hx : ParametricSurface.normalCross (fun p ↦ Q (X p) + c) ξ ≠ 0 := by
    rw [normalCross_rigidMotion Q hQ c X ξ]
    exact fun h0 ↦ hX (Q.injective (by rwa [map_zero]))
  rw [symBendingStrain_eq_symPart_unsymBendingStrain hx_c2 hx,
    unsymBendingStrain_rigidMotion Q hQ c hX, symPart_zero]

/-- **Pure-bending invariance under Euclidean rigid motions.** `modSymBendingStrain` vanishes
identically under any cross-product-preserving rigid motion
$\mathbf{x} = \mathbf{Q}\circ\mathbf{X} + \mathbf{c}$ at every $C^2$ regular point of
$\mathbf{X}$. -/
theorem modSymBendingStrain_rigidMotion (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modSymBendingStrain X (fun p ↦ Q (X p) + c) ξ = 0 := by
  rw [modSymBendingStrain_def, symBendingStrain_rigidMotion Q hQ c hX_c2 hX, smul_zero]

/-- Vanishing of `polarBendingStrain` under pure ambient translation `x = fun q ↦ X q + c`. -/
theorem polarBendingStrain_add_const (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    polarBendingStrain X (fun q ↦ X q + c) ξ = 0 :=
  polarBendingStrain_rigidMotion LinearIsometry.id (fun _ _ ↦ rfl) c hX

/-- Vanishing of `unsymBendingStrain` under pure ambient translation `x = fun q ↦ X q + c`. -/
theorem unsymBendingStrain_add_const (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    unsymBendingStrain X (fun q ↦ X q + c) ξ = 0 :=
  unsymBendingStrain_rigidMotion LinearIsometry.id (fun _ _ ↦ rfl) c hX

/-- Vanishing of `modUnsymBendingStrain` under pure ambient translation `x = fun q ↦ X q + c`. -/
theorem modUnsymBendingStrain_add_const (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modUnsymBendingStrain X (fun q ↦ X q + c) ξ = 0 :=
  modUnsymBendingStrain_rigidMotion LinearIsometry.id (fun _ _ ↦ rfl) c hX

/-- Vanishing of `symBendingStrain` under pure ambient translation `x = fun q ↦ X q + c`. -/
theorem symBendingStrain_add_const (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    symBendingStrain X (fun q ↦ X q + c) ξ = 0 :=
  symBendingStrain_rigidMotion LinearIsometry.id (fun _ _ ↦ rfl) c hX_c2 hX

/-- Vanishing of `modSymBendingStrain` under pure ambient translation `x = fun q ↦ X q + c`. -/
theorem modSymBendingStrain_add_const (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modSymBendingStrain X (fun q ↦ X q + c) ξ = 0 :=
  modSymBendingStrain_rigidMotion LinearIsometry.id (fun _ _ ↦ rfl) c hX_c2 hX

/-- Vanishing of `polarBendingStrain` under a cross-product-preserving linear isometry
`x = Q ∘ X`. -/
theorem polarBendingStrain_comp_isometry (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    polarBendingStrain X (Q ∘ X) ξ = 0 := by
  simpa only [Function.comp_def, add_zero] using polarBendingStrain_rigidMotion Q hQ 0 hX

/-- Vanishing of `unsymBendingStrain` under a cross-product-preserving linear isometry
`x = Q ∘ X`. -/
theorem unsymBendingStrain_comp_isometry (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    unsymBendingStrain X (Q ∘ X) ξ = 0 := by
  simpa only [Function.comp_def, add_zero] using unsymBendingStrain_rigidMotion Q hQ 0 hX

/-- Vanishing of `modUnsymBendingStrain` under a cross-product-preserving linear isometry
`x = Q ∘ X`. -/
theorem modUnsymBendingStrain_comp_isometry (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modUnsymBendingStrain X (Q ∘ X) ξ = 0 := by
  simpa only [Function.comp_def, add_zero] using modUnsymBendingStrain_rigidMotion Q hQ 0 hX

/-- Vanishing of `symBendingStrain` under a cross-product-preserving linear isometry
`x = Q ∘ X`. -/
theorem symBendingStrain_comp_isometry (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    symBendingStrain X (Q ∘ X) ξ = 0 := by
  simpa only [Function.comp_def, add_zero] using symBendingStrain_rigidMotion Q hQ 0 hX_c2 hX

/-- Vanishing of `modSymBendingStrain` under a cross-product-preserving linear isometry
`x = Q ∘ X`. -/
theorem modSymBendingStrain_comp_isometry (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modSymBendingStrain X (Q ∘ X) ξ = 0 := by
  simpa only [Function.comp_def, add_zero] using modSymBendingStrain_rigidMotion Q hQ 0 hX_c2 hX

/-- On an identical regular configuration `x = X`, `polarBendingStrain` vanishes. -/
@[simp]
theorem polarBendingStrain_self {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    polarBendingStrain X X ξ = 0 := by
  simpa only [add_zero] using polarBendingStrain_add_const 0 hX

/-- On an identical regular configuration `x = X`, `unsymBendingStrain` vanishes. -/
@[simp]
theorem unsymBendingStrain_self {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    unsymBendingStrain X X ξ = 0 := by
  simpa only [add_zero] using unsymBendingStrain_add_const 0 hX

/-- On an identical regular configuration `x = X`, `modUnsymBendingStrain` vanishes. -/
@[simp]
theorem modUnsymBendingStrain_self {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modUnsymBendingStrain X X ξ = 0 := by
  simpa only [add_zero] using modUnsymBendingStrain_add_const 0 hX

/-- On an identical $C^2$ regular configuration `x = X`, `symBendingStrain` vanishes. -/
@[simp]
theorem symBendingStrain_self {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    symBendingStrain X X ξ = 0 := by
  simpa only [add_zero] using symBendingStrain_add_const 0 hX_c2 hX

/-- On an identical $C^2$ regular configuration `x = X`, `modSymBendingStrain` vanishes. -/
@[simp]
theorem modSymBendingStrain_self {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modSymBendingStrain X X ξ = 0 := by
  simpa only [add_zero] using modSymBendingStrain_add_const 0 hX_c2 hX

end PureBendingAndRigidMotion

/-! ### Non-vanishing curved-shell benchmark witnesses -/

section CurvedShellWitnesses

private theorem curvatureTensor_flatPlaneParam_zero :
    curvatureTensor ParametricSurface.flatPlaneParam 0 = 0 := by
  have hX : ParametricSurface.normalCross ParametricSurface.flatPlaneParam 0 ≠ 0 := by
    rw [← ParametricSurface.areaElement_ne_zero_iff, ParametricSurface.areaElement_flatPlaneParam]
    exact one_ne_zero
  have hN_const : ParametricSurface.unitNormal ParametricSurface.flatPlaneParam =
      fun _ ↦ ParametricSurface.unitNormal ParametricSurface.flatPlaneParam 0 := by
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    have hfun : ParametricSurface.flatPlaneParam = fun p ↦
        P0 p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          P1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      funext p; ext k; fin_cases k <;> simp [ParametricSurface.flatPlaneParam_def, P0, P1]
    have hderiv : ∀ q : ℝ², fderiv ℝ ParametricSurface.flatPlaneParam q =
        P0.smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
          P1.smulRight (EuclideanSpace.single (1 : Fin 3) 1) := fun q ↦ by
      rw [hfun]
      exact ((P0.hasFDerivAt (x := q)).smul_const _).fun_add
        ((P1.hasFDerivAt (x := q)).smul_const _) |>.fderiv
    have hT : ∀ q : ℝ², ∀ i : Fin 2,
        ParametricSurface.paramTangent ParametricSurface.flatPlaneParam q i =
          ParametricSurface.paramTangent ParametricSurface.flatPlaneParam 0 i := fun q i ↦ by
      rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
        hderiv q, hderiv 0]
    funext q
    rw [ParametricSurface.unitNormal_def, ParametricSurface.unitNormal_def,
      ParametricSurface.normalCross_def, ParametricSurface.normalCross_def, hT q 0, hT q 1]
  have hNd : ∀ β : Fin 2, unitNormalDeriv ParametricSurface.flatPlaneParam 0 β = 0 := fun β ↦ by
    rw [unitNormalDeriv_def, hN_const, (hasFDerivAt_const _ 0).fderiv, zero_apply]
  rw [eq_sum_dyad_dualTangentVec hX (curvatureTensor ParametricSurface.flatPlaneParam 0)]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  rw [inner_tangentBasisVec_curvatureTensor_tangentBasisVec_eq_paramTangent hX, hNd β,
    inner_zero_right, zero_smul]

private theorem inner_e0_fTbf_flatPlane_parabolicCylinder_zero :
    ⟪tangentBasisVec ParametricSurface.flatPlaneParam 0 0,
        ((defGrad ParametricSurface.flatPlaneParam
            ParametricSurface.parabolicCylinderParam 0).adjoint.comp
          ((curvatureTensor ParametricSurface.parabolicCylinderParam 0).comp
            (defGrad ParametricSurface.flatPlaneParam
              ParametricSurface.parabolicCylinderParam 0)))
          (tangentBasisVec ParametricSurface.flatPlaneParam 0 0)⟫_ℝ = -1 := by
  have hX : ParametricSurface.normalCross ParametricSurface.flatPlaneParam 0 ≠ 0 := by
    rw [← ParametricSurface.areaElement_ne_zero_iff, ParametricSurface.areaElement_flatPlaneParam]
    exact one_ne_zero
  have hx_c2 : ContDiffAt ℝ 2 ParametricSurface.parabolicCylinderParam 0 :=
    ParametricSurface.contDiff_parabolicCylinderParam.contDiffAt
  have hx : ParametricSurface.normalCross ParametricSurface.parabolicCylinderParam 0 ≠ 0 :=
    ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  rw [inner_tangentBasisVec_adjoint_defGrad_comp_curvatureTensor_comp_defGrad_eq_paramTangent
    hX hx_c2 hx]
  let e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) 1
  have hγ : HasDerivAt (fun t : ℝ ↦ t • e0) e0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
  have hT0 : ParametricSurface.paramTangent ParametricSurface.parabolicCylinderParam 0 0 =
      toLp 2 ![1, 0, 0] := by
    have hcomp := (ParametricSurface.contDiff_parabolicCylinderParam.differentiable
      (by norm_num) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (zero_smul ℝ e0).symm
    have hfn : (fun t : ℝ ↦ ParametricSurface.parabolicCylinderParam (t • e0)) =
        fun t ↦ t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          ((1 / 2 : ℝ) * (t * t)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext t; ext k; fin_cases k <;> simp [ParametricSurface.parabolicCylinderParam_def, e0, sq]
    have hd1 := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t * t)) 0 0 := by
      have hsq := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (1 / 2 : ℝ)
      simpa using hsq
    have hd := hd1.fun_add (hd2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    have hpar : HasDerivAt (fun t : ℝ ↦ ParametricSurface.parabolicCylinderParam (t • e0))
        (toLp 2 ![1, 0, 0]) 0 := by
      rw [hfn]
      refine hd.congr_deriv ?_
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    rw [ParametricSurface.paramTangent_def]
    exact hcomp.unique hpar
  have hN0 : unitNormalDeriv ParametricSurface.parabolicCylinderParam 0 0 =
      toLp 2 ![-1, 0, 0] := by
    have hcomp := (differentiableAt_unitNormal hx_c2 hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
      (zero_smul ℝ e0).symm
    rw [unitNormalDeriv_def]
    exact hcomp.unique ParametricSurface.hasDerivAt_unitNormal_parabolicCylinderParam_zero
  rw [hT0, hN0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three]
  norm_num

/-- **Curved-shell benchmark (`unsymBendingStrain`).** Deforming the flat plane into the parabolic
cylinder yields a nonzero unsymmetric KSB bending measure at `0`. -/
theorem unsymBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero :
    unsymBendingStrain ParametricSurface.flatPlaneParam ParametricSurface.parabolicCylinderParam 0 ≠
      0 := by
  intro hzero
  have h0 := congrArg (fun L : tangentPlane ParametricSurface.flatPlaneParam 0 →ₗ[ℝ]
      tangentPlane ParametricSurface.flatPlaneParam 0 ↦
      ⟪tangentBasisVec ParametricSurface.flatPlaneParam 0 0,
        L (tangentBasisVec ParametricSurface.flatPlaneParam 0 0)⟫_ℝ) hzero
  rw [LinearMap.zero_apply, inner_zero_right, unsymBendingStrain_def, LinearMap.sub_apply,
    curvatureTensor_flatPlaneParam_zero, LinearMap.comp_zero, LinearMap.zero_apply, sub_zero,
    inner_e0_fTbf_flatPlane_parabolicCylinder_zero] at h0
  norm_num at h0

/-- **Curved-shell benchmark (`symBendingStrain`).** Deforming the flat plane into the parabolic
cylinder yields a nonzero symmetric KSB bending measure at `0`. -/
theorem symBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero :
    symBendingStrain ParametricSurface.flatPlaneParam ParametricSurface.parabolicCylinderParam 0 ≠
      0 := by
  intro hzero
  have h0 := congrArg (fun L : tangentPlane ParametricSurface.flatPlaneParam 0 →ₗ[ℝ]
      tangentPlane ParametricSurface.flatPlaneParam 0 ↦
      ⟪tangentBasisVec ParametricSurface.flatPlaneParam 0 0,
        L (tangentBasisVec ParametricSurface.flatPlaneParam 0 0)⟫_ℝ) hzero
  rw [LinearMap.zero_apply, inner_zero_right, symBendingStrain_def, LinearMap.sub_apply,
    curvatureTensor_flatPlaneParam_zero, LinearMap.comp_zero, symPart_zero,
    LinearMap.zero_apply, sub_zero, inner_e0_fTbf_flatPlane_parabolicCylinder_zero] at h0
  norm_num at h0

/-- **Curved-shell benchmark (`polarBendingStrain`).** Deforming the flat plane into the parabolic
cylinder yields a nonzero polar-rotation bending measure at `0`. -/
theorem polarBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero :
    polarBendingStrain ParametricSurface.flatPlaneParam ParametricSurface.parabolicCylinderParam 0 ≠
      0 := by
  intro hzero
  apply unsymBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero
  rw [unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain, hzero, LinearMap.comp_zero]

/-- **Curved-shell benchmark (`modUnsymBendingStrain`).** Deforming the flat plane into the
parabolic cylinder yields a nonzero modified unsymmetric KSB bending measure at `0`. -/
theorem modUnsymBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero :
    modUnsymBendingStrain ParametricSurface.flatPlaneParam ParametricSurface.parabolicCylinderParam
        0 ≠ 0 := by
  have hX : ParametricSurface.normalCross ParametricSurface.flatPlaneParam 0 ≠ 0 := by
    rw [← ParametricSurface.areaElement_ne_zero_iff, ParametricSurface.areaElement_flatPlaneParam]
    exact one_ne_zero
  have hx : ParametricSurface.normalCross ParametricSurface.parabolicCylinderParam 0 ≠ 0 :=
    ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  rw [modUnsymBendingStrain_def]
  exact smul_ne_zero (inv_ne_zero (stretchNorm_ne_zero_of_regular hX hx))
    unsymBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero

/-- **Curved-shell benchmark (`modSymBendingStrain`).** Deforming the flat plane into the
parabolic cylinder yields a nonzero modified symmetric KSB bending measure at `0`. -/
theorem modSymBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero :
    modSymBendingStrain ParametricSurface.flatPlaneParam ParametricSurface.parabolicCylinderParam
        0 ≠ 0 := by
  have hX : ParametricSurface.normalCross ParametricSurface.flatPlaneParam 0 ≠ 0 := by
    rw [← ParametricSurface.areaElement_ne_zero_iff, ParametricSurface.areaElement_flatPlaneParam]
    exact one_ne_zero
  have hx : ParametricSurface.normalCross ParametricSurface.parabolicCylinderParam 0 ≠ 0 :=
    ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  rw [modSymBendingStrain_def]
  exact smul_ne_zero (inv_ne_zero (stretchNorm_ne_zero_of_regular hX hx))
    symBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero

end CurvedShellWitnesses

end Papers.arxiv_2403_00779

end
