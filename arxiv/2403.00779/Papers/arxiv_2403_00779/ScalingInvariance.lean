module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "Mid-surface scaling
   invariance of some bending strain measures", arXiv:2403.00779,
   https://arxiv.org/abs/2403.00779v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00779.BendingMeasures
public import Papers.arxiv_2403_00779.ScaledKinematics

/-!
# Mid-Surface Scaling Invariance of Nonlinear Pure Bending Strain Measures

This module formalizes the main scaling, invariance, and non-invariance theorems of Amit Acharya,
*Mid-surface scaling invariance of some bending strain measures* (`arXiv:2403.00779`), in Lean with
standard axioms on parametrized mid-surfaces $\mathbf{X}, \mathbf{x} : \mathbb{R}^2 \to
\mathbb{R}^3$, connecting `Papers.arxiv_2403_00779.BendingMeasures` and
`Papers.arxiv_2403_00779.ScaledKinematics`:

1. **Mid-surface scaling laws for $\widetilde{\mathbf{K}}$, $\check{\mathbf{K}}$, and
   $\overline{\mathbf{K}}$**: under $\mathbf{x} \mapsto a\mathbf{x}$ with $0 < a \in \mathbb{R}$,
   $\widetilde{\mathbf{K}} \mapsto a\widetilde{\mathbf{K}}$
   (`unsymBendingStrain_scaleSurface_of_pos`), $\check{\mathbf{K}} \mapsto a\check{\mathbf{K}}$
   (`symBendingStrain_scaleSurface_of_pos`), and $\overline{\mathbf{K}} \mapsto
   \overline{\mathbf{K}}$ (`polarBendingStrain_scaleSurface_of_pos`), together with their ambient
   $\mathbb{R}^3 \to_{\mathbb{R}} \mathbb{R}^3$ dyadic counterparts and sharpness of the positivity
   condition $0 < a$ under orientation-reversing scalings $a < 0$.
2. **Mid-surface scaling invariance of the modified KSB measures
   $\widetilde{\mathbf{K}}_{\mathrm{mod}}$ and $\check{\mathbf{K}}_{\mathrm{mod}}$**: exact
   invariance $\widetilde{\mathbf{K}}_{\mathrm{mod}}(a\mathbf{x}) =
   \widetilde{\mathbf{K}}_{\mathrm{mod}}(\mathbf{x})$
   (`modUnsymBendingStrain_scaleSurface_of_pos`) and
   $\check{\mathbf{K}}_{\mathrm{mod}}(a\mathbf{x}) = \check{\mathbf{K}}_{\mathrm{mod}}(\mathbf{x})$
   (`modSymBendingStrain_scaleSurface_of_pos`) for $0 < a$, ambient counterparts, scaling of the
   trace-power prefactor $(\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2} \mapsto a^{-1}
   (\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2}$, and combined regular non-degeneracy pairing
   invariance with strict positivity $0 < |\mathbf{U}|$.
3. **Non-invariance under non-unit scaling and vanishing under similarity motions**: sharp
   fixed-point equivalences showing that for $0 < a$ and $a \neq 1$, $\widetilde{\mathbf{K}}$ and
   $\check{\mathbf{K}}$ are invariant under $\mathbf{x} \mapsto a\mathbf{x}$ if and only if they
   vanish, vanishing equivalences among $\overline{\mathbf{K}}$, $\widetilde{\mathbf{K}}$, and
   $\widetilde{\mathbf{K}}_{\mathrm{mod}}$ at regular pairs, and exact vanishing of all five pure
   bending measures under uniform mid-surface dilations and orientation-preserving Euclidean
   similarity motions $\mathbf{x} = a\,\mathbf{Q}\circ\mathbf{X} + \mathbf{c}$ ($0 < a$).
4. **Concrete plate, curved-shell, and anisotropic-stretch witnesses**:
   - Bending a flat plate into a parabolic cylinder at $\xi = 0$,
   - Unbending a genuinely curved parabolic-cylinder shell ($\mathbf{B} \neq 0$) into a flat sheet
     at $\xi = 0$, and
   - Bending at $\xi = (1, 0)$ with genuinely anisotropic right stretch tensor $\mathbf{U}$ having
     distinct principal stretches $\sqrt{2}$ and $1$ ($\mathbf{U} \neq c\,\mathrm{id}$,
     $|\mathbf{U}| = \sqrt{3}$),
   simultaneously verifying linear scaling and non-invariance of $\widetilde{\mathbf{K}},
   \check{\mathbf{K}}$ alongside exact invariance and non-vanishing of $\overline{\mathbf{K}},
   \widetilde{\mathbf{K}}_{\mathrm{mod}}, \check{\mathbf{K}}_{\mathrm{mod}}$ for every $0 < a \neq
   1$.

## Main declarations

- `Papers.arxiv_2403_00779.polarBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.unsymBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.symBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.ambientPolarBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.ambientUnsymBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.ambientSymBendingStrain_scaleSurface_of_pos`.
- `Papers.arxiv_2403_00779.modUnsymBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.modSymBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.ambientModUnsymBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.ambientModSymBendingStrain_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.bendingStrain_scaling_laws_of_pos`,
  `Papers.arxiv_2403_00779.scaling_invariance_of_regular`.
- `Papers.arxiv_2403_00779.unsymBendingStrain_scaleSurface_eq_iff`,
  `Papers.arxiv_2403_00779.symBendingStrain_scaleSurface_eq_iff`,
  `Papers.arxiv_2403_00779.unsymBendingStrain_scaleSurface_ne_of_ne_zero`,
  `Papers.arxiv_2403_00779.symBendingStrain_scaleSurface_ne_of_ne_zero`,
  `Papers.arxiv_2403_00779.polarBendingStrain_similarity_of_pos`.
- `Papers.arxiv_2403_00779.plate_bending_scaling_witness`,
  `Papers.arxiv_2403_00779.curved_shell_scaling_witness`,
  `Papers.arxiv_2403_00779.rightStretch_flatPlane_parabolicCylinder_one_zero_ne_smul_id`,
  `Papers.arxiv_2403_00779.anisotropic_stretch_scaling_witness`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2403.00779v3`):
- Mid-surface scaling $\mathbf{x} \to a\mathbf{x}$, $0 < a \in \mathbb{R}$ (lines 99–103) and
  resulting transformation laws $\widetilde{\mathbf{K}} \to a\widetilde{\mathbf{K}}$,
  $\check{\mathbf{K}} \to a\check{\mathbf{K}}$, $\overline{\mathbf{K}} \to \overline{\mathbf{K}}$
  (lines 109–113).
- Modified scaling-invariant bending strain measures $\widetilde{\mathbf{K}}_{\mathrm{mod}}$ and
  $\check{\mathbf{K}}_{\mathrm{mod}}$ in equations `(2a)` and
  `(2b)` (`\label{eq:sym_gen_KSB_mod}`, lines 113–126).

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

/-! ### Mid-surface scaling laws for $\widetilde{\mathbf{K}}$, $\check{\mathbf{K}}$, and
$\overline{\mathbf{K}}$ -/

section UnmodifiedScalingLaws

/-- **Mid-surface scaling invariance of $\overline{\mathbf{K}}$.** Under any positive mid-surface
scaling $\mathbf{x} \mapsto a\mathbf{x}$ ($0 < a$), the polar-rotation pure bending strain measure
`polarBendingStrain` is invariant: $\overline{\mathbf{K}}(a\mathbf{x}) =
\overline{\mathbf{K}}(\mathbf{x})$. -/
theorem polarBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    polarBendingStrain X (scaleSurface a x) ξ = polarBendingStrain X x ξ := by
  rw [polarBendingStrain_def, pullback_curvature_polarRotation_scaleSurface_of_pos ha,
    ← polarBendingStrain_def]

/-- Pointwise evaluation of `polarBendingStrain` under positive mid-surface scaling. -/
theorem polarBendingStrain_scaleSurface_apply_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) (v : tangentPlane X ξ) :
    polarBendingStrain X (scaleSurface a x) ξ v = polarBendingStrain X x ξ v :=
  LinearMap.congr_fun (polarBendingStrain_scaleSurface_of_pos ha X x ξ) v

/-- **Mid-surface scaling law for $\widetilde{\mathbf{K}}$.** Under any positive mid-surface
scaling $\mathbf{x} \mapsto a\mathbf{x}$ ($0 < a$), the unsymmetric generalized KSB bending strain
measure scales linearly: $\widetilde{\mathbf{K}}(a\mathbf{x}) =
a\,\widetilde{\mathbf{K}}(\mathbf{x})$. -/
theorem unsymBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    unsymBendingStrain X (scaleSurface a x) ξ = a • unsymBendingStrain X x ξ := by
  rw [unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain,
    rightStretch_scaleSurface_of_pos ha, polarBendingStrain_scaleSurface_of_pos ha,
    LinearMap.smul_comp, ← unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain]

/-- Pointwise evaluation of `unsymBendingStrain` under positive mid-surface scaling. -/
theorem unsymBendingStrain_scaleSurface_apply_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) (v : tangentPlane X ξ) :
    unsymBendingStrain X (scaleSurface a x) ξ v = a • unsymBendingStrain X x ξ v :=
  LinearMap.congr_fun (unsymBendingStrain_scaleSurface_of_pos ha X x ξ) v

/-- **Mid-surface scaling law for $\check{\mathbf{K}}$.** Under any positive mid-surface scaling
$\mathbf{x} \mapsto a\mathbf{x}$ ($0 < a$), the symmetric generalized KSB bending strain measure
scales linearly: $\check{\mathbf{K}}(a\mathbf{x}) = a\,\check{\mathbf{K}}(\mathbf{x})$. -/
theorem symBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    symBendingStrain X (scaleSurface a x) ξ = a • symBendingStrain X x ξ := by
  rw [symBendingStrain_def, pullback_curvature_defGrad_scaleSurface ha.ne',
    rightStretch_scaleSurface_of_pos ha, LinearMap.smul_comp, symPart_smul, ← smul_sub,
    ← symBendingStrain_def]

/-- Pointwise evaluation of `symBendingStrain` under positive mid-surface scaling. -/
theorem symBendingStrain_scaleSurface_apply_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) (v : tangentPlane X ξ) :
    symBendingStrain X (scaleSurface a x) ξ v = a • symBendingStrain X x ξ v :=
  LinearMap.congr_fun (symBendingStrain_scaleSurface_of_pos ha X x ξ) v

/-- Ambient dyadic counterpart of `polarBendingStrain_scaleSurface_of_pos`: for $0 < a$,
`ambientPolarBendingStrain` is invariant under `scaleSurface a x`. -/
theorem ambientPolarBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) :
    ambientPolarBendingStrain X (scaleSurface a x) ξ = ambientPolarBendingStrain X x ξ := by
  rw [ambientPolarBendingStrain_def, ambientPolarBendingStrain_def]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [adjoint_polarRotation_orthogonalProjectionOnto_unitNormalDeriv_scaleSurface_of_pos ha]

/-- Ambient dyadic counterpart of `unsymBendingStrain_scaleSurface_of_pos`: for $0 < a$,
`ambientUnsymBendingStrain` scales linearly by $a$. -/
theorem ambientUnsymBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) :
    ambientUnsymBendingStrain X (scaleSurface a x) ξ = a • ambientUnsymBendingStrain X x ξ := by
  rw [ambientUnsymBendingStrain_def, ambientUnsymBendingStrain_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [adjoint_polarRotation_orthogonalProjectionOnto_unitNormalDeriv_scaleSurface_of_pos ha,
    rightStretch_scaleSurface_of_pos ha, LinearMap.smul_apply, LinearMap.smul_apply,
    real_inner_smul_right, real_inner_smul_right, smul_smul]
  congr 1
  ring

/-- Ambient dyadic counterpart of `symBendingStrain_scaleSurface_of_pos`: for $0 < a$,
`ambientSymBendingStrain` scales linearly by $a$. -/
theorem ambientSymBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) :
    ambientSymBendingStrain X (scaleSurface a x) ξ = a • ambientSymBendingStrain X x ξ := by
  rw [ambientSymBendingStrain_def, ambientSymBendingStrain_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [adjoint_polarRotation_orthogonalProjectionOnto_unitNormalDeriv_scaleSurface_of_pos ha,
    rightStretch_scaleSurface_of_pos ha, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    smul_smul]
  congr 1
  ring

private theorem rightStretch_self {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    rightStretch X X ξ = LinearMap.id := by
  have hpos : (LinearMap.id : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ).IsPositive :=
    ⟨fun _ _ ↦ rfl, fun v ↦ by simp⟩
  exact (eq_rightStretch_of_comp_eq hpos LinearIsometry.id (by simp [defGrad_self hX])).symm

/-- **Sharpness of $0 < a$ under negative scaling.** On a regular reference surface `X` scaled by a
negative scalar $a < 0$, `unsymBendingStrain X (scaleSurface a X) ξ = (2 * a) • curvatureTensor X ξ`
and `polarBendingStrain X (scaleSurface a X) ξ = (-2 : ℝ) • curvatureTensor X ξ`, so positivity
$0 < a$ cannot be relaxed to $a \neq 0$ whenever `curvatureTensor X ξ ≠ 0`. -/
theorem bendingStrain_scaleSurface_self_of_neg {a : ℝ} (ha : a < 0) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    unsymBendingStrain X (scaleSurface a X) ξ = (2 * a) • curvatureTensor X ξ ∧
      polarBendingStrain X (scaleSurface a X) ξ = (-2 : ℝ) • curvatureTensor X ξ := by
  have hU : rightStretch X (scaleSurface a X) ξ = (-a) • LinearMap.id := by
    rw [rightStretch_scaleSurface, abs_of_neg ha, rightStretch_self hX]
  have hunsym : unsymBendingStrain X (scaleSurface a X) ξ = (2 * a) • curvatureTensor X ξ := by
    rw [unsymBendingStrain_def, pullback_curvature_defGrad_scaleSurface ha.ne, hU,
      defGrad_self hX, LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.comp_id,
      LinearMap.smul_comp, LinearMap.id_comp, ← sub_smul]
    congr 1
    ring
  refine ⟨hunsym, ?_⟩
  have hrel := unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain X (scaleSurface a X) ξ
  rw [hunsym, hU, LinearMap.smul_comp, LinearMap.id_comp] at hrel
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha.ne
  calc
    polarBendingStrain X (scaleSurface a X) ξ
      = (-a)⁻¹ • ((-a) • polarBendingStrain X (scaleSurface a X) ξ) := by
          rw [inv_smul_smul₀ hna]
    _ = (-a)⁻¹ • ((2 * a) • curvatureTensor X ξ) := by rw [← hrel]
    _ = (-2 : ℝ) • curvatureTensor X ξ := by
          rw [smul_smul]
          congr 1
          field_simp [ha.ne]

/-- Concrete sharpness witness: for every negative scalar $a < 0$, `polarBendingStrain` on the
parabolic cylinder at $\xi = 0$ is not invariant under `scaleSurface a`. -/
theorem polarBendingStrain_scaleSurface_neg_parabolicCylinder_ne {a : ℝ} (ha : a < 0) :
    polarBendingStrain ParametricSurface.parabolicCylinderParam
        (scaleSurface a ParametricSurface.parabolicCylinderParam) 0 ≠
      polarBendingStrain ParametricSurface.parabolicCylinderParam
        ParametricSurface.parabolicCylinderParam 0 := by
  have hX := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  rw [(bendingStrain_scaleSurface_self_of_neg ha hX).2, polarBendingStrain_self hX]
  exact smul_ne_zero (by norm_num) curvatureTensor_parabolicCylinderParam_zero_ne_zero

end UnmodifiedScalingLaws

/-! ### Mid-surface scaling invariance of $\widetilde{\mathbf{K}}_{\mathrm{mod}}$ and
$\check{\mathbf{K}}_{\mathrm{mod}}$ -/

section ModifiedScalingInvariance

private theorem inv_mul_smul_cancel {M : Type*} [AddCommGroup M] [Module ℝ M] {a : ℝ}
    (ha : a ≠ 0) (s : ℝ) (v : M) :
    (a * s)⁻¹ • (a • v) = s⁻¹ • v := by
  rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ha, one_mul]

/-- **Mid-surface scaling invariance of $\widetilde{\mathbf{K}}_{\mathrm{mod}}$.** Under any
positive mid-surface scaling $\mathbf{x} \mapsto a\mathbf{x}$ ($0 < a$), the modified unsymmetric
KSB bending strain measure `modUnsymBendingStrain` is invariant:
$\widetilde{\mathbf{K}}_{\mathrm{mod}}(a\mathbf{x}) =
\widetilde{\mathbf{K}}_{\mathrm{mod}}(\mathbf{x})$. -/
theorem modUnsymBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) :
    modUnsymBendingStrain X (scaleSurface a x) ξ = modUnsymBendingStrain X x ξ := by
  rw [modUnsymBendingStrain_def, modUnsymBendingStrain_def, stretchNorm_scaleSurface_of_pos ha,
    unsymBendingStrain_scaleSurface_of_pos ha, inv_mul_smul_cancel ha.ne']

/-- Pointwise evaluation of `modUnsymBendingStrain` under positive mid-surface scaling. -/
theorem modUnsymBendingStrain_scaleSurface_apply_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) (v : tangentPlane X ξ) :
    modUnsymBendingStrain X (scaleSurface a x) ξ v = modUnsymBendingStrain X x ξ v :=
  LinearMap.congr_fun (modUnsymBendingStrain_scaleSurface_of_pos ha X x ξ) v

/-- **Mid-surface scaling invariance of $\check{\mathbf{K}}_{\mathrm{mod}}$.** Under any positive
mid-surface scaling $\mathbf{x} \mapsto a\mathbf{x}$ ($0 < a$), the modified symmetric KSB bending
strain measure `modSymBendingStrain` is invariant:
$\check{\mathbf{K}}_{\mathrm{mod}}(a\mathbf{x}) = \check{\mathbf{K}}_{\mathrm{mod}}(\mathbf{x})$. -/
theorem modSymBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) :
    modSymBendingStrain X (scaleSurface a x) ξ = modSymBendingStrain X x ξ := by
  rw [modSymBendingStrain_def, modSymBendingStrain_def, stretchNorm_scaleSurface_of_pos ha,
    symBendingStrain_scaleSurface_of_pos ha, inv_mul_smul_cancel ha.ne']

/-- Pointwise evaluation of `modSymBendingStrain` under positive mid-surface scaling. -/
theorem modSymBendingStrain_scaleSurface_apply_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) (v : tangentPlane X ξ) :
    modSymBendingStrain X (scaleSurface a x) ξ v = modSymBendingStrain X x ξ v :=
  LinearMap.congr_fun (modSymBendingStrain_scaleSurface_of_pos ha X x ξ) v

/-- Ambient dyadic counterpart of `modUnsymBendingStrain_scaleSurface_of_pos`: for $0 < a$,
`ambientModUnsymBendingStrain` is invariant under `scaleSurface a x`. -/
theorem ambientModUnsymBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) :
    ambientModUnsymBendingStrain X (scaleSurface a x) ξ = ambientModUnsymBendingStrain X x ξ := by
  rw [ambientModUnsymBendingStrain_def, ambientModUnsymBendingStrain_def,
    stretchNorm_scaleSurface_of_pos ha, ambientUnsymBendingStrain_scaleSurface_of_pos ha,
    inv_mul_smul_cancel ha.ne']

/-- Ambient dyadic counterpart of `modSymBendingStrain_scaleSurface_of_pos`: for $0 < a$,
`ambientModSymBendingStrain` is invariant under `scaleSurface a x`. -/
theorem ambientModSymBendingStrain_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) :
    ambientModSymBendingStrain X (scaleSurface a x) ξ = ambientModSymBendingStrain X x ξ := by
  rw [ambientModSymBendingStrain_def, ambientModSymBendingStrain_def,
    stretchNorm_scaleSurface_of_pos ha, ambientSymBendingStrain_scaleSurface_of_pos ha,
    inv_mul_smul_cancel ha.ne']

/-- Scaling law for the trace-power prefactor $(\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2}$ under
positive mid-surface scaling:
$(\mathrm{tr}(\mathbf{f}_{a\mathbf{x}}^T\mathbf{f}_{a\mathbf{x}}))^{-1/2} =
a^{-1}(\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2}$. -/
theorem rpow_neg_half_trace_defGrad_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³)
    (ξ : ℝ²) :
    (LinearMap.trace ℝ (tangentPlane X ξ)
        ((defGrad X (scaleSurface a x) ξ).adjoint.comp
          (defGrad X (scaleSurface a x) ξ))) ^ (-(1 / 2 : ℝ)) =
      a⁻¹ * (LinearMap.trace ℝ (tangentPlane X ξ)
        ((defGrad X x ξ).adjoint.comp (defGrad X x ξ))) ^ (-(1 / 2 : ℝ)) := by
  rw [← inv_stretchNorm_eq_rpow_trace, ← inv_stretchNorm_eq_rpow_trace,
    stretchNorm_scaleSurface_of_pos ha, one_div, one_div, mul_inv]

/-- At regular reference and deformed configurations, $\mathrm{tr}(\mathbf{f}^T\mathbf{f}) > 0$. -/
theorem trace_adjoint_defGrad_comp_defGrad_pos_of_regular {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    0 < LinearMap.trace ℝ (tangentPlane X ξ) ((defGrad X x ξ).adjoint.comp (defGrad X x ξ)) := by
  rw [← stretchNorm_sq_eq_trace_adjoint_defGrad_comp_defGrad]
  exact sq_pos_of_pos (stretchNorm_pos_of_regular hX hx)

/-- **Summary of mid-surface scaling laws for all five pure bending strain measures.** For every
$0 < a$, $\widetilde{\mathbf{K}} \mapsto a\widetilde{\mathbf{K}}$, $\check{\mathbf{K}} \mapsto
a\check{\mathbf{K}}$, $\overline{\mathbf{K}} \mapsto \overline{\mathbf{K}}$,
$\widetilde{\mathbf{K}}_{\mathrm{mod}} \mapsto \widetilde{\mathbf{K}}_{\mathrm{mod}}$, and
$\check{\mathbf{K}}_{\mathrm{mod}} \mapsto \check{\mathbf{K}}_{\mathrm{mod}}$. -/
theorem bendingStrain_scaling_laws_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    unsymBendingStrain X (scaleSurface a x) ξ = a • unsymBendingStrain X x ξ ∧
      symBendingStrain X (scaleSurface a x) ξ = a • symBendingStrain X x ξ ∧
      polarBendingStrain X (scaleSurface a x) ξ = polarBendingStrain X x ξ ∧
      modUnsymBendingStrain X (scaleSurface a x) ξ = modUnsymBendingStrain X x ξ ∧
      modSymBendingStrain X (scaleSurface a x) ξ = modSymBendingStrain X x ξ :=
  ⟨unsymBendingStrain_scaleSurface_of_pos ha X x ξ,
    symBendingStrain_scaleSurface_of_pos ha X x ξ,
    polarBendingStrain_scaleSurface_of_pos ha X x ξ,
    modUnsymBendingStrain_scaleSurface_of_pos ha X x ξ,
    modSymBendingStrain_scaleSurface_of_pos ha X x ξ⟩

/-- **Non-degenerate scaling invariance at regular configurations.** When both reference and
deformed surfaces are regular at `ξ` and $0 < a$, both stretch norms $|\mathbf{U}(\mathbf{x})|$ and
$|\mathbf{U}(a\mathbf{x})|$ are strictly positive (so $|\mathbf{U}|^{-1}$ is genuine division by a
positive real) and $\overline{\mathbf{K}}$, $\widetilde{\mathbf{K}}_{\mathrm{mod}}$, and
$\check{\mathbf{K}}_{\mathrm{mod}}$ are invariant under `scaleSurface a x`. -/
theorem scaling_invariance_of_regular {a : ℝ} (ha : 0 < a) {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    0 < stretchNorm X x ξ ∧
      0 < stretchNorm X (scaleSurface a x) ξ ∧
      polarBendingStrain X (scaleSurface a x) ξ = polarBendingStrain X x ξ ∧
      modUnsymBendingStrain X (scaleSurface a x) ξ = modUnsymBendingStrain X x ξ ∧
      modSymBendingStrain X (scaleSurface a x) ξ = modSymBendingStrain X x ξ :=
  ⟨stretchNorm_pos_of_regular hX hx,
    stretchNorm_pos_of_regular hX ((normalCross_scaleSurface_ne_zero_iff ha.ne' x ξ).mpr hx),
    polarBendingStrain_scaleSurface_of_pos ha X x ξ,
    modUnsymBendingStrain_scaleSurface_of_pos ha X x ξ,
    modSymBendingStrain_scaleSurface_of_pos ha X x ξ⟩

end ModifiedScalingInvariance

/-! ### Non-invariance under non-unit scaling and pure dilation / similarity laws -/

section NonInvarianceAndSimilarity

private theorem smul_eq_self_iff_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    [Module.IsTorsionFree ℝ M] {a : ℝ} (ha1 : a ≠ 1) (v : M) :
    a • v = v ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  have hsub : (a - 1) • v = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha1)

/-- **Characterization of fixed points of $\widetilde{\mathbf{K}}$ under non-unit scaling.** For
$0 < a$ and $a \neq 1$, `unsymBendingStrain` is unchanged by `scaleSurface a x` if and only if
`unsymBendingStrain X x ξ = 0`. -/
theorem unsymBendingStrain_scaleSurface_eq_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    unsymBendingStrain X (scaleSurface a x) ξ = unsymBendingStrain X x ξ ↔
      unsymBendingStrain X x ξ = 0 := by
  rw [unsymBendingStrain_scaleSurface_of_pos ha, smul_eq_self_iff_eq_zero ha1]

/-- **Characterization of fixed points of $\check{\mathbf{K}}$ under non-unit scaling.** For
$0 < a$ and $a \neq 1$, `symBendingStrain` is unchanged by `scaleSurface a x` if and only if
`symBendingStrain X x ξ = 0`. -/
theorem symBendingStrain_scaleSurface_eq_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    symBendingStrain X (scaleSurface a x) ξ = symBendingStrain X x ξ ↔
      symBendingStrain X x ξ = 0 := by
  rw [symBendingStrain_scaleSurface_of_pos ha, smul_eq_self_iff_eq_zero ha1]

/-- Ambient counterpart of `unsymBendingStrain_scaleSurface_eq_iff` for $0 < a$, $a \neq 1$. -/
theorem ambientUnsymBendingStrain_scaleSurface_eq_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientUnsymBendingStrain X (scaleSurface a x) ξ = ambientUnsymBendingStrain X x ξ ↔
      ambientUnsymBendingStrain X x ξ = 0 := by
  rw [ambientUnsymBendingStrain_scaleSurface_of_pos ha, smul_eq_self_iff_eq_zero ha1]

/-- Ambient counterpart of `symBendingStrain_scaleSurface_eq_iff` for $0 < a$, $a \neq 1$. -/
theorem ambientSymBendingStrain_scaleSurface_eq_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientSymBendingStrain X (scaleSurface a x) ξ = ambientSymBendingStrain X x ξ ↔
      ambientSymBendingStrain X x ξ = 0 := by
  rw [ambientSymBendingStrain_scaleSurface_of_pos ha, smul_eq_self_iff_eq_zero ha1]

/-- **Non-invariance of $\widetilde{\mathbf{K}}$.** Whenever `unsymBendingStrain X x ξ ≠ 0`,
scaling $\mathbf{x} \mapsto a\mathbf{x}$ by any $0 < a \neq 1$ strictly changes
`unsymBendingStrain`. -/
theorem unsymBendingStrain_scaleSurface_ne_of_ne_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {X x : ℝ² → ℝ³} {ξ : ℝ²} (hK : unsymBendingStrain X x ξ ≠ 0) :
    unsymBendingStrain X (scaleSurface a x) ξ ≠ unsymBendingStrain X x ξ :=
  mt (unsymBendingStrain_scaleSurface_eq_iff ha ha1 X x ξ).mp hK

/-- **Non-invariance of $\check{\mathbf{K}}$.** Whenever `symBendingStrain X x ξ ≠ 0`, scaling
$\mathbf{x} \mapsto a\mathbf{x}$ by any $0 < a \neq 1$ strictly changes `symBendingStrain`. -/
theorem symBendingStrain_scaleSurface_ne_of_ne_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {X x : ℝ² → ℝ³} {ξ : ℝ²} (hK : symBendingStrain X x ξ ≠ 0) :
    symBendingStrain X (scaleSurface a x) ξ ≠ symBendingStrain X x ξ :=
  mt (symBendingStrain_scaleSurface_eq_iff ha ha1 X x ξ).mp hK

/-- Ambient counterpart of `unsymBendingStrain_scaleSurface_ne_of_ne_zero` for $0 < a \neq 1$. -/
theorem ambientUnsymBendingStrain_scaleSurface_ne_of_ne_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {X x : ℝ² → ℝ³} {ξ : ℝ²} (hK : ambientUnsymBendingStrain X x ξ ≠ 0) :
    ambientUnsymBendingStrain X (scaleSurface a x) ξ ≠ ambientUnsymBendingStrain X x ξ :=
  mt (ambientUnsymBendingStrain_scaleSurface_eq_iff ha ha1 X x ξ).mp hK

/-- Ambient counterpart of `symBendingStrain_scaleSurface_ne_of_ne_zero` for $0 < a \neq 1$. -/
theorem ambientSymBendingStrain_scaleSurface_ne_of_ne_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {X x : ℝ² → ℝ³} {ξ : ℝ²} (hK : ambientSymBendingStrain X x ξ ≠ 0) :
    ambientSymBendingStrain X (scaleSurface a x) ξ ≠ ambientSymBendingStrain X x ξ :=
  mt (ambientSymBendingStrain_scaleSurface_eq_iff ha ha1 X x ξ).mp hK

/-- At regular reference and deformed configurations, `unsymBendingStrain` vanishes if and only if
`polarBendingStrain` vanishes. -/
theorem unsymBendingStrain_eq_zero_iff_polarBendingStrain_eq_zero {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    unsymBendingStrain X x ξ = 0 ↔ polarBendingStrain X x ξ = 0 := by
  rw [unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, LinearMap.comp_zero]⟩
  ext1 v
  apply (bijective_rightStretch_of_regular hX hx).injective
  simpa using LinearMap.congr_fun h v

/-- At regular reference and deformed configurations, `modUnsymBendingStrain` vanishes if and only
if `unsymBendingStrain` vanishes. -/
theorem modUnsymBendingStrain_eq_zero_iff_unsymBendingStrain_eq_zero {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    modUnsymBendingStrain X x ξ = 0 ↔ unsymBendingStrain X x ξ = 0 := by
  rw [modUnsymBendingStrain_def,
    smul_eq_zero_iff_right (inv_ne_zero (stretchNorm_ne_zero_of_regular hX hx))]

/-- At regular reference and deformed configurations, `modUnsymBendingStrain` vanishes if and only
if `polarBendingStrain` vanishes. -/
theorem modUnsymBendingStrain_eq_zero_iff_polarBendingStrain_eq_zero {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    modUnsymBendingStrain X x ξ = 0 ↔ polarBendingStrain X x ξ = 0 :=
  (modUnsymBendingStrain_eq_zero_iff_unsymBendingStrain_eq_zero hX hx).trans
    (unsymBendingStrain_eq_zero_iff_polarBendingStrain_eq_zero hX hx)

/-- At regular reference and deformed configurations, `modSymBendingStrain` vanishes if and only if
`symBendingStrain` vanishes. -/
theorem modSymBendingStrain_eq_zero_iff_symBendingStrain_eq_zero {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    modSymBendingStrain X x ξ = 0 ↔ symBendingStrain X x ξ = 0 := by
  rw [modSymBendingStrain_def,
    smul_eq_zero_iff_right (inv_ne_zero (stretchNorm_ne_zero_of_regular hX hx))]

/-- **Vanishing under Euclidean similarity motions (`polarBendingStrain`).** Under any positive
uniform scaling combined with an orientation-preserving rigid motion
$\mathbf{x} = a\,\mathbf{Q}\circ\mathbf{X} + \mathbf{c}$ ($0 < a$), `polarBendingStrain` vanishes
at every regular point of $\mathbf{X}$. -/
theorem polarBendingStrain_similarity_of_pos {a : ℝ} (ha : 0 < a) (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    polarBendingStrain X (fun p ↦ a • Q (X p) + c) ξ = 0 := by
  have hsim : (fun p ↦ a • Q (X p) + c) = scaleSurface a (fun p ↦ Q (X p) + a⁻¹ • c) := by
    funext p
    rw [scaleSurface_apply, smul_add, smul_inv_smul₀ ha.ne']
  rw [hsim, polarBendingStrain_scaleSurface_of_pos ha,
    polarBendingStrain_rigidMotion Q hQ (a⁻¹ • c) hX]

/-- **Vanishing under Euclidean similarity motions (`unsymBendingStrain`).** -/
theorem unsymBendingStrain_similarity_of_pos {a : ℝ} (ha : 0 < a) (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    unsymBendingStrain X (fun p ↦ a • Q (X p) + c) ξ = 0 := by
  rw [unsymBendingStrain_eq_rightStretch_comp_polarBendingStrain,
    polarBendingStrain_similarity_of_pos ha Q hQ c hX, LinearMap.comp_zero]

/-- **Vanishing under Euclidean similarity motions (`modUnsymBendingStrain`).** -/
theorem modUnsymBendingStrain_similarity_of_pos {a : ℝ} (ha : 0 < a) (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modUnsymBendingStrain X (fun p ↦ a • Q (X p) + c) ξ = 0 := by
  rw [modUnsymBendingStrain_def, unsymBendingStrain_similarity_of_pos ha Q hQ c hX, smul_zero]

/-- **Vanishing under Euclidean similarity motions (`symBendingStrain`).** -/
theorem symBendingStrain_similarity_of_pos {a : ℝ} (ha : 0 < a) (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    symBendingStrain X (fun p ↦ a • Q (X p) + c) ξ = 0 := by
  have hsim : (fun p ↦ a • Q (X p) + c) = scaleSurface a (fun p ↦ Q (X p) + a⁻¹ • c) := by
    funext p
    rw [scaleSurface_apply, smul_add, smul_inv_smul₀ ha.ne']
  rw [hsim, symBendingStrain_scaleSurface_of_pos ha,
    symBendingStrain_rigidMotion Q hQ (a⁻¹ • c) hX_c2 hX, smul_zero]

/-- **Vanishing under Euclidean similarity motions (`modSymBendingStrain`).** -/
theorem modSymBendingStrain_similarity_of_pos {a : ℝ} (ha : 0 < a) (Q : ℝ³ →ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (c : ℝ³) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    modSymBendingStrain X (fun p ↦ a • Q (X p) + c) ξ = 0 := by
  rw [modSymBendingStrain_def, symBendingStrain_similarity_of_pos ha Q hQ c hX_c2 hX, smul_zero]

/-- Under pure uniform dilation `x = scaleSurface a X` ($0 < a$) of a $C^2$ regular shell `X`, all
five pure bending strain measures vanish identically. -/
theorem bendingStrain_scaleSurface_self_of_pos {a : ℝ} (ha : 0 < a) {X : ℝ² → ℝ³} {ξ : ℝ²}
    (hX_c2 : ContDiffAt ℝ 2 X ξ) (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    polarBendingStrain X (scaleSurface a X) ξ = 0 ∧
      unsymBendingStrain X (scaleSurface a X) ξ = 0 ∧
      symBendingStrain X (scaleSurface a X) ξ = 0 ∧
      modUnsymBendingStrain X (scaleSurface a X) ξ = 0 ∧
      modSymBendingStrain X (scaleSurface a X) ξ = 0 :=
  ⟨by rw [polarBendingStrain_scaleSurface_of_pos ha, polarBendingStrain_self hX],
    by rw [unsymBendingStrain_scaleSurface_of_pos ha, unsymBendingStrain_self hX, smul_zero],
    by rw [symBendingStrain_scaleSurface_of_pos ha, symBendingStrain_self hX_c2 hX, smul_zero],
    by rw [modUnsymBendingStrain_scaleSurface_of_pos ha, modUnsymBendingStrain_self hX],
    by rw [modSymBendingStrain_scaleSurface_of_pos ha, modSymBendingStrain_self hX_c2 hX]⟩

end NonInvarianceAndSimilarity

/-! ### Concrete plate, curved-shell, and anisotropic-stretch witnesses -/

section ConcreteShellWitnesses

private theorem normalCross_flatPlaneParam_ne_zero (ξ : ℝ²) :
    ParametricSurface.normalCross ParametricSurface.flatPlaneParam ξ ≠ 0 := by
  rw [← ParametricSurface.areaElement_ne_zero_iff, ParametricSurface.areaElement_flatPlaneParam]
  exact one_ne_zero

private def flatPlaneCLM : ℝ² →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 3) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 3) 1)

private theorem flatPlaneParam_eq_clm :
    ParametricSurface.flatPlaneParam = (flatPlaneCLM : ℝ² → ℝ³) := by
  funext p; ext k; fin_cases k <;> simp [ParametricSurface.flatPlaneParam_def, flatPlaneCLM]

private theorem contDiff_flatPlaneParam : ContDiff ℝ (2 : ℕ) ParametricSurface.flatPlaneParam := by
  rw [flatPlaneParam_eq_clm]
  exact flatPlaneCLM.contDiff

private theorem paramTangent_flatPlaneParam_eq (q : ℝ²) (i : Fin 2) :
    ParametricSurface.paramTangent ParametricSurface.flatPlaneParam q i =
      if i = 0 then EuclideanSpace.single (0 : Fin 3) 1
      else EuclideanSpace.single (1 : Fin 3) 1 := by
  rw [ParametricSurface.paramTangent_def, flatPlaneParam_eq_clm, flatPlaneCLM.hasFDerivAt.fderiv]
  fin_cases i <;> ext k <;> simp [flatPlaneCLM]

private theorem firstFundForm_flatPlaneParam_eq_one (ξ : ℝ²) :
    ParametricSurface.firstFundForm ParametricSurface.flatPlaneParam ξ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ParametricSurface.firstFundForm_apply, paramTangent_flatPlaneParam_eq,
      EuclideanSpace.inner_single_left, EuclideanSpace.single]

private theorem curvatureTensor_flatPlaneParam_eq_zero (ξ : ℝ²) :
    curvatureTensor ParametricSurface.flatPlaneParam ξ = 0 := by
  have hN_const : ParametricSurface.unitNormal ParametricSurface.flatPlaneParam =
      fun _ ↦ ParametricSurface.unitNormal ParametricSurface.flatPlaneParam 0 := by
    funext q
    rw [ParametricSurface.unitNormal_def, ParametricSurface.unitNormal_def,
      ParametricSurface.normalCross_def, ParametricSurface.normalCross_def,
      paramTangent_flatPlaneParam_eq q 0, paramTangent_flatPlaneParam_eq q 1,
      paramTangent_flatPlaneParam_eq 0 0, paramTangent_flatPlaneParam_eq 0 1]
  have hNd : ∀ β : Fin 2, unitNormalDeriv ParametricSurface.flatPlaneParam ξ β = 0 := fun β ↦ by
    rw [unitNormalDeriv_def, hN_const, (hasFDerivAt_const _ ξ).fderiv, zero_apply]
  rw [curvatureTensor_def]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [hNd β, map_zero, dyad_zero_left]

private theorem paramTangent_parabolicCylinderParam_zero_eq (q : ℝ²) :
    ParametricSurface.paramTangent ParametricSurface.parabolicCylinderParam q 0 =
      EuclideanSpace.single (0 : Fin 3) 1 + q 0 • EuclideanSpace.single (2 : Fin 3) 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : ParametricSurface.parabolicCylinderParam = fun p ↦
      P0 p • e0 + P1 p • e1 + ((1 / 2 : ℝ) * (P0 p * P0 p)) • e2 := by
    funext p; ext k; fin_cases k <;>
      simp [ParametricSurface.parabolicCylinderParam_def, P0, P1, e0, e1, e2, sq]
  have h0 := (P0.hasFDerivAt (x := q)).smul_const e0
  have h1 := (P1.hasFDerivAt (x := q)).smul_const e1
  have hq0 : HasFDerivAt (fun p ↦ (1 / 2 : ℝ) * (P0 p * P0 p)) (q 0 • P0) q := by
    convert ((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).const_mul (1 / 2 : ℝ)
      using 1
    ext v; simp [P0]; ring
  rw [ParametricSurface.paramTangent_def, hfun,
    ((h0.fun_add h1).fun_add (hq0.smul_const e2)).fderiv]
  ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2]

/-- **Plate-to-curved-shell scaling witness.** Bending the flat horizontal plate
`ParametricSurface.flatPlaneParam` into the parabolic cylinder
`ParametricSurface.parabolicCylinderParam` at $\xi = 0$ and scaling the deformed shell by any
$0 < a \neq 1$:
- `unsymBendingStrain` and `symBendingStrain` scale linearly by $a$ and fail scaling invariance,
- `polarBendingStrain`, `modUnsymBendingStrain`, and `modSymBendingStrain` are invariant and
  strictly nonzero, with strictly positive stretch norms. -/
theorem plate_bending_scaling_witness {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    let X := ParametricSurface.flatPlaneParam
    let x := ParametricSurface.parabolicCylinderParam
    0 < stretchNorm X x 0 ∧
      0 < stretchNorm X (scaleSurface a x) 0 ∧
      (unsymBendingStrain X (scaleSurface a x) 0 = a • unsymBendingStrain X x 0 ∧
        unsymBendingStrain X (scaleSurface a x) 0 ≠ unsymBendingStrain X x 0) ∧
      (symBendingStrain X (scaleSurface a x) 0 = a • symBendingStrain X x 0 ∧
        symBendingStrain X (scaleSurface a x) 0 ≠ symBendingStrain X x 0) ∧
      (polarBendingStrain X (scaleSurface a x) 0 = polarBendingStrain X x 0 ∧
        polarBendingStrain X x 0 ≠ 0) ∧
      (modUnsymBendingStrain X (scaleSurface a x) 0 = modUnsymBendingStrain X x 0 ∧
        modUnsymBendingStrain X x 0 ≠ 0) ∧
      (modSymBendingStrain X (scaleSurface a x) 0 = modSymBendingStrain X x 0 ∧
        modSymBendingStrain X x 0 ≠ 0) := by
  have hX := normalCross_flatPlaneParam_ne_zero 0
  have hx := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hreg := scaling_invariance_of_regular ha hX hx
  refine ⟨hreg.1, hreg.2.1,
    ⟨unsymBendingStrain_scaleSurface_of_pos ha _ _ 0,
      unsymBendingStrain_scaleSurface_ne_of_ne_zero ha ha1
        unsymBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero⟩,
    ⟨symBendingStrain_scaleSurface_of_pos ha _ _ 0,
      symBendingStrain_scaleSurface_ne_of_ne_zero ha ha1
        symBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero⟩,
    ⟨hreg.2.2.1, polarBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero⟩,
    ⟨hreg.2.2.2.1, modUnsymBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero⟩,
    ⟨hreg.2.2.2.2, modSymBendingStrain_flatPlane_parabolicCylinder_zero_ne_zero⟩⟩

/-- Unbending the genuinely curved parabolic-cylinder shell into the flat plane yields a nonzero
`polarBendingStrain` at $\xi = 0$. -/
theorem polarBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero :
    polarBendingStrain ParametricSurface.parabolicCylinderParam
        ParametricSurface.flatPlaneParam 0 ≠ 0 := by
  rw [polarBendingStrain_def, curvatureTensor_flatPlaneParam_eq_zero, LinearMap.zero_comp,
    LinearMap.comp_zero, zero_sub, neg_ne_zero]
  exact curvatureTensor_parabolicCylinderParam_zero_ne_zero

/-- Unbending the parabolic-cylinder shell into the flat plane yields a nonzero
`unsymBendingStrain` at $\xi = 0$. -/
theorem unsymBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero :
    unsymBendingStrain ParametricSurface.parabolicCylinderParam
        ParametricSurface.flatPlaneParam 0 ≠ 0 := by
  have hX := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hx := normalCross_flatPlaneParam_ne_zero 0
  exact mt (unsymBendingStrain_eq_zero_iff_polarBendingStrain_eq_zero hX hx).mp
    polarBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero

/-- Unbending the parabolic-cylinder shell into the flat plane yields a nonzero
`modUnsymBendingStrain` at $\xi = 0$. -/
theorem modUnsymBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero :
    modUnsymBendingStrain ParametricSurface.parabolicCylinderParam
        ParametricSurface.flatPlaneParam 0 ≠ 0 := by
  have hX := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hx := normalCross_flatPlaneParam_ne_zero 0
  exact mt (modUnsymBendingStrain_eq_zero_iff_polarBendingStrain_eq_zero hX hx).mp
    polarBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero

private theorem rightStretch_parabolicCylinder_flatPlane_zero :
    rightStretch ParametricSurface.parabolicCylinderParam ParametricSurface.flatPlaneParam 0 =
      LinearMap.id := by
  let X := ParametricSurface.parabolicCylinderParam
  let x := ParametricSurface.flatPlaneParam
  have hX := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hId_pos : (LinearMap.id : tangentPlane X 0 →ₗ[ℝ] tangentPlane X 0).IsPositive :=
    ⟨fun _ _ ↦ rfl, fun v ↦ by simp⟩
  have hI_par : ParametricSurface.firstFundForm X 0 = 1 := by
    rw [ParametricSurface.firstFundForm_parabolicCylinderParam]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsq :
      (LinearMap.id : tangentPlane X 0 →ₗ[ℝ] tangentPlane X 0).comp LinearMap.id =
        (defGrad X x 0).adjoint.comp (defGrad X x 0) := by
    apply (convectedBasis hX).ext
    intro β
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [eq_sum_inner_dualTangentVec_smul_tangentBasisVec hX u, convectedBasis_apply,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.adjoint_inner_right, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_left, defGrad_tangentBasisVec hX,
      defGrad_tangentBasisVec hX, inner_tangentBasisVec_tangentBasisVec,
      inner_tangentBasisVec_tangentBasisVec, firstFundForm_flatPlaneParam_eq_one, hI_par]
  rw [rightStretch_def]
  exact (hId_pos.eq_operatorAbs hsq).symm

/-- Unbending the parabolic-cylinder shell into the flat plane yields a nonzero
`symBendingStrain` at $\xi = 0$. -/
theorem symBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero :
    symBendingStrain ParametricSurface.parabolicCylinderParam
        ParametricSurface.flatPlaneParam 0 ≠ 0 := by
  let X := ParametricSurface.parabolicCylinderParam
  let x := ParametricSurface.flatPlaneParam
  have hX_c2 : ContDiffAt ℝ 2 X 0 := ParametricSurface.contDiff_parabolicCylinderParam.contDiffAt
  have hX := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hderiv : unitNormalDeriv X 0 0 = toLp 2 ![-1, 0, 0] := by
    let e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) 1
    have hγ : HasDerivAt (fun t : ℝ ↦ t • e0) e0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
    have hcomp := (differentiableAt_unitNormal hX_c2 hX).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
      (zero_smul ℝ e0).symm
    rw [unitNormalDeriv_def]
    exact hcomp.unique ParametricSurface.hasDerivAt_unitNormal_parabolicCylinderParam_zero
  have ht0 : ParametricSurface.paramTangent X 0 0 = toLp 2 ![1, 0, 0] := by
    rw [paramTangent_parabolicCylinderParam_zero_eq]
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  intro hzero
  have happ := congrArg (fun L : tangentPlane X 0 →ₗ[ℝ] tangentPlane X 0 ↦
    ⟪tangentBasisVec X 0 0, L (tangentBasisVec X 0 0)⟫_ℝ) hzero
  rw [LinearMap.zero_apply, inner_zero_right, symBendingStrain_def,
    curvatureTensor_flatPlaneParam_eq_zero, LinearMap.zero_comp, LinearMap.comp_zero, zero_sub,
    rightStretch_parabolicCylinder_flatPlane_zero, LinearMap.id_comp,
    symPart_of_isSymmetric (isSymmetric_curvatureTensor hX_c2 hX), LinearMap.neg_apply,
    inner_neg_right, Submodule.coe_inner, coe_tangentBasisVec,
    curvatureTensor_tangentBasisVec hX_c2 hX, ht0, hderiv] at happ
  have hdot : ⟪(toLp 2 ![1, 0, 0] : ℝ³), toLp 2 ![-1, 0, 0]⟫_ℝ = -1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  rw [hdot] at happ
  norm_num at happ

/-- Unbending the parabolic-cylinder shell into the flat plane yields a nonzero
`modSymBendingStrain` at $\xi = 0$. -/
theorem modSymBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero :
    modSymBendingStrain ParametricSurface.parabolicCylinderParam
        ParametricSurface.flatPlaneParam 0 ≠ 0 := by
  have hX := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hx := normalCross_flatPlaneParam_ne_zero 0
  exact mt (modSymBendingStrain_eq_zero_iff_symBendingStrain_eq_zero hX hx).mp
    symBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero

/-- **Curved-reference-shell scaling witness.** On the genuinely curved $C^2$ regular reference
shell `X = ParametricSurface.parabolicCylinderParam` (`curvatureTensor X 0 ≠ 0`) deformed into
`x = ParametricSurface.flatPlaneParam` at $\xi = 0$, for every $0 < a$ with $a \neq 1$:
1. `X` is a $C^2$ regular shell with nonzero reference curvature tensor `curvatureTensor X 0 ≠ 0`,
2. `x` and `scaleSurface a x` are $C^2$ regular deformed shells with strictly positive stretch
   norms,
3. `unsymBendingStrain` scales by $a$ and fails scaling invariance,
4. `symBendingStrain` scales by $a$ and fails scaling invariance, and
5. `polarBendingStrain`, `modUnsymBendingStrain`, and `modSymBendingStrain` are invariant and
   strictly nonzero. -/
theorem curved_shell_scaling_witness {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    let X := ParametricSurface.parabolicCylinderParam
    let x := ParametricSurface.flatPlaneParam
    (ContDiffAt ℝ 2 X 0 ∧ ParametricSurface.normalCross X 0 ≠ 0 ∧ curvatureTensor X 0 ≠ 0) ∧
      (ContDiffAt ℝ 2 x 0 ∧ ContDiffAt ℝ 2 (scaleSurface a x) 0 ∧
        0 < stretchNorm X x 0 ∧ 0 < stretchNorm X (scaleSurface a x) 0) ∧
      (unsymBendingStrain X (scaleSurface a x) 0 = a • unsymBendingStrain X x 0 ∧
        unsymBendingStrain X (scaleSurface a x) 0 ≠ unsymBendingStrain X x 0) ∧
      (symBendingStrain X (scaleSurface a x) 0 = a • symBendingStrain X x 0 ∧
        symBendingStrain X (scaleSurface a x) 0 ≠ symBendingStrain X x 0) ∧
      (polarBendingStrain X (scaleSurface a x) 0 = polarBendingStrain X x 0 ∧
        polarBendingStrain X x 0 ≠ 0) ∧
      (modUnsymBendingStrain X (scaleSurface a x) 0 = modUnsymBendingStrain X x 0 ∧
        modUnsymBendingStrain X x 0 ≠ 0) ∧
      (modSymBendingStrain X (scaleSurface a x) 0 = modSymBendingStrain X x 0 ∧
        modSymBendingStrain X x 0 ≠ 0) := by
  have hX_c2 : ContDiffAt ℝ 2 ParametricSurface.parabolicCylinderParam 0 :=
    ParametricSurface.contDiff_parabolicCylinderParam.contDiffAt
  have hX := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hx_c2 : ContDiffAt ℝ 2 ParametricSurface.flatPlaneParam 0 :=
    contDiff_flatPlaneParam.contDiffAt
  have hx := normalCross_flatPlaneParam_ne_zero 0
  have hreg := scaling_invariance_of_regular ha hX hx
  refine ⟨⟨hX_c2, hX, curvatureTensor_parabolicCylinderParam_zero_ne_zero⟩,
    ⟨hx_c2, contDiffAt_scaleSurface hx_c2, hreg.1, hreg.2.1⟩,
    ⟨unsymBendingStrain_scaleSurface_of_pos ha _ _ 0,
      unsymBendingStrain_scaleSurface_ne_of_ne_zero ha ha1
        unsymBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero⟩,
    ⟨symBendingStrain_scaleSurface_of_pos ha _ _ 0,
      symBendingStrain_scaleSurface_ne_of_ne_zero ha ha1
        symBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero⟩,
    ⟨hreg.2.2.1, polarBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero⟩,
    ⟨hreg.2.2.2.1, modUnsymBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero⟩,
    ⟨hreg.2.2.2.2, modSymBendingStrain_parabolicCylinder_flatPlane_zero_ne_zero⟩⟩

/-! #### Anisotropic finite-stretch curved-shell witness at $\xi = (1, 0)$ -/

/-- **Principal stretches at $(1, 0)$.** Deforming the flat plane into the parabolic cylinder at
$\xi_1 = (1, 0)$ yields distinct principal stretches $\sqrt{2}$ along $\mathbf{E}_0$ and $1$ along
$\mathbf{E}_1$. -/
theorem rightStretch_flatPlane_parabolicCylinder_one_zero_basis :
    let X := ParametricSurface.flatPlaneParam
    let x := ParametricSurface.parabolicCylinderParam
    let ξ₁ : ℝ² := toLp 2 ![1, 0]
    rightStretch X x ξ₁ (tangentBasisVec X ξ₁ 0) = √2 • tangentBasisVec X ξ₁ 0 ∧
      rightStretch X x ξ₁ (tangentBasisVec X ξ₁ 1) = tangentBasisVec X ξ₁ 1 := by
  let X := ParametricSurface.flatPlaneParam
  let x := ParametricSurface.parabolicCylinderParam
  let ξ₁ : ℝ² := toLp 2 ![1, 0]
  let e0 := tangentBasisVec X ξ₁ 0
  let e1 := tangentBasisVec X ξ₁ 1
  have hX := normalCross_flatPlaneParam_ne_zero ξ₁
  have he00 : ⟪e0, e0⟫_ℝ = 1 := by
    rw [inner_tangentBasisVec_tangentBasisVec, firstFundForm_flatPlaneParam_eq_one]; rfl
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by
    rw [inner_tangentBasisVec_tangentBasisVec, firstFundForm_flatPlaneParam_eq_one]; rfl
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm, he01]
  have he11 : ⟪e1, e1⟫_ℝ = 1 := by
    rw [inner_tangentBasisVec_tangentBasisVec, firstFundForm_flatPlaneParam_eq_one]; rfl
  let D : tangentPlane X ξ₁ →ₗ[ℝ] tangentPlane X ξ₁ := √2 • dyad e0 e0 + dyad e1 e1
  have hDe0 : D e0 = √2 • e0 := by
    change (√2 • dyad e0 e0 + dyad e1 e1) e0 = √2 • e0
    rw [LinearMap.add_apply, LinearMap.smul_apply, dyad_apply, dyad_apply, he00, he10,
      one_smul, zero_smul, add_zero]
  have hDe1 : D e1 = e1 := by
    change (√2 • dyad e0 e0 + dyad e1 e1) e1 = e1
    rw [LinearMap.add_apply, LinearMap.smul_apply, dyad_apply, dyad_apply, he01, he11,
      zero_smul, smul_zero, one_smul, zero_add]
  have hDsymm : D.IsSymmetric := fun u v ↦ by
    simp only [D, LinearMap.add_apply, LinearMap.smul_apply, dyad_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm e0 u, real_inner_comm e1 u]
    ring
  have hDpos : D.IsPositive := ⟨hDsymm, fun v ↦ by
    simp only [D, LinearMap.add_apply, LinearMap.smul_apply, dyad_apply, inner_add_left,
      real_inner_smul_left, RCLike.re_to_real]
    have h1 : 0 ≤ √2 * (⟪e0, v⟫_ℝ * ⟪e0, v⟫_ℝ) :=
      mul_nonneg (Real.sqrt_nonneg 2) (mul_self_nonneg _)
    have h2 : 0 ≤ ⟪e1, v⟫_ℝ * ⟪e1, v⟫_ℝ := mul_self_nonneg _
    linarith⟩
  have hIx : ParametricSurface.firstFundForm x ξ₁ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [ParametricSurface.firstFundForm_parabolicCylinderParam]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [ξ₁]
  have hDsq : D.comp D = (defGrad X x ξ₁).adjoint.comp (defGrad X x ξ₁) := by
    apply (convectedBasis hX).ext
    intro β
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [eq_sum_inner_dualTangentVec_smul_tangentBasisVec hX u, convectedBasis_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right, map_sum,
      sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_left, defGrad_tangentBasisVec hX,
      defGrad_tangentBasisVec hX, inner_tangentBasisVec_tangentBasisVec]
    refine congrArg (_ * ·) ?_
    fin_cases β
    · change ⟪tangentBasisVec X ξ₁ α, D (D e0)⟫_ℝ = ParametricSurface.firstFundForm x ξ₁ α 0
      have hDD0 : D (D e0) = (2 : ℝ) • e0 := by
        rw [hDe0, map_smul, hDe0, smul_smul, Real.mul_self_sqrt (by norm_num)]
      rw [hDD0, real_inner_smul_right, inner_tangentBasisVec_tangentBasisVec,
        firstFundForm_flatPlaneParam_eq_one, hIx]
      fin_cases α <;> simp [Matrix.one_apply]
    · change ⟪tangentBasisVec X ξ₁ α, D (D e1)⟫_ℝ = ParametricSurface.firstFundForm x ξ₁ α 1
      have hDD1 : D (D e1) = e1 := by rw [hDe1, hDe1]
      rw [hDD1, inner_tangentBasisVec_tangentBasisVec, firstFundForm_flatPlaneParam_eq_one, hIx]
      fin_cases α <;> simp [Matrix.one_apply]
  have hUD : rightStretch X x ξ₁ = D := by
    rw [rightStretch_def]
    exact (hDpos.eq_operatorAbs hDsq).symm
  exact ⟨by rw [hUD, hDe0], by rw [hUD, hDe1]⟩

/-- **Anisotropic right stretch witness.** At $\xi_1 = (1, 0)$, the right stretch tensor
`rightStretch ParametricSurface.flatPlaneParam ParametricSurface.parabolicCylinderParam ξ₁` is not
a scalar multiple of the identity map. -/
theorem rightStretch_flatPlane_parabolicCylinder_one_zero_ne_smul_id (c : ℝ) :
    rightStretch ParametricSurface.flatPlaneParam ParametricSurface.parabolicCylinderParam
        (toLp 2 ![1, 0]) ≠
      c • LinearMap.id := by
  let X := ParametricSurface.flatPlaneParam
  let x := ParametricSurface.parabolicCylinderParam
  let ξ₁ : ℝ² := toLp 2 ![1, 0]
  obtain ⟨h0, h1⟩ := rightStretch_flatPlane_parabolicCylinder_one_zero_basis
  intro hc
  have he0_ne : tangentBasisVec X ξ₁ 0 ≠ 0 := by
    intro hz
    have hval := congrArg (fun v : tangentPlane X ξ₁ ↦ (v : ℝ³) 0) hz
    simp [X, coe_tangentBasisVec, paramTangent_flatPlaneParam_eq, EuclideanSpace.single] at hval
  have he1_ne : tangentBasisVec X ξ₁ 1 ≠ 0 := by
    intro hz
    have hval := congrArg (fun v : tangentPlane X ξ₁ ↦ (v : ℝ³) 1) hz
    simp [X, coe_tangentBasisVec, paramTangent_flatPlaneParam_eq, EuclideanSpace.single] at hval
  have hc0 : √2 = c := by
    have happ := LinearMap.congr_fun hc (tangentBasisVec X ξ₁ 0)
    rw [h0, LinearMap.smul_apply, LinearMap.id_apply, ← sub_eq_zero, ← sub_smul] at happ
    exact sub_eq_zero.mp ((smul_eq_zero.mp happ).resolve_right he0_ne)
  have hc1 : (1 : ℝ) = c := by
    have happ := LinearMap.congr_fun hc (tangentBasisVec X ξ₁ 1)
    rw [h1, LinearMap.smul_apply, LinearMap.id_apply] at happ
    have hsub : (1 - c) • tangentBasisVec X ξ₁ 1 = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact happ
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he1_ne)
  have hsq : (√2) ^ 2 = (1 : ℝ) ^ 2 := by rw [hc0, hc1]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

private theorem secondFundFormMat_parabolicCylinder_one_zero_ne_zero :
    ParametricSurface.secondFundFormMat ParametricSurface.parabolicCylinderParam
        (toLp 2 ![1, 0]) 0 0 ≠ 0 := by
  let x := ParametricSurface.parabolicCylinderParam
  let ξ₁ : ℝ² := toLp 2 ![1, 0]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hsd00 : ParametricSurface.paramSecondDeriv x ξ₁ 0 0 = e2 := by
    rw [ParametricSurface.paramSecondDeriv_def,
      funext paramTangent_parabolicCylinderParam_zero_eq]
    have hd : HasFDerivAt (fun q : ℝ² ↦ e0 + P0 q • e2) (P0.smulRight e2) ξ₁ := by
      simpa using (hasFDerivAt_const e0 ξ₁).fun_add ((P0.hasFDerivAt (x := ξ₁)).smul_const e2)
    change (fderiv ℝ (fun q : ℝ² ↦ e0 + P0 q • e2) ξ₁) (EuclideanSpace.single 0 1) = e2
    rw [hd.fderiv]
    simp [P0, e2]
  have hnc_ne := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero ξ₁
  rw [ParametricSurface.secondFundFormMat_apply, hsd00]
  change ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), ParametricSurface.unitNormal x ξ₁⟫_ℝ ≠ 0
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  change ParametricSurface.unitNormal x ξ₁ 2 ≠ 0
  rw [ParametricSurface.unitNormal_def, PiLp.smul_apply, smul_eq_mul]
  have h2 : ParametricSurface.normalCross x ξ₁ 2 = 1 := by
    rw [ParametricSurface.normalCross_parabolicCylinderParam]
    rfl
  rw [h2, mul_one]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hnc_ne)

/-- **Anisotropic finite-stretch scaling witness at $\xi_1 = (1, 0)$.** Bending the flat plane into
the parabolic cylinder at $\xi_1 = (1, 0)$ and scaling by any $0 < a$ with $a \neq 1$:
- The right stretch tensor is genuinely anisotropic (`∀ c, rightStretch X x ξ₁ ≠ c • id`) with
  `stretchNorm X x ξ₁ = √3` and `stretchNorm X (scaleSurface a x) ξ₁ = a * √3`,
- `unsymBendingStrain` and `symBendingStrain` scale by $a$ and fail scaling invariance, while
- `polarBendingStrain`, `modUnsymBendingStrain`, and `modSymBendingStrain` are invariant and
  strictly nonzero. -/
theorem anisotropic_stretch_scaling_witness {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    let X := ParametricSurface.flatPlaneParam
    let x := ParametricSurface.parabolicCylinderParam
    let ξ₁ : ℝ² := toLp 2 ![1, 0]
    (∀ c : ℝ, rightStretch X x ξ₁ ≠ c • LinearMap.id) ∧
      stretchNorm X x ξ₁ = √3 ∧
      stretchNorm X (scaleSurface a x) ξ₁ = a * √3 ∧
      (unsymBendingStrain X (scaleSurface a x) ξ₁ = a • unsymBendingStrain X x ξ₁ ∧
        unsymBendingStrain X (scaleSurface a x) ξ₁ ≠ unsymBendingStrain X x ξ₁) ∧
      (symBendingStrain X (scaleSurface a x) ξ₁ = a • symBendingStrain X x ξ₁ ∧
        symBendingStrain X (scaleSurface a x) ξ₁ ≠ symBendingStrain X x ξ₁) ∧
      (polarBendingStrain X (scaleSurface a x) ξ₁ = polarBendingStrain X x ξ₁ ∧
        polarBendingStrain X x ξ₁ ≠ 0) ∧
      (modUnsymBendingStrain X (scaleSurface a x) ξ₁ = modUnsymBendingStrain X x ξ₁ ∧
        modUnsymBendingStrain X x ξ₁ ≠ 0) ∧
      (modSymBendingStrain X (scaleSurface a x) ξ₁ = modSymBendingStrain X x ξ₁ ∧
        modSymBendingStrain X x ξ₁ ≠ 0) := by
  let X := ParametricSurface.flatPlaneParam
  let x := ParametricSurface.parabolicCylinderParam
  let ξ₁ : ℝ² := toLp 2 ![1, 0]
  have hX := normalCross_flatPlaneParam_ne_zero ξ₁
  have hx_c2 : ContDiffAt ℝ 2 x ξ₁ := ParametricSurface.contDiff_parabolicCylinderParam.contDiffAt
  have hx := ParametricSurface.normalCross_parabolicCylinderParam_ne_zero ξ₁
  have hfTbf_ne :
      ⟪tangentBasisVec X ξ₁ 0,
          ((defGrad X x ξ₁).adjoint.comp ((curvatureTensor x ξ₁).comp (defGrad X x ξ₁)))
            (tangentBasisVec X ξ₁ 0)⟫_ℝ ≠ 0 := by
    rw [inner_tangentBasisVec_adjoint_defGrad_comp_curvatureTensor_comp_defGrad hX hx_c2 hx,
      inner_tangentBasisVec_rightStretch_adjoint_polarRotation_unitNormalDeriv_eq_neg_II
        hX hx_c2 hx,
      neg_ne_zero]
    exact secondFundFormMat_parabolicCylinder_one_zero_ne_zero
  have hunsym_ne : unsymBendingStrain X x ξ₁ ≠ 0 := by
    intro hz
    have h0 := congrArg (fun L : tangentPlane X ξ₁ →ₗ[ℝ] tangentPlane X ξ₁ ↦
      ⟪tangentBasisVec X ξ₁ 0, L (tangentBasisVec X ξ₁ 0)⟫_ℝ) hz
    rw [LinearMap.zero_apply, inner_zero_right, unsymBendingStrain_def, LinearMap.sub_apply,
      curvatureTensor_flatPlaneParam_eq_zero, LinearMap.comp_zero, LinearMap.zero_apply,
      sub_zero] at h0
    exact hfTbf_ne h0
  have hsym_ne : symBendingStrain X x ξ₁ ≠ 0 := by
    intro hz
    have h0 := congrArg (fun L : tangentPlane X ξ₁ →ₗ[ℝ] tangentPlane X ξ₁ ↦
      ⟪tangentBasisVec X ξ₁ 0, L (tangentBasisVec X ξ₁ 0)⟫_ℝ) hz
    rw [LinearMap.zero_apply, inner_zero_right, symBendingStrain_def, LinearMap.sub_apply,
      curvatureTensor_flatPlaneParam_eq_zero, LinearMap.comp_zero, symPart_zero,
      LinearMap.zero_apply, sub_zero] at h0
    exact hfTbf_ne h0
  have hpolar_ne : polarBendingStrain X x ξ₁ ≠ 0 :=
    mt (unsymBendingStrain_eq_zero_iff_polarBendingStrain_eq_zero hX hx).mpr hunsym_ne
  have hmodU_ne : modUnsymBendingStrain X x ξ₁ ≠ 0 :=
    mt (modUnsymBendingStrain_eq_zero_iff_unsymBendingStrain_eq_zero hX hx).mp hunsym_ne
  have hmodS_ne : modSymBendingStrain X x ξ₁ ≠ 0 :=
    mt (modSymBendingStrain_eq_zero_iff_symBendingStrain_eq_zero hX hx).mp hsym_ne
  refine ⟨rightStretch_flatPlane_parabolicCylinder_one_zero_ne_smul_id,
    stretchNorm_flatPlane_parabolicCylinder_one_zero,
    stretchNorm_flatPlane_scaleSurface_parabolicCylinder_one_zero ha,
    ⟨unsymBendingStrain_scaleSurface_of_pos ha X x ξ₁,
      unsymBendingStrain_scaleSurface_ne_of_ne_zero ha ha1 hunsym_ne⟩,
    ⟨symBendingStrain_scaleSurface_of_pos ha X x ξ₁,
      symBendingStrain_scaleSurface_ne_of_ne_zero ha ha1 hsym_ne⟩,
    ⟨polarBendingStrain_scaleSurface_of_pos ha X x ξ₁, hpolar_ne⟩,
    ⟨modUnsymBendingStrain_scaleSurface_of_pos ha X x ξ₁, hmodU_ne⟩,
    ⟨modSymBendingStrain_scaleSurface_of_pos ha X x ξ₁, hmodS_ne⟩⟩

end ConcreteShellWitnesses

end Papers.arxiv_2403_00779

end
