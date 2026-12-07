module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian J. Hindenlang, Gabriel G. Plunk,
   Omar Maj, "Computing MHD equilibria of stellarators with a flexible coordinate frame",
   arXiv:2410.17595 (v3), https://arxiv.org/abs/2410.17595v3. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17595.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Frame Constructions for Flexible Coordinate Frames ($G$-Frames)

Formalization of Sections 3.2, 3.3, 4.1, and 4.2 of Hindenlang, Plunk, and Maj
(`arXiv:2410.17595v3`): rigid in-plane frame rotation and Jacobian invariants
(`rotatedFrameMatrix`, `rotatedFrameN`, `rotatedFrameB`, `rotatedGFrame`,
`rotatedFrenet_jacobian_coeffs_sq_sum`), signed Frenet untwisting for `N2-12` (`n212Gamma`,
`rotatedFrame_n212_limits_match_of_flip`), discrete midpoint grid exclusion criteria
(`gridPoint`, `gridPoint_ne_even_multiple`, `gridPoint_avoids_odd_multiple_iff`), and the
first-Fourier-mode boundary-surface frame (`surfCenter`, `surfCos1`, `surfSin1`,
`firstModeCrossSection`, `discreteSurfCenter`, `discreteSurfCos1`, `discreteSurfSin1`,
`quasrNormal`, `quasrPlaneNormal`, `quasrBinormal`, `quasrGFrame`).

## Source correspondence

- `\label{sec:gff_def}`: `rotatedGFrame`, `quasrGFrame`
- `\label{sec:gff_interface}`: `rotatedFrameMatrix`, `rotatedFrameN`, `rotatedFrameB`,
  `gridPoint`, `gridPoint_field_period_shift`
- `\label{sec:gff_cosntruction_frenet}`: `n212Gamma`, `floor_fieldPeriod_eq`,
  `rotatedFrame_n212_limits_match_of_flip`, `gridPoint_ne_even_multiple`,
  `gridPoint_avoids_odd_multiple_iff`
- `\label{sec:quasr}`: `surfCenter`, `surfCos1`, `surfSin1`, `firstModeCrossSection`,
  `discreteSurfCenter`, `discreteSurfCos1`, `discreteSurfSin1`, `quasrNormal`,
  `quasrPlaneNormal`, `quasrBinormal`, `quasrGFrame`
- `\label{app:jacobian}`: `rotatedFrame_jacobian_coeffs_sq_sum`,
  `rotatedFrenet_jacobian_coeffs_sq_sum`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Function InnerProductGeometry Matrix Set WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17595

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section RigidRotation

/-- $3 \times 3$ rotation matrix acting on $(T_0, N_0, B_0)$ in the $(N_0, B_0)$-plane. -/
noncomputable def rotatedFrameMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => Real.cos γ | 1, 2 => Real.sin γ
    | 2, 1 => -Real.sin γ | 2, 2 => Real.cos γ | _, _ => 0
/-- Definitional unfolding of `rotatedFrameMatrix`. -/
lemma rotatedFrameMatrix_def (γ : ℝ) : rotatedFrameMatrix γ = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => Real.cos γ | 1, 2 => Real.sin γ
    | 2, 1 => -Real.sin γ | 2, 2 => Real.cos γ | _, _ => 0 := by rfl
/-- Entrywise evaluation of `rotatedFrameMatrix`. -/
@[simp] lemma rotatedFrameMatrix_apply (γ : ℝ) (i j : Fin 3) :
    rotatedFrameMatrix γ i j = match i, j with
      | 0, 0 => 1 | 1, 1 => Real.cos γ | 1, 2 => Real.sin γ
      | 2, 1 => -Real.sin γ | 2, 2 => Real.cos γ | _, _ => 0 := by rfl
/-- `rotatedFrameMatrix γ` is orthogonal: $R(\gamma) R(\gamma)^\top = I$. -/
theorem rotatedFrameMatrix_mul_transpose (γ : ℝ) :
    rotatedFrameMatrix γ * (rotatedFrameMatrix γ)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.cos_sq_add_sin_sq γ]
/-- `rotatedFrameMatrix γ` has determinant $1$. -/
theorem det_rotatedFrameMatrix (γ : ℝ) : (rotatedFrameMatrix γ).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [rotatedFrameMatrix_apply, Fin.isValue]
  nlinarith [Real.cos_sq_add_sin_sq γ]

/-- First rotated transverse vector $\cos(\Gamma(\zeta)) N_0(\zeta) +
\sin(\Gamma(\zeta)) B_0(\zeta)$. -/
noncomputable def rotatedFrameN (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) : ℝ³ :=
  Real.cos (Γ ζ) • N₀ ζ + Real.sin (Γ ζ) • B₀ ζ
/-- Definitional unfolding of `rotatedFrameN`. -/
lemma rotatedFrameN_def (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) :
    rotatedFrameN N₀ B₀ Γ = fun ζ ↦ Real.cos (Γ ζ) • N₀ ζ + Real.sin (Γ ζ) • B₀ ζ := by rfl
/-- Pointwise evaluation of `rotatedFrameN`. -/
@[simp] lemma rotatedFrameN_apply (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) :
    rotatedFrameN N₀ B₀ Γ ζ = Real.cos (Γ ζ) • N₀ ζ + Real.sin (Γ ζ) • B₀ ζ := by rfl

/-- Second rotated transverse vector $-\sin(\Gamma(\zeta)) N_0(\zeta) +
\cos(\Gamma(\zeta)) B_0(\zeta)$. -/
noncomputable def rotatedFrameB (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) : ℝ³ :=
  (-Real.sin (Γ ζ)) • N₀ ζ + Real.cos (Γ ζ) • B₀ ζ
/-- Definitional unfolding of `rotatedFrameB`. -/
lemma rotatedFrameB_def (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) :
    rotatedFrameB N₀ B₀ Γ = fun ζ ↦ (-Real.sin (Γ ζ)) • N₀ ζ + Real.cos (Γ ζ) • B₀ ζ := by rfl
/-- Pointwise evaluation of `rotatedFrameB`. -/
@[simp] lemma rotatedFrameB_apply (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) :
    rotatedFrameB N₀ B₀ Γ ζ = -(Real.sin (Γ ζ) • N₀ ζ) + Real.cos (Γ ζ) • B₀ ζ := by
  rw [rotatedFrameB_def]; dsimp only; rw [neg_smul]
/-- Matrix-action form of the rotated frame. -/
theorem rotatedFrameMatrix_action (T₀ N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) (i : Fin 3) :
    ∑ j : Fin 3, rotatedFrameMatrix (Γ ζ) i j • ![T₀ ζ, N₀ ζ, B₀ ζ] j =
      ![T₀ ζ, rotatedFrameN N₀ B₀ Γ ζ, rotatedFrameB N₀ B₀ Γ ζ] i := by
  fin_cases i <;> simp [Fin.sum_univ_three]

private lemma norm_orthonormal_comb {u v : ℝ³} {a b : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (hab : a ^ 2 + b ^ 2 = 1) : ‖a • u + b • v‖ = 1 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hsq : ‖a • u + b • v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, hvv, huv, hvu, mul_zero, mul_one, add_zero, zero_add]; nlinarith
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (a • u + b • v)])
/-- If $N_0(\zeta), B_0(\zeta)$ are orthonormal, `rotatedFrameN` has unit norm. -/
theorem norm_rotatedFrameN {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hN : ‖N₀ ζ‖ = 1) (hB : ‖B₀ ζ‖ = 1) (hNB : ⟪N₀ ζ, B₀ ζ⟫ = 0) :
    ‖rotatedFrameN N₀ B₀ Γ ζ‖ = 1 :=
  norm_orthonormal_comb hN hB hNB (Real.cos_sq_add_sin_sq (Γ ζ))
/-- If $N_0(\zeta), B_0(\zeta)$ are orthonormal, `rotatedFrameB` has unit norm. -/
theorem norm_rotatedFrameB {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hN : ‖N₀ ζ‖ = 1) (hB : ‖B₀ ζ‖ = 1) (hNB : ⟪N₀ ζ, B₀ ζ⟫ = 0) :
    ‖rotatedFrameB N₀ B₀ Γ ζ‖ = 1 :=
  norm_orthonormal_comb hN hB hNB (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq (Γ ζ))
/-- If $N_0(\zeta), B_0(\zeta)$ are orthonormal, `rotatedFrameN` and `rotatedFrameB` are
orthogonal. -/
theorem inner_rotatedFrameN_rotatedFrameB {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hN : ‖N₀ ζ‖ = 1) (hB : ‖B₀ ζ‖ = 1) (hNB : ⟪N₀ ζ, B₀ ζ⟫ = 0) :
    ⟪rotatedFrameN N₀ B₀ Γ ζ, rotatedFrameB N₀ B₀ Γ ζ⟫ = 0 := by
  have hNN : ⟪N₀ ζ, N₀ ζ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hBB : ⟪B₀ ζ, B₀ ζ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBN : ⟪B₀ ζ, N₀ ζ⟫ = 0 := by rw [real_inner_comm, hNB]
  simp only [rotatedFrameN_apply, rotatedFrameB_apply, inner_add_left, inner_add_right,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, hNN, hBB, hNB, hBN,
    mul_zero, mul_one, add_zero, zero_add]; ring
/-- Orthogonality to `rotatedFrameN` from orthogonality to $N_0(\zeta)$ and $B_0(\zeta)$. -/
theorem inner_orth_rotatedFrameN {T : ℝ³} {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hTN : ⟪T, N₀ ζ⟫ = 0) (hTB : ⟪T, B₀ ζ⟫ = 0) : ⟪T, rotatedFrameN N₀ B₀ Γ ζ⟫ = 0 := by
  simp [rotatedFrameN_apply, inner_add_right, real_inner_smul_right, hTN, hTB]
/-- Orthogonality to `rotatedFrameB` from orthogonality to $N_0(\zeta)$ and $B_0(\zeta)$. -/
theorem inner_orth_rotatedFrameB {T : ℝ³} {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hTN : ⟪T, N₀ ζ⟫ = 0) (hTB : ⟪T, B₀ ζ⟫ = 0) : ⟪T, rotatedFrameB N₀ B₀ Γ ζ⟫ = 0 := by
  simp [rotatedFrameB_apply, inner_add_right, inner_neg_right, real_inner_smul_right, hTN, hTB]
/-- In-plane rotation preserves the cross product unconditionally. -/
theorem cross3_rotatedFrameN_rotatedFrameB (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) :
    cross3 (rotatedFrameN N₀ B₀ Γ ζ) (rotatedFrameB N₀ B₀ Γ ζ) = cross3 (N₀ ζ) (B₀ ζ) := by
  simp only [rotatedFrameN_apply, rotatedFrameB_apply, cross3_add_left, cross3_add_right,
    cross3_neg_right, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, zero_add,
    add_zero]
  rw [cross3_anticomm (B₀ ζ) (N₀ ζ), smul_neg, smul_neg, neg_neg, smul_smul, smul_smul,
    ← add_smul, ← sq, ← sq, Real.sin_sq_add_cos_sq, one_smul]
/-- Rotating a right-handed orthonormal frame $(T, N_0, B_0)$ preserves `IsRightHandedFrame3`. -/
theorem isRightHandedFrame3_rotatedFrame {T : ℝ³} {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hf : IsRightHandedFrame3 T (N₀ ζ) (B₀ ζ)) :
    IsRightHandedFrame3 T (rotatedFrameN N₀ B₀ Γ ζ) (rotatedFrameB N₀ B₀ Γ ζ) := by
  rw [isRightHandedFrame3_iff]
  refine ⟨hf.norm_t, norm_rotatedFrameN hf.norm_n hf.norm_b hf.inner_n_b,
    inner_orth_rotatedFrameN hf.inner_t_n hf.inner_t_b, ?_⟩
  rw [rotatedFrameN_apply, rotatedFrameB_apply, cross3_add_right, cross3_smul_right,
    cross3_smul_right, hf.cross3_t_n, hf.cross3_t_b, smul_neg, add_comm]

/-- Construct a `GFrame` from `F` by applying a differentiable rotation `Γ`. -/
noncomputable def rotatedGFrame (F : GFrame) (Γ : ℝ → ℝ) (hΓ : Differentiable ℝ Γ) : GFrame where
  axis := F.axis; normal := rotatedFrameN F.normal F.binormal Γ
  binormal := rotatedFrameB F.normal F.binormal Γ; differentiable_axis := F.differentiable_axis
  differentiable_normal :=
    (hΓ.cos.smul F.differentiable_normal).add (hΓ.sin.smul F.differentiable_binormal)
  differentiable_binormal :=
    (hΓ.sin.neg.smul F.differentiable_normal).add (hΓ.cos.smul F.differentiable_binormal)
  rightHanded ζ := by
    rw [tripleProduct3_def, cross3_rotatedFrameN_rotatedFrameB, ← tripleProduct3_def]
    exact F.rightHanded ζ
/-- Guiding curve of `rotatedGFrame`. -/
@[simp] lemma rotatedGFrame_axis (F : GFrame) (Γ : ℝ → ℝ) (hΓ : Differentiable ℝ Γ) :
    (rotatedGFrame F Γ hΓ).axis = F.axis := by rfl
/-- First transverse vector field of `rotatedGFrame`. -/
@[simp] lemma rotatedGFrame_normal (F : GFrame) (Γ : ℝ → ℝ) (hΓ : Differentiable ℝ Γ) :
    (rotatedGFrame F Γ hΓ).normal = rotatedFrameN F.normal F.binormal Γ := by rfl
/-- Second transverse vector field of `rotatedGFrame`. -/
@[simp] lemma rotatedGFrame_binormal (F : GFrame) (Γ : ℝ → ℝ) (hΓ : Differentiable ℝ Γ) :
    (rotatedGFrame F Γ hΓ).binormal = rotatedFrameB F.normal F.binormal Γ := by rfl
/-- On-axis $G$-frame Jacobian preservation under in-plane rotation. -/
theorem gFrameJacobian_rotatedGFrame_zero_zero (F : GFrame) (Γ : ℝ → ℝ)
    (hΓ : Differentiable ℝ Γ) (ζ : ℝ) : gFrameJacobian (rotatedGFrame F Γ hΓ)
      (toLp 2 ![0, 0, ζ]) = gFrameJacobian F (toLp 2 ![0, 0, ζ]) := by
  simp only [gFrameJacobian_def, gFrameTangentialVec_zero_zero, rotatedGFrame_axis,
    rotatedGFrame_normal, rotatedGFrame_binormal, Matrix.cons_val_two, tripleProduct3_def,
    cross3_rotatedFrameN_rotatedFrameB]
/-- If `F` is closed and `Γ` shifts by $2k\pi$ per period, `rotatedGFrame F Γ hΓ` is closed. -/
theorem isClosedGFrame_rotatedGFrame {F : GFrame} {Γ : ℝ → ℝ} (hΓ : Differentiable ℝ Γ)
    (hF : IsClosedGFrame F)
    (hper : ∀ ζ : ℝ, ∃ k : ℤ, Γ (ζ + 2 * Real.pi) = Γ ζ + 2 * (k : ℝ) * Real.pi) :
    IsClosedGFrame (rotatedGFrame F Γ hΓ) := by
  rw [isClosedGFrame_iff] at hF ⊢; rcases hF with ⟨hax, hN, hB⟩
  have htrig : ∀ ζ, Real.cos (Γ (ζ + 2 * Real.pi)) = Real.cos (Γ ζ) ∧
      Real.sin (Γ (ζ + 2 * Real.pi)) = Real.sin (Γ ζ) := fun ζ ↦ by
    rcases hper ζ with ⟨k, hk⟩
    rw [hk, show (2 : ℝ) * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by ring]
    exact ⟨Real.cos_add_int_mul_two_pi _ k, Real.sin_add_int_mul_two_pi _ k⟩
  refine ⟨hax, fun ζ ↦ ?_, fun ζ ↦ ?_⟩ <;>
    simp [rotatedFrameN_apply, rotatedFrameB_apply, (htrig ζ).1, (htrig ζ).2, hN ζ, hB ζ]

private lemma deriv_rotatedFrameN {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hN : DifferentiableAt ℝ N₀ ζ) (hB : DifferentiableAt ℝ B₀ ζ)
    (hΓ : DifferentiableAt ℝ Γ ζ) : deriv (rotatedFrameN N₀ B₀ Γ) ζ =
      (Real.cos (Γ ζ) • deriv N₀ ζ + (-Real.sin (Γ ζ) * deriv Γ ζ) • N₀ ζ) +
        (Real.sin (Γ ζ) • deriv B₀ ζ + (Real.cos (Γ ζ) * deriv Γ ζ) • B₀ ζ) := by
  have hd := ((hΓ.hasDerivAt.cos.smul hN.hasDerivAt).add
    (hΓ.hasDerivAt.sin.smul hB.hasDerivAt)).deriv
  rwa [show ((fun s ↦ Real.cos (Γ s)) • N₀ + (fun s ↦ Real.sin (Γ s)) • B₀) =
    rotatedFrameN N₀ B₀ Γ by ext t i; rfl] at hd
private lemma deriv_rotatedFrameB {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hN : DifferentiableAt ℝ N₀ ζ) (hB : DifferentiableAt ℝ B₀ ζ)
    (hΓ : DifferentiableAt ℝ Γ ζ) : deriv (rotatedFrameB N₀ B₀ Γ) ζ =
      ((-Real.sin (Γ ζ)) • deriv N₀ ζ + (-(Real.cos (Γ ζ) * deriv Γ ζ)) • N₀ ζ) +
        (Real.cos (Γ ζ) • deriv B₀ ζ + (-Real.sin (Γ ζ) * deriv Γ ζ) • B₀ ζ) := by
  have hd := ((hΓ.hasDerivAt.sin.neg.smul hN.hasDerivAt).add
    (hΓ.hasDerivAt.cos.smul hB.hasDerivAt)).deriv
  have hfun : ((-fun s ↦ Real.sin (Γ s)) • N₀ + (fun s ↦ Real.cos (Γ s)) • B₀) =
      rotatedFrameB N₀ B₀ Γ := by ext t; simp [rotatedFrameB_apply, neg_smul]
  rwa [hfun] at hd
/-- **Rotation invariance of $\mathcal{J}_1^2 + \mathcal{J}_2^2$** under angle $\Gamma$. -/
theorem rotatedFrame_jacobian_coeffs_sq_sum {N₀ B₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hN : DifferentiableAt ℝ N₀ ζ) (hB : DifferentiableAt ℝ B₀ ζ)
    (hΓ : DifferentiableAt ℝ Γ ζ) :
    (tripleProduct3 (deriv (rotatedFrameN N₀ B₀ Γ) ζ) (rotatedFrameN N₀ B₀ Γ ζ)
        (rotatedFrameB N₀ B₀ Γ ζ)) ^ 2 +
      (tripleProduct3 (deriv (rotatedFrameB N₀ B₀ Γ) ζ) (rotatedFrameN N₀ B₀ Γ ζ)
        (rotatedFrameB N₀ B₀ Γ ζ)) ^ 2 =
      (tripleProduct3 (deriv N₀ ζ) (N₀ ζ) (B₀ ζ)) ^ 2 +
        (tripleProduct3 (deriv B₀ ζ) (N₀ ζ) (B₀ ζ)) ^ 2 := by
  have h1 : tripleProduct3 (deriv (rotatedFrameN N₀ B₀ Γ) ζ) (rotatedFrameN N₀ B₀ Γ ζ)
      (rotatedFrameB N₀ B₀ Γ ζ) = Real.cos (Γ ζ) * tripleProduct3 (deriv N₀ ζ) (N₀ ζ) (B₀ ζ) +
        Real.sin (Γ ζ) * tripleProduct3 (deriv B₀ ζ) (N₀ ζ) (B₀ ζ) := by
    rw [tripleProduct3_def, cross3_rotatedFrameN_rotatedFrameB, deriv_rotatedFrameN hN hB hΓ]
    simp only [inner_add_left, real_inner_smul_left, inner_self_cross3, inner_cross3_self,
      mul_zero, add_zero, tripleProduct3_def]
  have h2 : tripleProduct3 (deriv (rotatedFrameB N₀ B₀ Γ) ζ) (rotatedFrameN N₀ B₀ Γ ζ)
      (rotatedFrameB N₀ B₀ Γ ζ) = (-Real.sin (Γ ζ)) * tripleProduct3 (deriv N₀ ζ) (N₀ ζ) (B₀ ζ) +
        Real.cos (Γ ζ) * tripleProduct3 (deriv B₀ ζ) (N₀ ζ) (B₀ ζ) := by
    rw [tripleProduct3_def, cross3_rotatedFrameN_rotatedFrameB, deriv_rotatedFrameB hN hB hΓ]
    simp only [inner_add_left, real_inner_smul_left, inner_self_cross3, inner_cross3_self,
      mul_zero, add_zero, tripleProduct3_def]
  rw [h1, h2]; nlinarith [Real.cos_sq_add_sin_sq (Γ ζ)]
/-- **Jacobian linear-coefficient invariant for a rotated Frenet frame**: along $C^3$ $X_0$ with
$\kappa_{X_0}(\zeta) > 0$, $\mathcal{J}_1^2 + \mathcal{J}_2^2 =
(\|X_0'(\zeta)\| \kappa_{X_0}(\zeta))^2$ independently of $\Gamma'$. -/
theorem rotatedFrenet_jacobian_coeffs_sq_sum {X₀ : ℝ → ℝ³} {Γ : ℝ → ℝ} {ζ : ℝ}
    (hX : ContDiffAt ℝ 3 X₀ ζ) (hκ : 0 < frenetCurvature X₀ ζ)
    (hΓ : DifferentiableAt ℝ Γ ζ) :
    (tripleProduct3 (deriv (rotatedFrameN (principalNormal X₀) (curveBinormal X₀) Γ) ζ)
        (rotatedFrameN (principalNormal X₀) (curveBinormal X₀) Γ ζ)
        (rotatedFrameB (principalNormal X₀) (curveBinormal X₀) Γ ζ)) ^ 2 +
      (tripleProduct3 (deriv (rotatedFrameB (principalNormal X₀) (curveBinormal X₀) Γ) ζ)
        (rotatedFrameN (principalNormal X₀) (curveBinormal X₀) Γ ζ)
        (rotatedFrameB (principalNormal X₀) (curveBinormal X₀) Γ ζ)) ^ 2 =
      (‖deriv X₀ ζ‖ * frenetCurvature X₀ ζ) ^ 2 := by
  rcases frenetCurvature_pos_iff.mp hκ with ⟨hreg, hacc⟩
  have hF := isRightHandedFrame3_frenetFrame hreg hacc
  rcases frenet_serret_equations hX hreg hacc with ⟨_, hdN, hdB⟩
  rw [rotatedFrame_jacobian_coeffs_sq_sum
      (hasDerivAt_principalNormal hX hreg hacc).differentiableAt
      (hasDerivAt_curveBinormal hX hreg hacc).differentiableAt hΓ,
    tripleProduct3_def, tripleProduct3_def, hF.cross3_n_b, hdN, hdB,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    hF.inner_t_t, hF.inner_b_t, hF.inner_n_t]; ring

end RigidRotation

section SignedFrenetUntwist

/-- Untwisting angle $\Gamma^{\mathrm{N2\text{-}12}}(\zeta) = (s_\kappa - 1)\frac{\pi}{2} -
\pi(\frac{n_{\mathrm{FP}}}{2\pi}\zeta - \lfloor\frac{n_{\mathrm{FP}}}{2\pi}\zeta\rfloor)$. -/
noncomputable def n212Gamma (nfp : ℕ) (sκ ζ : ℝ) : ℝ := (sκ - 1) * Real.pi / 2 -
  Real.pi * ((nfp : ℝ) / (2 * Real.pi) * ζ - ↑(Int.floor ((nfp : ℝ) / (2 * Real.pi) * ζ)))
/-- Definitional unfolding of `n212Gamma`. -/
lemma n212Gamma_def (nfp : ℕ) (sκ : ℝ) : n212Gamma nfp sκ = fun ζ ↦ (sκ - 1) * Real.pi / 2 -
    Real.pi * ((nfp : ℝ) / (2 * Real.pi) * ζ - ↑(Int.floor ((nfp : ℝ) / (2 * Real.pi) * ζ))) := by
  rfl
/-- Pointwise evaluation of `n212Gamma`. -/
lemma n212Gamma_apply (nfp : ℕ) (sκ ζ : ℝ) : n212Gamma nfp sκ ζ = (sκ - 1) * Real.pi / 2 -
    Real.pi * ((nfp : ℝ) / (2 * Real.pi) * ζ - ↑(Int.floor ((nfp : ℝ) / (2 * Real.pi) * ζ))) := by
  rfl
/-- Changing curvature sign from `+1` to `-1` shifts `n212Gamma` by $-\pi$. -/
theorem n212Gamma_neg_one_eq (nfp : ℕ) (ζ : ℝ) :
    n212Gamma nfp (-1) ζ = n212Gamma nfp 1 ζ - Real.pi := by simp only [n212Gamma_apply]; ring
/-- Changing curvature sign from `-1` to `+1` shifts `n212Gamma` by $+\pi$. -/
theorem n212Gamma_one_eq (nfp : ℕ) (ζ : ℝ) :
    n212Gamma nfp 1 ζ = n212Gamma nfp (-1) ζ + Real.pi := by simp only [n212Gamma_apply]; ring
/-- Negating $(N_0, B_0)$ and shifting angle by $-\pi$ preserves `rotatedFrameN`. -/
theorem rotatedFrameN_neg_sub_pi (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) :
    rotatedFrameN (fun t ↦ -N₀ t) (fun t ↦ -B₀ t) (fun t ↦ Γ t - Real.pi) ζ =
      rotatedFrameN N₀ B₀ Γ ζ := by
  simp only [rotatedFrameN_apply, Real.cos_sub_pi, Real.sin_sub_pi, neg_smul, smul_neg, neg_neg]
/-- Negating $(N_0, B_0)$ and shifting angle by $-\pi$ preserves `rotatedFrameB`. -/
theorem rotatedFrameB_neg_sub_pi (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) :
    rotatedFrameB (fun t ↦ -N₀ t) (fun t ↦ -B₀ t) (fun t ↦ Γ t - Real.pi) ζ =
      rotatedFrameB N₀ B₀ Γ ζ := by
  simp only [rotatedFrameB_apply, Real.cos_sub_pi, Real.sin_sub_pi, smul_neg, neg_smul, neg_neg]
/-- Negating $(N_0, B_0)$ and shifting angle by $+\pi$ preserves `rotatedFrameN`. -/
theorem rotatedFrameN_neg_add_pi (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) :
    rotatedFrameN (fun t ↦ -N₀ t) (fun t ↦ -B₀ t) (fun t ↦ Γ t + Real.pi) ζ =
      rotatedFrameN N₀ B₀ Γ ζ := by
  simp only [rotatedFrameN_apply, Real.cos_add_pi, Real.sin_add_pi, neg_smul, smul_neg, neg_neg]
/-- Negating $(N_0, B_0)$ and shifting angle by $+\pi$ preserves `rotatedFrameB`. -/
theorem rotatedFrameB_neg_add_pi (N₀ B₀ : ℝ → ℝ³) (Γ : ℝ → ℝ) (ζ : ℝ) :
    rotatedFrameB (fun t ↦ -N₀ t) (fun t ↦ -B₀ t) (fun t ↦ Γ t + Real.pi) ζ =
      rotatedFrameB N₀ B₀ Γ ζ := by
  simp only [rotatedFrameB_apply, Real.cos_add_pi, Real.sin_add_pi, smul_neg, neg_smul, neg_neg]
/-- On $[2k\pi/n_{\mathrm{FP}}, 2(k+1)\pi/n_{\mathrm{FP}})$, the floor index equals $k$. -/
theorem floor_fieldPeriod_eq {nfp : ℕ} (hnfp : nfp ≠ 0) (k : ℤ) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ico (2 * (k : ℝ) * Real.pi / nfp) (2 * ((k : ℝ) + 1) * Real.pi / nfp)) :
    Int.floor ((nfp : ℝ) / (2 * Real.pi) * ζ) = k := by
  have hnfp_pos : (0 : ℝ) < nfp := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnfp)
  have hpi := Real.pi_pos; rw [Int.floor_eq_iff]; refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hζ.1 (show (0 : ℝ) ≤ nfp / (2 * Real.pi) by positivity)
    have heq : (nfp : ℝ) / (2 * Real.pi) * (2 * (k : ℝ) * Real.pi / nfp) = k := by
      field_simp [hnfp_pos.ne', hpi.ne']
    linarith
  · have h := mul_lt_mul_of_pos_left hζ.2 (show (0 : ℝ) < nfp / (2 * Real.pi) by positivity)
    have heq : (nfp : ℝ) / (2 * Real.pi) * (2 * ((k : ℝ) + 1) * Real.pi / nfp) = (k : ℝ) + 1 := by
      field_simp [hnfp_pos.ne', hpi.ne']
    linarith
/-- On $(2k\pi/n_{\mathrm{FP}}, 2(k+1)\pi/n_{\mathrm{FP}})$, the floor index is constant. -/
theorem floor_fieldPeriod_eq_on_Ioo {nfp : ℕ} (hnfp : nfp ≠ 0) (k : ℤ) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ioo (2 * (k : ℝ) * Real.pi / nfp) (2 * ((k : ℝ) + 1) * Real.pi / nfp)) :
    Int.floor ((nfp : ℝ) / (2 * Real.pi) * ζ) = k :=
  floor_fieldPeriod_eq hnfp k ⟨hζ.1.le, hζ.2⟩
/-- For fixed $s_\kappa$, `n212Gamma nfp sκ` is periodic with period $2\pi / n_{\mathrm{FP}}$. -/
theorem n212Gamma_periodic (nfp : ℕ) (sκ : ℝ) :
    Function.Periodic (n212Gamma nfp sκ) (2 * Real.pi / nfp) := by
  intro ζ; by_cases hnfp : nfp = 0
  · simp [hnfp]
  · have hnfp_ne : (nfp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnfp
    have hmul : (nfp : ℝ) / (2 * Real.pi) * (ζ + 2 * Real.pi / nfp) =
        (nfp : ℝ) / (2 * Real.pi) * ζ + 1 := by field_simp [hnfp_ne, Real.pi_ne_zero]
    simp only [n212Gamma_apply, hmul, Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
/-- Explicit linear formula for `n212Gamma` on $[2k\pi/n_{\mathrm{FP}},
2(k+1)\pi/n_{\mathrm{FP}})$. -/
theorem n212Gamma_eq_on_fieldPeriod {nfp : ℕ} (hnfp : nfp ≠ 0) (k : ℤ) (sκ : ℝ) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ico (2 * (k : ℝ) * Real.pi / nfp) (2 * ((k : ℝ) + 1) * Real.pi / nfp)) :
    n212Gamma nfp sκ ζ = (sκ - 1) * Real.pi / 2 - ((nfp : ℝ) / 2 * ζ - (k : ℝ) * Real.pi) := by
  rw [n212Gamma_apply, floor_fieldPeriod_eq hnfp k hζ]; field_simp [Real.pi_ne_zero]
/-- Across one full field period, the linear twist of `n212Gamma` changes by $-\pi$. -/
theorem n212Gamma_twist_across_fieldPeriod {nfp : ℕ} (hnfp : nfp ≠ 0) (k : ℤ) (sκ : ℝ) :
    Tendsto (fun ζ ↦ n212Gamma nfp sκ ζ - n212Gamma nfp sκ (2 * (k : ℝ) * Real.pi / nfp))
      (𝓝[<] (2 * ((k : ℝ) + 1) * Real.pi / nfp)) (𝓝 (-Real.pi)) := by
  have hnfp_pos : (0 : ℝ) < nfp := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnfp)
  have hlt : 2 * (k : ℝ) * Real.pi / nfp < 2 * ((k : ℝ) + 1) * Real.pi / nfp :=
    div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hnfp_pos
  have hleft : n212Gamma nfp sκ (2 * (k : ℝ) * Real.pi / nfp) = (sκ - 1) * Real.pi / 2 := by
    rw [n212Gamma_eq_on_fieldPeriod hnfp k sκ ⟨le_rfl, hlt⟩]; field_simp [hnfp_pos.ne']; ring
  have hev : (fun ζ ↦ n212Gamma nfp sκ ζ - n212Gamma nfp sκ (2 * (k : ℝ) * Real.pi / nfp)) =ᶠ[
      𝓝[<] (2 * ((k : ℝ) + 1) * Real.pi / nfp)]
      (fun ζ ↦ -((nfp : ℝ) / 2 * ζ - (k : ℝ) * Real.pi)) := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with ζ hζ
    rw [n212Gamma_eq_on_fieldPeriod hnfp k sκ ⟨hζ.1.le, hζ.2⟩, hleft]; ring
  refine Tendsto.congr' hev.symm ?_
  have hcont : ContinuousAt (fun ζ ↦ -((nfp : ℝ) / 2 * ζ - (k : ℝ) * Real.pi))
      (2 * ((k : ℝ) + 1) * Real.pi / nfp) := by fun_prop
  rw [show -Real.pi = -((nfp : ℝ) / 2 * (2 * ((k : ℝ) + 1) * Real.pi / nfp) - (k : ℝ) * Real.pi)
    by field_simp [hnfp_pos.ne']; ring]; exact hcont.continuousWithinAt.tendsto

/-- **Sign-flip cancellation at an interior zero-curvature point**: when $(N^F, B^F)$ flips sign
and $s_\kappa$ switches between $\pm 1$, rotating by `n212Gamma` gives matching limits. -/
theorem rotatedFrame_n212_limits_match_of_flip {nfp : ℕ} (hnfp : nfp ≠ 0) (k : ℤ)
    {N_F B_F : ℝ → ℝ³} {sκ : ℝ → ℝ} {ζ₀ : ℝ} {v_N v_B : ℝ³} {s₁ s₂ : ℝ}
    (hζ₀ : ζ₀ ∈ Set.Ioo (2 * (k : ℝ) * Real.pi / nfp) (2 * ((k : ℝ) + 1) * Real.pi / nfp))
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = -s₁)
    (hs_left : ∀ᶠ ζ in 𝓝[<] ζ₀, sκ ζ = s₁) (hs_right : ∀ᶠ ζ in 𝓝[>] ζ₀, sκ ζ = s₂)
    (hN_left : Tendsto N_F (𝓝[<] ζ₀) (𝓝 (-v_N))) (hN_right : Tendsto N_F (𝓝[>] ζ₀) (𝓝 v_N))
    (hB_left : Tendsto B_F (𝓝[<] ζ₀) (𝓝 (-v_B))) (hB_right : Tendsto B_F (𝓝[>] ζ₀) (𝓝 v_B)) :
    let γ₀ := n212Gamma nfp s₂ ζ₀
    Tendsto (fun ζ ↦ rotatedFrameN N_F B_F (fun t ↦ n212Gamma nfp (sκ t) t) ζ)
      (𝓝[<] ζ₀) (𝓝 (rotatedFrameN (fun _ ↦ v_N) (fun _ ↦ v_B) (fun _ ↦ γ₀) ζ₀)) ∧
    Tendsto (fun ζ ↦ rotatedFrameN N_F B_F (fun t ↦ n212Gamma nfp (sκ t) t) ζ)
      (𝓝[>] ζ₀) (𝓝 (rotatedFrameN (fun _ ↦ v_N) (fun _ ↦ v_B) (fun _ ↦ γ₀) ζ₀)) ∧
    Tendsto (fun ζ ↦ rotatedFrameB N_F B_F (fun t ↦ n212Gamma nfp (sκ t) t) ζ)
      (𝓝[<] ζ₀) (𝓝 (rotatedFrameB (fun _ ↦ v_N) (fun _ ↦ v_B) (fun _ ↦ γ₀) ζ₀)) ∧
    Tendsto (fun ζ ↦ rotatedFrameB N_F B_F (fun t ↦ n212Gamma nfp (sκ t) t) ζ)
      (𝓝[>] ζ₀) (𝓝 (rotatedFrameB (fun _ ↦ v_N) (fun _ ↦ v_B) (fun _ ↦ γ₀) ζ₀)) := by
  intro γ₀; have hIoo := isOpen_Ioo.mem_nhds hζ₀
  have hγ_tend : ∀ (F : Filter ℝ) (_hF : F ≤ 𝓝 ζ₀) (s : ℝ) (_hs : ∀ᶠ ζ in F, sκ ζ = s),
      Tendsto (fun t ↦ n212Gamma nfp (sκ t) t) F (𝓝 (n212Gamma nfp s ζ₀)) := fun F hF s hs ↦ by
    have hev : (fun t ↦ n212Gamma nfp (sκ t) t) =ᶠ[F]
        (fun t ↦ (s - 1) * Real.pi / 2 - ((nfp : ℝ) / 2 * t - (k : ℝ) * Real.pi)) := by
      filter_upwards [hs, hF hIoo] with t ht_s ht_Ioo
      rw [ht_s, n212Gamma_eq_on_fieldPeriod hnfp k s ⟨ht_Ioo.1.le, ht_Ioo.2⟩]
    rw [n212Gamma_eq_on_fieldPeriod hnfp k s ⟨hζ₀.1.le, hζ₀.2⟩]
    have hcont : Continuous
        (fun t : ℝ ↦ (s - 1) * Real.pi / 2 - ((nfp : ℝ) / 2 * t - (k : ℝ) * Real.pi)) := by
      fun_prop
    exact ((hcont.tendsto ζ₀).mono_left hF).congr' hev.symm
  have hγ_left := hγ_tend (𝓝[<] ζ₀) nhdsWithin_le_nhds s₁ hs_left
  have hγ_right := hγ_tend (𝓝[>] ζ₀) nhdsWithin_le_nhds s₂ hs_right
  have hN_lim : ∀ {F : Filter ℝ} {uN uB : ℝ³} {γ : ℝ},
      Tendsto N_F F (𝓝 uN) → Tendsto B_F F (𝓝 uB) →
      Tendsto (fun t ↦ n212Gamma nfp (sκ t) t) F (𝓝 γ) →
      Tendsto (fun ζ ↦ rotatedFrameN N_F B_F (fun t ↦ n212Gamma nfp (sκ t) t) ζ)
        F (𝓝 (rotatedFrameN (fun _ ↦ uN) (fun _ ↦ uB) (fun _ ↦ γ) ζ₀)) := fun h1 h2 h3 ↦ by
    simpa [rotatedFrameN_apply] using
      ((Real.continuous_cos.continuousAt.tendsto.comp h3).smul h1).add
        ((Real.continuous_sin.continuousAt.tendsto.comp h3).smul h2)
  have hB_lim : ∀ {F : Filter ℝ} {uN uB : ℝ³} {γ : ℝ},
      Tendsto N_F F (𝓝 uN) → Tendsto B_F F (𝓝 uB) →
      Tendsto (fun t ↦ n212Gamma nfp (sκ t) t) F (𝓝 γ) →
      Tendsto (fun ζ ↦ rotatedFrameB N_F B_F (fun t ↦ n212Gamma nfp (sκ t) t) ζ)
        F (𝓝 (rotatedFrameB (fun _ ↦ uN) (fun _ ↦ uB) (fun _ ↦ γ) ζ₀)) := fun h1 h2 h3 ↦ by
    simpa [rotatedFrameB_apply, neg_smul] using
      ((Real.continuous_sin.continuousAt.tendsto.comp h3).neg.smul h1).add
        ((Real.continuous_cos.continuousAt.tendsto.comp h3).smul h2)
  have hmatch : rotatedFrameN (fun _ ↦ -v_N) (fun _ ↦ -v_B) (fun _ ↦ n212Gamma nfp s₁ ζ₀) ζ₀ =
      rotatedFrameN (fun _ ↦ v_N) (fun _ ↦ v_B) (fun _ ↦ γ₀) ζ₀ ∧
      rotatedFrameB (fun _ ↦ -v_N) (fun _ ↦ -v_B) (fun _ ↦ n212Gamma nfp s₁ ζ₀) ζ₀ =
      rotatedFrameB (fun _ ↦ v_N) (fun _ ↦ v_B) (fun _ ↦ γ₀) ζ₀ := by
    rcases hs₁ with rfl | rfl
    · rw [show n212Gamma nfp 1 ζ₀ = γ₀ + Real.pi by dsimp [γ₀]; rw [hs₂, n212Gamma_one_eq]]
      exact ⟨rotatedFrameN_neg_add_pi _ _ _ ζ₀, rotatedFrameB_neg_add_pi _ _ _ ζ₀⟩
    · rw [show n212Gamma nfp (-1) ζ₀ = γ₀ - Real.pi by
        dsimp [γ₀]; rw [hs₂, neg_neg, n212Gamma_neg_one_eq]]
      exact ⟨rotatedFrameN_neg_sub_pi _ _ _ ζ₀, rotatedFrameB_neg_sub_pi _ _ _ ζ₀⟩
  exact ⟨hmatch.1 ▸ hN_lim hN_left hB_left hγ_left, hN_lim hN_right hB_right hγ_right,
    hmatch.2 ▸ hB_lim hN_left hB_left hγ_left, hB_lim hN_right hB_right hγ_right⟩

end SignedFrenetUntwist

section DiscreteGrid

/-- Uniform midpoint grid `gridPoint np i = ((i : ℝ) + 1 / 2) / np * (2 * Real.pi)` on
`Fin np`. -/
noncomputable def gridPoint (np : ℕ) (i : Fin np) : ℝ :=
  ((i : ℝ) + 1 / 2) / (np : ℝ) * (2 * Real.pi)
/-- Definitional unfolding of `gridPoint`. -/
lemma gridPoint_def (np : ℕ) (i : Fin np) :
    gridPoint np i = ((i : ℝ) + 1 / 2) / (np : ℝ) * (2 * Real.pi) := by rfl
/-- Every discrete grid point lies strictly inside $(0, 2\pi)$. -/
theorem gridPoint_mem_Ioo (np : ℕ) (i : Fin np) : gridPoint np i ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hnp : (0 : ℝ) < np := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi_lt : (i : ℝ) + 1 ≤ np := by exact_mod_cast i.isLt
  rw [gridPoint_def]; refine ⟨mul_pos (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) i.val]) hnp)
    (by positivity), ?_⟩
  have hfrac : ((i : ℝ) + 1 / 2) / (np : ℝ) < 1 := (div_lt_one hnp).mpr (by linarith); nlinarith
/-- `gridPoint np` is strictly increasing on `Fin np`. -/
theorem gridPoint_strictMono (np : ℕ) : StrictMono (gridPoint np) := by
  intro i j hij; have hpi := Real.pi_pos
  have hnp : (0 : ℝ) < np := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hijr : (i : ℝ) < j := Nat.cast_lt.mpr hij; simp only [gridPoint_def]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hnp) (by positivity)
/-- Shifting the grid index by `m = np / nfp` advances `gridPoint` by $2\pi / n_{\mathrm{FP}}$. -/
theorem gridPoint_field_period_shift {np m nfp : ℕ} (hnp : np = m * nfp) (i : Fin np)
    (h : i.val + m < np) :
    gridPoint np ⟨i.val + m, h⟩ = gridPoint np i + 2 * Real.pi / nfp := by
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hnp; omega)
  have hnfp_r : (nfp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hnp; omega)
  simp only [gridPoint_def, Nat.cast_add, show (np : ℝ) = m * nfp by exact_mod_cast hnp]
  field_simp [hm_r, hnfp_r]; ring
/-- Whenever $n_{\mathrm{FP}} \mid n_p$, every `gridPoint` avoids all $2k\pi / n_{\mathrm{FP}}$. -/
theorem gridPoint_ne_even_multiple {np nfp : ℕ} (hnfp : nfp ≠ 0) (hdvd : nfp ∣ np)
    (i : Fin np) (k : ℤ) : gridPoint np i ≠ (2 * (k : ℝ)) * Real.pi / nfp := by
  rcases hdvd with ⟨m, rfl⟩; intro heq
  have hm_ne : m ≠ 0 := by rintro rfl; exact absurd i.isLt (by simp)
  have hnfp_r : (nfp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnfp
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  rw [gridPoint_def] at heq
  have hdiv := congrArg (fun x ↦ x * ((nfp : ℝ) * (m : ℝ)) / Real.pi) heq
  simp only [Nat.cast_mul] at hdiv; field_simp [Real.pi_ne_zero, hnfp_r, hm_r] at hdiv
  have hint : (2 * (i.val : ℤ) + 1 : ℤ) = 2 * ((m : ℤ) * k) := by
    exact_mod_cast (show (2 * (i.val : ℝ) + 1) = 2 * ((m : ℝ) * (k : ℝ)) by linarith)
  omega
/-- **Exact exclusion criterion for odd multiples**: when $n_p = m \cdot n_{\mathrm{FP}}$ ($m,
n_{\mathrm{FP}} \neq 0$), `gridPoint np` avoids all $(2k+1)\pi / n_{\mathrm{FP}}$ iff $m$ is
even. -/
theorem gridPoint_avoids_odd_multiple_iff {np m nfp : ℕ} (hnfp : nfp ≠ 0) (hm : m ≠ 0)
    (hnp : np = m * nfp) :
    (∀ (i : Fin np) (k : ℤ), gridPoint np i ≠ (2 * (k : ℝ) + 1) * Real.pi / nfp) ↔ Even m := by
  have hnfp_r : (nfp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnfp
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnp_r : (np : ℝ) = (m : ℝ) * (nfp : ℝ) := by exact_mod_cast hnp
  constructor
  · intro havoid; by_contra hnot; rcases Nat.not_even_iff_odd.mp hnot with ⟨a, ha⟩
    have hlt : a < np := by
      have h2 : 2 * a + 1 ≤ m * nfp := by
        rw [← ha]; exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hnfp)
      omega
    apply havoid ⟨a, hlt⟩ 0
    simp only [gridPoint_def, hnp_r, ha]; push_cast; field_simp [hnfp_r]; ring
  · intro ⟨r, hr⟩ i k heq; rw [gridPoint_def, hnp_r] at heq
    have hdiv := congrArg (fun x ↦ x * ((m : ℝ) * (nfp : ℝ)) / Real.pi) heq
    field_simp [Real.pi_ne_zero, hnfp_r, hm_r] at hdiv
    have hZ : (2 * (i.val : ℤ) + 1 : ℤ) = (m : ℤ) * (2 * k + 1) := by
      exact_mod_cast (show (2 * (i.val : ℝ) + 1) = (m : ℝ) * (2 * (k : ℝ) + 1) by linarith)
    have hm_int : (m : ℤ) = 2 * (r : ℤ) := by exact_mod_cast (show m = 2 * r by omega)
    rw [hm_int, show 2 * (r : ℤ) * (2 * k + 1) = 2 * ((r : ℤ) * (2 * k + 1)) by ring] at hZ; omega
/-- If $2 n_{\mathrm{FP}} \mid n_p$, every grid point avoids all $(2k+1)\pi / n_{\mathrm{FP}}$. -/
theorem gridPoint_avoids_odd_multiple_of_dvd {np nfp : ℕ} (hnfp : nfp ≠ 0)
    (hdvd : 2 * nfp ∣ np) (i : Fin np) (k : ℤ) :
    gridPoint np i ≠ (2 * (k : ℝ) + 1) * Real.pi / nfp := by
  rcases hdvd with ⟨r, hr⟩; have hnp : np = (2 * r) * nfp := by rw [hr]; ring
  have hr_ne : 2 * r ≠ 0 := by rintro h0; have hlt := i.isLt; rw [h0, zero_mul] at hnp; omega
  exact (gridPoint_avoids_odd_multiple_iff hnfp hr_ne hnp).mpr ⟨r, by ring⟩ i k

end DiscreteGrid

section BoundarySurfaceFrame

/-- Zero-th poloidal Fourier mode $\frac{1}{2\pi} \int_0^{2\pi} x(\theta, \zeta)\, d\theta$. -/
noncomputable def surfCenter (x : ℝ → ℝ → ℝ³) (ζ : ℝ) : ℝ³ :=
  (1 / (2 * Real.pi)) • ∫ θ in (0 : ℝ)..(2 * Real.pi), x θ ζ
/-- Definitional unfolding of `surfCenter`. -/
lemma surfCenter_def (x : ℝ → ℝ → ℝ³) (ζ : ℝ) :
    surfCenter x ζ = (1 / (2 * Real.pi)) • ∫ θ in (0 : ℝ)..(2 * Real.pi), x θ ζ := by rfl
/-- First poloidal cosine Fourier mode. -/
noncomputable def surfCos1 (x : ℝ → ℝ → ℝ³) (ζ : ℝ) : ℝ³ :=
  (1 / Real.pi) • ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ • x θ ζ
/-- Definitional unfolding of `surfCos1`. -/
lemma surfCos1_def (x : ℝ → ℝ → ℝ³) (ζ : ℝ) :
    surfCos1 x ζ = (1 / Real.pi) • ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ • x θ ζ := by rfl
/-- First poloidal sine Fourier mode. -/
noncomputable def surfSin1 (x : ℝ → ℝ → ℝ³) (ζ : ℝ) : ℝ³ :=
  (1 / Real.pi) • ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ • x θ ζ
/-- Definitional unfolding of `surfSin1`. -/
lemma surfSin1_def (x : ℝ → ℝ → ℝ³) (ζ : ℝ) :
    surfSin1 x ζ = (1 / Real.pi) • ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ • x θ ζ := by rfl
/-- First-mode cross-section $X_0(\zeta) + \cos\theta\, c_1(\zeta) + \sin\theta\, s_1(\zeta)$. -/
noncomputable def firstModeCrossSection (x : ℝ → ℝ → ℝ³) (ζ θ : ℝ) : ℝ³ :=
  surfCenter x ζ + Real.cos θ • surfCos1 x ζ + Real.sin θ • surfSin1 x ζ
/-- Definitional unfolding of `firstModeCrossSection`. -/
lemma firstModeCrossSection_def (x : ℝ → ℝ → ℝ³) (ζ θ : ℝ) : firstModeCrossSection x ζ θ =
    surfCenter x ζ + Real.cos θ • surfCos1 x ζ + Real.sin θ • surfSin1 x ζ := by rfl
/-- Discrete DFT zero-th poloidal mode on `nt` midpoint grid nodes. -/
noncomputable def discreteSurfCenter (x : ℝ → ℝ → ℝ³) (nt : ℕ) (ζ : ℝ) : ℝ³ :=
  (1 / (nt : ℝ)) • ∑ j : Fin nt, x (gridPoint nt j) ζ
/-- Definitional unfolding of `discreteSurfCenter`. -/
lemma discreteSurfCenter_def (x : ℝ → ℝ → ℝ³) (nt : ℕ) (ζ : ℝ) :
    discreteSurfCenter x nt ζ = (1 / (nt : ℝ)) • ∑ j : Fin nt, x (gridPoint nt j) ζ := by rfl
/-- Discrete DFT first poloidal cosine mode on `nt` midpoint grid nodes. -/
noncomputable def discreteSurfCos1 (x : ℝ → ℝ → ℝ³) (nt : ℕ) (ζ : ℝ) : ℝ³ :=
  (2 / (nt : ℝ)) • ∑ j : Fin nt, Real.cos (gridPoint nt j) • x (gridPoint nt j) ζ
/-- Definitional unfolding of `discreteSurfCos1`. -/
lemma discreteSurfCos1_def (x : ℝ → ℝ → ℝ³) (nt : ℕ) (ζ : ℝ) : discreteSurfCos1 x nt ζ =
    (2 / (nt : ℝ)) • ∑ j : Fin nt, Real.cos (gridPoint nt j) • x (gridPoint nt j) ζ := by rfl
/-- Discrete DFT first poloidal sine mode on `nt` midpoint grid nodes. -/
noncomputable def discreteSurfSin1 (x : ℝ → ℝ → ℝ³) (nt : ℕ) (ζ : ℝ) : ℝ³ :=
  (2 / (nt : ℝ)) • ∑ j : Fin nt, Real.sin (gridPoint nt j) • x (gridPoint nt j) ζ
/-- Definitional unfolding of `discreteSurfSin1`. -/
lemma discreteSurfSin1_def (x : ℝ → ℝ → ℝ³) (nt : ℕ) (ζ : ℝ) : discreteSurfSin1 x nt ζ =
    (2 / (nt : ℝ)) • ∑ j : Fin nt, Real.sin (gridPoint nt j) • x (gridPoint nt j) ζ := by rfl

private lemma integral_cos_0_2pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
private lemma integral_sin_0_2pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  rw [integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self]
private lemma integral_cos_sq_0_2pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.cos θ = Real.pi := by
  simp_rw [← sq]; rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]; ring
private lemma integral_sin_sq_0_2pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin θ = Real.pi := by
  simp_rw [← sq]; rw [integral_sin_sq, Real.sin_two_pi, Real.sin_zero]; ring
private lemma integral_sin_mul_cos_0_2pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ = 0 := by
  rw [integral_sin_mul_cos₁, Real.sin_two_pi, Real.sin_zero]; ring
private lemma integral_cos_mul_sin_0_2pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ = 0 := by
  simp_rw [mul_comm (Real.cos _) (Real.sin _)]; exact integral_sin_mul_cos_0_2pi
private lemma integral_firstMode_weight {w : ℝ → ℝ} (hw : Continuous w) {x : ℝ → ℝ → ℝ³}
    {ζ : ℝ} {c₀ c₁ s₁ : ℝ³} (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • x θ ζ =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ) • c₀ +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Real.cos θ) • c₁ +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Real.sin θ) • s₁ := by
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • x θ ζ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w θ • c₀ + (w θ * Real.cos θ) • c₁ + (w θ * Real.sin θ) • s₁) :=
    intervalIntegral.integral_congr
      fun θ _ ↦ by rw [hx θ, smul_add, smul_add, smul_smul, smul_smul]
  have h0 : IntervalIntegrable (fun θ ↦ w θ • c₀) MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have h1 : IntervalIntegrable (fun θ ↦ (w θ * Real.cos θ) • c₁)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have h2 : IntervalIntegrable (fun θ ↦ (w θ * Real.sin θ) • s₁)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rw [hcongr, intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
/-- `surfCenter` recovers $c_0$ on any exact first-mode ellipse. -/
theorem surfCenter_eq_of_firstMode {x : ℝ → ℝ → ℝ³} {ζ : ℝ} {c₀ c₁ s₁ : ℝ³}
    (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) : surfCenter x ζ = c₀ := by
  have h1 := integral_firstMode_weight (w := fun _ ↦ (1 : ℝ)) continuous_const hx
  simp only [one_smul, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    integral_cos_0_2pi, integral_sin_0_2pi, zero_smul, add_zero] at h1
  rw [surfCenter_def, h1, mul_one, smul_smul,
    one_div_mul_cancel (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
/-- `surfCos1` recovers $c_1$ on any exact first-mode ellipse. -/
theorem surfCos1_eq_of_firstMode {x : ℝ → ℝ → ℝ³} {ζ : ℝ} {c₀ c₁ s₁ : ℝ³}
    (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) : surfCos1 x ζ = c₁ := by
  rw [surfCos1_def, integral_firstMode_weight Real.continuous_cos hx, integral_cos_0_2pi,
    integral_cos_sq_0_2pi, integral_cos_mul_sin_0_2pi, zero_smul, zero_smul, zero_add, add_zero,
    smul_smul, one_div_mul_cancel Real.pi_ne_zero, one_smul]
/-- `surfSin1` recovers $s_1$ on any exact first-mode ellipse. -/
theorem surfSin1_eq_of_firstMode {x : ℝ → ℝ → ℝ³} {ζ : ℝ} {c₀ c₁ s₁ : ℝ³}
    (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) : surfSin1 x ζ = s₁ := by
  rw [surfSin1_def, integral_firstMode_weight Real.continuous_sin hx, integral_sin_0_2pi,
    integral_sin_mul_cos_0_2pi, integral_sin_sq_0_2pi, zero_smul, zero_smul, add_zero, zero_add,
    smul_smul, one_div_mul_cancel Real.pi_ne_zero, one_smul]
/-- `firstModeCrossSection` reproduces $x(\theta, \zeta)$ on any first-mode ellipse. -/
theorem firstModeCrossSection_eq_of_firstMode {x : ℝ → ℝ → ℝ³} {ζ : ℝ} {c₀ c₁ s₁ : ℝ³}
    (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) (θ : ℝ) :
    firstModeCrossSection x ζ θ = x θ ζ := by
  rw [firstModeCrossSection_def, surfCenter_eq_of_firstMode hx, surfCos1_eq_of_firstMode hx,
    surfSin1_eq_of_firstMode hx, hx θ]
/-- `firstModeCrossSection x ζ θ - surfCenter x ζ` lies in
`Submodule.span ℝ {surfCos1 x ζ, surfSin1 x ζ}`. -/
theorem firstModeCrossSection_sub_surfCenter_mem_span (x : ℝ → ℝ → ℝ³) (ζ θ : ℝ) :
    firstModeCrossSection x ζ θ - surfCenter x ζ ∈
      Submodule.span ℝ {surfCos1 x ζ, surfSin1 x ζ} := by
  rw [firstModeCrossSection_def, add_assoc, add_sub_cancel_left]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
/-- Every point of `firstModeCrossSection x ζ` lies in the 2D affine plane through
`surfCenter x ζ` with direction `Submodule.span ℝ {surfCos1 x ζ, surfSin1 x ζ}`. -/
theorem firstModeCrossSection_mem_affinePlane (x : ℝ → ℝ → ℝ³) (ζ θ : ℝ) :
    firstModeCrossSection x ζ θ ∈
      AffineSubspace.mk' (surfCenter x ζ) (Submodule.span ℝ {surfCos1 x ζ, surfSin1 x ζ}) := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  exact firstModeCrossSection_sub_surfCenter_mem_span x ζ θ

private lemma sum_exp_gridPoint_eq_zero {nt : ℕ} (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < nt) :
    ∑ j : Fin nt, Complex.exp (Complex.I * ((m : ℝ) * gridPoint nt j)) = 0 := by
  have hnt : nt ≠ 0 := by omega
  have hnt_r : (nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnt
  have hnt_c : (nt : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnt
  let δ : ℂ := ((m : ℝ) : ℂ) * (2 * Real.pi / (nt : ℂ))
  let r : ℂ := Complex.exp (Complex.I * δ)
  have hgrid : ∀ j : Fin nt, Complex.I * ((m : ℝ) * gridPoint nt j) =
      Complex.I * (δ / 2) + ((j : ℕ) : ℂ) * (Complex.I * δ) := fun j ↦ by
    simp only [δ, gridPoint_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]; field_simp [hnt_c]; ring
  rw [show ∑ j : Fin nt, Complex.exp (Complex.I * ((m : ℝ) * gridPoint nt j)) =
      Complex.exp (Complex.I * (δ / 2)) * ∑ j ∈ Finset.range nt, r ^ j by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrid j, Complex.exp_add, Complex.exp_nat_mul]]
  have hr_ne : r ≠ 1 := by
    intro hr1; rw [Complex.exp_eq_one_iff] at hr1; rcases hr1 with ⟨k, hk⟩
    have h1 : (δ : ℂ) = (k : ℂ) * (2 * Real.pi) := by
      calc (δ : ℂ) = (Complex.I * δ) / Complex.I := by
            rw [mul_div_cancel_left₀ _ Complex.I_ne_zero]
        _ = ((k : ℤ) * (2 * Real.pi * Complex.I)) / Complex.I := by rw [hk]
        _ = (k : ℂ) * (2 * Real.pi) := by
            rw [← mul_assoc, mul_div_cancel_right₀ _ Complex.I_ne_zero]
    have hdiv : (m : ℝ) * (2 * Real.pi / nt) = (k : ℝ) * (2 * Real.pi) := by
      simpa [δ] using congrArg Complex.re h1
    have hk_int : (m : ℤ) = (nt : ℤ) * k := by
      have h2 := congrArg (fun x : ℝ ↦ x * nt / (2 * Real.pi)) hdiv
      field_simp [hnt_r, mul_ne_zero two_ne_zero Real.pi_ne_zero] at h2
      exact_mod_cast (show (m : ℝ) = (nt : ℝ) * (k : ℝ) by linarith)
    have hle := Nat.le_of_dvd hm_pos (Int.natCast_dvd.mp ⟨k, hk_int⟩); omega
  have hr_pow : r ^ nt = 1 := by
    dsimp [r]; rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨(m : ℤ), ?_⟩; simp only [δ]; push_cast; field_simp [hnt_c]
  have hgeom := geom_sum_mul r nt; rw [hr_pow, sub_self] at hgeom
  rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne), mul_zero]
private lemma sum_cos_mul_gridPoint (nt m : ℕ) (hm0 : 0 < m) (hmt : m < nt) :
    ∑ j : Fin nt, Real.cos ((m : ℝ) * gridPoint nt j) = 0 := by
  simpa [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_comm Complex.I,
    Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im] using
    congrArg Complex.re (sum_exp_gridPoint_eq_zero m hm0 hmt)
private lemma sum_sin_mul_gridPoint (nt m : ℕ) (hm0 : 0 < m) (hmt : m < nt) :
    ∑ j : Fin nt, Real.sin ((m : ℝ) * gridPoint nt j) = 0 := by
  simpa [Complex.im_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_comm Complex.I,
    Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re] using
    congrArg Complex.im (sum_exp_gridPoint_eq_zero m hm0 hmt)
private lemma sum_cos_sq_gridPoint {nt : ℕ} (hnt : 3 ≤ nt) :
    ∑ j : Fin nt, Real.cos (gridPoint nt j) * Real.cos (gridPoint nt j) = (nt : ℝ) / 2 := by
  have h2 : ∑ j : Fin nt, Real.cos (2 * gridPoint nt j) = 0 := by
    simpa using sum_cos_mul_gridPoint nt 2 (by omega) (by omega)
  simp_rw [show ∀ θ : ℝ, Real.cos θ * Real.cos θ = (1 + Real.cos (2 * θ)) / 2 by
    intro θ; rw [Real.cos_two_mul]; ring, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, h2, add_zero]
private lemma sum_sin_sq_gridPoint {nt : ℕ} (hnt : 3 ≤ nt) :
    ∑ j : Fin nt, Real.sin (gridPoint nt j) * Real.sin (gridPoint nt j) = (nt : ℝ) / 2 := by
  have h2 : ∑ j : Fin nt, Real.cos (2 * gridPoint nt j) = 0 := by
    simpa using sum_cos_mul_gridPoint nt 2 (by omega) (by omega)
  simp_rw [show ∀ θ : ℝ, Real.sin θ * Real.sin θ = (1 - Real.cos (2 * θ)) / 2 by
    intro θ; rw [← sq]; linarith [Real.cos_two_mul' θ, Real.cos_sq_add_sin_sq θ],
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, h2, sub_zero]
private lemma sum_cos_mul_sin_gridPoint {nt : ℕ} (hnt : 3 ≤ nt) :
    ∑ j : Fin nt, Real.cos (gridPoint nt j) * Real.sin (gridPoint nt j) = 0 := by
  have h2 : ∑ j : Fin nt, Real.sin (2 * gridPoint nt j) = 0 := by
    simpa using sum_sin_mul_gridPoint nt 2 (by omega) (by omega)
  simp_rw [show ∀ θ : ℝ, Real.cos θ * Real.sin θ = Real.sin (2 * θ) / 2 by
    intro θ; rw [Real.sin_two_mul]; ring, ← Finset.sum_div, h2, zero_div]
private lemma discrete_firstMode_weight (w : ℝ → ℝ) {x : ℝ → ℝ → ℝ³} {nt : ℕ} {ζ : ℝ}
    {c₀ c₁ s₁ : ℝ³} (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) :
    ∑ j : Fin nt, w (gridPoint nt j) • x (gridPoint nt j) ζ =
      (∑ j : Fin nt, w (gridPoint nt j)) • c₀ +
        (∑ j : Fin nt, w (gridPoint nt j) * Real.cos (gridPoint nt j)) • c₁ +
        (∑ j : Fin nt, w (gridPoint nt j) * Real.sin (gridPoint nt j)) • s₁ := by
  have hterm : ∀ j : Fin nt, w (gridPoint nt j) • x (gridPoint nt j) ζ =
      w (gridPoint nt j) • c₀ + (w (gridPoint nt j) * Real.cos (gridPoint nt j)) • c₁ +
        (w (gridPoint nt j) * Real.sin (gridPoint nt j)) • s₁ := fun j ↦ by
    rw [hx, smul_add, smul_add, smul_smul, smul_smul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
/-- Exact discrete DFT recovery of $c_0$ on `nt ≥ 3` midpoint grid nodes. -/
theorem discreteSurfCenter_eq_of_firstMode {x : ℝ → ℝ → ℝ³} {nt : ℕ} (hnt : 3 ≤ nt) {ζ : ℝ}
    {c₀ c₁ s₁ : ℝ³} (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) :
    discreteSurfCenter x nt ζ = c₀ := by
  have hnt_ne : (nt : ℝ) ≠ 0 := by positivity
  have hcos : ∑ j : Fin nt, Real.cos (gridPoint nt j) = 0 := by
    simpa using sum_cos_mul_gridPoint nt 1 one_pos (by omega)
  have hsin : ∑ j : Fin nt, Real.sin (gridPoint nt j) = 0 := by
    simpa using sum_sin_mul_gridPoint nt 1 one_pos (by omega)
  have hsum := discrete_firstMode_weight (fun _ ↦ (1 : ℝ)) (nt := nt) hx
  simp only [one_smul, one_mul, Finset.sum_const, Finset.card_fin, hcos, hsin, zero_smul, add_zero,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, mul_one] at hsum
  rw [discreteSurfCenter_def, hsum, smul_smul, one_div_mul_cancel hnt_ne, one_smul]
/-- Exact discrete DFT recovery of $c_1$ on `nt ≥ 3` midpoint grid nodes. -/
theorem discreteSurfCos1_eq_of_firstMode {x : ℝ → ℝ → ℝ³} {nt : ℕ} (hnt : 3 ≤ nt) {ζ : ℝ}
    {c₀ c₁ s₁ : ℝ³} (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) :
    discreteSurfCos1 x nt ζ = c₁ := by
  have hnt_ne : (nt : ℝ) ≠ 0 := by positivity
  have hcos : ∑ j : Fin nt, Real.cos (gridPoint nt j) = 0 := by
    simpa using sum_cos_mul_gridPoint nt 1 one_pos (by omega)
  rw [discreteSurfCos1_def, discrete_firstMode_weight Real.cos hx, hcos,
    sum_cos_sq_gridPoint hnt, sum_cos_mul_sin_gridPoint hnt, zero_smul, zero_smul, zero_add,
    add_zero, smul_smul, show (2 / (nt : ℝ)) * ((nt : ℝ) / 2) = 1 by field_simp [hnt_ne], one_smul]
/-- Exact discrete DFT recovery of $s_1$ on `nt ≥ 3` midpoint grid nodes. -/
theorem discreteSurfSin1_eq_of_firstMode {x : ℝ → ℝ → ℝ³} {nt : ℕ} (hnt : 3 ≤ nt) {ζ : ℝ}
    {c₀ c₁ s₁ : ℝ³} (hx : ∀ θ, x θ ζ = c₀ + Real.cos θ • c₁ + Real.sin θ • s₁) :
    discreteSurfSin1 x nt ζ = s₁ := by
  have hnt_ne : (nt : ℝ) ≠ 0 := by positivity
  have hsin : ∑ j : Fin nt, Real.sin (gridPoint nt j) = 0 := by
    simpa using sum_sin_mul_gridPoint nt 1 one_pos (by omega)
  have hsc : ∑ j : Fin nt, Real.sin (gridPoint nt j) * Real.cos (gridPoint nt j) = 0 := by
    simp_rw [mul_comm (Real.sin _) (Real.cos _)]; exact sum_cos_mul_sin_gridPoint hnt
  rw [discreteSurfSin1_def, discrete_firstMode_weight Real.sin hx, hsin, hsc,
    sum_sin_sq_gridPoint hnt, zero_smul, zero_smul, add_zero, zero_add, smul_smul,
    show (2 / (nt : ℝ)) * ((nt : ℝ) / 2) = 1 by field_simp [hnt_ne], one_smul]

/-- Unit normal vector $\bm{N} = c_1 / \|c_1\|$ from the first cosine Fourier mode. -/
noncomputable def quasrNormal (c₁ : ℝ³) : ℝ³ := ‖c₁‖⁻¹ • c₁
/-- Definitional unfolding of `quasrNormal`. -/
lemma quasrNormal_def (c₁ : ℝ³) : quasrNormal c₁ = ‖c₁‖⁻¹ • c₁ := by rfl
/-- Unit normal vector $\bm{K} = (c_1 \times s_1) / \|c_1 \times s_1\|$ to the ellipse plane. -/
noncomputable def quasrPlaneNormal (c₁ s₁ : ℝ³) : ℝ³ := ‖cross3 c₁ s₁‖⁻¹ • cross3 c₁ s₁
/-- Definitional unfolding of `quasrPlaneNormal`. -/
lemma quasrPlaneNormal_def (c₁ s₁ : ℝ³) :
    quasrPlaneNormal c₁ s₁ = ‖cross3 c₁ s₁‖⁻¹ • cross3 c₁ s₁ := by rfl
/-- Orthogonal second basis vector $\bm{B} = \bm{K} \times \bm{N}$ in the ellipse plane. -/
noncomputable def quasrBinormal (c₁ s₁ : ℝ³) : ℝ³ :=
  cross3 (quasrPlaneNormal c₁ s₁) (quasrNormal c₁)
/-- Definitional unfolding of `quasrBinormal`. -/
lemma quasrBinormal_def (c₁ s₁ : ℝ³) :
    quasrBinormal c₁ s₁ = cross3 (quasrPlaneNormal c₁ s₁) (quasrNormal c₁) := by rfl
/-- `quasrNormal c₁` has unit norm whenever $c_1 \neq 0$. -/
theorem norm_quasrNormal {c₁ : ℝ³} (hc₁ : c₁ ≠ 0) : ‖quasrNormal c₁‖ = 1 := by
  rw [quasrNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc₁)
/-- `quasrPlaneNormal c₁ s₁` has unit norm whenever $c_1 \times s_1 \neq 0$. -/
theorem norm_quasrPlaneNormal {c₁ s₁ : ℝ³} (hc : cross3 c₁ s₁ ≠ 0) :
    ‖quasrPlaneNormal c₁ s₁‖ = 1 := by
  rw [quasrPlaneNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)
/-- `quasrPlaneNormal c₁ s₁` is orthogonal to `quasrNormal c₁`. -/
theorem inner_quasrPlaneNormal_quasrNormal (c₁ s₁ : ℝ³) :
    ⟪quasrPlaneNormal c₁ s₁, quasrNormal c₁⟫ = 0 := by
  rw [quasrPlaneNormal_def, quasrNormal_def, real_inner_smul_left, real_inner_smul_right,
    inner_cross3_left_self, mul_zero, mul_zero]
/-- `quasrNormal c₁` is orthogonal to `quasrBinormal c₁ s₁`. -/
theorem inner_quasrNormal_quasrBinormal (c₁ s₁ : ℝ³) :
    ⟪quasrNormal c₁, quasrBinormal c₁ s₁⟫ = 0 := by rw [quasrBinormal_def, inner_cross3_self]
/-- `quasrBinormal c₁ s₁` has unit norm whenever $c_1 \times s_1 \neq 0$. -/
theorem norm_quasrBinormal {c₁ s₁ : ℝ³} (hc : cross3 c₁ s₁ ≠ 0) :
    ‖quasrBinormal c₁ s₁‖ = 1 := by
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hc (by rw [h0, cross3_zero_left])
  rw [quasrBinormal_def, norm_cross3_of_inner_eq_zero (inner_quasrPlaneNormal_quasrNormal c₁ s₁),
    norm_quasrPlaneNormal hc, norm_quasrNormal hc₁, mul_one]
/-- When $c_1 \times s_1 \neq 0$, `(quasrNormal c₁, quasrBinormal c₁ s₁, quasrPlaneNormal c₁ s₁)`
is a right-handed orthonormal frame (`IsRightHandedFrame3`). -/
theorem isRightHandedFrame3_quasr {c₁ s₁ : ℝ³} (hc : cross3 c₁ s₁ ≠ 0) :
    IsRightHandedFrame3 (quasrNormal c₁) (quasrBinormal c₁ s₁) (quasrPlaneNormal c₁ s₁) := by
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hc (by rw [h0, cross3_zero_left])
  have hNP : ⟪quasrNormal c₁, quasrPlaneNormal c₁ s₁⟫ = 0 := by
    rw [real_inner_comm, inner_quasrPlaneNormal_quasrNormal]
  rw [isRightHandedFrame3_iff]
  refine ⟨norm_quasrNormal hc₁, norm_quasrBinormal hc, inner_quasrNormal_quasrBinormal c₁ s₁, ?_⟩
  rw [quasrBinormal_def, cross3_cross3_right, real_inner_self_eq_norm_sq, norm_quasrNormal hc₁,
    one_pow, one_smul, hNP, zero_smul, sub_zero]
/-- `{quasrNormal c₁, quasrBinormal c₁ s₁}` spans `Submodule.span ℝ {c₁, s₁}` whenever
$c_1 \times s_1 \neq 0$. -/
theorem span_quasrNormal_quasrBinormal {c₁ s₁ : ℝ³} (hc : cross3 c₁ s₁ ≠ 0) :
    Submodule.span ℝ {quasrNormal c₁, quasrBinormal c₁ s₁} = Submodule.span ℝ {c₁, s₁} := by
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hc (by rw [h0, cross3_zero_left])
  have hF := isRightHandedFrame3_quasr hc; apply le_antisymm
  · rw [Submodule.span_le]; rintro v (hv | hv)
    · rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · rw [hv, quasrBinormal_def, quasrPlaneNormal_def, quasrNormal_def, cross3_smul_left,
        cross3_smul_right, cross3_cross3_left]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))))
  · rw [Submodule.span_le]; rintro v (hv | hv)
    · have hceq : c₁ = ‖c₁‖ • quasrNormal c₁ := by
        rw [quasrNormal_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc₁), one_smul]
      have hmem : ‖c₁‖ • quasrNormal c₁ ∈ Submodule.span ℝ {quasrNormal c₁, quasrBinormal c₁ s₁} :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      rw [hv]; rwa [← hceq] at hmem
    · rw [Set.mem_singleton_iff] at hv
      have hexp := hF.eq_inner_smul_add s₁
      have hKs : ⟪quasrPlaneNormal c₁ s₁, s₁⟫ = 0 := by
        rw [quasrPlaneNormal_def, real_inner_smul_left, inner_cross3_right_self, mul_zero]
      rw [hKs, zero_smul, add_zero] at hexp
      have hmem : ⟪quasrNormal c₁, s₁⟫ • quasrNormal c₁ +
          ⟪quasrBinormal c₁ s₁, s₁⟫ • quasrBinormal c₁ s₁ ∈
          Submodule.span ℝ {quasrNormal c₁, quasrBinormal c₁ s₁} :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      rw [hv]; rwa [← hexp] at hmem
/-- Exact triple-product identity for the QUASR basis. -/
theorem tripleProduct3_quasr_eq {c₁ s₁ : ℝ³} (hc : cross3 c₁ s₁ ≠ 0) (v : ℝ³) :
    tripleProduct3 v (quasrNormal c₁) (quasrBinormal c₁ s₁) = ⟪v, quasrPlaneNormal c₁ s₁⟫ := by
  rw [tripleProduct3_def, (isRightHandedFrame3_quasr hc).cross3_t_n]
/-- Equivalence of the $G$-frame orientation condition for the first-mode QUASR frame:
$v \cdot (N \times B) > 0 \iff v \cdot K > 0$. -/
theorem tripleProduct3_quasr_pos_iff {c₁ s₁ : ℝ³} (hc : cross3 c₁ s₁ ≠ 0) (v : ℝ³) :
    0 < tripleProduct3 v (quasrNormal c₁) (quasrBinormal c₁ s₁) ↔
      0 < ⟪v, quasrPlaneNormal c₁ s₁⟫ := by rw [tripleProduct3_quasr_eq hc v]
private lemma differentiable_unit_of_ne_zero {f : ℝ → ℝ³} (hf : Differentiable ℝ f)
    (h0 : ∀ ζ, f ζ ≠ 0) : Differentiable ℝ (fun ζ ↦ ‖f ζ‖⁻¹ • f ζ) :=
  ((hf.norm ℝ h0).inv fun ζ ↦ norm_ne_zero_iff.mpr (h0 ζ)).smul hf
/-- Construct a `GFrame` from differentiable first-mode Fourier curves $(c_0, c_1, s_1)$. -/
noncomputable def quasrGFrame (c₀ c₁ s₁ : ℝ → ℝ³) (hc₀ : Differentiable ℝ c₀)
    (hc₁ : Differentiable ℝ c₁) (hs₁ : Differentiable ℝ s₁)
    (hcross : ∀ ζ, cross3 (c₁ ζ) (s₁ ζ) ≠ 0)
    (hrh : ∀ ζ, 0 < ⟪deriv c₀ ζ, quasrPlaneNormal (c₁ ζ) (s₁ ζ)⟫) : GFrame :=
  let hN : Differentiable ℝ (fun ζ ↦ quasrNormal (c₁ ζ)) :=
    differentiable_unit_of_ne_zero hc₁ fun ζ h0 ↦ hcross ζ (by rw [h0, cross3_zero_left])
  { axis := c₀
    normal := fun ζ ↦ quasrNormal (c₁ ζ)
    binormal := fun ζ ↦ quasrBinormal (c₁ ζ) (s₁ ζ)
    differentiable_axis := hc₀
    differentiable_normal := hN
    differentiable_binormal := by
      have hK := differentiable_unit_of_ne_zero (fun ζ ↦
        (hasDerivAt_cross3 (hc₁ ζ).hasDerivAt (hs₁ ζ).hasDerivAt).differentiableAt) hcross
      exact fun ζ ↦ (hasDerivAt_cross3 (hK ζ).hasDerivAt (hN ζ).hasDerivAt).differentiableAt
    rightHanded := fun ζ ↦ by rw [tripleProduct3_quasr_pos_iff (hcross ζ)]; exact hrh ζ }

end BoundarySurfaceFrame

end Papers.arxiv_2410_17595
