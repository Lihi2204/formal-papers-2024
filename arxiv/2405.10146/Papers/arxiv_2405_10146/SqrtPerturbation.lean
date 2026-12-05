module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2405_10146/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import Mathlib.Analysis.Matrix.MeasurableSpace

import PaperLib.Analysis.Matrix.ContinuumStrain
import PaperLib.Analysis.Matrix.SqrtLipschitz
import TauCeti.Analysis.InnerProductSpace.Sylvester
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Perturbation Bounds for Matrix Square Roots, PSD Projections, Kalman Gains, and EKS Regularizers

Deterministic operator-norm and continuity/measurability estimates used in verifying the local
Lipschitz assumptions for multilevel ensemble Kalman methods
(`ms.tex`, Appendix A):

1. **van Hemmen--Ando square-root perturbation**:
   dimension-free Sylvester coercivity gives
   `‖CFC.sqrt S - CFC.sqrt T‖ ≤ (√μ)⁻¹ * ‖S - T‖ ≤ √(2 / μ) * ‖S - T‖` whenever `μ • 1 ≤ S`
   (`μ > 0`) and `T` is merely positive semidefinite (`0 ≤ T`), transported to real matrices in
   `Matrix.Norms.L2Operator` via `Matrix.toEuclideanCLM`.
2. **Spectral positive-part `I⁺`**: `L2Operator`
   nonexpansiveness and norm bounds for `Matrix.IsHermitian.posSemidefPart`
   (`‖A₊ - B‖ ≤ 2 * ‖A - B‖` when `B` is PSD, `‖A₊‖ ≤ ‖A‖`, and
   `‖A₁₊ - A₂₊‖ ≤ √n * ‖A₁ - A₂‖` for general Hermitian matrices), together with continuity and
   Borel measurability on `selfAdjoint (Matrix n n ℝ)`.
3. **Kalman gain Lipschitz bounds**: invertibility, inverse norm bound `γmin⁻¹`, operator bound,
   and Lipschitz bounds for `kalmanGainOp`.
4. **EKS implicit regularizer**: square-root congruence bounds for
   `(1 + τ • P * Γ₀⁻¹)⁻¹` and its difference in `Matrix.Norms.L2Operator`, together with an
   explicit `Fin 2` counterexample showing that non-commuting `P ⪰ 0` and `Γ₀ ≻ 0` can yield
   `1 < ‖(1 + P * Γ₀⁻¹)⁻¹‖`.

## Main declarations

* `clm_norm_cfcSqrt_sub_le_of_left_bound`,
  `clm_norm_cfcSqrt_sub_le_sqrt_two_div_of_left_bound`:
  operator-level van Hemmen--Ando perturbation bounds.
* `l2_opNorm_cfcSqrt_sub_le_of_left_bound`,
  `l2_opNorm_cfcSqrt_sub_le_sqrt_two_div_of_left_bound`:
  matrix-level `L2Operator` square-root perturbation bounds.
* `l2_opNorm_posSemidefPart_sub_le_two_mul_of_posSemidef`,
  `l2_opNorm_posSemidefPart_le`,
  `l2_opNorm_posSemidefPart_sub_le_sqrt_card`,
  `continuous_posSemidefPart_selfAdjoint`,
  `measurable_posSemidefPart_selfAdjoint`: spectral positive-part bounds, continuity, and
  measurability.
* `kalmanGainOp`, `kalmanGainOp_def`, `kalmanGainOp_apply`,
  `kalmanGainOp_eq_of_posSemidef`,
  `exists_pos_sub_smul_one_posSemidef_of_posDef`,
  `isUnit_kalmanInnov_of_posSemidefPart`,
  `l2_opNorm_inv_kalmanInnov_le`, `l2_opNorm_kalmanGainOp_le`,
  `l2_opNorm_kalmanGainOp_sub_le_of_posSemidef`,
  `l2_opNorm_kalmanGainOp_sub_le`: Kalman gain operator and Lipschitz bounds.
* `isUnit_one_add_smul_mul_inv_of_posSemidef`,
  `l2_opNorm_inv_one_add_smul_mul_inv_le`,
  `l2_opNorm_inv_one_add_smul_mul_inv_sub_le`,
  `exists_posSemidef_posDef_one_add_mul_inv_norm_gt_one_fin_two`: EKS regularizer
  congruence bounds and `Fin 2` counterexample.

## Source correspondence

* `\label{lmm:apdx-proofs:ipm:sqrtm}`: `clm_norm_cfcSqrt_sub_le_of_left_bound`,
  `clm_norm_cfcSqrt_sub_le_sqrt_two_div_of_left_bound`,
  `l2_opNorm_cfcSqrt_sub_le_of_left_bound`,
  `l2_opNorm_cfcSqrt_sub_le_sqrt_two_div_of_left_bound`.
* `\label{rem:apdx-proofs:ipm:cov}`:
  `l2_opNorm_posSemidefPart_sub_le_two_mul_of_posSemidef`,
  `l2_opNorm_posSemidefPart_le`,
  `l2_opNorm_posSemidefPart_sub_le_sqrt_card`,
  `continuous_posSemidefPart_selfAdjoint`,
  `measurable_posSemidefPart_selfAdjoint`.
* `\label{lmm:apdx-proofs:enkf}`, `\label{lmm:apdx-proofs:denkf}`: `kalmanGainOp`,
  `kalmanGainOp_def`, `kalmanGainOp_apply`,
  `kalmanGainOp_eq_of_posSemidef`,
  `exists_pos_sub_smul_one_posSemidef_of_posDef`,
  `isUnit_kalmanInnov_of_posSemidefPart`,
  `l2_opNorm_inv_kalmanInnov_le`, `l2_opNorm_kalmanGainOp_le`,
  `l2_opNorm_kalmanGainOp_sub_le_of_posSemidef`,
  `l2_opNorm_kalmanGainOp_sub_le`.
* `\label{lmm:apdx-proofs:eks}`: `isUnit_one_add_smul_mul_inv_of_posSemidef`,
  `l2_opNorm_inv_one_add_smul_mul_inv_le`,
  `l2_opNorm_inv_one_add_smul_mul_inv_sub_le`,
  `exists_posSemidef_posDef_one_add_mul_inv_norm_gt_one_fin_two`.

## Formalization Notes

* In `\label{lmm:apdx-proofs:eks}`, the proof claims
  `‖(1 + τ_n • θ₂^{(1)} * Γ₀⁻¹)⁻¹‖ ≤ 1` (and treats `τ_n • θ_i^{(1)} * Γ₀⁻¹` as positive
  semidefinite). Because `P.PosSemidef` and `Γ₀.PosDef` need not commute, `P * Γ₀⁻¹` need not be
  symmetric or positive semidefinite, and `‖(1 + P * Γ₀⁻¹)⁻¹‖` can exceed `1` (witnessed by
  `exists_posSemidef_posDef_one_add_mul_inv_norm_gt_one_fin_two`). Congruence by
  `CFC.sqrt Γ₀` replaces the bound `1` by the condition number
  `‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖` (`l2_opNorm_inv_one_add_smul_mul_inv_le` and
  `l2_opNorm_inv_one_add_smul_mul_inv_sub_le`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2405_10146

/-! ### 1. Operator-Level van Hemmen--Ando Perturbation -/

section CLMPerturbation

open ContinuousLinearMap

private lemma nonneg_real_smul_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {μ : ℝ} (hμ : 0 ≤ μ) :
    (0 : E →L[𝕜] E) ≤ μ • (1 : E →L[𝕜] E) := by
  have hreal : μ • (1 : E →L[𝕜] E) = (μ : 𝕜) • (1 : E →L[𝕜] E) := by
    rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
      Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]
  rw [nonneg_iff_isPositive, isPositive_def', hreal]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
  · rw [reApplyInnerSelf_apply, smul_apply, one_apply_eq_self, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    exact mul_nonneg hμ (sq_nonneg ‖x‖)

/-- **Operator-level van Hemmen--Ando square-root perturbation bound.** If `0 < μ`,
`μ • 1 ≤ S`, and `0 ≤ T` on a complete inner product space `E` over `RCLike 𝕜` (so `T` need only
be nonnegative, not uniformly bounded away from zero), then
`‖CFC.sqrt S - CFC.sqrt T‖ ≤ (√μ)⁻¹ * ‖S - T‖`. -/
theorem clm_norm_cfcSqrt_sub_le_of_left_bound {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {S T : E →L[𝕜] E} {μ : ℝ} (hμ : 0 < μ)
    (hS : μ • (1 : E →L[𝕜] E) ≤ S) (hT : 0 ≤ T) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ (Real.sqrt μ)⁻¹ * ‖S - T‖ := by
  have hS0 : 0 ≤ S := (nonneg_real_smul_one hμ.le).trans hS
  have hS_sqrt_sa : IsSelfAdjoint (CFC.sqrt S) := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hS_coerc (x : E) : Real.sqrt μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪CFC.sqrt S x, x⟫_𝕜 :=
    (lowerFormBoundOn_iff _ ⊤ _).mp
      ((smul_one_le_iff_lowerFormBoundOn hS_sqrt_sa).mp (sqrt_smul_one_le_cfcSqrt hS))
      x Submodule.mem_top
  have hT_nonneg (y : E) : (0 : ℝ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪CFC.sqrt T y, y⟫_𝕜 := by
    rw [zero_mul]
    exact (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).2 y
  have hsylv := add_mul_norm_le_norm_comp_add_comp hS_coerc hT_nonneg (CFC.sqrt S - CFC.sqrt T)
  have hid : CFC.sqrt S ∘L (CFC.sqrt S - CFC.sqrt T) +
      (CFC.sqrt S - CFC.sqrt T) ∘L CFC.sqrt T = S - T := by
    rw [comp_sub, sub_comp, cfcSqrt_comp_cfcSqrt hS0, cfcSqrt_comp_cfcSqrt hT,
      sub_add_sub_cancel]
  rw [hid, add_zero] at hsylv
  have hpos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  rwa [inv_mul_eq_div, le_div_iff₀' hpos]

/-- Relaxed `√(2 / μ)` form of `clm_norm_cfcSqrt_sub_le_of_left_bound`. -/
theorem clm_norm_cfcSqrt_sub_le_sqrt_two_div_of_left_bound {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {S T : E →L[𝕜] E} {μ : ℝ} (hμ : 0 < μ)
    (hS : μ • (1 : E →L[𝕜] E) ≤ S) (hT : 0 ≤ T) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ Real.sqrt (2 / μ) * ‖S - T‖ := by
  calc ‖CFC.sqrt S - CFC.sqrt T‖
      ≤ (Real.sqrt μ)⁻¹ * ‖S - T‖ := clm_norm_cfcSqrt_sub_le_of_left_bound hμ hS hT
    _ = 1 * (Real.sqrt μ)⁻¹ * ‖S - T‖ := by rw [one_mul]
    _ ≤ Real.sqrt 2 * (Real.sqrt μ)⁻¹ * ‖S - T‖ := by
        gcongr; exact Real.one_le_sqrt.mpr (by norm_num)
    _ = Real.sqrt (2 / μ) * ‖S - T‖ := by
        rw [Real.sqrt_div (by positivity), div_eq_mul_inv]

end CLMPerturbation

section MatrixPerturbation

open Matrix

/-! ### 2. Frobenius Bridge and Continuity / Measurability of `posSemidefPart` -/

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

private lemma opNorm_toEuclideanCLM_posSemidefPart_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    ‖toEuclideanCLM (𝕜 := ℝ) (hA₁.posSemidefPart - hA₂.posSemidefPart)‖ ≤
      Real.sqrt (Fintype.card n : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂)‖ :=
  (l2_opNorm_toEuclideanCLM_le_frobenius_norm _).trans
    ((hA₁.frobenius_norm_posSemidefPart_sub_le hA₂).trans
      (frobenius_norm_le_sqrt_card_mul_opNorm_toEuclideanCLM _))

end FrobeniusBridge

section SelfAdjointContinuity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral positive-part projection `A ↦ A₊` is continuous on the real subspace
`selfAdjoint (Matrix n n ℝ)` for the entrywise matrix topology. -/
theorem continuous_posSemidefPart_selfAdjoint :
    Continuous fun A : selfAdjoint (Matrix n n ℝ) ↦
      (isHermitian_iff_isSelfAdjoint.mpr A.prop).posSemidefPart := by
  have heq : (fun A : selfAdjoint (Matrix n n ℝ) ↦
      (isHermitian_iff_isSelfAdjoint.mpr A.prop).posSemidefPart) =
      fun A : selfAdjoint (Matrix n n ℝ) ↦ cfc (fun t : ℝ ↦ max t 0) (A : Matrix n n ℝ) := by
    ext1 A
    exact (isHermitian_iff_isSelfAdjoint.mpr A.prop).posSemidefPart_eq_cfc
  rw [heq]
  exact (TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := ℝ)
    (continuous_id.max continuous_const)).comp_continuous continuous_subtype_val
    fun A ↦ isHermitian_iff_isSelfAdjoint.mpr A.prop

/-- The spectral positive-part projection `A ↦ A₊` is Borel measurable on
`selfAdjoint (Matrix n n ℝ)`. -/
theorem measurable_posSemidefPart_selfAdjoint :
    Measurable fun A : selfAdjoint (Matrix n n ℝ) ↦
      (isHermitian_iff_isSelfAdjoint.mpr A.prop).posSemidefPart :=
  continuous_posSemidefPart_selfAdjoint.measurable

end SelfAdjointContinuity

/-! ### 3. Kalman Gain Definition and Positivity Helpers -/

section KalmanDef

/-- Every positive definite real matrix `Γ` on a nonempty finite index type dominates `γmin • 1`
for some `γmin > 0` (its smallest eigenvalue). -/
theorem exists_pos_sub_smul_one_posSemidef_of_posDef {nz : Type*} [Finite nz] [DecidableEq nz]
    [Nonempty nz] {Γ : Matrix nz nz ℝ} (hΓ : Γ.PosDef) :
    ∃ γmin > (0 : ℝ), (Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef := by
  have := Fintype.ofFinite nz
  let γmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hΓ.isHermitian.eigenvalues
  refine ⟨γmin, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hΓ.eigenvalues_pos i, ?_⟩
  let U : unitaryGroup nz ℝ := hΓ.isHermitian.eigenvectorUnitary
  have hdiag : (diagonal fun i ↦ hΓ.isHermitian.eigenvalues i - γmin).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
  have hsub : Γ - γmin • (1 : Matrix nz nz ℝ) =
      (U : Matrix nz nz ℝ) * diagonal (fun i ↦ hΓ.isHermitian.eigenvalues i - γmin) *
        (U : Matrix nz nz ℝ)ᴴ := by
    have hD : diagonal (fun i ↦ hΓ.isHermitian.eigenvalues i - γmin) =
        diagonal (RCLike.ofReal ∘ hΓ.isHermitian.eigenvalues) -
          γmin • (1 : Matrix nz nz ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hconj := congrArg (Unitary.conjStarAlgAut ℝ (Matrix nz nz ℝ) U) hD
    rw [map_sub, map_smul, map_one, ← hΓ.isHermitian.spectral_theorem] at hconj
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hconj.symm
  rw [hsub]
  exact hdiag.mul_mul_conjTranspose_same (U : Matrix nz nz ℝ)

private lemma posSemidef_kalmanInnov_sub {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Finite nz] [DecidableEq nz] (H : Matrix nz nx ℝ) {Γ : Matrix nz nz ℝ} {γmin : ℝ}
    (hΓ : (Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef) {θ : Matrix nx nx ℝ}
    (hθ : θ.IsHermitian) :
    (H * hθ.posSemidefPart * Hᵀ + Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef := by
  have hHθ : (H * hθ.posSemidefPart * Hᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hθ.posSemidef_posSemidefPart.mul_mul_conjTranspose_same H
  simpa only [add_sub_assoc] using hHθ.add hΓ

private lemma posDef_of_sub_smul_one_posSemidef {m : Type*} [DecidableEq m]
    {S : Matrix m m ℝ} {c : ℝ} (hc : 0 < c)
    (hS : (S - c • (1 : Matrix m m ℝ)).PosSemidef) : S.PosDef := by
  simpa only [add_sub_cancel] using (PosDef.one.smul hc).add_posSemidef hS

variable {nx nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz] [DecidableEq nz]

/-- Regularized Kalman gain `θ * Hᵀ * (H * θ₊ * Hᵀ + Γ)⁻¹` using the spectral positive part
`posSemidefPart` (`I⁺`) of a symmetric matrix `θ`. -/
def kalmanGainOp (H : Matrix nz nx ℝ) (Γ : Matrix nz nz ℝ) (θ : Matrix nx nx ℝ)
    (hθ : θ.IsHermitian) : Matrix nx nz ℝ :=
  θ * Hᵀ * (H * hθ.posSemidefPart * Hᵀ + Γ)⁻¹

/-- Definitional equation for `kalmanGainOp`. -/
theorem kalmanGainOp_def (H : Matrix nz nx ℝ) (Γ : Matrix nz nz ℝ) (θ : Matrix nx nx ℝ)
    (hθ : θ.IsHermitian) :
    kalmanGainOp H Γ θ hθ = θ * Hᵀ * (H * hθ.posSemidefPart * Hᵀ + Γ)⁻¹ := rfl

/-- Entrywise evaluation of `kalmanGainOp`. -/
@[simp, grind =]
theorem kalmanGainOp_apply (H : Matrix nz nx ℝ) (Γ : Matrix nz nz ℝ) (θ : Matrix nx nx ℝ)
    (hθ : θ.IsHermitian) (i : nx) (j : nz) :
    kalmanGainOp H Γ θ hθ i j = (θ * Hᵀ * (H * hθ.posSemidefPart * Hᵀ + Γ)⁻¹) i j := rfl

/-- On a positive semidefinite matrix `θ`, `kalmanGainOp` reduces to
`θ * Hᵀ * (H * θ * Hᵀ + Γ)⁻¹`. -/
theorem kalmanGainOp_eq_of_posSemidef (H : Matrix nz nx ℝ) (Γ : Matrix nz nz ℝ)
    {θ : Matrix nx nx ℝ} (hθ : θ.PosSemidef) :
    kalmanGainOp H Γ θ hθ.isHermitian = θ * Hᵀ * (H * θ * Hᵀ + Γ)⁻¹ := by
  rw [kalmanGainOp_def, IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ]

/-- Under `(Γ - γmin • 1).PosSemidef` with `γmin > 0`, the innovation covariance
`H * hθ.posSemidefPart * Hᵀ + Γ` is positive definite and hence a unit. -/
theorem isUnit_kalmanInnov_of_posSemidefPart (H : Matrix nz nx ℝ) {Γ : Matrix nz nz ℝ}
    {γmin : ℝ} (hγ : 0 < γmin) (hΓ : (Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef)
    {θ : Matrix nx nx ℝ} (hθ : θ.IsHermitian) :
    IsUnit (H * hθ.posSemidefPart * Hᵀ + Γ) :=
  (posDef_of_sub_smul_one_posSemidef hγ (posSemidef_kalmanInnov_sub H hΓ hθ)).isUnit

end KalmanDef

/-! ### 4. `L2Operator` Square-Root, Positive-Part, Kalman Gain, and EKS Regularizer Bounds -/

section L2OperatorBounds

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private lemma toEuclideanCLM_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (0 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ≤ toEuclideanCLM (𝕜 := ℝ) A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun v ↦ ?_⟩
  · have htr : Aᵀ = A := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_toEuclideanCLM,
      conjTranspose_eq_transpose_of_trivial, htr]
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    rw [real_inner_comm, inner_toEuclideanCLM]
    exact hA.dotProduct_mulVec_nonneg v.ofLp

/-- **Matrix-level van Hemmen--Ando square-root perturbation bound.** If `0 < μ`,
`(M₁ - μ • 1).PosSemidef`, and `M₂.PosSemidef`, then under `Matrix.Norms.L2Operator`,
`‖CFC.sqrt M₁ - CFC.sqrt M₂‖ ≤ (√μ)⁻¹ * ‖M₁ - M₂‖`. -/
theorem l2_opNorm_cfcSqrt_sub_le_of_left_bound {n : Type*} [Fintype n] [DecidableEq n]
    {M₁ M₂ : Matrix n n ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hM₁ : (M₁ - μ • (1 : Matrix n n ℝ)).PosSemidef) (hM₂ : M₂.PosSemidef) :
    ‖CFC.sqrt M₁ - CFC.sqrt M₂‖ ≤ (Real.sqrt μ)⁻¹ * ‖M₁ - M₂‖ := by
  have hM₁_psd : M₁.PosSemidef := by
    simpa only [add_sub_cancel] using (PosSemidef.one.smul hμ.le).add hM₁
  have hS_ge : μ • (1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ≤
      toEuclideanCLM (𝕜 := ℝ) M₁ := by
    rw [← sub_nonneg, ← map_one (toEuclideanCLM (𝕜 := ℝ)),
      ← map_smul (toEuclideanCLM (𝕜 := ℝ)), ← map_sub]
    exact toEuclideanCLM_nonneg hM₁
  have hbound := clm_norm_cfcSqrt_sub_le_of_left_bound hμ hS_ge
    (toEuclideanCLM_nonneg hM₂)
  have hlhs : ‖CFC.sqrt (toEuclideanCLM (𝕜 := ℝ) M₁) - CFC.sqrt (toEuclideanCLM (𝕜 := ℝ) M₂)‖ =
      ‖CFC.sqrt M₁ - CFC.sqrt M₂‖ := by
    rw [← toEuclideanCLM_cfcSqrt hM₁_psd, ← toEuclideanCLM_cfcSqrt hM₂, ← map_sub,
      l2_opNorm_toEuclideanCLM]
  have hrhs : ‖toEuclideanCLM (𝕜 := ℝ) M₁ - toEuclideanCLM (𝕜 := ℝ) M₂‖ = ‖M₁ - M₂‖ := by
    rw [← map_sub, l2_opNorm_toEuclideanCLM]
  rwa [hlhs, hrhs] at hbound

/-- Relaxed `√(2 / μ)` form of `l2_opNorm_cfcSqrt_sub_le_of_left_bound`. -/
theorem l2_opNorm_cfcSqrt_sub_le_sqrt_two_div_of_left_bound {n : Type*} [Fintype n]
    [DecidableEq n] {M₁ M₂ : Matrix n n ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hM₁ : (M₁ - μ • (1 : Matrix n n ℝ)).PosSemidef) (hM₂ : M₂.PosSemidef) :
    ‖CFC.sqrt M₁ - CFC.sqrt M₂‖ ≤ Real.sqrt (2 / μ) * ‖M₁ - M₂‖ := by
  calc ‖CFC.sqrt M₁ - CFC.sqrt M₂‖
      ≤ (Real.sqrt μ)⁻¹ * ‖M₁ - M₂‖ :=
        l2_opNorm_cfcSqrt_sub_le_of_left_bound hμ hM₁ hM₂
    _ = 1 * (Real.sqrt μ)⁻¹ * ‖M₁ - M₂‖ := by rw [one_mul]
    _ ≤ Real.sqrt 2 * (Real.sqrt μ)⁻¹ * ‖M₁ - M₂‖ := by
        gcongr; exact Real.one_le_sqrt.mpr (by norm_num)
    _ = Real.sqrt (2 / μ) * ‖M₁ - M₂‖ := by
        rw [Real.sqrt_div (by positivity), div_eq_mul_inv]

/-- For Hermitian `A` and positive semidefinite `B`, `‖A₊ - B‖ ≤ 2 * ‖A - B‖` in
`Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_posSemidefPart_sub_le_two_mul_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosSemidef) :
    ‖hA.posSemidefPart - B‖ ≤ 2 * ‖A - B‖ := by
  have hsplit : hA.posSemidefPart - B = hA.neg.posSemidefPart + (A - B) := by
    rw [← hA.posSemidefPart_sub_self]
    abel
  have hneg : ‖hA.neg.posSemidefPart‖ ≤ ‖B - A‖ :=
    hA.l2_opNorm_posSemidefPart_neg_le_of_posSemidef hB
  calc ‖hA.posSemidefPart - B‖
      = ‖hA.neg.posSemidefPart + (A - B)‖ := by rw [hsplit]
    _ ≤ ‖hA.neg.posSemidefPart‖ + ‖A - B‖ := norm_add_le _ _
    _ ≤ ‖B - A‖ + ‖A - B‖ := add_le_add hneg le_rfl
    _ = 2 * ‖A - B‖ := by rw [norm_sub_rev B A, two_mul]

/-- The spectral positive part `A₊` does not exceed `A` in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_posSemidefPart_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ‖hA.posSemidefPart‖ ≤ ‖A‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim hA.posSemidefPart 0, norm_zero]
    exact norm_nonneg A
  · rw [hA.posSemidef_posSemidefPart.l2_opNorm_eq_eigenvalues₀_zero,
      hA.eigenvalues₀_posSemidefPart]
    refine max_le ?_ (norm_nonneg A)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have heig : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hA.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
      simp [IsHermitian.eigenvalues, e]
    rw [heig, hA.l2_opNorm_eq_norm_eigenvalues]
    calc hA.eigenvalues (e ⟨0, Fintype.card_pos⟩)
        ≤ |hA.eigenvalues (e ⟨0, Fintype.card_pos⟩)| := le_abs_self _
      _ ≤ ‖hA.eigenvalues‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_le_pi_norm hA.eigenvalues (e ⟨0, Fintype.card_pos⟩)

/-- For arbitrary real symmetric matrices `A₁, A₂`, `‖A₁₊ - A₂₊‖ ≤ √n * ‖A₁ - A₂‖` in
`Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_posSemidefPart_sub_le_sqrt_card {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    ‖hA₁.posSemidefPart - hA₂.posSemidefPart‖ ≤
      Real.sqrt (Fintype.card n : ℝ) * ‖A₁ - A₂‖ := by
  simpa only [l2_opNorm_toEuclideanCLM] using
    opNorm_toEuclideanCLM_posSemidefPart_sub_le hA₁ hA₂

private lemma l2_opNorm_inv_le_of_sub_smul_one_posSemidef {m : Type*} [Fintype m]
    [DecidableEq m] {S : Matrix m m ℝ} {c : ℝ} (hc : 0 < c)
    (hS : (S - c • (1 : Matrix m m ℝ)).PosSemidef) :
    ‖S⁻¹‖ ≤ c⁻¹ := by
  have hS_pd : S.PosDef := posDef_of_sub_smul_one_posSemidef hc hS
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun x ↦ ?_
  set y := toEuclideanCLM (𝕜 := ℝ) S⁻¹ x
  have hSy : toEuclideanCLM (𝕜 := ℝ) S y = x := by
    rw [← _root_.mul_apply_eq_comp, ← map_mul,
      mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_pd.isUnit), map_one,
      _root_.one_apply_eq_self]
  have hquad : c * ‖y‖ ^ 2 ≤ ⟪y, x⟫_ℝ := by
    have hq := hS.dotProduct_mulVec_nonneg y.ofLp
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      star_trivial, smul_eq_mul, sub_nonneg, ← inner_toEuclideanCLM, hSy] at hq
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      ← real_inner_self_eq_norm_sq] using hq
  have hcs : ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
  have hle : c * ‖y‖ ≤ ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
    · rw [← hy0, mul_zero]; exact norm_nonneg x
    · exact le_of_mul_le_mul_right (by nlinarith) hy_pos
  rwa [inv_mul_eq_div, le_div_iff₀' hc]

section KalmanNormBounds

variable {nx nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz] [DecidableEq nz]

/-- Under `(Γ - γmin • 1).PosSemidef` with `γmin > 0`, the inverse innovation covariance has
operator norm at most `γmin⁻¹`. -/
theorem l2_opNorm_inv_kalmanInnov_le (H : Matrix nz nx ℝ) {Γ : Matrix nz nz ℝ} {γmin : ℝ}
    (hγ : 0 < γmin) (hΓ : (Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef)
    {θ : Matrix nx nx ℝ} (hθ : θ.IsHermitian) :
    ‖(H * hθ.posSemidefPart * Hᵀ + Γ)⁻¹‖ ≤ γmin⁻¹ :=
  l2_opNorm_inv_le_of_sub_smul_one_posSemidef hγ (posSemidef_kalmanInnov_sub H hΓ hθ)

/-- Under `(Γ - γmin • 1).PosSemidef` with `γmin > 0`, the Kalman gain satisfies
`‖kalmanGainOp H Γ θ hθ‖ ≤ ‖θ‖ * ‖H‖ / γmin`. -/
theorem l2_opNorm_kalmanGainOp_le (H : Matrix nz nx ℝ) {Γ : Matrix nz nz ℝ} {γmin : ℝ}
    (hγ : 0 < γmin) (hΓ : (Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef)
    {θ : Matrix nx nx ℝ} (hθ : θ.IsHermitian) :
    ‖kalmanGainOp H Γ θ hθ‖ ≤ ‖θ‖ * ‖H‖ / γmin := by
  have hHt : ‖Hᵀ‖ = ‖H‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose H
  rw [kalmanGainOp_def, div_eq_mul_inv]
  calc ‖θ * Hᵀ * (H * hθ.posSemidefPart * Hᵀ + Γ)⁻¹‖
      ≤ ‖θ * Hᵀ‖ * ‖(H * hθ.posSemidefPart * Hᵀ + Γ)⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ (‖θ‖ * ‖Hᵀ‖) * γmin⁻¹ :=
        mul_le_mul (l2_opNorm_mul θ Hᵀ) (l2_opNorm_inv_kalmanInnov_le H hγ hΓ hθ)
          (norm_nonneg _) (by positivity)
    _ = ‖θ‖ * ‖H‖ * γmin⁻¹ := by rw [hHt]

private lemma l2_opNorm_kalmanGainOp_sub_le_of_posSemidefPart_bound (H : Matrix nz nx ℝ)
    {Γ : Matrix nz nz ℝ} {γmin : ℝ} (hγ : 0 < γmin)
    (hΓ : (Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef) {θ₁ θ₂ : Matrix nx nx ℝ}
    (hθ₁ : θ₁.IsHermitian) (hθ₂ : θ₂.IsHermitian) {C : ℝ}
    (hC : ‖hθ₂.posSemidefPart - hθ₁.posSemidefPart‖ ≤ C * ‖θ₁ - θ₂‖) :
    ‖kalmanGainOp H Γ θ₁ hθ₁ - kalmanGainOp H Γ θ₂ hθ₂‖ ≤
      (‖H‖ / γmin) * (1 + C * ‖kalmanGainOp H Γ θ₁ hθ₁‖ * ‖H‖) * ‖θ₁ - θ₂‖ := by
  set S₁ := H * hθ₁.posSemidefPart * Hᵀ + Γ
  set S₂ := H * hθ₂.posSemidefPart * Hᵀ + Γ
  set K₁ := kalmanGainOp H Γ θ₁ hθ₁
  set K₂ := kalmanGainOp H Γ θ₂ hθ₂
  have hS₁ : IsUnit S₁ := isUnit_kalmanInnov_of_posSemidefPart H hγ hΓ hθ₁
  have hS₂ : IsUnit S₂ := isUnit_kalmanInnov_of_posSemidefPart H hγ hΓ hθ₂
  have hK₁S₁ : K₁ * S₁ = θ₁ * Hᵀ := by
    calc K₁ * S₁ = θ₁ * (Hᵀ * (S₁⁻¹ * S₁)) := by
          dsimp only [K₁, S₁]
          rw [kalmanGainOp_def, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = θ₁ * Hᵀ := by
          rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det S₁).mp hS₁), Matrix.mul_one]
  have hS₂_sub_S₁ : S₂ - S₁ = H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ := by
    simp only [S₁, S₂, add_sub_add_right_eq_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hdiff : K₁ - K₂ =
      ((θ₁ - θ₂) * Hᵀ + K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ) * S₂⁻¹ := by
    have hK₁S₂ : K₁ * S₂ =
        θ₁ * Hᵀ + K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ := by
      calc K₁ * S₂ = K₁ * (S₁ + (S₂ - S₁)) := by rw [add_sub_cancel]
        _ = K₁ * S₁ + K₁ * (S₂ - S₁) := Matrix.mul_add _ _ _
        _ = θ₁ * Hᵀ + K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ := by
            rw [hK₁S₁, hS₂_sub_S₁, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    calc K₁ - K₂ = K₁ * (S₂ * S₂⁻¹) - θ₂ * Hᵀ * S₂⁻¹ := by
          rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det S₂).mp hS₂), Matrix.mul_one]; rfl
      _ = (K₁ * S₂ - θ₂ * Hᵀ) * S₂⁻¹ := by
          rw [Matrix.sub_mul, ← Matrix.mul_assoc]
      _ = ((θ₁ - θ₂) * Hᵀ + K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ) * S₂⁻¹ := by
          rw [hK₁S₂, add_sub_right_comm, ← Matrix.sub_mul]
  have hHt : ‖Hᵀ‖ = ‖H‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose H
  have hS₂_inv : ‖S₂⁻¹‖ ≤ γmin⁻¹ := l2_opNorm_inv_kalmanInnov_le H hγ hΓ hθ₂
  have hterm1 : ‖(θ₁ - θ₂) * Hᵀ‖ ≤ ‖θ₁ - θ₂‖ * ‖H‖ := by
    simpa only [hHt] using l2_opNorm_mul (θ₁ - θ₂) Hᵀ
  have hterm2 : ‖K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ‖ ≤
      ‖K₁‖ * ‖H‖ * (C * ‖θ₁ - θ₂‖) * ‖H‖ := by
    calc ‖K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ‖
        ≤ ‖K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart)‖ * ‖Hᵀ‖ := l2_opNorm_mul _ _
      _ ≤ (‖K₁ * H‖ * ‖hθ₂.posSemidefPart - hθ₁.posSemidefPart‖) * ‖Hᵀ‖ := by
          gcongr; exact l2_opNorm_mul _ _
      _ ≤ ((‖K₁‖ * ‖H‖) * (C * ‖θ₁ - θ₂‖)) * ‖H‖ := by
          rw [hHt]; gcongr; exact l2_opNorm_mul _ _
  calc ‖K₁ - K₂‖
      ≤ ‖(θ₁ - θ₂) * Hᵀ + K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ‖ * ‖S₂⁻¹‖ := by
        rw [hdiff]; exact l2_opNorm_mul _ _
    _ ≤ (‖(θ₁ - θ₂) * Hᵀ‖ + ‖K₁ * H * (hθ₂.posSemidefPart - hθ₁.posSemidefPart) * Hᵀ‖) *
          γmin⁻¹ := mul_le_mul (norm_add_le _ _) hS₂_inv (norm_nonneg _) (by positivity)
    _ ≤ (‖θ₁ - θ₂‖ * ‖H‖ + ‖K₁‖ * ‖H‖ * (C * ‖θ₁ - θ₂‖) * ‖H‖) * γmin⁻¹ := by
        gcongr
    _ = (‖H‖ / γmin) * (1 + C * ‖K₁‖ * ‖H‖) * ‖θ₁ - θ₂‖ := by
        rw [div_eq_mul_inv]; ring

/-- Lipschitz bound for `kalmanGainOp` when the first covariance matrix `θ₁` is positive
semidefinite and `θ₂` is Hermitian. -/
theorem l2_opNorm_kalmanGainOp_sub_le_of_posSemidef (H : Matrix nz nx ℝ) {Γ : Matrix nz nz ℝ}
    {γmin : ℝ} (hγ : 0 < γmin) (hΓ : (Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef)
    {θ₁ θ₂ : Matrix nx nx ℝ} (hθ₁ : θ₁.PosSemidef) (hθ₂ : θ₂.IsHermitian) :
    ‖kalmanGainOp H Γ θ₁ hθ₁.isHermitian - kalmanGainOp H Γ θ₂ hθ₂‖ ≤
      (‖H‖ / γmin) * (1 + 2 * ‖kalmanGainOp H Γ θ₁ hθ₁.isHermitian‖ * ‖H‖) * ‖θ₁ - θ₂‖ := by
  refine l2_opNorm_kalmanGainOp_sub_le_of_posSemidefPart_bound H hγ hΓ hθ₁.isHermitian hθ₂ ?_
  rw [IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ₁, norm_sub_rev θ₁ θ₂]
  exact l2_opNorm_posSemidefPart_sub_le_two_mul_of_posSemidef hθ₂ hθ₁

/-- Lipschitz bound for `kalmanGainOp` for general Hermitian matrices `θ₁, θ₂`. -/
theorem l2_opNorm_kalmanGainOp_sub_le (H : Matrix nz nx ℝ) {Γ : Matrix nz nz ℝ} {γmin : ℝ}
    (hγ : 0 < γmin) (hΓ : (Γ - γmin • (1 : Matrix nz nz ℝ)).PosSemidef)
    {θ₁ θ₂ : Matrix nx nx ℝ} (hθ₁ : θ₁.IsHermitian) (hθ₂ : θ₂.IsHermitian) :
    ‖kalmanGainOp H Γ θ₁ hθ₁ - kalmanGainOp H Γ θ₂ hθ₂‖ ≤
      (‖H‖ / γmin) *
        (1 + Real.sqrt (Fintype.card nx : ℝ) * ‖kalmanGainOp H Γ θ₁ hθ₁‖ * ‖H‖) *
        ‖θ₁ - θ₂‖ := by
  refine l2_opNorm_kalmanGainOp_sub_le_of_posSemidefPart_bound H hγ hΓ hθ₁ hθ₂ ?_
  rw [norm_sub_rev θ₁ θ₂]
  exact l2_opNorm_posSemidefPart_sub_le_sqrt_card hθ₂ hθ₁

end KalmanNormBounds

section EksBounds

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

private lemma eks_congruence_factorization {Γ₀ P : Matrix nx nx ℝ} (hΓ₀ : Γ₀.PosDef)
    (hP : P.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    let S := CFC.sqrt Γ₀
    let M := 1 + τ • (S⁻¹ * P * S⁻¹)
    IsUnit S ∧ IsUnit M ∧ (M - (1 : ℝ) • (1 : Matrix nx nx ℝ)).PosSemidef ∧
      1 + τ • P * Γ₀⁻¹ = S * M * S⁻¹ := by
  intro S M
  have hS_sq : S * S = Γ₀ := CFC.sqrt_mul_sqrt_self Γ₀ hΓ₀.posSemidef.nonneg
  have hS_det : S.det ≠ 0 := by
    intro h0
    have hpos := hΓ₀.det_pos
    rw [← hS_sq, det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hS_unit : IsUnit S := (isUnit_iff_isUnit_det S).mpr (Ne.isUnit hS_det)
  have hS_herm : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Γ₀)).isHermitian
  have hS_inv_herm : S⁻¹.IsHermitian := hS_herm.inv
  have hQ_psd : (S⁻¹ * P * S⁻¹).PosSemidef := by
    simpa only [hS_inv_herm.eq] using hP.conjTranspose_mul_mul_same S⁻¹
  have hM_sub : (M - (1 : ℝ) • (1 : Matrix nx nx ℝ)).PosSemidef := by
    simpa only [M, one_smul, add_sub_cancel_left] using hQ_psd.smul hτ
  have hM_pd : M.PosDef := posDef_of_sub_smul_one_posSemidef one_pos hM_sub
  have hΓ₀_inv : Γ₀⁻¹ = S⁻¹ * S⁻¹ := by
    apply inv_eq_right_inv
    rw [← hS_sq, Matrix.mul_assoc, ← Matrix.mul_assoc S S⁻¹ S⁻¹,
      mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_unit), Matrix.one_mul,
      mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_unit)]
  have hfac : 1 + τ • P * Γ₀⁻¹ = S * M * S⁻¹ := by
    symm
    calc S * (1 + τ • (S⁻¹ * P * S⁻¹)) * S⁻¹
        = (S + τ • (S * (S⁻¹ * P * S⁻¹))) * S⁻¹ := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      _ = S * S⁻¹ + τ • ((S * S⁻¹) * P * (S⁻¹ * S⁻¹)) := by
            rw [Matrix.add_mul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = 1 + τ • P * Γ₀⁻¹ := by
            rw [mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_unit),
              Matrix.one_mul, ← hΓ₀_inv, smul_mul_assoc]
  exact ⟨hS_unit, hM_pd.isUnit, hM_sub, hfac⟩

/-- For positive definite `Γ₀`, positive semidefinite `P`, and `0 ≤ τ`, `1 + τ • P * Γ₀⁻¹` is
a unit. -/
theorem isUnit_one_add_smul_mul_inv_of_posSemidef {Γ₀ P : Matrix nx nx ℝ} (hΓ₀ : Γ₀.PosDef)
    (hP : P.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsUnit (1 + τ • P * Γ₀⁻¹) := by
  obtain ⟨hS_unit, hM_unit, -, hfac⟩ := eks_congruence_factorization hΓ₀ hP hτ
  rw [hfac]
  exact (hS_unit.mul hM_unit).mul (isUnit_nonsing_inv_iff.mpr hS_unit)

/-- **EKS regularizer norm bound.** For positive definite `Γ₀`, positive semidefinite `P`, and
`0 ≤ τ`, congruence by `CFC.sqrt Γ₀` yields
`‖(1 + τ • P * Γ₀⁻¹)⁻¹‖ ≤ ‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖` in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_inv_one_add_smul_mul_inv_le {Γ₀ P : Matrix nx nx ℝ} (hΓ₀ : Γ₀.PosDef)
    (hP : P.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖(1 + τ • P * Γ₀⁻¹)⁻¹‖ ≤ ‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖ := by
  set S := CFC.sqrt Γ₀
  set M := 1 + τ • (S⁻¹ * P * S⁻¹)
  obtain ⟨hS_unit, hM_unit, hM_sub, hfac⟩ := eks_congruence_factorization hΓ₀ hP hτ
  have hinv : (1 + τ • P * Γ₀⁻¹)⁻¹ = S * M⁻¹ * S⁻¹ := by
    apply inv_eq_right_inv
    rw [hfac]
    calc (S * M * S⁻¹) * (S * M⁻¹ * S⁻¹)
        = S * (M * ((S⁻¹ * S) * (M⁻¹ * S⁻¹))) := by simp only [Matrix.mul_assoc]
      _ = S * ((M * M⁻¹) * S⁻¹) := by
          rw [nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp hS_unit), Matrix.one_mul,
            Matrix.mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM_unit), Matrix.one_mul,
            mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_unit)]
  have hM_norm : ‖M⁻¹‖ ≤ 1 := by
    simpa only [inv_one] using l2_opNorm_inv_le_of_sub_smul_one_posSemidef one_pos hM_sub
  rw [hinv]
  calc ‖S * M⁻¹ * S⁻¹‖
      ≤ ‖S * M⁻¹‖ * ‖S⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ (‖S‖ * ‖M⁻¹‖) * ‖S⁻¹‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ (‖S‖ * 1) * ‖S⁻¹‖ := by gcongr
    _ = ‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖ := by rw [mul_one]

/-- **EKS regularizer Lipschitz bound.** For positive definite `Γ₀`, positive semidefinite
`P₁, P₂`, and `0 ≤ τ`,
`‖(1 + τ • P₁ * Γ₀⁻¹)⁻¹ - (1 + τ • P₂ * Γ₀⁻¹)⁻¹‖ ≤
  (‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖) ^ 2 * τ * ‖Γ₀⁻¹‖ * ‖P₁ - P₂‖`. -/
theorem l2_opNorm_inv_one_add_smul_mul_inv_sub_le {Γ₀ P₁ P₂ : Matrix nx nx ℝ} (hΓ₀ : Γ₀.PosDef)
    (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖(1 + τ • P₁ * Γ₀⁻¹)⁻¹ - (1 + τ • P₂ * Γ₀⁻¹)⁻¹‖ ≤
      (‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖) ^ 2 * τ * ‖Γ₀⁻¹‖ * ‖P₁ - P₂‖ := by
  set A₁ := 1 + τ • P₁ * Γ₀⁻¹
  set A₂ := 1 + τ • P₂ * Γ₀⁻¹
  have hA₁ : IsUnit A₁ := isUnit_one_add_smul_mul_inv_of_posSemidef hΓ₀ hP₁ hτ
  have hA₂ : IsUnit A₂ := isUnit_one_add_smul_mul_inv_of_posSemidef hΓ₀ hP₂ hτ
  have hid : A₁⁻¹ - A₂⁻¹ = τ • (A₁⁻¹ * (P₂ - P₁) * Γ₀⁻¹ * A₂⁻¹) := by
    have hres : A₁⁻¹ - A₂⁻¹ = A₁⁻¹ * (A₂ - A₁) * A₂⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        mul_nonsing_inv A₂ ((isUnit_iff_isUnit_det A₂).mp hA₂), Matrix.mul_one,
        nonsing_inv_mul A₁ ((isUnit_iff_isUnit_det A₁).mp hA₁), Matrix.one_mul]
    have hdiffA : A₂ - A₁ = τ • ((P₂ - P₁) * Γ₀⁻¹) := by
      simp only [A₁, A₂, add_sub_add_left_eq_sub, smul_mul_assoc, ← smul_sub, ← Matrix.sub_mul]
    rw [hres, hdiffA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have hκ₁ := l2_opNorm_inv_one_add_smul_mul_inv_le hΓ₀ hP₁ hτ
  have hκ₂ := l2_opNorm_inv_one_add_smul_mul_inv_le hΓ₀ hP₂ hτ
  rw [hid, norm_smul, Real.norm_of_nonneg hτ]
  calc τ * ‖A₁⁻¹ * (P₂ - P₁) * Γ₀⁻¹ * A₂⁻¹‖
      ≤ τ * (‖A₁⁻¹ * (P₂ - P₁) * Γ₀⁻¹‖ * ‖A₂⁻¹‖) := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ τ * ((‖A₁⁻¹ * (P₂ - P₁)‖ * ‖Γ₀⁻¹‖) * ‖A₂⁻¹‖) := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ τ * (((‖A₁⁻¹‖ * ‖P₂ - P₁‖) * ‖Γ₀⁻¹‖) * ‖A₂⁻¹‖) := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ τ * (((‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖ * ‖P₁ - P₂‖) * ‖Γ₀⁻¹‖) *
          (‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖)) := by
        rw [norm_sub_rev P₂ P₁]; gcongr
    _ = (‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖) ^ 2 * τ * ‖Γ₀⁻¹‖ * ‖P₁ - P₂‖ := by ring

/-- **Non-commuting `Fin 2` counterexample to unit-norm contraction.** There exist a real positive
semidefinite `2 × 2` matrix `P` and a real positive definite `2 × 2` matrix `Γ₀` such that
`1 < ‖(1 + P * Γ₀⁻¹)⁻¹‖` in `Matrix.Norms.L2Operator`. -/
theorem exists_posSemidef_posDef_one_add_mul_inv_norm_gt_one_fin_two :
    ∃ (P Γ₀ : Matrix (Fin 2) (Fin 2) ℝ),
      P.PosSemidef ∧ Γ₀.PosDef ∧ 1 < ‖(1 + P * Γ₀⁻¹)⁻¹‖ := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 100
    | _, _ => 0
  let Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 101
    | 0, 1 => -10
    | 1, 0 => -10
    | 1, 1 => 1
  let Γ₀Inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 10
    | 1, 0 => 10
    | 1, 1 => 101
  let BInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 101
    | 0, 1 => -1000 / 101
    | 1, 0 => 0
    | 1, 1 => 1
  have hP : P.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp only [P, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply]
      nlinarith [sq_nonneg (x 0)]
  have hΓ₀ : Γ₀.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp only [Γ₀, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply]
      have hid : x 0 * (101 * x 0 + -10 * x 1) + x 1 * (-10 * x 0 + 1 * x 1) =
          x 0 ^ 2 + (10 * x 0 - x 1) ^ 2 := by ring
      rw [hid]
      by_contra hle
      rw [not_lt] at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (10 * x 0 - x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (10 * x 0 - x 1)]
      apply hx
      ext i
      fin_cases i <;> simp [hx0, hx1]
  have hΓ₀_mul : Γ₀ * Γ₀Inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Γ₀, Γ₀Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hΓ₀_inv : Γ₀⁻¹ = Γ₀Inv := inv_eq_right_inv hΓ₀_mul
  have hB_mul : (1 + P * Γ₀⁻¹) * BInv = 1 := by
    rw [hΓ₀_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Γ₀Inv, BInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
  have hB_inv : (1 + P * Γ₀⁻¹)⁻¹ = BInv := inv_eq_right_inv hB_mul
  have hentry : ‖BInv 0 1‖ ≤ ‖BInv‖ := norm_apply_le_l2_opNorm BInv 0 1
  have hval : ‖BInv 0 1‖ = 1000 / 101 := by
    simp only [BInv, of_apply, Real.norm_eq_abs]
    norm_num
  have hgt : 1 < ‖(1 + P * Γ₀⁻¹)⁻¹‖ := by
    rw [hB_inv]
    linarith
  exact ⟨P, Γ₀, hP, hΓ₀, hgt⟩

end EksBounds

end L2OperatorBounds

end MatrixPerturbation

end Papers.arxiv_2405_10146
