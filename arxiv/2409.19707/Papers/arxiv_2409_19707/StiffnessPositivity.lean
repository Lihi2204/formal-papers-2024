module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2409_19707.MaterialSpin
public import Papers.arxiv_2409_19707.SpatialStrain

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Positive Definiteness, Invertibility, and Coaxial Collapse of the Stiffness Tensor

Section 2.2 and Section 2.3 of `arXiv:2409.19707v1`, formalized under standard Lean axioms:
eigenvalue lower bounds for the Zaremba–Jaumann and Green–Naghdi operators, inverse characterization
of the logarithmic rate operator, Frobenius inner-product identities and positive definiteness of
`𝔸°(B)` for nonnegative material-spin weights, the `6 × 6` matrix `𝔸̃°(B)` and quadratic convexity,
principal-stretch criteria for invertibility and positive definiteness, totally positive weights,
and universal coaxial collapse to `2 B D` when `[B, D] = 0`.

## Main declarations

- `inner_zarembaJaumannOp_self`, `fderiv_log_comp_eq_two_smul_iff_eq_logarithmicRateOp`,
  `forall_fderiv_stress_comp_log_eq_two_smul_iff_eq_logarithmicRateOp`,
  `two_mul_principalEigenvalues_two_mul_norm_sq_le_inner_zarembaJaumannOp`,
  `two_mul_sqrt_principalEigenvalues_two_sq_mul_norm_sq_le_inner_greenNaghdiOp`.
- `inner_materialStiffnessOp_self`, `inner_sq_mul_adCommutator_diagSym3_sq`,
  `inner_sq_mul_mul_adCommutator_diagSym3_sq`, `isPosDefSym4_materialStiffnessOp_of_nonneg`.
- `materialStiffnessMat6`, `dotProduct_mulVec_materialStiffnessMat6`, `materialOffDiagCoeff`,
  `convexOn_inner_materialStiffnessOp_iff_posSemidef`,
  `strictConvexOn_inner_materialStiffnessOp_iff_posDef`, `materialStiffnessMat6_diagSym3_sq`.
- `materialStiffnessOp_eq_zero_iff_offDiagCoeff`,
  `inSym4PosDef_materialStiffnessOp_iff_offDiagCoeff`,
  `isInvertibleCorotationalOp_materialStiffnessOp_iff`,
  `isPositiveCorotationalOp_materialStiffnessOp_iff`, `errata_lem27_lem28_factor_two_disproof`,
  `errata_eq1288_symPosDef6_disproof`.
- `IsTotallyPositiveWeights`, `coe_materialStiffnessOp_of_adCommutator_eq_zero`,
  `corotationalRate_leftCauchyGreen_materialSpin_of_commute`,
  `adCommutator_eq_zero_iff_sqrt_adCommutator_eq_zero`,
  `coe_logarithmicRateOp_of_adCommutator_eq_zero`.

## Formalization Notes

1. In `pos_cor_1_2509.tex:1288`, the quadratic-convexity sentence writes
   `\widetilde{\mathbb{A}}^\circ(B) ∈ \Sym^{++}(6)` where `\Sym(6)` is intended before
   characterizing PSD/PD via convexity (`errata_eq1288_symPosDef6_disproof`).
2. In Section 2.3 (`pos_cor_1_2509.tex`, lines 1310–1340, Lemmas 2.7–2.8), `𝔸̃°(B)` is defined
   on unnormalized coordinates `(d₁₁, d₂₂, d₃₃, d₁₂, d₁₃, d₂₃) ∈ ℝ⁶`, where `<D B + B D, D>`
   restricts to `2 (λ_i² + λ_j²) d_{ij}²` and the `ν₁`-term to `ν₁ (λ_i² - λ_j²)² d_{ij}²`,
   while `a₄₄, a₅₅, a₆₆` multiply the `ν₂`- and `ν₃`-terms by an extraneous `1 / 2`. For
   `ν₁ = ν₃ = 0` and `ν₂(B) = -3 / tr(B²)`, all three `paperLiteralOffDiagCoeff` expressions are
   positive on `(0, ∞)³`, yet `𝔸°(B)` is singular at `diag(3 + √10, 1, 1)` and indefinite at
   `diag(9, 1, 1)` (`errata_lem27_lem28_factor_two_disproof`); `materialOffDiagCoeff` drops the
   extraneous `1 / 2`.
-/

public section
namespace Papers.arxiv_2409_19707
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Orthogonal Conjugation and Eigenvalue Helpers -/

private lemma coe_smul_sym3 (r : ℝ) (S : Sym3) : ((r • S : Sym3) : Mat3) = r • (S : Mat3) := rfl
private lemma sym3_coe_ne_zero {S : Sym3} (hS : S ≠ 0) : (S : Mat3) ≠ 0 :=
  fun h0 ↦ hS (Subtype.ext h0)
private lemma frobenius_inner_smul_left_real (r : ℝ) (X Y : Mat3) :
    ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by simpa using Matrix.frobenius_inner_smul_left r X Y
private lemma frobenius_inner_smul_right_real (X : Mat3) (r : ℝ) (Y : Mat3) :
    ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left_real, real_inner_comm]
private lemma conj_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3) * X * (Q : Mat3)ᵀ) * ((Q : Mat3) * Y * (Q : Mat3)ᵀ) =
      (Q : Mat3) * (X * Y) * (Q : Mat3)ᵀ := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3) (Y * (Q : Mat3)ᵀ),
    mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul]
private lemma conj_transpose_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3)ᵀ * X * (Q : Mat3)) * ((Q : Mat3)ᵀ * Y * (Q : Mat3)) =
      (Q : Mat3)ᵀ * (X * Y) * (Q : Mat3) := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Q : Mat3) (Q : Mat3)ᵀ (Y * (Q : Mat3)),
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.one_mul]
private lemma frobenius_inner_conj_orthogonal (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X Y : Mat3) : ⟪(Q : Mat3) * X * (Q : Mat3)ᵀ, (Q : Mat3) * Y * (Q : Mat3)ᵀ⟫_ℝ = ⟪X, Y⟫_ℝ := by
  have hQTQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul]
  calc (((Q : Mat3) * X * (Q : Mat3)ᵀ)ᵀ * ((Q : Mat3) * Y * (Q : Mat3)ᵀ)).trace
      = ((Q : Mat3) * Xᵀ * ((Q : Mat3)ᵀ * (Q : Mat3)) * Y * (Q : Mat3)ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ((Q : Mat3) * (Xᵀ * Y * (Q : Mat3)ᵀ)).trace := by
          rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Xᵀ * Y).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]; rw [hQTQ, Matrix.mul_one]
private lemma conjSym3_transpose_cancel (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (D : Sym3) :
    conjSym3 (Q : Mat3) (conjSym3 (Q : Mat3)ᵀ D) = D := Subtype.ext <| by
  simp only [coe_conjSym3, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3) (Q : Mat3)ᵀ, mem_orthogonalGroup_fin3_iff.mp Q.2,
    Matrix.one_mul, Matrix.mul_one]
private lemma conjSym3_cancel_transpose (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (D : Sym3) :
    conjSym3 (Q : Mat3)ᵀ (conjSym3 (Q : Mat3) D) = D := Subtype.ext <| by
  simp only [coe_conjSym3, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3), mem_orthogonalGroup_fin3_iff'.mp Q.2,
    Matrix.one_mul, Matrix.mul_one]
private lemma coe_sym3_eq_conj_transpose (U : Matrix.orthogonalGroup (Fin 3) ℝ) (D : Sym3) :
    (D : Mat3) = (U : Mat3) * ((U : Mat3)ᵀ * (D : Mat3) * (U : Mat3)) * (U : Mat3)ᵀ := by
  simpa only [coe_conjSym3, Matrix.transpose_transpose] using
    congrArg Subtype.val (conjSym3_transpose_cancel U D).symm
private lemma conjSym3_eq_zero_iff (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Sym3) :
    conjSym3 (Q : Mat3) X = 0 ↔ X = 0 :=
  ⟨fun h ↦ by rw [← conjSym3_cancel_transpose Q X, h]; exact Subtype.ext (by simp [coe_conjSym3]),
   fun h ↦ by rw [h]; exact Subtype.ext (by simp [coe_conjSym3])⟩
private lemma transpose_mem_orthogonalGroup (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    (Q : Mat3)ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_fin3_iff, Matrix.transpose_transpose]
  exact mem_orthogonalGroup_fin3_iff'.mp Q.2
private lemma principalEigenvalues_two_le (B : Sym3) (i : Fin 3) :
    principalEigenvalues B 2 ≤ principalEigenvalues B i :=
  antitone_principalEigenvalues B (by fin_cases i <;> decide)
private lemma principalEigenvalues_nonneg_of_mem_symPosSemidef3 {B : Sym3}
    (hB : B ∈ SymPosSemidef3) (i : Fin 3) : 0 ≤ principalEigenvalues B i := by classical
  rw [principalEigenvalues_apply, ← (sym3_coe_isHermitian B).eigenvalues_apply_equivOfCardEq _]
  exact ((mem_symPosSemidef3_iff B).mp hB).eigenvalues_nonneg _
private lemma norm_sq_eq_sum_conj_transpose (U : Matrix.orthogonalGroup (Fin 3) ℝ) (D : Sym3) :
    ‖(D : Mat3)‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, (((U : Mat3)ᵀ * (D : Mat3) * (U : Mat3)) i j) ^ 2 := by
  conv_lhs => rw [coe_sym3_eq_conj_transpose U D]
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_conj_orthogonal,
    Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-! ### Section 2.2: Classical Rate Bounds and Logarithmic Stiffness Characterization -/

/-- The Frobenius inner product `<zarembaJaumannOp B D, D>_ℝ` equals `2 * <B * D, D>_ℝ`. -/
theorem inner_zarembaJaumannOp_self (B D : Sym3) :
    ⟪(zarembaJaumannOp B D : Mat3), (D : Mat3)⟫_ℝ =
      2 * ⟪(B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ := by
  have hcomm : ⟪(D : Mat3) * (B : Mat3), (D : Mat3)⟫_ℝ =
      ⟪(B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ := by
    rw [frobenius_inner_mat3_eq_trace_mul_transpose, frobenius_inner_mat3_eq_trace_mul_transpose,
      sym3_coe_transpose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [coe_zarembaJaumannOp_apply, inner_add_left]; linarith
/-- Sharp spectral lower bound `λ_min(B) * ‖D‖² ≤ <B * D, D>_ℝ` on `Sym3`. -/
theorem principalEigenvalues_two_mul_norm_sq_le_inner_mul (B D : Sym3) :
    principalEigenvalues B 2 * ‖(D : Mat3)‖ ^ 2 ≤ ⟪(B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ := by
  obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
  let M : Mat3 := (U : Mat3)ᵀ * (D : Mat3) * (U : Mat3)
  have hBmat : (B : Mat3) = (U : Mat3) * Matrix.diagonal (principalEigenvalues B) * (U : Mat3)ᵀ :=
    by simpa only [coe_conjSym3, coe_diagSym3] using congrArg Subtype.val hBU
  have hinner : ⟪(B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ =
      ∑ i : Fin 3, ∑ j : Fin 3, principalEigenvalues B i * (M i j) ^ 2 := by
    rw [hBmat, coe_sym3_eq_conj_transpose U D, conj_mat3_mul, frobenius_inner_conj_orthogonal,
      Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.diagonal_mul]; ring
  rw [norm_sq_eq_sum_conj_transpose U D, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_right (principalEigenvalues_two_le B i) (sq_nonneg _)
/-- Sharp spectral lower bound `2 * λ_min(B) * ‖D‖² ≤ <zarembaJaumannOp B D, D>_ℝ`. -/
theorem two_mul_principalEigenvalues_two_mul_norm_sq_le_inner_zarembaJaumannOp (B D : Sym3) :
    2 * principalEigenvalues B 2 * ‖(D : Mat3)‖ ^ 2 ≤
      ⟪(zarembaJaumannOp B D : Mat3), (D : Mat3)⟫_ℝ := by
  rw [inner_zarembaJaumannOp_self]; linarith [principalEigenvalues_two_mul_norm_sq_le_inner_mul B D]
/-- Sharp lower bound `2 * (√(λ_min(B)))² * ‖D‖² ≤ <greenNaghdiOp B D, D>_ℝ` on `SymPosDef3`. -/
theorem two_mul_sqrt_principalEigenvalues_two_sq_mul_norm_sq_le_inner_greenNaghdiOp {B : Sym3}
    (hB : B ∈ SymPosDef3) (D : Sym3) :
    2 * (Real.sqrt (principalEigenvalues B 2)) ^ 2 * ‖(D : Mat3)‖ ^ 2 ≤
      ⟪(greenNaghdiOp B D : Mat3), (D : Mat3)⟫_ℝ := by
  obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
  let μ := principalEigenvalues B; let M : Mat3 := (U : Mat3)ᵀ * (D : Mat3) * (U : Mat3)
  have hV : CFC.sqrt (B : Mat3) = (U : Mat3) * Matrix.diagonal (Real.sqrt ∘ μ) * (U : Mat3)ᵀ := by
    rw [← coe_primarySymFun_sqrt (mem_symPosSemidef3_of_mem_symPosDef3 hB), hBU, diagSym3_def,
      coe_primarySymFun_conj_diagonal]
  have hinner : ⟪CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3), (D : Mat3)⟫_ℝ =
      ∑ i : Fin 3, ∑ j : Fin 3, Real.sqrt (μ i) * Real.sqrt (μ j) * (M i j) ^ 2 := by
    rw [hV, coe_sym3_eq_conj_transpose U D, conj_mat3_mul, conj_mat3_mul,
      frobenius_inner_conj_orthogonal, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]; ring
  rw [inner_greenNaghdiOp_apply, hinner, norm_sq_eq_sum_conj_transpose U D, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num); rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [sq]; exact mul_le_mul (Real.sqrt_le_sqrt (principalEigenvalues_two_le B i))
    (Real.sqrt_le_sqrt (principalEigenvalues_two_le B j)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- Equivalent eigenvalue form `2 * λ_min(B) * ‖D‖² ≤ <greenNaghdiOp B D, D>_ℝ` on `SymPosDef3`. -/
theorem two_mul_principalEigenvalues_two_mul_norm_sq_le_inner_greenNaghdiOp {B : Sym3}
    (hB : B ∈ SymPosDef3) (D : Sym3) :
    2 * principalEigenvalues B 2 * ‖(D : Mat3)‖ ^ 2 ≤
      ⟪(greenNaghdiOp B D : Mat3), (D : Mat3)⟫_ℝ := by
  simpa only [Real.sq_sqrt (principalEigenvalues_pos_of_mem_symPosDef3 hB 2).le] using
    two_mul_sqrt_principalEigenvalues_two_sq_mul_norm_sq_le_inner_greenNaghdiOp hB D
/-- On `SymPosDef3`, `(D_B log B)[𝔸 D] = 2 • D` for all `D` iff `𝔸 = logarithmicRateOp B`. -/
theorem fderiv_log_comp_eq_two_smul_iff_eq_logarithmicRateOp {B : Sym3} (hB : B ∈ SymPosDef3)
    (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    (∀ D : Sym3, fderiv ℝ (primarySymFun Real.log) B (𝔸 D) = (2 : ℝ) • D) ↔
      𝔸 = logarithmicRateOp B := by
  refine ⟨fun h ↦ LinearMap.ext fun D ↦ ?_, fun h D ↦ h ▸ fderiv_log_logarithmicRateOp hB D⟩
  have hsub : fderiv ℝ (primarySymFun Real.log) B (𝔸 D - logarithmicRateOp B D) = 0 := by
    rw [map_sub, h D, fderiv_log_logarithmicRateOp hB D, sub_self]
  exact sub_eq_zero.mp ((fderiv_primarySymFun_eq_zero_iff isStronglyMonotoneScale_log hB _).mp hsub)
/-- Stress-chain characterization of `logarithmicRateOp B`: `D_B(σ̂ ∘ log)(B)[𝔸 D] =
2 • D_{log B} σ̂(log B)[D]` for all differentiable `σ̂` iff `𝔸 = logarithmicRateOp B`. -/
theorem forall_fderiv_stress_comp_log_eq_two_smul_iff_eq_logarithmicRateOp {B : Sym3}
    (hB : B ∈ SymPosDef3) (𝔸 : Sym3 →ₗ[ℝ] Sym3) :
    (∀ σhat : Sym3 → Sym3, DifferentiableAt ℝ σhat (primarySymFun Real.log B) →
      ∀ D : Sym3, fderiv ℝ (σhat ∘ primarySymFun Real.log) B (𝔸 D) =
        (2 : ℝ) • fderiv ℝ σhat (primarySymFun Real.log B) D) ↔ 𝔸 = logarithmicRateOp B := by
  rw [← fderiv_log_comp_eq_two_smul_iff_eq_logarithmicRateOp hB 𝔸]
  refine ⟨fun h D ↦ ?_, fun h σhat hσhat D ↦ ?_⟩
  · have hid := h id differentiableAt_id D
    rwa [Function.id_comp, (hasFDerivAt_id (primarySymFun Real.log B)).fderiv,
      ContinuousLinearMap.id_apply] at hid
  · have hlog : DifferentiableAt ℝ (primarySymFun Real.log) B :=
      (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
        ((isStronglyMonotoneScale_iff Real.log).mp isStronglyMonotoneScale_log).1
        (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).differentiableAt
    exact (ContinuousLinearMap.ext_iff.mp
      (hσhat.hasFDerivAt.comp B hlog.hasFDerivAt).fderiv (𝔸 D)).trans
      ((congrArg (fderiv ℝ σhat (primarySymFun Real.log B)) (h D)).trans (map_smul _ _ _))
/-- By major symmetry, `InSym4PosDef` and `IsPosDefSym4` coincide on `materialStiffnessOp`. -/
theorem inSym4PosDef_materialStiffnessOp_iff_isPosDefSym4 (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    InSym4PosDef (materialStiffnessOp ν₁ ν₂ ν₃ B) ↔ IsPosDefSym4 (materialStiffnessOp ν₁ ν₂ ν₃ B) :=
  ⟨fun h ↦ ((inSym4PosDef_iff _).mp h).2,
   fun h ↦ (inSym4PosDef_iff _).mpr ⟨isMajorSymmetric_materialStiffnessOp ν₁ ν₂ ν₃ B, h⟩⟩

/-! ### Section 2.2: Component Inner Products and Nonnegative-Weight Positivity -/

private lemma transpose_adCommutator_sym3 (B D : Sym3) :
    (Matrix.adCommutator (B : Mat3) (D : Mat3))ᵀ = -Matrix.adCommutator (B : Mat3) (D : Mat3) := by
  rw [Matrix.adCommutator_transpose, sym3_coe_transpose, sym3_coe_transpose]
private lemma inner_skewPartSkew3_of_skew (M : Mat3) {K : Mat3} (hK : Kᵀ = -K) :
    ⟪(skewPartSkew3 M : Mat3), K⟫_ℝ = ⟪M, K⟫_ℝ := by
  have hMT : ⟪Mᵀ, K⟫_ℝ = -⟪M, K⟫_ℝ := by
    rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul,
      Matrix.transpose_transpose, ← Matrix.trace_transpose (M * K), Matrix.transpose_mul, hK,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  rw [coe_skewPartSkew3, Matrix.infinitesimalRotation_def, frobenius_inner_smul_left_real,
    inner_sub_left]; linarith
/-- First component identity for `<𝔸°(B) D, D>_ℝ`: `<D B + B D, D>_ℝ = 2 * <B D, D>_ℝ`. -/
theorem inner_anticommutator_sym3_self (B D : Sym3) :
    ⟪(D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ =
      2 * ⟪(B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ := by
  rw [add_comm, ← coe_zarembaJaumannOp_apply, inner_zarembaJaumannOp_self]
/-- Second component identity `<B sk(B D) - sk(B D) B, D>_ℝ = (1 / 2) * ‖[B, D]‖²`. -/
theorem inner_commutator_skewPart_mul_self (B D : Sym3) :
    ⟪(B : Mat3) * (skewPartSkew3 ((B : Mat3) * (D : Mat3)) : Mat3) -
        (skewPartSkew3 ((B : Mat3) * (D : Mat3)) : Mat3) * (B : Mat3), (D : Mat3)⟫_ℝ =
      (1 / 2 : ℝ) * ‖Matrix.adCommutator (B : Mat3) (D : Mat3)‖ ^ 2 := by
  rw [← Matrix.adCommutator_apply,
    Matrix.frobenius_inner_adCommutator_left_of_isSymm (sym3_coe_isSymm B),
    coe_skewPartSkew3_mul_sym3, frobenius_inner_smul_left_real, real_inner_self_eq_norm_sq]
/-- Third component identity `<B sk(B² D) - sk(B² D) B, D>_ℝ = <B² D, [B, D]>_ℝ`. -/
theorem inner_commutator_skewPart_sq_mul_self (B D : Sym3) :
    ⟪(B : Mat3) * (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3)) : Mat3) -
        (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3)) : Mat3) * (B : Mat3), (D : Mat3)⟫_ℝ =
      ⟪(B : Mat3) ^ 2 * (D : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ := by
  rw [← Matrix.adCommutator_apply,
    Matrix.frobenius_inner_adCommutator_left_of_isSymm (sym3_coe_isSymm B),
    inner_skewPartSkew3_of_skew _ (transpose_adCommutator_sym3 B D)]
/-- Fourth component identity `<B sk(B² D B) - sk(B² D B) B, D>_ℝ = <B² D B, [B, D]>_ℝ`. -/
theorem inner_commutator_skewPart_sq_mul_mul_self (B D : Sym3) :
    ⟪(B : Mat3) * (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) : Mat3) -
        (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) : Mat3) * (B : Mat3),
        (D : Mat3)⟫_ℝ =
      ⟪(B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ := by
  rw [← Matrix.adCommutator_apply,
    Matrix.frobenius_inner_adCommutator_left_of_isSymm (sym3_coe_isSymm B),
    inner_skewPartSkew3_of_skew _ (transpose_adCommutator_sym3 B D)]
/-- Quadratic form expansion of `<materialStiffnessOp ν₁ ν₂ ν₃ B D, D>_ℝ`. -/
theorem inner_materialStiffnessOp_self (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3), (D : Mat3)⟫_ℝ =
      2 * ⟪(B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ +
        (ν₁ / 2) * ‖Matrix.adCommutator (B : Mat3) (D : Mat3)‖ ^ 2 +
        ν₂ * ⟪(B : Mat3) ^ 2 * (D : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ +
        ν₃ * ⟪(B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3),
          Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ := by
  rw [coe_materialStiffnessOp_apply, inner_add_left, inner_add_left, inner_add_left,
    frobenius_inner_smul_left_real, frobenius_inner_smul_left_real, frobenius_inner_smul_left_real,
    inner_anticommutator_sym3_self, inner_commutator_skewPart_mul_self,
    inner_commutator_skewPart_sq_mul_self, inner_commutator_skewPart_sq_mul_mul_self]; ring
private lemma adCommutator_conjSym3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B D : Sym3) :
    Matrix.adCommutator (conjSym3 (Q : Mat3) B : Mat3) (conjSym3 (Q : Mat3) D : Mat3) =
      (Q : Mat3) * Matrix.adCommutator (B : Mat3) (D : Mat3) * (Q : Mat3)ᵀ := by
  rw [Matrix.adCommutator_apply, Matrix.adCommutator_apply, coe_conjSym3, coe_conjSym3,
    conj_mat3_mul, conj_mat3_mul, Matrix.mul_sub, Matrix.sub_mul]
/-- Orthogonal conjugation invariance of `<B² D, [B, D]>_ℝ` on `Sym3`. -/
theorem inner_sq_mul_adCommutator_conjSym3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B D : Sym3) :
    ⟪(conjSym3 (Q : Mat3) B : Mat3) ^ 2 * (conjSym3 (Q : Mat3) D : Mat3),
        Matrix.adCommutator (conjSym3 (Q : Mat3) B : Mat3) (conjSym3 (Q : Mat3) D : Mat3)⟫_ℝ =
      ⟪(B : Mat3) ^ 2 * (D : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ := by
  have hL : (conjSym3 (Q : Mat3) B : Mat3) ^ 2 * (conjSym3 (Q : Mat3) D : Mat3) =
      (Q : Mat3) * ((B : Mat3) ^ 2 * (D : Mat3)) * (Q : Mat3)ᵀ := by
    rw [sq, sq, coe_conjSym3, coe_conjSym3, conj_mat3_mul, conj_mat3_mul]
  rw [hL, adCommutator_conjSym3, frobenius_inner_conj_orthogonal]
/-- Orthogonal conjugation invariance of `<B² D B, [B, D]>_ℝ` on `Sym3`. -/
theorem inner_sq_mul_mul_adCommutator_conjSym3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B D : Sym3) :
    ⟪(conjSym3 (Q : Mat3) B : Mat3) ^ 2 * (conjSym3 (Q : Mat3) D : Mat3) *
        (conjSym3 (Q : Mat3) B : Mat3),
        Matrix.adCommutator (conjSym3 (Q : Mat3) B : Mat3) (conjSym3 (Q : Mat3) D : Mat3)⟫_ℝ =
      ⟪(B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ := by
  have hL : (conjSym3 (Q : Mat3) B : Mat3) ^ 2 * (conjSym3 (Q : Mat3) D : Mat3) *
        (conjSym3 (Q : Mat3) B : Mat3) =
      (Q : Mat3) * ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) * (Q : Mat3)ᵀ := by
    rw [sq, sq, coe_conjSym3, coe_conjSym3, conj_mat3_mul, conj_mat3_mul, conj_mat3_mul]
  rw [hL, adCommutator_conjSym3, frobenius_inner_conj_orthogonal]
/-- Back-rotated form `<B² D, [B, D]>_ℝ = <b² D̄, [b, D̄]>_ℝ` for `B = Qᵀ b Q, D̄ = Q D Qᵀ`. -/
theorem inner_sq_mul_adCommutator_backRotated (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (b D : Sym3) :
    let B := conjSym3 (Q : Mat3)ᵀ b; let Dbar := conjSym3 (Q : Mat3) D
    ⟪(B : Mat3) ^ 2 * (D : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ =
      ⟪(b : Mat3) ^ 2 * (Dbar : Mat3), Matrix.adCommutator (b : Mat3) (Dbar : Mat3)⟫_ℝ := by
  intro B Dbar
  conv_lhs => rw [← conjSym3_cancel_transpose Q D]
  exact inner_sq_mul_adCommutator_conjSym3 ⟨(Q : Mat3)ᵀ, transpose_mem_orthogonalGroup Q⟩ b Dbar
/-- Back-rotated frame form `<B² D B, [B, D]>_ℝ = <b² D̄ b, [b, D̄]>_ℝ` for `B = Qᵀ b Q`. -/
theorem inner_sq_mul_mul_adCommutator_backRotated (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (b D : Sym3) :
    let B := conjSym3 (Q : Mat3)ᵀ b; let Dbar := conjSym3 (Q : Mat3) D
    ⟪(B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ =
      ⟪(b : Mat3) ^ 2 * (Dbar : Mat3) * (b : Mat3),
        Matrix.adCommutator (b : Mat3) (Dbar : Mat3)⟫_ℝ := by
  intro B Dbar
  conv_lhs => rw [← conjSym3_cancel_transpose Q D]
  exact inner_sq_mul_mul_adCommutator_conjSym3 ⟨(Q : Mat3)ᵀ, transpose_mem_orthogonalGroup Q⟩ b Dbar
/-- Explicit off-diagonal expansion of `<b² D̄, [b, D̄]>_ℝ` at `b = diag(ℓ₁², ℓ₂², ℓ₃²)`. -/
theorem inner_sq_mul_adCommutator_diagSym3_sq (ℓ₁ ℓ₂ ℓ₃ : ℝ) (Dbar : Sym3) :
    let b := diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]
    ⟪(b : Mat3) ^ 2 * (Dbar : Mat3), Matrix.adCommutator (b : Mat3) (Dbar : Mat3)⟫_ℝ =
      ((Dbar : Mat3) 0 1) ^ 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * (ℓ₁ ^ 2 - ℓ₂ ^ 2) ^ 2 +
        ((Dbar : Mat3) 0 2) ^ 2 * (ℓ₁ ^ 2 - ℓ₃ ^ 2) ^ 2 * (ℓ₁ ^ 2 + ℓ₃ ^ 2) +
        ((Dbar : Mat3) 1 2) ^ 2 * (ℓ₂ ^ 2 - ℓ₃ ^ 2) ^ 2 * (ℓ₂ ^ 2 + ℓ₃ ^ 2) := by
  intro b; have hsym := sym3_coe_isSymm Dbar; rw [Matrix.frobenius_real_inner_eq_sum_mul]
  rw [sq (b : Mat3), Matrix.adCommutator_apply, coe_diagSym3]
  simp [Fin.sum_univ_three, Matrix.diagonal_mul, Matrix.mul_diagonal,
    hsym.apply 1 0, hsym.apply 2 0, hsym.apply 2 1]; ring
/-- Explicit off-diagonal expansion of `<b² D̄ b, [b, D̄]>_ℝ` at `b = diag(ℓ₁², ℓ₂², ℓ₃²)`. -/
theorem inner_sq_mul_mul_adCommutator_diagSym3_sq (ℓ₁ ℓ₂ ℓ₃ : ℝ) (Dbar : Sym3) :
    let b := diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]
    ⟪(b : Mat3) ^ 2 * (Dbar : Mat3) * (b : Mat3), Matrix.adCommutator (b : Mat3) (Dbar : Mat3)⟫_ℝ =
      ((Dbar : Mat3) 0 1) ^ 2 * ℓ₁ ^ 2 * ℓ₂ ^ 2 * (ℓ₁ ^ 2 - ℓ₂ ^ 2) ^ 2 +
        ℓ₃ ^ 2 * (((Dbar : Mat3) 1 2) ^ 2 * ℓ₂ ^ 2 * (ℓ₂ ^ 2 - ℓ₃ ^ 2) ^ 2 +
          ((Dbar : Mat3) 0 2) ^ 2 * (ℓ₁ ^ 3 - ℓ₁ * ℓ₃ ^ 2) ^ 2) := by
  intro b; have hsym := sym3_coe_isSymm Dbar; rw [Matrix.frobenius_real_inner_eq_sum_mul]
  rw [sq (b : Mat3), Matrix.adCommutator_apply, coe_diagSym3]
  simp [Fin.sum_univ_three, Matrix.diagonal_mul, Matrix.mul_diagonal,
    hsym.apply 1 0, hsym.apply 2 0, hsym.apply 2 1]; ring
/-- Nonnegativity of `<b² D̄, [b, D̄]>_ℝ` at `b = diag(ℓ₁², ℓ₂², ℓ₃²)`. -/
theorem inner_sq_mul_adCommutator_diagSym3_sq_nonneg (ℓ₁ ℓ₂ ℓ₃ : ℝ) (Dbar : Sym3) :
    let b := diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]
    0 ≤ ⟪(b : Mat3) ^ 2 * (Dbar : Mat3), Matrix.adCommutator (b : Mat3) (Dbar : Mat3)⟫_ℝ := by
  dsimp only; rw [inner_sq_mul_adCommutator_diagSym3_sq]; positivity
/-- Nonnegativity of `<b² D̄ b, [b, D̄]>_ℝ` at `b = diag(ℓ₁², ℓ₂², ℓ₃²)`. -/
theorem inner_sq_mul_mul_adCommutator_diagSym3_sq_nonneg (ℓ₁ ℓ₂ ℓ₃ : ℝ) (Dbar : Sym3) :
    let b := diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]
    0 ≤ ⟪(b : Mat3) ^ 2 * (Dbar : Mat3) * (b : Mat3),
      Matrix.adCommutator (b : Mat3) (Dbar : Mat3)⟫_ℝ := by
  dsimp only; rw [inner_sq_mul_mul_adCommutator_diagSym3_sq]; positivity
private lemma diagSym3_principalEigenvalues_eq_sq {B : Sym3} (hB : B ∈ SymPosSemidef3) :
    diagSym3 (principalEigenvalues B) = diagSym3 ![Real.sqrt (principalEigenvalues B 0) ^ 2,
      Real.sqrt (principalEigenvalues B 1) ^ 2, Real.sqrt (principalEigenvalues B 2) ^ 2] := by
  congr 1; ext i; fin_cases i <;>
    exact (Real.sq_sqrt (principalEigenvalues_nonneg_of_mem_symPosSemidef3 hB _)).symm
/-- For every `B ∈ SymPosSemidef3` and `D : Sym3`, `<B² D, [B, D]>_ℝ ≥ 0`. -/
theorem inner_sq_mul_adCommutator_nonneg_of_mem_symPosSemidef3 {B : Sym3}
    (hB : B ∈ SymPosSemidef3) (D : Sym3) :
    0 ≤ ⟪(B : Mat3) ^ 2 * (D : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ := by
  obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
  rw [hBU, diagSym3_principalEigenvalues_eq_sq hB]
  conv_rhs => rw [← conjSym3_transpose_cancel U D]
  rw [inner_sq_mul_adCommutator_conjSym3]
  exact inner_sq_mul_adCommutator_diagSym3_sq_nonneg _ _ _ _
/-- For every `B ∈ SymPosSemidef3` and `D : Sym3`, `<B² D B, [B, D]>_ℝ ≥ 0`. -/
theorem inner_sq_mul_mul_adCommutator_nonneg_of_mem_symPosSemidef3 {B : Sym3}
    (hB : B ∈ SymPosSemidef3) (D : Sym3) :
    0 ≤ ⟪(B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3),
      Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ := by
  obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
  rw [hBU, diagSym3_principalEigenvalues_eq_sq hB]
  conv_rhs => rw [← conjSym3_transpose_cancel U D]
  rw [inner_sq_mul_mul_adCommutator_conjSym3]
  exact inner_sq_mul_mul_adCommutator_diagSym3_sq_nonneg _ _ _ _
/-- For every positive-definite `B ∈ SymPosDef3` and `D : Sym3`, `<B² D, [B, D]>_ℝ ≥ 0`. -/
theorem inner_sq_mul_adCommutator_nonneg {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    0 ≤ ⟪(B : Mat3) ^ 2 * (D : Mat3), Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ :=
  inner_sq_mul_adCommutator_nonneg_of_mem_symPosSemidef3 (mem_symPosSemidef3_of_mem_symPosDef3 hB) D
/-- For every positive-definite `B ∈ SymPosDef3` and `D : Sym3`, `<B² D B, [B, D]>_ℝ ≥ 0`. -/
theorem inner_sq_mul_mul_adCommutator_nonneg {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    0 ≤ ⟪(B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3),
      Matrix.adCommutator (B : Mat3) (D : Mat3)⟫_ℝ :=
  inner_sq_mul_mul_adCommutator_nonneg_of_mem_symPosSemidef3
    (mem_symPosSemidef3_of_mem_symPosDef3 hB) D
/-- Coercivity `2 * λ_min(B) * ‖D‖² ≤ <materialStiffnessOp ν₁ ν₂ ν₃ B D, D>_ℝ` for `ν_k ≥ 0`. -/
theorem two_mul_principalEigenvalues_two_mul_norm_sq_le_inner_materialStiffnessOp {ν₁ ν₂ ν₃ : ℝ}
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃) {B : Sym3} (hB : B ∈ SymPosSemidef3) (D : Sym3) :
    2 * principalEigenvalues B 2 * ‖(D : Mat3)‖ ^ 2 ≤
      ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3), (D : Mat3)⟫_ℝ := by
  rw [inner_materialStiffnessOp_self]
  have h0 := principalEigenvalues_two_mul_norm_sq_le_inner_mul B D
  have h1 : 0 ≤ (ν₁ / 2) * ‖Matrix.adCommutator (B : Mat3) (D : Mat3)‖ ^ 2 := by positivity
  have h2 := mul_nonneg hν₂ (inner_sq_mul_adCommutator_nonneg_of_mem_symPosSemidef3 hB D)
  have h3 := mul_nonneg hν₃ (inner_sq_mul_mul_adCommutator_nonneg_of_mem_symPosSemidef3 hB D)
  linarith
/-- For `ν₁, ν₂, ν₃ ≥ 0` and `B ∈ SymPosDef3`, `materialStiffnessOp` satisfies `IsPosDefSym4`. -/
theorem isPosDefSym4_materialStiffnessOp_of_nonneg {ν₁ ν₂ ν₃ : ℝ}
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃) {B : Sym3} (hB : B ∈ SymPosDef3) :
    IsPosDefSym4 (materialStiffnessOp ν₁ ν₂ ν₃ B) := by
  rw [isPosDefSym4_iff]; intro D hD
  have hmin := principalEigenvalues_pos_of_mem_symPosDef3 hB 2
  have hnorm : 0 < ‖(D : Mat3)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sym3_coe_ne_zero hD))
  exact lt_of_lt_of_le (by positivity)
    (two_mul_principalEigenvalues_two_mul_norm_sq_le_inner_materialStiffnessOp
      hν₁ hν₂ hν₃ (mem_symPosSemidef3_of_mem_symPosDef3 hB) D)
/-- For `ν₁, ν₂, ν₃ ≥ 0` and `B ∈ SymPosDef3`, `materialStiffnessOp ν₁ ν₂ ν₃ B ∈ Sym_4^{++}(6)`. -/
theorem inSym4PosDef_materialStiffnessOp_of_nonneg {ν₁ ν₂ ν₃ : ℝ}
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃) {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (materialStiffnessOp ν₁ ν₂ ν₃ B) :=
  (inSym4PosDef_materialStiffnessOp_iff_isPosDefSym4 ν₁ ν₂ ν₃ B).mpr
    (isPosDefSym4_materialStiffnessOp_of_nonneg hν₁ hν₂ hν₃ hB)

/-! ### Section 2.3: Six-Dimensional Matrix Representation and Quadratic Convexity -/

private lemma sym6CoordInv_sym6Coord (D : Sym3) : sym6CoordInv (sym6Coord D) = D := by
  rw [← ofLp_sym6CoordEquiv, ← sym6CoordEquiv_symm_apply, sym6CoordEquiv.symm_apply_apply]
private lemma sym6Coord_sym6CoordInv (v : Fin 6 → ℝ) : sym6Coord (sym6CoordInv v) = v := by
  rw [← ofLp_sym6CoordEquiv, ← sym6CoordEquiv_symm_apply (WithLp.toLp 2 v),
    sym6CoordEquiv.apply_symm_apply]
private lemma sym6CoordInv_add (u v : Fin 6 → ℝ) :
    sym6CoordInv (u + v) = sym6CoordInv u + sym6CoordInv v := by
  have h := sym6CoordEquiv.symm.map_add (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rwa [sym6CoordEquiv_symm_apply, sym6CoordEquiv_symm_apply, sym6CoordEquiv_symm_apply] at h
private lemma sym6CoordInv_smul (c : ℝ) (v : Fin 6 → ℝ) :
    sym6CoordInv (c • v) = c • sym6CoordInv v := by
  have h := sym6CoordEquiv.symm.map_smul c (WithLp.toLp 2 v)
  rwa [sym6CoordEquiv_symm_apply, sym6CoordEquiv_symm_apply] at h
private lemma sym6CoordInv_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 6 → ℝ) :
    sym6CoordInv (∑ i ∈ s, f i) = ∑ i ∈ s, sym6CoordInv (f i) :=
  map_sum (AddMonoidHom.mk' sym6CoordInv sym6CoordInv_add) f s
private lemma coe_sum_sym3 {ι : Type*} (s : Finset ι) (f : ι → Sym3) :
    ((∑ i ∈ s, f i : Sym3) : Mat3) = ∑ i ∈ s, (f i : Mat3) :=
  map_sum (AddSubgroup.subtype (selfAdjoint Mat3)) f s
private lemma sym6Coord_eq_zero_iff (D : Sym3) : sym6Coord D = 0 ↔ D = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← ofLp_sym6CoordEquiv 0, map_zero]; rfl⟩
  rw [← sym6CoordInv_sym6Coord D, h]
  have hz := sym6CoordEquiv.symm.map_zero; rwa [sym6CoordEquiv_symm_apply] at hz
/-- Symmetric `6 × 6` matrix `𝔸̃°(B)` of `<materialStiffnessOp ν₁ ν₂ ν₃ B D, D>_ℝ` on `ℝ⁶`. -/
noncomputable def materialStiffnessMat6 (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun p q ↦
    ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B (sym6CoordInv (Pi.single q 1)) : Mat3),
      (sym6CoordInv (Pi.single p 1) : Mat3)⟫_ℝ
theorem materialStiffnessMat6_def (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    materialStiffnessMat6 ν₁ ν₂ ν₃ B = Matrix.of fun p q ↦
      ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B (sym6CoordInv (Pi.single q 1)) : Mat3),
        (sym6CoordInv (Pi.single p 1) : Mat3)⟫_ℝ := by rfl
@[simp, grind =] theorem materialStiffnessMat6_apply (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) (p q : Fin 6) :
    materialStiffnessMat6 ν₁ ν₂ ν₃ B p q =
      ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B (sym6CoordInv (Pi.single q 1)) : Mat3),
        (sym6CoordInv (Pi.single p 1) : Mat3)⟫_ℝ := by rfl
/-- The `6 × 6` matrix `materialStiffnessMat6 ν₁ ν₂ ν₃ B` is symmetric for all weights and `B`. -/
theorem isSymm_materialStiffnessMat6 (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    (materialStiffnessMat6 ν₁ ν₂ ν₃ B).IsSymm := by
  ext p q; rw [Matrix.transpose_apply, materialStiffnessMat6_apply, materialStiffnessMat6_apply]
  exact (isMajorSymmetric_iff _).mp (isMajorSymmetric_materialStiffnessOp ν₁ ν₂ ν₃ B) _ _
/-- The `6 × 6` matrix `materialStiffnessMat6 ν₁ ν₂ ν₃ B` is Hermitian over `ℝ`. -/
theorem isHermitian_materialStiffnessMat6 (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    (materialStiffnessMat6 ν₁ ν₂ ν₃ B).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_materialStiffnessMat6 ν₁ ν₂ ν₃ B)
private lemma mulVec_materialStiffnessMat6_apply (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) (v : Fin 6 → ℝ)
    (p : Fin 6) : ((materialStiffnessMat6 ν₁ ν₂ ν₃ B) *ᵥ v) p =
      ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B (sym6CoordInv v) : Mat3),
        (sym6CoordInv (Pi.single p 1) : Mat3)⟫_ℝ := by
  have hv : v = ∑ q : Fin 6, v q • Pi.single q (1 : ℝ) := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [sym6CoordInv_sum, map_sum, coe_sum_sym3, sum_inner, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [materialStiffnessMat6_apply, sym6CoordInv_smul, map_smul, coe_smul_sym3,
    frobenius_inner_smul_left_real, mul_comm]
/-- Bilinear-form identity relating `materialStiffnessMat6 ν₁ ν₂ ν₃ B` on `ℝ⁶` to `Sym3`. -/
theorem dotProduct_mulVec_materialStiffnessMat6_coordInv (ν₁ ν₂ ν₃ : ℝ) (B : Sym3)
    (u v : Fin 6 → ℝ) : dotProduct u ((materialStiffnessMat6 ν₁ ν₂ ν₃ B) *ᵥ v) =
      ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B (sym6CoordInv v) : Mat3), (sym6CoordInv u : Mat3)⟫_ℝ := by
  have hu : u = ∑ p : Fin 6, u p • Pi.single p (1 : ℝ) := by
    ext p; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu]
  rw [sym6CoordInv_sum, coe_sum_sym3, inner_sum, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mulVec_materialStiffnessMat6_apply, sym6CoordInv_smul, coe_smul_sym3,
    frobenius_inner_smul_right_real]
/-- Exact quadratic-form identity `<𝔸̃°(B) sym6Coord(D), sym6Coord(D)>_{ℝ⁶} = <𝔸°(B) D, D>_ℝ`. -/
theorem dotProduct_mulVec_materialStiffnessMat6 (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    dotProduct (sym6Coord D) ((materialStiffnessMat6 ν₁ ν₂ ν₃ B) *ᵥ sym6Coord D) =
      ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3), (D : Mat3)⟫_ℝ := by
  rw [dotProduct_mulVec_materialStiffnessMat6_coordInv, sym6CoordInv_sym6Coord]
/-- Kernel correspondence between `materialStiffnessMat6` on `ℝ⁶` and `materialStiffnessOp`. -/
theorem mulVec_materialStiffnessMat6_eq_zero_iff (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) (v : Fin 6 → ℝ) :
    (materialStiffnessMat6 ν₁ ν₂ ν₃ B) *ᵥ v = 0 ↔
      materialStiffnessOp ν₁ ν₂ ν₃ B (sym6CoordInv v) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hS ↦ funext fun p ↦ by
    rw [Pi.zero_apply, mulVec_materialStiffnessMat6_apply, hS, AddSubgroup.coe_zero,
      inner_zero_left]⟩
  have hdot : dotProduct (sym6Coord (materialStiffnessOp ν₁ ν₂ ν₃ B (sym6CoordInv v)))
      ((materialStiffnessMat6 ν₁ ν₂ ν₃ B) *ᵥ v) = 0 := by rw [h0, dotProduct_zero]
  rw [dotProduct_mulVec_materialStiffnessMat6_coordInv, sym6CoordInv_sym6Coord] at hdot
  exact Subtype.ext (inner_self_eq_zero.mp hdot)
/-- `materialStiffnessMat6 ν₁ ν₂ ν₃ B` is positive semidefinite iff `𝔸°(B) ∈ Sym_4^+(6)`. -/
theorem posSemidef_materialStiffnessMat6_iff_inSym4PosSemidef (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    (materialStiffnessMat6 ν₁ ν₂ ν₃ B).PosSemidef ↔
      InSym4PosSemidef (materialStiffnessOp ν₁ ν₂ ν₃ B) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, inSym4PosSemidef_iff, isPosSemidefSym4_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨isMajorSymmetric_materialStiffnessOp ν₁ ν₂ ν₃ B, fun D ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨isHermitian_materialStiffnessMat6 ν₁ ν₂ ν₃ B, fun v ↦ ?_⟩⟩
  · rw [← dotProduct_mulVec_materialStiffnessMat6]; simpa only [star_trivial] using h (sym6Coord D)
  · simpa only [star_trivial, dotProduct_mulVec_materialStiffnessMat6_coordInv] using
      h (sym6CoordInv v)
/-- `materialStiffnessMat6 ν₁ ν₂ ν₃ B` is positive definite iff `𝔸°(B) ∈ Sym_4^{++}(6)`. -/
theorem posDef_materialStiffnessMat6_iff_inSym4PosDef (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    (materialStiffnessMat6 ν₁ ν₂ ν₃ B).PosDef ↔ InSym4PosDef (materialStiffnessOp ν₁ ν₂ ν₃ B) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, inSym4PosDef_iff, isPosDefSym4_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨isMajorSymmetric_materialStiffnessOp ν₁ ν₂ ν₃ B, fun D hD ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨isHermitian_materialStiffnessMat6 ν₁ ν₂ ν₃ B, fun v hv ↦ ?_⟩⟩
  · rw [← dotProduct_mulVec_materialStiffnessMat6]
    simpa only [star_trivial] using h (mt (sym6Coord_eq_zero_iff D).mp hD)
  · have hD : sym6CoordInv v ≠ 0 := fun h0 ↦
      hv (by rw [← sym6Coord_sym6CoordInv v, h0, (sym6Coord_eq_zero_iff 0).mpr rfl])
    simpa only [star_trivial, dotProduct_mulVec_materialStiffnessMat6_coordInv] using h _ hD
private lemma jensen_quadratic_sym4 {𝔸 : Sym3 →ₗ[ℝ] Sym3} (hsym : IsMajorSymmetric 𝔸)
    (X Y : Sym3) {a b : ℝ} (hab : a + b = 1) :
    a * ⟪(𝔸 X : Mat3), (X : Mat3)⟫_ℝ + b * ⟪(𝔸 Y : Mat3), (Y : Mat3)⟫_ℝ -
        ⟪(𝔸 (a • X + b • Y) : Mat3), ((a • X + b • Y : Sym3) : Mat3)⟫_ℝ =
      a * b * ⟪(𝔸 (X - Y) : Mat3), ((X - Y : Sym3) : Mat3)⟫_ℝ := by
  have hXY := (isMajorSymmetric_iff 𝔸).mp hsym Y X; have hb : b = 1 - a := eq_sub_of_add_eq' hab
  simp only [map_add, map_smul, map_sub, AddSubgroup.coe_add, AddSubgroup.coe_sub, coe_smul_sym3,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    frobenius_inner_smul_left_real, frobenius_inner_smul_right_real, hXY, hb]; ring
/-- Convexity of `D ↦ <𝔸°(B) D, D>_ℝ` on `Sym3` iff `(𝔸̃°(B)).PosSemidef`. -/
theorem convexOn_inner_materialStiffnessOp_iff_posSemidef (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    ConvexOn ℝ Set.univ
        (fun D : Sym3 ↦ ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3), (D : Mat3)⟫_ℝ) ↔
      (materialStiffnessMat6 ν₁ ν₂ ν₃ B).PosSemidef := by
  rw [posSemidef_materialStiffnessMat6_iff_inSym4PosSemidef, inSym4PosSemidef_iff,
    isPosSemidefSym4_iff]; have hsym := isMajorSymmetric_materialStiffnessOp ν₁ ν₂ ν₃ B
  refine ⟨fun hconv ↦ ⟨hsym, fun D ↦ ?_⟩,
    fun ⟨_, hpsd⟩ ↦ ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩⟩
  · have hineq := hconv.2 (Set.mem_univ D) (Set.mem_univ (0 : Sym3))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hj := jensen_quadratic_sym4 hsym D 0 (a := 1 / 2) (b := 1 / 2) (by norm_num)
    rw [sub_zero] at hj; simp only [smul_eq_mul] at hineq; nlinarith
  · simp only [smul_eq_mul]
    linarith [jensen_quadratic_sym4 hsym X Y hab, mul_nonneg (mul_nonneg ha hb) (hpsd (X - Y))]
/-- Convexity of `D ↦ <𝔸°(B) D, D>_ℝ` on `Sym3` is equivalent to `InSym4PosSemidef (𝔸°(B))`. -/
theorem convexOn_inner_materialStiffnessOp_iff_inSym4PosSemidef (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    ConvexOn ℝ Set.univ
        (fun D : Sym3 ↦ ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3), (D : Mat3)⟫_ℝ) ↔
      InSym4PosSemidef (materialStiffnessOp ν₁ ν₂ ν₃ B) :=
  (convexOn_inner_materialStiffnessOp_iff_posSemidef ν₁ ν₂ ν₃ B).trans
    (posSemidef_materialStiffnessMat6_iff_inSym4PosSemidef ν₁ ν₂ ν₃ B)
/-- Strict convexity of `D ↦ <𝔸°(B) D, D>_ℝ` on `Sym3` iff `(𝔸̃°(B)).PosDef`. -/
theorem strictConvexOn_inner_materialStiffnessOp_iff_posDef (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    StrictConvexOn ℝ Set.univ
        (fun D : Sym3 ↦ ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3), (D : Mat3)⟫_ℝ) ↔
      (materialStiffnessMat6 ν₁ ν₂ ν₃ B).PosDef := by
  rw [posDef_materialStiffnessMat6_iff_inSym4PosDef, inSym4PosDef_iff, isPosDefSym4_iff]
  have hsym := isMajorSymmetric_materialStiffnessOp ν₁ ν₂ ν₃ B
  refine ⟨fun hsc ↦ ⟨hsym, fun D hD ↦ ?_⟩,
    fun ⟨_, hpd⟩ ↦ ⟨convex_univ, fun X _ Y _ hXY a b ha hb hab ↦ ?_⟩⟩
  · have hineq := hsc.2 (Set.mem_univ D) (Set.mem_univ (0 : Sym3)) hD
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    have hj := jensen_quadratic_sym4 hsym D 0 (a := 1 / 2) (b := 1 / 2) (by norm_num)
    rw [sub_zero] at hj; simp only [smul_eq_mul] at hineq; nlinarith
  · simp only [smul_eq_mul]; linarith [jensen_quadratic_sym4 hsym X Y hab,
      mul_pos (mul_pos ha hb) (hpd (X - Y) (sub_ne_zero.mpr hXY))]
/-- Strict convexity of `D ↦ <𝔸°(B) D, D>_ℝ` on `Sym3` is equivalent to `InSym4PosDef (𝔸°(B))`. -/
theorem strictConvexOn_inner_materialStiffnessOp_iff_inSym4PosDef (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    StrictConvexOn ℝ Set.univ
        (fun D : Sym3 ↦ ⟪(materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3), (D : Mat3)⟫_ℝ) ↔
      InSym4PosDef (materialStiffnessOp ν₁ ν₂ ν₃ B) :=
  (strictConvexOn_inner_materialStiffnessOp_iff_posDef ν₁ ν₂ ν₃ B).trans
    (posDef_materialStiffnessMat6_iff_inSym4PosDef ν₁ ν₂ ν₃ B)
/-- Exact off-diagonal entry `2(x² + y²) + (x² - y²)²(ν₁ + ν₂(x² + y²) + ν₃ x² y²)` of `𝔸̃°(B)`. -/
def materialOffDiagCoeff (ν₁ ν₂ ν₃ x y : ℝ) : ℝ :=
  2 * (x ^ 2 + y ^ 2) + (x ^ 2 - y ^ 2) ^ 2 * (ν₁ + ν₂ * (x ^ 2 + y ^ 2) + ν₃ * x ^ 2 * y ^ 2)
theorem materialOffDiagCoeff_def (ν₁ ν₂ ν₃ x y : ℝ) : materialOffDiagCoeff ν₁ ν₂ ν₃ x y =
    2 * (x ^ 2 + y ^ 2) +
      (x ^ 2 - y ^ 2) ^ 2 * (ν₁ + ν₂ * (x ^ 2 + y ^ 2) + ν₃ * x ^ 2 * y ^ 2) := by rfl
@[simp, grind =] theorem materialOffDiagCoeff_apply (ν₁ ν₂ ν₃ x y : ℝ) :
    materialOffDiagCoeff ν₁ ν₂ ν₃ x y = 2 * (x ^ 2 + y ^ 2) +
      (x ^ 2 - y ^ 2) ^ 2 * (ν₁ + ν₂ * (x ^ 2 + y ^ 2) + ν₃ * x ^ 2 * y ^ 2) := by rfl
/-- Symmetry of `materialOffDiagCoeff` in its stretch arguments `x` and `y`. -/
theorem materialOffDiagCoeff_comm (ν₁ ν₂ ν₃ x y : ℝ) :
    materialOffDiagCoeff ν₁ ν₂ ν₃ x y = materialOffDiagCoeff ν₁ ν₂ ν₃ y x := by
  rw [materialOffDiagCoeff_apply, materialOffDiagCoeff_apply]; ring
/-- Entrywise evaluation of `materialStiffnessOp ν₁ ν₂ ν₃ (diagSym3 μ) D` on a diagonal matrix. -/
theorem coe_materialStiffnessOp_diagSym3_apply (ν₁ ν₂ ν₃ : ℝ) (μ : Fin 3 → ℝ) (D : Sym3)
    (i j : Fin 3) : (materialStiffnessOp ν₁ ν₂ ν₃ (diagSym3 μ) D : Mat3) i j =
      ((μ i + μ j) + (1 / 2 : ℝ) * (μ i - μ j) ^ 2 *
        (ν₁ + ν₂ * (μ i + μ j) + ν₃ * (μ i * μ j))) * (D : Mat3) i j := by
  rw [coe_materialStiffnessOp_eq_commutator_spin, coe_diagSym3]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [coe_materialRelativeSpin3_diagSym3_apply]; ring
/-- Diagonal representation of `materialStiffnessMat6` at `b = diag(ℓ₁², ℓ₂², ℓ₃²)`. -/
theorem materialStiffnessMat6_diagSym3_sq (ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    materialStiffnessMat6 ν₁ ν₂ ν₃ (diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]) =
      Matrix.diagonal ![2 * ℓ₁ ^ 2, 2 * ℓ₂ ^ 2, 2 * ℓ₃ ^ 2,
        materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂, materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₃,
        materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₂ ℓ₃] := by
  simp only [materialOffDiagCoeff_apply]
  ext p q; rw [materialStiffnessMat6_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_three, coe_materialStiffnessOp_diagSym3_apply, coe_sym6CoordInv] <;> ring

/-! ### Section 2.3: Sharp Invertibility and Positive Definiteness Criteria -/

/-- Orthogonal equivariance of `materialStiffnessOp` for fixed scalar weights `ν₁, ν₂, ν₃`. -/
theorem materialStiffnessOp_conjSym3 (ν₁ ν₂ ν₃ : ℝ) (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (B D : Sym3) :
    materialStiffnessOp ν₁ ν₂ ν₃ (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D) =
      conjSym3 (Q : Mat3) (materialStiffnessOp ν₁ ν₂ ν₃ B D) := Subtype.ext <| by
  rw [coe_conjSym3 (Q : Mat3) (materialStiffnessOp ν₁ ν₂ ν₃ B D),
    coe_materialStiffnessOp_eq_commutator_spin, coe_materialStiffnessOp_eq_commutator_spin,
    coe_materialRelativeSpin3_conjSym3, coe_conjSym3, coe_conjSym3, conj_mat3_mul, conj_mat3_mul,
    conj_mat3_mul, conj_mat3_mul]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul]
private lemma materialStiffnessOp_conjSym3_eq_zero_iff (ν₁ ν₂ ν₃ : ℝ)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3) :
    (∀ D : Sym3, materialStiffnessOp ν₁ ν₂ ν₃ (conjSym3 (Q : Mat3) B) D = 0 ↔ D = 0) ↔
      (∀ D : Sym3, materialStiffnessOp ν₁ ν₂ ν₃ B D = 0 ↔ D = 0) := by
  refine ⟨fun h D ↦ ?_, fun h D ↦ ?_⟩
  · rw [← conjSym3_eq_zero_iff Q (materialStiffnessOp ν₁ ν₂ ν₃ B D),
      ← materialStiffnessOp_conjSym3, h (conjSym3 (Q : Mat3) D), conjSym3_eq_zero_iff]
  · conv_lhs => rw [← conjSym3_transpose_cancel Q D]
    rw [materialStiffnessOp_conjSym3, conjSym3_eq_zero_iff, h (conjSym3 (Q : Mat3)ᵀ D),
      ← conjSym3_eq_zero_iff Q (conjSym3 (Q : Mat3)ᵀ D), conjSym3_transpose_cancel]
private lemma isPosDefSym4_materialStiffnessOp_conjSym3_iff (ν₁ ν₂ ν₃ : ℝ)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3) :
    IsPosDefSym4 (materialStiffnessOp ν₁ ν₂ ν₃ (conjSym3 (Q : Mat3) B)) ↔
      IsPosDefSym4 (materialStiffnessOp ν₁ ν₂ ν₃ B) := by
  rw [isPosDefSym4_iff, isPosDefSym4_iff]; refine ⟨fun h D hD ↦ ?_, fun h D hD ↦ ?_⟩
  · have hQ := h (conjSym3 (Q : Mat3) D) (mt (conjSym3_eq_zero_iff Q D).mp hD)
    rwa [materialStiffnessOp_conjSym3, coe_conjSym3, coe_conjSym3,
      frobenius_inner_conj_orthogonal] at hQ
  · have hDT : conjSym3 (Q : Mat3)ᵀ D ≠ 0 := fun h0 ↦ hD <| by
      rw [← conjSym3_transpose_cancel Q D, h0]; exact (conjSym3_eq_zero_iff Q 0).mpr rfl
    have hQ := h (conjSym3 (Q : Mat3)ᵀ D) hDT
    conv_rhs => rw [← conjSym3_transpose_cancel Q D]
    rwa [materialStiffnessOp_conjSym3, coe_conjSym3, coe_conjSym3, frobenius_inner_conj_orthogonal]
private lemma materialStiffnessOp_diagSym3_sq_eq_zero_iff (ν₁ ν₂ ν₃ : ℝ)
    {ℓ₁ ℓ₂ ℓ₃ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) :
    (∀ D : Sym3,
        materialStiffnessOp ν₁ ν₂ ν₃ (diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]) D = 0 ↔ D = 0) ↔
      materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ≠ 0 ∧ materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₃ ≠ 0 ∧
        materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₂ ℓ₃ ≠ 0 := by
  set b := diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]
  set d : Fin 6 → ℝ := ![2 * ℓ₁ ^ 2, 2 * ℓ₂ ^ 2, 2 * ℓ₃ ^ 2,
    materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂, materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₃,
    materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₂ ℓ₃]
  have hmat : materialStiffnessMat6 ν₁ ν₂ ν₃ b = Matrix.diagonal d :=
    materialStiffnessMat6_diagSym3_sq ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ℓ₃
  have hker : (∀ D : Sym3, materialStiffnessOp ν₁ ν₂ ν₃ b D = 0 ↔ D = 0) ↔ ∀ k, d k ≠ 0 := by
    refine ⟨fun h k hk ↦ ?_, fun hd D ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩⟩
    · have hmv : (materialStiffnessMat6 ν₁ ν₂ ν₃ b) *ᵥ Pi.single k 1 = 0 := by
        rw [hmat]; ext p; rw [Matrix.mulVec_diagonal, Pi.zero_apply]
        rcases eq_or_ne p k with rfl | hp <;> simp [*]
      have hinv0 := (h _).mp ((mulVec_materialStiffnessMat6_eq_zero_iff _ _ _ b _).mp hmv)
      have h1 := congrFun (sym6Coord_sym6CoordInv (Pi.single k 1)) k
      rw [hinv0, (sym6Coord_eq_zero_iff 0).mpr rfl] at h1; simp at h1
    · have hmv : (materialStiffnessMat6 ν₁ ν₂ ν₃ b) *ᵥ sym6Coord D = 0 := by
        rw [mulVec_materialStiffnessMat6_eq_zero_iff, sym6CoordInv_sym6Coord]; exact h0
      rw [hmat] at hmv; refine (sym6Coord_eq_zero_iff D).mp (funext fun k ↦ ?_)
      have hk := congrFun hmv k; rw [Matrix.mulVec_diagonal, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left (hd k)
  rw [hker]; refine ⟨fun h ↦ ⟨h 3, h 4, h 5⟩, fun ⟨h3, h4, h5⟩ k ↦ ?_⟩
  fin_cases k <;> dsimp [d] <;> positivity
private lemma isPosDefSym4_materialStiffnessOp_diagSym3_sq_iff (ν₁ ν₂ ν₃ : ℝ)
    {ℓ₁ ℓ₂ ℓ₃ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) :
    IsPosDefSym4 (materialStiffnessOp ν₁ ν₂ ν₃ (diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2])) ↔
      0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ∧ 0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₃ ∧
        0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₂ ℓ₃ := by
  rw [← inSym4PosDef_materialStiffnessOp_iff_isPosDefSym4,
    ← posDef_materialStiffnessMat6_iff_inSym4PosDef, materialStiffnessMat6_diagSym3_sq,
    Matrix.posDef_diagonal_iff]; refine ⟨fun h ↦ ⟨h 3, h 4, h 5⟩, fun ⟨h3, h4, h5⟩ k ↦ ?_⟩
  fin_cases k <;> dsimp <;> positivity
private lemma diagSym3_mem_symPosDef3_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    diagSym3 ![a, b, c] ∈ SymPosDef3 := by
  rw [diagSym3_mem_symPosDef3_iff]; intro i; fin_cases i <;> dsimp <;> assumption
private lemma exists_conj_stretches {B : Sym3} (hB : B ∈ SymPosDef3) :
    ∃ U : Matrix.orthogonalGroup (Fin 3) ℝ,
      B = conjSym3 (U : Mat3) (diagSym3 ![Real.sqrt (principalEigenvalues B 0) ^ 2,
        Real.sqrt (principalEigenvalues B 1) ^ 2, Real.sqrt (principalEigenvalues B 2) ^ 2]) ∧
      ∀ i, 0 < Real.sqrt (principalEigenvalues B i) := by
  obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
  exact ⟨U, hBU.trans (congrArg _ (diagSym3_principalEigenvalues_eq_sq
    (mem_symPosSemidef3_of_mem_symPosDef3 hB))),
    fun i ↦ Real.sqrt_pos.mpr (principalEigenvalues_pos_of_mem_symPosDef3 hB i)⟩
/-- Pointwise trivial-kernel criterion for `materialStiffnessOp` at `B ∈ SymPosDef3`. -/
theorem materialStiffnessOp_eq_zero_iff_offDiagCoeff (ν₁ ν₂ ν₃ : ℝ) {B : Sym3}
    (hB : B ∈ SymPosDef3) :
    let ℓ₀ := Real.sqrt (principalEigenvalues B 0); let ℓ₁ := Real.sqrt (principalEigenvalues B 1)
    let ℓ₂ := Real.sqrt (principalEigenvalues B 2)
    (∀ D : Sym3, materialStiffnessOp ν₁ ν₂ ν₃ B D = 0 ↔ D = 0) ↔
      materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₁ ≠ 0 ∧ materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₂ ≠ 0 ∧
        materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ≠ 0 := by
  intro ℓ₀ ℓ₁ ℓ₂; obtain ⟨U, hB', hp⟩ := exists_conj_stretches hB
  conv_lhs => rw [hB']
  rw [materialStiffnessOp_conjSym3_eq_zero_iff]
  exact materialStiffnessOp_diagSym3_sq_eq_zero_iff ν₁ ν₂ ν₃ (hp 0) (hp 1) (hp 2)
/-- Pointwise bijectivity criterion for `materialStiffnessOp` on `Sym3` at `B ∈ SymPosDef3`. -/
theorem bijective_materialStiffnessOp_iff_offDiagCoeff (ν₁ ν₂ ν₃ : ℝ) {B : Sym3}
    (hB : B ∈ SymPosDef3) :
    let ℓ₀ := Real.sqrt (principalEigenvalues B 0); let ℓ₁ := Real.sqrt (principalEigenvalues B 1)
    let ℓ₂ := Real.sqrt (principalEigenvalues B 2)
    Function.Bijective (materialStiffnessOp ν₁ ν₂ ν₃ B) ↔
      materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₁ ≠ 0 ∧ materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₂ ≠ 0 ∧
        materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ≠ 0 := by
  intro ℓ₀ ℓ₁ ℓ₂; have : Module.Finite ℝ Sym3 :=
    Module.Finite.of_injective sym6CoordEquiv.toLinearMap sym6CoordEquiv.injective
  refine (Iff.intro (fun hbij D ↦ ⟨fun h0 ↦ hbij.1 (h0.trans (map_zero _).symm),
      fun h0 ↦ by rw [h0, map_zero]⟩) fun hker ↦ ?_).trans
    (materialStiffnessOp_eq_zero_iff_offDiagCoeff ν₁ ν₂ ν₃ hB)
  have hinj : Function.Injective (materialStiffnessOp ν₁ ν₂ ν₃ B) := fun D₁ D₂ h ↦
    sub_eq_zero.mp ((hker (D₁ - D₂)).mp (by rw [map_sub, h, sub_self]))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
/-- Pointwise invertibility criterion for `materialStiffnessMat6` at `B ∈ SymPosDef3`. -/
theorem isUnit_det_materialStiffnessMat6_iff_offDiagCoeff (ν₁ ν₂ ν₃ : ℝ) {B : Sym3}
    (hB : B ∈ SymPosDef3) :
    let ℓ₀ := Real.sqrt (principalEigenvalues B 0); let ℓ₁ := Real.sqrt (principalEigenvalues B 1)
    let ℓ₂ := Real.sqrt (principalEigenvalues B 2)
    IsUnit (materialStiffnessMat6 ν₁ ν₂ ν₃ B).det ↔
      materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₁ ≠ 0 ∧ materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₂ ≠ 0 ∧
        materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ≠ 0 := by
  intro ℓ₀ ℓ₁ ℓ₂; rw [isUnit_iff_ne_zero]
  refine Iff.trans ?_ (materialStiffnessOp_eq_zero_iff_offDiagCoeff ν₁ ν₂ ν₃ hB)
  refine ⟨fun hu D ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩, fun hker hdet ↦ ?_⟩
  · by_contra hD
    exact hu (Matrix.exists_mulVec_eq_zero_iff.mp ⟨sym6Coord D,
      mt (sym6Coord_eq_zero_iff D).mp hD, by
        rw [mulVec_materialStiffnessMat6_eq_zero_iff, sym6CoordInv_sym6Coord]; exact h0⟩)
  · obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hinv0 := (hker (sym6CoordInv v)).mp
      ((mulVec_materialStiffnessMat6_eq_zero_iff _ _ _ B v).mp hmv)
    exact hv (by rw [← sym6Coord_sym6CoordInv v, hinv0, (sym6Coord_eq_zero_iff 0).mpr rfl])
/-- Pointwise `InSym4PosDef` criterion for `materialStiffnessOp` at `B ∈ SymPosDef3`. -/
theorem inSym4PosDef_materialStiffnessOp_iff_offDiagCoeff (ν₁ ν₂ ν₃ : ℝ) {B : Sym3}
    (hB : B ∈ SymPosDef3) :
    let ℓ₀ := Real.sqrt (principalEigenvalues B 0); let ℓ₁ := Real.sqrt (principalEigenvalues B 1)
    let ℓ₂ := Real.sqrt (principalEigenvalues B 2)
    InSym4PosDef (materialStiffnessOp ν₁ ν₂ ν₃ B) ↔
      0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₁ ∧ 0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₂ ∧
        0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ := by
  intro ℓ₀ ℓ₁ ℓ₂; obtain ⟨U, hB', hp⟩ := exists_conj_stretches hB
  rw [inSym4PosDef_materialStiffnessOp_iff_isPosDefSym4, hB',
    isPosDefSym4_materialStiffnessOp_conjSym3_iff]
  exact isPosDefSym4_materialStiffnessOp_diagSym3_sq_iff ν₁ ν₂ ν₃ (hp 0) (hp 1) (hp 2)
/-- Pointwise `IsPosDefSym4` characterization of `materialStiffnessOp` at `B ∈ SymPosDef3`. -/
theorem isPosDefSym4_materialStiffnessOp_iff_offDiagCoeff (ν₁ ν₂ ν₃ : ℝ) {B : Sym3}
    (hB : B ∈ SymPosDef3) :
    let ℓ₀ := Real.sqrt (principalEigenvalues B 0); let ℓ₁ := Real.sqrt (principalEigenvalues B 1)
    let ℓ₂ := Real.sqrt (principalEigenvalues B 2)
    IsPosDefSym4 (materialStiffnessOp ν₁ ν₂ ν₃ B) ↔
      0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₁ ∧ 0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₀ ℓ₂ ∧
        0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ :=
  (inSym4PosDef_materialStiffnessOp_iff_isPosDefSym4 ν₁ ν₂ ν₃ B).symm.trans
    (inSym4PosDef_materialStiffnessOp_iff_offDiagCoeff ν₁ ν₂ ν₃ hB)
/-- Global invertibility criterion across `SymPosDef3` for isotropic weights `ν₁, ν₂, ν₃`. -/
theorem isInvertibleCorotationalOp_materialStiffnessOp_iff {ν₁ ν₂ ν₃ : Sym3 → ℝ}
    (hν₁ : IsIsotropicScalar ν₁) (hν₂ : IsIsotropicScalar ν₂) (hν₃ : IsIsotropicScalar ν₃) :
    IsInvertibleCorotationalOp (fun B ↦ materialStiffnessOp (ν₁ B) (ν₂ B) (ν₃ B) B) ↔
      ∀ ℓ₁ > 0, ∀ ℓ₂ > 0, ∀ ℓ₃ > 0, let b := diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]
        materialOffDiagCoeff (ν₁ b) (ν₂ b) (ν₃ b) ℓ₁ ℓ₂ ≠ 0 ∧
          materialOffDiagCoeff (ν₁ b) (ν₂ b) (ν₃ b) ℓ₁ ℓ₃ ≠ 0 ∧
          materialOffDiagCoeff (ν₁ b) (ν₂ b) (ν₃ b) ℓ₂ ℓ₃ ≠ 0 := by
  rw [isInvertibleCorotationalOp_iff]
  refine ⟨fun hinv ℓ₁ hℓ₁ ℓ₂ hℓ₂ ℓ₃ hℓ₃ ↦ (materialStiffnessOp_diagSym3_sq_eq_zero_iff _ _ _
    hℓ₁ hℓ₂ hℓ₃).mp (hinv _ (diagSym3_mem_symPosDef3_of_pos (sq_pos_of_pos hℓ₁)
      (sq_pos_of_pos hℓ₂) (sq_pos_of_pos hℓ₃))), fun hcoeff B hB ↦ ?_⟩
  obtain ⟨U, hB', hp⟩ := exists_conj_stretches hB
  set b := diagSym3 ![Real.sqrt (principalEigenvalues B 0) ^ 2,
    Real.sqrt (principalEigenvalues B 1) ^ 2, Real.sqrt (principalEigenvalues B 2) ^ 2]
  rw [congrArg ν₁ hB', (isIsotropicScalar_iff _).mp hν₁ U b,
    congrArg ν₂ hB', (isIsotropicScalar_iff _).mp hν₂ U b,
    congrArg ν₃ hB', (isIsotropicScalar_iff _).mp hν₃ U b]
  intro D
  conv_lhs => rw [hB']
  exact (materialStiffnessOp_conjSym3_eq_zero_iff (ν₁ b) (ν₂ b) (ν₃ b) U b).mpr
    ((materialStiffnessOp_diagSym3_sq_eq_zero_iff (ν₁ b) (ν₂ b) (ν₃ b)
      (hp 0) (hp 1) (hp 2)).mpr (hcoeff _ (hp 0) _ (hp 1) _ (hp 2))) D
/-- Global positive-definiteness criterion on `SymPosDef3` for isotropic weights `ν₁, ν₂, ν₃`. -/
theorem isPositiveCorotationalOp_materialStiffnessOp_iff {ν₁ ν₂ ν₃ : Sym3 → ℝ}
    (hν₁ : IsIsotropicScalar ν₁) (hν₂ : IsIsotropicScalar ν₂) (hν₃ : IsIsotropicScalar ν₃) :
    IsPositiveCorotationalOp (fun B ↦ materialStiffnessOp (ν₁ B) (ν₂ B) (ν₃ B) B) ↔
      ∀ ℓ₁ > 0, ∀ ℓ₂ > 0, ∀ ℓ₃ > 0, let b := diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]
        0 < materialOffDiagCoeff (ν₁ b) (ν₂ b) (ν₃ b) ℓ₁ ℓ₂ ∧
          0 < materialOffDiagCoeff (ν₁ b) (ν₂ b) (ν₃ b) ℓ₁ ℓ₃ ∧
          0 < materialOffDiagCoeff (ν₁ b) (ν₂ b) (ν₃ b) ℓ₂ ℓ₃ := by
  rw [isPositiveCorotationalOp_iff]
  refine ⟨fun hpos ℓ₁ hℓ₁ ℓ₂ hℓ₂ ℓ₃ hℓ₃ ↦ (isPosDefSym4_materialStiffnessOp_diagSym3_sq_iff _ _ _
    hℓ₁ hℓ₂ hℓ₃).mp (hpos _ (diagSym3_mem_symPosDef3_of_pos (sq_pos_of_pos hℓ₁)
      (sq_pos_of_pos hℓ₂) (sq_pos_of_pos hℓ₃))), fun hcoeff B hB ↦ ?_⟩
  obtain ⟨U, hB', hp⟩ := exists_conj_stretches hB
  set b := diagSym3 ![Real.sqrt (principalEigenvalues B 0) ^ 2,
    Real.sqrt (principalEigenvalues B 1) ^ 2, Real.sqrt (principalEigenvalues B 2) ^ 2]
  rw [congrArg ν₁ hB', (isIsotropicScalar_iff _).mp hν₁ U b,
    congrArg ν₂ hB', (isIsotropicScalar_iff _).mp hν₂ U b,
    congrArg ν₃ hB', (isIsotropicScalar_iff _).mp hν₃ U b, hB']
  exact (isPosDefSym4_materialStiffnessOp_conjSym3_iff (ν₁ b) (ν₂ b) (ν₃ b) U b).mpr
    ((isPosDefSym4_materialStiffnessOp_diagSym3_sq_iff (ν₁ b) (ν₂ b) (ν₃ b)
      (hp 0) (hp 1) (hp 2)).mpr (hcoeff _ (hp 0) _ (hp 1) _ (hp 2)))
private lemma isIsotropicScalar_const (c : ℝ) : IsIsotropicScalar (fun _ : Sym3 ↦ c) :=
  (isIsotropicScalar_iff _).mpr fun _ _ ↦ rfl
/-- Constant-weight global invertibility criterion across `SymPosDef3`. -/
theorem isInvertibleCorotationalOp_materialStiffnessOp_const_iff (ν₁ ν₂ ν₃ : ℝ) :
    IsInvertibleCorotationalOp (materialStiffnessOp ν₁ ν₂ ν₃) ↔
      ∀ ℓ₁ > 0, ∀ ℓ₂ > 0, ∀ ℓ₃ > 0, materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ≠ 0 ∧
        materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₃ ≠ 0 ∧ materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₂ ℓ₃ ≠ 0 :=
  isInvertibleCorotationalOp_materialStiffnessOp_iff
    (isIsotropicScalar_const ν₁) (isIsotropicScalar_const ν₂) (isIsotropicScalar_const ν₃)
/-- Constant-weight global positive-definiteness criterion across `SymPosDef3`. -/
theorem isPositiveCorotationalOp_materialStiffnessOp_const_iff (ν₁ ν₂ ν₃ : ℝ) :
    IsPositiveCorotationalOp (materialStiffnessOp ν₁ ν₂ ν₃) ↔
      ∀ ℓ₁ > 0, ∀ ℓ₂ > 0, ∀ ℓ₃ > 0, 0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₂ ∧
        0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₁ ℓ₃ ∧ 0 < materialOffDiagCoeff ν₁ ν₂ ν₃ ℓ₂ ℓ₃ :=
  isPositiveCorotationalOp_materialStiffnessOp_iff
    (isIsotropicScalar_const ν₁) (isIsotropicScalar_const ν₂) (isIsotropicScalar_const ν₃)

/-! ### Section 2.3: Errata Counterexample for the Unnormalized Factor-of-1/2 Formula -/

/-- Literal off-diagonal expression `2(x² + y²) + (1/2)(x² - y²)²(2ν₁ + ν₂(x² + y²) + ν₃ x² y²)`
printed in Section 2.3 of `arXiv:2409.19707v1` with an extraneous factor of `1 / 2`. -/
noncomputable def paperLiteralOffDiagCoeff (ν₁ ν₂ ν₃ x y : ℝ) : ℝ :=
  2 * (x ^ 2 + y ^ 2) +
    (1 / 2 : ℝ) * (x ^ 2 - y ^ 2) ^ 2 * (2 * ν₁ + ν₂ * (x ^ 2 + y ^ 2) + ν₃ * x ^ 2 * y ^ 2)
theorem paperLiteralOffDiagCoeff_def (ν₁ ν₂ ν₃ x y : ℝ) : paperLiteralOffDiagCoeff ν₁ ν₂ ν₃ x y =
    2 * (x ^ 2 + y ^ 2) + (1 / 2 : ℝ) * (x ^ 2 - y ^ 2) ^ 2 *
      (2 * ν₁ + ν₂ * (x ^ 2 + y ^ 2) + ν₃ * x ^ 2 * y ^ 2) := by rfl
@[simp, grind =] theorem paperLiteralOffDiagCoeff_apply (ν₁ ν₂ ν₃ x y : ℝ) :
    paperLiteralOffDiagCoeff ν₁ ν₂ ν₃ x y = 2 * (x ^ 2 + y ^ 2) + (1 / 2 : ℝ) *
      (x ^ 2 - y ^ 2) ^ 2 * (2 * ν₁ + ν₂ * (x ^ 2 + y ^ 2) + ν₃ * x ^ 2 * y ^ 2) := by rfl
/-- Smooth isotropic degree-`-2` weight `ν₂(B) = -3 / tr(B²)` disproving the literal formula. -/
noncomputable def errataCounterexampleNu2 (B : Sym3) : ℝ := -3 / ((B : Mat3) ^ 2).trace
theorem errataCounterexampleNu2_def :
    errataCounterexampleNu2 = fun B : Sym3 ↦ -3 / ((B : Mat3) ^ 2).trace := by rfl
@[simp, grind =] theorem errataCounterexampleNu2_apply (B : Sym3) :
    errataCounterexampleNu2 B = -3 / ((B : Mat3) ^ 2).trace := by rfl
/-- For every `B ∈ SymPosDef3`, `tr(B²) = ‖B‖² > 0`. -/
theorem trace_sq_pos_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    0 < ((B : Mat3) ^ 2).trace := by
  have hBne : (B : Mat3) ≠ 0 := fun h0 ↦ by
    have hpos := ((mem_symPosDef3_iff B).mp hB).det_pos; rw [h0, Matrix.det_zero] at hpos; linarith
  rw [sq, ← frobenius_inner_sym3_eq_trace_mul B B, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hBne)
/-- Orthogonal invariance of `errataCounterexampleNu2`. -/
theorem isIsotropicScalar_errataCounterexampleNu2 : IsIsotropicScalar errataCounterexampleNu2 := by
  rw [isIsotropicScalar_iff]; intro Q B
  have htr : ((conjSym3 (Q : Mat3) B : Mat3) ^ 2).trace = ((B : Mat3) ^ 2).trace := by
    rw [sq, sq, coe_conjSym3, conj_mat3_mul, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
      mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul]
  rw [errataCounterexampleNu2_apply, errataCounterexampleNu2_apply, htr]
/-- Degree-`-2` positive homogeneity of `errataCounterexampleNu2`. -/
theorem errataCounterexampleNu2_smul (B : Sym3) {α : ℝ} (hα : 0 < α) :
    errataCounterexampleNu2 (α • B) = (α ^ 2)⁻¹ * errataCounterexampleNu2 B := by
  have hsq : ((α • B : Sym3) : Mat3) ^ 2 = (α ^ 2) • ((B : Mat3) ^ 2) := by
    rw [coe_smul_sym3, sq (α • (B : Mat3)), Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
  rw [errataCounterexampleNu2_apply, errataCounterexampleNu2_apply, hsq, Matrix.trace_smul,
    smul_eq_mul]; field_simp [hα.ne']
/-- The spin `(B, D) ↦ materialRelativeSpin3 0 (-3 / tr(B²)) 0 B D` is a material relative spin. -/
theorem isMaterialRelativeSpin_errataCounterexample :
    IsMaterialRelativeSpin (fun B D ↦ materialRelativeSpin3 0 (errataCounterexampleNu2 B) 0 B D) :=
  isMaterialRelativeSpin_materialRelativeSpin3 (isIsotropicScalar_const 0)
    isIsotropicScalar_errataCounterexampleNu2 (isIsotropicScalar_const 0) (fun _ _ _ _ ↦ by simp)
    (fun B _ _ hα ↦ errataCounterexampleNu2_smul B hα) (fun _ _ _ _ ↦ by simp)
private lemma trace_diagSym3_sq (x y z : ℝ) :
    ((diagSym3 ![x, y, z] : Mat3) ^ 2).trace = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [coe_diagSym3, Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Pi.pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
private lemma paperLiteralOffDiagCoeff_errata_pair_pos {a c d x y : ℝ}
    (hx : x ^ 2 = a) (hy : y ^ 2 = c) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    0 < paperLiteralOffDiagCoeff 0 (-3 / (a ^ 2 + c ^ 2 + d ^ 2)) 0 x y := by
  have hden : 0 < a ^ 2 + c ^ 2 + d ^ 2 := by positivity
  have heq : 2 * (a + c) + (1 / 2 : ℝ) * (a - c) ^ 2 *
        (2 * 0 + (-3 / (a ^ 2 + c ^ 2 + d ^ 2)) * (a + c) + 0 * a * c) =
      (a + c) * (a ^ 2 + 6 * a * c + c ^ 2 + 4 * d ^ 2) / (2 * (a ^ 2 + c ^ 2 + d ^ 2)) := by
    field_simp [hden.ne']; ring
  rw [paperLiteralOffDiagCoeff_apply, hx, hy, heq]; positivity
/-- Disproof of the literal Section 2.3 off-diagonal criterion: all three `paperLiteralOffDiagCoeff`
quantities are strictly positive on `(0, ∞)³`, yet `𝔸°` is neither invertible nor positive. -/
theorem errata_lem27_lem28_factor_two_disproof :
    IsMaterialRelativeSpin (fun B D ↦ materialRelativeSpin3 0 (errataCounterexampleNu2 B) 0 B D) ∧
      (∀ ℓ₁ > 0, ∀ ℓ₂ > 0, ∀ ℓ₃ > 0, let b := diagSym3 ![ℓ₁ ^ 2, ℓ₂ ^ 2, ℓ₃ ^ 2]
        0 < paperLiteralOffDiagCoeff 0 (errataCounterexampleNu2 b) 0 ℓ₁ ℓ₂ ∧
          0 < paperLiteralOffDiagCoeff 0 (errataCounterexampleNu2 b) 0 ℓ₁ ℓ₃ ∧
          0 < paperLiteralOffDiagCoeff 0 (errataCounterexampleNu2 b) 0 ℓ₂ ℓ₃) ∧
    ¬ IsInvertibleCorotationalOp (fun B ↦ materialStiffnessOp 0 (errataCounterexampleNu2 B) 0 B) ∧
    ¬ IsPositiveCorotationalOp (fun B ↦ materialStiffnessOp 0 (errataCounterexampleNu2 B) 0 B) := by
  let D01 : Sym3 := sym6CoordInv (Pi.single 3 1)
  have hD01_ne : D01 ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrArg Subtype.val h0) 0) 1; simp [D01, coe_sym6CoordInv] at h
  refine ⟨isMaterialRelativeSpin_errataCounterexample, ?_, ?_, ?_⟩
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ ℓ₃ hℓ₃ b
    have hnu : errataCounterexampleNu2 b = -3 / ((ℓ₁ ^ 2) ^ 2 + (ℓ₂ ^ 2) ^ 2 + (ℓ₃ ^ 2) ^ 2) := by
      dsimp [b]; rw [errataCounterexampleNu2_apply, trace_diagSym3_sq]
    have ha := sq_pos_of_pos hℓ₁; have hc := sq_pos_of_pos hℓ₂; have hd := sq_pos_of_pos hℓ₃
    refine ⟨by rw [hnu]; exact paperLiteralOffDiagCoeff_errata_pair_pos rfl rfl ha hc hd, ?_, ?_⟩
    · rw [hnu, show (ℓ₁ ^ 2) ^ 2 + (ℓ₂ ^ 2) ^ 2 + (ℓ₃ ^ 2) ^ 2 =
        (ℓ₁ ^ 2) ^ 2 + (ℓ₃ ^ 2) ^ 2 + (ℓ₂ ^ 2) ^ 2 by ring]
      exact paperLiteralOffDiagCoeff_errata_pair_pos rfl rfl ha hd hc
    · rw [hnu, show (ℓ₁ ^ 2) ^ 2 + (ℓ₂ ^ 2) ^ 2 + (ℓ₃ ^ 2) ^ 2 =
        (ℓ₂ ^ 2) ^ 2 + (ℓ₃ ^ 2) ^ 2 + (ℓ₁ ^ 2) ^ 2 by ring]
      exact paperLiteralOffDiagCoeff_errata_pair_pos rfl rfl hc hd ha
  · intro hinv; let a : ℝ := 3 + Real.sqrt 10; let Bk : Sym3 := diagSym3 ![a, 1, 1]
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have htr_pos : 0 < a ^ 2 + 2 := by positivity
    have hBk := diagSym3_mem_symPosDef3_of_pos ha_pos zero_lt_one zero_lt_one
    have htr : ((Bk : Mat3) ^ 2).trace = a ^ 2 + 2 := by dsimp [Bk]; rw [trace_diagSym3_sq]; ring
    have hpoly : 2 * (a ^ 2 + 2) - 3 * (a - 1) ^ 2 = 0 := by
      dsimp [a]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)]
    have hcoeff0 : (a + 1) + (1 / 2 : ℝ) * (a - 1) ^ 2 * ((-3 / (a ^ 2 + 2)) * (a + 1)) = 0 := by
      rw [show (a + 1) + (1 / 2 : ℝ) * (a - 1) ^ 2 * ((-3 / (a ^ 2 + 2)) * (a + 1)) =
        (a + 1) * (2 * (a ^ 2 + 2) - 3 * (a - 1) ^ 2) / (2 * (a ^ 2 + 2)) by
          field_simp [htr_pos.ne']; ring, hpoly, mul_zero, zero_div]
    have hker0 : materialStiffnessOp 0 (errataCounterexampleNu2 Bk) 0 Bk D01 = 0 := by
      apply Subtype.ext; ext i j
      rw [AddSubgroup.coe_zero, Matrix.zero_apply, errataCounterexampleNu2_apply, htr]
      dsimp [Bk, D01]; rw [coe_materialStiffnessOp_diagSym3_apply, coe_sym6CoordInv]
      fin_cases i <;> fin_cases j <;> simp <;> linarith [hcoeff0]
    exact hD01_ne (((isInvertibleCorotationalOp_iff _).mp hinv Bk hBk D01).mp hker0)
  · intro hpos; let Bneg : Sym3 := diagSym3 ![3 ^ 2, 1 ^ 2, 1 ^ 2]
    have hBneg : Bneg ∈ SymPosDef3 :=
      diagSym3_mem_symPosDef3_of_pos (by norm_num) (by norm_num) (by norm_num)
    have htr : ((Bneg : Mat3) ^ 2).trace = 83 := by dsimp [Bneg]; rw [trace_diagSym3_sq]; norm_num
    have hval : ⟪(materialStiffnessOp 0 (errataCounterexampleNu2 Bneg) 0 Bneg D01 : Mat3),
        (D01 : Mat3)⟫_ℝ = -260 / 83 := by
      have hm := materialStiffnessMat6_apply 0 (errataCounterexampleNu2 Bneg) 0 Bneg 3 3
      dsimp [D01]; rw [← hm, errataCounterexampleNu2_apply, htr]; dsimp [Bneg]
      rw [materialStiffnessMat6_diagSym3_sq, Matrix.diagonal_apply_eq]
      simp only [Matrix.cons_val, materialOffDiagCoeff_apply]; norm_num
    have hgt := (isPosDefSym4_iff _).mp ((isPositiveCorotationalOp_iff _).mp hpos Bneg hBneg)
      D01 hD01_ne; linarith

/-- Disproof of the literal `\widetilde{\mathbb{A}}^\circ(B) ∈ \Sym^{++}(6)` precondition at
`pos_cor_1_2509.tex:1288`: for the smooth isotropic degree-`-1` material spin weight
`ν₁(B) = -(20 / 3) / tr(B)` at `B = diag(4, 1, 1) ∈ SymPosDef3`, the quadratic form
`D ↦ ⟨𝔸°(B) D, D⟩` is convex (`M.PosSemidef`), yet `M ∉ Sym^{++}(6)` (`¬ M.PosDef`). -/
theorem errata_eq1288_symPosDef6_disproof :
    let ν₁ : Sym3 → ℝ := fun B ↦ -(20 / 3 : ℝ) / (B : Mat3).trace
    let B : Sym3 := diagSym3 ![2 ^ 2, 1 ^ 2, 1 ^ 2]
    let M : Matrix (Fin 6) (Fin 6) ℝ := materialStiffnessMat6 (ν₁ B) 0 0 B
    IsMaterialRelativeSpin (fun X D ↦ materialRelativeSpin3 (ν₁ X) 0 0 X D) ∧
      B ∈ SymPosDef3 ∧ M.IsSymm ∧ M.PosSemidef ∧
      ConvexOn ℝ Set.univ
        (fun D : Sym3 ↦ ⟪(materialStiffnessOp (ν₁ B) 0 0 B D : Mat3), (D : Mat3)⟫_ℝ) ∧
      ¬ M.PosDef := by
  intro ν₁ B M
  have hiso : IsIsotropicScalar ν₁ := (isIsotropicScalar_iff _).mpr fun Q X ↦ by
    dsimp [ν₁]
    have htr : ((conjSym3 (Q : Mat3) X : Sym3) : Mat3).trace = (X : Mat3).trace := by
      rw [coe_conjSym3, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul]
    rw [htr]
  have hhom : ∀ X ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ν₁ (α • X) = α⁻¹ * ν₁ X := fun X _ α _ ↦ by
    dsimp [ν₁]; rw [Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  have hmat : IsMaterialRelativeSpin (fun X D ↦ materialRelativeSpin3 (ν₁ X) 0 0 X D) :=
    isMaterialRelativeSpin_materialRelativeSpin3 hiso (isIsotropicScalar_const 0)
      (isIsotropicScalar_const 0) hhom (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  have hB : B ∈ SymPosDef3 :=
    diagSym3_mem_symPosDef3_of_pos (by norm_num) (by norm_num) (by norm_num)
  have hsym : M.IsSymm := isSymm_materialStiffnessMat6 _ _ _ _
  have hnu : ν₁ B = -(10 / 9 : ℝ) := by
    dsimp [ν₁, B]; rw [coe_diagSym3, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hMdiag : M = Matrix.diagonal ![8, 2, 2, 0, 0, 4] := by
    dsimp [M, B]
    rw [hnu, materialStiffnessMat6_diagSym3_sq, materialOffDiagCoeff_apply]
    ext p q; fin_cases p <;> fin_cases q <;> simp <;> norm_num
  have hpsd : M.PosSemidef := by
    rw [hMdiag]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hconv : ConvexOn ℝ Set.univ
      (fun D : Sym3 ↦ ⟪(materialStiffnessOp (ν₁ B) 0 0 B D : Mat3), (D : Mat3)⟫_ℝ) :=
    (convexOn_inner_materialStiffnessOp_iff_posSemidef (ν₁ B) 0 0 B).mpr hpsd
  have hnot_pd : ¬ M.PosDef := fun hpd ↦ by
    rw [hMdiag, Matrix.posDef_diagonal_iff] at hpd
    exact absurd (hpd 3) (by norm_num)
  exact ⟨hmat, hB, hsym, hpsd, hconv, hnot_pd⟩

/-! ### Section 2.3: Totally Positive Weights, Coaxial Collapse, and Common Rates -/

/-- Weight triple `(ν₁, ν₂, ν₃)` is totally positive if `ν_k(B) ≥ 0` on `SymPosDef3`. -/
def IsTotallyPositiveWeights (ν₁ ν₂ ν₃ : Sym3 → ℝ) : Prop :=
  ∀ B ∈ SymPosDef3, 0 ≤ ν₁ B ∧ 0 ≤ ν₂ B ∧ 0 ≤ ν₃ B
theorem isTotallyPositiveWeights_def (ν₁ ν₂ ν₃ : Sym3 → ℝ) :
    IsTotallyPositiveWeights ν₁ ν₂ ν₃ = ∀ B ∈ SymPosDef3, 0 ≤ ν₁ B ∧ 0 ≤ ν₂ B ∧ 0 ≤ ν₃ B := by rfl
@[simp, grind =] theorem isTotallyPositiveWeights_iff (ν₁ ν₂ ν₃ : Sym3 → ℝ) :
    IsTotallyPositiveWeights ν₁ ν₂ ν₃ ↔ ∀ B ∈ SymPosDef3, 0 ≤ ν₁ B ∧ 0 ≤ ν₂ B ∧ 0 ≤ ν₃ B := by rfl
/-- Every totally positive weight triple defines an operator family in `Sym_4^{++}(6)`. -/
theorem IsTotallyPositiveWeights.inSym4PosDef {ν₁ ν₂ ν₃ : Sym3 → ℝ}
    (h : IsTotallyPositiveWeights ν₁ ν₂ ν₃) {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (materialStiffnessOp (ν₁ B) (ν₂ B) (ν₃ B) B) :=
  let ⟨h1, h2, h3⟩ := (isTotallyPositiveWeights_iff _ _ _).mp h B hB
  inSym4PosDef_materialStiffnessOp_of_nonneg h1 h2 h3 hB
/-- Every totally positive corotational rate with material spin is a positive corotational rate. -/
theorem IsTotallyPositiveWeights.isPositiveCorotationalOp {ν₁ ν₂ ν₃ : Sym3 → ℝ}
    (h : IsTotallyPositiveWeights ν₁ ν₂ ν₃) :
    IsPositiveCorotationalOp (fun B ↦ materialStiffnessOp (ν₁ B) (ν₂ B) (ν₃ B) B) :=
  (isPositiveCorotationalOp_iff _).mpr fun _ hB ↦ ((inSym4PosDef_iff _).mp (h.inSym4PosDef hB)).2
/-- Every totally positive corotational rate with material spin is invertible on `SymPosDef3`. -/
theorem IsTotallyPositiveWeights.isInvertibleCorotationalOp {ν₁ ν₂ ν₃ : Sym3 → ℝ}
    (h : IsTotallyPositiveWeights ν₁ ν₂ ν₃) :
    IsInvertibleCorotationalOp (fun B ↦ materialStiffnessOp (ν₁ B) (ν₂ B) (ν₃ B) B) :=
  h.isPositiveCorotationalOp.isInvertibleCorotationalOp
/-- The Zaremba–Jaumann material-spin weights `(0, 0, 0)` are totally positive. -/
theorem isTotallyPositiveWeights_zero :
    IsTotallyPositiveWeights (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
  fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩
/-- When `[B, D] = 0`, `materialRelativeSpin3 ν₁ ν₂ ν₃ B D` vanishes for all weights. -/
theorem materialRelativeSpin3_eq_zero_of_adCommutator_eq_zero (ν₁ ν₂ ν₃ : ℝ) {B D : Sym3}
    (hcomm : Matrix.adCommutator (B : Mat3) (D : Mat3) = 0) :
    materialRelativeSpin3 ν₁ ν₂ ν₃ B D = 0 := Subtype.ext <| by
  rw [coe_materialRelativeSpin3_eq_sum, coe_skewPartSkew3_mul_sym3,
    coe_skewPartSkew3_sq_mul_sym3, coe_skewPartSkew3_sq_mul_sym3_mul, hcomm]; simp
/-- When `[B, D] = 0`, `materialStiffnessOp ν₁ ν₂ ν₃ B D` collapses to `2 • (B * D)`. -/
theorem coe_materialStiffnessOp_of_adCommutator_eq_zero (ν₁ ν₂ ν₃ : ℝ) {B D : Sym3}
    (hcomm : Matrix.adCommutator (B : Mat3) (D : Mat3) = 0) :
    (materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3) = (2 : ℝ) • ((B : Mat3) * (D : Mat3)) := by
  have hDB : (D : Mat3) * (B : Mat3) = (B : Mat3) * (D : Mat3) :=
    (sub_eq_zero.mp (by rwa [Matrix.adCommutator_apply] at hcomm)).symm
  rw [coe_materialStiffnessOp_eq_adCommutator, hcomm]
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, add_zero, hDB, ← two_smul ℝ]
/-- Along an invertible motion `F` with `[B(t), D(t)] = 0`, `D°/Dt[B] = 2 • (B(t) * D(t))`. -/
theorem corotationalRate_leftCauchyGreen_materialSpin_of_commute (ν₁ ν₂ ν₃ : Sym3 → ℝ)
    {F : ℝ → Mat3} {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hcomm : Matrix.adCommutator (leftCauchyGreen (F t)) (eulerianStretching F t : Mat3) = 0) :
    let B := fun s ↦ leftCauchyGreenSym3 (F s); let D := eulerianStretching F
    let Ω := fun s ↦ (vorticity F s : Mat3) +
      (materialRelativeSpin3 (ν₁ (B s)) (ν₂ (B s)) (ν₃ (B s)) (B s) (D s) : Mat3)
    corotationalRate Ω (fun s ↦ leftCauchyGreen (F s)) t =
      (2 : ℝ) • (leftCauchyGreen (F t) * (eulerianStretching F t : Mat3)) := by
  intro B D Ω; have hcomm' : Matrix.adCommutator (B t : Mat3) (D t : Mat3) = 0 := by
    dsimp [B, D]; rwa [coe_leftCauchyGreenSym3]
  rw [corotationalRate_leftCauchyGreen_materialSpin ν₁ ν₂ ν₃ hF hdet,
    coe_materialStiffnessOp_of_adCommutator_eq_zero _ _ _ hcomm', coe_leftCauchyGreenSym3]
/-- Along an invertible motion `F` with `[B(t), D(t)] = 0`, `D°/Dt[σ(B)]` is independent of
`(ν₁, ν₂, ν₃)` for every differentiable isotropic stress response `σ`. -/
theorem corotationalRate_isotropic_leftCauchyGreen_materialSpin_of_commute
    (ν₁ ν₂ ν₃ : Sym3 → ℝ) {σ : Sym3 → Sym3} (hiso : IsIsotropicOnPosDef σ)
    {F : ℝ → Mat3} {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hdiff : DifferentiableAt ℝ σ (leftCauchyGreenSym3 (F t)))
    (hcomm : Matrix.adCommutator (leftCauchyGreen (F t)) (eulerianStretching F t : Mat3) = 0) :
    let B := fun s ↦ leftCauchyGreenSym3 (F s); let D := eulerianStretching F
    let Ω := fun s ↦ vorticity F s +
      materialRelativeSpin3 (ν₁ (B s)) (ν₂ (B s)) (ν₃ (B s)) (B s) (D s)
    corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (σ (B s) : Mat3)) t =
      (fderiv ℝ σ (B t) (zarembaJaumannOp (B t) (D t)) : Mat3) := by
  intro B D Ω; have hcomm' : Matrix.adCommutator (B t : Mat3) (D t : Mat3) = 0 := by
    dsimp [B, D]; rwa [coe_leftCauchyGreenSym3]
  have heq : materialStiffnessOp (ν₁ (B t)) (ν₂ (B t)) (ν₃ (B t)) (B t) (D t) =
      zarembaJaumannOp (B t) (D t) := Subtype.ext <| by
    have hDB : (D t : Mat3) * (B t : Mat3) = (B t : Mat3) * (D t : Mat3) :=
      (sub_eq_zero.mp (by rwa [Matrix.adCommutator_apply] at hcomm')).symm
    rw [coe_materialStiffnessOp_of_adCommutator_eq_zero _ _ _ hcomm',
      coe_zarembaJaumannOp_apply, hDB, ← two_smul ℝ]
  rw [corotationalRate_isotropic_leftCauchyGreen_eq_fderiv_materialStiffnessOp
    ν₁ ν₂ ν₃ hiso hF hdet hdiff, heq]
/-- On `SymPosDef3`, `[B, D] = 0` iff `[√B, D] = 0`. -/
theorem adCommutator_eq_zero_iff_sqrt_adCommutator_eq_zero {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) : Matrix.adCommutator (B : Mat3) (D : Mat3) = 0 ↔
      Matrix.adCommutator (CFC.sqrt (B : Mat3)) (D : Mat3) = 0 := by
  refine ⟨fun hBD ↦ ?_, fun hVD ↦ ?_⟩
  · obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
    let μ := principalEigenvalues B; let Dbar : Mat3 := (U : Mat3)ᵀ * (D : Mat3) * (U : Mat3)
    have hUTU := mem_orthogonalGroup_fin3_iff'.mp U.2
    have hV : CFC.sqrt (B : Mat3) = (U : Mat3) * Matrix.diagonal (Real.sqrt ∘ μ) * (U : Mat3)ᵀ := by
      rw [← coe_primarySymFun_sqrt (mem_symPosSemidef3_of_mem_symPosDef3 hB), hBU, diagSym3_def,
        coe_primarySymFun_conj_diagonal]
    have hBmat : (B : Mat3) = (U : Mat3) * Matrix.diagonal μ * (U : Mat3)ᵀ := by
      simpa only [coe_conjSym3, coe_diagSym3] using congrArg Subtype.val hBU
    have hdiag_comm : Matrix.diagonal μ * Dbar - Dbar * Matrix.diagonal μ = 0 := by
      have hconj : (U : Mat3)ᵀ * Matrix.adCommutator (B : Mat3) (D : Mat3) * (U : Mat3) = 0 := by
        rw [hBD, Matrix.mul_zero, Matrix.zero_mul]
      rw [Matrix.adCommutator_apply, hBmat, coe_sym3_eq_conj_transpose U D, conj_mat3_mul,
        conj_mat3_mul, ← Matrix.sub_mul, ← Matrix.mul_sub] at hconj
      simp only [Matrix.mul_assoc] at hconj
      rw [← Matrix.mul_assoc (U : Mat3)ᵀ, hUTU, Matrix.one_mul, Matrix.mul_one] at hconj
      simpa only [Dbar, Matrix.mul_assoc] using hconj
    have hsqrt_comm : Matrix.diagonal (Real.sqrt ∘ μ) * Dbar -
        Dbar * Matrix.diagonal (Real.sqrt ∘ μ) = 0 := by
      ext i j; rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
      have hij := congrFun (congrFun hdiag_comm i) j
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hij
      rcases mul_eq_zero.mp (by linarith : (μ i - μ j) * Dbar i j = 0) with hm | hd0
      · rw [Function.comp_apply, Function.comp_apply, sub_eq_zero.mp hm]; ring
      · rw [hd0]; ring
    rw [Matrix.adCommutator_apply, hV, coe_sym3_eq_conj_transpose U D, conj_mat3_mul, conj_mat3_mul,
      ← Matrix.sub_mul, ← Matrix.mul_sub, hsqrt_comm, Matrix.mul_zero, Matrix.zero_mul]
  · have hVV : CFC.sqrt (B : Mat3) * CFC.sqrt (B : Mat3) = (B : Mat3) :=
      CFC.sqrt_mul_sqrt_self (B : Mat3) ((mem_symPosDef3_iff B).mp hB).posSemidef.nonneg
    have hcomm : CFC.sqrt (B : Mat3) * (D : Mat3) = (D : Mat3) * CFC.sqrt (B : Mat3) :=
      sub_eq_zero.mp (by rwa [Matrix.adCommutator_apply] at hVD)
    rw [Matrix.adCommutator_apply, ← hVV, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hcomm,
      Matrix.mul_assoc, sub_self]
/-- Direct verification that `zarembaJaumannOp B D = 2 • (B * D)` whenever `[B, D] = 0`. -/
theorem coe_zarembaJaumannOp_of_adCommutator_eq_zero {B D : Sym3}
    (hcomm : Matrix.adCommutator (B : Mat3) (D : Mat3) = 0) :
    (zarembaJaumannOp B D : Mat3) = (2 : ℝ) • ((B : Mat3) * (D : Mat3)) := by
  have hDB : (D : Mat3) * (B : Mat3) = (B : Mat3) * (D : Mat3) :=
    (sub_eq_zero.mp (by rwa [Matrix.adCommutator_apply] at hcomm)).symm
  rw [coe_zarembaJaumannOp_apply, hDB, ← two_smul ℝ]
/-- Direct verification that `greenNaghdiOp B D = 2 • (B * D)` on `SymPosDef3` when `[B, D] = 0`. -/
theorem coe_greenNaghdiOp_of_adCommutator_eq_zero {B : Sym3} (hB : B ∈ SymPosDef3) {D : Sym3}
    (hcomm : Matrix.adCommutator (B : Mat3) (D : Mat3) = 0) :
    (greenNaghdiOp B D : Mat3) = (2 : ℝ) • ((B : Mat3) * (D : Mat3)) := by
  have hVD : CFC.sqrt (B : Mat3) * (D : Mat3) = (D : Mat3) * CFC.sqrt (B : Mat3) :=
    sub_eq_zero.mp (by rw [← Matrix.adCommutator_apply]; exact
      (adCommutator_eq_zero_iff_sqrt_adCommutator_eq_zero hB D).mp hcomm)
  have hVV : CFC.sqrt (B : Mat3) * CFC.sqrt (B : Mat3) = (B : Mat3) :=
    CFC.sqrt_mul_sqrt_self (B : Mat3) ((mem_symPosDef3_iff B).mp hB).posSemidef.nonneg
  rw [coe_greenNaghdiOp_apply, Matrix.mul_assoc, ← hVD, ← Matrix.mul_assoc, hVV]
/-- Direct check that `logarithmicRateOp B D = 2 • (B * D)` on `SymPosDef3` when `[B, D] = 0`. -/
theorem coe_logarithmicRateOp_of_adCommutator_eq_zero {B : Sym3} (hB : B ∈ SymPosDef3) {D : Sym3}
    (hcomm : Matrix.adCommutator (B : Mat3) (D : Mat3) = 0) :
    (logarithmicRateOp B D : Mat3) = (2 : ℝ) • ((B : Mat3) * (D : Mat3)) := by
  have hBD_eq : (B : Mat3) * (D : Mat3) = (D : Mat3) * (B : Mat3) :=
    sub_eq_zero.mp (by rwa [Matrix.adCommutator_apply] at hcomm)
  have hsymm : ((2 : ℝ) • ((B : Mat3) * (D : Mat3))).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, sym3_coe_transpose,
      sym3_coe_transpose, ← hBD_eq]
  set M : Sym3 := symPartSym3 ((2 : ℝ) • ((B : Mat3) * (D : Mat3)))
  have hM : (M : Mat3) = (2 : ℝ) • ((B : Mat3) * (D : Mat3)) := by
    rw [coe_symPartSym3]; exact Matrix.infinitesimalStrain_eq_self_of_isSymm hsymm
  suffices hMeq : logarithmicRateOp B D = M by rw [hMeq, hM]
  set hH : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  set U : Mat3 := (hH.eigenvectorUnitary : Mat3)
  have hUUT : U * Uᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp hH.eigenvectorUnitary.2
  have hUTU : Uᵀ * U = 1 := mem_orthogonalGroup_fin3_iff'.mp hH.eigenvectorUnitary.2
  have hBspec : (B : Mat3) = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_inv, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hH.spectral_theorem
  have hUBU : Uᵀ * (B : Mat3) * U = Matrix.diagonal hH.eigenvalues :=
    (congrArg (fun X : Mat3 ↦ Uᵀ * X * U) hBspec).trans <| by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ U, hUTU, Matrix.one_mul,
        Matrix.mul_one]
  set D' : Mat3 := Uᵀ * (D : Mat3) * U
  have hD'_comm (i j : Fin 3) (hne : hH.eigenvalues i ≠ hH.eigenvalues j) : D' i j = 0 := by
    have hprod : Matrix.diagonal hH.eigenvalues * D' = D' * Matrix.diagonal hH.eigenvalues := by
      dsimp [D']; rw [← hUBU, conj_transpose_mat3_mul hH.eigenvectorUnitary,
        conj_transpose_mat3_mul hH.eigenvectorUnitary, hBD_eq]
    have hij := congrFun (congrFun hprod i) j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    exact (mul_eq_zero.mp (by linarith : (hH.eigenvalues i - hH.eigenvalues j) * D' i j = 0))
      |>.resolve_left (sub_ne_zero.mpr hne)
  have hUMU : Uᵀ * (M : Mat3) * U = (2 : ℝ) • (Matrix.diagonal hH.eigenvalues * D') := by
    dsimp [D']; rw [hM, Matrix.mul_smul, Matrix.smul_mul, ← hUBU,
      conj_transpose_mat3_mul hH.eigenvectorUnitary]
  have hhad : (Matrix.dividedDiffMatrix Real.log (B : Mat3) hH).map (algebraMap ℝ ℝ) ⊙
      (Uᵀ * (M : Mat3) * U) = (2 : ℝ) • D' := by
    ext i j; rw [Matrix.hadamard_apply, Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply,
      hUMU, Matrix.smul_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, smul_eq_mul]
    by_cases hij : hH.eigenvalues i = hH.eigenvalues j
    · have hsub : hH = ((mem_symPosDef3_iff B).mp hB).1 := Subsingleton.elim _ _
      have hpos_i : 0 < hH.eigenvalues i := hsub ▸ ((mem_symPosDef3_iff B).mp hB).eigenvalues_pos i
      rw [Matrix.dividedDiffMatrix_apply, hij, dslope_same, Real.deriv_log, ← hij]
      field_simp [hpos_i.ne']
    · rw [hD'_comm i j hij, mul_zero, mul_zero, mul_zero]
  have hdk : primarySymFunCLM Real.log B M = (2 : ℝ) • D := Subtype.ext <| by
    rw [coe_primarySymFunCLM_apply, Matrix.daleckiiKreinCLM_apply]; dsimp only
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hhad, Matrix.mul_smul, Matrix.smul_mul,
      coe_smul_sym3]; congr 1; dsimp [D', U, hH]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul, Matrix.mul_one]
  have hdiff : fderiv ℝ (primarySymFun Real.log) B (logarithmicRateOp B D - M) = 0 := by
    rw [map_sub, fderiv_log_logarithmicRateOp hB D,
      (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
        ((isStronglyMonotoneScale_iff Real.log).mp isStronglyMonotoneScale_log).1
        (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).fderiv, hdk, sub_self]
  exact sub_eq_zero.mp
    ((fderiv_primarySymFun_eq_zero_iff isStronglyMonotoneScale_log hB _).mp hdiff)
/-- Coaxial agreement of the Zaremba–Jaumann, Green–Naghdi, and logarithmic rate operators. -/
theorem commonCorotationalOps_eq_two_smul_mul_of_commute {B : Sym3} (hB : B ∈ SymPosDef3)
    {D : Sym3} (hcomm : Matrix.adCommutator (B : Mat3) (D : Mat3) = 0) :
    (zarembaJaumannOp B D : Mat3) = (2 : ℝ) • ((B : Mat3) * (D : Mat3)) ∧
      (greenNaghdiOp B D : Mat3) = (2 : ℝ) • ((B : Mat3) * (D : Mat3)) ∧
      (logarithmicRateOp B D : Mat3) = (2 : ℝ) • ((B : Mat3) * (D : Mat3)) :=
  ⟨coe_zarembaJaumannOp_of_adCommutator_eq_zero hcomm,
   coe_greenNaghdiOp_of_adCommutator_eq_zero hB hcomm,
   coe_logarithmicRateOp_of_adCommutator_eq_zero hB hcomm⟩

end Papers.arxiv_2409_19707
