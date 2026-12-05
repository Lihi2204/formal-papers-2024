module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v1),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Variance
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2405_07979.Defs

/-!
# General Design Matrix, Normal Equation, Pseudoinverse, and Horvitz–Thompson Estimators

General design-based estimation framework of Section 3.1 and Section 3.3 (`3_estimator.tex`):
design matrix `E_μ[z̃_i^β (z̃_i^β)ᵀ]`, normal equation `eq:normal`, exact parameter recovery and
unbiasedness in Case 1 (invertible design matrix), minimum `ℓ²`-norm normal-equation solution in
Case 2 (rank-deficient design matrix via Moore–Penrose pseudoinverse), single-realization
pseudoinverse estimator `ĉ_i^β` and `TTE_hat_β`, unit variance proxy `γ_i`, and the
neighborhood-exposure Horvitz–Thompson estimator `TTE_hat_HT`.

## Main declarations

* `Papers.arxiv_2405_07979.designMatrix`, `crossDesignMatrix` — low-order and cross-order
  design moment matrices.
* `Papers.arxiv_2405_07979.expectation_outcome_smul_zTilde` — normal equation (`eq:normal`).
* `Papers.arxiv_2405_07979.cVec_eq_inv_designMatrix_mulVec`,
  `integral_cHat_eq_cVec_of_isUnit`, `norm_pinv_normalSolution_le` — Case 1 and Case 2
  properties (`subsec:derive`).
* `Papers.arxiv_2405_07979.cHat`, `unitEst`, `tteHat`, `gammaParam`,
  `tteHorvitzThompson` — estimators and unit variance proxy (`eq:c_hat`, `eq:tte_hat_bstar`,
  `eq:tte_hat`, `eq:tte_ht`).

## Source correspondence

* `3_estimator.tex` (`arXiv:2405.07979v1`): `sec:pinv`,
  `subsec:derive`, `eq:normal`, `eq:c_hat`, `eq:tte_hat_bstar`, `eq:tte_hat`, `eq:tte_ht`.
* `5_variance.tex` (`arXiv:2405.07979v1`): `thm:tte_var_bound`
  (`gammaParam` definition).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory

section DesignMatrixBase

variable {V : Type*} [Fintype V]

/-- Design matrix `E_μ[z̃_i^β (z̃_i^β)ᵀ]` of unit `i` at model order `β` under a randomized
design `μ : Measure (V → Bool)`. -/
noncomputable def designMatrix (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β : ℕ) (i : V) : Matrix (nbhdSubsets G β i) (nbhdSubsets G β i) ℝ :=
  Matrix.of fun S T ↦ ∫ z, zTilde G β i z S * zTilde G β i z T ∂μ

lemma designMatrix_def (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β : ℕ) (i : V) :
    designMatrix G μ β i = Matrix.of fun S T ↦ ∫ z, zTilde G β i z S * zTilde G β i z T ∂μ := by
  rfl

@[simp]
theorem designMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β : ℕ) (i : V) (S T : nbhdSubsets G β i) :
    designMatrix G μ β i S T = ∫ z, zTilde G β i z S * zTilde G β i z T ∂μ := by rfl

theorem isHermitian_designMatrix (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β : ℕ) (i : V) :
    (designMatrix G μ β i).IsHermitian := by
  ext S T
  simp [designMatrix_apply, mul_comm]

@[simp]
theorem transpose_designMatrix (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β : ℕ) (i : V) :
    (designMatrix G μ β i)ᵀ = designMatrix G μ β i :=
  isHermitian_designMatrix G μ β i

theorem isHermitian_pinv_designMatrix (G : Digraph V) [DecidableRel G.Adj]
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) :
    (designMatrix G μ β i).pinv.IsHermitian := by
  rw [IsHermitian, ← Matrix.pinv_conjTranspose, (isHermitian_designMatrix G μ β i).eq]

@[simp]
theorem transpose_pinv_designMatrix (G : Digraph V) [DecidableRel G.Adj]
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) :
    (designMatrix G μ β i).pinvᵀ = (designMatrix G μ β i).pinv :=
  isHermitian_pinv_designMatrix G μ β i

/-- Symmetric design matrices commute with their Moore–Penrose pseudoinverse:
`M * M.pinv = M.pinv * M`. -/
theorem designMatrix_mul_pinv_comm (G : Digraph V) [DecidableRel G.Adj]
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) :
    designMatrix G μ β i * (designMatrix G μ β i).pinv =
      (designMatrix G μ β i).pinv * designMatrix G μ β i := by
  have h := (Matrix.isHermitian_mul_pinv (designMatrix G μ β i)).eq.symm
  simpa [Matrix.conjTranspose_mul, (isHermitian_designMatrix G μ β i).eq,
    (isHermitian_pinv_designMatrix G μ β i).eq] using h

/-- Case 2 of Section 3.1 (`3_estimator.tex:24-27`): for any underdetermined normal-equation
system `M *ᵥ x = b`, `c̃ = M.pinv *ᵥ b` is a solution whenever `b` lies in the column space of
`M`, and has minimum Euclidean `ℓ²`-norm among all solutions `M *ᵥ x = b`. -/
theorem norm_pinv_normalSolution_le {G : Digraph V} [DecidableRel G.Adj]
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) {b x : nbhdSubsets G β i → ℝ}
    (hx : designMatrix G μ β i *ᵥ x = b) :
    let cTilde := (designMatrix G μ β i).pinv *ᵥ b
    designMatrix G μ β i *ᵥ cTilde = b ∧
      ‖WithLp.toLp 2 cTilde‖ ≤ ‖WithLp.toLp 2 x‖ := by
  intro cTilde
  let M := designMatrix G μ β i
  let P := M.pinv * M
  have hsol : M *ᵥ cTilde = b := by
    dsimp only [cTilde, M]
    rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  refine ⟨hsol, ?_⟩
  have horth : cTilde ⬝ᵥ (x - cTilde) = 0 := by
    have hP : Pᵀ = P := (Matrix.isHermitian_pinv_mul M).eq
    have hP2 : P * P = P := by
      dsimp only [P]; rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
    have hc : cTilde = P *ᵥ x := by
      dsimp only [cTilde, P, M]; rw [← hx, Matrix.mulVec_mulVec]
    rw [hc, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP2, sub_self, zero_dotProduct]
  have hsq : ‖WithLp.toLp 2 cTilde‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ S, ‖cTilde S‖ ^ 2) = cTilde ⬝ᵥ cTilde := by
      simp [dotProduct, sq]
    have h2 : (∑ S, ‖x S‖ ^ 2) = x ⬝ᵥ x := by
      simp [dotProduct, sq]
    rw [h1, h2]
    have hdecomp : x ⬝ᵥ x = cTilde ⬝ᵥ cTilde + (x - cTilde) ⬝ᵥ (x - cTilde) := by
      have hadd : x = cTilde + (x - cTilde) := (add_sub_cancel _ _).symm
      conv_lhs => rw [hadd]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
        dotProduct_comm (x - cTilde) cTilde, horth]
      ring
    have hnn : 0 ≤ (x - cTilde) ⬝ᵥ (x - cTilde) :=
      Finset.sum_nonneg fun S _ ↦ mul_self_nonneg _
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Single-observation pseudoinverse parameter estimator
`ĉ_i^β(z) = Y_i(z) · E_μ[z̃_i^β (z̃_i^β)ᵀ]† *ᵥ z̃_i^β(z)` (`eq:c_hat`). -/
noncomputable def cHat (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) (z : V → Bool) :
    nbhdSubsets G β i → ℝ :=
  Y i z • ((designMatrix G μ β i).pinv *ᵥ zTilde G β i z)

lemma cHat_def (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) (z : V → Bool) :
    cHat G Y μ β i z = Y i z • ((designMatrix G μ β i).pinv *ᵥ zTilde G β i z) := by rfl

@[simp]
theorem cHat_apply (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) (z : V → Bool) (S : nbhdSubsets G β i) :
    cHat G Y μ β i z S = Y i z * ((designMatrix G μ β i).pinv *ᵥ zTilde G β i z) S := by rfl

/-- Horvitz–Thompson estimator `TTE_hat_HT` with respect to the neighborhood exposure mapping
(`eq:tte_ht`). -/
noncomputable def tteHorvitzThompson (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) (μ : Measure (V → Bool)) (z : V → Bool) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, Y i z *
    ((if ∀ j ∈ inNbhd G i, z j = true then
        (μ.real {z' | ∀ j ∈ inNbhd G i, z' j = true})⁻¹ else 0) -
     (if ∀ j ∈ inNbhd G i, z j = false then
        (μ.real {z' | ∀ j ∈ inNbhd G i, z' j = false})⁻¹ else 0))

lemma tteHorvitzThompson_def (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) (μ : Measure (V → Bool)) (z : V → Bool) :
    tteHorvitzThompson G Y μ z =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, Y i z *
        ((if ∀ j ∈ inNbhd G i, z j = true then
            (μ.real {z' | ∀ j ∈ inNbhd G i, z' j = true})⁻¹ else 0) -
         (if ∀ j ∈ inNbhd G i, z j = false then
            (μ.real {z' | ∀ j ∈ inNbhd G i, z' j = false})⁻¹ else 0)) := by rfl

end DesignMatrixBase

section GeneralEstimator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cross-order design moment matrix `E_μ[z̃_i^{>β} (z̃_i^β)ᵀ]`. -/
noncomputable def crossDesignMatrix (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β βStar : ℕ) (i : V) : Matrix (nbhdSubsetsGt G β βStar i) (nbhdSubsets G β i) ℝ :=
  Matrix.of fun S T ↦ ∫ z, zTildeGt G β βStar i z S * zTilde G β i z T ∂μ

lemma crossDesignMatrix_def (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β βStar : ℕ) (i : V) :
    crossDesignMatrix G μ β βStar i =
      Matrix.of fun S T ↦ ∫ z, zTildeGt G β βStar i z S * zTilde G β i z T ∂μ := by rfl

@[simp]
theorem crossDesignMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β βStar : ℕ) (i : V) (S : nbhdSubsetsGt G β βStar i) (T : nbhdSubsets G β i) :
    crossDesignMatrix G μ β βStar i S T =
      ∫ z, zTildeGt G β βStar i z S * zTilde G β i z T ∂μ := by rfl

/-- Normal equation (`eq:normal`): under neighborhood interference and `β`-order interactions,
`E_μ[Y_i(z) z̃_i^β] = E_μ[z̃_i^β (z̃_i^β)ᵀ] *ᵥ c_i^β`. -/
theorem expectation_outcome_smul_zTilde {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {β : ℕ} (μ : Measure (V → Bool)) [IsFiniteMeasure μ]
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β) (i : V) :
    (fun S ↦ ∫ z, Y i z * zTilde G β i z S ∂μ) =
      designMatrix G μ β i *ᵥ cVec G Y β i := by
  ext S
  simp only [mulVec, dotProduct, designMatrix_apply]
  have hEq : (fun z ↦ Y i z * zTilde G β i z S) =
      fun z ↦ ∑ T : nbhdSubsets G β i,
        zTilde G β i z S * zTilde G β i z T * cVec G Y β i T := by
    ext z
    rw [outcome_eq_dotProduct_zTilde hNI hLow i z, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hEq, integral_finsetSum _ fun T _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [integral_mul_const]

/-- Case 1 of Section 3.1 (`3_estimator.tex:14-17`): when the design matrix is invertible,
`c_i^β = E_μ[z̃_i^β (z̃_i^β)ᵀ]⁻¹ *ᵥ E_μ[Y_i(z) z̃_i^β]`. -/
theorem cVec_eq_inv_designMatrix_mulVec {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {β : ℕ} (μ : Measure (V → Bool)) [IsFiniteMeasure μ]
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β) {i : V}
    (hInv : IsUnit (designMatrix G μ β i)) :
    cVec G Y β i =
      (designMatrix G μ β i)⁻¹ *ᵥ (fun S ↦ ∫ z, Y i z * zTilde G β i z S ∂μ) := by
  rw [expectation_outcome_smul_zTilde μ hNI hLow i, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]

/-- Case 1 unbiasedness (`3_estimator.tex:19-22`): when `designMatrix G μ β i` is invertible,
`cHat G Y μ β i` uses `(designMatrix G μ β i)⁻¹` and is unbiased for `cVec G Y β i`. -/
theorem integral_cHat_eq_cVec_of_isUnit {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {β : ℕ} (μ : Measure (V → Bool)) [IsFiniteMeasure μ]
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β) {i : V}
    (hInv : IsUnit (designMatrix G μ β i)) :
    (fun S ↦ ∫ z, cHat G Y μ β i z S ∂μ) = cVec G Y β i := by
  ext S
  simp only [cHat_apply, mulVec, dotProduct]
  have hEq : (fun z ↦ Y i z * ∑ T, (designMatrix G μ β i).pinv S T * zTilde G β i z T) =
      fun z ↦ ∑ T, (designMatrix G μ β i).pinv S T * (Y i z * zTilde G β i z T) := by
    ext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hEq, integral_finsetSum _ fun T _ ↦ Integrable.of_finite]
  simp_rw [integral_const_mul]
  change ((designMatrix G μ β i).pinv *ᵥ (fun T ↦ ∫ z, Y i z * zTilde G β i z T ∂μ)) S = _
  rw [hInv.pinv_eq_inv, ← cVec_eq_inv_designMatrix_mulVec μ hNI hLow hInv]

/-- Unit contribution `⟨θ_i^β, ĉ_i^β(z)⟩` to the `β`-order pseudoinverse estimator. -/
noncomputable def unitEst (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) (z : V → Bool) : ℝ :=
  thetaVec G β i ⬝ᵥ cHat G Y μ β i z

lemma unitEst_def (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (μ : Measure (V → Bool)) (β : ℕ) (i : V) (z : V → Bool) :
    unitEst G Y μ β i z = thetaVec G β i ⬝ᵥ cHat G Y μ β i z := by rfl

theorem unitEst_eq_outcome_mul_dotProduct (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) (μ : Measure (V → Bool)) (β : ℕ) (i : V) (z : V → Bool) :
    unitEst G Y μ β i z =
      Y i z * (((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) ⬝ᵥ zTilde G β i z) := by
  rw [unitEst_def, cHat_def, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_pinv_designMatrix, dotProduct_comm]

/-- `β`-order pseudoinverse estimator `TTE_hat_β` (`eq:tte_hat_bstar`, `eq:tte_hat`). -/
noncomputable def tteHat (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (μ : Measure (V → Bool)) (β : ℕ) (z : V → Bool) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, unitEst G Y μ β i z

lemma tteHat_def (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (μ : Measure (V → Bool)) (β : ℕ) (z : V → Bool) :
    tteHat G Y μ β z = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, unitEst G Y μ β i z := by rfl

theorem tteHat_eq_sum_outcome_mul (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (μ : Measure (V → Bool)) (β : ℕ) (z : V → Bool) :
    tteHat G Y μ β z = (Fintype.card V : ℝ)⁻¹ * ∑ i : V,
      Y i z * (((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) ⬝ᵥ zTilde G β i z) := by
  rw [tteHat_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ unitEst_eq_outcome_mul_dotProduct G Y μ β i z

/-- Mixed-superscript representation of `TTE_hat_β` (`eq:tte_hat`, `3_estimator.tex:48-50`) when
ground-truth outcomes satisfy `β*`-order interactions while the practitioner uses order `β`. -/
theorem tteHat_eq_mixed_dotProduct {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} (μ : Measure (V → Bool)) {β βStar : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar)
    (z : V → Bool) :
    tteHat G Y μ β z = (Fintype.card V : ℝ)⁻¹ * ∑ i : V,
      (zTilde G βStar i z ⬝ᵥ cVec G Y βStar i) *
        (((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) ⬝ᵥ zTilde G β i z) := by
  rw [tteHat_eq_sum_outcome_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [outcome_eq_dotProduct_zTilde hNI hLow i z]

/-- Identity `θᵀ M† θ = E_μ[⟨M† θ, z̃_i^β⟩²]` and nonnegativity of the variance proxy quadratic
form. -/
theorem thetaVec_pinv_designMatrix_eq_integral_sq (G : Digraph V) [DecidableRel G.Adj]
    (μ : Measure (V → Bool)) [IsFiniteMeasure μ] (β : ℕ) (i : V) :
    thetaVec G β i ⬝ᵥ ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) =
      ∫ z, (((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) ⬝ᵥ zTilde G β i z) ^ 2 ∂μ := by
  let u := (designMatrix G μ β i).pinv *ᵥ thetaVec G β i
  calc
    thetaVec G β i ⬝ᵥ ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i)
        = thetaVec G β i ⬝ᵥ
            ((designMatrix G μ β i).pinv *ᵥ (designMatrix G μ β i *ᵥ u)) := by
          dsimp only [u]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.pinv_mul_self_mul_pinv]
    _ = u ⬝ᵥ (designMatrix G μ β i *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            transpose_pinv_designMatrix]
    _ = ∑ S : nbhdSubsets G β i, ∑ T : nbhdSubsets G β i,
          u S * u T * ∫ z, zTilde G β i z S * zTilde G β i z T ∂μ := by
          simp only [dotProduct, mulVec, designMatrix_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring
    _ = ∫ z, (u ⬝ᵥ zTilde G β i z) ^ 2 ∂μ := by
          simp_rw [← integral_const_mul]
          have hsum : ∀ S : nbhdSubsets G β i,
              (∑ T : nbhdSubsets G β i,
                ∫ z, u S * (u T * (zTilde G β i z S * zTilde G β i z T)) ∂μ) =
              ∫ z, ∑ T : nbhdSubsets G β i,
                u S * (u T * (zTilde G β i z S * zTilde G β i z T)) ∂μ :=
            fun S ↦ (integral_finsetSum _ fun T _ ↦ Integrable.of_finite).symm
          simp_rw [mul_assoc, hsum, ← integral_finsetSum _ fun S _ ↦ Integrable.of_finite]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring

theorem thetaVec_pinv_designMatrix_nonneg (G : Digraph V) [DecidableRel G.Adj]
    (μ : Measure (V → Bool)) [IsFiniteMeasure μ] (β : ℕ) (i : V) :
    0 ≤ thetaVec G β i ⬝ᵥ ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) := by
  rw [thetaVec_pinv_designMatrix_eq_integral_sq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Unit variance proxy `γ_i = √((θ_i^β)ᵀ E_μ[z̃_i^β (z̃_i^β)ᵀ]† θ_i^β)` (`thm:tte_var_bound`). -/
noncomputable def gammaParam (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β : ℕ) (i : V) : ℝ :=
  Real.sqrt (thetaVec G β i ⬝ᵥ ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i))

lemma gammaParam_def (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β : ℕ) (i : V) :
    gammaParam G μ β i =
      Real.sqrt (thetaVec G β i ⬝ᵥ ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i)) := by rfl

@[simp]
theorem gammaParam_nonneg (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    (β : ℕ) (i : V) :
    0 ≤ gammaParam G μ β i :=
  Real.sqrt_nonneg _

@[simp]
theorem gammaParam_sq (G : Digraph V) [DecidableRel G.Adj] (μ : Measure (V → Bool))
    [IsFiniteMeasure μ] (β : ℕ) (i : V) :
    gammaParam G μ β i ^ 2 =
      thetaVec G β i ⬝ᵥ ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) :=
  Real.sq_sqrt (thetaVec_pinv_designMatrix_nonneg G μ β i)

end GeneralEstimator

end Papers.arxiv_2405_07979
