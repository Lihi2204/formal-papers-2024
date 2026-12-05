module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v2,
   https://arxiv.org/abs/2406.06942v2, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Pseudoinverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Transform-Domain `⋆_M`-Operator Norm Identities and Boundedness Examples

Transform-domain singular-value formulas for the `⋆_M`-pseudoinverse and `⋆_M`-operator norm,
together with explicit `2 × 2 × 2` real tubal tensors whose `⋆_M`-pseudoinverse operator norms are
respectively unbounded and constant across `Matrix.orthogonalGroup (Fin 2) ℝ`.

## Main declarations

* `Papers.«arxiv-2406.06942».isTSVDM_starMPinv_and_frontalSlice`: `t`-SVDM factorization
  `A.starMPinv M = (D.V.starM (D.S.starMPinv M) M).starM D.U.transpose M` together with slicewise
  core pseudoinversion.
* `Papers.«arxiv-2406.06942».starMOpNorm_eq_sup_singularValues_zero`: identity equating
  `A.starMOpNorm M` with the maximum largest singular value across transform-domain frontal slices.
* `Papers.«arxiv-2406.06942».starMOpNorm_starMPinv_eq_sup_inv_rank_singularValue`: formula equating
  `(A.starMPinv M).starMOpNorm M` with the maximum reciprocal of the `rank`-indexed smallest
  nonzero singular value `(Z.toEuclideanLin.singularValues (Z.rank - 1))⁻¹` across nonzero
  transform slices `Z = (A.mode3Prod M).frontalSlice l`.
* `Papers.«arxiv-2406.06942».rot2D`, `Papers.«arxiv-2406.06942».rot2D_mem_orthogonalGroup`: planar
  rotation matrices in `Matrix.orthogonalGroup (Fin 2) ℝ`.
* `Papers.«arxiv-2406.06942».unboundedPinvExampleTensor`: `2 × 2 × 2` tensor whose `⋆_M`-operator
  norm at `M = 1` equals `1` and whose `⋆_M`-pseudoinverse operator norm along `rot2D θ` equals
  `(Real.sin θ)⁻¹` on `(0, arctan (1 / 2)]`, diverging to `+∞` as `θ → 0⁺` and hence unbounded on
  `Matrix.orthogonalGroup (Fin 2) ℝ`.
* `Papers.«arxiv-2406.06942».boundedPinvExampleTensor`: `2 × 2 × 2` tensor whose transform slices
  satisfy `Zᵀ * Z = 2 • 1` for every `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`, yielding constant
  transform singular values `√2`, `starMOpNorm M = √2`, and constant `⋆_M`-pseudoinverse operator
  norm `(√2)⁻¹` across all orthogonal transformations.

## Source correspondence

* `Newman_OptimalTensorAlgebras_ArXiv.tex` (`arXiv:2406.06942`):
  * Definition 3.1 (`\label{def:starMpseudo}`, lines 581–590): `TubalArray.starMPinv`,
    `TubalArray.TubalFullSVD.IsTSVDM.starMPinv_eq` (from
    `PaperLib.LinearAlgebra.TubalTensor.Pseudoinverse`), and
    `isTSVDM_starMPinv_and_frontalSlice`.
  * Definition 3.2 (`\label{def:operatorNorm}`) and eq. `(3.18)` (lines 593–604):
    `TubalArray.starMOpNorm`, `TubalArray.starMOpNorm_le_norm`,
    `TubalArray.starMOpNorm_starMPinv_eq_sup_inv_singularValues` (from
    `PaperLib.LinearAlgebra.TubalTensor.Pseudoinverse`),
    `starMOpNorm_eq_sup_singularValues_zero`, and
    `starMOpNorm_starMPinv_eq_sup_inv_rank_singularValue`.
* `sections/S_04_bounded_operator_norm.tex` (Appendix G,
  `\label{sec:boundedOperatorExamples}`):
  * Example G.1 — unbounded `⋆_M`-pseudoinverse operator norm (lines 8–24): `rot2D`,
    `rot2D_mem_orthogonalGroup`, `unboundedPinvExampleTensor`,
    `starMOpNorm_unboundedPinvExampleTensor_one`,
    `frontalSlice_zero_mode3Prod_unboundedPinvExampleTensor_rot2D`,
    `frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D`,
    `starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D`,
    `starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D_of_mem_Ioc`,
    `tendsto_starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D`, and
    `unbounded_starMOpNorm_starMPinv_unboundedPinvExampleTensor`.
  * Example G.2 — bounded `⋆_M`-pseudoinverse operator norm (lines 26–44):
    `boundedPinvExampleTensor`,
    `frontalSlice_mode3Prod_boundedPinvExampleTensor`,
    `transpose_mul_self_frontalSlice_mode3Prod_boundedPinvExampleTensor`,
    `sqrt_add_sq_add_sub_sq_of_mem_orthogonalGroup`,
    `singularValues_frontalSlice_mode3Prod_boundedPinvExampleTensor`,
    `starMOpNorm_boundedPinvExampleTensor`,
    `starMOpNorm_starMPinv_boundedPinvExampleTensor`, and
    `exists_bound_starMOpNorm_starMPinv_boundedPinvExampleTensor`.

## Formalization notes

* Minor sign discrepancy in Appendix G, Example G.1 (`S_04_bounded_operator_norm.tex`, line 21):
  for `M(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]` and `A_{:,:,1} = I_2`,
  `A_{:,:,2} = [[1, 0], [0, 0]]`, the second transformed frontal slice has `(0, 0)` entry
  `sin θ * 1 + cos θ * 1 = cos θ + sin θ` rather than `cos θ - sin θ`
  (`frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D`,
  `frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D_ne_sub`). For `0 < θ` with
  `2 sin θ ≤ cos θ`, the smallest positive singular value across the two slices is still `sin θ`,
  so the conclusion `‖A^†‖ = (sin θ)⁻¹ → +∞` as `θ → 0⁺` holds unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Transform-Domain Singular-Value Characterizations of `starMPinv` and `starMOpNorm` -/

section SingularValueFormulas
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃]

/-- When `n₃` is nonempty and `0 < min n₁ n₂`, the `⋆_M`-operator norm `A.starMOpNorm M` equals the
maximum largest singular value `singularValues 0` across all transform-domain frontal slices. -/
theorem starMOpNorm_eq_sup_singularValues_zero [Nonempty n₃]
    (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) (h0 : 0 < min n₁ n₂) :
    A.starMOpNorm M =
      Finset.univ.sup' Finset.univ_nonempty fun l : n₃ ↦
        ((A.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues 0 := by
  have hslice : ∀ l : n₃,
      ‖((A.mode3Prod M).frontalSlice l).toEuclideanLin.toContinuousLinearMap‖ =
        ((A.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues 0 := fun l ↦ by
    have hT := Matrix.isOrderedThinSVD_canonicalThinSVD ((A.mode3Prod M).frontalSlice l)
    rw [← hT.singularValues_zero_eq_l2_opNorm h0, hT.singularValues_eq ⟨0, h0⟩]
  refine le_antisymm ?_ ?_
  · refine (starMOpNorm_le_iff ?_).mpr fun l ↦ ?_
    · obtain ⟨l₀⟩ := ‹Nonempty n₃›
      exact (LinearMap.singularValues_nonneg _ 0).trans
        (Finset.le_sup'
          (fun l' : n₃ ↦ ((A.mode3Prod M).frontalSlice l').toEuclideanLin.singularValues 0)
          (Finset.mem_univ l₀))
    · rw [hslice l]
      exact Finset.le_sup'
        (fun l' : n₃ ↦ ((A.mode3Prod M).frontalSlice l').toEuclideanLin.singularValues 0)
        (Finset.mem_univ l)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    rw [← hslice l]
    exact opNorm_frontalSlice_mode3Prod_le_starMOpNorm A M l

variable [DecidableEq n₃]

/-- Under `IsUnit M.det`, any `t`-SVDM `D` of `A` represents `A.starMPinv M` as
`(D.V ⋆_M D.S.starMPinv M) ⋆_M D.Uᵀ` where each transform slice of `D.S.starMPinv M` is the
matrix Moore–Penrose pseudoinverse of the corresponding transform slice of `D.S`. -/
theorem isTSVDM_starMPinv_and_frontalSlice {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) :
    A.starMPinv M = (D.V.starM (D.S.starMPinv M) M).starM D.U.transpose M ∧
      ∀ l : n₃, ((D.S.starMPinv M).mode3Prod M).frontalSlice l =
        ((D.S.mode3Prod M).frontalSlice l).pinv :=
  ⟨hD.starMPinv_eq hM, fun l ↦ frontalSlice_mode3Prod_starMPinv D.S hM l⟩

/-- Under `IsUnit M.det`, `(A.starMPinv M).starMOpNorm M` equals the supremum across `l : n₃` of
the reciprocal of the smallest nonzero singular value
`(((A.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues (r_l - 1))⁻¹` at `0`-based index
`r_l - 1`, where `r_l = ((A.mode3Prod M).frontalSlice l).rank` (contributing `0` when `r_l = 0`). -/
theorem starMOpNorm_starMPinv_eq_sup_inv_rank_singularValue
    (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    (A.starMPinv M).starMOpNorm M =
      NNReal.toReal (Finset.univ.sup fun l : n₃ ↦
        let Z := (A.mode3Prod M).frontalSlice l
        if Z.rank = 0 then 0
        else Real.toNNReal ((Z.toEuclideanLin.singularValues (Z.rank - 1))⁻¹)) := by
  rw [starMOpNorm_starMPinv_eq_sup_inv_singularValues A hM]
  refine congrArg NNReal.toReal ?_
  rw [← Finset.univ_product_univ, Finset.sup_product_left]
  refine Finset.sup_congr rfl fun l _ ↦ ?_
  let Z := (A.mode3Prod M).frontalSlice l
  change (Finset.univ.sup fun r : Fin (min n₁ n₂) ↦
      Real.toNNReal (if 0 < Z.toEuclideanLin.singularValues r.1 then
        (Z.toEuclideanLin.singularValues r.1)⁻¹ else 0)) =
    if Z.rank = 0 then 0 else Real.toNNReal ((Z.toEuclideanLin.singularValues (Z.rank - 1))⁻¹)
  let T := Matrix.canonicalThinSVD Z
  have hT : T.IsOrderedThinSVD Z := Matrix.isOrderedThinSVD_canonicalThinSVD Z
  have hpos_iff : ∀ r : Fin (min n₁ n₂),
      0 < Z.toEuclideanLin.singularValues r.1 ↔ r.1 < Z.rank := fun r ↦ by
    rw [← hT.singularValues_eq r]
    exact hT.singularValues_pos_iff_lt_rank r
  by_cases hrank : Z.rank = 0
  · simp only [hrank, ↓reduceIte]
    refine le_bot_iff.mp (Finset.sup_le fun r _ ↦ ?_)
    have hnot : ¬ 0 < Z.toEuclideanLin.singularValues r.1 := by
      rw [hpos_iff r, hrank]; exact Nat.not_lt_zero _
    simp [hnot]
  · simp only [hrank, ↓reduceIte]
    have hrank_le : Z.rank ≤ min n₁ n₂ := by
      rw [← hT.card_pos_eq_rank]
      exact (Finset.card_le_univ _).trans (by simp)
    let rLast : Fin (min n₁ n₂) := ⟨Z.rank - 1, by omega⟩
    have hrLast_pos : 0 < Z.toEuclideanLin.singularValues rLast.1 :=
      (hpos_iff rLast).mpr (by dsimp [rLast]; omega)
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun r _ ↦ ?_
      by_cases hr : 0 < Z.toEuclideanLin.singularValues r.1
      · simp only [hr, ↓reduceIte]
        have hr_le : r.1 ≤ rLast.1 := by
          have hr_lt := (hpos_iff r).mp hr
          dsimp [rLast]; omega
        exact Real.toNNReal_mono
          (inv_anti₀ hrLast_pos (Z.toEuclideanLin.singularValues_antitone hr_le))
      · simp [hr]
    · have hmem := Finset.le_sup
        (f := fun r : Fin (min n₁ n₂) ↦
          Real.toNNReal (if 0 < Z.toEuclideanLin.singularValues r.1 then
            (Z.toEuclideanLin.singularValues r.1)⁻¹ else 0))
        (Finset.mem_univ rLast)
      simpa [rLast, hrLast_pos] using hmem

end SingularValueFormulas

/-! ### 2. Planar Orthogonal Rotations and `2 × 2` Diagonal Operator Norms -/

/-- Planar rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]` on `Fin 2`. -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

theorem rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := rfl

@[simp] theorem rot2D_zero : rot2D 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2D]

/-- Transposing `rot2D θ` negates the rotation angle. -/
theorem rot2D_transpose (θ : ℝ) : (rot2D θ)ᵀ = rot2D (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2D]

/-- Every planar rotation matrix `rot2D θ` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem rot2D_mem_orthogonalGroup (θ : ℝ) : rot2D θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2D, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- Every planar rotation matrix `rot2D θ` has unit determinant. -/
theorem isUnit_det_rot2D (θ : ℝ) : IsUnit (rot2D θ).det :=
  Matrix.isUnit_det_of_left_inverse
    ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (rot2D_mem_orthogonalGroup θ))

private lemma pinv_diagonal_real {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) :
    (Matrix.diagonal d).pinv = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi : d i = 0 <;> simp [hi]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi : d i = 0 <;> simp [hi]
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma opNorm_diagonal_fin2 (a b : ℝ) :
    ‖(Matrix.diagonal ![a, b]).toEuclideanLin.toContinuousLinearMap‖ = max |a| |b| := by
  let L := (Matrix.diagonal ![a, b]).toEuclideanLin.toContinuousLinearMap
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    have hLv : ‖L v‖ ^ 2 = (a * v.ofLp 0) ^ 2 + (b * v.ofLp 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, mul_pow, sq_abs]
    have hv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have ha : a ^ 2 ≤ max |a| |b| ^ 2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) (le_max_left |a| |b|) 2
    have hb : b ^ 2 ≤ max |a| |b| ^ 2 := by
      rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) (le_max_right |a| |b|) 2
    rw [hLv, hv, mul_add]
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  · refine max_le ?_ ?_
    · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he₀ : ‖e₀‖ = 1 := by
        refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg e₀])
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e₀]
      have hLe₀ : ‖L e₀‖ = |a| := by
        refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg a)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [L, e₀, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
      simpa [he₀, hLe₀] using L.le_opNorm e₀
    · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he₁ : ‖e₁‖ = 1 := by
        refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg e₁])
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e₁]
      have hLe₁ : ‖L e₁‖ = |b| := by
        refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg b)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [L, e₁, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
      simpa [he₁, hLe₁] using L.le_opNorm e₁

/-! ### 3. Unbounded `⋆_M`-Pseudoinverse Operator Norm Example -/

/-- `2 × 2 × 2` real tubal tensor with frontal slices `[[1, 0], [0, 1]]` and `[[1, 0], [0, 0]]`,
whose `⋆_M`-pseudoinverse operator norm is unbounded over `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
def unboundedPinvExampleTensor : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
  ofFrontalSlices ![(1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.of ![![1, 0], ![0, 0]]]

theorem unboundedPinvExampleTensor_def :
    unboundedPinvExampleTensor =
      ofFrontalSlices ![(1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.of ![![1, 0], ![0, 0]]] := rfl

@[simp] theorem frontalSlice_zero_unboundedPinvExampleTensor :
    unboundedPinvExampleTensor.frontalSlice 0 = 1 := rfl

@[simp] theorem frontalSlice_one_unboundedPinvExampleTensor :
    unboundedPinvExampleTensor.frontalSlice 1 = Matrix.of ![![1, 0], ![0, 0]] := rfl

/-- At the identity transformation `M = 1`, `unboundedPinvExampleTensor.starMOpNorm 1 = 1`. -/
theorem starMOpNorm_unboundedPinvExampleTensor_one :
    unboundedPinvExampleTensor.starMOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hs0 : (unboundedPinvExampleTensor.mode3Prod (1 : Matrix (Fin 2) (Fin 2) ℝ)).frontalSlice 0 =
      Matrix.diagonal ![1, 1] := by
    rw [mode3Prod_one, frontalSlice_zero_unboundedPinvExampleTensor]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hs1 : (unboundedPinvExampleTensor.mode3Prod (1 : Matrix (Fin 2) (Fin 2) ℝ)).frontalSlice 1 =
      Matrix.diagonal ![1, 0] := by
    rw [mode3Prod_one, frontalSlice_one_unboundedPinvExampleTensor]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine le_antisymm ?_ ?_
  · refine (starMOpNorm_le_iff zero_le_one).mpr fun l ↦ ?_
    fin_cases l
    · simp only [Fin.zero_eta, hs0, opNorm_diagonal_fin2]; norm_num
    · simp only [Fin.mk_one, hs1, opNorm_diagonal_fin2]; norm_num
  · have hle := opNorm_frontalSlice_mode3Prod_le_starMOpNorm unboundedPinvExampleTensor
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
    rw [hs0, opNorm_diagonal_fin2] at hle
    norm_num at hle
    exact hle

/-- First transformed frontal slice of `unboundedPinvExampleTensor` under `rot2D θ`:
`diag(cos θ - sin θ, cos θ)`. -/
theorem frontalSlice_zero_mode3Prod_unboundedPinvExampleTensor_rot2D (θ : ℝ) :
    (unboundedPinvExampleTensor.mode3Prod (rot2D θ)).frontalSlice 0 =
      Matrix.diagonal ![Real.cos θ - Real.sin θ, Real.cos θ] := by
  rw [frontalSlice_mode3Prod, Fin.sum_univ_two, frontalSlice_zero_unboundedPinvExampleTensor,
    frontalSlice_one_unboundedPinvExampleTensor]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2D, sub_eq_add_neg]

/-- Second transformed frontal slice of `unboundedPinvExampleTensor` under `rot2D θ`:
`diag(cos θ + sin θ, sin θ)`. -/
theorem frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D (θ : ℝ) :
    (unboundedPinvExampleTensor.mode3Prod (rot2D θ)).frontalSlice 1 =
      Matrix.diagonal ![Real.cos θ + Real.sin θ, Real.sin θ] := by
  rw [frontalSlice_mode3Prod, Fin.sum_univ_two, frontalSlice_zero_unboundedPinvExampleTensor,
    frontalSlice_one_unboundedPinvExampleTensor]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2D]; ring

/-- Whenever `Real.sin θ ≠ 0`, the second transformed frontal slice of
`unboundedPinvExampleTensor` under `rot2D θ` differs from `diag(cos θ - sin θ, sin θ)` at `(0, 0)`.
-/
theorem frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D_ne_sub {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    (unboundedPinvExampleTensor.mode3Prod (rot2D θ)).frontalSlice 1 ≠
      Matrix.diagonal ![Real.cos θ - Real.sin θ, Real.sin θ] := by
  rw [frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  exact hsin (by linarith)

/-- Whenever `0 < Real.sin θ` and `2 * Real.sin θ ≤ Real.cos θ`, the `⋆_M`-pseudoinverse operator
norm of `unboundedPinvExampleTensor` at `rot2D θ` equals `(Real.sin θ)⁻¹`. -/
theorem starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D {θ : ℝ}
    (hsin : 0 < Real.sin θ) (hcos : 2 * Real.sin θ ≤ Real.cos θ) :
    (unboundedPinvExampleTensor.starMPinv (rot2D θ)).starMOpNorm (rot2D θ) =
      (Real.sin θ)⁻¹ := by
  have hdet := isUnit_det_rot2D θ
  have hp0 : ((unboundedPinvExampleTensor.starMPinv (rot2D θ)).mode3Prod (rot2D θ)).frontalSlice 0 =
      Matrix.diagonal ![(Real.cos θ - Real.sin θ)⁻¹, (Real.cos θ)⁻¹] := by
    rw [frontalSlice_mode3Prod_starMPinv _ hdet 0,
      frontalSlice_zero_mode3Prod_unboundedPinvExampleTensor_rot2D, pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hp1 : ((unboundedPinvExampleTensor.starMPinv (rot2D θ)).mode3Prod (rot2D θ)).frontalSlice 1 =
      Matrix.diagonal ![(Real.cos θ + Real.sin θ)⁻¹, (Real.sin θ)⁻¹] := by
    rw [frontalSlice_mode3Prod_starMPinv _ hdet 1,
      frontalSlice_one_mode3Prod_unboundedPinvExampleTensor_rot2D, pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsub_ge : Real.sin θ ≤ Real.cos θ - Real.sin θ := by linarith
  have hcos_ge : Real.sin θ ≤ Real.cos θ := by linarith
  have hadd_ge : Real.sin θ ≤ Real.cos θ + Real.sin θ := by linarith
  have hinv_sub : |(Real.cos θ - Real.sin θ)⁻¹| ≤ (Real.sin θ)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hsin.trans_le hsub_ge))]; exact inv_anti₀ hsin hsub_ge
  have hinv_cos : |(Real.cos θ)⁻¹| ≤ (Real.sin θ)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hsin.trans_le hcos_ge))]; exact inv_anti₀ hsin hcos_ge
  have hinv_add : |(Real.cos θ + Real.sin θ)⁻¹| ≤ (Real.sin θ)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hsin.trans_le hadd_ge))]; exact inv_anti₀ hsin hadd_ge
  have hinv_sin : |(Real.sin θ)⁻¹| = (Real.sin θ)⁻¹ := abs_of_pos (inv_pos.mpr hsin)
  refine le_antisymm ?_ ?_
  · refine (starMOpNorm_le_iff (inv_nonneg.mpr hsin.le)).mpr fun l ↦ ?_
    fin_cases l
    · simp only [Fin.zero_eta, hp0, opNorm_diagonal_fin2]; exact max_le hinv_sub hinv_cos
    · simp only [Fin.mk_one, hp1, opNorm_diagonal_fin2, hinv_sin]; exact max_le hinv_add le_rfl
  · have hle := opNorm_frontalSlice_mode3Prod_le_starMOpNorm
      (unboundedPinvExampleTensor.starMPinv (rot2D θ)) (rot2D θ) 1
    rw [hp1, opNorm_diagonal_fin2, hinv_sin] at hle
    exact (le_max_right _ _).trans hle

/-- For every `θ ∈ Set.Ioc 0 (Real.arctan (1 / 2))`,
`(unboundedPinvExampleTensor.starMPinv (rot2D θ)).starMOpNorm (rot2D θ) = (Real.sin θ)⁻¹`. -/
theorem starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D_of_mem_Ioc {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 (Real.arctan (1 / 2))) :
    (unboundedPinvExampleTensor.starMPinv (rot2D θ)).starMOpNorm (rot2D θ) =
      (Real.sin θ)⁻¹ := by
  have hlt_pi_div_two : θ < Real.pi / 2 := hθ.2.trans_lt (Real.arctan_lt_pi_div_two (1 / 2))
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt_pi_div_two⟩
  have htan : Real.tan θ ≤ 1 / 2 := by
    rw [← Real.tan_arctan (1 / 2 : ℝ)]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hθ.1, Real.pi_pos], hlt_pi_div_two⟩ (Real.arctan_mem_Ioo (1 / 2)) hθ.2
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos] at htan
  exact starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D hsin (by linarith)

/-- Right-hand divergence as `θ → 0⁺`:
`(unboundedPinvExampleTensor.starMPinv (rot2D θ)).starMOpNorm (rot2D θ) → +∞`. -/
theorem tendsto_starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D :
    Filter.Tendsto
      (fun θ ↦ (unboundedPinvExampleTensor.starMPinv (rot2D θ)).starMOpNorm (rot2D θ))
      (𝓝[>] 0) Filter.atTop := by
  have harctan_pos : (0 : ℝ) < Real.arctan (1 / 2) := Real.arctan_pos.mpr (by norm_num)
  have hev : (fun θ ↦ (Real.sin θ)⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
      fun θ ↦ (unboundedPinvExampleTensor.starMPinv (rot2D θ)).starMOpNorm (rot2D θ) := by
    filter_upwards [Ioc_mem_nhdsGT harctan_pos] with θ hθ
    exact (starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D_of_mem_Ioc hθ).symm
  refine Filter.Tendsto.congr' hev ?_
  have hsin_tendsto : Filter.Tendsto Real.sin (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sin_zero] using
        (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  exact tendsto_inv_nhdsGT_zero.comp hsin_tendsto

/-- The `⋆_M`-pseudoinverse operator norm of `unboundedPinvExampleTensor` is unbounded over
`Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem unbounded_starMOpNorm_starMPinv_unboundedPinvExampleTensor (C : ℝ) :
    ∃ M ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      C < (unboundedPinvExampleTensor.starMPinv M).starMOpNorm M := by
  have hmem := (Filter.tendsto_atTop.mp
    tendsto_starMOpNorm_starMPinv_unboundedPinvExampleTensor_rot2D) (max C 0 + 1)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  obtain ⟨θ, hθ⟩ := hmem.exists
  exact ⟨rot2D θ, rot2D_mem_orthogonalGroup θ, by linarith [le_max_left C 0]⟩

/-! ### 4. Bounded `⋆_M`-Pseudoinverse Operator Norm Example -/

/-- `2 × 2 × 2` real tubal tensor with frontal slices `[[1, 1], [-1, 1]]` and `[[1, -1], [1, 1]]`,
whose `⋆_M`-pseudoinverse operator norm equals `(√2)⁻¹` for all orthogonal `2 × 2` transforms `M`.
-/
def boundedPinvExampleTensor : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
  ofFrontalSlices ![Matrix.of ![![1, 1], ![-1, 1]], Matrix.of ![![1, -1], ![1, 1]]]

theorem boundedPinvExampleTensor_def :
    boundedPinvExampleTensor =
      ofFrontalSlices ![Matrix.of ![![1, 1], ![-1, 1]], Matrix.of ![![1, -1], ![1, 1]]] := rfl

@[simp] theorem frontalSlice_zero_boundedPinvExampleTensor :
    boundedPinvExampleTensor.frontalSlice 0 = Matrix.of ![![1, 1], ![-1, 1]] := rfl

@[simp] theorem frontalSlice_one_boundedPinvExampleTensor :
    boundedPinvExampleTensor.frontalSlice 1 = Matrix.of ![![1, -1], ![1, 1]] := rfl

/-- For every `2 × 2` matrix `M` and slice `i : Fin 2`, the `i`-th frontal slice of
`boundedPinvExampleTensor.mode3Prod M` decomposes as
`(M i 0 + M i 1) • 1 + (M i 0 - M i 1) • [[0, 1], [-1, 0]]`. -/
theorem frontalSlice_mode3Prod_boundedPinvExampleTensor (M : Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin 2) :
    (boundedPinvExampleTensor.mode3Prod M).frontalSlice i =
      (M i 0 + M i 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (M i 0 - M i 1) • Matrix.of ![![0, 1], ![-1, 0]] := by
  rw [frontalSlice_mode3Prod, Fin.sum_univ_two, frontalSlice_zero_boundedPinvExampleTensor,
    frontalSlice_one_boundedPinvExampleTensor]
  ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring

private lemma row_sum_sq_eq_one_of_mem_orthogonalGroup {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    M i 0 ^ 2 + M i 1 ^ 2 = 1 := by
  have hMMt : (M * Mᵀ) i i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i i :=
    congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hM) i) i
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq,
    sq] using hMMt

/-- For every `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ` and `i : Fin 2`,
`√((M i 0 + M i 1) ^ 2 + (M i 0 - M i 1) ^ 2) = √2`. -/
theorem sqrt_add_sq_add_sub_sq_of_mem_orthogonalGroup {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    Real.sqrt ((M i 0 + M i 1) ^ 2 + (M i 0 - M i 1) ^ 2) = Real.sqrt 2 := by
  have hrow := row_sum_sq_eq_one_of_mem_orthogonalGroup hM i
  congr 1; linear_combination 2 * hrow

/-- For every `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ` and `i : Fin 2`, the Gram matrix of the `i`-th
transformed frontal slice of `boundedPinvExampleTensor` equals `(2 : ℝ) • 1`. -/
theorem transpose_mul_self_frontalSlice_mode3Prod_boundedPinvExampleTensor
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    ((boundedPinvExampleTensor.mode3Prod M).frontalSlice i)ᵀ *
        (boundedPinvExampleTensor.mode3Prod M).frontalSlice i =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hrow := row_sum_sq_eq_one_of_mem_orthogonalGroup hM i
  rw [frontalSlice_mode3Prod_boundedPinvExampleTensor]
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 2 * hrow
  · ring
  · ring
  · linear_combination 2 * hrow

private lemma isFullSVD_frontalSlice_mode3Prod_boundedPinvExampleTensor
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    (Matrix.FullSVD.mk
      ((Real.sqrt 2)⁻¹ • (boundedPinvExampleTensor.mode3Prod M).frontalSlice i)
      (fun _ ↦ Real.sqrt 2) 1).IsFullSVD
      ((boundedPinvExampleTensor.mode3Prod M).frontalSlice i) := by
  let Z := (boundedPinvExampleTensor.mode3Prod M).frontalSlice i
  have hgram : Zᵀ * Z = (2 : ℝ) • 1 :=
    transpose_mul_self_frontalSlice_mode3Prod_boundedPinvExampleTensor hM i
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hU_orth : (Real.sqrt 2)⁻¹ • Z ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hgram, smul_smul]
    have hcoeff : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num)]
    rw [hcoeff, one_smul]
  rw [Matrix.FullSVD.isFullSVD_iff]
  refine ⟨hU_orth, Submonoid.one_mem _, fun _ ↦ Real.sqrt_nonneg 2, antitone_const, ?_⟩
  have hsigma : (Matrix.FullSVD.mk ((Real.sqrt 2)⁻¹ • Z) (fun _ ↦ Real.sqrt 2) 1).sigmaMatrix =
      Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.FullSVD.sigmaMatrix_apply]
  rw [Matrix.FullSVD.eval_def, hsigma, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]

/-- For every `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ` and `i, j : Fin 2`, every singular value of
each transformed frontal slice of `boundedPinvExampleTensor` equals `√2`. -/
theorem singularValues_frontalSlice_mode3Prod_boundedPinvExampleTensor
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i j : Fin 2) :
    ((boundedPinvExampleTensor.mode3Prod M).frontalSlice i).toEuclideanLin.singularValues j =
      Real.sqrt 2 :=
  ((isFullSVD_frontalSlice_mode3Prod_boundedPinvExampleTensor hM i).singularValues_eq
    (Fin.cast (by decide) j)).symm

/-- For every `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`, `boundedPinvExampleTensor.starMOpNorm M = √2`.
-/
theorem starMOpNorm_boundedPinvExampleTensor {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    boundedPinvExampleTensor.starMOpNorm M = Real.sqrt 2 := by
  rw [starMOpNorm_eq_sup_singularValues_zero boundedPinvExampleTensor M (by decide)]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · exact (singularValues_frontalSlice_mode3Prod_boundedPinvExampleTensor hM i 0).le
  · exact (singularValues_frontalSlice_mode3Prod_boundedPinvExampleTensor hM 0 0).symm.le.trans
      (Finset.le_sup'
        (fun l : Fin 2 ↦
          ((boundedPinvExampleTensor.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues 0)
        (Finset.mem_univ 0))

/-- For every `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`, the `⋆_M`-pseudoinverse operator norm of
`boundedPinvExampleTensor` equals `(√2)⁻¹`, independent of `M`. -/
theorem starMOpNorm_starMPinv_boundedPinvExampleTensor {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    (boundedPinvExampleTensor.starMPinv M).starMOpNorm M = (Real.sqrt 2)⁻¹ := by
  have hdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hM)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [starMOpNorm_starMPinv_eq_sup_inv_singularValues boundedPinvExampleTensor hdet]
  have hconst : (fun q : Fin 2 × Fin (min 2 2) ↦
      let σ :=
        ((boundedPinvExampleTensor.mode3Prod M).frontalSlice q.1).toEuclideanLin.singularValues q.2
      Real.toNNReal (if 0 < σ then σ⁻¹ else 0)) =
      fun _ ↦ Real.toNNReal ((Real.sqrt 2)⁻¹) := by
    ext ⟨i, j⟩
    have hσ := singularValues_frontalSlice_mode3Prod_boundedPinvExampleTensor hM i
      (Fin.cast (by decide) j)
    have hj : (j : ℕ) = (Fin.cast (by decide : min 2 2 = 2) j : ℕ) := rfl
    dsimp only; rw [hj, hσ]; simp only [hpos, ↓reduceIte]
  have hne : (Finset.univ : Finset (Fin 2 × Fin (min 2 2))).Nonempty :=
    ⟨((0 : Fin 2), ⟨0, by decide⟩), Finset.mem_univ _⟩
  rw [hconst, Finset.sup_const hne, Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le)]

/-- `boundedPinvExampleTensor` has uniformly bounded `⋆_M`-pseudoinverse operator norm across all
`M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem exists_bound_starMOpNorm_starMPinv_boundedPinvExampleTensor :
    ∃ C > 0, ∀ M ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      (boundedPinvExampleTensor.starMPinv M).starMOpNorm M ≤ C :=
  ⟨(Real.sqrt 2)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)), fun _ hM ↦
    (starMOpNorm_starMPinv_boundedPinvExampleTensor hM).le⟩

end Papers.arxiv_2406_06942
