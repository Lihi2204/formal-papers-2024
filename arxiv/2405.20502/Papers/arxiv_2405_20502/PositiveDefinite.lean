module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2405_20502.Hyperrectangles
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Positive Definite Matrix Spectral, Square-Root, and Block Estimates

This module formalizes Section II-A (positive definite matrices, continuous-functional-calculus
square roots, and Lemma 1, together with the Appendix proof of Lemma 1) and the $6 \times 6$
block-matrix positive-definiteness criteria used in Section VI of Mohamed Serry, Haocheng Chang,
and Jun Liu, *"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees"*,
arXiv:2405.20502v1, under standard Lean axioms.

## Main declarations

- **Positive definite matrices (Section II-A, Lemma 1)**: `minEigenvalue`, `maxEigenvalue`,
  `posDef_iff_isSymm_and_minEigenvalue_pos`, `l2_opNorm_eq_sqrt_maxEigenvalue`,
  `posDefSqrt`, `posDefInvSqrt`, `dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq`,
  `minEigenvalue_mul_sq_le_dotProduct_and_le_maxEigenvalue`,
  `minEigenvalue_conj_mul_posDefSqrt_sq_le`,
  `euclideanNorm_mulVec_le_l2_opNorm_mul_posDefInvSqrt`,
  `l2_opNorm_posDefInvSqrt_le`.
- **Block matrices on `Fin 6`**: `stackVec6`, `blockMat6`, `blockRow3x6`,
  `posDef_blockMat6_scalar`, `posDef_blockMat6_posDef_right`, `posDef_blockMat6_inv_left`.

## Source correspondence

- Section II-A (lines 239–250) and Appendix (lines 1348–1359): positive definite matrices and
  `\label{Lem:EstimatesPSD}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_20502

open Matrix Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

public section

/-! ### 1. Positive Definite Matrices and Spectral Estimates (Section II-A, Lemma 1) -/

section PositiveDefiniteMatrices

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Minimum eigenvalue $\underline{\lambda}(A)$ of a real symmetric matrix $A \in \mathcal{S}^n$
(returning $0$ if $A$ is not symmetric). -/
noncomputable def minEigenvalue [Nonempty n] (A : Matrix n n ℝ) : ℝ :=
  if hA : A.IsHermitian then Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues else 0

theorem minEigenvalue_def [Nonempty n] (A : Matrix n n ℝ) :
    minEigenvalue A =
      if hA : A.IsHermitian then Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues
      else 0 := by rfl

/-- Maximum eigenvalue $\overline{\lambda}(A)$ of a real symmetric matrix $A \in \mathcal{S}^n$
(returning $0$ if $A$ is not symmetric). -/
noncomputable def maxEigenvalue [Nonempty n] (A : Matrix n n ℝ) : ℝ :=
  if hA : A.IsHermitian then Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues else 0

theorem maxEigenvalue_def [Nonempty n] (A : Matrix n n ℝ) :
    maxEigenvalue A =
      if hA : A.IsHermitian then Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues
      else 0 := by rfl

theorem minEigenvalue_of_isSymm [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    minEigenvalue A =
      Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  simp only [minEigenvalue_def, hH, ↓reduceDIte]

theorem maxEigenvalue_of_isSymm [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    maxEigenvalue A =
      Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  simp only [maxEigenvalue_def, hH, ↓reduceDIte]

theorem minEigenvalue_le_eigenvalues [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    minEigenvalue A ≤ hA.eigenvalues i := by
  rw [minEigenvalue_def]; simp only [hA, ↓reduceDIte]
  exact Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

theorem eigenvalues_le_maxEigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ maxEigenvalue A := by
  rw [maxEigenvalue_def]; simp only [hA, ↓reduceDIte]
  exact Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

theorem minEigenvalue_le_maxEigenvalue [Nonempty n] (A : Matrix n n ℝ) :
    minEigenvalue A ≤ maxEigenvalue A := by
  rw [minEigenvalue_def, maxEigenvalue_def]
  split_ifs with hA
  · exact (Finset.inf'_le hA.eigenvalues (Finset.mem_univ (Classical.arbitrary n))).trans
      (Finset.le_sup' hA.eigenvalues (Finset.mem_univ (Classical.arbitrary n)))
  · exact le_rfl

/-- Spectral characterization of $\mathcal{S}_{++}^n$: a real matrix $A$ is symmetric positive
definite if and only if $A$ is symmetric and $\underline{\lambda}(A) > 0$. -/
theorem posDef_iff_isSymm_and_minEigenvalue_pos [Nonempty n] {A : Matrix n n ℝ} :
    A.PosDef ↔ A.IsSymm ∧ 0 < minEigenvalue A := by
  refine ⟨fun hA ↦ ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, ?_⟩,
    fun ⟨hSymm, hmin⟩ ↦ ?_⟩
  · have hH : A.IsHermitian := hA.isHermitian
    rw [minEigenvalue_def]; simp only [hH, ↓reduceDIte, Finset.lt_inf'_iff]
    intro i _; exact hA.eigenvalues_pos i
  · have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
    rw [hH.posDef_iff_eigenvalues_pos]
    rw [minEigenvalue_def] at hmin; simp only [hH, ↓reduceDIte, Finset.lt_inf'_iff] at hmin
    intro i; exact hmin i (Finset.mem_univ i)

theorem minEigenvalue_pos_of_posDef [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    0 < minEigenvalue A := (posDef_iff_isSymm_and_minEigenvalue_pos.mp hA).2

theorem maxEigenvalue_pos_of_posDef [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    0 < maxEigenvalue A :=
  (minEigenvalue_pos_of_posDef hA).trans_le (minEigenvalue_le_maxEigenvalue A)

/-- The matrix norm induced by the Euclidean norm satisfies
$\|A\| = \sqrt{\overline{\lambda}(A^\intercal A)}$. -/
theorem l2_opNorm_eq_sqrt_maxEigenvalue [Nonempty n] (A : Matrix m n ℝ) :
    ‖A‖ = Real.sqrt (maxEigenvalue (Aᵀ * A)) := by
  let hG : (Aᵀ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hsq : ‖A‖ ^ 2 = maxEigenvalue (Aᵀ * A) := by
    rw [Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A, maxEigenvalue_def]
    simp only [hG, ↓reduceDIte]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    apply le_antisymm
    · have hi : hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          hG.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      change hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ _
      rw [hi]; exact Finset.le_sup' hG.eigenvalues (Finset.mem_univ _)
    · exact Finset.sup'_le _ _ fun i _ ↦ hG.eigenvalues₀_antitone (Fin.zero_le (e.symm i))
  rw [← hsq, Real.sqrt_sq (norm_nonneg A)]

/-- The Euclidean norm of $A x$ is bounded by $\|A\| \|x\|$. -/
theorem euclideanNorm_mulVec_le_l2_opNorm (A : Matrix m n ℝ) (x : n → ℝ) :
    euclideanNorm (A *ᵥ x) ≤ ‖A‖ * euclideanNorm x := by
  rw [euclideanNorm_def, euclideanNorm_def]
  exact A.l2_opNorm_mulVec (WithLp.toLp 2 x)

/-- Criterion to bound $\|A\| \le C$ via $\|A x\| \le C \|x\|$ for all $x \in \mathbb{R}^n$. -/
theorem l2_opNorm_le_of_forall_euclideanNorm_le {A : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → ℝ, euclideanNorm (A *ᵥ x) ≤ C * euclideanNorm x) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hx := h x.ofLp
  rw [euclideanNorm_def, euclideanNorm_def] at hx
  exact hx

/-- The symmetric positive definite matrix square root $A^{1/2}$ via `CFC.sqrt`. -/
noncomputable def posDefSqrt (A : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt A
theorem posDefSqrt_def (A : Matrix n n ℝ) : posDefSqrt A = CFC.sqrt A := by rfl

/-- The inverse matrix square root $A^{-1/2} = (A^{1/2})^{-1}$. -/
noncomputable def posDefInvSqrt (A : Matrix n n ℝ) : Matrix n n ℝ := (CFC.sqrt A)⁻¹
theorem posDefInvSqrt_def (A : Matrix n n ℝ) : posDefInvSqrt A = (CFC.sqrt A)⁻¹ := by rfl

theorem posDefSqrt_posSemidef (A : Matrix n n ℝ) : (posDefSqrt A).PosSemidef :=
  (CFC.sqrt_nonneg A).posSemidef

theorem posDefSqrt_isSymm (A : Matrix n n ℝ) : (posDefSqrt A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDefSqrt_posSemidef A).isHermitian

theorem posDefSqrt_mul_self {A : Matrix n n ℝ} (hA : A.PosDef) :
    posDefSqrt A * posDefSqrt A = A := by
  have hA_nonneg : 0 ≤ A := hA.posSemidef.nonneg
  exact CFC.sqrt_mul_sqrt_self A

theorem posDefSqrt_isUnit {A : Matrix n n ℝ} (hA : A.PosDef) :
    IsUnit (posDefSqrt A) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : IsUnit (posDefSqrt A * posDefSqrt A).det := by
    rw [posDefSqrt_mul_self hA, ← Matrix.isUnit_iff_isUnit_det]; exact hA.isUnit
  rw [Matrix.det_mul, IsUnit.mul_iff] at hdet; exact hdet.1

theorem posDefSqrt_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : (posDefSqrt A).PosDef :=
  (posDefSqrt_posSemidef A).posDef_iff_isUnit.mpr (posDefSqrt_isUnit hA)

theorem posDefInvSqrt_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : (posDefInvSqrt A).PosDef :=
  (posDefSqrt_posDef hA).inv

theorem posDefInvSqrt_isSymm {A : Matrix n n ℝ} (hA : A.PosDef) : (posDefInvSqrt A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDefInvSqrt_posDef hA).isHermitian

theorem posDefSqrt_mul_posDefInvSqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    posDefSqrt A * posDefInvSqrt A = 1 :=
  Matrix.mul_nonsing_inv (posDefSqrt A)
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDefSqrt_isUnit hA))

theorem posDefInvSqrt_mul_posDefSqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    posDefInvSqrt A * posDefSqrt A = 1 :=
  Matrix.nonsing_inv_mul (posDefSqrt A)
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDefSqrt_isUnit hA))

theorem posDefInvSqrt_mul_self {A : Matrix n n ℝ} (hA : A.PosDef) :
    posDefInvSqrt A * posDefInvSqrt A = A⁻¹ := by
  have hmul : (posDefInvSqrt A * posDefInvSqrt A) * A = 1 := by
    calc (posDefInvSqrt A * posDefInvSqrt A) * A
        = (posDefInvSqrt A * posDefInvSqrt A) * (posDefSqrt A * posDefSqrt A) := by
          rw [posDefSqrt_mul_self hA]
      _ = posDefInvSqrt A * (posDefInvSqrt A * posDefSqrt A) * posDefSqrt A := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [posDefInvSqrt_mul_posDefSqrt hA, mul_one, posDefInvSqrt_mul_posDefSqrt hA]
  exact (Matrix.inv_eq_left_inv hmul).symm

theorem posDefInvSqrt_eq_posDefSqrt_inv {A : Matrix n n ℝ} (hA : A.PosDef) :
    posDefInvSqrt A = posDefSqrt A⁻¹ := hA.posSemidef.inv_sqrt

/-- For $A \in \mathcal{S}_{++}^n$ and $x \in \mathbb{R}^n$, $x^\intercal A x = \|A^{1/2} x\|^2$. -/
theorem dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq {A : Matrix n n ℝ} (hA : A.PosDef)
    (x : n → ℝ) : x ⬝ᵥ (A *ᵥ x) = euclideanNorm (posDefSqrt A *ᵥ x) ^ 2 := by
  calc x ⬝ᵥ (A *ᵥ x)
      = x ⬝ᵥ ((posDefSqrt A * posDefSqrt A) *ᵥ x) := by rw [posDefSqrt_mul_self hA]
    _ = x ⬝ᵥ ((posDefSqrt A)ᵀ *ᵥ (posDefSqrt A *ᵥ x)) := by
        rw [← Matrix.mulVec_mulVec, (posDefSqrt_isSymm A).eq]
    _ = (posDefSqrt A *ᵥ x) ⬝ᵥ (posDefSqrt A *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = euclideanNorm (posDefSqrt A *ᵥ x) ^ 2 := (euclideanNorm_sq _).symm

/-- For $M, W \in \mathcal{S}_{++}^n$, $M^{-1/2} W M^{-1/2} \in \mathcal{S}_{++}^n$. -/
theorem posDefInvSqrt_conj_posDef {M W : Matrix n n ℝ} (hM : M.PosDef) (hW : W.PosDef) :
    (posDefInvSqrt M * W * posDefInvSqrt M).PosDef := by
  have hU : IsUnit (posDefInvSqrt M) := (posDefInvSqrt_posDef hM).isUnit
  have hstar : star (posDefInvSqrt M) = posDefInvSqrt M := (posDefInvSqrt_posDef hM).isHermitian.eq
  simpa only [hstar] using (hU.posDef_star_left_conjugate_iff (x := W)).mpr hW

private lemma spectral_quadratic_form_eq {M : Matrix n n ℝ} (hM : M.IsHermitian) (x : n → ℝ) :
    let U : Matrix n n ℝ := hM.eigenvectorUnitary
    let y : n → ℝ := Uᵀ *ᵥ x
    x ⬝ᵥ (M *ᵥ x) = ∑ i, hM.eigenvalues i * y i ^ 2 ∧
      euclideanNorm x ^ 2 = ∑ i, y i ^ 2 := by
  intro U y
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hM.spectral_theorem
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    change y ⬝ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hy : euclideanNorm y = euclideanNorm x :=
      euclideanNorm_mulVec_of_mem_orthogonalGroup (Unitary.star_mem hM.eigenvectorUnitary.2) x
    rw [← hy, euclideanNorm_sq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lower Rayleigh–Ritz bound: $\underline{\lambda}(M) \|x\|^2 \le x^\intercal M x$ for any real
symmetric matrix $M$. -/
theorem minEigenvalue_mul_sq_le_dotProduct [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x : n → ℝ) : minEigenvalue M * euclideanNorm x ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  obtain ⟨hq, hnorm⟩ := spectral_quadratic_form_eq hH x
  rw [hq, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hH i) (sq_nonneg _)

/-- Upper Rayleigh–Ritz bound: $x^\intercal M x \le \overline{\lambda}(M) \|x\|^2$ for any real
symmetric matrix $M$. -/
theorem dotProduct_le_maxEigenvalue_mul_sq [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x : n → ℝ) : x ⬝ᵥ (M *ᵥ x) ≤ maxEigenvalue M * euclideanNorm x ^ 2 := by
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  obtain ⟨hq, hnorm⟩ := spectral_quadratic_form_eq hH x
  rw [hq, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_maxEigenvalue hH i) (sq_nonneg _)

/-- Two-sided Rayleigh–Ritz eigenvalue estimate for $M \in \mathcal{S}_{++}^n$
(Section II-A, Lemma 1(a)):
$\underline{\lambda}(M) \|x\|^2 \le x^\intercal M x \le \overline{\lambda}(M) \|x\|^2$. -/
theorem minEigenvalue_mul_sq_le_dotProduct_and_le_maxEigenvalue [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.PosDef) (x : n → ℝ) :
    minEigenvalue M * euclideanNorm x ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) ∧
      x ⬝ᵥ (M *ᵥ x) ≤ maxEigenvalue M * euclideanNorm x ^ 2 :=
  ⟨minEigenvalue_mul_sq_le_dotProduct (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) x,
    dotProduct_le_maxEigenvalue_mul_sq (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) x⟩

/-- Weighted positive-definite comparison estimate (Section II-A, Lemma 1(b)):
$\underline{\lambda}(M^{-1/2} W M^{-1/2}) \|M^{1/2} x\|^2 \le \|W^{1/2} x\|^2$. -/
theorem minEigenvalue_conj_mul_posDefSqrt_sq_le [Nonempty n] {M W : Matrix n n ℝ}
    (hM : M.PosDef) (hW : W.PosDef) (x : n → ℝ) :
    minEigenvalue (posDefInvSqrt M * W * posDefInvSqrt M) *
      euclideanNorm (posDefSqrt M *ᵥ x) ^ 2 ≤ euclideanNorm (posDefSqrt W *ᵥ x) ^ 2 := by
  have hconj := posDefInvSqrt_conj_posDef hM hW
  have h1 := minEigenvalue_mul_sq_le_dotProduct
    (Matrix.isHermitian_iff_isSymm.mp hconj.isHermitian) (posDefSqrt M *ᵥ x)
  have hmat : posDefSqrt M * (posDefInvSqrt M * W * posDefInvSqrt M * posDefSqrt M) = W := by
    calc posDefSqrt M * (posDefInvSqrt M * W * posDefInvSqrt M * posDefSqrt M)
        = (posDefSqrt M * posDefInvSqrt M) * W * (posDefInvSqrt M * posDefSqrt M) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * W * 1 := by
          rw [posDefSqrt_mul_posDefInvSqrt hM, posDefInvSqrt_mul_posDefSqrt hM]
      _ = W := by rw [one_mul, mul_one]
  have h2 : (posDefSqrt M *ᵥ x) ⬝ᵥ
      ((posDefInvSqrt M * W * posDefInvSqrt M) *ᵥ (posDefSqrt M *ᵥ x)) =
      euclideanNorm (posDefSqrt W *ᵥ x) ^ 2 := by
    calc (posDefSqrt M *ᵥ x) ⬝ᵥ ((posDefInvSqrt M * W * posDefInvSqrt M) *ᵥ (posDefSqrt M *ᵥ x))
        = (posDefSqrt M *ᵥ x) ⬝ᵥ ((posDefInvSqrt M * W * posDefInvSqrt M * posDefSqrt M) *ᵥ x) := by
          rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (W *ᵥ x) := by
          rw [← Matrix.vecMul_transpose (posDefSqrt M) x, ← Matrix.dotProduct_mulVec,
            (posDefSqrt_isSymm M).eq, Matrix.mulVec_mulVec, hmat]
      _ = euclideanNorm (posDefSqrt W *ᵥ x) ^ 2 :=
          dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hW x
  rwa [h2] at h1

/-- Weighted operator-norm estimate (Section II-A, Lemma 1(c)):
$\|A x\| \le \|A M^{-1/2}\| \|M^{1/2} x\|$. -/
theorem euclideanNorm_mulVec_le_l2_opNorm_mul_posDefInvSqrt {M : Matrix n n ℝ}
    (hM : M.PosDef) (A : Matrix m n ℝ) (x : n → ℝ) :
    euclideanNorm (A *ᵥ x) ≤ ‖A * posDefInvSqrt M‖ * euclideanNorm (posDefSqrt M *ᵥ x) := by
  have hAx : A *ᵥ x = (A * posDefInvSqrt M) *ᵥ (posDefSqrt M *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, posDefInvSqrt_mul_posDefSqrt hM, Matrix.mul_one]
  rw [hAx]
  exact euclideanNorm_mulVec_le_l2_opNorm (A * posDefInvSqrt M) (posDefSqrt M *ᵥ x)

/-- Inverse square-root vector bound:
$\|M^{-1/2} x\| \le \frac{1}{\sqrt{\underline{\lambda}(M)}} \|x\|$ for
$M \in \mathcal{S}_{++}^n$. -/
theorem euclideanNorm_posDefInvSqrt_mulVec_le [Nonempty n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (x : n → ℝ) :
    euclideanNorm (posDefInvSqrt M *ᵥ x) ≤
      (1 / Real.sqrt (minEigenvalue M)) * euclideanNorm x := by
  set y : n → ℝ := posDefInvSqrt M *ᵥ x
  have hxy : posDefSqrt M *ᵥ y = x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mulVec]
  have hlam : 0 < minEigenvalue M := minEigenvalue_pos_of_posDef hM
  have hray := (minEigenvalue_mul_sq_le_dotProduct_and_le_maxEigenvalue hM y).1
  rw [dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM y, hxy] at hray
  have hsq : euclideanNorm y ^ 2 ≤ ((1 / Real.sqrt (minEigenvalue M)) * euclideanNorm x) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hlam.le]
    exact (le_inv_mul_iff₀ hlam).mpr hray
  have hnonneg : 0 ≤ (1 / Real.sqrt (minEigenvalue M)) * euclideanNorm x :=
    mul_nonneg (by positivity) (euclideanNorm_nonneg x)
  rwa [← Real.sqrt_sq (euclideanNorm_nonneg y), ← Real.sqrt_sq hnonneg,
    Real.sqrt_le_sqrt_iff (sq_nonneg _)]

/-- Operator norm bound $\|M^{-1/2}\| \le 1 / \sqrt{\underline{\lambda}(M)}$ for
$M \in \mathcal{S}_{++}^n$. -/
theorem l2_opNorm_posDefInvSqrt_le [Nonempty n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    ‖posDefInvSqrt M‖ ≤ 1 / Real.sqrt (minEigenvalue M) := by
  have hlam : 0 < minEigenvalue M := minEigenvalue_pos_of_posDef hM
  exact l2_opNorm_le_of_forall_euclideanNorm_le (by positivity)
    (euclideanNorm_posDefInvSqrt_mulVec_le hM)

end PositiveDefiniteMatrices

/-! ### 2. Block-Matrix Carriers on $\mathbb{R}^6$ (`Fin 6`) -/

section BlockMatrix6

/-- Stacked vector $\begin{pmatrix} u \\ w \end{pmatrix} \in \mathbb{R}^6$ of
$u, w \in \mathbb{R}^3$. -/
def stackVec6 (u w : Fin 3 → ℝ) : Fin 6 → ℝ :=
  Sum.elim u w ∘ (@finSumFinEquiv 3 3).symm

theorem stackVec6_def (u w : Fin 3 → ℝ) :
    stackVec6 u w = Sum.elim u w ∘ (@finSumFinEquiv 3 3).symm := by rfl

@[simp] theorem stackVec6_zero : stackVec6 0 0 = 0 := by
  ext i; simp [stackVec6_def]

theorem stackVec6_eq_zero_iff {u w : Fin 3 → ℝ} :
    stackVec6 u w = 0 ↔ u = 0 ∧ w = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := congrFun h (@finSumFinEquiv 3 3 (Sum.inl i))
      simpa [stackVec6_def] using hi
    · have hi := congrFun h (@finSumFinEquiv 3 3 (Sum.inr i))
      simpa [stackVec6_def] using hi
  · rintro ⟨rfl, rfl⟩; exact stackVec6_zero

theorem any_vec6_eq_stackVec6 (z : Fin 6 → ℝ) :
    z = stackVec6 (fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inl i)))
      (fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inr i))) := by
  ext k
  obtain ⟨s, rfl⟩ := (@finSumFinEquiv 3 3).surjective k
  cases s <;> simp [stackVec6_def]

/-- $6 \times 6$ block matrix $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ in
$\mathbb{R}^{6 \times 6}$ from $3 \times 3$ blocks $A, B, C, D$. -/
def blockMat6 (A B C D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (Matrix.fromBlocks A B C D).submatrix (@finSumFinEquiv 3 3).symm (@finSumFinEquiv 3 3).symm

theorem blockMat6_def (A B C D : Matrix (Fin 3) (Fin 3) ℝ) :
    blockMat6 A B C D =
      (Matrix.fromBlocks A B C D).submatrix
        (@finSumFinEquiv 3 3).symm (@finSumFinEquiv 3 3).symm := by rfl

/-- $3 \times 6$ horizontal block matrix $[A, B] \in \mathbb{R}^{3 \times 6}$. -/
def blockRow3x6 (A B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match (@finSumFinEquiv 3 3).symm j with
    | Sum.inl k => A i k
    | Sum.inr k => B i k

theorem blockRow3x6_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    blockRow3x6 A B = Matrix.of fun i j ↦ match (@finSumFinEquiv 3 3).symm j with
      | Sum.inl k => A i k
      | Sum.inr k => B i k := by rfl

@[simp] theorem blockRow3x6_mulVec_stackVec6 (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (u w : Fin 3 → ℝ) :
    blockRow3x6 A B *ᵥ stackVec6 u w = A *ᵥ u + B *ᵥ w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, blockRow3x6_def, Matrix.of_apply, stackVec6_def,
    Function.comp_apply, Pi.add_apply]
  rw [← (@finSumFinEquiv 3 3).sum_comp]
  simp [Fintype.sum_sum_type]

@[simp] theorem dotProduct_blockMat6_stackVec6 (A B C D : Matrix (Fin 3) (Fin 3) ℝ)
    (u w : Fin 3 → ℝ) :
    stackVec6 u w ⬝ᵥ (blockMat6 A B C D *ᵥ stackVec6 u w) =
      u ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (B *ᵥ w) + w ⬝ᵥ (C *ᵥ u) + w ⬝ᵥ (D *ᵥ w) := by
  conv_lhs =>
    simp only [dotProduct, Matrix.mulVec, blockMat6_def, Matrix.submatrix_apply, stackVec6_def,
      Function.comp_apply]
    rw [← (@finSumFinEquiv 3 3).sum_comp]
    simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
  have h1 : ∀ i, (∑ j : Fin 6,
      (Matrix.fromBlocks A B C D) (Sum.inl i) ((@finSumFinEquiv 3 3).symm j) *
        Sum.elim u w ((@finSumFinEquiv 3 3).symm j)) = (A *ᵥ u) i + (B *ᵥ w) i := by
    intro i; rw [← (@finSumFinEquiv 3 3).sum_comp]
    simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  have h2 : ∀ i, (∑ j : Fin 6,
      (Matrix.fromBlocks A B C D) (Sum.inr i) ((@finSumFinEquiv 3 3).symm j) *
        Sum.elim u w ((@finSumFinEquiv 3 3).symm j)) = (C *ᵥ u) i + (D *ᵥ w) i := by
    intro i; rw [← (@finSumFinEquiv 3 3).sum_comp]
    simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2, mul_add, Finset.sum_add_distrib]
  simp only [dotProduct]
  ring

@[simp] theorem dotProduct_stackVec6 (u₁ w₁ u₂ w₂ : Fin 3 → ℝ) :
    stackVec6 u₁ w₁ ⬝ᵥ stackVec6 u₂ w₂ = u₁ ⬝ᵥ u₂ + w₁ ⬝ᵥ w₂ := by
  simp only [dotProduct, stackVec6_def, Function.comp_apply]
  rw [← (@finSumFinEquiv 3 3).sum_comp]
  simp [Fintype.sum_sum_type]

theorem euclideanNorm_stackVec6_sq (u w : Fin 3 → ℝ) :
    euclideanNorm (stackVec6 u w) ^ 2 = euclideanNorm u ^ 2 + euclideanNorm w ^ 2 := by
  simp only [euclideanNorm_sq, dotProduct_stackVec6]

theorem isSymm_blockMat6 {A B C D : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hBC : Bᵀ = C) (hD : D.IsSymm) :
    (blockMat6 A B C D).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, blockMat6_def, Matrix.submatrix_apply]
  exact congrFun₂ (Matrix.IsSymm.fromBlocks hA hBC hD)
    ((@finSumFinEquiv 3 3).symm i) ((@finSumFinEquiv 3 3).symm j)

private lemma quadratic_2x2_pos {a b d x y : ℝ} (ha : 0 < a) (hdisc : b ^ 2 < a * d)
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 - 2 * b * x * y + d * y ^ 2 := by
  have hident : a * (a * x ^ 2 - 2 * b * x * y + d * y ^ 2) =
      (a * x - b * y) ^ 2 + (a * d - b ^ 2) * y ^ 2 := by ring
  have hpos : 0 < (a * x - b * y) ^ 2 + (a * d - b ^ 2) * y ^ 2 := by
    by_cases hy : y = 0
    · subst hy
      rcases hxy with hx | hy0
      · simp only [mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
      · exact (hy0 rfl).elim
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hdisc) (sq_pos_of_ne_zero hy))
  nlinarith

private lemma neg_two_abs_mul_le_two_mul_dotProduct (b : ℝ) (u w : Fin 3 → ℝ) :
    -(2 * |b| * euclideanNorm u * euclideanNorm w) ≤ 2 * (b * (u ⬝ᵥ w)) := by
  have hcs := abs_dotProduct_le_euclideanNorm_mul_euclideanNorm u w
  have h1 : -(|b| * |u ⬝ᵥ w|) ≤ b * (u ⬝ᵥ w) := by
    simpa only [abs_mul] using neg_abs_le (b * (u ⬝ᵥ w))
  have h2 : |b| * |u ⬝ᵥ w| ≤ |b| * (euclideanNorm u * euclideanNorm w) :=
    mul_le_mul_of_nonneg_left hcs (abs_nonneg b)
  have h3 : 2 * (|b| * (euclideanNorm u * euclideanNorm w)) =
      2 * |b| * euclideanNorm u * euclideanNorm w := by ring
  linarith

private lemma posDef_blockMat6_of_forall_stackVec6 {A B C D : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hBC : Bᵀ = C) (hD : D.IsSymm)
    (hpos : ∀ u w : Fin 3 → ℝ, (u ≠ 0 ∨ w ≠ 0) →
      0 < u ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (B *ᵥ w) + w ⬝ᵥ (C *ᵥ u) + w ⬝ᵥ (D *ᵥ w)) :
    (blockMat6 A B C D).PosDef := by
  have hsymm : (blockMat6 A B C D).IsSymm := isSymm_blockMat6 hA hBC hD
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun z hz ↦ ?_⟩
  rw [any_vec6_eq_stackVec6 z] at hz ⊢
  set u : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inl i))
  set w : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inr i))
  have huw : u ≠ 0 ∨ w ≠ 0 := by
    by_contra! h0; exact hz (stackVec6_eq_zero_iff.mpr h0)
  simpa only [star_trivial, dotProduct_blockMat6_stackVec6] using hpos u w huw

/-- Positive definiteness of a symmetric scalar-block $6 \times 6$ matrix
$\begin{pmatrix} a I_3 & b I_3 \\ b I_3 & d I_3 \end{pmatrix}$ when $a > 0$ and $b^2 < a d$. -/
theorem posDef_blockMat6_scalar {a b d : ℝ} (ha : 0 < a) (hdisc : b ^ 2 < a * d) :
    (blockMat6 (a • 1) (b • 1) (b • 1) (d • 1)).PosDef := by
  refine posDef_blockMat6_of_forall_stackVec6
    (by simp [Matrix.IsSymm]) (by simp) (by simp [Matrix.IsSymm]) fun u w huw ↦ ?_
  have hne : euclideanNorm u ≠ 0 ∨ euclideanNorm w ≠ 0 :=
    huw.imp (fun h ↦ (euclideanNorm_pos_iff.mpr h).ne') (fun h ↦ (euclideanNorm_pos_iff.mpr h).ne')
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← euclideanNorm_sq, dotProduct_comm w u]
  have hdisc_abs : |b| ^ 2 < a * d := by rwa [sq_abs]
  linarith [neg_two_abs_mul_le_two_mul_dotProduct b u w, quadratic_2x2_pos ha hdisc_abs hne]

/-- Positive definiteness of $\begin{pmatrix} a I_3 & b I_3 \\ b I_3 & D \end{pmatrix}$ when
$D \in \mathcal{S}_{++}^3$, $a > 0$, and $b^2 < a \underline{\lambda}(D)$. -/
theorem posDef_blockMat6_posDef_right {a b : ℝ} {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : D.PosDef) (ha : 0 < a) (hdisc : b ^ 2 < a * minEigenvalue D) :
    (blockMat6 (a • 1) (b • 1) (b • 1) D).PosDef := by
  have hDsymm : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  refine posDef_blockMat6_of_forall_stackVec6
    (by simp [Matrix.IsSymm]) (by simp) hDsymm fun u w huw ↦ ?_
  have hne : euclideanNorm u ≠ 0 ∨ euclideanNorm w ≠ 0 :=
    huw.imp (fun h ↦ (euclideanNorm_pos_iff.mpr h).ne') (fun h ↦ (euclideanNorm_pos_iff.mpr h).ne')
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← euclideanNorm_sq, dotProduct_comm w u]
  have hdisc_abs : |b| ^ 2 < a * minEigenvalue D := by rwa [sq_abs]
  linarith [minEigenvalue_mul_sq_le_dotProduct hDsymm w,
    neg_two_abs_mul_le_two_mul_dotProduct b u w, quadratic_2x2_pos ha hdisc_abs hne]

/-- Positive definiteness of $\begin{pmatrix} a J^{-1} & b J^{-1} \\ b J^{-1} & d I_3 \end{pmatrix}$
when $J \in \mathcal{S}_{++}^3$, $a > 0$, and $b^2 < a d \underline{\lambda}(J)$. -/
theorem posDef_blockMat6_inv_left {a b d : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.PosDef) (ha : 0 < a) (hdisc : b ^ 2 < a * d * minEigenvalue J) :
    (blockMat6 (a • J⁻¹) (b • J⁻¹) (b • J⁻¹) (d • 1)).PosDef := by
  have hJinv_symm : J⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJ.inv.isHermitian
  refine posDef_blockMat6_of_forall_stackVec6
    (by simp [Matrix.IsSymm, hJinv_symm.eq]) (by simp [hJinv_symm.eq])
    (by simp [Matrix.IsSymm]) fun u w huw ↦ ?_
  set y : Fin 3 → ℝ := posDefInvSqrt J *ᵥ u
  have hy_eq : u = posDefSqrt J *ᵥ y := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, posDefSqrt_mul_posDefInvSqrt hJ, Matrix.one_mulVec]
  have hyw : y ≠ 0 ∨ w ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨hy0, hw0⟩
    have hu0 : u = 0 := by rw [hy_eq, hy0, Matrix.mulVec_zero]
    exact huw.elim (· hu0) (· hw0)
  have hne : euclideanNorm y ≠ 0 ∨ euclideanNorm w ≠ 0 :=
    hyw.imp (fun h ↦ (euclideanNorm_pos_iff.mpr h).ne') (fun h ↦ (euclideanNorm_pos_iff.mpr h).ne')
  have hJinv_eq : J⁻¹ = posDefInvSqrt J * posDefInvSqrt J := (posDefInvSqrt_mul_self hJ).symm
  have hterm1 : u ⬝ᵥ (J⁻¹ *ᵥ u) = euclideanNorm y ^ 2 := by
    rw [hJinv_eq, ← Matrix.mulVec_mulVec]
    nth_rw 1 [← (posDefInvSqrt_isSymm hJ).eq]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← euclideanNorm_sq]
  have hterm2 : u ⬝ᵥ (J⁻¹ *ᵥ w) = y ⬝ᵥ (posDefInvSqrt J *ᵥ w) := by
    rw [hJinv_eq, ← Matrix.mulVec_mulVec]
    nth_rw 1 [← (posDefInvSqrt_isSymm hJ).eq]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hterm3 : w ⬝ᵥ (J⁻¹ *ᵥ u) = y ⬝ᵥ (posDefInvSqrt J *ᵥ w) := by
    calc w ⬝ᵥ (J⁻¹ *ᵥ u)
        = w ⬝ᵥ ((J⁻¹)ᵀ *ᵥ u) := by rw [hJinv_symm.eq]
      _ = (w ᵥ* (J⁻¹)ᵀ) ⬝ᵥ u := Matrix.dotProduct_mulVec w (J⁻¹)ᵀ u
      _ = (J⁻¹ *ᵥ w) ⬝ᵥ u := by rw [Matrix.vecMul_transpose]
      _ = u ⬝ᵥ (J⁻¹ *ᵥ w) := dotProduct_comm _ _
      _ = y ⬝ᵥ (posDefInvSqrt J *ᵥ w) := hterm2
  have hlam : 0 < minEigenvalue J := minEigenvalue_pos_of_posDef hJ
  have hcs : |y ⬝ᵥ (posDefInvSqrt J *ᵥ w)| ≤
      (1 / Real.sqrt (minEigenvalue J)) * (euclideanNorm y * euclideanNorm w) := by
    calc |y ⬝ᵥ (posDefInvSqrt J *ᵥ w)|
        ≤ euclideanNorm y * euclideanNorm (posDefInvSqrt J *ᵥ w) :=
          abs_dotProduct_le_euclideanNorm_mul_euclideanNorm y _
      _ ≤ euclideanNorm y * ((1 / Real.sqrt (minEigenvalue J)) * euclideanNorm w) :=
          mul_le_mul_of_nonneg_left (euclideanNorm_posDefInvSqrt_mulVec_le hJ w)
            (euclideanNorm_nonneg y)
      _ = (1 / Real.sqrt (minEigenvalue J)) * (euclideanNorm y * euclideanNorm w) := by ring
  set β_c : ℝ := |b| / Real.sqrt (minEigenvalue J)
  have hdisc_β : β_c ^ 2 < a * d := by
    dsimp only [β_c]
    rw [div_pow, sq_abs, Real.sq_sqrt hlam.le, div_lt_iff₀ hlam]
    exact hdisc
  have hlb : -(2 * β_c * euclideanNorm y * euclideanNorm w) ≤
      2 * (b * (y ⬝ᵥ (posDefInvSqrt J *ᵥ w))) := by
    have h1 : -(|b| * |y ⬝ᵥ (posDefInvSqrt J *ᵥ w)|) ≤ b * (y ⬝ᵥ (posDefInvSqrt J *ᵥ w)) := by
      simpa only [abs_mul] using neg_abs_le (b * (y ⬝ᵥ (posDefInvSqrt J *ᵥ w)))
    have h2 : |b| * |y ⬝ᵥ (posDefInvSqrt J *ᵥ w)| ≤
        β_c * (euclideanNorm y * euclideanNorm w) := by
      calc |b| * |y ⬝ᵥ (posDefInvSqrt J *ᵥ w)|
          ≤ |b| * ((1 / Real.sqrt (minEigenvalue J)) * (euclideanNorm y * euclideanNorm w)) :=
            mul_le_mul_of_nonneg_left hcs (abs_nonneg b)
        _ = β_c * (euclideanNorm y * euclideanNorm w) := by dsimp only [β_c]; ring
    have h3 : 2 * (β_c * (euclideanNorm y * euclideanNorm w)) =
        2 * β_c * euclideanNorm y * euclideanNorm w := by ring
    linarith
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hterm1, hterm2,
    hterm3, ← euclideanNorm_sq]
  linarith [quadratic_2x2_pos ha hdisc_β hne]

end BlockMatrix6

end

end Papers.arxiv_2405_20502
