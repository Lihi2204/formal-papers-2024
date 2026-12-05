module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Deren Han, Cuixia Li, "A class
   of maximum-based iteration methods for the generalized absolute value equation",
   arXiv:2404.11822, https://arxiv.org/abs/2404.11822v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11822.Convergence

/-!
# Intended-Domain Joint-Satisfiability and Sharpness Witnesses

Concrete non-degenerate $2 \times 2$ intended-domain joint-satisfiability witnesses for
Theorems 2.1–2.4, verification of the remarks following Theorems 2.3 and 2.4 (that $A$ and $B$
need not individually be symmetric positive definite or $H_+$-matrices), and a sharpness witness
showing that Theorem 2.4 fails when $\langle A + B \rangle - 2|B|$ is only a singular $M$-matrix.

## Main declarations

* `Papers.arxiv_2404_11822.exists_theorem_2_1_witness_finTwo`: non-diagonal $2 \times 2$ witness
  satisfying the hypotheses of Theorem 2.1 ($\rho(f_\Omega + g_\Omega) < 1$).
* `Papers.arxiv_2404_11822.exists_theorem_2_2_witness_finTwo`: non-diagonal $2 \times 2$ witness
  satisfying the hypotheses of Theorem 2.2
  ($\|(A + B)^{-1}\|_2 < (2\|\Omega\|_2 + 2\|B\|_2)^{-1}$).
* `Papers.arxiv_2404_11822.exists_spd_sum_not_posDef_summands_finTwo`: non-diagonal $2 \times 2$
  witness satisfying all hypotheses of Theorem 2.3 ($A + B$ SPD with smallest eigenvalue
  $\mu_{\min} = 4$, $2\|B\|_2 < 4$, $\Omega = I$) while neither $A$ nor $B$ is SPD.
* `isHPlusMatrix_left_of_comparisonMatrix_sub_two_abs_isNonsingularMMatrix`,
  `Papers.arxiv_2404_11822.exists_hPlus_sum_not_hPlus_summands_finTwo`: structural remark and
  non-diagonal $2 \times 2$ witness for Theorem 2.4 where $B$ is not an $H_+$-matrix.
* `Papers.arxiv_2404_11822.exists_singularMMatrix_not_method3Convergent`: sharpness witness
  showing necessity of nonsingularity of $\langle A + B \rangle - 2|B|$ in Theorem 2.4.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11822v1`):
* Section 2, Theorems `\label{th1}`, `\label{th4}` and remarks
  (`main.tex:225-335`): `exists_theorem_2_1_witness_finTwo`, `exists_theorem_2_2_witness_finTwo`,
  `exists_spd_sum_not_posDef_summands_finTwo`,
  `isHPlusMatrix_left_of_comparisonMatrix_sub_two_abs_isNonsingularMMatrix`,
  `exists_hPlus_sum_not_hPlus_summands_finTwo`, `exists_singularMMatrix_not_method3Convergent`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator Topology
open Filter Matrix

namespace Papers.arxiv_2404_11822

section Witnesses

private noncomputable def witnessMatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 4 else if i = 0 ∧ j = 1 then -(1 / 4 : ℝ) else 1 / 4

private noncomputable def witnessMatrixB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∧ j = 1 then 1 / 4 else -(1 / 4 : ℝ)

private lemma witnessMatrixA_add_B :
    witnessMatrixA + witnessMatrixB = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessMatrixA, witnessMatrixB]

private lemma witnessMatrixA_add_B_posDef : (witnessMatrixA + witnessMatrixB).PosDef := by
  rw [witnessMatrixA_add_B]
  have hdiag : (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal (fun _ : Fin 2 ↦ (4 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagonal _, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial]
  rcases hne with h0 | h1
  · have : 0 < x 0 * (4 * x 0) := by nlinarith [mul_self_pos.mpr h0]
    nlinarith [mul_self_nonneg (x 1)]
  · have : 0 < x 1 * (4 * x 1) := by nlinarith [mul_self_pos.mpr h1]
    nlinarith [mul_self_nonneg (x 0)]

private lemma witnessMatrixA_add_B_isLeast_spectrum :
    IsLeast (spectrum ℝ (witnessMatrixA + witnessMatrixB)) 4 := by
  rw [witnessMatrixA_add_B]
  constructor
  · rw [spectrum.mem_iff]
    have hzero : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) 4 -
        (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_self]
    rw [hzero]
    exact not_isUnit_zero
  · intro μ hμ
    rw [spectrum.mem_iff] at hμ
    by_contra hlt
    have hne : μ - 4 ≠ 0 := by linarith
    apply hμ
    refine isUnit_iff_exists_inv.mpr ⟨(μ - 4)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ), ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, ← sub_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma witnessMatrixB_l2_opNorm_le : ‖witnessMatrixB‖ ≤ (1 / 4 : ℝ) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin 2) :=
    ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) witnessMatrixB) x
  change ‖y‖ ≤ (1 / 4 : ℝ) * ‖x‖
  have hsq : ‖y‖ ^ 2 = ((1 / 4 : ℝ) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hy : y.ofLp = witnessMatrixB *ᵥ x.ofLp := by simp [y]
    simp only [Real.norm_eq_abs, sq_abs, hy, witnessMatrixB, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply]
    norm_num
    ring
  nlinarith [norm_nonneg y, norm_nonneg x]

/-- Concrete non-diagonal $2 \times 2$ witness satisfying all hypotheses of Theorem 2.1
($A + B + \Omega$ invertible and $\rho(f_\Omega + g_\Omega) < 1$). -/
theorem exists_theorem_2_1_witness_finTwo :
    ∃ (A B Ω : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit (A + B + Ω) ∧ perronRoot (fOmega A B Ω + gOmega A B Ω) < 1 ∧
        ∀ b : Fin 2 → ℝ, Method3Convergent A B Ω b := by
  let A := witnessMatrixA
  let B := witnessMatrixB
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hABΩ_eq : A + B + Ω = diagonal (fun _ : Fin 2 ↦ (5 : ℝ)) := by
    rw [show A + B = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from witnessMatrixA_add_B]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω] <;> norm_num
  have hABΩ_unit : IsUnit (A + B + Ω) := by
    rw [hABΩ_eq, isUnit_iff_isUnit_det, det_diagonal]
    norm_num
  have hABΩ_inv : (A + B + Ω)⁻¹ = diagonal (fun _ : Fin 2 ↦ (5⁻¹ : ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hABΩ_eq, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hfg : fOmega A B Ω + gOmega A B Ω =
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 / 5 : ℝ) else (1 / 10 : ℝ)) := by
    ext i j
    rw [Matrix.add_apply, fOmega_apply, gOmega_apply, hABΩ_inv]
    fin_cases i <;> fin_cases j <;>
      simp [B, witnessMatrixB, Ω, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hfg_nn : ∀ i j : Fin 2, 0 ≤ (fOmega A B Ω + gOmega A B Ω) i j :=
    (fOmega_add_gOmega_isEntrywiseNonneg A B Ω).apply
  have hρ_lt : perronRoot (fOmega A B Ω + gOmega A B Ω) < 1 := by
    have hpow := perronRoot_lt_of_pow_rowSum_lt hfg_nn (n := 1) Nat.zero_lt_one (M := 1) fun i ↦ by
      rw [pow_one, hfg, Fin.sum_univ_two]
      fin_cases i <;> norm_num
    simpa using hpow
  exact ⟨A, B, Ω, hABΩ_unit, hρ_lt, theorem_2_1 hABΩ_unit hρ_lt⟩

/-- Concrete non-diagonal $2 \times 2$ witness satisfying all hypotheses of Theorem 2.2
($A + B$ and $A + B + \Omega$ invertible and
$\|(A + B)^{-1}\|_2 < (2\|\Omega\|_2 + 2\|B\|_2)^{-1}$). -/
theorem exists_theorem_2_2_witness_finTwo :
    ∃ (A B Ω : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit (A + B) ∧ IsUnit (A + B + Ω) ∧ ‖(A + B)⁻¹‖ < (2 * ‖Ω‖ + 2 * ‖B‖)⁻¹ ∧
        ∀ b : Fin 2 → ℝ, Method3Convergent A B Ω b := by
  let A := witnessMatrixA
  let B := witnessMatrixB
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hAB_eq : A + B = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := witnessMatrixA_add_B
  have hAB_unit : IsUnit (A + B) := by
    refine isUnit_iff_exists_inv.mpr ⟨(4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), ?_⟩
    rw [hAB_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hAB_inv : (A + B)⁻¹ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAB_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hABΩ_unit : IsUnit (A + B + Ω) := by
    have h5 : A + B + Ω = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hAB_eq, ← add_smul]; norm_num
    refine isUnit_iff_exists_inv.mpr ⟨(5⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), ?_⟩
    rw [h5, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hnorm_inv : ‖(A + B)⁻¹‖ = (1 / 4 : ℝ) := by
    rw [hAB_inv, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hnorm_Ω : ‖Ω‖ = 1 := by
    simp [Ω, norm_one]
  have hnorm_B : ‖B‖ ≤ 1 / 4 := witnessMatrixB_l2_opNorm_le
  have hden_pos : 0 < 2 * ‖Ω‖ + 2 * ‖B‖ := by linarith [norm_nonneg B]
  have hbound : ‖(A + B)⁻¹‖ < (2 * ‖Ω‖ + 2 * ‖B‖)⁻¹ := by
    rw [hnorm_inv, ← one_div, lt_div_iff₀ hden_pos]
    linarith
  exact ⟨A, B, Ω, hAB_unit, hABΩ_unit, hbound, theorem_2_2 hAB_unit hABΩ_unit hbound⟩

/-- Concrete non-diagonal $2 \times 2$ witness satisfying all hypotheses of Theorem 2.3
($A + B$ symmetric positive definite with smallest eigenvalue $\mu_{\min} = 4$,
$2\|B\|_2 < 4$, $\Omega = I$) while neither $A$ nor $B$ is symmetric positive definite. -/
theorem exists_spd_sum_not_posDef_summands_finTwo :
    ∃ (A B Ω : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ A.PosDef ∧ ¬ B.PosDef ∧ (A + B).PosDef ∧
        IsLeast (spectrum ℝ (A + B)) 4 ∧ 2 * ‖B‖ < 4 ∧
        Ω = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        ∀ b : Fin 2 → ℝ, Method3Convergent A B Ω b := by
  let A := witnessMatrixA
  let B := witnessMatrixB
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA_not_symm : ¬ A.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    simp [A, witnessMatrixA] at h01
    norm_num at h01
  have hB_not_symm : ¬ B.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    simp [B, witnessMatrixB] at h01
    norm_num at h01
  have hA_not_posDef : ¬ A.PosDef := fun h ↦ hA_not_symm h.isHermitian
  have hB_not_posDef : ¬ B.PosDef := fun h ↦ hB_not_symm h.isHermitian
  have hAB_posDef : (A + B).PosDef := witnessMatrixA_add_B_posDef
  have hmin : IsLeast (spectrum ℝ (A + B)) 4 := witnessMatrixA_add_B_isLeast_spectrum
  have hτ_lt : 2 * ‖B‖ < 4 := by linarith [witnessMatrixB_l2_opNorm_le]
  exact ⟨A, B, Ω, hA_not_posDef, hB_not_posDef, hAB_posDef, hmin, hτ_lt, rfl,
    theorem_2_3 hAB_posDef hmin rfl rfl zero_lt_one hτ_lt⟩

/-- Any matrices $A, B \in \mathbb{R}^{n\times n}$ such that $A + B$ is an $H_+$-matrix and
$\langle A + B \rangle - 2|B|$ is a nonsingular $M$-matrix satisfy
$\langle A + B \rangle - 2|B| \leq \langle A \rangle$ entrywise and $A_{ii} > 0$, so $A$ is
automatically an $H_+$-matrix (while $B$ need not be an $H$-matrix or $H_+$-matrix). -/
theorem isHPlusMatrix_left_of_comparisonMatrix_sub_two_abs_isNonsingularMMatrix
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hAB : (A + B).IsHPlusMatrix)
    (hM : ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs).IsNonsingularMMatrix) :
    A.IsHPlusMatrix := by
  have hle : ∀ i j : n,
      ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs) i j ≤ A.comparisonMatrix i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, comparisonMatrix_apply_self,
        entrywiseAbs_apply, Matrix.add_apply, Real.norm_eq_abs, smul_eq_mul]
      have htri : |A i i + B i i| ≤ |A i i| + |B i i| := abs_add_le _ _
      linarith [abs_nonneg (B i i)]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, comparisonMatrix_apply_ne _ hij,
        entrywiseAbs_apply, Matrix.add_apply, Real.norm_eq_abs, smul_eq_mul]
      have htri : |A i j| ≤ |A i j + B i j| + |B i j| := by
        simpa [add_sub_cancel_right] using abs_add_le (A i j + B i j) (-B i j)
      linarith [abs_nonneg (B i j)]
  have hA_comp : A.comparisonMatrix.IsNonsingularMMatrix :=
    hM.of_isZMatrix_of_le (comparisonMatrix_isZMatrix A) hle
  have hA_diag_pos : ∀ i : n, 0 < A i i := fun i ↦ by
    have hM_diag : 0 < ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs) i i :=
      (isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mp hM).2.diag_pos i
    simp only [Matrix.sub_apply, Matrix.smul_apply, comparisonMatrix_apply_self,
      entrywiseAbs_apply, Matrix.add_apply, Real.norm_eq_abs, smul_eq_mul] at hM_diag
    have hAB_pos : 0 < A i i + B i i := hAB.diag_pos i
    rw [abs_of_pos hAB_pos] at hM_diag
    linarith [le_abs_self (B i i), abs_nonneg (B i i)]
  exact isHPlusMatrix_iff.mpr ⟨isHMatrix_iff.mpr hA_comp, hA_diag_pos⟩

/-- Concrete $2 \times 2$ witness satisfying all hypotheses of Theorem 2.4 where $B$ is not an
$H_+$-matrix (so $A$ and $B$ are not both $H_+$-matrices), while $A + B$ is an $H_+$-matrix,
$\Omega = I$ is a positive diagonal matrix, $\langle A + B \rangle - 2|B|$ is a nonsingular
$M$-matrix, and Method 3 is globally convergent. -/
theorem exists_hPlus_sum_not_hPlus_summands_finTwo :
    ∃ (A B Ω : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      ¬ B.IsHPlusMatrix ∧ (A + B).IsHPlusMatrix ∧
        Ω = diagonal d ∧ (∀ i : Fin 2, 0 < d i) ∧
        ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs).IsNonsingularMMatrix ∧
        ∀ b : Fin 2 → ℝ, Method3Convergent A B Ω b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 4 else -(1 / 4 : ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else 1 / 4
  let d : Fin 2 → ℝ := fun _ ↦ 1
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hB_not : ¬ B.IsHPlusMatrix := fun h ↦ by
    have h0 := h.diag_pos 0
    simp [B] at h0
  have hAB_eq : A + B = diagonal (fun _ : Fin 2 ↦ (4 : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B]
  have hAB_HPlus : (A + B).IsHPlusMatrix := by
    rw [hAB_eq, isHPlusMatrix_iff, isHMatrix_diagonal_iff]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := (A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs
  have hM_eq : M = Matrix.of (fun i j : Fin 2 ↦ if i = j then (4 : ℝ) else -(1 / 2 : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, A, B] <;> norm_num
  have hM_Z : M.IsZMatrix := by
    rw [hM_eq, isZMatrix_iff]
    intro i j hij
    simp [hij]
  have hM_SDD : M.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro i
    rw [offDiagRowSum_def, hM_eq]
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  have hM_P : M.IsPMatrix :=
    isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hM_SDD fun i ↦ by
      rw [hM_eq]; simp
  have hM_nonsing : M.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hM_Z, hM_P⟩
  have hd_pos : ∀ i : Fin 2, 0 < d i := fun _ ↦ zero_lt_one
  refine ⟨A, B, Ω, d, hB_not, hAB_HPlus, rfl, hd_pos, hM_nonsing, fun b ↦ ?_⟩
  exact theorem_2_4 hAB_HPlus rfl hd_pos hM_nonsing b

/-- Sharpness witness for the $H_+$-matrix convergence criterion: when
$\langle A + B \rangle - 2|B|$ is only a singular $M$-matrix (`IsSingularMMatrix`) rather than a
nonsingular $M$-matrix, Method 3 can fail to converge even when $A + B$ is an $H_+$-matrix and
$\Omega$ is a positive diagonal matrix. -/
theorem exists_singularMMatrix_not_method3Convergent :
    ∃ (A B Ω : Matrix (Fin 1) (Fin 1) ℝ) (d b : Fin 1 → ℝ),
      (A + B).IsHPlusMatrix ∧ Ω = diagonal d ∧ (∀ i : Fin 1, 0 < d i) ∧
        ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs).IsSingularMMatrix ∧
        ¬ Method3Convergent A B Ω b := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let d : Fin 1 → ℝ := fun _ ↦ 1
  let Ω : Matrix (Fin 1) (Fin 1) ℝ := diagonal d
  let b : Fin 1 → ℝ := fun _ ↦ 1
  have hAB_eq : A + B = diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j; simp [A, B]; norm_num
  have hAB_HPlus : (A + B).IsHPlusMatrix := by
    rw [hAB_eq, isHPlusMatrix_iff, isHMatrix_diagonal_iff]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hM_zero : (A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [hAB_eq, B]
  have hM_sing : ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs).IsSingularMMatrix := by
    rw [hM_zero]
    have hZ0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsZMatrix := isZMatrix_iff.mpr fun _ _ _ ↦ le_rfl
    exact hZ0.isSingularMMatrix_of_exists_pos_mulVec_eq_zero
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, zero_mulVec _⟩
  have hnot_conv : ¬ Method3Convergent A B Ω b := by
    rw [method3Convergent_iff]
    rintro ⟨xStar, ⟨hsol, -⟩, -⟩
    rw [isGAVESolution_iff] at hsol
    have h0 := congrFun hsol 0
    simp only [A, B, b, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul,
      Pi.sub_apply, Pi.abs_apply] at h0
    linarith [le_abs_self (xStar 0)]
  exact ⟨A, B, Ω, d, b, hAB_HPlus, rfl, fun _ ↦ zero_lt_one, hM_sing, hnot_conv⟩

end Witnesses

end Papers.arxiv_2404_11822
