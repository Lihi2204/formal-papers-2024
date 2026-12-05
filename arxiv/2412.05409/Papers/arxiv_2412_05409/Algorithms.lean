module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Xavier Luciani, Sebastian
   Miron, Yassine Zniyed, "Multilinear Analysis of Quaternion Arrays: Theory and Computation",
   arXiv:2412.05409, https://arxiv.org/abs/2412.05409, DOI: https://doi.org/10.1137/24m1715532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Quaternion.MatrixNorms
public import Mathlib.Analysis.Complex.Order
public import Papers.arxiv_2412_05409.QCPDBasic

/-!
# Algorithms for Computing the Quaternion CPD (Q-ALS and C-ALS)

Formalization of Section 5 ("Algorithms for computing the quaternion CPD") of J. Flamant,
X. Luciani, S. Miron, and Y. Zniyed, *"Multilinear Analysis of Quaternion Arrays: Theory and
Computation"* (`arXiv:2412.05409`), establishing the optimality, exact recovery, and cost
monotonicity of the quaternion-domain Alternating Least Squares algorithm (Q-ALS) and the
complex-domain coupled CONFAC Alternating Least Squares algorithm (C-ALS).

## Main declarations

* **Quaternion Frobenius identities and three least-squares subproblems** (Section 5.1):
  `quatFrobNorm_add_sq`, `quatFrobNorm_transpose`, `quatFrobNorm_conjTranspose`,
  `directLS_pythagoras`, `directLS_optimal`, `realLS_pythagoras`, `realLS_optimal`,
  `quatFrobNorm_sub_reverseMul_eq_transpose`, `reverseLS_optimal`.
* **Q-ALS update rules, monotonicity, and exact recovery** (Section 5.1):
  `quatTensor3FrobNormSq`, `qalsUpdateA`, `qalsUpdateB`, `qalsUpdateC`,
  `qals_updateA_optimal`, `qals_updateB_optimal`, `qals_updateC_optimal`,
  `qals_updateA_cost_le`, `qals_updateB_cost_le`, `qals_updateC_cost_le`,
  `qals_exact_recovery_A`, `qals_exact_recovery_B`, `qals_exact_recovery_C`.
* **Complex unfoldings and stacked coupled CONFAC factorizations** (Section 5.2):
  `unfold1C`, `unfold3C`, `unfold1C_complexCPD3`, `unfold3C_complexCPD3`,
  `cals_stacked_adjA`, `cals_stacked_adjC`, `calsTB`, `calsTC`, `calsTA`,
  `conj_unfold2C_quatTensor3CD1_qcpd`, `calsTB_qcpd`,
  `unfold3C_quatTensor3CD2_qcpd`, `conj_unfold3C_quatTensor3CD1_qcpd`, `calsTC_qcpd`,
  `unfold1C_quatTensor3CD1_qcpd`, `unfold1C_quatTensor3CD2_qcpd`, `calsTA_qcpd`.
* **Moore–Penrose least-squares optimality, C-ALS updates, and factor recovery** (Section 5.2):
  `complexFrobNormSq`, `pinv_right_leastSquares_pythagoras`, `pinv_right_leastSquares_optimal`,
  `pinv_right_exact_recovery`, `calsEstB`, `calsEstW`, `calsEstU`,
  `calsEstB_optimal`, `calsEstW_optimal`, `calsEstU_optimal`,
  `calsEstB_exact_recovery`, `calsEstW_exact_recovery`, `calsEstU_exact_recovery`,
  `recoverAFromConfacU`, `recoverCFromConfacW`,
  `recoverAFromConfacU_confacU`, `confacU_recoverAFromConfacU`,
  `recoverCFromConfacW_confacW`, `confacW_recoverCFromConfacW`,
  `recoverAFromConfacU_calsEstU_exact`, `recoverCFromConfacW_calsEstW_exact`.

## Source correspondence

* `main.tex` (`\label{sec:algo}`):
  - Section 5.1, `\label{eq:LSl}`–`\label{eq:LSr}` and Q-ALS updates:
    `quatFrobNorm_add_sq`, `directLS_pythagoras`, `directLS_optimal`, `realLS_pythagoras`,
    `realLS_optimal`, `quatFrobNorm_sub_reverseMul_eq_transpose`, `reverseLS_optimal`,
    `qalsUpdateA`, `qalsUpdateB`, `qalsUpdateC`, `qals_updateA_optimal`,
    `qals_updateB_optimal`, `qals_updateC_optimal`, `qals_exact_recovery_A`,
    `qals_exact_recovery_B`, `qals_exact_recovery_C`.
  - Section 5.2 (`\label{qcalgo}`), `\label{eqTd0c}`, `\label{Yeqc}`, `\label{eqBe}`,
    `\label{eqCe}`, `\label{eqTA1}`, `\label{eqAe}`:
    `unfold1C`, `unfold3C`, `cals_stacked_adjA`, `cals_stacked_adjC`,
    `calsTB`, `calsTC`, `calsTA`, `conj_unfold2C_quatTensor3CD1_qcpd`, `calsTB_qcpd`,
    `calsTC_qcpd`, `unfold1C_quatTensor3CD1_qcpd`, `unfold1C_quatTensor3CD2_qcpd`,
    `calsTA_qcpd`, `pinv_right_leastSquares_optimal`, `pinv_right_exact_recovery`,
    `calsEstB`, `calsEstW`, `calsEstU`, `calsEstB_optimal`, `calsEstW_optimal`,
    `calsEstU_optimal`, `calsEstB_exact_recovery`, `calsEstW_exact_recovery`,
    `calsEstU_exact_recovery`, `recoverAFromConfacU`, `recoverCFromConfacW`.
-/

public section

namespace Papers.arxiv_2412_05409

open scoped Quaternion Matrix ComplexOrder

/-! ### 1. Section 5.1: Quaternion Frobenius Identities and Q-ALS Least-Squares Subproblems -/

section QuatLeastSquares

variable {m n p q r : Type*}

private lemma re_quat_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [QuaternionAlgebra.re_mul]; ring

private lemma re_quatFrobInner_self [Fintype m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (Matrix.quatFrobInner A A).re = Matrix.quatFrobNorm A ^ 2 := by
  rw [Matrix.quatFrobInner_self_eq_sum_normSq, Quaternion.re_coe, Matrix.quatFrobNorm_sq]

private lemma re_quatFrobInner_symm [Fintype m] [Fintype n] (A B : Matrix m n ℍ[ℝ]) :
    (Matrix.quatFrobInner B A).re = (Matrix.quatFrobInner A B).re := by
  rw [← Matrix.quatFrobInner_conj_symm A B, Quaternion.re_star]

private lemma quat_re_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ[ℝ]) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma re_quatFrobInner_directMul_right [Fintype p] [Fintype q] [Fintype r]
    (R : Matrix p q ℍ[ℝ]) (E : Matrix p r ℍ[ℝ]) (N : Matrix r q ℍ[ℝ]) :
    (Matrix.quatFrobInner R (directMul E N)).re =
      (Matrix.quatFrobInner (directMul R Nᴴ) E).re := by
  simp only [Matrix.quatFrobInner_def, directMul_apply, Matrix.conjTranspose_apply,
    quat_re_sum, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc (star (R i j) * (E i k * N k j)).re
      = ((star (R i j) * E i k) * N k j).re := by rw [mul_assoc]
    _ = (N k j * (star (R i j) * E i k)).re := re_quat_mul_comm _ _
    _ = (N k j * star (R i j) * E i k).re := by rw [mul_assoc]

private lemma map_re_directMul_real_left [Fintype r]
    (A : Matrix p r ℝ) (B : Matrix r q ℍ[ℝ]) :
    (directMul (A.map Quaternion.coe) B).map QuaternionAlgebra.re =
      A * B.map QuaternionAlgebra.re := by
  ext i j
  simp only [Matrix.map_apply, directMul_apply, Matrix.mul_apply, quat_re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma re_quatFrobInner_real_right [Fintype p] [Fintype r]
    (Z : Matrix p r ℍ[ℝ]) (E : Matrix p r ℝ) :
    (Matrix.quatFrobInner Z (E.map Quaternion.coe)).re =
      ∑ i, ∑ k, (Z i k).re * E i k := by
  simp only [Matrix.quatFrobInner_def, Matrix.map_apply, quat_re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma map_star_eq_transpose_of_conjTranspose_eq {A : Matrix r r ℍ[ℝ]} (hA : Aᴴ = A) :
    A.map star = Aᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  have hij := congr_fun₂ hA j i
  simpa only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply] using hij

private lemma quatFrobNorm_map_star [Fintype m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Matrix.quatFrobNorm (A.map star) = Matrix.quatFrobNorm A := by
  rw [Matrix.quatFrobNorm_def, Matrix.quatFrobNorm_def]
  simp only [Matrix.map_apply, Quaternion.norm_star]

private lemma map_star_map_star (A : Matrix m n ℍ[ℝ]) : (A.map star).map star = A := by
  refine Matrix.ext fun i j ↦ ?_; simp

private lemma map_star_sub (A B : Matrix m n ℍ[ℝ]) :
    (A - B).map star = A.map star - B.map star := by
  refine Matrix.ext fun i j ↦ ?_; simp

private lemma conjTranspose_transpose_eq_map_star (A : Matrix m n ℍ[ℝ]) :
    (Aᵀ)ᴴ = A.map star := by
  refine Matrix.ext fun i j ↦ ?_; simp [Matrix.conjTranspose_apply]

private lemma conjTranspose_map_star_eq_transpose (A : Matrix m n ℍ[ℝ]) :
    (A.map star)ᴴ = Aᵀ := by
  refine Matrix.ext fun i j ↦ ?_; simp [Matrix.conjTranspose_apply]

/-- Quadratic expansion of the squared quaternionic Frobenius norm:
`‖A + B‖_F^2 = ‖A‖_F^2 + 2 Re ⟨A, B⟩_F + ‖B‖_F^2`. -/
theorem quatFrobNorm_add_sq [Fintype m] [Fintype n] (A B : Matrix m n ℍ[ℝ]) :
    Matrix.quatFrobNorm (A + B) ^ 2 =
      Matrix.quatFrobNorm A ^ 2 + 2 * (Matrix.quatFrobInner A B).re +
        Matrix.quatFrobNorm B ^ 2 := by
  rw [← re_quatFrobInner_self (A + B), Matrix.quatFrobInner_add_left,
    Matrix.quatFrobInner_add_right, Matrix.quatFrobInner_add_right]
  simp only [QuaternionAlgebra.re_add, re_quatFrobInner_self, re_quatFrobInner_symm A B]
  ring

/-- Transposition invariance of the quaternionic Frobenius norm. -/
theorem quatFrobNorm_transpose [Fintype m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Matrix.quatFrobNorm Aᵀ = Matrix.quatFrobNorm A :=
  Matrix.quatFrobNorm_transpose A

/-- Conjugate-transposition invariance of the quaternionic Frobenius norm. -/
theorem quatFrobNorm_conjTranspose [Fintype m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Matrix.quatFrobNorm Aᴴ = Matrix.quatFrobNorm A :=
  Matrix.quatFrobNorm_conjTranspose A

/-- Pythagorean identity for the direct quaternion least-squares subproblem (`\label{eq:LSl}`):
if `Xhat * (N * Nᴴ) = M * Nᴴ`, then for every `X`,
`‖M - X ·_D N‖_F^2 = ‖M - Xhat ·_D N‖_F^2 + ‖(Xhat - X) ·_D N‖_F^2`. -/
theorem directLS_pythagoras [Fintype p] [Fintype q] [Fintype r]
    (M : Matrix p q ℍ[ℝ]) (N : Matrix r q ℍ[ℝ]) (Xhat : Matrix p r ℍ[ℝ])
    (hopt : Xhat * (N * Nᴴ) = M * Nᴴ) (X : Matrix p r ℍ[ℝ]) :
    Matrix.quatFrobNorm (M - directMul X N) ^ 2 =
      Matrix.quatFrobNorm (M - directMul Xhat N) ^ 2 +
        Matrix.quatFrobNorm (directMul (Xhat - X) N) ^ 2 := by
  have hsplit : M - directMul X N = (M - directMul Xhat N) + directMul (Xhat - X) N := by
    rw [directMul_def, directMul_def, directMul_def, Matrix.sub_mul]
    abel
  rw [hsplit, quatFrobNorm_add_sq, re_quatFrobInner_directMul_right]
  have hres : directMul (M - directMul Xhat N) Nᴴ = 0 := by
    rw [directMul_def, directMul_def, Matrix.sub_mul, Matrix.mul_assoc, hopt, sub_self]
  rw [hres, Matrix.quatFrobInner_zero_left, QuaternionAlgebra.re_zero, mul_zero, add_zero]

/-- Unique global optimality for the direct quaternion least-squares subproblem
(`\label{eq:LSl}`, `main.tex:1002, 1007`): when `N ·_D Nᴴ` is invertible with unit `u`,
`Xhat = (M ·_D Nᴴ) ·_D u⁻¹` is the unique minimizer of `X ↦ ‖M - X ·_D N‖_F^2`. -/
theorem directLS_optimal [Fintype p] [Fintype q] [Fintype r] [DecidableEq r]
    (M : Matrix p q ℍ[ℝ]) (N : Matrix r q ℍ[ℝ]) (u : (Matrix r r ℍ[ℝ])ˣ)
    (hu : (u : Matrix r r ℍ[ℝ]) = directMul N Nᴴ) :
    let Xhat : Matrix p r ℍ[ℝ] := directMul (directMul M Nᴴ) (↑u⁻¹ : Matrix r r ℍ[ℝ])
    ∀ X : Matrix p r ℍ[ℝ],
      Matrix.quatFrobNorm (M - directMul Xhat N) ^ 2 ≤
        Matrix.quatFrobNorm (M - directMul X N) ^ 2 ∧
      (Matrix.quatFrobNorm (M - directMul Xhat N) ^ 2 =
        Matrix.quatFrobNorm (M - directMul X N) ^ 2 ↔ X = Xhat) := by
  intro Xhat X
  have hopt : Xhat * (N * Nᴴ) = M * Nᴴ := by
    change (M * Nᴴ) * (↑u⁻¹ : Matrix r r ℍ[ℝ]) * (N * Nᴴ) = M * Nᴴ
    rw [← directMul_def N Nᴴ, ← hu, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hpyth := directLS_pythagoras M N Xhat hopt X
  refine ⟨by linarith [sq_nonneg (Matrix.quatFrobNorm (directMul (Xhat - X) N))], ?_⟩
  constructor
  · intro heq
    have hsq : Matrix.quatFrobNorm (directMul (Xhat - X) N) ^ 2 = 0 := by linarith
    have hnorm : Matrix.quatFrobNorm (directMul (Xhat - X) N) = 0 := sq_eq_zero_iff.mp hsq
    have hzero : (Xhat - X) * N = 0 := by
      simpa only [directMul_def] using (Matrix.quatFrobNorm_eq_zero_iff _).mp hnorm
    have hsub : Xhat - X = 0 := by
      calc Xhat - X = (Xhat - X) * 1 := (Matrix.mul_one _).symm
        _ = (Xhat - X) * ((u : Matrix r r ℍ[ℝ]) * (↑u⁻¹ : Matrix r r ℍ[ℝ])) := by
            rw [Units.mul_inv]
        _ = (Xhat - X) * (N * Nᴴ) * (↑u⁻¹ : Matrix r r ℍ[ℝ]) := by
            rw [hu, directMul_def, ← Matrix.mul_assoc]
        _ = ((Xhat - X) * N) * Nᴴ * (↑u⁻¹ : Matrix r r ℍ[ℝ]) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero, Matrix.zero_mul, Matrix.zero_mul]
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl; rfl

/-- Pythagorean identity for the real-constrained quaternion least-squares subproblem
(`\label{eq:LS}`): if `Xhat : Matrix p r ℝ` satisfies
`Xhat * Re(N ·_D Nᴴ) = Re(M ·_D Nᴴ)`, then for every real matrix `X : Matrix p r ℝ`,
`‖M - X N‖_F^2 = ‖M - Xhat N‖_F^2 + ‖(Xhat - X) N‖_F^2`. -/
theorem realLS_pythagoras [Fintype p] [Fintype q] [Fintype r]
    (M : Matrix p q ℍ[ℝ]) (N : Matrix r q ℍ[ℝ]) (Xhat : Matrix p r ℝ)
    (hopt : Xhat * (directMul N Nᴴ).map QuaternionAlgebra.re =
      (directMul M Nᴴ).map QuaternionAlgebra.re)
    (X : Matrix p r ℝ) :
    Matrix.quatFrobNorm (M - directMul (X.map Quaternion.coe) N) ^ 2 =
      Matrix.quatFrobNorm (M - directMul (Xhat.map Quaternion.coe) N) ^ 2 +
        Matrix.quatFrobNorm (directMul ((Xhat - X).map Quaternion.coe) N) ^ 2 := by
  have hmap_sub : (Xhat - X).map Quaternion.coe =
      Xhat.map Quaternion.coe - X.map Quaternion.coe := by
    refine Matrix.ext fun i k ↦ ?_; simp [Quaternion.coe_sub]
  have hsplit : M - directMul (X.map Quaternion.coe) N =
      (M - directMul (Xhat.map Quaternion.coe) N) +
        directMul ((Xhat - X).map Quaternion.coe) N := by
    rw [hmap_sub, directMul_def, directMul_def, directMul_def, Matrix.sub_mul]
    abel
  rw [hsplit, quatFrobNorm_add_sq, re_quatFrobInner_directMul_right, re_quatFrobInner_real_right]
  have hres_re : (directMul (M - directMul (Xhat.map Quaternion.coe) N) Nᴴ).map
      QuaternionAlgebra.re = 0 := by
    have hsub : directMul (M - directMul (Xhat.map Quaternion.coe) N) Nᴴ =
        directMul M Nᴴ - directMul (Xhat.map Quaternion.coe) (directMul N Nᴴ) := by
      simp only [directMul_def, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hsub]
    have hmap : (directMul M Nᴴ - directMul (Xhat.map Quaternion.coe) (directMul N Nᴴ)).map
        QuaternionAlgebra.re =
        (directMul M Nᴴ).map QuaternionAlgebra.re -
          (directMul (Xhat.map Quaternion.coe) (directMul N Nᴴ)).map QuaternionAlgebra.re := by
      ext i k; simp [QuaternionAlgebra.re_sub]
    rw [hmap, map_re_directMul_real_left, hopt, sub_self]
  have hcross : ∑ i, ∑ k,
      (directMul (M - directMul (Xhat.map Quaternion.coe) N) Nᴴ i k).re * (Xhat - X) i k = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hik : (directMul (M - directMul (Xhat.map Quaternion.coe) N) Nᴴ i k).re = 0 := by
      simpa only [Matrix.map_apply, Matrix.zero_apply] using congr_fun₂ hres_re i k
    rw [hik, zero_mul]
  rw [hcross, mul_zero, add_zero]

/-- Unique global optimality for the real-constrained quaternion least-squares subproblem
(`\label{eq:LS}`, `main.tex:1003, 1010`): when `Re(N ·_D Nᴴ)` is invertible with unit `u`,
`Xhat = Re(M ·_D Nᴴ) * u⁻¹` is the unique real minimizer of `X ↦ ‖M - X N‖_F^2`. -/
theorem realLS_optimal [Fintype p] [Fintype q] [Fintype r] [DecidableEq r]
    (M : Matrix p q ℍ[ℝ]) (N : Matrix r q ℍ[ℝ]) (u : (Matrix r r ℝ)ˣ)
    (hu : (u : Matrix r r ℝ) = (directMul N Nᴴ).map QuaternionAlgebra.re) :
    let Xhat : Matrix p r ℝ :=
      (directMul M Nᴴ).map QuaternionAlgebra.re * (↑u⁻¹ : Matrix r r ℝ)
    ∀ X : Matrix p r ℝ,
      Matrix.quatFrobNorm (M - directMul (Xhat.map Quaternion.coe) N) ^ 2 ≤
        Matrix.quatFrobNorm (M - directMul (X.map Quaternion.coe) N) ^ 2 ∧
      (Matrix.quatFrobNorm (M - directMul (Xhat.map Quaternion.coe) N) ^ 2 =
        Matrix.quatFrobNorm (M - directMul (X.map Quaternion.coe) N) ^ 2 ↔ X = Xhat) := by
  intro Xhat X
  have hopt : Xhat * (directMul N Nᴴ).map QuaternionAlgebra.re =
      (directMul M Nᴴ).map QuaternionAlgebra.re := by
    change (directMul M Nᴴ).map QuaternionAlgebra.re * (↑u⁻¹ : Matrix r r ℝ) *
      (directMul N Nᴴ).map QuaternionAlgebra.re = (directMul M Nᴴ).map QuaternionAlgebra.re
    rw [← hu, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hpyth := realLS_pythagoras M N Xhat hopt X
  have hnn : 0 ≤ Matrix.quatFrobNorm (directMul ((Xhat - X).map Quaternion.coe) N) ^ 2 :=
    sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hsq : Matrix.quatFrobNorm (directMul ((Xhat - X).map Quaternion.coe) N) ^ 2 = 0 := by
      linarith
    have hnorm : Matrix.quatFrobNorm (directMul ((Xhat - X).map Quaternion.coe) N) = 0 :=
      sq_eq_zero_iff.mp hsq
    have hzero : ((Xhat - X).map Quaternion.coe) * N = 0 := by
      simpa only [directMul_def] using (Matrix.quatFrobNorm_eq_zero_iff _).mp hnorm
    have hzero2 : directMul ((Xhat - X).map Quaternion.coe) (directMul N Nᴴ) = 0 := by
      rw [directMul_def, directMul_def, ← Matrix.mul_assoc, hzero, Matrix.zero_mul]
    have hzero_re : (Xhat - X) * (directMul N Nᴴ).map QuaternionAlgebra.re = 0 := by
      rw [← map_re_directMul_real_left, hzero2]
      ext i k; simp
    have hsub : Xhat - X = 0 := by
      calc Xhat - X = (Xhat - X) * 1 := (Matrix.mul_one _).symm
        _ = (Xhat - X) * ((u : Matrix r r ℝ) * (↑u⁻¹ : Matrix r r ℝ)) := by rw [Units.mul_inv]
        _ = (Xhat - X) * (directMul N Nᴴ).map QuaternionAlgebra.re *
            (↑u⁻¹ : Matrix r r ℝ) := by rw [hu, ← Matrix.mul_assoc]
        _ = 0 := by rw [hzero_re, Matrix.zero_mul]
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl; rfl

/-- Transposition identity reducing the reverse quaternion least-squares objective to a direct
product (`main.tex:1011`): `‖M - X ·_R N‖_F^2 = ‖Mᵀ - Nᵀ ·_D Xᵀ‖_F^2`. -/
theorem quatFrobNorm_sub_reverseMul_eq_transpose [Fintype p] [Fintype q] [Fintype r]
    (M : Matrix p q ℍ[ℝ]) (X : Matrix p r ℍ[ℝ]) (N : Matrix r q ℍ[ℝ]) :
    Matrix.quatFrobNorm (M - reverseMul X N) ^ 2 =
      Matrix.quatFrobNorm (Mᵀ - directMul Nᵀ Xᵀ) ^ 2 := by
  rw [← Matrix.quatFrobNorm_transpose (M - reverseMul X N), Matrix.transpose_sub,
    transpose_reverseMul, directMul_def]

/-- Unique global optimality for the reverse quaternion least-squares subproblem
(`\label{eq:LSr}`, `main.tex:1004, 1011`): when `conj(N) ·_D Nᵀ` is invertible with unit `u`,
`Xhat = (M ·_R Nᴴ) ·_R (u⁻¹)ᵀ` is the unique minimizer of `X ↦ ‖M - X ·_R N‖_F^2`. -/
theorem reverseLS_optimal [Fintype p] [Fintype q] [Fintype r] [DecidableEq r]
    (M : Matrix p q ℍ[ℝ]) (N : Matrix r q ℍ[ℝ]) (u : (Matrix r r ℍ[ℝ])ˣ)
    (hu : (u : Matrix r r ℍ[ℝ]) = directMul (N.map star) Nᵀ) :
    let Xhat : Matrix p r ℍ[ℝ] :=
      reverseMul (reverseMul M Nᴴ) (↑u⁻¹ : Matrix r r ℍ[ℝ])ᵀ
    ∀ X : Matrix p r ℍ[ℝ],
      Matrix.quatFrobNorm (M - reverseMul Xhat N) ^ 2 ≤
        Matrix.quatFrobNorm (M - reverseMul X N) ^ 2 ∧
      (Matrix.quatFrobNorm (M - reverseMul Xhat N) ^ 2 =
        Matrix.quatFrobNorm (M - reverseMul X N) ^ 2 ↔ X = Xhat) := by
  intro Xhat X
  have hu_conj : directMul (N.map star) (N.map star)ᴴ = (u : Matrix r r ℍ[ℝ]) := by
    rw [conjTranspose_map_star_eq_transpose, hu]
  have hu_herm : (u : Matrix r r ℍ[ℝ])ᴴ = (u : Matrix r r ℍ[ℝ]) := by
    rw [hu, directMul_def, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star,
      conjTranspose_map_star_eq_transpose]
  have hu_inv_herm : (↑u⁻¹ : Matrix r r ℍ[ℝ])ᴴ = (↑u⁻¹ : Matrix r r ℍ[ℝ]) := by
    have hmul : (↑u⁻¹ : Matrix r r ℍ[ℝ])ᴴ * (u : Matrix r r ℍ[ℝ]) = 1 := by
      have h := congrArg Matrix.conjTranspose u.mul_inv
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hu_herm] using h
    calc (↑u⁻¹ : Matrix r r ℍ[ℝ])ᴴ
        = (↑u⁻¹ : Matrix r r ℍ[ℝ])ᴴ * 1 := (Matrix.mul_one _).symm
      _ = (↑u⁻¹ : Matrix r r ℍ[ℝ])ᴴ *
            ((u : Matrix r r ℍ[ℝ]) * (↑u⁻¹ : Matrix r r ℍ[ℝ])) := by rw [Units.mul_inv]
      _ = ((↑u⁻¹ : Matrix r r ℍ[ℝ])ᴴ * (u : Matrix r r ℍ[ℝ])) *
            (↑u⁻¹ : Matrix r r ℍ[ℝ]) := by rw [Matrix.mul_assoc]
      _ = (↑u⁻¹ : Matrix r r ℍ[ℝ]) := by rw [hmul, Matrix.one_mul]
  have hu_inv_star : (↑u⁻¹ : Matrix r r ℍ[ℝ]).map star = (↑u⁻¹ : Matrix r r ℍ[ℝ])ᵀ :=
    map_star_eq_transpose_of_conjTranspose_eq hu_inv_herm
  have hobj : ∀ Y : Matrix p r ℍ[ℝ],
      Matrix.quatFrobNorm (M - reverseMul Y N) ^ 2 =
        Matrix.quatFrobNorm (M.map star - directMul (Y.map star) (N.map star)) ^ 2 := by
    intro Y
    rw [← quatFrobNorm_map_star (M - reverseMul Y N), map_star_sub, conj_reverseMul, directMul_def]
  have hXhat_star : Xhat.map star =
      directMul (directMul (M.map star) (N.map star)ᴴ) (↑u⁻¹ : Matrix r r ℍ[ℝ]) := by
    have h1 : (directMul (directMul (M.map star) (N.map star)ᴴ)
        (↑u⁻¹ : Matrix r r ℍ[ℝ])).map star = Xhat := by
      have hNT : Nᵀ.map star = Nᴴ := by
        refine Matrix.ext fun i j ↦ ?_; simp [Matrix.conjTranspose_apply]
      rw [conjTranspose_map_star_eq_transpose, directMul_def, directMul_def, conj_directMul,
        conj_directMul, map_star_map_star, hu_inv_star, hNT]
    rw [← h1, map_star_map_star]
  have hdir := directLS_optimal (M.map star) (N.map star) u hu_conj.symm (X.map star)
  rw [hobj Xhat, hobj X, hXhat_star]
  refine ⟨hdir.1, ?_⟩
  rw [hdir.2]
  constructor
  · intro h
    have h' := congrArg (Matrix.map · star) h
    rw [map_star_map_star, ← hXhat_star, map_star_map_star] at h'
    exact h'
  · rintro rfl; exact hXhat_star

end QuatLeastSquares

/-! ### 2. Section 5.1: Q-ALS Update Rules, Cost Monotonicity, and Exact Recovery -/

section QALSUpdates

variable {m₁ m₂ m₃ f : Type*}

/-- Squared Frobenius norm `‖T‖_F^2 = ∑_{i₁, i₂, i₃} ‖T_{i₁, i₂, i₃}‖^2` of a third-order
quaternion tensor. -/
noncomputable def quatTensor3FrobNormSq [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (T : QuatTensor3 m₁ m₂ m₃) : ℝ :=
  ∑ i₁, ∑ i₂, ∑ i₃, ‖T i₁ i₂ i₃‖ ^ 2

theorem quatTensor3FrobNormSq_def [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (T : QuatTensor3 m₁ m₂ m₃) :
    quatTensor3FrobNormSq T = ∑ i₁, ∑ i₂, ∑ i₃, ‖T i₁ i₂ i₃‖ ^ 2 := by rfl

private lemma quatFrobNorm_sq_unfold1_sub [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (T₁ T₂ : QuatTensor3 m₁ m₂ m₃) :
    Matrix.quatFrobNorm (unfold1 T₁ - unfold1 T₂) ^ 2 = quatTensor3FrobNormSq (T₁ - T₂) := by
  rw [Matrix.quatFrobNorm_sq, quatTensor3FrobNormSq_def]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private lemma quatFrobNorm_sq_unfold2_sub [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (T₁ T₂ : QuatTensor3 m₁ m₂ m₃) :
    Matrix.quatFrobNorm (unfold2 T₁ - unfold2 T₂) ^ 2 = quatTensor3FrobNormSq (T₁ - T₂) := by
  rw [Matrix.quatFrobNorm_sq, quatTensor3FrobNormSq_def]
  trans ∑ i₂, ∑ i₁, ∑ i₃, ‖(T₁ - T₂) i₁ i₂ i₃‖ ^ 2
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  · rw [Finset.sum_comm]

private lemma quatFrobNorm_sq_unfold3_sub [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (T₁ T₂ : QuatTensor3 m₁ m₂ m₃) :
    Matrix.quatFrobNorm (unfold3 T₁ - unfold3 T₂) ^ 2 = quatTensor3FrobNormSq (T₁ - T₂) := by
  rw [Matrix.quatFrobNorm_sq, quatTensor3FrobNormSq_def]
  trans ∑ i₃, ∑ i₁, ∑ i₂, ‖(T₁ - T₂) i₁ i₂ i₃‖ ^ 2
  · refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm

private lemma conjTranspose_transpose_eq_conj {m n : Type*} (K : Matrix m n ℍ[ℝ]) :
    (Kᵀ)ᴴ = K.map star := by
  refine Matrix.ext fun i j ↦ ?_; simp [Matrix.conjTranspose_apply]

/-- Q-ALS update rule for factor matrix `A` (`main.tex:1016`):
`A ← T_{(1)} ·_D conj(C ⊙ B) ·_D ((C ⊙ B)ᵀ ·_D conj(C ⊙ B))⁻¹`. -/
def qalsUpdateA [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℍ[ℝ])ˣ) : Matrix m₁ f ℍ[ℝ] :=
  directMul (directMul (unfold1 T) ((khatriRao C (B.map Quaternion.coe)).map star))
    (↑u⁻¹ : Matrix f f ℍ[ℝ])

theorem qalsUpdateA_def [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℍ[ℝ])ˣ) :
    qalsUpdateA T B C u =
      directMul (directMul (unfold1 T) ((khatriRao C (B.map Quaternion.coe)).map star))
        (↑u⁻¹ : Matrix f f ℍ[ℝ]) := by rfl

/-- Q-ALS update rule for real factor matrix `B` (`main.tex:1017`):
`B ← Re(T_{(2)} ·_D conj(C ⊙_R A)) * Re((C ⊙_R A)ᵀ ·_D conj(C ⊙_R A))⁻¹`. -/
def qalsUpdateB [Fintype m₁] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℝ)ˣ) : Matrix m₂ f ℝ :=
  (directMul (unfold2 T) ((reverseKhatriRao C A).map star)).map QuaternionAlgebra.re *
    (↑u⁻¹ : Matrix f f ℝ)

theorem qalsUpdateB_def [Fintype m₁] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℝ)ˣ) :
    qalsUpdateB T A C u =
      (directMul (unfold2 T) ((reverseKhatriRao C A).map star)).map QuaternionAlgebra.re *
        (↑u⁻¹ : Matrix f f ℝ) := by rfl

/-- Q-ALS update rule for factor matrix `C` (`main.tex:1018`):
`C ← T_{(3)} ·_R conj(B ⊙ A) ·_R [((B ⊙ A)ᴴ ·_D (B ⊙ A))⁻¹]ᵀ`. -/
def qalsUpdateC [Fintype m₁] [Fintype m₂] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ)
    (u : (Matrix f f ℍ[ℝ])ˣ) : Matrix m₃ f ℍ[ℝ] :=
  reverseMul (reverseMul (unfold3 T) ((khatriRao (B.map Quaternion.coe) A).map star))
    (↑u⁻¹ : Matrix f f ℍ[ℝ])ᵀ

theorem qalsUpdateC_def [Fintype m₁] [Fintype m₂] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ)
    (u : (Matrix f f ℍ[ℝ])ˣ) :
    qalsUpdateC T A B u =
      reverseMul (reverseMul (unfold3 T) ((khatriRao (B.map Quaternion.coe) A).map star))
        (↑u⁻¹ : Matrix f f ℍ[ℝ])ᵀ := by rfl

/-- Unique global optimality of the Q-ALS update for `A` (`main.tex:1016`). -/
theorem qals_updateA_optimal [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℍ[ℝ])ˣ)
    (hu : (u : Matrix f f ℍ[ℝ]) =
      directMul (khatriRao C (B.map Quaternion.coe))ᵀ
        ((khatriRao C (B.map Quaternion.coe)).map star))
    (A : Matrix m₁ f ℍ[ℝ]) :
    Matrix.quatFrobNorm (unfold1 T - unfold1 (qcpd (qalsUpdateA T B C u) B C)) ^ 2 ≤
      Matrix.quatFrobNorm (unfold1 T - unfold1 (qcpd A B C)) ^ 2 ∧
    (Matrix.quatFrobNorm (unfold1 T - unfold1 (qcpd (qalsUpdateA T B C u) B C)) ^ 2 =
      Matrix.quatFrobNorm (unfold1 T - unfold1 (qcpd A B C)) ^ 2 ↔
      A = qalsUpdateA T B C u) := by
  let K := khatriRao C (B.map Quaternion.coe)
  have hNH : (Kᵀ)ᴴ = K.map star := conjTranspose_transpose_eq_conj K
  have hu' : (u : Matrix f f ℍ[ℝ]) = directMul Kᵀ (Kᵀ)ᴴ := by rw [hNH]; exact hu
  have hopt := directLS_optimal (unfold1 T) Kᵀ u hu' A
  simpa only [unfold1_qcpd, qalsUpdateA_def, hNH] using hopt

/-- Unique global optimality of the Q-ALS update for real `B` (`main.tex:1017`). -/
theorem qals_updateB_optimal [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℝ)ˣ)
    (hu : (u : Matrix f f ℝ) =
      (directMul (reverseKhatriRao C A)ᵀ ((reverseKhatriRao C A).map star)).map
        QuaternionAlgebra.re)
    (B : Matrix m₂ f ℝ) :
    Matrix.quatFrobNorm (unfold2 T - unfold2 (qcpd A (qalsUpdateB T A C u) C)) ^ 2 ≤
      Matrix.quatFrobNorm (unfold2 T - unfold2 (qcpd A B C)) ^ 2 ∧
    (Matrix.quatFrobNorm (unfold2 T - unfold2 (qcpd A (qalsUpdateB T A C u) C)) ^ 2 =
      Matrix.quatFrobNorm (unfold2 T - unfold2 (qcpd A B C)) ^ 2 ↔
      B = qalsUpdateB T A C u) := by
  let K := reverseKhatriRao C A
  have hNH : (Kᵀ)ᴴ = K.map star := conjTranspose_transpose_eq_conj K
  have hu' : (u : Matrix f f ℝ) = (directMul Kᵀ (Kᵀ)ᴴ).map QuaternionAlgebra.re := by
    rw [hNH]; exact hu
  have hopt := realLS_optimal (unfold2 T) Kᵀ u hu' B
  simpa only [unfold2_qcpd, qalsUpdateB_def, hNH] using hopt

/-- Unique global optimality of the Q-ALS update for `C` (`main.tex:1018`). -/
theorem qals_updateC_optimal [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ)
    (u : (Matrix f f ℍ[ℝ])ˣ)
    (hu : (u : Matrix f f ℍ[ℝ]) =
      directMul (khatriRao (B.map Quaternion.coe) A)ᴴ (khatriRao (B.map Quaternion.coe) A))
    (C : Matrix m₃ f ℍ[ℝ]) :
    Matrix.quatFrobNorm (unfold3 T - unfold3 (qcpd A B (qalsUpdateC T A B u))) ^ 2 ≤
      Matrix.quatFrobNorm (unfold3 T - unfold3 (qcpd A B C)) ^ 2 ∧
    (Matrix.quatFrobNorm (unfold3 T - unfold3 (qcpd A B (qalsUpdateC T A B u))) ^ 2 =
      Matrix.quatFrobNorm (unfold3 T - unfold3 (qcpd A B C)) ^ 2 ↔
      C = qalsUpdateC T A B u) := by
  let K := khatriRao (B.map Quaternion.coe) A
  have hNH : (Kᵀ)ᴴ = K.map star := conjTranspose_transpose_eq_conj K
  have hKstar : (Kᵀ).map star = Kᴴ := by
    refine Matrix.ext fun i j ↦ ?_; simp [Matrix.conjTranspose_apply]
  have hu' : (u : Matrix f f ℍ[ℝ]) = directMul ((Kᵀ).map star) (Kᵀ)ᵀ := by
    rw [hKstar, Matrix.transpose_transpose]; exact hu
  have hopt := reverseLS_optimal (unfold3 T) Kᵀ u hu' C
  simpa only [unfold3_qcpd, qalsUpdateC_def, hNH] using hopt

/-- Updating `A` via Q-ALS monotonically decreases the Q-CPD Frobenius cost. -/
theorem qals_updateA_cost_le [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℍ[ℝ])ˣ)
    (hu : (u : Matrix f f ℍ[ℝ]) =
      directMul (khatriRao C (B.map Quaternion.coe))ᵀ
        ((khatriRao C (B.map Quaternion.coe)).map star)) :
    quatTensor3FrobNormSq (T - qcpd (qalsUpdateA T B C u) B C) ≤
      quatTensor3FrobNormSq (T - qcpd A B C) := by
  rw [← quatFrobNorm_sq_unfold1_sub, ← quatFrobNorm_sq_unfold1_sub]
  exact (qals_updateA_optimal T B C u hu A).1

/-- Updating `B` via Q-ALS monotonically decreases the Q-CPD Frobenius cost. -/
theorem qals_updateB_cost_le [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℝ)ˣ)
    (hu : (u : Matrix f f ℝ) =
      (directMul (reverseKhatriRao C A)ᵀ ((reverseKhatriRao C A).map star)).map
        QuaternionAlgebra.re) :
    quatTensor3FrobNormSq (T - qcpd A (qalsUpdateB T A C u) C) ≤
      quatTensor3FrobNormSq (T - qcpd A B C) := by
  rw [← quatFrobNorm_sq_unfold2_sub, ← quatFrobNorm_sq_unfold2_sub]
  exact (qals_updateB_optimal T A C u hu B).1

/-- Updating `C` via Q-ALS monotonically decreases the Q-CPD Frobenius cost. -/
theorem qals_updateC_cost_le [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℍ[ℝ])ˣ)
    (hu : (u : Matrix f f ℍ[ℝ]) =
      directMul (khatriRao (B.map Quaternion.coe) A)ᴴ (khatriRao (B.map Quaternion.coe) A)) :
    quatTensor3FrobNormSq (T - qcpd A B (qalsUpdateC T A B u)) ≤
      quatTensor3FrobNormSq (T - qcpd A B C) := by
  rw [← quatFrobNorm_sq_unfold3_sub, ← quatFrobNorm_sq_unfold3_sub]
  exact (qals_updateC_optimal T A B u hu C).1

/-- Exact recovery of `A` by the Q-ALS update on an exact Q-CPD `T = ⟦A, B, C⟧`. -/
theorem qals_exact_recovery_A [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℍ[ℝ])ˣ)
    (hu : (u : Matrix f f ℍ[ℝ]) =
      directMul (khatriRao C (B.map Quaternion.coe))ᵀ
        ((khatriRao C (B.map Quaternion.coe)).map star)) :
    qalsUpdateA (qcpd A B C) B C u = A := by
  rw [qalsUpdateA_def, unfold1_qcpd]
  simp only [directMul_def, Matrix.mul_assoc]
  have hu' : (khatriRao C (B.map Quaternion.coe))ᵀ *
      (khatriRao C (B.map Quaternion.coe)).map star = (u : Matrix f f ℍ[ℝ]) := by
    rw [hu, directMul_def]
  rw [← Matrix.mul_assoc _ ((khatriRao C (B.map Quaternion.coe)).map star), hu',
    Units.mul_inv, Matrix.mul_one]

/-- Exact recovery of `B` by the Q-ALS update on an exact Q-CPD `T = ⟦A, B, C⟧`. -/
theorem qals_exact_recovery_B [Fintype m₁] [Fintype m₃] [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℝ)ˣ)
    (hu : (u : Matrix f f ℝ) =
      (directMul (reverseKhatriRao C A)ᵀ ((reverseKhatriRao C A).map star)).map
        QuaternionAlgebra.re) :
    qalsUpdateB (qcpd A B C) A C u = B := by
  rw [qalsUpdateB_def, unfold2_qcpd]
  have hassoc : directMul (directMul (B.map Quaternion.coe) (reverseKhatriRao C A)ᵀ)
      ((reverseKhatriRao C A).map star) =
      directMul (B.map Quaternion.coe)
        (directMul (reverseKhatriRao C A)ᵀ ((reverseKhatriRao C A).map star)) := by
    simp only [directMul_def, Matrix.mul_assoc]
  rw [hassoc, map_re_directMul_real_left, ← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Exact recovery of `C` by the Q-ALS update on an exact Q-CPD `T = ⟦A, B, C⟧`. -/
theorem qals_exact_recovery_C [Fintype m₁] [Fintype m₂] [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (u : (Matrix f f ℍ[ℝ])ˣ)
    (hu : (u : Matrix f f ℍ[ℝ]) =
      directMul (khatriRao (B.map Quaternion.coe) A)ᴴ (khatriRao (B.map Quaternion.coe) A)) :
    qalsUpdateC (qcpd A B C) A B u = C := by
  let K := khatriRao (B.map Quaternion.coe) A
  have hu_herm : (u : Matrix f f ℍ[ℝ])ᴴ = (u : Matrix f f ℍ[ℝ]) := by
    rw [hu, directMul_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hu_inv_herm : (↑u⁻¹ : Matrix f f ℍ[ℝ])ᴴ = (↑u⁻¹ : Matrix f f ℍ[ℝ]) := by
    have hmul : (↑u⁻¹ : Matrix f f ℍ[ℝ])ᴴ * (u : Matrix f f ℍ[ℝ]) = 1 := by
      have h := congrArg Matrix.conjTranspose u.mul_inv
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hu_herm] using h
    calc (↑u⁻¹ : Matrix f f ℍ[ℝ])ᴴ
        = (↑u⁻¹ : Matrix f f ℍ[ℝ])ᴴ * 1 := (Matrix.mul_one _).symm
      _ = (↑u⁻¹ : Matrix f f ℍ[ℝ])ᴴ *
            ((u : Matrix f f ℍ[ℝ]) * (↑u⁻¹ : Matrix f f ℍ[ℝ])) := by rw [Units.mul_inv]
      _ = ((↑u⁻¹ : Matrix f f ℍ[ℝ])ᴴ * (u : Matrix f f ℍ[ℝ])) *
            (↑u⁻¹ : Matrix f f ℍ[ℝ]) := by rw [Matrix.mul_assoc]
      _ = (↑u⁻¹ : Matrix f f ℍ[ℝ]) := by rw [hmul, Matrix.one_mul]
  have hu_inv_star : (↑u⁻¹ : Matrix f f ℍ[ℝ])ᵀ.map star = (↑u⁻¹ : Matrix f f ℍ[ℝ]) := by
    rw [← map_star_eq_transpose_of_conjTranspose_eq hu_inv_herm, map_star_map_star]
  have hKstar : (Kᵀ).map star = Kᴴ := by
    refine Matrix.ext fun i j ↦ ?_; simp [Matrix.conjTranspose_apply]
  have hstar : (qalsUpdateC (qcpd A B C) A B u).map star = C.map star := by
    rw [qalsUpdateC_def, unfold3_qcpd, conj_reverseMul, conj_reverseMul, conj_reverseMul,
      map_star_map_star, hu_inv_star, hKstar]
    simp only [Matrix.mul_assoc]
    have hu' : Kᴴ * K = (u : Matrix f f ℍ[ℝ]) := by rw [hu, directMul_def]
    rw [← Matrix.mul_assoc Kᴴ K, hu', Units.mul_inv, Matrix.mul_one]
  simpa only [map_star_map_star] using congrArg (Matrix.map · star) hstar

end QALSUpdates

/-! ### 3. Section 5.2: Complex Unfoldings and Stacked Coupled CONFAC Identities -/

section CALSIdentities

variable {m₁ m₂ m₃ f : Type*}

/-- Mode-1 unfolding `X^A ∈ ℂ^{m₁ × (m₃ × m₂)}` of a complex third-order tensor (matching
`\label{eqTA1}` and `main.tex:1067-1071`, with column `(i₃, i₂)` holding `X i₁ i₂ i₃`). -/
def unfold1C (X : ComplexTensor3 m₁ m₂ m₃) : Matrix m₁ (m₃ × m₂) ℂ :=
  Matrix.of fun i₁ p ↦ X i₁ p.2 p.1

theorem unfold1C_def (X : ComplexTensor3 m₁ m₂ m₃) :
    unfold1C X = Matrix.of fun i₁ p ↦ X i₁ p.2 p.1 := by rfl

@[simp] theorem unfold1C_apply (X : ComplexTensor3 m₁ m₂ m₃) (i₁ : m₁) (p : m₃ × m₂) :
    unfold1C X i₁ p = X i₁ p.2 p.1 := by rfl

/-- Mode-3 unfolding `X^C ∈ ℂ^{m₃ × (m₁ × m₂)}` of a complex third-order tensor (matching
`main.tex:1047-1048`, with column `(i₁, i₂)` holding `X i₁ i₂ i₃`). -/
def unfold3C (X : ComplexTensor3 m₁ m₂ m₃) : Matrix m₃ (m₁ × m₂) ℂ :=
  Matrix.of fun i₃ p ↦ X p.1 p.2 i₃

theorem unfold3C_def (X : ComplexTensor3 m₁ m₂ m₃) :
    unfold3C X = Matrix.of fun i₃ p ↦ X p.1 p.2 i₃ := by rfl

@[simp] theorem unfold3C_apply (X : ComplexTensor3 m₁ m₂ m₃) (i₃ : m₃) (p : m₁ × m₂) :
    unfold3C X i₃ p = X p.1 p.2 i₃ := by rfl

/-- Mode-1 unfolding identity for any complex CPD: `unfold1C ⟦U, V, W⟧ = U (W ⊙ V)ᵀ`. -/
theorem unfold1C_complexCPD3 [Fintype f]
    (U : Matrix m₁ f ℂ) (V : Matrix m₂ f ℂ) (W : Matrix m₃ f ℂ) :
    unfold1C (complexCPD3 U V W) = U * (khatriRao W V)ᵀ := by
  ext i₁ ⟨i₃, i₂⟩
  simp only [unfold1C_apply, complexCPD3_apply, Matrix.mul_apply, Matrix.transpose_apply,
    khatriRao_apply]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Mode-3 unfolding identity for any complex CPD: `unfold3C ⟦U, V, W⟧ = W (U ⊙ V)ᵀ`. -/
theorem unfold3C_complexCPD3 [Fintype f]
    (U : Matrix m₁ f ℂ) (V : Matrix m₂ f ℂ) (W : Matrix m₃ f ℂ) :
    unfold3C (complexCPD3 U V W) = W * (khatriRao U V)ᵀ := by
  ext i₃ ⟨i₁, i₂⟩
  simp only [unfold3C_apply, complexCPD3_apply, Matrix.mul_apply, Matrix.transpose_apply,
    khatriRao_apply]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma confacU_star_mul_confacPsi_inl [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (i₁ : m₁) (r : f) :
    ((confacU A).map star * confacPsi f) i₁ (Sum.inl r) = -star (Quaternion.cSnd (A i₁ r)) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma confacU_star_mul_confacPsi_inr [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (i₁ : m₁) (r : f) :
    ((confacU A).map star * confacPsi f) i₁ (Sum.inr r) = star (Quaternion.cFst (A i₁ r)) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma confacW_star_mul_confacOmega_inl [Fintype f] [DecidableEq f]
    (C : Matrix m₃ f ℍ[ℝ]) (i₃ : m₃) (r : f) :
    ((confacW C).map star * confacOmega f) i₃ (Sum.inl r) = Quaternion.cFst (C i₃ r) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma confacW_star_mul_confacOmega_inr [Fintype f] [DecidableEq f]
    (C : Matrix m₃ f ℍ[ℝ]) (i₃ : m₃) (r : f) :
    ((confacW C).map star * confacOmega f) i₃ (Sum.inr r) = -star (Quaternion.cSnd (C i₃ r)) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma complex_map_star_mul {a b c : Type*} [Fintype b]
    (M : Matrix a b ℂ) (N : Matrix b c ℂ) :
    (M * N).map star = M.map star * N.map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul, mul_comm]

private lemma complex_map_star_confacPsi [DecidableEq f] :
    (confacPsi f).map star = confacPsi f := by
  ext a b
  rcases a with r | r <;> rcases b with s | s <;> by_cases h : r = s <;>
    simp [h]

private lemma complex_map_star_confacPhi [DecidableEq f] :
    (confacPhi f).map star = confacPhi f := by
  ext r s
  rcases s with k | k <;> by_cases h : r = k <;> simp [h]

private lemma complex_map_star_ofReal (B : Matrix m₂ f ℝ) :
    (B.map Complex.ofReal).map star = B.map Complex.ofReal := by
  ext i r; simp

private lemma complex_map_star_khatriRao {a b c : Type*}
    (M : Matrix a c ℂ) (N : Matrix b c ℂ) :
    (khatriRao M N).map star = khatriRao (M.map star) (N.map star) := by
  ext ⟨i, j⟩ k
  simp

private lemma complex_map_star_transpose {a b : Type*} (M : Matrix a b ℂ) :
    (Mᵀ).map star = (M.map star)ᵀ := by
  ext i j; simp

/-- Stacked direct-adjoint identity (`main.tex:1032-1034`):
stacking `U` on top of `conj(U) Ψ` recovers the direct complex adjoint `χ_D(A)`. -/
theorem cals_stacked_adjA [Fintype f] [DecidableEq f] (A : Matrix m₁ f ℍ[ℝ]) :
    Matrix.of (fun p s ↦
      Sum.elim (confacU A · s) (((confacU A).map star * confacPsi f) · s) p) =
      directAdj A := by
  ext p s
  rcases p with i₁ | i₁ <;> rcases s with r | r
  · simp
  · simp
  · simp only [Matrix.of_apply, Sum.elim_inr]
    rw [confacU_star_mul_confacPsi_inl]; simp
  · simp only [Matrix.of_apply, Sum.elim_inr]
    rw [confacU_star_mul_confacPsi_inr]; simp

/-- Stacked reverse-adjoint identity (`main.tex:1079-1082`):
stacking `conj(W) Ω` on top of `W` recovers the reverse complex adjoint `χ_R(C)`. -/
theorem cals_stacked_adjC [Fintype f] [DecidableEq f] (C : Matrix m₃ f ℍ[ℝ]) :
    Matrix.of (fun p s ↦
      Sum.elim (((confacW C).map star * confacOmega f) · s) (confacW C · s) p) =
      reverseAdj C := by
  ext p s
  rcases p with i₃ | i₃ <;> rcases s with r | r
  · simp only [Matrix.of_apply, Sum.elim_inl]
    rw [confacW_star_mul_confacOmega_inl]; simp
  · simp only [Matrix.of_apply, Sum.elim_inl]
    rw [confacW_star_mul_confacOmega_inr]; simp
  · simp
  · simp

/-- Stacked mode-2 C-ALS matrix `T^B = [T₂^B, conj(T₁^B)] ∈ ℂ^{m₂ × ((m₁ ⊕ m₁) × m₃)}`
(`\label{Yeqc}`, `main.tex:1029-1035`). -/
def calsTB (T : QuatTensor3 m₁ m₂ m₃) : Matrix m₂ ((m₁ ⊕ m₁) × m₃) ℂ :=
  Matrix.of fun i₂ p ↦
    Sum.elim (fun i₁ ↦ unfold2C (quatTensor3CD2 T) i₂ (i₁, p.2))
      (fun i₁ ↦ star (unfold2C (quatTensor3CD1 T) i₂ (i₁, p.2))) p.1

theorem calsTB_def (T : QuatTensor3 m₁ m₂ m₃) :
    calsTB T = Matrix.of (fun i₂ p ↦
      Sum.elim (fun i₁ ↦ unfold2C (quatTensor3CD2 T) i₂ (i₁, p.2))
        (fun i₁ ↦ star (unfold2C (quatTensor3CD1 T) i₂ (i₁, p.2))) p.1) := by rfl

@[simp] theorem calsTB_apply_inl (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) (i₁ : m₁) (i₃ : m₃) :
    calsTB T i₂ (Sum.inl i₁, i₃) = unfold2C (quatTensor3CD2 T) i₂ (i₁, i₃) := by rfl

@[simp] theorem calsTB_apply_inr (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) (i₁ : m₁) (i₃ : m₃) :
    calsTB T i₂ (Sum.inr i₁, i₃) = star (unfold2C (quatTensor3CD1 T) i₂ (i₁, i₃)) := by rfl

/-- Conjugated mode-2 unfolding of `T₁` (`\label{eqTd0c}`, `main.tex:1025-1027`):
`conj(T₁^B) = B Φ (conj(U) Ψ ⊙ W)ᵀ`. -/
theorem conj_unfold2C_quatTensor3CD1_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    (unfold2C (quatTensor3CD1 (qcpd A B C))).map star =
      B.map Complex.ofReal * confacPhi f *
        (khatriRao ((confacU A).map star * confacPsi f) (confacW C))ᵀ := by
  rw [unfold2C_quatTensor3CD1_qcpd, complex_map_star_mul, complex_map_star_mul,
    complex_map_star_ofReal, complex_map_star_confacPhi, complex_map_star_transpose,
    complex_map_star_khatriRao, complex_map_star_mul, complex_map_star_confacPsi]
  have hW : ((confacW C).map star).map star = confacW C := by ext i s; simp
  rw [hW]

/-- Stacked mode-2 C-ALS factorization identity (`\label{Yeqc}`, `main.tex:1029-1035`):
`T^B = B Φ (χ_D(A) ⊙ W)ᵀ`. -/
theorem calsTB_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    calsTB (qcpd A B C) =
      B.map Complex.ofReal * confacPhi f * (khatriRao (directAdj A) (confacW C))ᵀ := by
  have h1 := conj_unfold2C_quatTensor3CD1_qcpd A B C
  have h2 := unfold2C_quatTensor3CD2_qcpd A B C
  have hadj := cals_stacked_adjA A
  ext i₂ ⟨p₁, i₃⟩
  rcases p₁ with i₁ | i₁
  · have h2' := congr_fun₂ h2 i₂ (i₁, i₃)
    rw [calsTB_apply_inl, h2', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := congr_fun₂ hadj (Sum.inl i₁) s
    simp only [Matrix.of_apply, Sum.elim_inl] at hs
    simp only [Matrix.transpose_apply, khatriRao_apply, hs]
  · have h1' := congr_fun₂ h1 i₂ (i₁, i₃)
    simp only [Matrix.map_apply] at h1'
    rw [calsTB_apply_inr, h1', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := congr_fun₂ hadj (Sum.inr i₁) s
    simp only [Matrix.of_apply, Sum.elim_inr] at hs
    simp only [Matrix.transpose_apply, khatriRao_apply, hs]

/-- Stacked mode-3 C-ALS matrix `T^C = [T₂^C, conj(T₁^C)] ∈ ℂ^{m₃ × ((m₁ ⊕ m₁) × m₂)}`
(`main.tex:1050-1055`). -/
def calsTC (T : QuatTensor3 m₁ m₂ m₃) : Matrix m₃ ((m₁ ⊕ m₁) × m₂) ℂ :=
  Matrix.of fun i₃ p ↦
    Sum.elim (fun i₁ ↦ unfold3C (quatTensor3CD2 T) i₃ (i₁, p.2))
      (fun i₁ ↦ star (unfold3C (quatTensor3CD1 T) i₃ (i₁, p.2))) p.1

theorem calsTC_def (T : QuatTensor3 m₁ m₂ m₃) :
    calsTC T = Matrix.of (fun i₃ p ↦
      Sum.elim (fun i₁ ↦ unfold3C (quatTensor3CD2 T) i₃ (i₁, p.2))
        (fun i₁ ↦ star (unfold3C (quatTensor3CD1 T) i₃ (i₁, p.2))) p.1) := by rfl

@[simp] theorem calsTC_apply_inl (T : QuatTensor3 m₁ m₂ m₃) (i₃ : m₃) (i₁ : m₁) (i₂ : m₂) :
    calsTC T i₃ (Sum.inl i₁, i₂) = unfold3C (quatTensor3CD2 T) i₃ (i₁, i₂) := by rfl

@[simp] theorem calsTC_apply_inr (T : QuatTensor3 m₁ m₂ m₃) (i₃ : m₃) (i₁ : m₁) (i₂ : m₂) :
    calsTC T i₃ (Sum.inr i₁, i₂) = star (unfold3C (quatTensor3CD1 T) i₃ (i₁, i₂)) := by rfl

/-- Mode-3 unfolding of `T₂` (`main.tex:1047`): `T₂^C = W (U ⊙ B Φ)ᵀ`. -/
theorem unfold3C_quatTensor3CD2_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    unfold3C (quatTensor3CD2 (qcpd A B C)) =
      confacW C * (khatriRao (confacU A) (B.map Complex.ofReal * confacPhi f))ᵀ := by
  rw [quatTensor3CD2_qcpd_eq_confac, unfold3C_complexCPD3, Matrix.mul_one, Matrix.mul_one]

/-- Conjugated mode-3 unfolding of `T₁` (`main.tex:1048`):
`conj(T₁^C) = W (conj(U) Ψ ⊙ B Φ)ᵀ`. -/
theorem conj_unfold3C_quatTensor3CD1_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    (unfold3C (quatTensor3CD1 (qcpd A B C))).map star =
      confacW C *
        (khatriRao ((confacU A).map star * confacPsi f) (B.map Complex.ofReal * confacPhi f))ᵀ := by
  rw [quatTensor3CD1_qcpd_eq_confac, unfold3C_complexCPD3, Matrix.mul_one, complex_map_star_mul,
    complex_map_star_transpose, complex_map_star_khatriRao, complex_map_star_mul,
    complex_map_star_confacPsi, complex_map_star_mul, complex_map_star_ofReal,
    complex_map_star_confacPhi]
  have hW : ((confacW C).map star).map star = confacW C := by ext i s; simp
  rw [hW]

/-- Stacked mode-3 C-ALS factorization identity (`main.tex:1050-1055`):
`T^C = W (χ_D(A) ⊙ B Φ)ᵀ`. -/
theorem calsTC_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    calsTC (qcpd A B C) =
      confacW C * (khatriRao (directAdj A) (B.map Complex.ofReal * confacPhi f))ᵀ := by
  have h1 := conj_unfold3C_quatTensor3CD1_qcpd A B C
  have h2 := unfold3C_quatTensor3CD2_qcpd A B C
  have hadj := cals_stacked_adjA A
  ext i₃ ⟨p₁, i₂⟩
  rcases p₁ with i₁ | i₁
  · have h2' := congr_fun₂ h2 i₃ (i₁, i₂)
    rw [calsTC_apply_inl, h2', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := congr_fun₂ hadj (Sum.inl i₁) s
    simp only [Matrix.of_apply, Sum.elim_inl] at hs
    simp only [Matrix.transpose_apply, khatriRao_apply, hs]
  · have h1' := congr_fun₂ h1 i₃ (i₁, i₂)
    simp only [Matrix.map_apply] at h1'
    rw [calsTC_apply_inr, h1', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := congr_fun₂ hadj (Sum.inr i₁) s
    simp only [Matrix.of_apply, Sum.elim_inr] at hs
    simp only [Matrix.transpose_apply, khatriRao_apply, hs]

/-- Stacked mode-1 C-ALS matrix `T^A = [T₁^A, T₂^A] ∈ ℂ^{m₁ × ((m₃ ⊕ m₃) × m₂)}`
(`main.tex:1075-1082`). -/
def calsTA (T : QuatTensor3 m₁ m₂ m₃) : Matrix m₁ ((m₃ ⊕ m₃) × m₂) ℂ :=
  Matrix.of fun i₁ p ↦
    Sum.elim (fun i₃ ↦ unfold1C (quatTensor3CD1 T) i₁ (i₃, p.2))
      (fun i₃ ↦ unfold1C (quatTensor3CD2 T) i₁ (i₃, p.2)) p.1

theorem calsTA_def (T : QuatTensor3 m₁ m₂ m₃) :
    calsTA T = Matrix.of (fun i₁ p ↦
      Sum.elim (fun i₃ ↦ unfold1C (quatTensor3CD1 T) i₁ (i₃, p.2))
        (fun i₃ ↦ unfold1C (quatTensor3CD2 T) i₁ (i₃, p.2)) p.1) := by rfl

@[simp] theorem calsTA_apply_inl (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) (i₃ : m₃) (i₂ : m₂) :
    calsTA T i₁ (Sum.inl i₃, i₂) = unfold1C (quatTensor3CD1 T) i₁ (i₃, i₂) := by rfl

@[simp] theorem calsTA_apply_inr (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) (i₃ : m₃) (i₂ : m₂) :
    calsTA T i₁ (Sum.inr i₃, i₂) = unfold1C (quatTensor3CD2 T) i₁ (i₃, i₂) := by rfl

/-- Mode-1 unfolding of `T₁` (`\label{eqTA1}`, `main.tex:1067-1069`):
`T₁^A = U (conj(W) Ω ⊙ B Φ)ᵀ`. -/
theorem unfold1C_quatTensor3CD1_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    unfold1C (quatTensor3CD1 (qcpd A B C)) =
      confacU A *
        (khatriRao ((confacW C).map star * confacOmega f)
          (B.map Complex.ofReal * confacPhi f))ᵀ := by
  ext i₁ ⟨i₃, i₂⟩
  rw [unfold1C_apply, quatTensor3CD1_qcpd_eq_confac, complexCPD3_apply, Matrix.mul_one,
    Matrix.mul_apply]
  simp only [Matrix.transpose_apply, khatriRao_apply, Fintype.sum_sum_type,
    confacU_mul_confacPsi_inl, confacU_mul_confacPsi_inr, confacU_inl, confacU_inr,
    mul_confacPhi_inl, mul_confacPhi_inr, Matrix.map_apply, confacW_inl, confacW_inr, star_star,
    confacW_star_mul_confacOmega_inl, confacW_star_mul_confacOmega_inr]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Mode-1 unfolding of `T₂` (`main.tex:1070-1071`):
`T₂^A = U (W ⊙ B Φ)ᵀ`. -/
theorem unfold1C_quatTensor3CD2_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    unfold1C (quatTensor3CD2 (qcpd A B C)) =
      confacU A * (khatriRao (confacW C) (B.map Complex.ofReal * confacPhi f))ᵀ := by
  rw [quatTensor3CD2_qcpd_eq_confac, unfold1C_complexCPD3, Matrix.mul_one, Matrix.mul_one]

/-- Stacked mode-1 C-ALS factorization identity (`main.tex:1075-1082`):
`T^A = U (χ_R(C) ⊙ B Φ)ᵀ`. -/
theorem calsTA_qcpd [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ]) :
    calsTA (qcpd A B C) =
      confacU A * (khatriRao (reverseAdj C) (B.map Complex.ofReal * confacPhi f))ᵀ := by
  have h1 := unfold1C_quatTensor3CD1_qcpd A B C
  have h2 := unfold1C_quatTensor3CD2_qcpd A B C
  have hadj := cals_stacked_adjC C
  ext i₁ ⟨p₃, i₂⟩
  rcases p₃ with i₃ | i₃
  · have h1' := congr_fun₂ h1 i₁ (i₃, i₂)
    rw [calsTA_apply_inl, h1', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := congr_fun₂ hadj (Sum.inl i₃) s
    simp only [Matrix.of_apply, Sum.elim_inl] at hs
    simp only [Matrix.transpose_apply, khatriRao_apply, hs]
  · have h2' := congr_fun₂ h2 i₁ (i₃, i₂)
    rw [calsTA_apply_inr, h2', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := congr_fun₂ hadj (Sum.inr i₃) s
    simp only [Matrix.of_apply, Sum.elim_inr] at hs
    simp only [Matrix.transpose_apply, khatriRao_apply, hs]

end CALSIdentities

/-! ### 4. Section 5.2: Moore–Penrose Optimality, C-ALS Estimates, and Exact Factor Recovery -/

section CALSEstimates

variable {p q r m₁ m₂ m₃ f : Type*}

/-- Squared Frobenius norm `‖Z‖_F^2 = ∑_{i, j} ‖Z_{i, j}‖^2` of a complex matrix. -/
noncomputable def complexFrobNormSq [Fintype p] [Fintype q] (Z : Matrix p q ℂ) : ℝ :=
  ∑ i, ∑ j, ‖Z i j‖ ^ 2

theorem complexFrobNormSq_def [Fintype p] [Fintype q] (Z : Matrix p q ℂ) :
    complexFrobNormSq Z = ∑ i, ∑ j, ‖Z i j‖ ^ 2 := by rfl

theorem complexFrobNormSq_nonneg [Fintype p] [Fintype q] (Z : Matrix p q ℂ) :
    0 ≤ complexFrobNormSq Z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem complexFrobNormSq_eq_zero_iff [Fintype p] [Fintype q] (Z : Matrix p q ℂ) :
    complexFrobNormSq Z = 0 ↔ Z = 0 := by
  rw [complexFrobNormSq_def]
  constructor
  · intro h
    ext i j
    have hi : ∑ j', ‖Z i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
    have hij : ‖Z i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; simp

private lemma complex_norm_add_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (b * star a).re + ‖b‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma mul_pinv_eq_one_of_rank_eq_card [Fintype r] [Fintype q] [DecidableEq r]
    {M : Matrix r q ℂ} (hrank : M.rank = Fintype.card r) :
    M * M.pinv = 1 := by
  have hunit : IsUnit (M * Mᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card M).mpr hrank
  have hinj : Function.Injective M.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mp hunit
  have hdet : IsUnit (M * Mᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet]

/-- Pythagorean decomposition for right-sided complex matrix least squares via the
Moore–Penrose pseudoinverse (valid without any rank assumption on `M`):
`‖Y - X M‖_F^2 = ‖Y - (Y M⁺) M‖_F^2 + ‖(Y M⁺ - X) M‖_F^2`. -/
theorem pinv_right_leastSquares_pythagoras [Fintype p] [Fintype q] [Fintype r]
    (Y : Matrix p q ℂ) (M : Matrix r q ℂ) (X : Matrix p r ℂ) :
    complexFrobNormSq (Y - X * M) =
      complexFrobNormSq (Y - Y * M.pinv * M) +
        complexFrobNormSq ((Y * M.pinv - X) * M) := by
  set R : Matrix p q ℂ := Y - Y * M.pinv * M
  set E : Matrix p q ℂ := (Y * M.pinv - X) * M
  have hsplit : Y - X * M = R + E := by
    simp only [R, E, Matrix.sub_mul]
    abel
  have hMR : M * Rᴴ = 0 := by
    have hHerm : (M.pinv * M)ᴴ = M.pinv * M := (Matrix.isHermitian_pinv_mul M).eq
    calc M * Rᴴ
        = M * (Yᴴ - (Y * (M.pinv * M))ᴴ) := by
            simp only [R, Matrix.conjTranspose_sub, Matrix.mul_assoc]
      _ = M * (Yᴴ - (M.pinv * M)ᴴ * Yᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = M * Yᴴ - (M * M.pinv * M) * Yᴴ := by
            rw [hHerm, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self]
  have hER : E * Rᴴ = 0 := by
    rw [show E * Rᴴ = (Y * M.pinv - X) * (M * Rᴴ) by simp only [E, Matrix.mul_assoc],
      hMR, Matrix.mul_zero]
  have hcross : ∑ i : p, ∑ j : q, (E i j * star (R i j)).re = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have htr : ∑ j : q, E i j * star (R i j) = (E * Rᴴ) i i := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hsum : ∑ j : q, (E i j * star (R i j)).re = ((E * Rᴴ) i i).re := by
      rw [← htr, Complex.re_sum]
    rw [hsum, hER, Matrix.zero_apply, Complex.zero_re]
  rw [hsplit, complexFrobNormSq_def, complexFrobNormSq_def, complexFrobNormSq_def]
  simp only [Matrix.add_apply, complex_norm_add_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross, mul_zero, add_zero]

/-- Global least-squares optimality of the right-sided Moore–Penrose estimate `Xhat = Y * M.pinv`
over all `X : Matrix p r ℂ` (valid even when `M` is rank-deficient). -/
theorem pinv_right_leastSquares_optimal [Fintype p] [Fintype q] [Fintype r]
    (Y : Matrix p q ℂ) (M : Matrix r q ℂ) (X : Matrix p r ℂ) :
    complexFrobNormSq (Y - Y * M.pinv * M) ≤ complexFrobNormSq (Y - X * M) := by
  rw [pinv_right_leastSquares_pythagoras Y M X]
  linarith [complexFrobNormSq_nonneg ((Y * M.pinv - X) * M)]

/-- Exact recovery by the right-sided Moore–Penrose pseudoinverse: if `Y = X * M` and `M` has
full row rank `M.rank = Fintype.card r`, then `Y * M.pinv = X`. -/
theorem pinv_right_exact_recovery [Fintype q] [Fintype r]
    {X : Matrix p r ℂ} {M : Matrix r q ℂ} {Y : Matrix p q ℂ}
    (hY : Y = X * M) (hrank : M.rank = Fintype.card r) :
    Y * M.pinv = X := by
  classical
  rw [hY, Matrix.mul_assoc, mul_pinv_eq_one_of_rank_eq_card hrank, Matrix.mul_one]

/-- C-ALS least-squares estimate of `B` (`\label{eqBe}`, `main.tex:1038-1041`):
`Bhat = T^B (Φ (χ_D(A) ⊙ W)ᵀ)⁺`. -/
noncomputable def calsEstB [Fintype m₁] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (W : Matrix m₃ (f ⊕ f) ℂ) :
    Matrix m₂ f ℂ :=
  calsTB T * (confacPhi f * (khatriRao (directAdj A) W)ᵀ).pinv

theorem calsEstB_def [Fintype m₁] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (W : Matrix m₃ (f ⊕ f) ℂ) :
    calsEstB T A W = calsTB T * (confacPhi f * (khatriRao (directAdj A) W)ᵀ).pinv := by rfl

/-- C-ALS least-squares estimate of `W` (`\label{eqCe}`, `main.tex:1058-1061`):
`What = T^C ((χ_D(A) ⊙ B Φ)ᵀ)⁺`. -/
noncomputable def calsEstW [Fintype m₁] [Fintype m₂] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℂ) :
    Matrix m₃ (f ⊕ f) ℂ :=
  calsTC T * (khatriRao (directAdj A) (B * confacPhi f))ᵀ.pinv

theorem calsEstW_def [Fintype m₁] [Fintype m₂] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℂ) :
    calsEstW T A B = calsTC T * (khatriRao (directAdj A) (B * confacPhi f))ᵀ.pinv := by rfl

/-- C-ALS least-squares estimate of `U` (`\label{eqAe}`, `main.tex:1085-1088`):
`Uhat = T^A ((χ_R(C) ⊙ B Φ)ᵀ)⁺`. -/
noncomputable def calsEstU [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (B : Matrix m₂ f ℂ) (C : Matrix m₃ f ℍ[ℝ]) :
    Matrix m₁ (f ⊕ f) ℂ :=
  calsTA T * (khatriRao (reverseAdj C) (B * confacPhi f))ᵀ.pinv

theorem calsEstU_def [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (B : Matrix m₂ f ℂ) (C : Matrix m₃ f ℍ[ℝ]) :
    calsEstU T B C = calsTA T * (khatriRao (reverseAdj C) (B * confacPhi f))ᵀ.pinv := by rfl

/-- Global least-squares optimality of `calsEstB` (`\label{eqBe}`, `main.tex:1038-1041`). -/
theorem calsEstB_optimal [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (W : Matrix m₃ (f ⊕ f) ℂ)
    (Bhat : Matrix m₂ f ℂ) :
    complexFrobNormSq
      (calsTB T - calsEstB T A W * (confacPhi f * (khatriRao (directAdj A) W)ᵀ)) ≤
      complexFrobNormSq
        (calsTB T - Bhat * (confacPhi f * (khatriRao (directAdj A) W)ᵀ)) :=
  pinv_right_leastSquares_optimal (calsTB T)
    (confacPhi f * (khatriRao (directAdj A) W)ᵀ) Bhat

/-- Global least-squares optimality of `calsEstW` (`\label{eqCe}`, `main.tex:1058-1061`). -/
theorem calsEstW_optimal [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℂ)
    (What : Matrix m₃ (f ⊕ f) ℂ) :
    complexFrobNormSq
      (calsTC T - calsEstW T A B * (khatriRao (directAdj A) (B * confacPhi f))ᵀ) ≤
      complexFrobNormSq
        (calsTC T - What * (khatriRao (directAdj A) (B * confacPhi f))ᵀ) :=
  pinv_right_leastSquares_optimal (calsTC T)
    (khatriRao (directAdj A) (B * confacPhi f))ᵀ What

/-- Global least-squares optimality of `calsEstU` (`\label{eqAe}`, `main.tex:1085-1088`). -/
theorem calsEstU_optimal [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (T : QuatTensor3 m₁ m₂ m₃) (B : Matrix m₂ f ℂ) (C : Matrix m₃ f ℍ[ℝ])
    (Uhat : Matrix m₁ (f ⊕ f) ℂ) :
    complexFrobNormSq
      (calsTA T - calsEstU T B C * (khatriRao (reverseAdj C) (B * confacPhi f))ᵀ) ≤
      complexFrobNormSq
        (calsTA T - Uhat * (khatriRao (reverseAdj C) (B * confacPhi f))ᵀ) :=
  pinv_right_leastSquares_optimal (calsTA T)
    (khatriRao (reverseAdj C) (B * confacPhi f))ᵀ Uhat

/-- Exact recovery of `B` by `calsEstB` on `T = ⟦A, B, C⟧` when `Φ (χ_D(A) ⊙ W)ᵀ` has full row
rank (`\label{eqBe}`, `main.tex:1038-1041`). -/
theorem calsEstB_exact_recovery [Fintype m₁] [Fintype m₃] [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (hrank : (confacPhi f * (khatriRao (directAdj A) (confacW C))ᵀ).rank = Fintype.card f) :
    calsEstB (qcpd A B C) A (confacW C) = B.map Complex.ofReal := by
  rw [calsEstB_def]
  exact pinv_right_exact_recovery
    (by rw [calsTB_qcpd, Matrix.mul_assoc]) hrank

/-- Exact recovery of `confacW C` by `calsEstW` on `T = ⟦A, B, C⟧` when `(χ_D(A) ⊙ B Φ)ᵀ` has
full row rank (`\label{eqCe}`, `main.tex:1058-1061`). -/
theorem calsEstW_exact_recovery [Fintype m₁] [Fintype m₂] [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (hrank : (khatriRao (directAdj A) (B.map Complex.ofReal * confacPhi f))ᵀ.rank =
      Fintype.card (f ⊕ f)) :
    calsEstW (qcpd A B C) A (B.map Complex.ofReal) = confacW C := by
  rw [calsEstW_def]
  exact pinv_right_exact_recovery (calsTC_qcpd A B C) hrank

/-- Exact recovery of `confacU A` by `calsEstU` on `T = ⟦A, B, C⟧` when `(χ_R(C) ⊙ B Φ)ᵀ` has
full row rank (`\label{eqAe}`, `main.tex:1085-1088`). -/
theorem calsEstU_exact_recovery [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (hrank : (khatriRao (reverseAdj C) (B.map Complex.ofReal * confacPhi f))ᵀ.rank =
      Fintype.card (f ⊕ f)) :
    calsEstU (qcpd A B C) (B.map Complex.ofReal) C = confacU A := by
  rw [calsEstU_def]
  exact pinv_right_exact_recovery (calsTA_qcpd A B C) hrank

/-- Recover a quaternion factor matrix `A = A₁ + A₂ j` from its coupled CONFAC matrix
`U = [A₁, A₂]` (`main.tex:1092`). -/
def recoverAFromConfacU (U : Matrix m₁ (f ⊕ f) ℂ) : Matrix m₁ f ℍ[ℝ] :=
  Matrix.of fun i₁ r ↦
    Quaternion.ofComplex (U i₁ (Sum.inl r)) +
      Quaternion.ofComplex (U i₁ (Sum.inr r)) * ⟨0, 0, 1, 0⟩

theorem recoverAFromConfacU_def (U : Matrix m₁ (f ⊕ f) ℂ) :
    recoverAFromConfacU U = Matrix.of (fun i₁ r ↦
      Quaternion.ofComplex (U i₁ (Sum.inl r)) +
        Quaternion.ofComplex (U i₁ (Sum.inr r)) * ⟨0, 0, 1, 0⟩) := by rfl

@[simp] theorem recoverAFromConfacU_apply (U : Matrix m₁ (f ⊕ f) ℂ) (i₁ : m₁) (r : f) :
    recoverAFromConfacU U i₁ r =
      Quaternion.ofComplex (U i₁ (Sum.inl r)) +
        Quaternion.ofComplex (U i₁ (Sum.inr r)) * ⟨0, 0, 1, 0⟩ := by rfl

/-- Recover a quaternion factor matrix `C = C₁ + C₂ j` from its coupled CONFAC matrix
`W = [C₂, conj(C₁)]` (`main.tex:1092`). -/
def recoverCFromConfacW (W : Matrix m₃ (f ⊕ f) ℂ) : Matrix m₃ f ℍ[ℝ] :=
  Matrix.of fun i₃ r ↦
    Quaternion.ofComplex (star (W i₃ (Sum.inr r))) +
      Quaternion.ofComplex (W i₃ (Sum.inl r)) * ⟨0, 0, 1, 0⟩

theorem recoverCFromConfacW_def (W : Matrix m₃ (f ⊕ f) ℂ) :
    recoverCFromConfacW W = Matrix.of (fun i₃ r ↦
      Quaternion.ofComplex (star (W i₃ (Sum.inr r))) +
        Quaternion.ofComplex (W i₃ (Sum.inl r)) * ⟨0, 0, 1, 0⟩) := by rfl

@[simp] theorem recoverCFromConfacW_apply (W : Matrix m₃ (f ⊕ f) ℂ) (i₃ : m₃) (r : f) :
    recoverCFromConfacW W i₃ r =
      Quaternion.ofComplex (star (W i₃ (Sum.inr r))) +
        Quaternion.ofComplex (W i₃ (Sum.inl r)) * ⟨0, 0, 1, 0⟩ := by rfl

/-- Exact left-inverse identity `recoverAFromConfacU (confacU A) = A` (`main.tex:1092`). -/
@[simp] theorem recoverAFromConfacU_confacU (A : Matrix m₁ f ℍ[ℝ]) :
    recoverAFromConfacU (confacU A) = A := by
  refine Matrix.ext fun i₁ r ↦ ?_
  simp only [recoverAFromConfacU_apply, confacU_inl, confacU_inr]
  exact Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (A i₁ r)

/-- Exact right-inverse identity `confacU (recoverAFromConfacU U) = U`. -/
@[simp] theorem confacU_recoverAFromConfacU (U : Matrix m₁ (f ⊕ f) ℂ) :
    confacU (recoverAFromConfacU U) = U := by
  ext i₁ s
  rcases s with r | r <;>
    simp [recoverAFromConfacU_apply, Quaternion.cFst_add, Quaternion.cSnd_add]

/-- Exact left-inverse identity `recoverCFromConfacW (confacW C) = C` (`main.tex:1092`). -/
@[simp] theorem recoverCFromConfacW_confacW (C : Matrix m₃ f ℍ[ℝ]) :
    recoverCFromConfacW (confacW C) = C := by
  refine Matrix.ext fun i₃ r ↦ ?_
  simp only [recoverCFromConfacW_apply, confacW_inl, confacW_inr, star_star]
  exact Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (C i₃ r)

/-- Exact right-inverse identity `confacW (recoverCFromConfacW W) = W`. -/
@[simp] theorem confacW_recoverCFromConfacW (W : Matrix m₃ (f ⊕ f) ℂ) :
    confacW (recoverCFromConfacW W) = W := by
  ext i₃ s
  rcases s with r | r <;>
    simp [recoverCFromConfacW_apply, Quaternion.cFst_add, Quaternion.cSnd_add]

/-- End-to-end exact recovery of the quaternion factor `A` from the C-ALS update `calsEstU`. -/
theorem recoverAFromConfacU_calsEstU_exact [Fintype m₂] [Fintype m₃] [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (hrank : (khatriRao (reverseAdj C) (B.map Complex.ofReal * confacPhi f))ᵀ.rank =
      Fintype.card (f ⊕ f)) :
    recoverAFromConfacU (calsEstU (qcpd A B C) (B.map Complex.ofReal) C) = A := by
  rw [calsEstU_exact_recovery A B C hrank, recoverAFromConfacU_confacU]

/-- End-to-end exact recovery of the quaternion factor `C` from the C-ALS update `calsEstW`. -/
theorem recoverCFromConfacW_calsEstW_exact [Fintype m₁] [Fintype m₂] [Fintype f] [DecidableEq f]
    (A : Matrix m₁ f ℍ[ℝ]) (B : Matrix m₂ f ℝ) (C : Matrix m₃ f ℍ[ℝ])
    (hrank : (khatriRao (directAdj A) (B.map Complex.ofReal * confacPhi f))ᵀ.rank =
      Fintype.card (f ⊕ f)) :
    recoverCFromConfacW (calsEstW (qcpd A B C) A (B.map Complex.ofReal)) = C := by
  rw [calsEstW_exact_recovery A B C hrank, recoverCFromConfacW_confacW]

end CALSEstimates

end Papers.arxiv_2412_05409

end
