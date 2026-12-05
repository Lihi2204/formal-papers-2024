module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy Wathen, "A note on indefinite matrix
   splitting and preconditioning", arXiv:2412.01554, https://arxiv.org/abs/2412.01554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01554.SplittingInertia

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Numerical 5x5 Indefinite Splitting Example and Reciprocal Eigenvalue Correction

Formalizes the `5 × 5` symmetric indefinite numerical example `A₅, M₅` (`arXiv:2412.01554`,
`indefsplit_revised.tex`, lines 404–442, 464–466): integer congruence proofs of inertias
`(3, 0, 2)` and `(2, 0, 3)` (`p = 3, n = 2, r = -1, p = n - r`), non-contraction, exact
characteristic polynomials of `M₅R⁻¹ * A₅R` and `A₅R⁻¹ * M₅R`, root isolation (`s = 1, t = 0`),
homotopy crossings `θ̂ = λ / (λ - 1)`, a non-real complex eigenvalue pair, and the reciprocal
eigenvalue erratum (`-2.4405, -0.2468, -0.0506, 1.7245 ± 0.8315 i` belong to `A₅⁻¹ * M₅` rather
than `M₅⁻¹ * A₅`).

Main declarations: `example5_A_inertia`, `example5_M_inertia`, `example5_inertia_parameters`,
`example5_splitting_not_contractive`, `example5_charpoly_inv_M_mul_A`,
`example5_charpoly_inv_A_mul_M`, `example5_charpoly_sign_on_intervals`,
`example5_no_nonneg_real_eigenvalues`, `example5_charpoly_strictMono_intervals`,
`example5_three_neg_real_eigenvalues`, and `example5_paper_eigenvalues_erratum`.
-/

public section

namespace Papers.arxiv_2412_01554

open Filter Matrix Polynomial
open scoped ComplexOrder Finset InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Matrix Definitions and Integer Congruence Helpers -/

/-- Exact rational `5 × 5` matrix `A₅` from the numerical example. -/
@[expose] def A₅Q : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![
  ![33/100, -5/100, -29/100, 1/100, 1/100], ![-5/100, 36/100, -11/100, -22/100, -19/100],
  ![-29/100, -11/100, -32/100, 11/100, -1/100], ![1/100, -22/100, 11/100, 49/100, -12/100],
  ![1/100, -19/100, -1/100, -12/100, 18/100]]

/-- Definitional formula for `A₅Q`. -/
theorem A₅Q_def : A₅Q = Matrix.of ![
    ![33/100, -5/100, -29/100, 1/100, 1/100], ![-5/100, 36/100, -11/100, -22/100, -19/100],
    ![-29/100, -11/100, -32/100, 11/100, -1/100], ![1/100, -22/100, 11/100, 49/100, -12/100],
    ![1/100, -19/100, -1/100, -12/100, 18/100]] := rfl

/-- Exact rational `5 × 5` matrix `M₅` from the numerical example. -/
@[expose] def M₅Q : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![
  ![14/100, 10/100, 25/100, 9/100, -28/100], ![10/100, -7/100, 2/100, 8/100, -11/100],
  ![25/100, 2/100, 49/100, -11/100, -23/100], ![9/100, 8/100, -11/100, 24/100, -34/100],
  ![-28/100, -11/100, -23/100, -34/100, 35/100]]

/-- Definitional formula for `M₅Q`. -/
theorem M₅Q_def : M₅Q = Matrix.of ![
    ![14/100, 10/100, 25/100, 9/100, -28/100], ![10/100, -7/100, 2/100, 8/100, -11/100],
    ![25/100, 2/100, 49/100, -11/100, -23/100], ![9/100, 8/100, -11/100, 24/100, -34/100],
    ![-28/100, -11/100, -23/100, -34/100, 35/100]] := rfl

/-- Real cast of `A₅Q`. -/
@[expose] def A₅R : Matrix (Fin 5) (Fin 5) ℝ := A₅Q.map ((↑) : ℚ → ℝ)

/-- Definitional formula for `A₅R`. -/
theorem A₅R_def : A₅R = A₅Q.map ((↑) : ℚ → ℝ) := rfl

/-- Entrywise evaluation of `A₅R`. -/
@[simp] theorem A₅R_apply (i j : Fin 5) : A₅R i j = (A₅Q i j : ℝ) := rfl

/-- Real cast of `M₅Q`. -/
@[expose] def M₅R : Matrix (Fin 5) (Fin 5) ℝ := M₅Q.map ((↑) : ℚ → ℝ)

/-- Definitional formula for `M₅R`. -/
theorem M₅R_def : M₅R = M₅Q.map ((↑) : ℚ → ℝ) := rfl

/-- Entrywise evaluation of `M₅R`. -/
@[simp] theorem M₅R_apply (i j : Fin 5) : M₅R i j = (M₅Q i j : ℝ) := rfl

private lemma A₅Q_isSymm : A₅Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma M₅Q_isSymm : M₅Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `A₅R` is real symmetric (`IsHermitian`). -/
theorem A₅R_isHermitian : A₅R.IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, A₅R_apply]
  exact congrArg ((↑) : ℚ → ℝ) (congrFun (congrFun A₅Q_isSymm i) j)

/-- `M₅R` is real symmetric (`IsHermitian`). -/
theorem M₅R_isHermitian : M₅R.IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, M₅R_apply]
  exact congrArg ((↑) : ℚ → ℝ) (congrFun (congrFun M₅Q_isSymm i) j)

private def A₅Z : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![33, -5, -29, 1, 1], ![-5, 36, -11, -22, -19], ![-29, -11, -32, 11, -1],
  ![1, -22, 11, 49, -12], ![1, -19, -1, -12, 18]]

private def M₅Z : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![14, 10, 25, 9, -28], ![10, -7, 2, 8, -11], ![25, 2, 49, -11, -23],
  ![9, 8, -11, 24, -34], ![-28, -11, -23, -34, 35]]

private def UA : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 0, 0, 0], ![5, 33, 0, 0, 0], ![1099, 508, 1163, 0, 0],
  ![7318, 47481, 2716, 74675, 0], ![-15731, 2407941, -279776, 1793637, 2651687]]

private def dA : Fin 5 → ℤ := ![33, 38379, -86847025, 198014726725, -51124822348944]

private def UM : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 0, 0, 0], ![-5, 7, 0, 0, 0], ![-65, -74, 66, 0, 0],
  ![-8788, -5914, 5709, 4383, 0], ![131303, 83869, -24069, 30789, 84011]]

private def dM : Fin 5 → ℤ := ![14, -693, 96426, -368220213, -180783018867]

private lemma A₅Z_map_real : A₅Z.map (Int.castRingHom ℝ) = (100 : ℝ) • A₅R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A₅Z, A₅R, A₅Q] <;> norm_num

private lemma M₅Z_map_real : M₅Z.map (Int.castRingHom ℝ) = (100 : ℝ) • M₅R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M₅Z, M₅R, M₅Q] <;> norm_num

private lemma posInertia_congr_eq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.posInertia = hB.posInertia := by subst h; rfl

private lemma negInertia_congr_eq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.negInertia = hB.negInertia := by subst h; rfl

private lemma inertia_of_int_congr {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : A.IsHermitian)
    {AZ U : Matrix (Fin 5) (Fin 5) ℤ} {d : Fin 5 → ℤ}
    (hAZ : AZ.map (Int.castRingHom ℝ) = (100 : ℝ) • A)
    (hUtri : U.IsLowerTriangular) (hUdiag : ∀ i, U i i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hfact : U * AZ * Uᵀ = Matrix.diagonal d) :
    IsUnit A ∧ hA.posInertia = #{i : Fin 5 | 0 < d i} ∧ A.nullity = 0 ∧
      hA.negInertia = #{i : Fin 5 | d i < 0} ∧
      (∏ i : Fin 5, U i i) ^ 2 * AZ.det = ∏ i : Fin 5, d i := by
  have hdetZ : (∏ i : Fin 5, U i i) ^ 2 * AZ.det = ∏ i : Fin 5, d i := by
    have h := congrArg Matrix.det hfact
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Matrix.det_of_isLowerTriangular U hUtri] at h
    rw [← h]; ring
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let UR : Matrix (Fin 5) (Fin 5) ℝ := U.map f
  let dR : Fin 5 → ℝ := fun i ↦ (d i : ℝ) / 100
  have hURu : IsUnit UR.det := by
    rw [Matrix.det_of_isLowerTriangular UR fun i j hij ↦ by
      simpa [UR, f] using congrArg ((↑) : ℤ → ℝ) (hUtri hij)]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.cast_ne_zero.mpr (hUdiag i)).isUnit
  have hfactR : UR * A * URᴴ = Matrix.diagonal dR := by
    have h1 := congrArg (Matrix.map · f) hfact
    have hDmap : (Matrix.diagonal d).map f = Matrix.diagonal (fun i ↦ f (d i)) := by
      ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [Matrix.map_mul, Matrix.map_mul, hDmap, Matrix.transpose_map, hAZ] at h1
    have hL : (100 : ℝ) • (UR * A * URᴴ) = UR * ((100 : ℝ) • A) * URᵀ := by
      simp only [UR, f, conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul]
    have hR : Matrix.diagonal (fun i ↦ f (d i)) = (100 : ℝ) • Matrix.diagonal dR := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, dR, f]
      split_ifs <;> simp; ring
    exact (smul_right_inj (by norm_num : (100 : ℝ) ≠ 0)).mp (by rw [hL, ← hR]; exact h1)
  have hAdet_ne : A.det ≠ 0 := fun h0 ↦ by
    have hDdet : (Matrix.diagonal dR).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        div_ne_zero (Int.cast_ne_zero.mpr (hd i)) (by norm_num)
    exact hDdet (by rw [← hfactR, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul])
  let hD : (Matrix.diagonal dR).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint dR (by ext i; simp)
  have hpos : hA.posInertia = #{i : Fin 5 | 0 < d i} := by
    rw [← hA.posInertia_congr hURu,
      posInertia_congr_eq hfactR (Matrix.isHermitian_mul_mul_conjTranspose UR hA) hD,
      Matrix.IsHermitian.posInertia_diagonal]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change 0 < (d i : ℝ) / 100 ↔ 0 < d i
    rw [div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 100), Int.cast_pos]
  have hneg : hA.negInertia = #{i : Fin 5 | d i < 0} := by
    rw [← hA.negInertia_congr hURu,
      negInertia_congr_eq hfactR (Matrix.isHermitian_mul_mul_conjTranspose UR hA) hD,
      Matrix.IsHermitian.negInertia_diagonal]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (d i : ℝ) / 100 < 0 ↔ d i < 0
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), zero_mul, Int.cast_lt_zero]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hAdet_ne.isUnit, hpos,
    (Matrix.nullity_eq_zero_iff_det_ne_zero _).mpr hAdet_ne, hneg, hdetZ⟩

/-! ### 2. Exact Inertias (`p = 3, n = 2, r = -1`) and Non-Contraction -/

private lemma example5_A_inertia_det (hA : A₅R.IsHermitian) :
    (IsUnit A₅R ∧ hA.posInertia = 3 ∧ A₅R.nullity = 0 ∧ hA.negInertia = 2) ∧
      A₅Z.det = 19280112 := by
  obtain ⟨hAu, hpos, hnull, hneg, hdetZ⟩ := inertia_of_int_congr hA A₅Z_map_real
    (by decide : UA.IsLowerTriangular) (by decide : ∀ i : Fin 5, UA i i ≠ 0)
    (by decide : ∀ i : Fin 5, dA i ≠ 0) (by decide : UA * A₅Z * UAᵀ = Matrix.diagonal dA)
  rw [(by decide : (∏ i : Fin 5, UA i i) ^ 2 = (1 * 33 * 1163 * 74675 * 2651687 : ℤ) ^ 2),
    (by decide : (∏ i : Fin 5, dA i) =
      (33 * 38379 * -86847025 * 198014726725 * -51124822348944 : ℤ))] at hdetZ
  exact ⟨⟨hAu, hpos.trans (by decide : #{i : Fin 5 | 0 < dA i} = 3), hnull,
    hneg.trans (by decide : #{i : Fin 5 | dA i < 0} = 2)⟩, by linarith⟩

private lemma example5_M_inertia_det (hM : M₅R.IsHermitian) :
    (IsUnit M₅R ∧ hM.posInertia = 2 ∧ M₅R.nullity = 0 ∧ hM.negInertia = 3) ∧
      M₅Z.det = -2151897 := by
  obtain ⟨hMu, hpos, hnull, hneg, hdetZ⟩ := inertia_of_int_congr hM M₅Z_map_real
    (by decide : UM.IsLowerTriangular) (by decide : ∀ i : Fin 5, UM i i ≠ 0)
    (by decide : ∀ i : Fin 5, dM i ≠ 0) (by decide : UM * M₅Z * UMᵀ = Matrix.diagonal dM)
  rw [(by decide : (∏ i : Fin 5, UM i i) ^ 2 = (1 * 7 * 66 * 4383 * 84011 : ℤ) ^ 2),
    (by decide : (∏ i : Fin 5, dM i) =
      (14 * -693 * 96426 * -368220213 * -180783018867 : ℤ))] at hdetZ
  exact ⟨⟨hMu, hpos.trans (by decide : #{i : Fin 5 | 0 < dM i} = 2), hnull,
    hneg.trans (by decide : #{i : Fin 5 | dM i < 0} = 3)⟩, by linarith⟩

/-- Exact inertia `(3, 0, 2)` and invertibility of `A₅R` via integer congruence. -/
theorem example5_A_inertia (hA : A₅R.IsHermitian) :
    IsUnit A₅R ∧ hA.posInertia = 3 ∧ A₅R.nullity = 0 ∧ hA.negInertia = 2 :=
  (example5_A_inertia_det hA).1

/-- Exact inertia `(2, 0, 3)` and invertibility of `M₅R` via integer congruence. -/
theorem example5_M_inertia (hM : M₅R.IsHermitian) :
    IsUnit M₅R ∧ hM.posInertia = 2 ∧ M₅R.nullity = 0 ∧ hM.negInertia = 3 :=
  (example5_M_inertia_det hM).1

/-- Matching the inertia parameters `p = 3`, `n = 2`, `r = -1`, `p = n - r`, and
`inertia(A₅R) = inertia(-M₅R)`. -/
theorem example5_inertia_parameters (hA : A₅R.IsHermitian) (hM : M₅R.IsHermitian) :
    let p := hA.posInertia; let n := hA.negInertia
    let r : ℤ := (hM.posInertia : ℤ) - (p : ℤ)
    p = 3 ∧ n = 2 ∧ r = -1 ∧ (p : ℤ) = (n : ℤ) - r ∧
      (hM.posInertia : ℤ) = (p : ℤ) + r ∧ (hM.negInertia : ℤ) = (n : ℤ) - r ∧
      hA.posInertia = hM.neg.posInertia ∧ A₅R.nullity = (-M₅R).nullity ∧
      hA.negInertia = hM.neg.negInertia := by
  obtain ⟨_, hp, hAn, hn⟩ := example5_A_inertia hA
  obtain ⟨_, hMp, hMn, hMn_neg⟩ := example5_M_inertia hM
  exact ⟨hp, hn, by omega, by omega, by omega, by omega,
    by rw [hM.posInertia_neg, hp, hMn_neg], by rw [Matrix.nullity_neg, hAn, hMn],
    by rw [hM.negInertia_neg, hn, hMp]⟩

/-- By the Main Lemma, the splitting `A₅R = M₅R - (M₅R - A₅R)` is non-contractive. -/
theorem example5_splitting_not_contractive :
    let N := M₅R - A₅R
    A₅R.IsMatrixSplitting M₅R N ∧
      ¬ (∀ b x₀ : Fin 5 → ℝ,
          Tendsto (fun k : ℕ ↦ (splittingStep M₅R N b)^[k] x₀) atTop (nhds (A₅R⁻¹ *ᵥ b))) ∧
      1 < ‖splittingIterMatrix M₅R N‖ := by
  intro N
  have hA := A₅R_isHermitian; have hM := M₅R_isHermitian
  obtain ⟨hAu, hp, _, _⟩ := example5_A_inertia hA
  obtain ⟨hMu, hMp, _, _⟩ := example5_M_inertia hM
  have hsplit : A₅R.IsMatrixSplitting M₅R N := Matrix.isMatrixSplitting_iff.mpr ⟨hMu, by simp [N]⟩
  exact ⟨hsplit, mainLemma_not_contractive_of_inertia_ne hsplit hA hM hAu
    fun h ↦ by have := congrArg Prod.fst h; omega⟩

/-! ### 3. Characteristic Polynomials via Integer Scaling and 6-Point Evaluation -/

private noncomputable def pMA_Z : ℤ[X] :=
  (C 2151897 : ℤ[X]) * X ^ 5 + C 50141044 * X ^ 4 + C 144973539 * X ^ 3 -
    C 97156979 * X ^ 2 - C 13709626 * X + C 19280112

private noncomputable def pAM_Z : ℤ[X] :=
  (C 19280112 : ℤ[X]) * X ^ 5 - C 13709626 * X ^ 4 - C 97156979 * X ^ 3 +
    C 144973539 * X ^ 2 + C 50141044 * X + C 2151897

private lemma det_fin5_eq {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.det = ∑ j : Fin 5, (-1 : R) ^ (j : ℕ) * A 0 j *
      ∑ k : Fin 4, (-1 : R) ^ (k : ℕ) * A 1 (j.succAbove k) *
        ((A.submatrix Fin.succ j.succAbove).submatrix Fin.succ k.succAbove).det := by
  rw [Matrix.det_succ_row_zero (n := 4)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [Matrix.det_succ_row_zero (n := 3)]; rfl

private lemma natDegree_det_X_smul_sub_le (M A : Matrix (Fin 5) (Fin 5) ℤ) :
    ((X : ℤ[X]) • M.map (C : ℤ →+* ℤ[X]) - A.map (C : ℤ →+* ℤ[X])).det.natDegree ≤ 5 := by
  let L : Matrix (Fin 5) (Fin 5) ℤ[X] := (X : ℤ[X]) • M.map C - A.map C
  have hentry : ∀ i j : Fin 5, (L i j).natDegree ≤ 1 := fun i j ↦
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
  change L.det.natDegree ≤ 5
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin 5, L (σ i) i).natDegree ≤
      (∏ i : Fin 5, L (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hentry (σ i) i).trans (by simp)))

private lemma det_X_smul_sub_eq_of_eval (M A : Matrix (Fin 5) (Fin 5) ℤ) (P : ℤ[X])
    (hP : P.natDegree ≤ 5) (h0 : ((0 : ℤ) • M - A).det = P.eval 0)
    (hpts : ∀ k ∈ ({1, -1, 2, -2, 3} : Finset ℤ), (k • M - A).det = P.eval k) :
    ((X : ℤ[X]) • M.map (C : ℤ →+* ℤ[X]) - A.map (C : ℤ →+* ℤ[X])).det = P := by
  let D : ℤ[X] := ((X : ℤ[X]) • M.map (C : ℤ →+* ℤ[X]) - A.map (C : ℤ →+* ℤ[X])).det
  let s : Finset ℤ := {0, 1, -1, 2, -2, 3}
  have hdeg : max D.natDegree P.natDegree < s.card :=
    lt_of_le_of_lt (max_le (natDegree_det_X_smul_sub_le M A) hP) (by decide)
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' D P s (fun k hk ↦ ?_) hdeg
  have hev : D.eval k = (k • M - A).det := by
    change (evalRingHom k) D = _; rw [RingHom.map_det]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, coe_evalRingHom, eval_sub, eval_mul, eval_X, eval_C]
  rw [hev]; rcases Finset.mem_insert.mp hk with rfl | hk; exacts [h0, hpts k hk]

private lemma det_fin5_neg (A : Matrix (Fin 5) (Fin 5) ℤ) : (-A).det = -A.det := by
  rw [Matrix.det_neg, Fintype.card_fin]; norm_num

private lemma det_X_smul_M₅Z_sub_A₅Z :
    ((X : ℤ[X]) • M₅Z.map (C : ℤ →+* ℤ[X]) - A₅Z.map (C : ℤ →+* ℤ[X])).det = -pMA_Z := by
  have hA := (example5_A_inertia_det A₅R_isHermitian).2
  refine det_X_smul_sub_eq_of_eval M₅Z A₅Z (-pMA_Z)
    ((Polynomial.natDegree_neg _).le.trans (by simp only [pMA_Z]; compute_degree!))
    (by rw [zero_smul, zero_sub, det_fin5_neg, hA]; simp [pMA_Z]) fun k hk ↦ ?_
  fin_cases hk <;>
    (rw [det_fin5_eq]; simp_rw [Matrix.det_fin_three, Fin.sum_univ_five, Fin.sum_univ_four]
     simp only [pMA_Z, eval_neg, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; decide)

private lemma det_X_smul_A₅Z_sub_M₅Z :
    ((X : ℤ[X]) • A₅Z.map (C : ℤ →+* ℤ[X]) - M₅Z.map (C : ℤ →+* ℤ[X])).det = pAM_Z := by
  have hM := (example5_M_inertia_det M₅R_isHermitian).2
  refine det_X_smul_sub_eq_of_eval A₅Z M₅Z pAM_Z (by simp only [pAM_Z]; compute_degree!)
    (by rw [zero_smul, zero_sub, det_fin5_neg, hM]; simp [pAM_Z]) fun k hk ↦ ?_
  fin_cases hk <;>
    (rw [det_fin5_eq]; simp_rw [Matrix.det_fin_three, Fin.sum_univ_five, Fin.sum_univ_four]
     simp only [pAM_Z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; decide)

private lemma charpoly_inv_mul_of_int_scale
    {M A : Matrix (Fin 5) (Fin 5) ℝ} {MZ AZ : Matrix (Fin 5) (Fin 5) ℤ} {P : ℤ[X]}
    (hMu : IsUnit M) (hMZ : MZ.map (Int.castRingHom ℝ) = (100 : ℝ) • M)
    (hAZ : AZ.map (Int.castRingHom ℝ) = (100 : ℝ) • A)
    (hpoly : ((X : ℤ[X]) • MZ.map (C : ℤ →+* ℤ[X]) - AZ.map (C : ℤ →+* ℤ[X])).det = P) :
    C (MZ.det : ℝ) * (M⁻¹ * A).charpoly = P.map (Int.castRingHom ℝ) := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let pf : ℤ[X] →+* ℝ[X] := Polynomial.mapRingHom f
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMu
  have hmul : MZ.map f * (M⁻¹ * A) = AZ.map f := by
    rw [hMZ, hAZ, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdetM,
      Matrix.one_mul]
  have hmat :
      C.mapMatrix (MZ.map f) * charmatrix (M⁻¹ * A) =
        ((X : ℤ[X]) • MZ.map (C : ℤ →+* ℤ[X]) - AZ.map (C : ℤ →+* ℤ[X])).map pf := by
    have hmulC : C.mapMatrix (MZ.map f) * C.mapMatrix (M⁻¹ * A) = C.mapMatrix (AZ.map f) := by
      rw [← map_mul, hmul]
    rw [charmatrix, Matrix.mul_sub, hmulC]
    ext i j; simp [pf, f, Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
  have hdet_eq := congrArg Matrix.det hmat
  rw [Matrix.det_mul, ← RingHom.map_det C (MZ.map f), show MZ.map f = f.mapMatrix MZ from rfl,
    ← RingHom.map_det f MZ, show ((X : ℤ[X]) • MZ.map (C : ℤ →+* ℤ[X]) -
      AZ.map (C : ℤ →+* ℤ[X])).map pf = pf.mapMatrix _ from rfl,
    ← RingHom.map_det pf, hpoly, ← Matrix.charpoly, Polynomial.coe_mapRingHom] at hdet_eq
  exact hdet_eq

/-- Exact characteristic polynomial of `M₅R⁻¹ * A₅R`. -/
theorem example5_charpoly_inv_M_mul_A :
    (M₅R⁻¹ * A₅R).charpoly =
      X ^ 5 + C (50141044 / 2151897 : ℝ) * X ^ 4 + C (144973539 / 2151897 : ℝ) * X ^ 3 -
        C (97156979 / 2151897 : ℝ) * X ^ 2 - C (13709626 / 2151897 : ℝ) * X +
        C (19280112 / 2151897 : ℝ) := by
  have hscaled := charpoly_inv_mul_of_int_scale (example5_M_inertia_det M₅R_isHermitian).1.1
    M₅Z_map_real A₅Z_map_real det_X_smul_M₅Z_sub_A₅Z
  rw [(example5_M_inertia_det M₅R_isHermitian).2] at hscaled; push_cast at hscaled
  refine mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (-2151897 : ℝ) ≠ 0)) ?_
  rw [hscaled]
  simp only [pMA_Z, Polynomial.map_neg, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Int.coe_castRingHom]
  simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul]; norm_num; ring

/-- Exact characteristic polynomial of `A₅R⁻¹ * M₅R`. -/
theorem example5_charpoly_inv_A_mul_M :
    (A₅R⁻¹ * M₅R).charpoly =
      X ^ 5 - C (13709626 / 19280112 : ℝ) * X ^ 4 - C (97156979 / 19280112 : ℝ) * X ^ 3 +
        C (144973539 / 19280112 : ℝ) * X ^ 2 + C (50141044 / 19280112 : ℝ) * X +
        C (2151897 / 19280112 : ℝ) := by
  have hscaled := charpoly_inv_mul_of_int_scale (example5_A_inertia_det A₅R_isHermitian).1.1
    A₅Z_map_real M₅Z_map_real det_X_smul_A₅Z_sub_M₅Z
  rw [(example5_A_inertia_det A₅R_isHermitian).2] at hscaled; push_cast at hscaled
  refine mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (19280112 : ℝ) ≠ 0)) ?_
  rw [hscaled]
  simp only [pAM_Z, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom]
  simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul]; norm_num

private noncomputable def pMA_real (x : ℝ) : ℝ :=
  2151897 * x ^ 5 + 50141044 * x ^ 4 + 144973539 * x ^ 3 - 97156979 * x ^ 2 - 13709626 * x +
    19280112

private noncomputable def pMA_deriv_real (x : ℝ) : ℝ :=
  10759485 * x ^ 4 + 200564176 * x ^ 3 + 434920617 * x ^ 2 - 194313958 * x - 13709626

private noncomputable def pAM_real (x : ℝ) : ℝ :=
  19280112 * x ^ 5 - 13709626 * x ^ 4 - 97156979 * x ^ 3 + 144973539 * x ^ 2 + 50141044 * x +
    2151897

private lemma eval_charpoly_inv_M_mul_A (x : ℝ) :
    2151897 * (M₅R⁻¹ * A₅R).charpoly.eval x = pMA_real x := by
  rw [example5_charpoly_inv_M_mul_A]
  simp only [pMA_real, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring

private lemma eval_derivative_charpoly_inv_M_mul_A (x : ℝ) :
    2151897 * (M₅R⁻¹ * A₅R).charpoly.derivative.eval x = pMA_deriv_real x := by
  rw [example5_charpoly_inv_M_mul_A]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_X, mul_one, pMA_deriv_real, eval_add, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X, eval_zero]; ring

private lemma eval_charpoly_inv_A_mul_M (x : ℝ) :
    19280112 * (A₅R⁻¹ * M₅R).charpoly.eval x = pAM_real x := by
  rw [example5_charpoly_inv_A_mul_M]
  simp only [pAM_real, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring

private lemma eval_pMA_neg {x : ℝ} (h : pMA_real x < 0) :
    (M₅R⁻¹ * A₅R).charpoly.eval x < 0 := by rw [← eval_charpoly_inv_M_mul_A] at h; linarith
private lemma eval_pMA_pos {x : ℝ} (h : 0 < pMA_real x) :
    0 < (M₅R⁻¹ * A₅R).charpoly.eval x := by rw [← eval_charpoly_inv_M_mul_A] at h; linarith
private lemma eval_pAM_neg {x : ℝ} (h : pAM_real x < 0) :
    (A₅R⁻¹ * M₅R).charpoly.eval x < 0 := by rw [← eval_charpoly_inv_A_mul_M] at h; linarith
private lemma eval_pAM_pos {x : ℝ} (h : 0 < pAM_real x) :
    0 < (A₅R⁻¹ * M₅R).charpoly.eval x := by rw [← eval_charpoly_inv_A_mul_M] at h; linarith

private lemma isRoot_charpoly_iff_exists_mulVec_eq_smul (B : Matrix (Fin 5) (Fin 5) ℝ) (r : ℝ) :
    B.charpoly.eval r = 0 ↔ ∃ v : Fin 5 → ℝ, v ≠ 0 ∧ B *ᵥ v = r • v := by
  rw [Matrix.eval_charpoly]
  have hdet : (Matrix.scalar (Fin 5) r - B).det = 0 ↔
      (B - r • (1 : Matrix (Fin 5) (Fin 5) ℝ)).det = 0 := by
    have hneg : B - r • (1 : Matrix (Fin 5) (Fin 5) ℝ) = -(Matrix.scalar (Fin 5) r - B) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> ring
    rw [hneg, Matrix.det_neg, Fintype.card_fin,
      show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_mul, one_mul, neg_eq_zero]
  rw [hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
    simpa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] using h

/-! ### 4. Bernstein Sign, Derivative Monotonicity, and Exact Root Counts (`s = 1, t = 0`) -/

private lemma bernstein5_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hc₅ : 0 < c₅)
    (hid : ∀ u t : ℝ, u + t = 1 → f (a * u + b * t) =
      c₀ * u ^ 5 + c₁ * u ^ 4 * t + c₂ * u ^ 3 * t ^ 2 +
      c₃ * u ^ 2 * t ^ 3 + c₄ * u * t ^ 4 + c₅ * t ^ 5)
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) : 0 < f x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let t := (x - a) / (b - a); let u := (b - x) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxa) hba.le
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxb) hba.le
  have hut : u + t = 1 := by simp only [u, t]; field_simp; ring
  rw [show x = a * u + b * t by simp only [u, t]; field_simp; ring, hid u t hut]
  have hpos : 0 < c₀ * u ^ 5 + c₅ * t ^ 5 := by
    rcases le_or_gt (1 / 2 : ℝ) u with hu | hu
    · linarith [show 0 < c₀ * u ^ 5 by positivity, show 0 ≤ c₅ * t ^ 5 by positivity]
    · have ht : 1 / 2 ≤ t := by linarith
      linarith [show 0 < c₅ * t ^ 5 by positivity, show 0 ≤ c₀ * u ^ 5 by positivity]
  linarith [show 0 ≤ c₁ * u ^ 4 * t + c₂ * u ^ 3 * t ^ 2 + c₃ * u ^ 2 * t ^ 3 +
    c₄ * u * t ^ 4 by positivity]

private lemma bernstein4_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hid : ∀ u t : ℝ, u + t = 1 → f (a * u + b * t) =
      c₀ * u ^ 4 + c₁ * u ^ 3 * t + c₂ * u ^ 2 * t ^ 2 + c₃ * u * t ^ 3 + c₄ * t ^ 4)
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) : 0 < f x := by
  refine bernstein5_pos hab c₀ (c₀ + c₁) (c₁ + c₂) (c₂ + c₃) (c₃ + c₄) c₄ hc₀ (by linarith)
    (by linarith) (by linarith) (by linarith) hc₄ (fun u t hut ↦ ?_) hxa hxb
  rw [hid u t hut]
  linear_combination
    -(c₀ * u ^ 4 + c₁ * u ^ 3 * t + c₂ * u ^ 2 * t ^ 2 + c₃ * u * t ^ 3 + c₄ * t ^ 4) * hut

private lemma pMA_deriv_pos_on_Icc_neg20_neg195 {x : ℝ} (hx : x ∈ Set.Icc (-20 : ℝ) (-19.5)) :
    0 < pMA_deriv_real x := by
  refine bernstein4_pos (by norm_num) 294845008334 1118771209617 (6363198149445 / 4)
    (2009165909759 / 2) (3803364660305 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun u t hut ↦ ?_) hx.1 hx.2
  obtain rfl : u = 1 - t := eq_sub_of_add_eq hut; simp only [pMA_deriv_real]; ring

private lemma pMA_deriv_neg_on_Icc_neg41_neg4 {x : ℝ} (hx : x ∈ Set.Icc (-4.1 : ℝ) (-4)) :
    pMA_deriv_real x < 0 := neg_pos.mp <| bernstein4_pos (f := fun z ↦ -pMA_deriv_real z)
  (by norm_num : (-4.1 : ℝ) < -4) (1075486836487 / 400) (2604027828329 / 250)
  (302509991271 / 20) (48787547217 / 5) 2359403026 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (fun u t hut ↦ by
    obtain rfl : u = 1 - t := eq_sub_of_add_eq hut; simp only [pMA_deriv_real]; ring) hx.1 hx.2

private lemma pMA_deriv_pos_on_Icc_neg042_neg040 {x : ℝ} (hx : x ∈ Set.Icc (-0.42 : ℝ) (-0.40)) :
    0 < pMA_deriv_real x := by
  refine bernstein4_pos (by norm_num) (162622046239597 / 1250000) (3195353761137 / 6250)
    (9415767780417 / 12500) (308215654621 / 625) (15130323934 / 125) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun u t hut ↦ ?_) hx.1 hx.2
  obtain rfl : u = 1 - t := eq_sub_of_add_eq hut; simp only [pMA_deriv_real]; ring

/-- Exact sign behavior of `(M₅R⁻¹ * A₅R).charpoly` outside the three negative root intervals. -/
theorem example5_charpoly_sign_on_intervals :
    (∀ x ≤ (-20 : ℝ), (M₅R⁻¹ * A₅R).charpoly.eval x < 0) ∧
      (∀ x ∈ Set.Icc (-19.5 : ℝ) (-4.1), 0 < (M₅R⁻¹ * A₅R).charpoly.eval x) ∧
      (∀ x ∈ Set.Icc (-4 : ℝ) (-0.42), (M₅R⁻¹ * A₅R).charpoly.eval x < 0) ∧
      (∀ x : ℝ, -0.40 ≤ x → 0 < (M₅R⁻¹ * A₅R).charpoly.eval x) := by
  refine ⟨fun x hx ↦ eval_pMA_neg ?_, fun x hx ↦ eval_pMA_pos ?_, fun x hx ↦ eval_pMA_neg ?_,
    fun x hx ↦ eval_pMA_pos ?_⟩
  · have hy : 0 ≤ -20 - x := by linarith
    rw [show pMA_real x = -(2151897 * (-20 - x) ^ 5 + 165048656 * (-20 - x) ^ 4 +
      4741278019 * (-20 - x) ^ 3 + 60608823719 * (-20 - x) ^ 2 +
      294845008334 * (-20 - x) + 61860990968) by simp only [pMA_real]; ring]
    linarith [show 0 < 2151897 * (-20 - x) ^ 5 + 165048656 * (-20 - x) ^ 4 +
      4741278019 * (-20 - x) ^ 3 + 60608823719 * (-20 - x) ^ 2 +
      294845008334 * (-20 - x) + 61860990968 by positivity]
  · refine bernstein5_pos (by norm_num) (2271734999277 / 32) (128502306533779 / 32)
      (1042987303883817 / 400) (1137168449703591 / 2000) (840736267095633 / 20000)
      (12611403000643 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun u t hut ↦ ?_) hx.1 hx.2
    obtain rfl : u = 1 - t := eq_sub_of_add_eq hut; simp only [pMA_real]; ring
  · exact neg_pos.mp <| bernstein5_pos (f := fun z ↦ -pMA_real z) (by norm_num : (-4 : ℝ) < -0.42)
      126134808 (226933421827 / 25) (36370845272223 / 2500) (120067402039621 / 25000)
      (184490098370261 / 390625) (409069462353897 / 312500000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun u t hut ↦ by
        obtain rfl : u = 1 - t := eq_sub_of_add_eq hut; simp only [pMA_real]; ring) hx.1 hx.2
  · rcases le_or_gt x (1 / 2) with hx1 | hx1
    · refine bernstein5_pos (by norm_num) (3756608016 / 3125) (71843065719 / 625)
        (133018587231 / 500) (34030081401 / 200) (208385265 / 8) (302681877 / 32)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun u t hut ↦ ?_) hx hx1
      obtain rfl : u = 1 - t := eq_sub_of_add_eq hut; simp only [pMA_real]; ring
    · have hy : 0 ≤ x - 1 / 2 := by linarith
      rw [show pMA_real x = 2151897 * (x - 1 / 2) ^ 5 + (111041573 / 2) * (x - 1 / 2) ^ 4 +
        (501270739 / 2) * (x - 1 / 2) ^ 3 + (792819067 / 4) * (x - 1 / 2) ^ 2 +
        (377704625 / 16) * (x - 1 / 2) + 302681877 / 32 by simp only [pMA_real]; ring]
      positivity

/-- On `[0, ∞)`, `(M₅R⁻¹ * A₅R).charpoly` is strictly positive, so `M₅R⁻¹ * A₅R` has no
nonnegative real eigenvalues (`t = 0`). -/
theorem example5_no_nonneg_real_eigenvalues :
    (∀ x : ℝ, 0 ≤ x → 0 < (M₅R⁻¹ * A₅R).charpoly.eval x) ∧
      ((M₅R⁻¹ * A₅R).charpoly.roots.filter (0 < ·)).card = 0 := by
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < (M₅R⁻¹ * A₅R).charpoly.eval x := fun x hx ↦
    example5_charpoly_sign_on_intervals.2.2.2 x (by linarith)
  refine ⟨hpos, Multiset.card_eq_zero.mpr (Multiset.filter_eq_nil.mpr fun r hr hgt ↦ ?_)⟩
  exact (hpos r hgt.le).ne' ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hr)

/-- Strict monotonicity of `(M₅R⁻¹ * A₅R).charpoly` across the three isolating intervals. -/
theorem example5_charpoly_strictMono_intervals :
    StrictMonoOn (M₅R⁻¹ * A₅R).charpoly.eval (Set.Icc (-20 : ℝ) (-19.5)) ∧
      StrictAntiOn (M₅R⁻¹ * A₅R).charpoly.eval (Set.Icc (-4.1 : ℝ) (-4)) ∧
      StrictMonoOn (M₅R⁻¹ * A₅R).charpoly.eval (Set.Icc (-0.42 : ℝ) (-0.40)) := by
  let f := (M₅R⁻¹ * A₅R).charpoly
  have hder (x) : deriv (fun t ↦ f.eval t) x = pMA_deriv_real x / 2151897 := by
    rw [(f.hasDerivAt x).deriv, ← eval_derivative_charpoly_inv_M_mul_A]; ring
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) f.continuous.continuousOn fun x hx ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Icc _ _) f.continuous.continuousOn fun x hx ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) f.continuous.continuousOn fun x hx ↦ ?_⟩
  · rw [hder]; linarith [pMA_deriv_pos_on_Icc_neg20_neg195 (interior_subset hx)]
  · rw [hder]; linarith [pMA_deriv_neg_on_Icc_neg41_neg4 (interior_subset hx)]
  · rw [hder]; linarith [pMA_deriv_pos_on_Icc_neg042_neg040 (interior_subset hx)]

private lemma rootMultiplicity_eq_one_of_deriv_ne_zero {p : ℝ[X]} {r : ℝ}
    (hp : p ≠ 0) (hr : p.eval r = 0) (hdr : p.derivative.eval r ≠ 0) :
    p.rootMultiplicity r = 1 := by
  have hpos : 0 < p.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hp).mpr hr
  by_contra hne
  obtain ⟨q, hq⟩ := (Polynomial.le_rootMultiplicity_iff hp).mp
    (by omega : 2 ≤ p.rootMultiplicity r)
  have hd : p.derivative = (C (2 : ℝ) * (X - C r)) * q + (X - C r) ^ 2 * q.derivative := by
    rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one]; simp only [Nat.cast_ofNat]; ring
  exact hdr (by rw [hd]; simp)

private lemma homotopy_det_zero_of_charpoly_eval_zero {r : ℝ}
    (hroot : (M₅R⁻¹ * A₅R).charpoly.eval r = 0) (hr1 : r ≠ 1) :
    (homotopyPencil A₅R M₅R (r / (r - 1))).det = 0 := by
  have hMu := (example5_M_inertia M₅R_isHermitian).1
  have hθ : r / (r - 1) ≠ 1 := fun h ↦ by
    linarith [(div_eq_one_iff_eq (sub_ne_zero.mpr hr1)).mp h]
  rw [homotopyPencil_det_eq_zero_iff hMu hθ,
    show (r / (r - 1)) / (r / (r - 1) - 1) = r by field_simp; ring]
  obtain ⟨v, hv, heig⟩ := (isRoot_charpoly_iff_exists_mulVec_eq_smul _ r).mp hroot
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v, hv, by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]; exact heig⟩

private lemma div_sub_one_mem_Ioo {x l u : ℝ} (hxu : x < 1)
    (hla : l * (x - 1) < x) (hua : x < u * (x - 1)) : x / (x - 1) ∈ Set.Ioo u l := by
  have hneg : x - 1 < 0 := by linarith
  exact ⟨(lt_div_iff_of_neg hneg).mpr hua, (div_lt_iff_of_neg hneg).mpr hla⟩
private lemma exists_root_Ioo_np {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) : ∃ r ∈ Set.Ioo a b, p.eval r = 0 :=
  intermediate_value_Ioo hab p.continuous.continuousOn (⟨ha, hb⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
private lemma exists_root_Ioo_pn {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) : ∃ r ∈ Set.Ioo a b, p.eval r = 0 :=
  intermediate_value_Ioo' hab p.continuous.continuousOn (⟨hb, ha⟩ : (0 : ℝ) ∈ Set.Ioo _ _)

private lemma card_neg_roots_and_nonreal_of_deg5 {f : ℝ[X]} (hf0 : f ≠ 0)
    (hf_deg : f.natDegree = 5) {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃) (hr3 : r₃ < 0)
    (hz1 : f.eval r₁ = 0) (hz2 : f.eval r₂ = 0) (hz3 : f.eval r₃ = 0)
    (hm1 : f.rootMultiplicity r₁ = 1) (hm2 : f.rootMultiplicity r₂ = 1)
    (hm3 : f.rootMultiplicity r₃ = 1)
    (hall : ∀ r : ℝ, f.eval r = 0 → r = r₁ ∨ r = r₂ ∨ r = r₃) :
    (f.roots.filter (· < 0)).card = 3 ∧ ∃ μ : ℂ, μ.im ≠ 0 ∧ Polynomial.aeval μ f = 0 := by
  have hne12 : r₁ ≠ r₂ := h12.ne; have hne13 : r₁ ≠ r₃ := (h12.trans h23).ne
  have hne23 : r₂ ≠ r₃ := h23.ne
  have hroots : f.roots = {r₁, r₂, r₃} := by
    ext r; rw [Polynomial.count_roots]
    change f.rootMultiplicity r = (r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ 0).count r
    by_cases h1 : r = r₁; · subst h1; simp [hne12, hne13, hm1]
    by_cases h2 : r = r₂; · subst h2; simp [hne12.symm, hne23, hm2]
    by_cases h3 : r = r₃; · subst h3; simp [hne13.symm, hne23.symm, hm3]
    have hz : f.rootMultiplicity r = 0 := by
      by_contra hp
      rcases hall r ((Polynomial.rootMultiplicity_pos hf0).mp (Nat.pos_of_ne_zero hp)) with
        h | h | h
      exacts [absurd h h1, absurd h h2, absurd h h3]
    simp [h1, h2, h3, hz]
  have hneg : (f.roots.filter (· < 0)).card = 3 := by
    rw [hroots, Multiset.filter_eq_self.mpr fun r hr ↦ by
      rcases (by simpa [Multiset.insert_eq_cons] using hr : r = r₁ ∨ r = r₂ ∨ r = r₃) with
        rfl | rfl | rfl <;> linarith]; simp
  let d1 := X - C r₁; let d2 := X - C r₂; let d3 := X - C r₃
  obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hz1
  obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp
    (by simpa [hq1] using hz2)).resolve_left (sub_ne_zero.mpr hne12.symm))
  obtain ⟨q3, hq3⟩ := Polynomial.dvd_iff_isRoot.mpr (show q2.eval r₃ = 0 from
    (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa [hq1, hq2] using hz3)).resolve_left
      (sub_ne_zero.mpr hne13.symm))).resolve_left (sub_ne_zero.mpr hne23.symm))
  have hf_fac : f = d1 * d2 * d3 * q3 := by rw [hq1, hq2, hq3]; ring
  have hq3_ne : q3 ≠ 0 := fun h0 ↦ hf0 (by rw [hf_fac, h0, mul_zero])
  have hq3_deg : q3.natDegree = 2 := by
    have hm12 := (monic_X_sub_C r₁).mul (monic_X_sub_C r₂)
    have hm := (hm12.mul (monic_X_sub_C r₃)).natDegree_mul' hq3_ne
    rw [← hf_fac, hf_deg, hm12.natDegree_mul' (monic_X_sub_C r₃).ne_zero,
      (monic_X_sub_C r₁).natDegree_mul' (monic_X_sub_C r₂).ne_zero] at hm
    simp at hm; omega
  have hq3C_deg : (q3.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hq3_ne),
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hq3_deg]; decide
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (q3.map (algebraMap ℝ ℂ)) hq3C_deg
  refine ⟨hneg, μ, fun him ↦ ?_, ?_⟩
  · have hμR : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
    have hq3_re : q3.eval μ.re = 0 := by
      rw [Polynomial.IsRoot.def, hμR, show (μ.re : ℂ) = algebraMap ℝ ℂ μ.re from rfl,
        Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply] at hμ
      exact (algebraMap ℝ ℂ).injective (by
        change (algebraMap ℝ ℂ) (Polynomial.aeval μ.re q3) = (algebraMap ℝ ℂ) 0
        rw [hμ, map_zero])
    obtain ⟨t, ht⟩ := Polynomial.dvd_iff_isRoot.mpr hq3_re
    have hre : μ.re = r₁ ∨ μ.re = r₂ ∨ μ.re = r₃ :=
      hall μ.re (by rw [hf_fac, eval_mul, hq3_re, mul_zero])
    have hdvd : X - C μ.re ∣ d1 * d2 * d3 := by
      rcases hre with rfl | rfl | rfl
      exacts [dvd_mul_of_dvd_left (dvd_mul_right d1 d2) d3,
        dvd_mul_of_dvd_left (dvd_mul_left d2 d1) d3, dvd_mul_left d3 (d1 * d2)]
    have h2 : 2 ≤ f.rootMultiplicity μ.re := (Polynomial.le_rootMultiplicity_iff hf0).mpr
      (by rw [hf_fac, sq (X - C μ.re)]; exact mul_dvd_mul hdvd ⟨t, ht⟩)
    rcases hre with rfl | rfl | rfl <;> omega
  · have hq : Polynomial.aeval μ q3 = 0 := by rw [← Polynomial.eval_map_algebraMap]; exact hμ
    rw [hf_fac, map_mul, hq, mul_zero]

/-- Exact three simple negative real eigenvalues (`s = 1`) of `M₅R⁻¹ * A₅R`, matching homotopy
crossings `θ̂ = λ / (λ - 1)` near `0.9518, 0.8021, 0.2907`, and existence of a non-real
complex conjugate eigenvalue pair. -/
theorem example5_three_neg_real_eigenvalues :
    (∃ lam₁ ∈ Set.Ioo (-20 : ℝ) (-19.5),
      ∃ lam₂ ∈ Set.Ioo (-4.1 : ℝ) (-4),
      ∃ lam₃ ∈ Set.Ioo (-0.42 : ℝ) (-0.40),
        lam₁ ∈ Set.Ioo (-19.79 : ℝ) (-19.77) ∧ lam₂ ∈ Set.Ioo (-4.06 : ℝ) (-4.051) ∧
        lam₃ ∈ Set.Ioo (-0.410 : ℝ) (-0.409) ∧ (M₅R⁻¹ * A₅R).charpoly.eval lam₁ = 0 ∧
        (M₅R⁻¹ * A₅R).charpoly.eval lam₂ = 0 ∧ (M₅R⁻¹ * A₅R).charpoly.eval lam₃ = 0 ∧
        (M₅R⁻¹ * A₅R).charpoly.rootMultiplicity lam₁ = 1 ∧
        (M₅R⁻¹ * A₅R).charpoly.rootMultiplicity lam₂ = 1 ∧
        (M₅R⁻¹ * A₅R).charpoly.rootMultiplicity lam₃ = 1 ∧
        lam₁ / (lam₁ - 1) ∈ Set.Ioo (0.951 : ℝ) 0.952 ∧
        lam₂ / (lam₂ - 1) ∈ Set.Ioo (0.802 : ℝ) 0.803 ∧
        lam₃ / (lam₃ - 1) ∈ Set.Ioo (0.290 : ℝ) 0.291 ∧
        (homotopyPencil A₅R M₅R (lam₁ / (lam₁ - 1))).det = 0 ∧
        (homotopyPencil A₅R M₅R (lam₂ / (lam₂ - 1))).det = 0 ∧
        (homotopyPencil A₅R M₅R (lam₃ / (lam₃ - 1))).det = 0) ∧
      ((M₅R⁻¹ * A₅R).charpoly.roots.filter (· < 0)).card = 3 ∧
      (∃ μ : ℂ, μ.im ≠ 0 ∧ Polynomial.aeval μ (M₅R⁻¹ * A₅R).charpoly = 0) := by
  let f := (M₅R⁻¹ * A₅R).charpoly
  have hf0 : f ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  obtain ⟨lam₁, hs₁, hr₁⟩ := exists_root_Ioo_np (by norm_num : (-19.79 : ℝ) ≤ -19.77)
    (eval_pMA_neg (by simp only [pMA_real]; norm_num))
    (eval_pMA_pos (by simp only [pMA_real]; norm_num))
  obtain ⟨lam₂, hs₂, hr₂⟩ := exists_root_Ioo_pn (by norm_num : (-4.06 : ℝ) ≤ -4.051)
    (eval_pMA_pos (by simp only [pMA_real]; norm_num))
    (eval_pMA_neg (by simp only [pMA_real]; norm_num))
  obtain ⟨lam₃, hs₃, hr₃⟩ := exists_root_Ioo_np (by norm_num : (-0.410 : ℝ) ≤ -0.409)
    (eval_pMA_neg (by simp only [pMA_real]; norm_num))
    (eval_pMA_pos (by simp only [pMA_real]; norm_num))
  have hb₁ : lam₁ ∈ Set.Ioo (-20 : ℝ) (-19.5) :=
    Set.Ioo_subset_Ioo (by norm_num) (by norm_num) hs₁
  have hb₂ : lam₂ ∈ Set.Ioo (-4.1 : ℝ) (-4) :=
    Set.Ioo_subset_Ioo (by norm_num) (by norm_num) hs₂
  have hb₃ : lam₃ ∈ Set.Ioo (-0.42 : ℝ) (-0.40) :=
    Set.Ioo_subset_Ioo (by norm_num) (by norm_num) hs₃
  have hder (x) : f.derivative.eval x = pMA_deriv_real x / 2151897 := by
    rw [← eval_derivative_charpoly_inv_M_mul_A]; ring
  have hm₁ : f.rootMultiplicity lam₁ = 1 := rootMultiplicity_eq_one_of_deriv_ne_zero hf0 hr₁
    (by rw [hder]; linarith [pMA_deriv_pos_on_Icc_neg20_neg195 ⟨hb₁.1.le, hb₁.2.le⟩])
  have hm₂ : f.rootMultiplicity lam₂ = 1 := rootMultiplicity_eq_one_of_deriv_ne_zero hf0 hr₂
    (by rw [hder]; linarith [pMA_deriv_neg_on_Icc_neg41_neg4 ⟨hb₂.1.le, hb₂.2.le⟩])
  have hm₃ : f.rootMultiplicity lam₃ = 1 := rootMultiplicity_eq_one_of_deriv_ne_zero hf0 hr₃
    (by rw [hder]; linarith [pMA_deriv_pos_on_Icc_neg042_neg040 ⟨hb₃.1.le, hb₃.2.le⟩])
  obtain ⟨hs1, hs2, hs3⟩ := example5_charpoly_strictMono_intervals
  obtain ⟨hsi1, hsi2, hsi3, hsi4⟩ := example5_charpoly_sign_on_intervals
  have hall : ∀ r : ℝ, f.eval r = 0 → r = lam₁ ∨ r = lam₂ ∨ r = lam₃ := fun r hr ↦ by
    rcases le_or_gt r (-20 : ℝ) with h1 | h1; · linarith [hsi1 r h1]
    rcases lt_or_ge r (-19.5 : ℝ) with h2 | h2
    · exact Or.inl (hs1.injOn ⟨h1.le, h2.le⟩ ⟨hb₁.1.le, hb₁.2.le⟩ (hr.trans hr₁.symm))
    rcases le_or_gt r (-4.1 : ℝ) with h3 | h3; · linarith [hsi2 r ⟨h2, h3⟩]
    rcases lt_or_ge r (-4 : ℝ) with h4 | h4
    · exact Or.inr (Or.inl (hs2.injOn ⟨h3.le, h4.le⟩ ⟨hb₂.1.le, hb₂.2.le⟩ (hr.trans hr₂.symm)))
    rcases le_or_gt r (-0.42 : ℝ) with h5 | h5; · linarith [hsi3 r ⟨h4, h5⟩]
    rcases lt_or_ge r (-0.40 : ℝ) with h6 | h6
    · exact Or.inr (Or.inr (hs3.injOn ⟨h5.le, h6.le⟩ ⟨hb₃.1.le, hb₃.2.le⟩ (hr.trans hr₃.symm)))
    linarith [hsi4 r h6]
  obtain ⟨hneg_card, hcomplex⟩ := card_neg_roots_and_nonreal_of_deg5 hf0 (by simp [f])
    (by linarith [hb₁.2, hb₂.1]) (by linarith [hb₂.2, hb₃.1]) (by linarith [hb₃.2])
    hr₁ hr₂ hr₃ hm₁ hm₂ hm₃ hall
  refine ⟨⟨lam₁, hb₁, lam₂, hb₂, lam₃, hb₃, hs₁, hs₂, hs₃, hr₁, hr₂, hr₃, hm₁, hm₂, hm₃,
      div_sub_one_mem_Ioo (by linarith [hs₁.2]) (by linarith [hs₁.1]) (by linarith [hs₁.2]),
      div_sub_one_mem_Ioo (by linarith [hs₂.2]) (by linarith [hs₂.1]) (by linarith [hs₂.2]),
      div_sub_one_mem_Ioo (by linarith [hs₃.2]) (by linarith [hs₃.1]) (by linarith [hs₃.2]),
      homotopy_det_zero_of_charpoly_eval_zero hr₁ (by linarith [hb₁.2]),
      homotopy_det_zero_of_charpoly_eval_zero hr₂ (by linarith [hb₂.2]),
      homotopy_det_zero_of_charpoly_eval_zero hr₃ (by linarith [hb₃.2])⟩,
    hneg_card, hcomplex⟩

/-! ### 5. Source Erratum: Reciprocal Eigenvalues (`A₅⁻¹ * M₅` vs `M₅⁻¹ * A₅`) -/

/-- Source erratum (reciprocal eigenvalues): the paper's stated negative eigenvalues
`-2.4405, -0.2468, -0.0506` and complex value `1.7245 + 0.8315 i` are not eigenvalues of
`M₅R⁻¹ * A₅R` (no real eigenvalue of `M₅R⁻¹ * A₅R` lies in
`[-19.5, -4.1] ∪ [-4, -0.42] ∪ [-0.40, ∞)`), whereas `A₅R⁻¹ * M₅R` has negative eigenvalues in
`(-2.45, -2.44)`, `(-0.247, -0.246)`, `(-0.051, -0.050)` while `M₅R⁻¹ * A₅R` has negative
eigenvalues in `(-19.79, -19.77)`, `(-4.06, -4.05)`, and `(-0.410, -0.409)`. -/
theorem example5_paper_eigenvalues_erratum :
    (M₅R⁻¹ * A₅R).charpoly.eval (-2.4405) ≠ 0 ∧
      (M₅R⁻¹ * A₅R).charpoly.eval (-0.2468) ≠ 0 ∧
      (M₅R⁻¹ * A₅R).charpoly.eval (-0.0506) ≠ 0 ∧
      Polynomial.aeval (1.7245 + 0.8315 * Complex.I : ℂ) (M₅R⁻¹ * A₅R).charpoly ≠ 0 ∧
      (∀ lam : ℝ, (∃ v : Fin 5 → ℝ, v ≠ 0 ∧ (M₅R⁻¹ * A₅R) *ᵥ v = lam • v) →
        lam ∉ Set.Icc (-19.5 : ℝ) (-4.1) ∪ Set.Icc (-4 : ℝ) (-0.42) ∪ Set.Ici (-0.40)) ∧
      (∃ lam₁ ∈ Set.Ioo (-2.45 : ℝ) (-2.44),
        ∃ v₁ : Fin 5 → ℝ, v₁ ≠ 0 ∧ (A₅R⁻¹ * M₅R) *ᵥ v₁ = lam₁ • v₁) ∧
      (∃ lam₂ ∈ Set.Ioo (-0.247 : ℝ) (-0.246),
        ∃ v₂ : Fin 5 → ℝ, v₂ ≠ 0 ∧ (A₅R⁻¹ * M₅R) *ᵥ v₂ = lam₂ • v₂) ∧
      (∃ lam₃ ∈ Set.Ioo (-0.051 : ℝ) (-0.050),
        ∃ v₃ : Fin 5 → ℝ, v₃ ≠ 0 ∧ (A₅R⁻¹ * M₅R) *ᵥ v₃ = lam₃ • v₃) ∧
      (∃ r₁ ∈ Set.Ioo (-19.79 : ℝ) (-19.77),
        ∃ w₁ : Fin 5 → ℝ, w₁ ≠ 0 ∧ (M₅R⁻¹ * A₅R) *ᵥ w₁ = r₁ • w₁) ∧
      (∃ r₂ ∈ Set.Ioo (-4.06 : ℝ) (-4.05),
        ∃ w₂ : Fin 5 → ℝ, w₂ ≠ 0 ∧ (M₅R⁻¹ * A₅R) *ᵥ w₂ = r₂ • w₂) ∧
      (∃ r₃ ∈ Set.Ioo (-0.410 : ℝ) (-0.409),
        ∃ w₃ : Fin 5 → ℝ, w₃ ≠ 0 ∧ (M₅R⁻¹ * A₅R) *ᵥ w₃ = r₃ • w₃) := by
  obtain ⟨_, hsi2, hsi3, hsi4⟩ := example5_charpoly_sign_on_intervals
  have hneC : Polynomial.aeval (1.7245 + 0.8315 * Complex.I : ℂ) (M₅R⁻¹ * A₅R).charpoly ≠ 0 := by
    intro h0; have hmul := congrArg (fun z : ℂ ↦ (2151897 : ℂ) * z) h0
    rw [mul_zero, example5_charpoly_inv_M_mul_A] at hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.zero_im, map_add, map_sub, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow] at him
    norm_num [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
      pow_succ, pow_zero] at him
  have hforb : ∀ lam : ℝ, (∃ v : Fin 5 → ℝ, v ≠ 0 ∧ (M₅R⁻¹ * A₅R) *ᵥ v = lam • v) →
      lam ∉ Set.Icc (-19.5 : ℝ) (-4.1) ∪ Set.Icc (-4 : ℝ) (-0.42) ∪ Set.Ici (-0.40) := by
    intro lam heig hmem; have hrt := (isRoot_charpoly_iff_exists_mulVec_eq_smul _ lam).mpr heig
    rcases hmem with (h | h) | h
    exacts [(hsi2 lam h).ne' hrt, (hsi3 lam h).ne hrt, (hsi4 lam h).ne' hrt]
  obtain ⟨lam₁, hlam₁_mem, hlam₁_rt⟩ := exists_root_Ioo_np (by norm_num : (-2.45 : ℝ) ≤ -2.44)
    (eval_pAM_neg (by simp only [pAM_real]; norm_num))
    (eval_pAM_pos (by simp only [pAM_real]; norm_num))
  obtain ⟨lam₂, hlam₂_mem, hlam₂_rt⟩ := exists_root_Ioo_pn (by norm_num : (-0.247 : ℝ) ≤ -0.246)
    (eval_pAM_pos (by simp only [pAM_real]; norm_num))
    (eval_pAM_neg (by simp only [pAM_real]; norm_num))
  obtain ⟨lam₃, hlam₃_mem, hlam₃_rt⟩ := exists_root_Ioo_np (by norm_num : (-0.051 : ℝ) ≤ -0.050)
    (eval_pAM_neg (by simp only [pAM_real]; norm_num))
    (eval_pAM_pos (by simp only [pAM_real]; norm_num))
  obtain ⟨⟨r₁, _, r₂, _, r₃, _, hr₁_sub, hr₂_sub, hr₃_sub, hr₁_rt, hr₂_rt, hr₃_rt, _⟩, _⟩ :=
    example5_three_neg_real_eigenvalues
  let mkE (B : Matrix (Fin 5) (Fin 5) ℝ) {r} (hr : B.charpoly.eval r = 0) :=
    (isRoot_charpoly_iff_exists_mulVec_eq_smul B r).mp hr
  exact ⟨(hsi3 (-2.4405) ⟨by norm_num, by norm_num⟩).ne, (hsi4 (-0.2468) (by norm_num)).ne',
    (hsi4 (-0.0506) (by norm_num)).ne', hneC, hforb,
    ⟨lam₁, hlam₁_mem, mkE _ hlam₁_rt⟩, ⟨lam₂, hlam₂_mem, mkE _ hlam₂_rt⟩,
    ⟨lam₃, hlam₃_mem, mkE _ hlam₃_rt⟩, ⟨r₁, hr₁_sub, mkE _ hr₁_rt⟩,
    ⟨r₂, ⟨hr₂_sub.1, by linarith [hr₂_sub.2]⟩, mkE _ hr₂_rt⟩, ⟨r₃, hr₃_sub, mkE _ hr₃_rt⟩⟩

end Papers.arxiv_2412_01554
