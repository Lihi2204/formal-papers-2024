module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo,
   "Finite Horizon Optimization: Framework and Applications", arXiv:2412.21068,
   https://arxiv.org/abs/2412.21068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21068.Formulation
public import Papers.arxiv_2412_21068.ChebyshevOpt
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Errata Counterexamples for arXiv:2412.21068

This module formalizes compiling counterexamples under standard Lean axioms on genuine
matrix and standard-form LP carriers satisfying all standing paper assumptions (`1 ≤ m ≤ n`,
`0 < μ ≤ L`, full row rank `A.rank = m`, singular values in `[μ, L]`, `b ∈ range A`,
`c ∈ range Aᵀ`) for every compiled-source mathematical discrepancy in
`main.tex`:

1. **Boundary `β = 2 / μ`**: non-diagonalizability of `M`, eigenvalue collapse `λ_+ - λ_- = 0`,
   and vanishing coupling denominator `β^2 μ^2 - 4 = 0`.
2. **Transposed `B_i` in block-diagonalization of `Γᵀ Γ`**: explicit diagonalization `X` of `M`
   for `A = !![1], β = 4, T = 1, η = ![1 / 2]` showing `(X⁻¹ Γᵀ Γ X)_{0,1} = -(2 + √3)` while
   the stated formula `(paperB1 ...)^2` has `(0, 1)` entry `-(2 - √3)`.
3. **Asymptotic constant-stepsize lower bound**:
   - Missing `1 / T` exponent in the `limsup_{T → ∞}` definition (norms converge to `0`).
   - Incorrect optimal constant stepsize `(λ_+(L) + λ_-(μ))⁻¹` vs `2 / (λ_+(L) + λ_-(L))`.
   - Incorrect `λ_-(μ)` in the worst-case constant-stepsize rate lower bound under true `η^*`.
4. **Finite-horizon upper bound and SDP stepsize-factorization**:
   - Incorrect `λ_-(μ)` in the Chebyshev condition number for `μ = 1, L = 2, β = 2 + 10⁻¹⁰,
     T = 61`, violating the upper bound for every real stepsize schedule `η : Fin 61 → ℝ`.
   - Instance-dependent `κ(M)` mismatch for `T = 2, μ = 1, L = 100, β = 4`, impossible
     simultaneously across `A = !![1], !![10], !![100]`.
   - Missing factor `2` in the hyperbolic Chebyshev bound at `T = 1, κ = 4` (`3 / 5 > 1 / 3`).
   - Non-real roots in the polynomial-to-stepsize equivalence for `T = 2, μ = 1, L = 2, β = 4`:
     `a = ![-3 / 25, 19 / 2500]` has `a₀^2 - 4 a₁ < 0` and uniform block norm `< 1` on `[1, 2]`,
     whereas every real stepsize pair `η : Fin 2 → ℝ` has `max_{σ ∈ {1, 2}} ‖P(σ)‖ ≥ 1`.
5. **Primal-dual error recursion, random projections, equioscillation, and toy LP**:
   - Componentwise positive-part shift failure `(u)^+ - x^* ≠ (u - x^*)^+`.
   - Alternating signs and `p_proj^2` index range in the expected random-projection expansion.
   - Sign of the toy LP KKT dual multiplier (`y^* = -1`, not `1`).
   - Decreasing ordering `cos(k π / t)` and sign mismatch in the Chebyshev equioscillation claim.
   - Zero-indexed `(t - 1/2)` shift in Young's stepsize at `T = 2`.
-/

@[expose] public section

namespace Papers.arxiv_2412_21068

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial Real Set

/-! ### 1. Standing LP Assumptions and Eigenpair/Norm Helpers -/

section StandingAndHelpers

/-- Standing LP hypotheses from the paper: `1 ≤ m ≤ n`, `0 < μ ≤ L`, full row rank `A.rank = m`,
all singular values of `A` in `[μ, L]`, `b ∈ range A`, and `c ∈ range Aᵀ`. -/
def IsStandingLPData {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (μ L : ℝ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ 0 < μ ∧ μ ≤ L ∧ A.rank = m ∧
    (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
    b ∈ Set.range (A *ᵥ ·) ∧ c ∈ Set.range (Aᵀ *ᵥ ·)

theorem isStandingLPData_def {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (μ L : ℝ) :
    IsStandingLPData c A b μ L =
      (1 ≤ m ∧ m ≤ n ∧ 0 < μ ∧ μ ≤ L ∧ A.rank = m ∧
        (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
        b ∈ Set.range (A *ᵥ ·) ∧ c ∈ Set.range (Aᵀ *ᵥ ·)) := rfl

@[simp, grind =]
theorem isStandingLPData_iff {m n : ℕ} {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {μ L : ℝ} :
    IsStandingLPData c A b μ L ↔
      1 ≤ m ∧ m ≤ n ∧ 0 < μ ∧ μ ≤ L ∧ A.rank = m ∧
        (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
        b ∈ Set.range (A *ᵥ ·) ∧ c ∈ Set.range (Aᵀ *ᵥ ·) := .rfl

/-- Every `1 × 1` positive-scalar matrix `A = !![σ]` with `σ ∈ [μ, L]` satisfies all standing LP
assumptions for any `c = ![c₀]` and `b = ![b₀]`. -/
theorem isStandingLPData_one_by_one {σ μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hσ : σ ∈ Set.Icc μ L) (c₀ b₀ : ℝ) :
    IsStandingLPData ![c₀] !![σ] ![b₀] μ L := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le hμ hσ.1
  let D : Matrix.FullSVD 1 1 := ⟨1, fun _ ↦ σ, 1⟩
  have hD : D.IsFullSVD !![σ] := by
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, fun _ ↦ hσ_pos.le,
      antitone_const, ?_⟩
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp [D, Matrix.FullSVD.sigmaMatrix_apply]
  have hsing : ∀ i : Fin (min 1 1),
      (Matrix.toEuclideanLin !![σ]).singularValues i = σ := fun i ↦ (hD.singularValues_eq i).symm
  have hrank : (!![σ] : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by
    have hpos : (0 : ℕ) < (!![σ] : Matrix (Fin 1) (Fin 1) ℝ).rank :=
      (hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨0, by decide⟩).mp hσ_pos
    have hle : (!![σ] : Matrix (Fin 1) (Fin 1) ℝ).rank ≤ 1 := by
      simpa using (!![σ] : Matrix (Fin 1) (Fin 1) ℝ).rank_le_card_height
    omega
  refine ⟨le_rfl, le_rfl, hμ, hμL, hrank, fun i ↦ by rw [hsing i]; exact hσ, ?_, ?_⟩
  · exact ⟨![b₀ / σ], by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, mul_div_cancel₀ _ hσ_pos.ne']⟩
  · exact ⟨![c₀ / σ], by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, mul_div_cancel₀ _ hσ_pos.ne']⟩

/-- Standard-form and equality KKT witness for the `1 × 1` LP `![σ], !![σ], ![σ]`. -/
theorem isKKTSol_one_by_one (σ : ℝ) :
    IsEqKKTSol ![σ] !![σ] ![σ] ![1] ![-1] ∧
      IsKKTSol ![σ] !![σ] ![σ] ![1] ![-1] := by
  have heq : IsEqKKTSol ![σ] !![σ] ![σ] ![1] ![-1] := by
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  exact ⟨heq, heq.to_isKKTSol fun j ↦ by fin_cases j; norm_num⟩

/-- `2 × 2` diagonal matrix `diag(1, 2)` satisfies all standing LP assumptions on `[1, 2]`. -/
theorem isStandingLPData_diag_one_two :
    IsStandingLPData ![1, 2] (Matrix.diagonal ![(1 : ℝ), 2]) ![1, 2] 1 2 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hPorth : P ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
  let D : Matrix.FullSVD 2 2 := ⟨P, ![2, 1], P⟩
  have hD : D.IsFullSVD (Matrix.diagonal ![(1 : ℝ), 2]) := by
    refine ⟨hPorth, hPorth, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [D]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]
    · rw [Matrix.FullSVD.eval_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
          Matrix.FullSVD.sigmaMatrix_apply, D, P, Matrix.of_apply, Matrix.diagonal_apply,
          Fin.isValue] <;>
        norm_num
  have hsing : ∀ i : Fin (min 2 2),
      (Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 2])).singularValues i ∈
        Set.Icc (1 : ℝ) 2 := fun i ↦ by
    rw [← hD.singularValues_eq i]
    fin_cases i <;> simp [D]
  have hrank : (Matrix.diagonal ![(1 : ℝ), 2]).rank = 2 := by
    have hlt : 1 < (Matrix.diagonal ![(1 : ℝ), 2]).rank :=
      (hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨1, by decide⟩).mp (by norm_num [D])
    have hle : (Matrix.diagonal ![(1 : ℝ), 2]).rank ≤ 2 := by
      simpa using (Matrix.diagonal ![(1 : ℝ), 2]).rank_le_card_height
    omega
  refine ⟨by decide, le_rfl, zero_lt_one, by norm_num, hrank, hsing, ?_, ?_⟩
  · exact ⟨![1, 1], by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]⟩
  · exact ⟨![1, 1], by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]⟩

private lemma eig_quad_eq {β σ lam : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β)
    (hlam : lam = eigPlus β σ ∨ lam = eigMinus β σ) :
    lam ^ 2 - β * σ ^ 2 * lam + σ ^ 2 = 0 := by
  have hsum : eigPlus β σ + eigMinus β σ = β * σ ^ 2 := eigPlus_add_eigMinus β σ
  have hprod : eigPlus β σ * eigMinus β σ = σ ^ 2 := eigPlus_mul_eigMinus_of_le hσ hβ
  rw [← hsum, ← hprod]
  rcases hlam with rfl | rfl <;> ring

/-- Explicit eigenvector relation for `updateM !![σ] β` at `eigPlus β σ` and `eigMinus β σ`. -/
theorem updateM_one_by_one_mulVec_eig {β σ lam : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β)
    (hlam : lam = eigPlus β σ ∨ lam = eigMinus β σ) :
    let z : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![-σ * lam⁻¹]
    z ≠ 0 ∧ updateM !![σ] β *ᵥ z = lam • z := by
  have hlam_pos : 0 < lam := by
    rcases hlam with rfl | rfl
    · exact eigPlus_pos_of_le hσ hβ
    · exact eigMinus_pos_of_le hσ hβ
  have hquad : lam ^ 2 - β * σ ^ 2 * lam + σ ^ 2 = 0 := eig_quad_eq hσ hβ hlam
  let z : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![-σ * lam⁻¹]
  have hz_ne : z ≠ 0 := fun h0 ↦ by simpa [z] using congrFun h0 (Sum.inl 0)
  refine ⟨hz_ne, ?_⟩
  ext (i | i) <;> fin_cases i
  · simp only [updateM_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_fin_one, Sum.elim_inl, Sum.elim_inr,
      smul_eq_mul, Pi.smul_apply, mul_one]
    field_simp [hlam_pos.ne']
    linarith
  · simp only [updateM_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.zero_apply,
      Matrix.of_apply, Matrix.cons_val_fin_one, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, mul_one, zero_mul, add_zero]
    field_simp [hlam_pos.ne']

/-- Product of `(1 - η t • M)` acting on an eigenvector `z` of `M` scales by
`(stepsizeProdPoly T η).eval lam`. -/
theorem orderedMatProd_sub_smul_mulVec_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (M : Matrix ι ι ℝ) (η : Fin T → ℝ) {z : ι → ℝ} {lam : ℝ}
    (hz : M *ᵥ z = lam • z) :
    orderedMatProd (fun t ↦ 1 - η t • M) *ᵥ z = ((stepsizeProdPoly T η).eval lam) • z := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [orderedMatProd_succ, ← Matrix.mulVec_mulVec, ih (fun t ↦ η t.castSucc),
      Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hz, smul_smul]
    nth_rw 1 [← one_smul ℝ z]
    rw [← sub_smul, smul_smul]
    conv_rhs => rw [stepsizeProdPoly_eval, Fin.prod_univ_castSucc, ← stepsizeProdPoly_eval]
    congr 1

/-- Any eigenvalue `lam` of `M` bounds `|(stepsizeProdPoly T η).eval lam|` by the operator norm
of `orderedMatProd (fun t ↦ 1 - η t • M)`. -/
theorem abs_eval_stepsizeProdPoly_le_opNorm_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (M : Matrix ι ι ℝ) (η : Fin T → ℝ) {z : ι → ℝ} {lam : ℝ}
    (hz_ne : z ≠ 0) (hz : M *ᵥ z = lam • z) :
    |(stepsizeProdPoly T η).eval lam| ≤ ‖orderedMatProd (fun t ↦ 1 - η t • M)‖ := by
  have hnorm_pos : 0 < euclidNorm z :=
    lt_of_le_of_ne (euclidNorm_nonneg z) (fun h ↦ hz_ne (euclidNorm_eq_zero.mp h.symm))
  have hmul := euclidNorm_mulVec_le_l2_opNorm (orderedMatProd (fun t ↦ 1 - η t • M)) z
  rw [orderedMatProd_sub_smul_mulVec_of_eig M η hz, euclidNorm_smul] at hmul
  exact le_of_mul_le_mul_right hmul hnorm_pos

private lemma matrix_diagonal_pow {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (T : ℕ) : (Matrix.diagonal d) ^ T = Matrix.diagonal (fun i ↦ d i ^ T) := by
  induction T with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij]
  | succ T ih =>
    nth_rw 1 [pow_succ]; rw [ih, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, pow_succ]

private lemma opNorm_le_of_conj_diag {α : Type*} [Fintype α] [DecidableEq α]
    {M X Xinv : Matrix α α ℝ} {d : α → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hX : X * Xinv = 1) (hX' : Xinv * X = 1) (hdiag : Xinv * M * X = Matrix.diagonal d)
    (hd : ∀ i, |d i| ≤ r) (T : ℕ) :
    ‖M ^ T‖ ≤ ‖X‖ * ‖Xinv‖ * r ^ T := by
  have hM : M = X * Matrix.diagonal d * Xinv := by
    calc M = (X * Xinv) * M * (X * Xinv) := by rw [hX, Matrix.one_mul, Matrix.mul_one]
      _ = X * (Xinv * M * X) * Xinv := by simp only [Matrix.mul_assoc]
      _ = X * Matrix.diagonal d * Xinv := by rw [hdiag]
  have hMT : M ^ T = X * (Matrix.diagonal d) ^ T * Xinv := by
    induction T with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hX]
    | succ T ih =>
      rw [pow_succ, ih, hM, pow_succ]
      calc (X * Matrix.diagonal d ^ T * Xinv) * (X * Matrix.diagonal d * Xinv)
          = X * Matrix.diagonal d ^ T * (Xinv * X) * Matrix.diagonal d * Xinv := by
            simp only [Matrix.mul_assoc]
        _ = X * (Matrix.diagonal d ^ T * Matrix.diagonal d) * Xinv := by
            rw [hX', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hMT, matrix_diagonal_pow]
  have hD : ‖Matrix.diagonal (fun i ↦ d i ^ T)‖ ≤ r ^ T := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg hr T)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd i) T
  calc ‖X * Matrix.diagonal (fun i ↦ d i ^ T) * Xinv‖
      ≤ ‖X * Matrix.diagonal (fun i ↦ d i ^ T)‖ * ‖Xinv‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖X‖ * ‖Matrix.diagonal (fun i ↦ d i ^ T)‖) * ‖Xinv‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖X‖ * ‖Xinv‖ * ‖Matrix.diagonal (fun i ↦ d i ^ T)‖ := by ring
    _ ≤ ‖X‖ * ‖Xinv‖ * r ^ T :=
        mul_le_mul_of_nonneg_left hD (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end StandingAndHelpers

/-! ### 2. Counterexample 1: Boundary `β = 2 / μ` -/

section BoundaryBeta

/-- Standing LP assumptions and `β ≥ 2 / μ` hold at `m = n = 1, A = !![1], μ = L = 1, β = 2`. -/
theorem boundary_standing_lp :
    IsStandingLPData ![1] !![(1 : ℝ)] ![1] 1 1 ∧
      IsEqKKTSol ![1] !![(1 : ℝ)] ![1] ![1] ![-1] ∧
      (2 : ℝ) ≥ 2 / 1 :=
  ⟨isStandingLPData_one_by_one zero_lt_one le_rfl ⟨le_rfl, le_rfl⟩ 1 1,
    (isKKTSol_one_by_one 1).1, by norm_num⟩

/-- At `β = 2 / μ` with `A = !![1], μ = 1`, `M - 1` is nonzero and nilpotent of index `2`. -/
theorem boundary_updateM_nilpotent_shift :
    let M := updateM !![(1 : ℝ)] 2
    (M - 1) ^ 2 = 0 ∧ M ≠ 1 := by
  dsimp only
  set M := updateM !![(1 : ℝ)] 2
  refine ⟨?_, ?_⟩
  · rw [sq]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M, updateM_def, Matrix.mul_apply, Matrix.one_apply] <;> norm_num
  · intro h1
    have h01 := congrFun (congrFun h1 (Sum.inl 0)) (Sum.inr 0)
    simp [M, updateM_def] at h01

/-- At `β = 2 / μ` (`m = n = 1, A = !![1], μ = 1, β = 2`), `M` is not diagonalizable over `ℝ`. -/
theorem boundary_not_diagonalizable :
    ¬ ∃ X D : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
      IsUnit X ∧ (∀ i j, i ≠ j → D i j = 0) ∧ X⁻¹ * updateM !![(1 : ℝ)] 2 * X = D := by
  rintro ⟨X, D, hX, hD_diag, hsim⟩
  set M := updateM !![(1 : ℝ)] 2
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hXXinv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdet
  have hXinvX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hdet
  have hshift : D - 1 = X⁻¹ * (M - 1) * X := by
    rw [← hsim]
    calc X⁻¹ * M * X - 1 = X⁻¹ * M * X - X⁻¹ * 1 * X := by rw [Matrix.mul_one, hXinvX]
      _ = X⁻¹ * (M - 1) * X := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have hnil : (D - 1) ^ 2 = 0 := by
    rw [hshift, sq]
    calc (X⁻¹ * (M - 1) * X) * (X⁻¹ * (M - 1) * X)
        = X⁻¹ * (M - 1) * (X * X⁻¹) * (M - 1) * X := by simp only [Matrix.mul_assoc]
      _ = X⁻¹ * ((M - 1) ^ 2) * X := by rw [hXXinv, Matrix.mul_one, sq]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [boundary_updateM_nilpotent_shift.1, Matrix.mul_zero, Matrix.zero_mul]
  have hD_one : D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hii := congrFun (congrFun hnil i) i
      rw [sq, Matrix.mul_apply, Matrix.zero_apply] at hii
      have hsum : ∑ k, (D - 1) i k * (D - 1) k i = (D i i - 1) ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro k _ hki
          simp [Matrix.sub_apply, hD_diag i k (Ne.symm hki), hD_diag k i hki, hki, hki.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hii; simpa [Matrix.one_apply] using sub_eq_zero.mp (sq_eq_zero_iff.mp hii)
    · simp [hD_diag i j hij, hij]
  rw [hD_one] at hsim
  have hM1 : M = 1 := by
    calc M = (X * X⁻¹) * M * (X * X⁻¹) := by rw [hXXinv, Matrix.one_mul, Matrix.mul_one]
      _ = X * (X⁻¹ * M * X) * X⁻¹ := by simp only [Matrix.mul_assoc]
      _ = X * 1 * X⁻¹ := by rw [hsim]
      _ = 1 := by rw [Matrix.mul_one, hXXinv]
  exact boundary_updateM_nilpotent_shift.2 hM1

/-- At `β = 2 / μ` (`β = 2, μ = 1`), the two nonzero eigenvalues coalesce and the denominator of
`γ` vanishes. -/
theorem boundary_eigen_collapse_and_gamma_denom :
    eigPlus 2 1 - eigMinus 2 1 = 0 ∧ (2 : ℝ) ^ 2 * 1 ^ 2 - 4 = 0 :=
  ⟨by rw [eigPlus_sub_eigMinus]; norm_num, by norm_num⟩

end BoundaryBeta

/-! ### 3. Counterexample 2: Transposed `B_i` in Block-Diagonalization of `Γᵀ Γ` -/

section TransposedBi

/-- The `2 × 2` block matrix `B_i` as stated in the paper's block-diagonalization lemma. -/
noncomputable def paperB1 (δ₁ δ₂ l₁ l₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (l₁ - l₂)) • !![δ₁ * (l₁ + l₂), -2 * δ₁ * l₂; 2 * δ₂ * l₁, -δ₂ * (l₁ + l₂)]

theorem paperB1_def (δ₁ δ₂ l₁ l₂ : ℝ) :
    paperB1 δ₁ δ₂ l₁ l₂ =
      (1 / (l₁ - l₂)) • !![δ₁ * (l₁ + l₂), -2 * δ₁ * l₂; 2 * δ₂ * l₁, -δ₂ * (l₁ + l₂)] := rfl

/-- Explicit eigenvector matrix `X` of `updateM !![1] 4` in `Fin 1 ⊕ Fin 1`. -/
noncomputable def eigMat41 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks !![(1 : ℝ)] !![1] !![-(2 - Real.sqrt 3)] !![-(2 + Real.sqrt 3)]

/-- Explicit inverse `X⁻¹` of `eigMat41`. -/
noncomputable def eigMatInv41 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (1 / (2 * Real.sqrt 3)) •
    Matrix.fromBlocks !![2 + Real.sqrt 3] !![1] !![-(2 - Real.sqrt 3)] !![-1]

private lemma eigMat41_mul_inv : eigMat41 * eigMatInv41 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [eigMat41, eigMatInv41, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.cons_val_fin_one, Matrix.one_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte] <;>
    field_simp [hne] <;> linarith

private lemma eigMat41_isUnit : IsUnit eigMat41 :=
  (Matrix.isUnit_iff_isUnit_det eigMat41).mpr (Matrix.isUnit_det_of_right_inverse eigMat41_mul_inv)

private lemma eigMat41_inv_eq : eigMat41⁻¹ = eigMatInv41 :=
  Matrix.inv_eq_right_inv eigMat41_mul_inv

private lemma eigMat41_inv_mul : eigMatInv41 * eigMat41 = 1 := by
  rw [← eigMat41_inv_eq]
  exact Matrix.nonsing_inv_mul eigMat41 ((Matrix.isUnit_iff_isUnit_det _).mp eigMat41_isUnit)

private lemma eigMat41_diag :
    eigMat41⁻¹ * updateM !![(1 : ℝ)] 4 * eigMat41 =
      Matrix.diagonal (Sum.elim ![2 + Real.sqrt 3] ![2 - Real.sqrt 3]) := by
  rw [eigMat41_inv_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [eigMat41, eigMatInv41, updateM_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.isValue, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.cons_val_fin_one, Matrix.neg_apply, Matrix.zero_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      reduceCtorEq, ↓reduceIte] <;>
    field_simp [hne] <;> linarith

private lemma eigMat41_conj_step (η : ℝ) :
    eigMat41⁻¹ * (1 - η • updateM !![(1 : ℝ)] 4) * eigMat41 =
      Matrix.diagonal (Sum.elim ![1 - η * (2 + Real.sqrt 3)] ![1 - η * (2 - Real.sqrt 3)]) := by
  calc eigMat41⁻¹ * (1 - η • updateM !![(1 : ℝ)] 4) * eigMat41
      = eigMat41⁻¹ * 1 * eigMat41 - η • (eigMat41⁻¹ * updateM !![(1 : ℝ)] 4 * eigMat41) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = 1 - η • Matrix.diagonal (Sum.elim ![2 + Real.sqrt 3] ![2 - Real.sqrt 3]) := by
        rw [Matrix.mul_one, (Matrix.nonsing_inv_mul eigMat41
          ((Matrix.isUnit_iff_isUnit_det _).mp eigMat41_isUnit)), eigMat41_diag]
    _ = _ := by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix β β ℝ) (e : α ≃ β) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e _ _ fun k ↦ rfl).symm

/-- Explicit counterexample to the stated block matrix `B_i` in the diagonalization of `Γᵀ Γ`
on `m = n = 1, A = !![1], μ = L = 1, β = 4, T = 1, η = ![1 / 2]` (reindexed to `Fin 2`). -/
theorem transposed_Bi_counterexample :
    let M := updateM !![(1 : ℝ)] 4
    let e := (finSumFinEquiv (m := 1) (n := 1)).symm
    let M₂ := M.submatrix e e
    let X₂ := eigMat41.submatrix e e
    let Γ := orderedMatProd (fun _ : Fin 1 ↦ 1 - (1 / 2 : ℝ) • M)
    let Γ₂ := Γ.submatrix e e
    let l₁ := 2 + Real.sqrt 3
    let l₂ := 2 - Real.sqrt 3
    let δ₁ := 1 - (1 / 2 : ℝ) * l₁
    let δ₂ := 1 - (1 / 2 : ℝ) * l₂
    IsStandingLPData ![1] !![(1 : ℝ)] ![1] 1 1 ∧
      (4 : ℝ) > 2 / 1 ∧
      X₂ * X₂⁻¹ = 1 ∧
      X₂⁻¹ * M₂ * X₂ = Matrix.diagonal ![l₁, l₂] ∧
      (X₂⁻¹ * Γ₂ᵀ * Γ₂ * X₂) 0 1 = -(2 + Real.sqrt 3) ∧
      ((paperB1 δ₁ δ₂ l₁ l₂) ^ 2) 0 1 = -(2 - Real.sqrt 3) ∧
      (X₂⁻¹ * Γ₂ᵀ * Γ₂ * X₂) 0 1 ≠ ((paperB1 δ₁ δ₂ l₁ l₂) ^ 2) 0 1 := by
  dsimp only
  set M := updateM !![(1 : ℝ)] 4
  set e := (finSumFinEquiv (m := 1) (n := 1)).symm
  set M₂ := M.submatrix e e
  set X₂ := eigMat41.submatrix e e
  set Xinv₂ := eigMatInv41.submatrix e e
  set Γ := orderedMatProd (fun _ : Fin 1 ↦ 1 - (1 / 2 : ℝ) • M)
  set Γ₂ := Γ.submatrix e e
  have he0 : e 0 = Sum.inl 0 := by decide
  have he1 : e 1 = Sum.inr 0 := by decide
  have hmul₂ : X₂ * Xinv₂ = 1 := by
    rw [← submatrix_mul_equiv _ _ e, eigMat41_mul_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hX₂_inv : X₂⁻¹ = Xinv₂ := Matrix.inv_eq_right_inv hmul₂
  have hXXinv₂ : X₂ * X₂⁻¹ = 1 := by rw [hX₂_inv, hmul₂]
  have hdiag₂ : X₂⁻¹ * M₂ * X₂ = Matrix.diagonal ![2 + Real.sqrt 3, 2 - Real.sqrt 3] := by
    rw [hX₂_inv, ← submatrix_mul_equiv _ _ e, ← submatrix_mul_equiv _ _ e, ← eigMat41_inv_eq,
      eigMat41_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [he0, he1]
  have h01_lhs : (X₂⁻¹ * Γ₂ᵀ * Γ₂ * X₂) 0 1 = -(2 + Real.sqrt 3) := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hΓ : Γ = 1 - (1 / 2 : ℝ) • M := by
      simp [Γ, orderedMatProd_succ, orderedMatProd_zero]
    rw [hX₂_inv]
    simp only [Xinv₂, Γ₂, X₂, hΓ, Matrix.transpose_submatrix,
      ← submatrix_mul_equiv _ _ e, Matrix.submatrix_apply, he0, he1]
    simp only [eigMatInv41, eigMat41, M, updateM_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.isValue, Matrix.smul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.cons_val_fin_one, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    field_simp [hne]; linarith
  have h01_rhs :
      ((paperB1 (1 - (1 / 2 : ℝ) * (2 + Real.sqrt 3)) (1 - (1 / 2 : ℝ) * (2 - Real.sqrt 3))
        (2 + Real.sqrt 3) (2 - Real.sqrt 3)) ^ 2) 0 1 = -(2 - Real.sqrt 3) := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [sq, paperB1_def]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp [hne]; ring
  have hne_01 : -(2 + Real.sqrt 3) ≠ -(2 - Real.sqrt 3) := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  refine ⟨isStandingLPData_one_by_one zero_lt_one le_rfl ⟨le_rfl, le_rfl⟩ 1 1, by norm_num,
    hXXinv₂, hdiag₂, h01_lhs, h01_rhs, by rw [h01_lhs, h01_rhs]; exact hne_01⟩

end TransposedBi

/-! ### 4. Counterexamples 3: Asymptotic Constant-Stepsize Lower Bound Discrepancies -/

section PropConstantLowerBound

/-- Discrepancy (3a): without the `1 / T` exponent, `‖(1 - η • M)^T‖ → 0` as `T → ∞` for any
convergent stepsize (shown at `η = 1 / 4` and `η = 1 / 3` on `A = !![1], μ = L = 1, β = 4`). -/
theorem prop_constant_missing_inv_T_exponent :
    IsStandingLPData ![1] !![(1 : ℝ)] ![1] 1 1 ∧
      Filter.Tendsto (fun T : ℕ ↦ ‖(1 - (1 / 4 : ℝ) • updateM !![(1 : ℝ)] 4) ^ T‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun T : ℕ ↦ ‖(1 - (1 / 3 : ℝ) • updateM !![(1 : ℝ)] 4) ^ T‖)
        Filter.atTop (nhds 0) := by
  have hstand := isStandingLPData_one_by_one zero_lt_one le_rfl ⟨le_rfl, le_rfl⟩ (1 : ℝ) 1
  have hsqrt_lt : Real.sqrt 3 < 174 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h_tendsto : ∀ η ∈ ({(1 / 4 : ℝ), 1 / 3} : Set ℝ),
      Filter.Tendsto (fun T : ℕ ↦ ‖(1 - η • updateM !![(1 : ℝ)] 4) ^ T‖)
        Filter.atTop (nhds 0) := by
    intro η hη
    let r : ℝ := 19 / 20
    let d : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1 - η * (2 + Real.sqrt 3)] ![1 - η * (2 - Real.sqrt 3)]
    have hdiag := eigMat41_conj_step η
    have hd : ∀ i, |d i| ≤ r := fun i ↦ by
      rcases hη with rfl | rfl <;> rcases i with i | i <;> fin_cases i <;>
        simp only [d, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one, abs_le] <;>
        constructor <;> linarith
    have hle : ∀ T : ℕ, ‖(1 - η • updateM !![(1 : ℝ)] 4) ^ T‖ ≤
        ‖eigMat41‖ * ‖eigMat41⁻¹‖ * r ^ T := fun T ↦ by
      rw [eigMat41_inv_eq] at hdiag ⊢
      exact opNorm_le_of_conj_diag (by norm_num) eigMat41_mul_inv eigMat41_inv_mul hdiag hd T
    have hlim : Filter.Tendsto (fun T : ℕ ↦ ‖eigMat41‖ * ‖eigMat41⁻¹‖ * r ^ T)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : r < 1)).const_mul (‖eigMat41‖ * ‖eigMat41⁻¹‖)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) hle
  exact ⟨hstand, h_tendsto (1 / 4) (Or.inl rfl), h_tendsto (1 / 3) (Or.inr rfl)⟩

/-- Discrepancy (3b): on `μ = 1, L = 2, β = 4, A = !![2]`, both `(λ_+(L) + λ_-(μ))⁻¹` and
`2 (λ_+(L) + λ_-(μ))⁻¹` yield a strictly larger worst-case spectral radius than
`η_true = 2 / (β L^2) = 1 / 8`. -/
theorem prop_constant_wrong_eta_star :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let η_paper := (eigPlus 4 2 + eigMinus 4 1)⁻¹
    let η_paper2 := 2 * (eigPlus 4 2 + eigMinus 4 1)⁻¹
    let η_true : ℝ := 2 / (4 * 2 ^ 2)
    IsStandingLPData ![2] A ![2] 1 2 ∧
      (4 : ℝ) > 2 / 1 ∧
      η_true = 1 / 8 ∧
      |1 - η_true * eigPlus 4 2| = 1 - η_true * eigMinus 4 2 ∧
      1 - η_true * eigMinus 4 2 < 1 - η_paper * eigMinus 4 2 ∧
      max |1 - η_true * eigPlus 4 2| |1 - η_true * eigMinus 4 2| <
        max |1 - η_paper * eigPlus 4 2| |1 - η_paper * eigMinus 4 2| ∧
      max |1 - η_true * eigPlus 4 2| |1 - η_true * eigMinus 4 2| <
        max |1 - η_paper2 * eigPlus 4 2| |1 - η_paper2 * eigMinus 4 2| := by
  dsimp only
  have hstand : IsStandingLPData ![2] !![(2 : ℝ)] ![2] 1 2 :=
    isStandingLPData_one_by_one zero_lt_one (by norm_num) ⟨by norm_num, le_rfl⟩ 2 2
  have hη : (2 : ℝ) / (4 * 2 ^ 2) = 1 / 8 := by norm_num
  have hsum2 : eigPlus 4 2 + eigMinus 4 2 = 16 := by rw [eigPlus_add_eigMinus]; norm_num
  have hminus2_pos : 0 < eigMinus 4 2 := eigMinus_pos (β := 4) (by norm_num) (by norm_num)
  have hlt_minus : eigMinus 4 2 < eigMinus 4 1 :=
    strictAntiOn_eigMinus (β := 4) zero_lt_one (by norm_num)
      (by norm_num : (1 : ℝ) ∈ Set.Ici 1) (by norm_num : (2 : ℝ) ∈ Set.Ici 1) (by norm_num)
  have hden_gt : 16 < eigPlus 4 2 + eigMinus 4 1 := by linarith
  have hnn : 0 ≤ 1 - (1 / 8 : ℝ) * eigMinus 4 2 := by
    linarith [eigMinus_lt_eigPlus (β := 4) (σ := 2) (by norm_num) (by norm_num)]
  have heq_true : |1 - (2 : ℝ) / (4 * 2 ^ 2) * eigPlus 4 2| =
      1 - (2 : ℝ) / (4 * 2 ^ 2) * eigMinus 4 2 := by
    have h1 : 1 - (1 / 8 : ℝ) * eigPlus 4 2 = -(1 - (1 / 8 : ℝ) * eigMinus 4 2) := by linarith
    rw [hη, h1, abs_neg, abs_of_nonneg hnn]
  have htrue_max : max |1 - (2 : ℝ) / (4 * 2 ^ 2) * eigPlus 4 2|
      |1 - (2 : ℝ) / (4 * 2 ^ 2) * eigMinus 4 2| = 1 - (1 / 8 : ℝ) * eigMinus 4 2 := by
    rw [heq_true, hη, abs_of_nonneg hnn, max_self]
  have hinv_lt : (eigPlus 4 2 + eigMinus 4 1)⁻¹ < (16 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hden_gt
  have hcmp1 : 1 - (2 : ℝ) / (4 * 2 ^ 2) * eigMinus 4 2 <
      1 - (eigPlus 4 2 + eigMinus 4 1)⁻¹ * eigMinus 4 2 := by rw [hη]; nlinarith
  have hcmp2 : 1 - (1 / 8 : ℝ) * eigMinus 4 2 <
      1 - 2 * (eigPlus 4 2 + eigMinus 4 1)⁻¹ * eigMinus 4 2 := by nlinarith
  refine ⟨hstand, by norm_num, hη, heq_true, hcmp1, ?_, ?_⟩
  · rw [htrue_max]
    exact lt_of_lt_of_le (by rwa [hη] at hcmp1) ((le_abs_self _).trans (le_max_right _ _))
  · rw [htrue_max]
    exact lt_of_lt_of_le hcmp2 ((le_abs_self _).trans (le_max_right _ _))

/-- Discrepancy (3c): under the true asymptotic optimal constant stepsize `η^* = 2 / (β L^2) =
1 / 8` for `μ = 1, L = 2, β = 4`, the lower bound fails on `A = !![1]` both at `T = 1` on the
eigenvector `x₂` and asymptotically for every `z ≠ 0` once `T ≥ T₀`. -/
theorem prop_constant_wrong_lambda_minus_mu :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let x₂ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![-(eigMinus 4 1)⁻¹]
    let r_paper := 1 - 2 / (eigPlus 4 2 / eigMinus 4 1 + 1)
    IsStandingLPData ![1] A ![1] 1 2 ∧
      x₂ ≠ 0 ∧
      (1 - (1 / 8 : ℝ) • updateM A 4) *ᵥ x₂ = (1 - (1 / 8 : ℝ) * eigMinus 4 1) • x₂ ∧
      1 - (1 / 8 : ℝ) * eigMinus 4 1 < r_paper ∧
      euclidNorm ((1 - (1 / 8 : ℝ) • updateM A 4) *ᵥ x₂) < r_paper ^ 1 * euclidNorm x₂ ∧
      (∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ z : Fin 1 ⊕ Fin 1 → ℝ, z ≠ 0 →
        euclidNorm (((1 - (1 / 8 : ℝ) • updateM A 4) ^ T) *ᵥ z) < r_paper ^ T * euclidNorm z) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  set x₂ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![-(eigMinus 4 1)⁻¹]
  set r_true : ℝ := 1 - (1 / 8 : ℝ) * eigMinus 4 1
  set r_paper : ℝ := 1 - 2 / (eigPlus 4 2 / eigMinus 4 1 + 1)
  have hstand : IsStandingLPData ![1] A ![1] 1 2 :=
    isStandingLPData_one_by_one zero_lt_one (by norm_num) ⟨le_rfl, by norm_num⟩ 1 1
  have heig := updateM_one_by_one_mulVec_eig (β := 4) (σ := 1) zero_lt_one (by norm_num)
    (Or.inr rfl)
  have hx₂_eq : x₂ = Sum.elim ![1] ![-(1 : ℝ) * (eigMinus 4 1)⁻¹] := by
    ext (i | i) <;> fin_cases i <;> simp [x₂]
  have hx₂_ne : x₂ ≠ 0 := by rw [hx₂_eq]; exact heig.1
  have hMx₂ : updateM A 4 *ᵥ x₂ = eigMinus 4 1 • x₂ := by rw [hx₂_eq]; exact heig.2
  have hstep_x₂ : (1 - (1 / 8 : ℝ) • updateM A 4) *ᵥ x₂ = r_true • x₂ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hMx₂, smul_smul]
    nth_rw 1 [← one_smul ℝ x₂]; rw [← sub_smul]
  have hm1_pos : 0 < eigMinus 4 1 := eigMinus_pos (β := 4) zero_lt_one (by norm_num)
  have hm_lt : eigMinus 4 2 < eigMinus 4 1 :=
    strictAntiOn_eigMinus (β := 4) zero_lt_one (by norm_num)
      (by norm_num : (1 : ℝ) ∈ Set.Ici 1) (by norm_num : (2 : ℝ) ∈ Set.Ici 1) (by norm_num)
  have hsum2 : eigPlus 4 2 + eigMinus 4 2 = 16 := by rw [eigPlus_add_eigMinus]; norm_num
  have hden_pos : 0 < eigPlus 4 2 + eigMinus 4 1 := by linarith
  have hr_lt : r_true < r_paper := by
    have hfrac : 2 / (eigPlus 4 2 / eigMinus 4 1 + 1) =
        2 * eigMinus 4 1 / (eigPlus 4 2 + eigMinus 4 1) := by field_simp [hm1_pos.ne']
    have hinv : 2 / (eigPlus 4 2 + eigMinus 4 1) < (1 / 8 : ℝ) := by
      rw [div_lt_iff₀ hden_pos]; linarith
    have hmul : 2 * eigMinus 4 1 / (eigPlus 4 2 + eigMinus 4 1) < (1 / 8 : ℝ) * eigMinus 4 1 := by
      rw [mul_div_right_comm]; exact mul_lt_mul_of_pos_right hinv hm1_pos
    dsimp only [r_true, r_paper]; rw [hfrac]; linarith
  have hnorm_x₂_pos : 0 < euclidNorm x₂ :=
    lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hx₂_ne (euclidNorm_eq_zero.mp h.symm))
  have hr_true_pos : 0 < r_true := by
    have hsum1 : eigPlus 4 1 + eigMinus 4 1 = 4 := by rw [eigPlus_add_eigMinus]; norm_num
    dsimp only [r_true]; linarith [eigPlus_pos (β := 4) (σ := 1) zero_lt_one (by norm_num)]
  have hT1 : euclidNorm ((1 - (1 / 8 : ℝ) • updateM A 4) *ᵥ x₂) < r_paper ^ 1 * euclidNorm x₂ := by
    rw [hstep_x₂, euclidNorm_smul, abs_of_pos hr_true_pos, pow_one]
    exact mul_lt_mul_of_pos_right hr_lt hnorm_x₂_pos
  have hr_paper_pos : 0 < r_paper := lt_trans hr_true_pos hr_lt
  have hT0 : ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ z : Fin 1 ⊕ Fin 1 → ℝ, z ≠ 0 →
      euclidNorm (((1 - (1 / 8 : ℝ) • updateM A 4) ^ T) *ᵥ z) < r_paper ^ T * euclidNorm z := by
    let d : Fin 1 ⊕ Fin 1 → ℝ :=
      Sum.elim ![1 - (1 / 8 : ℝ) * (2 + Real.sqrt 3)] ![1 - (1 / 8 : ℝ) * (2 - Real.sqrt 3)]
    have hdiag := eigMat41_conj_step (1 / 8)
    have hsqrt_gt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hm1_eq : eigMinus 4 1 = 2 - Real.sqrt 3 := by
      rw [eigMinus_def]
      have h12 : Real.sqrt (4 ^ 2 * 1 ^ 4 - 4 * 1 ^ 2) = 2 * Real.sqrt 3 := by
        rw [show (4 : ℝ) ^ 2 * 1 ^ 4 - 4 * 1 ^ 2 = 2 ^ 2 * 3 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h12]; ring
    have hd : ∀ i, |d i| ≤ r_true := fun i ↦ by
      rcases i with i | i <;> fin_cases i <;>
        simp only [d, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one, abs_le] <;>
        dsimp only [r_true] <;> constructor <;> linarith [hm1_eq]
    have htend : Filter.Tendsto
        (fun T : ℕ ↦ ‖eigMat41‖ * ‖eigMat41⁻¹‖ * (r_true / r_paper) ^ T)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr_true_pos.le
        hr_paper_pos.le) ((div_lt_one hr_paper_pos).mpr hr_lt)).const_mul
        (‖eigMat41‖ * ‖eigMat41⁻¹‖)
    obtain ⟨T₀, hT₀⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
    refine ⟨T₀, fun T hT z hz ↦ ?_⟩
    have hnorm_z : 0 < euclidNorm z :=
      lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hz (euclidNorm_eq_zero.mp h.symm))
    have hbound :
        ‖(1 - (1 / 8 : ℝ) • updateM A 4) ^ T‖ ≤ ‖eigMat41‖ * ‖eigMat41⁻¹‖ * r_true ^ T := by
      rw [eigMat41_inv_eq] at hdiag ⊢
      exact opNorm_le_of_conj_diag hr_true_pos.le eigMat41_mul_inv eigMat41_inv_mul hdiag hd T
    have hC_lt : ‖eigMat41‖ * ‖eigMat41⁻¹‖ * r_true ^ T < r_paper ^ T := by
      have hpow_pos : 0 < r_paper ^ T := pow_pos hr_paper_pos T
      have hdiv := hT₀ T hT
      rw [div_pow] at hdiv
      calc ‖eigMat41‖ * ‖eigMat41⁻¹‖ * r_true ^ T
          = (‖eigMat41‖ * ‖eigMat41⁻¹‖ * (r_true ^ T / r_paper ^ T)) * r_paper ^ T := by
            field_simp [hpow_pos.ne']
        _ < 1 * r_paper ^ T := mul_lt_mul_of_pos_right hdiv hpow_pos
        _ = r_paper ^ T := one_mul _
    exact (euclidNorm_mulVec_le_l2_opNorm _ z).trans_lt
      (mul_lt_mul_of_pos_right (lt_of_le_of_lt hbound hC_lt) hnorm_z)
  exact ⟨hstand, hx₂_ne, hstep_x₂, hr_lt, hT1, hT0⟩

end PropConstantLowerBound

/-! ### 5. Counterexamples 4: Finite-Horizon Theorem and Polynomial-Stepsize Discrepancies -/

section Theorem1AndPolynomial

private lemma sin_ge_linear {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi / 2) (hab : a ≤ b) :
    2 / Real.pi * a ≤ Real.sin b :=
  (mul_le_mul_of_nonneg_left hab (by positivity)).trans (Real.mul_le_sin (ha.trans hab) hb)

private lemma cheb61_cos_gap (j : Fin 62) :
    ((j : ℕ) ≤ 10 ∧ Real.cos (Real.pi / 6) + 1 / 1098 ≤
        Real.cos ((j : ℝ) * Real.pi / 61)) ∨
      (11 ≤ (j : ℕ) ∧ Real.cos ((j : ℝ) * Real.pi / 61) ≤
        Real.cos (Real.pi / 6) - 5 / 549) := by
  by_cases hj : (j : ℕ) ≤ 10
  · left; refine ⟨hj, ?_⟩
    set θ : ℝ := (j : ℝ) * Real.pi / 61
    have hj_real : (j : ℝ) ≤ 10 := by exact_mod_cast hj
    have hθ_nn : 0 ≤ θ := by positivity
    have hθ_le : θ ≤ 10 * Real.pi / 61 := by dsimp only [θ]; nlinarith [Real.pi_pos]
    have hsin1 : 1 / 6 ≤ Real.sin ((Real.pi / 6 + θ) / 2) := by
      rw [show (1 / 6 : ℝ) = 2 / Real.pi * (Real.pi / 12) by field_simp [Real.pi_pos.ne']; norm_num]
      exact sin_ge_linear (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsin2 : 1 / 366 ≤ Real.sin ((Real.pi / 6 - θ) / 2) := by
      rw [show (1 / 366 : ℝ) = 2 / Real.pi * (Real.pi / 732) by
        field_simp [Real.pi_pos.ne']; norm_num]
      exact sin_ge_linear (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsub : Real.cos θ - Real.cos (Real.pi / 6) =
        2 * Real.sin ((Real.pi / 6 + θ) / 2) * Real.sin ((Real.pi / 6 - θ) / 2) := by
      rw [Real.cos_sub_cos, show Real.sin ((θ - Real.pi / 6) / 2) =
        -Real.sin ((Real.pi / 6 - θ) / 2) by rw [← Real.sin_neg]; congr 1; ring,
        add_comm θ (Real.pi / 6)]; ring
    linarith [show (1 / 1098 : ℝ) ≤
      2 * Real.sin ((Real.pi / 6 + θ) / 2) * Real.sin ((Real.pi / 6 - θ) / 2) by nlinarith]
  · right
    have hj11 : 11 ≤ (j : ℕ) := by omega
    refine ⟨hj11, ?_⟩
    set θ : ℝ := (j : ℝ) * Real.pi / 61
    set θ₀ : ℝ := 11 * Real.pi / 61
    have hj_real : (11 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj11
    have hj_le61 : (j : ℝ) ≤ 61 := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
    have hθ_le_pi : θ ≤ Real.pi := by
      dsimp only [θ]; rw [div_le_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]
    have hcos_le : Real.cos θ ≤ Real.cos θ₀ := Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity) hθ_le_pi (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hj_real Real.pi_pos.le) (by norm_num))
    have hsin1 : 1 / 3 ≤ Real.sin ((Real.pi / 6 + θ₀) / 2) := by
      rw [show (1 / 3 : ℝ) = 2 / Real.pi * (Real.pi / 6) by field_simp [Real.pi_pos.ne']; norm_num]
      exact sin_ge_linear (by positivity) (by dsimp only [θ₀]; linarith [Real.pi_pos])
        (by dsimp only [θ₀]; linarith [Real.pi_pos])
    have hsin2 : 5 / 366 ≤ Real.sin ((θ₀ - Real.pi / 6) / 2) := by
      rw [show (5 / 366 : ℝ) = 2 / Real.pi * (5 * Real.pi / 732) by
        field_simp [Real.pi_pos.ne']; norm_num]
      exact sin_ge_linear (by positivity) (by dsimp only [θ₀]; linarith [Real.pi_pos])
        (by dsimp only [θ₀]; linarith [Real.pi_pos])
    have hsub : Real.cos (Real.pi / 6) - Real.cos θ₀ =
        2 * Real.sin ((Real.pi / 6 + θ₀) / 2) * Real.sin ((θ₀ - Real.pi / 6) / 2) := by
      rw [Real.cos_sub_cos, show Real.sin ((Real.pi / 6 - θ₀) / 2) =
        -Real.sin ((θ₀ - Real.pi / 6) / 2) by rw [← Real.sin_neg]; congr 1; ring]; ring
    linarith [show (5 / 549 : ℝ) ≤
      2 * Real.sin ((Real.pi / 6 + θ₀) / 2) * Real.sin ((θ₀ - Real.pi / 6) / 2) by nlinarith]

/-- Discrepancy (4a): for `μ = 1, L = 2, β = 2 + 10⁻¹⁰, T = 61`, every real stepsize schedule
`η : Fin 61 → ℝ` violates the stated `λ_-(μ)` bound on some `A = !![σ]` (`σ ∈ [1, 2]`). -/
theorem theorem1_wrong_lambda_minus_mu :
    let β : ℝ := 2 + (10 : ℝ)⁻¹ ^ 10
    ∀ η : Fin 61 → ℝ, ∃ σ ∈ Set.Icc (1 : ℝ) 2, ∃ z₀ : Fin 1 ⊕ Fin 1 → ℝ,
      z₀ ≠ 0 ∧
      euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM !![σ] β) *ᵥ z₀) >
        Real.sqrt (2 + 4 * gammaConst β 1) *
          (1 - 2 / (Real.sqrt (eigPlus β 2 / eigMinus β 1) + 1)) ^ 61 * euclidNorm z₀ := by
  intro β η
  have hβ_gt : 2 / 1 < β := by dsimp only [β]; norm_num
  have hβ_2 : 2 / 2 < β := by dsimp only [β]; norm_num
  set a := eigMinus β 2
  set b := eigPlus β 2
  set a₁ := eigMinus β 1
  set b₁ := eigPlus β 1
  have ha_pos : 0 < a := eigMinus_pos (by norm_num) hβ_2
  have hab : a < b := eigMinus_lt_eigPlus (by norm_num) hβ_2
  obtain ⟨j, hj_lb⟩ := exists_shiftedChebExtremum_le_abs_eval (t := 61) (by decide) ha_pos hab
    (natDegree_stepsizeProdPoly_le 61 η) (stepsizeProdPoly_eval_zero 61 η)
  set lam := shiftedChebExtremum 61 a b j
  have hlam_mem : lam ∈ Set.Icc a b := shiftedChebExtremum_mem_Icc 61 hab.le j
  set d2 := Real.sqrt (β ^ 2 * 2 ^ 4 - 4 * 2 ^ 2)
  have hba_sub : (b - a) / 2 = d2 / 2 := by
    rw [show b - a = d2 from eigPlus_sub_eigMinus β 2]
  have hba_add : (b + a) / 2 = 2 * β := by
    rw [show b + a = β * 2 ^ 2 from eigPlus_add_eigMinus β 2]; ring
  have hrad_2_lo : 2 * Real.sqrt 3 < (b - a) / 2 := by
    have hsq : 4 * Real.sqrt 3 < d2 := by
      rw [Real.lt_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
      dsimp only [β]; norm_num
    rw [hba_sub]; linarith
  have hrad_2_hi : (b - a) / 2 < 2 * (17321 / 10000 : ℝ) := by
    have hsq : d2 < 4 * (17321 / 10000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; dsimp only [β]; norm_num
    rw [hba_sub]; linarith
  have hrad_1_hi : Real.sqrt (β ^ 2 * 1 ^ 4 - 4 * 1 ^ 2) < (1 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; dsimp only [β]; norm_num
  have ha1_gt : (9999 / 10000 : ℝ) < a₁ := by
    have : a₁ = (β * 1 ^ 2 - Real.sqrt (β ^ 2 * 1 ^ 4 - 4 * 1 ^ 2)) / 2 := rfl
    rw [this]; dsimp only [β] at hrad_1_hi ⊢; linarith
  have hb1_lt : b₁ < (10001 / 10000 : ℝ) := by
    have : b₁ = (β * 1 ^ 2 + Real.sqrt (β ^ 2 * 1 ^ 4 - 4 * 1 ^ 2)) / 2 := rfl
    rw [this]; dsimp only [β] at hrad_1_hi ⊢; linarith
  have hlam_avoid : lam ∈ Set.Icc a a₁ ∨ lam ∈ Set.Icc b₁ b := by
    have hlam_eq : lam = 2 * β - ((b - a) / 2) * Real.cos ((j : ℝ) * Real.pi / 61) := by
      rw [show lam = shiftedChebExtremum 61 a b j from rfl, shiftedChebExtremum_def,
        chebExtremum_def, hba_add]
      simp [Nat.cast_ofNat]; ring
    have hsqrt3_gt : (1732 / 1000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt3_lt : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rcases cheb61_cos_gap j with ⟨_, hcos⟩ | ⟨_, hcos⟩
    · left; refine ⟨hlam_mem.1, ?_⟩
      have hcos_pos : 0 < Real.cos (Real.pi / 6) + 1 / 1098 := by rw [Real.cos_pi_div_six]; linarith
      have hmul : 2 * Real.sqrt 3 * (Real.cos (Real.pi / 6) + 1 / 1098) <
          ((b - a) / 2) * Real.cos ((j : ℝ) * Real.pi / 61) :=
        (mul_lt_mul_of_pos_right hrad_2_lo hcos_pos).trans_le
          (mul_le_mul_of_nonneg_left hcos (by linarith [hab]))
      have h1 : 2 * Real.sqrt 3 * (Real.cos (Real.pi / 6) + 1 / 1098) = 3 + Real.sqrt 3 / 549 := by
        rw [Real.cos_pi_div_six, show 2 * Real.sqrt 3 * (Real.sqrt 3 / 2 + 1 / 1098) =
          Real.sqrt 3 ^ 2 + Real.sqrt 3 / 549 by ring, Real.sq_sqrt (by norm_num)]
      dsimp only [β] at hlam_eq; linarith
    · right; refine ⟨?_, hlam_mem.2⟩
      have hmul : ((b - a) / 2) * Real.cos ((j : ℝ) * Real.pi / 61) <
          2 * (17321 / 10000 : ℝ) * (Real.cos (Real.pi / 6) - 5 / 549) :=
        (mul_le_mul_of_nonneg_left hcos (by linarith [hab])).trans_lt
          (mul_lt_mul_of_pos_right hrad_2_hi (by rw [Real.cos_pi_div_six]; linarith))
      rw [Real.cos_pi_div_six] at hmul
      dsimp only [β] at hlam_eq; nlinarith
  have hσ_exists : ∃ σ ∈ Set.Icc (1 : ℝ) 2, eigMinus β σ = lam ∨ eigPlus β σ = lam := by
    have hcont_disc : Continuous (fun σ : ℝ ↦ Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) :=
      ((continuous_const.mul (continuous_pow 4)).sub (continuous_const.mul (continuous_pow 2))).sqrt
    rcases hlam_avoid with hm_mem | hp_mem
    · obtain ⟨σ, hσ_mem, hσ_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
        (((continuous_const.mul (continuous_pow 2)).sub hcont_disc).div_const 2).continuousOn hm_mem
      exact ⟨σ, hσ_mem, Or.inl hσ_eq⟩
    · obtain ⟨σ, hσ_mem, hσ_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
        (((continuous_const.mul (continuous_pow 2)).add hcont_disc).div_const 2).continuousOn hp_mem
      exact ⟨σ, hσ_mem, Or.inr hσ_eq⟩
  obtain ⟨σ, hσ_mem, hσ_eig⟩ := hσ_exists
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ_mem.1
  have hβ_σ : 2 / σ < β :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two zero_lt_one hσ_mem.1) hβ_gt
  obtain ⟨hz₀_ne, hMz₀⟩ :=
    updateM_one_by_one_mulVec_eig hσ_pos hβ_σ.le (hσ_eig.symm.imp Eq.symm Eq.symm)
  set z₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![-σ * lam⁻¹]
  have hnorm_z₀ : 0 < euclidNorm z₀ :=
    lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hz₀_ne (euclidNorm_eq_zero.mp h.symm))
  have hκ_true : 1 < b / a := (one_lt_div ha_pos).mpr hab
  have hratio : (b + a) / (b - a) = (b / a + 1) / (b / a - 1) := by field_simp [ha_pos.ne']
  have hcheb_gt := lt_inv_T_eval_kappa_ratio (t := 61) (by decide) hκ_true
  rw [← hratio] at hcheb_gt
  have hrate_true_lo : (576 / 1000 : ℝ) < 1 - 2 / (Real.sqrt (b / a) + 1) := by
    have hprod2 : b * a = 4 := by
      have h := eigPlus_mul_eigMinus (by norm_num : (0 : ℝ) < 2) hβ_2
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h; exact h
    have hba_eq : b / a = (b / 2) ^ 2 := by
      have : b / a = b ^ 2 / (b * a) := by field_simp [ha_pos.ne']
      rw [this, hprod2]; ring
    have hb_gt : 2 * (197 / 53 : ℝ) < b := by
      have h1 : 4 * (91 / 53 : ℝ) < d2 := by
        rw [Real.lt_sqrt (by norm_num)]; dsimp only [β]; norm_num
      have hb_eq : b = (β * 4 + d2) / 2 := by rw [show b = eigPlus β 2 from rfl, eigPlus_def]; ring
      rw [hb_eq]; dsimp only [β] at *; linarith
    have hsqrt_ba : (197 / 53 : ℝ) < Real.sqrt (b / a) := by
      rw [hba_eq, Real.sqrt_sq (by linarith)]; linarith
    rw [lt_sub_comm, div_lt_iff₀ (by positivity)]; linarith
  have hrate_paper_hi : 1 - 2 / (Real.sqrt (b / a₁) + 1) < (465 / 1000 : ℝ) := by
    have hb_hi : b < (74643 / 10000 : ℝ) := by
      have hb_eq : b = (β * 4 + d2) / 2 := by rw [show b = eigPlus β 2 from rfl, eigPlus_def]; ring
      rw [hb_eq]; dsimp only [β] at *; linarith
    have ha1_pos : 0 < a₁ := eigMinus_pos zero_lt_one hβ_gt
    have hratio_hi : b / a₁ < (293 / 107 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ ha1_pos]
      nlinarith [show (74643 / 10000 : ℝ) < (293 / 107 : ℝ) ^ 2 * (9999 / 10000 : ℝ) by norm_num]
    have hsqrt_hi : Real.sqrt (b / a₁) < (293 / 107 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; exact hratio_hi
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]; linarith
  have hgamma_hi : Real.sqrt (2 + 4 * gammaConst β 1) < (200001 : ℝ) := by
    have hden_lo : (4 : ℝ) * (10 : ℝ)⁻¹ ^ 10 < β ^ 2 * 1 ^ 2 - 4 := by dsimp only [β]; norm_num
    have hgam : gammaConst β 1 < (10 : ℝ) ^ 10 := by
      rw [gammaConst_def, div_lt_iff₀ (by positivity)]; norm_num at hden_lo ⊢
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [show (2 : ℝ) + 4 * (10 : ℝ) ^ 10 < 200001 ^ 2 by norm_num]
  have hrhs_lt : Real.sqrt (2 + 4 * gammaConst β 1) *
      (1 - 2 / (Real.sqrt (b / a₁) + 1)) ^ 61 < (576 / 1000 : ℝ) ^ 61 := by
    have hnn1 : 0 ≤ 1 - 2 / (Real.sqrt (b / a₁) + 1) := by
      have hba1 : 1 ≤ b / a₁ := (one_le_div (eigMinus_pos zero_lt_one hβ_gt)).mpr
        ((eigMinus_le_eigPlus β 1).trans
          (eigPlus_le_of_mem_Icc zero_lt_one hβ_gt ⟨le_rfl, by norm_num⟩))
      have h1 : 1 ≤ Real.sqrt (b / a₁) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hba1
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hpow := pow_lt_pow_left₀ hrate_paper_hi hnn1 (by decide : 61 ≠ 0)
    exact (mul_lt_mul'' hgamma_hi hpow (Real.sqrt_nonneg _)
      (pow_nonneg hnn1 61)).trans (by norm_num)
  have hpoly_gt : Real.sqrt (2 + 4 * gammaConst β 1) *
      (1 - 2 / (Real.sqrt (b / a₁) + 1)) ^ 61 < |(stepsizeProdPoly 61 η).eval lam| :=
    hrhs_lt.trans ((pow_lt_pow_left₀ hrate_true_lo (by norm_num) (by decide)).trans
      (hcheb_gt.trans_le hj_lb))
  refine ⟨σ, hσ_mem, z₀, hz₀_ne, ?_⟩
  rw [orderedMatProd_sub_smul_mulVec_of_eig (updateM !![σ] β) η hMz₀, euclidNorm_smul]
  exact mul_lt_mul_of_pos_right hpoly_gt hnorm_z₀

/-- Discrepancy (4b): reading `κ` as the instance-dependent condition number `κ(M)` cannot hold
simultaneously across `A = !![1], !![10], !![100]` at `T = 2, μ = 1, L = 100, β = 4`. -/
theorem theorem1_instance_kappa_impossible :
    IsStandingLPData ![1] !![(1 : ℝ)] ![1] 1 100 ∧
      IsStandingLPData ![10] !![(10 : ℝ)] ![10] 1 100 ∧
      IsStandingLPData ![100] !![(100 : ℝ)] ![100] 1 100 ∧
      ∀ η : Fin 2 → ℝ, ¬ (
        ‖orderedMatProd (fun t ↦ 1 - η t • updateM !![(1 : ℝ)] 4)‖ ≤
          Real.sqrt (2 + 4 * gammaConst 4 1) *
            (1 - 2 / (Real.sqrt (eigPlus 4 1 / eigMinus 4 1) + 1)) ^ 2 ∧
        ‖orderedMatProd (fun t ↦ 1 - η t • updateM !![(10 : ℝ)] 4)‖ ≤
          Real.sqrt (2 + 4 * gammaConst 4 1) *
            (1 - 2 / (Real.sqrt (eigPlus 4 10 / eigMinus 4 10) + 1)) ^ 2 ∧
        ‖orderedMatProd (fun t ↦ 1 - η t • updateM !![(100 : ℝ)] 4)‖ ≤
          Real.sqrt (2 + 4 * gammaConst 4 1) *
            (1 - 2 / (Real.sqrt (eigPlus 4 100 / eigMinus 4 100) + 1)) ^ 2) := by
  refine ⟨isStandingLPData_one_by_one zero_lt_one (by norm_num) ⟨le_rfl, by norm_num⟩ 1 1,
    isStandingLPData_one_by_one zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩ 10 10,
    isStandingLPData_one_by_one zero_lt_one (by norm_num) ⟨by norm_num, le_rfl⟩ 100 100, ?_⟩
  rintro η ⟨hB1, hB2, hB3⟩
  set x₀ := eigMinus 4 1
  set x₁ := eigPlus 4 10
  set x₂ := eigPlus 4 100
  set d1 := Real.sqrt (4 ^ 2 * 1 ^ 4 - 4 * 1 ^ 2)
  set d10 := Real.sqrt (4 ^ 2 * 10 ^ 4 - 4 * 10 ^ 2)
  set d100 := Real.sqrt (4 ^ 2 * 100 ^ 4 - 4 * 100 ^ 2)
  have hx₀_pos : 0 < x₀ := eigMinus_pos (β := 4) zero_lt_one (by norm_num)
  have hx₀_eq : x₀ = (4 - d1) / 2 := by
    rw [show x₀ = eigMinus 4 1 from rfl, eigMinus_def]; norm_num [d1]
  have hx₁_eq : x₁ = (400 + d10) / 2 := by
    rw [show x₁ = eigPlus 4 10 from rfl, eigPlus_def]; norm_num [d10]
  have hx₂_eq : x₂ = (40000 + d100) / 2 := by
    rw [show x₂ = eigPlus 4 100 from rfl, eigPlus_def]; norm_num [d100]
  have hx₀_lt1 : x₀ < 1 := by linarith [show 2 < d1 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
  have hx₁_lo : 390 < x₁ := by
    linarith [show 380 < d10 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
  have hx₁_hi : x₁ < 400 := by
    linarith [show d10 < 400 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have hx₂_lo : 39900 < x₂ := by
    linarith [show 39800 < d100 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
  have hx₂_hi : x₂ < 40000 := by
    linarith [show d100 < 40000 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  clear hx₀_eq hx₁_eq hx₂_eq d1 d10 d100
  obtain ⟨hz₀_ne, hMz₀⟩ :=
    updateM_one_by_one_mulVec_eig (β := 4) (σ := 1) zero_lt_one (by norm_num) (Or.inr rfl)
  obtain ⟨hz₁_ne, hMz₁⟩ :=
    updateM_one_by_one_mulVec_eig (β := 4) (σ := 10) (by norm_num) (by norm_num) (Or.inl rfl)
  obtain ⟨hz₂_ne, hMz₂⟩ :=
    updateM_one_by_one_mulVec_eig (β := 4) (σ := 100) (by norm_num) (by norm_num) (Or.inl rfl)
  set p := stepsizeProdPoly 2 η
  have hp0 : |p.eval x₀| ≤ 2 / 3 := by
    have hle := (abs_eval_stepsizeProdPoly_le_opNorm_of_eig _ η hz₀_ne hMz₀).trans hB1
    have hgam : Real.sqrt (2 + 4 * gammaConst 4 1) < 2 := by
      rw [Real.sqrt_lt' (by norm_num), gammaConst_def]; norm_num
    have hkap : eigPlus 4 1 / eigMinus 4 1 = (eigPlus 4 1) ^ 2 := by
      have hprod := eigPlus_mul_eigMinus (β := 4) (σ := 1) zero_lt_one (by norm_num)
      have hm1_ne : eigMinus 4 1 ≠ 0 := hx₀_pos.ne'
      field_simp [hm1_ne]; norm_num at hprod; rw [sq, mul_assoc, hprod, mul_one]
    have hp1_eq : eigPlus 4 1 = 2 + Real.sqrt 3 := by
      rw [eigPlus_def, show (4 : ℝ) ^ 2 * 1 ^ 4 - 4 * 1 ^ 2 = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
    have hrate : (1 - 2 / (Real.sqrt (eigPlus 4 1 / eigMinus 4 1) + 1)) ^ 2 = 1 / 3 := by
      rw [hkap, Real.sqrt_sq (eigPlus_pos (β := 4) zero_lt_one (by norm_num)).le, hp1_eq]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hpos : (3 : ℝ) + Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hpos]; nlinarith
    rw [hrate] at hle; linarith
  have hbound_two : ∀ σ : ℝ, 0 < σ → 2 / σ < 4 →
      Real.sqrt (2 + 4 * gammaConst 4 1) *
        (1 - 2 / (Real.sqrt (eigPlus 4 σ / eigMinus 4 σ) + 1)) ^ 2 < 2 := fun σ hσ hβσ ↦ by
    have hgam : Real.sqrt (2 + 4 * gammaConst 4 1) < 2 := by
      rw [Real.sqrt_lt' (by norm_num), gammaConst_def]; norm_num
    have hk_pos : 0 < Real.sqrt (eigPlus 4 σ / eigMinus 4 σ) :=
      Real.sqrt_pos.mpr (div_pos (eigPlus_pos hσ hβσ) (eigMinus_pos hσ hβσ))
    have h1 : 1 - 2 / (Real.sqrt (eigPlus 4 σ / eigMinus 4 σ) + 1) < 1 := by
      linarith [show 0 < 2 / (Real.sqrt (eigPlus 4 σ / eigMinus 4 σ) + 1) by positivity]
    have h2 : -1 < 1 - 2 / (Real.sqrt (eigPlus 4 σ / eigMinus 4 σ) + 1) := by
      have : 2 / (Real.sqrt (eigPlus 4 σ / eigMinus 4 σ) + 1) < 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hsq_le : (1 - 2 / (Real.sqrt (eigPlus 4 σ / eigMinus 4 σ) + 1)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.sqrt_nonneg (2 + 4 * gammaConst 4 1)]
  have hp1 : |p.eval x₁| ≤ 2 := (abs_eval_stepsizeProdPoly_le_opNorm_of_eig _ η hz₁_ne hMz₁).trans
    (hB2.trans (hbound_two 10 (by norm_num) (by norm_num)).le)
  have hp2 : |p.eval x₂| ≤ 2 := (abs_eval_stepsizeProdPoly_le_opNorm_of_eig _ η hz₂_ne hMz₂).trans
    (hB3.trans (hbound_two 100 (by norm_num) (by norm_num)).le)
  let L0 := (x₁ * x₂) / ((x₁ - x₀) * (x₂ - x₀))
  let L1 := -(x₀ * x₂) / ((x₁ - x₀) * (x₂ - x₁))
  let L2 := (x₀ * x₁) / ((x₂ - x₀) * (x₂ - x₁))
  have hlag : 1 = L0 * p.eval x₀ + L1 * p.eval x₁ + L2 * p.eval x₂ := by
    simp only [L0, L1, L2, p, stepsizeProdPoly_eval, Fin.prod_univ_two, Fin.isValue]
    field_simp [show x₁ - x₀ ≠ 0 by linarith, show x₂ - x₀ ≠ 0 by linarith,
      show x₂ - x₁ ≠ 0 by linarith]; ring
  have hL0 : |L0| ≤ 104 / 100 := by
    rw [abs_of_nonneg (div_nonneg (by positivity) (by nlinarith)), div_le_iff₀ (by nlinarith)]
    nlinarith
  have hL1 : |L1| ≤ 1 / 100 := by
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith))]
    dsimp only [L1]; rw [neg_div, neg_neg, div_le_iff₀ (by nlinarith)]; nlinarith
  have hL2 : |L2| ≤ 1 / 100 := by
    rw [abs_of_nonneg (div_nonneg (by positivity) (by nlinarith)), div_le_iff₀ (by nlinarith)]
    nlinarith
  have htri : (1 : ℝ) ≤ |L0| * |p.eval x₀| + |L1| * |p.eval x₁| + |L2| * |p.eval x₂| := by
    have h0 : |L0 * p.eval x₀ + L1 * p.eval x₁ + L2 * p.eval x₂| = 1 := by rw [← hlag]; norm_num
    linarith [abs_add_le (L0 * p.eval x₀ + L1 * p.eval x₁) (L2 * p.eval x₂),
      abs_add_le (L0 * p.eval x₀) (L1 * p.eval x₁),
      abs_mul L0 (p.eval x₀), abs_mul L1 (p.eval x₁), abs_mul L2 (p.eval x₂)]
  have hsum : |L0| * |p.eval x₀| + |L1| * |p.eval x₁| + |L2| * |p.eval x₂| ≤
      (104 / 100 : ℝ) * (2 / 3) + (1 / 100) * 2 + (1 / 100) * 2 :=
    by linarith [mul_le_mul hL0 hp0 (abs_nonneg _) (by norm_num),
      mul_le_mul hL1 hp1 (abs_nonneg _) (by norm_num),
      mul_le_mul hL2 hp2 (abs_nonneg _) (by norm_num)]
  linarith

/-- Discrepancy (4c): missing factor `2` in the hyperbolic Chebyshev bound at `T = 1, κ = 4`
(realized on `A = !![1], β = 5 / 2` where `eigPlus (5 / 2) 1 / eigMinus (5 / 2) 1 = 4`). -/
theorem missing_factor_two_chebyshev_bound :
    IsStandingLPData ![1] !![(1 : ℝ)] ![1] 1 1 ∧
      (5 / 2 : ℝ) > 2 / 1 ∧
      eigPlus (5 / 2) 1 / eigMinus (5 / 2) 1 = 4 ∧
      ((Polynomial.Chebyshev.T ℝ 1).eval ((4 + 1 : ℝ) / (4 - 1)))⁻¹ = 3 / 5 ∧
      (3 : ℝ) / 5 > ((Real.sqrt 4 - 1) / (Real.sqrt 4 + 1)) ^ 1 := by
  have hsq : Real.sqrt ((5 / 2 : ℝ) ^ 2 * 1 ^ 4 - 4 * 1 ^ 2) = 3 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hp : eigPlus (5 / 2) 1 = 2 := by rw [eigPlus_def, hsq]; norm_num
  have hm : eigMinus (5 / 2) 1 = 1 / 2 := by rw [eigMinus_def, hsq]; norm_num
  have hT1 : ((Polynomial.Chebyshev.T ℝ 1).eval ((4 + 1 : ℝ) / (4 - 1)))⁻¹ = 3 / 5 := by
    simp; norm_num
  have hgt : (3 : ℝ) / 5 > ((Real.sqrt 4 - 1) / (Real.sqrt 4 + 1)) ^ 1 := by
    rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  exact ⟨isStandingLPData_one_by_one zero_lt_one le_rfl ⟨le_rfl, le_rfl⟩ 1 1, by norm_num,
    by rw [hp, hm]; norm_num, hT1, hgt⟩

private lemma posDef_fin_two_of_trace_det {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hSym : H 0 1 = H 1 0) (htr : 0 < H 0 0 + H 1 1)
    (hdet : 0 < H 0 0 * H 1 1 - H 0 1 * H 1 0) : H.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hSym]
  · have h01sq : 0 ≤ H 0 1 * H 1 0 := by rw [← hSym]; exact mul_self_nonneg _
    have h00_pos : 0 < H 0 0 := by nlinarith
    have hsq : H 0 0 * (star x ⬝ᵥ H *ᵥ x) =
        (H 0 0 * x 0 + H 0 1 * x 1) ^ 2 + (H 0 0 * H 1 1 - H 0 1 * H 1 0) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hSym]; ring
    have hpos_prod : 0 < H 0 0 * (star x ⬝ᵥ H *ᵥ x) := by
      rw [hsq]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
        have hpos0 : 0 < (H 0 0 * x 0 + H 0 1 * x 1) ^ 2 := by
          rw [hx1, mul_zero, add_zero]; exact sq_pos_of_ne_zero (mul_ne_zero h00_pos.ne' hx0)
        linarith [show (H 0 0 * H 1 1 - H 0 1 * H 1 0) * (x 1) ^ 2 = 0 by simp [hx1]]
      · linarith [mul_pos hdet (sq_pos_of_ne_zero hx1),
          sq_nonneg (H 0 0 * x 0 + H 0 1 * x 1)]
    exact pos_of_mul_pos_right hpos_prod h00_pos.le

private lemma l2_opNorm_lt_one_of_posDef {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : (1 - Pᵀ * P).PosDef) : ‖P‖ < 1 := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    (isCompact_sphere 0 1).exists_isMaxOn hS_ne (continuous_norm.comp T.continuous).continuousOn
  have hy₀_norm : ‖y₀‖ = 1 := by simpa using hy₀_mem
  have hy₀_ne : y₀.ofLp ≠ 0 := fun h0 ↦ by
    have : ‖y₀‖ = 0 := by simp [show y₀ = 0 from PiLp.ext (congrFun h0)]
    linarith
  have hbound : ‖P‖ ≤ ‖T y₀‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simp [norm_smul, hxn.ne']
      have hmax := hy₀_max hu
      change ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T y₀‖ at hmax
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hxn, mul_comm] at hmax
      exact hmax
  have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hy₀_ne
  have hquad_eq : star y₀.ofLp ⬝ᵥ (1 - Pᵀ * P) *ᵥ y₀.ofLp =
      euclidNorm y₀.ofLp ^ 2 - euclidNorm (P *ᵥ y₀.ofLp) ^ 2 := by
    have hptp : y₀.ofLp ⬝ᵥ (Pᵀ * P) *ᵥ y₀.ofLp = (P *ᵥ y₀.ofLp) ⬝ᵥ (P *ᵥ y₀.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hptp,
      ← euclidNorm_sq, ← euclidNorm_sq]
  rw [hquad_eq, sub_pos] at hq
  have hTy : ‖T y₀‖ = euclidNorm (P *ᵥ y₀.ofLp) := by
    have h1 : T y₀ = (EuclideanSpace.equiv (Fin 2) ℝ).symm (P *ᵥ y₀.ofLp) := by ext i; simp [T]
    rw [euclidNorm_def, ← h1]
  have hy_norm : euclidNorm y₀.ofLp = 1 := by simpa [euclidNorm_def] using hy₀_norm
  rw [hy_norm, one_pow] at hq
  exact hbound.trans_lt (by rw [hTy]; exact (sq_lt_one_iff₀ (euclidNorm_nonneg _)).mp hq)

private lemma bernstein4_pos {t c0 c1 c2 c3 c4 : ℝ} (m : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hm : 0 < m) (h0 : m ≤ c0) (h1 : m ≤ c1) (h2 : m ≤ c2) (h3 : m ≤ c3) (h4 : m ≤ c4) :
    0 < c0 * (1 - t) ^ 4 + c1 * (4 * t * (1 - t) ^ 3) + c2 * (6 * t ^ 2 * (1 - t) ^ 2) +
      c3 * (4 * t ^ 3 * (1 - t)) + c4 * t ^ 4 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hb : (1 - t) ^ 4 + 4 * t * (1 - t) ^ 3 + 6 * t ^ 2 * (1 - t) ^ 2 +
      4 * t ^ 3 * (1 - t) + t ^ 4 = 1 := by ring
  have hle : m * ((1 - t) ^ 4 + 4 * t * (1 - t) ^ 3 + 6 * t ^ 2 * (1 - t) ^ 2 +
      4 * t ^ 3 * (1 - t) + t ^ 4) ≤ c0 * (1 - t) ^ 4 + c1 * (4 * t * (1 - t) ^ 3) +
      c2 * (6 * t ^ 2 * (1 - t) ^ 2) + c3 * (4 * t ^ 3 * (1 - t)) + c4 * t ^ 4 := by
    nlinarith [pow_nonneg h1t 4, mul_nonneg (mul_nonneg zero_le_four ht0) (pow_nonneg h1t 3),
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg t)) (sq_nonneg (1 - t)),
      mul_nonneg (mul_nonneg zero_le_four (pow_nonneg ht0 3)) h1t, pow_nonneg ht0 4]
  rw [hb, mul_one] at hle; linarith

/-- Discrepancy (4d), Part 1: at `T = 2, μ = 1, L = 2, β = 4`, the polynomial coefficients
`a = ![-3 / 25, 19 / 2500]` have non-real roots (`a₀^2 - 4 a₁ < 0`, so no real stepsize
factorization exists) while giving `‖polyBlockMatrix a (blockB 4 σ)‖ < 1` for all `σ ∈ [1, 2]`. -/
theorem nonreal_roots_polyBlockMatrix_lt_one :
    let a : Fin 2 → ℝ := ![-3 / 25, 19 / 2500]
    a 0 ^ 2 - 4 * a 1 < 0 ∧
      (∀ η : Fin 2 → ℝ,
        Polynomial.C 1 + Polynomial.C (a 0) * Polynomial.X + Polynomial.C (a 1) * Polynomial.X ^ 2 ≠
          stepsizeProdPoly 2 η) ∧
      (∀ σ ∈ Set.Icc (1 : ℝ) 2,
        (1 - (polyBlockMatrix a (blockB 4 σ))ᵀ * polyBlockMatrix a (blockB 4 σ)).PosDef ∧
          ‖polyBlockMatrix a (blockB 4 σ)‖ < 1) := by
  dsimp only
  set a : Fin 2 → ℝ := ![-3 / 25, 19 / 2500]
  have ha0 : a 0 = -3 / 25 := rfl
  have ha1 : a 1 = 19 / 2500 := rfl
  have hdisc : a 0 ^ 2 - 4 * a 1 < 0 := by norm_num [ha0, ha1]
  have hno_fac : ∀ η : Fin 2 → ℝ,
      Polynomial.C 1 + Polynomial.C (a 0) * Polynomial.X + Polynomial.C (a 1) * Polynomial.X ^ 2 ≠
        stepsizeProdPoly 2 η := fun η hEq ↦ by
    have he1 := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) hEq
    have he_m1 := congrArg (fun p : Polynomial ℝ ↦ p.eval (-1)) hEq
    simp only [stepsizeProdPoly_eval, Fin.prod_univ_two, Fin.isValue, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow] at he1 he_m1
    have h01 : a 0 = -(η 0 + η 1) := by linarith
    have h02 : a 1 = η 0 * η 1 := by linarith
    have : (η 0 - η 1) ^ 2 = a 0 ^ 2 - 4 * a 1 := by rw [h01, h02]; ring
    linarith [sq_nonneg (η 0 - η 1)]
  refine ⟨hdisc, hno_fac, fun σ hσ ↦ ?_⟩
  set P := polyBlockMatrix a (blockB 4 σ)
  set H : Matrix (Fin 2) (Fin 2) ℝ := 1 - Pᵀ * P
  have hSym : H 0 1 = H 1 0 := by simp [H, Matrix.mul_apply, Fin.sum_univ_two]; ring
  set t : ℝ := (σ ^ 2 - 1) / 3
  have ht_nn : 0 ≤ t := div_nonneg (by nlinarith [hσ.1]) (by norm_num)
  have ht_le : t ≤ 1 := by rw [div_le_one (by norm_num)]; nlinarith [hσ.1, hσ.2]
  have hσ_sq : σ ^ 2 = 1 + 3 * t := by dsimp only [t]; ring
  have hP00 : P 0 0 = 1 + a 0 * (4 * σ ^ 2) + a 1 * (16 * σ ^ 4 - σ ^ 2) := by
    simp [P, polyBlockMatrix_def, Fin.sum_univ_two, blockB_def, sq]; ring
  have hP01 : P 0 1 = σ * (a 0 + 4 * a 1 * σ ^ 2) := by
    simp [P, polyBlockMatrix_def, Fin.sum_univ_two, blockB_def, sq]; ring
  have hP10 : P 1 0 = -(σ * (a 0 + 4 * a 1 * σ ^ 2)) := by
    simp [P, polyBlockMatrix_def, Fin.sum_univ_two, blockB_def, sq]; ring
  have hP11 : P 1 1 = 1 - a 1 * σ ^ 2 := by
    simp [P, polyBlockMatrix_def, Fin.sum_univ_two, blockB_def, sq]; ring
  have hH00 : H 0 0 = 1 - (P 0 0 ^ 2 + P 1 0 ^ 2) := by
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hH11 : H 1 1 = 1 - (P 0 1 ^ 2 + P 1 1 ^ 2) := by
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have htr_eq : H 0 0 + H 1 1 =
      (1866031 / 3125000 : ℝ) * (1 - t) ^ 4 + (5231231 / 6250000) * (4 * t * (1 - t) ^ 3) +
      (4809173 / 6250000) * (6 * t ^ 2 * (1 - t) ^ 2) +
      (305966 / 390625) * (4 * t ^ 3 * (1 - t)) + (27122 / 390625) * t ^ 4 := by
    rw [hH00, hH11, hP00, hP01, hP10, hP11, ha0, ha1, show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ_sq]
    ring
  have hdet_eq : H 0 0 * H 1 1 - H 0 1 * H 1 0 =
      (123679618721 / 39062500000000 : ℝ) * (1 - t) ^ 4 +
      (22139823899 / 2441406250000) * (4 * t * (1 - t) ^ 3) +
      (56253816221 / 2441406250000) * (6 * t ^ 2 * (1 - t) ^ 2) +
      (6690795149 / 152587890625) * (4 * t ^ 3 * (1 - t)) + (87388721 / 152587890625) * t ^ 4 := by
    have hH01 : H 0 1 = -(P 0 0 * P 0 1 + P 1 0 * P 1 1) := by
      simp [H, Matrix.mul_apply, Fin.sum_univ_two]
    have hH10 : H 1 0 = -(P 0 1 * P 0 0 + P 1 1 * P 1 0) := by
      simp [H, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hH00, hH11, hH01, hH10, hP00, hP01, hP10, hP11, ha0, ha1,
      show σ ^ 4 = (σ ^ 2) ^ 2 by ring]
    set u0 := 1 + (-3 / 25 : ℝ) * (4 * σ ^ 2) + (19 / 2500) * (16 * (σ ^ 2) ^ 2 - σ ^ 2)
    set u1 : ℝ := -3 / 25 + 4 * (19 / 2500) * σ ^ 2
    set u2 : ℝ := 1 - (19 / 2500) * σ ^ 2
    have hsimp : (1 - (u0 ^ 2 + (-(σ * u1)) ^ 2)) * (1 - ((σ * u1) ^ 2 + u2 ^ 2)) -
        (-(u0 * (σ * u1) + -(σ * u1) * u2)) * (-(σ * u1 * u0 + u2 * -(σ * u1))) =
        1 - (u0 ^ 2 + 2 * σ ^ 2 * u1 ^ 2 + u2 ^ 2) + (u0 * u2 + σ ^ 2 * u1 ^ 2) ^ 2 := by ring
    rw [hsimp, hσ_sq]; dsimp only [u0, u1, u2]; rw [hσ_sq]; ring
  have htr_pos : 0 < H 0 0 + H 1 1 := by
    rw [htr_eq]
    exact bernstein4_pos (27122 / 390625) ht_nn ht_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hdet_pos : 0 < H 0 0 * H 1 1 - H 0 1 * H 1 0 := by
    rw [hdet_eq]
    exact bernstein4_pos (87388721 / 152587890625) ht_nn ht_le (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH : H.PosDef := posDef_fin_two_of_trace_det hSym htr_pos hdet_pos
  exact ⟨hH, l2_opNorm_lt_one_of_posDef hH⟩

/-- Discrepancy (4d), Part 2: for every real stepsize pair `η : Fin 2 → ℝ`,
`1 ≤ max ‖P(1)‖ ‖P(2)‖` (and equivalently on `updateM` for `A = diag(1, 2)` with `σ(A) ⊆ [1, 2]`),
so no real stepsize pair achieves the non-real-root SDP bound `< 1`. -/
theorem real_stepsize_max_blockB_ge_one :
    IsStandingLPData ![1, 2] (Matrix.diagonal ![(1 : ℝ), 2]) ![1, 2] 1 2 ∧
      ∀ η : Fin 2 → ℝ,
        (1 ≤ euclidNorm (orderedMatProd (fun t ↦ 1 - η t • blockB 4 1) *ᵥ ![0, 1]) ∨
          1 ≤ |(1 - η 0 * eigPlus 4 2) * (1 - η 1 * eigPlus 4 2)|) ∧
        1 ≤ max ‖orderedMatProd (fun t ↦ 1 - η t • blockB 4 1)‖
          ‖orderedMatProd (fun t ↦ 1 - η t • blockB 4 2)‖ ∧
        1 ≤ ‖orderedMatProd (fun t ↦ 1 - η t • updateM (Matrix.diagonal ![(1 : ℝ), 2]) 4)‖ := by
  refine ⟨isStandingLPData_diag_one_two, fun η ↦ ?_⟩
  set P1 := orderedMatProd (fun t ↦ 1 - η t • blockB 4 1)
  set P2 := orderedMatProd (fun t ↦ 1 - η t • blockB 4 2)
  set lam := eigPlus 4 2
  have hdisj : 1 ≤ euclidNorm (P1 *ᵥ ![0, 1]) ∨
      1 ≤ |(1 - η 0 * lam) * (1 - η 1 * lam)| := by
    by_contra hlt
    push Not at hlt
    rcases hlt with ⟨h1, h2⟩
    set s := η 0 + η 1
    set p := η 0 * η 1
    have hP1_vec : P1 *ᵥ ![0, 1] = ![4 * p - s, 1 - p] := by
      ext i; fin_cases i <;>
        simp [P1, orderedMatProd_succ, orderedMatProd_zero, blockB_def, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
          Fin.sum_univ_two, s, p] <;> ring
    have hsq1 : (4 * p - s) ^ 2 + (1 - p) ^ 2 < 1 := by
      have hsq' : euclidNorm (P1 *ᵥ ![0, 1]) ^ 2 < 1 := by
        nlinarith [euclidNorm_nonneg (P1 *ᵥ ![0, 1])]
      rw [hP1_vec, euclidNorm_sq, dotProduct, Fin.sum_univ_two] at hsq'
      simpa [sq] using hsq'
    have hp_pos : 0 < p := by nlinarith [sq_nonneg (4 * p - s)]
    have hdiff_sq : (s - 4 * p) ^ 2 < 2 * p := by nlinarith [sq_nonneg p]
    have hdisc_s : 4 * p ≤ s ^ 2 := by
      have : (η 0 - η 1) ^ 2 = s ^ 2 - 4 * p := by dsimp only [s, p]; ring
      linarith [sq_nonneg (η 0 - η 1)]
    have hs_pos : 0 < s := by
      by_contra hs_le
      push Not at hs_le
      have hps : 0 ≤ p * (-s) := mul_nonneg hp_pos.le (neg_nonneg.mpr hs_le)
      linarith [show (s - 4 * p) ^ 2 = s ^ 2 + 8 * (p * (-s)) + 16 * p ^ 2 by ring,
        sq_nonneg p, sq_nonneg s]
    have hlam_gt : 15 < lam := by
      set d := Real.sqrt (4 ^ 2 * 2 ^ 4 - 4 * 2 ^ 2)
      have hlam_eq : lam = 8 + d / 2 := by
        rw [show lam = eigPlus 4 2 from rfl, eigPlus_def]; norm_num [d]; ring
      have h1 : 14 < d := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hprod_lt : 1 - s * lam + p * lam ^ 2 < 1 := by
      have heq : (1 - η 0 * lam) * (1 - η 1 * lam) = 1 - s * lam + p * lam ^ 2 := by
        dsimp only [s, p]; ring
      rw [← heq]
      exact lt_of_le_of_lt (le_abs_self _) h2
    have hlam_pos : 0 < lam := by linarith
    have hs_gt : 15 * p < s := by
      have : p * lam < s := by nlinarith
      nlinarith
    have hp_small : p < 1 / 49 := by
      have : (11 * p) ^ 2 < 2 * p := by nlinarith
      nlinarith
    have hsp_lo : 0 < s - 4 * p := by linarith
    have hs_min : (10 / 7 : ℝ) ^ 2 * p < (s - 4 * p) ^ 2 := by
      have hp_sqrt_lt : Real.sqrt p < 1 / 7 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
      have hs_sqrt : 2 * Real.sqrt p ≤ s := by
        rw [← Real.sqrt_sq hs_pos.le,
          ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h4p : 4 * p < (4 / 7 : ℝ) * Real.sqrt p := by
        have := mul_lt_mul_of_pos_left hp_sqrt_lt (by norm_num : (0 : ℝ) < 4)
        rw [← Real.mul_self_sqrt hp_pos.le]; nlinarith
      have hgap : (10 / 7 : ℝ) * Real.sqrt p < s - 4 * p := by linarith
      have hsq := pow_lt_pow_left₀ hgap (by positivity) (by decide : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt hp_pos.le] at hsq
      exact hsq
    nlinarith
  have he1 : euclidNorm ![0, 1] = 1 := by
    nlinarith [euclidNorm_nonneg ![0, 1],
      show euclidNorm ![0, 1] ^ 2 = 1 by rw [euclidNorm_sq, dotProduct, Fin.sum_univ_two]; norm_num]
  let v : Fin 2 → ℝ := ![1, -2 / lam]
  have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 0
  have hlam_pos : 0 < lam := eigPlus_pos (by norm_num) (by norm_num)
  have hv_eig : blockB 4 2 *ᵥ v = lam • v := by
    have hquad := eig_quad_eq (β := 4) (σ := 2) (by norm_num) (by norm_num) (Or.inl rfl)
    change lam ^ 2 - 4 * 2 ^ 2 * lam + 2 ^ 2 = 0 at hquad
    ext i; fin_cases i
    · simp only [v, blockB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul, mul_one]
      norm_num; field_simp [hlam_pos.ne']; linarith
    · simp only [v, blockB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul, mul_one]
      norm_num; field_simp [hlam_pos.ne']
  have hmax : 1 ≤ max ‖P1‖ ‖P2‖ := by
    rcases hdisj with h1 | h2
    · have := euclidNorm_mulVec_le_l2_opNorm P1 ![0, 1]; rw [he1, mul_one] at this
      exact (h1.trans this).trans (le_max_left _ _)
    · have hpoly := abs_eval_stepsizeProdPoly_le_opNorm_of_eig (blockB 4 2) η hv_ne hv_eig
      rw [stepsizeProdPoly_eval, Fin.prod_univ_two] at hpoly
      exact (h2.trans hpoly).trans (le_max_right _ _)
  have hdiagM :
      1 ≤ ‖orderedMatProd (fun t ↦ 1 - η t • updateM (Matrix.diagonal ![(1 : ℝ), 2]) 4)‖ := by
    let A₂ := Matrix.diagonal ![(1 : ℝ), 2]
    let emb₁ : (Fin 2 → ℝ) → (Fin 2 ⊕ Fin 2 → ℝ) := fun w ↦ Sum.elim ![w 0, 0] ![w 1, 0]
    let emb₂ : (Fin 2 → ℝ) → (Fin 2 ⊕ Fin 2 → ℝ) := fun w ↦ Sum.elim ![0, w 0] ![0, w 1]
    have hemb₁_norm : ∀ w, euclidNorm (emb₁ w) = euclidNorm w := fun w ↦ by
      rw [← sq_eq_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _), euclidNorm_sq, euclidNorm_sq]
      simp [emb₁, dotProduct, Fin.sum_univ_two]
    have hemb₂_norm : ∀ w, euclidNorm (emb₂ w) = euclidNorm w := fun w ↦ by
      rw [← sq_eq_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _), euclidNorm_sq, euclidNorm_sq]
      simp [emb₂, dotProduct, Fin.sum_univ_two]
    have hemb₁_step : ∀ (c : ℝ) w,
        (1 - c • updateM A₂ 4) *ᵥ emb₁ w = emb₁ ((1 - c • blockB 4 1) *ᵥ w) := fun c w ↦ by
      ext (i | i) <;> fin_cases i <;>
        simp only [emb₁, A₂, updateM_def, blockB_def, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
          Matrix.diagonal_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inl,
          Sum.elim_inr, smul_eq_mul, Fin.isValue, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, ↓reduceIte] <;>
        norm_num
    have hemb₂_step : ∀ (c : ℝ) w,
        (1 - c • updateM A₂ 4) *ᵥ emb₂ w = emb₂ ((1 - c • blockB 4 2) *ᵥ w) := fun c w ↦ by
      ext (i | i) <;> fin_cases i <;>
        simp only [emb₂, A₂, updateM_def, blockB_def, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
          Matrix.diagonal_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inl,
          Sum.elim_inr, smul_eq_mul, Fin.isValue, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, ↓reduceIte] <;>
        norm_num
    rcases hdisj with h1 | h2
    · have hprod1 : orderedMatProd (fun t ↦ 1 - η t • updateM A₂ 4) *ᵥ emb₁ ![0, 1] =
          emb₁ (P1 *ᵥ ![0, 1]) := by
        simp only [P1, orderedMatProd_succ, orderedMatProd_zero, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]; rw [hemb₁_step, hemb₁_step]
      have hmul := euclidNorm_mulVec_le_l2_opNorm
        (orderedMatProd (fun t ↦ 1 - η t • updateM A₂ 4)) (emb₁ ![0, 1])
      rw [hprod1, hemb₁_norm, hemb₁_norm, he1, mul_one] at hmul; exact h1.trans hmul
    · have hprod2 : orderedMatProd (fun t ↦ 1 - η t • updateM A₂ 4) *ᵥ emb₂ v =
          emb₂ (P2 *ᵥ v) := by
        simp only [P2, orderedMatProd_succ, orderedMatProd_zero, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]; rw [hemb₂_step, hemb₂_step]
      have hP2v : P2 *ᵥ v = ((1 - η 0 * lam) * (1 - η 1 * lam)) • v := by
        simpa only [P2, stepsizeProdPoly_eval, Fin.prod_univ_two] using
          orderedMatProd_sub_smul_mulVec_of_eig (blockB 4 2) η hv_eig
      have hv_norm : 0 < euclidNorm v :=
        lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv_ne (euclidNorm_eq_zero.mp h.symm))
      have hmul := euclidNorm_mulVec_le_l2_opNorm
        (orderedMatProd (fun t ↦ 1 - η t • updateM A₂ 4)) (emb₂ v)
      rw [hprod2, hemb₂_norm, hemb₂_norm, hP2v, euclidNorm_smul] at hmul
      exact h2.trans (le_of_mul_le_mul_right hmul hv_norm)
  exact ⟨hdisj, hmax, hdiagM⟩

end Theorem1AndPolynomial

/-! ### 6. Counterexamples 5: Positive-Part Identity, Random Projections, Equioscillation, Toy LP -/

section PrimalUpdateAndRemainingDiscrepancies

/-- Discrepancy (5): the positive-part shift identity `(u)^+ - x^* = (u - x^*)^+` fails at
`u = ![-1], x^* = ![1]`, and this exact pair arises from one primal-dual step on the valid LP
`c = ![1], A = !![1], b = ![1], β = 4, η = 1` starting from `(![1], ![1])`. -/
theorem posPartVec_sub_counterexample :
    let u : Fin 1 → ℝ := ![-1]
    let xStar : Fin 1 → ℝ := ![1]
    IsStandingLPData ![1] !![(1 : ℝ)] ![1] 1 1 ∧
      IsKKTSol ![1] !![(1 : ℝ)] ![1] xStar ![-1] ∧
      (primalDualStepNoProj ![1] !![(1 : ℝ)] ![1] 4 1 (![1], ![1])).1 = u ∧
      posPartVec u - xStar = ![-1] ∧
      posPartVec (u - xStar) = ![0] ∧
      posPartVec u - xStar ≠ posPartVec (u - xStar) := by
  dsimp only
  set u : Fin 1 → ℝ := ![-1]
  set xStar : Fin 1 → ℝ := ![1]
  have hstand := isStandingLPData_one_by_one zero_lt_one le_rfl ⟨le_rfl, le_rfl⟩ (1 : ℝ) 1
  have hkkt := (isKKTSol_one_by_one 1).2
  have hstep : (primalDualStepNoProj ![1] !![(1 : ℝ)] ![1] 4 1 (![1], ![1])).1 = u := by
    ext i; fin_cases i
    simp [primalDualStepNoProj_def, u, Matrix.vecHead]
  have h1 : posPartVec u - xStar = ![-1] := by
    ext i; fin_cases i; simp [u, xStar, posPartVec_apply]
  have h2 : posPartVec (u - xStar) = ![0] := by
    ext i; fin_cases i; simp [u, xStar, posPartVec_apply]
  have hne : posPartVec u - xStar ≠ posPartVec (u - xStar) := by
    rw [h1, h2]; intro h; have h0 := congrFun h 0; norm_num at h0
  exact ⟨hstand, hkkt, hstep, h1, h2, hne⟩

/-- Random-projection expansion sign and index discrepancies: at `T = 1, A = !![1], β = 4,
η = ![1 / 2], p = 1 / 2`, the paper's `+ p` linear term and `∑_{1 ≤ i, j ≤ T}` quadratic term
disagree with the true expansion `(1 - η₁ M) - p (tildeI - η₁ tildeM)`. -/
theorem expected_product_sign_and_quad_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let M := updateM A 4
    let tM := tildeM A 4
    let p : ℝ := 1 / 2
    let η : Fin 1 → ℝ := ![1 / 2]
    IsStandingLPData ![1] A ![1] 1 1 ∧
      (orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • M))) (Sum.inl 0) (Sum.inl 0) =
        -1 / 2 ∧
      ((1 - η 0 • M) + p • (@tildeI 1 1 - η 0 • tM)) (Sum.inl 0) (Sum.inl 0) = -3 / 2 ∧
      orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • M)) ≠
        (1 - η 0 • M) + p • (@tildeI 1 1 - η 0 • tM) ∧
      ((1 - η 0 • M) - p • (@tildeI 1 1 - η 0 • tM) + p ^ 2 • (@tildeI 1 1 - η 0 • tM))
          (Sum.inl 0) (Sum.inl 0) ≠
        (orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • M)))
          (Sum.inl 0) (Sum.inl 0) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  set M := updateM A 4
  set tM := tildeM A 4
  set p : ℝ := 1 / 2
  set η : Fin 1 → ℝ := ![1 / 2]
  have hstand := isStandingLPData_one_by_one zero_lt_one le_rfl ⟨le_rfl, le_rfl⟩ (1 : ℝ) 1
  have htrue : (orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • M)))
      (Sum.inl 0) (Sum.inl 0) = -1 / 2 := by
    rw [orderedMatProd_succ, orderedMatProd_zero, Matrix.mul_one,
      projExpectedMatrix_mul_one_sub_smul_updateM]
    simp [A, p, η, updateM_def, tildeI_def, tildeM_def, Matrix.fromBlocks_multiply,
      Matrix.mul_apply]; norm_num
  have hpaper :
      ((1 - η 0 • M) + p • (@tildeI 1 1 - η 0 • tM)) (Sum.inl 0) (Sum.inl 0) = -3 / 2 := by
    simp [M, tM, A, p, η, updateM_def, tildeI_def, tildeM_def, Matrix.fromBlocks_multiply,
      Matrix.mul_apply]; norm_num
  have hne : orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • M)) ≠
      (1 - η 0 • M) + p • (@tildeI 1 1 - η 0 • tM) := fun h ↦ by
    have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    rw [htrue, hpaper] at h00; norm_num at h00
  have hquad : ((1 - η 0 • M) - p • (@tildeI 1 1 - η 0 • tM) +
      p ^ 2 • (@tildeI 1 1 - η 0 • tM)) (Sum.inl 0) (Sum.inl 0) ≠
      (orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • M)))
        (Sum.inl 0) (Sum.inl 0) := by
    rw [htrue]
    simp [M, tM, A, p, η, updateM_def, tildeI_def, tildeM_def, Matrix.fromBlocks_multiply,
      Matrix.mul_apply]; norm_num
  exact ⟨hstand, htrue, hpaper, hne, hquad⟩

/-- Section 5.1 toy LP KKT sign discrepancy: `(x^*, y^*) = (200, 1)` fails `c + Aᵀ y^* = 0`
(whereas `y^* = -1` satisfies both `IsEqKKTSol` and `IsKKTSol`). -/
theorem toy_lp_multiplier_sign_counterexample :
    IsStandingLPData toyC toyA toyB 1 1 ∧
      ¬ IsEqKKTSol toyC toyA toyB ![200] ![1] ∧
      ¬ IsKKTSol toyC toyA toyB ![200] ![1] ∧
      (primalDualStep toyC toyA toyB toyBeta 1 (![200], ![1])).1 ≠ ![200] := by
  have hC : toyC = ![1] := rfl; have hA : toyA = !![1] := rfl
  have hB : toyB = ![200] := rfl; have hBeta : toyBeta = 4 := rfl
  rw [hC, hA, hB, hBeta]
  have hstand := isStandingLPData_one_by_one zero_lt_one le_rfl ⟨le_rfl, le_rfl⟩ (1 : ℝ) 200
  have hnot_eq : ¬ IsEqKKTSol ![1] !![(1 : ℝ)] ![200] ![200] ![1] := fun h ↦ by
    have h0 := congrFun h.2 0; simp at h0
  have hnot_kkt : ¬ IsKKTSol ![1] !![(1 : ℝ)] ![200] ![200] ![1] := fun h ↦ by
    have hcs := h.2.2.2 0; simp at hcs
  have hstep :
      (primalDualStep ![1] !![(1 : ℝ)] ![200] 4 1 (![200], ![1])).1 ≠ ![200] := fun h ↦ by
    have h0 := congrFun h 0
    simp [primalDualStep_def, posPartVec_apply, Matrix.vecHead] at h0
    norm_num at h0
  exact ⟨hstand, hnot_eq, hnot_kkt, hstep⟩

/-- Chebyshev equioscillation discrepancy: `cos(k π / t)` is strictly decreasing, and at `t = 1`
there exist no `x₀ < x₁ ∈ [-1, 1]` with `T_1(x₀) = 1` and `T_1(x₁) = -1`. -/
theorem chebyshev_equi_sign_and_order_counterexample :
    chebExtremumCos 1 1 < chebExtremumCos 1 0 ∧
      ¬ ∃ x : Fin 2 → ℝ, StrictMono x ∧ (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ k : Fin 2, (Polynomial.Chebyshev.T ℝ 1).eval (x k) = (-1 : ℝ) ^ (k : ℕ)) := by
  refine ⟨by simp [chebExtremumCos_def], ?_⟩
  rintro ⟨x, hx_mono, _, hx_eval⟩
  have h0 := hx_eval 0; have h1 := hx_eval 1
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Polynomial.Chebyshev.T_one,
    Polynomial.eval_X] at h0 h1
  linarith [hx_mono (by decide : (0 : Fin 2) < 1)]

/-- Young's stepsize indexing discrepancy: for `T = 2, μ = 1, L = 3`, the zero-indexed formula
using `(t - 1 / 2) * π / T` repeats the same stepsize at `t = 0` and `t = 1` and exceeds the
stated `2 * (1 - 2 / (√3 + 1))^2` squared-norm bound at `λ = 1`. -/
theorem young_stepsize_index_counterexample :
    let η : Fin 2 → ℝ := fun t ↦
      2 * ((3 + 1 : ℝ) + (3 - 1) * Real.cos (((t : ℝ) - 1 / 2) * Real.pi / 2))⁻¹
    η 0 = η 1 ∧
      2 * (1 - 2 / (Real.sqrt (3 / 1) + 1)) ^ 2 < ((1 - η 0 * 1) * (1 - η 1 * 1)) ^ 2 := by
  dsimp only
  set η : Fin 2 → ℝ := fun t ↦
    2 * ((3 + 1 : ℝ) + (3 - 1) * Real.cos (((t : ℝ) - 1 / 2) * Real.pi / 2))⁻¹
  have heq : η 0 = η 1 := by
    dsimp only [η]; simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    rw [show (0 - 1 / 2 : ℝ) * Real.pi / 2 = -((1 - 1 / 2 : ℝ) * Real.pi / 2) by ring,
      Real.cos_neg]
  have hcos_val : Real.cos ((((0 : Fin 2) : ℝ) - 1 / 2) * Real.pi / 2) = Real.sqrt 2 / 2 := by
    simp only [Fin.val_zero, Nat.cast_zero]
    rw [show (0 - 1 / 2 : ℝ) * Real.pi / 2 = -(Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]
  have hη0 : η 0 = 2 / (4 + Real.sqrt 2) := by dsimp only [η]; rw [hcos_val]; ring
  have hsqrt2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_hi : Real.sqrt 3 < (1733 / 1000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt3_lo : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have hη0_lt : η 0 < (37 / 100 : ℝ) := by rw [hη0, div_lt_iff₀ (by positivity)]; linarith
  have hsq_gt : (63 / 100 : ℝ) ^ 4 < ((1 - η 0 * 1) * (1 - η 1 * 1)) ^ 2 := by
    rw [← heq]
    have hpow := pow_lt_pow_left₀ (by linarith : (63 / 100 : ℝ) < 1 - η 0 * 1) (by norm_num)
      (by decide : 4 ≠ 0)
    linarith [show ((1 - η 0 * 1) * (1 - η 0 * 1)) ^ 2 = (1 - η 0 * 1) ^ 4 by ring]
  have hrhs_lt : 2 * (1 - 2 / (Real.sqrt (3 / 1) + 1)) ^ 2 < (15 / 100 : ℝ) := by
    rw [div_one]
    have hden_pos : 0 < Real.sqrt 3 + 1 := by positivity
    have h1 : 1 - 2 / (Real.sqrt 3 + 1) < (27 / 100 : ℝ) := by
      rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hden_pos]; linarith
    have hnn : 0 ≤ 1 - 2 / (Real.sqrt 3 + 1) := by rw [sub_nonneg, div_le_one hden_pos]; linarith
    linarith [pow_lt_pow_left₀ h1 hnn (by decide : 2 ≠ 0)]
  exact ⟨heq, lt_trans hrhs_lt (lt_trans (by norm_num) hsq_gt)⟩

end PrimalUpdateAndRemainingDiscrepancies

end Papers.arxiv_2412_21068
