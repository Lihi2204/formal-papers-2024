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
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Saddle-Point Systems, Congruence Repair, Constraint Preconditioning, and Vanka Splittings

This module formalizes the saddle-point matrix material of Andy Wathen's paper:

1. **Saddle-point block matrices**: `saddlePointMatrix H B = Matrix.fromBlocks H Bᴴ B 0` and its
   Hermitian symmetry whenever `H` is Hermitian.
2. **Saddle-point congruence factorization (`indefsplit_revised.tex`, lines 311–315)**: the
paper's displayed
   congruence factorization places `0` in the `(2, 2)` block of the left factor instead of `I`,
   producing `(2, 2)` block `B H⁻¹ Bᴴ` rather than `0`. We give an explicit `1 × 1` real
   counterexample (`H = 1`, `B = 1`), a general criterion over `[RCLike 𝕜]`, and the repaired
   unit lower block-triangular congruence factorization with
   `L = Matrix.fromBlocks 1 0 (B * H⁻¹) 1`.
3. **Schur complement and Sylvester inertia**: positive definiteness of `B * H⁻¹ * Bᴴ` and the
   exact saddle-point inertia `(Fintype.card ι₁, 0, Fintype.card ι₂)` when `H.PosDef` and
   `B.rank = Fintype.card ι₂`.
4. **Keller–Gould–Wathen constraint preconditioning and Vanka specialization**: identical inertia
   for constraint preconditioners, reality and strict positivity of all generalized eigenvalues of
   `(saddlePointMatrix H B, saddlePointMatrix W B)` over `ℝ`, and non-contraction of Vanka-type
   Hermitian splittings whenever the splitting matrix fails to preserve `(m, 0, n)` inertia.
5. **Chebyshev polynomial acceleration impossibility (`indefsplit_revised.tex`, lines 333–339)**:
   normalized Chebyshev acceleration polynomials `chebyshevAccelPoly a b k` on any positive
   interval `[a, b] ⊂ (0, ∞)` satisfy `p_k(0) = 1`, stay bounded by `1` on `[a, b]`, exceed `1`
   and grow exponentially at any negative eigenvalue `λ < 0`, and therefore cannot converge when
   applied to `M⁻¹ * A` under inertia mismatch.

## Main declarations

* `Papers.«arxiv-2412.01554».saddlePointMatrix`: the `(ι₁ ⊕ ι₂) × (ι₁ ⊕ ι₂)` block saddle-point
  matrix `[H, Bᴴ; B, 0]`.
* `Papers.«arxiv-2412.01554».isHermitian_saddlePointMatrix`: `saddlePointMatrix H B` is Hermitian
  whenever `H` is Hermitian.
* `Papers.«arxiv-2412.01554».saddlePoint_paper_factorization_counterexample` and
  `Papers.«arxiv-2412.01554».saddlePoint_paper_factorization_ne_of_mul_ne_zero`: counterexample
  and general criterion refuting the literal displayed factorization with `(2, 2)` block `0`.
* `Papers.«arxiv-2412.01554».saddlePoint_congruence_repair`: repaired unit lower block-triangular
  congruence factorization `saddlePointMatrix H B = L * diag(H, -(B * H⁻¹ * Bᴴ)) * Lᴴ`.
* `Papers.«arxiv-2412.01554».schur_complement_posDef_of_posDef_of_fullRowRank` and
  `Papers.«arxiv-2412.01554».saddlePoint_inertia`: Schur complement positive definiteness and
  exact Sylvester inertia `(Fintype.card ι₁, 0, Fintype.card ι₂)`.
* `Papers.«arxiv-2412.01554».constraint_precond_same_inertia`,
  `Papers.«arxiv-2412.01554».keller_gould_wathen_eigenvalues_real_pos`, and
  `Papers.«arxiv-2412.01554».keller_gould_wathen_inv_mul_eigenvalues_real_pos`: constraint
  preconditioning inertia match and real positive generalized eigenvalues.
* `Papers.«arxiv-2412.01554».vanka_splitting_not_contractive_of_inertia_ne` and
  `Papers.«arxiv-2412.01554».vanka_splitting_neg_eigenvalue_of_inertia_ne`: specialization of the
  Main Lemma to Hermitian splittings of saddle-point systems.
* `Papers.«arxiv-2412.01554».chebyshevAccelPoly`,
  `Papers.«arxiv-2412.01554».chebyshevAccelPoly_exponential_growth_of_neg`,
  `Papers.«arxiv-2412.01554».chebyshevAccel_not_convergent_of_neg_eigenvalue`,
  `Papers.«arxiv-2412.01554».chebyshevAccel_not_convergent_of_inertia_ne`, and
  `Papers.«arxiv-2412.01554».vanka_chebyshevAccel_not_convergent_of_inertia_ne`: exponential growth
  at negative eigenvalues and divergence of Chebyshev polynomial acceleration on `[a, b] ⊂ (0, ∞)`.

## Source correspondence

Corresponds to `indefsplit_revised.tex` (`arXiv:2412.01554`,
lines 289–369):

* Equation `(\ref{saddlept})` (lines 293–294):
  `saddlePointMatrix`, `isHermitian_saddlePointMatrix`.
* Congruence factorization (lines 308–316): `saddlePoint_paper_factorization_counterexample`,
  `saddlePoint_paper_factorization_ne_of_mul_ne_zero`, `saddlePoint_congruence_repair`.
* Sylvester inertia `(m, 0, n)` (lines 317–320):
  `schur_complement_posDef_of_posDef_of_fullRowRank`, `saddlePoint_inertia`.
* Constraint preconditioning & Keller–Gould–Wathen (lines 289–302):
  `constraint_precond_same_inertia`, `keller_gould_wathen_eigenvalues_real_pos`,
  `keller_gould_wathen_inv_mul_eigenvalues_real_pos`.
* Vanka-type indefinite splittings (lines 323–333, 362–369):
  `vanka_splitting_not_contractive_of_inertia_ne`,
  `vanka_splitting_neg_eigenvalue_of_inertia_ne`.
* Chebyshev polynomial acceleration impossibility (lines 333–339):
  `chebyshevAccelPoly`, `chebyshevAccelPoly_def`, `chebyshevAccelPoly_eval_zero`,
  `chebyshevAccelPoly_abs_eval_le_one_on_Icc`, `chebyshevAccelPoly_one_lt_eval_of_neg`,
  `chebyshevAccelPoly_exponential_growth_of_neg`,
  `chebyshevAccel_not_convergent_of_neg_eigenvalue`, `chebyshevAccel_not_convergent_of_inertia_ne`,
  `vanka_chebyshevAccel_not_convergent_of_inertia_ne`.

## Formalization Notes

* Saddle-point congruence factorization (`indefsplit_revised.tex`, lines 311–315): the displayed
  left factor has `0` rather than `I` in its `(2, 2)` block; see
  `saddlePoint_paper_factorization_counterexample`,
  `saddlePoint_paper_factorization_ne_of_mul_ne_zero`, and `saddlePoint_congruence_repair`.
-/

public section

namespace Papers.arxiv_2412_01554

open Filter Matrix
open scoped ComplexOrder Finset Matrix.Norms.L2Operator

/-! ### 1. Saddle-Point Block Matrix Definition and Hermitian Symmetry -/

section SaddlePointDef

/-- The block saddle-point matrix `[[H, Bᴴ], [B, 0]]` on `ι₁ ⊕ ι₂`. -/
@[expose] def saddlePointMatrix {ι₁ ι₂ 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (H : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₂ ι₁ 𝕜) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 :=
  Matrix.fromBlocks H Bᴴ B 0

/-- Defining block representation of `saddlePointMatrix`. -/
theorem saddlePointMatrix_def {ι₁ ι₂ 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (H : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₂ ι₁ 𝕜) :
    saddlePointMatrix H B = Matrix.fromBlocks H Bᴴ B 0 :=
  rfl

/-- Entry of `saddlePointMatrix H B` in the `(1, 1)` block. -/
@[simp]
theorem saddlePointMatrix_apply_inl_inl {ι₁ ι₂ 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (H : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₂ ι₁ 𝕜) (i j : ι₁) :
    saddlePointMatrix H B (Sum.inl i) (Sum.inl j) = H i j :=
  rfl

/-- Entry of `saddlePointMatrix H B` in the `(1, 2)` block. -/
@[simp]
theorem saddlePointMatrix_apply_inl_inr {ι₁ ι₂ 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (H : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₂ ι₁ 𝕜) (i : ι₁) (j : ι₂) :
    saddlePointMatrix H B (Sum.inl i) (Sum.inr j) = star (B j i) :=
  rfl

/-- Entry of `saddlePointMatrix H B` in the `(2, 1)` block. -/
@[simp]
theorem saddlePointMatrix_apply_inr_inl {ι₁ ι₂ 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (H : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₂ ι₁ 𝕜) (i : ι₂) (j : ι₁) :
    saddlePointMatrix H B (Sum.inr i) (Sum.inl j) = B i j :=
  rfl

/-- Entry of `saddlePointMatrix H B` in the `(2, 2)` block. -/
@[simp]
theorem saddlePointMatrix_apply_inr_inr {ι₁ ι₂ 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (H : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₂ ι₁ 𝕜) (i j : ι₂) :
    saddlePointMatrix H B (Sum.inr i) (Sum.inr j) = 0 :=
  rfl

/-- Mapping a real saddle-point matrix by `Complex.ofReal` yields the complex saddle-point
matrix of the mapped blocks. -/
theorem saddlePointMatrix_map_ofReal {ι₁ ι₂ : Type*}
    (H : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₁ ℝ) :
    (saddlePointMatrix H B).map Complex.ofReal =
      saddlePointMatrix (H.map Complex.ofReal) (B.map Complex.ofReal) := by
  ext (i | i) (j | j) <;> simp [saddlePointMatrix]

/-- If `H` is Hermitian, then `saddlePointMatrix H B` is Hermitian. -/
theorem isHermitian_saddlePointMatrix {ι₁ ι₂ 𝕜 : Type*} [AddMonoid 𝕜] [StarAddMonoid 𝕜]
    {H : Matrix ι₁ ι₁ 𝕜} {B : Matrix ι₂ ι₁ 𝕜} (hH : H.IsHermitian) :
    (saddlePointMatrix H B).IsHermitian := by
  rw [saddlePointMatrix_def, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨hH, Matrix.conjTranspose_conjTranspose B, rfl, Matrix.isHermitian_zero⟩

end SaddlePointDef

/-! ### 2. Literal Paper Factorization vs. Repaired Congruence -/

section CongruenceRepair

/-- Computing the paper's literal displayed matrix product (`indefsplit_revised.tex`, lines
311–315), whose `(2, 2)` block is `B * H⁻¹ * Bᴴ` rather than `0`. -/
theorem saddlePoint_paper_factorization_eq {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜]
    {H : Matrix ι₁ ι₁ 𝕜} (B : Matrix ι₂ ι₁ 𝕜) (hHu : IsUnit H) :
    Matrix.fromBlocks (1 : Matrix ι₁ ι₁ 𝕜) 0 (B * H⁻¹) 0 *
        Matrix.fromBlocks H 0 0 (-(B * H⁻¹ * Bᴴ)) *
        Matrix.fromBlocks 1 (H⁻¹ * Bᴴ) 0 (1 : Matrix ι₂ ι₂ 𝕜) =
      Matrix.fromBlocks H Bᴴ B (B * H⁻¹ * Bᴴ) := by
  have hdetH : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hHu
  have hinvH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdetH
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdetH
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_assoc, hinvH,
    Matrix.mul_one]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, hHinv, Matrix.one_mul]

/-- General criterion showing that the paper's literal displayed factorization fails whenever
`B * H⁻¹ * Bᴴ ≠ 0`. -/
theorem saddlePoint_paper_factorization_ne_of_mul_ne_zero {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜]
    {H : Matrix ι₁ ι₁ 𝕜} {B : Matrix ι₂ ι₁ 𝕜}
    (hHu : IsUnit H) (hBHB : B * H⁻¹ * Bᴴ ≠ 0) :
    Matrix.fromBlocks (1 : Matrix ι₁ ι₁ 𝕜) 0 (B * H⁻¹) 0 *
        Matrix.fromBlocks H 0 0 (-(B * H⁻¹ * Bᴴ)) *
        Matrix.fromBlocks 1 (H⁻¹ * Bᴴ) 0 (1 : Matrix ι₂ ι₂ 𝕜) ≠
      saddlePointMatrix H B := by
  rw [saddlePoint_paper_factorization_eq B hHu, saddlePointMatrix_def]
  intro heq
  apply hBHB
  ext i j
  have h22 := congrFun (congrFun heq (Sum.inr i)) (Sum.inr j)
  simpa using h22

/-- Explicit `1 × 1` real counterexample (`H = 1`, `B = 1`) to the paper's literal displayed
factorization (`indefsplit_revised.tex`, lines 311–315). -/
theorem saddlePoint_paper_factorization_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    Matrix.fromBlocks 1 0 (B * H⁻¹) 0 *
        Matrix.fromBlocks H 0 0 (-(B * H⁻¹ * Bᵀ)) *
        Matrix.fromBlocks 1 (H⁻¹ * Bᵀ) 0 1 ≠
      saddlePointMatrix H B := by
  intro H B
  have hHu : IsUnit H := isUnit_one
  have hBHB : B * H⁻¹ * Bᴴ ≠ 0 := by simp [H, B]
  simpa [B] using saddlePoint_paper_factorization_ne_of_mul_ne_zero hHu hBHB

/-- **Repaired saddle-point congruence factorization**: for Hermitian invertible `H` over
`[RCLike 𝕜]`, replacing the `(2, 2)` block `0` by `1` in `L = Matrix.fromBlocks 1 0 (B * H⁻¹) 1`
gives a unit-determinant block lower-triangular matrix `L` satisfying
`saddlePointMatrix H B = L * Matrix.fromBlocks H 0 0 (-(B * H⁻¹ * Bᴴ)) * Lᴴ`. -/
theorem saddlePoint_congruence_repair {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜]
    {H : Matrix ι₁ ι₁ 𝕜} (B : Matrix ι₂ ι₁ 𝕜)
    (hH : H.IsHermitian) (hHu : IsUnit H) :
    let L : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := Matrix.fromBlocks 1 0 (B * H⁻¹) 1
    L.det = 1 ∧ IsUnit L ∧
      Lᴴ = Matrix.fromBlocks 1 (H⁻¹ * Bᴴ) 0 1 ∧
      saddlePointMatrix H B = L * Matrix.fromBlocks H 0 0 (-(B * H⁻¹ * Bᴴ)) * Lᴴ := by
  intro L
  have hdetH : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hHu
  have hinvH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdetH
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdetH
  have hLdet : L.det = 1 := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hLu : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (by rw [hLdet]; exact isUnit_one)
  have hLH : Lᴴ = Matrix.fromBlocks 1 (H⁻¹ * Bᴴ) 0 1 := by
    dsimp [L]
    rw [Matrix.fromBlocks_conjTranspose]
    simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.conjTranspose_mul,
      hH.inv.eq]
  have hcongr :
      saddlePointMatrix H B = L * Matrix.fromBlocks H 0 0 (-(B * H⁻¹ * Bᴴ)) * Lᴴ := by
    rw [hLH, saddlePointMatrix_def]
    dsimp [L]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have hBHinvH : B * H⁻¹ * H = B := by rw [Matrix.mul_assoc, hinvH, Matrix.mul_one]
    rw [hBHinvH, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    have h12 : H * (H⁻¹ * Bᴴ) = Bᴴ := by rw [← Matrix.mul_assoc, hHinv, Matrix.one_mul]
    have h22 : B * (H⁻¹ * Bᴴ) + -(B * H⁻¹ * Bᴴ) = 0 := by
      rw [← Matrix.mul_assoc, add_neg_cancel]
    rw [h12, h22]
  exact ⟨hLdet, hLu, hLH, hcongr⟩

end CongruenceRepair

/-! ### 3. Schur Complement Positivity and Saddle-Point Sylvester Inertia `(m, 0, n)` -/

section SchurAndInertia

private lemma posInertia_eq_of_eq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.posInertia = hB.posInertia := by
  subst h
  rfl

private lemma negInertia_eq_of_eq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.negInertia = hB.negInertia := by
  subst h
  rfl

/-- Full row rank `B.rank = Fintype.card ι₂` over `[RCLike 𝕜]` is equivalent to injectivity of
`Bᴴ.mulVec`. -/
theorem rank_eq_card_iff_injective_conjTranspose_mulVec {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [Fintype ι₂] [RCLike 𝕜] (B : Matrix ι₂ ι₁ 𝕜) :
    B.rank = Fintype.card ι₂ ↔ Function.Injective Bᴴ.mulVec := by
  have hsum := Bᴴ.rank_add_nullity
  rw [Matrix.rank_conjTranspose] at hsum
  have hnull : Bᴴ.nullity = 0 ↔ Function.Injective Bᴴ.mulVec := by
    rw [Matrix.nullity_def, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
    rfl
  rw [← hnull]
  omega

/-- If `H` is positive definite and `B : Matrix ι₂ ι₁ 𝕜` has full row rank `Fintype.card ι₂`,
then the Schur complement `B * H⁻¹ * Bᴴ` is positive definite. -/
theorem schur_complement_posDef_of_posDef_of_fullRowRank {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [RCLike 𝕜]
    {H : Matrix ι₁ ι₁ 𝕜} {B : Matrix ι₂ ι₁ 𝕜}
    (hH : H.PosDef) (hB : B.rank = Fintype.card ι₂) :
    (B * H⁻¹ * Bᴴ).PosDef := by
  have hinj : Function.Injective Bᴴ.mulVec :=
    (rank_eq_card_iff_injective_conjTranspose_mulVec B).mp hB
  have hvec : Function.Injective B.vecMul := by
    intro y₁ y₂ hy
    have hy' : y₁ ᵥ* B = y₂ ᵥ* B := hy
    have hstar : Bᴴ *ᵥ star y₁ = Bᴴ *ᵥ star y₂ := by
      rw [← Matrix.star_vecMul, ← Matrix.star_vecMul, hy']
    exact star_injective (hinj hstar)
  exact hH.inv.mul_mul_conjTranspose_same hvec

/-- **Saddle-point Sylvester inertia (`indefsplit_revised.tex`, lines 317–320)**: if `H` is
positive definite on `ι₁` and `B : Matrix ι₂ ι₁ 𝕜` has full row rank `Fintype.card ι₂`, then
`A = saddlePointMatrix H B` is invertible Hermitian with inertia
`(Fintype.card ι₁, 0, Fintype.card ι₂)`. -/
theorem saddlePoint_inertia {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜]
    {H : Matrix ι₁ ι₁ 𝕜} {B : Matrix ι₂ ι₁ 𝕜}
    (hH : H.PosDef) (hB : B.rank = Fintype.card ι₂) :
    let A := saddlePointMatrix H B
    let hA : A.IsHermitian := isHermitian_saddlePointMatrix hH.isHermitian
    IsUnit A ∧ hA.posInertia = Fintype.card ι₁ ∧ A.nullity = 0 ∧
      hA.negInertia = Fintype.card ι₂ := by
  intro A hA
  have hH_herm : H.IsHermitian := hH.isHermitian
  have hHu : IsUnit H := hH.posSemidef.posDef_iff_isUnit.mp hH
  have hS : (B * H⁻¹ * Bᴴ).PosDef := schur_complement_posDef_of_posDef_of_fullRowRank hH hB
  have hSneg_herm : (-(B * H⁻¹ * Bᴴ)).IsHermitian := hS.isHermitian.neg
  obtain ⟨hLdet, _, _, hcongr⟩ := saddlePoint_congruence_repair B hH_herm hHu
  let L : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := Matrix.fromBlocks 1 0 (B * H⁻¹) 1
  let D : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := Matrix.fromBlocks H 0 0 (-(B * H⁻¹ * Bᴴ))
  have hD : D.IsHermitian := hH_herm.fromBlocks Matrix.conjTranspose_zero hSneg_herm
  have hLdet_u : IsUnit L.det := by
    rw [hLdet]
    exact isUnit_one
  have hLHdet_u : IsUnit Lᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hLdet_u.star
  have hH_in := (posDef_iff_inertia_eq hH_herm).mp hH
  have hSneg_in := (negDef_iff_inertia_eq hSneg_herm).mp (by simpa using hS)
  have hnull : A.nullity = 0 := by
    change (saddlePointMatrix H B).nullity = 0
    rw [hcongr]
    change (L * D * Lᴴ).nullity = 0
    rw [Matrix.nullity_congr hLdet_u hLHdet_u D]
    dsimp [D]
    rw [Matrix.nullity_fromBlocks_zero H (-(B * H⁻¹ * Bᴴ)), hH_in.2.1, hSneg_in.2.1]
  have hAu : IsUnit A := by
    have hdetA : A.det ≠ 0 := (Matrix.nullity_eq_zero_iff_det_ne_zero A).mp hnull
    exact (Matrix.isUnit_iff_isUnit_det A).mpr hdetA.isUnit
  have hLDL : (L * D * Lᴴ).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose L hD
  have hpos : hA.posInertia = Fintype.card ι₁ := by
    rw [posInertia_eq_of_eq hcongr hA hLDL, Matrix.IsHermitian.posInertia_congr hLdet_u hD]
    dsimp [D]
    rw [Matrix.IsHermitian.posInertia_fromBlocks_zero hH_herm hSneg_herm, hH_in.1, hSneg_in.1,
      add_zero]
  have hneg : hA.negInertia = Fintype.card ι₂ := by
    rw [negInertia_eq_of_eq hcongr hA hLDL, Matrix.IsHermitian.negInertia_congr hLdet_u hD]
    dsimp [D]
    rw [Matrix.IsHermitian.negInertia_fromBlocks_zero hH_herm hSneg_herm, hH_in.2.2, hSneg_in.2.2,
      zero_add]
  exact ⟨hAu, hpos, hnull, hneg⟩

end SchurAndInertia

/-! ### 4. Keller–Gould–Wathen Constraint Preconditioning and Vanka Specialization -/

section ConstraintPreconditioningAndVanka

/-- **Constraint preconditioning inertia preservation (`indefsplit_revised.tex`, lines
289–295)**: when `H` and `W` are positive definite and `B` has full row rank, the saddle-point
matrix `A = saddlePointMatrix H B` and the constraint preconditioner `M = saddlePointMatrix W B`
are both invertible Hermitian with identical inertia `(Fintype.card ι₁, 0, Fintype.card ι₂)`. -/
theorem constraint_precond_same_inertia {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜]
    {H W : Matrix ι₁ ι₁ 𝕜} {B : Matrix ι₂ ι₁ 𝕜}
    (hH : H.PosDef) (hW : W.PosDef) (hB : B.rank = Fintype.card ι₂) :
    let A := saddlePointMatrix H B
    let M := saddlePointMatrix W B
    let hA : A.IsHermitian := isHermitian_saddlePointMatrix hH.isHermitian
    let hM : M.IsHermitian := isHermitian_saddlePointMatrix hW.isHermitian
    IsUnit A ∧ IsUnit M ∧
      (hA.posInertia, A.nullity, hA.negInertia) = (Fintype.card ι₁, 0, Fintype.card ι₂) ∧
      (hM.posInertia, M.nullity, hM.negInertia) = (Fintype.card ι₁, 0, Fintype.card ι₂) ∧
      (hA.posInertia, A.nullity, hA.negInertia) =
        (hM.posInertia, M.nullity, hM.negInertia) := by
  intro A M hA hM
  obtain ⟨hAu, hAp, hAn0, hAn⟩ := saddlePoint_inertia hH hB
  obtain ⟨hMu, hMp, hMn0, hMn⟩ := saddlePoint_inertia hW hB
  have hAin : (hA.posInertia, A.nullity, hA.negInertia) = (Fintype.card ι₁, 0, Fintype.card ι₂) :=
    Prod.ext hAp (Prod.ext hAn0 hAn)
  have hMin : (hM.posInertia, M.nullity, hM.negInertia) = (Fintype.card ι₁, 0, Fintype.card ι₂) :=
    Prod.ext hMp (Prod.ext hMn0 hMn)
  exact ⟨hAu, hMu, hAin, hMin, hAin.trans hMin.symm⟩

private lemma map_ofReal_conjTranspose_mulVec_eq_zero {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {B : Matrix ι₂ ι₁ ℝ} (hB : B.rank = Fintype.card ι₂)
    {y : ι₂ → ℂ} (hy : (B.map Complex.ofReal)ᴴ *ᵥ y = 0) :
    y = 0 := by
  have hinj : Function.Injective Bᴴ.mulVec :=
    (rank_eq_card_iff_injective_conjTranspose_mulVec B).mp hB
  let yRe : ι₂ → ℝ := fun j ↦ (y j).re
  let yIm : ι₂ → ℝ := fun j ↦ (y j).im
  have hRe : Bᴴ *ᵥ yRe = 0 := by
    ext i
    have hi := congrArg Complex.re (congrFun hy i)
    simpa [yRe, Matrix.mulVec, dotProduct, Complex.re_sum] using hi
  have hIm : Bᴴ *ᵥ yIm = 0 := by
    ext i
    have hi := congrArg Complex.im (congrFun hy i)
    simpa [yIm, Matrix.mulVec, dotProduct, Complex.im_sum] using hi
  have hyRe0 : yRe = 0 := hinj (hRe.trans (Matrix.mulVec_zero Bᴴ).symm)
  have hyIm0 : yIm = 0 := hinj (hIm.trans (Matrix.mulVec_zero Bᴴ).symm)
  funext j
  exact Complex.ext (congrFun hyRe0 j) (congrFun hyIm0 j)

/-- **Keller–Gould–Wathen Theorem (`indefsplit_revised.tex`, lines 295–298)**: for real positive
definite `H`, `W` and full-row-rank `B`, every complex generalized eigenvalue `lam : ℂ` of the
constraint-preconditioned saddle-point pencil
`saddlePointMatrix H B - lam • saddlePointMatrix W B` is real and strictly positive. -/
theorem keller_gould_wathen_eigenvalues_real_pos {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    {H W : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    (hH : H.PosDef) (hW : W.PosDef) (hB : B.rank = Fintype.card ι₂)
    {lam : ℂ} {v : ι₁ ⊕ ι₂ → ℂ} (hv : v ≠ 0)
    (hpencil : ((saddlePointMatrix H B).map Complex.ofReal -
      lam • (saddlePointMatrix W B).map Complex.ofReal) *ᵥ v = 0) :
    lam.im = 0 ∧ 0 < lam.re := by
  by_cases hlam1 : lam = 1
  · subst hlam1
    simp
  have h1lam : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
  let x : ι₁ → ℂ := v ∘ Sum.inl
  let y : ι₂ → ℂ := v ∘ Sum.inr
  have hv_elim : Sum.elim x y = v := Sum.elim_comp_inl_inr v
  let HC : Matrix ι₁ ι₁ ℂ := H.map Complex.ofReal
  let WC : Matrix ι₁ ι₁ ℂ := W.map Complex.ofReal
  let BC : Matrix ι₂ ι₁ ℂ := B.map Complex.ofReal
  have heq :
      (saddlePointMatrix H B).map Complex.ofReal *ᵥ v =
        lam • ((saddlePointMatrix W B).map Complex.ofReal *ᵥ v) := by
    rw [sub_mulVec, smul_mulVec, sub_eq_zero] at hpencil
    exact hpencil
  rw [saddlePointMatrix_map_ofReal, saddlePointMatrix_map_ofReal, ← hv_elim] at heq
  change Matrix.fromBlocks HC BCᴴ BC 0 *ᵥ Sum.elim x y =
    lam • (Matrix.fromBlocks WC BCᴴ BC 0 *ᵥ Sum.elim x y) at heq
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at heq
  simp only [Matrix.zero_mulVec, add_zero] at heq
  have heq_inl : HC *ᵥ x + BCᴴ *ᵥ y = lam • (WC *ᵥ x + BCᴴ *ᵥ y) :=
    funext fun i ↦ by simpa using congrFun heq (Sum.inl i)
  have heq_inr : BC *ᵥ x = lam • (BC *ᵥ x) :=
    funext fun j ↦ by simpa using congrFun heq (Sum.inr j)
  have hBCx : BC *ᵥ x = 0 := by
    have hsm : ((1 : ℂ) - lam) • (BC *ᵥ x) = 0 := by
      rw [sub_smul, one_smul, ← heq_inr, sub_self]
    exact (smul_eq_zero.mp hsm).resolve_left h1lam
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hy_eq : BCᴴ *ᵥ y = lam • (BCᴴ *ᵥ y) := by
      simpa [hx0] using heq_inl
    have hsm : ((1 : ℂ) - lam) • (BCᴴ *ᵥ y) = 0 := by
      rw [sub_smul, one_smul, ← hy_eq, sub_self]
    have hBCy : BCᴴ *ᵥ y = 0 := (smul_eq_zero.mp hsm).resolve_left h1lam
    have hy0 : y = 0 := map_ofReal_conjTranspose_mulVec_eq_zero hB hBCy
    apply hv
    rw [← hv_elim, hx0, hy0]
    ext (i | j) <;> rfl
  have hstar_BCy : star x ⬝ᵥ (BCᴴ *ᵥ y) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hBCx, star_zero, zero_dotProduct]
  have hquad :
      star x ⬝ᵥ (HC *ᵥ x) = lam * (star x ⬝ᵥ (WC *ᵥ x)) := by
    have hdot := congrArg (star x ⬝ᵥ ·) heq_inl
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, hstar_BCy] using hdot
  have hsymH : H.IsSymm := hH.isHermitian
  have hsymW : W.IsSymm := hW.isHermitian
  rw [hsymH.star_dotProduct_map_ofReal_mulVec_eq_ofReal x,
    hsymW.star_dotProduct_map_ofReal_mulVec_eq_ofReal x] at hquad
  have hqH_pos : 0 < complexQuadForm H x := hH.complexQuadForm_pos hx_ne
  have hqW_pos : 0 < complexQuadForm W x := hW.complexQuadForm_pos hx_ne
  have hlam_eq : lam = (complexQuadForm H x / complexQuadForm W x : ℝ) := by
    rw [Complex.ofReal_div]
    exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hqW_pos.ne')).mpr hquad.symm
  rw [hlam_eq]
  exact ⟨by simp, by simpa using div_pos hqH_pos hqW_pos⟩

/-- Corollary of the Keller–Gould–Wathen theorem for eigenvalues of the preconditioned matrix
`M⁻¹ * A` where `M = saddlePointMatrix W B` and `A = saddlePointMatrix H B`. -/
theorem keller_gould_wathen_inv_mul_eigenvalues_real_pos {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {H W : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    (hH : H.PosDef) (hW : W.PosDef) (hB : B.rank = Fintype.card ι₂)
    {lam : ℂ} {v : ι₁ ⊕ ι₂ → ℂ} (hv : v ≠ 0)
    (heig : (((saddlePointMatrix W B)⁻¹ *
      saddlePointMatrix H B).map Complex.ofReal) *ᵥ v = lam • v) :
    lam.im = 0 ∧ 0 < lam.re := by
  let A := saddlePointMatrix H B
  let M := saddlePointMatrix W B
  obtain ⟨hMu, _⟩ := saddlePoint_inertia hW hB
  have hMC : IsUnit (M.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hMu
  have hdetMC : IsUnit (M.map Complex.ofReal).det :=
    (M.map Complex.ofReal).isUnit_iff_isUnit_det.mp hMC
  have hMN :
      ((M⁻¹ * A).map Complex.ofReal) = (M.map Complex.ofReal)⁻¹ * (A.map Complex.ofReal) := by
    change (M⁻¹ * A).map Complex.ofRealHom =
      (M.map Complex.ofRealHom)⁻¹ * A.map Complex.ofRealHom
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    change M⁻¹.map Complex.ofReal * A.map Complex.ofReal =
      (M.map Complex.ofReal)⁻¹ * A.map Complex.ofReal
    rw [Matrix.inv_map_ofReal hMu]
  change ((M⁻¹ * A).map Complex.ofReal) *ᵥ v = lam • v at heig
  rw [hMN] at heig
  have hm := congrArg ((M.map Complex.ofReal) *ᵥ ·) heig
  rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetMC, Matrix.one_mul,
    mulVec_smul] at hm
  exact keller_gould_wathen_eigenvalues_real_pos hH hW hB hv (by
    rw [sub_mulVec, smul_mulVec, hm, sub_self])

/-- **Vanka-type saddle-point splitting non-contraction (`indefsplit_revised.tex`, lines
323–332)**: for any Hermitian splitting `saddlePointMatrix H B = M - N` with `H.PosDef` and
`B.rank = Fintype.card ι₂`, if `M` does not have inertia `(Fintype.card ι₁, 0, Fintype.card ι₂)`,
then the stationary iteration is non-contractive (`1 < ‖splittingIterMatrix M N‖` and for every
right-hand side `b` there exists an initial iterate `x₀` that does not converge to `A⁻¹ *ᵥ b`). -/
theorem vanka_splitting_not_contractive_of_inertia_ne {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜]
    {H : Matrix ι₁ ι₁ 𝕜} {B : Matrix ι₂ ι₁ 𝕜}
    {M N : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜}
    (hH : H.PosDef) (hB : B.rank = Fintype.card ι₂)
    (hsplit : (saddlePointMatrix H B).IsMatrixSplitting M N)
    (hM : M.IsHermitian)
    (hdiff : (hM.posInertia, M.nullity, hM.negInertia) ≠
      (Fintype.card ι₁, 0, Fintype.card ι₂)) :
    ¬ (∀ b x₀ : ι₁ ⊕ ι₂ → 𝕜,
        Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀)
          atTop (nhds ((saddlePointMatrix H B)⁻¹ *ᵥ b))) ∧
      1 < ‖splittingIterMatrix M N‖ := by
  have hA : (saddlePointMatrix H B).IsHermitian := isHermitian_saddlePointMatrix hH.isHermitian
  obtain ⟨hAu, hAp, hAn0, hAn⟩ := saddlePoint_inertia hH hB
  have hAin :
      (hA.posInertia, (saddlePointMatrix H B).nullity, hA.negInertia) =
        (Fintype.card ι₁, 0, Fintype.card ι₂) :=
    Prod.ext hAp (Prod.ext hAn0 hAn)
  have hne :
      (hA.posInertia, (saddlePointMatrix H B).nullity, hA.negInertia) ≠
        (hM.posInertia, M.nullity, hM.negInertia) := by
    rw [hAin]
    exact Ne.symm hdiff
  exact mainLemma_not_contractive_of_inertia_ne hsplit hA hM hAu hne

/-- **Vanka-type saddle-point splitting negative eigenvalue (`indefsplit_revised.tex`, lines
331–333)**: if `M` is an invertible Hermitian preconditioner whose inertia differs from
`(Fintype.card ι₁, 0, Fintype.card ι₂)`, then `M⁻¹ * saddlePointMatrix H B` has at least one
strictly negative real eigenvalue. -/
theorem vanka_splitting_neg_eigenvalue_of_inertia_ne {ι₁ ι₂ 𝕜 : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜]
    {H : Matrix ι₁ ι₁ 𝕜} {B : Matrix ι₂ ι₁ 𝕜}
    {M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜}
    (hH : H.PosDef) (hB : B.rank = Fintype.card ι₂)
    (hM : M.IsHermitian) (hMu : IsUnit M)
    (hdiff : (hM.posInertia, M.nullity, hM.negInertia) ≠
      (Fintype.card ι₁, 0, Fintype.card ι₂)) :
    ∃ lam : ℝ, lam < 0 ∧ ∃ v : ι₁ ⊕ ι₂ → 𝕜, v ≠ 0 ∧
      (M⁻¹ * saddlePointMatrix H B) *ᵥ v = (lam : 𝕜) • v := by
  have hA : (saddlePointMatrix H B).IsHermitian := isHermitian_saddlePointMatrix hH.isHermitian
  obtain ⟨hAu, hAp, hAn0, hAn⟩ := saddlePoint_inertia hH hB
  have hAin :
      (hA.posInertia, (saddlePointMatrix H B).nullity, hA.negInertia) =
        (Fintype.card ι₁, 0, Fintype.card ι₂) :=
    Prod.ext hAp (Prod.ext hAn0 hAn)
  have hne :
      (hA.posInertia, (saddlePointMatrix H B).nullity, hA.negInertia) ≠
        (hM.posInertia, M.nullity, hM.negInertia) := by
    rw [hAin]
    exact Ne.symm hdiff
  exact mainLemma_neg_eigenvalue_of_inertia_ne hA hM hAu hMu hne

end ConstraintPreconditioningAndVanka

/-! ### 5. Chebyshev Polynomial Acceleration Impossibility (`indefsplit_revised.tex:333–339`) -/

section ChebyshevAcceleration

open Polynomial

/-- Normalized degree-`k` Chebyshev acceleration polynomial tailored to an interval `[a, b]` on
the positive real axis (`0 < a ≤ b`) and satisfying the consistency condition `p(0) = 1`.
For `a < b`, it is the normalized shifted Chebyshev polynomial
`T_k((a + b - 2X)/(b - a)) / T_k((a + b)/(b - a))`; at the degenerate endpoint `a = b`, it is
the standard Richardson polynomial `(1 - X / a)^k`. -/
noncomputable def chebyshevAccelPoly (a b : ℝ) (k : ℕ) : ℝ[X] :=
  if a < b then
    C (((Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)))⁻¹) *
      (Chebyshev.T ℝ (k : ℤ)).comp (C ((a + b) / (b - a)) - C (2 / (b - a)) * X)
  else
    (1 - C a⁻¹ * X) ^ k

/-- Defining formula for `chebyshevAccelPoly`. -/
theorem chebyshevAccelPoly_def (a b : ℝ) (k : ℕ) :
    chebyshevAccelPoly a b k =
      if a < b then
        C (((Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)))⁻¹) *
          (Chebyshev.T ℝ (k : ℤ)).comp (C ((a + b) / (b - a)) - C (2 / (b - a)) * X)
      else
        (1 - C a⁻¹ * X) ^ k := by
  unfold chebyshevAccelPoly
  rfl

private lemma cosh_lt_cosh_of_nonneg_lt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Real.cosh u < Real.cosh v := by
  have h1 : 0 < Real.exp v - Real.exp u := sub_pos.mpr (Real.exp_lt_exp.mpr huv)
  have h2 : 0 < 1 - Real.exp (-(u + v)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hdiff : Real.cosh v - Real.cosh u =
      (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add]
    have hpos_u : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hpos_v : Real.exp v ≠ 0 := Real.exp_ne_zero v
    field_simp
    ring
  linarith [div_pos (mul_pos h1 h2) (by norm_num : (0 : ℝ) < 2)]

private lemma one_le_cosh_self (x : ℝ) : 1 ≤ Real.cosh x := by
  have h := Real.add_one_le_exp x
  have hneg := Real.add_one_le_exp (-x)
  rw [Real.cosh_eq]
  linarith

private lemma half_exp_le_cosh (x : ℝ) : (1 / 2 : ℝ) * Real.exp x ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

private lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma aeval_matrix_mulVec_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {v : ι → ℝ} {lam : ℝ} (heig : B *ᵥ v = lam • v) (p : ℝ[X]) :
    Polynomial.aeval B p *ᵥ v = (p.eval lam) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
    have hpow : ∀ m : ℕ, (B ^ m) *ᵥ v = (lam ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih, smul_smul,
          mul_comm, ← pow_succ]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, hpow, smul_smul, Polynomial.eval_monomial, mul_comm a]

/-- **Consistency condition `p_k(0) = 1`**: for any `a > 0`, `b : ℝ`, and
degree `k : ℕ`, `chebyshevAccelPoly a b k` satisfies `eval 0 = 1`. -/
theorem chebyshevAccelPoly_eval_zero {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) :
    (chebyshevAccelPoly a b k).eval 0 = 1 := by
  unfold chebyshevAccelPoly
  split_ifs with hlt
  · have hx0_gt : 1 < (a + b) / (b - a) := by
      rw [one_lt_div (sub_pos.mpr hlt)]
      linarith
    let α := Real.arcosh ((a + b) / (b - a))
    have hT_eq : (Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)) =
        Real.cosh ((k : ℝ) * α) := by
      have h := Chebyshev.T_real_cosh α (k : ℤ)
      rwa [Real.cosh_arcosh hx0_gt.le, Int.cast_natCast] at h
    have hT_ne : (Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)) ≠ 0 := by
      rw [hT_eq]
      exact (Real.cosh_pos _).ne'
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, mul_zero, sub_zero]
    exact inv_mul_cancel₀ hT_ne
  · simp

/-- **Boundedness on the chosen interval `[a, b]`**: for `0 < a` and every `x ∈ [a, b]`,
`|(chebyshevAccelPoly a b k).eval x| ≤ 1`. -/
theorem chebyshevAccelPoly_abs_eval_le_one_on_Icc {a b : ℝ} (ha : 0 < a)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(chebyshevAccelPoly a b k).eval x| ≤ 1 := by
  unfold chebyshevAccelPoly
  split_ifs with hlt
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hx0_gt : 1 < (a + b) / (b - a) := by
      rw [one_lt_div hba]
      linarith
    let α := Real.arcosh ((a + b) / (b - a))
    have hT_x0 : (Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)) =
        Real.cosh ((k : ℝ) * α) := by
      have h := Chebyshev.T_real_cosh α (k : ℤ)
      rwa [Real.cosh_arcosh hx0_gt.le, Int.cast_natCast] at h
    have hT_ge : 1 ≤ (Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)) := by
      rw [hT_x0]
      exact one_le_cosh_self _
    let u : ℝ := (a + b) / (b - a) - 2 / (b - a) * x
    have hu_ge : -1 ≤ u := by
      dsimp [u]
      rw [le_sub_iff_add_le]
      have h1 : 2 / (b - a) * x ≤ 2 / (b - a) * b :=
        mul_le_mul_of_nonneg_left hx.2 (div_nonneg (by norm_num) hba.le)
      have h2 : (-1 : ℝ) + 2 / (b - a) * b = (a + b) / (b - a) := by
        field_simp
        ring
      linarith
    have hu_le : u ≤ 1 := by
      dsimp [u]
      rw [sub_le_iff_le_add]
      have h1 : 2 / (b - a) * a ≤ 2 / (b - a) * x :=
        mul_le_mul_of_nonneg_left hx.1 (div_nonneg (by norm_num) hba.le)
      have h2 : (a + b) / (b - a) = 1 + 2 / (b - a) * a := by
        field_simp
        ring
      linarith
    have hT_u : |(Chebyshev.T ℝ (k : ℤ)).eval u| ≤ 1 := by
      have hcos : u = Real.cos (Real.arccos u) := (Real.cos_arccos hu_ge hu_le).symm
      rw [hcos, Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, abs_mul, abs_inv]
    have hinv_le : |(Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a))|⁻¹ ≤ 1 := by
      rw [abs_of_pos (by linarith)]
      exact inv_le_one_of_one_le₀ hT_ge
    calc
      |(Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a))|⁻¹ *
          |(Chebyshev.T ℝ (k : ℤ)).eval u|
          ≤ 1 * 1 := mul_le_mul hinv_le hT_u (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hax : a = x := le_antisymm hx.1 (hx.2.trans (le_of_not_gt hlt))
    have ha_eq : x = a := hax.symm
    subst ha_eq
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, inv_mul_cancel₀ ha.ne',
      sub_self]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [zero_pow hk]

/-- **Strict amplification `1 < p_k(λ)` at any negative `λ`**: for `0 < a`, `b : ℝ`,
every degree `k ≥ 1`, and every `lam < 0`, `1 < (chebyshevAccelPoly a b k).eval lam`
(and hence `1 < |(chebyshevAccelPoly a b k).eval lam|`). -/
theorem chebyshevAccelPoly_one_lt_eval_of_neg {a : ℝ} (ha : 0 < a) (b : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam < 0) :
    1 < (chebyshevAccelPoly a b k).eval lam ∧ 1 < |(chebyshevAccelPoly a b k).eval lam| := by
  unfold chebyshevAccelPoly
  split_ifs with hlt
  · have hba : 0 < b - a := sub_pos.mpr hlt
    let x0 : ℝ := (a + b) / (b - a)
    let xlam : ℝ := x0 - 2 / (b - a) * lam
    have hx0_gt : 1 < x0 := by
      dsimp [x0]
      rw [one_lt_div hba]
      linarith
    have hxlam_gt : x0 < xlam := by
      dsimp [xlam]
      have hneg : 2 / (b - a) * lam < 0 := mul_neg_of_pos_of_neg (div_pos zero_lt_two hba) hlam
      linarith
    let α := Real.arcosh x0
    let β := Real.arcosh xlam
    have hα_pos : 0 < α := Real.arcosh_pos hx0_gt
    have hαβ : α < β := (Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr hxlam_gt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hkα : 0 ≤ (k : ℝ) * α := mul_nonneg hk_pos.le hα_pos.le
    have hkαβ : (k : ℝ) * α < (k : ℝ) * β := mul_lt_mul_of_pos_left hαβ hk_pos
    have hcosh_lt : Real.cosh ((k : ℝ) * α) < Real.cosh ((k : ℝ) * β) :=
      cosh_lt_cosh_of_nonneg_lt hkα hkαβ
    have hT0 : (Chebyshev.T ℝ (k : ℤ)).eval x0 = Real.cosh ((k : ℝ) * α) := by
      have h := Chebyshev.T_real_cosh α (k : ℤ)
      rwa [Real.cosh_arcosh hx0_gt.le, Int.cast_natCast] at h
    have hTlam : (Chebyshev.T ℝ (k : ℤ)).eval xlam = Real.cosh ((k : ℝ) * β) := by
      have h := Chebyshev.T_real_cosh β (k : ℤ)
      rwa [Real.cosh_arcosh (hx0_gt.trans hxlam_gt).le, Int.cast_natCast] at h
    have heval :
        (C (((Chebyshev.T ℝ (k : ℤ)).eval x0)⁻¹) *
          (Chebyshev.T ℝ (k : ℤ)).comp (C x0 - C (2 / (b - a)) * X)).eval lam =
          Real.cosh ((k : ℝ) * β) / Real.cosh ((k : ℝ) * α) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X]
      change ((Chebyshev.T ℝ (k : ℤ)).eval x0)⁻¹ * (Chebyshev.T ℝ (k : ℤ)).eval xlam = _
      rw [hT0, hTlam, div_eq_inv_mul]
    rw [heval]
    have hgt : 1 < Real.cosh ((k : ℝ) * β) / Real.cosh ((k : ℝ) * α) :=
      (one_lt_div (Real.cosh_pos _)).mpr hcosh_lt
    exact ⟨hgt, by rwa [abs_of_pos (by linarith)]⟩
  · have hbase : 1 < 1 - a⁻¹ * lam := by
      have hneg : a⁻¹ * lam < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr ha) hlam
      linarith
    have heval : ((1 - C a⁻¹ * X) ^ k).eval lam = (1 - a⁻¹ * lam) ^ k := by
      simp
    rw [heval]
    have hgt : 1 < (1 - a⁻¹ * lam) ^ k := one_lt_pow₀ hbase (by omega)
    exact ⟨hgt, by rwa [abs_of_pos (by linarith)]⟩

/-- **Exponential growth off `[a, b]` for any `λ < 0` (`indefsplit_revised.tex:337–339`)**:
for any `0 < a`, `b : ℝ`, and `lam < 0`, there exists `c > 1` such that
`(1 / 2) * c ^ k ≤ |(chebyshevAccelPoly a b k).eval lam|` for all `k : ℕ`, whence
`Tendsto (fun k ↦ |(chebyshevAccelPoly a b k).eval lam|) atTop atTop`. -/
theorem chebyshevAccelPoly_exponential_growth_of_neg {a : ℝ} (ha : 0 < a) (b : ℝ)
    {lam : ℝ} (hlam : lam < 0) :
    ∃ c : ℝ, 1 < c ∧
      (∀ k : ℕ, (1 / 2 : ℝ) * c ^ k ≤ |(chebyshevAccelPoly a b k).eval lam|) ∧
      Tendsto (fun k : ℕ ↦ |(chebyshevAccelPoly a b k).eval lam|) atTop atTop := by
  by_cases hlt : a < b
  · have hba : 0 < b - a := sub_pos.mpr hlt
    let x0 : ℝ := (a + b) / (b - a)
    let xlam : ℝ := x0 - 2 / (b - a) * lam
    have hx0_gt : 1 < x0 := by dsimp [x0]; rw [one_lt_div hba]; linarith
    have hxlam_gt : x0 < xlam := by
      dsimp [xlam]
      linarith [mul_neg_of_pos_of_neg (div_pos zero_lt_two hba) hlam]
    let α := Real.arcosh x0
    let β := Real.arcosh xlam
    have hα_pos : 0 < α := Real.arcosh_pos hx0_gt
    have hαβ : α < β := (Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr hxlam_gt
    let c : ℝ := Real.exp (β - α)
    have hc : 1 < c := Real.one_lt_exp_iff.mpr (sub_pos.mpr hαβ)
    have hbd : ∀ k : ℕ, (1 / 2 : ℝ) * c ^ k ≤ |(chebyshevAccelPoly a b k).eval lam| := by
      intro k
      have hT0 : (Chebyshev.T ℝ (k : ℤ)).eval x0 = Real.cosh ((k : ℝ) * α) := by
        have h := Chebyshev.T_real_cosh α (k : ℤ)
        rwa [Real.cosh_arcosh hx0_gt.le, Int.cast_natCast] at h
      have hTlam : (Chebyshev.T ℝ (k : ℤ)).eval xlam = Real.cosh ((k : ℝ) * β) := by
        have h := Chebyshev.T_real_cosh β (k : ℤ)
        rwa [Real.cosh_arcosh (hx0_gt.trans hxlam_gt).le, Int.cast_natCast] at h
      have heval : (chebyshevAccelPoly a b k).eval lam =
          Real.cosh ((k : ℝ) * β) / Real.cosh ((k : ℝ) * α) := by
        unfold chebyshevAccelPoly
        split_ifs
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X]
        change ((Chebyshev.T ℝ (k : ℤ)).eval x0)⁻¹ * (Chebyshev.T ℝ (k : ℤ)).eval xlam = _
        rw [hT0, hTlam, div_eq_inv_mul]
      rw [heval, abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]
      have hnum : (1 / 2 : ℝ) * Real.exp ((k : ℝ) * β) ≤ Real.cosh ((k : ℝ) * β) :=
        half_exp_le_cosh _
      have hden : Real.cosh ((k : ℝ) * α) ≤ Real.exp ((k : ℝ) * α) :=
        cosh_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hα_pos.le)
      have hpow_c : c ^ k = Real.exp ((k : ℝ) * β) / Real.exp ((k : ℝ) * α) := by
        dsimp [c]
        rw [← Real.exp_nat_mul, ← Real.exp_sub, mul_sub]
      rw [hpow_c]
      calc
        (1 / 2 : ℝ) * (Real.exp ((k : ℝ) * β) / Real.exp ((k : ℝ) * α))
            = ((1 / 2 : ℝ) * Real.exp ((k : ℝ) * β)) / Real.exp ((k : ℝ) * α) := by ring
        _ ≤ Real.cosh ((k : ℝ) * β) / Real.exp ((k : ℝ) * α) :=
            div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
        _ ≤ Real.cosh ((k : ℝ) * β) / Real.cosh ((k : ℝ) * α) :=
            div_le_div_of_nonneg_left (Real.cosh_pos _).le (Real.cosh_pos _) hden
    refine ⟨c, hc, hbd, ?_⟩
    exact tendsto_atTop_mono hbd
      ((tendsto_pow_atTop_atTop_of_one_lt hc).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  · let c : ℝ := 1 - a⁻¹ * lam
    have hc : 1 < c := by
      dsimp [c]
      linarith [mul_neg_of_pos_of_neg (inv_pos.mpr ha) hlam]
    have hbd : ∀ k : ℕ, (1 / 2 : ℝ) * c ^ k ≤ |(chebyshevAccelPoly a b k).eval lam| := by
      intro k
      have heval : (chebyshevAccelPoly a b k).eval lam = c ^ k := by
        unfold chebyshevAccelPoly
        split_ifs
        simp [c]
      rw [heval, abs_of_pos (pow_pos (by linarith) k)]
      have hpow_pos : 0 ≤ c ^ k := pow_nonneg (by linarith) k
      linarith
    refine ⟨c, hc, hbd, ?_⟩
    exact tendsto_atTop_mono hbd
      ((tendsto_pow_atTop_atTop_of_one_lt hc).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))

/-- **Impossibility of Chebyshev polynomial acceleration with a negative eigenvalue**: if `B` has
a strictly negative real eigenvalue `lam < 0` with eigenvector `v ≠ 0`, then for any `a > 0` and
`b : ℝ`, the normalized Chebyshev polynomials `p_k` satisfy `p_k(0) = 1`, `1 < |p_k(lam)|` for
`k ≥ 1`, exponential error growth `Tendsto (fun k ↦ ‖Polynomial.aeval B (p_k) *ᵥ v‖) atTop atTop`,
non-convergence of `p_k(B) *ᵥ v` to `0`, and
`Tendsto (fun k ↦ ‖Polynomial.aeval B (p_k)‖) atTop atTop`. -/
theorem chebyshevAccel_not_convergent_of_neg_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {lam : ℝ} {v : ι → ℝ} (hv : v ≠ 0) (heig : B *ᵥ v = lam • v)
    (hlam : lam < 0) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∀ k : ℕ, (chebyshevAccelPoly a b k).eval 0 = 1) ∧
      (∀ k : ℕ, 1 ≤ k → 1 < |(chebyshevAccelPoly a b k).eval lam|) ∧
      (∃ c : ℝ, 1 < c ∧
        ∀ k : ℕ, (1 / 2 : ℝ) * c ^ k * ‖v‖ ≤
          ‖Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v‖) ∧
      Tendsto (fun k : ℕ ↦ ‖Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v‖) atTop atTop ∧
      (¬ Tendsto (fun k : ℕ ↦ Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v)
        atTop (nhds 0)) ∧
      Tendsto (fun k : ℕ ↦ ‖Polynomial.aeval B (chebyshevAccelPoly a b k)‖) atTop atTop := by
  have hzero : ∀ k : ℕ, (chebyshevAccelPoly a b k).eval 0 = 1 :=
    fun k ↦ chebyshevAccelPoly_eval_zero ha b k
  have hgt1 : ∀ k : ℕ, 1 ≤ k → 1 < |(chebyshevAccelPoly a b k).eval lam| :=
    fun k hk ↦ (chebyshevAccelPoly_one_lt_eval_of_neg ha b hk hlam).2
  have hact : ∀ k : ℕ,
      Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v =
        ((chebyshevAccelPoly a b k).eval lam) • v :=
    fun k ↦ aeval_matrix_mulVec_of_mulVec_eq_smul heig (chebyshevAccelPoly a b k)
  obtain ⟨c, hc, hbd, hgrow⟩ := chebyshevAccelPoly_exponential_growth_of_neg ha b hlam
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_eq : ∀ k : ℕ,
      ‖Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v‖ =
        |(chebyshevAccelPoly a b k).eval lam| * ‖v‖ := by
    intro k
    rw [hact k, norm_smul, Real.norm_eq_abs]
  have hbd_vec : ∀ k : ℕ, (1 / 2 : ℝ) * c ^ k * ‖v‖ ≤
      ‖Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v‖ := by
    intro k
    rw [hnorm_eq k]
    exact mul_le_mul_of_nonneg_right (hbd k) (norm_nonneg v)
  have hdiv_norm :
      Tendsto (fun k : ℕ ↦ ‖Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v‖)
        atTop atTop := by
    simp_rw [hnorm_eq]
    exact hgrow.atTop_mul_const hv_pos
  have hnot_lim :
      ¬ Tendsto (fun k : ℕ ↦ Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v)
        atTop (nhds 0) := by
    intro hlim
    have hnorm0 :
        Tendsto (fun k : ℕ ↦ ‖Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ v‖)
          atTop (nhds 0) := by
      simpa using hlim.norm
    exact not_tendsto_nhds_of_tendsto_atTop hdiv_norm 0 hnorm0
  have hop :
      Tendsto (fun k : ℕ ↦ ‖Polynomial.aeval B (chebyshevAccelPoly a b k)‖) atTop atTop := by
    let vlp : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hvlp_pos : 0 < ‖vlp‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hv (funext fun i ↦ by simpa [vlp] using congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h0)
    have hle_op : ∀ k : ℕ, |(chebyshevAccelPoly a b k).eval lam| ≤
        ‖Polynomial.aeval B (chebyshevAccelPoly a b k)‖ := by
      intro k
      have hmul := Matrix.l2_opNorm_mulVec (Polynomial.aeval B (chebyshevAccelPoly a b k)) vlp
      have hact_lp :
          (EuclideanSpace.equiv ι ℝ).symm
            (Polynomial.aeval B (chebyshevAccelPoly a b k) *ᵥ vlp.ofLp) =
            ((chebyshevAccelPoly a b k).eval lam) • vlp := by
        ext i
        simpa [vlp] using congrFun (hact k) i
      rw [hact_lp, norm_smul, Real.norm_eq_abs] at hmul
      exact le_of_mul_le_mul_right hmul hvlp_pos
    exact tendsto_atTop_mono hle_op hgrow
  exact ⟨hzero, hgt1, ⟨c, hc, hbd_vec⟩, hdiv_norm, hnot_lim, hop⟩

/-- **Chebyshev polynomial acceleration impossibility under inertia mismatch
(`indefsplit_revised.tex`, lines 333–339)**: if invertible real symmetric `A, M` have different
inertias, then for any nonempty positive interval `[a, b] ⊂ (0, ∞)` (`0 < a ≤ b`), the
normalized Chebyshev acceleration polynomials satisfy `p_k(0) = 1` and `|p_k(x)| ≤ 1` on `[a, b]`,
while `M⁻¹ * A` has a negative eigenvalue `lam < 0` at which `1 < |p_k(lam)|` (`k ≥ 1`) and
Chebyshev polynomial acceleration diverges exponentially. -/
theorem chebyshevAccel_not_convergent_of_inertia_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hAu : IsUnit A) (hMu : IsUnit M)
    (hdiff : (hA.posInertia, A.nullity, hA.negInertia) ≠
      (hM.posInertia, M.nullity, hM.negInertia))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Set.Icc a b).Nonempty ∧
      (∀ k : ℕ, (chebyshevAccelPoly a b k).eval 0 = 1) ∧
      (∀ k : ℕ, ∀ x ∈ Set.Icc a b, |(chebyshevAccelPoly a b k).eval x| ≤ 1) ∧
      (∃ lam : ℝ, lam < 0 ∧
        (∀ k : ℕ, 1 ≤ k → 1 < |(chebyshevAccelPoly a b k).eval lam|) ∧
        ∃ v : ι → ℝ, v ≠ 0 ∧ (M⁻¹ * A) *ᵥ v = lam • v ∧
          (∃ c : ℝ, 1 < c ∧
            ∀ k : ℕ, (1 / 2 : ℝ) * c ^ k * ‖v‖ ≤
              ‖Polynomial.aeval (M⁻¹ * A) (chebyshevAccelPoly a b k) *ᵥ v‖) ∧
          Tendsto (fun k : ℕ ↦
              ‖Polynomial.aeval (M⁻¹ * A) (chebyshevAccelPoly a b k) *ᵥ v‖)
            atTop atTop ∧
          (¬ Tendsto (fun k : ℕ ↦
              Polynomial.aeval (M⁻¹ * A) (chebyshevAccelPoly a b k) *ᵥ v)
            atTop (nhds 0))) ∧
      Tendsto (fun k : ℕ ↦ ‖Polynomial.aeval (M⁻¹ * A) (chebyshevAccelPoly a b k)‖)
        atTop atTop := by
  have hne_ab : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hIcc : ∀ k : ℕ, ∀ x ∈ Set.Icc a b, |(chebyshevAccelPoly a b k).eval x| ≤ 1 :=
    fun k _ hx ↦ chebyshevAccelPoly_abs_eval_le_one_on_Icc ha k hx
  obtain ⟨lam, hlam, v, hv, heig⟩ :=
    mainLemma_neg_eigenvalue_of_inertia_ne hA hM hAu hMu hdiff
  obtain ⟨h0, hgt1, hcexp, hdiv, hnot, hop⟩ :=
    chebyshevAccel_not_convergent_of_neg_eigenvalue hv heig hlam ha b
  exact ⟨hne_ab, h0, hIcc, ⟨lam, hlam, hgt1, v, hv, heig, hcexp, hdiv, hnot⟩, hop⟩

/-- **Vanka-type saddle-point Chebyshev impossibility (`indefsplit_revised.tex`, lines
333–339)**: for a saddle-point matrix `A = saddlePointMatrix H B` (`H.PosDef`,
`B.rank = Fintype.card ι₂`) and any invertible real symmetric preconditioner `M` whose inertia
differs from `(Fintype.card ι₁, 0, Fintype.card ι₂)`, Chebyshev polynomial acceleration based on
any nonempty positive interval `[a, b] ⊂ (0, ∞)` (`0 < a ≤ b`) cannot converge. -/
theorem vanka_chebyshevAccel_not_convergent_of_inertia_ne {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {H : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hH : H.PosDef) (hB : B.rank = Fintype.card ι₂)
    (hM : M.IsHermitian) (hMu : IsUnit M)
    (hdiff : (hM.posInertia, M.nullity, hM.negInertia) ≠
      (Fintype.card ι₁, 0, Fintype.card ι₂))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Set.Icc a b).Nonempty ∧
      (∀ k : ℕ, (chebyshevAccelPoly a b k).eval 0 = 1) ∧
      (∀ k : ℕ, ∀ x ∈ Set.Icc a b, |(chebyshevAccelPoly a b k).eval x| ≤ 1) ∧
      (∃ lam : ℝ, lam < 0 ∧
        (∀ k : ℕ, 1 ≤ k → 1 < |(chebyshevAccelPoly a b k).eval lam|) ∧
        ∃ v : ι₁ ⊕ ι₂ → ℝ, v ≠ 0 ∧ (M⁻¹ * saddlePointMatrix H B) *ᵥ v = lam • v ∧
          (∃ c : ℝ, 1 < c ∧
            ∀ k : ℕ, (1 / 2 : ℝ) * c ^ k * ‖v‖ ≤
              ‖Polynomial.aeval (M⁻¹ * saddlePointMatrix H B)
                (chebyshevAccelPoly a b k) *ᵥ v‖) ∧
          Tendsto (fun k : ℕ ↦
              ‖Polynomial.aeval (M⁻¹ * saddlePointMatrix H B)
                (chebyshevAccelPoly a b k) *ᵥ v‖)
            atTop atTop ∧
          (¬ Tendsto (fun k : ℕ ↦
              Polynomial.aeval (M⁻¹ * saddlePointMatrix H B)
                (chebyshevAccelPoly a b k) *ᵥ v)
            atTop (nhds 0))) ∧
      Tendsto (fun k : ℕ ↦
          ‖Polynomial.aeval (M⁻¹ * saddlePointMatrix H B) (chebyshevAccelPoly a b k)‖)
        atTop atTop := by
  have hne_ab : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hIcc : ∀ k : ℕ, ∀ x ∈ Set.Icc a b, |(chebyshevAccelPoly a b k).eval x| ≤ 1 :=
    fun k _ hx ↦ chebyshevAccelPoly_abs_eval_le_one_on_Icc ha k hx
  obtain ⟨lam, hlam, v, hv, heig⟩ :=
    vanka_splitting_neg_eigenvalue_of_inertia_ne hH hB hM hMu hdiff
  obtain ⟨h0, hgt1, hcexp, hdiv, hnot, hop⟩ :=
    chebyshevAccel_not_convergent_of_neg_eigenvalue hv heig hlam ha b
  exact ⟨hne_ab, h0, hIcc, ⟨lam, hlam, hgt1, v, hv, heig, hcexp, hdiv, hnot⟩, hop⟩

end ChebyshevAcceleration

end Papers.arxiv_2412_01554
