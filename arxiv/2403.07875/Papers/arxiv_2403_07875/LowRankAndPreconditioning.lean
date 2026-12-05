module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Alen Kushova, Gabriele
   Loli, Monica Montardini, Giancarlo Sangalli, Mattia Tani, "Factorizations and fast
   diagonalization for the heat equation", arXiv:2403.07875, https://arxiv.org/abs/2403.07875.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07875.KroneckerDiagonalization
public import Papers.arxiv_2403_07875.ShuffleAndBandedLU
public import Mathlib.Basic.Complex.Basic

import Mathlib.Basic.Real.Basic

/-!
# Low-Rank Modification and Preconditioning Equivalence

This module formalizes Section 4.3 (low-rank modifications of the temporal pencil, the
Sherman--Morrison--Woodbury identity, Algorithm 2 with the sign correction `v₁ - v₅` together with
a concrete counterexample to the literal `v₁ + v₅` formula, and explicit rank-1 and rank-2 time
modifications) and Section 5.2 (left-preconditioning equivalence, mathematical equivalence of the
DT, LU, AR, and LR Kronecker solvers, and a joint intended-domain instantiation on a concrete
non-degenerate space-time Galerkin system) of Bressan et al., proved under standard Lean axioms.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_07875

/-! ### General Sherman--Morrison--Woodbury identity -/

/-- General Sherman--Morrison--Woodbury invertibility and inverse formula over any commutative
ring: if `D` and `1 + V * D⁻¹ * U` are units, then `D + U * V` is a unit with inverse
`D⁻¹ - D⁻¹ * U * (1 + V * D⁻¹ * U)⁻¹ * V * D⁻¹`. -/
theorem woodbury_isUnit_and_inv {R n r : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {D : Matrix n n R} {U : Matrix n r R} {V : Matrix r n R}
    (hD : IsUnit D) (hC : IsUnit ((1 : Matrix r r R) + V * D⁻¹ * U)) :
    IsUnit (D + U * V) ∧
      (D + U * V)⁻¹ = D⁻¹ - D⁻¹ * U * ((1 : Matrix r r R) + V * D⁻¹ * U)⁻¹ * V * D⁻¹ := by
  let C : Matrix r r R := ((1 : Matrix r r R) + V * D⁻¹ * U)⁻¹
  let W : Matrix n n R := D⁻¹ - D⁻¹ * U * C * V * D⁻¹
  have hDd : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hCd : IsUnit ((1 : Matrix r r R) + V * D⁻¹ * U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hC
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDd
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDd
  have hCCinv : ((1 : Matrix r r R) + V * D⁻¹ * U) * C = 1 := Matrix.mul_nonsing_inv _ hCd
  have hCinvC : C * ((1 : Matrix r r R) + V * D⁻¹ * U) = 1 := Matrix.nonsing_inv_mul _ hCd
  have hright : (D + U * V) * W = 1 := by
    have hUVD : U * V * D⁻¹ = U * C * V * D⁻¹ + U * V * D⁻¹ * U * C * V * D⁻¹ := by
      calc
        U * V * D⁻¹ = U * (1 : Matrix r r R) * V * D⁻¹ := by rw [Matrix.mul_one]
        _ = U * (((1 : Matrix r r R) + V * D⁻¹ * U) * C) * V * D⁻¹ := by rw [hCCinv]
        _ = U * (C + V * D⁻¹ * U * C) * V * D⁻¹ := by
              rw [Matrix.add_mul, Matrix.one_mul]
        _ = (U * C + U * (V * D⁻¹ * U * C)) * V * D⁻¹ := by rw [Matrix.mul_add]
        _ = U * C * V * D⁻¹ + U * V * D⁻¹ * U * C * V * D⁻¹ := by
              rw [Matrix.add_mul, Matrix.add_mul]
              simp only [Matrix.mul_assoc]
    calc
      (D + U * V) * W
        = D * (D⁻¹ - D⁻¹ * U * C * V * D⁻¹) + (U * V) * (D⁻¹ - D⁻¹ * U * C * V * D⁻¹) := by
            rw [Matrix.add_mul]
      _ = (D * D⁻¹ - D * (D⁻¹ * U * C * V * D⁻¹)) +
            (U * V * D⁻¹ - (U * V) * (D⁻¹ * U * C * V * D⁻¹)) := by
            rw [Matrix.mul_sub, Matrix.mul_sub]
      _ = (1 - U * C * V * D⁻¹) + (U * V * D⁻¹ - U * V * D⁻¹ * U * C * V * D⁻¹) := by
            have h1 : D * (D⁻¹ * U * C * V * D⁻¹) = U * C * V * D⁻¹ := by
              calc
                D * (D⁻¹ * U * C * V * D⁻¹) = (D * D⁻¹) * U * C * V * D⁻¹ := by
                  simp only [Matrix.mul_assoc]
                _ = U * C * V * D⁻¹ := by rw [hDDinv, Matrix.one_mul]
            have h2 : (U * V) * (D⁻¹ * U * C * V * D⁻¹) = U * V * D⁻¹ * U * C * V * D⁻¹ := by
              simp only [Matrix.mul_assoc]
            rw [hDDinv, h1, h2]
      _ = 1 := by
            nth_rw 1 [hUVD]
            abel
  have hleft : W * (D + U * V) = 1 := by
    have hDUV : D⁻¹ * U * V = D⁻¹ * U * C * V + D⁻¹ * U * C * V * D⁻¹ * U * V := by
      calc
        D⁻¹ * U * V = D⁻¹ * U * (1 : Matrix r r R) * V := by rw [Matrix.mul_one]
        _ = D⁻¹ * U * (C * ((1 : Matrix r r R) + V * D⁻¹ * U)) * V := by rw [hCinvC]
        _ = D⁻¹ * U * (C + C * (V * D⁻¹ * U)) * V := by
              rw [Matrix.mul_add, Matrix.mul_one]
        _ = (D⁻¹ * U * C + D⁻¹ * U * (C * (V * D⁻¹ * U))) * V := by rw [Matrix.mul_add]
        _ = D⁻¹ * U * C * V + D⁻¹ * U * C * V * D⁻¹ * U * V := by
              rw [Matrix.add_mul]
              simp only [Matrix.mul_assoc]
    calc
      W * (D + U * V)
        = (D⁻¹ - D⁻¹ * U * C * V * D⁻¹) * D + (D⁻¹ - D⁻¹ * U * C * V * D⁻¹) * (U * V) := by
            rw [Matrix.mul_add]
      _ = (D⁻¹ * D - D⁻¹ * U * C * V * D⁻¹ * D) +
            (D⁻¹ * (U * V) - (D⁻¹ * U * C * V * D⁻¹) * (U * V)) := by
            rw [Matrix.sub_mul, Matrix.sub_mul]
      _ = (1 - D⁻¹ * U * C * V) + (D⁻¹ * U * V - D⁻¹ * U * C * V * D⁻¹ * U * V) := by
            have h1 : D⁻¹ * U * C * V * D⁻¹ * D = D⁻¹ * U * C * V := by
              calc
                D⁻¹ * U * C * V * D⁻¹ * D = D⁻¹ * U * C * V * (D⁻¹ * D) := by
                  simp only [Matrix.mul_assoc]
                _ = D⁻¹ * U * C * V := by rw [hDinvD, Matrix.mul_one]
            have h2 : (D⁻¹ * U * C * V * D⁻¹) * (U * V) = D⁻¹ * U * C * V * D⁻¹ * U * V := by
              simp only [Matrix.mul_assoc]
            rw [hDinvD, h1, h2]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hDUV]
            abel
  refine ⟨⟨⟨D + U * V, W, hright, hleft⟩, rfl⟩, ?_⟩
  exact Matrix.inv_eq_right_inv hright

/-! ### Low-rank modification of the commuted temporal blocks (eqs. (22)--(25)) -/

/-- When `A_t = A_tilde_t + Fᵀ * G` and `U_t` simultaneously diagonalizes `A_tilde_t` and
orthonormalizes `M_t` (`U_tᴴ * A_tilde_t * U_t = diagonal Λ_t`, `U_tᴴ * M_t * U_t = 1`), the
commuted temporal block decomposes as `(diagonal Λ_t + lam • 1) + U_tᴴ * Fᵀ * G * U_t`. -/
theorem commutedTimeBlock_lowRank_eq {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [CommRing R] [StarRing R]
    {A_t A_tilde_t M_t U_t : Matrix n_t n_t R} {Λ_t : n_t → R} {F G : Matrix r n_t R}
    (lam : R)
    (hSplit : A_t = A_tilde_t + Fᵀ * G)
    (hAt : U_tᴴ * A_tilde_t * U_t = Matrix.diagonal Λ_t)
    (hMt : U_tᴴ * M_t * U_t = 1) :
    commutedTimeBlock U_t U_tᴴ A_t M_t lam =
      (Matrix.diagonal Λ_t + lam • 1) + U_tᴴ * Fᵀ * G * U_t := by
  rw [commutedTimeBlock_def, hSplit, hMt, Matrix.mul_add, Matrix.add_mul, hAt]
  simp only [Matrix.mul_assoc]
  abel

/-- The `r × r` capacitance matrix `C_λ := (1 + G * U_t * D_lam⁻¹ * U_tᴴ * Fᵀ)⁻¹` precomputed
in the setup phase of the low-rank (LR) method. -/
noncomputable def lowRankCapacitance {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) : Matrix r r R :=
  ((1 : Matrix r r R) + G * U_t * D_lam⁻¹ * U_tᴴ * Fᵀ)⁻¹

/-- Definitional unfolding of `lowRankCapacitance`. -/
theorem lowRankCapacitance_def {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) :
    lowRankCapacitance D_lam U_t F G =
      ((1 : Matrix r r R) + G * U_t * D_lam⁻¹ * U_tᴴ * Fᵀ)⁻¹ :=
  rfl

/-- Entrywise evaluation of `lowRankCapacitance`. -/
@[simp]
theorem lowRankCapacitance_apply {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (i j : r) :
    lowRankCapacitance D_lam U_t F G i j =
      (((1 : Matrix r r R) + G * U_t * D_lam⁻¹ * U_tᴴ * Fᵀ)⁻¹) i j :=
  rfl

/-- Sherman--Morrison--Woodbury inversion of a low-rank perturbed temporal block
`D_lam + U_tᴴ * Fᵀ * G * U_t` in terms of `lowRankCapacitance`. -/
theorem lowRankTimeBlock_inv {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    {D_lam U_t : Matrix n_t n_t R} {F G : Matrix r n_t R}
    (hD : IsUnit D_lam)
    (hC : IsUnit ((1 : Matrix r r R) + G * U_t * D_lam⁻¹ * U_tᴴ * Fᵀ)) :
    IsUnit (D_lam + U_tᴴ * Fᵀ * G * U_t) ∧
      (D_lam + U_tᴴ * Fᵀ * G * U_t)⁻¹ =
        D_lam⁻¹ -
          D_lam⁻¹ * U_tᴴ * Fᵀ * lowRankCapacitance D_lam U_t F G * G * U_t * D_lam⁻¹ := by
  have hUV : (U_tᴴ * Fᵀ) * (G * U_t) = U_tᴴ * Fᵀ * G * U_t := by
    simp only [Matrix.mul_assoc]
  have hCap :
      (1 : Matrix r r R) + (G * U_t) * D_lam⁻¹ * (U_tᴴ * Fᵀ) =
        (1 : Matrix r r R) + G * U_t * D_lam⁻¹ * U_tᴴ * Fᵀ := by
    simp only [Matrix.mul_assoc]
  obtain ⟨hunit, hinv⟩ :=
    woodbury_isUnit_and_inv (U := U_tᴴ * Fᵀ) (V := G * U_t) hD (hCap.symm ▸ hC)
  rw [hUV] at hunit hinv
  refine ⟨hunit, ?_⟩
  rw [hinv, hCap, ← lowRankCapacitance_def]
  simp only [Matrix.mul_assoc]

/-! ### Algorithm 2: Sherman--Morrison--Woodbury solve, sign repair, and counterexample -/

/-- Step 1 of Algorithm 2: `v₁ := D_lam⁻¹ *ᵥ y`. -/
noncomputable def smwVec1 {n_t R : Type*} [Fintype n_t] [DecidableEq n_t] [CommRing R]
    (D_lam : Matrix n_t n_t R) (y : n_t → R) : n_t → R :=
  D_lam⁻¹ *ᵥ y

theorem smwVec1_def {n_t R : Type*} [Fintype n_t] [DecidableEq n_t] [CommRing R]
    (D_lam : Matrix n_t n_t R) (y : n_t → R) :
    smwVec1 D_lam y = D_lam⁻¹ *ᵥ y :=
  rfl

@[simp]
theorem smwVec1_apply {n_t R : Type*} [Fintype n_t] [DecidableEq n_t] [CommRing R]
    (D_lam : Matrix n_t n_t R) (y : n_t → R) (i : n_t) :
    smwVec1 D_lam y i = (D_lam⁻¹ *ᵥ y) i :=
  rfl

/-- Step 2 of Algorithm 2: `v₂ := G * U_t * v₁`. -/
noncomputable def smwVec2 {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t] [CommRing R]
    (D_lam U_t : Matrix n_t n_t R) (G : Matrix r n_t R) (y : n_t → R) : r → R :=
  (G * U_t) *ᵥ smwVec1 D_lam y

theorem smwVec2_def {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t] [CommRing R]
    (D_lam U_t : Matrix n_t n_t R) (G : Matrix r n_t R) (y : n_t → R) :
    smwVec2 D_lam U_t G y = (G * U_t) *ᵥ smwVec1 D_lam y :=
  rfl

@[simp]
theorem smwVec2_apply {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t] [CommRing R]
    (D_lam U_t : Matrix n_t n_t R) (G : Matrix r n_t R) (y : n_t → R) (i : r) :
    smwVec2 D_lam U_t G y i = ((G * U_t) *ᵥ smwVec1 D_lam y) i :=
  rfl

/-- Step 3 of Algorithm 2: `v₃ := C_λ * v₂`. -/
noncomputable def smwVec3 {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) : r → R :=
  lowRankCapacitance D_lam U_t F G *ᵥ smwVec2 D_lam U_t G y

theorem smwVec3_def {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) :
    smwVec3 D_lam U_t F G y = lowRankCapacitance D_lam U_t F G *ᵥ smwVec2 D_lam U_t G y :=
  rfl

@[simp]
theorem smwVec3_apply {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) (i : r) :
    smwVec3 D_lam U_t F G y i = (lowRankCapacitance D_lam U_t F G *ᵥ smwVec2 D_lam U_t G y) i :=
  rfl

/-- Step 4 of Algorithm 2: `v₄ := U_tᴴ * Fᵀ * v₃`. -/
noncomputable def smwVec4 {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) : n_t → R :=
  (U_tᴴ * Fᵀ) *ᵥ smwVec3 D_lam U_t F G y

theorem smwVec4_def {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) :
    smwVec4 D_lam U_t F G y = (U_tᴴ * Fᵀ) *ᵥ smwVec3 D_lam U_t F G y :=
  rfl

@[simp]
theorem smwVec4_apply {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) (i : n_t) :
    smwVec4 D_lam U_t F G y i = ((U_tᴴ * Fᵀ) *ᵥ smwVec3 D_lam U_t F G y) i :=
  rfl

/-- Step 5 of Algorithm 2: `v₅ := D_lam⁻¹ *ᵥ v₄`. -/
noncomputable def smwVec5 {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) : n_t → R :=
  D_lam⁻¹ *ᵥ smwVec4 D_lam U_t F G y

theorem smwVec5_def {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) :
    smwVec5 D_lam U_t F G y = D_lam⁻¹ *ᵥ smwVec4 D_lam U_t F G y :=
  rfl

@[simp]
theorem smwVec5_apply {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) (i : n_t) :
    smwVec5 D_lam U_t F G y i = (D_lam⁻¹ *ᵥ smwVec4 D_lam U_t F G y) i :=
  rfl

/-- Corrected Step 6 of Algorithm 2: `v₁ - v₅`, matching the Sherman--Morrison--Woodbury
inverse formula `(D_lam + U_tᴴ * Fᵀ * G * U_t)⁻¹ *ᵥ y`. -/
noncomputable def smwSolveRepaired {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) : n_t → R :=
  smwVec1 D_lam y - smwVec5 D_lam U_t F G y

theorem smwSolveRepaired_def {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) :
    smwSolveRepaired D_lam U_t F G y = smwVec1 D_lam y - smwVec5 D_lam U_t F G y :=
  rfl

@[simp]
theorem smwSolveRepaired_apply {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) (i : n_t) :
    smwSolveRepaired D_lam U_t F G y i =
      smwVec1 D_lam y i - smwVec5 D_lam U_t F G y i :=
  rfl

/-- Literal Step 6 printed in Algorithm 2 (`v₁ + v₅`), which differs in sign from the
Sherman--Morrison--Woodbury formula. -/
noncomputable def smwSolvePaperLiteral {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) : n_t → R :=
  smwVec1 D_lam y + smwVec5 D_lam U_t F G y

theorem smwSolvePaperLiteral_def {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) :
    smwSolvePaperLiteral D_lam U_t F G y = smwVec1 D_lam y + smwVec5 D_lam U_t F G y :=
  rfl

@[simp]
theorem smwSolvePaperLiteral_apply {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    (D_lam U_t : Matrix n_t n_t R) (F G : Matrix r n_t R) (y : n_t → R) (i : n_t) :
    smwSolvePaperLiteral D_lam U_t F G y i =
      smwVec1 D_lam y i + smwVec5 D_lam U_t F G y i :=
  rfl

/-- Exactness of the repaired Algorithm 2 (`v₁ - v₅`): when `D_lam` and the capacitance matrix
are invertible, `smwSolveRepaired` solves `(D_lam + U_tᴴ * Fᵀ * G * U_t) *ᵥ x = y` and equals
`(D_lam + U_tᴴ * Fᵀ * G * U_t)⁻¹ *ᵥ y`. -/
theorem smwSolveRepaired_spec {n_t r R : Type*} [Fintype n_t] [DecidableEq n_t]
    [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]
    {D_lam U_t : Matrix n_t n_t R} {F G : Matrix r n_t R}
    (hD : IsUnit D_lam)
    (hC : IsUnit ((1 : Matrix r r R) + G * U_t * D_lam⁻¹ * U_tᴴ * Fᵀ))
    (y : n_t → R) :
    let M := D_lam + U_tᴴ * Fᵀ * G * U_t
    let x := smwSolveRepaired D_lam U_t F G y
    M *ᵥ x = y ∧ x = M⁻¹ *ᵥ y := by
  intro M x
  obtain ⟨hM_unit, hM_inv⟩ := lowRankTimeBlock_inv hD hC
  have hMd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hx_eq : x = M⁻¹ *ᵥ y := by
    calc
      x = smwVec1 D_lam y - smwVec5 D_lam U_t F G y := rfl
      _ = D_lam⁻¹ *ᵥ y -
            (D_lam⁻¹ * U_tᴴ * Fᵀ * lowRankCapacitance D_lam U_t F G * G * U_t * D_lam⁻¹) *ᵥ y := by
            simp only [smwVec5_def, smwVec4_def, smwVec3_def, smwVec2_def, smwVec1_def,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (D_lam⁻¹ -
            D_lam⁻¹ * U_tᴴ * Fᵀ * lowRankCapacitance D_lam U_t F G * G * U_t * D_lam⁻¹) *ᵥ y := by
            rw [Matrix.sub_mulVec]
      _ = M⁻¹ *ᵥ y := by rw [← hM_inv]
  refine ⟨?_, hx_eq⟩
  calc
    M *ᵥ x = M *ᵥ (M⁻¹ *ᵥ y) := by rw [hx_eq]
    _ = (M * M⁻¹) *ᵥ y := by rw [← Matrix.mulVec_mulVec]
    _ = (1 : Matrix n_t n_t R) *ᵥ y := by rw [Matrix.mul_nonsing_inv M hMd]
    _ = y := Matrix.one_mulVec y

/-- Counterexample to the literal sign `v₁ + v₅` in Algorithm 2: for `1 × 1` complex identity
matrices `D_lam = U_t = F = G = 1` and `y = (1)`, the true inverse solution is `(1 / 2)` whereas
`smwSolvePaperLiteral` outputs `(3 / 2)` and fails to solve
`(D_lam + U_tᴴ * Fᵀ * G * U_t) *ᵥ x = y`. -/
theorem smwSolvePaperLiteral_counterexample :
    let D_lam : Matrix (Fin 1) (Fin 1) ℂ := 1
    let U_t : Matrix (Fin 1) (Fin 1) ℂ := 1
    let F : Matrix (Fin 1) (Fin 1) ℂ := 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let y : Fin 1 → ℂ := fun _ ↦ (1 : ℂ)
    (D_lam + U_tᴴ * Fᵀ * G * U_t)⁻¹ *ᵥ y = (fun _ ↦ (1 / 2 : ℂ)) ∧
      smwSolvePaperLiteral D_lam U_t F G y = (fun _ ↦ (3 / 2 : ℂ)) ∧
      (D_lam + U_tᴴ * Fᵀ * G * U_t) *ᵥ (smwSolvePaperLiteral D_lam U_t F G y) ≠ y := by
  intro D_lam U_t F G y
  let twoMat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (2 : ℂ)
  let halfMat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)
  have h1_inv : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one _)
  have h2_inv : twoMat⁻¹ = halfMat := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    norm_num [twoMat, halfMat, Matrix.mul_apply]
  have hM_eq : D_lam + U_tᴴ * Fᵀ * G * U_t = twoMat := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [D_lam, U_t, F, G, twoMat, Matrix.mul_apply]
  have hC_eq :
      (1 : Matrix (Fin 1) (Fin 1) ℂ) + G * U_t * D_lam⁻¹ * U_tᴴ * Fᵀ = twoMat := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [D_lam, U_t, F, G, twoMat, h1_inv, Matrix.mul_apply]
  have htrue : (D_lam + U_tᴴ * Fᵀ * G * U_t)⁻¹ *ᵥ y = fun _ ↦ (1 / 2 : ℂ) := by
    rw [hM_eq, h2_inv]
    ext i
    fin_cases i
    norm_num [y, halfMat, Matrix.mulVec, dotProduct]
  have hlit : smwSolvePaperLiteral D_lam U_t F G y = fun _ ↦ (3 / 2 : ℂ) := by
    ext i
    fin_cases i
    simp only [smwSolvePaperLiteral_apply, smwVec5_apply, smwVec4_def, smwVec3_def,
      smwVec2_def, smwVec1_apply, lowRankCapacitance_def, hC_eq, h2_inv]
    norm_num [D_lam, U_t, F, G, y, halfMat, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine ⟨htrue, hlit, ?_⟩
  rw [hM_eq, hlit]
  intro heq
  have h0 := congrFun heq 0
  norm_num [y, twoMat, Matrix.mulVec, dotProduct] at h0

/-! ### Explicit rank-1 and rank-2 modifications of the Galerkin time matrix -/

/-- Rank-1 modification matrix `R_t := fromBlocks 0 0 0 (Matrix.of fun _ _ ↦ alpha)` isolating
the final diagonal entry `alpha` of the Galerkin time-derivative matrix. -/
def rankOneR {n₀ R : Type*} [Zero R] (alpha : R) :
    Matrix (n₀ ⊕ Unit) (n₀ ⊕ Unit) R :=
  Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ ↦ alpha)

theorem rankOneR_def {n₀ R : Type*} [Zero R] (alpha : R) :
    rankOneR (n₀ := n₀) alpha = Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ ↦ alpha) :=
  rfl

@[simp]
theorem rankOneR_apply_inl_left {n₀ R : Type*} [Zero R] (alpha : R) (i : n₀)
    (j : n₀ ⊕ Unit) :
    rankOneR alpha (Sum.inl i) j = 0 := by
  cases j <;> simp [rankOneR]

@[simp]
theorem rankOneR_apply_inr_inl {n₀ R : Type*} [Zero R] (alpha : R) (u : Unit) (j : n₀) :
    rankOneR alpha (Sum.inr u) (Sum.inl j) = 0 := by
  simp [rankOneR]

@[simp]
theorem rankOneR_apply_inr_inr {n₀ R : Type*} [Zero R] (alpha : R) (u v : Unit) :
    rankOneR (n₀ := n₀) alpha (Sum.inr u) (Sum.inr v) = alpha := by
  simp [rankOneR]

/-- Rank-1 left factor `F : Matrix Unit (n₀ ⊕ Unit) R` such that `Fᵀ = α e_{N_t}`. -/
def rankOneF {n₀ R : Type*} [Zero R] (alpha : R) : Matrix Unit (n₀ ⊕ Unit) R :=
  Matrix.of fun (_ : Unit) (j : n₀ ⊕ Unit) ↦
    match j with
    | Sum.inl _ => 0
    | Sum.inr _ => alpha

theorem rankOneF_def {n₀ R : Type*} [Zero R] (alpha : R) :
    rankOneF (n₀ := n₀) alpha =
      Matrix.of fun (_ : Unit) (j : n₀ ⊕ Unit) ↦
        match j with
        | Sum.inl _ => 0
        | Sum.inr _ => alpha :=
  rfl

@[simp]
theorem rankOneF_apply_inl {n₀ R : Type*} [Zero R] (alpha : R) (u : Unit) (j : n₀) :
    rankOneF alpha u (Sum.inl j) = 0 :=
  rfl

@[simp]
theorem rankOneF_apply_inr {n₀ R : Type*} [Zero R] (alpha : R) (u v : Unit) :
    rankOneF (n₀ := n₀) alpha u (Sum.inr v) = alpha :=
  rfl

/-- Rank-1 right factor `G : Matrix Unit (n₀ ⊕ Unit) R` equal to `e_{N_t}ᵀ`. -/
def rankOneG {n₀ R : Type*} [Zero R] [One R] : Matrix Unit (n₀ ⊕ Unit) R :=
  Matrix.of fun (_ : Unit) (j : n₀ ⊕ Unit) ↦
    match j with
    | Sum.inl _ => 0
    | Sum.inr _ => 1

theorem rankOneG_def {n₀ R : Type*} [Zero R] [One R] :
    rankOneG (n₀ := n₀) (R := R) =
      Matrix.of fun (_ : Unit) (j : n₀ ⊕ Unit) ↦
        match j with
        | Sum.inl _ => 0
        | Sum.inr _ => 1 :=
  rfl

@[simp]
theorem rankOneG_apply_inl {n₀ R : Type*} [Zero R] [One R] (u : Unit) (j : n₀) :
    rankOneG (R := R) u (Sum.inl j) = 0 :=
  rfl

@[simp]
theorem rankOneG_apply_inr {n₀ R : Type*} [Zero R] [One R] (u v : Unit) :
    rankOneG (n₀ := n₀) (R := R) u (Sum.inr v) = 1 :=
  rfl

/-- Explicit rank-1 modification (`r = 1`): for
`A_t = fromBlocks A_0 (replicateCol Unit a) (-replicateRow Unit a) (Matrix.of fun _ _ => alpha)`
with `A_0` skew-symmetric (`A_0ᵀ = -A_0`), we have `(rankOneF alpha)ᵀ * rankOneG = rankOneR alpha`
and `A_t - rankOneR alpha` is skew-symmetric. -/
theorem rankOneTimeMod {n₀ R : Type*} [CommRing R]
    {A_0 : Matrix n₀ n₀ R} (hA0 : A_0ᵀ = -A_0) (a : n₀ → R) (alpha : R) :
    let A_t : Matrix (n₀ ⊕ Unit) (n₀ ⊕ Unit) R :=
      Matrix.fromBlocks A_0 (Matrix.replicateCol Unit a) (-Matrix.replicateRow Unit a)
        (Matrix.of fun _ _ ↦ alpha)
    let R_t : Matrix (n₀ ⊕ Unit) (n₀ ⊕ Unit) R := rankOneR alpha
    (rankOneF (n₀ := n₀) alpha)ᵀ * (rankOneG (n₀ := n₀)) = R_t ∧
      (A_t - R_t)ᵀ = -(A_t - R_t) := by
  intro A_t R_t
  refine ⟨?_, ?_⟩
  · ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
      simp [R_t, Matrix.mul_apply, Matrix.transpose_apply]
  · ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · have hij := congrFun (congrFun hA0 i) j
      simpa [A_t, R_t, Matrix.transpose_apply] using hij
    · simp [A_t, R_t, Matrix.transpose_apply]
    · simp [A_t, R_t, Matrix.transpose_apply]
    · simp [A_t, R_t, Matrix.transpose_apply]

/-- Rank-2 modification matrix `R_t := fromBlocks 0 (replicateCol Unit a) (-replicateRow Unit a)
(Matrix.of fun _ _ ↦ alpha)` capturing both the final column/row coupling `a` and diagonal
entry `alpha`. -/
def rankTwoR {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) :
    Matrix (n₀ ⊕ Unit) (n₀ ⊕ Unit) R :=
  Matrix.fromBlocks 0 (Matrix.replicateCol Unit a) (-Matrix.replicateRow Unit a)
    (Matrix.of fun _ _ ↦ alpha)

theorem rankTwoR_def {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) :
    rankTwoR a alpha =
      Matrix.fromBlocks 0 (Matrix.replicateCol Unit a) (-Matrix.replicateRow Unit a)
        (Matrix.of fun _ _ ↦ alpha) :=
  rfl

@[simp]
theorem rankTwoR_apply_inl_inl {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) (i j : n₀) :
    rankTwoR a alpha (Sum.inl i) (Sum.inl j) = 0 := by
  simp [rankTwoR]

@[simp]
theorem rankTwoR_apply_inl_inr {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) (i : n₀)
    (u : Unit) :
    rankTwoR a alpha (Sum.inl i) (Sum.inr u) = a i := by
  simp [rankTwoR]

@[simp]
theorem rankTwoR_apply_inr_inl {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) (u : Unit)
    (j : n₀) :
    rankTwoR a alpha (Sum.inr u) (Sum.inl j) = -a j := by
  simp [rankTwoR]

@[simp]
theorem rankTwoR_apply_inr_inr {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) (u v : Unit) :
    rankTwoR a alpha (Sum.inr u) (Sum.inr v) = alpha := by
  simp [rankTwoR]

/-- Rank-2 left factor `F : Matrix (Unit ⊕ Unit) (n₀ ⊕ Unit) R` whose transpose is the block
matrix `fromBlocks (replicateCol Unit a) 0 (Matrix.of fun _ _ ↦ alpha) 1`. -/
def rankTwoF {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) :
    Matrix (Unit ⊕ Unit) (n₀ ⊕ Unit) R :=
  (Matrix.fromBlocks (Matrix.replicateCol Unit a) (0 : Matrix n₀ Unit R)
    (Matrix.of fun _ _ : Unit ↦ alpha) (1 : Matrix Unit Unit R))ᵀ

theorem rankTwoF_def {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) :
    rankTwoF a alpha =
      (Matrix.fromBlocks (Matrix.replicateCol Unit a) (0 : Matrix n₀ Unit R)
        (Matrix.of fun _ _ : Unit ↦ alpha) (1 : Matrix Unit Unit R))ᵀ :=
  rfl

@[simp]
theorem rankTwoF_transpose {n₀ R : Type*} [Ring R] (a : n₀ → R) (alpha : R) :
    (rankTwoF a alpha)ᵀ =
      Matrix.fromBlocks (Matrix.replicateCol Unit a) (0 : Matrix n₀ Unit R)
        (Matrix.of fun _ _ : Unit ↦ alpha) (1 : Matrix Unit Unit R) :=
  rfl

/-- Rank-2 right factor `G : Matrix (Unit ⊕ Unit) (n₀ ⊕ Unit) R` given by the block matrix
`fromBlocks 0 1 (-replicateRow Unit a) 0`. -/
def rankTwoG {n₀ R : Type*} [Ring R] (a : n₀ → R) :
    Matrix (Unit ⊕ Unit) (n₀ ⊕ Unit) R :=
  Matrix.fromBlocks (0 : Matrix Unit n₀ R) (1 : Matrix Unit Unit R)
    (-Matrix.replicateRow Unit a) (0 : Matrix Unit Unit R)

theorem rankTwoG_def {n₀ R : Type*} [Ring R] (a : n₀ → R) :
    rankTwoG a =
      Matrix.fromBlocks (0 : Matrix Unit n₀ R) (1 : Matrix Unit Unit R)
        (-Matrix.replicateRow Unit a) (0 : Matrix Unit Unit R) :=
  rfl

@[simp]
theorem rankTwoG_apply_inl_inl {n₀ R : Type*} [Ring R] (a : n₀ → R) (u : Unit) (j : n₀) :
    rankTwoG a (Sum.inl u) (Sum.inl j) = 0 := by
  simp [rankTwoG]

@[simp]
theorem rankTwoG_apply_inl_inr {n₀ R : Type*} [Ring R] (a : n₀ → R) (u v : Unit) :
    rankTwoG a (Sum.inl u) (Sum.inr v) = 1 := by
  simp [rankTwoG]

@[simp]
theorem rankTwoG_apply_inr_inl {n₀ R : Type*} [Ring R] (a : n₀ → R) (u : Unit) (j : n₀) :
    rankTwoG a (Sum.inr u) (Sum.inl j) = -a j := by
  simp [rankTwoG]

@[simp]
theorem rankTwoG_apply_inr_inr {n₀ R : Type*} [Ring R] (a : n₀ → R) (u v : Unit) :
    rankTwoG a (Sum.inr u) (Sum.inr v) = 0 := by
  simp [rankTwoG]

/-- Explicit rank-2 modification (`r = 2`): for
`A_t = fromBlocks A_0 (replicateCol Unit a) (-replicateRow Unit a) (Matrix.of fun _ _ => alpha)`
with `A_0` skew-symmetric (`A_0ᵀ = -A_0`), we have
`(rankTwoF a alpha)ᵀ * rankTwoG a = rankTwoR a alpha` and `A_t - rankTwoR a alpha` is
skew-symmetric. -/
theorem rankTwoTimeMod {n₀ R : Type*} [CommRing R]
    {A_0 : Matrix n₀ n₀ R} (hA0 : A_0ᵀ = -A_0) (a : n₀ → R) (alpha : R) :
    let A_t : Matrix (n₀ ⊕ Unit) (n₀ ⊕ Unit) R :=
      Matrix.fromBlocks A_0 (Matrix.replicateCol Unit a) (-Matrix.replicateRow Unit a)
        (Matrix.of fun _ _ ↦ alpha)
    let R_t : Matrix (n₀ ⊕ Unit) (n₀ ⊕ Unit) R := rankTwoR a alpha
    (rankTwoF a alpha)ᵀ * rankTwoG a = R_t ∧
      (A_t - R_t)ᵀ = -(A_t - R_t) := by
  intro A_t R_t
  refine ⟨?_, ?_⟩
  · dsimp only [R_t]
    rw [rankTwoF_transpose, rankTwoG_def, rankTwoR_def, Matrix.fromBlocks_multiply]
    simp
  · ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · have hij := congrFun (congrFun hA0 i) j
      simpa [A_t, R_t, Matrix.transpose_apply] using hij
    · simp [A_t, R_t, Matrix.transpose_apply]
    · simp [A_t, R_t, Matrix.transpose_apply]
    · simp [A_t, R_t, Matrix.transpose_apply]

/-! ### Left-preconditioning equivalence and solver equivalence (Section 5.2) -/

/-- Left-preconditioning equivalence: for any invertible left preconditioner `A_hat`, the
preconditioned system `A_hat⁻¹ *ᵥ (A *ᵥ u) = A_hat⁻¹ *ᵥ f` has the exact same solution set as
`A *ᵥ u = f`. -/
theorem leftPreconditioned_iff {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A_hat A : Matrix n n R} (hA_hat : IsUnit A_hat) (u f : n → R) :
    A_hat⁻¹ *ᵥ (A *ᵥ u) = A_hat⁻¹ *ᵥ f ↔ A *ᵥ u = f := by
  constructor
  · intro h
    have hdet : IsUnit A_hat.det := (Matrix.isUnit_iff_isUnit_det A_hat).mp hA_hat
    calc
      A *ᵥ u = (1 : Matrix n n R) *ᵥ (A *ᵥ u) := (Matrix.one_mulVec _).symm
      _ = (A_hat * A_hat⁻¹) *ᵥ (A *ᵥ u) := by rw [Matrix.mul_nonsing_inv A_hat hdet]
      _ = A_hat *ᵥ (A_hat⁻¹ *ᵥ (A *ᵥ u)) := by rw [← Matrix.mulVec_mulVec]
      _ = A_hat *ᵥ (A_hat⁻¹ *ᵥ f) := by rw [h]
      _ = (A_hat * A_hat⁻¹) *ᵥ f := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix n n R) *ᵥ f := by rw [Matrix.mul_nonsing_inv A_hat hdet]
      _ = f := Matrix.one_mulVec f
  · intro h
    rw [h]

/-- Mathematical equivalence of Kronecker-based solvers (DT, LU, AR, LR): any two valid space-time
Kronecker factorizations of `spaceTimeMatrix A_t M_t A_s M_s` with invertible reduced operators
`T₁` and `T₂` produce the exact same solution
`u₁ = u₂ = (spaceTimeMatrix A_t M_t A_s M_s)⁻¹ *ᵥ f`. -/
theorem methods_mathematically_equivalent {R n_t n_s : Type*} [CommRing R]
    [Fintype n_t] [DecidableEq n_t] [Fintype n_s] [DecidableEq n_s]
    {A_t M_t : Matrix n_t n_t R} {A_s M_s : Matrix n_s n_s R}
    {U_t₁ U_tilde_t₁ : Matrix n_t n_t R} {U_s₁ U_tilde_s₁ : Matrix n_s n_s R} {Λ_s₁ : n_s → R}
    (hAs₁ : U_tilde_s₁ * A_s * U_s₁ = Matrix.diagonal Λ_s₁)
    (hMs₁ : U_tilde_s₁ * M_s * U_s₁ = 1)
    (hUt₁ : IsUnit U_t₁) (hUt_tilde₁ : IsUnit U_tilde_t₁)
    (hUs₁ : IsUnit U_s₁) (hUs_tilde₁ : IsUnit U_tilde_s₁)
    (hT₁ : IsUnit ((U_tilde_t₁ * A_t * U_t₁) ⊗ₖ 1 +
      (U_tilde_t₁ * M_t * U_t₁) ⊗ₖ Matrix.diagonal Λ_s₁))
    {U_t₂ U_tilde_t₂ : Matrix n_t n_t R} {U_s₂ U_tilde_s₂ : Matrix n_s n_s R} {Λ_s₂ : n_s → R}
    (hAs₂ : U_tilde_s₂ * A_s * U_s₂ = Matrix.diagonal Λ_s₂)
    (hMs₂ : U_tilde_s₂ * M_s * U_s₂ = 1)
    (hUt₂ : IsUnit U_t₂) (hUt_tilde₂ : IsUnit U_tilde_t₂)
    (hUs₂ : IsUnit U_s₂) (hUs_tilde₂ : IsUnit U_tilde_s₂)
    (hT₂ : IsUnit ((U_tilde_t₂ * A_t * U_t₂) ⊗ₖ 1 +
      (U_tilde_t₂ * M_t * U_t₂) ⊗ₖ Matrix.diagonal Λ_s₂))
    (f : n_t × n_s → R) :
    let T₁ := (U_tilde_t₁ * A_t * U_t₁) ⊗ₖ 1 +
      (U_tilde_t₁ * M_t * U_t₁) ⊗ₖ Matrix.diagonal Λ_s₁
    let T₂ := (U_tilde_t₂ * A_t * U_t₂) ⊗ₖ 1 +
      (U_tilde_t₂ * M_t * U_t₂) ⊗ₖ Matrix.diagonal Λ_s₂
    let u₁ := genericFastDiagSolve U_t₁ U_tilde_t₁ U_s₁ U_tilde_s₁ T₁ f
    let u₂ := genericFastDiagSolve U_t₂ U_tilde_t₂ U_s₂ U_tilde_s₂ T₂ f
    u₁ = u₂ ∧
      u₁ = (spaceTimeMatrix A_t M_t A_s M_s)⁻¹ *ᵥ f ∧
      u₂ = (spaceTimeMatrix A_t M_t A_s M_s)⁻¹ *ᵥ f := by
  intro T₁ T₂ u₁ u₂
  have h1 := (genericFastDiagSolve_spec (A_t := A_t) (M_t := M_t)
    hAs₁ hMs₁ hUt₁ hUt_tilde₁ hUs₁ hUs_tilde₁ hT₁ f).2
  have h2 := (genericFastDiagSolve_spec (A_t := A_t) (M_t := M_t)
    hAs₂ hMs₂ hUt₂ hUt_tilde₂ hUs₂ hUs_tilde₂ hT₂ f).2
  exact ⟨h1.trans h2.symm, h1, h2⟩

/-! ### Joint intended-domain instantiation on a concrete 2 × 2 Galerkin space-time system -/

/-- Concrete `2 × 2` Galerkin space-time instantiation on `Fin 1 ⊕ Unit` in time and `Fin 2` in
space: non-symmetric temporal stiffness `A_t = [[0, 1/2], [-1/2, 1/2]]`, non-diagonal SPD mass
`M_t = [[13/72, 5/72], [5/72, 13/72]]` with `M_t`-orthonormal `U_t = [[5/2, -1/2], [-1/2, 5/2]]`,
rank-2 modification `A_t = 0 + Fᵀ * G`, spatial pencil `(A_s, M_s)` with generalized eigenvalues
`(3/5, 3)`, exact agreement of the LR and LU space-time solvers, and left-preconditioning
equivalence. -/
theorem joint_inhabitation_example (f : (Fin 1 ⊕ Unit) × Fin 2 → ℝ) :
    let A_0 : Matrix (Fin 1) (Fin 1) ℝ := 0
    let a : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let alpha : ℝ := (1 / 2 : ℝ)
    let A_t : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.fromBlocks A_0 (Matrix.replicateCol Unit a) (-Matrix.replicateRow Unit a)
        (Matrix.of fun _ _ ↦ alpha)
    let M_t : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.of fun i j ↦ if i = j then (13 / 72 : ℝ) else (5 / 72 : ℝ)
    let U_t : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.of fun i j ↦ if i = j then (5 / 2 : ℝ) else (-1 / 2 : ℝ)
    let A_s : Matrix (Fin 2) (Fin 2) ℝ := !![6, -3; -3, 6]
    let M_s : Matrix (Fin 2) (Fin 2) ℝ := !![4, 1; 1, 4]
    let U_s : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    let U_tilde_s : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 10, 1 / 10; 1 / 6, -1 / 6]
    let Λ_s : Fin 2 → ℝ := ![3 / 5, 3]
    let T_LR := (U_tᵀ * A_t * U_t) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (U_tᵀ * M_t * U_t) ⊗ₖ Matrix.diagonal Λ_s
    let T_LU := ((1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ) * A_t * 1) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ) * M_t * 1) ⊗ₖ Matrix.diagonal Λ_s
    let A_st := spaceTimeMatrix A_t M_t A_s M_s
    let u_LR := genericFastDiagSolve U_t U_tᵀ U_s U_tilde_s T_LR f
    let u_LU := genericFastDiagSolve 1 1 U_s U_tilde_s T_LU f
    IsUnit A_st ∧
      u_LR = u_LU ∧
      u_LR = A_st⁻¹ *ᵥ f ∧
      ∀ u : (Fin 1 ⊕ Unit) × Fin 2 → ℝ,
        (A_st⁻¹ *ᵥ (A_st *ᵥ u) = A_st⁻¹ *ᵥ f ↔ A_st *ᵥ u = f) := by
  intro A_0 a alpha A_t M_t U_t A_s M_s U_s U_tilde_s Λ_s T_LR T_LU A_st u_LR u_LU
  have hAs : U_tilde_s * A_s * U_s = Matrix.diagonal Λ_s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U_tilde_s, A_s, U_s, Λ_s, Matrix.mul_apply]
  have hMs : U_tilde_s * M_s * U_s = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U_tilde_s, M_s, U_s, Matrix.mul_apply]
  have hUs_left : (U_tilde_s * M_s) * U_s = 1 := by
    simpa only [Matrix.mul_assoc] using hMs
  have hUs_right : U_tilde_s * (M_s * U_s) = 1 := by
    simpa only [Matrix.mul_assoc] using hMs
  have hUs : IsUnit U_s :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hUs_left)
  have hUs_tilde : IsUnit U_tilde_s :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hUs_right)
  have hMt_orth : U_tᵀ * M_t * U_t = 1 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [U_t, M_t, Matrix.mul_apply, Fintype.sum_sum_type] <;>
      norm_num
  have hUt_left : (U_tᵀ * M_t) * U_t = 1 := by
    simpa only [Matrix.mul_assoc] using hMt_orth
  have hUt : IsUnit U_t :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hUt_left)
  have hUt_tilde : IsUnit U_tᵀ :=
    (Matrix.isUnit_iff_isUnit_det U_tᵀ).mpr
      (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det U_t).mp hUt)
  have hA0_skew : A_0ᵀ = -A_0 := by
    ext r c
    dsimp only [A_0]
    simp
  obtain ⟨hFG, _⟩ := rankTwoTimeMod hA0_skew a alpha
  have hAt_split :
      A_t = (0 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ) +
        (rankTwoF a alpha)ᵀ * rankTwoG a := by
    rw [zero_add, hFG]
    ext r c
    dsimp only [A_t, A_0]
    fin_cases r <;> fin_cases c <;>
      simp [rankTwoR, a, alpha]
  have hLR_blocks : ∀ j : Fin 2, IsUnit (commutedTimeBlock U_t U_tᵀ A_t M_t (Λ_s j)) := by
    intro j
    have hblk := commutedTimeBlock_lowRank_eq (U_t := U_t) (Λ_t := fun _ ↦ (0 : ℝ))
      (F := rankTwoF a alpha) (G := rankTwoG a) (Λ_s j) hAt_split
      (by simp) (by simpa using hMt_orth)
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hblk
    rw [hblk]
    let D_lam : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.diagonal (fun _ ↦ (0 : ℝ)) + Λ_s j • 1
    have hD_eq : D_lam = Λ_s j • 1 := by
      simp [D_lam]
    have hlam_ne : Λ_s j ≠ 0 := by
      fin_cases j <;> norm_num [Λ_s]
    have hD_det : IsUnit D_lam.det := by
      rw [hD_eq, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
        Matrix.det_one, mul_one]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hlam_ne)
    have hD_inv : D_lam⁻¹ = (Λ_s j)⁻¹ • (1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hD_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hlam_ne, one_smul]
    have hD_unit : IsUnit D_lam := (Matrix.isUnit_iff_isUnit_det D_lam).mpr hD_det
    have hCap_unit :
        IsUnit ((1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) +
          rankTwoG a * U_t * D_lam⁻¹ * U_tᴴ * (rankTwoF a alpha)ᵀ) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      let Cinv : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
        if j = 0 then
          Matrix.fromBlocks (Matrix.of fun _ _ ↦ (37 / 377 : ℝ))
            (Matrix.of fun _ _ ↦ (-130 / 377 : ℝ))
            (Matrix.of fun _ _ ↦ (20 / 377 : ℝ))
            (Matrix.of fun _ _ ↦ (52 / 377 : ℝ))
        else
          Matrix.fromBlocks (Matrix.of fun _ _ ↦ (17 / 37 : ℝ))
            (Matrix.of fun _ _ ↦ (-26 / 37 : ℝ))
            (Matrix.of fun _ _ ↦ (4 / 37 : ℝ))
            (Matrix.of fun _ _ ↦ (20 / 37 : ℝ))
      refine Matrix.isUnit_det_of_right_inverse (B := Cinv) ?_
      ext r c
      rw [hD_inv]
      fin_cases r <;> fin_cases c <;> fin_cases j <;>
        simp [Cinv, rankTwoG, rankTwoF, U_t, Λ_s, a, alpha,
          Matrix.mul_apply, Fintype.sum_sum_type] <;>
        norm_num
    exact (lowRankTimeBlock_inv (U_t := U_t) hD_unit hCap_unit).1
  have hT_LR : IsUnit T_LR :=
    (inv_T_via_commuted_blockDiagonal U_t U_tᵀ A_t M_t Λ_s hLR_blocks).1
  have hLU_blocks :
      ∀ j : Fin 2,
        IsUnit (commutedTimeBlock (1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ) 1
          A_t M_t (Λ_s j)) := by
    intro j
    rw [Matrix.isUnit_iff_isUnit_det]
    let Binv : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      if j = 0 then
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (730 / 377 : ℝ))
          (Matrix.of fun _ _ ↦ (-650 / 377 : ℝ))
          (Matrix.of fun _ _ ↦ (550 / 377 : ℝ))
          (Matrix.of fun _ _ ↦ (130 / 377 : ℝ))
      else
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (50 / 37 : ℝ))
          (Matrix.of fun _ _ ↦ (-34 / 37 : ℝ))
          (Matrix.of fun _ _ ↦ (14 / 37 : ℝ))
          (Matrix.of fun _ _ ↦ (26 / 37 : ℝ))
    refine Matrix.isUnit_det_of_right_inverse (B := Binv) ?_
    ext r c
    dsimp only [A_t, M_t, A_0]
    fin_cases r <;> fin_cases c <;> fin_cases j <;>
      simp [Binv, commutedTimeBlock_apply, Λ_s, a, alpha,
        Matrix.mul_apply, Fintype.sum_sum_type] <;>
      norm_num
  have hT_LU : IsUnit T_LU :=
    (inv_T_via_commuted_blockDiagonal
      (1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ) 1 A_t M_t Λ_s hLU_blocks).1
  obtain ⟨hu_eq, hu_LR, _⟩ :=
    methods_mathematically_equivalent hAs hMs hUt hUt_tilde hUs hUs_tilde hT_LR
      hAs hMs isUnit_one isUnit_one hUs hUs_tilde hT_LU f
  have hfac := generic_kronecker_factorization (A_t := A_t) (M_t := M_t)
    hAs hMs hUt hUt_tilde hUs hUs_tilde
  have hAst_unit : IsUnit A_st := by
    change IsUnit (spaceTimeMatrix A_t M_t A_s M_s)
    rw [hfac]
    exact ((Matrix.isUnit_nonsing_inv_iff).mpr (isUnit_kronecker hUt_tilde hUs_tilde)).mul
      hT_LR |>.mul ((Matrix.isUnit_nonsing_inv_iff).mpr (isUnit_kronecker hUt hUs))
  exact ⟨hAst_unit, hu_eq, hu_LR, fun u ↦ leftPreconditioned_iff hAst_unit u f⟩

end Papers.arxiv_2403_07875
