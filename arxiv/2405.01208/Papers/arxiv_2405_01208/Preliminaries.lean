module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   Abhishek Pathapati, "On generators of $k$-PSD closures of the positive semidefinite cone",
   arXiv:2405.01208, https://arxiv.org/abs/2405.01208. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01208.Defs
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
public import TauCeti.LinearAlgebra.Matrix.PosSemidef
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.SchurComplement

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Preliminary Matrix, Determinant, Adjugate, and Combinatorial Lemmas

This module formalizes Section 3 (`\label{sec:preliminaries}`, Lemmas 2–6) of Bhardwaj,
Narayanan, and Pathapati (`arXiv:2405.01208`) together with positive-semidefinite rank-one
decomposition and principal-minor positivity criteria:

1. **Matrix Determinant Lemma (Lemma 2)**: `det_add_vecMulVec`,
   `det_add_smul_vecMulVec_self`, and `det_sub_smul_vecMulVec_self`.
2. **Principal Submatrix Rank Monotonicity (Lemma 3)**:
   `principalSubmatrix_rank_le`.
3. **Symmetric Bordered Determinant Expansion (Lemma 4)**:
   `det_eq_mul_det_compl_sub_dotProduct_adjugate`.
4. **Rank-One Adjugate of Corank-One Symmetric/PSD Matrices (Lemma 5)**:
   `rank_adjugate_eq_one_of_rank_eq_pred`, `exists_vecMulVec_eq_adjugate_of_posSemidef`, and
   `adjugate_posSemidef_of_posSemidef`.
5. **Intersection of Distinct `(n - 1)`-Subsets (Lemma 6)**:
   `inter_compl_singleton_nonempty` (including the missing cardinality bound `ℱ.card < n`).
6. **PSD Rank-One Extremality and Minor Positivity**: `posSemidef_rank_one_add_eq_smul` and
   `posSemidef_of_proper_principalSubmatrix_posSemidef_of_det_nonneg`.

## Main declarations

* `Papers.arxiv_2405_01208.det_add_vecMulVec`
* `Papers.arxiv_2405_01208.principalSubmatrix_rank_le`
* `Papers.arxiv_2405_01208.det_eq_mul_det_compl_sub_dotProduct_adjugate`
* `Papers.arxiv_2405_01208.rank_adjugate_eq_one_of_rank_eq_pred`
* `Papers.arxiv_2405_01208.exists_vecMulVec_eq_adjugate_of_posSemidef`
* `Papers.arxiv_2405_01208.adjugate_posSemidef_of_posSemidef`
* `Papers.arxiv_2405_01208.inter_compl_singleton_nonempty`
* `Papers.arxiv_2405_01208.posSemidef_rank_one_add_eq_smul`
* `Papers.arxiv_2405_01208.posSemidef_of_proper_principalSubmatrix_posSemidef_of_det_nonneg`

## Source correspondence

* `main.tex` (`arXiv:2405.01208`):
  - Lemma 2 (`\label{lem:2}`, lines 234–236) -> `det_add_vecMulVec`
  - Lemma 3 (`\label{lem:3}`, lines 237–239) -> `principalSubmatrix_rank_le`
  - Lemma 4 (`\label{lem:4}`, lines 265–304) -> `det_eq_mul_det_compl_sub_dotProduct_adjugate`
  - Lemma 5 (`\label{lem:5}`, lines 305–307) -> `rank_adjugate_eq_one_of_rank_eq_pred`,
    `exists_vecMulVec_eq_adjugate_of_posSemidef`
  - Lemma 6 (`\label{lem:6}`, lines 308–315) -> `inter_compl_singleton_nonempty`

## Formalization Notes

* Lemma 6 (`\label{lem:6}`, lines 308–312) omits the cardinality bound `k ≤ n - 1` (`ℱ.card < n`),
  which is used in its proof (line 314) and supplied at its sole call site (line 549); see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2405_01208

open Matrix Finset Polynomial

/-! ### 1. Matrix Determinant Lemma (Lemma 2) -/

private lemma det_submatrix_equiv_eq_zero_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e₁ e₂ : m ≃ n) (A : Matrix n n ℝ) :
    Matrix.det (A.submatrix e₁ e₂) = 0 ↔ A.det = 0 := by
  have hee : e₂ = e₁.trans (e₁.symm.trans e₂) := by ext; simp
  rw [hee]
  change Matrix.det ((A.submatrix id (e₁.symm.trans e₂)).submatrix e₁ e₁) = 0 ↔ A.det = 0
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  simp

private theorem det_add_vecMulVec_of_isUnit {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M : Matrix n n K} (hM : IsUnit M) (u v : n → K) :
    (M + Matrix.vecMulVec u v).det =
      M.det + (Matrix.adjugate M * Matrix.vecMulVec u v).trace := by
  have hadj : M.adjugate = M.det • M⁻¹ :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one
      (Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM))
  rw [Matrix.vecMulVec_eq Unit u v,
    Matrix.det_add_replicateCol_mul_replicateRow ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.det_unique (1 + Matrix.replicateRow Unit v * M⁻¹ * Matrix.replicateCol Unit u)]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, mul_add, mul_one]
  congr 1
  rw [← Matrix.vecMulVec_eq Unit u v, hadj]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Matrix Determinant Lemma (Lemma 2)**: for any square real matrix `M` and vectors `u, v`,
`det (M + u vᵀ) = det M + tr (adj M · u vᵀ)`. -/
theorem det_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u v : n → ℝ) :
    (M + Matrix.vecMulVec u v).det =
      M.det + (Matrix.adjugate M * Matrix.vecMulVec u v).trace := by
  let MX : Matrix n n ℝ[X] := M.map Polynomial.C + (Polynomial.X : ℝ[X]) • (1 : Matrix n n ℝ[X])
  let uX : n → ℝ[X] := fun i ↦ Polynomial.C (u i)
  let vX : n → ℝ[X] := fun i ↦ Polynomial.C (v i)
  have hmonic : MX.det.Monic := by
    have hchar : MX = Matrix.scalar n (Polynomial.X : ℝ[X]) - (-M).map Polynomial.C := by
      ext i j
      simp [MX, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, sub_eq_add_neg,
        add_comm]
    rw [hchar]
    exact Matrix.charpoly_monic (-M)
  let K := FractionRing ℝ[X]
  let alg : ℝ[X] →+* K := algebraMap ℝ[X] K
  have hunit : IsUnit (MX.map alg) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      isUnit_iff_ne_zero]
    exact map_ne_zero_of_mem_nonZeroDivisors alg (IsFractionRing.injective ℝ[X] K)
      hmonic.mem_nonZeroDivisors
  have hK := det_add_vecMulVec_of_isUnit hunit (fun i ↦ alg (uX i)) (fun i ↦ alg (vX i))
  have hpoly : (MX + Matrix.vecMulVec uX vX).det =
      MX.det + (Matrix.adjugate MX * Matrix.vecMulVec uX vX).trace := by
    apply IsFractionRing.injective ℝ[X] K
    have h1 : alg (MX + Matrix.vecMulVec uX vX).det =
        ((MX.map alg) + Matrix.vecMulVec (fun i ↦ alg (uX i)) (fun i ↦ alg (vX i))).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.vecMulVec_apply]
    have h2 : alg (MX.det + (Matrix.adjugate MX * Matrix.vecMulVec uX vX).trace) =
        (MX.map alg).det +
          (Matrix.adjugate (MX.map alg) *
            Matrix.vecMulVec (fun i ↦ alg (uX i)) (fun i ↦ alg (vX i))).trace := by
      rw [map_add, RingHom.map_det]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul,
        Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hadj_ik : alg (MX.adjugate i k) = (alg.mapMatrix MX).adjugate i k :=
        congrFun (congrFun (RingHom.map_adjugate alg MX) i) k
      rw [hadj_ik]
      rfl
    rw [h1, h2]
    exact hK
  let c0 : ℝ[X] →+* ℝ := Polynomial.constantCoeff
  have hev := congrArg c0 hpoly
  have hMX0 : MX.map c0 = M := by
    ext i j
    simp [MX, c0]
  have hlhs : c0 (MX + Matrix.vecMulVec uX vX).det = (M + Matrix.vecMulVec u v).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [MX, uX, vX, c0, Matrix.vecMulVec_apply]
  have hrhs : c0 (MX.det + (Matrix.adjugate MX * Matrix.vecMulVec uX vX).trace) =
      M.det + (Matrix.adjugate M * Matrix.vecMulVec u v).trace := by
    rw [map_add, RingHom.map_det]
    congr 1
    · rw [RingHom.mapMatrix_apply, hMX0]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul,
        uX, vX, Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hadj_ik : c0 (MX.adjugate i k) = (c0.mapMatrix MX).adjugate i k :=
        congrFun (congrFun (RingHom.map_adjugate c0 MX) i) k
      rw [hadj_ik, RingHom.mapMatrix_apply, hMX0]
      simp [c0]
  rw [hlhs, hrhs] at hev
  exact hev

/-- Symmetric rank-one additive form of the Matrix Determinant Lemma:
`det (M + r · u uᵀ) = det M + r · uᵀ (adj M) u`. -/
theorem det_add_smul_vecMulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (r : ℝ) (u : n → ℝ) :
    (M + r • Matrix.vecMulVec u u).det =
      M.det + r * (u ⬝ᵥ (Matrix.adjugate M *ᵥ u)) := by
  have hsmul : r • Matrix.vecMulVec u u = Matrix.vecMulVec (r • u) u := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hsmul, det_add_vecMulVec]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetric rank-one subtractive form of the Matrix Determinant Lemma:
`det (M - r · u uᵀ) = det M - r · uᵀ (adj M) u`. -/
theorem det_sub_smul_vecMulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (r : ℝ) (u : n → ℝ) :
    (M - r • Matrix.vecMulVec u u).det =
      M.det - r * (u ⬝ᵥ (Matrix.adjugate M *ᵥ u)) := by
  rw [sub_eq_add_neg, ← neg_smul, det_add_smul_vecMulVec_self, neg_mul, ← sub_eq_add_neg]

/-! ### 2. Principal Submatrix Rank Monotonicity (Lemma 3) -/

/-- **Rank monotonicity for principal submatrices (Lemma 3)**: the rank of any principal
submatrix `principalSubmatrix M s` is at most `M.rank`. -/
theorem principalSubmatrix_rank_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    (principalSubmatrix M s).rank ≤ M.rank :=
  Matrix.rank_submatrix_le M (Subtype.val : s → Fin n) Subtype.val

/-! ### 3. Symmetric Bordered Determinant Expansion (Lemma 4) -/

private theorem det_eq_mul_det_sub_dotProduct_adjugate_of_isUnit {n K : Type*} [Fintype n]
    [DecidableEq n] [Field K] {A : Matrix n n K} (hA : A.IsSymm) (i : n)
    (hB : IsUnit (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K)) :
    A.det = A i i * (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K).det -
      (fun a : {a // a ≠ i} ↦ A i a) ⬝ᵥ
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K).adjugate *ᵥ
          fun b : {a // a ≠ i} ↦ A i b) := by
  set B : Matrix {a // a ≠ i} {a // a ≠ i} K := A.submatrix (↑) (↑)
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  let : Invertible B := invertibleOfIsUnitDet B hBdet
  let e := Equiv.sumCompl (· = i)
  have hblk : A.submatrix e e =
      Matrix.fromBlocks (A.submatrix (↑) (↑)) (A.submatrix (↑) (↑)) (A.submatrix (↑) (↑)) B := by
    ext (x | x) (y | y) <;> rfl
  have hdet : A.det = B.det *
      (A i i - (fun a : {a // a ≠ i} ↦ A i a) ⬝ᵥ (B⁻¹ *ᵥ fun b ↦ A b i)) := by
    rw [← Matrix.det_submatrix_equiv_self e A, hblk, Matrix.det_fromBlocks₂₂,
      Matrix.det_unique (_ : Matrix {a // a = i} {a // a = i} K),
      show (default : {a // a = i}) = ⟨i, rfl⟩ from Subsingleton.elim _ _]
    congr 1
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, invOf_eq_nonsing_inv, Matrix.mul_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hadj : B.adjugate = B.det • B⁻¹ :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv B hBdet)
  have hcol : (fun b : {a // a ≠ i} ↦ A b i) = fun b : {a // a ≠ i} ↦ A i b :=
    funext fun b ↦ by
      conv_lhs => rw [← hA]
      rfl
  rw [hdet, hcol, mul_sub, mul_comm B.det (A i i), hadj, Matrix.smul_mulVec]
  congr 1
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- **Symmetric bordered determinant expansion (Lemma 4)**: for a symmetric matrix `M` and any
index `i : Fin n`, with `J = {i}ᶜ`,
`det M = M i i · det (M_J) - m_iᵀ · adj(M_J) · m_i`. -/
theorem det_eq_mul_det_compl_sub_dotProduct_adjugate {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (i : Fin n) :
    M.det =
      M i i * (principalSubmatrix M ({i}ᶜ : Finset (Fin n))).det -
        (fun j : ({i}ᶜ : Finset (Fin n)) ↦ M i j.1) ⬝ᵥ
          (Matrix.adjugate (principalSubmatrix M ({i}ᶜ : Finset (Fin n))) *ᵥ
            fun j : ({i}ᶜ : Finset (Fin n)) ↦ M i j.1) := by
  let MX : Matrix (Fin n) (Fin n) ℝ[X] :=
    M.map Polynomial.C + Matrix.of fun p q : Fin n ↦ if p = q ∧ p ≠ i then Polynomial.X else 0
  have hMX_symm : MX.IsSymm := by
    ext p q
    simp only [MX, Matrix.transpose_apply, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply]
    have hMpq : M q p = M p q := by
      conv_lhs => rw [← hM]
      rfl
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq, hMpq]
  let BX : Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} ℝ[X] := MX.submatrix (↑) (↑)
  have hBX_eq : BX =
      Matrix.scalar {a : Fin n // a ≠ i} Polynomial.X -
        (-(M.submatrix (↑) (↑) : Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} ℝ)).map
          Polynomial.C := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [BX, MX, a.2, sub_eq_add_neg, add_comm]
    · have hab' : (a : Fin n) ≠ (b : Fin n) := Subtype.coe_ne_coe.mpr hab
      simp [BX, MX, hab, hab', sub_eq_add_neg]
  have hBX_monic : BX.det.Monic := by
    rw [hBX_eq]
    exact Matrix.charpoly_monic _
  let K := FractionRing ℝ[X]
  let alg : ℝ[X] →+* K := algebraMap ℝ[X] K
  have hunit : IsUnit ((MX.map alg).submatrix (↑) (↑) :
      Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} K) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet_eq : ((MX.map alg).submatrix (↑) (↑) :
        Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} K).det = alg BX.det := by
      rw [RingHom.map_det]
      rfl
    rw [hdet_eq, isUnit_iff_ne_zero]
    exact map_ne_zero_of_mem_nonZeroDivisors alg (IsFractionRing.injective ℝ[X] K)
      hBX_monic.mem_nonZeroDivisors
  have hsymmK : (MX.map alg).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    have hpq : MX q p = MX p q := by
      conv_lhs => rw [← hMX_symm]
      rfl
    exact congrArg alg hpq
  have hK := det_eq_mul_det_sub_dotProduct_adjugate_of_isUnit hsymmK i hunit
  have hpoly : MX.det =
      MX i i * BX.det -
        (fun a : {a // a ≠ i} ↦ MX i a) ⬝ᵥ (BX.adjugate *ᵥ fun b : {a // a ≠ i} ↦ MX i b) := by
    apply IsFractionRing.injective ℝ[X] K
    have hlhs : alg MX.det = (MX.map alg).det := by rw [RingHom.map_det]; rfl
    have hrhs : alg (MX i i * BX.det -
        (fun a : {a // a ≠ i} ↦ MX i a) ⬝ᵥ (BX.adjugate *ᵥ fun b : {a // a ≠ i} ↦ MX i b)) =
        (MX.map alg) i i * ((MX.map alg).submatrix (↑) (↑) :
          Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} K).det -
          (fun a : {a // a ≠ i} ↦ (MX.map alg) i a) ⬝ᵥ
            (((MX.map alg).submatrix (↑) (↑) :
              Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} K).adjugate *ᵥ
              fun b : {a // a ≠ i} ↦ (MX.map alg) i b) := by
      rw [map_sub, map_mul, RingHom.map_det]
      congr 2
      · simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hadj_ab : alg (BX.adjugate a b) =
            ((MX.map alg).submatrix (↑) (↑) :
              Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} K).adjugate a b :=
          congrFun (congrFun (RingHom.map_adjugate alg BX) a) b
        rw [hadj_ab]
        simp
    rw [hlhs, hrhs]
    exact hK
  let c0 : ℝ[X] →+* ℝ := Polynomial.constantCoeff
  have hev := congrArg c0 hpoly
  have hMX0 : MX.map c0 = M := by
    ext p q
    simp only [MX, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, c0, map_add]
    split_ifs <;> simp
  have hBX0 : BX.map c0 = M.submatrix (↑) (↑) := by
    ext a b
    simp only [BX, MX, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.of_apply, c0, map_add]
    split_ifs <;> simp
  have hev_eq : M.det =
      M i i * (M.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℝ).det -
        (fun a : {a // a ≠ i} ↦ M i a) ⬝ᵥ
          ((M.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℝ).adjugate *ᵥ
            fun b : {a // a ≠ i} ↦ M i b) := by
    have hlhs : c0 MX.det = M.det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hMX0]
    have hrhs : c0
        (MX i i * BX.det -
          (fun a : {a // a ≠ i} ↦ MX i a) ⬝ᵥ (BX.adjugate *ᵥ fun b : {a // a ≠ i} ↦ MX i b)) =
        M i i * (M.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℝ).det -
          (fun a : {a // a ≠ i} ↦ M i a) ⬝ᵥ
            ((M.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℝ).adjugate *ᵥ
              fun b : {a // a ≠ i} ↦ M i b) := by
      rw [map_sub, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hBX0]
      have hii : c0 (MX i i) = M i i := by simp [MX, c0]
      rw [hii]
      congr 1
      simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hadj_ab : c0 (BX.adjugate a b) =
          (M.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℝ).adjugate a b := by
        rw [← hBX0]
        exact congrFun (congrFun (RingHom.map_adjugate c0 BX) a) b
      have hia : c0 (MX i a) = M i a := by
        simp [MX, c0, Ne.symm a.2]
      have hib : c0 (MX i b) = M i b := by
        simp [MX, c0, Ne.symm b.2]
      rw [hadj_ab, hia, hib]
    rw [hlhs, hrhs] at hev
    exact hev
  let σ : ({i}ᶜ : Finset (Fin n)) ≃ {a : Fin n // a ≠ i} :=
    Equiv.subtypeEquivRight fun a ↦ by simp
  have hsub_det : (principalSubmatrix M ({i}ᶜ : Finset (Fin n))).det =
      (M.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℝ).det := by
    rw [← Matrix.det_submatrix_equiv_self σ]
    rfl
  have hsub_adj : (Matrix.adjugate (principalSubmatrix M ({i}ᶜ : Finset (Fin n)))).submatrix
      σ.symm σ.symm =
      (M.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℝ).adjugate := by
    rw [← Matrix.adjugate_submatrix_equiv_self σ.symm]
    rfl
  rw [hev_eq, hsub_det, ← hsub_adj]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [σ]

/-! ### 4. Adjugate of Corank-One and PSD Matrices (Lemma 5) -/

private lemma adjugate_apply_ne_zero_of_submatrix_det_ne_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (ei : Fin (n - 1) ≃ {a : Fin n // a ≠ i}) (ej : Fin (n - 1) ≃ {b : Fin n // b ≠ j})
    (hdet : (M.submatrix (fun a : Fin (n - 1) ↦ (ei a).1)
      (fun b : Fin (n - 1) ↦ (ej b).1)).det ≠ 0) :
    Matrix.adjugate M j i ≠ 0 := by
  let ei1 : Fin 1 ≃ {a : Fin n // a = i} :=
    ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ 0, fun x ↦ by fin_cases x; rfl, fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm⟩
  let ej1 : Fin 1 ≃ {b : Fin n // b = j} :=
    ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ 0, fun x ↦ by fin_cases x; rfl, fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm⟩
  let er : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
    (Equiv.sumCongr ei1 ei).trans (Equiv.sumCompl (· = i))
  let ec : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
    (Equiv.sumCongr ej1 ej).trans (Equiv.sumCompl (· = j))
  have hblk : (M.updateRow i (Pi.single j 1)).submatrix er ec =
      Matrix.fromBlocks
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        ((M.updateRow i (Pi.single j 1)).submatrix
          (fun a : Fin (n - 1) ↦ (ei a).1) (fun b : Fin 1 ↦ ec (Sum.inl b)))
        (M.submatrix (fun a : Fin (n - 1) ↦ (ei a).1) (fun b : Fin (n - 1) ↦ (ej b).1)) := by
    ext (a | a) (b | b)
    · fin_cases a; fin_cases b
      simp [er, ec, ei1, ej1, Matrix.updateRow_apply]
    · fin_cases a
      simp [er, ec, ei1, ej1, Matrix.updateRow_apply, (ej b).2]
    · fin_cases b
      simp [er, ec, ei1, ej1, Matrix.updateRow_apply, (ei a).2]
    · simp [er, ec, ei1, ej1, Matrix.updateRow_apply, (ei a).2]
  have hdet_upd : (M.updateRow i (Pi.single j 1)).det ≠ 0 := by
    intro h0
    have h0' : ((M.updateRow i (Pi.single j 1)).submatrix er ec).det = 0 :=
      (det_submatrix_equiv_eq_zero_iff er ec (M.updateRow i (Pi.single j 1))).mpr h0
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h0'
    exact hdet h0'
  rwa [Matrix.adjugate_apply]

/-- **Rank-one adjugate lemma (Lemma 5, Part 1)**: if a symmetric `n × n` real matrix `M`
(`1 ≤ n`) has rank `n - 1`, then `Matrix.adjugate M` has rank `1`. -/
theorem rank_adjugate_eq_one_of_rank_eq_pred {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hrank : M.rank = n - 1) :
    (Matrix.adjugate M).rank = 1 := by
  have _ := hM
  refine le_antisymm ?_ ?_
  · have hdet0 : M.det = 0 := by
      by_contra hdet
      have hfull := Matrix.rank_of_det_ne_zero hdet
      rw [Fintype.card_fin] at hfull
      omega
    have hmul : M * Matrix.adjugate M = 0 := by
      rw [Matrix.mul_adjugate, hdet0, zero_smul]
    have hle : LinearMap.range (Matrix.adjugate M).mulVecLin ≤ LinearMap.ker M.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
    have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
      have h := M.mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hrank] at h
      omega
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hle).trans_eq hker
  · obtain ⟨r, c, hrc⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
      (by omega : n - 1 ≤ M.rank)
    have hrcard : (Finset.univ.image r).card = n - 1 := by
      rw [Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
    have hccard : (Finset.univ.image c).card = n - 1 := by
      rw [Finset.card_image_of_injective _ c.injective, Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_compl, hrcard, Fintype.card_fin]; omega :
        (Finset.univ.image r)ᶜ.card = 1)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_compl, hccard, Fintype.card_fin]; omega :
        (Finset.univ.image c)ᶜ.card = 1)
    have hr_mem : ∀ x : Fin (n - 1), r x ≠ i := fun x hxi ↦ by
      have h1 : r x ∈ (Finset.univ.image r)ᶜ := by rw [hi]; exact Finset.mem_singleton.mpr hxi
      exact Finset.mem_compl.mp h1 (Finset.mem_image_of_mem r (Finset.mem_univ x))
    have hc_mem : ∀ y : Fin (n - 1), c y ≠ j := fun y hyj ↦ by
      have h1 : c y ∈ (Finset.univ.image c)ᶜ := by rw [hj]; exact Finset.mem_singleton.mpr hyj
      exact Finset.mem_compl.mp h1 (Finset.mem_image_of_mem c (Finset.mem_univ y))
    let fr : Fin (n - 1) → {a : Fin n // a ≠ i} := fun x ↦ ⟨r x, hr_mem x⟩
    let fc : Fin (n - 1) → {b : Fin n // b ≠ j} := fun y ↦ ⟨c y, hc_mem y⟩
    have hfr_inj : Function.Injective fr := fun x₁ x₂ h ↦
      r.injective (congrArg Subtype.val h)
    have hfc_inj : Function.Injective fc := fun y₁ y₂ h ↦
      c.injective (congrArg Subtype.val h)
    have hcard_i : Fintype.card {a : Fin n // a ≠ i} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcard_j : Fintype.card {b : Fin n // b ≠ j} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    let er : Fin (n - 1) ≃ {a : Fin n // a ≠ i} :=
      Equiv.ofBijective fr ((Fintype.bijective_iff_injective_and_card fr).mpr
        ⟨hfr_inj, by rw [Fintype.card_fin, hcard_i]⟩)
    let ec : Fin (n - 1) ≃ {b : Fin n // b ≠ j} :=
      Equiv.ofBijective fc ((Fintype.bijective_iff_injective_and_card fc).mpr
        ⟨hfc_inj, by rw [Fintype.card_fin, hcard_j]⟩)
    have hadj_ne := adjugate_apply_ne_zero_of_submatrix_det_ne_zero M i j er ec hrc
    refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ?_
    refine ⟨⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩,
      ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
    rw [Matrix.det_unique]
    exact hadj_ne

/-- **Positive-semidefinite rank-one adjugate factorization (Lemma 5, Part 2)**: if `M` (`1 ≤ n`)
is positive semidefinite of rank `n - 1`, then `Matrix.adjugate M = Matrix.vecMulVec u u` for some
nonzero null vector `u` of `M`, and in particular `(Matrix.adjugate M).PosSemidef`. -/
theorem exists_vecMulVec_eq_adjugate_of_posSemidef {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hrank : M.rank = n - 1) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ Matrix.adjugate M = Matrix.vecMulVec u u ∧ M *ᵥ u = 0 := by
  have hsymmM : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hsymmAdj : (Matrix.adjugate M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hsymmM]
  have hadj_rank : (Matrix.adjugate M).rank = 1 :=
    rank_adjugate_eq_one_of_rank_eq_pred hn hsymmM hrank
  obtain ⟨b⟩ := Module.finBasisOfFinrankEq ℝ (LinearMap.range (Matrix.adjugate M).mulVecLin)
    hadj_rank
  let z : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  let e0 : Fin 1 →₀ ℝ := Finsupp.single z (1 : ℝ)
  let w : Fin n → ℝ := (b.symm e0).1
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 : b.symm e0 = 0 := Subtype.ext h0
    have h2 : e0 = 0 := by
      simpa using congrArg b h1
    exact (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa [e0] using congrArg (fun f : Fin 1 →₀ ℝ ↦ f z) h2)
  have hcol_span : ∀ j : Fin n, ∃ α : ℝ, (Matrix.adjugate M).col j = α • w := by
    intro j
    have hmem : (Matrix.adjugate M).col j ∈ LinearMap.range (Matrix.adjugate M).mulVecLin :=
      ⟨Pi.single j 1, by ext k; simp⟩
    let y : LinearMap.range (Matrix.adjugate M).mulVecLin := ⟨(Matrix.adjugate M).col j, hmem⟩
    have hy_eq : b y = (b y z) • e0 := by
      refine Finsupp.ext fun a ↦ ?_
      fin_cases a
      simp [z, e0]
    have hy_symm : y = (b y z) • b.symm e0 := by
      rw [← LinearEquiv.map_smul, ← hy_eq, LinearEquiv.symm_apply_apply]
    refine ⟨b y z, ?_⟩
    simpa [y, w] using congrArg Subtype.val hy_symm
  choose α hα using hcol_span
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, w i₀ ≠ 0 := Function.ne_iff.mp hw_ne
  let c : ℝ := α i₀ / w i₀
  have hα_eq : ∀ j : Fin n, α j = c * w j := by
    intro j
    have hsym := congrFun (congrFun hsymmAdj j) i₀
    simp only [Matrix.transpose_apply] at hsym
    have hj : (Matrix.adjugate M) i₀ j = α j * w i₀ := by
      have := congrFun (hα j) i₀
      simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using this
    have hi : (Matrix.adjugate M) j i₀ = α i₀ * w j := by
      have := congrFun (hα i₀) j
      simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hi, hj] at hsym
    rw [(eq_div_iff hi₀).mpr hsym]
    simp only [c]
    ring
  have hadj_eq : Matrix.adjugate M = c • Matrix.vecMulVec w w := by
    ext p q
    have hpq := congrFun (hα q) p
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hα_eq q] at hpq
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hpq]
    ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hadj0 : Matrix.adjugate M = 0 := by rw [hadj_eq, hc0, zero_smul]
    rw [hadj0, Matrix.rank_zero] at hadj_rank
    omega
  have hdiag_nonneg : 0 ≤ (Matrix.adjugate M) i₀ i₀ := by
    rw [Matrix.adjugate_apply]
    let e := Equiv.sumCompl (· = i₀)
    have hblk : (M.updateRow i₀ (Pi.single i₀ 1)).submatrix e e =
        Matrix.fromBlocks (1 : Matrix {a // a = i₀} {b // b = i₀} ℝ) 0
          ((M.updateRow i₀ (Pi.single i₀ 1)).submatrix (↑) (↑))
          (M.submatrix (Subtype.val : {a : Fin n // a ≠ i₀} → Fin n)
            (Subtype.val : {b : Fin n // b ≠ i₀} → Fin n)) := by
      ext (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
      · subst hx; subst hy; simp [e, Matrix.updateRow_apply]
      · subst hx; simp [e, Matrix.updateRow_apply, hy]
      · subst hy; simp [e, Matrix.updateRow_apply, hx]
      · simp [e, Matrix.updateRow_apply, hx]
    rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact (hM.submatrix Subtype.val).det_nonneg
  rw [hadj_eq, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hdiag_nonneg
  have hc_pos : 0 < c := by
    have hsq : 0 < w i₀ * w i₀ := mul_self_pos.mpr hi₀
    have hc_nonneg : 0 ≤ c := nonneg_of_mul_nonneg_left hdiag_nonneg hsq
    exact lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne)
  let u : Fin n → ℝ := Real.sqrt c • w
  have hu_ne : u ≠ 0 := smul_ne_zero (Real.sqrt_ne_zero'.mpr hc_pos) hw_ne
  have hu_outer : Matrix.adjugate M = Matrix.vecMulVec u u := by
    rw [hadj_eq]
    ext p q
    simp only [u, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc c * (w p * w q) = (Real.sqrt c * Real.sqrt c) * (w p * w q) := by
          rw [Real.mul_self_sqrt hc_pos.le]
      _ = Real.sqrt c * w p * (Real.sqrt c * w q) := by ring
  refine ⟨u, hu_ne, hu_outer, ?_⟩
  have hdet0 : M.det = 0 := by
    by_contra hdet
    have hfull := Matrix.rank_of_det_ne_zero hdet
    rw [Fintype.card_fin] at hfull
    omega
  have hmul0 : (M * Matrix.adjugate M) *ᵥ u = 0 := by
    rw [Matrix.mul_adjugate, hdet0, zero_smul, Matrix.zero_mulVec]
  rw [hu_outer, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    Matrix.mulVec_smul] at hmul0
  have hdot_pos : 0 < u ⬝ᵥ u := dotProduct_self_star_pos_iff.mpr hu_ne
  exact (smul_eq_zero.mp hmul0).resolve_left hdot_pos.ne'

/-- For every positive semidefinite matrix `M : Matrix (Fin n) (Fin n) ℝ`, `Matrix.adjugate M`
is positive semidefinite. -/
theorem adjugate_posSemidef_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : (Matrix.adjugate M).PosSemidef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨by ext i; exact Fin.elim0 i, fun x ↦ ?_⟩
    simp
  have hle : M.rank ≤ n := by
    simpa using M.rank_le_card_width
  rcases lt_or_eq_of_le hle with hlt | heq
  · rcases lt_or_eq_of_le (Nat.le_pred_of_lt hlt) with hlt2 | hpred
    · have hadj0 : Matrix.adjugate M = 0 := by
        ext j i
        rw [Matrix.adjugate_apply]
        have hcard_i : Fintype.card {a : Fin n // a ≠ i} = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        have hcard_j : Fintype.card {b : Fin n // b ≠ j} = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        let ei : Fin (n - 1) ≃ {a : Fin n // a ≠ i} :=
          (Fintype.equivFinOfCardEq hcard_i).symm
        let ej : Fin (n - 1) ≃ {b : Fin n // b ≠ j} :=
          (Fintype.equivFinOfCardEq hcard_j).symm
        let ei1 : Fin 1 ≃ {a : Fin n // a = i} :=
          ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ 0, fun x ↦ by fin_cases x; rfl,
            fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm⟩
        let ej1 : Fin 1 ≃ {b : Fin n // b = j} :=
          ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ 0, fun x ↦ by fin_cases x; rfl,
            fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm⟩
        let er : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
          (Equiv.sumCongr ei1 ei).trans (Equiv.sumCompl (· = i))
        let ec : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
          (Equiv.sumCongr ej1 ej).trans (Equiv.sumCompl (· = j))
        have hblk : (M.updateRow i (Pi.single j 1)).submatrix er ec =
            Matrix.fromBlocks
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
              ((M.updateRow i (Pi.single j 1)).submatrix
                (fun a : Fin (n - 1) ↦ (ei a).1) (fun b : Fin 1 ↦ ec (Sum.inl b)))
              (M.submatrix (fun a : Fin (n - 1) ↦ (ei a).1) (fun b : Fin (n - 1) ↦ (ej b).1)) := by
          ext (a | a) (b | b)
          · fin_cases a; fin_cases b; simp [er, ec, ei1, ej1, Matrix.updateRow_apply]
          · fin_cases a; simp [er, ec, ei1, ej1, Matrix.updateRow_apply, (ej b).2]
          · fin_cases b; simp [er, ec, ei1, ej1, Matrix.updateRow_apply, (ei a).2]
          · simp [er, ec, ei1, ej1, Matrix.updateRow_apply, (ei a).2]
        have h0' : ((M.updateRow i (Pi.single j 1)).submatrix er ec).det = 0 := by
          rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
          have hall := Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp (Nat.le_pred_of_lt hlt2)
          have hpred_eq : n.pred.pred + 1 = n - 1 := by
            cases n with
            | zero => simp at hn
            | succ m =>
              cases m with
              | zero => simp at hlt2
              | succ k => simp
          let ei' : Fin (n.pred.pred + 1) ↪ Fin n :=
            ⟨fun a ↦ (ei (Fin.cast hpred_eq a)).1, fun a b h ↦
              Fin.cast_injective hpred_eq (ei.injective (Subtype.ext h))⟩
          let ej' : Fin (n.pred.pred + 1) ↪ Fin n :=
            ⟨fun b ↦ (ej (Fin.cast hpred_eq b)).1, fun a b h ↦
              Fin.cast_injective hpred_eq (ej.injective (Subtype.ext h))⟩
          have hdet_cast := hall ei' ej'
          have hsub_eq : M.submatrix ei' ej' =
              (M.submatrix (fun a ↦ (ei a).1) (fun b ↦ (ej b).1)).submatrix
                (finCongr hpred_eq) (finCongr hpred_eq) := rfl
          rw [hsub_eq, Matrix.det_submatrix_equiv_self] at hdet_cast
          exact hdet_cast
        exact (det_submatrix_equiv_eq_zero_iff er ec _).mp h0'
      rw [hadj0]
      exact Matrix.PosSemidef.zero
    · obtain ⟨u, _, hu_outer, _⟩ := exists_vecMulVec_eq_adjugate_of_posSemidef hn hM hpred
      rw [hu_outer]
      exact show Matrix.PosSemidef (fun a b ↦ u a * u b) from TauCeti.posSemidef_rankOne u
  · have hdet_ne : M.det ≠ 0 := by
      obtain ⟨r, c, hrc⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_of_eq heq.symm)
      let er : Fin n ≃ Fin n :=
        Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, rfl⟩)
      let ec : Fin n ≃ Fin n :=
        Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, rfl⟩)
      have hsub : M.submatrix r c = M.submatrix er ec := rfl
      rw [hsub] at hrc
      exact mt (det_submatrix_equiv_eq_zero_iff er ec M).mpr hrc
    have hdet_pos : 0 < M.det := lt_of_le_of_ne hM.det_nonneg (Ne.symm hdet_ne)
    have hposDef : M.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hM.isHermitian fun x hx ↦ ?_
      have hmul_ne : M *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        have hinj : Function.Injective M.mulVec :=
          (Matrix.rank_eq_card_iff_mulVec_injective M).mp (by rwa [Fintype.card_fin])
        exact hinj (h0.trans (Matrix.mulVec_zero M).symm)
      have hne0 : star x ⬝ᵥ M *ᵥ x ≠ 0 := fun h0 ↦ hmul_ne (hM.dotProduct_mulVec_zero_iff.mp h0)
      exact lt_of_le_of_ne (hM.dotProduct_mulVec_nonneg x) (Ne.symm hne0)
    have hadj : Matrix.adjugate M = M.det • M⁻¹ :=
      Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv M hdet_pos.ne'.isUnit)
    rw [hadj]
    exact hposDef.inv.posSemidef.smul hdet_pos.le

/-! ### 5. Intersection of Distinct `(n - 1)`-Subsets (Lemma 6) -/

/-- **Intersection of fewer than `n` subsets of size `n - 1` (Lemma 6, repaired)**: if `ℱ` is a
family of subsets of `Fin n` each of cardinality `n - 1`, and `ℱ.card < n` (`k ≤ n - 1`), then
`⋂ J ∈ ℱ, J` is nonempty. -/
theorem inter_compl_singleton_nonempty {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hcard : ∀ J ∈ ℱ, J.card = n - 1) (hlt : ℱ.card < n) :
    ∃ k : Fin n, ∀ J ∈ ℱ, k ∈ J := by
  let S : Finset (Fin n) := ℱ.biUnion (fun J ↦ Jᶜ)
  have hScard : S.card < n := by
    calc S.card ≤ ∑ J ∈ ℱ, (Jᶜ).card := Finset.card_biUnion_le
      _ = ∑ _J ∈ ℱ, 1 := Finset.sum_congr rfl fun J hJ ↦ by
            rw [Finset.card_compl, hcard J hJ, Fintype.card_fin]
            omega
      _ = ℱ.card := by simp
      _ < n := hlt
  have hne_univ : S ≠ Finset.univ := fun huniv ↦ by
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hScard
    exact lt_irrefl n hScard
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ S := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_of_forall hall)
  refine ⟨k, fun J hJ ↦ ?_⟩
  by_contra hkJ
  exact hk (Finset.mem_biUnion.mpr ⟨J, hJ, Finset.mem_compl.mpr hkJ⟩)

/-! ### 6. PSD Rank-One Extremality and Minor Positivity -/

/-- If `X = A + B` with `X, A, B` positive semidefinite and `X.rank = 1`, then `A` is a
nonnegative scalar multiple of `X`. -/
theorem posSemidef_rank_one_add_eq_smul {n : ℕ} {X A B : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsum : A + B = X) (hrank : X.rank = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r • X = A := by
  obtain ⟨b⟩ := Module.finBasisOfFinrankEq ℝ (LinearMap.range X.mulVecLin) hrank
  let z : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  let e0 : Fin 1 →₀ ℝ := Finsupp.single z (1 : ℝ)
  let w : Fin n → ℝ := (b.symm e0).1
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 : b.symm e0 = 0 := Subtype.ext h0
    have h2 : e0 = 0 := by
      simpa using congrArg b h1
    exact (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa [e0] using congrArg (fun f : Fin 1 →₀ ℝ ↦ f z) h2)
  have hcol_span : ∀ j : Fin n, ∃ α : ℝ, X.col j = α • w := by
    intro j
    have hmem : X.col j ∈ LinearMap.range X.mulVecLin := ⟨Pi.single j 1, by
      ext k; simp⟩
    let y : LinearMap.range X.mulVecLin := ⟨X.col j, hmem⟩
    have hy_eq : b y = (b y z) • e0 := by
      refine Finsupp.ext fun a ↦ ?_
      fin_cases a
      simp [z, e0]
    have hy_symm : y = (b y z) • b.symm e0 := by
      rw [← LinearEquiv.map_smul, ← hy_eq, LinearEquiv.symm_apply_apply]
    refine ⟨b y z, ?_⟩
    simpa [y, w] using congrArg Subtype.val hy_symm
  choose α hα using hcol_span
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, w i₀ ≠ 0 := Function.ne_iff.mp hw_ne
  let c : ℝ := α i₀ / w i₀
  have hsymmX : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
  have hα_eq : ∀ j : Fin n, α j = c * w j := by
    intro j
    have hsym := congrFun (congrFun hsymmX j) i₀
    simp only [Matrix.transpose_apply] at hsym
    have hj : X i₀ j = α j * w i₀ := by
      have := congrFun (hα j) i₀
      simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using this
    have hi : X j i₀ = α i₀ * w j := by
      have := congrFun (hα i₀) j
      simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hi, hj] at hsym
    rw [(eq_div_iff hi₀).mpr hsym]
    simp only [c]; ring
  have hX_eq : X = c • Matrix.vecMulVec w w := by
    ext p q
    have hpq := congrFun (hα q) p
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hα_eq q] at hpq
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hpq]; ring
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hX0 : X = 0 := by rw [hX_eq, hc0, zero_smul]
    rw [hX0, Matrix.rank_zero] at hrank; omega
  have hdiag : 0 ≤ X i₀ i₀ := hX.diag_nonneg
  rw [hX_eq, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hdiag
  have hc_pos : 0 < c := lt_of_le_of_ne
    (nonneg_of_mul_nonneg_left hdiag (mul_self_pos.mpr hi₀)) (Ne.symm hc_ne)
  let u : Fin n → ℝ := Real.sqrt c • w
  have hu_ne : u ≠ 0 := smul_ne_zero (Real.sqrt_ne_zero'.mpr hc_pos) hw_ne
  have hX_outer : X = Matrix.vecMulVec u u := by
    rw [hX_eq]; ext p q
    simp only [u, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc c * (w p * w q) = (Real.sqrt c * Real.sqrt c) * (w p * w q) := by
          rw [Real.mul_self_sqrt hc_pos.le]
      _ = Real.sqrt c * w p * (Real.sqrt c * w q) := by ring
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, u k₀ ≠ 0 := Function.ne_iff.mp hu_ne
  have hBA : (X - A).PosSemidef := by
    have : X - A = B := by rw [← hsum]; abel
    rwa [this]
  have hnull : ∀ v : Fin n → ℝ, u ⬝ᵥ v = 0 → A *ᵥ v = 0 := by
    intro v hv
    refine hA.mulVec_eq_zero_of_posSemidef_sub hBA ?_
    rw [hX_outer, Matrix.vecMulVec_mulVec, hv]
    simp
  have hsymmA : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hA_col : ∀ i j : Fin n, u k₀ * A i j = u j * A i k₀ := by
    intro i j
    let v : Fin n → ℝ := u k₀ • Pi.single j 1 - u j • Pi.single k₀ 1
    have hv : u ⬝ᵥ v = 0 := by
      simp [v, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_comm]
    have hAv := congrFun (hnull v hv) i
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      Pi.sub_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply] at hAv
    linarith
  refine ⟨A k₀ k₀ / (u k₀ ^ 2), div_nonneg hA.diag_nonneg (sq_nonneg _), ?_⟩
  ext i j
  have h1 := hA_col i j
  have h2 := hA_col k₀ i
  have hsym_ik : A i k₀ = A k₀ i := congrFun (congrFun hsymmA k₀) i
  rw [hX_outer, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hmul : u k₀ ^ 2 * A i j = A k₀ k₀ * (u i * u j) := by
    calc u k₀ ^ 2 * A i j = u k₀ * (u k₀ * A i j) := by ring
      _ = u k₀ * (u j * A i k₀) := by rw [h1]
      _ = u j * (u k₀ * A k₀ i) := by rw [hsym_ik]; ring
      _ = u j * (u i * A k₀ k₀) := by rw [h2]
      _ = A k₀ k₀ * (u i * u j) := by ring
  calc A k₀ k₀ / u k₀ ^ 2 * (u i * u j)
    _ = (A k₀ k₀ * (u i * u j)) / u k₀ ^ 2 := by ring
    _ = (u k₀ ^ 2 * A i j) / u k₀ ^ 2 := by rw [hmul]
    _ = A i j := mul_div_cancel_left₀ (A i j) (pow_ne_zero 2 hk₀)

/-- If a symmetric real matrix `M : Matrix (Fin n) (Fin n) ℝ` has all proper principal
submatrices positive semidefinite and `0 ≤ M.det`, then `M` is positive semidefinite. -/
theorem posSemidef_of_proper_principalSubmatrix_posSemidef_of_det_nonneg {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (hproper : ∀ s : Finset (Fin n), s.card < n → (principalSubmatrix M s).PosSemidef)
    (hdet : 0 ≤ M.det) :
    M.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun x ↦ ?_⟩
  rw [star_trivial]
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne x 0 with rfl | hx0
  · simp at hlt
  have hxpos : 0 < x ⬝ᵥ x := dotProduct_self_star_pos_iff.mpr hx0
  let ε : ℝ := (-(x ⬝ᵥ (M *ᵥ x))) / (2 * (x ⬝ᵥ x))
  have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (mul_pos two_pos hxpos)
  let Mε := M + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hpos_det : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      A.IsSymm →
      (∀ s : Finset (Fin m), s.card < m → (principalSubmatrix A s).PosSemidef) →
      0 ≤ A.det →
      0 < (A + ε • (1 : Matrix (Fin m) (Fin m) ℝ)).det := by
    intro m A _ hAprop hAdet
    have hsplit_eq : A + ε • (1 : Matrix (Fin m) (Fin m) ℝ) =
        ε • (1 + (ε⁻¹ : ℝ) • A) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_comm]
    rw [hsplit_eq, Matrix.det_smul, Fintype.card_fin]
    refine mul_pos (pow_pos hε m) ?_
    have heval : (1 + (ε⁻¹ : ℝ) • A).det =
        (Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C)).eval (ε⁻¹) := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext a b
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      split_ifs <;> simp
    have hdeg :
        (Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C)).natDegree < m + 1 := by
      refine Nat.lt_succ_of_le ?_
      rw [Matrix.det_apply']
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ[X]).natDegree = 0 := by simp
      rw [hsign, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i : Fin m, ((1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C) (σ i) i).natDegree
        _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ ?_
        _ = m := by simp
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · split_ifs <;> simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    rw [heval, Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), ?_⟩
    · rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
      refine mul_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) (pow_nonneg (inv_nonneg.mpr hε.le) k)
      rcases lt_or_eq_of_le (Finset.card_le_univ s) with hlt_s | heq_s
      · rw [Fintype.card_fin] at hlt_s
        exact (hAprop s hlt_s).det_nonneg
      · rw [Fintype.card_fin] at heq_s
        have huniv : s = Finset.univ :=
          Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; exact heq_s)
        subst huniv
        let eu : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
          ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        change 0 ≤ (A.submatrix eu eu).det
        rw [Matrix.det_submatrix_equiv_self]
        exact hAdet
    · rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
      simp
  have hind : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      A.IsSymm →
      (∀ s : Finset (Fin m), s.card < m → (principalSubmatrix A s).PosSemidef) →
      0 ≤ A.det →
      (A + ε • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
    intro m
    induction m with
    | zero =>
        intro A _ _ _
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨by ext i; exact Fin.elim0 i, fun v ↦ by simp⟩
    | succ m ih =>
        intro A hA hAprop hAdet
        let Aε := A + ε • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        have hAε_symm : Aε.IsSymm := hA.add (Matrix.isSymm_one.smul ε)
        let J : Finset (Fin (m + 1)) := {0}ᶜ
        have hJcard : J.card = m := card_compl_singleton 0
        let eJ : J ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hJcard])
        let AJ : Matrix (Fin m) (Fin m) ℝ := (principalSubmatrix A J).submatrix eJ.symm eJ.symm
        have hAJ_symm : AJ.IsSymm :=
          (principalSubmatrix_isSymm hA J).submatrix eJ.symm
        have hAJ_prop : ∀ s : Finset (Fin m), s.card < m →
            (principalSubmatrix AJ s).PosSemidef := by
          intro s hs
          let t : Finset (Fin (m + 1)) := s.map ⟨fun a ↦ (eJ.symm a).1,
            fun a b h ↦ eJ.symm.injective (Subtype.ext h)⟩
          have htcard : t.card < m + 1 := by
            rw [Finset.card_map]; omega
          have hsub_eq : principalSubmatrix AJ s =
              (principalSubmatrix A t).submatrix
                (fun a : s ↦ ⟨(eJ.symm a.1).1, Finset.mem_map_of_mem _ a.2⟩)
                (fun a : s ↦ ⟨(eJ.symm a.1).1, Finset.mem_map_of_mem _ a.2⟩) := by
            ext a b; rfl
          rw [hsub_eq]
          exact (hAprop t htcard).submatrix _
        have hAJ_det : 0 ≤ AJ.det := by
          rw [Matrix.det_submatrix_equiv_self]
          exact (hAprop J (by omega)).det_nonneg
        have hAJε_psd : (AJ + ε • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
          ih AJ hAJ_symm hAJ_prop hAJ_det
        have hAJε_det_pos : 0 < (AJ + ε • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
          hpos_det m AJ hAJ_symm hAJ_prop hAJ_det
        have hAε_J_eq : principalSubmatrix Aε J =
            (AJ + ε • (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix eJ eJ := by
          ext a b
          simp [Aε, AJ, Matrix.one_apply]
        have hAε_J_psd : (principalSubmatrix Aε J).PosSemidef := by
          rw [hAε_J_eq]; exact hAJε_psd.submatrix eJ
        have hAε_J_det : 0 < (principalSubmatrix Aε J).det := by
          rw [hAε_J_eq, Matrix.det_submatrix_equiv_self]; exact hAJε_det_pos
        have hAε_det : 0 < Aε.det := hpos_det (m + 1) A hA hAprop hAdet
        have hadjJ : Matrix.adjugate (principalSubmatrix Aε J) =
            (principalSubmatrix Aε J).det • (principalSubmatrix Aε J)⁻¹ :=
          Matrix.adjugate_eq_det_smul_of_mul_eq_one
            (Matrix.mul_nonsing_inv _ hAε_J_det.ne'.isUnit)
        have hinvJ_psd : (principalSubmatrix Aε J)⁻¹.PosSemidef := by
          have hposDefJ : (principalSubmatrix Aε J).PosDef := by
            refine Matrix.PosDef.of_dotProduct_mulVec_pos hAε_J_psd.isHermitian fun v hv ↦ ?_
            have hmul_ne : principalSubmatrix Aε J *ᵥ v ≠ 0 := fun h0 ↦ hv <|
              ((Matrix.rank_eq_card_iff_mulVec_injective _).mp
                (by rw [Matrix.rank_of_det_ne_zero hAε_J_det.ne']))
                (h0.trans (Matrix.mulVec_zero _).symm)
            have hne0 : star v ⬝ᵥ principalSubmatrix Aε J *ᵥ v ≠ 0 := fun h0 ↦
              hmul_ne (hAε_J_psd.dotProduct_mulVec_zero_iff.mp h0)
            exact lt_of_le_of_ne (hAε_J_psd.dotProduct_mulVec_nonneg v) (Ne.symm hne0)
          exact hposDefJ.inv.posSemidef
        let b0 : J → ℝ := fun j ↦ Aε 0 j.1
        have hexp := det_eq_mul_det_compl_sub_dotProduct_adjugate hAε_symm 0
        rw [hadjJ, Matrix.smul_mulVec] at hexp
        have hschur : 0 ≤ Aε 0 0 - b0 ⬝ᵥ ((principalSubmatrix Aε J)⁻¹ *ᵥ b0) := by
          have hexp' : Aε.det = (principalSubmatrix Aε J).det *
              (Aε 0 0 - b0 ⬝ᵥ ((principalSubmatrix Aε J)⁻¹ *ᵥ b0)) := by
            change Aε.det = Aε 0 0 * (principalSubmatrix Aε J).det -
              b0 ⬝ᵥ ((principalSubmatrix Aε J).det • ((principalSubmatrix Aε J)⁻¹ *ᵥ b0)) at hexp
            rw [hexp, dotProduct_smul, smul_eq_mul]
            ring
          rw [hexp'] at hAε_det
          exact (mul_pos_iff_of_pos_left hAε_J_det).mp hAε_det |>.le
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨Matrix.isHermitian_iff_isSymm.mpr hAε_symm, fun v ↦ ?_⟩
        rw [star_trivial]
        let vJ : J → ℝ := fun j ↦ v j.1
        let wJ : J → ℝ := vJ + v 0 • ((principalSubmatrix Aε J)⁻¹ *ᵥ b0)
        have hquad : v ⬝ᵥ (Aε *ᵥ v) =
            v 0 ^ 2 * (Aε 0 0 - b0 ⬝ᵥ ((principalSubmatrix Aε J)⁻¹ *ᵥ b0)) +
              wJ ⬝ᵥ (principalSubmatrix Aε J *ᵥ wJ) := by
          have hsplit : ∀ f : Fin (m + 1) → ℝ,
              ∑ i : Fin (m + 1), f i = f 0 + ∑ j : J, f j.1 := by
            intro f
            rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
              show Finset.univ.erase 0 = J by ext a; simp [J], ← Finset.sum_coe_sort J]
          have hrow0 : (Aε *ᵥ v) 0 = Aε 0 0 * v 0 + b0 ⬝ᵥ vJ := by
            simp only [Matrix.mulVec, dotProduct, b0, vJ]
            exact hsplit fun i ↦ Aε 0 i * v i
          have hrowJ : ∀ j : J, (Aε *ᵥ v) j.1 =
              b0 j * v 0 + (principalSubmatrix Aε J *ᵥ vJ) j := by
            intro j
            simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, b0, vJ]
            have hj0 : Aε j.1 0 = Aε 0 j.1 := congrFun (congrFun hAε_symm 0) j.1
            rw [hsplit (fun i ↦ Aε j.1 i * v i), hj0]
          have hleft : v ⬝ᵥ (Aε *ᵥ v) =
              Aε 0 0 * v 0 ^ 2 + 2 * v 0 * (b0 ⬝ᵥ vJ) +
                vJ ⬝ᵥ (principalSubmatrix Aε J *ᵥ vJ) := by
            simp only [dotProduct]
            rw [hsplit (fun i ↦ v i * (Aε *ᵥ v) i), hrow0]
            have hsumJ : ∑ j : J, v j.1 * (Aε *ᵥ v) j.1 =
                v 0 * (b0 ⬝ᵥ vJ) + vJ ⬝ᵥ (principalSubmatrix Aε J *ᵥ vJ) := by
              simp_rw [hrowJ]
              simp only [mul_add, Finset.sum_add_distrib, dotProduct, vJ, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsumJ]
            simp only [dotProduct]
            ring
          have hsymJ : (principalSubmatrix Aε J).IsSymm := principalSubmatrix_isSymm hAε_symm J
          have hinv_mul : principalSubmatrix Aε J *ᵥ ((principalSubmatrix Aε J)⁻¹ *ᵥ b0) = b0 := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAε_J_det.ne'.isUnit,
              Matrix.one_mulVec]
          have hdot_sym : ∀ p q : J → ℝ, p ⬝ᵥ (principalSubmatrix Aε J *ᵥ q) =
              q ⬝ᵥ (principalSubmatrix Aε J *ᵥ p) := by
            intro p q
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            have hab : principalSubmatrix Aε J a b = principalSubmatrix Aε J b a :=
              congrFun (congrFun hsymJ b) a
            rw [hab]; ring
          have hcomm : vJ ⬝ᵥ b0 = b0 ⬝ᵥ vJ := Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
          have hcomm2 : ((principalSubmatrix Aε J)⁻¹ *ᵥ b0) ⬝ᵥ b0 =
              b0 ⬝ᵥ ((principalSubmatrix Aε J)⁻¹ *ᵥ b0) :=
            Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
          have hright : wJ ⬝ᵥ (principalSubmatrix Aε J *ᵥ wJ) =
              vJ ⬝ᵥ (principalSubmatrix Aε J *ᵥ vJ) + 2 * v 0 * (b0 ⬝ᵥ vJ) +
                v 0 ^ 2 * (b0 ⬝ᵥ ((principalSubmatrix Aε J)⁻¹ *ᵥ b0)) := by
            simp only [wJ, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
              dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hinv_mul,
              hdot_sym ((principalSubmatrix Aε J)⁻¹ *ᵥ b0) vJ, hcomm, hcomm2]
            ring
          rw [hleft, hright]
          ring
        rw [hquad]
        have h1 : 0 ≤ v 0 ^ 2 * (Aε 0 0 - b0 ⬝ᵥ ((principalSubmatrix Aε J)⁻¹ *ᵥ b0)) :=
          mul_nonneg (sq_nonneg _) hschur
        have h2 : 0 ≤ wJ ⬝ᵥ (principalSubmatrix Aε J *ᵥ wJ) := by
          simpa only [star_trivial] using hAε_J_psd.dotProduct_mulVec_nonneg wJ
        linarith
  have hMε_psd : Mε.PosSemidef := hind n M hM hproper hdet
  have hq := hMε_psd.dotProduct_mulVec_nonneg x
  rw [star_trivial] at hq
  simp only [Mε, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hq
  have hcancel : ε * (x ⬝ᵥ x) = -(x ⬝ᵥ (M *ᵥ x)) / 2 := by
    simp only [ε]
    field_simp [hxpos.ne']
  linarith

end Papers.arxiv_2405_01208
