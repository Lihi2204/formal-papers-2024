module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04330.Defs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Partial QR and Partial LU Factorizations (`arXiv:2405.04330`)

Formalizes the partial QR (`eq.rankkQR`, `def:InterpolativeBoundsQR`) and partial LU
(`eq.rankkLU`, `eq.approxLU`, `def:InterpolativeBoundsGE`) factorizations from Section 1.2 of
Anil Damle, Silke Glas, Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"*
(`arXiv:2405.04330`), together with block factorizations, low-rank approximations, and
unconditional existence from any full-rank column subset or nonsingular `k × k` minor.

## Formalization Notes

In Section 1.2.3 eq. `eq.rankkLU`, the identity block multiplying the `(m - k) × (n - k)` Schur
complement `S(A₁₁)` in the unit lower-triangular factor has shape `(m - k) × (m - k)` rather than
`(m - k) × (n - k)` when `m ≠ n`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

private lemma permMatrix_inv_mul_permMatrix_fact {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ = 1 := by
  rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-! ### 1. Partial QR Factorization (`eq.rankkQR`, `def:InterpolativeBoundsQR`) -/

section PartialQRFactorization

/-- A rank-`k` partial QR factorization of `A : Matrix (Fin m) (Fin n) ℝ` (`eq.rankkQR`):
`A * P = [Q₁ | Q₂] * [R₁₁ R₁₂; 0 R₂₂]`, where `P = colPerm.permMatrix ℝ`, `[Q₁ | Q₂]` has
orthonormal columns (`Q₁ᵀ Q₁ = I`, `Q₁ᵀ Q₂ = 0`, `Q₂ᵀ Q₂ = I`), and `R₁₁` is upper triangular and
nonsingular. -/
structure PartialQR {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) where
  /-- Rank parameter satisfies `k ≤ min m n`. -/
  hk_min : k ≤ min m n
  /-- Column permutation `P = colPerm.permMatrix ℝ`. -/
  colPerm : Equiv.Perm (Fin n)
  /-- Leading `m × k` orthonormal basis factor `Q₁`. -/
  Q1 : Matrix (Fin m) (Fin k) ℝ
  /-- Trailing `m × (min m n - k)` orthonormal basis factor `Q₂`. -/
  Q2 : Matrix (Fin m) (Fin (min m n - k)) ℝ
  /-- Leading `k × k` nonsingular upper-triangular factor `R₁₁`. -/
  R11 : Matrix (Fin k) (Fin k) ℝ
  /-- Top-right `k × (n - k)` factor `R₁₂`. -/
  R12 : Matrix (Fin k) (Fin (n - k)) ℝ
  /-- Bottom-right `(min m n - k) × (n - k)` residual factor `R₂₂`. -/
  R22 : Matrix (Fin (min m n - k)) (Fin (n - k)) ℝ
  /-- `Q₁` has orthonormal columns (`Q₁ᵀ * Q₁ = 1`). -/
  hQ1 : Q1.IsUnitaryCols
  /-- `Q₂` has orthonormal columns (`Q₂ᵀ * Q₂ = 1`). -/
  hQ2 : Q2.IsUnitaryCols
  /-- `Q₁` and `Q₂` have mutually orthogonal columns (`Q₁ᵀ * Q₂ = 0`). -/
  hQ12 : Q1ᵀ * Q2 = 0
  /-- `R₁₁` is upper triangular. -/
  hR11_tri : R11.IsUpperTriangular
  /-- `R₁₁` is nonsingular. -/
  hR11_det : IsUnit R11.det
  /-- Factorization identity `A * P = [Q₁ | Q₂] * [R₁₁ R₁₂; 0 R₂₂]`. -/
  factor_eq :
    A * colPerm.permMatrix ℝ =
      mergeCols (hk_min.trans (min_le_right m n)) (Q1 * R11) (Q1 * R12 + Q2 * R22)

/-- Column-bound version of `k ≤ min m n`. -/
theorem PartialQR.hk_n {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    k ≤ n :=
  F.hk_min.trans (min_le_right m n)

/-- Row-bound version of `k ≤ min m n`. -/
theorem PartialQR.hk_m {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    k ≤ m :=
  F.hk_min.trans (min_le_left m n)

/-- The `m × k` selected column submatrix `B = (A * P)[:, 0..k)`. -/
@[expose]
def PartialQR.selectedCols {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    Matrix (Fin m) (Fin k) ℝ :=
  (A * F.colPerm.permMatrix ℝ).submatrix id (headEmb F.hk_n)

theorem PartialQR.selectedCols_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialQR A k) :
    F.selectedCols = (A * F.colPerm.permMatrix ℝ).submatrix id (headEmb F.hk_n) :=
  rfl

theorem PartialQR.selectedCols_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    F.selectedCols = F.Q1 * F.R11 := by
  rw [PartialQR.selectedCols_def, F.factor_eq, mergeCols_submatrix_headEmb]

/-- Rank-`k` approximation `A_k = Q₁ * [R₁₁ | R₁₂] * P⁻¹` from a partial QR factorization. -/
@[expose]
def PartialQR.approx {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    Matrix (Fin m) (Fin n) ℝ :=
  (F.Q1 * mergeCols F.hk_n F.R11 F.R12) * F.colPerm⁻¹.permMatrix ℝ

theorem PartialQR.approx_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    F.approx = (F.Q1 * mergeCols F.hk_n F.R11 F.R12) * F.colPerm⁻¹.permMatrix ℝ :=
  rfl

theorem PartialQR.approx_mul_perm {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    F.approx * F.colPerm.permMatrix ℝ = F.Q1 * mergeCols F.hk_n F.R11 F.R12 := by
  rw [PartialQR.approx_def F, Matrix.mul_assoc, permMatrix_inv_mul_permMatrix_fact, Matrix.mul_one]

theorem PartialQR.Q1_mul_mergeCols {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    F.Q1 * mergeCols F.hk_n F.R11 F.R12 =
      mergeCols F.hk_n (F.Q1 * F.R11) (F.Q1 * F.R12) := by
  ext i j
  simp only [Matrix.mul_apply, mergeCols_def, Matrix.submatrix_apply, id_eq]
  cases splitEquiv F.hk_n j with
  | inl j1 => simp [Matrix.mul_apply]
  | inr j2 => simp [Matrix.mul_apply]

theorem PartialQR.approx_eq_interpolative {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialQR A k) :
    F.approx =
      (F.Q1 * F.R11) * mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) (F.R11⁻¹ * F.R12) *
        F.colPerm⁻¹.permMatrix ℝ := by
  have hmerge : mergeCols F.hk_n F.R11 F.R12 =
      F.R11 * mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) (F.R11⁻¹ * F.R12) := by
    ext i j
    rw [← (splitEquiv F.hk_n).symm_apply_apply j, Matrix.mul_apply]
    cases splitEquiv F.hk_n j with
    | inl j1 =>
      rw [splitEquiv_symm_inl]
      have hL := congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n F.R11 F.R12) i) j1
      have hR := fun r ↦ congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n
        (1 : Matrix (Fin k) (Fin k) ℝ) (F.R11⁻¹ * F.R12)) r) j1
      simp only [Matrix.submatrix_apply, id_eq] at hL hR
      rw [hL]
      simp_rw [hR]
      rw [← Matrix.mul_apply, Matrix.mul_one]
    | inr j2 =>
      rw [splitEquiv_symm_inr]
      have hL := congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n F.R11 F.R12) i) j2
      have hR := fun r ↦ congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n
        (1 : Matrix (Fin k) (Fin k) ℝ) (F.R11⁻¹ * F.R12)) r) j2
      simp only [Matrix.submatrix_apply, id_eq] at hL hR
      rw [hL]
      simp_rw [hR]
      rw [← Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv F.R11 F.hR11_det,
        Matrix.one_mul]
  rw [PartialQR.approx_def, hmerge, ← Matrix.mul_assoc F.Q1]

theorem PartialQR.rank_approx_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    F.approx.rank ≤ k := by
  rw [PartialQR.approx_def]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa only [Fintype.card_fin] using F.Q1.rank_le_card_width

theorem PartialQR.sub_approx_mul_perm {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialQR A k) :
    (A - F.approx) * F.colPerm.permMatrix ℝ =
      mergeCols F.hk_n (0 : Matrix (Fin m) (Fin k) ℝ) (F.Q2 * F.R22) := by
  rw [Matrix.sub_mul, F.factor_eq, F.approx_mul_perm, F.Q1_mul_mergeCols, mergeCols_sub]
  congr 1 <;> ext i j <;> simp

/-- Interpolative bound predicate for partial QR (`def:InterpolativeBoundsQR`):
`‖R₁₁⁻¹ * R₁₂‖_max ≤ ν`. -/
@[expose]
def InterpolativeBoundsQR {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k)
    (ν : ℝ) : Prop :=
  Matrix.entryMaxNorm (F.R11⁻¹ * F.R12) ≤ ν

theorem interpolativeBoundsQR_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialQR A k) (ν : ℝ) :
    InterpolativeBoundsQR F ν ↔ Matrix.entryMaxNorm (F.R11⁻¹ * F.R12) ≤ ν := by rfl

/-- Unconditional existence of `PartialQR A k` from any column permutation whose first `k`
columns have full rank `k`. -/
theorem exists_partialQR_of_rank_cols {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk_min : k ≤ min m n) (colPerm : Equiv.Perm (Fin n))
    (hrank : ((A * colPerm.permMatrix ℝ).submatrix id
      (headEmb (hk_min.trans (min_le_right m n)))).rank = k) :
    ∃ F : PartialQR A k, F.colPerm = colPerm := by
  have hk_m : k ≤ m := hk_min.trans (min_le_left m n)
  have hk_n : k ≤ n := hk_min.trans (min_le_right m n)
  let M : Matrix (Fin m) (Fin n) ℝ := A * colPerm.permMatrix ℝ
  let B : Matrix (Fin m) (Fin k) ℝ := M.submatrix id (headEmb hk_n)
  let C : Matrix (Fin m) (Fin (n - k)) ℝ := M.submatrix id (tailEmb hk_n)
  by_cases hmn : m ≤ n
  · have hmin : min m n = m := min_eq_left hmn
    obtain ⟨Q, hQ_orth, R, hR_trap, _, hB_eq⟩ := Matrix.exists_qr_factorization B
    have hQ_mul_t : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ_orth
    let tailM : Fin (min m n - k) ↪ Fin m :=
      (tailEmb hk_min).trans (finCongr hmin).toEmbedding
    let Q1 : Matrix (Fin m) (Fin k) ℝ := Q.submatrix id (headEmb hk_m)
    let Q2 : Matrix (Fin m) (Fin (min m n - k)) ℝ := Q.submatrix id tailM
    let R11 : Matrix (Fin k) (Fin k) ℝ := R.submatrix (headEmb hk_m) id
    let R12 : Matrix (Fin k) (Fin (n - k)) ℝ := Q1ᵀ * C
    let R22 : Matrix (Fin (min m n - k)) (Fin (n - k)) ℝ := Q2ᵀ * C
    have hQ1 : Q1.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      have hQQ := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ_orth)
        (headEmb hk_m i)) (headEmb hk_m j)
      simpa [Q1, Matrix.mul_apply, Matrix.one_apply] using hQQ
    have hQ2 : Q2.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      have hQQ := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ_orth)
        (tailM i)) (tailM j)
      simpa [Q2, Matrix.mul_apply, Matrix.one_apply] using hQQ
    have hQ12 : Q1ᵀ * Q2 = 0 := by
      ext i j
      have hQQ := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ_orth)
        (headEmb hk_m i)) (tailM j)
      have hne : (headEmb hk_m i : Fin m) ≠ tailM j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [headEmb_apply, Fin.val_castLE, Function.Embedding.trans_apply, tailM,
          Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, tailEmb_apply] at hv
        omega
      simpa [Q1, Q2, Matrix.mul_apply, Matrix.one_apply_ne hne] using hQQ
    have hR11_tri : R11.IsUpperTriangular := fun i j hij ↦
      Matrix.isUpperTrapezoidal_iff.mp hR_trap _ _ (by simpa using hij)
    have hB_factor : B = Q1 * R11 := by
      rw [hB_eq]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (headEmb hk_m)) (Finset.subset_univ _)]
      · rw [Finset.sum_image fun a _ b _ hab ↦ (headEmb hk_m).injective hab]; rfl
      · intro r _ hr
        have hkr : k ≤ r.1 := by
          by_contra hlt
          exact hr (Finset.mem_image.mpr ⟨⟨r.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
        rw [Matrix.isUpperTrapezoidal_iff.mp hR_trap _ _ (lt_of_lt_of_le j.2 hkr), mul_zero]
    have hR11_rank : R11.rank = k := by
      have h1 : k ≤ R11.rank := calc
        k = B.rank := hrank.symm
        _ = (Q1 * R11).rank := by rw [hB_factor]
        _ ≤ R11.rank := Matrix.rank_mul_le_right Q1 R11
      have h2 : R11.rank ≤ k := by simpa using R11.rank_le_card_width
      omega
    have hR11_det : IsUnit R11.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
        ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
      exact hR11_rank
    have hC_factor : Q1 * R12 + Q2 * R22 = C := by
      have hproj : Q1 * Q1ᵀ + Q2 * Q2ᵀ = 1 := by
        rw [← hQ_mul_t]
        ext i j
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
        let e : Fin m ≃ Fin k ⊕ Fin (min m n - k) :=
          (finCongr hmin.symm).trans (splitEquiv hk_min)
        rw [← (e.symm.sum_comp fun t ↦ Q i t * Qᵀ t j)]
        simp only [Fintype.sum_sum_type]
        congr 1
      calc Q1 * R12 + Q2 * R22
          = Q1 * (Q1ᵀ * C) + Q2 * (Q2ᵀ * C) := rfl
        _ = (Q1 * Q1ᵀ + Q2 * Q2ᵀ) * C := by simp only [Matrix.mul_assoc, Matrix.add_mul]
        _ = C := by rw [hproj, Matrix.one_mul]
    have hfac : M = mergeCols hk_n (Q1 * R11) (Q1 * R12 + Q2 * R22) := by
      rw [← hB_factor, hC_factor]
      ext i j
      rw [mergeCols_def, Matrix.submatrix_apply, id_eq]
      cases hj : splitEquiv hk_n j with
      | inl j1 =>
        have h' := congrArg (splitEquiv hk_n).symm hj
        rw [Equiv.symm_apply_apply] at h'
        subst h'; simp [B]
      | inr j2 =>
        have h' := congrArg (splitEquiv hk_n).symm hj
        rw [Equiv.symm_apply_apply] at h'
        subst h'; simp [C]
    exact ⟨⟨hk_min, colPerm, Q1, Q2, R11, R12, R22, hQ1, hQ2, hQ12, hR11_tri, hR11_det, hfac⟩, rfl⟩
  · push Not at hmn
    have hnm : n ≤ m := hmn.le
    have hmin : min m n = n := min_eq_right hnm
    obtain ⟨Q, R, hQ_unit, hR_tri, _, hM_eq, _⟩ := Matrix.exists_thin_qr_factorization hnm M
    have hQ_orth : Qᵀ * Q = 1 := by
      simpa only [Matrix.isUnitaryCols_iff,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hQ_unit
    let tailN : Fin (min m n - k) ↪ Fin n :=
      (tailEmb hk_min).trans (finCongr hmin).toEmbedding
    let Q1 : Matrix (Fin m) (Fin k) ℝ := Q.submatrix id (headEmb hk_n)
    let Q2 : Matrix (Fin m) (Fin (min m n - k)) ℝ := Q.submatrix id tailN
    let R11 : Matrix (Fin k) (Fin k) ℝ := R.submatrix (headEmb hk_n) (headEmb hk_n)
    let R12 : Matrix (Fin k) (Fin (n - k)) ℝ := R.submatrix (headEmb hk_n) (tailEmb hk_n)
    let R22 : Matrix (Fin (min m n - k)) (Fin (n - k)) ℝ :=
      R.submatrix tailN (tailEmb hk_n)
    have hQ1 : Q1.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      have hQQ := congrFun (congrFun hQ_orth (headEmb hk_n i)) (headEmb hk_n j)
      simpa [Q1, Matrix.mul_apply, Matrix.one_apply] using hQQ
    have hQ2 : Q2.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      have hQQ := congrFun (congrFun hQ_orth (tailN i)) (tailN j)
      simpa [Q2, Matrix.mul_apply, Matrix.one_apply] using hQQ
    have hQ12 : Q1ᵀ * Q2 = 0 := by
      ext i j
      have hQQ := congrFun (congrFun hQ_orth (headEmb hk_n i)) (tailN j)
      have hne : (headEmb hk_n i : Fin n) ≠ tailN j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [headEmb_apply, Fin.val_castLE, Function.Embedding.trans_apply, tailN,
          Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, tailEmb_apply] at hv
        omega
      simpa [Q1, Q2, Matrix.mul_apply, Matrix.one_apply_ne hne] using hQQ
    have hR11_tri : R11.IsUpperTriangular := fun i j hij ↦ hR_tri (by simpa using hij)
    have hR21_zero : ∀ (i : Fin (min m n - k)) (j : Fin k), R (tailN i) (headEmb hk_n j) = 0 :=
      fun i j ↦ hR_tri <| Fin.lt_def.mpr <| by
        change (headEmb hk_n j).1 < (tailN i).1
        simp only [headEmb_apply, Fin.val_castLE, tailN, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, tailEmb_apply]
        omega
    let e : Fin n ≃ Fin k ⊕ Fin (min m n - k) :=
      (finCongr hmin.symm).trans (splitEquiv hk_min)
    have he_inl : ∀ x : Fin k, e.symm (Sum.inl x) = headEmb hk_n x := fun x ↦ by
      ext; simp [e]
    have he_inr : ∀ x : Fin (min m n - k), e.symm (Sum.inr x) = tailN x := fun x ↦ by
      ext; simp [e, tailN]
    have hB_factor : B = Q1 * R11 := by
      ext i j
      have hMij := congrFun (congrFun hM_eq i) (headEmb hk_n j)
      rw [Matrix.mul_apply, ← (e.symm.sum_comp fun t ↦ Q i t * R t (headEmb hk_n j))] at hMij
      simp only [Fintype.sum_sum_type, he_inl, he_inr] at hMij
      have hzero : (∑ x : Fin (min m n - k), Q i (tailN x) * R (tailN x) (headEmb hk_n j)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hR21_zero x j, mul_zero]
      rw [hzero, add_zero] at hMij
      simpa [B, Q1, R11, Matrix.mul_apply] using hMij
    have hR11_rank : R11.rank = k := by
      have h1 : k ≤ R11.rank := calc
        k = B.rank := hrank.symm
        _ = (Q1 * R11).rank := by rw [hB_factor]
        _ ≤ R11.rank := Matrix.rank_mul_le_right Q1 R11
      have h2 : R11.rank ≤ k := by simpa using R11.rank_le_card_width
      omega
    have hR11_det : IsUnit R11.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
        ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
      exact hR11_rank
    have hfac : M = mergeCols hk_n (Q1 * R11) (Q1 * R12 + Q2 * R22) := by
      ext i j
      rw [mergeCols_def, Matrix.submatrix_apply, id_eq]
      cases hj : splitEquiv hk_n j with
      | inl j1 =>
        have h' := congrArg (splitEquiv hk_n).symm hj
        rw [Equiv.symm_apply_apply] at h'
        subst h'
        simpa [B] using congrFun (congrFun hB_factor i) j1
      | inr j2 =>
        have h' := congrArg (splitEquiv hk_n).symm hj
        rw [Equiv.symm_apply_apply] at h'
        subst h'
        have hMij := congrFun (congrFun hM_eq i) (tailEmb hk_n j2)
        rw [Matrix.mul_apply, ← (e.symm.sum_comp fun t ↦ Q i t * R t (tailEmb hk_n j2))] at hMij
        simp only [Fintype.sum_sum_type, he_inl, he_inr] at hMij
        simpa [Q1, Q2, R12, R22, Matrix.mul_apply] using hMij
    exact ⟨⟨hk_min, colPerm, Q1, Q2, R11, R12, R22, hQ1, hQ2, hQ12, hR11_tri, hR11_det, hfac⟩, rfl⟩

end PartialQRFactorization

/-! ### 2. Partial LU Factorization (`eq.rankkLU`, `eq.approxLU`, `def:InterpolativeBoundsGE`) -/

section PartialLUFactorization

/-- A rank-`k` partial LU factorization of `A : Matrix (Fin m) (Fin n) ℝ` (`eq.rankkLU`):
row and column permutations `P₁ = rowPerm.permMatrix ℝ`, `P₂ = colPerm.permMatrix ℝ` such that
the leading `k × k` block `A₁₁` of `P₁ * A * P₂` is nonsingular. -/
structure PartialLU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) where
  /-- Rank parameter satisfies `k ≤ m`. -/
  hk_m : k ≤ m
  /-- Rank parameter satisfies `k ≤ n`. -/
  hk_n : k ≤ n
  /-- Row permutation `P₁ = rowPerm.permMatrix ℝ`. -/
  rowPerm : Equiv.Perm (Fin m)
  /-- Column permutation `P₂ = colPerm.permMatrix ℝ`. -/
  colPerm : Equiv.Perm (Fin n)
  /-- Nonsingularity of the leading `k × k` pivot block `A₁₁`. -/
  hA11_det :
    IsUnit (((rowPerm.permMatrix ℝ * A * colPerm.permMatrix ℝ).submatrix
      (headEmb hk_m) (headEmb hk_n)).det)

theorem PartialLU.hk_min {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    k ≤ min m n :=
  le_min F.hk_m F.hk_n

/-- The permuted matrix `P₁ * A * P₂`. -/
@[expose]
def PartialLU.permuted {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    Matrix (Fin m) (Fin n) ℝ :=
  F.rowPerm.permMatrix ℝ * A * F.colPerm.permMatrix ℝ

theorem PartialLU.permuted_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.permuted = F.rowPerm.permMatrix ℝ * A * F.colPerm.permMatrix ℝ :=
  rfl

/-- Leading `k × k` pivot block `A₁₁` of `P₁ * A * P₂`. -/
@[expose]
def PartialLU.A11 {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    Matrix (Fin k) (Fin k) ℝ :=
  F.permuted.submatrix (headEmb F.hk_m) (headEmb F.hk_n)

theorem PartialLU.A11_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.A11 = F.permuted.submatrix (headEmb F.hk_m) (headEmb F.hk_n) :=
  rfl

/-- Top-right `k × (n - k)` block `A₁₂` of `P₁ * A * P₂`. -/
@[expose]
def PartialLU.A12 {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    Matrix (Fin k) (Fin (n - k)) ℝ :=
  F.permuted.submatrix (headEmb F.hk_m) (tailEmb F.hk_n)

theorem PartialLU.A12_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.A12 = F.permuted.submatrix (headEmb F.hk_m) (tailEmb F.hk_n) :=
  rfl

/-- Bottom-left `(m - k) × k` block `A₂₁` of `P₁ * A * P₂`. -/
@[expose]
def PartialLU.A21 {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    Matrix (Fin (m - k)) (Fin k) ℝ :=
  F.permuted.submatrix (tailEmb F.hk_m) (headEmb F.hk_n)

theorem PartialLU.A21_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.A21 = F.permuted.submatrix (tailEmb F.hk_m) (headEmb F.hk_n) :=
  rfl

/-- Bottom-right `(m - k) × (n - k)` block `A₂₂` of `P₁ * A * P₂`. -/
@[expose]
def PartialLU.A22 {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    Matrix (Fin (m - k)) (Fin (n - k)) ℝ :=
  F.permuted.submatrix (tailEmb F.hk_m) (tailEmb F.hk_n)

theorem PartialLU.A22_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.A22 = F.permuted.submatrix (tailEmb F.hk_m) (tailEmb F.hk_n) :=
  rfl

/-- The Schur complement `S(A₁₁) = A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂` (`eq.rankkLU`). -/
@[expose]
def PartialLU.schur {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    Matrix (Fin (m - k)) (Fin (n - k)) ℝ :=
  F.A22 - F.A21 * F.A11⁻¹ * F.A12

theorem PartialLU.schur_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.schur = F.A22 - F.A21 * F.A11⁻¹ * F.A12 :=
  rfl

theorem PartialLU.permuted_eq_packBlocks {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) :
    F.permuted = packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 F.A22 := by
  ext i j
  rw [packBlocks_def, Matrix.submatrix_apply]
  cases hi : splitEquiv F.hk_m i with
  | inl i1 =>
    have hi' := congrArg (splitEquiv F.hk_m).symm hi
    rw [Equiv.symm_apply_apply] at hi'; subst hi'
    cases hj : splitEquiv F.hk_n j with
    | inl j1 =>
      have hj' := congrArg (splitEquiv F.hk_n).symm hj
      rw [Equiv.symm_apply_apply] at hj'; subst hj'
      simp [PartialLU.A11, splitEquiv_symm_inl]
    | inr j2 =>
      have hj' := congrArg (splitEquiv F.hk_n).symm hj
      rw [Equiv.symm_apply_apply] at hj'; subst hj'
      simp [PartialLU.A12, splitEquiv_symm_inl, splitEquiv_symm_inr]
  | inr i2 =>
    have hi' := congrArg (splitEquiv F.hk_m).symm hi
    rw [Equiv.symm_apply_apply] at hi'; subst hi'
    cases hj : splitEquiv F.hk_n j with
    | inl j1 =>
      have hj' := congrArg (splitEquiv F.hk_n).symm hj
      rw [Equiv.symm_apply_apply] at hj'; subst hj'
      simp [PartialLU.A21, splitEquiv_symm_inl, splitEquiv_symm_inr]
    | inr j2 =>
      have hj' := congrArg (splitEquiv F.hk_n).symm hj
      rw [Equiv.symm_apply_apply] at hj'; subst hj'
      simp [PartialLU.A22, splitEquiv_symm_inr]

/-- Partial LU factorization identity (`eq.rankkLU`):
`P₁ * A * P₂ = L * U` with unit lower-triangular `L` and upper-trapezoidal `U` carrying
`S(A₁₁)` in the `(2, 2)` block. -/
theorem PartialLU.blockLU_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.permuted =
      packBlocks F.hk_m F.hk_m 1 0 (F.A21 * F.A11⁻¹) 1 *
        packBlocks F.hk_m F.hk_n F.A11 F.A12 0 F.schur := by
  simp only [packBlocks_mul_packBlocks, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    PartialLU.schur_def]
  rw [Matrix.mul_assoc F.A21 F.A11⁻¹ F.A11, Matrix.nonsing_inv_mul F.A11 F.hA11_det,
    Matrix.mul_one, add_sub_cancel, ← F.permuted_eq_packBlocks]

/-- The rank-`≤ k` approximation `A_k = P₁⁻¹ * [A₁₁ A₁₂; A₂₁ (A₂₁ A₁₁⁻¹ A₁₂)] * P₂⁻¹` constructed
from a partial LU factorization (`eq.approxLU`). -/
@[expose]
def PartialLU.approx {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    Matrix (Fin m) (Fin n) ℝ :=
  F.rowPerm⁻¹.permMatrix ℝ *
    packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) *
    F.colPerm⁻¹.permMatrix ℝ

theorem PartialLU.approx_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.approx =
      F.rowPerm⁻¹.permMatrix ℝ *
        packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) *
        F.colPerm⁻¹.permMatrix ℝ :=
  rfl

theorem mergeRows_mul_mergeCols {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin (m - k)) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) (D : Matrix (Fin k) (Fin (n - k)) ℝ) :
    mergeRows hm A B * mergeCols hn C D =
      packBlocks hm hn (A * C) (A * D) (B * C) (B * D) := by
  ext i j
  rcases (splitEquiv hm).symm.surjective i with ⟨a, rfl⟩
  rcases (splitEquiv hn).symm.surjective j with ⟨b, rfl⟩
  rw [Matrix.mul_apply, packBlocks_def, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  cases a with
  | inl a1 =>
    rw [splitEquiv_symm_inl]
    have hrow : ∀ s, mergeRows hm A B (headEmb hm a1) s = A a1 s := fun s ↦
      congrFun (congrFun (mergeRows_submatrix_headEmb hm A B) a1) s
    simp_rw [hrow]
    cases b with
    | inl b1 =>
      rw [splitEquiv_symm_inl, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg (A a1 s * ·) ?_
      exact congrFun (congrFun (mergeCols_submatrix_headEmb hn C D) s) b1
    | inr b2 =>
      rw [splitEquiv_symm_inr, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg (A a1 s * ·) ?_
      exact congrFun (congrFun (mergeCols_submatrix_tailEmb hn C D) s) b2
  | inr a2 =>
    rw [splitEquiv_symm_inr]
    have hrow : ∀ s, mergeRows hm A B (tailEmb hm a2) s = B a2 s := fun s ↦
      congrFun (congrFun (mergeRows_submatrix_tailEmb hm A B) a2) s
    simp_rw [hrow]
    cases b with
    | inl b1 =>
      rw [splitEquiv_symm_inl, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg (B a2 s * ·) ?_
      exact congrFun (congrFun (mergeCols_submatrix_headEmb hn C D) s) b1
    | inr b2 =>
      rw [splitEquiv_symm_inr, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg (B a2 s * ·) ?_
      exact congrFun (congrFun (mergeCols_submatrix_tailEmb hn C D) s) b2

/-- Low-rank representation (`eq.approxLU`) of `F.approx`:
`A_k = P₁⁻¹ * [I; A₂₁ A₁₁⁻¹] * A₁₁ * [I, A₁₁⁻¹ A₁₂] * P₂⁻¹`. -/
theorem PartialLU.approx_eq_lowRank {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) :
    F.approx =
      F.rowPerm⁻¹.permMatrix ℝ *
        (mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) (F.A21 * F.A11⁻¹)) *
        F.A11 *
        (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) (F.A11⁻¹ * F.A12)) *
        F.colPerm⁻¹.permMatrix ℝ := by
  have hL : mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) (F.A21 * F.A11⁻¹) * F.A11 =
      mergeRows F.hk_m F.A11 F.A21 := by
    ext i j
    rcases (splitEquiv F.hk_m).symm.surjective i with ⟨a, rfl⟩
    rw [Matrix.mul_apply]
    cases a with
    | inl i1 =>
      rw [splitEquiv_symm_inl]
      change ∑ s, (mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ)
          (F.A21 * F.A11⁻¹)).submatrix (headEmb F.hk_m) id i1 s * F.A11 s j =
        (mergeRows F.hk_m F.A11 F.A21).submatrix (headEmb F.hk_m) id i1 j
      rw [mergeRows_submatrix_headEmb, mergeRows_submatrix_headEmb, ← Matrix.mul_apply,
        Matrix.one_mul]
    | inr i2 =>
      rw [splitEquiv_symm_inr]
      change ∑ s, (mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ)
          (F.A21 * F.A11⁻¹)).submatrix (tailEmb F.hk_m) id i2 s * F.A11 s j =
        (mergeRows F.hk_m F.A11 F.A21).submatrix (tailEmb F.hk_m) id i2 j
      rw [mergeRows_submatrix_tailEmb, mergeRows_submatrix_tailEmb, ← Matrix.mul_apply,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul F.A11 F.hA11_det, Matrix.mul_one]
  have hmid :
      mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) (F.A21 * F.A11⁻¹) * F.A11 *
          mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) (F.A11⁻¹ * F.A12) =
        packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) := by
    rw [hL, mergeRows_mul_mergeCols, Matrix.mul_one, ← Matrix.mul_assoc F.A11,
      Matrix.mul_nonsing_inv F.A11 F.hA11_det, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc F.A21]
  rw [PartialLU.approx_def, ← hmid]
  simp only [Matrix.mul_assoc]

theorem PartialLU.rank_approx_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    F.approx.rank ≤ k := by
  rw [F.approx_eq_lowRank]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  simpa only [Fintype.card_fin] using F.A11.rank_le_card_width

/-- Interpolative bound predicate for partial LU (`def:InterpolativeBoundsGE`):
`‖A₂₁ * A₁₁⁻¹‖_max ≤ ν` and `‖A₁₁⁻¹ * A₁₂‖_max ≤ ν`. -/
@[expose]
def InterpolativeBoundsGE {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k)
    (ν : ℝ) : Prop :=
  Matrix.entryMaxNorm (F.A21 * F.A11⁻¹) ≤ ν ∧ Matrix.entryMaxNorm (F.A11⁻¹ * F.A12) ≤ ν

theorem interpolativeBoundsGE_def {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) (ν : ℝ) :
    InterpolativeBoundsGE F ν ↔
      Matrix.entryMaxNorm (F.A21 * F.A11⁻¹) ≤ ν ∧
        Matrix.entryMaxNorm (F.A11⁻¹ * F.A12) ≤ ν := by rfl

/-- Unconditional existence of `PartialLU A k` from any nonsingular `k × k` submatrix
`(I : Fin k ↪ Fin m, J : Fin k ↪ Fin n)`. -/
theorem exists_partialLU_of_isUnit_submatrix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk_m : k ≤ m) (hk_n : k ≤ n) (I : Fin k ↪ Fin m) (J : Fin k ↪ Fin n)
    (hdet : IsUnit (A.submatrix I J).det) :
    ∃ F : PartialLU A k,
      (∀ i, F.rowPerm (headEmb hk_m i) = I i) ∧
      (∀ j, F.colPerm.symm (headEmb hk_n j) = J j) ∧
      F.A11 = A.submatrix I J := by
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_comp_headEmb_eq hk_m I
  obtain ⟨σ₂', hσ₂'⟩ := exists_perm_comp_headEmb_eq hk_n J
  let σ₂ := σ₂'⁻¹
  have hsymm : σ₂.symm = σ₂' := by
    change (σ₂'⁻¹).symm = σ₂'
    rw [Equiv.Perm.inv_def, Equiv.symm_symm]
  have hA11_eq : (σ₁.permMatrix ℝ * A * σ₂.permMatrix ℝ).submatrix (headEmb hk_m) (headEmb hk_n) =
      A.submatrix I J := by
    ext i j
    rw [Matrix.submatrix_apply, permMatrix_mul_mul_permMatrix_apply, hσ₁, hsymm, hσ₂',
      Matrix.submatrix_apply]
  have hdet' : IsUnit ((σ₁.permMatrix ℝ * A * σ₂.permMatrix ℝ).submatrix
      (headEmb hk_m) (headEmb hk_n)).det := by
    rwa [hA11_eq]
  refine ⟨⟨hk_m, hk_n, σ₁, σ₂, hdet'⟩, hσ₁, fun j ↦ ?_, hA11_eq⟩
  rw [hsymm, hσ₂']

end PartialLUFactorization

end Papers.arxiv_2405_04330
