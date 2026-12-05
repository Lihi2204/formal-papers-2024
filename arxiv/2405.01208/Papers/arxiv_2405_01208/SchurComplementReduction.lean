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

import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Schur Complement Reduction and Base Case for NLS Matrices

This module provides the Schur-complement, determinant, and `k = 3` base-case machinery used to
classify non-singular locally singular (`IsNLSMatrix`) matrices up to diagonal congruence with
$G(n, k)$ (Blekherman et al., 2022, Theorem 2.4) in `Papers.arxiv_2405_01208.NLSMatrices`.

## Main declarations

* `Papers.arxiv_2405_01208.schurComplementZeroRaw`: Schur complement of the `(0, 0)` entry of an
  `(m + 1) × (m + 1)` matrix.
* `Papers.arxiv_2405_01208.det_blekherman_pred_add_vecMulVec`: exact singularity condition for
  rank-one symmetric perturbations $G(k, k - 1) + w w^\top$.
* `Papers.arxiv_2405_01208.abs_offDiag_lt_one_of_nls`: strict off-diagonal bound $|B_{ij}| < 1$
  for unit-diagonal nonsingular matrices in $\mathcal{S}_+^{n,k}$ ($3 \le k \le n$).
* `Papers.arxiv_2405_01208.nls_diag_one_base_three`: `k = 3` base case of the diagonal-sign
  classification of unit-diagonal NLS matrices.
-/

@[expose] public section

namespace Papers.arxiv_2405_01208

open Matrix Finset

/-! ### 1. Schur Complement of the `(0, 0)` Entry -/

/-- Schur complement `B_{1..m, 1..m} - B_{1..m, 0} B_{0, 1..m}` of the `(0, 0)` entry when
`B 0 0 = 1`. -/
def schurComplementZeroRaw {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦ B i.succ j.succ - B i.succ 0 * B 0 j.succ

/-- Entry-level unfolding of `schurComplementZeroRaw`. -/
@[simp]
lemma schurComplementZeroRaw_apply {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin m) :
    schurComplementZeroRaw B i j = B i.succ j.succ - B i.succ 0 * B 0 j.succ :=
  rfl

/-- Symmetry of `schurComplementZeroRaw B` when `B` is symmetric. -/
lemma schurComplementZeroRaw_isSymm {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB : B.IsSymm) :
    (schurComplementZeroRaw B).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, schurComplementZeroRaw_apply]
  have h1 : B j.succ i.succ = B i.succ j.succ := congrFun (congrFun hB i.succ) j.succ
  have h2 : B j.succ 0 = B 0 j.succ := congrFun (congrFun hB 0) j.succ
  have h3 : B 0 i.succ = B i.succ 0 := congrFun (congrFun hB i.succ) 0
  rw [h1, h2, h3]
  ring

/-- When `B 0 0 = 1`, `B.det` equals `(schurComplementZeroRaw B).det`. -/
theorem det_eq_det_schurComplementZeroRaw {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB00 : B 0 0 = 1) :
    B.det = (schurComplementZeroRaw B).det := by
  let elim : Finset (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun S i j ↦ if i ∈ S then B i j - B i 0 * B 0 j else B i j
  have elim_apply : ∀ (S : Finset (Fin (m + 1))) (i j : Fin (m + 1)),
      elim S i j = if i ∈ S then B i j - B i 0 * B 0 j else B i j := fun _ _ _ ↦ rfl
  have helim_det : ∀ S : Finset (Fin (m + 1)), 0 ∉ S → (elim S).det = B.det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have heq : elim ∅ = B := by ext i j; simp [elim_apply]
      rw [heq]
    | @insert a S ha ih =>
      intro h0
      have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self a S)
      have h0S : 0 ∉ S := fun h ↦ h0 (Finset.mem_insert_of_mem h)
      have hupd : elim (insert a S) =
          (elim S).updateRow a (elim S a + (-B a 0) • elim S 0) := by
        ext i j
        rcases eq_or_ne i a with rfl | hia
        · simp only [elim_apply, Finset.mem_insert_self, ↓reduceIte, Matrix.updateRow_self,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, h0S]
          ring
        · simp [elim_apply, hia]
      rw [hupd, Matrix.det_updateRow_add_smul_self _ ha0, ih h0S]
  let S₀ : Finset (Fin (m + 1)) := Finset.univ.erase 0
  have h0S₀ : 0 ∉ S₀ := Finset.notMem_erase 0 Finset.univ
  rw [← helim_det S₀ h0S₀, ← Matrix.det_transpose, Matrix.det_succ_row _ 0, Fin.sum_univ_succ]
  have h0_term : (-1 : ℝ) ^ (((0 : Fin (m + 1)) : ℕ) + ((0 : Fin (m + 1)) : ℕ)) * (elim S₀)ᵀ 0 0 *
      ((elim S₀)ᵀ.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det =
      (schurComplementZeroRaw B).det := by
    have h00 : (elim S₀)ᵀ 0 0 = 1 := by
      simp [Matrix.transpose_apply, elim_apply, h0S₀, hB00]
    simp only [Fin.val_zero, Nat.add_zero, pow_zero, one_mul, h00]
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    have hiS : i.succ ∈ S₀ := Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩
    simp [elim_apply, hiS, schurComplementZeroRaw_apply]
  have hrest : ∑ i : Fin m,
      (-1 : ℝ) ^ (((0 : Fin (m + 1)) : ℕ) + (i.succ : ℕ)) * (elim S₀)ᵀ 0 i.succ *
        ((elim S₀)ᵀ.submatrix (Fin.succAbove 0) (Fin.succAbove i.succ)).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hiS : i.succ ∈ S₀ := Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩
    have hzero : (elim S₀)ᵀ 0 i.succ = 0 := by
      simp only [Matrix.transpose_apply, elim_apply, hiS, ↓reduceIte, hB00]
      ring
    rw [hzero, mul_zero, zero_mul]
  rw [h0_term, hrest, add_zero]

/-- If `B` is positive semidefinite and `B 0 0 = 1`, then `schurComplementZeroRaw B` is positive
semidefinite. -/
theorem schurComplementZeroRaw_posSemidef {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB_psd : B.PosSemidef) (hB00 : B 0 0 = 1) :
    (schurComplementZeroRaw B).PosSemidef := by
  have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB_psd.isHermitian
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (schurComplementZeroRaw_isSymm hB_symm), fun x ↦ ?_⟩
  rw [star_trivial]
  let c : ℝ := - ∑ j : Fin m, B 0 j.succ * x j
  let y : Fin (m + 1) → ℝ := Fin.cons c x
  have hq := hB_psd.dotProduct_mulVec_nonneg y
  rw [star_trivial] at hq
  have hsc_apply : ∀ i j : Fin m,
      schurComplementZeroRaw B i j = B i.succ j.succ - B i.succ 0 * B 0 j.succ := fun _ _ ↦ rfl
  have hquad : y ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ (schurComplementZeroRaw B *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, y, Fin.cons_zero, Fin.cons_succ]
    have hrow0 : B 0 0 * c + ∑ j : Fin m, B 0 j.succ * x j = 0 := by
      rw [hB00, one_mul]
      simp [c]
    rw [hrow0, mul_zero, zero_add]
    have hsym_row : ∀ i : Fin m, B 0 i.succ = B i.succ 0 :=
      fun i ↦ congrFun (congrFun hB_symm i.succ) 0
    have hlhs : ∑ i : Fin m, x i * (B i.succ 0 * c + ∑ j : Fin m, B i.succ j.succ * x j) =
        ∑ i : Fin m, x i * (B i.succ 0 * c) +
          ∑ i : Fin m, ∑ j : Fin m, x i * (B i.succ j.succ * x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_add, Finset.mul_sum]
    have hrhs : ∑ i : Fin m, x i * ∑ j : Fin m, schurComplementZeroRaw B i j * x j =
        ∑ i : Fin m, ∑ j : Fin m, x i * (B i.succ j.succ * x j) -
          ∑ i : Fin m, ∑ j : Fin m, x i * (B i.succ 0 * B 0 j.succ * x j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsc_apply]
      ring
    change ∑ i : Fin m, x i * (B i.succ 0 * c + ∑ j : Fin m, B i.succ j.succ * x j) =
      ∑ i : Fin m, x i * ∑ j : Fin m, schurComplementZeroRaw B i j * x j
    rw [hlhs, hrhs]
    have hcross : ∑ i : Fin m, x i * (B i.succ 0 * c) =
        c * ∑ i : Fin m, B 0 i.succ * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsym_row i]
      ring
    have hcross2 : ∑ i : Fin m, ∑ j : Fin m, x i * (B i.succ 0 * B 0 j.succ * x j) =
        (∑ i : Fin m, B 0 i.succ * x i) * (∑ j : Fin m, B 0 j.succ * x j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym_row i]
      ring
    rw [hcross, hcross2]
    simp only [c]
    ring
  rwa [← hquad]

/-- Any principal minor of `schurComplementZeroRaw B` on `T : Finset (Fin m)` equals the principal
minor of `B` on `insert 0 (T.image Fin.succ)` whenever `B 0 0 = 1`. -/
theorem schurComplementZeroRaw_principalMinor {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB00 : B 0 0 = 1) (T : Finset (Fin m)) :
    (schurComplementZeroRaw B).principalMinor T =
      B.principalMinor (insert 0 (T.image Fin.succ)) := by
  set k : ℕ := T.card
  let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let U : Finset (Fin (m + 1)) := insert 0 (T.image Fin.succ)
  have hU_card : U.card = k + 1 := by
    have hnot0 : (0 : Fin (m + 1)) ∉ T.image Fin.succ := by simp
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (Fin.succ_injective m)]
  let eU : Fin (k + 1) ≃ U :=
    { toFun := Fin.cases ⟨0, Finset.mem_insert_self 0 _⟩
        (fun a ↦ ⟨(eT a).1.succ,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (eT a).2)⟩)
      invFun := fun x ↦
        if hx : x.1 = 0 then 0
        else (eT.symm ⟨x.1.pred hx, by
          rcases Finset.mem_insert.mp x.2 with h0 | himg
          · exact False.elim (hx h0)
          · rcases Finset.mem_image.mp himg with ⟨y, hy, hyx⟩
            have hy_eq : y = x.1.pred hx := by
              apply (Fin.succ_injective m)
              rw [hyx, Fin.succ_pred]
            exact hy_eq ▸ hy⟩).succ
      left_inv := fun a ↦ by
        refine Fin.cases ?_ (fun b ↦ ?_) a
        · simp
        · simp
      right_inv := fun x ↦ by
        by_cases hx : x.1 = 0
        · ext; simp [hx]
        · simp [hx] }
  let BU : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (principalSubmatrix B U).submatrix eU eU
  have hBU00 : BU 0 0 = 1 := by
    simp [BU, eU, hB00]
  have hSU : schurComplementZeroRaw BU =
      (principalSubmatrix (schurComplementZeroRaw B) T).submatrix eT eT := by
    ext a b
    simp [BU, eU, schurComplementZeroRaw_apply]
  have hdet1 : (principalSubmatrix (schurComplementZeroRaw B) T).det =
      (schurComplementZeroRaw BU).det := by
    rw [hSU, Matrix.det_submatrix_equiv_self]
  have hdet2 : (principalSubmatrix B U).det = BU.det :=
    (Matrix.det_submatrix_equiv_self eU (principalSubmatrix B U)).symm
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
  change (principalSubmatrix (schurComplementZeroRaw B) T).det = (principalSubmatrix B U).det
  rw [hdet1, hdet2, det_eq_det_schurComplementZeroRaw hBU00]

/-! ### 2. Explicit `3 × 3` Minors and Rank-One Perturbations of $G(k, k - 1)$ -/

/-- Determinant of a `3 × 3` matrix with off-diagonal signs `(+, +, -)` plus `a aᵀ`. -/
lemma det_threeByThree_sign_one_one_neg (a₁ a₂ a₃ : ℝ) :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![(1 : ℝ) + a₁ ^ 2, 1 + a₁ * a₂, 1 + a₁ * a₃],
        ![1 + a₂ * a₁, 1 + a₂ ^ 2, -1 + a₂ * a₃],
        ![1 + a₃ * a₁, -1 + a₃ * a₂, 1 + a₃ ^ 2]]
    M.det = 4 * (-a₁ * (a₂ + a₃) + a₂ * a₃ - 1) := by
  intro M
  rw [Matrix.det_fin_three]
  simp [M]
  ring

/-- Determinant of a `3 × 3` matrix with off-diagonal signs `(-, -, -)` plus `a aᵀ`. -/
lemma det_threeByThree_sign_neg_neg_neg (a₁ a₂ a₃ : ℝ) :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![(1 : ℝ) + a₁ ^ 2, -1 + a₁ * a₂, -1 + a₁ * a₃],
        ![-1 + a₂ * a₁, 1 + a₂ ^ 2, -1 + a₂ * a₃],
        ![-1 + a₃ * a₁, -1 + a₃ * a₂, 1 + a₃ ^ 2]]
    M.det = 4 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃ - 1) := by
  intro M
  rw [Matrix.det_fin_three]
  simp [M]
  ring

/-- Exact singularity criterion for `G(k, k - 1) + vecMulVec w w` (`3 ≤ k`). -/
theorem det_blekherman_pred_add_vecMulVec {k : ℕ} (hk : 3 ≤ k) (w : Fin k → ℝ) :
    ((blekhermanMatrix k (k - 1)).toMatrix + Matrix.vecMulVec w w).det = 0 ↔
      (∑ i : Fin k, w i) ^ 2 - ∑ i : Fin k, w i ^ 2 = ((k : ℝ) - 1) / ((k : ℝ) - 2) := by
  set m : ℕ := k - 1
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
    linarith
  let c : ℝ := (m : ℝ) / ((m : ℝ) - 1)
  have hc_pos : 0 < c := div_pos hm_pos hm1_pos
  let u : Fin k → ℝ := fun _ ↦ 1 / Real.sqrt (m : ℝ)
  have hG : (blekhermanMatrix k m).toMatrix =
      c • ((1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.vecMulVec u u) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul, u]
    have hsq : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) = 1 / (m : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hm_pos.le]
    by_cases hij : i = j
    · subst hij
      rw [blekhermanMatrix_toMatrix_apply_diag (by omega), Matrix.one_apply_eq, hsq]
      simp only [c]
      field_simp [hm_pos.ne', hm1_pos.ne']
    · rw [blekhermanMatrix_toMatrix_apply_offDiag hij, Matrix.one_apply_ne hij, hsq]
      simp only [c]
      field_simp [hm_pos.ne', hm1_pos.ne']
      ring
  set s : ℝ := w ⬝ᵥ w
  have hs_eq : s = ∑ i : Fin k, w i ^ 2 := by
    simp only [s, dotProduct, sq]
  have hs_nn : 0 ≤ s := by
    rw [hs_eq]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hcs_pos : 0 < c + s := by linarith
  let A : Matrix (Fin k) (Fin k) ℝ :=
    (1 : Matrix (Fin k) (Fin k) ℝ) + c⁻¹ • Matrix.vecMulVec w w
  let Ainv : Matrix (Fin k) (Fin k) ℝ :=
    (1 : Matrix (Fin k) (Fin k) ℝ) - (c + s)⁻¹ • Matrix.vecMulVec w w
  have hA_mul : A * Ainv = 1 := by
    ext i j
    simp only [A, Ainv, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, s,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    have hcs_inv : (c + w ⬝ᵥ w) * (c + w ⬝ᵥ w)⁻¹ = 1 := mul_inv_cancel₀ hcs_pos.ne'
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
    have hcoeff : c⁻¹ - (c + w ⬝ᵥ w)⁻¹ - c⁻¹ * ((c + w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ w)) = 0 := by
      calc c⁻¹ - (c + w ⬝ᵥ w)⁻¹ - c⁻¹ * ((c + w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ w)) =
            c⁻¹ - (c * c⁻¹ + c⁻¹ * (w ⬝ᵥ w)) * (c + w ⬝ᵥ w)⁻¹ := by rw [hcc]; ring
        _ = c⁻¹ * (1 - (c + w ⬝ᵥ w) * (c + w ⬝ᵥ w)⁻¹) := by ring
        _ = 0 := by rw [hcs_inv]; ring
    calc (1 : Matrix (Fin k) (Fin k) ℝ) i j + c⁻¹ * (w i * w j) -
          (c + w ⬝ᵥ w)⁻¹ * (w i * w j + c⁻¹ * (w i * (w ⬝ᵥ w * w j))) =
        (1 : Matrix (Fin k) (Fin k) ℝ) i j +
          (c⁻¹ - (c + w ⬝ᵥ w)⁻¹ - c⁻¹ * ((c + w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ w))) * (w i * w j) := by ring
      _ = (1 : Matrix (Fin k) (Fin k) ℝ) i j := by rw [hcoeff, zero_mul, add_zero]
  have hA_det : A.det = 1 + c⁻¹ * s := by
    have heq : A = 1 - Matrix.vecMulVec ((-c⁻¹) • w) w := by
      ext i j
      simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, TauCeti.det_one_sub_vecMulVec]
    simp only [s, dotProduct, Pi.smul_apply, smul_eq_mul, neg_mul]
    simp_rw [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfact : (blekhermanMatrix k m).toMatrix + Matrix.vecMulVec w w =
      c • (A * ((1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.vecMulVec (Ainv *ᵥ u) u)) := by
    have hAu : A * (Matrix.vecMulVec (Ainv *ᵥ u) u) = Matrix.vecMulVec u u := by
      rw [Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
    rw [hG, Matrix.mul_sub, Matrix.mul_one, hAu]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, A, smul_eq_mul]
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
    calc c * ((1 : Matrix (Fin k) (Fin k) ℝ) i j - Matrix.vecMulVec u u i j) +
          Matrix.vecMulVec w w i j
      _ = c * (1 : Matrix (Fin k) (Fin k) ℝ) i j - c * Matrix.vecMulVec u u i j +
            (c * c⁻¹) * Matrix.vecMulVec w w i j := by rw [hcc]; ring
      _ = c * ((1 : Matrix (Fin k) (Fin k) ℝ) i j +
            c⁻¹ * Matrix.vecMulVec w w i j - Matrix.vecMulVec u u i j) := by ring
  have hdet_full : ((blekhermanMatrix k m).toMatrix + Matrix.vecMulVec w w).det =
      c ^ k * ((c⁻¹ / (m : ℝ)) * ((∑ i : Fin k, w i) ^ 2 - (c + s))) := by
    rw [hfact, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hA_det,
      TauCeti.det_one_sub_vecMulVec]
    have huu : u ⬝ᵥ u = (k : ℝ) / (m : ℝ) := by
      simp only [dotProduct, u]
      have hsq : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) = 1 / (m : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hm_pos.le]
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have huw : u ⬝ᵥ w = (∑ i : Fin k, w i) / Real.sqrt (m : ℝ) := by
      simp only [dotProduct, u, one_div_mul_eq_div, Finset.sum_div]
    have huAinvu : u ⬝ᵥ (Ainv *ᵥ u) =
        (k : ℝ) / (m : ℝ) - (c + s)⁻¹ * ((∑ i : Fin k, w i) ^ 2 / (m : ℝ)) := by
      simp only [Ainv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, op_smul_eq_smul, huu]
      have hwu : w ⬝ᵥ u = u ⬝ᵥ w := dotProduct_comm w u
      rw [hwu, huw]
      have hsq : ((∑ i : Fin k, w i) / Real.sqrt (m : ℝ)) *
          ((∑ i : Fin k, w i) / Real.sqrt (m : ℝ)) = (∑ i : Fin k, w i) ^ 2 / (m : ℝ) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hm_pos.le, sq]
      rw [hsq]
    rw [huAinvu]
    congr 1
    have hkm : (k : ℝ) = (m : ℝ) + 1 := by
      simp only [m, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    rw [hkm]
    field_simp [hc_pos.ne', hcs_pos.ne', hm_pos.ne']
    ring
  rw [hdet_full]
  rw [mul_eq_zero, or_iff_right (by positivity : c ^ k ≠ 0), mul_eq_zero,
    or_iff_right (by positivity : c⁻¹ / (m : ℝ) ≠ 0)]
  have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by
    simp [m, Nat.cast_sub (by omega : 1 ≤ k)]
  simp only [c, sub_eq_zero]
  have hk2 : (k : ℝ) - 1 - 1 = (k : ℝ) - 2 := by ring
  rw [hm_cast, hk2, ← hs_eq]
  constructor <;> intro h <;> linarith

/-! ### 3. Off-Diagonal Bound and `k = 3` Base Case for Unit-Diagonal NLS Matrices -/

/-- Any unit-diagonal nonsingular matrix `B ∈ kPsdClosure n k` (`3 ≤ k ≤ n`) has `B i j ^ 2 < 1`
for all `i ≠ j`. -/
theorem abs_offDiag_lt_one_of_nls {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {B : Matrix.SymmFrobenius (Fin n)} (hB : B ∈ kPsdClosure n k)
    (hdiag : ∀ i : Fin n, B.toMatrix i i = 1) (hdet : B.toMatrix.det ≠ 0)
    {i j : Fin n} (hij : i ≠ j) :
    0 < 1 - B.toMatrix i j ^ 2 := by
  have h2 := two_by_two_minor_nonneg_of_mem_kPsdClosure (by omega) hkn hB hij
  rw [hdiag i, hdiag j, one_mul] at h2
  refine lt_of_le_of_ne h2 fun heq0 ↦ ?_
  have hsq1 : B.toMatrix i j ^ 2 = 1 := by linarith
  have hcol_dep : ∀ l : Fin n, B.toMatrix l i = B.toMatrix i j * B.toMatrix l j := by
    intro l
    have hsub3 : ({i, j, l} : Finset (Fin n)).card ≤ k := by
      have hins : ({i, j, l} : Finset (Fin n)) = insert l {i, j} := by
        ext x; simp [or_comm, or_left_comm]
      calc ({i, j, l} : Finset (Fin n)).card = (insert l ({i, j} : Finset (Fin n))).card := by
            rw [hins]
        _ ≤ ({i, j} : Finset (Fin n)).card + 1 := Finset.card_insert_le l {i, j}
        _ = 3 := by rw [Finset.card_pair hij]
        _ ≤ k := hk
    obtain ⟨T, hsubT, hT⟩ := Finset.exists_superset_card_eq hsub3
      (by rw [Fintype.card_fin]; exact hkn)
    have hBT_psd : (principalSubmatrix B.toMatrix T).PosSemidef := hB T hT
    have hiT : i ∈ T := hsubT (Finset.mem_insert_self i _)
    have hjT : j ∈ T := hsubT (Finset.mem_insert_of_mem (Finset.mem_insert_self j _))
    have hlT : l ∈ T := hsubT (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self l)))
    let v : T → ℝ := fun x ↦
      (if x = ⟨i, hiT⟩ then (1 : ℝ) else 0) + (if x = ⟨j, hjT⟩ then -B.toMatrix i j else 0)
    have hne_ij : (⟨i, hiT⟩ : T) ≠ ⟨j, hjT⟩ := fun h ↦ hij (Subtype.ext_iff.mp h)
    have hv_mul : ∀ x : T,
        (principalSubmatrix B.toMatrix T *ᵥ v) x =
          B.toMatrix x.1 i - B.toMatrix i j * B.toMatrix x.1 j := by
      intro x
      simp only [Matrix.mulVec, dotProduct, v, Matrix.submatrix_apply,
        mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hv_quad : star v ⬝ᵥ (principalSubmatrix B.toMatrix T *ᵥ v) = 0 := by
      rw [star_trivial]
      simp only [dotProduct, v, hv_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hdiag i, hdiag j,
        B.toMatrix_apply_comm j i]
      linear_combination -hsq1
    have hv_null := congrFun (hBT_psd.dotProduct_mulVec_zero_iff.mp hv_quad) ⟨l, hlT⟩
    rw [hv_mul ⟨l, hlT⟩, Pi.zero_apply] at hv_null
    linarith
  apply hdet
  rw [← Matrix.det_transpose,
    ← Matrix.det_updateRow_add_smul_self B.toMatrixᵀ hij (-B.toMatrix i j)]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun l ↦ ?_
  simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  linarith [hcol_dep l]

/-- Helper for `nls_diag_one_base_three`: sign pattern of the `(m × m)` `{±1}` matrix `C'`
arising from the Schur complement when `k = 3`. -/
private lemma sign_pattern_base_three {m : ℕ} (hm4 : 4 ≤ m)
    {C' : Matrix (Fin m) (Fin m) ℝ} (hC'_symm : C'.IsSymm)
    (hC'_diag : ∀ p : Fin m, C' p p = 1)
    (hC'_cases : ∀ p q : Fin m, C' p q = 1 ∨ C' p q = -1)
    (hC'_det : C'.det ≠ 0)
    {p₀ : Fin m} (hC'_row0 : ∀ p : Fin m, C' p₀ p = 1)
    {t : Fin m → ℝ}
    (htriple : ∀ {p q r : Fin m}, p ≠ q → p ≠ r → q ≠ r →
      Matrix.det (![![(1 : ℝ) + t p ^ 2, C' p q + t p * t q, C' p r + t p * t r],
          ![C' q p + t q * t p, 1 + t q ^ 2, C' q r + t q * t r],
          ![C' r p + t r * t p, C' r q + t r * t q, 1 + t r ^ 2]] :
          Matrix (Fin 3) (Fin 3) ℝ) = 0) :
    (∀ p q : Fin m, p ≠ q → p ≠ p₀ → q ≠ p₀ → C' p q = -1) ∧
      (∀ r : Fin m, t r ^ 2 = 1 / 3) ∧
      (∀ r : Fin m, r ≠ p₀ → t r = -t p₀) := by
  have heq_11m1 : ∀ {p q r : Fin m}, p ≠ q → p ≠ r → q ≠ r →
      C' p q = 1 → C' p r = 1 → C' q r = -1 →
      -t p * (t q + t r) + t q * t r = 1 := by
    intro p q r hpq hpr hqr hpq1 hpr1 hqr1
    have hdet0 := htriple hpq hpr hqr
    have hqp : C' q p = 1 := by rw [← hpq1]; exact congrFun (congrFun hC'_symm p) q
    have hrp : C' r p = 1 := by rw [← hpr1]; exact congrFun (congrFun hC'_symm p) r
    have hrq : C' r q = -1 := by rw [← hqr1]; exact congrFun (congrFun hC'_symm q) r
    have hmat_eq :
        (![![(1 : ℝ) + t p ^ 2, C' p q + t p * t q, C' p r + t p * t r],
           ![C' q p + t q * t p, 1 + t q ^ 2, C' q r + t q * t r],
           ![C' r p + t r * t p, C' r q + t r * t q, 1 + t r ^ 2]] :
          Matrix (Fin 3) (Fin 3) ℝ) =
        ![![(1 : ℝ) + t p ^ 2, 1 + t p * t q, 1 + t p * t r],
          ![1 + t q * t p, 1 + t q ^ 2, -1 + t q * t r],
          ![1 + t r * t p, -1 + t r * t q, 1 + t r ^ 2]] := by
      rw [hpq1, hpr1, hqr1, hqp, hrp, hrq]
    rw [hmat_eq, det_threeByThree_sign_one_one_neg] at hdet0
    linarith
  have heq_m1m1m1 : ∀ {p q r : Fin m}, p ≠ q → p ≠ r → q ≠ r →
      C' p q = -1 → C' p r = -1 → C' q r = -1 →
      t p * t q + t p * t r + t q * t r = 1 := by
    intro p q r hpq hpr hqr hpq1 hpr1 hqr1
    have hdet0 := htriple hpq hpr hqr
    have hqp : C' q p = -1 := by rw [← hpq1]; exact congrFun (congrFun hC'_symm p) q
    have hrp : C' r p = -1 := by rw [← hpr1]; exact congrFun (congrFun hC'_symm p) r
    have hrq : C' r q = -1 := by rw [← hqr1]; exact congrFun (congrFun hC'_symm q) r
    have hmat_eq :
        (![![(1 : ℝ) + t p ^ 2, C' p q + t p * t q, C' p r + t p * t r],
           ![C' q p + t q * t p, 1 + t q ^ 2, C' q r + t q * t r],
           ![C' r p + t r * t p, C' r q + t r * t q, 1 + t r ^ 2]] :
          Matrix (Fin 3) (Fin 3) ℝ) =
        ![![(1 : ℝ) + t p ^ 2, -1 + t p * t q, -1 + t p * t r],
          ![-1 + t q * t p, 1 + t q ^ 2, -1 + t q * t r],
          ![-1 + t r * t p, -1 + t r * t q, 1 + t r ^ 2]] := by
      rw [hpq1, hpr1, hqr1, hqp, hrp, hrq]
    rw [hmat_eq, det_threeByThree_sign_neg_neg_neg] at hdet0
    linarith
  have hC'_off : ∀ p q : Fin m, p ≠ q → p ≠ p₀ → q ≠ p₀ → C' p q = -1 := by
    intro p q hpq hp0 hq0
    rcases hC'_cases p q with hpq1 | hpqm1
    · exfalso
      by_cases hrow_eq : ∀ w : Fin m, C' p w = C' q w
      · exact hC'_det (Matrix.det_zero_of_row_eq hpq (funext hrow_eq))
      · push Not at hrow_eq
        obtain ⟨w, hw⟩ := hrow_eq
        have hw0 : w ≠ p₀ := by
          intro h
          rw [h] at hw
          have hp_sym : C' p p₀ = 1 := by
            rw [← hC'_row0 p]; exact congrFun (congrFun hC'_symm p₀) p
          have hq_sym : C' q p₀ = 1 := by
            rw [← hC'_row0 q]; exact congrFun (congrFun hC'_symm p₀) q
          exact hw (hp_sym.trans hq_sym.symm)
        have hwp : w ≠ p := fun h ↦ hw (by
          rw [h, hC'_diag p]
          have hqp : C' q p = 1 := by rw [← hpq1]; exact congrFun (congrFun hC'_symm p) q
          exact hqp.symm)
        have hwq : w ≠ q := fun h ↦ hw (by rw [h, hC'_diag q, hpq1])
        have hasym : ∀ {u₁ u₂ : Fin m}, u₁ ≠ u₂ → u₁ ≠ p₀ → u₂ ≠ p₀ →
            u₁ ≠ w → u₂ ≠ w → C' u₁ u₂ = 1 → C' u₁ w = -1 → C' u₂ w = 1 → False := by
          intro u₁ u₂ hu12 hu10 hu20 hu1w_ne' hu2w_ne' hu12_1 hu1w hu2w
          have he1 := heq_11m1 hu10.symm hw0.symm hu1w_ne' (hC'_row0 u₁) (hC'_row0 w) hu1w
          have hu21 : C' u₂ u₁ = 1 := by rw [← hu12_1]; exact congrFun (congrFun hC'_symm u₁) u₂
          have he2 := heq_11m1 hu12.symm hu2w_ne' hu1w_ne' hu21 hu2w hu1w
          have hsub : (t u₂ - t p₀) * (t u₁ + t w) = 0 := by linarith
          have hu1w_ne : t u₁ + t w ≠ 0 := fun h0 ↦ by
            have htw : t w = -t u₁ := by linarith
            rw [htw] at he1
            nlinarith [sq_nonneg (t u₁)]
          have htu2 : t u₂ = t p₀ :=
            sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hu1w_ne)
          by_cases hrow0 : ∀ z : Fin m, C' p₀ z = C' u₂ z
          · exact hC'_det (Matrix.det_zero_of_row_eq hu20.symm (funext hrow0))
          · push Not at hrow0
            obtain ⟨z, hz⟩ := hrow0
            have hz0 : z ≠ p₀ := fun h ↦ hz (by
              rw [h, hC'_row0 p₀]
              have hu20' : C' u₂ p₀ = 1 := by
                rw [← hC'_row0 u₂]; exact congrFun (congrFun hC'_symm p₀) u₂
              exact hu20'.symm)
            have hzu2 : z ≠ u₂ := fun h ↦ hz (by rw [h, hC'_row0 u₂, hC'_diag u₂])
            have hcu2z : C' u₂ z = -1 := by
              rcases hC'_cases u₂ z with h1 | hm1
              · exfalso; exact hz ((hC'_row0 z).trans h1.symm)
              · exact hm1
            have he3 := heq_11m1 hu20.symm hz0.symm hzu2.symm (hC'_row0 u₂) (hC'_row0 z) hcu2z
            rw [htu2] at he3
            nlinarith [sq_nonneg (t p₀)]
        rcases hC'_cases p w with hpw1 | hpwm1
        · rcases hC'_cases q w with hqw1 | hqwm1
          · exact hw (hpw1.trans hqw1.symm)
          · have hqp1 : C' q p = 1 := by rw [← hpq1]; exact congrFun (congrFun hC'_symm p) q
            exact hasym hpq.symm hq0 hp0 hwq.symm hwp.symm hqp1 hqwm1 hpw1
        · rcases hC'_cases q w with hqw1 | hqwm1
          · exact hasym hpq hp0 hq0 hwp.symm hwq.symm hpq1 hpwm1 hqw1
          · exact hw (hpwm1.trans hqwm1.symm)
    · exact hpqm1
  have herase_card : 3 ≤ (Finset.univ.erase p₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq herase_card
  let e3 : Fin 3 ≃ S3 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS3_card)).symm
  let q₁ : Fin m := (e3 0).1
  let q₂ : Fin m := (e3 1).1
  let q₃ : Fin m := (e3 2).1
  have hq10 : q₁ ≠ p₀ := (Finset.mem_erase.mp (hS3_sub (e3 0).2)).1
  have hq20 : q₂ ≠ p₀ := (Finset.mem_erase.mp (hS3_sub (e3 1).2)).1
  have hq30 : q₃ ≠ p₀ := (Finset.mem_erase.mp (hS3_sub (e3 2).2)).1
  have hq12 : q₁ ≠ q₂ := fun h ↦ by
    have := e3.injective (Subtype.ext h); simp at this
  have hq13 : q₁ ≠ q₃ := fun h ↦ by
    have := e3.injective (Subtype.ext h); simp at this
  have hq23 : q₂ ≠ q₃ := fun h ↦ by
    have := e3.injective (Subtype.ext h); simp at this
  have h123 := heq_m1m1m1 hq12 hq13 hq23
    (hC'_off q₁ q₂ hq12 hq10 hq20) (hC'_off q₁ q₃ hq13 hq10 hq30) (hC'_off q₂ q₃ hq23 hq20 hq30)
  have h012 := heq_11m1 hq10.symm hq20.symm hq12 (hC'_row0 q₁) (hC'_row0 q₂)
    (hC'_off q₁ q₂ hq12 hq10 hq20)
  have h013 := heq_11m1 hq10.symm hq30.symm hq13 (hC'_row0 q₁) (hC'_row0 q₃)
    (hC'_off q₁ q₃ hq13 hq10 hq30)
  have h023 := heq_11m1 hq20.symm hq30.symm hq23 (hC'_row0 q₂) (hC'_row0 q₃)
    (hC'_off q₂ q₃ hq23 hq20 hq30)
  have htq1_ne0 : t q₁ ≠ t p₀ := fun h ↦ by rw [h] at h012; nlinarith [sq_nonneg (t p₀)]
  have htq2_ne0 : t q₂ ≠ t p₀ := fun h ↦ by rw [h] at h012; nlinarith [sq_nonneg (t p₀)]
  have htq23 : t q₂ = t q₃ := by
    have hsub : (t q₂ - t q₃) * (t q₁ - t p₀) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr htq1_ne0))
  have htq13 : t q₁ = t q₃ := by
    have hsub : (t q₁ - t q₃) * (t q₂ - t p₀) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr htq2_ne0))
  have htq3_sq : t q₃ ^ 2 = 1 / 3 := by
    rw [htq13, htq23] at h123
    linarith [sq (t q₃)]
  have htq1_sq : t q₁ ^ 2 = 1 / 3 := by rw [htq13]; exact htq3_sq
  have htq1_ne : t q₁ ≠ 0 := fun h ↦ by rw [h] at htq1_sq; norm_num at htq1_sq
  have ht0_eq : t p₀ = -t q₁ := by
    have hq12_eq : t q₂ = t q₁ := htq23.trans htq13.symm
    rw [hq12_eq] at h012
    have h2 : 2 * t q₁ * (t p₀ + t q₁) = 0 := by linarith [sq (t q₁)]
    have hsum0 : t p₀ + t q₁ = 0 :=
      (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero htq1_ne)
    linarith
  have ht_all : ∀ r : Fin m, r ≠ p₀ → t r = t q₁ := by
    intro r hr0
    rcases eq_or_ne r q₁ with rfl | hr1
    · rfl
    · have h01r := heq_11m1 hq10.symm hr0.symm hr1.symm (hC'_row0 q₁) (hC'_row0 r)
        (hC'_off q₁ r hr1.symm hq10 hr0)
      rw [ht0_eq] at h01r
      have h2 : 2 * t q₁ * (t r - t q₁) = 0 := by linarith [sq (t q₁)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero htq1_ne))
  refine ⟨hC'_off, fun r ↦ ?_, fun r hr0 ↦ ?_⟩
  · rcases eq_or_ne r p₀ with rfl | hr0
    · rw [ht0_eq]; linarith
    · rw [ht_all r hr0]; exact htq1_sq
  · rw [ht_all r hr0, ht0_eq, neg_neg]

/-- Base case `k = 3` (`5 ≤ n`): every unit-diagonal nonsingular matrix `B ∈ kPsdClosure n 3`
with vanishing `3 × 3` principal minors is `{±1}`-diagonally congruent to `blekhermanMatrix n 3`. -/
theorem nls_diag_one_base_three {n : ℕ} (hn : 5 ≤ n)
    {B : Matrix.SymmFrobenius (Fin n)} (hB : B ∈ kPsdClosure n 3)
    (hdiag : ∀ i : Fin n, B.toMatrix i i = 1)
    (hminor : ∀ s : Finset (Fin n), s.card = 3 → B.toMatrix.principalMinor s = 0)
    (hdet : B.toMatrix.det ≠ 0) :
    ∃ ε : Fin n → ℝ, (∀ i : Fin n, ε i ^ 2 = 1) ∧ congrDiag ε B = blekhermanMatrix n 3 := by
  set m : ℕ := n - 1
  have hm4 : 4 ≤ m := by omega
  let e0 : Fin (m + 1) ≃ Fin n := finCongr (by omega)
  let B₀ : Matrix.SymmFrobenius (Fin (m + 1)) :=
    Matrix.SymmFrobenius.ofIsSymm (B.toMatrix.submatrix e0 e0) (B.isSymm_toMatrix.submatrix e0)
  let s₀ : Fin (m + 1) → ℝ :=
    fun i ↦ if i = 0 then 1 else if B₀.toMatrix 0 i ≤ 0 then 1 else -1
  have hs₀_sq : ∀ i : Fin (m + 1), s₀ i ^ 2 = 1 := fun i ↦ by
    simp only [s₀]; split_ifs <;> norm_num
  have hs₀_ne : ∀ i : Fin (m + 1), s₀ i ≠ 0 := fun i h ↦ by
    have := hs₀_sq i; rw [h] at this; norm_num at this
  let B₁ : Matrix.SymmFrobenius (Fin (m + 1)) := congrDiag s₀ B₀
  have hB₁_mem : B₁ ∈ kPsdClosure (m + 1) 3 :=
    (congrDiag_mem_kPsdClosure_iff hs₀_ne).mpr (submatrix_mem_kPsdClosure hB e0.injective)
  have hB₁_diag : ∀ i : Fin (m + 1), B₁.toMatrix i i = 1 := fun i ↦ by
    simp only [B₁, congrDiag_toMatrix_apply, B₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.submatrix_apply, hdiag (e0 i), mul_one]
    rw [← sq]
    exact hs₀_sq i
  have hB₁_det : B₁.toMatrix.det ≠ 0 := by
    rw [congrDiag_det]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) ?_
    · rw [hs₀_sq i]; exact one_ne_zero
    · change (B.toMatrix.submatrix e0 e0).det ≠ 0
      rwa [Matrix.det_submatrix_equiv_self]
  have hB₁_minor : ∀ s : Finset (Fin (m + 1)), s.card = 3 → B₁.toMatrix.principalMinor s = 0 := by
    intro s hs
    rw [Matrix.principalMinor_def]
    change (principalSubmatrix B₁.toMatrix s).det = 0
    have hsub : principalSubmatrix B₁.toMatrix s =
        Matrix.diagonal (fun x : s ↦ s₀ x.1) *
          principalSubmatrix (B.toMatrix.submatrix e0 e0) s *
          Matrix.diagonal (fun x : s ↦ s₀ x.1) := by
      ext x y
      simp [B₁, B₀, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hsub, Matrix.det_mul, Matrix.det_mul]
    have hB_min : (principalSubmatrix (B.toMatrix.submatrix e0 e0) s).det = 0 := by
      let t : Finset (Fin n) := s.image e0
      have ht : t.card = 3 := by rw [Finset.card_image_of_injective _ e0.injective, hs]
      let et : s ≃ t :=
        ⟨fun x ↦ ⟨e0 x.1, Finset.mem_image_of_mem _ x.2⟩,
         fun y ↦ ⟨e0.symm y.1, by
           rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
           have : x = e0.symm y.1 := (e0.symm_apply_eq.mpr hxy.symm).symm
           exact this ▸ hx⟩,
         fun x ↦ by ext; simp, fun y ↦ by ext; simp⟩
      have heq_t : principalSubmatrix (B.toMatrix.submatrix e0 e0) s =
          (principalSubmatrix B.toMatrix t).submatrix et et := rfl
      rw [heq_t, Matrix.det_submatrix_equiv_self, ← Matrix.principalMinor_def]
      exact hminor t ht
    rw [hB_min, mul_zero, zero_mul]
  have hB₁_row0 : ∀ j : Fin m, B₁.toMatrix 0 j.succ ≤ 0 := fun j ↦ by
    simp only [B₁, congrDiag_toMatrix_apply, s₀, ↓reduceIte, Fin.succ_ne_zero, one_mul]
    split_ifs with hle
    · linarith
    · push Not at hle; linarith
  let a : Fin m → ℝ := fun j ↦ -B₁.toMatrix 0 j.succ
  have ha_nn : ∀ j : Fin m, 0 ≤ a j := fun j ↦ neg_nonneg.mpr (hB₁_row0 j)
  have hu_sq_pos : ∀ j : Fin m, 0 < 1 - a j ^ 2 := fun j ↦ by
    have h1 := abs_offDiag_lt_one_of_nls (le_refl 3) (by omega) hB₁_mem hB₁_diag hB₁_det
      (Fin.succ_ne_zero j).symm
    have ha_sq : a j ^ 2 = B₁.toMatrix 0 j.succ ^ 2 := by simp [a]
    linarith
  let u : Fin m → ℝ := fun j ↦ Real.sqrt (1 - a j ^ 2)
  have hu_pos : ∀ j : Fin m, 0 < u j := fun j ↦ Real.sqrt_pos.mpr (hu_sq_pos j)
  have hu_sq : ∀ j : Fin m, u j ^ 2 = 1 - a j ^ 2 :=
    fun j ↦ Real.sq_sqrt (hu_sq_pos j).le
  let S : Matrix (Fin m) (Fin m) ℝ := schurComplementZeroRaw B₁.toMatrix
  have hS_symm : S.IsSymm := schurComplementZeroRaw_isSymm B₁.isSymm_toMatrix
  have hS_det : S.det ≠ 0 := by
    rw [← det_eq_det_schurComplementZeroRaw (hB₁_diag 0)]
    exact hB₁_det
  have hS_diag : ∀ j : Fin m, S j j = u j ^ 2 := fun j ↦ by
    simp only [S, schurComplementZeroRaw_apply, hB₁_diag j.succ, hu_sq j]
    rw [B₁.toMatrix_apply_comm j.succ 0]
    simp only [a]
    ring
  have hS_minor2 : ∀ p q : Fin m, p ≠ q → S p p * S q q - S p q ^ 2 = 0 := by
    intro p q hpq
    have hmin0 := schurComplementZeroRaw_principalMinor (hB₁_diag 0) ({p, q} : Finset (Fin m))
    have hcard3 :
        (insert (0 : Fin (m + 1)) (({p, q} : Finset (Fin m)).image Fin.succ)).card = 3 := by
      have hnot0 : (0 : Fin (m + 1)) ∉ ({p, q} : Finset (Fin m)).image Fin.succ := by
        simp [eq_comm, Fin.succ_ne_zero]
      rw [Finset.card_insert_of_notMem hnot0,
        Finset.card_image_of_injective _ (Fin.succ_injective m), Finset.card_pair hpq]
    rw [hB₁_minor _ hcard3, Matrix.principalMinor_def] at hmin0
    let e2 : Fin 2 ≃ ({p, q} : Finset (Fin m)) :=
      { toFun := ![⟨p, Finset.mem_insert_self p {q}⟩,
          ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩]
        invFun := fun x ↦ if x.1 = p then 0 else 1
        left_inv := fun z ↦ by match z with | 0 => simp | 1 => simp [hpq.symm]
        right_inv := fun x ↦ by
          rcases Finset.mem_insert.mp x.2 with h1 | h2
          · ext; simp [h1]
          · rw [Finset.mem_singleton] at h2; ext; simp [h2, hpq.symm] }
    rw [← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two] at hmin0
    have hsym : S q p = S p q := congrFun (congrFun hS_symm p) q
    have hmin0' : S p p * S q q - S p q * S q p = 0 := by
      simpa [S, Matrix.submatrix_apply, e2] using hmin0
    rw [hsym] at hmin0'
    linarith [sq (S p q)]
  let C : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun p q : Fin m ↦ if p = q then 1 else S p q / (u p * u q)
  have hC_symm : C.IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, C, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hqp : q ≠ p := Ne.symm hpq
      simp only [hpq, hqp, ↓reduceIte]
      have hsym : S q p = S p q := congrFun (congrFun hS_symm p) q
      rw [hsym, mul_comm (u q) (u p)]
  have hC_sq : ∀ p q : Fin m, C p q ^ 2 = 1 := by
    intro p q
    simp only [C, Matrix.of_apply]
    split_ifs with hpq
    · norm_num
    · have hm2 := hS_minor2 p q hpq
      rw [hS_diag p, hS_diag q] at hm2
      have hup : u p ≠ 0 := (hu_pos p).ne'
      have huq : u q ≠ 0 := (hu_pos q).ne'
      rw [div_pow, mul_pow,
        div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 hup) (pow_ne_zero 2 huq))]
      linarith
  have hS_from_C : ∀ p q : Fin m, S p q = u p * C p q * u q := by
    intro p q
    simp only [C, Matrix.of_apply]
    split_ifs with hpq
    · subst hpq; rw [hS_diag p]; ring
    · field_simp [(hu_pos p).ne', (hu_pos q).ne']
  have hC_det : C.det ≠ 0 := by
    have hS_eq : S = Matrix.diagonal u * C * Matrix.diagonal u := by
      ext p q
      simp [Matrix.mul_apply, Matrix.diagonal_apply, hS_from_C p q]
    rw [hS_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hS_det
    intro hC0
    rw [hC0, mul_zero, zero_mul] at hS_det
    exact hS_det rfl
  let p₀ : Fin m := ⟨0, by omega⟩
  let η : Fin m → ℝ := fun p ↦ if p = p₀ then 1 else C p₀ p
  have hη_sq : ∀ p : Fin m, η p ^ 2 = 1 := fun p ↦ by
    simp only [η]; split_ifs
    · norm_num
    · exact hC_sq p₀ p
  have hη_ne : ∀ p : Fin m, η p ≠ 0 := fun p h ↦ by
    have := hη_sq p; rw [h] at this; norm_num at this
  let s₁ : Fin (m + 1) → ℝ := Fin.cases 1 η
  have hs₁_sq : ∀ i : Fin (m + 1), s₁ i ^ 2 = 1 := fun i ↦ by
    refine Fin.cases ?_ (fun p ↦ ?_) i
    · simp [s₁]
    · simp [s₁, hη_sq p]
  let B₂ : Matrix.SymmFrobenius (Fin (m + 1)) := congrDiag s₁ B₁
  have hB₂_minor : ∀ s : Finset (Fin (m + 1)), s.card = 3 → B₂.toMatrix.principalMinor s = 0 := by
    intro s hs
    rw [Matrix.principalMinor_def]
    change (principalSubmatrix B₂.toMatrix s).det = 0
    have hsub : principalSubmatrix B₂.toMatrix s =
        Matrix.diagonal (fun x : s ↦ s₁ x.1) *
          principalSubmatrix B₁.toMatrix s *
          Matrix.diagonal (fun x : s ↦ s₁ x.1) := by
      ext x y
      simp [B₂, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hsub, Matrix.det_mul, Matrix.det_mul, ← Matrix.principalMinor_def,
      hB₁_minor s hs, mul_zero, zero_mul]
  let C' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun p q : Fin m ↦ η p * C p q * η q
  have hC'_symm : C'.IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, C', Matrix.of_apply]
    have hsym : C q p = C p q := congrFun (congrFun hC_symm p) q
    rw [hsym]; ring
  have hC'_diag : ∀ p : Fin m, C' p p = 1 := fun p ↦ by
    simp only [C', Matrix.of_apply, C, ↓reduceIte]
    calc η p * 1 * η p = η p ^ 2 := by ring
      _ = 1 := hη_sq p
  have hC'_row0 : ∀ p : Fin m, C' p₀ p = 1 := fun p ↦ by
    simp only [C', Matrix.of_apply, η, ↓reduceIte, one_mul]
    split_ifs with hp0
    · subst hp0; simp [C]
    · have := hC_sq p₀ p
      linarith [sq (C p₀ p)]
  have hC'_cases : ∀ p q : Fin m, C' p q = 1 ∨ C' p q = -1 := by
    intro p q
    refine sq_eq_one_iff.mp ?_
    simp only [C', Matrix.of_apply]
    calc (η p * C p q * η q) ^ 2 = η p ^ 2 * C p q ^ 2 * η q ^ 2 := by ring
      _ = 1 * 1 * 1 := by rw [hη_sq p, hC_sq p q, hη_sq q]
      _ = 1 := by ring
  have hC'_det : C'.det ≠ 0 := by
    have hC'_eq : C' = Matrix.diagonal η * C * Matrix.diagonal η := by
      ext p q
      simp [C', Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hC'_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hη_ne p) hC_det)
      (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hη_ne p)
  let t : Fin m → ℝ := fun p ↦ η p * a p / u p
  have hB₂_entry : ∀ p q : Fin m,
      B₂.toMatrix p.succ q.succ = u p * u q * (C' p q + t p * t q) := by
    intro p q
    have hSpq : S p q = B₁.toMatrix p.succ q.succ - a p * a q := by
      simp only [S, schurComplementZeroRaw_apply, a]
      rw [B₁.toMatrix_apply_comm p.succ 0]
      ring
    have hS_eq := hS_from_C p q
    rw [hSpq] at hS_eq
    have hup : u p ≠ 0 := (hu_pos p).ne'
    have huq : u q ≠ 0 := (hu_pos q).ne'
    simp only [B₂, congrDiag_toMatrix_apply, s₁, Fin.cases_succ, C', Matrix.of_apply, t]
    have hB₁_pq : B₁.toMatrix p.succ q.succ = u p * C p q * u q + a p * a q := by linarith
    rw [hB₁_pq]
    field_simp [hup, huq]
  have htriple : ∀ {p q r : Fin m}, p ≠ q → p ≠ r → q ≠ r →
      let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
        ![![(1 : ℝ) + t p ^ 2, C' p q + t p * t q, C' p r + t p * t r],
          ![C' q p + t q * t p, 1 + t q ^ 2, C' q r + t q * t r],
          ![C' r p + t r * t p, C' r q + t r * t q, 1 + t r ^ 2]]
      M3.det = 0 := by
    intro p q r hpq hpr hqr M3
    let T3 : Finset (Fin (m + 1)) := {p.succ, q.succ, r.succ}
    have hpq' : p.succ ≠ q.succ := (Fin.succ_injective m).ne hpq
    have hpr' : p.succ ≠ r.succ := (Fin.succ_injective m).ne hpr
    have hqr' : q.succ ≠ r.succ := (Fin.succ_injective m).ne hqr
    have hT3 : T3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hqr']
      simp [hpq', hpr']
    have hmin3 := hB₂_minor T3 hT3
    rw [Matrix.principalMinor_def] at hmin3
    let vp : T3 := ⟨p.succ, Finset.mem_insert_self _ _⟩
    let vq : T3 := ⟨q.succ, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    let vr : T3 := ⟨r.succ, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))⟩
    let e3 : Fin 3 ≃ T3 :=
      { toFun := ![vp, vq, vr]
        invFun := fun x ↦ if x.1 = p.succ then 0 else if x.1 = q.succ then 1 else 2
        left_inv := fun z ↦ by
          match z with
          | 0 => simp [vp]
          | 1 => simp [vq, hpq'.symm]
          | 2 => simp [vr, hpr'.symm, hqr'.symm]
        right_inv := fun x ↦ by
          rcases Finset.mem_insert.mp x.2 with h1 | h23
          · ext; simp [vp, h1]
          · rcases Finset.mem_insert.mp h23 with h2 | h3
            · ext; simp [vq, h2, hpq'.symm]
            · rw [Finset.mem_singleton] at h3
              ext; simp [vr, h3, hpr'.symm, hqr'.symm] }
    rw [← Matrix.det_submatrix_equiv_self e3] at hmin3
    let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![(1 : ℝ) + t p ^ 2, C' p q + t p * t q, C' p r + t p * t r],
        ![C' q p + t q * t p, 1 + t q ^ 2, C' q r + t q * t r],
        ![C' r p + t r * t p, C' r q + t r * t q, 1 + t r ^ 2]]
    let du : Fin 3 → ℝ := ![u p, u q, u r]
    have hsub3 : (principalSubmatrix B₂.toMatrix T3).submatrix e3 e3 =
        Matrix.diagonal du * M3 * Matrix.diagonal du := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        (simp [e3, vp, vq, vr, M3, du, hB₂_entry, hC'_diag p, hC'_diag q, hC'_diag r]
         ring)
    rw [hsub3, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hmin3
    have hdu_ne : (∏ i : Fin 3, du i) ≠ 0 := by
      simp [du, Fin.prod_univ_three, (hu_pos p).ne', (hu_pos q).ne', (hu_pos r).ne']
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmin3).resolve_right hdu_ne)).resolve_left hdu_ne
  obtain ⟨hC'_off, ht_sq, ht_opp⟩ :=
    sign_pattern_base_three hm4 hC'_symm hC'_diag hC'_cases hC'_det hC'_row0 htriple
  have ha_half : ∀ r : Fin m, a r = 1 / 2 := by
    intro r
    have htr_sq : t r ^ 2 = 1 / 3 := ht_sq r
    have har_sq : a r ^ 2 / (1 - a r ^ 2) = 1 / 3 := by
      have h1 : t r ^ 2 = a r ^ 2 / u r ^ 2 := by
        simp only [t, div_pow, mul_pow, hη_sq r, one_mul]
      rw [h1, hu_sq r] at htr_sq
      exact htr_sq
    have h4 : (2 * a r) ^ 2 = 1 := by
      rw [div_eq_div_iff (hu_sq_pos r).ne' three_ne_zero] at har_sq
      linarith
    rcases sq_eq_one_iff.mp h4 with hp | hm'
    · linarith
    · linarith [ha_nn r]
  have ht0_pos : 0 < t p₀ := by
    simp only [t, η, ↓reduceIte, one_mul, ha_half p₀]
    exact div_pos (by norm_num) (hu_pos p₀)
  have hη_neg : ∀ r : Fin m, r ≠ p₀ → η r = -1 := by
    intro r hr0
    have htr_neg : t r < 0 := by rw [ht_opp r hr0]; linarith
    rcases sq_eq_one_iff.mp (hη_sq r) with h1 | hm1
    · exfalso
      have hpos : 0 < t r := by
        simp only [t, h1, one_mul, ha_half r]
        exact div_pos (by norm_num) (hu_pos r)
      linarith
    · exact hm1
  have hB₁_is_G3 : B₁ = blekhermanMatrix (m + 1) 3 := by
    ext i j
    refine Fin.cases ?_ (fun p ↦ ?_) i
    · refine Fin.cases ?_ (fun q ↦ ?_) j
      · rw [hB₁_diag 0, blekhermanMatrix_toMatrix_apply_diag (by omega)]
      · rw [blekhermanMatrix_toMatrix_apply_offDiag (Fin.succ_ne_zero q).symm]
        have := ha_half q
        simp only [a] at this
        linarith
    · refine Fin.cases ?_ (fun q ↦ ?_) j
      · rw [blekhermanMatrix_toMatrix_apply_offDiag (Fin.succ_ne_zero p),
          B₁.toMatrix_apply_comm p.succ 0]
        have := ha_half p
        simp only [a] at this
        linarith
      · by_cases hpq : p = q
        · subst hpq
          rw [hB₁_diag p.succ, blekhermanMatrix_toMatrix_apply_diag (by omega)]
        · have hpq' : p.succ ≠ q.succ := (Fin.succ_injective m).ne hpq
          rw [blekhermanMatrix_toMatrix_apply_offDiag hpq']
          have hSpq : S p q = B₁.toMatrix p.succ q.succ - a p * a q := by
            simp only [S, schurComplementZeroRaw_apply, a]
            rw [B₁.toMatrix_apply_comm p.succ 0]
            ring
          have hS_eq := hS_from_C p q
          rw [hSpq] at hS_eq
          have hCpq : C p q = -1 := by
            have hC'pq : C' p q = η p * C p q * η q := rfl
            rcases eq_or_ne p p₀ with rfl | hp0
            · have hq0 : q ≠ p₀ := Ne.symm hpq
              have hC'0q := hC'_row0 q
              rw [hC'pq, hη_neg q hq0] at hC'0q
              simp only [η, ↓reduceIte, one_mul] at hC'0q
              linarith
            · rcases eq_or_ne q p₀ with rfl | hq0
              · have hC'p0 : C' p p₀ = 1 := by
                  rw [← hC'_row0 p]; exact congrFun (congrFun hC'_symm p₀) p
                rw [hC'pq, hη_neg p hp0] at hC'p0
                simp only [η, ↓reduceIte, mul_one] at hC'p0
                linarith
              · have hC'm1 := hC'_off p q hpq hp0 hq0
                rw [hC'pq, hη_neg p hp0, hη_neg q hq0] at hC'm1
                linarith
          have hup_eq : u p = Real.sqrt (3 / 4) := by
            simp only [u, ha_half p]; norm_num
          have huq_eq : u q = Real.sqrt (3 / 4) := by
            simp only [u, ha_half q]; norm_num
          have hu_prod : u p * u q = 3 / 4 := by
            rw [hup_eq, huq_eq, Real.mul_self_sqrt (by norm_num)]
          rw [hCpq, ha_half p, ha_half q] at hS_eq
          linarith
  refine ⟨fun idx ↦ s₀ (e0.symm idx), fun idx ↦ hs₀_sq (e0.symm idx), ?_⟩
  ext idx₁ idx₂
  have h1 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hB₁_is_G3)
    (e0.symm idx₁)) (e0.symm idx₂)
  simp only [B₁, congrDiag_toMatrix_apply, B₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
  rw [congrDiag_toMatrix_apply, h1]
  exact congrFun (congrFun (blekhermanMatrix_submatrix e0.symm.injective) idx₁) idx₂

end Papers.arxiv_2405_01208
