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

public import Papers.arxiv_2405_01208.MainTheorems
public import Papers.arxiv_2405_01208.SchurComplementReduction

import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Non-Singular Locally Singular (NLS) Matrices and Corollary 3

This module formalizes Blekherman et al.'s (2022, Theorem 2.4) diagonal-congruence classification
of non-singular locally singular (`IsNLSMatrix`) matrices to $G(n, k)$ and deduces Corollary 3
of Bhardwaj, Narayanan, and Pathapati (`arXiv:2405.01208`): every
NLS matrix in $\mathcal{S}_+^{n,k}$ ($n \ge 5$, $3 \le k \le n - 2$) spans an extreme ray of
$\mathcal{S}_+^{n,k}$.

## Main declarations

* `Papers.arxiv_2405_01208.isNLSMatrix_exists_diag_congr_blekhermanMatrix`: Blekherman et al.
  (2022, Theorem 2.4), every `IsNLSMatrix k M` is diagonally congruent to `blekhermanMatrix n k`.
* `isNLSMatrix_spansExtremeRay`: Corollary 3, every NLS matrix spans an extreme ray of
  `kPsdClosure n k`.
* `Papers.arxiv_2405_01208.blekhermanMatrix_five_three_isNLSMatrix`: non-vacuity witness that
  $G(5, 3)$ satisfies `IsNLSMatrix 3` and spans an extreme ray of $\mathcal{S}_+^{5,3}$.
* `Papers.arxiv_2405_01208.blekhermanMatrix_three_two_mem_sdiff_psdCone`: witness that
  $G(3, 2) \in \mathcal{S}_+^{3,2} \setminus \mathcal{S}_+^3$ is a non-PSD extreme ray.

## Source correspondence

* `main.tex` (`arXiv:2405.01208`):
  - Definition 2 (`NLS Matrix`, line 216) -> `IsNLSMatrix`
  - Blekherman et al. (2022) Theorem 2.4 (line 219) ->
    `isNLSMatrix_exists_diag_congr_blekhermanMatrix`
  - Corollary 3 (`\label{cor:NLSextremerays}`, lines 221–224, 953–976) ->
    `isNLSMatrix_spansExtremeRay`

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_01208

open Matrix Finset

/-! ### 1. Inductive Diagonal-Sign Classification for Unit-Diagonal NLS Matrices -/

private theorem nls_diag_one_inductive :
    ∀ {k n : ℕ}, 3 ≤ k → k + 2 ≤ n →
      ∀ {B : Matrix.SymmFrobenius (Fin n)}, B ∈ kPsdClosure n k →
        (∀ i : Fin n, B.toMatrix i i = 1) →
        (∀ s : Finset (Fin n), s.card = k → B.toMatrix.principalMinor s = 0) →
        B.toMatrix.det ≠ 0 →
        ∃ ε : Fin n → ℝ, (∀ i : Fin n, ε i ^ 2 = 1) ∧ congrDiag ε B = blekhermanMatrix n k := by
  intro k n hk
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    intro h5n B hB hdiag hminor hdet
    exact nls_diag_one_base_three h5n hB hdiag hminor hdet
  | succ k hk ih =>
    intro hkn B hB hdiag hminor hdet
    set m : ℕ := n - 1
    have hkm : k + 2 ≤ m := by omega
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
    have hB₁_mem : B₁ ∈ kPsdClosure (m + 1) (k + 1) :=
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
    have hB₁_minor :
        ∀ s : Finset (Fin (m + 1)), s.card = k + 1 → B₁.toMatrix.principalMinor s = 0 := by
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
        have ht : t.card = k + 1 := by rw [Finset.card_image_of_injective _ e0.injective, hs]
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
      have h1 := abs_offDiag_lt_one_of_nls (by omega) (by omega) hB₁_mem hB₁_diag hB₁_det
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
    let S₀ : Matrix.SymmFrobenius (Fin m) := Matrix.SymmFrobenius.ofIsSymm S hS_symm
    let uinv : Fin m → ℝ := fun j ↦ (u j)⁻¹
    have huinv_ne : ∀ j : Fin m, uinv j ≠ 0 := fun j ↦ inv_ne_zero (hu_pos j).ne'
    let S₁ : Matrix.SymmFrobenius (Fin m) := congrDiag uinv S₀
    have hS₁_mem : S₁ ∈ kPsdClosure m k := by
      refine (congrDiag_mem_kPsdClosure_iff huinv_ne).mpr fun T hT ↦ ?_
      let U : Finset (Fin (m + 1)) := insert 0 (T.image Fin.succ)
      have hU_card : U.card = k + 1 := by
        have hnot0 : (0 : Fin (m + 1)) ∉ T.image Fin.succ := by simp
        rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (Fin.succ_injective m), hT]
      let eT : Fin k ≃ T :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hT)).symm
      let eU : Fin (k + 1) ≃ U :=
        { toFun := Fin.cases ⟨0, Finset.mem_insert_self 0 _⟩
            (fun b ↦ ⟨(eT b).1.succ,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (eT b).2)⟩)
          invFun := fun x ↦
            if hx : x.1 = 0 then 0
            else (eT.symm ⟨x.1.pred hx, by
              rcases Finset.mem_insert.mp x.2 with h0 | himg
              · exact False.elim (hx h0)
              · rcases Finset.mem_image.mp himg with ⟨y, hy, hyx⟩
                have hy_eq : y = x.1.pred hx := by
                  apply (Fin.succ_injective m); rw [hyx, Fin.succ_pred]
                exact hy_eq ▸ hy⟩).succ
          left_inv := fun b ↦ by
            refine Fin.cases ?_ (fun c ↦ ?_) b
            · simp
            · simp
          right_inv := fun x ↦ by
            by_cases hx : x.1 = 0
            · ext; simp [hx]
            · simp [hx] }
      have hBU_psd : ((principalSubmatrix B₁.toMatrix U).submatrix eU eU).PosSemidef :=
        (hB₁_mem U hU_card).submatrix eU
      have hBU00 : ((principalSubmatrix B₁.toMatrix U).submatrix eU eU) 0 0 = 1 := by
        simp [eU, hB₁_diag 0]
      have hSU : schurComplementZeroRaw ((principalSubmatrix B₁.toMatrix U).submatrix eU eU) =
          (principalSubmatrix S T).submatrix eT eT := by
        ext p q
        simp [eU, S, schurComplementZeroRaw_apply]
      rw [← Matrix.posSemidef_submatrix_equiv eT]
      change ((principalSubmatrix S T).submatrix eT eT).PosSemidef
      rw [← hSU]
      exact schurComplementZeroRaw_posSemidef hBU_psd hBU00
    have hS₁_diag : ∀ j : Fin m, S₁.toMatrix j j = 1 := fun j ↦ by
      simp only [S₁, congrDiag_toMatrix_apply, S₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        hS_diag j, uinv]
      have huj : u j ≠ 0 := (hu_pos j).ne'
      field_simp [huj]
    have hS₁_minor : ∀ T : Finset (Fin m), T.card = k → S₁.toMatrix.principalMinor T = 0 := by
      intro T hT
      rw [Matrix.principalMinor_def]
      change (principalSubmatrix S₁.toMatrix T).det = 0
      have hsub : principalSubmatrix S₁.toMatrix T =
          Matrix.diagonal (fun x : T ↦ uinv x.1) *
            principalSubmatrix S T *
            Matrix.diagonal (fun x : T ↦ uinv x.1) := by
        ext x y
        simp [S₁, S₀, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hsub, Matrix.det_mul, Matrix.det_mul, ← Matrix.principalMinor_def,
        schurComplementZeroRaw_principalMinor (hB₁_diag 0) T]
      have hU_card : (insert (0 : Fin (m + 1)) (T.image Fin.succ)).card = k + 1 := by
        have hnot0 : (0 : Fin (m + 1)) ∉ T.image Fin.succ := by simp
        rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (Fin.succ_injective m), hT]
      rw [hB₁_minor _ hU_card, mul_zero, zero_mul]
    have hS₁_det : S₁.toMatrix.det ≠ 0 := by
      rw [congrDiag_det]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (huinv_ne j)) hS_det
    obtain ⟨η, hη_sq, hη_eq⟩ := ih hkm hS₁_mem hS₁_diag hS₁_minor hS₁_det
    let s₁ : Fin (m + 1) → ℝ := Fin.cases 1 η
    have hs₁_sq : ∀ i : Fin (m + 1), s₁ i ^ 2 = 1 := fun i ↦ by
      refine Fin.cases ?_ (fun p ↦ ?_) i
      · simp [s₁]
      · simp [s₁, hη_sq p]
    let B₂ : Matrix.SymmFrobenius (Fin (m + 1)) := congrDiag s₁ B₁
    have hB₂_minor :
        ∀ s : Finset (Fin (m + 1)), s.card = k + 1 → B₂.toMatrix.principalMinor s = 0 := by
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
    let w : Fin m → ℝ := fun j ↦ η j * a j / u j
    have hB₂_entry : ∀ p q : Fin m,
        B₂.toMatrix p.succ q.succ =
          u p * u q * ((blekhermanMatrix m k).toMatrix p q + w p * w q) := by
      intro p q
      have hSpq : S p q = B₁.toMatrix p.succ q.succ - a p * a q := by
        simp only [S, schurComplementZeroRaw_apply, a]
        rw [B₁.toMatrix_apply_comm p.succ 0]
        ring
      have hGpq := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hη_eq) p) q
      simp only [congrDiag_toMatrix_apply, S₁, S₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        uinv] at hGpq
      have hup : u p ≠ 0 := (hu_pos p).ne'
      have huq : u q ≠ 0 := (hu_pos q).ne'
      have hmul : η p * ((u p)⁻¹ * S p q * (u q)⁻¹) * η q * (u p * u q) =
          (blekhermanMatrix m k).toMatrix p q * (u p * u q) :=
        congrArg (· * (u p * u q)) hGpq
      have hηSη : η p * S p q * η q = u p * u q * (blekhermanMatrix m k).toMatrix p q := by
        have h1 : η p * S p q * η q =
            η p * ((u p)⁻¹ * S p q * (u q)⁻¹) * η q * (u p * u q) := by
          calc η p * S p q * η q
            _ = η p * S p q * η q * ((u p * (u p)⁻¹) * (u q * (u q)⁻¹)) := by
                rw [mul_inv_cancel₀ hup, mul_inv_cancel₀ huq]; ring
            _ = η p * ((u p)⁻¹ * S p q * (u q)⁻¹) * η q * (u p * u q) := by ring
        rw [h1, hmul]
        ring
      have hB₁_pq : B₁.toMatrix p.succ q.succ = S p q + a p * a q := by linarith
      simp only [B₂, congrDiag_toMatrix_apply, s₁, Fin.cases_succ, hB₁_pq, w]
      calc η p * (S p q + a p * a q) * η q =
            η p * S p q * η q + (η p * a p) * (η q * a q) := by ring
        _ = u p * u q * (blekhermanMatrix m k).toMatrix p q + (η p * a p) * (η q * a q) := by
            rw [hηSη]
        _ = u p * u q * ((blekhermanMatrix m k).toMatrix p q +
              (η p * a p / u p) * (η q * a q / u q)) := by
            field_simp [hup, huq]
    have hk_cast1 : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
    have hk_cast2 : (((k + 1 : ℕ) : ℝ) - 2) = (k : ℝ) - 1 := by push_cast; ring
    have hT_eq : ∀ T : Finset (Fin m), T.card = k + 1 →
        (∑ j ∈ T, w j) ^ 2 - ∑ j ∈ T, w j ^ 2 = (k : ℝ) / ((k : ℝ) - 1) := by
      intro T hT
      let eT : Fin (k + 1) ≃ T :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hT)).symm
      let fT : Fin (k + 1) → Fin m := Subtype.val ∘ eT
      have hfT : Function.Injective fT := Subtype.val_injective.comp eT.injective
      let U : Finset (Fin (m + 1)) := T.image Fin.succ
      have hU_card : U.card = k + 1 := by
        rw [Finset.card_image_of_injective _ (Fin.succ_injective m), hT]
      let eU : Fin (k + 1) ≃ U :=
        { toFun := fun r ↦ ⟨(eT r).1.succ, Finset.mem_image_of_mem _ (eT r).2⟩
          invFun := fun x ↦
            have hx_ne : x.1 ≠ 0 := by
              rcases Finset.mem_image.mp x.2 with ⟨j, _, hjx⟩
              rw [← hjx]; exact Fin.succ_ne_zero j
            eT.symm ⟨x.1.pred hx_ne, by
              rcases Finset.mem_image.mp x.2 with ⟨j, hj, hjx⟩
              have hj_eq : x.1.pred hx_ne = j := by
                apply (Fin.succ_injective m); simp [← hjx]
              exact hj_eq.symm ▸ hj⟩
          left_inv := fun r ↦ by ext; simp
          right_inv := fun x ↦ by ext; simp }
      have hminU := hB₂_minor U hU_card
      rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self eU] at hminU
      let wT : Fin (k + 1) → ℝ := fun r ↦ w (fT r)
      let uT : Fin (k + 1) → ℝ := fun r ↦ u (fT r)
      have hsub_eq : (principalSubmatrix B₂.toMatrix U).submatrix eU eU =
          Matrix.diagonal uT *
            ((blekhermanMatrix (k + 1) k).toMatrix + Matrix.vecMulVec wT wT) *
            Matrix.diagonal uT := by
        ext r c
        have hG_rc := congrFun (congrFun (blekhermanMatrix_submatrix (k := k) hfT) r) c
        simp only [Matrix.submatrix_apply, eU, Equiv.coe_fn_mk, fT,
          Function.comp_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply,
          Matrix.vecMulVec_apply, uT, wT] at hG_rc ⊢
        rw [hB₂_entry, hG_rc]
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      rw [hsub_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hminU
      have huT_ne : (∏ r : Fin (k + 1), uT r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hu_pos (fT r)).ne'
      have hdet0 : ((blekhermanMatrix (k + 1) k).toMatrix + Matrix.vecMulVec wT wT).det = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hminU).resolve_right huT_ne)).resolve_left huT_ne
      have hquad := (det_blekherman_pred_add_vecMulVec (by omega : 3 ≤ k + 1) wT).mp hdet0
      have hsum1 : (∑ r : Fin (k + 1), wT r) = ∑ j ∈ T, w j := by
        rw [← Finset.sum_coe_sort T w]
        exact Equiv.sum_comp eT (fun x : T ↦ w x.1)
      have hsum2 : (∑ r : Fin (k + 1), wT r ^ 2) = ∑ j ∈ T, w j ^ 2 := by
        rw [← Finset.sum_coe_sort T (fun j ↦ w j ^ 2)]
        exact Equiv.sum_comp eT (fun x : T ↦ w x.1 ^ 2)
      rw [hsum1, hsum2] at hquad
      push_cast at hquad
      have hk1 : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
      have hk2 : ((k : ℝ) + 1) - 2 = (k : ℝ) - 1 := by ring
      rw [hk1, hk2] at hquad
      exact hquad
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hconst_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos hk_pos hk1_pos
    have hw_const : ∀ p q : Fin m, w p = w q := by
      intro p q
      rcases eq_or_ne p q with rfl | hpq
      · rfl
      · let E : Finset (Fin m) := (Finset.univ.erase p).erase q
        have hE_card : k ≤ E.card := by
          have hp_mem : p ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ p
          have hq_mem : q ∈ (Finset.univ : Finset (Fin m)).erase p :=
            Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
          rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem hp_mem, Finset.card_univ,
            Fintype.card_fin]
          omega
        obtain ⟨R, hRE, hR_card⟩ := Finset.exists_subset_card_eq hE_card
        have hpR : p ∉ R := fun hp ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hRE hp))).1 rfl
        have hqR : q ∉ R := fun hq ↦ (Finset.mem_erase.mp (hRE hq)).1 rfl
        have hTp := hT_eq (insert p R) (by rw [Finset.card_insert_of_notMem hpR, hR_card])
        have hTq := hT_eq (insert q R) (by rw [Finset.card_insert_of_notMem hqR, hR_card])
        rw [Finset.sum_insert hpR, Finset.sum_insert hpR] at hTp
        rw [Finset.sum_insert hqR, Finset.sum_insert hqR] at hTq
        set SR : ℝ := ∑ j ∈ R, w j
        set QR : ℝ := ∑ j ∈ R, w j ^ 2
        have hSR_ne : SR ≠ 0 := by
          intro hSR0
          rw [hSR0] at hTp
          have hQR_nn : 0 ≤ QR := Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)
          linarith
        have hdiff : 2 * (w p - w q) * SR = 0 := by linarith
        have hwpq : w p - w q = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hSR_ne)).resolve_left two_ne_zero
        exact sub_eq_zero.mp hwpq
    let p₀ : Fin m := ⟨0, by omega⟩
    let cw : ℝ := w p₀
    have hw_eq_cw : ∀ j : Fin m, w j = cw := fun j ↦ hw_const j p₀
    obtain ⟨T₀, _, hT₀⟩ := Finset.exists_subset_card_eq
      (show k + 1 ≤ (Finset.univ : Finset (Fin m)).card by
        rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hT₀_eq := hT_eq T₀ hT₀
    have hsum_T₀ : ∑ j ∈ T₀, w j = ((k + 1 : ℕ) : ℝ) * cw := by
      simp_rw [hw_eq_cw, Finset.sum_const, hT₀, nsmul_eq_mul]
    have hsum2_T₀ : ∑ j ∈ T₀, w j ^ 2 = ((k + 1 : ℕ) : ℝ) * cw ^ 2 := by
      simp_rw [hw_eq_cw, Finset.sum_const, hT₀, nsmul_eq_mul]
    rw [hsum_T₀, hsum2_T₀] at hT₀_eq
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
    have hcw_sq : cw ^ 2 = 1 / ((k : ℝ) ^ 2 - 1) := by
      push_cast at hT₀_eq
      have h1 : (k : ℝ) * (((k : ℝ) + 1) * cw ^ 2) = (k : ℝ) * (1 / ((k : ℝ) - 1)) := by
        calc (k : ℝ) * (((k : ℝ) + 1) * cw ^ 2)
          _ = (((k : ℝ) + 1) * cw) ^ 2 - ((k : ℝ) + 1) * cw ^ 2 := by ring
          _ = (k : ℝ) / ((k : ℝ) - 1) := hT₀_eq
          _ = (k : ℝ) * (1 / ((k : ℝ) - 1)) := by ring
      have h2 : ((k : ℝ) + 1) * cw ^ 2 = 1 / ((k : ℝ) - 1) := mul_left_cancel₀ hk_ne h1
      rw [eq_div_iff (by nlinarith : (k : ℝ) ^ 2 - 1 ≠ 0)]
      have h3 : (((k : ℝ) + 1) * cw ^ 2) * ((k : ℝ) - 1) = (1 / ((k : ℝ) - 1)) * ((k : ℝ) - 1) :=
        congrArg (· * ((k : ℝ) - 1)) h2
      rw [div_mul_cancel₀ _ hk1_ne] at h3
      linarith
    have ha_eq : ∀ j : Fin m, a j = 1 / (k : ℝ) := by
      intro j
      have hwj_sq : w j ^ 2 = 1 / ((k : ℝ) ^ 2 - 1) := by rw [hw_eq_cw j, hcw_sq]
      have hwj_def : w j ^ 2 = a j ^ 2 / (1 - a j ^ 2) := by
        have h1 : w j ^ 2 = a j ^ 2 / u j ^ 2 := by
          simp only [w, div_pow, mul_pow, hη_sq j, one_mul]
        rw [h1, hu_sq j]
      rw [hwj_def] at hwj_sq
      have hden2 : (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [div_eq_div_iff (hu_sq_pos j).ne' hden2] at hwj_sq
      have hsq : ((k : ℝ) * a j) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact (eq_div_iff hk_ne).mpr (by linarith)
      · exfalso
        have : 0 ≤ (k : ℝ) * a j := mul_nonneg hk_pos.le (ha_nn j)
        linarith
    have hη_const : ∀ j : Fin m, η j = η p₀ := by
      intro j
      have hprod_j : η j * (1 / (k : ℝ)) = cw * u j := by
        have h1 : w j * u j = η j * a j := by
          simp only [w, div_mul_cancel₀ _ (hu_pos j).ne']
        rw [hw_eq_cw j, ha_eq j] at h1
        exact h1.symm
      have hprod_0 : η p₀ * (1 / (k : ℝ)) = cw * u p₀ := by
        have h1 : w p₀ * u p₀ = η p₀ * a p₀ := by
          simp only [w, div_mul_cancel₀ _ (hu_pos p₀).ne']
        rw [ha_eq p₀] at h1
        exact h1.symm
      have hinvk_pos : 0 < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
      rcases sq_eq_one_iff.mp (hη_sq j) with hj1 | hjm1 <;>
        rcases sq_eq_one_iff.mp (hη_sq p₀) with h01 | h0m1
      · rw [hj1, h01]
      · exfalso
        rw [hj1, one_mul] at hprod_j
        rw [h0m1] at hprod_0
        have hcw_pos : 0 < cw := pos_of_mul_pos_left (hprod_j ▸ hinvk_pos) (hu_pos j).le
        have : cw * u p₀ > 0 := mul_pos hcw_pos (hu_pos p₀)
        linarith
      · exfalso
        rw [hjm1] at hprod_j
        rw [h01, one_mul] at hprod_0
        have hcw_pos : 0 < cw := pos_of_mul_pos_left (hprod_0 ▸ hinvk_pos) (hu_pos p₀).le
        have : cw * u j > 0 := mul_pos hcw_pos (hu_pos j)
        linarith
      · rw [hjm1, h0m1]
    have hη_prod_one : ∀ p q : Fin m, η p * η q = 1 := fun p q ↦ by
      rw [hη_const p, hη_const q, ← sq, hη_sq p₀]
    have hB₁_is_G : B₁ = blekhermanMatrix (m + 1) (k + 1) := by
      ext i j
      refine Fin.cases ?_ (fun p ↦ ?_) i
      · refine Fin.cases ?_ (fun q ↦ ?_) j
        · rw [hB₁_diag 0, blekhermanMatrix_toMatrix_apply_diag (by omega)]
        · rw [blekhermanMatrix_toMatrix_apply_offDiag (Fin.succ_ne_zero q).symm, hk_cast1]
          have hq := ha_eq q
          simp only [a] at hq
          calc B₁.toMatrix 0 q.succ = -(-B₁.toMatrix 0 q.succ) := by ring
            _ = -(1 / (k : ℝ)) := by rw [hq]
            _ = -1 / (k : ℝ) := by ring
      · refine Fin.cases ?_ (fun q ↦ ?_) j
        · rw [blekhermanMatrix_toMatrix_apply_offDiag (Fin.succ_ne_zero p), hk_cast1,
            B₁.toMatrix_apply_comm p.succ 0]
          have hp := ha_eq p
          simp only [a] at hp
          calc B₁.toMatrix 0 p.succ = -(-B₁.toMatrix 0 p.succ) := by ring
            _ = -(1 / (k : ℝ)) := by rw [hp]
            _ = -1 / (k : ℝ) := by ring
        · by_cases hpq : p = q
          · subst hpq
            rw [hB₁_diag p.succ, blekhermanMatrix_toMatrix_apply_diag (by omega)]
          · have hpq' : p.succ ≠ q.succ := (Fin.succ_injective m).ne hpq
            rw [blekhermanMatrix_toMatrix_apply_offDiag hpq', hk_cast1]
            have hSpq : S p q = B₁.toMatrix p.succ q.succ - a p * a q := by
              simp only [S, schurComplementZeroRaw_apply, a]
              rw [B₁.toMatrix_apply_comm p.succ 0]
              ring
            have hGpq := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hη_eq) p) q
            simp only [congrDiag_toMatrix_apply, S₁, S₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
              uinv] at hGpq
            rw [blekhermanMatrix_toMatrix_apply_offDiag hpq] at hGpq
            have hup : u p ≠ 0 := (hu_pos p).ne'
            have huq : u q ≠ 0 := (hu_pos q).ne'
            have hSpq_val : S p q = u p * u q * (-1 / ((k : ℝ) - 1)) := by
              have hmul : η p * ((u p)⁻¹ * S p q * (u q)⁻¹) * η q * (u p * u q * (η p * η q)) =
                  (-1 / ((k : ℝ) - 1)) * (u p * u q * (η p * η q)) :=
                congrArg (· * (u p * u q * (η p * η q))) hGpq
              calc S p q =
                    S p q * ((u p * (u p)⁻¹) * (u q * (u q)⁻¹)) * (η p ^ 2 * η q ^ 2) := by
                    rw [mul_inv_cancel₀ hup, mul_inv_cancel₀ huq, hη_sq p, hη_sq q]; ring
                _ = η p * ((u p)⁻¹ * S p q * (u q)⁻¹) * η q * (u p * u q * (η p * η q)) := by ring
                _ = (-1 / ((k : ℝ) - 1)) * (u p * u q * (η p * η q)) := hmul
                _ = u p * u q * (-1 / ((k : ℝ) - 1)) := by rw [hη_prod_one p q]; ring
            have hu_prod : u p * u q = ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 := by
              have hup_sq : u p ^ 2 = ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 := by
                rw [hu_sq p, ha_eq p]; field_simp [hk_ne]
              have huq_sq : u q ^ 2 = ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 := by
                rw [hu_sq q, ha_eq q]; field_simp [hk_ne]
              have hup_eq_uq : u p = u q := by nlinarith [hu_pos p, hu_pos q]
              rw [← hup_eq_uq, ← sq, hup_sq]
            have hgoal : S p q = -1 / (k : ℝ) - (1 / (k : ℝ)) * (1 / (k : ℝ)) := by
              rw [hSpq_val, hu_prod]
              field_simp [hk_ne, hk1_ne]
              ring
            rw [ha_eq p, ha_eq q] at hSpq
            linarith
    refine ⟨fun idx ↦ s₀ (e0.symm idx), fun idx ↦ hs₀_sq (e0.symm idx), ?_⟩
    ext idx₁ idx₂
    have h1 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hB₁_is_G)
      (e0.symm idx₁)) (e0.symm idx₂)
    simp only [B₁, congrDiag_toMatrix_apply, B₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
    rw [congrDiag_toMatrix_apply, h1]
    exact congrFun (congrFun (blekhermanMatrix_submatrix e0.symm.injective) idx₁) idx₂

/-! ### 2. Blekherman et al. (2022) Theorem 2.4 and Corollary 3 -/

/-- **Blekherman et al. (2022, Theorem 2.4)**: every non-singular locally singular matrix
`M ∈ kPsdClosure n k` (`5 ≤ n`, `3 ≤ k ≤ n - 2`) is diagonally congruent to
`blekhermanMatrix n k`. -/
theorem isNLSMatrix_exists_diag_congr_blekhermanMatrix {n k : ℕ}
    {M : Matrix.SymmFrobenius (Fin n)} (hM : IsNLSMatrix k M) :
    ∃ d : Fin n → ℝ, (∀ i : Fin n, d i ≠ 0) ∧ congrDiag d M = blekhermanMatrix n k := by
  obtain ⟨hn5, hk3, hkn2, hM_mem, hM_minor, hM_det⟩ := hM
  have hdiag_ne : ∀ i : Fin n, M.toMatrix i i ≠ 0 := by
    intro i hii
    apply hM_det
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
    exact apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure (by omega) (by omega) hM_mem hii j
  have hdiag_pos : ∀ i : Fin n, 0 < M.toMatrix i i := fun i ↦
    lt_of_le_of_ne (diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hM_mem i)
      (hdiag_ne i).symm
  let s : Fin n → ℝ := fun i ↦ (Real.sqrt (M.toMatrix i i))⁻¹
  have hs_ne : ∀ i : Fin n, s i ≠ 0 := fun i ↦
    inv_ne_zero (Real.sqrt_pos.mpr (hdiag_pos i)).ne'
  let B : Matrix.SymmFrobenius (Fin n) := congrDiag s M
  have hB_mem : B ∈ kPsdClosure n k := (congrDiag_mem_kPsdClosure_iff hs_ne).mpr hM_mem
  have hB_diag : ∀ i : Fin n, B.toMatrix i i = 1 := fun i ↦ by
    simp only [B, congrDiag_toMatrix_apply, s]
    have hsq : Real.sqrt (M.toMatrix i i) * Real.sqrt (M.toMatrix i i) = M.toMatrix i i :=
      Real.mul_self_sqrt (hdiag_pos i).le
    have hsqrt_ne : Real.sqrt (M.toMatrix i i) ≠ 0 := (Real.sqrt_pos.mpr (hdiag_pos i)).ne'
    calc (Real.sqrt (M.toMatrix i i))⁻¹ * M.toMatrix i i * (Real.sqrt (M.toMatrix i i))⁻¹ =
          (Real.sqrt (M.toMatrix i i))⁻¹ *
            (Real.sqrt (M.toMatrix i i) * Real.sqrt (M.toMatrix i i)) *
            (Real.sqrt (M.toMatrix i i))⁻¹ := by rw [hsq]
      _ = 1 := by field_simp [hsqrt_ne]
  have hB_minor : ∀ t : Finset (Fin n), t.card = k → B.toMatrix.principalMinor t = 0 := by
    intro t ht
    rw [Matrix.principalMinor_def]
    change (principalSubmatrix B.toMatrix t).det = 0
    have hsub : principalSubmatrix B.toMatrix t =
        Matrix.diagonal (fun x : t ↦ s x.1) *
          principalSubmatrix M.toMatrix t *
          Matrix.diagonal (fun x : t ↦ s x.1) := by
      ext x y
      simp [B, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hsub, Matrix.det_mul, Matrix.det_mul, ← Matrix.principalMinor_def,
      hM_minor t ht, mul_zero, zero_mul]
  have hB_det : B.toMatrix.det ≠ 0 := by
    rw [congrDiag_det]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (hs_ne i)) hM_det
  obtain ⟨ε, hε_sq, hε_eq⟩ := nls_diag_one_inductive hk3 hkn2 hB_mem hB_diag hB_minor hB_det
  have hε_ne : ∀ i : Fin n, ε i ≠ 0 := fun i h ↦ by
    have := hε_sq i; rw [h] at this; norm_num at this
  refine ⟨fun i ↦ ε i * s i, fun i ↦ mul_ne_zero (hε_ne i) (hs_ne i), ?_⟩
  rw [← congrDiag_congrDiag]
  exact hε_eq

/-- **Corollary 3**: every non-singular locally singular matrix
`M ∈ kPsdClosure n k` (`5 ≤ n`, `3 ≤ k ≤ n - 2`) spans an extreme ray of `kPsdClosure n k`. -/
theorem isNLSMatrix_spansExtremeRay {n k : ℕ}
    {M : Matrix.SymmFrobenius (Fin n)} (hM : IsNLSMatrix k M) :
    SpansExtremeRay (kPsdClosure n k) M := by
  have ⟨hn5, hk3, hkn2, hM_mem, _, hM_det⟩ := hM
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact hM_det (by rw [h0]; exact Matrix.det_zero)
  obtain ⟨d, hd_ne, hd_eq⟩ := isNLSMatrix_exists_diag_congr_blekhermanMatrix hM
  let dinv : Fin n → ℝ := fun i ↦ (d i)⁻¹
  have hdinv_ne : ∀ i : Fin n, dinv i ≠ 0 := fun i ↦ inv_ne_zero (hd_ne i)
  have hexG : SpansExtremeRay (kPsdClosure n k) (blekhermanMatrix n k) :=
    blekhermanMatrix_spansExtremeRay (by omega) (by omega) (by omega)
  refine spansExtremeRay_iff_left.mpr ⟨hM_mem, hM_ne, fun A hA B hB hsum ↦ ?_⟩
  have hdA : congrDiag d A ∈ kPsdClosure n k := (congrDiag_mem_kPsdClosure_iff hd_ne).mpr hA
  have hdB : congrDiag d B ∈ kPsdClosure n k := (congrDiag_mem_kPsdClosure_iff hd_ne).mpr hB
  have hdsum : congrDiag d A + congrDiag d B = blekhermanMatrix n k := by
    rw [← congrDiag_add, hsum, hd_eq]
  obtain ⟨r, hr_nn, hr_eq⟩ :=
    (spansExtremeRay_iff_left.mp hexG).2.2 (congrDiag d A) hdA (congrDiag d B) hdB hdsum
  refine ⟨r, hr_nn, ?_⟩
  have h1 := congrArg (congrDiag dinv) hr_eq
  rw [congrDiag_smul, ← hd_eq, congrDiag_congrDiag, congrDiag_congrDiag] at h1
  have h1_fn : (fun i ↦ dinv i * d i) = fun _ ↦ 1 :=
    funext fun i ↦ inv_mul_cancel₀ (hd_ne i)
  rwa [h1_fn, congrDiag_one, congrDiag_one] at h1

/-! ### 3. Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `blekhermanMatrix 5 3` satisfies `IsNLSMatrix 3`. -/
theorem blekhermanMatrix_five_three_isNLSMatrix : IsNLSMatrix 3 (blekhermanMatrix 5 3) := by
  refine ⟨le_refl 5, le_refl 3, le_refl 5, ?_, ?_, ?_⟩
  · intro s hs
    let e : Fin 3 ≃ s :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
    rw [← Matrix.posSemidef_submatrix_equiv e]
    have hsub : (principalSubmatrix (blekhermanMatrix 5 3).toMatrix s).submatrix e e =
        (blekhermanMatrix 3 3).toMatrix :=
      blekhermanMatrix_submatrix (Subtype.val_injective.comp e.injective)
    rw [hsub]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_blekhermanRawMatrix 3 3), fun x ↦ ?_⟩
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, blekhermanMatrix_toMatrix,
      blekhermanRawMatrix_apply]
    norm_num
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
  · intro s hs
    rw [Matrix.principalMinor_def]
    let e : Fin 3 ≃ s :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
    rw [← Matrix.det_submatrix_equiv_self e]
    have hsub : (principalSubmatrix (blekhermanMatrix 5 3).toMatrix s).submatrix e e =
        (blekhermanMatrix 3 3).toMatrix :=
      blekhermanMatrix_submatrix (Subtype.val_injective.comp e.injective)
    rw [hsub, Matrix.det_fin_three]
    simp only [blekhermanMatrix_toMatrix, blekhermanRawMatrix_apply]
    norm_num
  · let u : Fin 5 → ℝ := fun _ ↦ 1 / Real.sqrt 3
    have hG53 : (blekhermanMatrix 5 3).toMatrix =
        (3 / 2 : ℝ) • ((1 : Matrix (Fin 5) (Fin 5) ℝ) - Matrix.vecMulVec u u) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul, u]
      have hsq : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      by_cases hij : i = j
      · subst hij
        rw [blekhermanMatrix_toMatrix_apply_diag (by norm_num), Matrix.one_apply_eq, hsq]
        norm_num
      · rw [blekhermanMatrix_toMatrix_apply_offDiag hij, Matrix.one_apply_ne hij, hsq]
        norm_num
    rw [hG53, Matrix.det_smul, Fintype.card_fin, TauCeti.det_one_sub_vecMulVec]
    have huu : u ⬝ᵥ u = 5 / 3 := by
      simp only [dotProduct, u]
      have hsq : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [huu]
    norm_num

/-- Non-vacuity witness: `blekhermanMatrix 5 3` spans an extreme ray of `kPsdClosure 5 3`. -/
theorem blekhermanMatrix_five_three_spansExtremeRay :
    SpansExtremeRay (kPsdClosure 5 3) (blekhermanMatrix 5 3) :=
  isNLSMatrix_spansExtremeRay blekhermanMatrix_five_three_isNLSMatrix

/-- Non-vacuity witness: `blekhermanMatrix 3 2` lies in
`kPsdClosure 3 2 \ ProperCone.psdCone (Fin 3)` and spans an extreme ray of
`kPsdClosure 3 2`. -/
theorem blekhermanMatrix_three_two_mem_sdiff_psdCone :
    blekhermanMatrix 3 2 ∈ kPsdClosure 3 2 ∧
      blekhermanMatrix 3 2 ∉ ProperCone.psdCone (Fin 3) ∧
      SpansExtremeRay (kPsdClosure 3 2) (blekhermanMatrix 3 2) := by
  have hex : SpansExtremeRay (kPsdClosure 3 2) (blekhermanMatrix 3 2) :=
    blekhermanMatrix_spansExtremeRay (le_refl 3) (le_refl 2) (le_refl 3)
  refine ⟨(spansExtremeRay_iff.mp hex).1, fun hpsd ↦ ?_, hex⟩
  rw [ProperCone.mem_psdCone_iff] at hpsd
  have hdet_nn : 0 ≤ (blekhermanMatrix 3 2).toMatrix.det := hpsd.det_nonneg
  have hdet_neg : (blekhermanMatrix 3 2).toMatrix.det < 0 := by
    rw [Matrix.det_fin_three]
    simp only [blekhermanMatrix_toMatrix, blekhermanRawMatrix_apply]
    norm_num
  linarith

end Papers.arxiv_2405_01208
