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

public import Papers.arxiv_2405_04330.GaussianElimination

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer

/-!
# Sharpness Example for Local Maximum Volume GE (`arXiv:2405.04330`)

Formalizes `ex:sharpness` (Section 3.1) and Appendix A (`sec:AppendixSharpness`) of Anil Damle,
Silke Glas, Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"*
(`arXiv:2405.04330`):

- The family `geSharpMat m n k` (`2 ≤ k ≤ min m n`) whose leading `k × k` block is a local
  maximum volume submatrix (`geSharpMat_leading_factor`) yet satisfies
  `σ_0(A - A_k) ≥ ((k + 2) / 4) * √((m - k)(n - k)) * σ_k(A)` (`ge_sharpness_witness`).

## Formalization Notes

In Appendix A (`sec:AppendixSharpness`), the prose remarks that changing one row and one column in
`A₁₁` replaces a single diagonal entry and gives volume ratio `|1 - 3/2| = 1/2 < 1`; for swaps at
matching index `s = i` (`A₁₁⁻¹ i i = 3 / (2(k+2))`), `eq.volinterpreiterate` gives
`|(-1/2)(-1/2) + (3/(2(k+2)))((k+2)/2)| = 1 ≤ 1` (`geSharpMat_diag_swap_vol_ratio_eq_one`), which
still preserves `IsLocalMaxVolSubmatrix`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-- Sharpness matrix `geSharpMat m n k` (`ex:sharpness`, §A): top-left `k × k` has diagonal
`k + 1` and off-diagonal `-1`, off-diagonal blocks `-1`, and bottom-right has `k + 1`. -/
@[expose]
def geSharpMat (m n k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < k ∧ j.1 < k then (if i.1 = j.1 then (k : ℝ) + 1 else -1)
    else if k ≤ i.1 ∧ k ≤ j.1 then (k : ℝ) + 1 else -1

theorem geSharpMat_apply (m n k : ℕ) (i : Fin m) (j : Fin n) :
    geSharpMat m n k i j =
      if i.1 < k ∧ j.1 < k then (if i.1 = j.1 then (k : ℝ) + 1 else -1)
      else if k ≤ i.1 ∧ k ≤ j.1 then (k : ℝ) + 1 else -1 :=
  rfl

private lemma geSharpMat_head_head {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (i j : Fin k) :
    geSharpMat m n k (headEmb hm i) (headEmb hn j) = if i = j then (k : ℝ) + 1 else -1 := by
  simp only [geSharpMat, Matrix.of_apply, headEmb_apply, Fin.val_castLE, i.2, j.2, and_self,
    ↓reduceIte, Fin.ext_iff]

private lemma geSharpMat_head_tail {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (i : Fin k) (j : Fin (n - k)) :
    geSharpMat m n k (headEmb hm i) (tailEmb hn j) = -1 := by
  simp [geSharpMat, headEmb_apply, tailEmb_apply, Fin.is_lt]

private lemma geSharpMat_tail_head {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (i : Fin (m - k)) (j : Fin k) :
    geSharpMat m n k (tailEmb hm i) (headEmb hn j) = -1 := by
  simp [geSharpMat, headEmb_apply, tailEmb_apply, Fin.is_lt]

private lemma geSharpMat_tail_tail {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (i : Fin (m - k)) (j : Fin (n - k)) :
    geSharpMat m n k (tailEmb hm i) (tailEmb hn j) = (k : ℝ) + 1 := by
  simp [geSharpMat, tailEmb_apply]

private lemma geSharp_block_inv (k : ℕ) :
    let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ if i = j then (k : ℝ) + 1 else -1
    let Binv : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j ↦ (if i = j then 3 else 1) / (2 * ((k : ℝ) + 2))
    B * Binv = 1 := by
  intro B Binv
  have hden : 2 * ((k : ℝ) + 2) ≠ 0 := by positivity
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : B i i * Binv i i = 3 * ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2)) := by
      simp [B, Binv]; field_simp [hden]
    have hoff : (∑ r ∈ Finset.univ.erase i, B i r * Binv r i) =
        -((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) := by
      have hterm : ∀ r ∈ Finset.univ.erase i, B i r * Binv r i = -1 / (2 * ((k : ℝ) + 2)) := by
        intro r hr
        have hne : r ≠ i := (Finset.mem_erase.mp hr).1
        simp [B, Binv, hne, hne.symm]; field_simp [hden]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Fin.elim0 i
      · have h1k : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [Nat.cast_sub h1k]; push_cast; ring
    rw [hdiag, hoff]
    field_simp [hden]
    ring
  · simp only [hij, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hi_term : B i i * Binv i j = ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2)) := by
      simp [B, Binv, hij]; field_simp [hden]
    have hj_term : B i j * Binv j j = -3 / (2 * ((k : ℝ) + 2)) := by
      simp [B, Binv, hij]; field_simp [hden]
    have hrest : (∑ r ∈ (Finset.univ.erase i).erase j, B i r * Binv r j) =
        -((k : ℝ) - 2) / (2 * ((k : ℝ) + 2)) := by
      have hterm : ∀ r ∈ (Finset.univ.erase i).erase j,
          B i r * Binv r j = -1 / (2 * ((k : ℝ) + 2)) := by
        intro r hr
        have hne_j : r ≠ j := (Finset.mem_erase.mp hr).1
        have hne_i : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [B, Binv, hne_i.symm, hne_j]; field_simp [hden]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h2k : 2 ≤ k := by
        have hne : (Finset.univ.erase i).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hpos : 0 < (Finset.univ.erase i).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩⟩
        omega
      rw [Nat.cast_sub (by omega : 1 ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast; ring
    rw [hi_term, hj_term, hrest]
    field_simp [hden]
    ring

/-- Exact Euclidean operator norm of an all-`c` matrix (`0 ≤ c`). -/
theorem geSharp_schur_l2OpNorm {p q : ℕ} (_hp : 0 < p) (hq : 0 < q) (c : ℝ) (hc : 0 ≤ c) :
    l2OpNorm (Matrix.of fun (_ : Fin p) (_ : Fin q) ↦ c) = c * Real.sqrt ((p : ℝ) * (q : ℝ)) := by
  let S : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun _ _ ↦ c
  refine le_antisymm ?_ ?_
  · have hmax : Matrix.entryMaxNorm S ≤ c :=
      (Matrix.entryMaxNorm_le_iff S).mpr ⟨hc, fun _ _ ↦ by simp [S, abs_of_nonneg hc]⟩
    refine (l2OpNorm_le_sqrt_mul_entryMaxNorm S).trans ?_
    exact (mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  · let x : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hx_norm : ‖x‖ = Real.sqrt (q : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      simp [x]
    have hx_pos : 0 < ‖x‖ := by
      rw [hx_norm]; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
    have hSx_norm : ‖S.toEuclideanLin x‖ = c * (q : ℝ) * Real.sqrt (p : ℝ) := by
      have hvec : S.toEuclideanLin x = WithLp.toLp 2 fun _ ↦ c * (q : ℝ) := by
        apply WithLp.ofLp_injective 2; ext i
        simp [S, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          mul_comm]
      rw [hvec, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq (by positivity)]
      ring
    have hbound := (S.toEuclideanLin.toContinuousLinearMap).le_opNorm x
    change ‖S.toEuclideanLin x‖ ≤ l2OpNorm S * ‖x‖ at hbound
    rw [hx_norm, hSx_norm] at hbound
    have hq_sq : (q : ℝ) = Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
    have h1 : c * Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) ≤
        l2OpNorm S * Real.sqrt (q : ℝ) := by
      calc c * Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)
          = c * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * Real.sqrt (p : ℝ) := by ring
        _ = c * (q : ℝ) * Real.sqrt (p : ℝ) := by rw [← hq_sq]
        _ ≤ l2OpNorm S * Real.sqrt (q : ℝ) := hbound
    have hq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
    have h2 := (mul_le_mul_iff_left₀ hq_pos).mp h1
    rw [Real.sqrt_mul (Nat.cast_nonneg p)]
    linarith

private lemma geSharp_ratios {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    let A := geSharpMat m n k
    let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ if i = j then (k : ℝ) + 1 else -1
    let Binv : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j ↦ (if i = j then 3 else 1) / (2 * ((k : ℝ) + 2))
    ∃ F : PartialLU A k,
      F.rowPerm = 1 ∧ F.colPerm = 1 ∧ F.A11 = B ∧ F.A11⁻¹ = Binv ∧ F.permuted = A ∧
      (∀ (s : Fin k) (t : Fin (n - k)), (F.A11⁻¹ * F.A12) s t = -1 / 2) ∧
      (∀ (j : Fin (m - k)) (i : Fin k), (F.A21 * F.A11⁻¹) j i = -1 / 2) ∧
      (∀ (j : Fin (m - k)) (t : Fin (n - k)), F.schur j t = ((k : ℝ) + 2) / 2) := by
  intro A B Binv
  have hBBinv : B * Binv = 1 := geSharp_block_inv k
  have hden : 2 * ((k : ℝ) + 2) ≠ 0 := by positivity
  have hBinv_eq : B⁻¹ = Binv := Matrix.inv_eq_right_inv hBBinv
  have hA11_eq : ((1 : Equiv.Perm (Fin m)).permMatrix ℝ * A *
      (1 : Equiv.Perm (Fin n)).permMatrix ℝ).submatrix (headEmb hm) (headEmb hn) = B := by
    rw [Matrix.permMatrix_one, Matrix.permMatrix_one, Matrix.one_mul, Matrix.mul_one]
    ext i j; rw [Matrix.submatrix_apply]; exact geSharpMat_head_head hm hn i j
  have hF_det : IsUnit (((1 : Equiv.Perm (Fin m)).permMatrix ℝ * A *
      (1 : Equiv.Perm (Fin n)).permMatrix ℝ).submatrix (headEmb hm) (headEmb hn)).det := by
    have hdet := congrArg Matrix.det hBBinv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    rw [hA11_eq]
    exact isUnit_iff_exists_inv.mpr ⟨Binv.det, hdet⟩
  let F : PartialLU A k := ⟨hm, hn, 1, 1, hF_det⟩
  have hFA11 : F.A11 = B := hA11_eq
  have hFA11_inv : F.A11⁻¹ = Binv := by rw [hFA11, hBinv_eq]
  have hFperm : F.permuted = A := by
    rw [PartialLU.permuted_def, Matrix.permMatrix_one, Matrix.permMatrix_one,
      Matrix.one_mul, Matrix.mul_one]
  have hcol_ratio : ∀ (s : Fin k) (t : Fin (n - k)), (F.A11⁻¹ * F.A12) s t = -1 / 2 := by
    intro s t
    have hk1 : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le s.1) s.2
    rw [Matrix.mul_apply, hFA11_inv]
    have hA12 : ∀ r : Fin k, F.A12 r t = -1 := fun r ↦ by
      rw [PartialLU.A12_def, hFperm, Matrix.submatrix_apply]
      exact geSharpMat_head_tail hm hn r t
    simp_rw [hA12]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hsum : (∑ r ∈ Finset.univ.erase s, Binv s r * (-1)) =
        -((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) := by
      have ht : ∀ r ∈ Finset.univ.erase s, Binv s r * (-1) = -1 / (2 * ((k : ℝ) + 2)) := by
        intro r hr
        have hne : r ≠ s := (Finset.mem_erase.mp hr).1
        simp [Binv, hne.symm]; field_simp [hden]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk1]
      push_cast; ring
    have hs_term : Binv s s * (-1) = -3 / (2 * ((k : ℝ) + 2)) := by
      simp [Binv]; field_simp [hden]
    rw [hs_term, hsum]; field_simp [hden]; ring
  have hrow_ratio : ∀ (j : Fin (m - k)) (i : Fin k), (F.A21 * F.A11⁻¹) j i = -1 / 2 := by
    intro j i
    have hk1 : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
    rw [Matrix.mul_apply, hFA11_inv]
    have hA21 : ∀ r : Fin k, F.A21 j r = -1 := fun r ↦ by
      rw [PartialLU.A21_def, hFperm, Matrix.submatrix_apply]
      exact geSharpMat_tail_head hm hn j r
    simp_rw [hA21]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hsum : (∑ r ∈ Finset.univ.erase i, (-1 : ℝ) * Binv r i) =
        -((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) := by
      have ht : ∀ r ∈ Finset.univ.erase i, (-1 : ℝ) * Binv r i = -1 / (2 * ((k : ℝ) + 2)) := by
        intro r hr
        have hne : r ≠ i := (Finset.mem_erase.mp hr).1
        simp [Binv, hne]; field_simp [hden]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk1]
      push_cast; ring
    have hi_term : (-1 : ℝ) * Binv i i = -3 / (2 * ((k : ℝ) + 2)) := by
      simp [Binv]; field_simp [hden]
    rw [hi_term, hsum]; field_simp [hden]; ring
  have hschur_eq : ∀ (j : Fin (m - k)) (t : Fin (n - k)), F.schur j t = ((k : ℝ) + 2) / 2 := by
    intro j t
    rw [PartialLU.schur_def, Matrix.sub_apply, Matrix.mul_apply]
    have hA22 : F.A22 j t = (k : ℝ) + 1 := by
      rw [PartialLU.A22_def, hFperm, Matrix.submatrix_apply]
      exact geSharpMat_tail_tail hm hn j t
    have hA12 : ∀ r : Fin k, F.A12 r t = -1 := fun r ↦ by
      rw [PartialLU.A12_def, hFperm, Matrix.submatrix_apply]
      exact geSharpMat_head_tail hm hn r t
    simp_rw [hrow_ratio j, hA12]
    rw [hA22, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ⟨F, rfl, rfl, hFA11, hFA11_inv, hFperm, hcol_ratio, hrow_ratio, hschur_eq⟩

/-- Diagonal-index simultaneous row/column swap volume ratio in `geSharpMat m n k`
(`sec:AppendixSharpness`): for matching index `s = i`,
`vol(Â₁₁) / vol(A₁₁) = |(-1/2)(-1/2) + (3/(2(k+2)))((k+2)/2)| = 1` (and not `1/2`). -/
theorem geSharpMat_diag_swap_vol_ratio_eq_one {m n k : ℕ} (hm : k < m) (hn : k < n)
    (i : Fin k) (j : Fin (m - k)) (t : Fin (n - k)) :
    let A := geSharpMat m n k
    let A11 := A.submatrix (headEmb hm.le) (headEmb hn.le)
    let Ahat := A.submatrix (Function.update (headEmb hm.le) i (tailEmb hm.le j))
      (Function.update (headEmb hn.le) i (tailEmb hn.le t))
    Matrix.matrixVolume Ahat / Matrix.matrixVolume A11 = 1 := by
  intro A A11 Ahat
  obtain ⟨F, _, _, _, hFA11_inv, hFperm, hcol_ratio, hrow_ratio, hschur_eq⟩ :=
    geSharp_ratios hm.le hn.le
  have hratio := vol_swap_row_col_ratio_eq F i i j t
  rw [hcol_ratio i t, hrow_ratio j i, hschur_eq j t, hFA11_inv, Matrix.of_apply] at hratio
  have hden : (k : ℝ) + 2 ≠ 0 := by positivity
  have hval : ((if i = i then (3 : ℝ) else 1) / (2 * ((k : ℝ) + 2))) *
      (((k : ℝ) + 2) / 2) = 3 / 4 := by
    simp only [↓reduceIte]; field_simp [hden]; ring
  have h1 : |(-1 / 2 : ℝ) * (-1 / 2) + ((if i = i then (3 : ℝ) else 1) / (2 * ((k : ℝ) + 2))) *
      (((k : ℝ) + 2) / 2)| = 1 := by
    rw [hval]; norm_num
  have hA11_eq : F.A11 = A11 := by rw [PartialLU.A11_def, hFperm]
  have hAhat_eq : F.permuted.submatrix (Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j))
      (Function.update (headEmb F.hk_n) i (tailEmb F.hk_n t)) = Ahat := by
    rw [hFperm]
  rw [← hA11_eq, ← hAhat_eq, hratio, h1]

/-- Leading `PartialLU` data for `geSharpMat m n k`: `rowPerm = 1`, `colPerm = 1`,
`IsLocalMaxVolSubmatrix`, and explicit constant Schur complement `(k + 2) / 2`. -/
theorem geSharpMat_leading_factor {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    let A := geSharpMat m n k
    let u0 : SubmatrixNode m n k k := nodeOfEmb (headEmb hm) (headEmb hn)
    ∃ F : PartialLU A k,
      F.rowPerm = 1 ∧ F.colPerm = 1 ∧
      IsLocalMaxVolSubmatrix A u0 ∧
      ∀ (j : Fin (m - k)) (t : Fin (n - k)), F.schur j t = ((k : ℝ) + 2) / 2 := by
  intro A u0
  let Binv : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j ↦ (if i = j then 3 else 1) / (2 * ((k : ℝ) + 2))
  obtain ⟨F, hF1, hF2, _, hFA11_inv, hFperm, hcol_ratio, hrow_ratio, hschur_eq⟩ :=
    geSharp_ratios hm hn
  have hvol_pos : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
    rw [matrixVolume_submatrixOf_nodeOfEmb]
    dsimp only [A]
    rw [← hFperm, ← PartialLU.A11_def, Matrix.matrixVolume_eq_abs_det]
    exact abs_pos.mpr F.hA11_det.ne_zero
  have hmaxvol : IsLocalMaxVolSubmatrix A u0 := by
    rw [isLocalMaxVolSubmatrix_iff]
    refine ⟨hvol_pos, fun v hvr hvc ↦ ?_⟩
    have hvol_u0 : Matrix.matrixVolume (submatrixOf A u0) = Matrix.matrixVolume F.A11 := by
      rw [matrixVolume_submatrixOf_nodeOfEmb]
      have hsub_eq : A.submatrix (headEmb hm) (headEmb hn) = F.A11 := by
        rw [PartialLU.A11_def, hFperm]
      rw [hsub_eq]
    rw [hvol_u0]
    have hext_swap : ∀ {M : ℕ} (hM : k ≤ M) (S₁ S₂ : Finset (Fin M))
        (hS₁ : S₁ = Finset.univ.image (headEmb hM)) (hS₂c : S₂.card = k)
        (hdiff : (S₂ \ S₁).card ≤ 1),
        (S₂ = S₁) ∨
        ∃ (a : Fin k) (b : Fin (M - k)),
          Set.range (S₂.orderEmbOfFin hS₂c) =
            Set.range (Function.update (headEmb hM) a (tailEmb hM b)) := by
      intro M hM S₁ S₂ hS₁ hS₂c hdiff
      by_cases h0 : (S₂ \ S₁).card = 0
      · left
        have hsub : S₂ ⊆ S₁ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hS₁, Finset.card_image_of_injective _
          (headEmb hM).injective, Finset.card_univ, Fintype.card_fin, hS₂c])
      · right
        have h1 : (S₂ \ S₁).card = 1 := by omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hy_mem : y ∈ S₂ \ S₁ := hy ▸ Finset.mem_singleton_self y
        have hy_not : ¬ y.1 < k := by
          intro hlt
          apply (Finset.mem_sdiff.mp hy_mem).2
          rw [hS₁]
          exact Finset.mem_image.mpr ⟨⟨y.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have h1' : (S₁ \ S₂).card = 1 := by
          have ha := Finset.card_sdiff_add_card_inter S₁ S₂
          have hb := Finset.card_sdiff_add_card_inter S₂ S₁
          have hS₁c : S₁.card = k := by
            rw [hS₁, Finset.card_image_of_injective _ (headEmb hM).injective, Finset.card_univ,
              Fintype.card_fin]
          rw [Finset.inter_comm, hS₁c] at ha
          rw [hS₂c] at hb
          omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1'
        have hx_mem : x ∈ S₁ \ S₂ := hx ▸ Finset.mem_singleton_self x
        have hx_in : x ∈ S₁ := (Finset.mem_sdiff.mp hx_mem).1
        rw [hS₁] at hx_in
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx_in
        let b : Fin (M - k) := ⟨y.1 - k, by omega⟩
        refine ⟨a, b, ?_⟩
        rw [Finset.range_orderEmbOfFin]
        ext z
        simp only [Finset.mem_coe, Set.mem_range]
        constructor
        · intro hz
          by_cases hzy : z = y
          · subst hzy
            refine ⟨a, ?_⟩
            rw [Function.update_self]
            ext; simp [b]; omega
          · have hzS₁ : z ∈ S₁ := by
              by_contra hznot
              have hz_diff : z ∈ S₂ \ S₁ := Finset.mem_sdiff.mpr ⟨hz, hznot⟩
              rw [hy, Finset.mem_singleton] at hz_diff
              exact hzy hz_diff
            rw [hS₁] at hzS₁
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hzS₁
            have hca : c ≠ a := by
              intro heq; subst heq
              exact (Finset.mem_sdiff.mp hx_mem).2 hz
            exact ⟨c, by rw [Function.update_of_ne hca]⟩
        · rintro ⟨c, rfl⟩
          by_cases hca : c = a
          · subst hca
            rw [Function.update_self]
            have hy_eq : tailEmb hM b = y := Fin.ext (by simp [b]; omega)
            rw [hy_eq]
            exact (Finset.mem_sdiff.mp hy_mem).1
          · rw [Function.update_of_ne hca]
            by_contra hznot
            have hc_diff : headEmb hM c ∈ S₁ \ S₂ := by
              refine Finset.mem_sdiff.mpr ⟨?_, hznot⟩
              rw [hS₁]; exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
            rw [hx, Finset.mem_singleton] at hc_diff
            exact hca ((headEmb hM).injective hc_diff)
    have hvol_eq_range : ∀ (rowMap : Fin k → Fin m) (colMap : Fin k → Fin n)
        (hri : Function.Injective rowMap) (hci : Function.Injective colMap),
        Set.range (v.1.1.orderEmbOfFin v.1.2) = Set.range rowMap →
        Set.range (v.2.1.orderEmbOfFin v.2.2) = Set.range colMap →
        Matrix.matrixVolume (submatrixOf A v) =
          Matrix.matrixVolume (F.permuted.submatrix rowMap colMap) := by
      intro rowMap colMap hri hci hrr hcr
      let e1 : Fin k ≃ Set.range (v.1.1.orderEmbOfFin v.1.2) :=
        Equiv.ofInjective _ (v.1.1.orderEmbOfFin v.1.2).injective
      let e1' : Fin k ≃ Set.range rowMap := Equiv.ofInjective _ hri
      let s1 : Set.range (v.1.1.orderEmbOfFin v.1.2) ≃ Set.range rowMap :=
        ⟨fun x ↦ ⟨x.1, hrr ▸ x.2⟩, fun x ↦ ⟨x.1, hrr.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let σ₁ : Fin k ≃ Fin k := e1.trans (s1.trans e1'.symm)
      let e2 : Fin k ≃ Set.range (v.2.1.orderEmbOfFin v.2.2) :=
        Equiv.ofInjective _ (v.2.1.orderEmbOfFin v.2.2).injective
      let e2' : Fin k ≃ Set.range colMap := Equiv.ofInjective _ hci
      let s2 : Set.range (v.2.1.orderEmbOfFin v.2.2) ≃ Set.range colMap :=
        ⟨fun x ↦ ⟨x.1, hcr ▸ x.2⟩, fun x ↦ ⟨x.1, hcr.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let σ₂ : Fin k ≃ Fin k := e2.trans (s2.trans e2'.symm)
      have hmat : submatrixOf A v = (F.permuted.submatrix rowMap colMap).submatrix σ₁ σ₂ := by
        ext a b
        rw [submatrixOf_def, Matrix.submatrix_apply, Matrix.submatrix_apply,
          Matrix.submatrix_apply, hFperm]
        have ha : rowMap (σ₁ a) = v.1.1.orderEmbOfFin v.1.2 a := by
          change (e1' (e1'.symm (s1 (e1 a)))).1 = _
          rw [e1'.apply_symm_apply]; rfl
        have hb : colMap (σ₂ b) = v.2.1.orderEmbOfFin v.2.2 b := by
          change (e2' (e2'.symm (s2 (e2 b)))).1 = _
          rw [e2'.apply_symm_apply]; rfl
        rw [ha, hb]
      rw [hmat, Matrix.matrixVolume_submatrix_equiv]
    have hinj_upd : ∀ {M : ℕ} (hM : k ≤ M) (a : Fin k) (b : Fin (M - k)),
        Function.Injective (Function.update (headEmb hM) a (tailEmb hM b)) := by
      intro M hM a b x y hxy
      by_cases hx : x = a <;> by_cases hy : y = a
      · rw [hx, hy]
      · simp only [hx, Function.update_self, Function.update_of_ne hy] at hxy
        have hv := congrArg Fin.val hxy
        simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
      · simp only [hy, Function.update_self, Function.update_of_ne hx] at hxy
        have hv := congrArg Fin.val hxy
        simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
      · simp only [Function.update_of_ne hx, Function.update_of_ne hy] at hxy
        exact (headEmb hM).injective hxy
    have hu0r : u0.1.1 = Finset.univ.image (headEmb hm) := by rfl
    have hu0c : u0.2.1 = Finset.univ.image (headEmb hn) := by rfl
    rcases hext_swap hm u0.1.1 v.1.1 hu0r v.1.2 hvr with hr_eq | ⟨i, j, hr_rng⟩ <;>
      rcases hext_swap hn u0.2.1 v.2.1 hu0c v.2.2 hvc with hc_eq | ⟨s, t, hc_rng⟩
    · have hv_eq : v = u0 := Prod.ext (Subtype.ext hr_eq) (Subtype.ext hc_eq)
      rw [hv_eq, hvol_u0]
    · have hrr : Set.range (v.1.1.orderEmbOfFin v.1.2) = Set.range (headEmb hm) := by
        rw [Finset.range_orderEmbOfFin, hr_eq, hu0r]; ext z; simp
      rw [hvol_eq_range (headEmb hm) _ (headEmb hm).injective (hinj_upd hn s t) hrr hc_rng]
      have hvol_pos_F : 0 < Matrix.matrixVolume F.A11 := by
        rw [Matrix.matrixVolume_eq_abs_det]; exact abs_pos.mpr F.hA11_det.ne_zero
      have hcram := Matrix.inv_mul_submatrix_apply (A := F.permuted)
        (S := headEmb F.hk_m) (T := headEmb F.hk_n) F.hA11_det s (tailEmb F.hk_n t)
      have hlhs : ((F.permuted.submatrix (headEmb F.hk_m) (headEmb F.hk_n))⁻¹ *
          F.permuted.submatrix (headEmb F.hk_m) id) s (tailEmb F.hk_n t) =
          (F.A11⁻¹ * F.A12) s t := by
        simp only [PartialLU.A11_def, PartialLU.A12_def, Matrix.mul_apply, Matrix.submatrix_apply,
          id_eq]
      rw [hlhs, hcol_ratio s t] at hcram
      have hcram' : -1 / 2 =
          (F.permuted.submatrix (headEmb hm)
            (Function.update (headEmb hn) s (tailEmb hn t))).det / F.A11.det := hcram
      have hratio : Matrix.matrixVolume (F.permuted.submatrix (headEmb hm)
          (Function.update (headEmb hn) s (tailEmb hn t))) / Matrix.matrixVolume F.A11 =
          1 / 2 := by
        rw [Matrix.matrixVolume_eq_abs_det, Matrix.matrixVolume_eq_abs_det, ← abs_div, ← hcram']
        norm_num
      nlinarith [(div_eq_iff hvol_pos_F.ne').mp hratio]
    · have hcr : Set.range (v.2.1.orderEmbOfFin v.2.2) = Set.range (headEmb hn) := by
        rw [Finset.range_orderEmbOfFin, hc_eq, hu0c]; ext z; simp
      rw [hvol_eq_range _ (headEmb hn) (hinj_upd hm i j) (headEmb hn).injective hr_rng hcr]
      have hvol_pos_F : 0 < Matrix.matrixVolume F.A11 := by
        rw [Matrix.matrixVolume_eq_abs_det]; exact abs_pos.mpr F.hA11_det.ne_zero
      have hcram := Matrix.submatrix_mul_inv_apply (A := F.permuted)
        (S := headEmb F.hk_m) (T := headEmb F.hk_n) F.hA11_det (tailEmb F.hk_m j) i
      have hlhs : (F.permuted.submatrix id (headEmb F.hk_n) *
          (F.permuted.submatrix (headEmb F.hk_m) (headEmb F.hk_n))⁻¹) (tailEmb F.hk_m j) i =
          (F.A21 * F.A11⁻¹) j i := by
        simp only [PartialLU.A11_def, PartialLU.A21_def, Matrix.mul_apply, Matrix.submatrix_apply,
          id_eq]
      rw [hlhs, hrow_ratio j i] at hcram
      have hcram' : -1 / 2 =
          (F.permuted.submatrix (Function.update (headEmb hm) i (tailEmb hm j))
            (headEmb hn)).det / F.A11.det := hcram
      have hratio : Matrix.matrixVolume (F.permuted.submatrix
          (Function.update (headEmb hm) i (tailEmb hm j)) (headEmb hn)) /
          Matrix.matrixVolume F.A11 = 1 / 2 := by
        rw [Matrix.matrixVolume_eq_abs_det, Matrix.matrixVolume_eq_abs_det, ← abs_div, ← hcram']
        norm_num
      nlinarith [(div_eq_iff hvol_pos_F.ne').mp hratio]
    · rw [hvol_eq_range _ _ (hinj_upd hm i j) (hinj_upd hn s t) hr_rng hc_rng]
      have hvol_pos_F : 0 < Matrix.matrixVolume F.A11 := by
        rw [Matrix.matrixVolume_eq_abs_det]; exact abs_pos.mpr F.hA11_det.ne_zero
      have hratio := vol_swap_row_col_ratio_eq F i s j t
      rw [hcol_ratio s t, hrow_ratio j i, hschur_eq j t, hFA11_inv] at hratio
      have hval : Binv s i * (((k : ℝ) + 2) / 2) = if s = i then 3 / 4 else 1 / 4 := by
        dsimp [Binv]
        have hden : (k : ℝ) + 2 ≠ 0 := by positivity
        by_cases hsi : s = i
        · simp [hsi]; field_simp [hden]; ring
        · simp [hsi]; field_simp [hden]; ring
      have hle1 : |(-1 / 2 : ℝ) * (-1 / 2) + Binv s i * (((k : ℝ) + 2) / 2)| ≤ 1 := by
        rw [hval]
        by_cases hsi : s = i <;> simp [hsi] <;> norm_num
      have hdiv_le : Matrix.matrixVolume (F.permuted.submatrix
          (Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j))
          (Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t))) / Matrix.matrixVolume F.A11 ≤
          1 := hratio.symm ▸ hle1
      exact (div_le_one hvol_pos_F).mp hdiv_le
  exact ⟨F, hF1, hF2, hmaxvol, hschur_eq⟩

/-- Singular value bound `σ_k(geSharpMat m n k) ≤ 2` (`sec:AppendixSharpness`). -/
theorem geSharpMat_sv_k_le {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    Matrix.matrixSingularValue (geSharpMat m n k) k ≤ 2 := by
  let A := geSharpMat m n k
  let β : ℝ := ((k : ℝ) + 2) / ((k : ℝ) ^ 2 - 1)
  let Bk : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦
    if i.1 < k ∧ j.1 < k then (if i.1 = j.1 then (k : ℝ) + 1 else -1 - β)
    else if k ≤ i.1 ∧ k ≤ j.1 then (k : ℝ) + 1 else -1
  let LB : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i r ↦
    if i.1 < k then (if i.1 = r.1 then 1 else 0) else -(((k : ℝ) + 1) / (k : ℝ))
  let RB : Matrix (Fin k) (Fin n) ℝ := Bk.submatrix (headEmb hm) id
  have hk_ne0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk2_ne0 : (k : ℝ) ^ 2 - 1 ≠ 0 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hBk_fac : Bk = LB * RB := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i.1 < k
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp [LB, RB, hi]
      · intro r _ hr
        have hne : i.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
        simp [LB, hi, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · have hLB_row : ∀ r : Fin k, LB i r = -(((k : ℝ) + 1) / (k : ℝ)) := fun r ↦ by
        simp [LB, hi]
      simp_rw [hLB_row, ← Finset.mul_sum]
      by_cases hj : j.1 < k
      · let j0 : Fin k := ⟨j.1, hj⟩
        have hsum_top : ∑ r : Fin k, RB r j = (k : ℝ) / ((k : ℝ) + 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          have hdiag : RB j0 j = (k : ℝ) + 1 := by
            simp [RB, Bk, j0, hj]
          have hoff : ∑ r ∈ Finset.univ.erase j0, RB r j = ((k : ℝ) - 1) * (-1 - β) := by
            have hterm : ∀ r ∈ Finset.univ.erase j0, RB r j = -1 - β := by
              intro r hr
              have hne : r.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
              simp [RB, Bk, r.2, hj, hne]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k)]
            push_cast; rfl
          rw [hdiag, hoff]
          dsimp [β]
          have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk2_ne0, hk1_ne]
          ring
        rw [hsum_top]
        simp only [Bk, Matrix.of_apply, hi, hj, and_false, false_and, ↓reduceIte, not_le.mpr hj]
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk_ne0, hk1_ne]
      · have hsum_top : ∑ r : Fin k, RB r j = -(k : ℝ) := by
          have hterm : ∀ r : Fin k, RB r j = -1 := fun r ↦ by
            simp [RB, Bk, r.2, hj]
          rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hsum_top]
        have hik : k ≤ i.1 := Nat.le_of_not_lt hi
        have hjk : k ≤ j.1 := Nat.le_of_not_lt hj
        simp only [Bk, Matrix.of_apply, hi, hik, hjk, and_self, false_and, ↓reduceIte]
        field_simp [hk_ne0]
  have hBk_rank : Bk.rank ≤ k := by
    rw [hBk_fac]
    exact (Matrix.rank_mul_le_right LB RB).trans (by simpa using RB.rank_le_card_height)
  have hdiff_frob : frobNorm (A - Bk) ≤ 2 := by
    have hsq : frobNorm (A - Bk) ^ 2 ≤ 4 := by
      rw [frobNorm_sq]
      simp only [Matrix.sub_apply]
      have hrow : ∀ i : Fin m, ∑ j : Fin n, (A i j - Bk i j) ^ 2 =
          if i.1 < k then ((k : ℝ) - 1) * β ^ 2 else 0 := by
        intro i
        by_cases hi : i.1 < k
        · simp only [hi, ↓reduceIte]
          rw [← Finset.sum_subset (s₁ := Finset.univ.image (headEmb hn))
            (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ hab ↦ (headEmb hn).injective hab),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i.1, hi⟩ : Fin k))]
            have hzero : (A i (headEmb hn ⟨i.1, hi⟩) - Bk i (headEmb hn ⟨i.1, hi⟩)) ^ 2 = 0 := by
              simp [A, Bk, geSharpMat, hi]
            have hterm : ∀ c ∈ Finset.univ.erase (⟨i.1, hi⟩ : Fin k),
                (A i (headEmb hn c) - Bk i (headEmb hn c)) ^ 2 = β ^ 2 := by
              intro c hc
              have hne : i.1 ≠ c.1 := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h.symm)
              simp [A, Bk, geSharpMat, hi, c.2, hne]
            rw [hzero, zero_add, Finset.sum_congr rfl hterm, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k)]
            push_cast; rfl
          · intro j _ hj
            have hjk : ¬ j.1 < k := fun hlt ↦ hj (Finset.mem_image.mpr
              ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [A, Bk, geSharpMat, hi, hjk]
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [A, Bk, geSharpMat, hi]
      simp_rw [hrow]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (headEmb hm)) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ (headEmb hm).injective hab)]
        have hterm : ∀ r : Fin k, (if (headEmb hm r).1 < k then ((k : ℝ) - 1) * β ^ 2 else 0) =
            ((k : ℝ) - 1) * β ^ 2 := fun r ↦ by simp [r.2]
        rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hfrac : (k : ℝ) * (((k : ℝ) - 1) * β ^ 2) =
            (k : ℝ) * ((k : ℝ) + 2) ^ 2 / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) - 1)) := by
          dsimp [β]
          have hk_m1 : (k : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          have hk_p1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have hfac : (k : ℝ) ^ 2 - 1 = ((k : ℝ) + 1) * ((k : ℝ) - 1) := by ring
          rw [hfac]
          field_simp [hk_m1, hk_p1]
        rw [hfrac, div_le_iff₀ (by
          have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
          have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          positivity)]
        have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith [sq_nonneg ((k : ℝ) - 2)]
      · intro i _ hi
        have hik : ¬ i.1 < k := fun hlt ↦ hi (Finset.mem_image.mpr
          ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hik]
    exact (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp (hsq.trans (by norm_num))
  have h1 := Matrix.matrixSingularValue_le_matrixSingularValue_sub_of_rank_le A hBk_rank 0
  rw [add_zero, ← l2OpNorm_eq_matrixSingularValue_zero] at h1
  exact h1.trans ((l2OpNorm_le_frobNorm _).trans hdiff_frob)

/-- **Sharpness witness for local maximum volume GE (`ex:sharpness`, §A)**: for `2 ≤ k ≤ min m n`,
the leading `k × k` block of `geSharpMat m n k` is a local maximum volume submatrix (via `PartialLU`
with `rowPerm = 1, colPerm = 1`), yet `σ_0(A - A_k) ≥ ((k + 2) / 4) √((m - k)(n - k)) σ_k(A)`. -/
theorem ge_sharpness_witness {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    let A := geSharpMat m n k
    let u0 : SubmatrixNode m n k k := nodeOfEmb (headEmb hm) (headEmb hn)
    ∃ F : PartialLU A k,
      F.rowPerm = 1 ∧ F.colPerm = 1 ∧
      IsLocalMaxVolSubmatrix A u0 ∧
      ((k : ℝ) + 2) / 4 * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
        Matrix.matrixSingularValue A k ≤ Matrix.matrixSingularValue (A - F.approx) 0 := by
  intro A u0
  obtain ⟨F, hF1, hF2, hmaxvol, hschur_eq⟩ := geSharpMat_leading_factor hm hn
  refine ⟨F, hF1, hF2, hmaxvol, ?_⟩
  by_cases hfull : k = m ∨ k = n
  · rcases hfull with rfl | rfl
    · simp [Matrix.matrixSingularValue_nonneg]
    · simp [Matrix.matrixSingularValue_nonneg]
  · push Not at hfull
    rcases hfull with ⟨hkm, hkn⟩
    have hm_pos : 0 < m - k := by omega
    have hn_pos : 0 < n - k := by omega
    have hS_norm : Matrix.matrixSingularValue (A - F.approx) 0 =
        ((k : ℝ) + 2) / 2 * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by
      rw [schurComplement_sv_eq_sub_approx, ← l2OpNorm_eq_matrixSingularValue_zero]
      have hSeq : F.schur =
          Matrix.of fun (_ : Fin (m - k)) (_ : Fin (n - k)) ↦ ((k : ℝ) + 2) / 2 := by
        ext j t; exact hschur_eq j t
      rw [hSeq]
      exact geSharp_schur_l2OpNorm hm_pos hn_pos (((k : ℝ) + 2) / 2) (by positivity)
    have hσk := geSharpMat_sv_k_le hk hm hn
    rw [hS_norm]
    have hcoeff_nn : 0 ≤ ((k : ℝ) + 2) / 4 * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by
      positivity
    calc ((k : ℝ) + 2) / 4 * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
          Matrix.matrixSingularValue A k
        ≤ ((k : ℝ) + 2) / 4 * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hσk hcoeff_nn
      _ = ((k : ℝ) + 2) / 2 * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by ring

end Papers.arxiv_2405_04330
