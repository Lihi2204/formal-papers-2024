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

public import Papers.arxiv_2405_04330.SchurAndSwap

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Shared Miranian–Gu Block-Schur Singular-Value Bounds (`arXiv:2405.04330`)

Formalizes the shared Miranian–Gu block-Schur singular-value inequalities
(`leading_sv_upper_of_blockSchur` and `trailing_sv_upper_of_blockSchur`) used for both GE
(`(3.3)`–`(3.4)` / `(5.4)`–`(5.5)`) and QR (`thm.sufficientQR`, `thm.sufficientQRnear`)
rank-revealer proofs in Anil Damle, Silke Glas, Alex Townsend, and Annan Yu,
*"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`).

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### Shared Miranian–Gu Block-Schur Singular-Value Bounds -/

section MiranianGuCore

private lemma euclidean_norm_sq_split {k n : ℕ} (hn : k ≤ n) (z : Fin n → ℝ) :
    (∑ i : Fin n, z i ^ 2) =
      (∑ i : Fin k, z (headEmb hn i) ^ 2) + (∑ j : Fin (n - k), z (tailEmb hn j) ^ 2) := by
  rw [← (splitEquiv hn).symm.sum_comp (fun t ↦ z t ^ 2), Fintype.sum_sum_type]
  simp only [splitEquiv_symm_inl, splitEquiv_symm_inr]

theorem l2OpNorm_mergeRows_one_le {m k : ℕ} (hm : k ≤ m)
    (B : Matrix (Fin (m - k)) (Fin k) ℝ) :
    l2OpNorm (mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B) ≤
      Real.sqrt (1 + l2OpNorm B ^ 2) := by
  rw [l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖(mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B).toEuclideanLin x‖ ^ 2 ≤
      (1 + l2OpNorm B ^ 2) * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hmul : ∀ i,
        ((mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B).toEuclideanLin x).ofLp i =
          (mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B *ᵥ x.ofLp) i := fun _ ↦ rfl
    simp_rw [hmul, euclidean_norm_sq_split hm]
    have htop : ∀ i : Fin k,
        (mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B *ᵥ x.ofLp) (headEmb hm i) = x.ofLp i :=
      fun i ↦ by
        rw [Matrix.mulVec, dotProduct]
        have hrow : ∀ j, (mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B) (headEmb hm i) j =
            (1 : Matrix (Fin k) (Fin k) ℝ) i j := fun j ↦
          congrFun (congrFun (mergeRows_submatrix_headEmb hm _ B) i) j
        simp_rw [hrow, Matrix.one_apply]
        simp
    have hbot : ∀ j : Fin (m - k),
        (mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B *ᵥ x.ofLp) (tailEmb hm j) =
          (B *ᵥ x.ofLp) j := fun j ↦ by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ congrArg (· * x.ofLp c) ?_
      exact congrFun (congrFun (mergeRows_submatrix_tailEmb hm _ B) j) c
    simp_rw [htop, hbot]
    have hx_norm : ∑ i : Fin k, x.ofLp i ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp
    have hBx_norm : ∑ j : Fin (m - k), (B *ᵥ x.ofLp) j ^ 2 = ‖B.toEuclideanLin x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hBx_le : ‖B.toEuclideanLin x‖ ≤ l2OpNorm B * ‖x‖ :=
      (B.toEuclideanLin.toContinuousLinearMap).le_opNorm x
    have hBx_sq : ‖B.toEuclideanLin x‖ ^ 2 ≤ l2OpNorm B ^ 2 * ‖x‖ ^ 2 :=
      ((sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (l2OpNorm_nonneg B) (norm_nonneg x))).mpr hBx_le).trans_eq (mul_pow _ _ 2)
    rw [hx_norm, hBx_norm]
    linarith
  have hsq' : ‖(mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B).toEuclideanLin x‖ ^ 2 ≤
      (Real.sqrt (1 + l2OpNorm B ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp hsq'

theorem l2OpNorm_mergeCols_one_le {n k : ℕ} (hn : k ≤ n)
    (C : Matrix (Fin k) (Fin (n - k)) ℝ) :
    l2OpNorm (mergeCols hn (1 : Matrix (Fin k) (Fin k) ℝ) C) ≤
      Real.sqrt (1 + l2OpNorm C ^ 2) := by
  have htr : (mergeCols hn (1 : Matrix (Fin k) (Fin k) ℝ) C)ᵀ = mergeRows hn 1 Cᵀ := by
    rw [mergeRows_def, Matrix.transpose_one, Matrix.transpose_transpose]
  rw [← l2OpNorm_transpose, htr, ← l2OpNorm_transpose C]
  exact l2OpNorm_mergeRows_one_le hn Cᵀ

theorem l2OpNorm_inv_mul_matrixSingularValue {k : ℕ} (M11 : Matrix (Fin k) (Fin k) ℝ)
    (hM11 : IsUnit M11.det) {j : ℕ} (hj : j < k) :
    1 ≤ l2OpNorm M11⁻¹ * Matrix.matrixSingularValue M11 j := by
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have : NeZero k := ⟨hkpos.ne'⟩
  have hrev : (Fin.rev (⟨k - 1, Nat.sub_lt hkpos zero_lt_one⟩ : Fin k)).1 = 0 := by
    simp only [Fin.val_rev]
    omega
  have hinv_sv : l2OpNorm M11⁻¹ = 1 / Matrix.matrixSingularValue M11 (k - 1) := by
    rw [l2OpNorm_eq_matrixSingularValue_zero, ← hrev,
      Matrix.matrixSingularValue_inv_eq_inv_rev hM11 ⟨k - 1, Nat.sub_lt hkpos zero_lt_one⟩,
      one_div]
  have hrank : M11.rank = k := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
      ← Matrix.rank_eq_card_iff_mulVec_injective] at hM11
    simpa using hM11
  have hlt : k - 1 < min k k := by rw [min_self]; omega
  have hpos_k1 : 0 < Matrix.matrixSingularValue M11 (k - 1) := by
    rw [Matrix.matrixSingularValue_eq_singularValues,
      ← (Matrix.isOrderedThinSVD_canonicalThinSVD M11).singularValues_eq ⟨k - 1, hlt⟩]
    exact ((Matrix.isOrderedThinSVD_canonicalThinSVD M11).singularValues_pos_iff_lt_rank
      ⟨k - 1, hlt⟩).mpr (by rw [hrank]; omega)
  have hmono : Matrix.matrixSingularValue M11 (k - 1) ≤ Matrix.matrixSingularValue M11 j :=
    Matrix.matrixSingularValue_antitone M11 (by omega)
  rw [hinv_sv, one_div_mul_eq_div]
  exact (one_le_div hpos_k1).mpr hmono

/-- Shared Miranian–Gu leading singular-value bound (`(3.3)` / `(5.4)`):
`σ_j(M) ≤ (‖S‖₂ ‖M₁₁⁻¹‖₂ + √((1 + ‖B‖₂²)(1 + ‖C‖₂²))) * σ_j(M₁₁)` for `j < k`. -/
theorem leading_sv_upper_of_blockSchur {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (M11 : Matrix (Fin k) (Fin k) ℝ) (hM11 : IsUnit M11.det)
    (B : Matrix (Fin (m - k)) (Fin k) ℝ) (C : Matrix (Fin k) (Fin (n - k)) ℝ)
    (S : Matrix (Fin (m - k)) (Fin (n - k)) ℝ)
    (hdecomp : M = mergeRows hm 1 B * M11 * mergeCols hn 1 C + packBlocks hm hn 0 0 0 S)
    {M_gap M_B M_C : ℝ} (hgap : l2OpNorm S * l2OpNorm M11⁻¹ ≤ M_gap)
    (hB : l2OpNorm B ≤ M_B) (hC : l2OpNorm C ≤ M_C) {j : ℕ} (hj : j < k) :
    Matrix.matrixSingularValue M j ≤
      (M_gap + Real.sqrt ((1 + M_B ^ 2) * (1 + M_C ^ 2))) * Matrix.matrixSingularValue M11 j := by
  have hweyl := Matrix.matrixSingularValue_add_le
    (mergeRows hm 1 B * M11 * mergeCols hn 1 C) (packBlocks hm hn 0 0 0 S) j
  rw [← hdecomp] at hweyl
  have hE : ‖(Matrix.toEuclideanLin (packBlocks hm hn 0 0 0 S)).toContinuousLinearMap‖ =
      l2OpNorm S := by
    change l2OpNorm (packBlocks hm hn 0 0 0 S) = l2OpNorm S
    rw [l2OpNorm_eq_matrixSingularValue_zero, l2OpNorm_eq_matrixSingularValue_zero,
      matrixSingularValue_packBlocks_zero_bottomRight]
  have hLR : Matrix.matrixSingularValue (mergeRows hm 1 B * M11 * mergeCols hn 1 C) j ≤
      l2OpNorm (mergeRows hm 1 B) * Matrix.matrixSingularValue M11 j *
        l2OpNorm (mergeCols hn 1 C) := by
    have h1 := Matrix.matrixSingularValue_mul_le_l2OpNorm_right
      (mergeRows hm 1 B * M11) (mergeCols hn 1 C) j
    have h2 := Matrix.matrixSingularValue_mul_le_l2OpNorm_left (mergeRows hm 1 B) M11 j
    change _ ≤ _ * l2OpNorm (mergeCols hn 1 C) at h1
    change _ ≤ l2OpNorm (mergeRows hm 1 B) * _ at h2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (l2OpNorm_nonneg _))
  have hLB : l2OpNorm (mergeRows hm 1 B) ≤ Real.sqrt (1 + M_B ^ 2) :=
    (l2OpNorm_mergeRows_one_le hm B).trans
      (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (l2OpNorm_nonneg _) hB 2) 1))
  have hRC : l2OpNorm (mergeCols hn 1 C) ≤ Real.sqrt (1 + M_C ^ 2) :=
    (l2OpNorm_mergeCols_one_le hn C).trans
      (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (l2OpNorm_nonneg _) hC 2) 1))
  have hLR' : Matrix.matrixSingularValue (mergeRows hm 1 B * M11 * mergeCols hn 1 C) j ≤
      Real.sqrt ((1 + M_B ^ 2) * (1 + M_C ^ 2)) * Matrix.matrixSingularValue M11 j := by
    refine hLR.trans ?_
    rw [mul_right_comm, Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hLB hRC (l2OpNorm_nonneg _) (Real.sqrt_nonneg _))
      (Matrix.matrixSingularValue_nonneg _ _)
  have hS_term : l2OpNorm S ≤ M_gap * Matrix.matrixSingularValue M11 j := by
    have h1 := l2OpNorm_inv_mul_matrixSingularValue M11 hM11 hj
    calc l2OpNorm S = l2OpNorm S * 1 := (mul_one _).symm
      _ ≤ l2OpNorm S * (l2OpNorm M11⁻¹ * Matrix.matrixSingularValue M11 j) :=
          mul_le_mul_of_nonneg_left h1 (l2OpNorm_nonneg S)
      _ = (l2OpNorm S * l2OpNorm M11⁻¹) * Matrix.matrixSingularValue M11 j := by ring
      _ ≤ M_gap * Matrix.matrixSingularValue M11 j :=
          mul_le_mul_of_nonneg_right hgap (Matrix.matrixSingularValue_nonneg _ _)
  rw [hE] at hweyl
  linarith [hweyl, hLR', hS_term]

private lemma orthonormal_fullSVD_V {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD M) :
    Orthonormal ℝ (fun i : Fin n ↦ WithLp.toLp 2 (fun t ↦ D.V t i)) := by
  rw [orthonormal_iff_ite]
  intro a b
  have hVt : (D.Vᵀ * D.V) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b :=
    congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1) a) b
  simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, mul_comm] using hVt

private lemma orthonormal_fullSVD_U {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD M) :
    Orthonormal ℝ (fun i : Fin m ↦ WithLp.toLp 2 (fun t ↦ D.U t i)) := by
  rw [orthonormal_iff_ite]
  intro a b
  have hUt : (D.Uᵀ * D.U) a b = (1 : Matrix (Fin m) (Fin m) ℝ) a b :=
    congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1) a) b
  simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, mul_comm] using hUt

private lemma toEuclideanLin_fullSVD_V {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD M) (i : Fin n) :
    M.toEuclideanLin (WithLp.toLp 2 (fun t ↦ D.V t i)) =
      if hi : i.1 < m then D.s ⟨i.1, lt_min hi i.2⟩ • WithLp.toLp 2 (fun a ↦ D.U a ⟨i.1, hi⟩)
      else 0 := by
  let vcol : Fin n → ℝ := fun t ↦ D.V t i
  have hVt : D.Vᵀ *ᵥ vcol = Pi.single i 1 := by
    ext r
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1) r) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, vcol,
      eq_comm] using h
  have hmul : M *ᵥ vcol = D.U *ᵥ (D.sigmaMatrix *ᵥ Pi.single i 1) := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVt]
  apply WithLp.ofLp_injective 2
  change M *ᵥ vcol = _
  rw [hmul, Matrix.mulVec_single]
  ext a
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.1 < m
  · simp only [hi, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp [Matrix.FullSVD.sigmaMatrix_apply, mul_comm]
    · intro r _ hr
      have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · simp only [hi, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : r.1 ≠ i.1 := fun h ↦ hi (h ▸ r.2)
    simp [Matrix.FullSVD.sigmaMatrix_apply, hne]

private lemma norm_sq_toEuclideanLin_fullSVD {m n : ℕ} [NeZero n]
    {M : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hD : D.IsFullSVD M)
    (z : EuclideanSpace ℝ (Fin n)) :
    let v := fun i : Fin n ↦ WithLp.toLp 2 (fun t ↦ D.V t i)
    (‖z‖ ^ 2 = ∑ i : Fin n, inner ℝ (v i) z ^ 2) ∧
      (‖M.toEuclideanLin z‖ ^ 2 =
        ∑ i : Fin n,
          (if hi : i.1 < m then D.s ⟨i.1, lt_min hi i.2⟩ ^ 2 else 0) *
            inner ℝ (v i) z ^ 2) := by
  intro v
  let u := fun r : Fin m ↦ WithLp.toLp 2 (fun a ↦ D.U a r)
  have hv : Orthonormal ℝ v := orthonormal_fullSVD_V hD
  have hu : Orthonormal ℝ u := orthonormal_fullSVD_U hD
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  let bV := basisOfOrthonormalOfCardEqFinrank hv hcard
  let c : Fin n → ℝ := fun i ↦ bV.repr z i
  have hz_eq : z = ∑ i : Fin n, c i • v i := by
    have hsum := bV.sum_repr z
    simpa [c, v, bV, coe_basisOfOrthonormalOfCardEqFinrank] using hsum.symm
  have hc_inner : ∀ l : Fin n, inner ℝ (v l) z = c l := fun l ↦ by
    nth_rw 1 [hz_eq]
    rw [inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp hv]
    simp
  have hz_norm : ‖z‖ ^ 2 = ∑ i : Fin n, c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hz_eq]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, hc_inner i, ← sq]
  have hMz_eq : M.toEuclideanLin z =
      ∑ i : Fin n, c i • M.toEuclideanLin (v i) := by
    nth_rw 1 [hz_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hinner_M : ∀ l : Fin n,
      inner ℝ (M.toEuclideanLin (v l)) (M.toEuclideanLin z) =
        (if hl : l.1 < m then D.s ⟨l.1, lt_min hl l.2⟩ ^ 2 else 0) * c l := fun l ↦ by
    rw [hMz_eq, inner_sum]
    by_cases hl : l.1 < m
    · simp only [hl, ↓reduceDIte]
      have hvl : M.toEuclideanLin (v l) = D.s ⟨l.1, lt_min hl l.2⟩ • u ⟨l.1, hl⟩ := by
        simpa [hl, v, u] using toEuclideanLin_fullSVD_V hD l
      rw [hvl, Finset.sum_eq_single l]
      · rw [inner_smul_right, hvl, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          (orthonormal_iff_ite.mp hu) ⟨l.1, hl⟩ ⟨l.1, hl⟩]
        simp only [↓reduceIte]
        ring
      · intro i _ hil
        rw [toEuclideanLin_fullSVD_V hD i]
        by_cases hi : i.1 < m
        · simp only [hi, ↓reduceDIte]
          have hne : (⟨l.1, hl⟩ : Fin m) ≠ ⟨i.1, hi⟩ := fun h ↦
            hil (Fin.ext (congrArg Fin.val h).symm)
          rw [inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            (orthonormal_iff_ite.mp hu) _ _, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            mul_zero, mul_zero, mul_zero]
        · simp [hi]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [hl, ↓reduceDIte, zero_mul]
      rw [toEuclideanLin_fullSVD_V hD l, dite_eq_right_iff.mpr (fun h ↦ absurd h hl)]
      simp
  have hMz_norm : ‖M.toEuclideanLin z‖ ^ 2 =
      ∑ i : Fin n,
        (if hi : i.1 < m then D.s ⟨i.1, lt_min hi i.2⟩ ^ 2 else 0) * c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hMz_eq]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, hinner_M i]
    ring
  simp_rw [hc_inner]
  exact ⟨hz_norm, hMz_norm⟩

/-- Shared Miranian–Gu trailing singular-value bound (`(3.4)` / `(5.5)`):
`σ_j(S) ≤ (‖S‖₂ ‖M₁₁⁻¹‖₂ + √((1 + ‖B‖₂²)(1 + ‖C‖₂²))) * σ_{k+j}(M)` for `j < min m n - k`. -/
theorem trailing_sv_upper_of_blockSchur {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (M11 : Matrix (Fin k) (Fin k) ℝ) (hM11 : IsUnit M11.det)
    (B : Matrix (Fin (m - k)) (Fin k) ℝ) (C : Matrix (Fin k) (Fin (n - k)) ℝ)
    (S : Matrix (Fin (m - k)) (Fin (n - k)) ℝ)
    (hdecomp : M = mergeRows hm 1 B * M11 * mergeCols hn 1 C + packBlocks hm hn 0 0 0 S)
    {M_gap M_B M_C : ℝ} (hgap : l2OpNorm S * l2OpNorm M11⁻¹ ≤ M_gap)
    (hB : l2OpNorm B ≤ M_B) (hC : l2OpNorm C ≤ M_C) {j : ℕ} (hj : j < min m n - k) :
    Matrix.matrixSingularValue S j ≤
      (M_gap + Real.sqrt ((1 + M_B ^ 2) * (1 + M_C ^ 2))) *
        Matrix.matrixSingularValue M (k + j) := by
  have hBnn : 0 ≤ M_B := (l2OpNorm_nonneg B).trans hB
  have hCnn : 0 ≤ M_C := (l2OpNorm_nonneg C).trans hC
  have hMgap_nn : 0 ≤ M_gap := (mul_nonneg (l2OpNorm_nonneg S) (l2OpNorm_nonneg M11⁻¹)).trans hgap
  have hkjn : k + j < n := by omega
  have hkjm : k + j < m := by omega
  rcases (Matrix.matrixSingularValue_nonneg S j).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (add_nonneg hMgap_nn (Real.sqrt_nonneg _))
      (Matrix.matrixSingularValue_nonneg _ _)
  · have hnk_pos : 0 < n - k := by omega
    have hn_pos : 0 < n := by omega
    have : NeZero (n - k) := ⟨hnk_pos.ne'⟩
    have : NeZero n := ⟨hn_pos.ne'⟩
    let DS := Matrix.canonicalFullSVD S
    have hDS : DS.IsFullSVD S := Matrix.isFullSVD_canonicalFullSVD S
    let DM := Matrix.canonicalFullSVD M
    have hDM : DM.IsFullSVD M := Matrix.isFullSVD_canonicalFullSVD M
    let vS := fun i : Fin (n - k) ↦ WithLp.toLp 2 (fun t ↦ DS.V t i)
    let vM := fun i : Fin n ↦ WithLp.toLp 2 (fun t ↦ DM.V t i)
    let joinVec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (n - k)) →
        EuclideanSpace ℝ (Fin n) := fun u y ↦
      WithLp.toLp 2 fun t ↦ match splitEquiv hn t with
        | Sum.inl a => u.ofLp a
        | Sum.inr b => y.ofLp b
    have hjoin_inner : ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin k))
        (y₁ y₂ : EuclideanSpace ℝ (Fin (n - k))),
        inner ℝ (joinVec u₁ y₁) (joinVec u₂ y₂) = inner ℝ u₁ u₂ + inner ℝ y₁ y₂ := by
      intro u₁ u₂ y₁ y₂
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [← (splitEquiv hn).symm.sum_comp (fun t ↦ (joinVec u₂ y₂).ofLp t * (joinVec u₁ y₁).ofLp t),
        Fintype.sum_sum_type]
      dsimp only [joinVec]
      simp_rw [Equiv.apply_symm_apply]
    have hjoin_norm_sq : ∀ (u : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin (n - k))),
        ‖joinVec u y‖ ^ 2 = ‖u‖ ^ 2 + ‖y‖ ^ 2 := fun u y ↦ by
      rw [← real_inner_self_eq_norm_sq, hjoin_inner, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    let eUnit : Fin k → EuclideanSpace ℝ (Fin k) := fun a ↦ WithLp.toLp 2 (Pi.single a 1)
    let w : Fin k ⊕ Fin (j + 1) → EuclideanSpace ℝ (Fin n) :=
      Sum.elim (fun a ↦ joinVec (eUnit a) 0)
        (fun t ↦ joinVec 0 (vS ⟨t.1, by omega⟩))
    have hw_orth : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]
      intro x y
      rcases x with a₁ | t₁ <;> rcases y with a₂ | t₂
      · simp only [w, Sum.elim_inl, hjoin_inner, inner_zero_right, add_zero]
        by_cases h : a₁ = a₂
        · subst h; simp [eUnit]
        · simp [eUnit, PiLp.inner_apply, h]
      · simp [w, hjoin_inner]
      · simp [w, hjoin_inner]
      · simp only [w, Sum.elim_inr, hjoin_inner, inner_zero_left, zero_add]
        have hvS := (orthonormal_iff_ite.mp (orthonormal_fullSVD_V hDS))
          ⟨t₁.1, by omega⟩ ⟨t₂.1, by omega⟩
        by_cases h : t₁ = t₂
        · subst h; simpa using hvS
        · have hne : (⟨t₁.1, by omega⟩ : Fin (n - k)) ≠ ⟨t₂.1, by omega⟩ := fun heq ↦
            h (Fin.ext (by
              have := congrArg (Fin.val (n := n - k)) heq; dsimp only at this; exact this))
          simp only [Sum.inr.injEq, h, ↓reduceIte]
          simpa [hne] using hvS
    let V1 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range w)
    have hV1_dim : Module.finrank ℝ V1 = k + (j + 1) := by
      rw [finrank_span_eq_card hw_orth.linearIndependent, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
    let vM_bot : Fin (n - (k + j)) → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ vM ⟨k + j + t.1, by omega⟩
    have hvM_bot_orth : Orthonormal ℝ vM_bot := by
      rw [orthonormal_iff_ite]
      intro a b
      have hv := (orthonormal_iff_ite.mp (orthonormal_fullSVD_V hDM))
        ⟨k + j + a.1, by omega⟩ ⟨k + j + b.1, by omega⟩
      by_cases h : a = b
      · subst h; simpa [vM_bot] using hv
      · have hne : (⟨k + j + a.1, by omega⟩ : Fin n) ≠ ⟨k + j + b.1, by omega⟩ := fun heq ↦
          h (Fin.ext (by have hv1 := congrArg (Fin.val (n := n)) heq; dsimp only at hv1; omega))
        simpa [vM_bot, h, hne] using hv
    let V2 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range vM_bot)
    have hV2_dim : Module.finrank ℝ V2 = n - (k + j) := by
      rw [finrank_span_eq_card hvM_bot_orth.linearIndependent, Fintype.card_fin]
    have hinf_pos : 0 < Module.finrank ℝ ↥(V1 ⊓ V2) := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V1 V2
      have hle : Module.finrank ℝ ↥(V1 ⊔ V2) ≤ n := by
        simpa using Submodule.finrank_le (V1 ⊔ V2)
      omega
    obtain ⟨z_sub, hz_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
    let z : EuclideanSpace ℝ (Fin n) := z_sub.1
    have hz_ne0 : z ≠ 0 := fun h ↦ hz_ne (Subtype.ext h)
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne0
    have hzV1 : z ∈ V1 := z_sub.2.1
    have hzV2 : z ∈ V2 := z_sub.2.2
    have hMz_le : ‖M.toEuclideanLin z‖ ≤ Matrix.matrixSingularValue M (k + j) * ‖z‖ := by
      obtain ⟨hz_norm, hMz_norm⟩ := norm_sq_toEuclideanLin_fullSVD hDM z
      have horth_top : ∀ i : Fin n, i.1 < k + j → inner ℝ (vM i) z = 0 := by
        intro i hi
        refine Submodule.span_induction (p := fun x _ ↦ inner ℝ (vM i) x = 0) ?_ ?_ ?_ ?_ hzV2
        · rintro _ ⟨t, rfl⟩
          have hne : i ≠ ⟨k + j + t.1, by omega⟩ := fun heq ↦ by
            have hv1 := congrArg (Fin.val (n := n)) heq; dsimp only at hv1; omega
          simpa [vM_bot, hne] using (orthonormal_iff_ite.mp (orthonormal_fullSVD_V hDM)) i
            ⟨k + j + t.1, by omega⟩
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      have hsq_le : ‖M.toEuclideanLin z‖ ^ 2 ≤
          Matrix.matrixSingularValue M (k + j) ^ 2 * ‖z‖ ^ 2 := by
        rw [hMz_norm, hz_norm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hil : i.1 < k + j
        · rw [horth_top i hil]; simp
        · push Not at hil
          by_cases him : i.1 < m
          · simp only [him, ↓reduceDIte]
            have hle_s : DM.s ⟨i.1, lt_min him i.2⟩ ≤ Matrix.matrixSingularValue M (k + j) :=
              calc DM.s ⟨i.1, lt_min him i.2⟩
                  ≤ DM.s ⟨k + j, lt_min hkjm hkjn⟩ := hDM.2.2.2.1 (Fin.le_def.mpr hil)
                _ = Matrix.matrixSingularValue M (k + j) :=
                    (hDM.matrixSingularValue_eq ⟨k + j, lt_min hkjm hkjn⟩).symm
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (hDM.2.2.1 _) hle_s 2
          · simp only [him, ↓reduceDIte, zero_mul]
            exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsq_le' : ‖M.toEuclideanLin z‖ ^ 2 ≤
          (Matrix.matrixSingularValue M (k + j) * ‖z‖) ^ 2 := by
        rw [mul_pow]; exact hsq_le
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Matrix.matrixSingularValue_nonneg _ _) (norm_nonneg _))).mp hsq_le'
    let VS : Submodule ℝ (EuclideanSpace ℝ (Fin (n - k))) :=
      Submodule.span ℝ (Set.range fun t : Fin (j + 1) ↦ vS ⟨t.1, by omega⟩)
    have hjoin_add : ∀ u₁ u₂ y₁ y₂,
        joinVec u₁ y₁ + joinVec u₂ y₂ = joinVec (u₁ + u₂) (y₁ + y₂) := fun u₁ u₂ y₁ y₂ ↦ by
      apply WithLp.ofLp_injective 2; ext t
      simp only [joinVec, WithLp.ofLp_add, Pi.add_apply]
      cases splitEquiv hn t <;> rfl
    have hjoin_smul : ∀ (c : ℝ) u y, c • joinVec u y = joinVec (c • u) (c • y) := fun c u y ↦ by
      apply WithLp.ofLp_injective 2; ext t
      simp only [joinVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      cases splitEquiv hn t <;> rfl
    have hVS_ex : ∃ (u : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin (n - k))),
        y ∈ VS ∧ z = joinVec u y := by
      refine Submodule.span_induction
        (p := fun x _ ↦ ∃ (u : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin (n - k))),
          y ∈ VS ∧ x = joinVec u y) ?_ ?_ ?_ ?_ hzV1
      · rintro _ ⟨x, rfl⟩
        rcases x with a | t
        · exact ⟨eUnit a, 0, Submodule.zero_mem _, rfl⟩
        · exact ⟨0, vS ⟨t.1, by omega⟩, Submodule.subset_span ⟨t, rfl⟩, rfl⟩
      · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
        apply WithLp.ofLp_injective 2; ext t
        dsimp only [joinVec]
        simp only [WithLp.ofLp_zero, Pi.zero_apply]
        split <;> rfl
      · rintro _ _ _ _ ⟨u₁, y₁, hy₁, rfl⟩ ⟨u₂, y₂, hy₂, rfl⟩
        exact ⟨u₁ + u₂, y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, hjoin_add u₁ u₂ y₁ y₂⟩
      · rintro c _ _ ⟨u, y, hy, rfl⟩
        exact ⟨c • u, c • y, Submodule.smul_mem _ c hy, hjoin_smul c u y⟩
    rcases hVS_ex with ⟨u, y, hyVS, hz_join⟩
    have hSy_ge : Matrix.matrixSingularValue S j * ‖y‖ ≤ ‖S.toEuclideanLin y‖ := by
      obtain ⟨hy_norm, hSy_norm⟩ := norm_sq_toEuclideanLin_fullSVD hDS y
      have horth_bot : ∀ i : Fin (n - k), j < i.1 → inner ℝ (vS i) y = 0 := by
        intro i hi
        refine Submodule.span_induction (p := fun x _ ↦ inner ℝ (vS i) x = 0) ?_ ?_ ?_ ?_ hyVS
        · rintro _ ⟨t, rfl⟩
          have hne : i ≠ ⟨t.1, by omega⟩ := fun heq ↦ by
            have hv1 := congrArg (Fin.val (n := n - k)) heq; dsimp only at hv1; omega
          simpa [hne] using (orthonormal_iff_ite.mp (orthonormal_fullSVD_V hDS)) i ⟨t.1, by omega⟩
        · simp
        · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
        · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
      have hsq_ge : Matrix.matrixSingularValue S j ^ 2 * ‖y‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2 := by
        rw [hy_norm, hSy_norm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hij : j < i.1
        · rw [horth_bot i hij]; simp
        · push Not at hij
          have him : i.1 < m - k := by omega
          simp only [him, ↓reduceDIte]
          have hge_s : Matrix.matrixSingularValue S j ≤ DS.s ⟨i.1, lt_min him i.2⟩ :=
            calc Matrix.matrixSingularValue S j
                = DS.s ⟨j, lt_min (by omega) (by omega)⟩ :=
                    hDS.matrixSingularValue_eq ⟨j, lt_min (by omega) (by omega)⟩
              _ ≤ DS.s ⟨i.1, lt_min him i.2⟩ := hDS.2.2.2.1 (Fin.le_def.mpr hij)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (Matrix.matrixSingularValue_nonneg _ _) hge_s 2
      have hsq_ge' : (Matrix.matrixSingularValue S j * ‖y‖) ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2 := by
        rw [mul_pow]; exact hsq_ge
      exact (sq_le_sq₀ (mul_nonneg (Matrix.matrixSingularValue_nonneg _ _) (norm_nonneg _))
        (norm_nonneg _)).mp hsq_ge'
    let wVec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (u.ofLp + C *ᵥ y.ofLp)
    let p1 : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 fun a ↦ (M *ᵥ z.ofLp) (headEmb hm a)
    let p2 : EuclideanSpace ℝ (Fin (m - k)) :=
      WithLp.toLp 2 fun b ↦ (M *ᵥ z.ofLp) (tailEmb hm b)
    have hz1 : ∀ s : Fin k, z.ofLp (headEmb hn s) = u.ofLp s := fun s ↦ by
      rw [hz_join, ← splitEquiv_symm_inl hn s]
      dsimp only [joinVec]
      simp only [Equiv.apply_symm_apply]
    have hz2 : ∀ t : Fin (n - k), z.ofLp (tailEmb hn t) = y.ofLp t := fun t ↦ by
      rw [hz_join, ← splitEquiv_symm_inr hn t]
      dsimp only [joinVec]
      simp only [Equiv.apply_symm_apply]
    have hRz : mergeCols hn (1 : Matrix (Fin k) (Fin k) ℝ) C *ᵥ z.ofLp = wVec.ofLp := by
      ext a
      rw [Matrix.mulVec, dotProduct, ← (splitEquiv hn).symm.sum_comp, Fintype.sum_sum_type]
      simp only [splitEquiv_symm_inl, splitEquiv_symm_inr]
      have h1 : ∀ s : Fin k, mergeCols hn (1 : Matrix (Fin k) (Fin k) ℝ) C a (headEmb hn s) =
          (1 : Matrix (Fin k) (Fin k) ℝ) a s := fun s ↦
        congrFun (congrFun (mergeCols_submatrix_headEmb hn _ C) a) s
      have h2 : ∀ t : Fin (n - k),
          mergeCols hn (1 : Matrix (Fin k) (Fin k) ℝ) C a (tailEmb hn t) = C a t := fun t ↦
        congrFun (congrFun (mergeCols_submatrix_tailEmb hn _ C) a) t
      simp_rw [h1, h2, hz1, hz2]
      simp [wVec, Matrix.one_apply, Matrix.mulVec, dotProduct]
    have hEz_head : ∀ a : Fin k,
        (packBlocks hm hn (0 : Matrix (Fin k) (Fin k) ℝ) 0 0 S *ᵥ z.ofLp) (headEmb hm a) = 0 :=
      fun a ↦ by
        rw [Matrix.mulVec, dotProduct, ← (splitEquiv hn).symm.sum_comp, Fintype.sum_sum_type]
        simp only [splitEquiv_symm_inl, splitEquiv_symm_inr]
        have h01 : ∀ s : Fin k,
            packBlocks hm hn (0 : Matrix (Fin k) (Fin k) ℝ) 0 0 S (headEmb hm a) (headEmb hn s) =
              0 := fun s ↦ congrFun (congrFun (packBlocks_submatrix_head_head hm hn _ 0 0 S) a) s
        have h02 : ∀ t : Fin (n - k),
            packBlocks hm hn (0 : Matrix (Fin k) (Fin k) ℝ) 0 0 S (headEmb hm a) (tailEmb hn t) =
              0 := fun t ↦ congrFun (congrFun (packBlocks_submatrix_head_tail hm hn _ 0 0 S) a) t
        simp_rw [h01, h02]
        simp
    have hEz_tail : ∀ b : Fin (m - k),
        (packBlocks hm hn (0 : Matrix (Fin k) (Fin k) ℝ) 0 0 S *ᵥ z.ofLp) (tailEmb hm b) =
          (S *ᵥ y.ofLp) b := fun b ↦ by
      rw [Matrix.mulVec, dotProduct, ← (splitEquiv hn).symm.sum_comp, Fintype.sum_sum_type]
      simp only [splitEquiv_symm_inl, splitEquiv_symm_inr]
      have h01 : ∀ s : Fin k,
          packBlocks hm hn (0 : Matrix (Fin k) (Fin k) ℝ) 0 0 S (tailEmb hm b) (headEmb hn s) =
            0 := fun s ↦ congrFun (congrFun (packBlocks_submatrix_tail_head hm hn _ 0 0 S) b) s
      have h02 : ∀ t : Fin (n - k),
          packBlocks hm hn (0 : Matrix (Fin k) (Fin k) ℝ) 0 0 S (tailEmb hm b) (tailEmb hn t) =
            S b t := fun t ↦ congrFun (congrFun (packBlocks_submatrix_tail_tail hm hn _ 0 0 S) b) t
      simp_rw [h01, h02, hz2]
      simp [Matrix.mulVec, dotProduct]
    have hp1_eq : p1.ofLp = M11 *ᵥ wVec.ofLp := by
      ext a
      change (M *ᵥ z.ofLp) (headEmb hm a) = (M11 *ᵥ wVec.ofLp) a
      rw [hdecomp, Matrix.add_mulVec, Pi.add_apply, hEz_head a, add_zero, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRz, Matrix.mulVec, dotProduct]
      have hrow : ∀ c : Fin k, mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B (headEmb hm a) c =
          (1 : Matrix (Fin k) (Fin k) ℝ) a c := fun c ↦
        congrFun (congrFun (mergeRows_submatrix_headEmb hm _ B) a) c
      simp_rw [hrow]
      simp [Matrix.one_apply, Matrix.mulVec, dotProduct]
    have hp2_eq : p2.ofLp = B *ᵥ p1.ofLp + S *ᵥ y.ofLp := by
      ext b
      change (M *ᵥ z.ofLp) (tailEmb hm b) = (B *ᵥ p1.ofLp + S *ᵥ y.ofLp) b
      rw [hdecomp, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, hEz_tail b, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRz, ← hp1_eq, Matrix.mulVec, dotProduct]
      have hrow : ∀ c : Fin k, mergeRows hm (1 : Matrix (Fin k) (Fin k) ℝ) B (tailEmb hm b) c =
          B b c := fun c ↦
        congrFun (congrFun (mergeRows_submatrix_tailEmb hm _ B) b) c
      simp_rw [hrow]
      rfl
    have hM_norm_sq : ‖M.toEuclideanLin z‖ ^ 2 = ‖p1‖ ^ 2 + ‖p2‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp]
      exact euclidean_norm_sq_split hm (M *ᵥ z.ofLp)
    have hp1_le : ‖p1‖ ≤ ‖M.toEuclideanLin z‖ := by
      have hsq : ‖p1‖ ^ 2 ≤ ‖M.toEuclideanLin z‖ ^ 2 := by
        rw [hM_norm_sq]; linarith [sq_nonneg ‖p2‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hw_eq : wVec = M11⁻¹.toEuclideanLin p1 := by
      apply WithLp.ofLp_injective 2
      change wVec.ofLp = M11⁻¹ *ᵥ p1.ofLp
      rw [hp1_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M11 hM11, Matrix.one_mulVec]
    have hw_le : ‖wVec‖ ≤ l2OpNorm M11⁻¹ * ‖M.toEuclideanLin z‖ := by
      rw [hw_eq]
      exact ((M11⁻¹.toEuclideanLin.toContinuousLinearMap).le_opNorm p1).trans
        (mul_le_mul_of_nonneg_left hp1_le (l2OpNorm_nonneg _))
    have hSy_le : ‖S.toEuclideanLin y‖ ≤ Real.sqrt (1 + M_B ^ 2) * ‖M.toEuclideanLin z‖ := by
      have hS_eq : S.toEuclideanLin y = p2 - B.toEuclideanLin p1 := by
        apply WithLp.ofLp_injective 2
        change S *ᵥ y.ofLp = p2.ofLp - B *ᵥ p1.ofLp
        rw [hp2_eq]; abel
      have htri : ‖S.toEuclideanLin y‖ ≤ ‖p2‖ + M_B * ‖p1‖ := by
        rw [hS_eq]
        refine (norm_sub_le p2 (B.toEuclideanLin p1)).trans (add_le_add_right ?_ _)
        exact ((B.toEuclideanLin.toContinuousLinearMap).le_opNorm p1).trans
          (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      have hcs : (‖p2‖ + M_B * ‖p1‖) ^ 2 ≤ (1 + M_B ^ 2) * (‖p1‖ ^ 2 + ‖p2‖ ^ 2) := by
        nlinarith [sq_nonneg (M_B * ‖p2‖ - ‖p1‖)]
      have hcs' : (‖p2‖ + M_B * ‖p1‖) ^ 2 ≤
          (Real.sqrt (1 + M_B ^ 2) * ‖M.toEuclideanLin z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hM_norm_sq]
        exact hcs
      exact htri.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp hcs')
    have hz_le : ‖z‖ ≤ ‖wVec‖ + Real.sqrt (1 + M_C ^ 2) * ‖y‖ := by
      have hz_split : z = joinVec wVec 0 + joinVec (-C.toEuclideanLin y) y := by
        apply WithLp.ofLp_injective 2
        rw [hz_join, hjoin_add]
        ext t
        simp only [joinVec, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply,
          Pi.neg_apply, wVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        cases splitEquiv hn t <;> simp
      have hnorm1 : ‖joinVec wVec 0‖ = ‖wVec‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [hjoin_norm_sq]; simp
      have hnorm2 : ‖joinVec (-C.toEuclideanLin y) y‖ ≤ Real.sqrt (1 + M_C ^ 2) * ‖y‖ := by
        have hsq : ‖joinVec (-C.toEuclideanLin y) y‖ ^ 2 ≤ (1 + M_C ^ 2) * ‖y‖ ^ 2 := by
          rw [hjoin_norm_sq, norm_neg]
          have hCy : ‖C.toEuclideanLin y‖ ≤ M_C * ‖y‖ :=
            ((C.toEuclideanLin.toContinuousLinearMap).le_opNorm y).trans
              (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
          have hCy2 : ‖C.toEuclideanLin y‖ ^ 2 ≤ M_C ^ 2 * ‖y‖ ^ 2 :=
            ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCnn (norm_nonneg _))).mpr hCy).trans_eq
              (mul_pow _ _ 2)
          linarith
        have hsq' : ‖joinVec (-C.toEuclideanLin y) y‖ ^ 2 ≤
            (Real.sqrt (1 + M_C ^ 2) * ‖y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq'
      calc ‖z‖
          = ‖joinVec wVec 0 + joinVec (-C.toEuclideanLin y) y‖ := by rw [hz_split]
        _ ≤ ‖joinVec wVec 0‖ + ‖joinVec (-C.toEuclideanLin y) y‖ := norm_add_le _ _
        _ ≤ ‖wVec‖ + Real.sqrt (1 + M_C ^ 2) * ‖y‖ := by
            rw [hnorm1]; exact add_le_add_right hnorm2 _
    have hSj_le_S0 : Matrix.matrixSingularValue S j ≤ l2OpNorm S := by
      rw [l2OpNorm_eq_matrixSingularValue_zero]
      exact Matrix.matrixSingularValue_antitone S (Nat.zero_le j)
    have hfin : Matrix.matrixSingularValue S j * ‖z‖ ≤
        (M_gap + Real.sqrt ((1 + M_B ^ 2) * (1 + M_C ^ 2))) *
          Matrix.matrixSingularValue M (k + j) * ‖z‖ := by
      calc Matrix.matrixSingularValue S j * ‖z‖
          ≤ Matrix.matrixSingularValue S j * (‖wVec‖ + Real.sqrt (1 + M_C ^ 2) * ‖y‖) :=
            mul_le_mul_of_nonneg_left hz_le (Matrix.matrixSingularValue_nonneg _ _)
        _ = Matrix.matrixSingularValue S j * ‖wVec‖ +
              Real.sqrt (1 + M_C ^ 2) * (Matrix.matrixSingularValue S j * ‖y‖) := by ring
        _ ≤ l2OpNorm S * (l2OpNorm M11⁻¹ * ‖M.toEuclideanLin z‖) +
              Real.sqrt (1 + M_C ^ 2) * ‖S.toEuclideanLin y‖ := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hSj_le_S0 hw_le (norm_nonneg _) (l2OpNorm_nonneg _)
            · exact mul_le_mul_of_nonneg_left hSy_ge (Real.sqrt_nonneg _)
        _ ≤ (l2OpNorm S * l2OpNorm M11⁻¹) * ‖M.toEuclideanLin z‖ +
              (Real.sqrt (1 + M_C ^ 2) * Real.sqrt (1 + M_B ^ 2)) * ‖M.toEuclideanLin z‖ := by
            refine add_le_add (by rw [mul_assoc]) ?_
            calc Real.sqrt (1 + M_C ^ 2) * ‖S.toEuclideanLin y‖
                ≤ Real.sqrt (1 + M_C ^ 2) * (Real.sqrt (1 + M_B ^ 2) * ‖M.toEuclideanLin z‖) :=
                  mul_le_mul_of_nonneg_left hSy_le (Real.sqrt_nonneg _)
              _ = (Real.sqrt (1 + M_C ^ 2) * Real.sqrt (1 + M_B ^ 2)) * ‖M.toEuclideanLin z‖ := by
                  ring
        _ ≤ (M_gap + Real.sqrt ((1 + M_B ^ 2) * (1 + M_C ^ 2))) *
              (Matrix.matrixSingularValue M (k + j) * ‖z‖) := by
            rw [← add_mul]
            refine mul_le_mul ?_ hMz_le (norm_nonneg _) (add_nonneg hMgap_nn (Real.sqrt_nonneg _))
            refine add_le_add hgap ?_
            rw [mul_comm (Real.sqrt (1 + M_C ^ 2)), Real.sqrt_mul (by positivity)]
        _ = (M_gap + Real.sqrt ((1 + M_B ^ 2) * (1 + M_C ^ 2))) *
              Matrix.matrixSingularValue M (k + j) * ‖z‖ := by ring
    exact (mul_le_mul_iff_left₀ hz_pos).mp hfin

end MiranianGuCore

end Papers.arxiv_2405_04330
