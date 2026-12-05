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

public import Papers.arxiv_2405_04330.Factorizations
public import Papers.arxiv_2405_04330.VolumeGraph

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Schur Complement Singular Values, Swap Ratio, and Interpolative Bounds (`arXiv:2405.04330`)

Formalizes the GE structural identities from Section 3 of Anil Damle, Silke Glas, Alex Townsend,
and Annan Yu, *"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- Residual singular-value identity `σ_j(A - A_k) = σ_j(S(A₁₁))` (`eq:schurcomplement`).
- Single-step row/column swap volume ratio formula (`eq.volinterpreiterate`).
- Interpolative bounds (`eq:InterpolativeBounds`) for local and near-local maximum volume GE
  pivots.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. Block Gram Singular-Value Reduction and `eq:schurcomplement` -/

section SchurSingularValues

theorem packBlocks_transpose {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    (packBlocks hm hn A11 A12 A21 A22)ᵀ = packBlocks hn hm A11ᵀ A21ᵀ A12ᵀ A22ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, packBlocks_def, packBlocks_def, Matrix.submatrix_apply,
    Matrix.submatrix_apply]
  cases splitEquiv hn i <;> cases splitEquiv hm j <;> simp

private lemma orthogonalGroup_packBlocks {n k : ℕ} (hn : k ≤ n)
    {U : Matrix (Fin k) (Fin k) ℝ} {V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin (n - k)) ℝ) :
    packBlocks hn hn U 0 0 V ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hUt : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hU
  have hVt : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (n - k)) ℝ).mp hV
  rw [packBlocks_transpose, packBlocks_mul_packBlocks]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hUt, hVt]
  ext i j
  rcases (splitEquiv hn).symm.surjective i with ⟨a, rfl⟩
  rcases (splitEquiv hn).symm.surjective j with ⟨b, rfl⟩
  rw [packBlocks_def, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases a with
  | inl a1 =>
    cases b with
    | inl b1 => simp [Matrix.one_apply, Fin.ext_iff]
    | inr b2 =>
      have hne : (splitEquiv hn).symm (Sum.inl a1) ≠ (splitEquiv hn).symm (Sum.inr b2) :=
        fun h ↦ by cases ((splitEquiv hn).symm.injective h)
      rw [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_ne hne]
      rfl
  | inr a2 =>
    cases b with
    | inl b1 =>
      have hne : (splitEquiv hn).symm (Sum.inr a2) ≠ (splitEquiv hn).symm (Sum.inl b1) :=
        fun h ↦ by cases ((splitEquiv hn).symm.injective h)
      rw [Matrix.fromBlocks_apply₂₁, Matrix.one_apply_ne hne]
      rfl
    | inr b2 => simp [Matrix.one_apply, Fin.ext_iff]

/-- If `Mᵀ * M = packBlocks hn hn 0 0 0 (Sᵀ * S)`, then all singular values of `M` and `S`
coincide: `matrixSingularValue M j = matrixSingularValue S j`. -/
theorem matrixSingularValue_eq_of_gram_packBlocks {m n p k : ℕ} (hn : k ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin p) (Fin (n - k)) ℝ)
    (hgram : Mᵀ * M = packBlocks hn hn 0 0 0 (Sᵀ * S)) (j : ℕ) :
    Matrix.matrixSingularValue M j = Matrix.matrixSingularValue S j := by
  let D := Matrix.canonicalFullSVD S
  have hD : D.IsFullSVD S := Matrix.isFullSVD_canonicalFullSVD S
  rcases hD with ⟨hU, hV, hs, hanti, hS⟩
  let dS : Fin (n - k) → ℝ := fun r ↦
    if hr : r.1 < min p (n - k) then D.s ⟨r.1, hr⟩ ^ 2 else 0
  have hdS_nn : ∀ r : Fin (n - k), 0 ≤ dS r := fun r ↦ by
    dsimp [dS]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hdS_anti : Antitone dS := fun a b hab ↦ by
    dsimp [dS]
    by_cases hb : b.1 < min p (n - k)
    · have ha : a.1 < min p (n - k) := lt_of_le_of_lt hab hb
      simp only [ha, hb, ↓reduceDIte]
      exact pow_le_pow_left₀ (hs _) (hanti (Fin.le_def.mpr hab)) 2
    · simp only [hb, ↓reduceDIte]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hsig_sq : D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal dS := by
    ext a b; rw [Matrix.mul_apply]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a.1 < p
      · have ham : a.1 < min p (n - k) := lt_min ha a.2
        rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · simp only [Matrix.diagonal_apply_eq, Matrix.transpose_apply,
            Matrix.FullSVD.sigmaMatrix_apply, ↓reduceDIte, dS, ham, sq]
        · intro r _ hr
          have hne : r.1 ≠ a.1 := fun h ↦ hr (Fin.ext h)
          simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      · have ham : ¬ a.1 < min p (n - k) := fun h ↦ ha (lt_of_lt_of_le h (min_le_left p (n - k)))
        simp only [Matrix.diagonal_apply_eq, dS, ham, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : r.1 ≠ a.1 := fun h ↦ ha (h ▸ r.2)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · rw [Matrix.diagonal_apply_ne dS hab]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hra : r.1 = a.1
      · have hrb : r.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hra.symm.trans h))
        simp [Matrix.FullSVD.sigmaMatrix_apply, hrb]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, hra]
  have hSgram : Sᵀ * S = D.V * Matrix.diagonal dS * D.Vᵀ := by
    rw [hS, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc D.V * (D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
        = D.V * (D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal dS * D.Vᵀ := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU, Matrix.mul_one, hsig_sq]
  let d0 : Fin n → ℝ := fun r ↦ match splitEquiv hn r with | Sum.inl _ => 0 | Sum.inr r2 => dS r2
  have hd0_nn : ∀ r : Fin n, 0 ≤ d0 r := fun r ↦ by
    dsimp [d0]; cases splitEquiv hn r <;> [exact le_rfl; exact hdS_nn _]
  have hdiag0 : packBlocks hn hn 0 0 0 (Matrix.diagonal dS) = Matrix.diagonal d0 := by
    ext i j
    rcases (splitEquiv hn).symm.surjective i with ⟨a, rfl⟩
    rcases (splitEquiv hn).symm.surjective j with ⟨b, rfl⟩
    rw [packBlocks_def, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      dsimp only [d0]
      rw [Equiv.apply_symm_apply]
      cases a <;> simp
    · have hne : (splitEquiv hn).symm a ≠ (splitEquiv hn).symm b := fun h ↦
        hab ((splitEquiv hn).symm.injective h)
      rw [Matrix.diagonal_apply_ne d0 hne]
      cases a with
      | inl a1 => cases b with | inl b1 => simp | inr b2 => simp
      | inr a2 =>
        cases b with
        | inl b1 => simp
        | inr b2 => simp [Matrix.diagonal_apply_ne _ (fun h ↦ hab (congrArg Sum.inr h))]
  let W : Matrix (Fin n) (Fin n) ℝ := packBlocks hn hn 1 0 0 D.V
  have hone_orth : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; simp
  have hW_orth : W ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    orthogonalGroup_packBlocks hn hone_orth hV
  have hMgram : Mᵀ * M = W * Matrix.diagonal d0 * Wᵀ := by
    rw [hgram, hSgram]
    dsimp only [W]
    rw [← hdiag0, packBlocks_transpose, Matrix.transpose_one]
    simp only [Matrix.transpose_zero, packBlocks_mul_packBlocks, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  let eShift : Fin (n - k) ⊕ Fin (n - (n - k)) ≃ Fin k ⊕ Fin (n - k) :=
    (Equiv.sumCongr (Equiv.refl _) (finCongr (by omega : n - (n - k) = k))).trans
      (Equiv.sumComm _ _)
  let π : Equiv.Perm (Fin n) :=
    (splitEquiv (Nat.sub_le n k)).trans (eShift.trans (splitEquiv hn).symm)
  have hπ_apply : ∀ t : Fin n, d0 (π t) = if ht : t.1 < n - k then dS ⟨t.1, ht⟩ else 0 :=
    fun t ↦ by
      dsimp only [π, d0, eShift, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      by_cases ht : t.1 < n - k
      · have hsp : splitEquiv (Nat.sub_le n k) t = Sum.inl ⟨t.1, ht⟩ := by
          apply (splitEquiv (Nat.sub_le n k)).symm.injective
          rw [Equiv.symm_apply_apply, splitEquiv_symm_inl]
          ext; rfl
        rw [hsp]
        simp [ht]
      · have hge : n - k ≤ t.1 := Nat.le_of_not_lt ht
        have hsp : splitEquiv (Nat.sub_le n k) t = Sum.inr ⟨t.1 - (n - k), by omega⟩ := by
          apply (splitEquiv (Nat.sub_le n k)).symm.injective
          rw [Equiv.symm_apply_apply, splitEquiv_symm_inr]
          ext; simp [tailEmb_apply]; omega
        rw [hsp]
        simp [ht]
  have hπ_anti : Antitone (fun t : Fin n ↦ ‖d0 (π t)‖) := fun a b hab ↦ by
    have hnorm : ∀ r : Fin n, ‖d0 r‖ = d0 r := fun r ↦ Real.norm_of_nonneg (hd0_nn r)
    dsimp only
    rw [hnorm, hnorm, hπ_apply a, hπ_apply b]
    by_cases hb : b.1 < n - k
    · have ha : a.1 < n - k := lt_of_le_of_lt hab hb
      simp only [ha, hb, ↓reduceDIte]
      exact hdS_anti (Fin.le_def.mpr hab)
    · simp only [hb, ↓reduceDIte]
      split_ifs <;> [exact hdS_nn _; exact le_rfl]
  have hsq : Matrix.matrixSingularValue M j ^ 2 = Matrix.matrixSingularValue S j ^ 2 := by
    rw [← Matrix.matrixSingularValue_transpose_mul_self M j, hMgram,
      Matrix.matrixSingularValue_mul_orthogonal _ (Matrix.transpose_mem_orthogonalGroup hW_orth),
      Matrix.matrixSingularValue_orthogonal_mul hW_orth]
    by_cases hj : j < n
    · have hsv := Matrix.singularValues_toLin_diagonal
        (EuclideanSpace.basisFun (Fin n) ℝ) d0 π hπ_anti ⟨j, hj⟩
      have hsv' : Matrix.matrixSingularValue (Matrix.diagonal d0) j = d0 (π ⟨j, hj⟩) := by
        rw [Matrix.matrixSingularValue_eq_singularValues,
          Matrix.toEuclideanLin_eq_toLin_orthonormal]
        simpa only [Real.norm_of_nonneg (hd0_nn _)] using hsv
      rw [hsv', hπ_apply ⟨j, hj⟩]
      by_cases hjnk : j < n - k
      · simp only [hjnk, ↓reduceDIte, dS]
        by_cases hjp : j < min p (n - k)
        · simp only [hjp, ↓reduceDIte]
          exact congrArg (· ^ 2)
            ((Matrix.isFullSVD_canonicalFullSVD S).matrixSingularValue_eq ⟨j, hjp⟩).symm
        · push Not at hjp
          rw [dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hjp),
            Matrix.matrixSingularValue_of_le S hjp, zero_pow two_ne_zero]
      · push Not at hjnk
        have hle : min p (n - k) ≤ j := (min_le_right p (n - k)).trans hjnk
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hjnk),
          Matrix.matrixSingularValue_of_le S hle, zero_pow two_ne_zero]
    · push Not at hj
      have hSle : min p (n - k) ≤ j :=
        (min_le_right p (n - k)).trans ((Nat.sub_le n k).trans hj)
      rw [Matrix.matrixSingularValue_of_le (Matrix.diagonal d0) (by simpa using hj),
        Matrix.matrixSingularValue_of_le S hSle, zero_pow two_ne_zero]
  exact (sq_eq_sq₀ (Matrix.matrixSingularValue_nonneg _ _)
    (Matrix.matrixSingularValue_nonneg _ _)).mp hsq

theorem matrixSingularValue_packBlocks_zero_bottomRight {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (S : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) (j : ℕ) :
    Matrix.matrixSingularValue (packBlocks hm hn 0 0 0 S) j = Matrix.matrixSingularValue S j := by
  refine matrixSingularValue_eq_of_gram_packBlocks hn _ S ?_ j
  rw [packBlocks_transpose, packBlocks_mul_packBlocks]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

theorem matrixSingularValue_mergeCols_zero_left {m n k : ℕ} (hn : k ≤ n)
    (X : Matrix (Fin m) (Fin (n - k)) ℝ) (j : ℕ) :
    Matrix.matrixSingularValue (mergeCols hn (0 : Matrix (Fin m) (Fin k) ℝ) X) j =
      Matrix.matrixSingularValue X j := by
  refine matrixSingularValue_eq_of_gram_packBlocks hn _ X ?_ j
  have hhead : ∀ r (s : Fin k),
      mergeCols hn (0 : Matrix (Fin m) (Fin k) ℝ) X r (headEmb hn s) = 0 := fun r s ↦
    congrFun (congrFun (mergeCols_submatrix_headEmb hn _ X) r) s
  have htail : ∀ r (s : Fin (n - k)),
      mergeCols hn (0 : Matrix (Fin m) (Fin k) ℝ) X r (tailEmb hn s) = X r s := fun r s ↦
    congrFun (congrFun (mergeCols_submatrix_tailEmb hn _ X) r) s
  ext a b
  rcases (splitEquiv hn).symm.surjective a with ⟨a', rfl⟩
  rcases (splitEquiv hn).symm.surjective b with ⟨b', rfl⟩
  rw [Matrix.mul_apply, packBlocks_def, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  cases a' with
  | inl a1 =>
    rw [splitEquiv_symm_inl]
    cases b' with
    | inl b1 =>
      rw [splitEquiv_symm_inl]
      simp_rw [Matrix.transpose_apply, hhead]
      simp
    | inr b2 =>
      rw [splitEquiv_symm_inr]
      simp_rw [Matrix.transpose_apply, hhead]
      simp
  | inr a2 =>
    rw [splitEquiv_symm_inr]
    cases b' with
    | inl b1 =>
      rw [splitEquiv_symm_inl]
      simp_rw [Matrix.transpose_apply, hhead]
      simp
    | inr b2 =>
      rw [splitEquiv_symm_inr, Matrix.fromBlocks_apply₂₂]
      simp_rw [Matrix.transpose_apply, htail]
      rw [Matrix.mul_apply]
      rfl

/-- Residual Schur-complement permutation identity (`eq:schurcomplement`):
`P₁ * (A - A_k) * P₂ = [0 0; 0 S(A₁₁)]`. -/
theorem PartialLU.sub_approx_mul_perm {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) :
    F.rowPerm.permMatrix ℝ * (A - F.approx) * F.colPerm.permMatrix ℝ =
      packBlocks F.hk_m F.hk_n 0 0 0 F.schur := by
  have hr : F.rowPerm.permMatrix ℝ * F.rowPerm⁻¹.permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hc : F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have happ : F.rowPerm.permMatrix ℝ * F.approx * F.colPerm.permMatrix ℝ =
      packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) := by
    rw [PartialLU.approx_def]
    calc F.rowPerm.permMatrix ℝ * (F.rowPerm⁻¹.permMatrix ℝ *
          packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) *
          F.colPerm⁻¹.permMatrix ℝ) * F.colPerm.permMatrix ℝ
        = (F.rowPerm.permMatrix ℝ * F.rowPerm⁻¹.permMatrix ℝ) *
            packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) *
            (F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) := by
          rw [hr, hc, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, happ]
  change F.permuted - packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) = _
  rw [F.permuted_eq_packBlocks, packBlocks_sub, sub_self, sub_self, sub_self,
    ← PartialLU.schur_def]

theorem schurComplement_sv_eq_sub_approx {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) (j : ℕ) :
    Matrix.matrixSingularValue (A - F.approx) j = Matrix.matrixSingularValue F.schur j := by
  have h1 : Matrix.matrixSingularValue (A - F.approx) j =
      Matrix.matrixSingularValue (F.rowPerm.permMatrix ℝ * (A - F.approx) *
        F.colPerm.permMatrix ℝ) j := by
    rw [Matrix.matrixSingularValue_mul_orthogonal _ (permMatrix_mem_orthogonalGroup F.colPerm),
      Matrix.matrixSingularValue_orthogonal_mul (permMatrix_mem_orthogonalGroup F.rowPerm)]
  rw [h1, F.sub_approx_mul_perm, matrixSingularValue_packBlocks_zero_bottomRight]

theorem l2OpNorm_sub_approx_eq_schur {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) : l2OpNorm (A - F.approx) = l2OpNorm F.schur := by
  rw [l2OpNorm_eq_matrixSingularValue_zero, l2OpNorm_eq_matrixSingularValue_zero,
    schurComplement_sv_eq_sub_approx]

end SchurSingularValues

/-! ### 2. Single-Step Volume Swap Formula (`eq.volinterpreiterate`) and Interpolative Bounds -/

section VolumeSwapAndInterpolative

private lemma det_one_updateRow {k : ℕ} (i : Fin k) (v : Fin k → ℝ) :
    ((1 : Matrix (Fin k) (Fin k) ℝ).updateRow i v).det = v i := by
  have hv : v = ∑ c : Fin k, v c • (1 : Matrix (Fin k) (Fin k) ℝ) c := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hv]
  rw [Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]

private lemma det_one_updateCol {k : ℕ} (s : Fin k) (v : Fin k → ℝ) :
    ((1 : Matrix (Fin k) (Fin k) ℝ).updateCol s v).det = v s := by
  rw [← Matrix.det_transpose, ← Matrix.updateRow_transpose, Matrix.transpose_one,
    det_one_updateRow]

theorem det_updateRow_single_eq_updateCol_single {k : ℕ}
    (M N : Matrix (Fin k) (Fin k) ℝ) (i s : Fin k)
    (hagree : ∀ a b : Fin k, a ≠ i → b ≠ s → N a b = M a b) :
    (N.updateRow i (Pi.single s 1)).det = (M.updateCol s (Pi.single i 1)).det := by
  let Z : Matrix (Fin k) (Fin k) ℝ :=
    (M.updateRow i (Pi.single s 1)).updateCol s (Pi.single i 1)
  have hNZ : (N.updateRow i (Pi.single s 1)).det = Z.det := by
    let u : Fin k → ℝ := fun a ↦ if a = i then 0 else N a s
    have hsplit : N.updateRow i (Pi.single s 1) =
        Z.updateCol s (Pi.single i 1 + u) := by
      ext a b
      by_cases hb : b = s
      · subst hb
        by_cases ha : a = i
        · subst ha; simp [Z, u]
        · simp [Z, u, ha]
      · by_cases ha : a = i
        · subst ha; simp [Z, hb]
        · simp [Z, hb, ha, hagree a b ha hb]
    have hzero : (Z.updateCol s u).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero i fun b ↦ ?_
      by_cases hb : b = s
      · subst hb; simp [u]
      · simp [Z, hb]
    rw [hsplit, Matrix.det_updateCol_add, hzero, add_zero]
    have hZid : Z.updateCol s (Pi.single i 1) = Z := by
      ext a b
      by_cases hb : b = s
      · subst hb; simp [Z]
      · simp [Z, hb]
    rw [hZid]
  have hMZ : (M.updateCol s (Pi.single i 1)).det = Z.det := by
    let v : Fin k → ℝ := fun b ↦ if b = s then 0 else M i b
    have hsplit : M.updateCol s (Pi.single i 1) =
        Z.updateRow i (Pi.single s 1 + v) := by
      ext a b
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = s
        · subst hb; simp [Z, v]
        · simp [Z, v, hb]
      · by_cases hb : b = s
        · subst hb; simp [Z, ha]
        · simp [Z, hb, ha]
    have hzero : (Z.updateRow i v).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero s fun a ↦ ?_
      by_cases ha : a = i
      · subst ha; simp [v]
      · simp [Z, ha]
    rw [hsplit, Matrix.det_updateRow_add, hzero, add_zero]
    have hZid : Z.updateRow i (Pi.single s 1) = Z := by
      ext a b
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = s
        · subst hb; simp [Z]
        · simp [Z, hb]
      · simp [Z, ha]
    rw [hZid]
  exact hNZ.trans hMZ.symm

/-- **Rank-two swap volume ratio formula (`eq.volinterpreiterate`)**: interchanging row `i` with
`k + j` and column `s` with `k + t` in `P₁ A P₂` scales the volume of `A₁₁` by
`|(A₁₁⁻¹ A₁₂)_{s, t} (A₂₁ A₁₁⁻¹)_{j, i} + (A₁₁⁻¹)_{s, i} S(A₁₁)_{j, t}|`. -/
theorem vol_swap_row_col_ratio_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) (i s : Fin k) (j : Fin (m - k)) (t : Fin (n - k)) :
    let rowMap : Fin k → Fin m := Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j)
    let colMap : Fin k → Fin n := Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t)
    Matrix.matrixVolume (F.permuted.submatrix rowMap colMap) / Matrix.matrixVolume F.A11 =
      |(F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i + F.A11⁻¹ s i * F.schur j t| := by
  intro rowMap colMap
  let M : Matrix (Fin k) (Fin k) ℝ := F.A11
  let Lupd : Matrix (Fin k) (Fin k) ℝ :=
    (1 : Matrix (Fin k) (Fin k) ℝ).updateRow i ((F.A21 * M⁻¹) j)
  let Rupd : Matrix (Fin k) (Fin k) ℝ :=
    (1 : Matrix (Fin k) (Fin k) ℝ).updateCol s (fun a ↦ (M⁻¹ * F.A12) a t)
  let M0 : Matrix (Fin k) (Fin k) ℝ := Lupd * M * Rupd
  have hLM_row_ne : ∀ {a : Fin k} (ha : a ≠ i) (b : Fin k), (Lupd * M) a b = M a b := by
    intro a ha b
    rw [Matrix.mul_apply]
    simp only [Lupd, Matrix.updateRow_ne ha, Matrix.one_apply]
    simp
  have hLM_row_eq : ∀ b : Fin k, (Lupd * M) i b = F.A21 j b := by
    intro b
    rw [Matrix.mul_apply]
    simp only [Lupd, Matrix.updateRow_self]
    rw [← Matrix.mul_apply, Matrix.mul_assoc, Matrix.nonsing_inv_mul M F.hA11_det, Matrix.mul_one]
  have hM0_col_ne : ∀ (a : Fin k) {b : Fin k} (hb : b ≠ s),
      M0 a b = (Lupd * M) a b := by
    intro a b hb
    change ((Lupd * M) * Rupd) a b = (Lupd * M) a b
    rw [Matrix.mul_apply]
    simp only [Rupd, Matrix.updateCol_ne hb, Matrix.one_apply]
    simp
  have hM0_col_eq_ne : ∀ {a : Fin k} (ha : a ≠ i), M0 a s = F.A12 a t := by
    intro a ha
    change ((Lupd * M) * Rupd) a s = F.A12 a t
    rw [Matrix.mul_apply]
    have hrow : ∀ c, (Lupd * M) a c = M a c := hLM_row_ne ha
    simp_rw [hrow, Rupd, Matrix.updateCol_self]
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M F.hA11_det, Matrix.one_mul]
  have hM0_is : M0 i s = (F.A21 * M⁻¹ * F.A12) j t := by
    change ((Lupd * M) * Rupd) i s = (F.A21 * M⁻¹ * F.A12) j t
    rw [Matrix.mul_apply]
    simp_rw [hLM_row_eq, Rupd, Matrix.updateCol_self]
    rw [← Matrix.mul_apply, Matrix.mul_assoc]
  have hhat : F.permuted.submatrix rowMap colMap =
      M0.updateRow i (M0 i + F.schur j t • Pi.single s 1) := by
    ext a b
    rw [Matrix.submatrix_apply]
    by_cases ha : a = i
    · subst ha
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        rowMap, Function.update_self]
      by_cases hb : b = s
      · subst hb
        simp only [colMap, Function.update_self, Pi.single_eq_same, mul_one, hM0_is,
          PartialLU.schur_def]
        dsimp only [M]
        change F.A22 j t = (F.A21 * F.A11⁻¹ * F.A12) j t + (F.A22 - F.A21 * F.A11⁻¹ * F.A12) j t
        rw [Matrix.sub_apply]
        ring
      · simp only [colMap, Function.update_of_ne hb, Pi.single_eq_of_ne hb, mul_zero, add_zero,
          hM0_col_ne a hb, hLM_row_eq b]
        rfl
    · simp only [Matrix.updateRow_ne ha, rowMap, Function.update_of_ne ha]
      by_cases hb : b = s
      · subst hb
        simp only [colMap, Function.update_self, hM0_col_eq_ne ha]
        rfl
      · simp only [colMap, Function.update_of_ne hb, hM0_col_ne a hb, hLM_row_ne ha b]
        rfl
  have hdet_M0 : M0.det = (F.A21 * M⁻¹) j i * (M⁻¹ * F.A12) s t * M.det := by
    dsimp only [M0]
    rw [Matrix.det_mul, Matrix.det_mul, det_one_updateRow, det_one_updateCol]
    ring
  have hdet_upd : (M0.updateRow i (Pi.single s 1)).det = M.det * M⁻¹ s i := by
    have hagree : ∀ a b : Fin k, a ≠ i → b ≠ s → M0 a b = M a b := fun a b ha hb ↦ by
      rw [hM0_col_ne a hb, hLM_row_ne ha b]
    rw [det_updateRow_single_eq_updateCol_single M M0 i s hagree]
    have hcram := congrFun (M.det_smul_inv_mulVec_eq_cramer (Pi.single i 1) F.hA11_det) s
    rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcram
    have hmv : (M⁻¹ *ᵥ Pi.single i 1) s = M⁻¹ s i := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmv] at hcram
    exact hcram.symm
  have hdet_hat : (F.permuted.submatrix rowMap colMap).det =
      ((M⁻¹ * F.A12) s t * (F.A21 * M⁻¹) j i + M⁻¹ s i * F.schur j t) * M.det := by
    rw [hhat, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      hdet_M0, hdet_upd]
    ring
  have hM_ne : M.det ≠ 0 := F.hA11_det.ne_zero
  rw [Matrix.matrixVolume_eq_abs_det, Matrix.matrixVolume_eq_abs_det, hdet_hat, abs_mul]
  dsimp only [M] at hM_ne ⊢
  rw [mul_div_cancel_right₀ _ (abs_ne_zero.mpr hM_ne)]

/-- **Interpolative bounds for near-local / local maxvol GE pivots (`eq:InterpolativeBounds`)**:
if `F.A11` is `γ`-near-local maximum volume in `A`, then `InterpolativeBoundsGE F γ` and
`‖F.A11⁻¹‖_max * ‖F.schur‖_max ≤ γ + γ² ≤ 2γ²`. -/
theorem interpolativeBoundsGE_of_isNearLocalMaxVol {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ) :
    InterpolativeBoundsGE F γ ∧
      Matrix.entryMaxNorm F.A11⁻¹ * Matrix.entryMaxNorm F.schur ≤ γ + γ ^ 2 := by
  let I0 : Fin k ↪ Fin m := (headEmb F.hk_m).trans F.rowPerm.toEmbedding
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  let u0 := nodeOfEmb I0 J0
  have hγ : 1 ≤ γ := hmaxvol.one_le
  have hA11_eq : A.submatrix I0 J0 = F.A11 := by
    ext a b
    simp only [I0, J0, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Matrix.submatrix_apply, PartialLU.A11_def, PartialLU.permuted_def,
      permMatrix_mul_mul_permMatrix_apply]
  have hvol_u0 : Matrix.matrixVolume (submatrixOf A u0) = Matrix.matrixVolume F.A11 := by
    rw [matrixVolume_submatrixOf_nodeOfEmb, hA11_eq]
  have hswap_bound : ∀ (rowMap : Fin k → Fin m) (colMap : Fin k → Fin n),
      Function.Injective rowMap → Function.Injective colMap →
      (Finset.univ.image (fun a ↦ F.rowPerm (rowMap a)) \ u0.1.1).card ≤ 1 →
      (Finset.univ.image (fun b ↦ F.colPerm.symm (colMap b)) \ u0.2.1).card ≤ 1 →
      Matrix.matrixVolume (F.permuted.submatrix rowMap colMap) ≤ γ * Matrix.matrixVolume F.A11 := by
    intro rowMap colMap hr_inj hc_inj hrcard hccard
    let rEmb : Fin k ↪ Fin m := ⟨fun a ↦ F.rowPerm (rowMap a), F.rowPerm.injective.comp hr_inj⟩
    let cEmb : Fin k ↪ Fin n :=
      ⟨fun b ↦ F.colPerm.symm (colMap b), F.colPerm.symm.injective.comp hc_inj⟩
    have hsub_eq : A.submatrix rEmb cEmb = F.permuted.submatrix rowMap colMap := by
      ext a b
      simp [rEmb, cEmb, PartialLU.permuted_def, permMatrix_mul_mul_permMatrix_apply]
    have hle := hmaxvol.2 (nodeOfEmb rEmb cEmb) hrcard hccard
    rwa [matrixVolume_submatrixOf_nodeOfEmb, hsub_eq, hvol_u0] at hle
  have hcol_norm : Matrix.entryMaxNorm (F.A11⁻¹ * F.A12) ≤ γ := by
    rw [Matrix.entryMaxNorm_le_iff]
    refine ⟨by linarith, fun s t ↦ ?_⟩
    have hcram := Matrix.inv_mul_submatrix_apply (A := F.permuted)
      (S := headEmb F.hk_m) (T := headEmb F.hk_n) F.hA11_det s (tailEmb F.hk_n t)
    have hlhs : ((F.permuted.submatrix (headEmb F.hk_m) (headEmb F.hk_n))⁻¹ *
        F.permuted.submatrix (headEmb F.hk_m) id) s (tailEmb F.hk_n t) =
        (F.A11⁻¹ * F.A12) s t := by
      simp only [PartialLU.A11_def, PartialLU.A12_def, Matrix.mul_apply, Matrix.submatrix_apply,
        id_eq]
    rw [hlhs] at hcram
    have hc_inj : Function.Injective (Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t)) := by
      intro a b hab
      by_cases ha : a = s <;> by_cases hb : b = s
      · rw [ha, hb]
      · simp only [ha, Function.update_self, Function.update_of_ne hb] at hab
        have hv := congrArg Fin.val hab
        simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv
        omega
      · simp only [hb, Function.update_self, Function.update_of_ne ha] at hab
        have hv := congrArg Fin.val hab
        simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv
        omega
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact (headEmb F.hk_n).injective hab
    have hccard : (Finset.univ.image (fun b ↦
        F.colPerm.symm (Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t) b)) \ u0.2.1).card ≤
        1 := by
      refine (Finset.card_le_card (t := {F.colPerm.symm (tailEmb F.hk_n t)}) fun z hz ↦ ?_).trans
        (by simp)
      rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
      rcases Finset.mem_image.mp hz1 with ⟨b, _, rfl⟩
      by_cases hb : b = s
      · subst hb; simp
      · exfalso; apply hz2
        simp only [Function.update_of_ne hb, u0, nodeOfEmb_snd_val, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨b, rfl⟩
    have hrcard : (Finset.univ.image (fun a ↦ F.rowPerm (headEmb F.hk_m a)) \ u0.1.1).card ≤ 1 := by
      have hem : Finset.univ.image (fun a ↦ F.rowPerm (headEmb F.hk_m a)) \ u0.1.1 = ∅ := by
        ext z; simp [u0, I0]
      rw [hem, Finset.card_empty]
      exact Nat.zero_le 1
    have hle := hswap_bound (headEmb F.hk_m)
      (Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t)) (headEmb F.hk_m).injective hc_inj
      hrcard hccard
    rw [Matrix.matrixVolume_eq_abs_det, Matrix.matrixVolume_eq_abs_det] at hle
    rw [hcram, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr F.hA11_det.ne_zero)).mpr hle
  have hrow_norm : Matrix.entryMaxNorm (F.A21 * F.A11⁻¹) ≤ γ := by
    rw [Matrix.entryMaxNorm_le_iff]
    refine ⟨by linarith, fun j i ↦ ?_⟩
    have hcram := Matrix.submatrix_mul_inv_apply (A := F.permuted)
      (S := headEmb F.hk_m) (T := headEmb F.hk_n) F.hA11_det (tailEmb F.hk_m j) i
    have hlhs : (F.permuted.submatrix id (headEmb F.hk_n) *
        (F.permuted.submatrix (headEmb F.hk_m) (headEmb F.hk_n))⁻¹) (tailEmb F.hk_m j) i =
        (F.A21 * F.A11⁻¹) j i := by
      simp only [PartialLU.A11_def, PartialLU.A21_def, Matrix.mul_apply, Matrix.submatrix_apply,
        id_eq]
    rw [hlhs] at hcram
    have hr_inj : Function.Injective (Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j)) := by
      intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · simp only [ha, Function.update_self, Function.update_of_ne hb] at hab
        have hv := congrArg Fin.val hab
        simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv
        omega
      · simp only [hb, Function.update_self, Function.update_of_ne ha] at hab
        have hv := congrArg Fin.val hab
        simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv
        omega
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact (headEmb F.hk_m).injective hab
    have hrcard : (Finset.univ.image (fun a ↦
        F.rowPerm (Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j) a)) \ u0.1.1).card ≤
        1 := by
      refine (Finset.card_le_card (t := {F.rowPerm (tailEmb F.hk_m j)}) fun z hz ↦ ?_).trans
        (by simp)
      rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
      rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
      by_cases ha : a = i
      · subst ha; simp
      · exfalso; apply hz2
        simp only [Function.update_of_ne ha, u0, nodeOfEmb_fst_val, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨a, rfl⟩
    have hccard : (Finset.univ.image (fun b ↦ F.colPerm.symm (headEmb F.hk_n b)) \ u0.2.1).card ≤
        1 := by
      have hem : Finset.univ.image (fun b ↦ F.colPerm.symm (headEmb F.hk_n b)) \ u0.2.1 = ∅ := by
        ext z; simp [u0, J0]
      rw [hem, Finset.card_empty]
      exact Nat.zero_le 1
    have hle := hswap_bound (Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j))
      (headEmb F.hk_n) hr_inj (headEmb F.hk_n).injective hrcard hccard
    rw [Matrix.matrixVolume_eq_abs_det, Matrix.matrixVolume_eq_abs_det] at hle
    rw [hcram, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr F.hA11_det.ne_zero)).mpr hle
  refine ⟨⟨hrow_norm, hcol_norm⟩, ?_⟩
  by_cases hkn : k = 0 ∨ m - k = 0 ∨ n - k = 0
  · rcases hkn with rfl | hm0 | hn0
    · have hinv0 : Matrix.entryMaxNorm F.A11⁻¹ = 0 := by
        refine le_antisymm ?_ (Matrix.entryMaxNorm_nonneg _)
        rw [Matrix.entryMaxNorm_le_iff]
        exact ⟨le_rfl, fun a _ ↦ Fin.elim0 a⟩
      rw [hinv0, zero_mul]; nlinarith
    · have hS0 : Matrix.entryMaxNorm F.schur = 0 := by
        refine le_antisymm ?_ (Matrix.entryMaxNorm_nonneg _)
        rw [Matrix.entryMaxNorm_le_iff]
        exact ⟨le_rfl, fun a _ ↦ Fin.elim0 ⟨a.1, hm0 ▸ a.2⟩⟩
      rw [hS0, mul_zero]; nlinarith
    · have hS0 : Matrix.entryMaxNorm F.schur = 0 := by
        refine le_antisymm ?_ (Matrix.entryMaxNorm_nonneg _)
        rw [Matrix.entryMaxNorm_le_iff]
        exact ⟨le_rfl, fun _ b ↦ Fin.elim0 ⟨b.1, hn0 ▸ b.2⟩⟩
      rw [hS0, mul_zero]; nlinarith
  · push Not at hkn
    rcases hkn with ⟨hk0, hm0, hn0⟩
    have hall : ∀ (s i : Fin k) (j : Fin (m - k)) (t : Fin (n - k)),
        |F.A11⁻¹ s i| * |F.schur j t| ≤ γ + γ ^ 2 := by
      intro s i j t
      have hr_inj : Function.Injective (Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j)) :=
        fun a b hab ↦ by
          by_cases ha : a = i <;> by_cases hb : b = i
          · rw [ha, hb]
          · simp only [ha, Function.update_self, Function.update_of_ne hb] at hab
            have hv := congrArg Fin.val hab
            simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
          · simp only [hb, Function.update_self, Function.update_of_ne ha] at hab
            have hv := congrArg Fin.val hab
            simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
          · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact (headEmb F.hk_m).injective hab
      have hc_inj : Function.Injective (Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t)) :=
        fun a b hab ↦ by
          by_cases ha : a = s <;> by_cases hb : b = s
          · rw [ha, hb]
          · simp only [ha, Function.update_self, Function.update_of_ne hb] at hab
            have hv := congrArg Fin.val hab
            simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
          · simp only [hb, Function.update_self, Function.update_of_ne ha] at hab
            have hv := congrArg Fin.val hab
            simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
          · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact (headEmb F.hk_n).injective hab
      have hrcard : (Finset.univ.image (fun a ↦
          F.rowPerm (Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j) a)) \ u0.1.1).card ≤
          1 := by
        refine (Finset.card_le_card (t := {F.rowPerm (tailEmb F.hk_m j)})
          fun z hz ↦ ?_).trans (by simp)
        rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
        rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
        by_cases ha : a = i
        · subst ha; simp
        · exfalso; apply hz2
          simp only [Function.update_of_ne ha, u0, nodeOfEmb_fst_val, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact ⟨a, rfl⟩
      have hccard : (Finset.univ.image (fun b ↦
          F.colPerm.symm (Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t) b)) \
          u0.2.1).card ≤ 1 := by
        refine (Finset.card_le_card (t := {F.colPerm.symm (tailEmb F.hk_n t)})
          fun z hz ↦ ?_).trans (by simp)
        rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
        rcases Finset.mem_image.mp hz1 with ⟨b, _, rfl⟩
        by_cases hb : b = s
        · subst hb; simp
        · exfalso; apply hz2
          simp only [Function.update_of_ne hb, u0, nodeOfEmb_snd_val, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact ⟨b, rfl⟩
      have hvol_pos : 0 < Matrix.matrixVolume F.A11 := by
        rw [Matrix.matrixVolume_eq_abs_det]
        exact abs_pos.mpr F.hA11_det.ne_zero
      have hle := (div_le_iff₀ hvol_pos).mpr (hswap_bound _ _ hr_inj hc_inj hrcard hccard)
      rw [vol_swap_row_col_ratio_eq F i s j t] at hle
      have htri : |F.A11⁻¹ s i * F.schur j t| ≤
          |(F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i + F.A11⁻¹ s i * F.schur j t| +
            |(F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i| := by
        have := abs_sub_le ((F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i +
          F.A11⁻¹ s i * F.schur j t) 0 ((F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i)
        simpa [sub_zero] using this
      have hprod1 : |(F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i| ≤ γ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul
          ((Matrix.abs_entry_le_entryMaxNorm _ s t).trans hcol_norm)
          ((Matrix.abs_entry_le_entryMaxNorm _ j i).trans hrow_norm)
          (abs_nonneg _) (by linarith)
      rw [abs_mul] at htri
      exact htri.trans (add_le_add hle hprod1)
    obtain ⟨s, i, hsi⟩ := Matrix.exists_abs_apply_eq_maxSubdet_one
      (Nat.pos_of_ne_zero hk0) (Nat.pos_of_ne_zero hk0) F.A11⁻¹
    obtain ⟨j, t, hjt⟩ := Matrix.exists_abs_apply_eq_maxSubdet_one
      (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hn0) F.schur
    rw [(Matrix.entryMaxNorm_eq_maxSubdet_one F.A11⁻¹).trans hsi.symm,
      (Matrix.entryMaxNorm_eq_maxSubdet_one F.schur).trans hjt.symm]
    exact hall s i j t

theorem interpolativeBoundsGE_of_isLocalMaxVol {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k)
    (hmaxvol : IsLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))) :
    InterpolativeBoundsGE F 1 ∧
      Matrix.entryMaxNorm F.A11⁻¹ * Matrix.entryMaxNorm F.schur ≤ 2 := by
  have h := interpolativeBoundsGE_of_isNearLocalMaxVol F hmaxvol
  exact ⟨h.1, h.2.trans (by norm_num)⟩

end VolumeSwapAndInterpolative

end Papers.arxiv_2405_04330
