module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pratihar, K. C. Sivakumar, "Graph
   theoretic proofs for some results on banded inverses of $M$-matrices", arXiv:2412.18611 (v1),
   https://arxiv.org/abs/2412.18611. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18611/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import Papers.arxiv_2412_18611.DigraphExpansion

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.Data.List.TFAE

/-!
# M-Matrix Characterizations and Off-Diagonal Positivity via Digraphs

Formalization of Section 1 (submatrix conventions and Theorem 1.1) and Section 2 (Theorem 2.3,
Example 2.4, Example 2.5, and Remark 2) of S. Pratihar and K. C. Sivakumar, *Graph theoretic
proofs for some results on banded inverses of $M$-matrices* (`arXiv:2412.18611v1`).

## Main declarations

* `Papers.«arxiv-2412.18611».submatrixAsc`: the submatrix $A[\alpha \mid \beta]$ formed by
  arranging the row indices $\alpha$ and column indices $\beta$ in ascending order.
* `Papers.«arxiv-2412.18611».zMatrix_nonsingularMMatrix_tfae`: five-way equivalence (Theorem 1.1)
  characterizing when a $Z$-matrix is a nonsingular $M$-matrix.
* `Papers.«arxiv-2412.18611».inv_offDiag_pos_iff_exists_path`: Theorem 2.3, showing that for a
  nonsingular $M$-matrix $A$ and $i \neq j$, $(A^{-1})_{ij} > 0$ if and only if there is a directed
  path from $v_i$ to $v_j$ in $\mathcal{D}(A)$.
* `Papers.«arxiv-2412.18611».ex24Matrix`, `Papers.«arxiv-2412.18611».ex25Matrix`: concrete
  $3 \times 3$ matrices of Examples 2.4 and 2.5 and Remark 2.

## Source correspondence

* `main.tex`:
  - Section 1 (`main.tex:61-75`): `submatrixAsc`, `principalMinor_eq_det_submatrixAsc`,
    `nonsingularMMatrix_diag_pos`, `isNonsingularMMatrix_of_rowSum_pos`,
    `zMatrix_nonsingularMMatrix_tfae` (`\label{invertible M matrix}`).
  - Section 2 (`main.tex:108-167`): `nonsingularMMatrix_inv_diag_pos`,
    `inv_offDiag_pos_iff_exists_path` (`\label{graph}`), `ex24Matrix`
    (`\label{example for inverse entries using graph}`, Remark 2), `ex25Matrix`
    (`\label{cycles}`).
-/

public section

namespace Papers.arxiv_2412_18611

open Finset Matrix

/-! ### Section 1: Ascending-Index Submatrices and Theorem 1.1 -/

section SubmatrixAndMMatrix

/-- The submatrix $A[\alpha \mid \beta]$ obtained by ordering the selected row subset `α` and
column subset `β` of `Fin n` in ascending order. -/
def submatrixAsc {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (α β : Finset (Fin n)) : Matrix (Fin α.card) (Fin β.card) R :=
  A.submatrix (α.orderEmbOfFin rfl) (β.orderEmbOfFin rfl)

/-- Entry evaluation for `submatrixAsc`. -/
@[simp, grind =]
theorem submatrixAsc_apply {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (α β : Finset (Fin n)) (i : Fin α.card) (j : Fin β.card) :
    submatrixAsc A α β i j = A (α.orderEmbOfFin rfl i) (β.orderEmbOfFin rfl j) := by rfl

/-- The principal minor `A.principalMinor α` agrees with `(submatrixAsc A α α).det`. -/
theorem principalMinor_eq_det_submatrixAsc {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (α : Finset (Fin n)) :
    A.principalMinor α = (submatrixAsc A α α).det := by
  rw [principalMinor_def, submatrixAsc]
  let e : Fin α.card ≃ ↥α :=
    { toFun := fun i ↦ ⟨α.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem α rfl i⟩
      invFun := fun x ↦ (α.orderIsoOfFin rfl).symm x
      left_inv := fun i ↦ by
        apply (α.orderEmbOfFin rfl).injective
        change ((α.orderIsoOfFin rfl) ((α.orderIsoOfFin rfl).symm
          ⟨α.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem α rfl i⟩)).1 = α.orderEmbOfFin rfl i
        rw [(α.orderIsoOfFin rfl).apply_symm_apply]
      right_inv := fun x ↦
        Subtype.ext (congrArg Subtype.val ((α.orderIsoOfFin rfl).apply_symm_apply x)) }
  exact (det_submatrix_equiv_self e (A.submatrix (Subtype.val : ↥α → Fin n) Subtype.val)).symm

/-- The complementary principal minor `A.principalMinor αᶜ` agrees with
`(submatrixAsc A αᶜ αᶜ).det`. -/
theorem principalMinor_compl_eq_det_submatrixAsc {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (α : Finset (Fin n)) :
    A.principalMinor αᶜ = (submatrixAsc A αᶜ αᶜ).det :=
  principalMinor_eq_det_submatrixAsc A αᶜ

/-- Every diagonal entry of a nonsingular $M$-matrix is strictly positive. -/
theorem nonsingularMMatrix_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) (i : ι) : 0 < A i i :=
  hA.isPMatrix.diag_pos i

/-- If a $Z$-matrix $A$ has strictly positive row sums, then $A$ is a nonsingular $M$-matrix. -/
theorem isNonsingularMMatrix_of_rowSum_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hrow : ∀ i : ι, 0 < ∑ j : ι, A i j) :
    A.IsNonsingularMMatrix := by
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨hZ, isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos ?_ ?_⟩
  · rw [isStrictlyRowDiagDominant_iff]
    intro i
    rw [offDiagRowSum_def]
    simp_rw [Real.norm_eq_abs]
    have hoff_eq : (∑ j ∈ Finset.univ.erase i, |A i j|) =
        - ∑ j ∈ Finset.univ.erase i, A i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact abs_of_nonpos (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm)
    have hsplit : ∑ j : ι, A i j = A i i + ∑ j ∈ Finset.univ.erase i, A i j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)).symm
    have hri := hrow i
    rw [hsplit] at hri
    have hoff_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |A i j| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    rw [hoff_eq] at hoff_nonneg ⊢
    rw [abs_of_pos (by linarith)]
    linarith
  · intro i
    have hsplit : ∑ j : ι, A i j = A i i + ∑ j ∈ Finset.univ.erase i, A i j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)).symm
    have hri := hrow i
    rw [hsplit] at hri
    have hoff_nonpos : ∑ j ∈ Finset.univ.erase i, A i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hZ.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm
    linarith

private lemma isPMatrix_of_isZMatrix_of_exists_pos_mulVec_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hpos : ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i) : A.IsPMatrix := by
  obtain ⟨x, hx, hAx⟩ := hpos
  let B : Matrix ι ι ℝ := A * diagonal x
  have hBZ : B.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    simp only [B, mul_diagonal]
    exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij) (hx j).le
  have hBrow : ∀ i : ι, 0 < ∑ j : ι, B i j := by
    intro i
    have heq : ∑ j : ι, B i j = (A *ᵥ x) i := by
      simp [B, mulVec, dotProduct, mul_diagonal]
    rw [heq]
    exact hAx i
  have hBM : B.IsNonsingularMMatrix := isNonsingularMMatrix_of_rowSum_pos hBZ hBrow
  exact (isPMatrix_mul_diagonal_iff hx).mp hBM.isPMatrix

private lemma inv_isEntrywiseNonneg_of_isNonsingularMMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
  refine ⟨hA.isUnit, ?_⟩
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := hA
  have hα_pos : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
  let B : Matrix ι ι ℝ := α⁻¹ • N
  have hB_nonneg : B.IsEntrywiseNonneg := hN.smul (inv_nonneg.mpr hα_pos.le)
  have hB_pow : ∀ k : ℕ, B ^ k = (α⁻¹ ^ k) • (N ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_smul, ← pow_succ, ← pow_succ]
  obtain ⟨C, hC, ρ, hρ_mem, hbound⟩ := exists_norm_pow_le_of_perronRoot_lt hρ
  have hratio_lt : ρ / α < 1 := (div_lt_one hα_pos).mpr hρ_mem.2
  have hratio_nonneg : 0 ≤ ρ / α := div_nonneg hρ_mem.1.le hα_pos.le
  have hsummable_entry : ∀ i j : ι, Summable fun k : ℕ ↦ (B ^ k) i j := by
    intro i j
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ C * (ρ / α) ^ k)
      ((summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left C) fun k ↦ ?_
    rw [Real.norm_eq_abs, hB_pow k, Matrix.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hα_pos.le) k), div_eq_inv_mul, mul_pow]
    calc (α⁻¹) ^ k * |(N ^ k) i j| ≤ (α⁻¹) ^ k * (C * ρ ^ k) :=
          mul_le_mul_of_nonneg_left (hbound k i j) (pow_nonneg (inv_nonneg.mpr hα_pos.le) k)
      _ = C * ((α⁻¹) ^ k * ρ ^ k) := by ring
  let S : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, (B ^ k) i j
  have hsub_eq : α • (1 : Matrix ι ι ℝ) - N = α • (1 - B) := by
    ext i j
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
  have hmul_S : (1 - B) * S = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hterm_eq : ∀ m : ι,
        (1 - B) i m * S m j = ∑' k : ℕ, (1 - B) i m * (B ^ k) m j := fun m ↦
      ((hsummable_entry m j).tsum_mul_left ((1 - B) i m)).symm
    simp_rw [hterm_eq]
    rw [← Summable.tsum_finsetSum fun m _ ↦
      (hsummable_entry m j).mul_left ((1 - B) i m)]
    have hrow_k : ∀ k : ℕ,
        (∑ m : ι, (1 - B) i m * (B ^ k) m j) = (B ^ k) i j - (B ^ (k + 1)) i j := by
      intro k
      have hmul_k : ((1 - B) * B ^ k) i j = (B ^ k) i j - (B ^ (k + 1)) i j := by
        rw [sub_mul, one_mul, pow_succ', Matrix.sub_apply]
      simpa [Matrix.mul_apply] using hmul_k
    simp_rw [hrow_k]
    have htele := (hsummable_entry i j).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero] at htele
    have hdiff_sum :
        (∑' k : ℕ, ((B ^ k) i j - (B ^ (k + 1)) i j)) =
          (∑' k : ℕ, (B ^ k) i j) - ∑' k : ℕ, (B ^ (k + 1)) i j :=
      (hsummable_entry i j).tsum_sub ((summable_nat_add_iff 1).mpr (hsummable_entry i j))
    rw [hdiff_sum, ← htele]
    ring
  have hmul_all : (α • (1 - B)) * (α⁻¹ • S) = 1 := by
    rw [smul_mul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul, hmul_S]
  rw [hsub_eq, inv_eq_right_inv hmul_all, isEntrywiseNonneg_iff]
  intro i j
  simp only [S, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr hα_pos.le) ?_
  exact tsum_nonneg fun k ↦ (hB_nonneg.pow k).apply i j

/-- **Theorem 1.1** (`\label{invertible M matrix}`): for a $Z$-matrix $A$, the following five
conditions are equivalent:
1. $A$ is a nonsingular $M$-matrix (`A.IsNonsingularMMatrix`).
2. Every real eigenvalue of each principal submatrix of $A$ is positive.
3. All principal minors of $A$ are positive (`A.IsPMatrix`).
4. $A^{-1}$ exists and $A^{-1} \ge 0$.
5. There exists $x > 0$ such that $Ax > 0$. -/
theorem zMatrix_nonsingularMMatrix_tfae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    List.TFAE [
      A.IsNonsingularMMatrix,
      ∀ (s : Finset ι) (μ : ℝ) (v : s → ℝ),
        v ≠ 0 → (A.submatrix (Subtype.val : s → ι) Subtype.val) *ᵥ v = μ • v → 0 < μ,
      A.IsPMatrix,
      IsUnit A ∧ A⁻¹.IsEntrywiseNonneg,
      ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i
    ] := by
  tfae_have 1 → 2 := by
    intro hA s μ v hv hμ
    by_contra hle; push Not at hle
    have hAs : (A.submatrix (Subtype.val : s → ι) Subtype.val).IsNonsingularMMatrix := by
      rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
      refine ⟨?_, hA.isPMatrix.submatrix_injective Subtype.val_injective⟩
      rw [isZMatrix_iff]; intro i j hij
      exact hZ.offDiag_nonpos (fun h ↦ hij (Subtype.ext h))
    have hshift :
        (A.submatrix (Subtype.val : s → ι) Subtype.val + diagonal (fun _ : s ↦ -μ)).det ≠ 0 :=
      (hAs.add_diagonal fun _ ↦ neg_nonneg.mpr hle).det_ne_zero
    have hsing :
        (A.submatrix (Subtype.val : s → ι) Subtype.val + diagonal (fun _ : s ↦ -μ)) *ᵥ v = 0 := by
      ext i
      have hi := congrFun hμ i
      simp only [add_mulVec, mulVec_diagonal, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      linarith
    exact hv (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hshift))
      (by simpa using hsing))
  tfae_have 2 → 3 := by
    intro heig
    rw [isPMatrix_iff]; intro s _
    by_contra hle; push Not at hle
    let As : Matrix s s ℝ := A.submatrix (Subtype.val : s → ι) Subtype.val
    let M : ℝ := 1 + ∑ i : s, ∑ j : s, |As i j|
    have hM_pos : 0 < M := by
      have hsum : 0 ≤ ∑ i : s, ∑ j : s, |As i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hM_det : 0 < (As + M • (1 : Matrix s s ℝ)).det := by
      refine (isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos ?_ ?_).det_pos
      · rw [isStrictlyRowDiagDominant_iff]; intro i
        rw [offDiagRowSum_def]
        simp_rw [Real.norm_eq_abs]
        have hoff_le : (∑ j ∈ Finset.univ.erase i, |(As + M • (1 : Matrix s s ℝ)) i j|) ≤
            (∑ j : s, |As i j|) - |As i i| := by
          have hsplit : ∑ j : s, |As i j| = |As i i| + ∑ j ∈ Finset.univ.erase i, |As i j| :=
            (Finset.add_sum_erase Finset.univ (fun j : s ↦ |As i j|) (Finset.mem_univ i)).symm
          have herase : (∑ j ∈ Finset.univ.erase i, |(As + M • (1 : Matrix s s ℝ)) i j|) =
              ∑ j ∈ Finset.univ.erase i, |As i j| := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [(Finset.ne_of_mem_erase hj).symm]
          linarith
        have hrow_le : ∑ j : s, |As i j| ≤ ∑ k : s, ∑ j : s, |As k j| :=
          Finset.single_le_sum (f := fun k : s ↦ ∑ j : s, |As k j|)
            (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have hdiag_ge : 1 + ∑ k : s, ∑ j : s, |As k j| - |As i i| ≤
            |(As + M • (1 : Matrix s s ℝ)) i i| := by
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one, M]
          calc 1 + ∑ k : s, ∑ j : s, |As k j| - |As i i|
              ≤ (1 + ∑ k : s, ∑ j : s, |As k j|) + As i i := by linarith [neg_abs_le (As i i)]
            _ ≤ |As i i + (1 + ∑ k : s, ∑ j : s, |As k j|)| := by
                linarith [le_abs_self (As i i + (1 + ∑ k : s, ∑ j : s, |As k j|))]
        calc ∑ j ∈ Finset.univ.erase i, |(As + M • (1 : Matrix s s ℝ)) i j|
            ≤ (∑ j : s, |As i j|) - |As i i| := hoff_le
          _ < 1 + ∑ k : s, ∑ j : s, |As k j| - |As i i| := by linarith
          _ ≤ |(As + M • (1 : Matrix s s ℝ)) i i| := hdiag_ge
      · intro i
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        have hii_le : |As i i| ≤ ∑ k : s, ∑ j : s, |As k j| :=
          (Finset.single_le_sum (f := fun j : s ↦ |As i j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
            (Finset.single_le_sum (f := fun k : s ↦ ∑ j : s, |As k j|)
              (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
        linarith [neg_abs_le (As i i)]
    have hcont : Continuous fun t : ℝ ↦ (As + t • (1 : Matrix s s ℝ)).det :=
      (continuous_matrix fun _ _ ↦
        continuous_const.add (continuous_id.mul continuous_const)).matrix_det
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hM_pos.le hcont.continuousOn
      ⟨by simpa [As, principalMinor_def] using hle, by simpa using hM_det.le⟩
    obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr ht0
    have heig_v : As *ᵥ v = (-t) • v := by
      ext i
      have hi := congrFun hMv i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢
      linarith
    have hpos_eig := heig s (-t) v hv heig_v
    linarith [ht.1]
  tfae_have 3 → 1 := fun hP ↦ isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩
  tfae_have 1 → 4 := fun hA ↦ inv_isEntrywiseNonneg_of_isNonsingularMMatrix hA
  tfae_have 4 → 5 := by
    rintro ⟨hunit, hinv_nonneg⟩
    have hdet_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    refine ⟨A⁻¹ *ᵥ fun _ ↦ (1 : ℝ), fun i ↦ ?_, fun i ↦ ?_⟩
    · have hnonneg : 0 ≤ (A⁻¹ *ᵥ fun _ : ι ↦ (1 : ℝ)) i :=
        hinv_nonneg.mulVec_nonneg (fun _ ↦ zero_le_one) i
      have hne : (A⁻¹ *ᵥ fun _ : ι ↦ (1 : ℝ)) i ≠ 0 := by
        intro hzero
        have hrow0 : ∀ j : ι, A⁻¹ i j = 0 := by
          have hsum0 : ∑ j : ι, A⁻¹ i j = 0 := by simpa [mulVec, dotProduct] using hzero
          intro j
          exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hinv_nonneg.apply i k).mp
            hsum0 j (Finset.mem_univ j)
        have hmul_id : (A⁻¹ * A) i i = 1 := by
          rw [nonsing_inv_mul A hdet_unit, Matrix.one_apply_eq]
        rw [Matrix.mul_apply] at hmul_id
        simp [hrow0] at hmul_id
      exact lt_of_le_of_ne hnonneg hne.symm
    · have hmul_vec : A *ᵥ (A⁻¹ *ᵥ fun _ : ι ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
        rw [mulVec_mulVec, mul_nonsing_inv A hdet_unit, one_mulVec]
      simp [hmul_vec]
  tfae_have 5 → 3 := fun hpos ↦ isPMatrix_of_isZMatrix_of_exists_pos_mulVec_pos hZ hpos
  tfae_finish

end SubmatrixAndMMatrix

/-! ### Section 2: Off-Diagonal Positivity via Digraph Paths and Examples 2.4–2.5 -/

section OffDiagPositivityAndExamples

/-- Every diagonal entry of the inverse of a nonsingular $M$-matrix is strictly positive. -/
theorem nonsingularMMatrix_inv_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) (i : ι) : 0 < A⁻¹ i i := by
  rw [inv_diag_eq_principalMinor_compl_div_det A i]
  refine div_pos ?_ hA.det_pos
  rcases ({i}ᶜ : Finset ι).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, principalMinor_empty]; exact zero_lt_one
  · exact hA.isPMatrix.principalMinor_pos hne

/-- **Theorem 2.3** (`\label{graph}`): for a nonsingular $M$-matrix $A$, the entry $A^{-1}_{ij}$
is strictly positive if and only if there is a directed path from $v_i$ to $v_j$ in
$\mathcal{D}(A)$. -/
theorem inv_offDiag_pos_iff_exists_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) (i j : ι) :
    0 < A⁻¹ i j ↔ ∃ p : List ι, (matrixDigraph A).IsDirectedPathFromTo p i j := by
  have hZ := hA.isZMatrix
  have hP := hA.isPMatrix
  have hdet_pos : 0 < A.det := hA.det_pos
  have hterm_nonneg : ∀ p ∈ directedPathsFinset A i j,
      0 ≤ (-1 : ℝ) ^ pathLength p * pathWeight A p * A.principalMinor (pathCompl p) := by
    intro p hp
    have hp_path : (matrixDigraph A).IsDirectedPathFromTo p i j :=
      mem_directedPathsFinset_iff.mp hp
    have hw_pos : 0 < (-1 : ℝ) ^ pathLength p * pathWeight A p :=
      neg_one_pow_mul_pathWeight_pos_of_isDirectedPath
        (fun u v huv ↦ hZ.offDiag_nonpos huv) hp_path.isDirectedPath
    have hminor_pos : 0 < A.principalMinor (pathCompl p) := by
      rcases (pathCompl p).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, principalMinor_empty]; exact zero_lt_one
      · exact hP.principalMinor_pos hne
    exact (mul_pos hw_pos hminor_pos).le
  constructor
  · intro hpos
    rw [inv_offDiag_eq_sum_directedPaths A i j, div_pos_iff_of_pos_right hdet_pos] at hpos
    by_contra hno
    have hemp : directedPathsFinset A i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      exact hno ⟨p, mem_directedPathsFinset_iff.mp hp⟩
    rw [hemp, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨p, hp⟩
    rw [inv_offDiag_eq_sum_directedPaths A i j, div_pos_iff_of_pos_right hdet_pos]
    have hp_mem : p ∈ directedPathsFinset A i j := mem_directedPathsFinset_iff.mpr hp
    have hp_pos :
        0 < (-1 : ℝ) ^ pathLength p * pathWeight A p * A.principalMinor (pathCompl p) := by
      have hw_pos : 0 < (-1 : ℝ) ^ pathLength p * pathWeight A p :=
        neg_one_pow_mul_pathWeight_pos_of_isDirectedPath
          (fun u v huv ↦ hZ.offDiag_nonpos huv) hp.isDirectedPath
      have hminor_pos : 0 < A.principalMinor (pathCompl p) := by
        rcases (pathCompl p).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, principalMinor_empty]; exact zero_lt_one
        · exact hP.principalMinor_pos hne
      exact mul_pos hw_pos hminor_pos
    exact Finset.sum_pos' hterm_nonneg ⟨p, hp_mem, hp_pos⟩

/-- For a nonsingular $M$-matrix $A$, $A^{-1}_{ij} = 0$ if and only if there is no directed path
from $v_i$ to $v_j$ in $\mathcal{D}(A)$. -/
theorem inv_offDiag_eq_zero_iff_not_exists_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) (i j : ι) :
    A⁻¹ i j = 0 ↔ ¬ ∃ p : List ι, (matrixDigraph A).IsDirectedPathFromTo p i j := by
  have hnonneg : 0 ≤ A⁻¹ i j :=
    (inv_isEntrywiseNonneg_of_isNonsingularMMatrix hA).2.apply i j
  rw [← inv_offDiag_pos_iff_exists_path hA i j]
  exact ⟨fun h hlt ↦ hlt.ne' h, fun h ↦ le_antisymm (le_of_not_gt h) hnonneg⟩

/-- The $3 \times 3$ matrix of Example 2.4 (`\label{example for inverse entries using graph}`). -/
def ex24Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1], ![0, 1, 0], ![0, 1, 1]]

/-- The explicit inverse matrix in Example 2.4. -/
def ex24InvMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -1], ![0, 1, 0], ![0, -1, 1]]

/-- `ex24Matrix` is not a $Z$-matrix (since `(ex24Matrix) 0 1 = 1 > 0`). -/
theorem not_isZMatrix_ex24Matrix : ¬ ex24Matrix.IsZMatrix := by
  intro hZ
  have h := hZ.offDiag_nonpos (show (0 : Fin 3) ≠ 1 by decide)
  norm_num [ex24Matrix] at h

/-- `ex24Matrix` is not a nonsingular $M$-matrix. -/
theorem not_isNonsingularMMatrix_ex24Matrix : ¬ ex24Matrix.IsNonsingularMMatrix :=
  fun hM ↦ not_isZMatrix_ex24Matrix hM.isZMatrix

/-- `ex24Matrix` is a $P$-matrix (every nonempty principal minor is positive). -/
theorem isPMatrix_ex24Matrix : ex24Matrix.IsPMatrix := by
  rw [isPMatrix_iff_forall_exists_mul_mulVec_pos]
  intro x hx
  by_cases hx1 : x 1 ≠ 0
  · refine ⟨1, ?_⟩
    have h1 : (ex24Matrix *ᵥ x) 1 = x 1 := by
      simp [ex24Matrix, mulVec, dotProduct, Fin.sum_univ_three]
    rw [h1]
    exact mul_self_pos.mpr hx1
  · push Not at hx1
    by_cases hx2 : x 2 ≠ 0
    · refine ⟨2, ?_⟩
      have h2 : (ex24Matrix *ᵥ x) 2 = x 2 := by
        simp [ex24Matrix, mulVec, dotProduct, Fin.sum_univ_three, hx1]
      rw [h2]
      exact mul_self_pos.mpr hx2
    · push Not at hx2
      have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i; fin_cases i <;> simp [h0, hx1, hx2]
      refine ⟨0, ?_⟩
      have h0 : (ex24Matrix *ᵥ x) 0 = x 0 := by
        simp [ex24Matrix, mulVec, dotProduct, Fin.sum_univ_three, hx1, hx2]
      rw [h0]
      exact mul_self_pos.mpr hx0

/-- Verification of $A^{-1}$ for Example 2.4. -/
theorem ex24Matrix_inv : ex24Matrix⁻¹ = ex24InvMatrix := by
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex24Matrix, ex24InvMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- In $\mathcal{D}(\text{ex24Matrix})$, `[0, 2, 1]` is a directed path from $v_1$ (`0`) to $v_2$
(`1`), yet `(ex24Matrix⁻¹) 0 1 = 0`. -/
theorem ex24Matrix_path_and_zero_inv :
    (matrixDigraph ex24Matrix).IsDirectedPathFromTo ([0, 2, 1] : List (Fin 3)) 0 1 ∧
      ex24Matrix⁻¹ 0 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
    refine ⟨⟨by decide, by decide, ?_⟩, rfl, rfl⟩
    rw [List.isChain_cons_cons]
    refine ⟨?_, List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩
    · simp [ex24Matrix]
    · simp [ex24Matrix]
  · rw [ex24Matrix_inv]
    simp [ex24InvMatrix]

/-- **Remark 2**: Theorem 2.3 does not extend to general $P$-matrices; `ex24Matrix` is a
$P$-matrix having a directed path from $0$ to $1$ in $\mathcal{D}(A)$ while $A^{-1}_{0,1} = 0$. -/
theorem exists_isPMatrix_path_not_inv_pos :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3),
      A.IsPMatrix ∧ i ≠ j ∧
        (∃ p : List (Fin 3), (matrixDigraph A).IsDirectedPathFromTo p i j) ∧ ¬ 0 < A⁻¹ i j := by
  refine ⟨ex24Matrix, 0, 1, isPMatrix_ex24Matrix, by decide,
    ⟨[0, 2, 1], ex24Matrix_path_and_zero_inv.1⟩, ?_⟩
  rw [ex24Matrix_path_and_zero_inv.2]
  exact lt_irrefl 0

/-- The $3 \times 3$ matrix of Example 2.5 (`\label{cycles}`). -/
def ex25Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![5, -1, -1], ![0, 5, 0], ![0, -1, 5]]

/-- The explicit inverse matrix in Example 2.5. -/
noncomputable def ex25InvMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 5, 6 / 125, 1 / 25], ![0, 1 / 5, 0], ![0, 1 / 25, 1 / 5]]

/-- `ex25Matrix` is a nonsingular $M$-matrix. -/
theorem isNonsingularMMatrix_ex25Matrix : ex25Matrix.IsNonsingularMMatrix := by
  refine isNonsingularMMatrix_of_rowSum_pos ?_ ?_
  · rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [ex25Matrix]
  · intro i
    fin_cases i <;> norm_num [ex25Matrix, Fin.sum_univ_three]

/-- `ex25Matrix` has the exact same digraph as `ex24Matrix` (Figure 1). -/
theorem matrixDigraph_ex25Matrix_eq : matrixDigraph ex25Matrix = matrixDigraph ex24Matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ex25Matrix, ex24Matrix]

/-- Verification of $A^{-1}$ for Example 2.5. -/
theorem ex25Matrix_inv : ex25Matrix⁻¹ = ex25InvMatrix := by
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex25Matrix, ex25InvMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private def ex25TopoRank : Fin 3 → ℕ
  | 0 => 0
  | 2 => 1
  | 1 => 2

/-- In Example 2.5, $\mathcal{D}(A)$ has no directed cycle (hence no nontrivial closed path at any
vertex), yet every diagonal entry of $A^{-1}$ is strictly positive. -/
theorem ex25Matrix_no_cycle_and_diag_inv_pos :
    (∀ C : List (Fin 3), ¬ (matrixDigraph ex25Matrix).IsDirectedCycle C) ∧
      ∀ i : Fin 3, 0 < ex25Matrix⁻¹ i i := by
  refine ⟨?_, fun i ↦ nonsingularMMatrix_inv_diag_pos isNonsingularMMatrix_ex25Matrix i⟩
  intro C hC
  have hmono : ∀ u v : Fin 3, (matrixDigraph ex25Matrix).Adj u v →
      ex25TopoRank u < ex25TopoRank v := by
    intro u v hadj
    fin_cases u <;> fin_cases v <;>
      simp [ex25Matrix, ex25TopoRank] at hadj ⊢
  have hchain_lt : ∀ {L : List (Fin 3)} (hne : L ≠ []),
      L.IsChain (matrixDigraph ex25Matrix).Adj →
        ex25TopoRank (L.head hne) ≤ ex25TopoRank (L.getLast hne) := by
    intro L
    induction L with
    | nil => intro hne; exact (hne rfl).elim
    | cons u xs ih =>
      intro _ hch
      cases xs with
      | nil => exact le_rfl
      | cons v ys =>
        have hch' := List.isChain_cons_cons.mp hch
        have huv : ex25TopoRank u < ex25TopoRank v := hmono u v hch'.1
        have htail := ih (List.cons_ne_nil v ys) hch'.2
        rw [List.getLast_cons (List.cons_ne_nil v ys)]
        exact (le_of_lt huv).trans htail
  have hle : ex25TopoRank (C.head hC.ne_nil) ≤ ex25TopoRank (C.getLast hC.ne_nil) :=
    hchain_lt hC.ne_nil hC.isChain
  have hlt : ex25TopoRank (C.getLast hC.ne_nil) < ex25TopoRank (C.head hC.ne_nil) :=
    hmono _ _ hC.adj_getLast_head
  omega

end OffDiagPositivityAndExamples

end Papers.arxiv_2412_18611
