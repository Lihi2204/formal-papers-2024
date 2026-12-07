module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v2), https://arxiv.org/abs/2407.13858v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2407_13858.GradEstimator
public import Papers.arxiv_2407_13858.QFIMEstimator
public import Papers.arxiv_2407_13858.QNGDConvergence

import Mathlib.Analysis.Matrix.PosDef
import Papers.arxiv_2407_13858.Defs
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# 2-QNSCD Update-Rule Block Equivalence and Regularized QGI Assumptions

This module formalizes the block-matrix absolute-value equivalence for the 2-QNSCD update rule
and the smoothness and regularized QGI assumptions underlying Theorem 3 of Sohail, Heidari, and
Pradhan, *Quantum Natural Stochastic Pairwise Coordinate Descent* (`arXiv:2407.13858v2`):

1. **Matrix absolute value and update-rule equivalence** (`eq:2QNCD update`,
   `eqn:updaterule2QNSCDfinal`, `eqn:2QNSCDfinalequivalent`, Remark 2 `rem:beta`): `matAbs`,
   `diagOffBlock`, `embedVec`, `orderedGradVec`, block-diagonal inverse and absolute-value
   identities, and `twoQnscd_updateVec_equiv` showing `|Z̄(i, j)|⁻¹ g(i, j) = Z̄(i, j)⁻¹ g(i, j)`
   and identifying both with the `2 × 2` shifted-block update.
2. **Assumptions 1 and 2, PL reduction, and automatic contraction bound**: `IsPairwiseSmooth`,
   `IsPairwiseSmoothOn`, `regEqfiMetric`, `SatisfiesRegQGI`, `SatisfiesRegQGIOn`, PL reduction
   (`satisfiesRegQGI_implies_PL`), squared gradient norm bound (`isPairwiseSmooth_grad_norm_sq_le`),
   and automatic contraction bound (`regQGI_contraction_le`).

## Source correspondence

- `ArticleFile_npj.tex` lines 4213–4276 (Eq. `eq:2QNCD update`, Assumptions 1–2)
- `ArticleFile_npj.tex` lines 4589–4604 (`eqn:updaterule2QNSCDfinal`, `eqn:2QNSCDfinalequivalent`)

## Formalization Notes

None in the definitions and results formalized here; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2407_13858

/-! ### 1. Matrix Absolute Value, Block Algebra, and Update-Rule Equivalence -/

section MatrixAbsBlock

/-- Matrix absolute value `|M| = (Mᵀ M)^(1/2)` for real square matrices. -/
def matAbs {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  CFC.sqrt (Mᵀ * M)

/-- Definitional unfolding of `matAbs`. -/
lemma matAbs_def {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) :
    matAbs M = CFC.sqrt (Mᵀ * M) := by
  unfold matAbs; rfl

/-- `matAbs M` is always positive semidefinite. -/
lemma matAbs_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) :
    (matAbs M).PosSemidef := by
  rw [matAbs_def]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- Uniqueness characterization of `matAbs`: if `B ≥ 0` and `B * B = Mᵀ * M`, then `matAbs M = B`.
-/
lemma matAbs_eq_of_posSemidef_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {M B : Matrix κ κ ℝ}
    (hB : B.PosSemidef) (hsq : B * B = Mᵀ * M) : matAbs M = B := by
  rw [matAbs_def]
  have hM : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  exact (CFC.sqrt_eq_iff (Mᵀ * M) B hM.nonneg hB.nonneg).mpr hsq

/-- A positive semidefinite matrix equals its own matrix absolute value. -/
lemma matAbs_eq_self {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : M.PosSemidef) : matAbs M = M := by
  refine matAbs_eq_of_posSemidef_sq hM ?_
  have ht : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  rw [ht]

/-- Positive homogeneity of `matAbs` under nonnegative real scalar multiplication. -/
lemma matAbs_smul {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℝ} (hr : 0 ≤ r)
    (M : Matrix κ κ ℝ) : matAbs (r • M) = r • matAbs M := by
  refine matAbs_eq_of_posSemidef_sq ((matAbs_posSemidef M).smul hr) ?_
  have hMM : matAbs M * matAbs M = Mᵀ * M := by
    rw [matAbs_def]
    have hM : (Mᵀ * M).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self M
    exact CFC.sqrt_mul_sqrt_self (Mᵀ * M) hM.nonneg
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMM]

/-- Diagonal matrix with `0` at `{i, j}` and `r` on all other diagonal entries. -/
def diagOffBlock {κ : Type*} [DecidableEq κ] (i j : κ) (r : ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal fun k ↦ if k = i ∨ k = j then 0 else r

/-- Definitional entry formula for `diagOffBlock`. -/
lemma diagOffBlock_apply {κ : Type*} [DecidableEq κ] (i j : κ) (r : ℝ) (a b : κ) :
    diagOffBlock i j r a b = if a = b then (if a = i ∨ a = j then 0 else r) else 0 := by
  by_cases hab : a = b
  · subst hab; simp [diagOffBlock]
  · simp [diagOffBlock, hab]

lemma diagOffBlock_isSymm {κ : Type*} [DecidableEq κ] (i j : κ) (r : ℝ) :
    (diagOffBlock i j r).IsSymm := by
  rw [Matrix.IsSymm]
  ext a b
  by_cases hab : a = b <;> simp [diagOffBlock, hab, eq_comm]

lemma transpose_embedSubmat {κ : Type*} [DecidableEq κ] (i j : κ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (embedSubmat i j M)ᵀ = embedSubmat i j Mᵀ := by
  ext a b
  simp only [Matrix.transpose_apply, embedSubmat_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all

lemma embedSubmat_mul_diagOffBlock {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    embedSubmat i j M * diagOffBlock i j r = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkb : k = b
  · subst hkb
    by_cases hki : k = i <;> by_cases hkj : k = j
    · simp [diagOffBlock, hki]
    · simp [diagOffBlock, hki]
    · simp [diagOffBlock, hkj]
    · simp [embedSubmat_apply, hki, hkj]
  · simp [diagOffBlock, hkb]

lemma diagOffBlock_mul_embedSubmat {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ)
    (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    diagOffBlock i j r * embedSubmat i j M = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hak : a = k
  · subst hak
    by_cases hai : a = i <;> by_cases haj : a = j
    · simp [diagOffBlock, hai]
    · simp [diagOffBlock, hai]
    · simp [diagOffBlock, haj]
    · simp [embedSubmat_apply, hai, haj]
  · simp [diagOffBlock, hak]

lemma diagOffBlock_mul_diagOffBlock {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ)
    (r₁ r₂ : ℝ) :
    diagOffBlock i j r₁ * diagOffBlock i j r₂ = diagOffBlock i j (r₁ * r₂) := by
  ext a b
  simp only [diagOffBlock, Matrix.diagonal_mul_diagonal]
  congr 1; ext k; split_ifs <;> ring

lemma embedSubmat_mul_embedSubmat {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : κ}
    (hij : i ≠ j) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    embedSubmat i j M * embedSubmat i j N = embedSubmat i j (M * N) := by
  ext a b
  rw [Matrix.mul_apply]
  have hzero : ∀ k ∈ Finset.univ, k ≠ i ∧ k ≠ j →
      embedSubmat i j M a k * embedSubmat i j N k b = 0 := fun k _ ⟨hki, hkj⟩ ↦ by
    simp [embedSubmat_apply, hki, hkj]
  rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij hzero]
  simp only [embedSubmat_apply, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j
  · exact (hij (hai.symm.trans haj)).elim
  · exact (hij (hai.symm.trans haj)).elim
  · exact (hij (hai.symm.trans haj)).elim
  · exact (hij (hai.symm.trans haj)).elim
  · exact (hij (hbi.symm.trans hbj)).elim
  · simp [hai, hbi, hij, hij.symm]
  · simp [hai, hbj, hij.symm]
  · simp [hai, hbi, hbj]
  · exact (hij (hbi.symm.trans hbj)).elim
  · simp [haj, hbi, hij, hij.symm]
  · simp [haj, hbj, hij, hij.symm]
  · simp [haj, hbi, hbj]
  · exact (hij (hbi.symm.trans hbj)).elim
  · simp [hai, haj, hbi]
  · simp [hai, haj, hbj]
  · simp [hai, haj, hbi, hbj]

private lemma embedSubmat_one_add_diagOffBlock_one {κ : Type*} [DecidableEq κ] {i j : κ}
    (hij : i ≠ j) :
    embedSubmat i j (1 : Matrix (Fin 2) (Fin 2) ℝ) + diagOffBlock i j 1 = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i <;> by_cases haj : a = j
    · exact (hij (hai.symm.trans haj)).elim
    · simp [embedSubmat_apply, diagOffBlock, hai, hij]
    · simp [embedSubmat_apply, diagOffBlock, haj, hij.symm]
    · simp [embedSubmat_apply, diagOffBlock, hai, haj]
  · simp only [Matrix.add_apply, embedSubmat_apply, diagOffBlock,
      Matrix.diagonal_apply, Matrix.one_apply, hab, ↓reduceIte]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j
    · exact (hij (hai.symm.trans haj)).elim
    · exact (hij (hai.symm.trans haj)).elim
    · exact (hij (hai.symm.trans haj)).elim
    · exact (hij (hai.symm.trans haj)).elim
    · exact (hij (hbi.symm.trans hbj)).elim
    · exact (hab (hai.trans hbi.symm)).elim
    · simp [hai, hbj, hij.symm]
    · simp [hai, hbi, hbj]
    · exact (hij (hbi.symm.trans hbj)).elim
    · simp [haj, hbi, hij, hij.symm]
    · exact (hab (haj.trans hbj.symm)).elim
    · simp [haj, hbi, hbj]
    · exact (hij (hbi.symm.trans hbj)).elim
    · simp [hai, haj, hbi]
    · simp [hai, haj, hbj]
    · simp [hai, haj, hbi, hbj]

/-- Positive definiteness of `embedSubmat i j M + diagOffBlock i j r` when `M.PosDef` and `0 < r`.
-/
theorem posDef_embedSubmat_add_diagOffBlock {κ : Type*} [Finite κ] [DecidableEq κ] {i j : κ}
    (hij : i ≠ j) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {r : ℝ} (hr : 0 < r) :
    (embedSubmat i j M + diagOffBlock i j r).PosDef := by
  cases nonempty_fintype κ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : (embedSubmat i j M + diagOffBlock i j r).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_add, transpose_embedSubmat,
      Matrix.isHermitian_iff_isSymm.mp hM.isHermitian, (diagOffBlock_isSymm i j r).eq]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  have hdiag_term : ∀ a : κ, x a * ∑ b : κ, diagOffBlock i j r a b * x b =
      if a = i ∨ a = j then 0 else r * (x a) ^ 2 := fun a ↦ by
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [diagOffBlock_apply, hba.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp only [diagOffBlock_apply, ↓reduceIte]
    split_ifs <;> ring
  have hsub_term : ∀ a : κ, x a * ∑ b : κ, embedSubmat i j M a b * x b =
      if a = i then x i * (M 0 0 * x i + M 0 1 * x j)
      else if a = j then x j * (M 1 0 * x i + M 1 1 * x j)
      else 0 := fun a ↦ by
    have hz : ∀ b ∈ Finset.univ, b ≠ i ∧ b ≠ j → embedSubmat i j M a b * x b = 0 :=
      fun b _ ⟨hbi, hbj⟩ ↦ by
        by_cases hai : a = i <;> by_cases haj : a = j <;>
          simp [embedSubmat_apply, hai, haj, hbi, hbj]
    rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij hz]
    by_cases hai : a = i <;> by_cases haj : a = j
    · exact (hij (hai.symm.trans haj)).elim
    · simp [embedSubmat_apply, hai, hij.symm]
    · simp [embedSubmat_apply, haj, hij, hij.symm]
    · simp [embedSubmat_apply, hai, haj]
  have hsum_sub : (∑ a : κ, if a = i then x i * (M 0 0 * x i + M 0 1 * x j)
        else if a = j then x j * (M 1 0 * x i + M 1 1 * x j) else 0) =
      star ![x i, x j] ⬝ᵥ M *ᵥ ![x i, x j] := by
    have hz : ∀ a ∈ Finset.univ, a ≠ i ∧ a ≠ j →
        (if a = i then x i * (M 0 0 * x i + M 0 1 * x j)
          else if a = j then x j * (M 1 0 * x i + M 1 1 * x j) else 0) = 0 :=
      fun a _ ⟨hai, haj⟩ ↦ by simp [hai, haj]
    rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij hz]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hij.symm]
  have hsum_diag : (∑ a : κ, if a = i ∨ a = j then (0 : ℝ) else r * x a ^ 2) =
      ∑ k ∈ (Finset.univ.erase i).erase j, r * x k ^ 2 := by
    have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
    simp only [true_or, or_true, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  have hquad : star x ⬝ᵥ (embedSubmat i j M + diagOffBlock i j r) *ᵥ x =
      star ![x i, x j] ⬝ᵥ M *ᵥ ![x i, x j] +
        ∑ k ∈ (Finset.univ.erase i).erase j, r * (x k) ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add]
    have hq1 : star x ⬝ᵥ embedSubmat i j M *ᵥ x = star ![x i, x j] ⬝ᵥ M *ᵥ ![x i, x j] := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, hsub_term, hsum_sub]
    have hq2 : star x ⬝ᵥ diagOffBlock i j r *ᵥ x =
        ∑ k ∈ (Finset.univ.erase i).erase j, r * (x k) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, hdiag_term, hsum_diag]
    rw [hq1, hq2]
  rw [hquad]
  have h1 : 0 ≤ star ![x i, x j] ⬝ᵥ M *ᵥ ![x i, x j] :=
    hM.posSemidef.dotProduct_mulVec_nonneg ![x i, x j]
  have h2 : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, r * (x k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg hr.le (sq_nonneg _)
  by_cases hv : ![x i, x j] = 0
  · have hxi : x i = 0 := by simpa using congrFun hv 0
    have hxj : x j = 0 := by simpa using congrFun hv 1
    have hne : ∃ k : κ, x k ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext h0)
    obtain ⟨k, hk⟩ := hne
    have hki : k ≠ i := fun heq ↦ hk (heq ▸ hxi)
    have hkj : k ≠ j := fun heq ↦ hk (heq ▸ hxj)
    have hkmem : k ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    have hterm : 0 < r * (x k) ^ 2 := mul_pos hr (sq_pos_of_ne_zero hk)
    have hsum_pos : 0 < ∑ m ∈ (Finset.univ.erase i).erase j, r * (x m) ^ 2 :=
      Finset.sum_pos' (fun m _ ↦ mul_nonneg hr.le (sq_nonneg _)) ⟨k, hkmem, hterm⟩
    linarith
  · have h1_pos : 0 < star ![x i, x j] ⬝ᵥ M *ᵥ ![x i, x j] :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv
    linarith

/-- Explicit block inverse formula `(embedSubmat i j M + diagOffBlock i j r)⁻¹ =
embedSubmat i j M⁻¹ + diagOffBlock i j r⁻¹` for `i ≠ j`, `M.PosDef`, `r ≠ 0`. -/
theorem inv_embedSubmat_add_diagOffBlock {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : κ}
    (hij : i ≠ j) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {r : ℝ} (hr : r ≠ 0) :
    (embedSubmat i j M + diagOffBlock i j r)⁻¹ =
      embedSubmat i j M⁻¹ + diagOffBlock i j r⁻¹ := by
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  apply Matrix.inv_eq_right_inv
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, embedSubmat_mul_embedSubmat hij,
    embedSubmat_mul_diagOffBlock, diagOffBlock_mul_embedSubmat, diagOffBlock_mul_diagOffBlock,
    Matrix.mul_nonsing_inv M hunit, mul_inv_cancel₀ hr, add_zero, zero_add]
  exact embedSubmat_one_add_diagOffBlock_one hij

/-- Exact matrix absolute value of `embedSubmat i j M + diagOffBlock i j (-r)` for `M.PosDef` and
`0 < r`. -/
theorem matAbs_embedSubmat_add_diagOffBlock_neg {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : κ}
    (hij : i ≠ j) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {r : ℝ} (hr : 0 < r) :
    matAbs (embedSubmat i j M + diagOffBlock i j (-r)) =
      embedSubmat i j M + diagOffBlock i j r := by
  refine matAbs_eq_of_posSemidef_sq (posDef_embedSubmat_add_diagOffBlock hij hM hr).posSemidef ?_
  have hMT : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  rw [Matrix.transpose_add, transpose_embedSubmat, hMT, (diagOffBlock_isSymm i j (-r)).eq,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    embedSubmat_mul_diagOffBlock, diagOffBlock_mul_embedSubmat, embedSubmat_mul_diagOffBlock,
    diagOffBlock_mul_embedSubmat, diagOffBlock_mul_diagOffBlock, diagOffBlock_mul_diagOffBlock,
    neg_mul_neg]

/-- Sparse two-coordinate vector `v 0 • e_i + v 1 • e_j`. -/
def embedVec {κ : Type*} [DecidableEq κ] (i j : κ) (v : Fin 2 → ℝ) : κ → ℝ :=
  v 0 • Pi.single i 1 + v 1 • Pi.single j 1

lemma embedVec_apply {κ : Type*} [DecidableEq κ] (i j k : κ) (v : Fin 2 → ℝ) :
    embedVec i j v k = v 0 * (if k = i then 1 else 0) + v 1 * (if k = j then 1 else 0) := by
  simp [embedVec, Pi.single_apply]

/-- Ordered pair vector `[gi, gj]` matching `(orderedPair i j)` coordinates. -/
def orderedGradVec {d L : ℕ} (i j : Coord d L) (gi gj : ℝ) : Fin 2 → ℝ :=
  if i.1.1 ≤ j.1.1 then ![gi, gj] else ![gj, gi]

lemma orderedGradVec_dotProduct_self {d L : ℕ} (i j : Coord d L) (gi gj : ℝ) :
    orderedGradVec i j gi gj ⬝ᵥ orderedGradVec i j gi gj = gi ^ 2 + gj ^ 2 := by
  unfold orderedGradVec
  split_ifs <;> simp [dotProduct, Fin.sum_univ_two, sq]
  ring

lemma embedVec_orderedGradVec_eq {d L : ℕ} (i j : Coord d L) (gi gj : ℝ) :
    embedVec (orderedPair i j).1 (orderedPair i j).2 (orderedGradVec i j gi gj) =
      gi • Pi.single i 1 + gj • Pi.single j 1 := by
  ext k
  simp only [embedVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    orderedPair_def, orderedGradVec]
  split_ifs <;> simp_all [add_comm]

lemma gradEstimator_eq_embedVec {d L : ℕ} (c : ℕ) (i j : Coord d L) (gi gj : ℝ) :
    gradEstimator c i j gi gj =
      ((c : ℝ) / 2) • embedVec (orderedPair i j).1 (orderedPair i j).2
        (orderedGradVec i j gi gj) := by
  ext k
  simp only [gradEstimator_apply, Pi.smul_apply, smul_eq_mul, embedVec_apply,
    orderedPair_def, orderedGradVec]
  split_ifs <;> simp_all [add_comm]

lemma embedSubmat_mulVec_embedVec {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : κ}
    (hij : i ≠ j) (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    embedSubmat i j M *ᵥ embedVec i j v = embedVec i j (M *ᵥ v) := by
  ext k
  rw [Matrix.mulVec, dotProduct]
  have hz : ∀ m ∈ Finset.univ, m ≠ i ∧ m ≠ j →
      embedSubmat i j M k m * embedVec i j v m = 0 := fun m _ ⟨hmi, hmj⟩ ↦ by
    simp [embedVec_apply, hmi, hmj]
  rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij hz]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · exact (hij (hki.symm.trans hkj)).elim
  · simp [embedSubmat_apply, embedVec_apply, hki, hij, hij.symm, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · simp [embedSubmat_apply, embedVec_apply, hkj, hij, hij.symm, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · simp [embedSubmat_apply, embedVec_apply, hki, hkj]

lemma diagOffBlock_mulVec_embedVec {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ) (r : ℝ)
    (v : Fin 2 → ℝ) :
    diagOffBlock i j r *ᵥ embedVec i j v = 0 := by
  ext k
  rw [Matrix.mulVec, Pi.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hkm : k = m
  · subst hkm
    by_cases hmi : k = i <;> by_cases hmj : k = j
    · simp [diagOffBlock, hmi]
    · simp [diagOffBlock, hmi]
    · simp [diagOffBlock, hmj]
    · simp [embedVec_apply, hmi, hmj]
  · simp [diagOffBlock, hkm]

lemma dotProduct_embedVec {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : κ} (hij : i ≠ j)
    (u : κ → ℝ) (v : Fin 2 → ℝ) :
    u ⬝ᵥ embedVec i j v = ![u i, u j] ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz : ∀ k ∈ Finset.univ, k ≠ i ∧ k ≠ j → u k * embedVec i j v k = 0 :=
    fun k _ ⟨hki, hkj⟩ ↦ by simp [embedVec_apply, hki, hkj]
  rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij hz]
  simp [embedVec_apply, hij, hij.symm]

lemma embedVec_dotProduct_embedVec {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : κ} (hij : i ≠ j)
    (v w : Fin 2 → ℝ) :
    embedVec i j v ⬝ᵥ embedVec i j w = v ⬝ᵥ w := by
  rw [dotProduct_embedVec hij]
  simp [embedVec_apply, hij, hij.symm, dotProduct, Fin.sum_univ_two]

/-- Shifted full matrix `Z̃(i, j) - (2β/c) I` decomposes into `embedSubmat` plus `diagOffBlock`. -/
lemma zTildeMat_sub_eq {d L : ℕ} (c : ℕ) (β : ℝ) {i j : Coord d L} (hij : i ≠ j)
    (ω : QFIMOutcome) :
    zTildeMat c β i j ω - (2 * β / (c : ℝ)) • (1 : Matrix (Coord d L) (Coord d L) ℝ) =
      embedSubmat (orderedPair i j).1 (orderedPair i j).2 (shiftedZSubmat c β ω) +
        diagOffBlock (orderedPair i j).1 (orderedPair i j).2 (-(2 * β / (c : ℝ))) := by
  have hne : (orderedPair i j).1 ≠ (orderedPair i j).2 := orderedPair_fst_ne_snd hij
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zTildeMat_def,
    shiftedZSubmat_def, embedSubmat_apply, diagOffBlock, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases ha1 : a = (orderedPair i j).1 <;> by_cases ha2 : a = (orderedPair i j).2
  · exact (hne (ha1.symm.trans ha2)).elim
  · subst ha1
    by_cases hb1 : b = (orderedPair i j).1 <;> by_cases hb2 : b = (orderedPair i j).2
    · exact (hne (hb1.symm.trans hb2)).elim
    · simp [hb1, hne]
    · simp [hb2, hne, hne.symm]
    · simp [hb1, hb2, Ne.symm hb1]
  · subst ha2
    by_cases hb1 : b = (orderedPair i j).1 <;> by_cases hb2 : b = (orderedPair i j).2
    · exact (hne (hb1.symm.trans hb2)).elim
    · simp [hb1, hne, hne.symm]
    · simp [hb2, hne.symm]
    · simp [hb1, hb2, Ne.symm hb2]
  · by_cases hb1 : b = (orderedPair i j).1 <;> by_cases hb2 : b = (orderedPair i j).2
    · exact (hne (hb1.symm.trans hb2)).elim
    · simp [ha1, ha2, hb1]
    · simp [ha1, ha2, hb2]
    · by_cases hab : a = b <;> simp [ha1, ha2, hb1, hb2, hab]

/-- Exact `matAbs` of `Z̃(i, j) - (2β/c) I` for `2 < c`, `β > c / (2 * (c - 2))`, `i ≠ j`. -/
theorem matAbs_zTildeMat_sub_eq {d L : ℕ} {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) {i j : Coord d L} (hij : i ≠ j)
    (ω : QFIMOutcome) :
    matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1) =
      embedSubmat (orderedPair i j).1 (orderedPair i j).2 (shiftedZSubmat c β ω) +
        diagOffBlock (orderedPair i j).1 (orderedPair i j).2 (2 * β / (c : ℝ)) := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  rw [zTildeMat_sub_eq c β hij]
  exact matAbs_embedSubmat_add_diagOffBlock_neg (orderedPair_fst_ne_snd hij)
    (shiftedZSubmat_posDef hc hβ ω) (by positivity)

/-- `matAbs (zTildeMat c β i j ω - (2β/c) I)` is positive definite for every outcome `ω`. -/
theorem posDef_matAbs_zTildeMat_sub {d L : ℕ} {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) {i j : Coord d L} (hij : i ≠ j)
    (ω : QFIMOutcome) :
    (matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1)).PosDef := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  rw [matAbs_zTildeMat_sub_eq hc hβ hij ω]
  exact posDef_embedSubmat_add_diagOffBlock (orderedPair_fst_ne_snd hij)
    (shiftedZSubmat_posDef hc hβ ω) (by positivity)

private lemma inv_real_smul_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (r : ℝ)
    (M : Matrix κ κ ℝ) : (r • M)⁻¹ = r⁻¹ • M⁻¹ := by
  by_cases hr : r = 0
  · simp [hr]
  · let _ : Invertible r := invertibleOfNonzero hr
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M r hdet, invOf_eq_inv]
    · have hrdet : ¬ IsUnit (r • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hrdet, smul_zero]

/-- **Update-rule equivalence (`eqn:2QNSCDfinalequivalent`, `ArticleFile_npj.tex:4598-4603`)**:
when `2 < c` and `β > c / (2 * (c - 2))`, both `|Z̄(i, j)|⁻¹ g(i, j)` and `Z̄(i, j)⁻¹ g(i, j)` equal
`(c - 1)⁻¹` times the embedded `2 × 2` shifted-block update `(Z̃_{[i,j]} - (2β/c) I₂)⁻¹ [g_i, g_j]`,
and `matAbs (shiftedZSubmat c β ω) = shiftedZSubmat c β ω`. -/
theorem twoQnscd_updateVec_equiv {d L : ℕ} {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) {i j : Coord d L} (hij : i ≠ j)
    (ω : QFIMOutcome) (gi gj : ℝ) :
    let k₁ := (orderedPair i j).1
    let k₂ := (orderedPair i j).2
    let v₂ := orderedGradVec i j gi gj
    (matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj =
        (zBarMat c β i j ω)⁻¹ *ᵥ gradEstimator c i j gi gj ∧
      (matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj =
        ((c : ℝ) - 1)⁻¹ • embedVec k₁ k₂ ((shiftedZSubmat c β ω)⁻¹ *ᵥ v₂) ∧
      (matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj =
        ((c : ℝ) - 1)⁻¹ • embedVec k₁ k₂ ((matAbs (shiftedZSubmat c β ω))⁻¹ *ᵥ v₂) := by
  intro k₁ k₂ v₂
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  have hs_pos : 0 < ((c : ℝ) * ((c : ℝ) - 1)) / 2 := by positivity
  have hr_pos : 0 < 2 * β / (c : ℝ) := by positivity
  have hpd := shiftedZSubmat_posDef hc hβ ω
  have hne := orderedPair_fst_ne_snd hij
  have hz_eq : zBarMat c β i j ω = (((c : ℝ) * ((c : ℝ) - 1)) / 2) •
      (embedSubmat k₁ k₂ (shiftedZSubmat c β ω) + diagOffBlock k₁ k₂ (-(2 * β / (c : ℝ)))) := by
    rw [zBarMat_def, zTildeMat_sub_eq c β hij]
  have hmat_abs : matAbs (zBarMat c β i j ω) = (((c : ℝ) * ((c : ℝ) - 1)) / 2) •
      (embedSubmat k₁ k₂ (shiftedZSubmat c β ω) + diagOffBlock k₁ k₂ (2 * β / (c : ℝ))) := by
    rw [zBarMat_def, matAbs_smul hs_pos.le, matAbs_zTildeMat_sub_eq hc hβ hij ω]
  have hinv_abs : (matAbs (zBarMat c β i j ω))⁻¹ = (((c : ℝ) * ((c : ℝ) - 1)) / 2)⁻¹ •
      (embedSubmat k₁ k₂ (shiftedZSubmat c β ω)⁻¹ + diagOffBlock k₁ k₂ (2 * β / (c : ℝ))⁻¹) := by
    rw [hmat_abs, inv_real_smul_eq, inv_embedSubmat_add_diagOffBlock hne hpd hr_pos.ne']
  have hinv_raw : (zBarMat c β i j ω)⁻¹ = (((c : ℝ) * ((c : ℝ) - 1)) / 2)⁻¹ •
      (embedSubmat k₁ k₂ (shiftedZSubmat c β ω)⁻¹ + diagOffBlock k₁ k₂ (-(2 * β / (c : ℝ)))⁻¹) := by
    rw [hz_eq, inv_real_smul_eq,
      inv_embedSubmat_add_diagOffBlock hne hpd (neg_ne_zero.mpr hr_pos.ne')]
  have hcalc : ∀ r : ℝ, ((((c : ℝ) * ((c : ℝ) - 1)) / 2)⁻¹ •
      (embedSubmat k₁ k₂ (shiftedZSubmat c β ω)⁻¹ + diagOffBlock k₁ k₂ r)) *ᵥ
        gradEstimator c i j gi gj =
      ((c : ℝ) - 1)⁻¹ • embedVec k₁ k₂ ((shiftedZSubmat c β ω)⁻¹ *ᵥ v₂) := by
    intro r
    rw [gradEstimator_eq_embedVec c i j gi gj, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.add_mulVec, embedSubmat_mulVec_embedVec hne, diagOffBlock_mulVec_embedVec, add_zero,
      smul_smul]
    congr 1
    field_simp [hc0.ne', hc1.ne']
  have h1 : (matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj =
      ((c : ℝ) - 1)⁻¹ • embedVec k₁ k₂ ((shiftedZSubmat c β ω)⁻¹ *ᵥ v₂) := by
    rw [hinv_abs]; exact hcalc _
  have h2 : (zBarMat c β i j ω)⁻¹ *ᵥ gradEstimator c i j gi gj =
      ((c : ℝ) - 1)⁻¹ • embedVec k₁ k₂ ((shiftedZSubmat c β ω)⁻¹ *ᵥ v₂) := by
    rw [hinv_raw]; exact hcalc _
  refine ⟨h1.trans h2.symm, h1, ?_⟩
  rw [matAbs_eq_self hpd.posSemidef]; exact h1

end MatrixAbsBlock

/-! ### 2. Assumptions 1 and 2, PL Reduction, and Automatic Contraction Bound -/

section Assumptions

/-- Domain-restricted pairwise `L₂`-smoothness (Assumption 1 on `Ω`). -/
def IsPairwiseSmoothOn {κ : Type*} [Fintype κ] [DecidableEq κ] (Ω : Set (κ → ℝ))
    (Ls₂ : ℝ) (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) : Prop :=
  0 < Ls₂ ∧
    ∀ (i j : κ) (θ : κ → ℝ), θ ∈ Ω → ∀ (αi αj : ℝ),
      let d : κ → ℝ := αi • Pi.single i 1 + αj • Pi.single j 1
      L (θ + d) ≤ L θ + gradL θ ⬝ᵥ d + (Ls₂ / 2) * (d ⬝ᵥ d)

lemma isPairwiseSmoothOn_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (Ω : Set (κ → ℝ))
    (Ls₂ : ℝ) (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) :
    IsPairwiseSmoothOn Ω Ls₂ L gradL ↔
      0 < Ls₂ ∧ ∀ (i j : κ) (θ : κ → ℝ), θ ∈ Ω → ∀ (αi αj : ℝ),
        let d : κ → ℝ := αi • Pi.single i 1 + αj • Pi.single j 1
        L (θ + d) ≤ L θ + gradL θ ⬝ᵥ d + (Ls₂ / 2) * (d ⬝ᵥ d) := by
  unfold IsPairwiseSmoothOn; rfl

/-- Global pairwise `L₂`-smoothness (`ArticleFile_npj.tex:4257-4262`, Assumption 1). -/
def IsPairwiseSmooth {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ls₂ : ℝ) (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) : Prop :=
  0 < Ls₂ ∧
    ∀ (i j : κ) (θ : κ → ℝ) (αi αj : ℝ),
      let d : κ → ℝ := αi • Pi.single i 1 + αj • Pi.single j 1
      L (θ + d) ≤ L θ + gradL θ ⬝ᵥ d + (Ls₂ / 2) * (d ⬝ᵥ d)

lemma isPairwiseSmooth_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ls₂ : ℝ) (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) :
    IsPairwiseSmooth Ls₂ L gradL ↔
      0 < Ls₂ ∧ ∀ (i j : κ) (θ : κ → ℝ) (αi αj : ℝ),
        let d : κ → ℝ := αi • Pi.single i 1 + αj • Pi.single j 1
        L (θ + d) ≤ L θ + gradL θ ⬝ᵥ d + (Ls₂ / 2) * (d ⬝ᵥ d) := by
  unfold IsPairwiseSmooth; rfl

lemma isPairwiseSmoothOn_univ_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ls₂ : ℝ) (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) :
    IsPairwiseSmoothOn Set.univ Ls₂ L gradL ↔ IsPairwiseSmooth Ls₂ L gradL := by
  simp [IsPairwiseSmoothOn, IsPairwiseSmooth]

/-- Regularized E-QFIM matrix `(c - 1)⁻¹ F(θ) + 2β I` appearing in Assumption 2. -/
def regEqfiMetric {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (β : ℝ) (θ : κ → ℝ) : Matrix κ κ ℝ :=
  ((Fintype.card κ : ℝ) - 1)⁻¹ • F θ + (2 * β) • (1 : Matrix κ κ ℝ)

/-- Definitional unfolding of `regEqfiMetric`. -/
lemma regEqfiMetric_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (β : ℝ) (θ : κ → ℝ) :
    regEqfiMetric F β θ = ((Fintype.card κ : ℝ) - 1)⁻¹ • F θ + (2 * β) • 1 := by
  unfold regEqfiMetric; rfl

/-- When `F θ` is PSD, `1 < card κ`, and `0 < β`, `regEqfiMetric F β θ` is positive definite. -/
lemma regEqfiMetric_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → Matrix κ κ ℝ} {β : ℝ} (hc : 1 < Fintype.card κ) (hβ : 0 < β)
    (hPSD : ∀ θ, (F θ).PosSemidef) (θ : κ → ℝ) :
    (regEqfiMetric F β θ).PosDef := by
  have hc1 : 0 < (Fintype.card κ : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hc
    linarith
  have h1psd : (((Fintype.card κ : ℝ) - 1)⁻¹ • F θ).PosSemidef :=
    (hPSD θ).smul (inv_nonneg.mpr hc1.le)
  have h2pd : ((2 * β) • (1 : Matrix κ κ ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  rw [regEqfiMetric_def]
  simpa only [add_comm] using h2pd.add_posSemidef h1psd

/-- Domain-restricted regularized QGI inequality (Assumption 2 on `Ω`). -/
def SatisfiesRegQGIOn {κ : Type*} [Fintype κ] [DecidableEq κ] (Ω : Set (κ → ℝ))
    (F : (κ → ℝ) → Matrix κ κ ℝ) (β μBar : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) : Prop :=
  ∀ θ ∈ Ω, μBar * (L θ - L θStar) ≤
    (1 / 2 : ℝ) * (gradL θ ⬝ᵥ (regEqfiMetric F β θ)⁻¹.mulVec (gradL θ))

lemma satisfiesRegQGIOn_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (Ω : Set (κ → ℝ))
    (F : (κ → ℝ) → Matrix κ κ ℝ) (β μBar : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) :
    SatisfiesRegQGIOn Ω F β μBar θStar L gradL ↔
      ∀ θ ∈ Ω, μBar * (L θ - L θStar) ≤
        (1 / 2 : ℝ) * (gradL θ ⬝ᵥ (regEqfiMetric F β θ)⁻¹.mulVec (gradL θ)) := by
  unfold SatisfiesRegQGIOn; rfl

/-- Global regularized QGI inequality (`ArticleFile_npj.tex:4265-4273`, Assumption 2). -/
def SatisfiesRegQGI {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (β μBar : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) : Prop :=
  SatisfiesQGI (regEqfiMetric F β) μBar θStar L gradL

lemma satisfiesRegQGI_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (β μBar : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) :
    SatisfiesRegQGI F β μBar θStar L gradL ↔
      ∀ θ, μBar * (L θ - L θStar) ≤
        (1 / 2 : ℝ) * (gradL θ ⬝ᵥ (regEqfiMetric F β θ)⁻¹.mulVec (gradL θ)) := by
  unfold SatisfiesRegQGI; exact SatisfiesQGI_iff _ _ _ _ _

lemma satisfiesRegQGIOn_univ_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (β μBar : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) :
    SatisfiesRegQGIOn Set.univ F β μBar θStar L gradL ↔
      SatisfiesRegQGI F β μBar θStar L gradL := by
  simp [SatisfiesRegQGIOn, SatisfiesRegQGI, SatisfiesQGI_iff]

/-- Upper quadratic-form bound `(regEqfiMetric F β θ)⁻¹ ≤ (2β)⁻¹ I` when `F θ` is PSD. -/
lemma dotProduct_inv_regEqfiMetric_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → Matrix κ κ ℝ} {β : ℝ} (hc : 1 < Fintype.card κ) (hβ : 0 < β)
    (hPSD : ∀ θ, (F θ).PosSemidef) (θ : κ → ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (regEqfiMetric F β θ)⁻¹ *ᵥ v ≤ (2 * β)⁻¹ * (v ⬝ᵥ v) := by
  have hc1 : 0 < (Fintype.card κ : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hc
    linarith
  have h2pd : ((2 * β) • (1 : Matrix κ κ ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hle : (2 * β) • (1 : Matrix κ κ ℝ) ≤ regEqfiMetric F β θ := by
    rw [Matrix.le_iff, regEqfiMetric_def, add_sub_cancel_right]
    exact (hPSD θ).smul (inv_nonneg.mpr hc1.le)
  have hinv_le := h2pd.inv_le_inv hle
  have hquad := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg v
  have h2inv : ((2 * β) • (1 : Matrix κ κ ℝ))⁻¹ = (2 * β)⁻¹ • (1 : Matrix κ κ ℝ) := by
    rw [inv_real_smul_eq, inv_one]
  simp only [Matrix.sub_mulVec, dotProduct_sub, h2inv, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at hquad
  exact hquad

/-- Regularized QGI implies the PL inequality with constant `2 * β * μBar`
(`ArticleFile_npj.tex:4322`). -/
theorem satisfiesRegQGI_implies_PL {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → Matrix κ κ ℝ} {β μBar : ℝ} {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hc : 1 < Fintype.card κ) (hβ : 0 < β) (hPSD : ∀ θ, (F θ).PosSemidef)
    (hQGI : SatisfiesRegQGI F β μBar θStar L gradL) :
    SatisfiesPL (2 * β * μBar) θStar L gradL := by
  intro θ
  have h1 := mul_le_mul_of_nonneg_left
    ((satisfiesRegQGI_iff F β μBar θStar L gradL).mp hQGI θ) (by positivity : 0 ≤ 2 * β)
  have h2 := dotProduct_inv_regEqfiMetric_le hc hβ hPSD θ (gradL θ)
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ β)
  have hinv_cancel : β * ((2 * β)⁻¹ * (gradL θ ⬝ᵥ gradL θ)) =
      (1 / 2 : ℝ) * (gradL θ ⬝ᵥ gradL θ) := by
    field_simp [hβ.ne']
  linarith [hinv_cancel]

/-- Coordinate gradient square bound from `IsPairwiseSmoothOn`:
`(gradL θ i)^2 ≤ 2 * Ls₂ * (L θ - L θStar)`. -/
lemma isPairwiseSmoothOn_coord_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : Set (κ → ℝ)} {Ls₂ : ℝ} {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hSmooth : IsPairwiseSmoothOn Ω Ls₂ L gradL)
    (hmin : ∀ θ', L θStar ≤ L θ') {θ : κ → ℝ} (hθ : θ ∈ Ω) (i : κ) :
    (gradL θ i) ^ 2 ≤ 2 * Ls₂ * (L θ - L θStar) := by
  obtain ⟨hLs, hup⟩ := hSmooth
  set α := -(gradL θ i) / Ls₂
  have hstep := hup i i θ hθ α 0
  dsimp only at hstep
  have hd : α • Pi.single i (1 : ℝ) + (0 : ℝ) • Pi.single i (1 : ℝ) = α • Pi.single i 1 := by
    simp
  rw [hd] at hstep
  have hdot : gradL θ ⬝ᵥ (α • Pi.single i (1 : ℝ)) = α * gradL θ i := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
  have hnorm : (α • Pi.single i (1 : ℝ)) ⬝ᵥ (α • Pi.single i (1 : ℝ)) = α ^ 2 := by
    simp [dotProduct_smul, dotProduct_single, sq]
  rw [hdot, hnorm] at hstep
  have hmin' := hmin (θ + α • Pi.single i 1)
  have hsimp : α * gradL θ i + Ls₂ / 2 * α ^ 2 = -((gradL θ i) ^ 2 / (2 * Ls₂)) := by
    simp only [α]; field_simp [hLs.ne']; ring
  have hdiff : (gradL θ i) ^ 2 / (2 * Ls₂) ≤ L θ - L θStar := by linarith [hstep, hmin', hsimp]
  exact (div_le_iff₀' (by positivity)).mp hdiff

/-- Full squared gradient norm bound from `IsPairwiseSmooth` when `2 ≤ card κ`:
`‖∇L(θ)‖² ≤ c * Ls₂ * (L(θ) - L(θ*))`. -/
theorem isPairwiseSmooth_grad_norm_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ls₂ : ℝ} {θStar : κ → ℝ} {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hc : 2 ≤ Fintype.card κ) (hSmooth : IsPairwiseSmooth Ls₂ L gradL)
    (hmin : ∀ θ', L θStar ≤ L θ') (θ : κ → ℝ) :
    gradL θ ⬝ᵥ gradL θ ≤ (Fintype.card κ : ℝ) * Ls₂ * (L θ - L θStar) := by
  obtain ⟨hLs, hup⟩ := hSmooth
  have hpair : ∀ i j : κ, i ≠ j →
      (gradL θ i) ^ 2 + (gradL θ j) ^ 2 ≤ 2 * Ls₂ * (L θ - L θStar) := by
    intro i j hij
    set αi := -(gradL θ i) / Ls₂
    set αj := -(gradL θ j) / Ls₂
    have hstep := hup i j θ αi αj
    dsimp only at hstep
    set d : κ → ℝ := αi • Pi.single i 1 + αj • Pi.single j 1
    have hdot : gradL θ ⬝ᵥ d = αi * gradL θ i + αj * gradL θ j := by
      simp [d, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single]
    have hnorm : d ⬝ᵥ d = αi ^ 2 + αj ^ 2 := by
      simp [d, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_single, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, sq]
    rw [hdot, hnorm] at hstep
    have hmin' := hmin (θ + d)
    have hsimp : αi * gradL θ i + αj * gradL θ j + Ls₂ / 2 * (αi ^ 2 + αj ^ 2) =
        -(((gradL θ i) ^ 2 + (gradL θ j) ^ 2) / (2 * Ls₂)) := by
      simp only [αi, αj]; field_simp [hLs.ne']; ring
    have hdiff : ((gradL θ i) ^ 2 + (gradL θ j) ^ 2) / (2 * Ls₂) ≤ L θ - L θStar := by
      linarith [hstep, hmin', hsimp]
    exact (div_le_iff₀' (by positivity)).mp hdiff
  have hsum : ∑ p ∈ (Finset.univ : Finset κ).offDiag, ((gradL θ p.1) ^ 2 + (gradL θ p.2) ^ 2) ≤
      ∑ _p ∈ (Finset.univ : Finset κ).offDiag, (2 * Ls₂ * (L θ - L θStar)) :=
    Finset.sum_le_sum fun p hp ↦ hpair p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  have hcard : (((Finset.univ : Finset κ).offDiag.card : ℝ)) =
      (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ,
      show Fintype.card κ * Fintype.card κ - Fintype.card κ =
          Fintype.card κ * (Fintype.card κ - 1) by
        rw [Nat.mul_sub_left_distrib, mul_one],
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_lhs : ∑ p ∈ (Finset.univ : Finset κ).offDiag,
      ((gradL θ p.1) ^ 2 + (gradL θ p.2) ^ 2) =
      2 * ((Fintype.card κ : ℝ) - 1) * (gradL θ ⬝ᵥ gradL θ) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ p ∈ (Finset.univ : Finset κ).offDiag, (gradL θ p.1) ^ 2 =
        ((Fintype.card κ : ℝ) - 1) * (gradL θ ⬝ᵥ gradL θ) := by
      have hoff : ∑ p ∈ (Finset.univ : Finset κ).offDiag, (gradL θ p.1) ^ 2 =
          ∑ i : κ, ∑ _j ∈ Finset.univ.erase i, (gradL θ i) ^ 2 := by
        have hm : (Finset.univ : Finset κ).offDiag =
            (Finset.univ.sigma fun i : κ ↦ Finset.univ.erase i).map
              ⟨fun s ↦ (s.1, s.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩ := by
          ext ⟨i, j⟩
          simp only [Finset.mem_offDiag, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
            Finset.mem_erase, true_and, and_true, Sigma.exists]
          exact ⟨fun h ↦ ⟨i, j, h.symm, rfl⟩, fun ⟨a, b, h, hab⟩ ↦ by cases hab; exact h.symm⟩
        rw [hm, Finset.sum_map, Finset.sum_sigma]; rfl
      rw [hoff]
      simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ Fintype.card κ),
        Nat.cast_one]
      simp only [dotProduct, sq]
    have h2 : ∑ p ∈ (Finset.univ : Finset κ).offDiag, (gradL θ p.2) ^ 2 =
        ((Fintype.card κ : ℝ) - 1) * (gradL θ ⬝ᵥ gradL θ) := by
      have hswap : ∑ p ∈ (Finset.univ : Finset κ).offDiag, (gradL θ p.2) ^ 2 =
          ∑ p ∈ (Finset.univ : Finset κ).offDiag, (gradL θ p.1) ^ 2 := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ (by
            simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
            exact hp.symm))
          (fun p _ q _ hpq ↦ Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
          (fun q hq ↦ ⟨(q.2, q.1),
            (by simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm),
            rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hswap, h1]
    rw [h1, h2]; ring
  rw [hsum_lhs, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hc1 : 0 < (Fintype.card κ : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hc
    linarith
  nlinarith

/-- **Automatic contraction bound**: under `2 < c`, `0 < β`, PSD `F`, global minimizer
`θStar`, Assumption 1 (`IsPairwiseSmooth`), and Assumption 2 (`SatisfiesRegQGI`), either `L` is
constant (`∀ θ, L θ = L θStar`) or `4 * μBar * β ≤ c * Ls₂`, whence both
`4 * μBar * β / (c * (c - 1) * Ls₂) ≤ 1 / (c - 1) ≤ 1 / 2` and
`4 * μBar * β / (c² * Ls₂) ≤ 1 / c < 1 / 2`. -/
theorem regQGI_contraction_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → Matrix κ κ ℝ} {Ls₂ β μBar : ℝ} {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hc : 2 < Fintype.card κ) (hβ : 0 < β) (hPSD : ∀ θ, (F θ).PosSemidef)
    (hmin : ∀ θ, L θStar ≤ L θ) (hSmooth : IsPairwiseSmooth Ls₂ L gradL)
    (hQGI : SatisfiesRegQGI F β μBar θStar L gradL) :
    (∀ θ, L θ = L θStar) ∨
      (4 * μBar * β ≤ (Fintype.card κ : ℝ) * Ls₂ ∧
        4 * μBar * β / ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) * Ls₂) ≤
          ((Fintype.card κ : ℝ) - 1)⁻¹ ∧
        4 * μBar * β / ((Fintype.card κ : ℝ) ^ 2 * Ls₂) ≤ (Fintype.card κ : ℝ)⁻¹) := by
  by_cases hconst : ∀ θ, L θ = L θStar
  · exact Or.inl hconst
  · right
    push Not at hconst
    obtain ⟨θ, hne⟩ := hconst
    have hpos : 0 < L θ - L θStar := sub_pos.mpr (lt_of_le_of_ne (hmin θ) (Ne.symm hne))
    have hpl := satisfiesRegQGI_implies_PL (by omega : 1 < Fintype.card κ) hβ hPSD hQGI θ
    have hgrad := isPairwiseSmooth_grad_norm_sq_le (by omega : 2 ≤ Fintype.card κ) hSmooth hmin θ
    have hprod : (4 * μBar * β) * (L θ - L θStar) ≤
        ((Fintype.card κ : ℝ) * Ls₂) * (L θ - L θStar) := by linarith
    have hmain : 4 * μBar * β ≤ (Fintype.card κ : ℝ) * Ls₂ :=
      le_of_mul_le_mul_right hprod hpos
    have hc0 : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card κ)
    have hc1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
      have h2 : (2 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hc
      linarith
    have hLs : 0 < Ls₂ := hSmooth.1
    refine ⟨hmain, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      calc
        4 * μBar * β ≤ (Fintype.card κ : ℝ) * Ls₂ := hmain
        _ = ((Fintype.card κ : ℝ) - 1)⁻¹ * ((Fintype.card κ : ℝ) *
              ((Fintype.card κ : ℝ) - 1) * Ls₂) := by field_simp [hc1.ne']
    · rw [div_le_iff₀ (by positivity)]
      calc
        4 * μBar * β ≤ (Fintype.card κ : ℝ) * Ls₂ := hmain
        _ = (Fintype.card κ : ℝ)⁻¹ * ((Fintype.card κ : ℝ) ^ 2 * Ls₂) := by
            field_simp [hc0.ne']

end Assumptions

end Papers.arxiv_2407_13858
