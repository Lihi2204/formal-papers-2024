module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Meerbergen, Zhijun Wang, "The
   shift-and-invert Arnoldi method for singular matrix pencils", arXiv:2411.02895,
   https://arxiv.org/abs/2411.02895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2411_02895.PencilDefs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Projected LU Extension (Section 4.2) and Rank Correction (Section 4.3)

Formalizes Section 4.2 (Theorem 4.4, lines 1656--1705) and Section 4.3
(`\label{sec:rank correction}`, lines 1837--1906) of Meerbergen & Wang (`arXiv:2411.02895`).

## Main declarations

* `projectedLUComplementFactor`: lifts `G_perpᴴ * M * F_perp = L * U` to
  `[G_perpᴴ; G_tildeᴴ] * M * [F_perp, F_tilde]` (`L_R`, `U_R`, `S_R`).
* `augmentedLU_from_projectedLU`, `augmentedLU_from_projectedLU_perm`: **Theorem 4.4** extending
  `G_perpᴴ * (A - σ B) * F_perp = L * U` to a block LU factorization (and full permutation /
  unit-lower-triangular / upper-triangular factorization when `F_perp, G_perp` are selected from
  permutation columns/rows) of `AGEP` with `F = (star α) • F_tilde` and `G = α • G_tilde`.
* `rankCorrectedF`, `rankCorrectedG`, `rankCorrectedFPerp`, `rankCorrectedGPerp`,
  `rankCorrectedBasis_ortho`: rank-correction column/row completions (`Section 4.3`, lines
  1849--1858).
* `rankCorrectedProjMatrix`, `rankCorrectedProjSchur`, `rankCorrectedProjMatrix_eq_projected`,
  `rankCorrectedProj_blockLU`, `isUnit_rankCorrectedProj_iff`, `rankCorrectedProj_solve`: block
  system `\eqref{eq:PGEP rank correction}`, Schur complement `S`, block LU factorization,
  invertibility iff `IsUnit S`, and forward/backward solve reduction.
* `rankCorrectedAugOrig`, `rankCorrectedAugMod`, `rankCorrectedAugOrig_eq_mul`,
  `isUnit_rankCorrectedAugOrig_iff`, `rankCorrectedAugMod_solve`, `isUnit_rankCorrectedAugMod_iff`,
  `rankCorrectedAugMod_eq_orig_add_mul`, `rankCorrectedAugMod_sub_orig_rank_le`,
  `rankCorrectedAugMod_inv_woodbury`: transformed augmented system `\eqref{eq:AGEP-rank corrected}`,
  modified system `\eqref{eq:AGEP-rank corrected final}`, equivalence with `augmentedA`,
  rank-at-most `(k - k̃)` perturbation identity, and Sherman--Morrison--Woodbury inverse formula.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18):
  - Section 4.2 (lines 1644--1705): Theorem 4.4, `\eqref{eq:LU PGEP}`, `\eqref{eq:LU AGEP-proof1}`.
    Note: line 1687 of `main.tex` prints `[F_perp^*, \tilde{F}^*; 0, I]` as a transpose typo for
    `[F_perp, \tilde{F}; 0, I]`; we formalize the intended un-transposed right factor
    `[F_perp, \tilde{F}, 0; 0, 0, I]`.
  - Section 4.3 (lines 1837--1906): `\eqref{eq:PGEP rank correction}`,
    `\eqref{eq:AGEP-rank corrected}`, `\eqref{eq:AGEP-rank corrected final}`.

## Formalization Notes

None (minor display transpose typo in proof line 1687 noted above).
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix

private lemma fromCols_conjTranspose_eq {r c₁ c₂ 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix r c₁ 𝕜) (B : Matrix r c₂ 𝕜) :
    (fromCols A B)ᴴ = fromRows Aᴴ Bᴴ := by
  ext i j
  rcases i with i | i <;> simp

private lemma fromRows_mul_fromCols_eq {r₁ r₂ c d₁ d₂ 𝕜 : Type*} [Fintype c] [Semiring 𝕜]
    (A : Matrix r₁ c 𝕜) (B : Matrix r₂ c 𝕜) (C : Matrix c d₁ 𝕜) (D : Matrix c d₂ 𝕜) :
    fromRows A B * fromCols C D = fromBlocks (A * C) (A * D) (B * C) (B * D) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.mul_apply]

private lemma isUnit_mul_right_iff {α : Type*} [Monoid α] {a b : α} (hb : IsUnit b) :
    IsUnit (a * b) ↔ IsUnit a := by
  rcases hb with ⟨u, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul u.isUnit⟩
  have h' := h.mul (Units.isUnit u⁻¹)
  simpa only [mul_assoc, Units.mul_inv, mul_one] using h'

private lemma isUnit_mul_left_iff {α : Type*} [Monoid α] {a b : α} (ha : IsUnit a) :
    IsUnit (a * b) ↔ IsUnit b := by
  rcases ha with ⟨u, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ u.isUnit.mul h⟩
  have h' := (Units.isUnit u⁻¹).mul h
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using h'

private lemma matrix_reindex_mul {m₁ m₂ m₃ m₁' m₂' m₃' 𝕜 : Type*}
    [Fintype m₂] [Fintype m₂'] [Semiring 𝕜]
    (X : Matrix m₁ m₂ 𝕜) (Y : Matrix m₂ m₃ 𝕜)
    (em₁ : m₁ ≃ m₁') (em₂ : m₂ ≃ m₂') (em₃ : m₃ ≃ m₃') :
    X.reindex em₁ em₂ * Y.reindex em₂ em₃ = (X * Y).reindex em₁ em₃ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv em₂.symm _ _ fun _ ↦ rfl

section ProjectedLUExtension

/-- Block extension of $G_\perp^* M F_\perp = L U$ to
`[G_perpᴴ; G_tildeᴴ] * M * [F_perp, F_tilde]` (`Section 4.2`, line 1672). -/
theorem projectedLUComplementFactor {n k p 𝕜 : Type*} [Fintype n] [Fintype k] [Fintype p]
    [DecidableEq k] [DecidableEq p] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp G_perp : Matrix n k 𝕜) (F_tilde G_tilde : Matrix n p 𝕜)
    (L U : Matrix k k 𝕜) (hL : IsUnit L) (hU : IsUnit U)
    (hLU : G_perpᴴ * M * F_perp = L * U) :
    let L_R := (G_tildeᴴ * M * F_perp) * U⁻¹
    let U_R := L⁻¹ * (G_perpᴴ * M * F_tilde)
    let S_R := G_tildeᴴ * M * F_tilde - L_R * U_R
    fromRows G_perpᴴ G_tildeᴴ * M * fromCols F_perp F_tilde =
      fromBlocks L 0 L_R 1 * fromBlocks U U_R 0 S_R := by
  dsimp only
  have hLd : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have h12 : L * (L⁻¹ * (G_perpᴴ * M * F_tilde)) = G_perpᴴ * M * F_tilde := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLd, Matrix.one_mul]
  have h21 : (G_tildeᴴ * M * F_perp) * U⁻¹ * U = G_tildeᴴ * M * F_perp := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul U hUd, Matrix.mul_one]
  rw [Matrix.fromRows_mul, fromRows_mul_fromCols_eq, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero]
  rw [← hLU, h12, h21, add_sub_cancel, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- **Theorem 4.4 (block algebraic form)**: Given `G_perpᴴ * (A - σ B) * F_perp = L * U` with
`L, U` invertible and complements `F_tilde, G_tilde` satisfying `F_perpᴴ * F_tilde = 0`,
`F_tildeᴴ * F_tilde = 1`, `G_perpᴴ * G_tilde = 0`, `G_tildeᴴ * G_tilde = 1`, setting
`F = (star α) • F_tilde` and `G = α • G_tilde` (so `F = α • F_tilde` when `star α = α`) yields
a block LU factorization of `AGEP` extending `L` and `U` (`\eqref{eq:LU AGEP-proof1}` and lines
1697--1703). -/
theorem augmentedLU_from_projectedLU {n k p 𝕜 : Type*} [Fintype n] [Fintype k] [Fintype p]
    [DecidableEq k] [DecidableEq p] [Field 𝕜] [StarRing 𝕜]
    (A B : Matrix n n 𝕜) (σ α : 𝕜) (F_perp G_perp : Matrix n k 𝕜)
    (F_tilde G_tilde : Matrix n p 𝕜) (L U : Matrix k k 𝕜)
    (hα : α ≠ 0) (hL : IsUnit L) (hU : IsUnit U)
    (hLU : G_perpᴴ * evalPencil A B σ * F_perp = L * U)
    (hFpFt : F_perpᴴ * F_tilde = 0) (hFtFt : F_tildeᴴ * F_tilde = 1)
    (hGpGt : G_perpᴴ * G_tilde = 0) (hGtGt : G_tildeᴴ * G_tilde = 1) :
    let F := (star α) • F_tilde
    let G := α • G_tilde
    let L_R := (G_tildeᴴ * evalPencil A B σ * F_perp) * U⁻¹
    let U_R := L⁻¹ * (G_perpᴴ * evalPencil A B σ * F_tilde)
    let S_R := G_tildeᴴ * evalPencil A B σ * F_tilde - L_R * U_R
    let P_tilde : Matrix (k ⊕ (p ⊕ p)) (n ⊕ p) 𝕜 :=
      fromBlocks G_perpᴴ 0 (fromRows 0 G_tildeᴴ) (fromRows 1 0)
    let Q_tilde : Matrix (n ⊕ p) (k ⊕ (p ⊕ p)) 𝕜 :=
      fromBlocks F_perp (fromCols F_tilde 0) 0 (fromCols 0 1)
    let L_aug : Matrix (k ⊕ (p ⊕ p)) (k ⊕ (p ⊕ p)) 𝕜 :=
      fromBlocks L 0 (fromRows 0 L_R) (fromBlocks 1 0 (α⁻¹ • S_R) 1)
    let U_aug : Matrix (k ⊕ (p ⊕ p)) (k ⊕ (p ⊕ p)) 𝕜 :=
      fromBlocks U (fromCols U_R 0) 0 (fromBlocks (α • 1) 0 0 (α • 1))
    P_tilde * evalPencil (augmentedA A F G) (augmentedB B) σ * Q_tilde = L_aug * U_aug := by
  dsimp only
  set F := (star α) • F_tilde
  set G := α • G_tilde
  set M := evalPencil A B σ
  set L_R := (G_tildeᴴ * M * F_perp) * U⁻¹
  set U_R := L⁻¹ * (G_perpᴴ * M * F_tilde)
  set S_R := G_tildeᴴ * M * F_tilde - L_R * U_R
  have hFtFp : F_tildeᴴ * F_perp = 0 := by
    calc
      F_tildeᴴ * F_perp = (F_perpᴴ * F_tilde)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hFpFt]; simp
  have hF_conj : Fᴴ = α • F_tildeᴴ := by
    simp [F, Matrix.conjTranspose_smul, star_star]
  have hGpG : G_perpᴴ * G = 0 := by
    rw [Matrix.mul_smul, hGpGt, smul_zero]
  have hGtG : G_tildeᴴ * G = α • (1 : Matrix p p 𝕜) := by
    rw [Matrix.mul_smul, hGtGt]
  have hFFp : Fᴴ * F_perp = 0 := by
    rw [hF_conj, Matrix.smul_mul, hFtFp, smul_zero]
  have hFFt : Fᴴ * F_tilde = α • (1 : Matrix p p 𝕜) := by
    rw [hF_conj, Matrix.smul_mul, hFtFt]
  have hLd : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hL_UR : L * U_R = G_perpᴴ * M * F_tilde := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLd, Matrix.one_mul]
  have hLR_U : L_R * U = G_tildeᴴ * M * F_perp := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul U hUd, Matrix.mul_one]
  have hMid : fromBlocks G_perpᴴ 0 (fromRows 0 G_tildeᴴ) (fromRows 1 0) *
      fromBlocks M G Fᴴ 0 =
      fromBlocks (G_perpᴴ * M) 0 (fromRows Fᴴ (G_tildeᴴ * M)) (fromRows 0 (α • 1)) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, add_zero, hGpG, Matrix.mul_zero]
    refine Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, ?_, ?_⟩
    · rw [Matrix.fromRows_mul, Matrix.fromRows_mul, Matrix.zero_mul, Matrix.one_mul,
        Matrix.zero_mul]
      ext i j
      rcases i with i | i <;> simp
    · rw [Matrix.fromRows_mul, Matrix.zero_mul, hGtG]
  rw [evalPencil_augmented, hMid, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  refine Matrix.fromBlocks_inj.mpr ⟨hLU, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_fromCols, Matrix.mul_zero, hL_UR, Matrix.mul_assoc]
  · rw [Matrix.fromRows_mul, Matrix.fromRows_mul, hFFp, Matrix.zero_mul, hLR_U,
      Matrix.mul_assoc]
  · have hbot : fromRows (0 : Matrix p k 𝕜) L_R * fromCols U_R (0 : Matrix k p 𝕜) =
        fromBlocks 0 0 (L_R * U_R) 0 := by
      rw [fromRows_mul_fromCols_eq, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
    have hprod22 : (fromBlocks (1 : Matrix p p 𝕜) 0 (α⁻¹ • S_R) 1 *
        fromBlocks (α • 1) 0 0 (α • 1) : Matrix (p ⊕ p) (p ⊕ p) 𝕜) =
        fromBlocks (α • 1) 0 S_R (α • 1) := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, Matrix.mul_smul,
        Matrix.mul_one, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hα, one_smul, smul_zero,
        zero_add]
    rw [fromRows_mul_fromCols_eq, fromRows_mul_fromCols_eq, hbot, hprod22, hFFt]
    simp only [Matrix.mul_zero, Matrix.mul_one]
    rw [Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    simp only [add_zero, zero_add]
    refine Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, ?_, rfl⟩
    simp only [S_R, Matrix.mul_assoc, add_sub_cancel]

private lemma eSum_fin_lt_iff (k p : ℕ) (a b : Fin k ⊕ (Fin p ⊕ Fin p)) :
    ((Equiv.refl (Fin k)).sumCongr finSumFinEquiv).trans finSumFinEquiv a <
      ((Equiv.refl (Fin k)).sumCongr finSumFinEquiv).trans finSumFinEquiv b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => x < y
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => False
      | Sum.inr (Sum.inl x), Sum.inr (Sum.inl y) => x < y
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
      | Sum.inr (Sum.inr x), Sum.inr (Sum.inr y) => x < y := by
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl,
      Sum.map_inr, id_eq, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
  · exact iff_true_intro (by have := a.isLt; omega)
  · exact iff_true_intro (by have := a.isLt; omega)
  · exact iff_false_intro (by have := b.isLt; omega)
  · exact Nat.add_lt_add_iff_left
  · exact iff_true_intro (by have := a.isLt; omega)
  · exact iff_false_intro (by have := b.isLt; omega)
  · exact iff_false_intro (by have := b.isLt; omega)
  · exact Nat.add_lt_add_iff_left.trans Nat.add_lt_add_iff_left

private lemma permMatrix_isUnit {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (π : Equiv.Perm n) : IsUnit (π.permMatrix 𝕜) :=
  ⟨⟨π.permMatrix 𝕜, π⁻¹.permMatrix 𝕜,
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩, rfl⟩

private lemma permCols_ortho {n k p 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq p] [CommRing 𝕜] [StarRing 𝕜]
    (π : Equiv.Perm n) (eN : k ⊕ p ≃ n) :
    let Fp : Matrix n k 𝕜 := Matrix.of fun i j ↦ (π.permMatrix 𝕜) i (eN (Sum.inl j))
    let Ft : Matrix n p 𝕜 := Matrix.of fun i j ↦ (π.permMatrix 𝕜) i (eN (Sum.inr j))
    Fpᴴ * Ft = 0 ∧ Ftᴴ * Ft = 1 ∧
      IsUnit ((fromCols Ft Fp).reindex (.refl n) ((Equiv.sumComm p k).trans eN)) := by
  dsimp only
  set Fp : Matrix n k 𝕜 := Matrix.of fun i j ↦ (π.permMatrix 𝕜) i (eN (Sum.inl j))
  set Ft : Matrix n p 𝕜 := Matrix.of fun i j ↦ (π.permMatrix 𝕜) i (eN (Sum.inr j))
  have horth : ∀ x y : n,
      (∑ i : n, star ((π.permMatrix 𝕜) i x) * (π.permMatrix 𝕜) i y) =
        if x = y then (1 : 𝕜) else 0 := by
    intro x y
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    rw [Finset.sum_eq_single (π.symm x)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul]
    · intro i _ hi
      have hne : π i ≠ x := fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    have h := horth (eN (Sum.inl a)) (eN (Sum.inr b))
    simp only [eN.injective.eq_iff, reduceCtorEq, ↓reduceIte] at h
    simpa [Fp, Ft, Matrix.mul_apply] using h
  · ext a b
    have h := horth (eN (Sum.inr a)) (eN (Sum.inr b))
    simpa [Ft, Matrix.mul_apply, Matrix.one_apply, eN.injective.eq_iff] using h
  · have hsq : (fromCols Ft Fp).reindex (.refl n) ((Equiv.sumComm p k).trans eN) =
        π.permMatrix 𝕜 := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.coe_refl, id_eq]
      rcases hx : eN.symm j with a | b
      · have hj : ((Equiv.sumComm p k).trans eN).symm j = Sum.inr a := by
          simp [Equiv.trans_apply, hx]
        rw [hj]
        simp [Fp, show eN (Sum.inl a) = j from by rw [← hx, Equiv.apply_symm_apply]]
      · have hj : ((Equiv.sumComm p k).trans eN).symm j = Sum.inl b := by
          simp [Equiv.trans_apply, hx]
        rw [hj]
        simp [Ft, show eN (Sum.inr b) = j from by rw [← hx, Equiv.apply_symm_apply]]
    rw [hsq]
    exact permMatrix_isUnit π

/-- **Theorem 4.4 (permutation-complement existential and triangular form)**: when `F_perp` and
`G_perp` select `k` columns/rows of permutations `πF, πG` (`k + p = n`),
`G_perpᴴ * (A - σ B) * F_perp` has full rank `k`, and `G_perpᴴ * (A - σ B) * F_perp = L * U` with
`L` unit lower triangular and `U` upper triangular, there exist full-rank borders `F, G`,
permutation matrices `P_tilde, Q_tilde`, a unit lower-triangular matrix `L_aug` extending `L`, and
an invertible upper-triangular matrix `U_aug` extending `U` factoring the augmented pencil `AGEP`
at `σ`. -/
theorem augmentedLU_from_projectedLU_perm {n k p : ℕ} {𝕜 : Type*}
    [Field 𝕜] [StarRing 𝕜] (hdim : k + p = n)
    (A B : Matrix (Fin n) (Fin n) 𝕜) (σ α : 𝕜) (hα : α ≠ 0)
    (πF πG : Equiv.Perm (Fin n))
    (L U : Matrix (Fin k) (Fin k) 𝕜)
    (hL_tri : L.IsUnitLowerTriangular) (hU_tri : U.IsUpperTriangular)
    (hrank :
      let eN : Fin k ⊕ Fin p ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
      let F_perp : Matrix (Fin n) (Fin k) 𝕜 :=
        Matrix.of fun i j ↦ (πF.permMatrix 𝕜) i (eN (Sum.inl j))
      let G_perp : Matrix (Fin n) (Fin k) 𝕜 :=
        Matrix.of fun i j ↦ (πG.permMatrix 𝕜) i (eN (Sum.inl j))
      (G_perpᴴ * evalPencil A B σ * F_perp).rank = k)
    (hLU :
      let eN : Fin k ⊕ Fin p ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
      let F_perp : Matrix (Fin n) (Fin k) 𝕜 :=
        Matrix.of fun i j ↦ (πF.permMatrix 𝕜) i (eN (Sum.inl j))
      let G_perp : Matrix (Fin n) (Fin k) 𝕜 :=
        Matrix.of fun i j ↦ (πG.permMatrix 𝕜) i (eN (Sum.inl j))
      G_perpᴴ * evalPencil A B σ * F_perp = L * U) :
    let eN : Fin k ⊕ Fin p ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
    let F_perp : Matrix (Fin n) (Fin k) 𝕜 :=
      Matrix.of fun i j ↦ (πF.permMatrix 𝕜) i (eN (Sum.inl j))
    let G_perp : Matrix (Fin n) (Fin k) 𝕜 :=
      Matrix.of fun i j ↦ (πG.permMatrix 𝕜) i (eN (Sum.inl j))
    let eAug : Fin n ⊕ Fin p ≃ Fin (k + (p + p)) :=
      (finSumFinEquiv.trans (finCongr (by omega : n + p = k + (p + p))))
    ∃ (F G : Matrix (Fin n) (Fin p) 𝕜)
      (πP πQ : Equiv.Perm (Fin (k + (p + p))))
      (L_aug U_aug : Matrix (Fin (k + (p + p))) (Fin (k + (p + p))) 𝕜),
      IsUnit ((fromCols F F_perp).reindex (.refl _)
        ((Equiv.sumComm (Fin p) (Fin k)).trans eN)) ∧
      IsUnit ((fromCols G G_perp).reindex (.refl _)
        ((Equiv.sumComm (Fin p) (Fin k)).trans eN)) ∧
      L_aug.IsUnitLowerTriangular ∧ U_aug.IsUpperTriangular ∧
      IsUnit L_aug ∧ IsUnit U_aug ∧
      (∀ i j : Fin k, L_aug (Fin.castAdd (p + p) i) (Fin.castAdd (p + p) j) = L i j) ∧
      (∀ i j : Fin k, U_aug (Fin.castAdd (p + p) i) (Fin.castAdd (p + p) j) = U i j) ∧
      πP.permMatrix 𝕜 * (evalPencil (augmentedA A F G) (augmentedB B) σ).reindex eAug eAug *
        πQ.permMatrix 𝕜 = L_aug * U_aug := by
  classical
  dsimp only at hrank hLU ⊢
  let eN : Fin k ⊕ Fin p ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
  let F_perp : Matrix (Fin n) (Fin k) 𝕜 :=
    Matrix.of fun i j ↦ (πF.permMatrix 𝕜) i (eN (Sum.inl j))
  let F_tilde : Matrix (Fin n) (Fin p) 𝕜 :=
    Matrix.of fun i j ↦ (πF.permMatrix 𝕜) i (eN (Sum.inr j))
  let G_perp : Matrix (Fin n) (Fin k) 𝕜 :=
    Matrix.of fun i j ↦ (πG.permMatrix 𝕜) i (eN (Sum.inl j))
  let G_tilde : Matrix (Fin n) (Fin p) 𝕜 :=
    Matrix.of fun i j ↦ (πG.permMatrix 𝕜) i (eN (Sum.inr j))
  let eAug : Fin n ⊕ Fin p ≃ Fin (k + (p + p)) :=
    finSumFinEquiv.trans (finCongr (by omega : n + p = k + (p + p)))
  let eKpp : Fin k ⊕ (Fin p ⊕ Fin p) ≃ Fin (k + (p + p)) :=
    ((Equiv.refl (Fin k)).sumCongr finSumFinEquiv).trans finSumFinEquiv
  have hL_unit : IsUnit L := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_of_isUnitLowerTriangular hL_tri]; exact isUnit_one)
  have hLU_unit : IsUnit (L * U) := by
    have hcard : (L * U).rank = Fintype.card (Fin k) := by rw [← hLU, hrank, Fintype.card_fin]
    have hinj := (Matrix.rank_eq_card_iff_mulVec_injective (L * U)).mp hcard
    have hdet : (L * U).det ≠ 0 := fun hd ↦ by
      obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact hv (hinj (by simpa using hMv))
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hLU_unit
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hLU_unit.2
  obtain ⟨hFpFt, hFtFt, hF_unit⟩ := permCols_ortho (𝕜 := 𝕜) πF eN
  obtain ⟨hGpGt, hGtGt, hG_unit⟩ := permCols_ortho (𝕜 := 𝕜) πG eN
  have hmain := augmentedLU_from_projectedLU A B σ α F_perp G_perp F_tilde G_tilde L U
    hα hL_unit hU_unit hLU hFpFt hFtFt hGpGt hGtGt
  dsimp only at hmain
  set F := (star α) • F_tilde
  set G := α • G_tilde
  set L_R := (G_tildeᴴ * evalPencil A B σ * F_perp) * U⁻¹
  set U_R := L⁻¹ * (G_perpᴴ * evalPencil A B σ * F_tilde)
  set S_R := G_tildeᴴ * evalPencil A B σ * F_tilde - L_R * U_R
  let P_tilde : Matrix (Fin k ⊕ (Fin p ⊕ Fin p)) (Fin n ⊕ Fin p) 𝕜 :=
    fromBlocks G_perpᴴ 0 (fromRows 0 G_tildeᴴ) (fromRows 1 0)
  let Q_tilde : Matrix (Fin n ⊕ Fin p) (Fin k ⊕ (Fin p ⊕ Fin p)) 𝕜 :=
    fromBlocks F_perp (fromCols F_tilde 0) 0 (fromCols 0 1)
  let L_aug_blk : Matrix (Fin k ⊕ (Fin p ⊕ Fin p)) (Fin k ⊕ (Fin p ⊕ Fin p)) 𝕜 :=
    fromBlocks L 0 (fromRows 0 L_R) (fromBlocks 1 0 (α⁻¹ • S_R) 1)
  let U_aug_blk : Matrix (Fin k ⊕ (Fin p ⊕ Fin p)) (Fin k ⊕ (Fin p ⊕ Fin p)) 𝕜 :=
    fromBlocks U (fromCols U_R 0) 0 (fromBlocks (α • 1) 0 0 (α • 1))
  let L_aug := L_aug_blk.reindex eKpp eKpp
  let U_aug := U_aug_blk.reindex eKpp eKpp
  have hL_tri_aug : L_aug.IsUnitLowerTriangular := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hij' : eKpp (eKpp.symm i) < eKpp (eKpp.symm j) := by
        simpa only [Equiv.apply_symm_apply] using OrderDual.toDual_lt_toDual.mp hij
      have hlt := (eSum_fin_lt_iff k p (eKpp.symm i) (eKpp.symm j)).mp hij'
      simp only [L_aug, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases ha : eKpp.symm i with a | (a | a) <;>
        rcases hb : eKpp.symm j with b | (b | b) <;> rw [ha, hb] at hlt
      · exact hL_tri.1 hlt
      · rfl
      · rfl
      · exact absurd hlt id
      · simp [L_aug_blk, hlt.ne]
      · rfl
      · exact absurd hlt id
      · exact absurd hlt id
      · simp [L_aug_blk, hlt.ne]
    · intro i
      simp only [L_aug, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases eKpp.symm i with a | (a | a)
      · exact hL_tri.2 a
      · simp [L_aug_blk]
      · simp [L_aug_blk]
  have hU_tri_aug : U_aug.IsUpperTriangular := by
    intro i j hij
    have hij' : eKpp (eKpp.symm j) < eKpp (eKpp.symm i) := by
      simpa only [Equiv.apply_symm_apply] using show j < i from hij
    have hlt := (eSum_fin_lt_iff k p (eKpp.symm j) (eKpp.symm i)).mp hij'
    simp only [U_aug, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases ha : eKpp.symm i with a | (a | a) <;>
      rcases hb : eKpp.symm j with b | (b | b) <;> rw [ha, hb] at hlt
    · exact hU_tri hlt
    · exact absurd hlt id
    · exact absurd hlt id
    · rfl
    · simp [U_aug_blk, hlt.ne']
    · exact absurd hlt id
    · rfl
    · rfl
    · simp [U_aug_blk, hlt.ne']
  have hL_aug_unit : IsUnit L_aug := by
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.det_of_isLowerTriangular L_aug hL_tri_aug.1]
    simp [hL_tri_aug.2]
  have hU_aug_unit : IsUnit U_aug := by
    have hUblk : IsUnit U_aug_blk := by
      rw [Matrix.isUnit_fromBlocks_zero₂₁, Matrix.isUnit_fromBlocks_zero₂₁]
      have hα_u : IsUnit (α • (1 : Matrix (Fin p) (Fin p) 𝕜)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
        exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hα)
      exact ⟨hU_unit, hα_u, hα_u⟩
    have hdet : IsUnit U_aug.det := by
      simpa [U_aug, Matrix.det_reindex_self] using (Matrix.isUnit_iff_isUnit_det _).mp hUblk
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have scale_isUnit : ∀ (c : 𝕜) (hc : c ≠ 0) (M : Matrix (Fin n) (Fin p) 𝕜)
      (P : Matrix (Fin n) (Fin k) 𝕜)
      (hM : IsUnit ((fromCols M P).reindex (.refl _)
        ((Equiv.sumComm (Fin p) (Fin k)).trans eN))),
      IsUnit ((fromCols (c • M) P).reindex (.refl _)
        ((Equiv.sumComm (Fin p) (Fin k)).trans eN)) := by
    intro c hc M P hM
    let eC := (Equiv.sumComm (Fin p) (Fin k)).trans eN
    have hmul : (fromCols (c • M) P).reindex (.refl _) eC =
        ((fromCols M P).reindex (.refl _) eC) *
          ((fromBlocks (c • (1 : Matrix (Fin p) (Fin p) 𝕜)) 0 0
            (1 : Matrix (Fin k) (Fin k) 𝕜)).reindex eC eC) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.coe_refl, id_eq]
      rw [← Equiv.sum_comp eC, Fintype.sum_sum_type]
      cases hj : eC.symm j with
      | inl a => simp [Matrix.one_apply, smul_eq_mul, mul_comm]
      | inr b => simp [Matrix.one_apply]
    rw [hmul]
    refine IsUnit.mul hM ?_
    have hd : IsUnit ((fromBlocks (c • (1 : Matrix (Fin p) (Fin p) 𝕜)) 0 0
        (1 : Matrix (Fin k) (Fin k) 𝕜)).det) := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_smul, Matrix.det_one,
        mul_one]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact hd
  have hF_scale_unit := scale_isUnit (star α) (star_ne_zero.mpr hα) F_tilde F_perp hF_unit
  have hG_scale_unit := scale_isUnit α hα G_tilde G_perp hG_unit
  let fP : Fin k ⊕ (Fin p ⊕ Fin p) ≃ Fin n ⊕ Fin p :=
    ((Equiv.refl (Fin k)).sumCongr (Equiv.sumComm (Fin p) (Fin p))).trans
      ((Equiv.sumAssoc (Fin k) (Fin p) (Fin p)).symm.trans
        ((eN.sumCongr (.refl (Fin p))).trans (πG.symm.sumCongr (.refl (Fin p)))))
  let fQ : Fin k ⊕ (Fin p ⊕ Fin p) ≃ Fin n ⊕ Fin p :=
    (Equiv.sumAssoc (Fin k) (Fin p) (Fin p)).symm.trans
      ((eN.sumCongr (.refl (Fin p))).trans (πF.symm.sumCongr (.refl (Fin p))))
  let πP : Equiv.Perm (Fin (k + (p + p))) := eKpp.symm.trans (fP.trans eAug)
  let πQ : Equiv.Perm (Fin (k + (p + p))) := eAug.symm.trans (fQ.symm.trans eKpp)
  have hP_eq : P_tilde.reindex eKpp eAug = πP.permMatrix 𝕜 := by
    ext i j
    obtain ⟨a, rfl⟩ := eKpp.surjective i
    obtain ⟨b, rfl⟩ := eAug.surjective j
    have hp : πP (eKpp a) = eAug b ↔ fP a = b := by simp [πP, Equiv.trans_apply]
    simp only [P_tilde, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, hp]
    rcases a with x | (x | x) <;> rcases b with y | y <;>
      simp [fP, G_perp, G_tilde, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Matrix.one_apply, Equiv.symm_apply_eq]
    · by_cases hc : πG y = eN (Sum.inl x)
      · simp only [hc, ↓reduceIte, star_one]
      · simp only [hc, Ne.symm hc, ↓reduceIte, star_zero]
    · by_cases hc : πG y = eN (Sum.inr x)
      · simp only [hc, ↓reduceIte, star_one]
      · simp only [hc, Ne.symm hc, ↓reduceIte, star_zero]
  have hQ_eq : Q_tilde.reindex eAug eKpp = πQ.permMatrix 𝕜 := by
    ext i j
    obtain ⟨a, rfl⟩ := eAug.surjective i
    obtain ⟨b, rfl⟩ := eKpp.surjective j
    have hq : πQ (eAug a) = eKpp b ↔ a = fQ b := by
      simp [πQ, Equiv.trans_apply, Equiv.symm_apply_eq]
    simp only [Q_tilde, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, hq]
    rcases a with x | x <;> rcases b with y | (y | y) <;>
      simp [fQ, F_perp, F_tilde, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Matrix.one_apply, Equiv.eq_symm_apply]
  have hL_lead : ∀ i j : Fin k,
      L_aug (Fin.castAdd (p + p) i) (Fin.castAdd (p + p) j) = L i j := by
    intro i j
    have he : eKpp.symm (Fin.castAdd (p + p) i) = Sum.inl i := by
      apply eKpp.symm_apply_eq.mpr; simp [eKpp, finSumFinEquiv_apply_left]
    have he' : eKpp.symm (Fin.castAdd (p + p) j) = Sum.inl j := by
      apply eKpp.symm_apply_eq.mpr; simp [eKpp, finSumFinEquiv_apply_left]
    simp [L_aug, L_aug_blk, he, he']
  have hU_lead : ∀ i j : Fin k,
      U_aug (Fin.castAdd (p + p) i) (Fin.castAdd (p + p) j) = U i j := by
    intro i j
    have he : eKpp.symm (Fin.castAdd (p + p) i) = Sum.inl i := by
      apply eKpp.symm_apply_eq.mpr; simp [eKpp, finSumFinEquiv_apply_left]
    have he' : eKpp.symm (Fin.castAdd (p + p) j) = Sum.inl j := by
      apply eKpp.symm_apply_eq.mpr; simp [eKpp, finSumFinEquiv_apply_left]
    simp [U_aug, U_aug_blk, he, he']
  refine ⟨F, G, πP, πQ, L_aug, U_aug, hF_scale_unit, hG_scale_unit,
    hL_tri_aug, hU_tri_aug, hL_aug_unit, hU_aug_unit, hL_lead, hU_lead, ?_⟩
  rw [← hP_eq, ← hQ_eq, matrix_reindex_mul P_tilde _ eKpp eAug eAug,
    matrix_reindex_mul _ Q_tilde eKpp eAug eKpp,
    hmain, ← matrix_reindex_mul L_aug_blk U_aug_blk eKpp eKpp eKpp]

end ProjectedLUExtension

section RankCorrection

section Definitions

variable {n k_tilde p_tilde p p_corr 𝕜 : Type*}

/-- Rank-corrected right border $F = \widetilde{F} Z$ (`Section 4.3`, line 1850). -/
def rankCorrectedF [Fintype p_tilde] [Semiring 𝕜]
    (F_tilde : Matrix n p_tilde 𝕜) (Z : Matrix p_tilde p 𝕜) : Matrix n p 𝕜 :=
  F_tilde * Z

/-- Definitional expansion of `rankCorrectedF`. -/
theorem rankCorrectedF_def [Fintype p_tilde] [Semiring 𝕜]
    (F_tilde : Matrix n p_tilde 𝕜) (Z : Matrix p_tilde p 𝕜) :
    rankCorrectedF F_tilde Z = F_tilde * Z :=
  rfl

/-- Rank-corrected left border $G = \widetilde{G} Y$ (`Section 4.3`, line 1850). -/
def rankCorrectedG [Fintype p_tilde] [Semiring 𝕜]
    (G_tilde : Matrix n p_tilde 𝕜) (Y : Matrix p_tilde p 𝕜) : Matrix n p 𝕜 :=
  G_tilde * Y

/-- Definitional expansion of `rankCorrectedG`. -/
theorem rankCorrectedG_def [Fintype p_tilde] [Semiring 𝕜]
    (G_tilde : Matrix n p_tilde 𝕜) (Y : Matrix p_tilde p 𝕜) :
    rankCorrectedG G_tilde Y = G_tilde * Y :=
  rfl

/-- Rank-corrected right orthogonal complement
$F_\perp = [\widetilde{F}_\perp, \widetilde{F} Z_\perp]$ (`Section 4.3`, lines 1852--1854). -/
def rankCorrectedFPerp [Fintype p_tilde] [Semiring 𝕜]
    (F_perp_tilde : Matrix n k_tilde 𝕜) (F_tilde : Matrix n p_tilde 𝕜)
    (Z_perp : Matrix p_tilde p_corr 𝕜) : Matrix n (k_tilde ⊕ p_corr) 𝕜 :=
  fromCols F_perp_tilde (F_tilde * Z_perp)

/-- Definitional expansion of `rankCorrectedFPerp`. -/
theorem rankCorrectedFPerp_def [Fintype p_tilde] [Semiring 𝕜]
    (F_perp_tilde : Matrix n k_tilde 𝕜) (F_tilde : Matrix n p_tilde 𝕜)
    (Z_perp : Matrix p_tilde p_corr 𝕜) :
    rankCorrectedFPerp F_perp_tilde F_tilde Z_perp = fromCols F_perp_tilde (F_tilde * Z_perp) :=
  rfl

/-- Rank-corrected left orthogonal complement
$G_\perp = [\widetilde{G}_\perp, \widetilde{G} Y_\perp]$ (`Section 4.3`, lines 1855--1857). -/
def rankCorrectedGPerp [Fintype p_tilde] [Semiring 𝕜]
    (G_perp_tilde : Matrix n k_tilde 𝕜) (G_tilde : Matrix n p_tilde 𝕜)
    (Y_perp : Matrix p_tilde p_corr 𝕜) : Matrix n (k_tilde ⊕ p_corr) 𝕜 :=
  fromCols G_perp_tilde (G_tilde * Y_perp)

/-- Definitional expansion of `rankCorrectedGPerp`. -/
theorem rankCorrectedGPerp_def [Fintype p_tilde] [Semiring 𝕜]
    (G_perp_tilde : Matrix n k_tilde 𝕜) (G_tilde : Matrix n p_tilde 𝕜)
    (Y_perp : Matrix p_tilde p_corr 𝕜) :
    rankCorrectedGPerp G_perp_tilde G_tilde Y_perp = fromCols G_perp_tilde (G_tilde * Y_perp) :=
  rfl

/-- Rank-corrected projected system matrix `\eqref{eq:PGEP rank correction}`. -/
def rankCorrectedProjMatrix [Fintype n] [Fintype p_tilde] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜)
    (F_tilde G_tilde : Matrix n p_tilde 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜) :
    Matrix (k_tilde ⊕ p_corr) (k_tilde ⊕ p_corr) 𝕜 :=
  fromBlocks
    (G_perp_tildeᴴ * M * F_perp_tilde)
    (G_perp_tildeᴴ * M * (F_tilde * Z_perp))
    ((G_tilde * Y_perp)ᴴ * M * F_perp_tilde)
    ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp))

/-- Definitional expansion of `rankCorrectedProjMatrix`. -/
theorem rankCorrectedProjMatrix_def [Fintype n] [Fintype p_tilde] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜)
    (F_tilde G_tilde : Matrix n p_tilde 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜) :
    rankCorrectedProjMatrix M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp =
      fromBlocks
        (G_perp_tildeᴴ * M * F_perp_tilde)
        (G_perp_tildeᴴ * M * (F_tilde * Z_perp))
        ((G_tilde * Y_perp)ᴴ * M * F_perp_tilde)
        ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) :=
  rfl

/-- Schur complement $S = Y_\perp^* \widetilde{G}^* M \widetilde{F} Z_\perp -
Y_\perp^* \widetilde{G}^* M \widetilde{F}_\perp (L U)^{-1}
\widetilde{G}_\perp^* M \widetilde{F} Z_\perp$ (`Section 4.3`, line 1880). -/
noncomputable def rankCorrectedProjSchur [Fintype n] [Fintype k_tilde] [Fintype p_tilde]
    [DecidableEq k_tilde] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜)
    (F_tilde G_tilde : Matrix n p_tilde 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (L U : Matrix k_tilde k_tilde 𝕜) : Matrix p_corr p_corr 𝕜 :=
  Matrix.genSchurComplement₁₁
    (G_perp_tildeᴴ * M * (F_tilde * Z_perp))
    ((G_tilde * Y_perp)ᴴ * M * F_perp_tilde)
    ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp))
    (L * U)⁻¹

/-- Definitional expansion of `rankCorrectedProjSchur`. -/
theorem rankCorrectedProjSchur_def [Fintype n] [Fintype k_tilde] [Fintype p_tilde]
    [DecidableEq k_tilde] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜)
    (F_tilde G_tilde : Matrix n p_tilde 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (L U : Matrix k_tilde k_tilde 𝕜) :
    rankCorrectedProjSchur M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp L U =
      (G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp) -
        ((G_tilde * Y_perp)ᴴ * M * F_perp_tilde) * (L * U)⁻¹ *
          (G_perp_tildeᴴ * M * (F_tilde * Z_perp)) :=
  rfl

/-- Original transformed augmented system matrix `\eqref{eq:AGEP-rank corrected}`. -/
def rankCorrectedAugOrig [Fintype p_tilde] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜) :
    Matrix ((n ⊕ p) ⊕ p_corr) ((n ⊕ p) ⊕ p_corr) 𝕜 :=
  fromBlocks
    (augmentedA M (rankCorrectedF F_tilde Z) (rankCorrectedG G_tilde Y))
    (fromRows (G_tilde * Y_perp) 0)
    (fromCols (F_tilde * Z_perp)ᴴ 0)
    0

/-- Definitional expansion of `rankCorrectedAugOrig`. -/
theorem rankCorrectedAugOrig_def [Fintype p_tilde] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜) :
    rankCorrectedAugOrig M F_tilde G_tilde Z Y Z_perp Y_perp =
      fromBlocks
        (augmentedA M (rankCorrectedF F_tilde Z) (rankCorrectedG G_tilde Y))
        (fromRows (G_tilde * Y_perp) 0)
        (fromCols (F_tilde * Z_perp)ᴴ 0)
        0 :=
  rfl

/-- Modified augmented system matrix `\eqref{eq:AGEP-rank corrected final}` differing from
`\eqref{eq:AGEP-rank corrected}` by rank at most `|p_corr| = k - k̃`. -/
def rankCorrectedAugMod [Fintype p_tilde] [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp : Matrix p_tilde p_corr 𝕜) :
    Matrix ((n ⊕ p) ⊕ p_corr) ((n ⊕ p) ⊕ p_corr) 𝕜 :=
  fromBlocks
    (augmentedA M (rankCorrectedF F_tilde Z) (rankCorrectedG G_tilde Y))
    0
    (fromCols (F_tilde * Z_perp)ᴴ 0)
    1

/-- Definitional expansion of `rankCorrectedAugMod`. -/
theorem rankCorrectedAugMod_def [Fintype p_tilde] [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp : Matrix p_tilde p_corr 𝕜) :
    rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp =
      fromBlocks
        (augmentedA M (rankCorrectedF F_tilde Z) (rankCorrectedG G_tilde Y))
        0
        (fromCols (F_tilde * Z_perp)ᴴ 0)
        1 :=
  rfl

end Definitions

section OrthogonalityAndProjectedSystem

private lemma rankCorrected_ortho_helper {n k_tilde p_tilde p p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde]
    [DecidableEq k_tilde] [DecidableEq p_tilde] [DecidableEq p] [DecidableEq p_corr]
    [CommRing 𝕜] [StarRing 𝕜]
    (F_perp_tilde : Matrix n k_tilde 𝕜) (F_tilde : Matrix n p_tilde 𝕜)
    (Z : Matrix p_tilde p 𝕜) (Z_perp : Matrix p_tilde p_corr 𝕜)
    (hFpFt : F_perp_tildeᴴ * F_tilde = 0)
    (hFpFp : F_perp_tildeᴴ * F_perp_tilde = 1) (hFtFt : F_tildeᴴ * F_tilde = 1)
    (hZZp : Zᴴ * Z_perp = 0) (hZZ : Zᴴ * Z = 1) (hZpZp : Z_perpᴴ * Z_perp = 1) :
    (rankCorrectedFPerp F_perp_tilde F_tilde Z_perp)ᴴ * rankCorrectedF F_tilde Z = 0 ∧
      (rankCorrectedFPerp F_perp_tilde F_tilde Z_perp)ᴴ *
          rankCorrectedFPerp F_perp_tilde F_tilde Z_perp = 1 ∧
      (rankCorrectedF F_tilde Z)ᴴ * rankCorrectedF F_tilde Z = 1 := by
  have hFtFp : F_tildeᴴ * F_perp_tilde = 0 := by
    calc
      F_tildeᴴ * F_perp_tilde = (F_perp_tildeᴴ * F_tilde)ᴴ := by
        simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hFpFt]; simp
  have hZpZ : Z_perpᴴ * Z = 0 := by
    calc
      Z_perpᴴ * Z = (Zᴴ * Z_perp)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hZZp]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [rankCorrectedFPerp_def, rankCorrectedF_def, fromCols_conjTranspose_eq, Matrix.fromRows_mul,
      Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hFpFt, Matrix.zero_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc F_tildeᴴ F_tilde Z, hFtFt, Matrix.one_mul, hZpZ]
    ext i j
    rcases i with i | i <;> rfl
  · rw [rankCorrectedFPerp_def, fromCols_conjTranspose_eq, fromRows_mul_fromCols_eq,
      Matrix.conjTranspose_mul, hFpFp, ← Matrix.mul_assoc F_perp_tildeᴴ F_tilde Z_perp, hFpFt,
      Matrix.zero_mul, Matrix.mul_assoc Z_perpᴴ F_tildeᴴ F_perp_tilde, hFtFp, Matrix.mul_zero,
      Matrix.mul_assoc Z_perpᴴ F_tildeᴴ (F_tilde * Z_perp),
      ← Matrix.mul_assoc F_tildeᴴ F_tilde Z_perp, hFtFt, Matrix.one_mul, hZpZp,
      Matrix.fromBlocks_one]
  · calc
      (F_tilde * Z)ᴴ * (F_tilde * Z) = Zᴴ * (F_tildeᴴ * F_tilde) * Z := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hFtFt, Matrix.mul_one, hZZ]

/-- Orthonormality preservation for the rank-corrected bases `F, G, F_perp, G_perp` (`Section 4.3`,
lines 1849--1858). -/
theorem rankCorrectedBasis_ortho {n k_tilde p_tilde p p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde]
    [DecidableEq k_tilde] [DecidableEq p_tilde] [DecidableEq p] [DecidableEq p_corr]
    [CommRing 𝕜] [StarRing 𝕜]
    (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (hFpFt : F_perp_tildeᴴ * F_tilde = 0)
    (hFpFp : F_perp_tildeᴴ * F_perp_tilde = 1) (hFtFt : F_tildeᴴ * F_tilde = 1)
    (hGpGt : G_perp_tildeᴴ * G_tilde = 0)
    (hGpGp : G_perp_tildeᴴ * G_perp_tilde = 1) (hGtGt : G_tildeᴴ * G_tilde = 1)
    (hZZp : Zᴴ * Z_perp = 0) (hZZ : Zᴴ * Z = 1) (hZpZp : Z_perpᴴ * Z_perp = 1)
    (hYYp : Yᴴ * Y_perp = 0) (hYY : Yᴴ * Y = 1) (hYpYp : Y_perpᴴ * Y_perp = 1) :
    (rankCorrectedFPerp F_perp_tilde F_tilde Z_perp)ᴴ * rankCorrectedF F_tilde Z = 0 ∧
      (rankCorrectedFPerp F_perp_tilde F_tilde Z_perp)ᴴ *
          rankCorrectedFPerp F_perp_tilde F_tilde Z_perp = 1 ∧
      (rankCorrectedF F_tilde Z)ᴴ * rankCorrectedF F_tilde Z = 1 ∧
      (rankCorrectedGPerp G_perp_tilde G_tilde Y_perp)ᴴ * rankCorrectedG G_tilde Y = 0 ∧
      (rankCorrectedGPerp G_perp_tilde G_tilde Y_perp)ᴴ *
          rankCorrectedGPerp G_perp_tilde G_tilde Y_perp = 1 ∧
      (rankCorrectedG G_tilde Y)ᴴ * rankCorrectedG G_tilde Y = 1 :=
  ⟨(rankCorrected_ortho_helper F_perp_tilde F_tilde Z Z_perp hFpFt hFpFp hFtFt
      hZZp hZZ hZpZp).1,
    (rankCorrected_ortho_helper F_perp_tilde F_tilde Z Z_perp hFpFt hFpFp hFtFt
      hZZp hZZ hZpZp).2.1,
    (rankCorrected_ortho_helper F_perp_tilde F_tilde Z Z_perp hFpFt hFpFp hFtFt
      hZZp hZZ hZpZp).2.2,
    (rankCorrected_ortho_helper G_perp_tilde G_tilde Y Y_perp hGpGt hGpGp hGtGt
      hYYp hYY hYpYp).1,
    (rankCorrected_ortho_helper G_perp_tilde G_tilde Y Y_perp hGpGt hGpGp hGtGt
      hYYp hYY hYpYp).2.1,
    (rankCorrected_ortho_helper G_perp_tilde G_tilde Y Y_perp hGpGt hGpGp hGtGt
      hYYp hYY hYpYp).2.2⟩

/-- Equivalence of `projectedA M F_perp G_perp` with `\eqref{eq:PGEP rank correction}`. -/
theorem rankCorrectedProjMatrix_eq_projected {n k_tilde p_tilde p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜)
    (F_tilde G_tilde : Matrix n p_tilde 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜) :
    projectedA M (rankCorrectedFPerp F_perp_tilde F_tilde Z_perp)
        (rankCorrectedGPerp G_perp_tilde G_tilde Y_perp) =
      rankCorrectedProjMatrix M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp := by
  rw [projectedA_def, rankCorrectedFPerp_def, rankCorrectedGPerp_def, rankCorrectedProjMatrix_def,
    fromCols_conjTranspose_eq, Matrix.fromRows_mul, fromRows_mul_fromCols_eq,
    Matrix.mul_assoc (G_tilde * Y_perp)ᴴ M F_perp_tilde,
    Matrix.mul_assoc (G_tilde * Y_perp)ᴴ M (F_tilde * Z_perp),
    Matrix.mul_assoc G_perp_tildeᴴ M F_perp_tilde,
    Matrix.mul_assoc G_perp_tildeᴴ M (F_tilde * Z_perp)]

/-- Block LU factorization of the rank-corrected projected matrix `\eqref{eq:PGEP rank correction}`
around `G_perp_tildeᴴ * M * F_perp_tilde = L * U` (`Section 4.3`, lines 1871--1880). -/
theorem rankCorrectedProj_blockLU {n k_tilde p_tilde p_corr 𝕜 : Type*}
    [Fintype n] [Fintype k_tilde] [Fintype p_tilde] [Fintype p_corr]
    [DecidableEq k_tilde] [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜)
    (F_tilde G_tilde : Matrix n p_tilde 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (L U : Matrix k_tilde k_tilde 𝕜) (hL : IsUnit L) (hU : IsUnit U)
    (hLU : G_perp_tildeᴴ * M * F_perp_tilde = L * U) :
    let S := rankCorrectedProjSchur M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp L U
    rankCorrectedProjMatrix M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp =
      fromBlocks (L * U) 0 ((G_tilde * Y_perp)ᴴ * M * F_perp_tilde) S *
        Matrix.blockUpperShear ((L * U)⁻¹ * (G_perp_tildeᴴ * M * (F_tilde * Z_perp))) := by
  dsimp only
  have hLU_unit : IsUnit (L * U) := hL.mul hU
  have hLU_det : IsUnit (L * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hLU_unit
  rw [Matrix.blockUpperShear_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]
  have h12 : (L * U) * ((L * U)⁻¹ * (G_perp_tildeᴴ * M * (F_tilde * Z_perp))) =
      G_perp_tildeᴴ * M * (F_tilde * Z_perp) := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLU_det, Matrix.one_mul]
  rw [rankCorrectedProjMatrix_def, hLU, h12]
  refine Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, rfl, ?_⟩
  simp [rankCorrectedProjSchur_def, Matrix.mul_assoc]

/-- The rank-corrected projected system `\eqref{eq:PGEP rank correction}` is invertible iff its
`(k - k̃) × (k - k̃)` Schur complement `S` is invertible. -/
theorem isUnit_rankCorrectedProj_iff {n k_tilde p_tilde p_corr 𝕜 : Type*}
    [Fintype n] [Fintype k_tilde] [Fintype p_tilde] [Fintype p_corr]
    [DecidableEq k_tilde] [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜)
    (F_tilde G_tilde : Matrix n p_tilde 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (L U : Matrix k_tilde k_tilde 𝕜) (hL : IsUnit L) (hU : IsUnit U)
    (hLU : G_perp_tildeᴴ * M * F_perp_tilde = L * U) :
    IsUnit (rankCorrectedProjMatrix M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp) ↔
      IsUnit (rankCorrectedProjSchur M F_perp_tilde G_perp_tilde
        F_tilde G_tilde Z_perp Y_perp L U) := by
  have hLU_unit : IsUnit (L * U) := hL.mul hU
  have hU_shear : IsUnit (Matrix.blockUpperShear
      ((L * U)⁻¹ * (G_perp_tildeᴴ * M * (F_tilde * Z_perp)))) := by
    rw [Matrix.blockUpperShear_def, Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, isUnit_one⟩
  rw [rankCorrectedProj_blockLU M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp L U
      hL hU hLU, isUnit_mul_right_iff hU_shear, Matrix.isUnit_fromBlocks_zero₁₂,
    and_iff_right hLU_unit]

/-- Linear solve equivalence for `\eqref{eq:PGEP rank correction}` via `(L * U)⁻¹` and `S⁻¹`. -/
theorem rankCorrectedProj_solve {n k_tilde p_tilde p_corr 𝕜 : Type*}
    [Fintype n] [Fintype k_tilde] [Fintype p_tilde] [Fintype p_corr]
    [DecidableEq k_tilde] [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_perp_tilde G_perp_tilde : Matrix n k_tilde 𝕜)
    (F_tilde G_tilde : Matrix n p_tilde 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (L U : Matrix k_tilde k_tilde 𝕜) (hL : IsUnit L) (hU : IsUnit U)
    (hLU : G_perp_tildeᴴ * M * F_perp_tilde = L * U)
    (hS : IsUnit (rankCorrectedProjSchur M F_perp_tilde G_perp_tilde
      F_tilde G_tilde Z_perp Y_perp L U))
    (x : k_tilde → 𝕜) (y : p_corr → 𝕜) (f : k_tilde → 𝕜) (g : p_corr → 𝕜) :
    rankCorrectedProjMatrix M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp *ᵥ
        Sum.elim x y = Sum.elim f g ↔
      y = (rankCorrectedProjSchur M F_perp_tilde G_perp_tilde
          F_tilde G_tilde Z_perp Y_perp L U)⁻¹ *ᵥ
          (g - ((G_tilde * Y_perp)ᴴ * M * F_perp_tilde) *ᵥ ((L * U)⁻¹ *ᵥ f)) ∧
        x = (L * U)⁻¹ *ᵥ (f - (G_perp_tildeᴴ * M * (F_tilde * Z_perp)) *ᵥ y) := by
  set C₁₂ := G_perp_tildeᴴ * M * (F_tilde * Z_perp)
  set C₂₁ := (G_tilde * Y_perp)ᴴ * M * F_perp_tilde
  set S := rankCorrectedProjSchur M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp L U
  have hLU_det : IsUnit (L * U).det := (Matrix.isUnit_iff_isUnit_det _).mp (hL.mul hU)
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hsys : rankCorrectedProjMatrix M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp *ᵥ
      Sum.elim x y = Sum.elim f g ↔
      (L * U) *ᵥ x + C₁₂ *ᵥ y = f ∧ C₂₁ *ᵥ x + ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) *ᵥ
        y = g := by
    have hmul : rankCorrectedProjMatrix M F_perp_tilde G_perp_tilde F_tilde G_tilde Z_perp Y_perp *ᵥ
        Sum.elim x y =
        Sum.elim ((L * U) *ᵥ x + C₁₂ *ᵥ y)
          (C₂₁ *ᵥ x + ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) *ᵥ y) := by
      ext i
      rcases i with i | i <;>
        simp [rankCorrectedProjMatrix_def, hLU, C₁₂, C₂₁, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type]
    rw [hmul]
    constructor
    · intro heq
      exact ⟨funext fun i ↦ congr_fun heq (Sum.inl i),
        funext fun i ↦ congr_fun heq (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      ext i
      rcases i with i | i
      · exact congr_fun h1 i
      · exact congr_fun h2 i
  rw [hsys]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = (L * U)⁻¹ *ᵥ (f - C₁₂ *ᵥ y) := by
      have h1' : (L * U) *ᵥ x = f - C₁₂ *ᵥ y := eq_sub_of_add_eq h1
      have hmul := congr_arg ((L * U)⁻¹).mulVec h1'
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLU_det, Matrix.one_mulVec] at hmul
    have hterm : C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ (C₁₂ *ᵥ y)) = (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2' : C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) - (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y +
        ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) *ᵥ y = g := by
      rw [hx, Matrix.mulVec_sub, Matrix.mulVec_sub, hterm] at h2
      exact h2
    have hS_add : (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y + S *ᵥ y =
        ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) *ᵥ y := by
      rw [← Matrix.add_mulVec]
      simp [S, rankCorrectedProjSchur_def, C₂₁, C₁₂]
    have hy_lhs : S *ᵥ y = g - C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) := by
      refine eq_sub_of_add_eq' ?_
      calc
        C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) + S *ᵥ y
          = C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) - (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y +
              ((C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y + S *ᵥ y) := by abel
        _ = C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) - (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y +
              ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) *ᵥ y := by rw [hS_add]
        _ = g := h2'
    have hy : y = S⁻¹ *ᵥ (g - C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f)) := by
      have hmul := congr_arg S⁻¹.mulVec hy_lhs
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS_det, Matrix.one_mulVec] at hmul
    exact ⟨hy, hx⟩
  · rintro ⟨hy, hx⟩
    have h1 : (L * U) *ᵥ x + C₁₂ *ᵥ y = f := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLU_det, Matrix.one_mulVec,
        sub_add_cancel]
    have hy_lhs : S *ᵥ y = g - C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_det, Matrix.one_mulVec]
    have hterm : C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ (C₁₂ *ᵥ y)) = (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hS_add : S *ᵥ y + (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y =
        ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) *ᵥ y := by
      rw [← Matrix.add_mulVec]
      simp [S, rankCorrectedProjSchur_def, C₂₁, C₁₂]
    have h2 : C₂₁ *ᵥ x + ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) *ᵥ y = g := by
      rw [hx, Matrix.mulVec_sub, Matrix.mulVec_sub, hterm]
      calc
        C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) - (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y +
            ((G_tilde * Y_perp)ᴴ * M * (F_tilde * Z_perp)) *ᵥ y
          = C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) - (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y +
              (S *ᵥ y + (C₂₁ * (L * U)⁻¹ * C₁₂) *ᵥ y) := by rw [hS_add]
        _ = C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) + S *ᵥ y := by abel
        _ = C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f) + (g - C₂₁ *ᵥ ((L * U)⁻¹ *ᵥ f)) := by rw [hy_lhs]
        _ = g := add_sub_cancel _ _
    exact ⟨h1, h2⟩

end OrthogonalityAndProjectedSystem

section AugmentedRankCorrection

/-- Congruence relating `\eqref{eq:AGEP-rank corrected}` (`rankCorrectedAugOrig`) to the
original augmented matrix `augmentedA M F_tilde G_tilde` (`Section 4.3`, lines 1884--1894). -/
theorem rankCorrectedAugOrig_eq_mul {n p_tilde p p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde] [Fintype p] [Fintype p_corr]
    [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (eP : p_tilde ≃ p ⊕ p_corr) :
    let eAug : n ⊕ p_tilde ≃ (n ⊕ p) ⊕ p_corr :=
      (Equiv.refl n |>.sumCongr eP).trans (Equiv.sumAssoc n p p_corr).symm
    rankCorrectedAugOrig M F_tilde G_tilde Z Y Z_perp Y_perp =
      (fromBlocks (1 : Matrix n n 𝕜) 0 0 ((fromCols Z Z_perp).reindex eP (.refl _))ᴴ
        |>.reindex (Equiv.sumAssoc n p p_corr).symm (Equiv.sumAssoc n p p_corr).symm) *
        (augmentedA M F_tilde G_tilde).reindex eAug eAug *
        (fromBlocks (1 : Matrix n n 𝕜) 0 0 ((fromCols Y Y_perp).reindex eP (.refl _))
        |>.reindex (Equiv.sumAssoc n p p_corr).symm (Equiv.sumAssoc n p p_corr).symm) := by
  dsimp only
  let eS : n ⊕ (p ⊕ p_corr) ≃ (n ⊕ p) ⊕ p_corr := (Equiv.sumAssoc n p p_corr).symm
  have hAug : (augmentedA M F_tilde G_tilde).reindex
      ((Equiv.refl n |>.sumCongr eP).trans (Equiv.sumAssoc n p p_corr).symm)
      ((Equiv.refl n |>.sumCongr eP).trans (Equiv.sumAssoc n p p_corr).symm) =
      (fromBlocks M (G_tilde.reindex (.refl n) eP) (F_tildeᴴ.reindex eP (.refl n)) 0).reindex
        eS eS := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> rfl
  have htop : G_tilde.reindex (.refl n) eP * (fromCols Y Y_perp).reindex eP (.refl _) =
      fromCols (G_tilde * Y) (G_tilde * Y_perp) := by
    rw [matrix_reindex_mul G_tilde (fromCols Y Y_perp) (.refl n) eP (.refl _),
      Matrix.mul_fromCols]
    ext i j
    rfl
  have hbot : ((fromCols Z Z_perp).reindex eP (.refl _))ᴴ * F_tildeᴴ.reindex eP (.refl n) =
      fromRows (F_tilde * Z)ᴴ (F_tilde * Z_perp)ᴴ := by
    have hc : ((fromCols Z Z_perp).reindex eP (.refl _))ᴴ =
        ((fromCols Z Z_perp)ᴴ).reindex (.refl _) eP := by
      ext i j
      rfl
    rw [hc, matrix_reindex_mul (fromCols Z Z_perp)ᴴ F_tildeᴴ (.refl _) eP (.refl n),
      fromCols_conjTranspose_eq, Matrix.fromRows_mul, ← Matrix.conjTranspose_mul,
      ← Matrix.conjTranspose_mul]
    ext i j
    rfl
  rw [hAug, matrix_reindex_mul _ _ eS eS eS, matrix_reindex_mul _ _ eS eS eS,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  rw [htop, hbot]
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> rfl

/-- Under invertible basis changes `[Z, Z_perp]` and `[Y, Y_perp]`, `\eqref{eq:AGEP-rank corrected}`
is invertible iff `augmentedA M F_tilde G_tilde` is invertible. -/
theorem isUnit_rankCorrectedAugOrig_iff {n p_tilde p p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde] [Fintype p] [Fintype p_corr]
    [DecidableEq n] [DecidableEq p_tilde] [DecidableEq p] [DecidableEq p_corr]
    [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (eP : p_tilde ≃ p ⊕ p_corr)
    (hZ : IsUnit ((fromCols Z Z_perp).reindex eP (.refl _)))
    (hY : IsUnit ((fromCols Y Y_perp).reindex eP (.refl _))) :
    IsUnit (rankCorrectedAugOrig M F_tilde G_tilde Z Y Z_perp Y_perp) ↔
      IsUnit (augmentedA M F_tilde G_tilde) := by
  classical
  rw [rankCorrectedAugOrig_eq_mul M F_tilde G_tilde Z Y Z_perp Y_perp eP]
  have hZ_conj : IsUnit ((fromCols Z Z_perp).reindex eP (.refl _))ᴴ := by
    rcases hZ with ⟨u, hu⟩
    refine ⟨⟨(u : Matrix _ _ 𝕜)ᴴ, (↑u⁻¹ : Matrix _ _ 𝕜)ᴴ, ?_, ?_⟩, by simp [hu]⟩
    · rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
    · rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  have hQZ : IsUnit (fromBlocks (1 : Matrix n n 𝕜) 0 0
      ((fromCols Z Z_perp).reindex eP (.refl _))ᴴ
      |>.reindex (Equiv.sumAssoc n p p_corr).symm (Equiv.sumAssoc n p p_corr).symm) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det,
      Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, hZ_conj⟩
  have hQY : IsUnit (fromBlocks (1 : Matrix n n 𝕜) 0 0
      ((fromCols Y Y_perp).reindex eP (.refl _))
      |>.reindex (Equiv.sumAssoc n p p_corr).symm (Equiv.sumAssoc n p p_corr).symm) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det,
      Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, hY⟩
  rw [isUnit_mul_right_iff hQY, isUnit_mul_left_iff hQZ, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]

/-- Block-lower triangularity and solve equivalence for `\eqref{eq:AGEP-rank corrected final}`. -/
theorem rankCorrectedAugMod_solve {n p_tilde p p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde] [Fintype p] [Fintype p_corr]
    [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp : Matrix p_tilde p_corr 𝕜)
    (x₁ : n → 𝕜) (x₂ : p → 𝕜) (y : p_corr → 𝕜) (f : n → 𝕜) :
    rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp *ᵥ
        Sum.elim (Sum.elim x₁ x₂) y = Sum.elim (Sum.elim f 0) 0 ↔
      augmentedA M (rankCorrectedF F_tilde Z) (rankCorrectedG G_tilde Y) *ᵥ Sum.elim x₁ x₂ =
          Sum.elim f 0 ∧
        y = -((F_tilde * Z_perp)ᴴ *ᵥ x₁) := by
  have hmul : rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp *ᵥ
      Sum.elim (Sum.elim x₁ x₂) y =
      Sum.elim
        (augmentedA M (rankCorrectedF F_tilde Z) (rankCorrectedG G_tilde Y) *ᵥ Sum.elim x₁ x₂)
        ((F_tilde * Z_perp)ᴴ *ᵥ x₁ + y) := by
    ext i
    rcases i with (i | i) | i <;>
      simp [rankCorrectedAugMod_def, augmentedA_def, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.one_apply]
  rw [hmul]
  constructor
  · intro heq
    refine ⟨funext fun i ↦ congr_fun heq (Sum.inl i), ?_⟩
    have hbot : (F_tilde * Z_perp)ᴴ *ᵥ x₁ + y = 0 :=
      funext fun i ↦ congr_fun heq (Sum.inr i)
    exact eq_neg_of_add_eq_zero_right hbot
  · rintro ⟨h1, rfl⟩
    ext i
    rcases i with i | i
    · exact congr_fun h1 i
    · simp

/-- `\eqref{eq:AGEP-rank corrected final}` is invertible iff the rank-corrected augmented matrix
`augmentedA M F G` is invertible. -/
theorem isUnit_rankCorrectedAugMod_iff {n p_tilde p p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde] [Fintype p] [Fintype p_corr]
    [DecidableEq n] [DecidableEq p] [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp : Matrix p_tilde p_corr 𝕜) :
    IsUnit (rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp) ↔
      IsUnit (augmentedA M (rankCorrectedF F_tilde Z) (rankCorrectedG G_tilde Y)) := by
  rw [rankCorrectedAugMod_def, Matrix.isUnit_fromBlocks_zero₁₂, and_iff_left isUnit_one]

/-- Outer-product factorization of the rank-`(k - k̃)` perturbation between
`\eqref{eq:AGEP-rank corrected final}` and `\eqref{eq:AGEP-rank corrected}` (`Section 4.3`,
line 1905). -/
def rankCorrectedPertU {n p_tilde p p_corr 𝕜 : Type*}
    [Fintype p_tilde] [DecidableEq p_corr] [CommRing 𝕜]
    (G_tilde : Matrix n p_tilde 𝕜) (Y_perp : Matrix p_tilde p_corr 𝕜) :
    Matrix ((n ⊕ p) ⊕ p_corr) p_corr 𝕜 :=
  fromRows (fromRows (G_tilde * Y_perp) 0) (-1)

/-- Second factor `V` of the rank-`(k - k̃)` perturbation between
`\eqref{eq:AGEP-rank corrected final}` and `\eqref{eq:AGEP-rank corrected}`. -/
def rankCorrectedPertV {n p p_corr 𝕜 : Type*} [DecidableEq p_corr] [CommRing 𝕜] :
    Matrix p_corr ((n ⊕ p) ⊕ p_corr) 𝕜 :=
  fromCols (0 : Matrix p_corr (n ⊕ p) 𝕜) (1 : Matrix p_corr p_corr 𝕜)

/-- Exact rank-`p_corr` outer-product identity:
`rankCorrectedAugMod = rankCorrectedAugOrig + (-rankCorrectedPertU) * rankCorrectedPertV`. -/
theorem rankCorrectedAugMod_eq_orig_add_mul {n p_tilde p p_corr 𝕜 : Type*}
    [Fintype p_tilde] [Fintype p_corr]
    [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜) :
    rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp =
      rankCorrectedAugOrig M F_tilde G_tilde Z Y Z_perp Y_perp +
        (-rankCorrectedPertU G_tilde Y_perp) * rankCorrectedPertV := by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [rankCorrectedAugMod_def, rankCorrectedAugOrig_def, rankCorrectedPertU,
      rankCorrectedPertV, Matrix.mul_apply, Matrix.one_apply]

/-- Rank bound `(rankCorrectedAugMod - rankCorrectedAugOrig).rank ≤ k - k̃` (`Section 4.3`,
line 1905). -/
theorem rankCorrectedAugMod_sub_orig_rank_le {n p_tilde p p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde] [Fintype p] [Fintype p_corr]
    [DecidableEq p_corr] [Field 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜) :
    (rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp -
        rankCorrectedAugOrig M F_tilde G_tilde Z Y Z_perp Y_perp).rank ≤
      Fintype.card p_corr := by
  rw [rankCorrectedAugMod_eq_orig_add_mul, add_sub_cancel_left]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

/-- Sherman--Morrison--Woodbury formula expressing `(rankCorrectedAugMod)⁻¹` as a low-rank
update of `(rankCorrectedAugOrig)⁻¹` (`Section 4.3`, line 1905). -/
theorem rankCorrectedAugMod_inv_woodbury {n p_tilde p p_corr 𝕜 : Type*}
    [Fintype n] [Fintype p_tilde] [Fintype p] [Fintype p_corr]
    [DecidableEq n] [DecidableEq p] [DecidableEq p_corr] [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (F_tilde G_tilde : Matrix n p_tilde 𝕜)
    (Z Y : Matrix p_tilde p 𝕜) (Z_perp Y_perp : Matrix p_tilde p_corr 𝕜)
    (hOrig : IsUnit (rankCorrectedAugOrig M F_tilde G_tilde Z Y Z_perp Y_perp))
    (hMod : IsUnit (rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp)) :
    let K_0 := rankCorrectedAugOrig M F_tilde G_tilde Z Y Z_perp Y_perp
    let U := -rankCorrectedPertU (n := n) (p := p) G_tilde Y_perp
    let V : Matrix p_corr ((n ⊕ p) ⊕ p_corr) 𝕜 := rankCorrectedPertV
    (rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp)⁻¹ =
      K_0⁻¹ - K_0⁻¹ * U * ((1 : Matrix p_corr p_corr 𝕜) + V * K_0⁻¹ * U)⁻¹ * V * K_0⁻¹ := by
  dsimp only
  set K_0 := rankCorrectedAugOrig M F_tilde G_tilde Z Y Z_perp Y_perp
  set U := -rankCorrectedPertU (n := n) (p := p) G_tilde Y_perp
  set V : Matrix p_corr ((n ⊕ p) ⊕ p_corr) 𝕜 := rankCorrectedPertV
  have heq : rankCorrectedAugMod M F_tilde G_tilde Z Y Z_perp = K_0 + U * V :=
    rankCorrectedAugMod_eq_orig_add_mul M F_tilde G_tilde Z Y Z_perp Y_perp
  rw [heq]
  exact Matrix.woodbury_inv_add_mul_of_isUnit hOrig (heq ▸ hMod)

end AugmentedRankCorrection

end RankCorrection

end Papers.arxiv_2411_02895

