module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov, Sh. B. Redjepov, J. B.
   Usmonov, "2D Moore CA with new boundary conditions and its reversibility", arXiv:2406.06195,
   https://arxiv.org/abs/2406.06195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.Composition
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block-Tridiagonal Rank Reduction via Schur Elimination

This module formalizes the block-tridiagonal Schur elimination rank-reduction lemmas from Section 5
of Omirov–Redjepov–Usmonov (`arXiv:2406.06195`, `Aritcle.tex`),
including the generalization to varying invertible subdiagonal blocks needed for rotated boundary
rule matrices.

## Main declarations

* `Papers.arxiv_2406_06195.upperSuperBlock`,
  `Papers.arxiv_2406_06195.upperSuperBlockTridiag`:
  `m × m` block-tridiagonal matrix with descending diagonal `A (m - 1 - r)`, descending
  subdiagonal `B (m - 1 - r)`, and constant superdiagonal `X`.
* `Papers.arxiv_2406_06195.lowerSubBlock`,
  `Papers.arxiv_2406_06195.lowerSubBlockTridiag`:
  `m × m` block-tridiagonal matrix with ascending diagonal `A r`, superdiagonal `B r`, and
  varying subdiagonal `X c`.
* `Papers.arxiv_2406_06195.schurElimSeq`:
  the three-term Schur elimination sequence `P_0, P_1, P_2, ...` (`0`-indexed).
* `Papers.arxiv_2406_06195.rank_lowerSubBlockTridiag`,
  `Papers.arxiv_2406_06195.rank_lowerSubBlockTridiag_const`,
  `Papers.arxiv_2406_06195.rank_upperSuperBlockTridiag`:
  rank reduction `(m - 1) * n + (P (m - 1)).rank`, together with full-rank, unit, and
  nonzero-determinant equivalences.

## Source correspondence

* Lemma 5.1, equation (5.1): `upperSuperBlockTridiag`, `schurElimSeq`,
  `rank_upperSuperBlockTridiag`.
* Remark 5.2, equation (5.2): `lowerSubBlockTridiag`, `rank_lowerSubBlockTridiag_const`.
* Varying-subdiagonal generalization (for Theorem 3.3 / equation (3.10)):
  `rank_lowerSubBlockTridiag`.
-/

public section

namespace Papers.arxiv_2406_06195

/-! ### 1. General block-tridiagonal matrix constructors -/

section BlockTridiagDefs

/-- The `(r, c)` block of an `m × m` block-tridiagonal matrix with descending diagonal
`A (m - 1 - r)`, descending subdiagonal `B (m - 1 - r)`, and constant superdiagonal `X`. -/
def upperSuperBlock {R : Type*} [Zero R] (m n : ℕ)
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (r c : Fin m) : Matrix (Fin n) (Fin n) R :=
  if r.1 = c.1 then A (m - 1 - r.1)
  else if c.1 = r.1 + 1 then X
  else if r.1 = c.1 + 1 then B (m - 1 - r.1)
  else 0

/-- Definitional unfolding of `upperSuperBlock`. -/
theorem upperSuperBlock_def {R : Type*} [Zero R] (m n : ℕ)
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    upperSuperBlock m n A B X = fun r c : Fin m ↦
      if r.1 = c.1 then A (m - 1 - r.1)
      else if c.1 = r.1 + 1 then X
      else if r.1 = c.1 + 1 then B (m - 1 - r.1)
      else 0 := by
  rfl

/-- Evaluation of `upperSuperBlock` at block coordinates `(r, c)`. -/
@[simp]
theorem upperSuperBlock_apply {R : Type*} [Zero R] (m n : ℕ)
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) (r c : Fin m) :
    upperSuperBlock m n A B X r c =
      if r.1 = c.1 then A (m - 1 - r.1)
      else if c.1 = r.1 + 1 then X
      else if r.1 = c.1 + 1 then B (m - 1 - r.1)
      else 0 := by
  rfl

/-- Flattened `(m * n) × (m * n)` block-tridiagonal matrix corresponding to `upperSuperBlock`,
ordered via `finProdFinEquiv`. -/
def upperSuperBlockTridiag {R : Type*} [Zero R] (m n : ℕ)
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R
    (Matrix.of (upperSuperBlock m n A B X))).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional unfolding of `upperSuperBlockTridiag`. -/
theorem upperSuperBlockTridiag_def {R : Type*} [Zero R] (m n : ℕ)
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    upperSuperBlockTridiag m n A B X =
      (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R
        (Matrix.of (upperSuperBlock m n A B X))).reindex finProdFinEquiv finProdFinEquiv := by
  rfl

/-- Entrywise evaluation of `upperSuperBlockTridiag`. -/
@[simp]
theorem upperSuperBlockTridiag_apply {R : Type*} [Zero R] (m n : ℕ)
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (i j : Fin (m * n)) :
    upperSuperBlockTridiag m n A B X i j =
      upperSuperBlock m n A B X i.divNat j.divNat i.modNat j.modNat := by
  rfl

/-- Block-coordinate evaluation of `upperSuperBlockTridiag` via `finProdFinEquiv`. -/
theorem upperSuperBlockTridiag_apply_finProdFinEquiv {R : Type*} [Zero R] (m n : ℕ)
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (bi bj : Fin m) (ri rj : Fin n) :
    upperSuperBlockTridiag m n A B X (finProdFinEquiv (bi, ri)) (finProdFinEquiv (bj, rj)) =
      upperSuperBlock m n A B X bi bj ri rj := by
  simp [upperSuperBlockTridiag, Matrix.reindex_apply]

/-- The `(r, c)` block of an `m × m` block-tridiagonal matrix with ascending diagonal `A r`,
superdiagonal `B r`, and subdiagonal `X c`. -/
def lowerSubBlock {R : Type*} [Zero R] (n : ℕ)
    (A B X : ℕ → Matrix (Fin n) (Fin n) R) (r c : ℕ) : Matrix (Fin n) (Fin n) R :=
  if r = c then A r
  else if c = r + 1 then B r
  else if r = c + 1 then X c
  else 0

/-- Definitional unfolding of `lowerSubBlock`. -/
theorem lowerSubBlock_def {R : Type*} [Zero R] (n : ℕ)
    (A B X : ℕ → Matrix (Fin n) (Fin n) R) :
    lowerSubBlock n A B X = fun r c : ℕ ↦
      if r = c then A r
      else if c = r + 1 then B r
      else if r = c + 1 then X c
      else 0 := by
  rfl

/-- Evaluation of `lowerSubBlock` at block indices `(r, c)`. -/
@[simp]
theorem lowerSubBlock_apply {R : Type*} [Zero R] (n : ℕ)
    (A B X : ℕ → Matrix (Fin n) (Fin n) R) (r c : ℕ) :
    lowerSubBlock n A B X r c =
      if r = c then A r
      else if c = r + 1 then B r
      else if r = c + 1 then X c
      else 0 := by
  rfl

/-- Off-tridiagonal entries of `lowerSubBlock` vanish. -/
theorem lowerSubBlock_eq_zero {R : Type*} [Zero R] (n : ℕ)
    (A B X : ℕ → Matrix (Fin n) (Fin n) R) {r c : ℕ}
    (h1 : r ≠ c) (h2 : c ≠ r + 1) (h3 : r ≠ c + 1) :
    lowerSubBlock n A B X r c = 0 := by
  rw [lowerSubBlock_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3]

/-- Flattened `(m * n) × (m * n)` block-tridiagonal matrix corresponding to `lowerSubBlock`,
ordered via `finProdFinEquiv`. -/
def lowerSubBlockTridiag {R : Type*} [Zero R] (m n : ℕ)
    (A B X : ℕ → Matrix (Fin n) (Fin n) R) : Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R
    (Matrix.of fun r c : Fin m ↦ lowerSubBlock n A B X r.1 c.1)).reindex
    finProdFinEquiv finProdFinEquiv

/-- Definitional unfolding of `lowerSubBlockTridiag`. -/
theorem lowerSubBlockTridiag_def {R : Type*} [Zero R] (m n : ℕ)
    (A B X : ℕ → Matrix (Fin n) (Fin n) R) :
    lowerSubBlockTridiag m n A B X =
      (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R
        (Matrix.of fun r c : Fin m ↦ lowerSubBlock n A B X r.1 c.1)).reindex
        finProdFinEquiv finProdFinEquiv := by
  rfl

/-- Entrywise evaluation of `lowerSubBlockTridiag`. -/
@[simp]
theorem lowerSubBlockTridiag_apply {R : Type*} [Zero R] (m n : ℕ)
    (A B X : ℕ → Matrix (Fin n) (Fin n) R) (i j : Fin (m * n)) :
    lowerSubBlockTridiag m n A B X i j =
      lowerSubBlock n A B X i.divNat.1 j.divNat.1 i.modNat j.modNat := by
  rfl

/-- Block-coordinate evaluation of `lowerSubBlockTridiag` via `finProdFinEquiv`. -/
theorem lowerSubBlockTridiag_apply_finProdFinEquiv {R : Type*} [Zero R] (m n : ℕ)
    (A B X : ℕ → Matrix (Fin n) (Fin n) R) (bi bj : Fin m) (ri rj : Fin n) :
    lowerSubBlockTridiag m n A B X (finProdFinEquiv (bi, ri)) (finProdFinEquiv (bj, rj)) =
      lowerSubBlock n A B X bi.1 bj.1 ri rj := by
  simp [lowerSubBlockTridiag, Matrix.reindex_apply]

end BlockTridiagDefs

/-! ### 2. Schur elimination recurrence -/

section SchurElimSeq

/-- Three-term Schur elimination sequence `P_0, P_1, P_2, ...` (`0`-indexed) produced by
successive block-row eliminations with subdiagonal inverses `Xinv k`: `P 0 = A 0`,
`P 1 = B 0 - A 0 * Xinv 0 * A 1`, and
`P (k + 2) = -(P k) * Xinv k * B (k + 1) - P (k + 1) * Xinv (k + 1) * A (k + 2)`. -/
def schurElimSeq {R : Type*} [Ring R] {n : ℕ}
    (A B Xinv : ℕ → Matrix (Fin n) (Fin n) R) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => A 0
  | 1 => B 0 - A 0 * Xinv 0 * A 1
  | k + 2 =>
    -(schurElimSeq A B Xinv k) * Xinv k * B (k + 1) -
      schurElimSeq A B Xinv (k + 1) * Xinv (k + 1) * A (k + 2)

/-- Base value `schurElimSeq A B Xinv 0 = A 0`. -/
@[simp]
theorem schurElimSeq_zero {R : Type*} [Ring R] {n : ℕ}
    (A B Xinv : ℕ → Matrix (Fin n) (Fin n) R) :
    schurElimSeq A B Xinv 0 = A 0 := by
  rfl

/-- Second term `schurElimSeq A B Xinv 1 = B 0 - A 0 * Xinv 0 * A 1`. -/
@[simp]
theorem schurElimSeq_one {R : Type*} [Ring R] {n : ℕ}
    (A B Xinv : ℕ → Matrix (Fin n) (Fin n) R) :
    schurElimSeq A B Xinv 1 = B 0 - A 0 * Xinv 0 * A 1 := by
  rfl

/-- Recursive step `schurElimSeq A B Xinv (k + 2)`. -/
@[simp]
theorem schurElimSeq_add_two {R : Type*} [Ring R] {n : ℕ}
    (A B Xinv : ℕ → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    schurElimSeq A B Xinv (k + 2) =
      -(schurElimSeq A B Xinv k) * Xinv k * B (k + 1) -
        schurElimSeq A B Xinv (k + 1) * Xinv (k + 1) * A (k + 2) := by
  rfl

/-- Recurrence equation for `schurElimSeq` at any index `k ≥ 2`. -/
theorem schurElimSeq_eq_of_two_le {R : Type*} [Ring R] {n : ℕ}
    (A B Xinv : ℕ → Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : 2 ≤ k) :
    schurElimSeq A B Xinv k =
      -(schurElimSeq A B Xinv (k - 2)) * Xinv (k - 2) * B (k - 1) -
        schurElimSeq A B Xinv (k - 1) * Xinv (k - 1) * A k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

end SchurElimSeq

/-! ### 3. Block-row elimination and reindexing helpers -/

section ElimHelpers

private def flattenBlocks {R : Type*} (m n : ℕ)
    (B : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R)) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R B).reindex
    finProdFinEquiv finProdFinEquiv

private theorem flattenBlocks_one {R : Type*} [Zero R] [One R] (m n : ℕ) :
    flattenBlocks m n (1 : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R)) = 1 := by
  rw [flattenBlocks, Matrix.comp_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.reindex_apply]
  · have hne : ¬(i.divNat = j.divNat ∧ i.modNat = j.modNat) :=
      fun ⟨h1, h2⟩ ↦ hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
    simp [Matrix.reindex_apply, hij, hne]

private theorem flattenBlocks_mul {R : Type*} [AddCommMonoid R] [Mul R] (m n : ℕ)
    (A B : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R)) :
    flattenBlocks m n (A * B) = flattenBlocks m n A * flattenBlocks m n B := by
  rw [flattenBlocks, flattenBlocks, flattenBlocks]
  have hcomp :
      Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R (A * B) =
        Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R A *
          Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R B :=
    (Matrix.compRingEquiv (Fin m) (Fin n) R).map_mul A B
  rw [hcomp]
  exact (Matrix.submatrix_mul_equiv
    (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R A)
    (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R B)
    finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm).symm

private def elimBlock {R : Type*} [Ring R] (m n : ℕ)
    (A B Xinv : ℕ → Matrix (Fin n) (Fin n) R) (r c : Fin m) :
    Matrix (Fin n) (Fin n) R :=
  if r = c then 1
  else if r.1 = 0 ∧ 0 < c.1 then
    -(schurElimSeq A B Xinv (c.1 - 1)) * Xinv (c.1 - 1)
  else 0

private def elimBlockInv {R : Type*} [Ring R] (m n : ℕ)
    (A B Xinv : ℕ → Matrix (Fin n) (Fin n) R) (r c : Fin m) :
    Matrix (Fin n) (Fin n) R :=
  if r = c then 1
  else if r.1 = 0 ∧ 0 < c.1 then
    schurElimSeq A B Xinv (c.1 - 1) * Xinv (c.1 - 1)
  else 0

private lemma elimBlock_mul_elimBlockInv {R : Type*} [Ring R] (m n : ℕ)
    (A B Xinv : ℕ → Matrix (Fin n) (Fin n) R) :
    Matrix.of (elimBlock m n A B Xinv) * Matrix.of (elimBlockInv m n A B Xinv) = 1 := by
  ext r c ri rj
  change (∑ k : Fin m, elimBlock m n A B Xinv r k * elimBlockInv m n A B Xinv k c) ri rj =
    (1 : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R)) r c ri rj
  have hsum :
      ∑ k : Fin m, elimBlock m n A B Xinv r k * elimBlockInv m n A B Xinv k c =
        (1 : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R)) r c := by
    by_cases hr0 : r.1 = 0
    · by_cases hc0 : c.1 = 0
      · have hrc : r = c := Fin.ext (hr0.trans hc0.symm)
        subst hrc
        rw [Finset.sum_eq_single r]
        · simp [elimBlock, elimBlockInv]
        · intro k _ hkr
          have hk0 : k.1 ≠ 0 := fun h ↦ hkr (Fin.ext (h.trans hr0.symm))
          simp [elimBlockInv, hkr, hk0]
        · intro hr_mem
          exact False.elim (hr_mem (Finset.mem_univ r))
      · have hrc : r ≠ c := fun h ↦ hc0 (h ▸ hr0)
        have hcpos : 0 < c.1 := Nat.pos_of_ne_zero hc0
        have hsub :
            ∑ k : Fin m, elimBlock m n A B Xinv r k * elimBlockInv m n A B Xinv k c =
              ∑ k ∈ ({r, c} : Finset (Fin m)),
                elimBlock m n A B Xinv r k * elimBlockInv m n A B Xinv k c := by
          refine (Finset.sum_subset (Finset.subset_univ {r, c}) ?_).symm
          intro k _ hknot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
          have hk0 : k.1 ≠ 0 := fun h ↦ hknot.1 (Fin.ext (h.trans hr0.symm))
          simp [elimBlockInv, hknot.2, hk0]
        rw [hsub, Finset.sum_pair hrc]
        simp [elimBlock, elimBlockInv, hr0, hcpos, hrc]
    · rw [Finset.sum_eq_single r]
      · simp [elimBlock, elimBlockInv, hr0, Matrix.one_apply]
      · intro k _ hkr
        simp [elimBlock, hkr.symm, hr0]
      · intro hr_mem
        exact False.elim (hr_mem (Finset.mem_univ r))
  rw [hsum]

private lemma elimBlock_mul_lowerSubBlock_row_pos {K : Type*} [Field K] {m n : ℕ}
    (A B X : ℕ → Matrix (Fin n) (Fin n) K) {r c : Fin m} (hr : 0 < r.1) :
    (Matrix.of (elimBlock m n A B (fun k ↦ (X k)⁻¹)) *
        Matrix.of (fun i j : Fin m ↦ lowerSubBlock n A B X i.1 j.1)) r c =
      lowerSubBlock n A B X r.1 c.1 := by
  change ∑ k : Fin m, elimBlock m n A B (fun k ↦ (X k)⁻¹) r k *
      lowerSubBlock n A B X k.1 c.1 = lowerSubBlock n A B X r.1 c.1
  rw [Finset.sum_eq_single r]
  · simp [elimBlock]
  · intro k _ hkr
    simp [elimBlock, hkr.symm, hr.ne']
  · intro hr_mem
    exact False.elim (hr_mem (Finset.mem_univ r))

private lemma elimBlock_mul_lowerSubBlock_row_zero {K : Type*} [Field K] {m n : ℕ}
    (hm : 2 ≤ m) (A B X : ℕ → Matrix (Fin n) (Fin n) K)
    (hX : ∀ k, k + 1 < m → IsUnit (X k)) {r c : Fin m} (hr : r.1 = 0) :
    (Matrix.of (elimBlock m n A B (fun k ↦ (X k)⁻¹)) *
        Matrix.of (fun i j : Fin m ↦ lowerSubBlock n A B X i.1 j.1)) r c =
      if c.1 + 1 < m then 0 else schurElimSeq A B (fun k ↦ (X k)⁻¹) (m - 1) := by
  let Xinv : ℕ → Matrix (Fin n) (Fin n) K := fun k ↦ (X k)⁻¹
  let P : ℕ → Matrix (Fin n) (Fin n) K := schurElimSeq A B Xinv
  have hinv_mul (k : ℕ) (hk : k + 1 < m) : Xinv k * X k = 1 :=
    Matrix.nonsing_inv_mul (X k) ((Matrix.isUnit_iff_isUnit_det (X k)).mp (hX k hk))
  change ∑ k : Fin m, elimBlock m n A B Xinv r k * lowerSubBlock n A B X k.1 c.1 =
    if c.1 + 1 < m then 0 else P (m - 1)
  have h0m : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_two hm
  have h1m : 1 < m := Nat.lt_of_lt_of_le Nat.one_lt_two hm
  have hL_pos (t : ℕ) (ht : t + 1 < m) :
      elimBlock m n A B Xinv ⟨0, h0m⟩ ⟨t + 1, ht⟩ = -(P t) * Xinv t := by
    simp [elimBlock, Fin.ext_iff, P]
  have hr_eq : r = ⟨0, h0m⟩ := Fin.ext hr
  subst hr_eq
  by_cases hc0 : c.1 = 0
  · have hcm : c.1 + 1 < m := by omega
    rw [ite_eq_left_iff.mpr fun nh ↦ absurd hcm nh]
    have hc_eq : c = ⟨0, h0m⟩ := Fin.ext hc0
    subst hc_eq
    let k₀ : Fin m := ⟨0, h0m⟩
    let k₁ : Fin m := ⟨1, h1m⟩
    have h01 : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
    have hsub :
        ∑ k : Fin m, elimBlock m n A B Xinv k₀ k * lowerSubBlock n A B X k.1 k₀.1 =
          ∑ k ∈ ({k₀, k₁} : Finset (Fin m)),
            elimBlock m n A B Xinv k₀ k * lowerSubBlock n A B X k.1 k₀.1 := by
      refine (Finset.sum_subset (Finset.subset_univ {k₀, k₁}) ?_).symm
      intro k _ hknot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
      have hk0 : k.1 ≠ 0 := fun h ↦ hknot.1 (Fin.ext h)
      have hk1 : k.1 ≠ 1 := fun h ↦ hknot.2 (Fin.ext h)
      have hzero : lowerSubBlock n A B X k.1 k₀.1 = 0 := by
        dsimp only [k₀]
        exact lowerSubBlock_eq_zero n A B X hk0 (by omega) hk1
      rw [hzero, mul_zero]
    rw [hsub, Finset.sum_pair h01]
    have hX0 : Xinv 0 * X 0 = 1 := hinv_mul 0 (by omega)
    simp [k₀, k₁, elimBlock, lowerSubBlock, Fin.ext_iff, Matrix.mul_assoc, hX0]
  · by_cases hc1 : c.1 = 1
    · have hc_eq : c = ⟨1, h1m⟩ := Fin.ext hc1
      subst hc_eq
      let k₀ : Fin m := ⟨0, h0m⟩
      let k₁ : Fin m := ⟨1, h1m⟩
      have h01 : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
      by_cases hm2 : m = 2
      · subst hm2
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
        have huniv : ({k₀, k₁} : Finset (Fin 2)) = Finset.univ := by
          ext k
          fin_cases k <;> simp [k₀, k₁]
        rw [← huniv, Finset.sum_pair h01]
        simp [k₀, k₁, elimBlock, lowerSubBlock, P, sub_eq_add_neg]
      · have hcm : 1 + 1 < m := by omega
        rw [ite_eq_left_iff.mpr fun nh ↦ absurd hcm nh]
        let k₂ : Fin m := ⟨2, hcm⟩
        have h02 : k₀ ≠ k₂ := by simp [k₀, k₂, Fin.ext_iff]
        have h12 : k₁ ≠ k₂ := by simp [k₁, k₂, Fin.ext_iff]
        have hsub :
            ∑ k : Fin m, elimBlock m n A B Xinv k₀ k * lowerSubBlock n A B X k.1 k₁.1 =
              ∑ k ∈ ({k₀, k₁, k₂} : Finset (Fin m)),
                elimBlock m n A B Xinv k₀ k * lowerSubBlock n A B X k.1 k₁.1 := by
          refine (Finset.sum_subset (Finset.subset_univ {k₀, k₁, k₂}) ?_).symm
          intro k _ hknot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
          have hk0 : k.1 ≠ 0 := fun h ↦ hknot.1 (Fin.ext h)
          have hk1 : k.1 ≠ 1 := fun h ↦ hknot.2.1 (Fin.ext h)
          have hk2 : k.1 ≠ 2 := fun h ↦ hknot.2.2 (Fin.ext h)
          have hzero : lowerSubBlock n A B X k.1 k₁.1 = 0 := by
            dsimp only [k₁]
            exact lowerSubBlock_eq_zero n A B X hk1 (by omega) (by omega)
          rw [hzero, mul_zero]
        rw [hsub, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
        have hX1 : Xinv 1 * X 1 = 1 := hinv_mul 1 (by omega)
        have hL0 : elimBlock m n A B Xinv k₀ k₀ = 1 := by simp [elimBlock]
        have hL1 : elimBlock m n A B Xinv k₀ k₁ = -(P 0) * Xinv 0 := hL_pos 0 h1m
        have hL2 : elimBlock m n A B Xinv k₀ k₂ = -(P 1) * Xinv 1 := hL_pos 1 hcm
        have hT0 : lowerSubBlock n A B X k₀.1 k₁.1 = B 0 := by
          simp [lowerSubBlock, k₀, k₁]
        have hT1 : lowerSubBlock n A B X k₁.1 k₁.1 = A 1 := by
          simp [lowerSubBlock, k₁]
        have hT2 : lowerSubBlock n A B X k₂.1 k₁.1 = X 1 := by
          simp [lowerSubBlock, k₁, k₂]
        rw [hL0, hL1, hL2, hT0, hT1, hT2, one_mul, Matrix.mul_assoc (-(P 1)), hX1, Matrix.mul_one]
        simp only [P, schurElimSeq_zero, schurElimSeq_one, Matrix.neg_mul]
        abel
    · have hc2 : 2 ≤ c.1 := by omega
      let j : ℕ := c.1 - 2
      have hcj : c.1 = j + 2 := by omega
      let k₁ : Fin m := ⟨j + 1, by omega⟩
      let k₂ : Fin m := ⟨j + 2, by omega⟩
      have h12 : k₁ ≠ k₂ := by simp [k₁, k₂, Fin.ext_iff]
      have hL1 : elimBlock m n A B Xinv ⟨0, h0m⟩ k₁ = -(P j) * Xinv j := hL_pos j (by omega)
      have hL2 : elimBlock m n A B Xinv ⟨0, h0m⟩ k₂ = -(P (j + 1)) * Xinv (j + 1) :=
        hL_pos (j + 1) (by omega)
      have hT1 : lowerSubBlock n A B X k₁.1 c.1 = B (j + 1) := by
        simp [lowerSubBlock, k₁, hcj]
      have hT2 : lowerSubBlock n A B X k₂.1 c.1 = A (j + 2) := by
        simp [lowerSubBlock, k₂, hcj]
      by_cases hcm : c.1 + 1 < m
      · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hcm nh]
        let k₃ : Fin m := ⟨j + 3, by omega⟩
        have h13 : k₁ ≠ k₃ := by simp [k₁, k₃, Fin.ext_iff]
        have h23 : k₂ ≠ k₃ := by simp [k₂, k₃, Fin.ext_iff]
        have hL3 : elimBlock m n A B Xinv ⟨0, h0m⟩ k₃ = -(P (j + 2)) * Xinv (j + 2) :=
          hL_pos (j + 2) (by omega)
        have hT3 : lowerSubBlock n A B X k₃.1 c.1 = X (j + 2) := by
          simp [lowerSubBlock, k₃, hcj]
        have hsub :
            ∑ k : Fin m, elimBlock m n A B Xinv ⟨0, h0m⟩ k *
                lowerSubBlock n A B X k.1 c.1 =
              ∑ k ∈ ({k₁, k₂, k₃} : Finset (Fin m)),
                elimBlock m n A B Xinv ⟨0, h0m⟩ k * lowerSubBlock n A B X k.1 c.1 := by
          refine (Finset.sum_subset (Finset.subset_univ {k₁, k₂, k₃}) ?_).symm
          intro k _ hknot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
          have hk1 : k.1 ≠ j + 1 := fun h ↦ hknot.1 (Fin.ext h)
          have hk2 : k.1 ≠ j + 2 := fun h ↦ hknot.2.1 (Fin.ext h)
          have hk3 : k.1 ≠ j + 3 := fun h ↦ hknot.2.2 (Fin.ext h)
          have hzero : lowerSubBlock n A B X k.1 c.1 = 0 :=
            lowerSubBlock_eq_zero n A B X (by omega) (by omega) (by omega)
          rw [hzero, mul_zero]
        rw [hsub, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
          hL1, hL2, hL3, hT1, hT2, hT3]
        have hXj2 : Xinv (j + 2) * X (j + 2) = 1 := hinv_mul (j + 2) (by omega)
        rw [Matrix.mul_assoc (-(P (j + 2))), hXj2, Matrix.mul_one]
        simp only [P, schurElimSeq_add_two, Matrix.neg_mul]
        abel
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcm]
        have hcm_eq : m - 1 = j + 2 := by omega
        have hsub :
            ∑ k : Fin m, elimBlock m n A B Xinv ⟨0, h0m⟩ k *
                lowerSubBlock n A B X k.1 c.1 =
              ∑ k ∈ ({k₁, k₂} : Finset (Fin m)),
                elimBlock m n A B Xinv ⟨0, h0m⟩ k * lowerSubBlock n A B X k.1 c.1 := by
          refine (Finset.sum_subset (Finset.subset_univ {k₁, k₂}) ?_).symm
          intro k _ hknot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
          have hk1 : k.1 ≠ j + 1 := fun h ↦ hknot.1 (Fin.ext h)
          have hk2 : k.1 ≠ j + 2 := fun h ↦ hknot.2 (Fin.ext h)
          have hkm : k.1 < m := k.2
          have hzero : lowerSubBlock n A B X k.1 c.1 = 0 :=
            lowerSubBlock_eq_zero n A B X (by omega) (by omega) (by omega)
          rw [hzero, mul_zero]
        rw [hsub, Finset.sum_pair h12, hL1, hL2, hT1, hT2, hcm_eq]
        simp only [P, schurElimSeq_add_two, Matrix.neg_mul]
        abel

private def shiftRowEquiv (m : ℕ) (hm : 2 ≤ m) : Fin (m - 1) ⊕ Fin 1 ≃ Fin m where
  toFun := Sum.elim (fun r ↦ ⟨r.1 + 1, by omega⟩) (fun _ ↦ ⟨0, by omega⟩)
  invFun r := if h : r.1 = 0 then Sum.inr 0 else Sum.inl ⟨r.1 - 1, by omega⟩
  left_inv x := by
    rcases x with r | z
    · simp
    · fin_cases z; simp
  right_inv r := by
    by_cases h : r.1 = 0
    · simp [h, Fin.ext_iff]
    · simp [h, Fin.ext_iff]; omega

private def splitLastEquiv (m : ℕ) (hm : 2 ≤ m) : Fin (m - 1) ⊕ Fin 1 ≃ Fin m where
  toFun := Sum.elim (fun c ↦ ⟨c.1, by omega⟩) (fun _ ↦ ⟨m - 1, by omega⟩)
  invFun c := if h : c.1 + 1 < m then Sum.inl ⟨c.1, by omega⟩ else Sum.inr 0
  left_inv x := by
    rcases x with c | z
    · simp [show c.1 + 1 < m by omega]
    · fin_cases z; simp [show ¬(m - 1 + 1 < m) by omega]
  right_inv c := by
    by_cases h : c.1 + 1 < m
    · simp [h]
    · simp [h, Fin.ext_iff]; omega

private def splitProdEquiv {m : ℕ} (e : Fin (m - 1) ⊕ Fin 1 ≃ Fin m) (n : ℕ) :
    (Fin (m - 1) × Fin n) ⊕ Fin n ≃ Fin (m * n) :=
  ((Equiv.refl (Fin (m - 1) × Fin n)).sumCongr (Equiv.uniqueProd (Fin n) (Fin 1)).symm).trans
    ((Equiv.sumProdDistrib (Fin (m - 1)) (Fin 1) (Fin n)).symm.trans
      ((Equiv.prodCongr e (Equiv.refl (Fin n))).trans finProdFinEquiv))

private def revBlockEquiv (m n : ℕ) : Fin (m * n) ≃ Fin (m * n) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
      (Equiv.refl (Fin n))).trans finProdFinEquiv)

private lemma upperSuperBlockTridiag_submatrix_rev {R : Type*} [Zero R] (m n : ℕ)
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (upperSuperBlockTridiag m n A B X).submatrix (revBlockEquiv m n) (revBlockEquiv m n) =
      lowerSubBlockTridiag m n A B (fun _ ↦ X) := by
  ext i j
  obtain ⟨⟨r, ri⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, ci⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.submatrix_apply, revBlockEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk,
    Equiv.refl_apply, upperSuperBlockTridiag_apply_finProdFinEquiv,
    lowerSubBlockTridiag_apply_finProdFinEquiv]
  have hrlt : r.1 < m := r.2
  have hclt : c.1 < m := c.2
  have hrev_r : r.rev.1 = m - 1 - r.1 := by rw [Fin.val_rev]; omega
  have hrev_c : c.rev.1 = m - 1 - c.1 := by rw [Fin.val_rev]; omega
  simp only [upperSuperBlock_apply, lowerSubBlock_apply, hrev_r, hrev_c]
  split_ifs <;> try omega
  all_goals first | rfl | rw [show m - 1 - (m - 1 - r.1) = r.1 by omega]

private lemma isUnit_iff_rank_eq {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    IsUnit A ↔ A.rank = n := by
  refine ⟨fun hA ↦ (Matrix.rank_of_isUnit A hA).trans (Fintype.card_fin n), fun hrank ↦ ?_⟩
  have hsurj : A.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hrank.trans (Fintype.card_fin n).symm)
  obtain ⟨B, hAB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hsurj
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_right_inverse hAB)

end ElimHelpers

/-! ### 4. Main rank reduction theorems and invertibility equivalences -/

section RankTheorems

/-- **Varying-subdiagonal block-tridiagonal rank reduction**: for `m ≥ 2` and invertible subdiagonal
blocks `X k` (`k + 1 < m`), the rank of `lowerSubBlockTridiag m n A B X` equals
`(m - 1) * n + (schurElimSeq A B (fun k ↦ (X k)⁻¹) (m - 1)).rank`. -/
theorem rank_lowerSubBlockTridiag {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B X : ℕ → Matrix (Fin n) (Fin n) K)
    (hX : ∀ k, k + 1 < m → IsUnit (X k)) :
    (lowerSubBlockTridiag m n A B X).rank =
      (m - 1) * n + (schurElimSeq A B (fun k ↦ (X k)⁻¹) (m - 1)).rank := by
  let Xinv : ℕ → Matrix (Fin n) (Fin n) K := fun k ↦ (X k)⁻¹
  let LBlock : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) K) :=
    Matrix.of (elimBlock m n A B Xinv)
  let LInvBlock : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) K) :=
    Matrix.of (elimBlockInv m n A B Xinv)
  let TBlock : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) K) :=
    Matrix.of fun r c : Fin m ↦ lowerSubBlock n A B X r.1 c.1
  have hLInv : flattenBlocks m n LBlock * flattenBlocks m n LInvBlock = 1 := by
    rw [← flattenBlocks_mul, elimBlock_mul_elimBlockInv, flattenBlocks_one]
  have hLdet : IsUnit (flattenBlocks m n LBlock).det :=
    Matrix.isUnit_det_of_right_inverse hLInv
  have hT_eq : lowerSubBlockTridiag m n A B X = flattenBlocks m n TBlock := rfl
  have hrank_mul :
      (lowerSubBlockTridiag m n A B X).rank = (flattenBlocks m n (LBlock * TBlock)).rank := by
    rw [hT_eq, flattenBlocks_mul, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hLdet]
  let eRow := splitProdEquiv (shiftRowEquiv m hm) n
  let eCol := splitProdEquiv (splitLastEquiv m hm) n
  have heRow_inl (r : Fin (m - 1)) (ri : Fin n) :
      finProdFinEquiv.symm (eRow (Sum.inl (r, ri))) = (⟨r.1 + 1, by omega⟩, ri) :=
    finProdFinEquiv.symm_apply_apply (⟨r.1 + 1, by omega⟩, ri)
  have heRow_inr (ri : Fin n) :
      finProdFinEquiv.symm (eRow (Sum.inr ri)) = (⟨0, by omega⟩, ri) :=
    finProdFinEquiv.symm_apply_apply (⟨0, by omega⟩, ri)
  have heCol_inl (c : Fin (m - 1)) (ci : Fin n) :
      finProdFinEquiv.symm (eCol (Sum.inl (c, ci))) = (⟨c.1, by omega⟩, ci) :=
    finProdFinEquiv.symm_apply_apply (⟨c.1, by omega⟩, ci)
  have heCol_inr (ci : Fin n) :
      finProdFinEquiv.symm (eCol (Sum.inr ci)) = (⟨m - 1, by omega⟩, ci) :=
    finProdFinEquiv.symm_apply_apply (⟨m - 1, by omega⟩, ci)
  let Δ : Matrix (Fin (m - 1) × Fin n) (Fin (m - 1) × Fin n) K :=
    Matrix.of fun p q ↦ lowerSubBlock n A B X (p.1.1 + 1) q.1.1 p.2 q.2
  let B' : Matrix (Fin (m - 1) × Fin n) (Fin n) K :=
    Matrix.of fun p cj ↦ lowerSubBlock n A B X (p.1.1 + 1) (m - 1) p.2 cj
  let P : Matrix (Fin n) (Fin n) K := schurElimSeq A B Xinv (m - 1)
  have hblocks :
      (flattenBlocks m n (LBlock * TBlock)).submatrix eRow eCol =
        Matrix.fromBlocks Δ B' 0 P := by
    ext i j
    rcases i with ⟨r, ri⟩ | ri <;> rcases j with ⟨c, ci⟩ | ci
    · simp only [Matrix.submatrix_apply, flattenBlocks, Matrix.reindex_apply, Matrix.comp_apply,
        heRow_inl, heCol_inl, Matrix.fromBlocks_apply₁₁, Δ, Matrix.of_apply]
      rw [elimBlock_mul_lowerSubBlock_row_pos A B X (by simp)]
    · simp only [Matrix.submatrix_apply, flattenBlocks, Matrix.reindex_apply, Matrix.comp_apply,
        heRow_inl, heCol_inr, Matrix.fromBlocks_apply₁₂, B', Matrix.of_apply]
      rw [elimBlock_mul_lowerSubBlock_row_pos A B X (by simp)]
    · simp only [Matrix.submatrix_apply, flattenBlocks, Matrix.reindex_apply, Matrix.comp_apply,
        heRow_inr, heCol_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [elimBlock_mul_lowerSubBlock_row_zero hm A B X hX rfl,
        ite_eq_left_iff.mpr fun nh ↦ absurd (show c.1 + 1 < m by omega) nh]
      rfl
    · simp only [Matrix.submatrix_apply, flattenBlocks, Matrix.reindex_apply, Matrix.comp_apply,
        heRow_inr, heCol_inr, Matrix.fromBlocks_apply₂₂]
      rw [elimBlock_mul_lowerSubBlock_row_zero hm A B X hX rfl,
        ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega]
  let ΔSig : Matrix (Σ _ : Fin (m - 1), Fin n) (Σ _ : Fin (m - 1), Fin n) K :=
    Matrix.ofSigmaBlocks fun a b : Fin (m - 1) ↦ lowerSubBlock n A B X (a.1 + 1) b.1
  have hΔSig_eq :
      Δ.submatrix (Equiv.sigmaEquivProd (Fin (m - 1)) (Fin n))
          (Equiv.sigmaEquivProd (Fin (m - 1)) (Fin n)) = ΔSig := by
    ext ⟨a, ri⟩ ⟨b, ci⟩
    rfl
  have hΔSig_upper :
      ∀ a b : Fin (m - 1), b < a → lowerSubBlock n A B X (a.1 + 1) b.1 = 0 := by
    intro a b hba
    have hlt : b.1 < a.1 := hba
    simp only [lowerSubBlock_apply]
    split_ifs <;> first | rfl | omega
  have hΔSig_diag : ∀ a : Fin (m - 1), IsUnit (lowerSubBlock n A B X (a.1 + 1) a.1) := by
    intro a
    have hEq : lowerSubBlock n A B X (a.1 + 1) a.1 = X a.1 := by
      simp [lowerSubBlock_apply, show a.1 ≠ a.1 + 1 + 1 by omega]
    rw [hEq]
    exact hX a.1 (by omega)
  have hΔSig_unit : IsUnit ΔSig :=
    (Matrix.isUnit_ofSigmaBlocks_iff_of_upper hΔSig_upper).mpr hΔSig_diag
  have hΔ_det : IsUnit Δ.det := by
    have hre :
        Δ.det = (Δ.submatrix (Equiv.sigmaEquivProd (Fin (m - 1)) (Fin n))
          (Equiv.sigmaEquivProd (Fin (m - 1)) (Fin n))).det :=
      (Matrix.det_reindex_self (Equiv.sigmaEquivProd (Fin (m - 1)) (Fin n)).symm Δ).symm
    rw [hre, hΔSig_eq]
    exact (Matrix.isUnit_iff_isUnit_det ΔSig).mp hΔSig_unit
  have hΔ_unit : IsUnit Δ := (Matrix.isUnit_iff_isUnit_det Δ).mpr hΔ_det
  rw [hrank_mul, ← Matrix.rank_submatrix (flattenBlocks m n (LBlock * TBlock)) eRow eCol,
    hblocks, Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ B' 0 P hΔ_unit]
  simp [Fintype.card_prod, P, Xinv]

/-- **Constant-subdiagonal block-tridiagonal rank reduction**: specialization of
`rank_lowerSubBlockTridiag` to a constant invertible subdiagonal block `X₀`. -/
theorem rank_lowerSubBlockTridiag_const {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B : ℕ → Matrix (Fin n) (Fin n) K) {X₀ : Matrix (Fin n) (Fin n) K}
    (hX : IsUnit X₀) :
    (lowerSubBlockTridiag m n A B (fun _ ↦ X₀)).rank =
      (m - 1) * n + (schurElimSeq A B (fun _ ↦ X₀⁻¹) (m - 1)).rank :=
  rank_lowerSubBlockTridiag hm A B (fun _ ↦ X₀) (fun _ _ ↦ hX)

/-- **Upper-superdiagonal block-tridiagonal rank reduction**: for `m ≥ 2` and an invertible
superdiagonal block `X`, the rank of `upperSuperBlockTridiag m n A B X` equals
`(m - 1) * n + (schurElimSeq A B (fun _ ↦ X⁻¹) (m - 1)).rank`. -/
theorem rank_upperSuperBlockTridiag {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B : ℕ → Matrix (Fin n) (Fin n) K) {X : Matrix (Fin n) (Fin n) K}
    (hX : IsUnit X) :
    (upperSuperBlockTridiag m n A B X).rank =
      (m - 1) * n + (schurElimSeq A B (fun _ ↦ X⁻¹) (m - 1)).rank := by
  have hrev := congrArg Matrix.rank (upperSuperBlockTridiag_submatrix_rev m n A B X)
  rw [Matrix.rank_submatrix] at hrev
  rw [hrev]
  exact rank_lowerSubBlockTridiag_const hm A B hX

/-- Full-rank equivalence for `lowerSubBlockTridiag`: `lowerSubBlockTridiag m n A B X` has rank
`m * n` if and only if the final Schur complement `schurElimSeq A B (fun k ↦ (X k)⁻¹) (m - 1)`
has rank `n`. -/
theorem rank_lowerSubBlockTridiag_eq_mul_iff {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B X : ℕ → Matrix (Fin n) (Fin n) K)
    (hX : ∀ k, k + 1 < m → IsUnit (X k)) :
    (lowerSubBlockTridiag m n A B X).rank = m * n ↔
      (schurElimSeq A B (fun k ↦ (X k)⁻¹) (m - 1)).rank = n := by
  rw [rank_lowerSubBlockTridiag hm A B X hX]
  have hmn : (m - 1) * n + n = m * n := by
    rw [Nat.sub_one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (by omega))
  conv_lhs => rw [← hmn]
  exact Nat.add_left_cancel_iff

/-- Invertibility equivalence for `lowerSubBlockTridiag`: `lowerSubBlockTridiag m n A B X` is
a unit if and only if `schurElimSeq A B (fun k ↦ (X k)⁻¹) (m - 1)` is a unit. -/
theorem isUnit_lowerSubBlockTridiag_iff {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B X : ℕ → Matrix (Fin n) (Fin n) K)
    (hX : ∀ k, k + 1 < m → IsUnit (X k)) :
    IsUnit (lowerSubBlockTridiag m n A B X) ↔
      IsUnit (schurElimSeq A B (fun k ↦ (X k)⁻¹) (m - 1)) := by
  rw [isUnit_iff_rank_eq, isUnit_iff_rank_eq]
  exact rank_lowerSubBlockTridiag_eq_mul_iff hm A B X hX

/-- Nonzero-determinant equivalence for `lowerSubBlockTridiag`. -/
theorem det_lowerSubBlockTridiag_ne_zero_iff {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B X : ℕ → Matrix (Fin n) (Fin n) K)
    (hX : ∀ k, k + 1 < m → IsUnit (X k)) :
    (lowerSubBlockTridiag m n A B X).det ≠ 0 ↔
      (schurElimSeq A B (fun k ↦ (X k)⁻¹) (m - 1)).det ≠ 0 := by
  simp_rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_lowerSubBlockTridiag_iff hm A B X hX

/-- Full-rank equivalence for `upperSuperBlockTridiag`: `upperSuperBlockTridiag m n A B X` has
rank `m * n` if and only if `schurElimSeq A B (fun _ ↦ X⁻¹) (m - 1)` has rank `n`. -/
theorem rank_upperSuperBlockTridiag_eq_mul_iff {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B : ℕ → Matrix (Fin n) (Fin n) K) {X : Matrix (Fin n) (Fin n) K}
    (hX : IsUnit X) :
    (upperSuperBlockTridiag m n A B X).rank = m * n ↔
      (schurElimSeq A B (fun _ ↦ X⁻¹) (m - 1)).rank = n := by
  rw [rank_upperSuperBlockTridiag hm A B hX]
  have hmn : (m - 1) * n + n = m * n := by
    rw [Nat.sub_one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (by omega))
  conv_lhs => rw [← hmn]
  exact Nat.add_left_cancel_iff

/-- Invertibility equivalence for `upperSuperBlockTridiag`: `upperSuperBlockTridiag m n A B X` is
a unit if and only if `schurElimSeq A B (fun _ ↦ X⁻¹) (m - 1)` is a unit. -/
theorem isUnit_upperSuperBlockTridiag_iff {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B : ℕ → Matrix (Fin n) (Fin n) K) {X : Matrix (Fin n) (Fin n) K}
    (hX : IsUnit X) :
    IsUnit (upperSuperBlockTridiag m n A B X) ↔
      IsUnit (schurElimSeq A B (fun _ ↦ X⁻¹) (m - 1)) := by
  rw [isUnit_iff_rank_eq, isUnit_iff_rank_eq]
  exact rank_upperSuperBlockTridiag_eq_mul_iff hm A B hX

/-- Nonzero-determinant equivalence for `upperSuperBlockTridiag`. -/
theorem det_upperSuperBlockTridiag_ne_zero_iff {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (A B : ℕ → Matrix (Fin n) (Fin n) K) {X : Matrix (Fin n) (Fin n) K}
    (hX : IsUnit X) :
    (upperSuperBlockTridiag m n A B X).det ≠ 0 ↔
      (schurElimSeq A B (fun _ ↦ X⁻¹) (m - 1)).det ≠ 0 := by
  simp_rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_upperSuperBlockTridiag_iff hm A B hX

end RankTheorems

end Papers.arxiv_2406_06195
