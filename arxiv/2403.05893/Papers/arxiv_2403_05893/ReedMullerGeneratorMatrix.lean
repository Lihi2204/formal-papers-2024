module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyas Jain, V. Arvind Rameshwar, Navin
   Kashyap, "Estimating the Weight Enumerators of Reed-Muller Codes via Sampling",
   arXiv:2403.05893 (v1), https://arxiv.org/abs/2403.05893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2403_05893.ReedMullerFoundations
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Recursive Generator Matrix, Information Set, and Plotkin Encoding for `RM(m, r)`

This module formalizes the recursive generator matrix `G_{m, r}`, lexicographic column indexing,
information set `I_{m, r}`, systematic message recovery (`u = c(I_{m, r}) · Ḡ_{m, r}⁻¹`), and
recursive Plotkin encoding from Appendix III (`app-codewords.tex`) of Jain–Rameshwar–Kashyap
(`arXiv:2403.05893v1`):

* `lexIndexEquiv m : (Fin m → ZMod 2) ≃ Fin (2 ^ m)` ordering binary `m`-tuples MSB-first
  lexicographically (`preliminaries.tex:47`, `app-codewords.tex:59`).
* `rmGenMatrix m r`: the `rmDim m r × 2^m` generator matrix with `G_{m, 0} = 1^{2^m}`,
  `G_{m, m} = I_{2^m}`, and recursive Plotkin block construction for `1 ≤ r ≤ m - 1`
  (`app-codewords.tex:23-31`).
* Proofs that `rmGenMatrix m r` generates `RM(m, r)` (under `lexIndexEquiv m`) and has linearly
  independent rows over `𝔽_2`.
* `rmInfoSet m r := {b : Fin m → ZMod 2 | hammingNorm b ≤ r}`, recursive block-upper-triangular
  factorization showing `det (rmInfoSubmatrix m r) = 1` (`IsUnit (rmInfoSubmatrix m r)`), the
  `TauCeti.IsInformationSet (rmCode m r) (rmInfoSet m r)` certificate (`app-codewords.tex:60-68`),
  and exact systematic inversion `u = c(I_{m, r}) ᵥ* Ḡ_{m, r}⁻¹`.
* Fast recursive Plotkin encoder `rmEncode m r u` coinciding with `u ᵥ* rmGenMatrix m r`.

## Source correspondence

* `preliminaries.tex:47`: `lexIndexEquiv`, `lexIndexEquiv_strictMono`.
* `app-codewords.tex:23-31`: `rmGenMatrix`, `rmCodeGenMatrix_isGeneratorMatrix`,
  `linearIndependent_row_rmGenMatrix`.
* `app-codewords.tex:59-68`: `rmInfoSet`, `rmInfoSubmatrix_det`, `rmInfoSubmatrix_isUnit`,
  `isInformationSet_rmInfoSet`, `vecMul_rmCodeGenMatrix_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05893

open Finset Matrix Submodule TauCeti
open scoped BigOperators

/-! ### 0. Auxiliary dimension and vector helpers -/

@[simp] lemma rmDim_pos (m r : ℕ) : 0 < rmDim m r := by
  rw [rmDim_def]
  exact Nat.lt_of_lt_of_le (by simp)
    (Finset.single_le_sum (f := fun i ↦ m.choose i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ r)))

@[simp] lemma rmDim_zero_left (r : ℕ) : rmDim 0 r = 1 := by
  rw [rmDim_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi0)]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0

private lemma rmDim_succ_pred {m r : ℕ} (hr : r ≠ 0) :
    rmDim (m + 1) r = rmDim m r + rmDim m (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  exact rmDim_succ_succ m r'

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_val_zero : (0 : ZMod 2).val = 0 := by decide

private lemma zmod_two_val_one : (1 : ZMod 2).val = 1 := by decide

private lemma hammingNorm_cons_zero {m : ℕ} (b : Fin m → ZMod 2) :
    hammingNorm (Fin.cons (α := fun _ ↦ ZMod 2) 0 b) = hammingNorm b := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, ne_eq,
    not_true_eq_false, ↓reduceIte, zero_add, Fin.cons_succ]

private lemma hammingNorm_cons_one {m : ℕ} (b : Fin m → ZMod 2) :
    hammingNorm (Fin.cons (α := fun _ ↦ ZMod 2) 1 b) = 1 + hammingNorm b := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, ne_eq,
    one_ne_zero, not_false_eq_true, ↓reduceIte, Fin.cons_succ]

/-! ### 1. Lexicographic indexing of `(Fin m → ZMod 2) ≃ Fin (2 ^ m)` -/

/-- MSB-first lexicographic bijection `(Fin m → ZMod 2) ≃ Fin (2 ^ m)` matching
`preliminaries.tex:47` and `app-codewords.tex:59`. -/
@[expose] def lexIndexEquiv : (m : ℕ) → (Fin m → ZMod 2) ≃ Fin (2 ^ m)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun b ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun k ↦ Fin.ext (by have hk : k.1 < 1 := k.isLt; omega) }
  | m + 1 =>
    { toFun := fun b ↦
        ⟨(b 0).val * 2 ^ m + (lexIndexEquiv m (Fin.tail b)).1, by
          have hv : (b 0).val < 2 := ZMod.val_lt (b 0)
          have htl := (lexIndexEquiv m (Fin.tail b)).isLt
          rw [pow_succ']
          nlinarith⟩
      invFun := fun k ↦
        Fin.cons (α := fun _ ↦ ZMod 2) (if k.1 < 2 ^ m then 0 else 1)
          ((lexIndexEquiv m).symm ⟨k.1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩)
      left_inv := fun b ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero]
          have htl := (lexIndexEquiv m (Fin.tail b)).isLt
          rcases zmod_two_eq_zero_or_one (b 0) with h0 | h1
          · simp only [h0, zmod_two_val_zero, zero_mul, zero_add, htl, ↓reduceIte]
          · have hge : ¬ ((1 : ZMod 2).val * 2 ^ m +
                (lexIndexEquiv m (Fin.tail b)).1 < 2 ^ m) := by
              rw [zmod_two_val_one]; omega
            simp only [h1, hge, ↓reduceIte]
        · simp only [Fin.cons_succ]
          have hlt := (lexIndexEquiv m (Fin.tail b)).isLt
          have hv : ((b 0).val * 2 ^ m + (lexIndexEquiv m (Fin.tail b)).1) % 2 ^ m =
              (lexIndexEquiv m (Fin.tail b)).1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          have hfin : (⟨((b 0).val * 2 ^ m + (lexIndexEquiv m (Fin.tail b)).1) % 2 ^ m,
              Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = lexIndexEquiv m (Fin.tail b) :=
            Fin.ext hv
          rw [hfin]
          exact congrFun ((lexIndexEquiv m).symm_apply_apply (Fin.tail b)) j
      right_inv := fun k ↦ by
        ext
        dsimp
        simp only [Fin.cons_zero, Fin.tail_cons, (lexIndexEquiv m).apply_symm_apply]
        have hk : k.1 < 2 ^ m * 2 := by simpa [pow_succ] using k.isLt
        split_ifs with h
        · simp [Nat.mod_eq_of_lt h]
        · rw [zmod_two_val_one, one_mul]
          have hlt : k.1 - 2 ^ m < 2 ^ m := by omega
          have hmod : k.1 % 2 ^ m = k.1 - 2 ^ m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
          omega }

@[simp] lemma lexIndexEquiv_cons_zero {m : ℕ} (x : Fin m → ZMod 2) :
    (lexIndexEquiv (m + 1) (Fin.cons (α := fun _ ↦ ZMod 2) 0 x)).1 = (lexIndexEquiv m x).1 := by
  simp [lexIndexEquiv]

@[simp] lemma lexIndexEquiv_cons_one {m : ℕ} (x : Fin m → ZMod 2) :
    (lexIndexEquiv (m + 1) (Fin.cons (α := fun _ ↦ ZMod 2) 1 x)).1 =
      2 ^ m + (lexIndexEquiv m x).1 := by
  simp [lexIndexEquiv, zmod_two_val_one]

lemma lexIndexEquiv_symm_lt_half {m : ℕ} (j : Fin (2 ^ m)) :
    (lexIndexEquiv (m + 1)).symm ⟨j.1, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num)
      (Nat.lt_succ_self m))⟩ = Fin.cons (α := fun _ ↦ ZMod 2) 0 ((lexIndexEquiv m).symm j) := by
  dsimp [lexIndexEquiv]
  simp only [j.isLt, ↓reduceIte]
  congr 1
  exact congrArg (lexIndexEquiv m).symm (Fin.ext (Nat.mod_eq_of_lt j.isLt))

lemma lexIndexEquiv_symm_ge_half {m : ℕ} (j : Fin (2 ^ m)) :
    (lexIndexEquiv (m + 1)).symm ⟨2 ^ m + j.1, by rw [pow_succ']; linarith [j.isLt]⟩ =
      Fin.cons (α := fun _ ↦ ZMod 2) 1 ((lexIndexEquiv m).symm j) := by
  dsimp [lexIndexEquiv]
  have hnot : ¬ (2 ^ m + j.1 < 2 ^ m) := by omega
  have hmod : (2 ^ m + j.1) % 2 ^ m = j.1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  simp only [hnot, ↓reduceIte]
  congr 1
  exact congrArg (lexIndexEquiv m).symm (Fin.ext hmod)

/-- `lexIndexEquiv m` preserves MSB-first lexicographic order on binary `m`-tuples
(`preliminaries.tex:47`). -/
theorem lexIndexEquiv_strictMono {m : ℕ} {b b' : Fin m → ZMod 2}
    (hlt : ∃ i : Fin m, (∀ j < i, b j = b' j) ∧ (b i).val < (b' i).val) :
    lexIndexEquiv m b < lexIndexEquiv m b' := by
  induction m with
  | zero => rcases hlt with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    rcases hlt with ⟨i, hpre, hi⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i hpre hi
    · intro _ h0lt
      have hb0 : b 0 = 0 := by
        rcases zmod_two_eq_zero_or_one (b 0) with h | h
        · exact h
        · exfalso
          have hv : (b' 0).val < 2 := ZMod.val_lt (b' 0)
          rw [h, zmod_two_val_one] at h0lt
          omega
      have hb'0 : b' 0 = 1 := by
        rcases zmod_two_eq_zero_or_one (b' 0) with h | h
        · exfalso; rw [h, zmod_two_val_zero] at h0lt; omega
        · exact h
      rw [Fin.lt_def]
      dsimp [lexIndexEquiv]
      have htl := (lexIndexEquiv m (Fin.tail b)).isLt
      simp only [hb0, hb'0, zmod_two_val_zero, zmod_two_val_one, zero_mul, zero_add, one_mul]
      omega
    · intro hpre' hilt
      have h0 : b 0 = b' 0 := hpre' 0 (Fin.succ_pos i')
      have hrec : lexIndexEquiv m (Fin.tail b) < lexIndexEquiv m (Fin.tail b') := by
        apply ih
        refine ⟨i', fun j hj ↦ ?_, hilt⟩
        exact hpre' j.succ (Fin.succ_lt_succ_iff.mpr hj)
      rw [Fin.lt_def] at hrec ⊢
      dsimp [lexIndexEquiv]
      simp only [h0]
      omega

/-! ### 2. Recursive generator matrix `rmGenMatrix m r` (`app-codewords.tex:23-31`) -/

/-- Recursive generator matrix `G_{m, r}` of `RM(m, r)` (`app-codewords.tex:23-31`), indexed
by `Fin (rmDim m r) × Fin (2 ^ m)`:
* `r = 0`: `1 × 2^m` all-ones row vector;
* `m ≤ r`: `2^m × 2^m` identity matrix `I_{2^m}`;
* `1 ≤ r ≤ m - 1`: `[[G_{m-1, r}, G_{m-1, r}], [0, G_{m-1, r-1}]]`. -/
@[expose] def rmGenMatrix : (m r : ℕ) → Matrix (Fin (rmDim m r)) (Fin (2 ^ m)) (ZMod 2)
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | m + 1, r =>
    if hr0 : r = 0 then
      Matrix.of fun _ _ ↦ 1
    else if _ : m + 1 ≤ r then
      Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    else
      Matrix.of fun i j ↦
        if hi : i.1 < rmDim m r then
          rmGenMatrix m r ⟨i.1, hi⟩
            ⟨j.1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
        else if _ : j.1 < 2 ^ m then
          0
        else
          rmGenMatrix m (r - 1)
            ⟨i.1 - rmDim m r, by
              have hi' : i.1 < rmDim m r + rmDim m (r - 1) := by
                simpa [rmDim_succ_pred hr0] using i.isLt
              omega⟩
            ⟨j.1 - 2 ^ m, by
              have hj' : j.1 < 2 ^ m * 2 := by simpa [pow_succ] using j.isLt
              omega⟩

lemma rmGenMatrix_zero_right :
    ∀ (m : ℕ) (i : Fin (rmDim m 0)) (j : Fin (2 ^ m)), rmGenMatrix m 0 i j = 1
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

lemma rmGenMatrix_zero_left (r : ℕ) (i : Fin (rmDim 0 r)) (j : Fin (2 ^ 0)) :
    rmGenMatrix 0 r i j = 1 := rfl

lemma rmGenMatrix_of_le {m r : ℕ} (hmr : m ≤ r) (i : Fin (rmDim m r)) (j : Fin (2 ^ m)) :
    rmGenMatrix m r i j = if i.1 = j.1 then 1 else 0 := by
  cases m with
  | zero =>
    have hi0 : i.1 = 0 := Nat.lt_one_iff.mp (by simpa [rmDim_zero_left] using i.isLt)
    have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.isLt
    rw [rmGenMatrix_zero_left, hi0, hj0]
    simp
  | succ m =>
    have hr0 : r ≠ 0 := by omega
    simp [rmGenMatrix, hr0, hmr]

lemma rmGenMatrix_succ_succ_top_left {m r : ℕ} (hrm : r < m)
    (i : Fin (rmDim m (r + 1))) (j : Fin (2 ^ m)) :
    rmGenMatrix (m + 1) (r + 1)
      ⟨i.1, by rw [rmDim_succ_succ]; omega⟩
      ⟨j.1, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩ =
      rmGenMatrix m (r + 1) i j := by
  have hnot : ¬ (m + 1 ≤ r + 1) := by omega
  have hr0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
  simp only [rmGenMatrix, hr0, ↓reduceDIte, hnot, Matrix.of_apply, i.isLt]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt j.isLt)

lemma rmGenMatrix_succ_succ_top_right {m r : ℕ} (hrm : r < m)
    (i : Fin (rmDim m (r + 1))) (j : Fin (2 ^ m)) :
    rmGenMatrix (m + 1) (r + 1)
      ⟨i.1, by rw [rmDim_succ_succ]; omega⟩
      ⟨2 ^ m + j.1, by rw [pow_succ']; linarith [j.isLt]⟩ =
      rmGenMatrix m (r + 1) i j := by
  have hnot : ¬ (m + 1 ≤ r + 1) := by omega
  have hr0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
  have hmod : (2 ^ m + j.1) % 2 ^ m = j.1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  simp only [rmGenMatrix, hr0, ↓reduceDIte, hnot, Matrix.of_apply, i.isLt]
  congr 1
  exact Fin.ext hmod

lemma rmGenMatrix_succ_succ_bot_left {m r : ℕ} (hrm : r < m)
    (i : Fin (rmDim m r)) (j : Fin (2 ^ m)) :
    rmGenMatrix (m + 1) (r + 1)
      ⟨rmDim m (r + 1) + i.1, by rw [rmDim_succ_succ]; omega⟩
      ⟨j.1, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩ = 0 := by
  have hnot : ¬ (m + 1 ≤ r + 1) := by omega
  have hnoti : ¬ (rmDim m (r + 1) + i.1 < rmDim m (r + 1)) := by omega
  simp [rmGenMatrix, hnot, hnoti, j.isLt]

lemma rmGenMatrix_succ_succ_bot_right {m r : ℕ} (hrm : r < m)
    (i : Fin (rmDim m r)) (j : Fin (2 ^ m)) :
    rmGenMatrix (m + 1) (r + 1)
      ⟨rmDim m (r + 1) + i.1, by rw [rmDim_succ_succ]; omega⟩
      ⟨2 ^ m + j.1, by rw [pow_succ']; linarith [j.isLt]⟩ =
      rmGenMatrix m r i j := by
  have hnot : ¬ (m + 1 ≤ r + 1) := by omega
  have hnoti : ¬ (rmDim m (r + 1) + i.1 < rmDim m (r + 1)) := by omega
  have hnotj : ¬ (2 ^ m + j.1 < 2 ^ m) := by omega
  simp [rmGenMatrix, hnot, hnoti, hnotj]

/-- Row-block equivalence `Fin (rmDim m (r + 1)) ⊕ Fin (rmDim m r) ≃ Fin (rmDim (m + 1) (r + 1))`.
-/
@[expose] def rmRowSplitEquiv (m r : ℕ) :
    Fin (rmDim m (r + 1)) ⊕ Fin (rmDim m r) ≃ Fin (rmDim (m + 1) (r + 1)) :=
  finSumFinEquiv.trans (finCongr (rmDim_succ_succ m r).symm)

/-- Column-block equivalence `Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1))`. -/
@[expose] def rmColSplitEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ', two_mul]))

/-- Block-matrix identity `G_{m+1, r+1} = [[G_{m, r+1}, G_{m, r+1}], [0, G_{m, r}]]` for `r < m`
(`app-codewords.tex:25-30`). -/
theorem rmGenMatrix_succ_succ_eq_fromBlocks {m r : ℕ} (hrm : r < m) :
    (rmGenMatrix (m + 1) (r + 1)).submatrix (rmRowSplitEquiv m r) (rmColSplitEquiv m) =
      Matrix.fromBlocks (rmGenMatrix m (r + 1)) (rmGenMatrix m (r + 1)) 0 (rmGenMatrix m r) := by
  ext i j
  have hcol0 : ∀ x : Fin (2 ^ m), rmColSplitEquiv m (Sum.inl x) =
      ⟨x.1, lt_trans x.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩ :=
    fun _ ↦ Fin.ext rfl
  have hcol1 : ∀ x : Fin (2 ^ m), rmColSplitEquiv m (Sum.inr x) =
      ⟨2 ^ m + x.1, by rw [pow_succ']; linarith [x.isLt]⟩ := fun x ↦
    Fin.ext (by simp [rmColSplitEquiv, add_comm])
  rcases i with i | i <;> rcases j with j | j
  · have hrow0 : rmRowSplitEquiv m r (Sum.inl i) =
        ⟨i.1, by rw [rmDim_succ_succ]; omega⟩ := Fin.ext rfl
    rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, hrow0, hcol0 j]
    exact rmGenMatrix_succ_succ_top_left hrm i j
  · have hrow0 : rmRowSplitEquiv m r (Sum.inl i) =
        ⟨i.1, by rw [rmDim_succ_succ]; omega⟩ := Fin.ext rfl
    rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, hrow0, hcol1 j]
    exact rmGenMatrix_succ_succ_top_right hrm i j
  · have hrow1 : rmRowSplitEquiv m r (Sum.inr i) =
        ⟨rmDim m (r + 1) + i.1, by rw [rmDim_succ_succ]; omega⟩ :=
      Fin.ext (by simp [rmRowSplitEquiv])
    rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, hrow1, hcol0 j]
    exact rmGenMatrix_succ_succ_bot_left hrm i j
  · have hrow1 : rmRowSplitEquiv m r (Sum.inr i) =
        ⟨rmDim m (r + 1) + i.1, by rw [rmDim_succ_succ]; omega⟩ :=
      Fin.ext (by simp [rmRowSplitEquiv])
    rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, hrow1, hcol1 j]
    exact rmGenMatrix_succ_succ_bot_right hrm i j

/-! ### 3. Generator matrix and linear independence for `RM(m, r)` -/

/-- `rmGenMatrix m r` with columns reindexed by `(lexIndexEquiv m)` to `(Fin m → ZMod 2)`. -/
@[expose] def rmCodeGenMatrix (m r : ℕ) :
    Matrix (Fin (rmDim m r)) (Fin m → ZMod 2) (ZMod 2) :=
  (rmGenMatrix m r).submatrix id (lexIndexEquiv m)

lemma rmCodeGenMatrix_apply (m r : ℕ) (i : Fin (rmDim m r)) (b : Fin m → ZMod 2) :
    rmCodeGenMatrix m r i b = rmGenMatrix m r i (lexIndexEquiv m b) := rfl

lemma rmCodeGenMatrix_row_mem_rmCode :
    ∀ (m r : ℕ) (i : Fin (rmDim m r)), (rmCodeGenMatrix m r).row i ∈ rmCode m r
  | m, 0, i => by
    have hrow : (rmCodeGenMatrix m 0).row i = monomialFun (ZMod 2) 0 := by
      ext b
      simp [Matrix.row_apply, rmCodeGenMatrix_apply, rmGenMatrix_zero_right]
    rw [hrow, rmCode_def]
    exact monomialFun_mem_reedMullerCode (ZMod 2)
      (mem_reducedExponents_iff.mpr fun _ ↦ by rw [ZMod.card]; norm_num) (by simp)
  | 0, r + 1, i => by
    rw [rmCode_def, reedMullerCode_eq_top_of_le (ZMod 2) (by simp; omega)]
    exact Submodule.mem_top
  | m + 1, r + 1, i => by
    by_cases hmr : m + 1 ≤ r + 1
    · rw [rmCode_def, reedMullerCode_eq_top_of_le (ZMod 2) (by rw [ZMod.card]; omega)]
      exact Submodule.mem_top
    · have hrm : r < m := by omega
      rw [rmCode_def, mem_reedMullerCode_succ_iff]
      have hcast : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
      rw [hcast]
      by_cases hi : i.1 < rmDim m (r + 1)
      · let i' : Fin (rmDim m (r + 1)) := ⟨i.1, hi⟩
        have hsplit0 : rmSplit₀ ((rmCodeGenMatrix (m + 1) (r + 1)).row i) =
            (rmCodeGenMatrix m (r + 1)).row i' := by
          ext x
          have hieq : i = ⟨i'.1, by rw [rmDim_succ_succ]; omega⟩ := Fin.ext rfl
          rw [rmSplit₀_apply, Matrix.row_apply, rmCodeGenMatrix_apply]
          have hlex : lexIndexEquiv (m + 1) (Fin.cons (α := fun _ ↦ ZMod 2) 0 x) =
              ⟨(lexIndexEquiv m x).1, lt_trans (lexIndexEquiv m x).isLt
                (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩ :=
            Fin.ext (lexIndexEquiv_cons_zero x)
          conv_lhs => rw [hieq, show Fin.cons (0 : ZMod 2) x =
            Fin.cons (α := fun _ ↦ ZMod 2) 0 x from rfl, hlex]
          exact rmGenMatrix_succ_succ_top_left hrm i' (lexIndexEquiv m x)
        have hsplit1 : rmSplit₁ ((rmCodeGenMatrix (m + 1) (r + 1)).row i) =
            (rmCodeGenMatrix m (r + 1)).row i' := by
          ext x
          have hieq : i = ⟨i'.1, by rw [rmDim_succ_succ]; omega⟩ := Fin.ext rfl
          rw [rmSplit₁_apply, Matrix.row_apply, rmCodeGenMatrix_apply]
          have hlex : lexIndexEquiv (m + 1) (Fin.cons (α := fun _ ↦ ZMod 2) 1 x) =
              ⟨2 ^ m + (lexIndexEquiv m x).1, by
                rw [pow_succ']; linarith [(lexIndexEquiv m x).isLt]⟩ :=
            Fin.ext (lexIndexEquiv_cons_one x)
          conv_lhs => rw [hieq, show Fin.cons (1 : ZMod 2) x =
            Fin.cons (α := fun _ ↦ ZMod 2) 1 x from rfl, hlex]
          exact rmGenMatrix_succ_succ_top_right hrm i' (lexIndexEquiv m x)
        refine ⟨?_, ?_⟩
        · rw [hsplit0]; exact rmCodeGenMatrix_row_mem_rmCode m (r + 1) i'
        · rw [hsplit0, hsplit1]
          have hzero : (rmCodeGenMatrix m (r + 1)).row i' +
              (rmCodeGenMatrix m (r + 1)).row i' = 0 := by
            ext x; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
          rw [hzero]; exact zero_mem _
      · have hi'lt : i.1 < rmDim m (r + 1) + rmDim m r := by
          simpa [rmDim_succ_succ] using i.isLt
        let i' : Fin (rmDim m r) := ⟨i.1 - rmDim m (r + 1), by omega⟩
        have hieq : i = ⟨rmDim m (r + 1) + i'.1, by rw [rmDim_succ_succ]; omega⟩ :=
          Fin.ext (by dsimp [i']; omega)
        have hsplit0 : rmSplit₀ ((rmCodeGenMatrix (m + 1) (r + 1)).row i) = 0 := by
          ext x
          rw [rmSplit₀_apply, Matrix.row_apply, rmCodeGenMatrix_apply, Pi.zero_apply]
          have hlex : lexIndexEquiv (m + 1) (Fin.cons (α := fun _ ↦ ZMod 2) 0 x) =
              ⟨(lexIndexEquiv m x).1, lt_trans (lexIndexEquiv m x).isLt
                (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩ :=
            Fin.ext (lexIndexEquiv_cons_zero x)
          conv_lhs => rw [hieq, show Fin.cons (0 : ZMod 2) x =
            Fin.cons (α := fun _ ↦ ZMod 2) 0 x from rfl, hlex]
          exact rmGenMatrix_succ_succ_bot_left hrm i' (lexIndexEquiv m x)
        have hsplit1 : rmSplit₁ ((rmCodeGenMatrix (m + 1) (r + 1)).row i) =
            (rmCodeGenMatrix m r).row i' := by
          ext x
          rw [rmSplit₁_apply, Matrix.row_apply, rmCodeGenMatrix_apply]
          have hlex : lexIndexEquiv (m + 1) (Fin.cons (α := fun _ ↦ ZMod 2) 1 x) =
              ⟨2 ^ m + (lexIndexEquiv m x).1, by
                rw [pow_succ']; linarith [(lexIndexEquiv m x).isLt]⟩ :=
            Fin.ext (lexIndexEquiv_cons_one x)
          conv_lhs => rw [hieq, show Fin.cons (1 : ZMod 2) x =
            Fin.cons (α := fun _ ↦ ZMod 2) 1 x from rfl, hlex]
          exact rmGenMatrix_succ_succ_bot_right hrm i' (lexIndexEquiv m x)
        refine ⟨?_, ?_⟩
        · rw [hsplit0]; exact zero_mem _
        · rw [hsplit0, zero_add, hsplit1]; exact rmCodeGenMatrix_row_mem_rmCode m r i'

/-- Rows of `rmGenMatrix m r` are linearly independent over `𝔽_2` (`app-codewords.tex:23-31`). -/
theorem linearIndependent_row_rmGenMatrix :
    ∀ (m r : ℕ), LinearIndependent (ZMod 2) (rmGenMatrix m r).row
  | m, 0 => by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    let z : Fin (rmDim m 0) := ⟨0, rmDim_pos m 0⟩
    have hi0 : i = z := Fin.ext (Nat.lt_one_iff.mp (by simpa using i.isLt))
    subst hi0
    have h0 := congrFun hf ⟨0, by positivity⟩
    rw [Finset.sum_apply] at h0
    have huniv : (Finset.univ : Finset (Fin (rmDim m 0))) = {z} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      exact Nat.lt_one_iff.mp (by simpa using x.isLt)
    simp only [huniv, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      rmGenMatrix_zero_right, mul_one, Pi.zero_apply] at h0
    exact h0
  | 0, r + 1 => by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    let z : Fin (rmDim 0 (r + 1)) := ⟨0, rmDim_pos 0 (r + 1)⟩
    have hi0 : i = z := Fin.ext (Nat.lt_one_iff.mp (by simpa [rmDim_zero_left] using i.isLt))
    subst hi0
    have h0 := congrFun hf ⟨0, by positivity⟩
    rw [Finset.sum_apply] at h0
    have huniv : (Finset.univ : Finset (Fin (rmDim 0 (r + 1)))) = {z} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      exact Nat.lt_one_iff.mp (by simpa [rmDim_zero_left] using x.isLt)
    simp only [huniv, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      rmGenMatrix_zero_left, mul_one, Pi.zero_apply] at h0
    exact h0
  | m + 1, r + 1 => by
    by_cases hmr : m + 1 ≤ r + 1
    · rw [Fintype.linearIndependent_iff]
      intro f hf i
      have hi : i.1 < 2 ^ (m + 1) := by
        simpa [rmDim_eq_self_of_le hmr] using i.isLt
      have h0 := congrFun hf ⟨i.1, hi⟩
      rw [Finset.sum_apply] at h0
      have hsum : ∑ k : Fin (rmDim (m + 1) (r + 1)), f k * rmGenMatrix (m + 1) (r + 1) k ⟨i.1, hi⟩ =
          f i := by
        rw [Finset.sum_eq_single i]
        · simp [rmGenMatrix_of_le hmr]
        · intro k _ hki
          simp [rmGenMatrix_of_le hmr, Fin.ext_iff.not.mp hki]
        · intro hni; exact absurd (Finset.mem_univ i) hni
      simpa [smul_eq_mul, Matrix.row_apply, hsum] using h0
    · have hrm : r < m := by omega
      have ih1 := linearIndependent_row_rmGenMatrix m (r + 1)
      have ih2 := linearIndependent_row_rmGenMatrix m r
      rw [Fintype.linearIndependent_iff] at ih1 ih2 ⊢
      intro f hf
      let f₁ : Fin (rmDim m (r + 1)) → ZMod 2 := fun i ↦ f ⟨i.1, by rw [rmDim_succ_succ]; omega⟩
      let f₂ : Fin (rmDim m r) → ZMod 2 :=
        fun i ↦ f ⟨rmDim m (r + 1) + i.1, by rw [rmDim_succ_succ]; omega⟩
      have hsplit_sum (j : Fin (2 ^ (m + 1))) :
          (∑ k : Fin (rmDim (m + 1) (r + 1)), f k * rmGenMatrix (m + 1) (r + 1) k j) =
            (∑ k : Fin (rmDim m (r + 1)), f₁ k * rmGenMatrix (m + 1) (r + 1)
              ⟨k.1, by rw [rmDim_succ_succ]; omega⟩ j) +
            (∑ k : Fin (rmDim m r), f₂ k * rmGenMatrix (m + 1) (r + 1)
              ⟨rmDim m (r + 1) + k.1, by rw [rmDim_succ_succ]; omega⟩ j) := by
        have heq := Equiv.sum_comp (rmRowSplitEquiv m r)
          (fun k ↦ f k * rmGenMatrix (m + 1) (r + 1) k j)
        rw [← heq, Fintype.sum_sum_type]
        rfl
      have hf₁ : f₁ = 0 := funext (ih1 f₁ (by
        ext j
        have hj0 := congrFun hf
          ⟨j.1, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩
        rw [Finset.sum_apply] at hj0 ⊢
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hj0 ⊢
        rw [hsplit_sum] at hj0
        have hbot0 : ∑ k : Fin (rmDim m r), f₂ k * rmGenMatrix (m + 1) (r + 1)
            ⟨rmDim m (r + 1) + k.1, by rw [rmDim_succ_succ]; omega⟩
            ⟨j.1, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩ = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [rmGenMatrix_succ_succ_bot_left hrm, mul_zero]
        rw [hbot0, add_zero] at hj0
        simpa [rmGenMatrix_succ_succ_top_left hrm] using hj0))
      have hf₂ : f₂ = 0 := funext (ih2 f₂ (by
        ext j
        have hj0 := congrFun hf
          ⟨2 ^ m + j.1, by rw [pow_succ']; linarith [j.isLt]⟩
        rw [Finset.sum_apply] at hj0 ⊢
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hj0 ⊢
        rw [hsplit_sum] at hj0
        have htop0 : ∑ k : Fin (rmDim m (r + 1)), f₁ k * rmGenMatrix (m + 1) (r + 1)
            ⟨k.1, by rw [rmDim_succ_succ]; omega⟩
            ⟨2 ^ m + j.1, by rw [pow_succ']; linarith [j.isLt]⟩ = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [congrFun hf₁ k]
        rw [htop0, zero_add] at hj0
        simpa [rmGenMatrix_succ_succ_bot_right hrm] using hj0))
      intro i
      by_cases hi : i.1 < rmDim m (r + 1)
      · exact congrFun hf₁ ⟨i.1, hi⟩
      · have hi'lt : i.1 < rmDim m (r + 1) + rmDim m r := by
          simpa [rmDim_succ_succ] using i.isLt
        have h2 := congrFun hf₂ ⟨i.1 - rmDim m (r + 1), by omega⟩
        simpa [f₂, Nat.add_sub_of_le (not_lt.mp hi)] using h2

/-- Rows of `rmCodeGenMatrix m r` are linearly independent over `𝔽_2`. -/
theorem linearIndependent_row_rmCodeGenMatrix (m r : ℕ) :
    LinearIndependent (ZMod 2) (rmCodeGenMatrix m r).row := by
  have hli := linearIndependent_row_rmGenMatrix m r
  have heq : (rmCodeGenMatrix m r).row =
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (lexIndexEquiv m)) ∘ (rmGenMatrix m r).row := by
    ext i b; rfl
  rw [heq]
  exact hli.map' _ (LinearEquiv.ker _)

/-- `rmCodeGenMatrix m r` is a generator matrix of `RM(m, r)` (`app-codewords.tex:23-31`). -/
theorem rmCodeGenMatrix_isGeneratorMatrix (m r : ℕ) :
    (rmCode m r).IsGeneratorMatrix (rmCodeGenMatrix m r) := by
  rw [LinearCode.isGeneratorMatrix_def]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [generatedBy_le_iff]
    exact rmCodeGenMatrix_row_mem_rmCode m r
  · rw [generatedBy_eq_span_rows, finrank_span_eq_card (linearIndependent_row_rmCodeGenMatrix m r),
      Fintype.card_fin, finrank_rmCode]

/-- Under lexicographic reindexing, `rmGenMatrix m r` is a generator matrix of `RM(m, r)`. -/
theorem rmGenMatrix_isGeneratorMatrix (m r : ℕ) :
    (TauCeti.reindex (rmCode m r) (lexIndexEquiv m).symm).IsGeneratorMatrix (rmGenMatrix m r) := by
  rw [LinearCode.isGeneratorMatrix_def]
  have hre : rmGenMatrix m r = (rmCodeGenMatrix m r).submatrix id (lexIndexEquiv m).symm := by
    ext i j; simp [rmCodeGenMatrix]
  rw [hre, generatedBy_submatrix_equiv,
    (LinearCode.isGeneratorMatrix_def _ _).mp (rmCodeGenMatrix_isGeneratorMatrix m r), reindex_def]

/-! ### 4. Information set `I_{m, r}`, invertibility of `Ḡ_{m, r}`, and systematic recovery -/

/-- Canonical information set `I_{m, r} = {b ∈ 𝔽_2^m | w_H(b) ≤ r}` (`app-codewords.tex:60-62`). -/
@[expose] def rmInfoSet (m r : ℕ) : Set (Fin m → ZMod 2) :=
  {b | hammingNorm b ≤ r}

lemma mem_rmInfoSet_iff {m r : ℕ} {b : Fin m → ZMod 2} :
    b ∈ rmInfoSet m r ↔ hammingNorm b ≤ r := Iff.rfl

/-- Recursive column ordering `Fin (rmDim m r) → ↥(rmInfoSet m r)` matching the block structure of
`G_{m, r}` (`app-codewords.tex:60-68`). -/
@[expose] def rmInfoColFun : (m r : ℕ) → Fin (rmDim m r) → ↥(rmInfoSet m r)
  | 0, _ => fun _ ↦ ⟨Fin.elim0, by simp [rmInfoSet, hammingNorm]⟩
  | m + 1, r =>
    if hr0 : r = 0 then
      fun _ ↦ ⟨0, by simp [rmInfoSet]⟩
    else if hmr : m + 1 ≤ r then
      fun j ↦
        ⟨(lexIndexEquiv (m + 1)).symm ⟨j.1, by
            simpa [rmDim_eq_self_of_le hmr] using j.isLt⟩, by
          rw [mem_rmInfoSet_iff]
          exact (hammingNorm_le_card_fintype (x := _)).trans (by simpa using hmr)⟩
    else
      fun j ↦
        if hj : j.1 < rmDim m r then
          let b := rmInfoColFun m r ⟨j.1, hj⟩
          ⟨Fin.cons (α := fun _ ↦ ZMod 2) 0 b.1, by
            rw [mem_rmInfoSet_iff, hammingNorm_cons_zero]
            exact b.2⟩
        else
          let b := rmInfoColFun m (r - 1) ⟨j.1 - rmDim m r, by
            have hj' : j.1 < rmDim m r + rmDim m (r - 1) := by
              simpa [rmDim_succ_pred hr0] using j.isLt
            omega⟩
          ⟨Fin.cons (α := fun _ ↦ ZMod 2) 1 b.1, by
            rw [mem_rmInfoSet_iff, hammingNorm_cons_one]
            have hb : hammingNorm b.1 ≤ r - 1 := b.2
            omega⟩

theorem rmInfoColFun_bijective : ∀ (m r : ℕ), Function.Bijective (rmInfoColFun m r)
  | 0, r => by
    constructor
    · intro i j _
      have hi : i.1 < 1 := by simpa [rmDim_zero_left] using i.isLt
      have hj : j.1 < 1 := by simpa [rmDim_zero_left] using j.isLt
      exact Fin.ext (by omega)
    · intro b
      refine ⟨⟨0, rmDim_pos 0 r⟩, Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
  | m + 1, r => by
    by_cases hr0 : r = 0
    · subst hr0
      constructor
      · intro i j _
        have hi : i.1 < 1 := by simpa using i.isLt
        have hj : j.1 < 1 := by simpa using j.isLt
        exact Fin.ext (by omega)
      · intro b
        refine ⟨⟨0, rmDim_pos (m + 1) 0⟩, Subtype.ext ?_⟩
        have hb : hammingNorm b.1 = 0 := Nat.eq_zero_of_le_zero b.2
        exact (hammingNorm_eq_zero.mp hb).symm
    · by_cases hmr : m + 1 ≤ r
      · constructor
        · intro i j hij
          have hij' : (⟨i.1, by simpa [rmDim_eq_self_of_le hmr] using i.isLt⟩ :
              Fin (2 ^ (m + 1))) =
              ⟨j.1, by simpa [rmDim_eq_self_of_le hmr] using j.isLt⟩ := by
            apply (lexIndexEquiv (m + 1)).symm.injective
            simpa [rmInfoColFun, hr0, hmr] using congrArg Subtype.val hij
          simpa [Fin.ext_iff] using hij'
        · intro b
          let k := lexIndexEquiv (m + 1) b.1
          refine ⟨⟨k.1, by rw [rmDim_eq_self_of_le hmr]; exact k.isLt⟩, Subtype.ext ?_⟩
          simp [rmInfoColFun, hr0, hmr, k]
      · have ih1 := rmInfoColFun_bijective m r
        have ih2 := rmInfoColFun_bijective m (r - 1)
        constructor
        · intro i j hij
          have hval : (rmInfoColFun (m + 1) r i).1 = (rmInfoColFun (m + 1) r j).1 :=
            congrArg Subtype.val hij
          dsimp [rmInfoColFun] at hval
          simp only [hr0, ↓reduceDIte, hmr] at hval
          split_ifs at hval with hi hj
          · have htail :
                Fin.tail (Fin.cons (α := fun _ ↦ ZMod 2) 0 (rmInfoColFun m r ⟨i.1, hi⟩).1) =
                Fin.tail (Fin.cons (α := fun _ ↦ ZMod 2) 0 (rmInfoColFun m r ⟨j.1, hj⟩).1) :=
              congrArg Fin.tail hval
            simp only [Fin.tail_cons] at htail
            have hij' := ih1.1 (Subtype.ext htail)
            simpa [Fin.ext_iff] using hij'
          · have h0 := congrFun hval 0
            simp at h0
          · have h0 := congrFun hval 0
            simp at h0
          · have htail : Fin.tail (Fin.cons (α := fun _ ↦ ZMod 2) 1
                  (rmInfoColFun m (r - 1) ⟨i.1 - rmDim m r, _⟩).1) =
                Fin.tail (Fin.cons (α := fun _ ↦ ZMod 2) 1
                  (rmInfoColFun m (r - 1) ⟨j.1 - rmDim m r, _⟩).1) :=
              congrArg Fin.tail hval
            simp only [Fin.tail_cons] at htail
            have hij' := ih2.1 (Subtype.ext htail)
            have heq := congrArg Fin.val hij'
            dsimp at heq
            exact Fin.ext (by omega)
        · intro b
          by_cases hb0 : b.1 0 = 0
          · have hcons : b.1 = Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.tail b.1) := by
              ext k; refine Fin.cases (by simpa using hb0) (fun _ ↦ rfl) k
            have hmem : Fin.tail b.1 ∈ rmInfoSet m r := by
              have h := b.2; rw [mem_rmInfoSet_iff, hcons, hammingNorm_cons_zero] at h; exact h
            obtain ⟨j, hj⟩ := ih1.2 ⟨Fin.tail b.1, hmem⟩
            have hjlt : j.1 < rmDim (m + 1) r := by
              rw [rmDim_succ_pred hr0]; exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
            refine ⟨⟨j.1, hjlt⟩, Subtype.ext ?_⟩
            dsimp [rmInfoColFun]
            simp only [hr0, ↓reduceDIte, hmr, j.isLt, Fin.eta]
            have hbv : (rmInfoColFun m r j).1 = Fin.tail b.1 := congrArg Subtype.val hj
            rw [hbv, ← hcons]
          · have hb1 : b.1 0 = 1 := by
              rcases zmod_two_eq_zero_or_one (b.1 0) with h0 | h1
              · exact absurd h0 hb0
              · exact h1
            have hcons : b.1 = Fin.cons (α := fun _ ↦ ZMod 2) 1 (Fin.tail b.1) := by
              ext k; refine Fin.cases (by simpa using hb1) (fun _ ↦ rfl) k
            have hmem : Fin.tail b.1 ∈ rmInfoSet m (r - 1) := by
              have h := b.2
              rw [mem_rmInfoSet_iff, hcons, hammingNorm_cons_one] at h
              change hammingNorm (Fin.tail b.1) ≤ r - 1
              omega
            obtain ⟨j, hj⟩ := ih2.2 ⟨Fin.tail b.1, hmem⟩
            have hjlt : rmDim m r + j.1 < rmDim (m + 1) r := by
              rw [rmDim_succ_pred hr0]; exact Nat.add_lt_add_left j.isLt _
            have hnot : ¬ (rmDim m r + j.1 < rmDim m r) := by omega
            refine ⟨⟨rmDim m r + j.1, hjlt⟩, Subtype.ext ?_⟩
            dsimp [rmInfoColFun]
            simp only [hr0, ↓reduceDIte, hmr, hnot, Nat.add_sub_cancel_left, Fin.eta]
            have hbv : (rmInfoColFun m (r - 1) j).1 = Fin.tail b.1 := congrArg Subtype.val hj
            rw [hbv, ← hcons]

/-- Bijection `Fin (rmDim m r) ≃ ↥(rmInfoSet m r)`. -/
@[expose] noncomputable def rmInfoColEquiv (m r : ℕ) : Fin (rmDim m r) ≃ ↥(rmInfoSet m r) :=
  Equiv.ofBijective (rmInfoColFun m r) (rmInfoColFun_bijective m r)

@[simp] lemma rmInfoColEquiv_apply (m r : ℕ) (j : Fin (rmDim m r)) :
    rmInfoColEquiv m r j = rmInfoColFun m r j := rfl

/-- The square submatrix `Ḡ_{m, r}` consisting of columns of `G_{m, r}` in `I_{m, r}`
(`app-codewords.tex:64-68`). -/
@[expose] def rmInfoSubmatrix (m r : ℕ) :
    Matrix (Fin (rmDim m r)) (Fin (rmDim m r)) (ZMod 2) :=
  Matrix.of fun i j ↦ rmCodeGenMatrix m r i (rmInfoColFun m r j).1

lemma rmInfoSubmatrix_apply (m r : ℕ) (i j : Fin (rmDim m r)) :
    rmInfoSubmatrix m r i j = rmCodeGenMatrix m r i (rmInfoColFun m r j).1 := rfl

/-- Exact determinant `det Ḡ_{m, r} = 1` over `𝔽_2` (`[arnk23tit, Lemma 20]`, cited in
`app-codewords.tex:64`). -/
theorem rmInfoSubmatrix_det : ∀ (m r : ℕ), (rmInfoSubmatrix m r).det = 1
  | 0, r => by
    have h1 : rmInfoSubmatrix 0 r = 1 := by
      ext i j
      have hi : i = ⟨0, rmDim_pos 0 r⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (by simpa [rmDim_zero_left] using i.isLt))
      have hj : j = ⟨0, rmDim_pos 0 r⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (by simpa [rmDim_zero_left] using j.isLt))
      subst hi hj
      simp [rmInfoSubmatrix_apply, rmCodeGenMatrix_apply, rmGenMatrix_zero_left]
    rw [h1, Matrix.det_one]
  | m + 1, 0 => by
    have h1 : rmInfoSubmatrix (m + 1) 0 = 1 := by
      ext i j
      have hi : i = ⟨0, rmDim_pos (m + 1) 0⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (by simpa using i.isLt))
      have hj : j = ⟨0, rmDim_pos (m + 1) 0⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (by simpa using j.isLt))
      subst hi hj
      simp [rmInfoSubmatrix_apply, rmCodeGenMatrix_apply, rmGenMatrix_zero_right]
    rw [h1, Matrix.det_one]
  | m + 1, r + 1 => by
    by_cases hmr : m + 1 ≤ r + 1
    · have h1 : rmInfoSubmatrix (m + 1) (r + 1) = 1 := by
        ext i j
        have hr0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
        simp only [rmInfoSubmatrix_apply, rmCodeGenMatrix_apply, rmGenMatrix_of_le hmr,
          rmInfoColFun, hr0, ↓reduceDIte, hmr, (lexIndexEquiv (m + 1)).apply_symm_apply,
          Matrix.one_apply, Fin.ext_iff]
      rw [h1, Matrix.det_one]
    · have hrm : r < m := by omega
      have ih1 := rmInfoSubmatrix_det m (r + 1)
      have ih2 := rmInfoSubmatrix_det m r
      let e := rmRowSplitEquiv m r
      let B : Matrix (Fin (rmDim m (r + 1))) (Fin (rmDim m r)) (ZMod 2) :=
        Matrix.of fun i j ↦ rmCodeGenMatrix m (r + 1) i (rmInfoColFun m r j).1
      have hblock : (rmInfoSubmatrix (m + 1) (r + 1)).submatrix e e =
          Matrix.fromBlocks (rmInfoSubmatrix m (r + 1)) B 0 (rmInfoSubmatrix m r) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · have hjlt : (e (Sum.inl j)).1 < rmDim m (r + 1) := j.isLt
          have hcol : (rmInfoColFun (m + 1) (r + 1) (e (Sum.inl j))).1 =
              Fin.cons (α := fun _ ↦ ZMod 2) 0 (rmInfoColFun m (r + 1) j).1 := by
            dsimp [rmInfoColFun]; simp only [↓reduceDIte, hmr, hjlt]
            rfl
          have hlex : lexIndexEquiv (m + 1)
              (Fin.cons (α := fun _ ↦ ZMod 2) 0 (rmInfoColFun m (r + 1) j).1) =
              ⟨(lexIndexEquiv m (rmInfoColFun m (r + 1) j).1).1,
                lt_trans (lexIndexEquiv m (rmInfoColFun m (r + 1) j).1).isLt
                  (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩ :=
            Fin.ext (lexIndexEquiv_cons_zero _)
          simp only [Matrix.submatrix_apply, rmInfoSubmatrix_apply, rmCodeGenMatrix_apply, hcol,
            hlex, Matrix.fromBlocks_apply₁₁]
          exact rmGenMatrix_succ_succ_top_left hrm i
            (lexIndexEquiv m (rmInfoColFun m (r + 1) j).1)
        · have hjge : ¬ (e (Sum.inr j)).1 < rmDim m (r + 1) := by
            dsimp [e, rmRowSplitEquiv]; omega
          have hcol : (rmInfoColFun (m + 1) (r + 1) (e (Sum.inr j))).1 =
              Fin.cons (α := fun _ ↦ ZMod 2) 1 (rmInfoColFun m r j).1 := by
            dsimp [rmInfoColFun]; simp only [↓reduceDIte, hmr, hjge]
            have hidx : (⟨(e (Sum.inr j)).1 - rmDim m (r + 1), by
                have he : (e (Sum.inr j)).1 < rmDim m (r + 1) + rmDim m r := by
                  simpa [rmDim_succ_succ] using (e (Sum.inr j)).isLt
                omega⟩ : Fin (rmDim m r)) = j :=
              Fin.ext (by simp [e, rmRowSplitEquiv])
            exact congrArg (fun k ↦ Fin.cons (α := fun _ ↦ ZMod 2) 1 (rmInfoColFun m r k).1) hidx
          have hlex : lexIndexEquiv (m + 1)
              (Fin.cons (α := fun _ ↦ ZMod 2) 1 (rmInfoColFun m r j).1) =
              ⟨2 ^ m + (lexIndexEquiv m (rmInfoColFun m r j).1).1,
                by rw [pow_succ']; linarith [(lexIndexEquiv m (rmInfoColFun m r j).1).isLt]⟩ :=
            Fin.ext (lexIndexEquiv_cons_one _)
          simp only [Matrix.submatrix_apply, rmInfoSubmatrix_apply, rmCodeGenMatrix_apply, hcol,
            hlex, Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply]
          exact rmGenMatrix_succ_succ_top_right hrm i
            (lexIndexEquiv m (rmInfoColFun m r j).1)
        · have hjlt : (e (Sum.inl j)).1 < rmDim m (r + 1) := j.isLt
          have hcol : (rmInfoColFun (m + 1) (r + 1) (e (Sum.inl j))).1 =
              Fin.cons (α := fun _ ↦ ZMod 2) 0 (rmInfoColFun m (r + 1) j).1 := by
            dsimp [rmInfoColFun]; simp only [↓reduceDIte, hmr, hjlt]
            rfl
          have hlex : lexIndexEquiv (m + 1)
              (Fin.cons (α := fun _ ↦ ZMod 2) 0 (rmInfoColFun m (r + 1) j).1) =
              ⟨(lexIndexEquiv m (rmInfoColFun m (r + 1) j).1).1,
                lt_trans (lexIndexEquiv m (rmInfoColFun m (r + 1) j).1).isLt
                  (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))⟩ :=
            Fin.ext (lexIndexEquiv_cons_zero _)
          simp only [Matrix.submatrix_apply, rmInfoSubmatrix_apply, rmCodeGenMatrix_apply, hcol,
            hlex, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          exact rmGenMatrix_succ_succ_bot_left hrm i
            (lexIndexEquiv m (rmInfoColFun m (r + 1) j).1)
        · have hjge : ¬ (e (Sum.inr j)).1 < rmDim m (r + 1) := by
            dsimp [e, rmRowSplitEquiv]; omega
          have hcol : (rmInfoColFun (m + 1) (r + 1) (e (Sum.inr j))).1 =
              Fin.cons (α := fun _ ↦ ZMod 2) 1 (rmInfoColFun m r j).1 := by
            dsimp [rmInfoColFun]; simp only [↓reduceDIte, hmr, hjge]
            have hidx : (⟨(e (Sum.inr j)).1 - rmDim m (r + 1), by
                have he : (e (Sum.inr j)).1 < rmDim m (r + 1) + rmDim m r := by
                  simpa [rmDim_succ_succ] using (e (Sum.inr j)).isLt
                omega⟩ : Fin (rmDim m r)) = j :=
              Fin.ext (by simp [e, rmRowSplitEquiv])
            exact congrArg (fun k ↦ Fin.cons (α := fun _ ↦ ZMod 2) 1 (rmInfoColFun m r k).1) hidx
          have hlex : lexIndexEquiv (m + 1)
              (Fin.cons (α := fun _ ↦ ZMod 2) 1 (rmInfoColFun m r j).1) =
              ⟨2 ^ m + (lexIndexEquiv m (rmInfoColFun m r j).1).1,
                by rw [pow_succ']; linarith [(lexIndexEquiv m (rmInfoColFun m r j).1).isLt]⟩ :=
            Fin.ext (lexIndexEquiv_cons_one _)
          simp only [Matrix.submatrix_apply, rmInfoSubmatrix_apply, rmCodeGenMatrix_apply, hcol,
            hlex, Matrix.fromBlocks_apply₂₂]
          exact rmGenMatrix_succ_succ_bot_right hrm i
            (lexIndexEquiv m (rmInfoColFun m r j).1)
      have hdet := congrArg Matrix.det hblock
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, ih1, ih2, mul_one] at hdet
      exact hdet

/-- `rmInfoSubmatrix m r` (`Ḡ_{m, r}`) is invertible over `𝔽_2` (`app-codewords.tex:64`). -/
theorem rmInfoSubmatrix_isUnit (m r : ℕ) : IsUnit (rmInfoSubmatrix m r) := by
  rw [Matrix.isUnit_iff_isUnit_det, rmInfoSubmatrix_det]
  exact isUnit_one

/-- `rmInfoSet m r = {b ∈ 𝔽_2^m | w_H(b) ≤ r}` is an information set for `RM(m, r)`
(`app-codewords.tex:60-68`). -/
theorem isInformationSet_rmInfoSet (m r : ℕ) :
    IsInformationSet (rmCode m r) (rmInfoSet m r) := by
  rw [isInformationSet_iff_existsUnique]
  intro y
  let yVec : Fin (rmDim m r) → ZMod 2 := fun j ↦ y (rmInfoColEquiv m r j)
  let u : Fin (rmDim m r) → ZMod 2 := yVec ᵥ* (rmInfoSubmatrix m r)⁻¹
  let c : (Fin m → ZMod 2) → ZMod 2 := u ᵥ* rmCodeGenMatrix m r
  have hc_mem : c ∈ rmCode m r := by
    have hgen := (LinearCode.isGeneratorMatrix_def _ _).mp (rmCodeGenMatrix_isGeneratorMatrix m r)
    rw [← hgen, mem_generatedBy_iff]
    exact ⟨u, rfl⟩
  have hc_agree : ∀ b : ↥(rmInfoSet m r), c b.1 = y b := by
    intro b
    let j : Fin (rmDim m r) := (rmInfoColEquiv m r).symm b
    have hbj : (rmInfoColEquiv m r j).1 = b.1 :=
      congrArg Subtype.val ((rmInfoColEquiv m r).apply_symm_apply b)
    have hj_eq : c (rmInfoColFun m r j).1 = (u ᵥ* rmInfoSubmatrix m r) j := by
      simp only [c, Matrix.vecMul, dotProduct, rmInfoSubmatrix_apply]
    have hinv : (rmInfoSubmatrix m r)⁻¹ * rmInfoSubmatrix m r = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [rmInfoSubmatrix_det]; exact isUnit_one)
    calc c b.1 = c (rmInfoColFun m r j).1 := by rw [← hbj]; rfl
      _ = (u ᵥ* rmInfoSubmatrix m r) j := hj_eq
      _ = ((yVec ᵥ* (rmInfoSubmatrix m r)⁻¹) ᵥ* rmInfoSubmatrix m r) j := rfl
      _ = (yVec ᵥ* ((rmInfoSubmatrix m r)⁻¹ * rmInfoSubmatrix m r)) j := by
            rw [Matrix.vecMul_vecMul]
      _ = yVec j := by rw [hinv, Matrix.vecMul_one]
      _ = y (rmInfoColEquiv m r j) := rfl
      _ = y b := by rw [(rmInfoColEquiv m r).apply_symm_apply b]
  refine ⟨⟨c, hc_mem⟩, hc_agree, ?_⟩
  rintro ⟨c', hc'⟩ hc'_agree
  apply Subtype.ext
  dsimp only
  have hgen := (LinearCode.isGeneratorMatrix_def _ _).mp (rmCodeGenMatrix_isGeneratorMatrix m r)
  obtain ⟨u', hu'⟩ := mem_generatedBy_iff.mp (hgen.symm ▸ hc')
  have hu_eq : u' ᵥ* rmInfoSubmatrix m r = yVec := by
    ext j
    have hj : (u' ᵥ* rmInfoSubmatrix m r) j = (u' ᵥ* rmCodeGenMatrix m r) (rmInfoColFun m r j).1 :=
      rfl
    rw [hj, hu']
    exact hc'_agree (rmInfoColEquiv m r j)
  have hri : rmInfoSubmatrix m r * (rmInfoSubmatrix m r)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [rmInfoSubmatrix_det]; exact isUnit_one)
  have hmul : u' = u := calc
    u' = u' ᵥ* (rmInfoSubmatrix m r * (rmInfoSubmatrix m r)⁻¹) := by
          rw [hri, Matrix.vecMul_one]
    _ = (u' ᵥ* rmInfoSubmatrix m r) ᵥ* (rmInfoSubmatrix m r)⁻¹ := by
          rw [← Matrix.vecMul_vecMul]
    _ = yVec ᵥ* (rmInfoSubmatrix m r)⁻¹ := by rw [hu_eq]
  rw [← hu', hmul]

/-- Systematic message recovery formula `u = c(I_{m, r}) · (Ḡ_{m, r})⁻¹`
(`app-codewords.tex:66`). -/
theorem vecMul_rmCodeGenMatrix_eq_iff (m r : ℕ) {c : (Fin m → ZMod 2) → ZMod 2}
    (hc : c ∈ rmCode m r) (u : Fin (rmDim m r) → ZMod 2) :
    u ᵥ* rmCodeGenMatrix m r = c ↔
      u = (fun j : Fin (rmDim m r) ↦ c (rmInfoColFun m r j).1) ᵥ* (rmInfoSubmatrix m r)⁻¹ := by
  have hri : rmInfoSubmatrix m r * (rmInfoSubmatrix m r)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [rmInfoSubmatrix_det]; exact isUnit_one)
  have recover : ∀ v : Fin (rmDim m r) → ZMod 2, v ᵥ* rmCodeGenMatrix m r = c →
      v = (fun j : Fin (rmDim m r) ↦ c (rmInfoColFun m r j).1) ᵥ* (rmInfoSubmatrix m r)⁻¹ := by
    intro v hv
    have hsub : v ᵥ* rmInfoSubmatrix m r = fun j ↦ c (rmInfoColFun m r j).1 := by
      ext j; exact congrFun hv (rmInfoColFun m r j).1
    calc v = v ᵥ* (rmInfoSubmatrix m r * (rmInfoSubmatrix m r)⁻¹) := by
          rw [hri, Matrix.vecMul_one]
      _ = (v ᵥ* rmInfoSubmatrix m r) ᵥ* (rmInfoSubmatrix m r)⁻¹ := by
          rw [← Matrix.vecMul_vecMul]
      _ = (fun j ↦ c (rmInfoColFun m r j).1) ᵥ* (rmInfoSubmatrix m r)⁻¹ := by rw [hsub]
  refine ⟨recover u, fun hu ↦ ?_⟩
  have hgen := (LinearCode.isGeneratorMatrix_def _ _).mp (rmCodeGenMatrix_isGeneratorMatrix m r)
  obtain ⟨u', hu'⟩ := mem_generatedBy_iff.mp (hgen.symm ▸ hc)
  rw [hu, ← recover u' hu', hu']

/-! ### 5. Fast recursive Plotkin encoder `rmEncode` -/

/-- Recursive Plotkin `(u, u + v)` encoder matching `u ᵥ* rmGenMatrix m r` (`O(n log n)` field
operations instead of dense `k × n` matrix multiplication). -/
@[expose] def rmEncode : (m r : ℕ) → (Fin (rmDim m r) → ZMod 2) → Fin (2 ^ m) → ZMod 2
  | 0, r, u, _ => u ⟨0, rmDim_pos 0 r⟩
  | m + 1, r, u, j =>
    if hr0 : r = 0 then
      u ⟨0, rmDim_pos (m + 1) r⟩
    else if hmr : m + 1 ≤ r then
      u ⟨j.1, by rw [rmDim_eq_self_of_le hmr]; exact j.isLt⟩
    else
      let u₁ : Fin (rmDim m r) → ZMod 2 := fun i ↦
        u ⟨i.1, by
          rw [rmDim_succ_pred hr0]
          exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let u₂ : Fin (rmDim m (r - 1)) → ZMod 2 := fun i ↦
        u ⟨rmDim m r + i.1, by
          rw [rmDim_succ_pred hr0]
          exact Nat.add_lt_add_left i.isLt _⟩
      let c₁ := rmEncode m r u₁
      if hj : j.1 < 2 ^ m then
        c₁ ⟨j.1, hj⟩
      else
        let j' : Fin (2 ^ m) := ⟨j.1 - 2 ^ m, by
          have hj' : j.1 < 2 ^ m * 2 := by simpa [pow_succ] using j.isLt
          omega⟩
        c₁ j' + rmEncode m (r - 1) u₂ j'

/-- Exact equivalence between `u ᵥ* rmGenMatrix m r` and the fast recursive Plotkin encoder
`rmEncode m r u`. -/
theorem vecMul_rmGenMatrix_eq_rmEncode :
    ∀ (m r : ℕ) (u : Fin (rmDim m r) → ZMod 2), u ᵥ* rmGenMatrix m r = rmEncode m r u
  | 0, r, u => by
    ext j
    simp only [Matrix.vecMul, dotProduct, rmEncode]
    let z : Fin (rmDim 0 r) := ⟨0, rmDim_pos 0 r⟩
    have huniv : (Finset.univ : Finset (Fin (rmDim 0 r))) = {z} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      exact Nat.lt_one_iff.mp (by simpa [rmDim_zero_left] using i.isLt)
    rw [huniv, Finset.sum_singleton, rmGenMatrix_zero_left, mul_one]
  | m + 1, 0, u => by
    ext j
    simp only [Matrix.vecMul, dotProduct, rmEncode, ↓reduceDIte]
    let z : Fin (rmDim (m + 1) 0) := ⟨0, rmDim_pos (m + 1) 0⟩
    have huniv : (Finset.univ : Finset (Fin (rmDim (m + 1) 0))) = {z} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      exact Nat.lt_one_iff.mp (by simpa using i.isLt)
    rw [huniv, Finset.sum_singleton, rmGenMatrix_zero_right, mul_one]
  | m + 1, r + 1, u => by
    by_cases hmr : m + 1 ≤ r + 1
    · ext j
      have hr0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
      simp only [Matrix.vecMul, dotProduct, rmEncode, hr0, ↓reduceDIte, hmr,
        rmGenMatrix_of_le hmr]
      let j₀ : Fin (rmDim (m + 1) (r + 1)) :=
        ⟨j.1, by rw [rmDim_eq_self_of_le hmr]; exact j.isLt⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro i _ hij
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · have hrm : r < m := by omega
      have hr0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
      let u₁ : Fin (rmDim m (r + 1)) → ZMod 2 :=
        fun i ↦ u ⟨i.1, by rw [rmDim_succ_succ]; omega⟩
      let u₂ : Fin (rmDim m r) → ZMod 2 :=
        fun i ↦ u ⟨rmDim m (r + 1) + i.1, by rw [rmDim_succ_succ]; omega⟩
      have ih1 := vecMul_rmGenMatrix_eq_rmEncode m (r + 1) u₁
      have ih2 := vecMul_rmGenMatrix_eq_rmEncode m r u₂
      ext j
      simp only [Matrix.vecMul, dotProduct, rmEncode, hr0, ↓reduceDIte, hmr]
      have hsplit : (∑ k : Fin (rmDim (m + 1) (r + 1)), u k * rmGenMatrix (m + 1) (r + 1) k j) =
          (∑ k : Fin (rmDim m (r + 1)), u₁ k * rmGenMatrix (m + 1) (r + 1)
            ⟨k.1, by rw [rmDim_succ_succ]; omega⟩ j) +
          (∑ k : Fin (rmDim m r), u₂ k * rmGenMatrix (m + 1) (r + 1)
            ⟨rmDim m (r + 1) + k.1, by rw [rmDim_succ_succ]; omega⟩ j) := by
        have heq := Equiv.sum_comp (rmRowSplitEquiv m r)
          (fun k ↦ u k * rmGenMatrix (m + 1) (r + 1) k j)
        rw [← heq, Fintype.sum_sum_type]
        rfl
      rw [hsplit]
      split_ifs with hj
      · let j' : Fin (2 ^ m) := ⟨j.1, hj⟩
        have hjeq : j = ⟨j'.1, lt_trans j'.isLt (Nat.pow_lt_pow_right (by norm_num)
            (Nat.lt_succ_self m))⟩ := Fin.ext rfl
        have h1 : ∑ k : Fin (rmDim m (r + 1)), u₁ k * rmGenMatrix (m + 1) (r + 1)
            ⟨k.1, by rw [rmDim_succ_succ]; omega⟩ j = (u₁ ᵥ* rmGenMatrix m (r + 1)) j' := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcell := (congrArg (rmGenMatrix (m + 1) (r + 1) ⟨k.1, by
            rw [rmDim_succ_succ]; omega⟩) hjeq).trans (rmGenMatrix_succ_succ_top_left hrm k j')
          rw [hcell]
        have h2 : ∑ k : Fin (rmDim m r), u₂ k * rmGenMatrix (m + 1) (r + 1)
            ⟨rmDim m (r + 1) + k.1, by rw [rmDim_succ_succ]; omega⟩ j = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hcell := (congrArg (rmGenMatrix (m + 1) (r + 1) ⟨rmDim m (r + 1) + k.1, by
              rw [rmDim_succ_succ]; omega⟩) hjeq).trans (rmGenMatrix_succ_succ_bot_left hrm k j')
            rw [hcell, mul_zero]
        rw [h1, h2, add_zero, ih1]
      · have hj'lt : j.1 < 2 ^ m * 2 := by simpa [pow_succ] using j.isLt
        let j' : Fin (2 ^ m) := ⟨j.1 - 2 ^ m, by omega⟩
        have hjeq : j = ⟨2 ^ m + j'.1, by rw [pow_succ']; linarith [j'.isLt]⟩ :=
          Fin.ext (by dsimp [j']; omega)
        have h1 : ∑ k : Fin (rmDim m (r + 1)), u₁ k * rmGenMatrix (m + 1) (r + 1)
            ⟨k.1, by rw [rmDim_succ_succ]; omega⟩ j = (u₁ ᵥ* rmGenMatrix m (r + 1)) j' := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcell := (congrArg (rmGenMatrix (m + 1) (r + 1) ⟨k.1, by
            rw [rmDim_succ_succ]; omega⟩) hjeq).trans (rmGenMatrix_succ_succ_top_right hrm k j')
          rw [hcell]
        have h2 : ∑ k : Fin (rmDim m r), u₂ k * rmGenMatrix (m + 1) (r + 1)
            ⟨rmDim m (r + 1) + k.1, by rw [rmDim_succ_succ]; omega⟩ j =
            (u₂ ᵥ* rmGenMatrix m r) j' := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcell := (congrArg (rmGenMatrix (m + 1) (r + 1) ⟨rmDim m (r + 1) + k.1, by
            rw [rmDim_succ_succ]; omega⟩) hjeq).trans (rmGenMatrix_succ_succ_bot_right hrm k j')
          rw [hcell]
        rw [h1, h2, ih1, ih2]
        rfl

end Papers.arxiv_2403_05893
